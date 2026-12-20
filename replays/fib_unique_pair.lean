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
s 43
= 42 175
imp 176 8
all 177
imp 178 8
imp 179 104
all 180
all 181
all 182
s 111
* 184 4
s 185
= 110 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 50
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 183 200
imp 201 8
imp 202 8
imp 38 203
imp 204 8
imp 205 8
imp 21 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
= 142 186
imp 215 8
all 216
imp 217 8
+ 191 39
= 12 219
imp 220 8
all 221
imp 222 8
imp 223 8
imp 218 224
imp 225 8
imp 226 8
imp 183 227
imp 228 8
imp 229 8
imp 38 230
imp 231 8
imp 232 8
imp 21 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 170
imp 214 242
all 243
all 244
imp 245 8
imp 174 246
imp 247 8
all 248"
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
s 701
= 351 775
imp 776 76
all 777
imp 778 76
imp 779 390
all 780
all 781
all 782
s 710
* 784 5
s 785
= 199 786
imp 787 76
all 788
imp 789 76
* 1 786
+ 791 114
= 17 792
imp 793 76
all 794
imp 795 76
imp 796 76
imp 790 797
imp 798 76
imp 799 76
imp 783 800
imp 801 76
imp 802 76
imp 349 803
imp 804 76
imp 805 76
imp 332 806
imp 807 76
imp 808 76
all 809
imp 810 76
imp 811 76
all 812
imp 813 76
= 395 786
imp 815 76
all 816
imp 817 76
+ 791 99
= 17 819
imp 820 76
all 821
imp 822 76
imp 823 76
imp 818 824
imp 825 76
imp 826 76
imp 783 827
imp 828 76
imp 829 76
imp 349 830
imp 831 76
imp 832 76
imp 332 833
imp 834 76
imp 835 76
all 836
imp 837 76
imp 838 76
all 839
imp 840 76
imp 841 91
imp 814 842
all 843
all 844
imp 845 76
imp 771 846
imp 847 76
imp 774 848
all 849
= 199 319
imp 851 76
all 852
imp 853 76
+ 324 114
= 17 855
imp 856 76
all 857
imp 858 76
imp 859 76
imp 854 860
imp 861 76
imp 862 76
imp 394 863
imp 864 76
imp 865 76
imp 349 866
imp 867 76
imp 868 76
imp 332 869
imp 870 76
imp 871 76
all 872
imp 873 76
imp 874 76
all 875
imp 876 76
imp 422 91
imp 877 878
all 879
all 880
= 199 336
imp 882 76
all 883
imp 884 76
+ 341 114
= 17 886
imp 887 76
all 888
imp 889 76
imp 890 76
imp 885 891
imp 892 76
imp 893 76
imp 432 894
imp 895 76
imp 896 76
imp 349 897
imp 898 76
imp 899 76
imp 332 900
imp 901 76
imp 902 76
all 903
imp 904 76
imp 905 76
all 906
imp 907 76
imp 459 91
imp 908 909
all 910
all 911
imp 912 76
imp 881 913
imp 914 76
ind 774
hyp
= 17 1
= 1 5
spec 423 1 917
mp 422 920 917
refl 1
law 922
subst 919 1 0 921 923
spec 423 5 917
mp 877 925 917
subst 918 0 1 924 926
intro 927
intro 928
gen 929
gen 930
mp 881 917 931
spec 461 1 917
mp 459 933 917
subst 919 1 316 934 923
spec 461 5 917
mp 908 936 917
subst 918 316 1 935 937
intro 938
intro 939
gen 940
gen 941
mp 912 932 942
intro 943
mp 915 916 944
mp 771 917 917
intro 946
intro 947
mp 773 917 948
intro 949
dne 950
mp 771 917 951
v n10
= 351 953
imp 954 76
all 955
imp 956 76
imp 957 390
all 958
all 959
all 960
* 492 5
s 962
= 199 963
imp 964 76
all 965
imp 966 76
* 1 963
+ 968 114
= 17 969
imp 970 76
all 971
imp 972 76
imp 973 76
imp 967 974
imp 975 76
imp 976 76
imp 961 977
imp 978 76
imp 979 76
imp 349 980
imp 981 76
imp 982 76
imp 332 983
imp 984 76
imp 985 76
all 986
imp 987 76
imp 988 76
all 989
imp 990 76
s 953
= 351 992
imp 993 76
all 994
imp 995 76
imp 996 390
all 997
all 998
all 999
* 493 5
s 1001
= 395 1002
imp 1003 76
all 1004
imp 1005 76
* 1 1002
+ 1007 99
= 17 1008
imp 1009 76
all 1010
imp 1011 76
imp 1012 76
imp 1006 1013
imp 1014 76
imp 1015 76
imp 1000 1016
imp 1017 76
imp 1018 76
imp 349 1019
imp 1020 76
imp 1021 76
imp 332 1022
imp 1023 76
imp 1024 76
all 1025
imp 1026 76
imp 1027 76
all 1028
imp 1029 76
= 99 8
imp 1031 76
imp 1030 1032
imp 1033 76
imp 1034 76
imp 991 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 1040 76
all 1041
s 575
= 351 1043
imp 1044 76
all 1045
imp 1046 76
imp 1047 390
all 1048
all 1049
all 1050
s 584
* 1052 5
s 1053
= 395 1054
imp 1055 76
all 1056
imp 1057 76
* 1 1054
+ 1059 99
= 17 1060
imp 1061 76
all 1062
imp 1063 76
imp 1064 76
imp 1058 1065
imp 1066 76
imp 1067 76
imp 1051 1068
imp 1069 76
imp 1070 76
imp 349 1071
imp 1072 76
imp 1073 76
imp 332 1074
imp 1075 76
imp 1076 76
all 1077
imp 1078 76
imp 1079 76
all 1080
imp 1081 76
v n11
= 351 1083
imp 1084 76
all 1085
imp 1086 76
imp 1087 390
all 1088
all 1089
all 1090
* 701 5
s 1092
= 199 1093
imp 1094 76
all 1095
imp 1096 76
* 1 1093
+ 1098 114
= 17 1099
imp 1100 76
all 1101
imp 1102 76
imp 1103 76
imp 1097 1104
imp 1105 76
imp 1106 76
imp 1091 1107
imp 1108 76
imp 1109 76
imp 349 1110
imp 1111 76
imp 1112 76
imp 332 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
imp 1118 76
all 1119
imp 1120 76
s 1083
= 351 1122
imp 1123 76
all 1124
imp 1125 76
imp 1126 390
all 1127
all 1128
all 1129
* 775 5
s 1131
= 395 1132
imp 1133 76
all 1134
imp 1135 76
* 1 1132
+ 1137 99
= 17 1138
imp 1139 76
all 1140
imp 1141 76
imp 1142 76
imp 1136 1143
imp 1144 76
imp 1145 76
imp 1130 1146
imp 1147 76
imp 1148 76
imp 349 1149
imp 1150 76
imp 1151 76
imp 332 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
all 1158
imp 1159 76
imp 1160 616
imp 1161 76
imp 1162 76
imp 1121 1163
imp 1164 76
imp 1165 76
all 1166
imp 1167 76
imp 1168 76
all 1169
imp 1170 76
imp 1082 1171
spec 629 17 917
spec 1172 5 1173
mp 814 1174 917
= 99 17
v n12
= 351 1177
imp 1178 76
all 1179
imp 1180 76
imp 1181 390
all 1182
all 1183
all 1184
* 575 5
s 1186
= 199 1187
imp 1188 76
all 1189
imp 1190 76
* 1 1187
+ 1192 114
= 17 1193
imp 1194 76
all 1195
imp 1196 76
imp 1197 76
imp 1191 1198
imp 1199 76
imp 1200 76
imp 1185 1201
imp 1202 76
imp 1203 76
imp 349 1204
imp 1205 76
imp 1206 76
imp 332 1207
imp 1208 76
imp 1209 76
all 1210
imp 1211 76
imp 1212 76
all 1213
imp 1214 76
s 1177
= 351 1216
imp 1217 76
all 1218
imp 1219 76
imp 1220 390
all 1221
all 1222
all 1223
* 1043 5
s 1225
= 395 1226
imp 1227 76
all 1228
imp 1229 76
* 1 1226
+ 1231 99
= 17 1232
imp 1233 76
all 1234
imp 1235 76
imp 1236 76
imp 1230 1237
imp 1238 76
imp 1239 76
imp 1224 1240
imp 1241 76
imp 1242 76
imp 349 1243
imp 1244 76
imp 1245 76
imp 332 1246
imp 1247 76
imp 1248 76
all 1249
imp 1250 76
imp 1251 76
all 1252
imp 1253 76
= 114 8
imp 1255 76
imp 1254 1256
imp 1257 76
imp 1258 76
imp 1215 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
imp 1264 76
all 1265
s 992
= 351 1267
imp 1268 76
all 1269
imp 1270 76
imp 1271 390
all 1272
all 1273
all 1274
+ 201 1
s 493
* 1277 5
s 1278
= 1276 1279
imp 1280 76
all 1281
imp 1282 76
* 1 1279
+ 1284 200
= 17 1285
imp 1286 76
all 1287
imp 1288 76
imp 1289 76
imp 1283 1290
imp 1291 76
imp 1292 76
imp 1275 1293
imp 1294 76
imp 1295 76
imp 349 1296
imp 1297 76
imp 1298 76
imp 332 1299
imp 1300 76
imp 1301 76
all 1302
imp 1303 76
imp 1304 76
all 1305
imp 1306 76
s 1122
= 351 1308
imp 1309 76
all 1310
imp 1311 76
imp 1312 390
all 1313
all 1314
all 1315
s 775
* 1317 5
s 1318
= 395 1319
imp 1320 76
all 1321
imp 1322 76
* 1 1319
+ 1324 99
= 17 1325
imp 1326 76
all 1327
imp 1328 76
imp 1329 76
imp 1323 1330
imp 1331 76
imp 1332 76
imp 1316 1333
imp 1334 76
imp 1335 76
imp 349 1336
imp 1337 76
imp 1338 76
imp 332 1339
imp 1340 76
imp 1341 76
all 1342
imp 1343 76
imp 1344 76
all 1345
imp 1346 76
v n13
= 351 1348
imp 1349 76
all 1350
imp 1351 76
imp 1352 390
all 1353
all 1354
all 1355
* 992 5
s 1357
= 199 1358
imp 1359 76
all 1360
imp 1361 76
* 1 1358
+ 1363 114
= 17 1364
imp 1365 76
all 1366
imp 1367 76
imp 1368 76
imp 1362 1369
imp 1370 76
imp 1371 76
imp 1356 1372
imp 1373 76
imp 1374 76
imp 349 1375
imp 1376 76
imp 1377 76
imp 332 1378
imp 1379 76
imp 1380 76
all 1381
imp 1382 76
imp 1383 76
all 1384
imp 1385 76
s 1348
= 351 1387
imp 1388 76
all 1389
imp 1390 76
imp 1391 390
all 1392
all 1393
all 1394
* 1267 5
s 1396
= 395 1397
imp 1398 76
all 1399
imp 1400 76
* 1 1397
+ 1402 99
= 17 1403
imp 1404 76
all 1405
imp 1406 76
imp 1407 76
imp 1401 1408
imp 1409 76
imp 1410 76
imp 1395 1411
imp 1412 76
imp 1413 76
imp 349 1414
imp 1415 76
imp 1416 76
imp 332 1417
imp 1418 76
imp 1419 76
all 1420
imp 1421 76
imp 1422 76
all 1423
imp 1424 76
imp 1425 616
imp 1426 76
imp 1427 76
imp 1386 1428
imp 1429 76
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
all 1434
imp 1435 76
imp 1347 1436
spec 629 114 917
spec 1437 17 1438
mp 1307 1439 917
= 114 99
= 200 114
= 543 1
+ 99 17
+ 114 99
= 1445 1
= 1 200
refl 114
law 1448
subst 1447 114 8 917 1449
+ 1 99
= 1451 18
= 1 114
+ 544 1
= 1454 1187
imp 1455 76
all 1456
imp 1457 76
+ 1192 543
= 17 1459
imp 1460 76
all 1461
imp 1462 76
imp 1463 76
imp 1458 1464
imp 1465 76
imp 1466 76
imp 1185 1467
imp 1468 76
imp 1469 76
imp 349 1470
imp 1471 76
imp 1472 76
imp 332 1473
imp 1474 76
imp 1475 76
all 1476
imp 1477 76
imp 1478 76
all 1479
imp 1480 76
+ 492 1
= 1482 1358
imp 1483 76
all 1484
imp 1485 76
+ 1363 491
= 17 1487
imp 1488 76
all 1489
imp 1490 76
imp 1491 76
imp 1486 1492
imp 1493 76
imp 1494 76
imp 1356 1495
imp 1496 76
imp 1497 76
imp 349 1498
imp 1499 76
imp 1500 76
imp 332 1501
imp 1502 76
imp 1503 76
all 1504
imp 1505 76
imp 1506 76
all 1507
imp 1508 76
= 395 1358
imp 1510 76
all 1511
imp 1512 76
+ 1363 99
= 17 1514
imp 1515 76
all 1516
imp 1517 76
imp 1518 76
imp 1513 1519
imp 1520 76
imp 1521 76
imp 1356 1522
imp 1523 76
imp 1524 76
imp 349 1525
imp 1526 76
imp 1527 76
imp 332 1528
imp 1529 76
imp 1530 76
all 1531
imp 1532 76
imp 1533 76
all 1534
imp 1535 76
= 114 1
imp 1536 1537
imp 1509 1538
v n14
= 351 1540
imp 1541 76
all 1542
imp 1543 76
imp 1544 390
all 1545
all 1546
all 1547
* 1122 5
s 1549
= 199 1550
imp 1551 76
all 1552
imp 1553 76
* 1 1550
+ 1555 114
= 17 1556
imp 1557 76
all 1558
imp 1559 76
imp 1560 76
imp 1554 1561
imp 1562 76
imp 1563 76
imp 1548 1564
imp 1565 76
imp 1566 76
imp 349 1567
imp 1568 76
imp 1569 76
imp 332 1570
imp 1571 76
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
all 1576
imp 1577 76
= 395 1550
imp 1579 76
all 1580
imp 1581 76
+ 1555 99
= 17 1583
imp 1584 76
all 1585
imp 1586 76
imp 1587 76
imp 1582 1588
imp 1589 76
imp 1590 76
imp 1548 1591
imp 1592 76
imp 1593 76
imp 349 1594
imp 1595 76
imp 1596 76
imp 332 1597
imp 1598 76
imp 1599 76
all 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
imp 1605 91
imp 1578 1606
all 1607
all 1608
s 1540
= 351 1610
imp 1611 76
all 1612
imp 1613 76
imp 1614 390
all 1615
all 1616
all 1617
* 1308 5
s 1619
= 199 1620
imp 1621 76
all 1622
imp 1623 76
* 1 1620
+ 1625 114
= 17 1626
imp 1627 76
all 1628
imp 1629 76
imp 1630 76
imp 1624 1631
imp 1632 76
imp 1633 76
imp 1618 1634
imp 1635 76
imp 1636 76
imp 349 1637
imp 1638 76
imp 1639 76
imp 332 1640
imp 1641 76
imp 1642 76
all 1643
imp 1644 76
imp 1645 76
all 1646
imp 1647 76
= 395 1620
imp 1649 76
all 1650
imp 1651 76
+ 1625 99
= 17 1653
imp 1654 76
all 1655
imp 1656 76
imp 1657 76
imp 1652 1658
imp 1659 76
imp 1660 76
imp 1618 1661
imp 1662 76
imp 1663 76
imp 349 1664
imp 1665 76
imp 1666 76
imp 332 1667
imp 1668 76
imp 1669 76
all 1670
imp 1671 76
imp 1672 76
all 1673
imp 1674 76
imp 1675 91
imp 1648 1676
all 1677
all 1678
imp 1679 76
imp 1609 1680
mp 1609 917 917
intro 1682
intro 1683
mp 1681 917 1684
intro 1685
dne 1686
spec 1608 99 1687
spec 1539 5 1688
mp 1481 1689 917
mp 1215 1690 917
refl 99
law 1692
subst 1453 99 5 1691 1693
= 25 18
= 1 99
= 1276 1226
imp 1697 76
all 1698
imp 1699 76
+ 1231 200
= 17 1701
imp 1702 76
all 1703
imp 1704 76
imp 1705 76
imp 1700 1706
imp 1707 76
imp 1708 76
imp 1224 1709
imp 1710 76
imp 1711 76
imp 349 1712
imp 1713 76
imp 1714 76
imp 332 1715
imp 1716 76
imp 1717 76
all 1718
imp 1719 76
imp 1720 76
all 1721
imp 1722 76
= 1454 1397
imp 1724 76
all 1725
imp 1726 76
+ 1402 543
= 17 1728
imp 1729 76
all 1730
imp 1731 76
imp 1732 76
imp 1727 1733
imp 1734 76
imp 1735 76
imp 1395 1736
imp 1737 76
imp 1738 76
imp 349 1739
imp 1740 76
imp 1741 76
imp 332 1742
imp 1743 76
imp 1744 76
all 1745
imp 1746 76
imp 1747 76
all 1748
imp 1749 76
= 99 1
imp 1425 1751
imp 1750 1752
mp 1679 917 917
intro 1754
intro 1755
mp 1681 917 1756
intro 1757
dne 1758
spec 1678 17 1759
spec 1753 1 1760
mp 1723 1761 917
mp 1254 1762 917
refl 17
law 1764
subst 1696 17 1 1763 1765
refl 8
law 1767
subst 1695 1 17 1766 1768
subst 1452 5 99 1694 1769
subst 1446 8 114 1450 1770
subst 1443 1444 114 1771 917
intro 1772
mp 1255 917 917
intro 1774
intro 1775
mp 1257 917 1776
intro 1777
dne 1778
mp 1255 1773 1779
intro 1780
mp 1254 917 917
intro 1782
intro 1783
mp 1257 917 1784
intro 1785
dne 1786
mp 1254 1781 1787
intro 1788
mp 1258 917 917
intro 1790
intro 1791
mp 1260 917 1792
intro 1793
dne 1794
mp 1258 1789 1795
intro 1796
mp 1215 917 917
intro 1798
intro 1799
mp 1260 917 1800
intro 1801
dne 1802
mp 1215 1797 1803
intro 1804
mp 1261 1805 917
mp 1442 917 1806
intro 1807
gen 1808
mp 1263 917 1809
intro 1810
dne 1811
mp 1441 917 1812
intro 1813
gen 1814
mp 1266 1440 1815
intro 1816
dne 1817
intro 1818
mp 1031 917 917
intro 1820
intro 1821
mp 1033 917 1822
intro 1823
dne 1824
mp 1031 1819 1825
intro 1826
mp 1030 917 917
intro 1828
intro 1829
mp 1033 917 1830
intro 1831
dne 1832
mp 1030 1827 1833
intro 1834
mp 1034 917 917
intro 1836
intro 1837
mp 1036 917 1838
intro 1839
dne 1840
mp 1034 1835 1841
intro 1842
mp 991 917 917
intro 1844
intro 1845
mp 1036 917 1846
intro 1847
dne 1848
mp 991 1843 1849
intro 1850
mp 1037 1851 917
mp 1176 917 1852
intro 1853
gen 1854
mp 1039 917 1855
intro 1856
dne 1857
mp 37 917 1858
intro 1859
gen 1860
mp 1042 1175 1861
intro 1862
dne 1863
intro 1864
intro 1865
gen 1866
gen 1867
mp 845 952 1868
intro 1869
intro 1870
gen 1871
mp 850 945 1872
intro 1873
imp 1042 76
imp 1160 1256
imp 1876 76
imp 1877 76
imp 1121 1878
imp 1879 76
imp 1880 76
all 1881
imp 1882 76
imp 1883 76
all 1884
imp 1885 76
* 201 17
s 1887
= 7 1888
imp 1889 76
all 1890
imp 1891 76
* 1 1888
+ 1893 5
= 99 1894
imp 1895 76
all 1896
imp 1897 76
imp 1898 76
imp 1892 1899
imp 1900 76
imp 1901 76
all 1902
= 200 260
imp 1904 76
all 1905
imp 1906 76
imp 1907 76
imp 258 1908
imp 1909 76
imp 1910 76
all 1911
imp 1912 76
all 1913
spec 489 5 917
spec 1914 1 1915
spec 487 99 1916
= 200 8
imp 1918 76
imp 1254 1919
imp 1920 76
imp 1921 76
imp 1215 1922
imp 1923 76
imp 1924 76
all 1925
imp 1926 76
imp 1927 76
all 1928
imp 1929 76
* 584 99
s 1931
= 7 1932
imp 1933 76
all 1934
imp 1935 76
* 1 1932
+ 1937 5
= 114 1938
imp 1939 76
all 1940
imp 1941 76
imp 1942 76
imp 1936 1943
imp 1944 76
imp 1945 76
all 1946
* 146 114
s 1948
= 7 1949
imp 1950 76
all 1951
imp 1952 76
* 1 1949
+ 1954 5
= 200 1955
imp 1956 76
all 1957
imp 1958 76
imp 1959 76
imp 1953 1960
imp 1961 76
imp 1962 76
all 1963
imp 1964 76
= 543 260
imp 1966 76
all 1967
imp 1968 76
imp 1969 76
imp 258 1970
imp 1971 76
imp 1972 76
all 1973
imp 1974 76
all 1975
spec 489 17 917
spec 1976 5 1977
spec 1965 198 1978
= 543 8
imp 1980 76
imp 1425 1981
imp 1982 76
imp 1983 76
imp 1386 1984
imp 1985 76
imp 1986 76
all 1987
imp 1988 76
imp 1989 76
all 1990
imp 1991 76
= 1276 1187
imp 1993 76
all 1994
imp 1995 76
+ 1192 200
= 17 1997
imp 1998 76
all 1999
imp 2000 76
imp 2001 76
imp 1996 2002
imp 2003 76
imp 2004 76
imp 1185 2005
imp 2006 76
imp 2007 76
imp 349 2008
imp 2009 76
imp 2010 76
imp 332 2011
imp 2012 76
imp 2013 76
all 2014
imp 2015 76
imp 2016 76
all 2017
imp 2018 76
= 200 25
imp 2020 76
imp 1254 2021
imp 2022 76
imp 2023 76
imp 2019 2024
imp 2025 76
imp 2026 76
all 2027
imp 2028 76
spec 1990 5 917
spec 2027 1 917
= 200 325
imp 2032 76
all 2033
imp 2034 76
imp 2035 76
imp 323 2036
imp 2037 76
= 200 342
imp 2039 76
all 2040
imp 2041 76
imp 2042 76
imp 340 2043
imp 2044 76
= 631 289
imp 2046 76
all 2047
imp 2048 76
imp 2049 76
imp 287 2050
imp 2051 76
= 631 363
imp 2053 76
all 2054
imp 2055 76
imp 2056 76
imp 361 2057
imp 2058 76
= 631 381
imp 2060 76
all 2061
imp 2062 76
imp 2063 76
imp 379 2064
imp 2065 76
imp 2059 2066
imp 2052 2067
imp 957 2068
all 2069
all 2070
all 2071
= 395 963
imp 2073 76
all 2074
imp 2075 76
+ 968 99
= 200 2077
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
imp 2076 2082
imp 2083 76
imp 2084 76
imp 2072 2085
imp 2086 76
imp 2087 76
imp 2045 2088
imp 2089 76
imp 2090 76
imp 2038 2091
imp 2092 76
imp 2093 76
all 2094
imp 2095 76
spec 1119 99 917
* 316 99
s 2098
= 317 2099
imp 2100 76
all 2101
imp 2102 76
* 1 2099
+ 2104 0
= 114 2105
imp 2106 76
all 2107
imp 2108 76
imp 2109 76
imp 2103 2110
imp 2111 76
* 333 99
s 2113
= 334 2114
imp 2115 76
all 2116
imp 2117 76
* 1 2114
+ 2119 316
= 114 2120
imp 2121 76
all 2122
imp 2123 76
imp 2124 76
imp 2118 2125
imp 2126 76
* 221 543
s 2128
= 147 2129
imp 2130 76
all 2131
imp 2132 76
* 1 2129
+ 2134 17
= 491 2135
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
imp 2133 2140
imp 2141 76
* 350 543
s 2143
= 7 2144
imp 2145 76
all 2146
imp 2147 76
* 1 2144
+ 2149 5
= 491 2150
imp 2151 76
all 2152
imp 2153 76
imp 2154 76
imp 2148 2155
imp 2156 76
* 373 543
s 2158
= 372 2159
imp 2160 76
all 2161
imp 2162 76
* 1 2159
+ 2164 18
= 491 2165
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
imp 2163 2170
imp 2171 76
imp 2157 2172
imp 2142 2173
imp 538 2174
all 2175
all 2176
all 2177
* 544 99
s 2179
= 147 2180
imp 2181 76
all 2182
imp 2183 76
* 1 2180
+ 2185 17
= 114 2186
imp 2187 76
all 2188
imp 2189 76
imp 2190 76
imp 2184 2191
imp 2192 76
imp 2193 76
imp 2178 2194
imp 2195 76
imp 2196 76
imp 2127 2197
imp 2198 76
imp 2199 76
imp 2112 2200
imp 2201 76
spec 2094 17 917
mp 2112 917 917
mp 2127 917 917
+ 502 1
= 2206 1267
imp 2207 76
all 2208
imp 2209 76
* 198 491
s 2211
= 395 2212
imp 2213 76
all 2214
imp 2215 76
* 1 2212
+ 2217 99
= 631 2218
imp 2219 76
all 2220
imp 2221 76
imp 2222 76
imp 2216 2223
imp 2224 76
* 502 491
s 2226
= 7 2227
imp 2228 76
all 2229
imp 2230 76
* 1 2227
+ 2232 5
= 631 2233
imp 2234 76
all 2235
imp 2236 76
imp 2237 76
imp 2231 2238
imp 2239 76
s 122
+ 2241 1
* 503 491
s 2243
= 2242 2244
imp 2245 76
all 2246
imp 2247 76
* 1 2244
+ 2249 122
= 631 2250
imp 2251 76
all 2252
imp 2253 76
imp 2254 76
imp 2248 2255
imp 2256 76
imp 2240 2257
imp 2225 2258
imp 2210 2259
+ 710 1
= 2261 1308
imp 2262 76
all 2263
imp 2264 76
* 201 631
s 2266
= 147 2267
imp 2268 76
all 2269
imp 2270 76
* 1 2267
+ 2272 17
= 534 2273
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
imp 2271 2278
imp 2279 76
* 710 631
s 2281
= 7 2282
imp 2283 76
all 2284
imp 2285 76
* 1 2282
+ 2287 5
= 534 2288
imp 2289 76
all 2290
imp 2291 76
imp 2292 76
imp 2286 2293
imp 2294 76
* 784 631
s 2296
= 372 2297
imp 2298 76
all 2299
imp 2300 76
* 1 2297
+ 2302 18
= 534 2303
imp 2304 76
all 2305
imp 2306 76
imp 2307 76
imp 2301 2308
imp 2309 76
imp 2295 2310
imp 2280 2311
imp 2265 2312
all 2313
s 1216
= 351 2315
imp 2316 76
all 2317
imp 2318 76
* 221 534
s 2320
= 147 2321
imp 2322 76
all 2323
imp 2324 76
* 1 2321
+ 2326 17
= 953 2327
imp 2328 76
all 2329
imp 2330 76
imp 2331 76
imp 2325 2332
imp 2333 76
* 350 534
s 2335
= 7 2336
imp 2337 76
all 2338
imp 2339 76
* 1 2336
+ 2341 5
= 953 2342
imp 2343 76
all 2344
imp 2345 76
imp 2346 76
imp 2340 2347
imp 2348 76
* 373 534
s 2350
= 372 2351
imp 2352 76
all 2353
imp 2354 76
* 1 2351
+ 2356 18
= 953 2357
imp 2358 76
all 2359
imp 2360 76
imp 2361 76
imp 2355 2362
imp 2363 76
imp 2349 2364
imp 2334 2365
imp 2319 2366
all 2367
all 2368
spec 2369 17 917
spec 2314 5 2370
spec 2260 1 2371
+ 534 1
= 2373 1043
imp 2374 76
all 2375
imp 2376 76
= 2206 953
imp 2378 76
all 2379
imp 2380 76
+ 953 1
= 2382 5
imp 2383 76
all 2384
imp 2385 76
= 2206 5
imp 2387 76
all 2388
imp 2389 76
imp 2386 2390
imp 2381 2391
= 2261 17
imp 2393 76
all 2394
imp 2395 76
= 2261 5
imp 2397 76
all 2398
imp 2399 76
imp 95 2400
imp 2396 2401
all 2402
s 146
spec 112 2404 917
spec 2403 631 2405
spec 2392 775 2406
mp 538 2407 917
+ 575 1
= 2409 1043
imp 2410 76
all 2411
imp 2412 76
= 2373 575
imp 2414 76
all 2415
imp 2416 76
= 2382 992
imp 2418 76
all 2419
imp 2420 76
+ 992 1
= 2422 5
imp 2423 76
all 2424
imp 2425 76
imp 2426 2386
imp 2421 2427
+ 1083 1
= 2429 17
imp 2430 76
all 2431
imp 2432 76
= 2429 5
imp 2434 76
all 2435
imp 2436 76
imp 95 2437
imp 2433 2438
all 2439
spec 112 631 917
spec 2440 701 2441
spec 2428 775 2442
spec 89 631 917
mp 2417 2443 2444
= 2409 575
imp 2446 76
all 2447
imp 2448 76
= 2422 992
imp 2450 76
all 2451
imp 2452 76
imp 2426 2426
imp 2453 2454
+ 1122 1
= 2456 17
imp 2457 76
all 2458
imp 2459 76
= 2456 5
imp 2461 76
all 2462
imp 2463 76
imp 95 2464
imp 2460 2465
all 2466
spec 112 701 917
spec 2467 701 2468
spec 2455 775 2469
spec 79 701 917
mp 2449 2470 2471
spec 89 701 917
mp 2413 2472 2473
mp 2413 2445 2474
mp 2377 2408 2475
mp 1047 2372 2476
mp 2142 2477 917
mp 2157 2478 917
intro 2479
intro 2480
intro 2481
gen 2482
gen 2483
gen 2484
mp 2178 917 2485
mp 2193 2486 917
intro 2487
mp 2196 2205 2488
intro 2489
mp 2199 2204 2490
intro 2491
mp 2202 2203 2492
intro 2493
mp 2096 2097 2494
intro 2495
mp 1121 917 2496
imp 996 2068
all 2498
all 2499
all 2500
= 147 1002
imp 2502 76
all 2503
imp 2504 76
+ 1007 17
= 200 2506
imp 2507 76
all 2508
imp 2509 76
imp 2510 76
imp 2505 2511
imp 2512 76
imp 2513 76
imp 2501 2514
imp 2515 76
imp 2516 76
imp 2045 2517
imp 2518 76
imp 2519 76
imp 2038 2520
imp 2521 76
imp 2522 76
all 2523
imp 2524 76
spec 1158 99 917
imp 579 2174
all 2527
all 2528
all 2529
imp 2530 1946
imp 2531 76
imp 2532 76
imp 2127 2533
imp 2534 76
imp 2535 76
imp 2112 2536
imp 2537 76
spec 2523 17 917
= 2206 992
imp 2540 76
all 2541
imp 2542 76
imp 2426 2390
imp 2543 2544
spec 2403 701 2405
spec 2545 775 2546
mp 579 2547 917
mp 2413 2548 2473
mp 1047 2372 2549
mp 2142 2550 917
mp 2157 2551 917
intro 2552
intro 2553
intro 2554
gen 2555
gen 2556
gen 2557
mp 2530 917 2558
mp 1945 2559 917
intro 2560
mp 2532 2205 2561
intro 2562
mp 2535 2204 2563
intro 2564
mp 2538 2539 2565
intro 2566
mp 2525 2526 2567
intro 2568
mp 1160 917 2569
* 1052 99
s 2571
= 372 2572
imp 2573 76
all 2574
imp 2575 76
* 1 2572
+ 2577 18
= 114 2578
imp 2579 76
all 2580
imp 2581 76
imp 2582 76
imp 2576 2583
imp 2584 76
= 1276 2572
imp 2586 76
all 2587
imp 2588 76
+ 2577 200
= 114 2590
imp 2591 76
all 2592
imp 2593 76
imp 2594 76
imp 2589 2595
imp 2596 76
* 1277 114
s 2598
= 1454 2599
imp 2600 76
all 2601
imp 2602 76
* 1 2599
+ 2604 543
= 200 2605
imp 2606 76
all 2607
imp 2608 76
imp 2609 76
imp 2603 2610
imp 2611 76
= 7 2599
imp 2613 76
all 2614
imp 2615 76
+ 2604 5
= 200 2617
imp 2618 76
all 2619
imp 2620 76
imp 2621 76
imp 2616 2622
imp 2623 76
= 200 1
imp 2624 2625
imp 2612 2626
* 1317 200
s 2628
= 147 2629
imp 2630 76
all 2631
imp 2632 76
* 1 2629
+ 2634 17
= 543 2635
imp 2636 76
all 2637
imp 2638 76
imp 2639 76
imp 2633 2640
imp 2641 76
= 7 2629
imp 2643 76
all 2644
imp 2645 76
+ 2634 5
= 543 2647
imp 2648 76
all 2649
imp 2650 76
imp 2651 76
imp 2646 2652
imp 2653 76
imp 2654 91
imp 2642 2655
all 2656
= 7 2129
imp 2658 76
all 2659
imp 2660 76
+ 2134 5
= 491 2662
imp 2663 76
all 2664
imp 2665 76
imp 2666 76
imp 2661 2667
imp 2668 76
imp 2669 91
imp 2142 2670
all 2671
all 2672
= 631 301
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
imp 300 2678
imp 2679 76
imp 2680 91
imp 2052 2681
all 2682
all 2683
all 2684
spec 314 99 917
spec 2685 17 2686
spec 2673 710 2687
spec 2657 114 2688
spec 2627 8 2689
mp 2597 2690 917
+ 584 1
= 2692 584
imp 2693 76
all 2694
imp 2695 76
+ 493 1
= 2697 493
imp 2698 76
all 2699
imp 2700 76
* 492 114
s 2702
= 395 2703
imp 2704 76
all 2705
imp 2706 76
* 1 2703
+ 2708 99
= 200 2709
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
imp 2707 2714
imp 2715 76
* 493 114
s 2717
= 7 2718
imp 2719 76
all 2720
imp 2721 76
* 1 2718
+ 2723 5
= 200 2724
imp 2725 76
all 2726
imp 2727 76
imp 2728 76
imp 2722 2729
imp 2730 76
= 2242 2599
imp 2732 76
all 2733
imp 2734 76
+ 2604 122
= 200 2736
imp 2737 76
all 2738
imp 2739 76
imp 2740 76
imp 2735 2741
imp 2742 76
imp 2731 2743
imp 2716 2744
imp 2701 2745
+ 775 1
= 2747 775
imp 2748 76
all 2749
imp 2750 76
* 701 200
s 2752
= 147 2753
imp 2754 76
all 2755
imp 2756 76
* 1 2753
+ 2758 17
= 543 2759
imp 2760 76
all 2761
imp 2762 76
imp 2763 76
imp 2757 2764
imp 2765 76
* 775 200
s 2767
= 7 2768
imp 2769 76
all 2770
imp 2771 76
* 1 2768
+ 2773 5
= 543 2774
imp 2775 76
all 2776
imp 2777 76
imp 2778 76
imp 2772 2779
imp 2780 76
= 372 2629
imp 2782 76
all 2783
imp 2784 76
+ 2634 18
= 543 2786
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
imp 2785 2791
imp 2792 76
imp 2781 2793
imp 2766 2794
imp 2751 2795
all 2796
imp 1047 2174
all 2798
all 2799
spec 2800 200 917
spec 2797 5 2801
spec 2746 1 2802
spec 79 710 917
mp 2696 2803 2804
mp 2193 2805 917
mp 1945 2806 917
mp 2585 2691 2807
mp 1255 2570 2808
intro 2809
mp 1877 2497 2810
intro 2811
mp 1880 2031 2812
intro 2813
mp 2029 2030 2814
intro 2815
mp 1992 917 2816
intro 2817
gen 2818
mp 1947 1979 2819
intro 2820
dne 2821
mp 1930 917 2822
intro 2823
gen 2824
mp 1903 1917 2825
intro 2826
dne 2827
intro 2828
mp 518 917 917
intro 2830
intro 2831
mp 520 917 2832
intro 2833
dne 2834
mp 518 2829 2835
intro 2836
mp 501 917 917
intro 2838
intro 2839
mp 520 917 2840
intro 2841
dne 2842
mp 501 2837 2843
intro 2844
mp 521 917 917
intro 2846
intro 2847
mp 523 917 2848
intro 2849
dne 2850
mp 521 2845 2851
intro 2852
mp 349 917 917
intro 2854
intro 2855
mp 523 917 2856
intro 2857
dne 2858
mp 349 2853 2859
intro 2860
mp 524 917 917
intro 2862
intro 2863
mp 526 917 2864
intro 2865
dne 2866
mp 524 2861 2867
intro 2868
mp 332 917 917
intro 2870
intro 2871
mp 526 917 2872
intro 2873
dne 2874
mp 332 2869 2875
intro 2876
mp 527 2877 917
mp 1886 917 2878
intro 2879
gen 2880
mp 529 917 2881
intro 2882
dne 2883
mp 1875 917 2884
intro 2885
gen 2886
mp 532 917 2887
intro 2888
dne 2889
intro 2890
gen 2891
gen 2892
mp 630 1874 2893
intro 2894
imp 276 76
all 2896
* 283 1
+ 2898 5
= 2899 17
imp 2900 76
all 2901
imp 2902 76
imp 2903 76
imp 300 2904
imp 2905 76
imp 2906 76
all 2907
imp 2908 76
* 163 5
spec 478 2910 917
spec 2909 17 2911
imp 308 76
all 2913
imp 2914 76
spec 2913 1 917
= 2899 200
imp 2917 76
all 2918
imp 2919 76
imp 2920 76
imp 300 2921
imp 2922 76
imp 2923 308
* 146 200
s 2925
= 7 2926
imp 2927 76
all 2928
imp 2929 76
* 2926 1
+ 2931 5
= 2932 543
imp 2933 76
all 2934
imp 2935 76
imp 2936 76
imp 2930 2937
imp 2938 76
* 1 2926
+ 2940 5
= 543 2941
imp 2942 76
all 2943
imp 2944 76
imp 2945 76
imp 2930 2946
imp 2947 76
imp 2939 2948
all 2949
= 269 491
imp 2951 76
all 2952
imp 2953 76
imp 2954 76
imp 258 2955
imp 2956 76
= 491 260
imp 2958 76
all 2959
imp 2960 76
imp 2961 76
imp 258 2962
imp 2963 76
imp 2957 2964
all 2965
all 2966
spec 483 99 917
spec 2967 17 2968
spec 2950 5 2969
spec 2924 1 2970
mp 276 2971 917
mp 267 2916 2972
intro 2973
mp 2915 917 2974
intro 2975
gen 2976
mp 2897 2912 2977
intro 2978
dne 2979
gen 2980
gen 2981
gen 2982
mp 490 2895 2983
intro 2984
mp 258 917 917
intro 2986
intro 2987
mp 275 917 2988
intro 2989
dne 2990
mp 258 917 2991
mp 273 917 917
intro 2993
intro 2994
mp 275 917 2995
intro 2996
dne 2997
spec 291 1 917
* 283 5
+ 3000 17
= 3001 42
= 2898 288
spec 59 254 917
spec 3003 1 3004
refl 269
law 3006
subst 3002 268 259 3005 3007
= 1 3001
subst 3009 269 114 917 3007
subst 2625 269 260 3008 3010
mp 261 2999 3011
intro 3012
mp 293 917 3013
intro 3014
gen 3015
mp 272 2998 3016
intro 3017
dne 3018
mp 264 2992 3019
intro 3020
intro 3021
gen 3022
gen 3023
gen 3024
gen 3025
mp 484 2985 3026
intro 3027
= 239 146
imp 3029 76
all 3030
imp 3031 76
imp 3032 76
imp 238 3033
imp 3034 76
imp 3035 76
all 3036
imp 3037 76
imp 477 3038
all 3039
= 7 146
imp 3041 76
all 3042
imp 3043 76
* 146 1
+ 3045 5
= 3046 0
imp 3047 76
all 3048
imp 3049 76
imp 3050 76
imp 3044 3051
imp 3052 76
imp 3053 76
all 3054
imp 3055 76
ind 477
+ 51 0
= 3058 0
imp 3059 76
all 3060
imp 3061 76
imp 3062 76
imp 466 3063
imp 3064 76
spec 3054 0 917
spec 466 1 917
mp 466 917 3067
* 163 0
+ 3069 0
= 3070 0
spec 3060 0 917
* 6 0
+ 3073 0
= 3074 1
mul0 163
law 3076
add0 3069
law 3078
subst 3075 3069 0 3077 3079
mp 3071 3072 3080
intro 3081
mp 3062 3068 3082
intro 3083
mp 3065 3066 3084
intro 3085
mp 3056 3057 3086
= 7 198
imp 3088 76
all 3089
imp 3090 76
+ 209 5
= 3092 221
imp 3093 76
all 3094
imp 3095 76
imp 3096 76
imp 3091 3097
imp 3098 76
imp 3099 76
all 3100
imp 3101 76
mp 471 917 917
intro 3103
intro 3104
mp 473 917 3105
intro 3106
dne 3107
= 7 201
imp 3109 76
all 3110
imp 3111 76
* 201 1
+ 3113 5
= 3114 198
imp 3115 76
all 3116
imp 3117 76
imp 3118 76
imp 3112 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
= 6 221
imp 3125 76
+ 2404 1
= 3127 198
imp 3128 76
all 3129
imp 3130 76
+ 209 146
= 3132 221
imp 3133 76
all 3134
imp 3135 76
imp 3136 76
imp 3131 3137
imp 3138 76
spec 3122 6 917
= 147 198
imp 3141 76
all 3142
imp 3143 76
= 395 5
imp 3145 76
all 3146
imp 3147 76
= 146 1
imp 3149 76
= 351 5
imp 3151 76
all 3152
imp 3153 76
imp 3150 3154
imp 3148 3155
spec 185 6 917
spec 3156 221 3157
mp 3144 3158 917
mp 3126 3159 917
mp 3131 917 3160
+ 226 6
= 3162 146
spec 3134 1 917
+ 206 146
= 3165 1
s 239
+ 206 17
s 3168
= 3169 163
refl 3167
law 3171
subst 3170 239 17 917 3172
addS 226 5
law 3174
subst 3166 3167 146 3173 3175
mp 3163 3164 3176
intro 3177
mp 3136 3161 3178
intro 3179
mp 3139 3140 3180
intro 3181
mp 3124 917 3182
intro 3183
= 317 198
imp 3185 76
all 3186
imp 3187 76
+ 209 0
= 3189 221
imp 3190 76
all 3191
imp 3192 76
imp 3193 76
imp 3188 3194
imp 3195 76
spec 3122 0 917
spec 466 99 917
mp 3188 917 3198
* 221 163
+ 3200 0
= 3201 146
spec 3191 163 917
* 198 6
+ 3204 0
= 3205 1
+ 226 221
+ 206 198
= 3208 1
+ 57 1
+ 57 146
= 3210 3211
= 1 198
= 1 146
refl 6
law 3215
subst 3214 6 221 917 3216
refl 221
law 3218
subst 3213 221 6 3217 3219
+ 51 6
refl 3221
law 3222
subst 3212 6 221 3220 3223
subst 3209 3162 146 3176 3224
mulS 221 1
law 3226
add0 3200
law 3228
subst 3206 3200 3207 3227 3229
subst 3206 3207 146 3225 3230
mp 3202 3203 3231
intro 3232
mp 3193 3199 3233
intro 3234
mp 3196 3197 3235
intro 3236
mp 3124 917 3237
intro 3238
mp 3126 3184 3239
intro 3240
dne 3241
mp 3124 917 3242
intro 3243
gen 3244
mp 470 3108 3245
intro 3246
dne 3247
intro 3248
mp 238 917 917
intro 3250
intro 3251
mp 473 917 3252
intro 3253
dne 3254
mp 238 3249 3255
mp 3102 917 3256
intro 3257
gen 3258
mp 476 917 3259
intro 3260
dne 3261
intro 3262
gen 3263
mp 3040 3087 3264
gen 3265
mp 479 3028 3266
intro 3267
imp 84 466
spec 153 0 917
spec 3269 1 3270
spec 84 1 917
mp 84 3271 3272
gen 3273
mp 467 3268 3274
intro 3275
= 5 316
= 17 316
* 333 17
s 3279
= 199 3280
imp 3281 76
all 3282
imp 3283 76
* 1 3280
+ 3285 114
= 99 3286
imp 3287 76
all 3288
imp 3289 76
imp 3290 76
imp 3284 3291
imp 3292 76
= 7 3280
imp 3294 76
all 3295
imp 3296 76
+ 3285 5
= 99 3298
imp 3299 76
all 3300
imp 3301 76
imp 3302 76
imp 3297 3303
imp 3304 76
imp 3305 1751
imp 3293 3306
= 147 2114
imp 3308 76
all 3309
imp 3310 76
+ 2119 17
= 114 3312
imp 3313 76
all 3314
imp 3315 76
imp 3316 76
imp 3311 3317
imp 3318 76
= 7 2114
imp 3320 76
all 3321
imp 3322 76
+ 2119 5
= 114 3324
imp 3325 76
all 3326
imp 3327 76
imp 3328 76
imp 3323 3329
imp 3330 76
imp 3331 91
imp 3319 3332
all 3333
= 543 289
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
imp 287 3339
imp 3340 76
= 543 301
imp 3342 76
all 3343
imp 3344 76
imp 3345 76
imp 300 3346
imp 3347 76
imp 3348 91
imp 3341 3349
all 3350
all 3351
all 3352
spec 314 5 917
spec 3353 1 3354
spec 312 316 3355
spec 3334 17 3356
spec 3307 316 3357
mp 444 3358 917
mp 349 3359 917
intro 3360
mp 444 917 917
intro 3362
intro 3363
mp 446 917 3364
intro 3365
dne 3366
mp 444 3361 3367
intro 3368
mp 432 917 917
intro 3370
intro 3371
mp 446 917 3372
intro 3373
dne 3374
mp 432 3369 3375
intro 3376
mp 447 917 917
intro 3378
intro 3379
mp 449 917 3380
intro 3381
dne 3382
mp 447 3377 3383
intro 3384
mp 449 917 2856
intro 3386
dne 3387
mp 349 3385 3388
intro 3389
mp 450 917 917
intro 3391
intro 3392
mp 452 917 3393
intro 3394
dne 3395
mp 450 3390 3396
intro 3397
mp 452 917 2872
intro 3399
dne 3400
mp 332 3398 3401
intro 3402
mp 453 3403 917
mp 3278 917 3404
intro 3405
gen 3406
mp 455 917 3407
intro 3408
dne 3409
mp 3277 917 3410
intro 3411
gen 3412
mp 458 917 3413
intro 3414
dne 3415
intro 3416
gen 3417
mp 462 3276 3418
intro 3419
= 5 0
= 17 0
* 316 17
s 3423
= 199 3424
imp 3425 76
all 3426
imp 3427 76
* 1 3424
+ 3429 114
= 99 3430
imp 3431 76
all 3432
imp 3433 76
imp 3434 76
imp 3428 3435
imp 3436 76
= 7 3424
imp 3438 76
all 3439
imp 3440 76
+ 3429 5
= 99 3442
imp 3443 76
all 3444
imp 3445 76
imp 3446 76
imp 3441 3447
imp 3448 76
imp 3449 1751
imp 3437 3450
= 147 2099
imp 3452 76
all 3453
imp 3454 76
+ 2104 17
= 114 3456
imp 3457 76
all 3458
imp 3459 76
imp 3460 76
imp 3455 3461
imp 3462 76
= 7 2099
imp 3464 76
all 3465
imp 3466 76
+ 2104 5
= 114 3468
imp 3469 76
all 3470
imp 3471 76
imp 3472 76
imp 3467 3473
imp 3474 76
imp 3475 91
imp 3463 3476
all 3477
spec 312 0 3355
spec 3478 17 3479
spec 3451 0 3480
mp 407 3481 917
mp 332 3482 917
intro 3483
mp 407 917 917
intro 3485
intro 3486
mp 409 917 3487
intro 3488
dne 3489
mp 407 3484 3490
intro 3491
mp 394 917 917
intro 3493
intro 3494
mp 409 917 3495
intro 3496
dne 3497
mp 394 3492 3498
intro 3499
mp 410 917 917
intro 3501
intro 3502
mp 412 917 3503
intro 3504
dne 3505
mp 410 3500 3506
intro 3507
mp 412 917 2856
intro 3509
dne 3510
mp 349 3508 3511
intro 3512
mp 413 917 917
intro 3514
intro 3515
mp 415 917 3516
intro 3517
dne 3518
mp 413 3513 3519
intro 3520
mp 415 917 2872
intro 3522
dne 3523
mp 332 3521 3524
intro 3525
mp 416 3526 917
mp 3422 917 3527
intro 3528
gen 3529
mp 418 917 3530
intro 3531
dne 3532
mp 3421 917 3533
intro 3534
gen 3535
mp 421 917 3536
intro 3537
dne 3538
intro 3539
gen 3540
mp 424 3420 3541
intro 3542
+ 2898 17
= 3544 200
imp 3545 76
all 3546
imp 3547 76
imp 3548 76
imp 287 3549
imp 3550 76
* 198 200
s 3552
= 395 3553
imp 3554 76
all 3555
imp 3556 76
* 3553 1
+ 3558 99
= 3559 543
imp 3560 76
all 3561
imp 3562 76
imp 3563 76
imp 3557 3564
imp 3565 76
= 7 3553
imp 3567 76
all 3568
imp 3569 76
+ 3558 5
= 3571 543
imp 3572 76
all 3573
imp 3574 76
imp 3575 76
imp 3570 3576
imp 3577 76
imp 3578 918
imp 3566 3579
* 201 543
s 3581
= 147 3582
imp 3583 76
all 3584
imp 3585 76
* 3582 1
+ 3587 17
= 3588 491
imp 3589 76
all 3590
imp 3591 76
imp 3592 76
imp 3586 3593
imp 3594 76
= 7 3582
imp 3596 76
all 3597
imp 3598 76
+ 3587 5
= 3600 491
imp 3601 76
all 3602
imp 3603 76
imp 3604 76
imp 3599 3605
imp 3606 76
imp 3607 91
imp 3595 3608
all 3609
= 227 631
imp 3611 76
all 3612
imp 3613 76
imp 3614 76
imp 225 3615
imp 3616 76
= 239 631
imp 3618 76
all 3619
imp 3620 76
imp 3621 76
imp 238 3622
imp 3623 76
imp 3624 91
imp 3617 3625
all 3626
all 3627
spec 251 114 917
spec 3628 253 3629
spec 3610 5 3630
spec 3580 1 3631
* 1 3553
+ 3633 5
= 543 3634
imp 3635 76
all 3636
imp 3637 76
imp 3638 76
imp 3570 3639
imp 3640 76
imp 3641 3578
* 146 543
s 3643
= 7 3644
imp 3645 76
all 3646
imp 3647 76
* 1 3644
+ 3649 5
= 491 3650
imp 3651 76
all 3652
imp 3653 76
imp 3654 76
imp 3648 3655
imp 3656 76
* 3644 1
+ 3658 5
= 3659 491
imp 3660 76
all 3661
imp 3662 76
imp 3663 76
imp 3648 3664
imp 3665 76
imp 3657 3666
all 3667
= 631 260
imp 3669 76
all 3670
imp 3671 76
imp 3672 76
imp 258 3673
imp 3674 76
= 269 631
imp 3676 76
all 3677
imp 3678 76
imp 3679 76
imp 258 3680
imp 3681 76
imp 3675 3682
all 3683
all 3684
spec 280 114 917
spec 3685 99 3686
spec 3668 17 3687
spec 3642 5 3688
mp 296 3689 917
mp 3551 3632 3690
spec 3642 1 3688
mp 308 3692 917
mp 2923 3691 3693
intro 3694
intro 3695
gen 3696
gen 3697
gen 3698
gen 3699
gen 3700
mp 315 3543 3701
intro 3702
mp 266 917 2988
intro 3704
dne 3705
mp 258 917 3706
mp 264 917 917
intro 3708
intro 3709
mp 266 917 3710
intro 3711
dne 3712
spec 3546 1 917
= 3001 1
subst 1447 114 260 917 1449
subst 3715 260 114 3716 3008
mp 270 3714 3717
intro 3718
mp 3548 917 3719
intro 3720
gen 3721
mp 263 3713 3722
intro 3723
dne 3724
mp 273 3707 3725
intro 3726
intro 3727
gen 3728
gen 3729
gen 3730
gen 3731
mp 281 3703 3732
intro 3733
imp 211 76
all 3735
= 207 3168
+ 1 114
= 3738 1451
imp 3739 1441
+ 1 200
= 3741 13
= 200 5
imp 3742 3743
all 3744
spec 46 99 917
spec 3745 17 3746
spec 3740 206 3747
+ 1887 114
= 3749 1
+ 3113 99
+ 1887 99
= 3751 3752
= 1 17
= 8 99
imp 3755 76
all 3756
imp 3757 76
imp 3758 918
imp 108 3759
spec 189 5 917
spec 3760 1 3761
= 395 201
imp 3763 76
all 3764
imp 3765 76
= 199 544
imp 3767 76
all 3768
imp 3769 76
+ 640 99
= 3771 543
+ 3113 114
= 3773 543
imp 3774 174
imp 3772 3775
imp 3770 3776
= 1276 492
imp 3778 76
all 3779
imp 3780 76
+ 545 114
= 3782 491
* 544 1
+ 3784 200
= 3785 491
imp 3786 174
imp 3783 3787
imp 3781 3788
all 3789
= 1454 701
imp 3791 76
all 3792
imp 3793 76
+ 962 200
= 3795 631
* 492 1
+ 3797 17
= 3798 631
imp 3799 174
imp 3796 3800
imp 3794 3801
all 3802
all 3803
= 199 575
imp 3805 76
all 3806
imp 3807 76
+ 1092 99
= 3809 534
* 701 1
+ 3811 17
= 3812 534
imp 3813 174
imp 3810 3814
imp 3808 3815
all 3816
all 3817
all 3818
= 207 953
= 210 953
imp 3821 174
imp 3820 3822
imp 205 3823
all 3824
all 3825
all 3826
all 3827
spec 219 200 917
spec 3828 114 3829
spec 3819 17 3830
spec 3804 99 3831
spec 3790 1 3832
spec 3777 5 3833
mp 3766 3834 917
mp 211 3835 917
mp 208 3836 917
mp 95 3762 3837
= 1276 544
imp 3839 76
all 3840
imp 3841 76
= 3749 543
= 3751 543
imp 3844 3758
imp 3843 3845
imp 3842 3846
= 1454 492
imp 3848 76
all 3849
imp 3850 76
+ 545 200
= 3852 491
+ 3784 114
= 3854 491
imp 3855 174
imp 3853 3856
imp 3851 3857
all 3858
= 1482 701
imp 3860 76
all 3861
imp 3862 76
+ 962 543
= 3864 631
imp 3865 3800
imp 3863 3866
all 3867
all 3868
spec 3819 99 3830
spec 3869 17 3870
spec 3859 5 3871
spec 3847 1 3872
mp 205 3873 917
mp 208 3874 917
mp 211 3875 917
mp 174 3838 3876
refl 5
law 3878
subst 3754 5 1 3877 3879
subst 919 1 5 3880 923
refl 3168
law 3882
subst 3753 5 1 3881 3883
= 1 3771
refl 210
law 3886
subst 3885 210 200 917 3887
subst 1443 210 3168 3884 3888
subst 3750 200 3168 3889 917
mp 3737 3748 3890
mp 1176 917 3891
intro 3892
gen 3893
mp 3736 917 3894
intro 3895
dne 3896
mp 37 917 3897
intro 3898
gen 3899
mp 230 917 3900
intro 3901
dne 3902
intro 3903
mp 243 917 917
intro 3905
intro 3906
mp 245 917 3907
intro 3908
dne 3909
mp 243 3904 3910
intro 3911
mp 245 917 3252
intro 3913
dne 3914
mp 238 3912 3915
intro 3916
mp 246 3917 917
intro 3918
mp 231 917 917
intro 3920
intro 3921
mp 233 917 3922
intro 3923
dne 3924
mp 231 3919 3925
intro 3926
mp 225 917 917
intro 3928
intro 3929
mp 233 917 3930
intro 3931
dne 3932
mp 225 3927 3933
intro 3934
mp 234 3935 917
intro 3936
intro 3937
gen 3938
gen 3939
gen 3940
gen 3941
mp 252 3734 3942
intro 3943
s 3749
+ 3945 1
= 3946 3749
imp 3947 76
all 3948
imp 3949 76
spec 159 207 917
+ 3771 1
= 3952 3749
imp 3953 76
all 3954
imp 3955 76
= 3946 3771
imp 3957 76
all 3958
imp 3959 76
+ 2179 200
s 3961
+ 3962 1
* 544 17
+ 3964 114
= 3963 3965
imp 3966 76
all 3967
imp 3968 76
+ 3965 1
= 3970 5
imp 3971 76
all 3972
imp 3973 76
= 3963 5
imp 3975 76
all 3976
imp 3977 76
imp 3974 3978
imp 3969 3979
+ 2702 543
s 3981
+ 3982 1
= 3983 17
imp 3984 76
all 3985
imp 3986 76
= 3983 5
imp 3988 76
all 3989
imp 3990 76
imp 95 3991
imp 3987 3992
all 3993
s 207
spec 112 3995 917
spec 3994 210 3996
spec 3980 207 3997
+ 1887 201
+ 3999 1
= 4000 3771
imp 4001 76
all 4002
imp 4003 76
= 3946 3999
imp 4005 76
all 4006
imp 4007 76
+ 2179 544
= 3963 4009
imp 4010 76
all 4011
imp 4012 76
+ 4009 1
= 4014 5
imp 4015 76
all 4016
imp 4017 76
imp 4018 3978
imp 4013 4019
spec 3994 3208 3996
spec 4020 210 4021
+ 1887 198
+ 4023 1
= 4024 3999
imp 4025 76
all 4026
imp 4027 76
= 3946 4023
imp 4029 76
all 4030
imp 4031 76
+ 2179 201
= 3963 4033
imp 4034 76
all 4035
imp 4036 76
+ 4033 1
= 4038 5
imp 4039 76
all 4040
imp 4041 76
imp 4042 3978
imp 4037 4043
+ 206 221
spec 3994 4045 3996
spec 4044 3208 4046
= 3995 4045
= 3945 1
imp 4049 3978
spec 97 3995 917
spec 4050 4045 4051
= 1 4023
addS 206 99
law 4054
refl 4045
law 4056
subst 4053 4045 3995 4055 4057
mp 4048 4052 4058
mp 4032 4047 4059
+ 1887 1
= 4061 1887
imp 4062 76
all 4063
imp 4064 76
+ 2179 1
= 4066 2179
imp 4067 76
all 4068
imp 4069 76
= 1276 5
imp 4071 76
all 4072
imp 4073 76
+ 2179 5
= 4038 4075
imp 4076 76
all 4077
imp 4078 76
imp 4074 4079
imp 4070 4080
+ 2702 1
= 4082 2702
imp 4083 76
all 4084
imp 4085 76
+ 2702 17
+ 4087 1
+ 2702 5
= 4088 4089
imp 4090 76
all 4091
imp 4092 76
imp 95 4093
imp 4086 4094
all 4095
+ 2752 1
= 4097 99
imp 4098 76
all 4099
imp 4100 76
+ 2752 17
+ 4102 1
= 4103 122
imp 4104 76
all 4105
imp 4106 76
imp 95 4107
imp 4101 4108
all 4109
all 4110
spec 131 206 917
spec 4111 206 4112
spec 4096 221 4113
spec 4081 198 4114
spec 79 206 917
mp 4065 4115 4116
mp 205 4117 917
mp 4028 4060 4118
mp 4008 4022 4119
+ 640 1
= 4121 3771
imp 4122 76
all 4123
imp 4124 76
= 4000 640
imp 4126 76
all 4127
imp 4128 76
= 4014 3964
imp 4130 76
all 4131
imp 4132 76
+ 3964 1
= 4134 5
imp 4135 76
all 4136
imp 4137 76
imp 4138 4018
imp 4133 4139
+ 2702 492
+ 4141 1
= 4142 17
imp 4143 76
all 4144
imp 4145 76
= 4142 5
imp 4147 76
all 4148
imp 4149 76
imp 95 4150
imp 4146 4151
all 4152
spec 112 3208 917
spec 4153 209 4154
spec 4140 210 4155
* 201 146
+ 4157 1
= 4158 640
imp 4159 76
all 4160
imp 4161 76
= 4000 4157
imp 4163 76
all 4164
imp 4165 76
* 544 221
= 4014 4167
imp 4168 76
all 4169
imp 4170 76
+ 4167 1
= 4172 5
imp 4173 76
all 4174
imp 4175 76
imp 4176 4018
imp 4171 4177
spec 4153 3204 4154
spec 4178 209 4179
= 3208 3204
= 3999 1
imp 4182 4018
spec 97 3208 917
spec 4183 3204 4184
= 1 4157
mulS 198 5
law 4187
refl 3204
law 4189
subst 4186 3204 3208 4188 4190
mp 4181 4185 4191
mp 4166 4180 4192
= 1276 201
imp 4194 76
all 4195
imp 4196 76
= 1454 544
imp 4198 76
all 4199
imp 4200 76
= 4172 545
imp 4202 76
all 4203
imp 4204 76
imp 3148 4205
imp 4201 4206
= 1482 492
imp 4208 76
all 4209
imp 4210 76
* 492 17
+ 4212 1
= 4213 962
imp 4214 76
all 4215
imp 4216 76
imp 95 4217
imp 4211 4218
all 4219
+ 701 1
= 4221 99
imp 4222 76
all 4223
imp 4224 76
* 701 17
+ 4226 1
= 4227 135
imp 4228 76
all 4229
imp 4230 76
imp 95 4231
imp 4225 4232
all 4233
all 4234
spec 144 198 917
spec 4235 198 4236
spec 4220 6 4237
spec 4207 1 4238
spec 79 198 917
mp 4197 4239 4240
mp 182 4241 917
mp 4162 4193 4242
mp 4129 4156 4243
= 210 210
spec 4123 17 917
mp 4245 4246 3887
intro 4247
mp 4125 4244 4248
mp 4004 4120 4249
mp 3960 3998 4250
= 210 207
= 3771 1
imp 4253 3974
spec 97 210 917
spec 4254 207 4255
= 1 3749
refl 207
law 4258
subst 4257 207 200 917 4259
subst 4253 200 207 4260 917
mp 4252 4256 4261
mp 3956 4251 4262
mp 3950 3951 4263
intro 4264
imp 174 76
spec 196 1 917
spec 195 5 4267
mp 4266 4268 917
mp 182 4265 4269
intro 4270
dne 4271
intro 4272
intro 4273
intro 4274
gen 4275
gen 4276
gen 4277
gen 4278
gen 4279
gen 4280
mp 220 3944 4281
intro 4282
imp 919 76
spec 185 1 917
spec 184 5 4285
imp 108 76
imp 4287 3758
spec 176 5 917
spec 4288 1 4289
mp 170 4290 917
mp 174 4286 4291
imp 918 108
spec 97 5 917
spec 4293 1 4294
subst 919 1 5 917 923
mp 91 4295 4296
mp 95 917 4297
intro 4298
mp 4284 4292 4299
intro 4300
gen 4301
gen 4302
mp 197 4283 4303
intro 4304
= 147 17
imp 4306 76
all 4307
imp 4308 76
spec 159 5 917
= 395 17
imp 4311 76
all 4312
imp 4313 76
imp 95 3148
imp 4314 4315
= 199 17
imp 4317 76
all 4318
imp 4319 76
= 199 5
imp 4321 76
all 4322
imp 4323 76
imp 95 4324
imp 4320 4325
all 4326
spec 112 6 917
spec 4327 1 4328
spec 4316 5 4329
imp 918 76
imp 4331 3148
imp 108 4332
spec 185 5 917
spec 4333 1 4334
mp 95 4335 917
mp 178 4336 917
mp 182 4330 4337
mp 174 4338 917
mp 4309 4310 4339
intro 4340
dne 4341
intro 4342
intro 4343
gen 4344
gen 4345
mp 190 4305 4346
intro 4347
spec 168 1 917
mp 162 4349 917
= 199 99
imp 4351 76
all 4352
imp 4353 76
spec 4352 1 917
+ 198 5
= 4356 1
= 1 120
refl 122
law 4359
subst 4358 122 17 917 4360
subst 1696 17 122 4361 1765
= 4356 115
subst 3754 5 163 917 3879
+ 316 1451
+ 99 163
+ 114 6
= 1 4367
= 4367 1
+ 99 317
+ 316 5
+ 114 4371
= 4372 1
+ 316 100
+ 114 5
+ 316 4375
= 4376 317
= 115 3738
spec 15 99 917
spec 4378 1 4379
refl 4374
law 4381
subst 4377 100 1451 4380 4382
+ 114 317
+ 316 115
= 4384 4385
+ 200 8
+ 200 1
+ 5 4388
= 4387 4389
all 4390
spec 34 99 917
spec 4391 316 4392
spec 4386 1 4393
subst 4373 4374 4365 4383 4394
= 4367 115
= 6 1
+ 1 316
spec 15 1 917
spec 14 316 4399
+ 5 316
= 1 4401
= 4401 1
+ 1 0
s 4404
+ 5 0
s 4406
= 4407 163
add0 1
law 4409
refl 4405
law 4411
subst 4408 4404 1 4410 4412
addS 1 0
law 4414
subst 4403 4405 163 4413 4415
refl 4398
law 4417
subst 4402 4398 163 4416 4418
subst 4397 4398 317 4400 4419
refl 4366
law 4421
subst 4396 163 317 4420 4422
subst 4369 4370 4365 4395 4423
subst 4368 4366 4365 4424 4422
+ 316 99
+ 4426 1
+ 316 114
+ 4428 5
= 4429 1
+ 4428 1
= 4431 4385
+ 4371 1
+ 316 8
= 4433 4434
all 4435
spec 23 316 917
spec 4436 99 4437
spec 4432 1 4438
subst 4430 4374 4365 4383 4439
= 4356 13
= 198 1
+ 99 316
spec 4378 316 4379
+ 114 316
= 1 4445
= 4445 1
+ 99 0
s 4448
+ 114 0
s 4450
= 4451 163
add0 99
law 4453
refl 4449
law 4455
subst 4452 4448 99 4454 4456
addS 99 0
law 4458
subst 4447 4449 221 4457 4459
refl 4443
law 4461
subst 4446 4443 221 4460 4462
subst 4442 4443 4426 4444 4463
refl 395
law 4465
subst 4441 221 4426 4464 4466
subst 4357 4427 4365 4440 4467
subst 4357 4365 4366 4425 4468
subst 4363 163 5 4364 4469
subst 4357 122 17 4362 4470
mp 4311 4355 4471
intro 4472
mp 4354 917 4473
intro 4474
gen 4475
mp 166 4350 4476
intro 4477
dne 4478
mp 4314 917 4479
intro 4480
= 99 100
subst 919 1 0 917 923
= 1 4448
+ 17 0
add0 17
law 4486
refl 4485
law 4488
subst 4484 4485 17 4487 4489
subst 4482 0 1 4483 4490
subst 1751 25 5 917 4491
mp 37 917 4492
intro 4493
dne 4494
mp 4314 917 4495
intro 4496
mp 162 4481 4497
intro 4498
dne 4499
mp 4314 917 4500
intro 4501
gen 4502
mp 94 917 4503
intro 4504
dne 4505
intro 4506
intro 4507
gen 4508
gen 4509
mp 186 4348 4510
intro 4511
imp 182 76
= 8 146
imp 4514 76
all 4515
imp 4516 76
imp 4513 4517
all 4518
imp 176 4519
all 4520
imp 84 76
= 8 0
imp 4523 76
all 4524
imp 4525 76
imp 4522 4526
all 4527
ind 176
mp 84 917 3272
intro 4530
dne 4531
intro 4532
gen 4533
mp 4528 4529 4534
= 25 221
imp 4536 76
all 4537
imp 4538 76
= 8 198
imp 4540 76
all 4541
imp 4542 76
spec 153 1 917
spec 152 17 4544
= 115 5
imp 4546 76
all 4547
imp 4548 76
imp 4549 76
= 8 114
imp 4551 76
all 4552
imp 4553 76
imp 4550 4554
spec 4555 1 917
= 199 6
imp 4557 76
all 4558
imp 4559 76
imp 4549 4560
spec 153 17 917
spec 4561 1 4562
mp 108 4563 917
subst 4324 163 5 4364 4564
mp 4314 917 4565
intro 4566
mp 4287 4556 4567
mp 3758 4545 4568
subst 4543 163 5 4364 4569
mp 4539 917 4570
intro 4571
gen 4572
mp 166 4350 4573
intro 4574
dne 4575
mp 4517 917 4576
intro 4577
= 8 221
imp 4579 76
all 4580
imp 4581 76
spec 84 6 917
subst 4582 0 1 4483 4583
mp 4517 917 4584
intro 4585
mp 162 4578 4586
intro 4587
dne 4588
intro 4589
gen 4590
intro 4591
gen 4592
mp 4521 4535 4593
mp 177 4512 4594
intro 4595
= 163 0
imp 4597 76
= 6 163
imp 4599 76
all 4600
imp 4601 76
imp 4598 4602
imp 168 4603
all 4604
= 0 0
imp 4606 76
= 0 163
imp 4608 76
all 4609
imp 4610 76
imp 4607 4611
ind 168
refl 0
law 4614
mp 4606 917 4615
intro 4616
dne 4617
intro 4618
mp 4612 4613 4619
= 163 163
spec 4600 1 917
refl 163
law 4623
mp 4621 4622 4624
intro 4625
intro 4626
intro 4627
gen 4628
mp 4605 4620 4629
mp 169 4596 4630
intro 4631
nz 1
law 4633
+ 5 163
= 4635 4406
+ 1 6
= 4637 4404
= 6 0
imp 4638 4639
+ 1 146
= 4641 13
= 146 5
imp 4642 4643
all 4644
spec 46 163 917
spec 4645 0 4646
spec 4640 5 4647
+ 17 6
= 4649 1
+ 146 5
= 4651 1
= 1 4485
add0 5
law 4654
refl 4406
law 4656
subst 4653 4406 5 4655 4657
subst 4652 5 4406 4658 917
+ 316 13
= 1 4651
+ 316 17
+ 4662 5
= 4663 1
+ 316 18
= 4665 317
= 25 42
spec 15 5 917
spec 4667 1 4668
refl 4434
law 4670
subst 4666 8 13 4669 4671
+ 4662 1
+ 316 25
= 4673 4674
spec 4436 5 4437
spec 4675 1 4676
subst 4664 4434 4660 4672 4677
= 4651 13
spec 4667 316 4668
+ 17 316
= 1 4681
= 4681 1
s 4485
= 4684 163
refl 4407
law 4686
subst 4685 4406 5 4655 4687
addS 5 0
law 4689
subst 4683 4407 6 4688 4690
refl 4401
law 4692
subst 4682 4401 6 4691 4693
subst 3149 4401 4371 4680 4694
refl 7
law 4696
subst 4679 6 4371 4695 4697
subst 4652 4433 4660 4678 4698
subst 4661 7 4660 4699 4697
+ 5 317
+ 17 4371
= 4702 1
+ 17 317
= 4704 4674
+ 99 8
+ 5 100
= 4706 4707
all 4708
spec 34 5 917
spec 4709 316 4710
spec 4705 1 4711
subst 4703 4434 4660 4672 4712
= 4649 25
refl 4635
law 4715
subst 4714 163 317 4420 4716
subst 4650 4701 4660 4713 4717
subst 4650 4660 7 4700 4718
subst 4650 7 4406 4659 4719
mp 4636 4648 4720
mp 4597 4634 4721
mp 76 917 4722
intro 4723
gen 4724
mp 157 917 4725
intro 4726
dne 4727
intro 4728
gen 4729
mp 160 4632 4730
intro 4731
= 395 146
imp 4733 76
all 4734
imp 4735 76
spec 4734 1 917
+ 221 5
= 4738 163
= 1 122
refl 25
law 4741
subst 4740 25 5 917 4742
subst 3754 5 25 4743 3879
= 4738 1
+ 316 42
s 25
= 1 2241
= 2241 1
+ 42 316
+ 5 99
+ 4751 316
= 4752 1
+ 1 4662
= 4701 4434
spec 34 1 917
spec 33 316 4756
spec 4755 17 4757
+ 1 4681
+ 5 4443
= 4760 8
= 100 1451
spec 15 17 917
spec 4762 316 4763
refl 4759
law 4765
subst 4761 4681 4662 4764 4766
+ 4751 1
= 4768 4707
spec 23 1 917
spec 22 17 4770
spec 4769 316 4771
subst 4753 4759 4754 4767 4772
subst 4753 4754 4746 4758 4773
s 42
= 1 4752
+ 42 0
s 4777
+ 4751 0
s 4779
= 4780 163
add0 42
law 4782
refl 4778
law 4784
subst 4781 4777 42 4783 4785
addS 42 0
law 4787
subst 4753 4778 4775 4786 4788
refl 4750
law 4790
subst 4776 4750 4775 4789 4791
= 2241 163
spec 4762 1 4763
refl 4747
law 4795
subst 4793 25 42 4794 4796
subst 4749 4775 4750 4792 4797
subst 4749 4750 4746 4774 4798
subst 4748 4747 4746 4799 4796
+ 4426 5
= 4801 1
+ 316 122
= 4803 317
refl 4674
law 4805
subst 4804 25 42 4794 4806
= 4427 4374
spec 4436 17 4437
spec 4808 1 4809
subst 4802 4674 4746 4807 4810
= 4738 13
= 221 1
= 1 4443
= 4443 1
= 4449 163
refl 4684
law 4817
subst 4816 4485 17 4487 4818
addS 17 0
law 4820
subst 4815 4684 146 4819 4821
refl 4681
law 4823
subst 4814 4681 146 4822 4824
subst 4813 4681 4662 4764 4825
refl 147
law 4827
subst 4812 146 4662 4826 4828
subst 4745 4673 4746 4811 4829
subst 4745 4746 4747 4800 4830
subst 4739 25 5 4744 4831
mp 148 4737 4832
intro 4833
mp 4736 917 4834
intro 4835
gen 4836
mp 94 917 4837
intro 4838
dne 4839
intro 4840
gen 4841
gen 4842
mp 154 4732 4843
intro 4844
* 200 99
+ 4846 1
= 4847 133
imp 4848 76
all 4849
imp 4850 76
* 543 114
+ 4852 1
= 4853 4846
imp 4854 76
all 4855
imp 4856 76
* 5 99
* 114 1
+ 4858 4859
+ 4846 4860
= 4861 133
spec 4855 4860 917
* 17 114
+ 4864 57
+ 4852 4865
* 1 99
= 4866 4867
+ 200 5
+ 543 17
= 1 4870
refl 4869
law 4872
subst 4871 4869 114 917 4873
subst 1447 114 4869 4874 1449
* 4870 5
+ 4864 4876
+ 4852 4877
* 4870 1
= 4878 4879
= 1 4375
refl 100
law 4882
subst 4881 100 17 917 4883
subst 1696 17 100 4884 1765
= 4878 1
* 1 200
* 99 200
+ 4858 4888
+ 4887 4889
+ 57 4890
* 4869 100
* 4870 4375
= 1 4893
= 4893 1
+ 5 200
* 4896 1451
+ 17 543
+ 5 114
* 4898 4899
= 4900 1
+ 57 4858
+ 4887 4888
+ 4902 4903
* 5 17
+ 4905 4864
* 5 543
* 114 543
+ 4907 4908
+ 4906 4909
= 4910 1
+ 4858 4903
+ 57 4912
+ 4864 4909
+ 4905 4914
+ 4905 1
= 4915 4916
+ 4907 1
+ 4864 4918
+ 4864 1
+ 4907 4920
= 4919 4921
+ 4888 8
+ 4888 1
+ 5 4924
= 4923 4925
all 4926
spec 34 4858 917
spec 4927 4887 4928
spec 4922 4888 4929
refl 4913
law 4931
subst 4917 4912 4890 4930 4932
+ 4906 1
+ 4905 4920
= 4934 4935
* 17 99
+ 4937 5
+ 4938 1
+ 4937 8
= 4939 4940
all 4941
spec 23 57 917
spec 4942 4858 4943
spec 4936 4903 4944
subst 4911 4913 4891 4933 4945
* 5 1451
* 200 1451
+ 4947 4948
* 17 4899
* 543 4899
+ 4950 4951
= 4952 1
+ 4902 4948
+ 4906 4951
= 4955 4934
= 4951 1
* 200 1
+ 4958 4846
* 543 5
+ 4960 4852
= 4961 1
+ 4887 4846
+ 4907 4852
= 4964 4918
* 543 1
* 1 543
= 4966 4967
spec 59 200 917
spec 4968 99 4969
refl 4963
law 4971
subst 4965 4846 4888 4970 4972
+ 1 4852
= 4961 4974
spec 4968 1 4969
refl 4959
law 4977
subst 4975 4958 4887 4976 4978
subst 4962 4963 4903 4973 4979
* 543 8
+ 4960 4966
= 4981 4982
* 491 8
* 491 5
* 491 1
+ 4985 4986
= 4984 4987
all 4988
spec 67 200 917
spec 4989 1 4990
spec 4983 99 4991
subst 4957 4959 4903 4980 4992
refl 4954
law 4994
subst 4956 4948 4903 4993 4995
+ 1 4951
= 4952 4997
= 4950 1
+ 52 4858
+ 62 4864
+ 1 4864
= 5001 5002
* 1 17
= 63 5004
spec 59 5 917
spec 5005 1 5006
refl 5000
law 5008
subst 5003 52 57 5007 5009
* 99 8
* 99 1
+ 135 5012
= 5011 5013
all 5014
spec 67 5 917
spec 5015 1 5016
spec 65 99 5017
subst 4999 5000 4902 5010 5018
refl 4949
law 5020
subst 4998 4947 4902 5019 5021
subst 4953 4954 4904 4996 5022
* 4898 1
+ 63 4966
= 5024 5025
* 122 1
+ 5012 52
= 5027 5028
all 5029
spec 73 5 917
spec 5030 200 5031
spec 5026 1451 5032
subst 4901 4949 4904 5023 5033
subst 4901 4904 4891 4946 5034
* 4896 100
* 4898 4375
= 5037 5024
refl 5036
law 5039
subst 5038 100 1451 4380 5040
* 1 4375
= 4893 5042
+ 543 1
+ 1 543
= 5044 5045
spec 15 200 917
spec 5046 5 5047
refl 4892
law 5049
subst 5043 4869 4896 5048 5050
subst 4895 5036 4897 5041 5051
subst 4895 4897 4891 5035 5052
subst 4894 4892 4891 5053 5050
+ 4887 4858
+ 57 5055
+ 4888 5056
+ 4907 4864
+ 4905 5058
+ 4908 5059
= 5060 1
+ 4888 5055
+ 57 5062
+ 4908 5058
+ 4905 5064
= 5065 4916
= 5064 1
+ 4888 4858
+ 4887 5068
+ 4908 4864
+ 4907 5070
= 5071 4918
+ 4908 1
+ 1 4908
= 5073 5074
spec 15 4888 917
spec 5075 4858 5076
refl 5069
law 5078
subst 5072 5068 4889 5077 5079
+ 4908 4918
+ 4907 5073
= 5081 5082
* 200 491
+ 5084 8
+ 5084 1
+ 5 5086
= 5085 5087
all 5088
spec 34 4888 917
spec 5089 4887 5090
spec 5083 4858 5091
subst 5067 5069 4890 5080 5092
refl 5063
law 5094
subst 5066 5062 4890 5093 5095
+ 4908 4916
+ 4905 5073
= 5097 5098
spec 5089 57 5090
spec 5099 5055 5100
subst 5061 5063 4891 5096 5101
* 4869 1
+ 4858 5103
+ 4888 5104
+ 4908 4877
= 5106 5073
= 4877 1
+ 57 4887
+ 4858 5109
+ 4905 4907
+ 4864 5111
= 5112 1
+ 4858 4887
+ 57 5114
+ 4864 4907
+ 4905 5116
= 5117 4916
= 4920 5002
spec 15 4858 917
spec 5119 4887 5120
refl 5115
law 5122
subst 5118 5114 5055 5121 5123
+ 4864 4916
= 5125 4935
spec 4927 57 4928
spec 5126 4887 5127
subst 5113 5115 5056 5124 5128
= 4877 4920
= 4876 1
* 4896 1
* 4898 5
= 5133 1
+ 52 4958
+ 62 4960
= 5136 1
+ 57 4958
+ 4905 4960
= 5139 4916
refl 5138
law 5141
subst 5140 4958 4887 4976 5142
+ 1 4960
= 5136 5144
refl 5135
law 5146
subst 5145 52 57 5007 5147
subst 5137 5138 5109 5143 5148
spec 5026 1 5032
subst 5134 5135 5109 5149 5150
= 4876 57
refl 5103
law 5153
subst 5152 4869 4896 5048 5154
subst 5131 5132 5109 5151 5155
refl 5104
law 5157
subst 5130 5103 5109 5156 5158
subst 5108 5110 5056 5129 5159
refl 5105
law 5161
subst 5107 5104 5056 5160 5162
+ 1 4877
= 4878 5164
+ 4846 5104
refl 5166
law 5167
subst 5165 4846 4888 4970 5168
subst 4886 5105 5057 5163 5169
subst 4886 5057 4891 5102 5170
subst 4886 4891 4892 5054 5171
subst 4880 100 17 4885 5172
subst 4868 4869 114 4875 5173
mp 4862 4863 5174
intro 5175
mp 4857 917 5176
intro 5177
gen 5178
mp 103 917 5179
intro 5180
dne 5181
mp 4851 917 5182
intro 5183
gen 5184
mp 118 917 5185
intro 5186
dne 5187
intro 5188
intro 5189
gen 5190
gen 5191
gen 5192
gen 5193
mp 145 4845 5194
intro 5195
+ 200 99
+ 5197 1
= 5198 120
imp 5199 76
all 5200
imp 5201 76
+ 543 114
+ 5203 1
= 5204 5197
imp 5205 76
all 5206
imp 5207 76
+ 5197 8
= 5209 120
spec 5206 8 917
+ 5203 18
= 5212 1451
+ 4870 1
= 5212 5214
= 5212 1
+ 99 200
+ 5 5217
+ 1 5218
+ 4869 100
+ 4870 4375
= 1 5221
= 5221 1
+ 4896 1451
+ 4898 4899
= 5225 1
+ 1 5217
+ 5 5227
spec 4709 1 4710
spec 32 5217 5229
+ 200 1451
+ 5 5231
+ 543 4899
+ 17 5233
= 5234 25
= 5233 1
+ 1 5197
+ 5 5203
= 5238 8
spec 5046 99 5047
refl 5237
law 5241
subst 5239 5197 5217 5240 5242
+ 543 8
+ 5 5044
= 5244 5245
+ 491 8
+ 491 1
+ 5 5248
= 5247 5249
all 5250
spec 34 200 917
spec 5251 1 5252
spec 5246 99 5253
subst 5236 5237 5227 5243 5254
refl 5232
law 5256
subst 5235 5231 5227 5255 5257
+ 4898 1
+ 17 5044
= 5259 5260
+ 122 1
= 5262 4706
all 5263
spec 23 5 917
spec 5264 200 5265
spec 5261 1451 5266
subst 5226 5232 5228 5258 5267
subst 5226 5228 5219 5230 5268
+ 4896 100
+ 4898 4375
= 5271 5259
refl 5270
law 5273
subst 5272 100 1451 4380 5274
+ 1 4375
= 5221 5276
refl 5220
law 5278
subst 5277 4869 4896 5048 5279
subst 5223 5270 5224 5275 5280
subst 5223 5224 5219 5269 5281
subst 5222 5220 5219 5282 5279
+ 5217 13
+ 114 543
+ 5 17
+ 5285 5286
= 5287 1
+ 1 4896
+ 99 5289
+ 5 4898
+ 114 5291
= 5292 1
+ 99 4896
+ 1 5294
+ 114 4898
+ 5 5296
= 5297 8
+ 114 25
+ 17 115
= 5299 5300
spec 4391 5 4392
spec 5301 200 5302
refl 5295
law 5304
subst 5298 5294 5218 5303 5305
+ 114 8
+ 5 115
= 5307 5308
spec 4391 1 4392
spec 5309 4896 5310
subst 5293 5295 5219 5306 5311
+ 200 13
+ 99 5313
+ 543 5286
+ 114 5315
= 5316 115
= 5315 1
+ 1 4869
+ 5 4870
= 5320 8
refl 5319
law 5322
subst 5321 4869 4896 5048 5323
spec 5246 5 5253
subst 5318 5319 5289 5324 5325
refl 5314
law 5327
subst 5317 5313 5289 5326 5328
+ 5285 1
+ 114 5044
= 5330 5331
+ 4869 1
= 5333 4387
all 5334
spec 23 99 917
spec 5335 200 5336
spec 5332 13 5337
subst 5288 5314 5290 5329 5338
subst 5288 5290 5219 5312 5339
+ 5217 8
+ 5285 18
= 5342 5330
refl 5341
law 5344
subst 5343 8 13 4669 5345
+ 1 18
= 5212 5347
refl 5209
law 5349
subst 5348 5197 5217 5240 5350
subst 5216 5341 5284 5346 5351
subst 5216 5284 5219 5340 5352
subst 5216 5219 5220 5283 5353
subst 5215 100 17 4885 5354
subst 5213 4869 114 4875 5355
mp 5210 5211 5356
intro 5357
mp 5208 917 5358
intro 5359
gen 5360
mp 103 917 5361
intro 5362
dne 5363
mp 5202 917 5364
intro 5365
gen 5366
mp 118 917 5367
intro 5368
dne 5369
intro 5370
intro 5371
gen 5372
gen 5373
gen 5374
gen 5375
mp 132 5196 5376
intro 5377
= 115 17
imp 5379 76
all 5380
imp 5381 76
= 4388 99
imp 5383 76
all 5384
imp 5385 76
= 5307 17
spec 5384 8 917
+ 200 18
= 5389 1
= 5389 13
+ 200 17
= 1 5392
refl 4375
law 5394
subst 5393 4375 99 917 5395
subst 1453 99 4375 5396 1693
+ 1 4899
+ 4375 1
+ 5392 5
= 1 5400
= 5400 1
+ 4899 1
+ 17 200
+ 5404 5
= 5405 1
+ 5 3738
spec 32 114 5229
+ 17 4869
= 5409 25
= 4388 3741
spec 15 114 917
spec 5411 1 5412
refl 5308
law 5414
subst 5410 115 3738 5413 5415
+ 5404 1
+ 17 4388
= 5417 5418
spec 5264 114 5265
spec 5419 1 5420
subst 5406 5308 5407 5416 5421
subst 5406 5407 5398 5408 5422
= 5400 13
spec 5411 5 5412
refl 5399
law 5426
subst 5424 4375 4899 5425 5427
subst 5402 5403 5398 5423 5428
subst 5401 5399 5398 5429 5427
+ 114 13
+ 200 5286
= 5432 1
+ 5 5392
= 5434 8
refl 5276
law 5436
subst 5435 4375 4899 5425 5437
all 5246
spec 34 114 917
spec 5439 1 5440
spec 4390 5 5441
subst 5433 5276 5398 5438 5442
= 5389 4388
refl 5307
law 5445
subst 5444 8 13 4669 5446
subst 5390 5431 5398 5443 5447
subst 5390 5398 5399 5430 5448
subst 5391 4375 99 5397 5449
subst 5390 100 17 4885 5450
mp 5387 5388 5451
intro 5452
mp 5386 917 5453
intro 5454
gen 5455
mp 103 917 5456
intro 5457
dne 5458
mp 5382 917 5459
intro 5460
gen 5461
mp 103 917 5462
intro 5463
dne 5464
intro 5465
intro 5466
gen 5467
gen 5468
gen 5469
mp 113 5378 5470
intro 5471
= 4406 1
spec 93 0 917
= 4485 1
subst 5475 5 1 917 4655
mp 5473 5474 5476
intro 5477
intro 5478
gen 5479
gen 5480
mp 98 5472 5481
intro 5482
= 4398 163
spec 87 316 917
= 1 6
subst 5486 163 317 4420 4624
subst 4403 317 163 5487 4400
mp 5484 5485 5488
intro 5489
gen 5490
mp 90 5483 5491
intro 5492
spec 82 1 917
spec 3 1 917
mp 3 5494 5495
intro 5496
gen 5497
mp 85 5493 5498
intro 5499
= 4404 1
spec 77 0 917
mp 5501 5502 4410
intro 5503
gen 5504
mp 80 5500 5505
intro 5506
* 1444 5
= 5508 1
* 1 18
* 5 1444
= 5511 1
+ 5004 57
+ 4858 4905
= 5514 1
+ 63 57
+ 135 4905
+ 135 1
= 5517 5518
spec 59 1 917
spec 58 5 5520
refl 5516
law 5522
subst 5519 57 52 5521 5523
+ 1 4905
= 5514 5525
spec 58 17 5520
refl 5513
law 5528
subst 5526 5004 63 5527 5529
subst 5515 5516 70 5524 5530
* 5 100
+ 4858 52
= 5532 5533
spec 67 1 917
spec 66 17 5535
spec 5534 5 5536
subst 5512 5513 70 5531 5537
* 1444 1
* 1 1444
= 5539 5540
spec 59 18 917
spec 5541 1 5542
subst 5509 5510 70 5538 5543
gen 5544
gen 5545
gen 5546
mp 74 5507 5547
intro 5548
* 17 4635
* 17 163
+ 62 5551
= 5550 5552
imp 65 5553
all 5554
* 5 4404
* 5 0
+ 52 5557
= 5556 5558
ind 65
* 17 4406
= 5561 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 5565 5566
* 17 0
= 1 5568
mul0 5
law 5570
refl 5557
law 5572
subst 5569 5557 0 5571 5573
refl 5564
law 5575
subst 5567 0 5557 5574 5576
= 1 5565
add0 52
law 5579
subst 5578 5564 52 5580 5576
subst 5563 5564 5558 5577 5581
= 5561 63
refl 5556
law 5584
subst 5583 4404 1 4410 5585
subst 5562 52 5558 5582 5586
mp 5559 5560 5587
* 99 4649
= 5589 1
* 17 9
* 99 371
= 5592 1
+ 61 17
* 99 18
+ 5595 99
= 5596 1
+ 64 17
* 99 17
+ 5599 135
+ 5600 99
= 5601 1
+ 63 17
+ 62 5603
+ 135 99
+ 5599 5605
+ 5599 1
= 5606 5607
* 99 6
= 1 5609
mulS 17 1
law 5611
refl 5551
law 5613
subst 5610 5551 5603 5612 5614
refl 5604
law 5616
subst 5608 5603 5551 5615 5617
+ 5600 1
+ 5599 5518
= 5619 5620
* 114 99
+ 5622 5
+ 5623 1
+ 5622 8
= 5624 5625
all 5626
spec 23 62 917
spec 5627 63 5628
spec 5621 17 5629
subst 5602 5604 5552 5618 5630
= 5596 1451
refl 5594
law 5633
subst 5632 61 64 917 5634
subst 5597 5598 5552 5631 5635
mulS 17 8
law 5637
subst 5593 5594 5552 5636 5638
= 5589 5012
addS 5 1
law 5641
refl 5550
law 5643
subst 5640 4635 9 5642 5644
subst 5590 5591 5552 5639 5645
intro 5646
gen 5647
mp 5555 5588 5648
gen 5649
gen 5650
mp 68 5549 5651
intro 5652
* 5 163
= 5654 2910
imp 58 5655
all 5656
* 1 0
= 5658 48
ind 58
= 5557 1
* 0 5
= 1 5662
spec 49 1 917
refl 48
law 5665
subst 5663 48 0 5664 5666
mul0 1
law 5668
subst 5661 0 48 5667 5669
mp 5659 5660 5670
* 17 6
= 5672 1
+ 52 5
+ 62 17
= 5675 1
+ 57 5
* 6 17
= 1 5678
spec 55 1 917
spec 54 5 5680
refl 2910
law 5682
subst 5679 2910 5677 5681 5683
= 5675 42
refl 5674
law 5686
subst 5685 52 57 917 5687
subst 5676 5677 2910 5684 5688
mulS 5 1
law 5690
subst 5673 5674 2910 5689 5691
intro 5692
gen 5693
mp 5657 5671 5694
gen 5695
mp 60 5653 5696
intro 5697
* 6 163
+ 5654 163
= 5699 5700
imp 54 5701
all 5702
+ 5658 0
= 3069 5704
ind 54
= 3073 1
= 0 1
+ 5557 0
= 1 5709
add0 5658
law 5711
refl 5704
law 5713
subst 5710 5704 5658 5712 5714
= 1 5557
refl 5658
law 5717
subst 5716 5658 0 5669 5718
subst 5708 5658 5704 5715 5719
subst 5707 0 5704 5720 3077
mp 5705 5706 5721
* 146 6
= 5723 1
* 146 5
+ 5725 146
= 5726 1
+ 53 6
+ 62 5
+ 5729 146
= 5730 1
+ 53 5
s 5732
+ 5729 17
s 5734
= 5735 1
+ 5674 1
s 5737
+ 5675 5
s 5739
= 5740 1
+ 5674 163
+ 5675 6
= 5743 4637
= 1 5672
refl 5654
law 5746
subst 5745 5654 5674 5691 5747
refl 5742
law 5749
subst 5744 5674 5654 5748 5750
= 1 5743
addS 5674 1
law 5753
subst 5752 5742 5738 5754 5750
subst 5741 5742 5700 5751 5755
= 5735 163
+ 5729 1
+ 5566 5
= 5758 5759
+ 5599 5
+ 5761 1
+ 5607 5
= 5762 5763
all 5764
spec 29 52 917
spec 5765 1 5766
spec 5760 5 5767
refl 5733
law 5769
subst 5757 5732 5737 5768 5770
subst 5736 5738 5700 5756 5771
addS 53 5
law 5773
subst 5731 5733 5700 5772 5774
= 5726 4641
subst 5776 51 53 917 3223
subst 5727 5728 5700 5775 5777
mulS 6 1
law 5779
subst 5724 3221 5700 5778 5780
intro 5781
gen 5782
mp 5703 5722 5783
gen 5784
mp 56 5698 5785
intro 5786
* 0 163
= 5788 0
imp 49 5789
all 5790
* 0 0
= 5792 0
ind 49
mul0 0
law 5795
mp 5793 5794 5796
* 0 6
= 5798 1
+ 48 0
+ 5662 0
= 5801 1
add0 48
law 5803
subst 5802 48 0 917 5804
mulS 0 1
law 5806
subst 5799 5800 0 5805 5807
intro 5808
gen 5809
mp 5791 5797 5810
mp 50 5787 5811
intro 5812
= 100 25
imp 5814 1176
= 115 8
= 114 5
imp 5816 5817
all 5818
spec 40 17 917
spec 5819 5 5820
spec 5815 1 5821
= 122 1
= 4751 1
spec 14 5 4399
subst 5824 13 8 5825 917
subst 5823 42 8 5826 4794
mp 36 5822 5827
intro 5828
gen 5829
gen 5830
gen 5831
mp 47 5813 5832
intro 5833
+ 17 163
= 5835 4635
imp 5836 37
imp 38 5837
all 5838
= 4406 4404
imp 5840 91
ind 38
subst 5475 4404 1 4410 917
subst 918 4406 1 5843 4658
intro 5844
mp 5841 5842 5845
= 4747 9
inj 25 8
law 5848
+ 99 6
= 5850 1
subst 5851 4635 9 5642 917
= 1 5850
addS 17 1
law 5854
refl 5835
law 5856
subst 5853 5835 4747 5855 5857
subst 4749 5835 9 5852 5858
mp 5847 5849 5859
mp 36 917 5860
intro 5861
intro 5862
gen 5863
mp 5839 5846 5864
gen 5865
gen 5866
mp 41 5834 5867
intro 5868
+ 99 18
= 5870 1
+ 1444 5
= 5872 1
+ 5286 1
+ 17 99
+ 5875 1
+ 17 100
= 5876 5877
spec 5264 17 5265
spec 5878 1 5879
= 5872 13
spec 4762 5 4763
refl 19
law 5883
subst 5881 18 5286 5882 5884
subst 5873 5874 31 5880 5885
= 1 5872
+ 1444 1
+ 99 25
= 5888 5889
= 5399 5307
all 5891
spec 23 17 917
spec 5892 5 5893
spec 5890 1 5894
subst 5887 19 20 5895 5884
subst 5871 19 31 5886 5896
gen 5897
gen 5898
gen 5899
mp 35 5869 5900
intro 5901
+ 17 13
+ 122 17
= 1 5904
spec 5892 1 5893
spec 5263 5 5906
refl 26
law 5908
subst 5905 26 5903 5907 5909
= 5870 100
refl 20
law 5912
subst 5911 8 13 4669 5913
subst 5871 5903 26 5910 5914
subst 5873 20 26 5915 5895
gen 5916
gen 5917
gen 5918
mp 30 5902 5919
intro 5920
+ 18 163
+ 17 4635
= 5922 5923
imp 21 5924
all 5925
+ 8 0
+ 5 4404
= 5927 5928
ind 21
+ 18 0
= 5931 1
= 18 25
= 1 4406
refl 4404
law 5935
subst 5934 4404 1 4410 5936
subst 5933 1 4404 5937 1768
add0 8
law 5939
subst 5932 8 5928 5938 5940
mp 5929 5930 5941
+ 1444 6
= 5943 1
s 19
s 5872
= 5946 1
s 20
s 5870
= 5949 1
+ 17 9
+ 99 371
= 5952 100
= 1 4649
subst 5954 4635 9 5642 4716
refl 5951
law 5956
subst 5953 9 4635 5955 5957
= 1 5952
addS 17 8
law 5960
subst 5959 5951 5948 5961 5957
subst 5950 5951 5923 5958 5962
= 5946 163
refl 5945
law 5965
subst 5964 19 20 917 5966
subst 5947 5948 5923 5963 5967
addS 18 1
law 5969
subst 5944 5945 5923 5968 5970
intro 5971
gen 5972
mp 5926 5942 5973
gen 5974
gen 5975
mp 24 5921 5976
intro 5977
+ 163 5
= 4635 5979
imp 14 5980
all 5981
= 4404 2
ind 14
+ 0 5
= 1 5985
refl 2
law 5987
subst 5986 2 1 5495 5988
subst 5473 1 2 5989 4410
mp 5983 5984 5990
= 371 1
s 13
+ 6 17
= 1 5994
spec 11 1 917
spec 10 5 5996
refl 5979
law 5998
subst 5995 5979 5993 5997 5999
= 371 163
refl 9
law 6002
subst 6001 8 13 917 6003
subst 5992 5993 5979 6000 6004
subst 4650 9 5979 6005 5642
intro 6006
gen 6007
mp 5982 5991 6008
gen 6009
mp 16 5978 6010
intro 6011
+ 6 163
s 4635
= 6013 6014
imp 10 6015
all 6016
+ 163 0
= 6018 4405
ind 10
+ 6 0
= 6021 1
subst 4599 1 4404 5937 4624
add0 163
law 6024
subst 6022 163 4405 6023 6025
mp 6019 6020 6026
+ 146 6
= 6028 1
s 7
s 4651
= 6031 1
s 9
s 371
= 6034 163
refl 6033
law 6036
subst 6035 9 4635 5955 6037
= 6031 163
refl 6030
law 6040
subst 6039 7 9 917 6041
subst 6032 6033 6014 6038 6042
addS 6 1
law 6044
subst 6029 6030 6014 6043 6045
intro 6046
gen 6047
mp 6017 6027 6048
gen 6049
mp 12 6012 6050
intro 6051
+ 0 163
= 6053 163
imp 3 6054
all 6055
+ 0 0
= 6057 0
ind 3
add0 0
law 6060
mp 6058 6059 6061
+ 0 6
= 6063 1
s 2
s 5985
= 6066 163
refl 6065
law 6068
subst 6067 2 1 917 6069
addS 0 1
law 6071
subst 6064 6065 163 6070 6072
intro 6073
gen 6074
mp 6056 6062 6075
mp 4 6052 6076"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2))))) → ((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))) → (n1 = n2))))) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (n1 = n2))))))) :=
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
