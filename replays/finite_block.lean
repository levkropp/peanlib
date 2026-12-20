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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
s 9
+ 10 1
v n5
= 11 12
imp 13 5
all 14
imp 15 5
s 3
+ 17 1
= 18 12
imp 19 5
all 20
imp 21 5
s 0
+ 23 1
v n6
* 10 25
s 26
= 24 27
imp 28 5
all 29
imp 30 5
v n7
* 1 27
+ 33 0
= 32 34
imp 35 5
all 36
imp 37 5
imp 38 5
imp 31 39
imp 40 5
* 17 25
s 42
= 24 43
imp 44 5
all 45
imp 46 5
* 1 43
+ 48 0
= 32 49
imp 50 5
all 51
imp 52 5
imp 53 5
imp 47 54
imp 55 5
= 3 0
imp 56 57
imp 41 58
imp 22 59
imp 16 60
all 61
all 62
all 63
= 18 9
imp 65 5
all 66
imp 67 5
* 17 12
s 69
= 24 70
imp 71 5
all 72
imp 73 5
* 1 70
+ 75 0
= 25 76
imp 77 5
all 78
imp 79 5
imp 80 5
imp 74 81
imp 82 5
= 24 9
imp 84 5
all 85
imp 86 5
imp 83 87
imp 68 88
all 89
all 90
v n4
= 18 92
imp 93 5
all 94
imp 95 5
imp 68 87
imp 87 68
imp 98 5
imp 97 99
imp 100 5
imp 83 101
imp 96 102
all 103
all 104
imp 91 105
imp 64 106
imp 8 107
all 108
all 109
all 110
all 111"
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
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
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
imp 229 369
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
* 283 364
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
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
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
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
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
imp 264 497
imp 229 498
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
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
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
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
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
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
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
imp 699 325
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
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 512
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 283 512
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 519 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 528 983
imp 511 984
all 985
all 986
imp 528 879
imp 511 988
all 989
all 990
= 665 512
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 325 1020
imp 511 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 519
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 325 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 512
imp 1065 89
all 1066
imp 1067 89
imp 325 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
* 6 364
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 512 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 879 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
= 665 17
imp 1101 89
all 1102
imp 1103 89
imp 1100 1104
imp 379 1105
imp 1002 1106
imp 991 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 747 423
imp 740 1114
all 1115
all 1116
= 665 127
imp 1118 89
all 1119
imp 1120 89
= 169 127
imp 1122 89
all 1123
imp 1124 89
= 7 384
imp 1126 89
all 1127
imp 1128 89
* 1 384
+ 1130 5
= 512 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
= 7 381
imp 1139 89
all 1140
imp 1141 89
* 1 381
+ 1143 5
= 512 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 37
imp 1138 1152
imp 1125 1153
imp 1121 1154
all 1155
all 1156
all 1157
= 169 425
imp 1159 89
all 1160
imp 1161 89
* 1 425
+ 1163 17
= 364 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
imp 1171 89
imp 423 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 379 1177
all 1178
imp 1158 1179
imp 1117 1180
all 1181
all 1182
all 1183
imp 423 1094
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 379 1189
all 1190
imp 423 740
imp 740 423
hyp
imp 970 879
imp 1121 1195
= 7 364
imp 1197 89
all 1198
imp 1199 89
imp 699 1200
imp 511 1201
all 1202
spec 1203 5 1194
spec 1196 1 1204
mp 740 1205 1194
mp 1151 1206 1194
intro 1207
mp 1193 1194 1208
* 6 512
s 1210
= 169 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 17
= 519 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
imp 1224 89
imp 879 1225
imp 1226 89
imp 1227 89
all 1228
* 6 519
s 1230
= 169 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 17
= 690 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
imp 1200 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 879 1250
spec 1251 1 1194
mp 423 1252 1194
= 169 957
imp 1254 89
all 1255
imp 1256 89
+ 962 17
= 519 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
= 665 364
imp 1266 89
all 1267
imp 1268 89
= 562 512
imp 1270 89
all 1271
imp 1272 89
* 561 519
s 1274
= 7 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 5
= 690 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
imp 1288 869
imp 699 1289
imp 1273 1290
imp 683 1291
= 665 519
imp 1293 89
all 1294
imp 1295 89
= 169 519
imp 1297 89
all 1298
imp 1299 89
* 283 690
s 1301
= 7 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 5
= 723 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 732 37
imp 1315 1316
imp 1300 1317
imp 1296 1318
all 1319
= 665 690
imp 1321 89
all 1322
imp 1323 89
= 169 690
imp 1325 89
all 1326
imp 1327 89
imp 1328 950
imp 1324 1329
all 1330
all 1331
spec 1332 1 1194
spec 1320 17 1333
spec 1292 5 1334
= 128 364
imp 1336 89
all 1337
imp 1338 89
+ 364 1
= 1340 5
imp 1341 89
all 1342
imp 1343 89
imp 1344 186
imp 511 1345
= 665 5
imp 1347 89
all 1348
imp 1349 89
imp 108 1350
imp 1104 1351
all 1352
spec 125 193 1194
spec 1353 112 1354
spec 1346 127 1355
mp 879 1356 1194
mp 1339 1357 1194
mp 1200 1335 1358
mp 1269 1359 1194
mp 1224 1360 1194
mp 1265 1361 1194
subst 1200 1 17 1362 1194
intro 1363
mp 1224 1194 1194
intro 1365
intro 1366
mp 1226 1194 1367
intro 1368
dne 1369
mp 1224 1364 1370
intro 1371
mp 879 1194 1194
intro 1373
intro 1374
mp 1226 1194 1375
intro 1376
dne 1377
mp 879 1372 1378
intro 1379
mp 1227 1380 1194
mp 1121 1194 1381
intro 1382
gen 1383
mp 1229 1253 1384
intro 1385
dne 1386
intro 1387
mp 1192 1209 1388
intro 1389
intro 1390
intro 1391
gen 1392
gen 1393
intro 1394
imp 528 37
imp 970 1396
imp 1125 1397
imp 1121 1398
all 1399
all 1400
all 1401
imp 1151 423
imp 740 1403
all 1404
all 1405
imp 528 423
imp 740 1407
all 1408
all 1409
imp 1125 997
imp 1121 1411
all 1412
all 1413
all 1414
imp 423 1225
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 379 1420
all 1421
imp 1415 1422
imp 1410 1423
= 690 643
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 641 1429
imp 1430 89
imp 1431 423
imp 740 1432
all 1433
all 1434
= 723 1131
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1129 1440
imp 1441 89
= 723 1144
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1142 1447
imp 1448 89
imp 1449 37
imp 1442 1450
imp 1125 1451
imp 1121 1452
all 1453
all 1454
all 1455
= 690 1164
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1162 1461
imp 1462 89
imp 1463 89
imp 423 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 379 1469
all 1470
imp 1456 1471
imp 1435 1472
all 1473
spec 1183 112 1194
spec 1474 17 1475
spec 1424 1 1476
mp 1406 1477 1194
= 112 17
imp 772 1479
imp 1288 1480
imp 995 1481
imp 1273 1482
+ 563 1
= 1484 519
imp 1485 89
all 1486
imp 1487 89
* 563 690
s 1489
= 7 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 5
= 723 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
= 127 5
imp 732 1504
imp 1503 1505
imp 1300 1506
imp 1488 1507
all 1508
spec 1332 17 1194
spec 1509 5 1510
spec 1483 1 1511
= 562 364
imp 1513 89
all 1514
imp 1515 89
= 562 5
imp 1517 89
all 1518
imp 1519 89
imp 1344 1520
imp 1516 1521
= 1484 17
imp 1523 89
all 1524
imp 1525 89
= 1484 5
imp 1527 89
all 1528
imp 1529 89
imp 108 1530
imp 1526 1531
all 1532
spec 125 168 1194
spec 1533 112 1534
spec 1522 127 1535
mp 1121 1536 1194
mp 1339 1537 1194
mp 1269 1512 1538
imp 1344 1350
imp 1269 1540
= 562 17
imp 1542 89
all 1543
imp 1544 89
imp 108 1520
imp 1545 1546
all 1547
spec 125 6 1194
spec 1548 112 1549
spec 1541 127 1550
mp 1125 1551 1194
mp 1339 1552 1194
mp 511 1539 1553
mp 970 1554 1194
mp 528 1555 1194
intro 1556
intro 1557
intro 1558
intro 1559
gen 1560
gen 1561
gen 1562
mp 1402 1478 1563
mp 1191 1395 1564
intro 1565
intro 1566
intro 1567
gen 1568
gen 1569
gen 1570
gen 1571
intro 1572
= 169 17
imp 1574 89
all 1575
imp 1576 89
spec 181 5 1194
= 25 17
imp 1579 89
all 1580
imp 1581 89
= 665 112
imp 1583 89
all 1584
imp 1585 89
imp 121 1350
imp 1586 1587
spec 1548 5 1549
spec 1588 5 1589
imp 1177 89
imp 511 1397
imp 1269 1592
all 1593
all 1594
all 1595
imp 1151 879
imp 1125 1597
all 1598
all 1599
imp 528 1200
imp 511 1601
all 1602
all 1603
imp 1100 1586
imp 423 1605
imp 1002 1606
imp 1604 1607
imp 699 879
imp 683 1609
all 1610
all 1611
all 1320
all 1613
imp 1200 1225
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1620 1545
imp 379 1621
imp 1614 1622
imp 1612 1623
all 1624
imp 732 879
imp 511 1626
all 1627
all 1628
imp 683 950
imp 995 1630
all 1631
all 1632
all 1633
imp 879 1245
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1640 1104
imp 379 1641
imp 1634 1642
imp 1629 1643
all 1644
all 1645
= 798 521
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 518 1651
imp 1652 89
imp 1653 879
imp 511 1654
all 1655
all 1656
v n11
= 1658 765
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 763 1663
imp 1664 89
= 1658 692
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 689 1670
imp 1671 89
imp 1672 37
imp 1665 1673
imp 683 1674
imp 995 1675
all 1676
all 1677
all 1678
= 723 1086
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1084 1684
imp 1685 89
imp 1686 89
imp 879 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1693 1104
imp 379 1694
imp 1679 1695
imp 1657 1696
all 1697
all 1698
all 1699
spec 1112 112 1194
spec 1700 17 1701
spec 1646 5 1702
spec 1625 5 1703
spec 1608 1 1704
mp 1600 1705 1194
mp 1596 1706 1194
mp 379 1707 1194
mp 1591 1708 1194
mp 1577 1590 1709
spec 92 5 1194
mp 1582 1710 1711
mp 1577 1578 1712
intro 1713
dne 1714
intro 1715
gen 1716
intro 1717
intro 1718
gen 1719
gen 1720
gen 1721
mp 1184 1573 1722
intro 1723
* 563 5
s 1725
= 665 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 112
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 732 325
imp 1300 1740
all 1741
all 1742
imp 1743 89
imp 1739 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
* 925 5
s 1752
= 665 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 112
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
imp 948 325
imp 1328 1767
all 1768
all 1769
imp 1770 89
imp 1766 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
* 168 798
s 1780
= 7 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 5
= 1658 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 325
imp 683 1795
all 1796
all 1797
imp 1798 89
imp 679 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
all 1807
v n12
= 1809 692
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 689 1814
imp 1815 89
imp 1816 325
imp 683 1817
all 1818
all 1819
imp 1820 89
imp 679 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
all 1829
all 1830
spec 715 127 1194
spec 1831 112 1832
spec 1808 17 1833
spec 1779 1 1834
= 562 112
imp 1836 89
all 1837
imp 1838 89
= 1484 127
imp 1840 89
all 1841
imp 1842 89
s 690
= 665 1844
imp 1845 89
all 1846
imp 1847 89
= 169 1844
imp 1849 89
all 1850
imp 1851 89
imp 1852 1026
imp 1848 1853
all 1854
all 1855
all 1856
s 519
= 169 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 1069
all 1863
all 1864
= 364 318
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 307 1870
imp 1871 89
= 7 519
imp 1873 89
all 1874
imp 1875 89
imp 1872 1876
imp 1852 1877
all 1878
all 1879
s 723
= 665 1881
imp 1882 89
all 1883
imp 1884 89
= 169 1881
imp 1886 89
all 1887
imp 1888 89
= 512 617
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 616 1894
imp 1895 89
= 512 643
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 641 1901
imp 1902 89
imp 1903 37
imp 1896 1904
imp 1889 1905
imp 1885 1906
all 1907
all 1908
all 1909
+ 925 1
= 1911 364
imp 1912 89
all 1913
imp 1914 89
imp 1910 1915
imp 1880 1916
= 7 690
imp 1918 89
all 1919
imp 1920 89
imp 325 1921
imp 1889 1922
all 1923
all 1924
s 798
= 665 1926
imp 1927 89
all 1928
imp 1929 89
= 169 1926
imp 1931 89
all 1932
imp 1933 89
imp 1934 1026
imp 1930 1935
all 1936
all 1937
all 1938
+ 1858 1
= 1940 512
imp 1941 89
all 1942
imp 1943 89
imp 1939 1944
imp 1925 1945
all 1946
spec 1077 112 1194
spec 1039 561 1948
spec 1947 5 1949
spec 1917 1 1950
imp 809 89
imp 807 1876
imp 1324 1953
= 169 723
imp 1955 89
all 1956
imp 1957 89
imp 1794 1921
imp 1958 1959
all 1960
spec 1961 5 1194
spec 1954 1 1962
mp 1300 1963 1194
imp 1794 1151
imp 1958 1965
all 1966
all 1967
= 169 798
imp 1969 89
all 1970
imp 1971 89
* 168 1658
s 1973
= 7 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 5
= 1809 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
imp 1987 528
imp 1972 1988
all 1989
all 1990
imp 624 807
imp 1324 1992
imp 1991 1993
= 169 1658
imp 1995 89
all 1996
imp 1997 89
* 168 1809
s 1999
= 7 2000
imp 2001 89
all 2002
imp 2003 89
v n13
* 1 2000
+ 2006 5
= 2005 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2004 2012
imp 2013 89
imp 2014 699
imp 1998 2015
all 2016
all 2017
imp 1151 1794
imp 1958 2019
imp 2018 2020
all 2021
* 168 2005
s 2023
= 7 2024
imp 2025 89
all 2026
imp 2027 89
v n14
* 1 2024
+ 2030 5
= 2029 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2028 2036
imp 2037 89
imp 2038 732
imp 511 2039
all 2040
all 2041
imp 528 1987
imp 740 2043
imp 2042 2044
all 2045
all 2046
* 168 2029
s 2048
= 7 2049
imp 2050 89
all 2051
imp 2052 89
v n15
* 1 2049
+ 2055 5
= 2054 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2053 2061
imp 2062 89
imp 2063 1653
imp 511 2064
all 2065
all 2066
imp 1431 2014
imp 740 2068
imp 2067 2069
all 2070
all 2071
all 2072
* 168 2054
s 2074
= 7 2075
imp 2076 89
all 2077
imp 2078 89
v n16
* 1 2075
+ 2081 5
= 2080 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2079 2087
imp 2088 89
imp 2089 528
imp 511 2090
all 2091
all 2092
imp 747 2038
imp 740 2094
imp 2093 2095
all 2096
all 2097
all 2098
all 2099
v n17
= 2101 725
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 722 2106
imp 2107 89
imp 2108 528
imp 511 2109
all 2110
all 2111
= 2054 521
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 518 2117
imp 2118 89
imp 747 2119
imp 740 2120
imp 2112 2121
all 2122
all 2123
all 2124
all 2125
all 2126
spec 756 690 1194
spec 2127 519 2128
spec 2100 112 2129
spec 2073 17 2130
spec 2047 512 2131
spec 2022 5 2132
spec 1994 1 2133
mp 1968 2134 1194
mp 1300 2135 1194
mp 325 2136 1194
mp 732 1964 2137
intro 2138
= 25 519
imp 2140 89
all 2141
imp 2142 89
= 17 1
imp 2144 89
imp 2145 1350
imp 121 2146
spec 210 5 1194
spec 2147 512 2148
= 665 6
imp 2150 89
all 2151
imp 2152 89
imp 2153 121
spec 252 5 1194
spec 2154 512 2155
mp 1862 2156 1194
mp 2143 2149 2157
mp 1952 2158 1194
mp 1300 2139 2159
mp 1068 1194 2160
intro 2161
* 1858 112
s 2163
= 1484 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 364
= 127 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
= 7 2164
imp 2178 89
all 2179
imp 2180 89
+ 2169 5
= 127 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
* 1844 127
s 2190
= 169 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 17
= 364 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
= 7 2191
imp 2205 89
all 2206
imp 2207 89
+ 2196 5
= 364 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 2216 104
imp 2204 2217
* 1881 364
s 2219
= 169 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 17
= 512 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
= 7 2220
imp 2234 89
all 2235
imp 2236 89
+ 2225 5
= 512 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 104
imp 2233 2246
all 2247
imp 970 104
imp 1265 2249
all 2250
all 2251
= 690 462
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 460 2257
imp 2258 89
= 690 617
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 616 2264
imp 2265 89
imp 2266 104
imp 2259 2267
all 2268
all 2269
all 2270
spec 630 112 1194
spec 2271 17 2272
spec 2252 512 2273
spec 2248 1 2274
spec 2218 127 2275
subst 1171 5 512 1194 1194
mp 2189 2276 2277
mp 2177 2278 1194
refl 1
law 2280
subst 842 1 127 2279 2281
subst 1876 127 1 2282 1194
mp 1068 1194 2283
intro 2284
mp 1952 2162 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
mp 1865 1951 2292
= 17 519
imp 2294 89
= 5 519
imp 2296 89
= 562 723
imp 2298 89
all 2299
imp 2300 89
= 665 723
imp 2302 89
all 2303
imp 2304 89
* 561 798
s 2306
= 7 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 5
= 1658 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
* 283 798
s 2321
= 7 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 5
= 1658 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 1479
imp 2320 2336
imp 2305 2337
imp 2301 2338
= 1484 798
imp 2340 89
all 2341
imp 2342 89
* 563 1658
s 2344
= 7 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 5
= 1809 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
imp 1987 1504
imp 2358 2359
imp 1972 2360
imp 2343 2361
all 2362
= 665 1658
imp 2364 89
all 2365
imp 2366 89
* 283 1809
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 2005 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2014 37
imp 2382 2383
imp 1998 2384
imp 2367 2385
all 2386
all 2387
spec 2388 17 1194
spec 2363 5 2389
spec 2339 1 2390
mp 1324 2391 1194
mp 1328 2392 1194
* 561 364
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 512 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 2320
imp 2301 2409
imp 2018 2410
= 169 1809
imp 2412 89
all 2413
imp 2414 89
imp 2415 2039
all 2416
all 2417
imp 1972 2043
imp 2418 2419
all 2420
imp 2063 948
imp 511 2422
all 2423
all 2424
imp 699 2014
imp 740 2426
imp 2425 2427
all 2428
all 2429
= 1658 521
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 518 2435
imp 2436 89
imp 2089 2437
imp 511 2438
all 2439
all 2440
= 723 643
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 641 2446
imp 2447 89
imp 2448 2038
imp 740 2449
imp 2441 2450
all 2451
all 2452
all 2453
* 168 2080
s 2455
= 7 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 5
= 2101 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 528
imp 511 2470
all 2471
all 2472
imp 747 2063
imp 740 2474
imp 2473 2475
all 2476
all 2477
all 2478
all 2479
v n18
= 2481 725
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 722 2486
imp 2487 89
imp 2488 528
imp 511 2489
all 2490
all 2491
= 2080 521
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 518 2497
imp 2498 89
imp 747 2499
imp 740 2500
imp 2492 2501
all 2502
all 2503
all 2504
all 2505
all 2506
spec 756 723 1194
spec 2507 690 2508
spec 2480 127 2509
spec 2454 112 2510
spec 2430 519 2511
spec 2421 17 2512
spec 2411 1 2513
mp 1991 2514 1194
mp 1324 2515 1194
mp 624 2516 1194
mp 807 2393 2517
imp 1138 2335
imp 2305 2519
imp 2018 2520
spec 2421 5 2512
spec 2521 1 2522
mp 1991 2523 1194
mp 1328 2524 1194
mp 747 2525 1194
mp 948 2518 2526
intro 2527
= 25 690
imp 2529 89
all 2530
imp 2531 89
spec 2147 519 2148
spec 2154 519 2155
mp 1852 2534 1194
mp 2532 2533 2535
mp 2297 2536 1194
mp 1328 2528 2537
mp 37 1194 2538
intro 2539
* 6 798
s 2541
= 1940 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 519
= 1658 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 1020 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 1911 793
imp 2562 89
all 2563
imp 2564 89
+ 799 512
= 798 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 2573 89
imp 1324 2574
imp 2575 89
spec 2559 17 1194
mp 1324 1194 1194
= 1911 2191
imp 2579 89
all 2580
imp 2581 89
+ 2196 512
= 364 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
* 1926 512
s 2591
= 169 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 17
= 519 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
= 7 2592
imp 2606 89
all 2607
imp 2608 89
+ 2597 5
= 519 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2617 104
imp 2605 2618
all 2619
= 169 759
imp 2621 89
all 2622
imp 2623 89
+ 764 17
= 690 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 772 104
imp 2632 2633
all 2634
all 2635
= 723 462
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 460 2641
imp 2642 89
= 723 617
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 616 2648
imp 2649 89
imp 2650 104
imp 2643 2651
all 2652
all 2653
all 2654
spec 630 127 1194
spec 2655 112 2656
spec 2636 519 2657
spec 2620 1 2658
spec 2247 364 2659
subst 1093 5 519 1194 1194
mp 2216 2660 2661
mp 2590 2662 1194
subst 2320 1 364 2663 2517
mp 2573 2578 2664
intro 2665
mp 2576 2577 2666
intro 2667
mp 2561 1194 2668
intro 2669
dne 2670
mp 37 1194 2671
intro 2672
mp 2297 2540 2673
intro 2674
dne 2675
intro 2676
= 113 690
imp 2678 89
all 2679
imp 2680 89
= 112 1
imp 2682 89
imp 2683 1520
imp 635 2684
spec 210 17 1194
spec 2685 519 2686
= 562 6
imp 2688 89
all 2689
imp 2690 89
imp 2691 635
spec 252 17 1194
spec 2692 519 2693
mp 1848 2694 1194
mp 2681 2687 2695
mp 2295 2696 1194
mp 1324 2677 2697
mp 37 1194 2698
intro 2699
= 1911 935
imp 2701 89
all 2702
imp 2703 89
+ 940 512
= 798 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 1328 2713
imp 2714 89
spec 2559 5 1194
mp 1328 1194 1194
subst 1093 17 519 1194 1194
mp 2216 2660 2718
mp 2590 2719 1194
subst 2335 1 364 2720 2526
mp 2712 2717 2721
intro 2722
mp 2715 2716 2723
intro 2724
mp 2561 1194 2725
intro 2726
dne 2727
intro 2728
mp 1328 2729 2537
mp 37 1194 2730
intro 2731
refl 5
law 2733
subst 839 5 519 1194 2734
subst 2682 519 5 2735 1194
mp 37 1194 2736
intro 2737
mp 2297 2732 2738
intro 2739
dne 2740
mp 37 1194 2741
intro 2742
mp 2295 2700 2743
intro 2744
dne 2745
intro 2746
intro 2747
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
mp 1857 2293 2753
intro 2754
mp 1743 1194 1194
intro 2756
intro 2757
mp 1745 1194 2758
intro 2759
dne 2760
mp 1743 2755 2761
intro 2762
mp 1739 1194 1194
intro 2764
intro 2765
mp 1745 1194 2766
intro 2767
dne 2768
mp 1739 2763 2769
intro 2770
mp 1746 2771 1194
mp 1843 1194 2772
intro 2773
gen 2774
mp 1748 1194 2775
intro 2776
dne 2777
mp 1839 1194 2778
intro 2779
gen 2780
mp 1751 1835 2781
intro 2782
dne 2783
intro 2784
intro 2785
intro 2786
intro 2787
gen 2788
gen 2789
gen 2790
gen 2791
gen 2792
mp 1113 1724 2793
intro 2794
imp 511 1045
all 2796
all 2797
= 113 561
imp 2799 89
all 2800
imp 2801 89
imp 1031 2802
imp 2798 2803
all 2804
all 2805
all 2806
imp 1077 2807
all 2808
= 7 0
imp 2810 89
all 2811
imp 2812 89
imp 325 2813
imp 511 2814
all 2815
all 2816
= 113 0
imp 2818 89
all 2819
imp 2820 89
imp 1031 2821
imp 2817 2822
all 2823
all 2824
all 2825
ind 1077
= 17 0
imp 2828 89
* 51 17
s 2830
= 7 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 5
= 112 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
all 2845
imp 1872 89
all 2847
imp 2848 89
all 2849
spec 335 5 1194
spec 2850 1 2851
spec 333 0 2852
= 128 0
imp 2854 89
all 2855
imp 2856 89
spec 181 1 1194
= 169 0
imp 2859 89
all 2860
imp 2861 89
imp 97 186
imp 2862 2863
spec 1353 0 1354
spec 2864 1 2865
= 216 364
imp 2867 89
all 2868
imp 2869 89
* 51 112
s 2871
= 7 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 5
= 127 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 2813
imp 2870 2886
imp 747 2813
imp 683 2888
all 2889
spec 2890 0 1194
spec 2887 1 2891
= 0 112
imp 2893 89
= 2 127
imp 2895 89
all 2896
imp 2897 89
= 0 1
imp 2899 89
imp 2900 229
imp 97 2901
spec 210 0 1194
spec 2902 112 2903
spec 97 112 1194
mp 2898 2904 2905
= 112 0
refl 0
law 2908
subst 191 0 112 1194 2909
mp 2907 1194 2910
intro 2911
mp 2894 2906 2912
mp 359 2892 2913
mp 2844 2914 1194
mp 2813 2866 2915
spec 97 1 1194
mp 97 2916 2917
mp 180 2858 2918
intro 2919
dne 2920
mp 2857 1194 2921
intro 2922
gen 2923
mp 2846 2853 2924
intro 2925
dne 2926
mp 2821 1194 2927
intro 2928
= 8 0
imp 2930 89
all 2931
imp 2932 89
refl 17
law 2934
subst 891 17 0 1194 2935
spec 97 0 1194
subst 2933 0 17 2936 2937
mp 2821 1194 2938
intro 2939
mp 2829 2929 2940
intro 2941
dne 2942
intro 2943
intro 2944
gen 2945
gen 2946
gen 2947
mp 2826 2827 2948
= 112 193
imp 2950 89
all 2951
spec 198 17 1194
mp 2829 2953 1194
= 128 563
imp 2955 89
all 2956
imp 2957 89
= 8 925
imp 2959 89
all 2960
imp 2961 89
refl 112
law 2963
subst 971 112 193 1194 2964
= 169 561
imp 2966 89
all 2967
imp 2968 89
imp 2969 1153
imp 1057 2970
all 2971
all 2972
all 2973
= 7 1858
imp 2975 89
all 2976
imp 2977 89
imp 747 2978
imp 586 2979
all 2980
all 2981
= 7 798
imp 2983 89
all 2984
imp 2985 89
imp 325 2986
imp 511 2987
all 2988
all 2989
imp 1031 2681
imp 2990 2991
all 2992
all 2993
all 2994
= 7 1658
imp 2996 89
all 2997
imp 2998 89
imp 325 2999
imp 511 3000
all 3001
all 3002
= 113 723
imp 3004 89
all 3005
imp 3006 89
imp 1031 3007
imp 3003 3008
all 3009
all 3010
all 3011
= 512 318
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 307 3017
imp 3018 89
= 7 1844
imp 3020 89
all 3021
imp 3022 89
imp 3019 3023
imp 2969 3024
all 3025
all 3026
= 665 563
imp 3028 89
all 3029
imp 3030 89
= 519 617
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 616 3036
imp 3037 89
= 519 643
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 641 3043
imp 3044 89
imp 3045 37
imp 3038 3046
imp 916 3047
imp 3031 3048
all 3049
all 3050
all 3051
imp 3052 933
imp 3027 3053
imp 3012 3054
= 7 1809
imp 3056 89
all 3057
imp 3058 89
imp 325 3059
imp 511 3060
all 3061
all 3062
= 113 798
imp 3064 89
all 3065
imp 3066 89
imp 1031 3067
imp 3063 3068
all 3069
all 3070
all 3071
= 7 1881
imp 3073 89
all 3074
imp 3075 89
imp 325 3076
imp 916 3077
all 3078
all 3079
= 665 1858
imp 3081 89
all 3082
imp 3083 89
imp 1053 3084
imp 3080 3085
imp 3072 3086
all 3087
= 7 2005
imp 3089 89
all 3090
imp 3091 89
imp 325 3092
imp 511 3093
all 3094
all 3095
= 113 1658
imp 3097 89
all 3098
imp 3099 89
imp 1031 3100
imp 3096 3101
all 3102
all 3103
all 3104
= 7 1926
imp 3106 89
all 3107
imp 3108 89
imp 325 3109
imp 916 3110
all 3111
all 3112
imp 1053 1848
imp 3113 3114
imp 3105 3115
all 3116
all 3117
spec 1063 127 1194
spec 3118 1 3119
spec 3088 17 3120
spec 3055 5 3121
mp 2995 3122 1194
imp 1151 3023
imp 740 3124
all 3125
all 3126
subst 3127 112 193 1194 1194
mp 2982 3123 3128
subst 1402 112 193 1194 1194
mp 2974 3129 3130
subst 2962 193 112 2965 3131
mp 2958 1194 3132
intro 3133
gen 3134
mp 2952 2954 3135
intro 3136
dne 3137
mp 2802 1194 3138
intro 3139
= 8 563
imp 3141 89
all 3142
imp 3143 89
spec 97 283 1194
subst 3144 0 17 2936 3145
mp 2802 1194 3146
intro 3147
mp 2829 3140 3148
intro 3149
dne 3150
intro 3151
intro 3152
gen 3153
gen 3154
gen 3155
intro 3156
gen 3157
mp 2809 2949 3158
mp 1078 2795 3159
intro 3160
* 561 17
s 3162
= 7 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 5
= 112 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 3176 89
all 3177
spec 333 17 2852
= 1 723
= 5 364
imp 3180 3181
imp 3180 89
imp 3183 104
imp 3184 89
imp 3182 3185
imp 3186 89
imp 3187 89
imp 772 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 325 3193
imp 1328 3194
all 3195
all 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
= 1 798
imp 3203 809
imp 3203 89
imp 3205 104
imp 3206 89
imp 3204 3207
imp 3208 89
imp 3209 89
imp 1315 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 325 3215
imp 511 3216
all 3217
all 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
= 1 1658
imp 3226 809
imp 3226 89
imp 3228 104
imp 3229 89
imp 3227 3230
imp 3231 89
imp 3232 89
imp 807 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 325 3238
imp 511 3239
all 3240
all 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
all 3248
imp 2335 816
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 325 3254
imp 511 3255
all 3256
all 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
all 3264
all 3265
= 1809 800
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 797 3271
imp 3272 89
imp 3273 816
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 325 3278
imp 511 3279
all 3280
all 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
all 3288
all 3289
all 3290
spec 857 17 1194
spec 3291 5 3292
spec 3266 127 3293
spec 3249 1 3294
spec 3225 112 3295
= 1484 925
imp 3297 89
all 3298
imp 3299 89
= 1911 1858
imp 3301 89
all 3302
imp 3303 89
imp 1328 1021
all 3305
all 3306
imp 1958 1026
imp 2305 3308
all 3309
all 3310
all 3311
imp 3312 89
imp 3307 3313
imp 3314 89
+ 512 1
= 3316 519
imp 3317 89
all 3318
imp 3319 89
+ 519 1
= 3321 5
imp 3322 89
all 3323
imp 3324 89
= 1940 6
imp 3326 89
all 3327
imp 3328 89
imp 3325 3329
spec 175 364 1194
spec 3330 512 3331
imp 1872 2986
imp 1958 3333
all 3334
all 3335
= 665 798
imp 3337 89
all 3338
imp 3339 89
imp 1972 1905
imp 3340 3341
all 3342
all 3343
all 3344
= 3321 690
imp 3346 89
all 3347
imp 3348 89
imp 3345 3349
imp 3336 3350
imp 1972 3000
all 3352
all 3353
imp 1998 1026
imp 2367 3355
all 3356
all 3357
all 3358
+ 690 1
= 3360 723
imp 3361 89
all 3362
imp 3363 89
imp 3359 3364
imp 3354 3365
all 3366
spec 3071 364 1194
spec 3367 5 3368
spec 3351 1 3369
mp 3307 3370 1194
mp 3312 3371 1194
mp 3320 3332 3372
intro 3373
mp 3312 1194 1194
intro 3375
intro 3376
mp 3314 1194 3377
intro 3378
dne 3379
mp 3312 3374 3380
intro 3381
mp 3307 1194 1194
intro 3383
intro 3384
mp 3314 1194 3385
intro 3386
dne 3387
mp 3307 3382 3388
intro 3389
* 925 127
s 3391
= 665 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 112
= 364 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
imp 1889 997
imp 1885 3406
all 3407
all 3408
all 3409
imp 528 3076
imp 1852 3411
all 3412
all 3413
imp 699 3109
imp 1889 3415
all 3416
all 3417
imp 1934 1317
imp 1930 3419
all 3420
all 3421
all 3422
* 1858 364
s 3424
= 7 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 5
= 512 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3203 869
imp 3439 3207
imp 3440 89
imp 3441 89
imp 1315 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 747 3447
imp 1958 3448
all 3449
all 3450
imp 747 2986
imp 1958 3452
all 3453
all 3454
imp 1972 1153
imp 3340 3456
all 3457
all 3458
all 3459
imp 3460 89
imp 3455 3461
imp 3462 89
imp 3451 3463
imp 3438 3464
imp 3423 3465
imp 3418 3466
imp 1934 921
all 3468
all 3469
s 1658
= 665 3471
imp 3472 89
all 3473
imp 3474 89
= 169 3471
imp 3476 89
all 3477
imp 3478 89
imp 3479 950
imp 3475 3480
all 3481
all 3482
all 3483
* 1844 512
s 3485
= 7 3486
imp 3487 89
all 3488
imp 3489 89
* 1 3486
+ 3491 5
= 519 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
imp 1151 983
imp 1972 3500
all 3501
all 3502
imp 1972 1597
all 3504
all 3505
imp 1998 1397
imp 2367 3507
all 3508
all 3509
all 3510
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3503 3514
imp 3499 3515
imp 3484 3516
imp 3470 3517
all 3518
imp 948 920
imp 916 3520
all 3521
all 3522
imp 1794 37
imp 2335 3524
imp 933 3525
imp 929 3526
all 3527
all 3528
all 3529
imp 2335 978
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 528 3535
imp 511 3536
all 3537
all 3538
imp 3539 1005
imp 772 3540
imp 3530 3541
imp 3523 3542
all 3543
all 3544
imp 1794 920
imp 916 3546
all 3547
all 3548
* 283 1658
s 3550
= 7 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 5
= 1809 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 1987 37
imp 3564 3565
imp 933 3566
imp 929 3567
all 3568
all 3569
all 3570
= 690 521
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 518 3576
imp 3577 89
imp 3564 978
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3578 3583
imp 511 3584
all 3585
all 3586
imp 3578 879
imp 511 3588
all 3589
all 3590
= 723 765
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 763 3596
imp 3597 89
= 723 692
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 689 3603
imp 3604 89
imp 3605 37
imp 3598 3606
imp 683 3607
imp 995 3608
all 3609
all 3610
all 3611
imp 3612 89
imp 3591 3613
imp 3614 89
imp 3587 3615
imp 1315 3616
imp 3571 3617
imp 3549 3618
all 3619
all 3620
all 3621
imp 1987 920
imp 916 3623
all 3624
all 3625
imp 933 2384
imp 929 3627
all 3628
all 3629
all 3630
imp 2382 978
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 528 3636
imp 511 3637
all 3638
all 3639
imp 3640 1005
imp 807 3641
imp 3631 3642
imp 3626 3643
all 3644
all 3645
all 3646
all 3647
= 2005 725
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 722 3653
imp 3654 89
imp 3655 920
imp 916 3656
all 3657
all 3658
= 2029 800
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 797 3664
imp 3665 89
= 2029 941
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 939 3671
imp 3672 89
imp 3673 37
imp 3666 3674
imp 933 3675
imp 929 3676
all 3677
all 3678
all 3679
= 1658 963
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 961 3685
imp 3686 89
imp 3666 978
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 528 3692
imp 511 3693
all 3694
all 3695
imp 3696 1005
imp 3687 3697
imp 3680 3698
imp 3659 3699
all 3700
all 3701
all 3702
all 3703
all 3704
spec 1015 127 1194
spec 3705 112 3706
spec 3648 5 3707
spec 3622 1 3708
spec 3545 364 3709
spec 3519 512 3710
spec 3467 17 3711
mp 3414 3712 1194
mp 3410 3713 1194
mp 3405 3714 1194
mp 3197 3715 1194
mp 3315 3390 3716
mp 3304 1194 3717
intro 3718
gen 3719
mp 3199 1194 3720
intro 3721
dne 3722
mp 3300 1194 3723
intro 3724
gen 3725
mp 3202 3296 3726
intro 3727
dne 3728
mp 567 1194 3729
intro 3730
gen 3731
mp 3178 3179 3732
intro 3733
dne 3734
intro 3735
intro 3736
intro 3737
gen 3738
gen 3739
gen 3740
gen 3741
mp 1064 3161 3742
intro 3743
imp 2320 781
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 772 3749
imp 995 3750
= 1 512
imp 3752 3181
imp 3752 89
imp 3754 104
imp 3755 89
imp 3753 3756
imp 3757 89
imp 3758 89
imp 3564 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 732 3764
imp 1300 3765
all 3766
spec 3767 5 1194
spec 3751 1 3768
mp 511 3769 1194
mp 528 3770 1194
imp 891 89
= 8 364
imp 3773 89
all 3774
imp 3775 89
= 1340 512
imp 3777 89
all 3778
imp 3779 89
= 25 512
imp 3781 89
all 3782
imp 3783 89
imp 3181 971
imp 3181 89
imp 3786 842
imp 3787 89
imp 3785 3788
imp 3789 89
imp 3790 1068
imp 899 3791
imp 3784 3792
imp 3780 3793
imp 809 773
imp 1952 842
imp 3796 89
imp 3795 3797
imp 3798 89
imp 3799 1876
imp 3786 3800
imp 2143 3801
imp 3320 3802
all 3803
imp 2296 839
imp 2297 842
imp 3806 89
imp 3805 3807
imp 3808 89
imp 3809 1921
imp 868 3810
imp 2532 3811
imp 2681 3812
all 3813
all 3814
spec 886 127 1194
spec 3815 112 3816
spec 3804 1 3817
spec 3794 5 3818
= 1484 6
imp 3820 89
all 3821
imp 3822 89
imp 3823 1344
spec 252 112 1194
spec 3824 127 3825
* 925 723
s 3827
= 562 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 127
= 798 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
= 1911 925
imp 3842 89
all 3843
imp 3844 89
= 1940 1858
imp 3846 89
all 3847
imp 3848 89
* 1858 798
s 3850
= 7 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 5
= 1658 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3864 1044
imp 3849 3865
imp 1987 2978
imp 1852 3867
all 3868
spec 3869 364 1194
spec 3866 112 3870
spec 92 563 1194
mp 3845 3871 3872
mp 3841 3873 1194
mp 567 3826 3874
mp 1339 3819 3875
= 7 563
imp 3877 89
all 3878
imp 3879 89
spec 252 1 1194
spec 251 127 3881
= 562 1858
imp 3883 89
all 3884
imp 3885 89
imp 2320 1044
imp 3886 3887
spec 3869 17 1194
spec 3888 1 3889
= 3316 925
imp 3891 89
all 3892
imp 3893 89
= 562 519
imp 3895 89
all 3896
imp 3897 89
imp 3325 1520
imp 3898 3899
spec 1533 364 1534
spec 3900 563 3901
mp 995 3902 1194
spec 102 364 1194
mp 3894 3903 3904
mp 929 3890 3905
mp 807 3906 1194
mp 3880 3882 3907
mp 3776 3876 3908
= 17 364
imp 1520 2683
spec 189 17 1194
spec 3911 364 3912
mp 995 3913 1194
= 562 793
imp 3915 89
all 3916
imp 3917 89
+ 799 127
= 798 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
= 112 512
imp 3864 3927
imp 2320 3928
imp 3849 3929
imp 3886 3930
= 1484 1844
imp 3932 89
all 3933
imp 3934 89
imp 1852 2360
imp 3935 3936
all 3937
imp 1889 2384
imp 1885 3939
all 3940
all 3941
spec 3942 17 1194
spec 3938 364 3943
spec 3931 112 3944
mp 929 3945 3905
mp 3845 3946 3872
subst 2320 1 112 1194 1194
mp 3926 3947 3948
mp 3841 3949 1194
mp 3910 3914 3950
intro 3951
mp 3772 3909 3952
mp 977 3953 1194
intro 3954
mp 977 1194 1194
intro 3956
intro 3957
mp 979 1194 3958
intro 3959
dne 3960
mp 977 3955 3961
intro 3962
mp 807 1194 1194
intro 3964
intro 3965
mp 979 1194 3966
intro 3967
dne 3968
mp 807 3963 3969
intro 3970
mp 980 3971 1194
mp 511 1194 3972
intro 3973
gen 3974
mp 982 3771 3975
intro 3976
dne 3977
intro 3978
intro 3979
gen 3980
gen 3981
mp 991 1194 3982
* 561 690
s 3984
= 7 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 5
= 723 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
imp 2358 3759
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 3998 4003
imp 3898 4004
imp 2382 816
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 948 4010
imp 1328 4011
all 4012
spec 4013 17 1194
spec 4005 1 4014
mp 995 4015 1194
mp 772 4016 1194
* 561 1658
s 4018
= 7 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 5
= 1809 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 3752 3910
imp 3754 2144
imp 4034 89
imp 4033 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 89
all 4041
= 169 1302
imp 4043 89
all 4044
imp 4045 89
+ 1307 17
= 723 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
= 562 690
imp 4055 89
all 4056
imp 4057 89
* 561 723
s 4059
= 7 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 5
= 798 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
* 563 1809
s 4074
= 7 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 5
= 2005 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 816
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4073 4093
imp 4058 4094
* 283 2005
s 4096
= 7 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 5
= 2029 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
= 1 690
imp 4111 2296
imp 4111 89
imp 4113 104
imp 4114 89
imp 4112 4115
imp 4116 89
imp 4117 89
imp 4110 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 1794 4123
imp 1958 4124
all 4125
spec 4126 17 1194
spec 4095 5 4127
mp 1296 4128 1194
mp 4054 4129 1194
= 562 1844
imp 4131 89
all 4132
imp 4133 89
= 1911 1881
imp 4135 89
all 4136
imp 4137 89
= 1484 1881
imp 4139 89
all 4140
imp 4141 89
* 925 1809
s 4143
= 7 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 5
= 2005 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
= 364 127
imp 4088 4158
imp 4157 4159
imp 4142 4160
imp 4138 4161
= 1940 1926
imp 4163 89
all 4164
imp 4165 89
* 1858 2005
s 4167
= 7 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 5
= 2029 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
= 512 5
imp 2038 4182
imp 4181 4183
imp 1934 4184
imp 4166 4185
all 4186
* 283 2029
s 4188
= 7 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 5
= 2054 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 2063 37
imp 4202 4203
imp 3479 4204
imp 3475 4205
all 4206
all 4207
spec 4208 127 1194
spec 4187 112 4209
spec 4162 1 4210
= 3360 1844
imp 4212 89
all 4213
imp 4214 89
= 1484 690
imp 4216 89
all 4217
imp 4218 89
= 1911 723
imp 4220 89
all 4221
imp 4222 89
+ 723 1
= 4224 5
imp 4225 89
all 4226
imp 4227 89
= 1911 5
imp 4229 89
all 4230
imp 4231 89
imp 4228 4232
imp 4223 4233
= 1940 17
imp 4235 89
all 4236
imp 4237 89
= 1940 5
imp 4239 89
all 4240
imp 4241 89
imp 108 4242
imp 4238 4243
all 4244
spec 125 561 1194
spec 4245 519 4246
spec 4234 1858 4247
mp 4219 4248 1194
spec 102 519 1194
mp 4215 4249 4250
mp 3935 4211 4251
= 1484 723
imp 4253 89
all 4254
imp 4255 89
imp 4228 1530
imp 4256 4257
= 1911 17
imp 4259 89
all 4260
imp 4261 89
imp 108 4232
imp 4262 4263
all 4264
spec 125 283 1194
spec 4265 519 4266
spec 4258 1858 4267
mp 4058 4268 1194
mp 4215 4269 4250
mp 4134 4252 4270
imp 809 3910
imp 1952 37
imp 4273 89
imp 4272 4274
imp 4275 89
= 17 512
imp 4277 89
imp 2294 3752
imp 2295 839
imp 4280 89
imp 4279 4281
imp 4282 89
imp 2296 3752
imp 4284 3807
imp 4285 89
imp 4286 37
imp 4283 4287
imp 1952 4288
imp 4278 4289
= 112 519
imp 4291 89
= 112 690
imp 4293 808
imp 4293 89
imp 4295 891
imp 4296 89
imp 4294 4297
imp 4298 89
= 5 690
imp 4300 808
imp 4300 89
imp 4302 842
imp 4303 89
imp 4301 4304
imp 4305 89
= 112 5
imp 4306 4307
imp 4299 4308
imp 2297 4309
imp 4292 4310
all 4311
= 17 690
imp 4313 89
= 17 723
imp 4315 4111
imp 4315 89
imp 4317 839
imp 4318 89
imp 4316 4319
imp 4320 89
= 5 723
imp 4322 4111
imp 4322 89
imp 4324 842
imp 4325 89
imp 4323 4326
imp 4327 89
imp 4328 37
imp 4321 4329
imp 4302 4330
imp 4314 4331
all 4332
all 4333
= 17 798
imp 4335 891
imp 4335 89
imp 4337 839
imp 4338 89
imp 4336 4339
imp 4340 89
= 5 798
imp 4342 891
imp 4342 89
imp 4344 842
imp 4345 89
imp 4343 4346
imp 4347 89
imp 4348 37
imp 4341 4349
imp 871 4350
imp 889 4351
all 4352
all 4353
all 4354
spec 911 512 1194
spec 4355 364 4356
spec 4334 5 4357
spec 4312 1 4358
spec 4290 17 4359
= 127 519
= 364 1
imp 4362 89
imp 4232 4363
spec 189 127 1194
spec 4364 519 4365
mp 4219 4366 1194
* 1844 1658
s 4368
= 1911 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 512
= 1809 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
= 1911 2345
imp 4383 89
all 4384
imp 4385 89
+ 2350 512
= 1809 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
+ 1844 1
= 4395 1844
imp 4396 89
all 4397
imp 4398 89
+ 1881 1
= 4400 1881
imp 4401 89
all 4402
imp 4403 89
* 1881 1809
s 4405
= 7 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 5
= 2005 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 364 690
imp 4419 4420
imp 4157 4421
imp 4404 4422
imp 4138 4423
spec 4187 519 4209
spec 4424 364 4425
mp 3935 4426 4251
spec 92 1858 1194
mp 4399 4427 4428
subst 4157 5 364 1194 1194
mp 4394 4429 4430
mp 4382 4431 1194
mp 4361 4367 4432
intro 4433
mp 3786 4360 4434
= 127 1
imp 4436 89
imp 1530 4437
spec 189 112 1194
spec 4438 519 4439
mp 4058 4440 1194
= 1911 4019
imp 4442 89
all 4443
imp 4444 89
+ 4024 512
= 1809 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
= 127 690
imp 4419 4454
imp 4088 4455
imp 4404 4456
imp 4142 4457
= 1911 1926
imp 4459 89
all 4460
imp 4461 89
* 925 2005
s 4463
= 7 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 5
= 2029 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
= 364 5
imp 2038 4478
imp 4477 4479
imp 1934 4480
imp 4462 4481
all 4482
spec 4208 112 1194
spec 4483 519 4484
spec 4458 364 4485
mp 4134 4486 4270
mp 4399 4487 4428
subst 4088 1 364 1194 1194
mp 4453 4488 4489
mp 4382 4490 1194
mp 4291 4441 4491
intro 4492
mp 776 4435 4493
mp 4276 4494 1194
mp 4037 4495 1194
subst 4157 5 1 4496 1194
mp 2358 4271 4497
mp 4032 4498 1194
intro 4499
mp 4037 1194 1194
intro 4501
intro 4502
mp 4039 1194 4503
intro 4504
dne 4505
mp 4037 4500 4506
intro 4507
mp 4032 1194 1194
intro 4509
intro 4510
mp 4039 1194 4511
intro 4512
dne 4513
mp 4032 4508 4514
intro 4515
mp 4040 4516 1194
mp 838 1194 4517
intro 4518
gen 4519
mp 4042 4130 4520
intro 4521
dne 4522
intro 4523
mp 780 1194 1194
intro 4525
intro 4526
mp 3745 1194 4527
intro 4528
dne 4529
mp 780 4524 4530
intro 4531
mp 2320 1194 1194
intro 4533
intro 4534
mp 3745 1194 4535
intro 4536
dne 4537
mp 2320 4532 4538
intro 4539
mp 3746 4540 1194
mp 1479 1194 4541
intro 4542
gen 4543
mp 3748 4017 4544
intro 4545
dne 4546
intro 4547
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
mp 1002 3983 4554
intro 4555
intro 4556
intro 4557
intro 4558
intro 4559
gen 4560
gen 4561
gen 4562
gen 4563
gen 4564
gen 4565
gen 4566
mp 1016 3744 4567
intro 4568
mp 900 1194 1194
intro 4570
intro 4571
mp 902 1194 4572
intro 4573
dne 4574
mp 899 4575 1194
mp 894 1194 1194
intro 4577
intro 4578
mp 896 1194 4579
intro 4580
dne 4581
mp 893 4582 1194
subst 842 1 17 4583 2281
subst 2682 1 5 4576 4584
mp 37 1194 4585
intro 4586
mp 898 1194 1194
intro 4588
intro 4589
mp 902 1194 4590
intro 4591
dne 4592
mp 774 4593 1194
subst 2682 1 112 4594 4584
mp 888 1194 4595
intro 4596
dne 4597
mp 37 1194 4598
intro 4599
mp 899 4587 4600
intro 4601
dne 4602
mp 37 1194 4603
intro 4604
mp 892 1194 1194
intro 4606
intro 4607
mp 896 1194 4608
intro 4609
dne 4610
mp 890 4611 1194
subst 842 1 5 4576 2281
subst 2144 1 112 4612 4613
mp 869 1194 4614
intro 4615
dne 4616
mp 37 1194 4617
intro 4618
subst 839 5 127 1194 2734
subst 2682 127 5 4620 1194
mp 37 1194 4621
intro 4622
mp 899 4619 4623
intro 4624
dne 4625
mp 37 1194 4626
intro 4627
mp 893 4605 4628
intro 4629
dne 4630
intro 4631
intro 4632
intro 4633
intro 4634
gen 4635
gen 4636
gen 4637
gen 4638
gen 4639
mp 912 4569 4640
intro 4641
mp 872 1194 1194
intro 4643
intro 4644
mp 874 1194 4645
intro 4646
dne 4647
mp 871 4648 1194
subst 842 1 5 4649 2281
spec 2147 112 2148
mp 866 4651 1194
mp 871 4652 1194
subst 1200 5 1 4650 4653
mp 879 1194 4654
intro 4655
mp 870 1194 1194
intro 4657
intro 4658
mp 874 1194 4659
intro 4660
dne 4661
mp 869 4662 1194
subst 842 1 17 4663 2281
spec 2685 112 2686
mp 862 4665 1194
subst 891 17 112 1194 2935
subst 2144 112 17 4667 1194
mp 867 1194 4668
intro 4669
mp 889 4666 4670
subst 1200 17 1 4664 4671
mp 879 1194 4672
intro 4673
mp 871 4656 4674
intro 4675
dne 4676
intro 4677
intro 4678
intro 4679
intro 4680
gen 4681
gen 4682
gen 4683
gen 4684
mp 887 4642 4685
intro 4686
imp 1315 3759
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 379 4695
all 4696
imp 2335 4118
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 325 4702
imp 511 4703
all 4704
all 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4697 4712
imp 808 774
imp 4714 813
imp 4715 89
imp 4716 89
imp 807 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 379 4725
all 4726
imp 3180 809
imp 4728 3185
imp 4729 89
imp 4730 89
imp 3564 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 325 4736
imp 511 4737
all 4738
all 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4727 4746
all 4747
imp 2335 781
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 379 4756
all 4757
imp 325 4010
imp 511 4759
all 4760
all 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4758 4768
all 4769
all 4770
= 1809 765
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 763 4776
imp 4777 89
imp 4778 781
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 379 4786
all 4787
imp 3666 816
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 325 4793
imp 511 4794
all 4795
all 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4788 4803
all 4804
all 4805
all 4806
spec 836 127 1194
spec 4807 112 4808
spec 4771 17 4809
spec 4748 5 4810
spec 4713 1 4811
imp 528 89
all 4813
imp 699 89
all 4815
imp 4816 89
= 723 318
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 307 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
all 4827
spec 335 364 1194
spec 4828 127 4829
spec 4817 1 4830
imp 3998 3759
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 3790 89
all 4840
imp 4277 773
imp 4278 842
imp 4843 89
imp 4842 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4291 839
imp 4292 842
imp 4851 89
imp 4850 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
all 4857
spec 852 1 1194
spec 851 127 4859
spec 4858 112 4860
spec 4849 1 4861
* 563 723
s 4863
= 7 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 5
= 798 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 816
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
spec 4883 1 1194
imp 2632 4840
imp 4887 89
spec 4834 5 1194
mp 2632 1194 1194
mp 3790 4890 1194
intro 4891
mp 4888 4889 4892
intro 4893
mp 4836 4886 4894
intro 4895
mp 4885 1194 4896
intro 4897
gen 4898
mp 4841 4862 4899
intro 4900
dne 4901
mp 4839 1194 4902
intro 4903
gen 4904
mp 4814 4831 4905
intro 4906
dne 4907
intro 4908
gen 4909
mp 791 4812 4910
gen 4911
gen 4912
gen 4913
gen 4914
gen 4915
mp 858 4687 4916
intro 4917
imp 1479 89
imp 1479 842
= 1 1
imp 4919 4921
imp 4922 89
imp 4920 4923
imp 4924 89
spec 847 1 1194
mp 1479 1194 1194
intro 4927
dne 4928
intro 4929
mp 4920 1194 4930
intro 2281
mp 4922 4931 4932
intro 4933
mp 4925 4926 4934
intro 4935
mp 849 1194 4936
intro 4937
= 5 5
imp 1479 4939
imp 4919 104
imp 4941 89
imp 4940 4942
imp 4943 89
spec 847 5 1194
intro 2734
mp 4940 1194 4946
mp 4941 4947 4930
intro 4948
mp 4944 4945 4949
intro 4950
mp 849 1194 4951
intro 4952
mp 4919 4938 4953
intro 4954
dne 4955
gen 4956
gen 4957
gen 4958
gen 4959
mp 853 4918 4960
intro 4961
= 7 168
imp 4963 89
all 4964
imp 4965 89
imp 4966 789
all 4967
imp 916 822
all 4969
all 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4968 4977
imp 832 4978
all 4979
imp 970 978
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 2813 4988
all 4989
imp 325 4692
imp 2862 4991
all 4992
all 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 4990 5000
ind 832
= 0 318
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 307 5007
imp 5008 89
imp 5009 786
imp 2862 5010
all 5011
all 5012
imp 5013 89
all 5014
imp 5015 89
spec 4998 0 1194
* 168 0
s 5018
= 7 5019
imp 5020 89
all 5021
imp 5022 89
* 1 5019
+ 5024 5
= 0 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5023 5030
imp 5031 89
imp 5032 4985
imp 2862 5033
all 5034
all 5035
spec 5014 0 1194
= 2 17
imp 5038 89
all 5039
imp 5040 89
= 665 0
imp 5042 89
all 5043
imp 5044 89
imp 97 1350
imp 5045 5046
spec 1548 0 1549
spec 5047 5 5048
mp 2862 5049 1194
spec 97 5 1194
mp 5041 5050 5051
mp 1577 1578 5052
intro 5053
dne 5054
intro 5055
intro 5056
gen 5057
gen 5058
mp 5036 5037 5059
intro 5060
mp 5016 5017 5061
intro 5062
intro 5063
mp 5001 5002 5064
imp 287 4695
spec 5066 1 1194
= 25 168
imp 5068 89
all 5069
imp 5070 89
imp 121 186
imp 740 5072
spec 1353 5 1354
spec 5073 6 5074
mp 379 5075 1194
spec 102 5 1194
mp 5071 5076 5077
mp 4966 5067 5078
intro 5079
gen 5080
mp 791 1194 5081
imp 933 4703
all 5083
all 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 3180 4300
imp 5092 3185
imp 5093 89
imp 5094 89
imp 3564 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 325 5100
imp 1862 5101
all 5102
all 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 1503 3759
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
= 665 283
imp 5118 89
all 5119
imp 5120 89
imp 821 89
all 5122
imp 5123 89
imp 920 5124
spec 5125 17 1194
spec 92 168 1194
mp 5121 5126 5127
imp 3203 4322
imp 5129 3207
imp 5130 89
imp 5131 89
imp 2382 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 325 5137
imp 1852 5138
all 5139
all 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 528 325
imp 1328 5148
all 5149
all 5150
imp 5151 89
imp 1766 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
* 1858 5
s 5160
= 665 5161
imp 5162 89
all 5163
imp 5164 89
* 1 5161
+ 5166 112
= 17 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
imp 1958 700
all 5175
all 5176
imp 5177 89
imp 5174 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 683 1740
all 5187
all 5188
imp 5189 89
imp 679 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
all 5198
= 798 692
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 689 5204
imp 5205 89
imp 5206 325
imp 683 5207
all 5208
all 5209
imp 5210 89
imp 679 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
all 5219
all 5220
spec 715 17 1194
spec 5221 5 5222
spec 5199 112 5223
spec 5186 1 5224
imp 3226 4342
imp 5226 3230
imp 5227 89
imp 5228 89
imp 4110 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 325 5234
imp 1889 5235
all 5236
all 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 1 1809
= 5 1658
imp 5245 5246
imp 5245 89
imp 5248 104
imp 5249 89
imp 5247 5250
imp 5251 89
imp 5252 89
imp 4202 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 325 5258
imp 1934 5259
all 5260
all 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 1872 5234
imp 1889 5269
all 5270
all 5271
imp 5272 89
all 5273
imp 5274 89
spec 5266 5 1194
spec 5273 1 1194
* 561 2005
s 5278
= 7 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 5
= 2029 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 5229
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 772 5297
imp 2305 5298
imp 732 5258
imp 1972 5300
all 5301
spec 5302 5 1194
spec 5299 1 5303
mp 1328 5304 1194
imp 732 1151
imp 1972 5306
all 5307
all 5308
imp 948 528
imp 1998 5310
all 5311
all 5312
imp 624 772
imp 2305 5314
imp 5313 5315
imp 1794 699
imp 2415 5317
all 5318
all 5319
imp 1151 732
imp 1972 5321
imp 5320 5322
all 5323
imp 1987 732
imp 511 5325
all 5326
all 5327
imp 528 948
imp 740 5329
imp 5328 5330
all 5331
all 5332
imp 2014 1653
imp 511 5334
all 5335
all 5336
imp 1431 1794
imp 740 5338
imp 5337 5339
all 5340
all 5341
all 5342
imp 2038 528
imp 511 5344
all 5345
all 5346
imp 747 1987
imp 740 5348
imp 5347 5349
all 5350
all 5351
all 5352
all 5353
= 2054 725
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 722 5359
imp 5360 89
imp 5361 528
imp 511 5362
all 5363
all 5364
= 2005 521
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 518 5370
imp 5371 89
imp 747 5372
imp 740 5373
imp 5365 5374
all 5375
all 5376
all 5377
all 5378
all 5379
spec 756 512 1194
spec 5380 364 5381
spec 5354 112 5382
spec 5343 17 5383
spec 5333 519 5384
spec 5324 5 5385
spec 5316 1 5386
mp 5309 5387 1194
mp 1328 5388 1194
mp 325 5389 1194
mp 528 5305 5390
intro 5391
mp 1328 5392 2537
mp 5137 1194 5393
intro 5394
imp 3226 4335
imp 3228 2144
imp 5397 89
imp 5396 5398
imp 5399 89
imp 5400 89
imp 2038 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
* 1926 2005
s 5407
= 7 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 5
= 2029 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 5229
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
* 1844 112
s 5427
= 7 5428
imp 5429 89
all 5430
imp 5431 89
* 1 5428
+ 5433 5
= 127 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5432 5439
imp 5440 89
= 1484 5428
imp 5442 89
all 5443
imp 5444 89
+ 5433 364
= 127 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
* 1881 127
s 5454
= 1911 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 512
= 364 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
= 7 5455
imp 5469 89
all 5470
imp 5471 89
+ 5460 5
= 364 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5472 5478
imp 5479 89
imp 5480 4362
imp 5468 5481
* 1926 364
s 5483
= 169 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 17
= 512 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
= 7 5484
imp 5498 89
all 5499
imp 5500 89
+ 5489 5
= 512 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5509 104
imp 5497 5510
all 5511
spec 2252 519 2273
spec 5512 127 5513
spec 5482 1 5514
mp 5453 5515 1194
subst 1171 5 519 1194 1194
mp 5441 5516 5517
subst 5426 127 1 5518 1194
subst 5406 519 5 2735 5519
mp 5137 1194 5520
intro 5521
mp 2297 5395 5522
intro 5523
dne 5524
intro 5525
intro 5526
gen 5527
gen 5528
mp 5141 5277 5529
intro 5530
mp 5275 5276 5531
intro 5532
intro 5533
mp 5151 1194 1194
intro 5535
intro 5536
mp 5153 1194 5537
intro 5538
dne 5539
mp 5151 5534 5540
intro 5541
mp 1766 1194 1194
intro 5543
intro 5544
mp 5153 1194 5545
intro 5546
dne 5547
mp 1766 5542 5548
intro 5549
mp 5154 5550 1194
mp 5268 1194 5551
intro 5552
gen 5553
mp 5156 1194 5554
intro 5555
dne 5556
mp 5244 1194 5557
intro 5558
gen 5559
mp 5159 5225 5560
intro 5561
dne 5562
mp 5147 1194 5563
intro 5564
gen 5565
mp 5117 5128 5566
intro 5567
dne 5568
mp 5110 1194 5569
intro 5570
gen 5571
mp 827 1194 5572
intro 5573
dne 5574
mp 5091 1194 5575
intro 5576
gen 5577
mp 830 5082 5578
intro 5579
dne 5580
intro 5581
intro 5582
gen 5583
mp 4980 5065 5584
gen 5585
gen 5586
gen 5587
gen 5588
mp 837 4962 5589
intro 5590
imp 772 89
all 5592
imp 732 89
all 5594
imp 5595 89
= 798 318
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 307 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
all 5606
spec 335 512 1194
spec 5607 364 5608
spec 5596 5 5609
= 169 384
imp 5611 89
all 5612
imp 5613 89
+ 1130 17
= 512 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
* 561 512
s 5623
= 169 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 17
= 519 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
= 7 5624
imp 5638 89
all 5639
imp 5640 89
+ 5629 5
= 519 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5649 104
imp 5637 5650
* 563 519
s 5652
= 169 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 17
= 690 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
= 7 5653
imp 5667 89
all 5668
imp 5669 89
+ 5658 5
= 690 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5670 5676
imp 5677 89
imp 5678 104
imp 5666 5679
all 5680
imp 1315 104
imp 4054 5682
all 5683
all 5684
= 798 462
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 460 5690
imp 5691 89
= 798 617
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 616 5697
imp 5698 89
imp 5699 104
imp 5692 5700
all 5701
all 5702
all 5703
spec 630 364 1194
spec 5704 127 5705
spec 5685 17 5706
spec 5681 1 5707
spec 5651 5 5708
imp 3998 5649
imp 1516 5710
imp 948 699
imp 683 5712
all 5713
spec 5714 17 1194
spec 5711 1 5715
mp 1121 5716 1194
mp 772 5717 1194
mp 1138 5709 5718
mp 5622 5719 1194
subst 3998 1 5 5720 1194
mp 2632 1194 5721
intro 5722
gen 5723
mp 5593 5610 5724
intro 5725
dne 5726
intro 5727
intro 5728
intro 5729
gen 5730
gen 5731
gen 5732
gen 5733
gen 5734
gen 5735
gen 5736
mp 757 5591 5737
intro 5738
imp 363 268
imp 229 5740
all 5741
+ 364 17
+ 5743 1
= 5744 5
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 229 5752
imp 5753 89
imp 5754 89
all 5755
+ 512 112
+ 5757 1
= 5758 5
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 271 5763
imp 5764 89
imp 5765 89
imp 229 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
spec 281 113 1194
spec 5771 5 5772
= 562 1726
imp 5774 89
all 5775
imp 5776 89
+ 1731 127
= 17 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5777 5783
imp 5784 89
imp 5785 1744
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 699 650
imp 683 5794
all 5795
all 5796
imp 5797 89
all 5798
imp 3776 268
imp 229 5800
all 5801
= 3316 5
imp 5803 89
all 5804
imp 5805 89
imp 732 650
imp 1300 5807
all 5808
all 5809
imp 5810 89
all 5811
imp 5812 89
imp 5806 5813
imp 5802 5814
imp 229 5815
imp 948 650
imp 511 5817
all 5818
all 5819
imp 5820 89
all 5821
imp 5822 89
imp 3325 5823
imp 271 5824
imp 229 5825
all 5826
= 3360 5
imp 5828 89
all 5829
imp 5830 89
imp 2437 650
imp 511 5832
all 5833
all 5834
imp 5835 89
all 5836
imp 5837 89
imp 5831 5838
imp 271 5839
imp 229 5840
all 5841
all 5842
spec 663 127 1194
spec 5843 112 5844
spec 5827 17 5845
spec 5816 1 5846
mp 229 5847 1194
mp 5742 5848 1194
= 1340 5743
imp 5850 89
all 5851
imp 5852 89
= 3316 5757
imp 5854 89
all 5855
imp 5856 89
imp 5762 5806
imp 5857 5858
= 3321 17
imp 5860 89
all 5861
imp 5862 89
imp 108 3325
imp 5863 5864
all 5865
+ 127 5
spec 125 127 1194
spec 5866 5867 5868
spec 5859 1 5869
= 5867 5867
spec 5851 5 1194
refl 5867
law 5873
mp 5871 5872 5874
intro 5875
mp 5853 5870 5876
mp 5748 5877 1194
mp 1344 5849 5878
= 1484 1753
imp 5880 89
all 5881
imp 5882 89
+ 1758 364
= 17 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
imp 5891 1771
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
* 563 112
s 5900
= 562 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 127
= 5 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
= 127 1144
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 1142 5919
imp 5920 89
= 112 1144
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 1142 5926
imp 5927 89
imp 5921 5928
imp 1300 5929
all 5930
all 5931
imp 5932 89
imp 5914 5933
imp 5934 89
imp 5935 89
all 5936
imp 3776 416
imp 229 5938
all 5939
= 8 512
imp 5941 89
all 5942
imp 5943 89
imp 5944 497
imp 229 5945
all 5946
= 169 3392
imp 5948 89
all 5949
imp 5950 89
+ 3397 17
= 5 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
= 364 521
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 518 5964
imp 5965 89
imp 5966 535
imp 1328 5967
all 5968
all 5969
imp 5970 89
imp 5959 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 264 5976
imp 5947 5977
imp 493 5978
imp 264 368
imp 229 5980
all 5981
= 5 5615
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5614 5987
imp 5988 89
= 512 692
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 689 5994
imp 5995 89
= 112 692
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 689 6001
imp 6002 89
imp 5996 6003
imp 511 6004
all 6005
all 6006
imp 6007 89
imp 5989 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 363 6013
imp 5982 6014
imp 359 6015
all 6016
spec 551 1 1194
spec 550 5 6018
spec 6017 112 6019
spec 5979 17 6020
mp 225 6021 1194
mp 5940 6022 1194
= 5758 17
imp 6024 89
all 6025
imp 6026 89
= 113 5757
imp 6028 89
all 6029
imp 6030 89
+ 519 127
= 128 6032
imp 6033 89
all 6034
imp 6035 89
+ 6032 1
= 6037 5
imp 6038 89
all 6039
imp 6040 89
imp 6041 635
imp 6036 6042
= 1340 17
imp 6044 89
all 6045
imp 6046 89
imp 108 1344
imp 6047 6048
all 6049
spec 125 17 1194
spec 6050 5743 6051
spec 6043 5 6052
+ 17 364
= 6054 5743
spec 6029 364 1194
+ 1 112
= 113 6057
spec 15 17 1194
spec 6058 364 6059
mp 6055 6056 6060
intro 6061
mp 6031 6053 6062
mp 6027 6063 1194
mp 117 6023 6064
= 1911 5161
imp 6066 89
all 6067
imp 6068 89
+ 5166 512
= 17 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 1958 1795
all 6078
all 6079
imp 6080 89
imp 6077 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
spec 6087 1 1194
imp 732 5928
imp 1300 6091
all 6092
all 6093
imp 6094 89
imp 5914 6095
imp 6096 89
spec 5894 17 1194
mp 5914 1194 1194
= 364 963
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 961 6104
imp 6105 89
= 127 963
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 961 6111
imp 6112 89
imp 6106 6113
imp 1324 6114
= 364 692
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 689 6120
imp 6121 89
imp 5996 6122
imp 1958 6123
all 6124
spec 6125 5 1194
spec 6115 1 6126
mp 1300 6127 1194
imp 807 6106
imp 1324 6129
imp 1794 5996
imp 1958 6131
all 6132
spec 6133 5 1194
spec 6130 1 6134
mp 1300 6135 1194
mp 732 6136 1194
mp 5921 6128 6137
intro 6138
intro 6139
gen 6140
gen 6141
mp 6094 6099 6142
intro 6143
mp 6097 6098 6144
intro 6145
mp 5896 6090 6146
intro 6147
intro 6148
mp 5932 1194 1194
intro 6150
intro 6151
mp 5934 1194 6152
intro 6153
dne 6154
mp 5932 6149 6155
intro 6156
intro 6099
intro 6158
mp 5934 1194 6159
intro 6160
dne 6161
mp 5914 6157 6162
intro 6163
mp 5935 6164 1194
mp 6089 1194 6165
intro 6166
gen 6167
mp 5937 6065 6168
intro 6169
dne 6170
mp 5899 1194 6171
intro 6172
gen 6173
mp 5799 5879 6174
intro 6175
dne 6176
intro 6177
mp 5748 1194 1194
intro 6179
intro 6180
mp 5750 1194 6181
intro 6182
dne 6183
mp 5748 6178 6184
intro 6185
mp 5742 1194 1194
intro 6187
intro 6188
mp 5750 1194 6189
intro 6190
dne 6191
mp 5742 6186 6192
intro 6193
mp 5751 1194 1194
intro 6195
intro 6196
mp 5753 1194 6197
intro 6198
dne 6199
mp 5751 6194 6200
intro 6201
mp 229 1194 1194
intro 6203
intro 6204
mp 5753 1194 6205
intro 6206
dne 6207
mp 229 6202 6208
intro 6209
mp 5754 6210 1194
mp 5793 1194 6211
intro 6212
gen 6213
mp 5756 5773 6214
intro 6215
dne 6216
gen 6217
gen 6218
gen 6219
gen 6220
mp 716 5739 6221
intro 6222
imp 699 5928
imp 1125 6224
all 6225
all 6226
imp 6227 89
all 6228
imp 6229 89
imp 264 6230
all 6231
spec 6231 5 1194
mp 1582 6233 1711
intro 6234
imp 2969 6224
all 6236
all 6237
imp 6238 89
all 6239
imp 6240 89
imp 423 6241
imp 6231 6242
all 6243
imp 2862 651
all 6245
all 6246
imp 6247 89
all 6248
imp 6249 89
imp 5041 6250
ind 6231
imp 1151 5009
imp 2862 6253
all 6254
all 6255
spec 6248 0 1194
mp 6256 6257 5059
intro 6258
intro 6259
mp 6251 6252 6260
mp 264 1194 1194
imp 732 535
imp 916 6263
all 6264
all 6265
imp 6266 89
all 6267
imp 6268 89
imp 970 89
all 6270
spec 4817 5 4830
imp 948 6003
imp 933 6273
all 6274
all 6275
imp 6276 89
all 6277
imp 6278 89
= 169 2395
imp 6280 89
all 6281
imp 6282 89
+ 2400 17
= 5 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
imp 6122 6003
imp 683 6292
all 6293
all 6294
imp 6295 89
imp 6291 6296
imp 6297 89
imp 6298 89
all 6299
= 59 512
imp 6301 89
all 6302
imp 6303 89
imp 3776 6304
imp 229 6305
all 6306
* 563 512
s 6308
= 169 6309
imp 6310 89
all 6311
imp 6312 89
* 1 6309
+ 6314 17
= 5 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6313 6320
imp 6321 89
= 512 725
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 722 6327
imp 6328 89
= 112 725
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 722 6334
imp 6335 89
imp 6329 6336
imp 1300 6337
all 6338
all 6339
imp 6340 89
imp 6322 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 3776 6346
imp 6307 6347
imp 2870 6348
= 216 512
imp 6350 89
all 6351
imp 6352 89
= 59 519
imp 6354 89
all 6355
imp 6356 89
imp 264 6357
imp 229 6358
all 6359
= 5 2625
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 2624 6365
imp 6366 89
= 519 941
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 939 6372
imp 6373 89
= 112 941
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 939 6379
imp 6380 89
imp 6374 6381
imp 511 6382
all 6383
all 6384
imp 6385 89
imp 6367 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 5944 6391
imp 6360 6392
imp 6353 6393
all 6394
imp 3578 535
imp 511 6396
all 6397
all 6398
imp 6399 89
imp 507 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 264 6405
imp 500 6406
imp 493 6407
all 6408
all 6409
spec 551 5 1194
spec 6410 112 6411
spec 6395 17 6412
spec 6349 1 6413
mp 359 6414 1194
= 8 519
imp 6416 89
all 6417
imp 6418 89
imp 6419 6304
imp 229 6420
spec 6421 1 1194
mp 229 6422 1194
= 128 512
imp 6424 89
all 6425
imp 6426 89
= 25 364
imp 6428 89
all 6429
imp 6430 89
imp 1344 108
imp 6431 6432
spec 125 1 1194
spec 124 112 6434
spec 6433 364 6435
mp 363 6436 1194
mp 6427 6437 1194
mp 5944 6423 6438
intro 6439
intro 6440
gen 6441
mp 371 6415 6442
= 3321 127
imp 6444 89
all 6445
imp 6446 89
imp 5831 108
imp 2532 6448
spec 124 512 6434
spec 6449 112 6450
= 8 690
imp 6452 89
all 6453
imp 6454 89
imp 1288 6455
= 8 723
imp 6457 89
all 6458
imp 6459 89
imp 732 6460
all 6461
= 8 798
imp 6463 89
all 6464
imp 6465 89
imp 5603 6466
all 6467
all 6468
spec 556 512 1194
spec 6469 364 6470
spec 6462 17 6471
spec 6456 1 6472
mp 970 6473 1194
mp 6419 6451 6474
mp 6447 6475 1194
mp 363 6443 6476
imp 1794 6336
imp 1862 6478
all 6479
all 6480
imp 6481 89
all 6482
imp 6483 89
spec 6482 1 1194
= 512 1308
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 1306 6490
imp 6491 89
= 127 1308
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 1306 6497
imp 6498 89
imp 6492 6499
imp 1296 6500
= 364 941
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 939 6506
imp 6507 89
imp 6374 6508
imp 1328 6509
all 6510
spec 6511 5 1194
spec 6501 1 6512
mp 683 6513 1194
imp 2335 6492
imp 1296 6515
imp 1987 6374
imp 1328 6517
all 6518
spec 6519 5 1194
spec 6516 1 6520
mp 683 6521 1194
mp 948 6522 1194
mp 6122 6514 6523
intro 6524
spec 2147 364 2148
spec 2154 364 2155
mp 933 6527 1194
mp 3784 6526 6528
mp 3786 6529 1194
mp 683 6525 6530
mp 6003 1194 6531
intro 6532
* 6 690
s 6534
= 169 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 17
= 127 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
subst 839 5 364 1194 2734
= 7 3828
imp 6550 89
all 6551
imp 6552 89
+ 3833 5
= 798 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
* 1858 690
s 6562
= 7 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 5
= 127 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
= 1484 3851
imp 6577 89
all 6578
imp 6579 89
+ 3856 364
= 1658 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 3864 4436
imp 6588 6589
= 169 4369
imp 6591 89
all 6592
imp 6593 89
+ 4374 17
= 1809 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
= 7 4369
imp 6603 89
all 6604
imp 6605 89
+ 4374 5
= 1809 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 104
imp 6602 6615
all 6616
= 169 2369
imp 6618 89
all 6619
imp 6620 89
+ 2374 17
= 2005 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
imp 2382 104
imp 6629 6630
all 6631
all 6632
= 2029 462
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 460 6638
imp 6639 89
= 2029 617
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 616 6645
imp 6646 89
imp 6647 104
imp 6640 6648
all 6649
all 6650
all 6651
spec 630 723 1194
spec 6652 690 6653
spec 6633 364 6654
spec 6617 112 6655
spec 6590 1 6656
mp 3841 6657 1194
mp 6561 6658 1194
subst 6576 112 1 6659 1194
intro 6660
= 169 2542
imp 6662 89
all 6663
imp 6664 89
+ 2547 17
= 1658 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
refl 364
law 6674
subst 3752 364 5 6549 6675
subst 6673 5 364 6676 1194
mp 6561 6661 6677
subst 6548 364 5 6549 6678
mp 6003 1194 6679
intro 6680
mp 3786 6533 6681
intro 6682
dne 6683
intro 6684
intro 6685
gen 6686
gen 6687
mp 6276 6485 6688
intro 6689
intro 6690
mp 6295 1194 1194
intro 6692
intro 6693
mp 6297 1194 6694
intro 6695
dne 6696
mp 6295 6691 6697
intro 6698
mp 6291 1194 1194
intro 6700
intro 6701
mp 6297 1194 6702
intro 6703
dne 6704
mp 6291 6699 6705
intro 6706
mp 6298 6707 1194
mp 6484 1194 6708
intro 6709
gen 6710
mp 6300 6477 6711
intro 6712
dne 6713
mp 6279 1194 6714
intro 6715
gen 6716
mp 6271 6272 6717
intro 6718
dne 6719
mp 6269 1194 6720
intro 6721
gen 6722
mp 6229 6262 6723
intro 6724
dne 6725
intro 6726
imp 186 108
imp 5071 6728
spec 124 193 6434
spec 6729 17 6730
spec 102 1 1194
mp 102 6731 6732
mp 423 6733 1194
mp 264 6727 6734
intro 6735
intro 6736
gen 6737
mp 6244 6261 6738
mp 6232 6235 6739
intro 6740
intro 6741
intro 6742
gen 6743
gen 6744
gen 6745
gen 6746
mp 664 6223 6747
intro 6748
+ 470 5
= 6750 364
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 616 6755
imp 6756 89
+ 470 17
= 6758 364
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 460 6763
imp 6764 89
= 665 2395
imp 6766 89
all 6767
imp 6768 89
* 2395 1
+ 6770 112
= 6771 512
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6769 6776
imp 6777 89
+ 6770 5
= 6779 512
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 2399 6784
imp 6785 89
imp 6786 2144
imp 6778 6787
* 6309 1
+ 6789 17
= 6790 519
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6313 6795
imp 6796 89
= 7 6309
imp 6798 89
all 6799
imp 6800 89
+ 6789 5
= 6802 519
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 104
imp 6797 6810
all 6811
= 587 690
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 586 6817
imp 6818 89
= 289 690
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 287 6824
imp 6825 89
imp 6826 104
imp 6819 6827
all 6828
all 6829
spec 606 127 1194
spec 6830 302 6831
spec 6812 5 6832
spec 6788 1 6833
imp 2408 6786
* 514 1
+ 6836 5
= 6837 519
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 518 6842
imp 6843 89
imp 528 6844
all 6845
= 690 318
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 307 6851
imp 6852 89
= 309 690
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 307 6858
imp 6859 89
imp 6853 6860
all 6861
all 6862
spec 611 127 1194
spec 6863 112 6864
spec 6846 17 6865
spec 6835 5 6866
mp 469 6867 1194
mp 6765 6834 6868
spec 6835 1 6866
mp 624 6870 1194
mp 6757 6869 6871
intro 6872
intro 6873
gen 6874
gen 6875
gen 6876
gen 6877
gen 6878
mp 631 6749 6879
intro 6880
mp 307 1194 1194
intro 6882
intro 6883
mp 324 1194 6884
intro 6885
dne 6886
mp 307 1194 6887
mp 322 1194 1194
intro 6889
intro 6890
mp 324 1194 6891
intro 6892
dne 6893
spec 6760 1 1194
* 428 5
+ 6896 17
= 6897 1
refl 127
law 6899
subst 773 127 318 1194 6900
= 6897 42
= 470 461
spec 66 303 1194
spec 6903 1 6904
refl 309
law 6906
subst 6902 308 317 6905 6907
subst 6898 318 127 6901 6908
mp 310 6895 6909
intro 6910
mp 6762 1194 6911
intro 6912
gen 6913
mp 321 6894 6914
intro 6915
dne 6916
mp 313 6888 6917
intro 6918
intro 6919
gen 6920
gen 6921
gen 6922
gen 6923
mp 612 6881 6924
intro 6925
imp 573 89
all 6927
+ 568 17
= 569 6929
+ 1 127
= 6931 6057
imp 6932 838
+ 1 364
= 6934 13
imp 6935 4478
all 6936
spec 46 112 1194
spec 6937 17 6938
spec 6933 568 6939
* 563 17
+ 6941 127
= 6942 1
= 512 1
* 563 1
+ 6945 112
+ 6941 112
= 6946 6947
imp 264 2144
imp 121 6949
spec 214 5 1194
spec 6950 1 6951
= 562 925
imp 6953 89
all 6954
imp 6955 89
+ 1725 112
= 6957 512
+ 6945 127
= 6959 512
imp 6960 204
imp 6958 6961
imp 6956 6962
= 1484 1858
imp 6964 89
all 6965
imp 6966 89
+ 1752 127
= 6968 519
* 925 1
+ 6970 364
= 6971 519
imp 6972 204
imp 6969 6973
imp 6967 6974
all 6975
= 1911 1844
imp 6977 89
all 6978
imp 6979 89
+ 5160 364
= 6981 690
* 1858 1
+ 6983 17
= 6984 690
imp 6985 204
imp 6982 6986
imp 6980 6987
all 6988
all 6989
= 562 1881
imp 6991 89
all 6992
imp 6993 89
* 1844 5
+ 6995 112
= 6996 723
* 1844 1
+ 6998 17
= 6999 723
imp 7000 204
imp 6997 7001
imp 6994 7002
all 7003
all 7004
all 7005
= 569 798
= 572 798
imp 7008 204
imp 7007 7009
imp 567 7010
all 7011
all 7012
all 7013
all 7014
spec 581 364 1194
spec 7015 127 7016
spec 7006 17 7017
spec 6990 112 7018
spec 6976 1 7019
spec 6963 5 7020
mp 3031 7021 1194
mp 573 7022 1194
mp 570 7023 1194
mp 108 6952 7024
= 6942 512
= 6946 512
imp 7027 264
imp 7026 7028
imp 3300 7029
+ 1752 364
= 7031 519
+ 6970 127
= 7033 519
imp 7034 204
imp 7032 7035
imp 3304 7036
all 7037
= 1940 1844
imp 7039 89
all 7040
imp 7041 89
+ 5160 512
= 7043 690
imp 7044 6986
imp 7042 7045
all 7046
all 7047
spec 7006 112 7017
spec 7048 17 7049
spec 7038 5 7050
spec 7030 1 7051
mp 567 7052 1194
mp 570 7053 1194
mp 573 7054 1194
mp 204 7025 7055
subst 839 5 1 7056 2734
subst 842 1 5 7057 2281
refl 6929
law 7059
subst 6948 5 1 7058 7060
= 1 6957
refl 572
law 7063
subst 7062 572 364 1194 7064
subst 6944 572 6929 7061 7065
subst 6943 364 6929 7066 1194
mp 6930 6940 7067
mp 1479 1194 7068
intro 7069
gen 7070
mp 6928 1194 7071
intro 7072
dne 7073
mp 37 1194 7074
intro 7075
gen 7076
mp 590 1194 7077
intro 7078
dne 7079
intro 7080
mp 598 1194 1194
intro 7082
intro 7083
mp 600 1194 7084
intro 7085
dne 7086
mp 598 7081 7087
intro 7088
mp 287 1194 1194
intro 7090
intro 7091
mp 600 1194 7092
intro 7093
dne 7094
mp 287 7089 7095
intro 7096
mp 601 7097 1194
intro 7098
mp 591 1194 1194
intro 7100
intro 7101
mp 593 1194 7102
intro 7103
dne 7104
mp 591 7099 7105
intro 7106
mp 586 1194 1194
intro 7108
intro 7109
mp 593 1194 7110
intro 7111
dne 7112
mp 586 7107 7113
intro 7114
mp 594 7115 1194
intro 7116
intro 7117
gen 7118
gen 7119
gen 7120
gen 7121
mp 607 6926 7122
intro 7123
s 6942
+ 7125 1
= 7126 6942
imp 7127 89
all 7128
imp 7129 89
spec 181 569 1194
+ 6957 1
= 7132 6942
imp 7133 89
all 7134
imp 7135 89
= 7126 6957
imp 7137 89
all 7138
imp 7139 89
* 925 112
+ 7141 364
s 7142
+ 7143 1
* 925 17
+ 7145 127
= 7144 7146
imp 7147 89
all 7148
imp 7149 89
+ 7146 1
= 7151 5
imp 7152 89
all 7153
imp 7154 89
= 7144 5
imp 7156 89
all 7157
imp 7158 89
imp 7155 7159
imp 7150 7160
* 1858 127
+ 7162 512
s 7163
+ 7164 1
= 7165 17
imp 7166 89
all 7167
imp 7168 89
= 7165 5
imp 7170 89
all 7171
imp 7172 89
imp 108 7173
imp 7169 7174
all 7175
s 569
spec 125 7177 1194
spec 7176 572 7178
spec 7161 569 7179
+ 6941 563
+ 7181 1
= 7182 6957
imp 7183 89
all 7184
imp 7185 89
= 7126 7181
imp 7187 89
all 7188
imp 7189 89
+ 7141 925
= 7144 7191
imp 7192 89
all 7193
imp 7194 89
+ 7191 1
= 7196 5
imp 7197 89
all 7198
imp 7199 89
imp 7200 7159
imp 7195 7201
+ 568 561
spec 7176 7203 7178
spec 7202 572 7204
+ 6941 561
+ 7206 1
= 7207 7181
imp 7208 89
all 7209
imp 7210 89
= 7126 7206
imp 7212 89
all 7213
imp 7214 89
+ 7141 563
= 7144 7216
imp 7217 89
all 7218
imp 7219 89
+ 7216 1
= 7221 5
imp 7222 89
all 7223
imp 7224 89
imp 7225 7159
imp 7220 7226
+ 568 283
spec 7176 7228 7178
spec 7227 7203 7229
= 7177 7228
= 7125 1
imp 7232 7159
spec 110 7177 1194
spec 7233 7228 7234
= 1 7206
addS 568 112
law 7237
refl 7228
law 7239
subst 7236 7228 7177 7238 7240
mp 7231 7235 7241
mp 7215 7230 7242
+ 6941 1
= 7244 6941
imp 7245 89
all 7246
imp 7247 89
+ 7141 1
= 7249 7141
imp 7250 89
all 7251
imp 7252 89
+ 7141 5
= 7221 7254
imp 7255 89
all 7256
imp 7257 89
imp 1530 7258
imp 7253 7259
+ 7162 1
= 7261 7162
imp 7262 89
all 7263
imp 7264 89
+ 7162 17
+ 7266 1
+ 7162 5
= 7267 7268
imp 7269 89
all 7270
imp 7271 89
imp 108 7272
imp 7265 7273
all 7274
* 1844 364
+ 7276 1
= 7277 112
imp 7278 89
all 7279
imp 7280 89
+ 7276 17
+ 7282 1
= 7283 135
imp 7284 89
all 7285
imp 7286 89
imp 108 7287
imp 7281 7288
all 7289
all 7290
spec 144 568 1194
spec 7291 568 7292
spec 7275 283 7293
spec 7260 561 7294
spec 92 568 1194
mp 7248 7295 7296
mp 567 7297 1194
mp 7211 7243 7298
mp 7190 7205 7299
+ 1725 1
= 7301 6957
imp 7302 89
all 7303
imp 7304 89
= 7182 1725
imp 7306 89
all 7307
imp 7308 89
= 7196 7145
imp 7310 89
all 7311
imp 7312 89
+ 7145 1
= 7314 5
imp 7315 89
all 7316
imp 7317 89
imp 7318 7200
imp 7313 7319
+ 7162 1858
+ 7321 1
= 7322 17
imp 7323 89
all 7324
imp 7325 89
= 7322 5
imp 7327 89
all 7328
imp 7329 89
imp 108 7330
imp 7326 7331
all 7332
spec 125 7203 1194
spec 7333 571 7334
spec 7320 572 7335
* 563 168
+ 7337 1
= 7338 1725
imp 7339 89
all 7340
imp 7341 89
= 7182 7337
imp 7343 89
all 7344
imp 7345 89
* 925 283
= 7196 7347
imp 7348 89
all 7349
imp 7350 89
+ 7347 1
= 7352 5
imp 7353 89
all 7354
imp 7355 89
imp 7356 7200
imp 7351 7357
* 561 6
spec 7333 7359 7334
spec 7358 571 7360
= 7203 7359
= 7181 1
imp 7363 7200
spec 110 7203 1194
spec 7364 7359 7365
= 1 7337
mulS 561 5
law 7368
refl 7359
law 7370
subst 7367 7359 7203 7369 7371
mp 7362 7366 7372
mp 7346 7361 7373
= 1484 563
imp 7375 89
all 7376
imp 7377 89
= 7352 1752
imp 7379 89
all 7380
imp 7381 89
imp 1350 7382
imp 3845 7383
* 1858 17
+ 7385 1
= 7386 5160
imp 7387 89
all 7388
imp 7389 89
imp 108 7390
imp 3849 7391
all 7392
= 4395 112
imp 7394 89
all 7395
imp 7396 89
* 1844 17
+ 7398 1
= 7399 148
imp 7400 89
all 7401
imp 7402 89
imp 108 7403
imp 7397 7404
all 7405
all 7406
spec 157 561 1194
spec 7407 561 7408
spec 7393 6 7409
spec 7384 1 7410
spec 92 561 1194
mp 7378 7411 7412
mp 186 7413 1194
mp 7342 7374 7414
mp 7309 7336 7415
= 572 572
spec 7303 17 1194
mp 7417 7418 7064
intro 7419
mp 7305 7416 7420
mp 7186 7300 7421
mp 7140 7180 7422
= 572 569
= 6957 1
imp 7425 7155
spec 110 572 1194
spec 7426 569 7427
= 1 6942
refl 569
law 7430
subst 7429 569 364 1194 7431
subst 7425 364 569 7432 1194
mp 7424 7428 7433
mp 7136 7423 7434
mp 7130 7131 7435
intro 7436
imp 204 89
spec 559 1 1194
spec 558 5 7439
mp 7438 7440 1194
mp 186 7437 7441
intro 7442
dne 7443
intro 7444
intro 7445
intro 7446
gen 7447
gen 7448
gen 7449
gen 7450
gen 7451
gen 7452
mp 582 7124 7453
intro 7454
imp 842 89
spec 210 1 1194
spec 209 5 7457
imp 272 264
spec 206 5 1194
spec 7459 1 7460
mp 200 7461 1194
mp 204 7458 7462
imp 2144 121
spec 110 5 1194
spec 7464 1 7465
subst 842 1 5 1194 2281
mp 104 7466 7467
mp 108 1194 7468
intro 7469
mp 7456 7463 7470
intro 7471
gen 7472
gen 7473
mp 560 7455 7474
intro 7475
+ 5 317
= 7477 127
spec 6429 317 1194
* 5 428
+ 17 7480
= 7481 1
= 25 42
spec 15 5 1194
spec 7483 317 7484
subst 7482 318 127 6901 7485
mp 7478 7479 7486
intro 7487
mp 6431 1194 7488
intro 7489
gen 7490
mp 321 6894 7491
intro 7492
dne 7493
intro 7494
gen 7495
gen 7496
gen 7497
gen 7498
mp 557 7476 7499
intro 7500
* 1080 1
* 2395 17
s 7503
= 7502 7504
imp 7505 89
all 7506
imp 7507 89
imp 879 7508
all 7509
imp 7510 89
all 7511
imp 204 368
imp 229 7513
all 7514
* 1211 1
* 957 17
s 7517
= 7516 7518
imp 7519 89
all 7520
imp 7521 89
imp 423 7522
all 7523
imp 7524 89
all 7525
imp 7526 89
imp 7515 7527
imp 359 7528
spec 442 17 1194
spec 7529 5 7530
mp 493 7531 1194
mp 500 7532 1194
+ 2400 112
= 5 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 6769 7539
imp 7540 89
imp 699 6003
imp 683 7542
all 7543
all 7544
imp 7545 89
imp 7541 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
s 6896
* 427 364
+ 7553 17
* 7552 7554
+ 364 7555
= 7556 462
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 460 7561
imp 7562 89
* 6309 112
s 7564
* 6308 519
+ 7566 127
* 7565 7567
+ 519 7568
= 7569 521
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 518 7574
imp 7575 89
imp 528 7576
imp 511 7577
all 7578
all 7579
imp 7580 89
imp 7563 7581
imp 7582 89
s 308
* 302 127
+ 7585 5
* 7584 7586
+ 127 7587
spec 7549 7588 1194
= 25 427
imp 7590 89
all 7591
imp 7592 89
imp 121 2153
spec 175 5 1194
spec 7594 302 7595
= 128 427
imp 7597 89
all 7598
imp 7599 89
= 113 364
imp 7601 89
all 7602
imp 7603 89
imp 1344 121
imp 7604 7605
= 128 17
imp 7607 89
all 7608
imp 7609 89
imp 108 635
imp 7610 7611
all 7612
spec 125 5 1194
spec 7613 112 7614
spec 7606 302 7615
mp 866 7616 1194
* 51 127
+ 7618 1
= 7619 427
imp 7620 89
all 7621
imp 7622 89
= 128 7618
imp 7624 89
all 7625
imp 7626 89
* 51 364
= 1340 7628
imp 7629 89
all 7630
imp 7631 89
+ 7628 1
= 7633 5
imp 7634 89
all 7635
imp 7636 89
imp 7637 1344
imp 7632 7638
= 3316 17
imp 7640 89
all 7641
imp 7642 89
imp 108 5806
imp 7643 7644
all 7645
spec 125 112 1194
spec 7646 2871 7647
spec 7639 302 7648
= 112 2871
imp 4436 1344
spec 110 112 1194
spec 7651 2871 7652
= 1 7618
spec 56 112 1194
refl 2871
law 7656
subst 7654 2871 112 7655 7657
mp 7650 7653 7658
mp 7627 7649 7659
= 128 127
imp 7661 89
all 7662
imp 7663 89
= 216 283
imp 7665 89
all 7666
imp 7667 89
= 216 561
imp 7669 89
all 7670
imp 7671 89
= 7633 568
imp 7673 89
all 7674
imp 7675 89
imp 1344 7676
imp 7672 7677
= 216 563
imp 7679 89
all 7680
imp 7681 89
+ 2830 1
= 7683 1725
imp 7684 89
all 7685
imp 7686 89
imp 108 7687
imp 7682 7688
all 7689
= 7683 148
imp 7691 89
all 7692
imp 7693 89
imp 108 7694
imp 493 7695
all 7696
all 7697
spec 157 51 1194
spec 7698 168 7699
spec 7690 112 7700
spec 7678 112 7701
spec 220 17 1194
mp 7668 7702 7703
spec 92 112 1194
mp 7664 7704 7705
mp 7623 7660 7706
mp 7600 7617 7707
mp 7593 7596 7708
mp 460 1194 7709
* 1 7586
+ 7711 127
* 7712 303
+ 7713 5
= 7588 7714
spec 7558 7712 1194
s 470
* 7717 7554
+ 364 7718
* 1 7554
+ 7720 364
* 7721 428
+ 7722 17
= 7719 7723
s 6770
* 2394 512
+ 7726 5
* 7725 7727
+ 512 7728
* 1 7727
+ 7730 512
* 7731 2395
+ 7732 5
= 7729 7733
all 7734
s 6789
* 6308 17
+ 7737 5
* 7736 7738
+ 17 7739
* 1 7738
+ 7741 17
* 7742 6309
+ 7743 5
= 7740 7744
all 7745
all 7746
spec 455 302 1194
spec 7747 127 7748
spec 7735 5 7749
spec 7724 1 7750
mp 7715 7716 7751
intro 7752
mp 7560 7710 7753
intro 7754
mp 7563 1194 7755
= 6836 7568
imp 7757 89
all 7758
imp 7759 89
* 759 1
= 7761 5
imp 7762 89
all 7763
imp 7764 89
+ 690 5
= 7766 2625
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 2624 7771
imp 7772 89
imp 7765 7773
imp 2632 7774
+ 7726 112
* 7504 7776
= 169 3985
imp 7778 89
all 7779
imp 7780 89
+ 3990 17
= 723 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
* 3985 1
= 7790 5
imp 7791 89
all 7792
imp 7793 89
+ 723 5
= 7795 7782
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7781 7800
imp 7801 89
imp 7794 7802
imp 7789 7803
all 7804
= 169 793
imp 7806 89
all 7807
imp 7808 89
+ 799 17
= 798 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7809 7815
imp 7816 89
* 793 1
= 7818 5
imp 7819 89
all 7820
imp 7821 89
+ 798 5
= 7823 7810
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7809 7828
imp 7829 89
imp 7822 7830
imp 7817 7831
all 7832
all 7833
= 1658 462
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 460 7839
imp 7840 89
+ 1658 5
= 7842 462
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 460 7847
imp 7848 89
imp 474 7849
imp 7841 7850
all 7851
all 7852
all 7853
spec 488 512 1194
spec 7854 364 7855
spec 7834 5 7856
spec 7805 1 7857
spec 7775 7777 7858
mp 528 7859 1194
= 6836 7565
imp 7861 89
all 7862
imp 7863 89
* 925 519
s 7865
* 7866 127
s 7867
= 7761 7868
imp 7869 89
all 7870
imp 7871 89
* 7868 5
= 7761 7873
imp 7874 89
all 7875
imp 7876 89
imp 7872 7877
= 7790 17
imp 7879 89
all 7880
imp 7881 89
= 7790 69
imp 7883 89
all 7884
imp 7885 89
imp 7882 7886
all 7887
spec 249 1080 1194
spec 7888 7504 7889
spec 7878 7776 7890
* 1231 1
= 7892 7868
imp 7893 89
all 7894
imp 7895 89
imp 1068 7896
spec 7897 5 1194
mp 511 7898 1194
mp 7864 7891 7899
mp 7760 7860 7900
intro 7901
intro 7902
gen 7903
gen 7904
mp 7580 7756 7905
intro 7906
mp 7583 7589 7907
intro 7908
mp 7551 1194 7909
intro 7910
gen 7911
mp 7512 7533 7912
intro 7913
dne 7914
intro 7915
intro 7916
intro 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 552 7501 7922
intro 7923
mp 460 1194 1194
intro 7925
intro 7926
mp 468 1194 7927
intro 7928
dne 7929
mp 460 1194 7930
mp 466 1194 1194
intro 7932
intro 7933
mp 468 1194 7934
intro 7935
dne 7936
+ 512 17
= 7938 7534
imp 7939 89
all 7940
imp 7941 89
= 6770 17
imp 7943 89
all 7944
+ 519 112
+ 6314 127
= 7946 7947
imp 7948 89
all 7949
imp 7950 89
* 8 2395
+ 7952 112
= 7938 7953
spec 7949 8 1194
* 18 6309
+ 7956 127
= 6057 7957
* 5 2395
+ 7959 112
refl 512
law 7961
subst 808 512 7960 1194 7962
* 17 6309
+ 7964 127
+ 7965 1
= 7966 7957
* 6309 5
= 1 7968
refl 6770
law 7970
subst 7969 6770 17 1194 7971
subst 891 17 6770 7972 2935
+ 7965 7968
= 7974 1
* 127 364
* 1 7976
* 1 364
* 5 7976
* 5 364
+ 7980 112
+ 7979 7981
+ 5 7982
+ 7978 7983
+ 7977 7984
+ 1 7985
= 1 7957
= 7957 1
+ 7979 7980
+ 5 7989
+ 7978 7990
+ 7977 7991
+ 1 7992
+ 7993 112
* 364 512
* 5 7995
* 5 512
* 17 7995
* 17 512
+ 7998 7999
+ 17 8000
+ 7997 8001
+ 7996 8002
+ 5 8003
+ 8004 127
= 8005 1
+ 7992 112
+ 1 8007
+ 8003 127
+ 5 8009
= 8010 8
= 8009 1
+ 7991 112
+ 7977 8013
+ 8002 127
+ 7996 8015
+ 7996 1
= 8016 8017
= 8015 1
+ 7990 112
+ 7978 8020
+ 8001 127
+ 7997 8022
+ 7997 1
= 8023 8024
= 8022 1
+ 7989 112
+ 5 8027
+ 8000 127
+ 17 8029
= 8030 25
+ 8000 1
+ 7999 1
+ 7998 8033
= 8032 8034
* 512 519
* 112 8036
+ 8037 5
+ 8038 1
+ 8037 8
= 8039 8040
all 8041
spec 23 7979 1194
spec 8042 7980 8043
spec 8035 112 8044
refl 8028
law 8046
subst 8031 8027 7982 8045 8047
+ 8001 1
+ 17 8032
= 8049 8050
+ 112 8
= 159 8052
all 8053
spec 23 5 1194
spec 8054 7989 8055
spec 8051 112 8056
subst 8026 8028 7983 8048 8057
refl 8021
law 8059
subst 8025 8020 7983 8058 8060
+ 8002 1
+ 7997 8049
= 8062 8063
* 17 519
+ 8065 5
+ 8066 1
+ 8065 8
= 8067 8068
all 8069
spec 23 7978 1194
spec 8070 7990 8071
spec 8064 112 8072
subst 8019 8021 7984 8061 8073
refl 8014
law 8075
subst 8018 8013 7984 8074 8076
+ 8003 1
+ 7996 8062
= 8078 8079
* 17 8036
+ 8081 5
+ 8082 1
+ 8081 8
= 8083 8084
all 8085
spec 23 7977 1194
spec 8086 7991 8087
spec 8080 112 8088
subst 8012 8014 7985 8077 8089
refl 8008
law 8091
subst 8011 8007 7985 8090 8092
+ 8004 1
+ 5 8078
= 8094 8095
spec 23 1 1194
spec 22 7992 8097
spec 8096 112 8098
subst 8006 8008 7986 8093 8099
= 7957 6931
= 7956 1
+ 7976 364
+ 51 8103
* 13 8104
+ 5 17
+ 7995 512
+ 51 8107
* 8106 8108
= 8109 1
+ 7977 7978
+ 1 8111
+ 8112 7990
+ 7996 7997
+ 5 8114
+ 8115 8001
= 8116 1
+ 8111 7990
+ 1 8118
+ 8114 8001
+ 5 8120
= 8121 8
+ 8114 1
+ 7996 8024
= 8123 8124
spec 8086 7978 8087
spec 8125 7990 8126
refl 8119
law 8128
subst 8122 8118 7992 8127 8129
+ 8115 1
+ 5 8123
= 8131 8132
spec 22 8111 8097
spec 8133 7990 8134
subst 8117 8119 7993 8130 8135
* 1 8104
* 5 8104
+ 8137 8138
* 5 8108
* 17 8108
+ 8140 8141
= 8142 1
+ 8112 8138
+ 8115 8141
= 8145 8131
= 8141 1
* 5 51
* 5 8103
+ 8148 8149
* 17 51
* 17 8107
+ 8151 8152
= 8153 1
+ 5 8149
+ 17 8152
= 8156 25
+ 7995 1
* 17 8158
+ 7998 70
= 8159 8160
* 112 8
+ 148 238
= 8162 8163
all 8164
spec 74 5 1194
spec 8165 7976 8166
spec 8161 364 8167
refl 8155
law 8169
subst 8157 8149 7989 8168 8170
+ 1 8152
= 8153 8172
spec 53 5 1194
refl 8150
law 8175
subst 8173 8148 5 8174 8176
subst 8154 8155 7990 8171 8177
* 17 216
+ 8151 70
= 8179 8180
spec 8165 51 8166
spec 8181 8103 8182
subst 8147 8150 7990 8178 8183
refl 8144
law 8185
subst 8146 8138 7990 8184 8186
+ 1 8141
= 8142 8188
= 8140 1
* 1 8103
+ 52 8191
* 5 8107
+ 8148 8193
= 8194 1
+ 1 8191
+ 5 8193
= 8197 8
* 5 8158
+ 7996 59
= 8199 8200
spec 74 1 1194
spec 73 7976 8202
spec 8201 364 8203
refl 8196
law 8205
subst 8198 8191 8111 8204 8206
+ 1 8193
= 8194 8208
spec 53 1 1194
refl 8192
law 8211
subst 8209 52 1 8210 8212
subst 8195 8196 8112 8207 8213
* 5 216
+ 8148 59
= 8215 8216
spec 73 51 8202
spec 8217 8103 8218
subst 8190 8192 8112 8214 8219
refl 8139
law 8221
subst 8189 8137 8112 8220 8222
subst 8143 8144 8113 8187 8223
* 8106 1
+ 59 70
= 8225 8226
spec 80 1 1194
spec 79 5 8228
spec 8227 8104 8229
subst 8110 8139 8113 8224 8230
subst 8110 8113 7993 8136 8231
* 13 2395
* 8106 6309
= 8234 8225
= 6309 1
+ 8103 51
+ 8107 51
= 8238 1
+ 51 364
+ 7976 8240
+ 7995 216
+ 51 8158
= 8242 8243
+ 8036 8
+ 8036 1
+ 5 8246
= 8245 8247
all 8248
spec 34 7976 1194
spec 8249 51 8250
spec 8244 364 8251
+ 364 51
+ 7976 8253
+ 512 51
+ 7995 8255
= 8256 8158
+ 1 512
= 3316 8258
spec 15 364 1194
spec 8259 51 8260
refl 8254
law 8262
subst 8257 8253 8240 8261 8263
+ 8107 1
+ 7995 3316
= 8265 8266
+ 8036 5
+ 8268 1
= 8269 8245
all 8270
spec 23 7976 1194
spec 8271 364 8272
spec 8267 51 8273
subst 8239 8254 8241 8264 8274
subst 8239 8241 8104 8252 8275
s 8103
= 1 8238
+ 8103 0
s 8279
+ 8107 0
s 8281
= 8282 193
add0 8103
law 8284
refl 8280
law 8286
subst 8283 8279 8103 8285 8287
addS 8103 0
law 8289
subst 8239 8280 8277 8288 8290
refl 8237
law 8292
subst 8278 8237 8277 8291 8293
= 6309 193
= 6308 1
+ 51 127
* 8297 364
* 8240 512
= 8299 1
+ 364 7976
spec 8259 7976 8260
+ 7628 7976
* 51 512
+ 8304 7995
+ 1 7995
= 8305 8306
spec 56 364 1194
refl 8303
law 8309
subst 8307 7628 364 8308 8310
* 8240 1
* 364 1
+ 55 8313
= 8312 8314
+ 51 5
* 8316 1
+ 55 59
= 8317 8318
all 8319
spec 80 51 1194
spec 8320 127 8321
spec 8315 364 8322
subst 8300 8303 8301 8311 8323
subst 8300 8301 8103 8302 8324
* 1 512
= 6308 8326
= 563 1
+ 127 51
= 1340 6934
spec 15 127 1194
spec 8330 51 8331
= 1 8253
= 8253 1
+ 127 0
s 8335
+ 364 0
s 8337
= 8338 193
add0 127
law 8340
refl 8336
law 8342
subst 8339 8335 127 8341 8343
addS 127 0
law 8345
subst 8334 8336 561 8344 8346
refl 8329
law 8348
subst 8333 8329 561 8347 8349
subst 8328 8329 8297 8332 8350
refl 2394
law 8352
subst 8327 561 8297 8351 8353
subst 8296 8298 8103 8325 8354
refl 2395
law 8356
subst 8295 2394 8103 8355 8357
subst 8236 8277 8237 8294 8358
subst 8236 8237 8104 8276 8359
refl 8233
law 8361
subst 8235 2395 8104 8360 8362
= 7956 6314
spec 7483 1 7484
refl 7952
law 8366
subst 8364 8 13 8365 8367
subst 8102 8233 8105 8363 8368
subst 8102 8105 7993 8232 8369
refl 7953
law 8371
subst 8101 7952 7993 8370 8372
subst 7988 7994 7986 8100 8373
subst 7987 7953 7986 8374 8372
+ 7983 8112
+ 7999 127
+ 7998 8377
+ 17 8378
+ 8379 8115
= 8380 1
+ 7978 7982
+ 7977 8382
+ 1 8383
+ 5 8384
+ 7997 8378
+ 7996 8386
+ 5 8387
+ 17 8388
= 8389 1
+ 5 8383
+ 1 8391
+ 17 8387
+ 5 8393
= 8394 8
= 8393 1
+ 5 8382
+ 7977 8397
+ 17 8386
+ 7996 8399
= 8400 8017
+ 17 8024
+ 7997 25
= 8402 8403
+ 5 113
= 8052 8405
all 8406
spec 34 5 1194
spec 8407 7978 8408
spec 8404 7982 8409
refl 8398
law 8411
subst 8401 8397 7984 8410 8412
+ 17 8017
+ 7996 25
= 8414 8415
spec 8407 7977 8408
spec 8416 8382 8417
subst 8396 8398 7985 8413 8418
refl 8392
law 8420
subst 8395 8391 7985 8419 8421
spec 8407 1 8408
spec 32 8383 8423
subst 8390 8392 7986 8422 8424
+ 7982 8112
+ 5 8426
+ 8378 8115
+ 17 8428
= 8429 25
= 8428 1
+ 7978 7981
+ 7977 8432
+ 1 8433
+ 7979 8434
+ 7997 8377
+ 7996 8436
+ 5 8437
+ 7998 8438
= 8439 1
+ 7979 8433
+ 1 8441
+ 7998 8437
+ 5 8443
= 8444 8
= 8443 1
+ 7979 8432
+ 7977 8447
+ 7998 8436
+ 7996 8449
= 8450 8017
+ 7998 8024
+ 7998 1
+ 7997 8453
= 8452 8454
+ 8037 1
+ 5 8456
= 8040 8457
all 8458
spec 34 7979 1194
spec 8459 7978 8460
spec 8455 7981 8461
refl 8448
law 8463
subst 8451 8447 8382 8462 8464
+ 7998 8017
+ 7996 8453
= 8466 8467
spec 8459 7977 8460
spec 8468 8432 8469
subst 8446 8448 8383 8465 8470
refl 8442
law 8472
subst 8445 8441 8383 8471 8473
+ 7998 8
+ 5 8453
= 8475 8476
spec 8459 1 8460
spec 8477 8433 8478
subst 8440 8442 8384 8474 8479
+ 7981 8112
+ 7979 8481
+ 8377 8115
+ 7998 8483
= 8484 8453
= 8483 1
+ 7978 112
+ 7977 8487
+ 1 8488
+ 7980 8489
+ 7997 127
+ 7996 8491
+ 5 8492
+ 7999 8493
= 8494 1
+ 7980 8488
+ 1 8496
+ 7999 8492
+ 5 8498
= 8499 8
= 8498 1
+ 7980 8487
+ 7977 8502
+ 7999 8491
+ 7996 8504
= 8505 8017
+ 7999 8024
+ 7997 8033
= 8507 8508
* 112 519
+ 8510 8
+ 8510 1
+ 5 8512
= 8511 8513
all 8514
spec 34 7980 1194
spec 8515 7978 8516
spec 8509 112 8517
refl 8503
law 8519
subst 8506 8502 8432 8518 8520
+ 7999 8017
+ 7996 8033
= 8522 8523
spec 8515 7977 8516
spec 8524 8487 8525
subst 8501 8503 8433 8521 8526
refl 8497
law 8528
subst 8500 8496 8433 8527 8529
+ 7999 8
+ 5 8033
= 8531 8532
spec 8515 1 8516
spec 8533 8488 8534
subst 8495 8497 8434 8530 8535
+ 112 8112
+ 7980 8537
+ 127 8115
+ 7999 8539
= 8540 8033
= 8539 1
+ 112 8111
+ 1 8543
+ 127 8114
+ 5 8545
= 8546 8
= 8545 1
+ 112 7978
+ 7977 8549
+ 127 7997
+ 7996 8551
= 8552 8017
= 128 6931
spec 15 112 1194
spec 8554 7978 8555
refl 8550
law 8557
subst 8553 8549 8487 8556 8558
+ 127 8017
+ 7996 128
= 8560 8561
+ 364 8
+ 5 1340
= 8563 8564
all 8565
spec 34 112 1194
spec 8566 7977 8567
spec 8562 7978 8568
subst 8548 8550 8488 8559 8569
refl 8544
law 8571
subst 8547 8543 8488 8570 8572
+ 127 8
+ 5 128
= 8574 8575
spec 8566 1 8567
spec 8576 8111 8577
subst 8542 8544 8489 8573 8578
refl 8538
law 8580
subst 8541 8537 8489 8579 8581
+ 8377 1
+ 7999 128
= 8583 8584
+ 8510 5
+ 8586 1
= 8587 8511
all 8588
spec 23 7980 1194
spec 8589 112 8590
spec 8585 8112 8591
subst 8486 8538 8490 8582 8592
subst 8486 8490 8434 8536 8593
refl 8482
law 8595
subst 8485 8481 8434 8594 8596
+ 8378 1
+ 7998 8583
= 8598 8599
spec 8042 7981 8043
spec 8600 8112 8601
subst 8431 8482 8435 8597 8602
subst 8431 8435 8384 8480 8603
refl 8427
law 8605
subst 8430 8426 8384 8604 8606
+ 8379 1
+ 17 8598
= 8608 8609
spec 8054 7982 8055
spec 8610 8112 8611
subst 8381 8427 8385 8607 8612
subst 8381 8385 7986 8425 8613
+ 7983 6770
+ 8379 7968
= 8616 8608
= 7968 1
* 8104 1
* 8108 5
= 8620 1
* 8103 1
+ 55 8622
* 51 5
* 8107 5
+ 8624 8625
= 8626 1
+ 1 8622
+ 5 8625
= 8629 8
= 8625 1
* 7976 1
+ 8632 8313
* 7995 5
* 512 5
+ 8634 8635
= 8636 1
+ 7977 8313
+ 7996 8635
= 8639 8017
* 512 1
= 8641 8326
spec 66 364 1194
spec 8642 1 8643
refl 8638
law 8645
subst 8640 8313 7978 8644 8646
+ 1 8635
= 8636 8648
= 8634 1
* 127 7978
* 364 7997
= 8652 1
* 1 127
* 8654 364
* 7980 1
* 5 8313
= 8656 8657
spec 86 1 1194
spec 85 127 8659
spec 8658 364 8660
* 127 1
* 8662 364
* 364 5
* 8664 512
= 8665 8326
= 8313 7978
spec 66 127 1194
spec 8667 1 8668
refl 8663
law 8670
subst 8666 8662 8654 8669 8671
= 1 8665
* 8664 1
* 364 59
= 8674 8675
* 8635 1
* 512 59
= 8677 8678
all 8679
spec 86 127 1194
spec 8680 1 8681
spec 8676 364 8682
subst 8673 8663 8651 8683 8671
subst 8653 8663 8655 8672 8684
subst 8653 8655 7977 8661 8685
* 127 8313
* 364 8635
= 8688 8313
refl 8687
law 8690
subst 8689 8313 7978 8644 8691
* 7995 1
* 364 8641
= 8693 8694
spec 8680 364 8681
spec 8695 1 8696
subst 8650 8687 8651 8692 8697
subst 8650 8651 7977 8686 8698
refl 8633
law 8700
subst 8649 8632 7977 8699 8701
subst 8637 8638 8111 8647 8702
* 8107 1
+ 8693 8641
= 8704 8705
* 8268 1
* 8036 1
+ 8708 59
= 8707 8709
all 8710
spec 80 7976 1194
spec 8711 364 8712
spec 8706 1 8713
subst 8631 8633 8111 8703 8714
refl 8628
law 8716
subst 8630 8622 8111 8715 8717
+ 1 8625
= 8626 8719
spec 56 1 1194
refl 8623
law 8722
subst 8720 55 1 8721 8723
subst 8627 8628 8112 8718 8724
* 8108 1
+ 55 8704
= 8726 8727
spec 8320 8103 8321
spec 8728 1 8729
subst 8621 8623 8112 8725 8730
= 7968 64
subst 8732 2395 8104 8360 7971
subst 8618 8619 8112 8731 8733
refl 8615
law 8735
subst 8617 6770 8112 8734 8736
+ 1 7968
= 7974 8738
= 7965 1
= 7965 6931
= 7964 1
= 7964 70
refl 7959
law 8744
subst 8743 2395 8104 8360 8745
subst 8742 8138 7990 8184 8746
refl 7960
law 8748
subst 8741 7959 7990 8747 8749
subst 8740 8020 7983 8058 8750
+ 7960 6770
refl 8752
law 8753
subst 8739 7960 7983 8751 8754
subst 7975 8615 8376 8737 8755
subst 7975 8376 7986 8614 8756
subst 7975 7986 7953 8375 8757
subst 7967 6770 17 7973 8758
subst 7958 7960 512 7963 8759
mp 7954 7955 8760
intro 8761
mp 7951 1194 8762
intro 8763
gen 8764
mp 7945 1194 8765
intro 8766
dne 8767
mp 7942 1194 8768
intro 8769
gen 8770
mp 465 7937 8771
intro 8772
dne 8773
mp 479 7931 8774
intro 8775
intro 8776
intro 8777
gen 8778
gen 8779
gen 8780
gen 8781
gen 8782
mp 489 7924 8783
intro 8784
* 127 112
+ 8786 17
* 666 8787
+ 112 8788
= 8789 1
* 5 112
* 1 8791
* 17 112
* 1 8793
* 112 112
* 17 8795
* 1 8796
+ 17 8793
+ 5 8798
+ 8797 8799
+ 8794 8800
+ 8792 8801
+ 64 8802
* 5 8787
+ 8804 112
* 8805 561
+ 8806 17
= 1 8807
= 8807 1
+ 8797 8798
+ 8794 8810
+ 8792 8811
+ 64 8812
+ 8813 5
* 5 17
* 17 127
* 5 8816
* 112 127
* 5 8818
* 127 127
* 112 8820
* 5 8821
+ 112 8818
+ 8822 8823
+ 8819 8824
+ 8817 8825
+ 8815 8826
+ 8827 17
= 8828 1
+ 8812 5
+ 64 8830
+ 8826 17
+ 8815 8832
+ 8815 1
= 8833 8834
= 8832 1
+ 8811 5
+ 8792 8837
+ 8825 17
+ 8817 8839
+ 8817 1
= 8840 8841
= 8839 1
+ 8810 5
+ 8794 8844
+ 8824 17
+ 8819 8846
+ 8819 1
= 8847 8848
= 8846 1
+ 8798 5
+ 8797 8851
+ 8823 17
+ 8822 8853
+ 8822 1
= 8854 8855
= 8853 1
+ 5 8793
+ 17 8858
+ 112 25
+ 17 113
= 8860 8861
all 8576
spec 34 17 1194
spec 8863 5 8864
spec 8862 8793 8865
+ 8793 5
+ 17 8867
+ 8818 17
+ 112 8869
= 8870 113
+ 8818 1
+ 1 8818
= 8872 8873
spec 15 8793 1194
spec 8874 5 8875
refl 8868
law 8877
subst 8871 8867 8858 8876 8878
+ 8823 1
+ 112 8872
= 8880 8881
+ 5867 1
= 8883 8574
all 8884
spec 23 17 1194
spec 8885 8793 8886
spec 8882 5 8887
subst 8857 8868 8859 8879 8888
subst 8857 8859 8799 8866 8889
refl 8852
law 8891
subst 8856 8851 8799 8890 8892
+ 8824 1
+ 8822 8880
= 8894 8895
* 364 364
* 127 8897
* 17 8898
+ 8899 5
+ 8900 1
+ 8899 8
= 8901 8902
all 8903
spec 23 8797 1194
spec 8904 8798 8905
spec 8896 5 8906
subst 8850 8852 8800 8893 8907
refl 8845
law 8909
subst 8849 8844 8800 8908 8910
+ 8825 1
+ 8819 8894
= 8912 8913
* 17 7976
+ 8915 5
+ 8916 1
+ 8915 8
= 8917 8918
all 8919
spec 23 8794 1194
spec 8920 8810 8921
spec 8914 5 8922
subst 8843 8845 8801 8911 8923
refl 8838
law 8925
subst 8842 8837 8801 8924 8926
+ 8826 1
+ 8817 8912
= 8928 8929
* 112 364
* 17 8931
+ 8932 5
+ 8933 1
+ 8932 8
= 8934 8935
all 8936
spec 23 8792 1194
spec 8937 8811 8938
spec 8930 5 8939
subst 8836 8838 8802 8927 8940
refl 8831
law 8942
subst 8835 8830 8802 8941 8943
+ 8827 1
+ 8815 8928
= 8945 8946
+ 8867 1
+ 8793 8
= 8948 8949
all 8950
spec 23 64 1194
spec 8951 8812 8952
spec 8947 5 8953
subst 8829 8831 8803 8944 8954
= 8807 42
= 8806 1
+ 8794 17
+ 64 8958
+ 51 112
* 8959 8960
+ 8819 112
+ 8815 8962
* 8963 8297
= 8964 1
+ 64 8792
+ 8966 8811
+ 8815 8817
+ 8968 1
+ 8815 8841
= 8969 8970
spec 8951 8792 8952
spec 8971 8811 8972
* 64 8960
* 8958 8960
+ 8974 8975
* 8815 8297
* 8962 8297
+ 8977 8978
= 8979 1
+ 8966 8975
+ 8968 8978
= 8982 8969
= 8978 1
+ 8794 8797
+ 8985 8798
+ 8819 8822
+ 8987 1
+ 8819 8855
= 8988 8989
spec 8920 8797 8921
spec 8990 8798 8991
* 8794 8960
* 17 8960
+ 8993 8994
* 8819 8297
* 112 8297
+ 8996 8997
= 8998 1
+ 8985 8994
+ 8987 8997
= 9001 8988
= 8997 1
+ 8151 8793
* 112 51
+ 9005 8818
= 9006 8873
spec 53 17 1194
refl 9004
law 9009
subst 9007 8151 17 9008 9010
* 112 216
+ 9005 238
= 9012 9013
* 127 8
* 127 5
+ 9016 8662
= 9015 9017
all 9018
spec 74 17 1194
spec 9019 51 9020
spec 9014 112 9021
subst 9003 9004 8798 9011 9022
refl 9000
law 9024
subst 9002 8994 8798 9023 9025
+ 1 8997
= 8998 9027
= 8996 1
* 8794 51
* 8794 112
+ 9030 9031
* 8819 51
* 8819 127
+ 9033 9034
= 9035 1
+ 8794 9031
+ 8819 9034
= 9038 8848
= 9034 1
* 8793 112
* 1 9041
* 8818 127
* 5 9043
= 9044 59
* 8818 1
* 112 8662
= 9046 9047
* 9016 1
* 127 59
= 9049 9050
all 9051
spec 86 17 1194
spec 9052 112 9053
spec 9048 112 9054
refl 9042
law 9056
subst 9045 9041 8796 9055 9057
* 8819 1
* 5 9046
= 9059 9060
spec 85 8793 8659
spec 9061 112 9062
subst 9040 9042 8797 9058 9063
refl 9037
law 9065
subst 9039 9031 8797 9064 9066
+ 1 9034
= 9035 9068
spec 53 8794 1194
refl 9032
law 9071
subst 9069 9030 8794 9070 9072
subst 9036 9037 8985 9067 9073
* 8819 216
+ 9033 9059
= 9075 9076
* 8915 8
* 8915 5
* 8915 1
+ 9079 9080
= 9078 9081
all 9082
spec 74 8794 1194
spec 9083 51 9084
spec 9077 112 9085
subst 9029 9032 8985 9074 9086
refl 8995
law 9088
subst 9028 8993 8985 9087 9089
subst 8999 9000 8986 9026 9090
* 8962 1
+ 9059 238
= 9092 9093
* 8916 1
+ 9080 59
= 9095 9096
all 9097
spec 80 8794 1194
spec 9098 17 9099
spec 9094 8960 9100
subst 8984 8995 8986 9091 9101
subst 8984 8986 8811 8992 9102
refl 8981
law 9104
subst 8983 8975 8811 9103 9105
+ 1 8978
= 8979 9107
= 8977 1
* 64 51
* 64 112
+ 9110 9111
* 8815 51
* 8815 127
+ 9113 9114
= 9115 1
+ 64 9111
+ 8815 9114
= 9118 8834
* 8815 1
* 5 70
= 9120 9121
spec 85 5 8659
spec 9122 112 9123
refl 9117
law 9125
subst 9119 9111 8792 9124 9126
+ 1 9114
= 9115 9128
spec 53 64 1194
refl 9112
law 9131
subst 9129 9110 64 9130 9132
subst 9116 9117 8966 9127 9133
* 8815 216
+ 9113 9120
= 9135 9136
* 8793 8
* 8793 5
* 8793 1
+ 9139 9140
= 9138 9141
all 9142
spec 74 64 1194
spec 9143 51 9144
spec 9137 112 9145
subst 9109 9112 8966 9134 9146
refl 8976
law 9148
subst 9108 8974 8966 9147 9149
subst 8980 8981 8967 9106 9150
* 8963 1
+ 9120 9092
= 9152 9153
* 8867 1
+ 9140 59
= 9155 9156
all 9157
spec 80 64 1194
spec 9158 8958 9159
spec 9154 8960 9160
subst 8965 8976 8967 9151 9161
subst 8965 8967 8813 8973 9162
* 8959 283
* 8963 561
= 9165 9152
= 561 1
+ 112 51
spec 8554 51 8555
= 1 8329
= 8329 1
+ 112 0
s 9172
= 8336 193
add0 112
law 9175
refl 9173
law 9177
subst 9174 9172 112 9176 9178
addS 112 0
law 9180
subst 9171 9173 283 9179 9181
refl 9168
law 9183
subst 9170 9168 283 9182 9184
subst 9167 9168 8960 9169 9185
refl 9164
law 9187
subst 9166 283 8960 9186 9188
* 1 561
= 8806 9190
= 8805 1
+ 64 8794
+ 9193 17
+ 8815 8819
+ 9195 1
+ 8815 8848
= 9196 9197
spec 8951 8794 8952
spec 9198 17 9199
= 8805 6057
= 8804 1
* 1 8858
* 5 25
+ 8815 59
= 9204 9205
spec 73 5 8202
spec 9206 8793 9207
= 8804 59
= 8787 1
= 8787 42
= 8662 8654
spec 66 112 1194
spec 9212 17 9213
refl 445
law 9215
subst 9211 348 8793 9214 9216
subst 9210 8867 8858 8876 9217
refl 448
law 9219
subst 9209 445 8858 9218 9220
subst 9202 9203 9193 9208 9221
refl 449
law 9223
subst 9201 448 9193 9222 9224
subst 9192 9194 8959 9200 9225
refl 450
law 9227
subst 9191 449 8959 9226 9228
subst 8957 9164 8961 9189 9229
subst 8957 8961 8813 9163 9230
refl 451
law 9232
subst 8956 450 8813 9231 9233
subst 8809 8814 8803 8955 9234
subst 8808 451 8803 9235 9233
+ 8797 8858
+ 8794 9237
+ 8792 9238
+ 64 9239
+ 17 9240
+ 17 8818
+ 8822 9242
+ 8819 9243
+ 8817 9244
+ 8815 9245
+ 112 9246
= 9247 1
+ 17 9239
+ 64 9249
+ 112 9245
+ 8815 9251
= 9252 8834
= 9251 1
+ 17 9238
+ 8792 9255
+ 112 9244
+ 8817 9257
= 9258 8841
= 9257 1
+ 17 9237
+ 8794 9261
+ 112 9243
+ 8819 9263
= 9264 8848
= 9263 1
+ 8797 8859
+ 112 9242
+ 8822 9268
= 9269 8855
refl 9267
law 9271
subst 9270 8859 8799 8866 9272
+ 112 8855
+ 8822 113
= 9274 9275
spec 8863 8797 8864
spec 9276 8858 9277
subst 9266 9267 8800 9273 9278
refl 9262
law 9280
subst 9265 9261 8800 9279 9281
+ 112 8848
+ 8819 113
= 9283 9284
spec 8863 8794 8864
spec 9285 9237 9286
subst 9260 9262 8801 9282 9287
refl 9256
law 9289
subst 9259 9255 8801 9288 9290
+ 112 8841
+ 8817 113
= 9292 9293
spec 8863 8792 8864
spec 9294 9238 9295
subst 9254 9256 8802 9291 9296
refl 9250
law 9298
subst 9253 9249 8802 9297 9299
+ 112 8834
+ 8815 113
= 9301 9302
spec 8863 64 8864
spec 9303 9239 9304
subst 9248 9250 8803 9300 9305
= 8789 113
= 8788 1
* 1 112
+ 1 9309
+ 51 9310
* 9311 8858
* 5 127
+ 5 9313
+ 51 9314
* 9315 9242
= 9316 1
+ 8792 8985
+ 64 9318
+ 8858 9319
+ 8817 8987
+ 8815 9321
+ 9242 9322
= 9323 1
+ 8797 8793
+ 8794 9325
+ 8792 9326
+ 64 9327
+ 5 9328
+ 8822 8818
+ 8819 9330
+ 8817 9331
+ 8815 9332
+ 17 9333
= 9334 1
+ 5 9327
+ 64 9336
+ 17 9332
+ 8815 9338
= 9339 8834
= 9338 1
+ 5 9326
+ 8792 9342
+ 17 9331
+ 8817 9344
= 9345 8841
= 9344 1
+ 5 9325
+ 8794 9348
+ 17 9330
+ 8819 9350
= 9351 8848
+ 17 8855
+ 8822 25
= 9353 9354
spec 8407 8797 8408
spec 9355 8793 9356
refl 9349
law 9358
subst 9352 9348 9237 9357 9359
+ 17 8848
+ 8819 25
= 9361 9362
spec 8407 8794 8408
spec 9363 9325 9364
subst 9347 9349 9238 9360 9365
refl 9343
law 9367
subst 9346 9342 9238 9366 9368
+ 17 8841
+ 8817 25
= 9370 9371
spec 8407 8792 8408
spec 9372 9326 9373
subst 9341 9343 9239 9369 9374
refl 9337
law 9376
subst 9340 9336 9239 9375 9377
+ 17 8834
+ 8815 25
= 9379 9380
spec 8407 64 8408
spec 9381 9327 9382
subst 9335 9337 9240 9378 9383
+ 8793 9319
+ 5 9385
+ 8818 9322
+ 17 9387
= 9388 25
= 9387 1
+ 8793 9318
+ 64 9391
+ 8818 9321
+ 8815 9393
= 9394 8834
= 9393 1
+ 8793 8985
+ 8792 9397
+ 8818 8987
+ 8817 9399
= 9400 8841
= 9399 1
+ 8793 8797
+ 8794 9403
+ 8818 8822
+ 8819 9405
= 9406 8848
spec 8874 8797 8875
refl 9404
law 9409
subst 9407 9403 9325 9408 9410
+ 8818 8848
+ 8819 8872
= 9412 9413
+ 7976 8
+ 7976 1
+ 5 9416
= 9415 9417
all 9418
spec 34 8793 1194
spec 9419 8794 9420
spec 9414 8797 9421
subst 9402 9404 9326 9411 9422
refl 9398
law 9424
subst 9401 9397 9326 9423 9425
+ 8818 8841
+ 8817 8872
= 9427 9428
spec 9419 8792 9420
spec 9429 8985 9430
subst 9396 9398 9327 9426 9431
refl 9392
law 9433
subst 9395 9391 9327 9432 9434
+ 8818 8834
+ 8815 8872
= 9436 9437
spec 9419 64 9420
spec 9438 9318 9439
subst 9390 9392 9328 9435 9440
refl 9386
law 9442
subst 9389 9385 9328 9441 9443
+ 9242 1
+ 17 8872
= 9445 9446
spec 8054 8793 8055
spec 9447 9319 9448
subst 9324 9386 9329 9444 9449
subst 9324 9329 9240 9384 9450
* 51 8858
* 9310 8858
+ 9452 9453
* 51 9242
* 9314 9242
+ 9455 9456
= 9457 1
+ 8858 9453
+ 9242 9456
= 9460 9445
= 9456 1
+ 8792 8797
+ 9193 9463
+ 8817 8822
+ 9195 9465
= 9466 1
+ 8794 9463
+ 64 9468
+ 8819 9465
+ 8815 9470
= 9471 8834
+ 8819 8841
+ 8817 8848
= 9473 9474
+ 8915 1
+ 5 9476
= 8918 9477
all 9478
spec 34 8794 1194
spec 9479 8792 9480
spec 9475 8797 9481
refl 9469
law 9483
subst 9472 9468 9318 9482 9484
spec 9198 9463 9199
subst 9467 9469 9319 9485 9486
* 9309 8858
+ 9203 9488
* 5 9242
* 9313 9242
+ 9490 9491
= 9492 1
+ 9193 9488
+ 9195 9491
= 9495 9196
= 9491 1
* 9309 5
* 9309 8793
+ 9498 9499
* 9313 17
* 9313 8818
+ 9501 9502
= 9503 1
+ 8792 9499
+ 8817 9502
= 9506 8841
= 9502 1
* 112 8793
* 1 9509
* 127 8818
* 5 9511
= 9512 59
= 9511 1
* 348 112
* 8786 127
= 9516 8654
refl 9515
law 9518
subst 9517 348 8793 9214 9519
= 1 9516
* 8786 1
* 127 238
= 9522 9523
all 8676
spec 86 112 1194
spec 9525 17 9526
spec 9524 112 9527
subst 9521 9515 9509 9528 9519
subst 9514 9515 9041 9520 9529
subst 9514 9041 8796 9055 9530
refl 9510
law 9532
subst 9513 9509 8796 9531 9533
* 9313 1
* 5 8662
= 9535 9536
spec 85 112 8659
spec 9537 8793 9538
subst 9508 9510 8797 9534 9539
refl 9505
law 9541
subst 9507 9499 8797 9540 9542
+ 1 9502
= 9503 9544
= 9501 1
* 1 148
* 5 146
= 9548 59
spec 9212 5 9213
refl 9547
law 9551
subst 9549 148 8791 9550 9552
spec 9537 5 9538
subst 9546 9547 8792 9553 9554
refl 9500
law 9556
subst 9545 9498 8792 9555 9557
subst 9504 9505 9463 9543 9558
* 9313 25
+ 9501 9535
= 9560 9561
* 17 364
* 9563 8
* 9563 5
* 9563 1
+ 9565 9566
= 9564 9567
all 9568
spec 74 9309 1194
spec 9569 5 9570
spec 9562 8793 9571
subst 9497 9500 9463 9559 9572
refl 9494
law 9574
subst 9496 9488 9463 9573 9575
+ 1 9491
= 9492 9577
refl 9489
law 9579
subst 9578 9203 9193 9208 9580
subst 9493 9494 9464 9576 9581
* 9314 1
+ 59 9535
= 9583 9584
spec 79 9309 8228
spec 9585 8858 9586
subst 9462 9489 9464 9582 9587
subst 9462 9464 9319 9487 9588
refl 9459
law 9590
subst 9461 9453 9319 9589 9591
+ 1 9456
= 9457 9593
= 9455 1
* 51 8793
+ 8624 9596
* 51 8818
+ 2830 9598
= 9599 1
+ 5 9596
+ 17 9598
= 9602 25
spec 56 8793 1194
refl 9601
law 9605
subst 9603 9596 8793 9604 9606
+ 1 9598
= 9599 9608
spec 56 5 1194
refl 9597
law 9611
subst 9609 8624 5 9610 9612
subst 9600 9601 8858 9607 9613
* 51 25
+ 2830 55
= 9615 9616
* 51 8
+ 8624 55
= 9618 9619
all 9620
spec 74 51 1194
spec 9621 5 9622
spec 9617 8793 9623
subst 9595 9597 8858 9614 9624
refl 9454
law 9626
subst 9594 9452 8858 9625 9627
subst 9458 9459 9320 9592 9628
* 9315 1
+ 55 9583
= 9630 9631
spec 8320 9310 8321
spec 9632 8858 9633
subst 9317 9454 9320 9629 9634
subst 9317 9320 9240 9451 9635
* 9311 445
* 9315 8787
= 9638 9630
refl 9637
law 9640
subst 9639 445 8858 9218 9641
* 1 8787
= 8788 9643
= 666 1
+ 9310 51
+ 9314 51
= 9647 1
+ 51 9309
+ 1 9649
+ 5 216
+ 51 8
= 9651 9652
spec 34 1 1194
spec 33 51 9654
spec 9653 9309 9655
+ 9309 51
+ 1 9657
+ 9313 51
+ 5 9659
= 9660 8
+ 9313 1
+ 1 9313
= 9662 9663
spec 15 9309 1194
spec 9664 51 9665
refl 9658
law 9667
subst 9661 9657 9649 9666 9668
+ 9314 1
+ 5 9662
= 9670 9671
spec 22 9309 8097
spec 9672 51 9673
subst 9648 9658 9650 9669 9674
subst 9648 9650 9311 9656 9675
s 9310
= 1 9647
+ 9310 0
s 9679
+ 9314 0
s 9681
= 9682 193
add0 9310
law 9684
refl 9680
law 9686
subst 9683 9679 9310 9685 9687
addS 9310 0
law 9689
subst 9648 9680 9677 9688 9690
refl 9646
law 9692
subst 9678 9646 9677 9691 9693
= 666 193
= 568 1
* 8960 1
* 8297 5
= 9698 1
+ 55 238
+ 8624 9016
= 9701 1
+ 1 238
+ 5 9016
= 9704 8
spec 9212 1 9213
refl 9703
law 9707
subst 9705 238 9309 9706 9708
+ 1 9016
= 9701 9710
refl 9700
law 9712
subst 9711 55 1 8721 9713
subst 9702 9703 9310 9709 9714
* 8297 1
+ 55 8662
= 9716 9717
spec 8320 112 8321
spec 9718 1 9719
subst 9699 9700 9310 9715 9720
= 568 64
refl 288
law 9723
subst 9722 283 8960 9186 9724
subst 9696 9697 9310 9721 9725
refl 444
law 9727
subst 9695 288 9310 9726 9728
subst 9645 9677 9646 9694 9729
subst 9645 9646 9311 9676 9730
refl 446
law 9732
subst 9644 444 9311 9731 9733
subst 9308 9637 9312 9642 9734
subst 9308 9312 9240 9636 9735
refl 447
law 9737
subst 9307 446 9240 9736 9738
subst 8790 9241 8803 9306 9739
subst 8790 8803 451 9236 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 456 8785 9745
intro 9746
imp 423 7508
all 9748
imp 9749 89
all 9750
imp 9751 89
imp 204 9752
all 9753
spec 9753 1 1194
spec 92 1 1194
mp 92 9755 9756
intro 9757
imp 287 7508
all 9759
imp 9760 89
all 9761
imp 9762 89
imp 379 9763
imp 9753 9764
all 9765
imp 2813 434
all 9767
imp 9768 89
all 9769
imp 9770 89
imp 97 9771
ind 9753
* 6 112
s 9774
* 9775 1
* 303 0
s 9777
= 9776 9778
imp 9779 89
all 9780
imp 9781 89
imp 2813 9782
all 9783
spec 9769 0 1194
mp 2813 2866 1194
mp 97 9786 2917
mp 180 2858 9787
intro 9788
dne 9789
intro 9790
gen 9791
mp 9784 9785 9792
intro 9793
intro 9794
mp 9772 9773 9795
spec 6729 5 6730
mp 102 9797 6732
mp 379 9798 1194
mp 204 1194 9799
* 6309 17
s 9801
= 7516 9802
imp 9803 89
all 9804
imp 9805 89
imp 920 9806
all 9807
imp 9808 89
all 9809
imp 9810 89
* 384 5
= 9812 7725
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
= 113 112
imp 9819 89
all 9820
imp 9821 89
* 514 5
= 9823 7736
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 879 9830
imp 7664 9831
imp 6307 9832
imp 2870 9833
imp 5944 6357
imp 229 9835
all 9836
* 685 5
s 7761
= 9838 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 379 9846
imp 6431 9847
imp 9837 9848
imp 6353 9849
all 9850
= 216 519
imp 9852 89
all 9853
imp 9854 89
= 59 690
imp 9856 89
all 9857
imp 9858 89
imp 363 9859
imp 229 9860
all 9861
* 718 5
* 1302 1
s 9864
= 9863 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 379 9872
imp 375 9873
imp 9862 9874
imp 9855 9875
all 9876
all 9877
spec 400 112 1194
spec 9878 17 9879
spec 9851 17 9880
spec 9834 5 9881
mp 359 9882 1194
mp 371 9883 1194
spec 92 17 1194
mp 9822 9884 9885
mp 740 9886 1194
* 7866 17
s 9888
= 7892 9889
imp 9890 89
all 9891
imp 9892 89
imp 3880 9893
all 9894
imp 9895 89
all 9896
imp 9897 89
* 6535 1
* 6563 17
s 9900
= 9899 9901
imp 9902 89
all 9903
imp 9904 89
imp 1044 9905
all 9906
imp 9907 89
all 9908
imp 9909 89
* 127 9889
+ 9911 17
* 7866 9912
s 9913
= 7892 9914
imp 9915 89
all 9916
imp 9917 89
imp 3880 9918
all 9919
* 17 7725
+ 9921 1
spec 9908 9922 1194
* 718 1
= 9924 5
imp 9925 89
all 9926
imp 9927 89
s 7968
* 7565 9929
* 112 9929
+ 9931 5
* 6309 9932
s 9933
= 1 9914
* 7866 1
s 9936
* 127 9937
+ 9938 1
* 7866 9939
s 9940
* 7868 9937
= 9941 9942
* 6563 1
s 9944
* 5 9945
+ 9946 1
* 6563 9947
s 9948
* 6563 5
s 9950
* 9951 9945
= 9949 9952
all 9953
spec 411 6309 1194
spec 9954 112 9955
spec 9943 5 9956
refl 9934
law 9958
subst 9935 9934 9930 9957 9959
* 7868 9889
= 7892 9961
imp 9962 89
all 9963
imp 9964 89
* 6563 364
s 9966
= 9924 9967
imp 9968 89
all 9969
imp 9970 89
* 9967 5
= 9924 9972
imp 9973 89
all 9974
imp 9975 89
imp 9971 9976
= 7818 17
imp 9978 89
all 9979
imp 9980 89
= 7818 69
imp 9982 89
all 9983
imp 9984 89
imp 9981 9985
all 9986
* 193 512
s 9988
spec 249 9989 1194
spec 9987 7565 9990
spec 9977 9929 9991
= 9899 9967
imp 9993 89
all 9994
imp 9995 89
imp 1068 9996
spec 9997 1 1194
spec 209 127 7457
mp 3880 3882 1194
mp 3776 9999 10000
mp 973 10001 1194
mp 1200 9998 10002
mp 7896 9992 10003
mp 9965 1194 10004
intro 10005
* 6563 112
s 10007
* 9967 10008
= 9899 10009
imp 10010 89
all 10011
imp 10012 89
subst 842 1 127 1194 2281
* 925 690
s 10015
* 10016 1
= 10017 5
imp 10018 89
all 10019
imp 10020 89
* 9929 7565
= 1 9961
* 7868 1
* 1 7868
= 10024 10025
spec 66 7565 1194
spec 10026 9929 10027
refl 9930
law 10029
subst 10023 9930 10022 10028 10030
* 5653 1
= 10032 9889
imp 10033 89
all 10034
imp 10035 89
= 10017 10008
imp 10037 89
all 10038
imp 10039 89
* 10008 5
= 10017 10041
imp 10042 89
all 10043
imp 10044 89
imp 10040 10045
* 1858 723
s 10047
* 10048 1
= 10049 17
imp 10050 89
all 10051
imp 10052 89
= 10049 69
imp 10054 89
all 10055
imp 10056 89
imp 10053 10057
all 10058
spec 249 5624 1194
spec 10059 9929 10060
spec 10046 7565 10061
* 5624 17
= 10063 9929
spec 10034 17 1194
mp 10064 10065 1194
intro 10066
mp 10036 10062 10067
subst 10021 10022 9930 10031 10068
subst 10013 127 1 10014 10069
mp 9965 1194 10070
intro 10071
mp 973 10006 10072
intro 10073
dne 10074
subst 9928 9930 9934 9960 10075
intro 10076
gen 10077
mp 9920 9923 10078
intro 10079
mp 9910 1194 10080
intro 10081
gen 10082
mp 9815 1194 10083
intro 10084
dne 10085
mp 9898 1194 10086
intro 10087
gen 10088
mp 9818 9887 10089
intro 10090
dne 10091
mp 9811 1194 10092
intro 10093
gen 10094
mp 9751 9800 10095
intro 10096
dne 10097
intro 10098
intro 10099
gen 10100
mp 9766 9796 10101
mp 9754 9758 10102
intro 10103
intro 10104
gen 10105
gen 10106
mp 443 9747 10107
intro 10108
s 148
* 17 10110
+ 10111 5
* 112 10112
s 10113
= 10114 1
* 17 17
* 5 10116
* 1 10117
* 1 17
+ 10119 8815
+ 10118 10120
+ 51 10121
s 348
* 10123 10110
= 1 10124
= 10124 1
+ 51 8815
+ 51 10119
* 10127 10128
+ 51 8793
+ 51 8791
* 10130 10131
= 10132 1
+ 10118 8815
+ 10128 10134
* 5 8796
+ 10136 8793
+ 10131 10137
= 10138 1
+ 10119 10134
+ 51 10140
+ 8791 10137
+ 51 10142
= 10143 216
+ 10136 1
+ 8791 10145
+ 8791 1
+ 10136 10147
= 10146 10148
+ 8816 8
+ 8816 1
+ 5 10151
= 10150 10152
all 10153
spec 34 10119 1194
spec 10154 10118 10155
spec 10149 8815 10156
refl 10141
law 10158
subst 10144 10140 10121 10157 10159
+ 10131 1
+ 51 10147
= 10161 10162
+ 8316 1
= 10164 9652
all 10165
spec 23 51 1194
spec 10166 10119 10167
spec 10163 10134 10168
subst 10139 10141 10122 10160 10169
* 51 10128
* 8815 10128
+ 10171 10172
* 51 10131
* 8793 10131
+ 10174 10175
= 10176 1
+ 10128 10172
+ 10131 10175
= 10179 10161
= 10175 1
+ 8815 10118
+ 8793 1
+ 1 8793
= 10183 10184
spec 15 8815 1194
spec 10185 10118 10186
* 8815 10119
+ 9113 10188
* 8793 51
* 8793 8791
+ 10190 10191
= 10192 1
+ 8815 10188
+ 8793 10191
= 10195 10183
= 10191 1
* 1 10116
* 5 10198
* 5 8795
* 17 10200
= 10201 1
* 64 10116
spec 9122 10116 9123
* 59 10116
* 69 8795
* 1 8795
= 10206 10207
= 70 10119
spec 66 5 1194
spec 10209 1 10210
refl 10205
law 10212
subst 10208 59 64 10211 10213
= 1 10206
* 148 1
* 112 59
= 10216 10217
all 10218
spec 86 5 1194
spec 10219 1 10220
spec 84 10116 10221
subst 10215 10205 10199 10222 10213
subst 10202 10205 10203 10214 10223
subst 10202 10203 10118 10204 10224
* 17 10119
* 5 10226
* 112 8791
* 17 10228
= 10229 70
= 10228 1
* 10119 17
* 8791 1
* 5 238
= 10233 10234
spec 85 17 8659
spec 10235 17 10236
* 70 17
* 148 112
= 10239 9309
= 238 9309
spec 66 17 1194
spec 10241 1 10242
refl 10238
law 10244
subst 10240 70 10119 10243 10245
= 1 10239
spec 9052 1 9053
spec 10218 17 10248
subst 10247 10238 10226 10249 10245
subst 10231 10238 10232 10246 10250
subst 10231 10232 10198 10237 10251
refl 10227
law 10253
subst 10230 10226 10198 10252 10254
* 17 238
= 9140 10256
spec 10219 17 10220
spec 10257 10119 10258
subst 10197 10227 10199 10255 10259
subst 10197 10199 10118 10225 10260
refl 10194
law 10262
subst 10196 10188 10118 10261 10263
+ 1 10191
= 10192 10265
spec 53 8815 1194
refl 10189
law 10268
subst 10266 9113 8815 10267 10269
subst 10193 10194 10182 10264 10270
* 8793 216
+ 10190 9140
= 10272 10273
* 8818 8
* 8818 5
+ 10276 9046
= 10275 10277
all 10278
spec 74 8815 1194
spec 10279 51 10280
spec 10274 10119 10281
subst 10181 10189 10182 10271 10282
subst 10181 10182 10134 10187 10283
refl 10178
law 10285
subst 10180 10172 10134 10284 10286
+ 1 10175
= 10176 10288
= 10174 1
* 51 51
* 51 10119
+ 10291 10292
* 51 8791
+ 10291 10294
= 10295 1
+ 51 10292
+ 51 10294
= 10298 216
spec 56 10119 1194
refl 10297
law 10301
subst 10299 10292 10119 10300 10302
+ 1 10294
= 10295 10304
spec 56 51 1194
refl 10293
law 10307
subst 10305 10291 51 10306 10308
subst 10296 10297 10128 10303 10309
* 51 216
+ 10291 55
= 10311 10312
spec 9621 51 9622
spec 10313 10119 10314
subst 10290 10293 10128 10310 10315
refl 10173
law 10317
subst 10289 10171 10128 10316 10318
subst 10177 10178 10135 10287 10319
* 10130 1
+ 55 9140
= 10321 10322
spec 8320 8815 8321
spec 10323 10128 10324
subst 10133 10173 10135 10320 10325
subst 10133 10135 10122 10170 10326
* 10127 402
* 10130 10110
= 10329 10321
= 10110 1
+ 10119 51
+ 1 8791
= 10147 10333
spec 15 10119 1194
spec 10334 51 10335
s 10119
+ 8791 51
= 1 10338
= 10338 1
+ 10119 0
s 10341
+ 8791 0
s 10343
= 10344 193
add0 10119
law 10346
refl 10342
law 10348
subst 10345 10341 10119 10347 10349
addS 10119 0
law 10351
subst 10340 10342 10337 10350 10352
refl 10332
law 10354
subst 10339 10332 10337 10353 10355
= 10110 193
refl 402
law 10358
subst 10357 70 10119 10243 10359
subst 10331 10337 10332 10356 10360
subst 10331 10332 10128 10336 10361
refl 10328
law 10363
subst 10330 402 10128 10362 10364
* 1 10110
= 10124 10366
= 10123 1
+ 8815 51
spec 10185 51 10186
s 8815
+ 8793 51
= 1 10372
= 10372 1
+ 8815 0
s 10375
+ 8793 0
s 10377
= 10378 193
add0 8815
law 10380
refl 10376
law 10382
subst 10379 10375 8815 10381 10383
addS 8815 0
law 10385
subst 10374 10376 10371 10384 10386
refl 10369
law 10388
subst 10373 10369 10371 10387 10389
= 10123 193
spec 10241 5 10242
refl 407
law 10393
subst 10391 69 8815 10392 10394
subst 10368 10371 10369 10390 10395
subst 10368 10369 10127 10370 10396
refl 408
law 10398
subst 10367 407 10127 10397 10399
subst 10126 10328 10129 10365 10400
subst 10126 10129 10122 10327 10401
subst 10125 408 10122 10402 10399
+ 10121 51
+ 8791 8793
+ 10136 10405
+ 10406 51
= 10407 1
+ 51 10120
+ 10118 10409
+ 10136 216
+ 51 10145
= 10411 10412
* 17 8821
+ 10414 8
+ 10414 1
+ 5 10416
= 10415 10417
all 10418
spec 34 10118 1194
spec 10419 51 10420
spec 10413 10120 10421
+ 10120 51
+ 10118 10423
+ 10405 51
+ 10136 10425
= 10426 10145
= 10425 1
+ 10119 10127
+ 8791 216
= 10430 10162
spec 10154 51 10155
spec 10431 8815 10432
+ 10119 10369
+ 8791 10372
= 10435 10147
refl 10434
law 10437
subst 10436 10369 10127 10370 10438
+ 10405 1
+ 8791 10183
= 10440 10441
+ 8816 5
+ 10443 1
= 10444 10150
all 10445
spec 23 10119 1194
spec 10446 8815 10447
spec 10442 51 10448
subst 10428 10434 10429 10439 10449
subst 10428 10429 10409 10433 10450
refl 10424
law 10452
subst 10427 10423 10409 10451 10453
+ 10406 1
+ 10136 10440
= 10455 10456
+ 10414 5
+ 10458 1
= 10459 10415
all 10460
spec 23 10118 1194
spec 10461 10120 10462
spec 10457 51 10463
subst 10408 10424 10410 10454 10464
subst 10408 10410 10122 10422 10465
s 10121
= 1 10407
+ 10121 0
s 10469
+ 10406 0
s 10471
= 10472 193
add0 10121
law 10474
refl 10470
law 10476
subst 10473 10469 10121 10475 10477
addS 10121 0
law 10479
subst 10408 10470 10467 10478 10480
refl 10404
law 10482
subst 10468 10404 10467 10481 10483
= 10114 193
= 10113 1
* 1 8815
+ 10487 5
+ 1 10488
* 17 10489
* 5 8793
+ 10491 17
+ 5 10492
* 112 10493
= 10494 1
* 17 10488
+ 70 10496
* 112 10492
+ 148 10498
= 10499 1
+ 10119 10496
+ 8791 10498
= 10502 10147
= 10498 1
* 17 10487
+ 10505 69
* 112 10491
+ 10507 348
= 10508 1
+ 10118 69
+ 10136 348
= 10511 10145
refl 10510
law 10513
subst 10512 69 8815 10392 10514
+ 1 348
= 10508 10516
= 10507 1
* 17 8815
* 1 10519
* 5 9509
= 10521 59
= 9509 1
* 8815 17
spec 10257 17 10258
* 69 17
= 9515 9309
refl 10526
law 10528
subst 10527 69 8815 10392 10529
= 1 9515
* 348 1
* 112 70
= 10532 10533
spec 9052 5 9053
spec 10534 17 10535
subst 10531 10526 10519 10536 10529
subst 10523 10526 10524 10530 10537
subst 10523 10524 10117 10525 10538
refl 10520
law 10540
subst 10522 10519 10117 10539 10541
* 10119 8815
spec 10235 8815 10236
* 70 8815
* 148 8793
= 10546 8794
refl 10545
law 10548
subst 10547 70 10119 10243 10549
= 1 10546
spec 10218 8815 10248
subst 10551 10545 10505 10552 10549
subst 10518 10545 10543 10550 10553
subst 10518 10543 10520 10544 10554
subst 10518 10520 10118 10542 10555
refl 10506
law 10557
subst 10517 10505 10118 10556 10558
subst 10509 10510 10134 10515 10559
+ 10491 1
* 112 10561
+ 10507 238
= 10562 10563
spec 9019 10487 9020
spec 10564 5 10565
subst 10504 10506 10134 10560 10566
refl 10501
law 10568
subst 10503 10496 10134 10567 10569
+ 1 10498
= 10499 10571
refl 10497
law 10573
subst 10572 70 10119 10243 10574
subst 10500 10501 10140 10570 10575
spec 9019 1 9020
spec 8164 10488 10577
subst 10495 10497 10140 10576 10578
subst 10495 10140 10121 10157 10579
= 10113 238
= 10112 1
+ 10488 1
+ 10492 5
= 10584 1
+ 10487 13
+ 10491 8
+ 5 10561
= 10587 10588
* 17 8818
+ 10590 8
+ 10590 1
+ 5 10592
= 10591 10593
all 10594
spec 34 10487 1194
spec 10595 1 10596
spec 10589 5 10597
+ 10487 8
+ 10491 18
= 10600 10561
refl 10599
law 10602
subst 10601 8 13 8365 10603
+ 10492 1
+ 10491 25
= 10605 10606
+ 10590 5
+ 10608 1
= 10609 10591
all 10610
spec 23 10487 1194
spec 10611 5 10612
spec 10607 1 10613
subst 10585 10599 10586 10604 10614
subst 10585 10586 10489 10598 10615
= 10112 13
= 10111 1
* 5 10128
* 17 10131
= 10620 1
+ 5 10487
spec 7483 10487 7484
* 5 10119
+ 8148 10624
* 17 8791
+ 8151 10626
= 10627 1
+ 5 10624
+ 17 10626
= 10630 25
= 10626 1
* 64 17
spec 9122 17 9123
* 59 17
* 69 112
= 10636 9309
refl 10635
law 10638
subst 10637 59 64 10211 10639
= 1 10636
spec 84 17 10221
subst 10641 10635 10624 10642 10639
subst 10632 10635 10633 10640 10643
subst 10632 10633 10487 10634 10644
refl 10629
law 10646
subst 10631 10624 10487 10645 10647
+ 1 10626
= 10627 10649
refl 10625
law 10651
subst 10650 8148 5 8174 10652
subst 10628 10629 10622 10648 10653
spec 8181 10119 8182
subst 10621 10625 10622 10654 10655
subst 10621 10622 10488 10623 10656
= 10111 70
refl 403
law 10659
subst 10658 402 10128 10362 10660
subst 10618 10619 10488 10657 10661
refl 404
law 10663
subst 10617 403 10488 10662 10664
subst 10582 10583 10489 10616 10665
refl 405
law 10667
subst 10581 404 10489 10666 10668
subst 10486 10490 10121 10580 10669
refl 406
law 10671
subst 10485 405 10121 10670 10672
subst 10115 10467 10404 10484 10673
subst 10115 10404 10122 10466 10674
subst 10115 10122 408 10403 10675
gen 10676
gen 10677
gen 10678
mp 412 10109 10679
intro 10680
* 957 5
* 5624 1
s 10683
= 10682 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
= 58 364
imp 10692 89
all 10693
spec 6306 193 1194
spec 220 1 1194
mp 220 10695 10696
imp 635 186
imp 1125 10698
spec 1353 17 1354
spec 10699 112 10700
+ 193 5
= 10702 17
spec 421 5 1194
+ 6 17
= 10705 1
+ 51 13
+ 168 5
= 1 10708
= 10708 1
+ 51 17
+ 10711 5
= 10712 1
+ 51 18
= 10714 216
refl 9652
law 10716
subst 10715 8 13 8365 10717
+ 10711 1
+ 51 25
= 10719 10720
spec 10166 5 10167
spec 10721 1 10722
subst 10713 9652 10707 10718 10723
= 10708 13
= 168 1
+ 5 51
spec 7483 51 7484
+ 17 51
= 1 10729
= 10729 1
+ 5 0
s 10732
+ 17 0
s 10734
= 10735 193
add0 5
law 10737
refl 10733
law 10739
subst 10736 10732 5 10738 10740
addS 5 0
law 10742
subst 10731 10733 6 10741 10743
refl 10727
law 10745
subst 10730 10727 6 10744 10746
subst 10726 10727 8316 10728 10747
refl 7
law 10749
subst 10725 6 8316 10748 10750
subst 10710 10164 10707 10724 10751
subst 10709 7 10707 10752 10750
+ 216 5
spec 10166 1 10167
spec 10165 5 10755
= 10705 42
= 6 1
+ 1 51
spec 15 1 1194
spec 14 51 10760
= 1 10727
= 10727 1
+ 1 0
s 10764
= 10733 193
add0 1
law 10767
refl 10765
law 10769
subst 10766 10764 1 10768 10770
addS 1 0
law 10772
subst 10763 10765 193 10771 10773
refl 10759
law 10775
subst 10762 10759 193 10774 10776
subst 10758 10759 216 10761 10777
refl 10702
law 10779
subst 10757 193 216 10778 10780
subst 10706 10754 10707 10756 10781
subst 10706 10707 7 10753 10782
subst 10706 7 17 1194 10783
mp 10703 10704 10784
intro 10785
mp 423 10701 10786
mp 862 10787 1194
mp 879 10697 10788
* 1275 5
s 10032
= 10790 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
* 957 1
* 956 956
* 956 10800
s 10801
= 10799 10802
imp 10803 89
all 10804
= 216 956
imp 10806 89
all 10807
imp 10808 89
spec 346 380 1194
= 216 568
imp 10811 89
all 10812
imp 10813 89
imp 229 10814
imp 7672 10815
spec 236 168 1194
spec 10816 364 10817
mp 7668 10818 7703
mp 6353 10819 1194
mp 10809 10810 10820
* 1490 5
s 10017
= 10822 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
* 561 1274
* 3162 10831
+ 10832 5
* 1275 10833
= 10834 10791
imp 10835 89
all 10836
imp 10837 89
* 283 5
* 283 956
* 10839 10840
+ 10841 1
spec 10828 10842 1194
* 957 10842
* 5624 10841
s 10845
= 10844 10846
spec 10836 10841 1194
= 10834 1
* 957 10841
+ 10850 10799
* 1275 10832
+ 10852 10790
= 10853 1
+ 10850 10802
* 1274 1274
* 1274 10856
s 10857
+ 10852 10858
= 10859 1
* 513 10841
s 10861
+ 10850 10862
* 758 10832
s 10864
+ 10852 10865
= 10866 1
+ 957 513
* 10868 10841
s 10869
+ 1275 758
* 10871 10832
s 10872
* 1 10832
s 10874
= 10873 10875
= 1 5653
= 5653 1
+ 283 168
* 10879 512
s 10880
+ 561 283
* 10882 519
s 10883
= 10884 1
+ 956 513
s 10886
= 1 10871
+ 1275 1
+ 1274 1
s 10890
= 10889 10891
spec 11 956 1194
spec 10892 513 10893
refl 10868
law 10895
subst 10888 10868 10887 10894 10896
= 10884 193
* 10882 1
+ 571 288
= 10899 10900
+ 563 5
* 10902 1
+ 6945 59
= 10903 10904
all 10905
spec 80 283 1194
spec 10906 168 10907
spec 10901 512 10908
refl 10881
law 10910
subst 10898 10880 10886 10909 10911
subst 10885 10887 10868 10897 10912
* 1 519
s 10914
= 5653 10915
+ 283 17
s 10917
= 1 10882
addS 283 17
law 10920
refl 10879
law 10922
subst 10919 10879 10918 10921 10923
= 563 193
+ 561 112
= 1 10926
refl 10917
law 10928
subst 10927 10917 127 1194 10929
refl 561
law 10931
subst 10925 127 10917 10930 10932
subst 8328 10918 10879 10924 10933
refl 5624
law 10935
subst 10916 561 10879 10934 10936
subst 10878 10881 10868 10913 10937
subst 10877 5624 10868 10938 10936
refl 10870
law 10940
subst 10876 10868 5624 10939 10941
+ 10850 10861
s 10943
+ 10852 10864
s 10945
= 10946 193
= 1 10872
* 10871 1
* 1275 1
* 758 1
+ 10950 10951
= 10949 10952
+ 1490 5
* 10954 1
* 1490 1
+ 10956 59
= 10955 10957
all 10958
spec 80 957 1194
spec 10959 513 10960
spec 10953 10841 10961
refl 10869
law 10963
subst 10948 10869 10943 10962 10964
refl 10944
law 10966
subst 10947 10943 10869 10965 10967
addS 10850 10861
law 10969
subst 10867 10944 10870 10968 10970
subst 10867 10870 10846 10942 10971
+ 10852 193
= 10859 10973
= 1 10864
= 10864 1
* 168 10839
* 512 10840
* 10977 10978
* 519 10831
* 1 10980
= 10981 10857
* 283 3162
= 1 10983
= 10983 1
* 168 5
* 283 10986
* 283 17
* 561 10988
= 10989 571
refl 10987
law 10991
subst 10990 10986 512 1194 10992
+ 10491 8791
+ 8815 10994
+ 5 10995
= 1 10989
= 10989 1
+ 5 8815
* 8960 10999
* 8297 8798
= 11001 1
+ 10999 10994
+ 8798 1
+ 17 10183
= 11004 11005
spec 8054 8815 8055
spec 11006 10994 11007
* 51 10999
* 112 10999
+ 11009 11010
* 51 8798
* 127 8798
+ 11012 11013
= 11014 1
+ 10999 11010
+ 8798 11013
= 11017 11004
= 11013 1
+ 8791 10491
+ 1 8816
= 10151 11021
spec 15 8791 1194
spec 11022 10491 11023
* 112 8815
+ 148 11025
* 127 8793
+ 146 11027
= 11028 1
+ 8791 11025
+ 8816 11027
= 11031 10151
= 11027 1
* 5 348
* 17 8786
= 11035 70
refl 11034
law 11037
subst 11036 348 8793 9214 11038
* 8791 17
* 8816 1
* 17 8662
= 11041 11042
spec 10219 112 10220
spec 11043 17 11044
* 148 17
* 146 112
= 11047 9309
refl 11046
law 11049
subst 11048 148 8791 9550 11050
= 1 11047
* 146 1
* 127 70
= 11053 11054
spec 9525 5 9526
spec 11055 17 11056
subst 11052 11046 11025 11057 11050
subst 11033 11046 11040 11051 11058
subst 11033 11040 11034 11045 11059
subst 11033 11034 10491 11039 11060
refl 11030
law 11062
subst 11032 11025 10491 11061 11063
+ 1 11027
= 11028 11065
refl 11026
law 11067
subst 11066 148 8791 9550 11068
subst 11029 11030 11020 11064 11069
* 127 25
+ 146 8662
= 11071 11072
* 364 8
+ 8664 8313
= 11074 11075
all 11076
spec 74 112 1194
spec 11077 5 11078
spec 11073 8815 11079
subst 11019 11026 11020 11070 11080
subst 11019 11020 10994 11024 11081
refl 11016
law 11083
subst 11018 11010 10994 11082 11084
+ 1 11013
= 11014 11086
= 11012 1
* 51 8815
+ 8624 11089
+ 2830 9596
= 11091 1
+ 5 11089
+ 17 9596
= 11094 25
spec 56 8815 1194
refl 11093
law 11097
subst 11095 11089 8815 11096 11098
+ 1 9596
= 11091 11100
refl 11090
law 11102
subst 11101 8624 5 9610 11103
subst 11092 11093 10999 11099 11104
spec 9617 8815 9623
subst 11088 11090 10999 11105 11106
refl 11011
law 11108
subst 11087 11009 10999 11107 11109
subst 11015 11016 11003 11085 11110
spec 9718 10999 9719
subst 11002 11011 11003 11111 11112
subst 11002 11003 10996 11008 11113
* 8960 10986
* 8297 10988
= 11116 9716
= 10988 1
* 10711 5
* 8960 17
= 11120 1
+ 8624 69
+ 2830 348
= 11123 1
+ 5 69
+ 17 348
= 11126 25
refl 11125
law 11128
subst 11127 69 8815 10392 11129
= 11123 10516
refl 11122
law 11132
subst 11131 8624 5 9610 11133
subst 11124 11125 10999 11130 11134
= 9697 9700
spec 8320 17 8321
spec 11136 5 11137
subst 11121 11122 10999 11135 11138
= 10988 10119
= 283 1
spec 6058 51 6059
= 1 9168
= 9168 1
= 9173 193
add0 17
law 11146
refl 10735
law 11148
subst 11145 10734 17 11147 11149
addS 17 0
law 11151
subst 11144 10735 168 11150 11152
refl 10729
law 11154
subst 11143 10729 168 11153 11155
subst 11141 10729 10711 11142 11156
refl 10986
law 11158
subst 11140 168 10711 11157 11159
subst 11118 11119 10999 11139 11160
refl 11115
law 11162
subst 11117 10986 10999 11161 11163
* 1 10988
= 10989 11165
subst 11166 283 8960 9186 10992
subst 10998 11115 11000 11164 11167
subst 10998 11000 10996 11114 11168
subst 10997 10987 10996 11169 10992
+ 5 8791
* 10711 11171
+ 17 8816
* 8960 11173
= 11174 1
+ 8815 10491
+ 11171 11176
+ 8793 10590
+ 11173 11178
= 11179 1
+ 8791 11176
+ 5 11181
+ 8816 11178
+ 17 11183
= 11184 25
= 11183 1
+ 8815 11020
+ 8816 10590
+ 8793 11188
= 11189 10183
refl 11187
law 11191
subst 11190 11020 10994 11024 11192
+ 8816 10183
+ 8793 10151
= 11194 11195
+ 8931 8
+ 8931 1
+ 5 11198
= 11197 11199
all 11200
spec 34 8791 1194
spec 11201 8815 11202
spec 11196 10491 11203
subst 11186 11187 10995 11193 11204
refl 11182
law 11206
subst 11185 11181 10995 11205 11207
+ 11173 1
+ 17 10151
= 11209 11210
spec 8054 8791 8055
spec 11211 11176 11212
subst 11180 11182 10996 11208 11213
* 51 11171
* 17 11171
+ 11215 11216
* 51 11173
* 112 11173
+ 11218 11219
= 11220 1
+ 11171 11216
+ 11173 11219
= 11223 11209
= 11219 1
+ 69 10626
* 112 8816
+ 348 11227
= 11228 1
+ 8815 10626
+ 8793 11227
= 11231 10183
= 11227 1
* 8815 112
spec 10257 112 10258
* 348 127
= 11236 8654
refl 10636
law 11238
subst 11237 69 8815 10392 11239
= 1 11236
spec 10534 112 10535
subst 11241 10636 10626 11242 11239
subst 11233 10636 11234 11240 11243
subst 11233 11234 10491 11235 11244
refl 11230
law 11246
subst 11232 10626 10491 11245 11247
+ 1 11227
= 11228 11249
refl 11226
law 11251
subst 11250 69 8815 10392 11252
subst 11229 11230 11176 11248 11253
* 112 25
+ 348 238
= 11255 11256
spec 9019 5 9020
spec 11257 8791 11258
subst 11225 11226 11176 11254 11259
refl 11222
law 11261
subst 11224 11216 11176 11260 11262
+ 1 11219
= 11220 11264
= 11218 1
+ 8624 10294
* 51 8816
+ 2830 11268
= 11269 1
+ 5 10294
+ 17 11268
= 11272 25
spec 56 8791 1194
refl 11271
law 11275
subst 11273 10294 8791 11274 11276
+ 1 11268
= 11269 11278
refl 11267
law 11280
subst 11279 8624 5 9610 11281
subst 11270 11271 11171 11277 11282
spec 9617 8791 9623
subst 11266 11267 11171 11283 11284
refl 11217
law 11286
subst 11265 11215 11171 11285 11287
subst 11221 11222 11177 11263 11288
spec 11136 11171 11137
subst 11175 11217 11177 11289 11290
subst 11175 11177 10996 11214 11291
* 10711 10839
* 8960 3162
= 11294 9697
= 3162 1
* 8960 5
* 8297 17
= 11298 1
+ 8624 148
+ 2830 146
= 11301 1
+ 5 148
+ 17 146
= 11304 25
refl 11303
law 11306
subst 11305 148 8791 9550 11307
+ 1 146
= 11301 11309
refl 11300
law 11311
subst 11310 8624 5 9610 11312
subst 11302 11303 11171 11308 11313
spec 9718 5 9719
subst 11299 11300 11171 11314 11315
= 3162 10119
refl 10839
law 11318
subst 11317 283 8960 9186 11319
subst 11296 11297 11171 11316 11320
refl 11293
law 11322
subst 11295 10839 11171 11321 11323
* 1 3162
= 10983 11325
refl 10977
law 11327
subst 11326 168 10711 11157 11328
subst 10985 11293 11172 11324 11329
subst 10985 11172 10996 11292 11330
subst 10985 10996 10987 11170 11331
subst 10985 10987 956 10993 11332
subst 10984 10977 956 11333 11328
* 1274 1
= 11335 10857
= 1 10980
= 10980 1
* 512 283
* 11339 956
* 519 561
* 11341 1274
* 1 1274
= 11342 11343
* 519 1
= 11345 10914
spec 66 512 1194
spec 11346 283 11347
refl 11340
law 11349
subst 11344 11339 956 11348 11350
= 1 11342
* 11341 1
* 519 571
= 11353 11354
* 690 5
* 11356 1
* 690 59
= 11357 11358
all 11359
spec 86 512 1194
spec 11360 283 11361
spec 11355 956 11362
subst 11352 11340 10978 11363 11350
subst 11338 11340 10800 11351 11364
refl 10978
law 11366
subst 11337 10978 10800 11365 11367
refl 10801
law 11369
subst 11336 10800 10978 11368 11370
subst 10982 956 10977 11334 11371
* 3162 1
* 758 11373
* 10983 11345
= 11374 11375
* 3984 59
* 690 1
* 568 11378
= 11377 11379
all 11380
* 6941 59
* 1725 70
= 11382 11383
all 11384
all 11385
spec 354 168 1194
spec 11386 512 11387
spec 11381 10839 11388
spec 11376 10840 11389
subst 10976 10979 10801 11372 11390
refl 10861
law 11392
subst 10975 10861 10801 11391 11393
refl 10855
law 11395
subst 10974 10801 10861 11394 11396
subst 10860 10863 10846 10972 11397
+ 10852 1
= 10853 11399
refl 10851
law 11401
subst 11400 10799 10802 1194 11402
subst 10854 10855 10846 11398 11403
+ 10832 1
* 1275 11405
+ 10852 10950
= 11406 11407
* 1490 8
+ 10822 10956
= 11409 11410
all 11411
spec 74 957 1194
spec 11412 10841 11413
spec 11408 1 11414
subst 10849 10851 10846 11404 11415
mp 10847 10848 11416
intro 11417
mp 10838 10843 11418
intro 11419
mp 10830 1194 11420
intro 11421
gen 11422
mp 10805 10821 11423
intro 11424
dne 11425
mp 10798 1194 11426
intro 11427
gen 11428
mp 10694 10789 11429
intro 11430
dne 11431
mp 10691 1194 11432
intro 11433
gen 11434
mp 378 1194 11435
intro 11436
dne 11437
intro 11438
intro 11439
intro 11440
intro 11441
gen 11442
gen 11443
gen 11444
gen 11445
mp 401 10681 11446
intro 11447
* 8786 69
= 11449 1
* 112 83
* 112 69
* 127 11452
= 11453 1
* 112 9121
* 146 148
= 1 11456
spec 11055 70 11056
refl 350
law 11459
subst 11457 350 11455 11458 11460
= 11453 8662
= 11452 1
* 17 148
= 1 11464
= 11464 1
= 11464 70
refl 9121
law 11468
subst 11467 70 10119 10243 11469
subst 11466 10624 10487 10645 11470
subst 11465 9121 10487 11471 11469
* 17 64
= 11025 1
* 1 69
= 11034 59
refl 11475
law 11477
subst 11476 69 8815 10392 11478
* 10119 5
spec 10235 5 10236
* 70 5
= 11046 10119
refl 11482
law 11484
subst 11483 70 10119 10243 11485
= 1 11046
spec 10218 5 10248
subst 11487 11482 11473 11488 11485
subst 11474 11482 11480 11486 11489
subst 11474 11480 11475 11481 11490
subst 11474 11475 10487 11479 11491
= 11452 238
refl 83
law 11494
subst 11493 59 64 10211 11495
subst 11463 11473 10487 11492 11496
subst 11463 10487 9121 11472 11497
refl 11451
law 11499
subst 11462 83 9121 11498 11500
subst 11454 11455 350 11461 11501
spec 9524 59 9527
subst 11450 11451 350 11502 11503
gen 11504
gen 11505
gen 11506
gen 11507
mp 355 11448 11508
intro 11509
spec 337 1 1194
mp 229 11511 1194
* 168 1
* 17 10116
s 11514
= 11513 11515
imp 11516 89
all 11517
imp 11518 89
s 59
* 6 11520
= 11521 341
spec 11517 11520 1194
s 64
* 193 11524
* 1 1
* 1 11526
s 11527
= 11525 11528
subst 839 5 193 1194 2734
s 6
* 6 5
s 11532
* 11531 11533
= 11534 1
+ 11526 11527
+ 11526 11536
+ 11526 11537
+ 1 11538
+ 1 11539
+ 1 11540
+ 51 11541
+ 51 11542
* 193 193
* 193 11544
s 11545
* 6 6
* 6 11547
s 11548
= 1 11549
= 11549 1
+ 11542 51
+ 339 340
+ 339 11553
+ 339 11554
+ 5 11555
+ 5 11556
+ 5 11557
+ 51 11558
+ 11559 51
= 11560 1
+ 11541 51
+ 51 11562
+ 11558 51
+ 51 11564
= 11565 216
= 11564 1
+ 51 11540
+ 1 11568
spec 9653 11540 9655
+ 11540 51
+ 1 11571
+ 11557 51
+ 5 11573
= 11574 8
= 11573 1
+ 51 11539
+ 1 11577
spec 9653 11539 9655
+ 11539 51
+ 1 11580
+ 11556 51
+ 5 11582
= 11583 8
= 11582 1
+ 51 11538
+ 1 11586
spec 9653 11538 9655
+ 11538 51
+ 1 11589
+ 11555 51
+ 5 11591
= 11592 8
= 11591 1
+ 51 11537
+ 11526 11595
+ 339 216
+ 339 1
+ 51 11598
= 11597 11599
+ 10116 8
+ 10116 1
+ 5 11602
= 11601 11603
all 11604
spec 34 11526 1194
spec 11605 51 11606
spec 11600 11537 11607
+ 11537 51
+ 11526 11609
+ 11554 51
+ 339 11611
= 11612 11598
= 11611 1
+ 51 11536
+ 11526 11615
spec 11600 11536 11607
+ 11536 51
+ 11526 11618
+ 11553 51
+ 339 11620
= 11621 11598
= 11620 1
+ 51 11527
+ 11526 11624
spec 11600 11527 11607
+ 11527 51
+ 11526 11627
+ 340 51
+ 339 11629
= 11630 11598
+ 340 1
+ 1 340
= 11632 11633
spec 15 11527 1194
spec 11634 51 11635
refl 11628
law 11637
subst 11631 11627 11624 11636 11638
+ 11553 1
+ 339 11632
= 11640 11641
+ 10116 5
+ 11643 1
= 11644 11601
all 11645
spec 23 11526 1194
spec 11646 11527 11647
spec 11642 51 11648
subst 11623 11628 11625 11639 11649
subst 11623 11625 11615 11626 11650
refl 11619
law 11652
subst 11622 11618 11615 11651 11653
+ 11554 1
+ 339 11640
= 11655 11656
spec 11646 11536 11647
spec 11657 51 11658
subst 11614 11619 11616 11654 11659
subst 11614 11616 11595 11617 11660
refl 11610
law 11662
subst 11613 11609 11595 11661 11663
+ 11555 1
+ 339 11655
= 11665 11666
spec 11646 11537 11647
spec 11667 51 11668
subst 11594 11610 11596 11664 11669
subst 11594 11596 11586 11608 11670
refl 11590
law 11672
subst 11593 11589 11586 11671 11673
+ 11556 1
+ 5 11665
= 11675 11676
spec 22 11538 8097
spec 11677 51 11678
subst 11585 11590 11587 11674 11679
subst 11585 11587 11577 11588 11680
refl 11581
law 11682
subst 11584 11580 11577 11681 11683
+ 11557 1
+ 5 11675
= 11685 11686
spec 22 11539 8097
spec 11687 51 11688
subst 11576 11581 11578 11684 11689
subst 11576 11578 11568 11579 11690
refl 11572
law 11692
subst 11575 11571 11568 11691 11693
+ 11558 1
+ 5 11685
= 11695 11696
spec 22 11540 8097
spec 11697 51 11698
subst 11567 11572 11569 11694 11699
subst 11567 11569 11542 11570 11700
refl 11563
law 11702
subst 11566 11562 11542 11701 11703
+ 11559 1
+ 51 11695
= 11705 11706
spec 10166 11541 10167
spec 11707 51 11708
subst 11561 11563 11543 11704 11709
s 11542
= 1 11560
+ 11542 0
s 11713
+ 11559 0
s 11715
= 11716 193
add0 11542
law 11718
refl 11714
law 11720
subst 11717 11713 11542 11719 11721
addS 11542 0
law 11723
subst 11561 11714 11711 11722 11724
refl 11552
law 11726
subst 11712 11552 11711 11725 11727
= 11549 193
= 11548 1
+ 1 11526
+ 1 11731
+ 51 11732
* 216 11733
+ 5 339
+ 5 11735
+ 51 11736
* 8316 11737
= 11738 1
+ 1 11537
+ 11733 11740
+ 5 11554
+ 11737 11742
= 11743 1
+ 11732 11740
+ 51 11745
+ 11736 11742
+ 51 11747
= 11748 216
= 11747 1
+ 11731 11740
+ 1 11751
+ 11735 11742
+ 5 11753
= 11754 8
= 11753 1
+ 11526 11740
+ 1 11757
+ 339 11742
+ 5 11759
= 11760 8
+ 339 8
+ 5 11598
= 11762 11763
spec 11605 1 11606
spec 11764 11537 11765
refl 11758
law 11767
subst 11761 11757 11539 11766 11768
+ 11735 1
= 11770 11763
spec 22 11526 8097
spec 11771 11740 11772
subst 11756 11758 11540 11769 11773
refl 11752
law 11775
subst 11755 11751 11540 11774 11776
+ 11736 1
+ 5 11770
= 11778 11779
spec 22 11731 8097
spec 11780 11740 11781
subst 11750 11752 11541 11777 11782
refl 11746
law 11784
subst 11749 11745 11541 11783 11785
+ 11737 1
+ 51 11778
= 11787 11788
spec 10166 11732 10167
spec 11789 11740 11790
subst 11744 11746 11542 11786 11791
* 51 11733
* 1 11733
+ 11793 11794
* 51 11737
* 5 11737
+ 11796 11797
= 11798 1
+ 11733 11794
+ 11737 11797
= 11801 11787
= 11797 1
* 1 11732
+ 52 11804
* 5 11736
+ 8148 11806
= 11807 1
+ 1 11804
+ 5 11806
= 11810 8
= 11806 1
* 1 11731
+ 11526 11813
* 5 11735
+ 339 11815
= 11816 11598
* 5 8
+ 339 59
= 11818 11819
spec 73 1 8202
spec 11820 11526 11821
refl 11814
law 11823
subst 11817 11813 11536 11822 11824
spec 11820 11731 11821
subst 11812 11814 11537 11825 11826
refl 11809
law 11828
subst 11811 11804 11537 11827 11829
+ 1 11806
= 11807 11831
refl 11805
law 11833
subst 11832 52 1 8210 11834
subst 11808 11809 11740 11830 11835
spec 8217 11732 8218
subst 11803 11805 11740 11836 11837
refl 11800
law 11839
subst 11802 11794 11740 11838 11840
+ 1 11797
= 11798 11842
= 11796 1
* 51 11732
+ 10291 11845
* 51 11736
+ 10291 11847
= 11848 1
+ 51 11845
+ 51 11847
= 11851 216
= 11847 1
* 51 11731
+ 55 11854
* 51 11735
+ 8624 11856
= 11857 1
+ 1 11854
+ 5 11856
= 11860 8
= 11856 1
* 51 11526
+ 55 11863
* 51 339
+ 8624 11865
= 11866 1
+ 1 11863
+ 5 11865
= 11869 8
spec 56 11526 1194
refl 11868
law 11872
subst 11870 11863 11526 11871 11873
+ 1 11865
= 11866 11875
refl 11864
law 11877
subst 11876 55 1 8721 11878
subst 11867 11868 11731 11874 11879
spec 9621 1 9622
spec 9620 11526 11881
subst 11862 11864 11731 11880 11882
refl 11859
law 11884
subst 11861 11854 11731 11883 11885
+ 1 11856
= 11857 11887
refl 11855
law 11889
subst 11888 55 1 8721 11890
subst 11858 11859 11732 11886 11891
spec 9620 11731 11881
subst 11853 11855 11732 11892 11893
refl 11850
law 11895
subst 11852 11845 11732 11894 11896
+ 1 11847
= 11848 11898
refl 11846
law 11900
subst 11899 10291 51 10306 11901
subst 11849 11850 11733 11897 11902
spec 10313 11732 10314
subst 11844 11846 11733 11903 11904
refl 11795
law 11906
subst 11843 11793 11733 11905 11907
subst 11799 11800 11741 11841 11908
spec 8320 1 8321
spec 8319 11733 11910
subst 11739 11795 11741 11909 11911
subst 11739 11741 11542 11792 11912
* 216 11544
* 8316 11547
= 11915 8317
= 11547 1
* 216 216
* 8316 8316
= 11919 1
+ 216 11731
spec 10165 11731 10755
* 1 216
+ 10311 11923
* 51 8316
* 5 8316
+ 11925 11926
= 11927 1
+ 216 11923
+ 8316 11926
= 11930 10164
= 11926 1
+ 52 11526
+ 8148 339
+ 1 339
= 11934 11935
refl 11933
law 11937
subst 11936 52 1 8210 11938
spec 8217 1 8218
subst 11932 11933 11731 11939 11940
refl 11929
law 11942
subst 11931 11923 11731 11941 11943
+ 1 11926
= 11927 11945
= 11925 1
+ 10291 8624
= 11948 1
+ 51 55
+ 51 8624
= 11951 216
refl 11950
law 11953
subst 11952 55 1 8721 11954
+ 1 8624
= 11948 11956
refl 10312
law 11958
subst 11957 10291 51 10306 11959
subst 11949 11950 216 11955 11960
spec 10313 1 10314
subst 11947 10312 216 11961 11962
refl 11924
law 11964
subst 11946 10311 216 11963 11965
subst 11928 11929 11921 11944 11966
spec 8319 216 11910
subst 11920 11924 11921 11967 11968
subst 11920 11921 11733 11922 11969
* 216 193
* 8316 6
= 11972 8317
refl 11971
law 11974
subst 11973 193 216 10778 11975
* 1 6
= 11547 11977
refl 11544
law 11979
subst 11978 193 216 10778 11980
subst 11917 11971 11918 11976 11981
subst 11917 11918 11733 11970 11982
refl 11914
law 11984
subst 11916 11544 11733 11983 11985
* 1 11547
= 11548 11987
refl 11545
law 11989
subst 11988 193 216 10778 11990
subst 11730 11914 11734 11986 11991
subst 11730 11734 11542 11913 11992
refl 11546
law 11994
subst 11729 11545 11542 11993 11995
subst 11551 11711 11552 11728 11996
subst 11551 11552 11543 11710 11997
subst 11550 11546 11543 11998 11995
+ 51 216
+ 51 11731
* 12000 12001
+ 51 8316
+ 51 11735
* 12003 12004
= 12005 1
+ 1 11740
+ 51 12007
+ 12001 12008
+ 5 11742
+ 51 12010
+ 12004 12011
= 12012 1
+ 11731 12008
+ 51 12014
+ 11735 12011
+ 51 12016
= 12017 216
= 12016 1
+ 11526 12008
+ 1 12020
+ 339 12011
+ 5 12022
= 12023 8
= 12022 1
+ 11526 12007
+ 51 12026
+ 339 12010
+ 51 12028
= 12029 216
= 12028 1
spec 11764 11740 11765
subst 12031 11758 11540 11769 12032
refl 12027
law 12034
subst 12030 12026 11540 12033 12035
spec 11600 12007 11607
subst 12025 12027 11568 12036 12037
refl 12021
law 12039
subst 12024 12020 11568 12038 12040
spec 11771 12008 11772
subst 12019 12021 11569 12041 12042
subst 12019 11569 11542 11570 12043
refl 12015
law 12045
subst 12018 12014 11542 12044 12046
+ 12004 1
+ 51 11770
= 12048 12049
spec 10166 11731 10167
spec 12050 12008 12051
subst 12013 12015 11543 12047 12052
* 51 12001
* 216 12001
+ 12054 12055
* 51 12004
* 8316 12004
+ 12057 12058
= 12059 1
+ 12001 12055
+ 12004 12058
= 12062 12048
= 12058 1
+ 1 11536
+ 12001 12065
+ 5 11553
+ 12004 12067
= 12068 1
+ 11731 12065
+ 51 12070
+ 11735 12067
+ 51 12072
= 12073 216
= 12072 1
+ 11526 12065
+ 1 12076
+ 339 12067
+ 5 12078
= 12079 8
spec 11764 11536 11765
refl 12077
law 12082
subst 12080 12076 11740 12081 12083
spec 11771 12065 11772
subst 12075 12077 12007 12084 12085
refl 12071
law 12087
subst 12074 12070 12007 12086 12088
spec 12050 12065 12051
subst 12069 12071 12008 12089 12090
* 1 12001
+ 12054 12092
* 5 12004
+ 12057 12094
= 12095 1
+ 12001 12092
+ 12004 12094
= 12098 12048
= 12094 1
+ 52 11813
+ 8148 11815
= 12102 1
+ 1 11813
+ 5 11815
= 12105 8
refl 12104
law 12107
subst 12106 11813 11536 11822 12108
+ 1 11815
= 12102 12110
refl 12101
law 12112
subst 12111 52 1 8210 12113
subst 12103 12104 12065 12109 12114
spec 8217 11731 8218
subst 12100 12101 12065 12115 12116
refl 12097
law 12118
subst 12099 12092 12065 12117 12119
+ 1 12094
= 12095 12121
= 12057 1
+ 10291 11854
+ 10291 11856
= 12125 1
+ 51 11854
+ 51 11856
= 12128 216
refl 12127
law 12130
subst 12129 11854 11731 11883 12131
= 12125 11887
refl 12124
law 12134
subst 12133 10291 51 10306 12135
subst 12126 12127 12001 12132 12136
spec 10313 11731 10314
subst 12123 12124 12001 12137 12138
refl 12093
law 12140
subst 12122 12054 12001 12139 12141
subst 12096 12097 12066 12120 12142
spec 8319 12001 11910
subst 12064 12093 12066 12143 12144
subst 12064 12066 12008 12091 12145
refl 12061
law 12147
subst 12063 12055 12008 12146 12148
+ 1 12058
= 12059 12150
refl 12056
law 12152
subst 12151 12054 12001 12139 12153
subst 12060 12061 12009 12149 12154
* 12003 1
+ 55 8317
= 12156 12157
spec 8320 216 8321
spec 12158 12001 12159
subst 12006 12056 12009 12155 12160
subst 12006 12009 11543 12053 12161
* 193 1
s 12163
* 12000 12164
* 12003 11533
= 12166 12156
= 11533 1
+ 11731 51
+ 11735 51
= 12170 1
+ 51 11526
+ 1 12172
spec 9653 11526 9655
+ 11526 51
+ 1 12175
+ 339 51
+ 5 12177
= 12178 8
= 11598 11935
spec 15 11526 1194
spec 12180 51 12181
refl 12176
law 12183
subst 12179 12175 12172 12182 12184
spec 11771 51 11772
subst 12171 12176 12173 12185 12186
subst 12171 12173 12001 12174 12187
s 11731
= 1 12170
+ 11731 0
s 12191
+ 11735 0
s 12193
= 12194 193
add0 11731
law 12196
refl 12192
law 12198
subst 12195 12191 11731 12197 12199
addS 11731 0
law 12201
subst 12171 12192 12189 12200 12202
refl 12169
law 12204
subst 12190 12169 12189 12203 12205
= 11533 193
= 11532 1
* 216 1
* 8316 5
= 12210 1
+ 55 11526
+ 8624 339
= 12213 11935
refl 12212
law 12215
subst 12214 55 1 8721 12216
spec 8319 1 11910
subst 12211 12212 11731 12217 12218
= 11532 64
refl 12163
law 12221
subst 12220 193 216 10778 12222
subst 12208 12209 11731 12219 12223
refl 12164
law 12225
subst 12207 12163 11731 12224 12226
subst 12168 12189 12169 12206 12227
subst 12168 12169 12001 12188 12228
refl 12165
law 12230
subst 12167 12164 12001 12229 12231
* 1 11533
= 11534 12233
s 193
= 11531 1
+ 216 51
+ 8316 51
= 12238 1
+ 51 10759
+ 51 10727
= 12241 216
refl 12240
law 12243
subst 12242 10759 216 10761 12244
spec 10165 51 10755
subst 12239 12240 12000 12245 12246
s 216
= 1 12238
+ 216 0
s 12250
+ 8316 0
s 12252
= 12253 193
add0 216
law 12255
refl 12251
law 12257
subst 12254 12250 216 12256 12258
addS 216 0
law 12260
subst 12239 12251 12248 12259 12261
refl 12237
law 12263
subst 12249 12237 12248 12262 12264
= 11531 193
refl 12235
law 12267
subst 12266 193 216 10778 12268
subst 12236 12248 12237 12265 12269
subst 12236 12237 12000 12247 12270
* 12235 12164
refl 12272
law 12273
subst 12234 12235 12000 12271 12274
subst 11535 12165 12002 12232 12275
subst 11535 12002 11543 12162 12276
subst 11535 11543 11546 11999 12277
subst 11529 193 5 11530 12278
mp 11522 11523 12279
intro 12280
mp 11519 1194 12281
intro 12282
gen 12283
mp 196 11512 12284
intro 12285
dne 12286
intro 12287
gen 12288
mp 347 11510 12289
intro 12290
spec 198 1 1194
imp 229 2900
spec 189 0 1194
spec 12293 1 12294
mp 229 12295 1194
subst 842 1 0 1194 2281
mp 2899 12296 12297
intro 12298
mp 192 12292 12299
intro 12300
gen 12301
mp 338 12291 12302
intro 12303
imp 316 89
all 12305
= 6750 17
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 616 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
* 193 5
spec 300 12317 1194
spec 12316 17 12318
imp 624 89
all 12320
imp 12321 89
spec 12320 1 1194
imp 6757 624
* 381 1
+ 12325 5
= 12326 512
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 1142 12331
imp 12332 89
imp 12333 1151
all 12334
= 309 519
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 307 12340
imp 12341 89
= 519 318
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 307 12347
imp 12348 89
imp 12342 12349
all 12350
all 12351
spec 329 112 1194
spec 12352 17 12353
spec 12335 5 12354
spec 12324 1 12355
mp 316 12356 1194
mp 325 12323 12357
intro 12358
mp 12322 1194 12359
intro 12360
gen 12361
mp 12306 12319 12362
intro 12363
dne 12364
gen 12365
gen 12366
gen 12367
mp 336 12304 12368
intro 12369
mp 315 1194 6884
intro 12371
dne 12372
mp 307 1194 12373
mp 313 1194 1194
intro 12375
intro 12376
mp 315 1194 12377
intro 12378
dne 12379
spec 464 1 1194
= 1 6897
subst 12382 309 127 1194 6907
subst 4362 309 318 6908 12383
mp 319 12381 12384
intro 12385
mp 466 1194 12386
intro 12387
gen 12388
mp 312 12380 12389
intro 12390
dne 12391
mp 322 12374 12392
intro 12393
intro 12394
gen 12395
gen 12396
gen 12397
gen 12398
mp 330 12370 12399
intro 12400
= 289 168
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 287 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 299 12411
all 12412
+ 11513 5
= 12414 0
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 4966 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
ind 299
+ 58 0
= 12426 0
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 220 12431
imp 12432 89
spec 12422 0 1194
mp 220 1194 10696
* 193 0
+ 12436 0
= 12437 0
spec 12428 0 1194
* 6 0
+ 12440 0
= 12441 1
mul0 193
law 12443
add0 12436
law 12445
subst 12442 12436 0 12444 12446
mp 12438 12439 12447
intro 12448
mp 12430 12435 12449
intro 12450
mp 12433 12434 12451
intro 12452
mp 12424 12425 12453
+ 571 5
= 12455 283
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 920 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
mp 293 1194 1194
intro 12466
intro 12467
mp 295 1194 12468
intro 12469
dne 12470
+ 6945 5
= 12472 561
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 3880 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
= 6 283
imp 12483 89
s 168
+ 12485 1
= 12486 561
imp 12487 89
all 12488
imp 12489 89
+ 571 168
= 12491 283
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
spec 12480 6 1194
imp 10726 89
s 283
+ 12501 1
= 12502 5
imp 12503 89
all 12504
imp 12505 89
imp 12500 12506
imp 1350 12507
spec 210 6 1194
spec 12508 283 12509
mp 2969 12510 1194
mp 12484 12511 1194
mp 12490 1194 12512
+ 288 6
= 12514 168
spec 12493 1 1194
+ 568 168
= 12517 1
s 289
s 6929
= 12520 193
refl 12519
law 12522
subst 12521 289 17 1194 12523
addS 288 5
law 12525
subst 12518 12519 168 12524 12526
mp 12515 12516 12527
intro 12528
mp 12495 12513 12529
intro 12530
mp 12498 12499 12531
intro 12532
mp 12482 1194 12533
intro 12534
+ 571 0
= 12536 283
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 7672 12541
imp 12542 89
spec 12480 0 1194
spec 220 112 1194
mp 7672 1194 12545
* 283 193
+ 12547 0
= 12548 168
spec 12538 193 1194
+ 7359 0
= 12551 1
+ 288 283
= 7203 1
+ 64 1
+ 64 168
= 12555 12556
= 1 561
= 1 168
refl 6
law 12560
subst 12559 6 283 1194 12561
refl 283
law 12563
subst 12558 283 6 12562 12564
+ 58 6
refl 12566
law 12567
subst 12557 6 283 12565 12568
subst 12554 12514 168 12527 12569
mulS 283 1
law 12571
add0 12547
law 12573
subst 12552 12547 12553 12572 12574
subst 12552 12553 168 12570 12575
mp 12549 12550 12576
intro 12577
mp 12540 12546 12578
intro 12579
mp 12543 12544 12580
intro 12581
mp 12482 1194 12582
intro 12583
mp 12484 12535 12584
intro 12585
dne 12586
mp 12482 1194 12587
intro 12588
gen 12589
mp 292 12471 12590
intro 12591
dne 12592
intro 12593
mp 295 1194 7092
intro 12595
dne 12596
mp 287 12594 12597
mp 12465 1194 12598
intro 12599
gen 12600
mp 298 1194 12601
intro 12602
dne 12603
intro 12604
gen 12605
mp 12413 12454 12606
gen 12607
mp 301 12401 12608
intro 12609
= 8 283
imp 12611 89
all 12612
imp 12613 89
imp 12614 268
imp 229 12615
all 12616
imp 12617 272
imp 12618 89
imp 12619 89
imp 229 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 280 12625
all 12626
imp 2933 268
imp 229 12628
all 12629
imp 12630 200
imp 12631 89
imp 12632 89
imp 229 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
ind 280
= 59 168
imp 12640 89
all 12641
imp 12642 89
imp 2933 12643
imp 229 12644
all 12645
imp 102 89
imp 12646 12647
imp 12648 89
imp 12649 89
imp 220 12650
imp 12651 89
spec 12636 193 1194
= 216 0
imp 12654 89
all 12655
imp 12656 89
spec 181 0 1194
imp 108 229
imp 225 12659
all 12660
spec 125 51 1194
spec 12661 1 12662
spec 12660 0 12663
mp 229 12664 1194
mp 2933 12665 1194
mp 12657 12658 12666
intro 12667
dne 12668
intro 12669
intro 12670
gen 12671
mp 12646 1194 12672
mp 102 12673 6732
intro 12674
mp 12649 12435 12675
intro 12676
mp 12652 12653 12677
intro 12678
mp 12638 12639 12679
= 8 561
imp 12681 89
all 12682
imp 12683 89
imp 12684 268
imp 229 12685
all 12686
imp 635 89
imp 12687 12688
imp 12689 89
imp 12690 89
imp 229 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
* 5 168
= 216 12697
imp 12698 89
all 12699
imp 12700 89
* 17 283
= 59 12702
imp 12703 89
all 12704
imp 12705 89
imp 12614 12706
imp 229 12707
all 12708
= 113 12697
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12709 12714
imp 12715 89
imp 12716 89
imp 12701 12717
imp 12718 89
spec 12694 11977 1194
= 216 168
imp 12721 89
all 12722
imp 12723 89
spec 236 1 1194
spec 235 6 12725
mp 229 12726 1194
spec 220 5 1194
mp 12724 12727 12728
mp 12701 1194 12729
imp 12559 89
= 70 112
imp 12732 89
all 12733
imp 12734 89
= 70 148
imp 12736 89
all 12737
imp 12738 89
imp 12735 12739
spec 249 1 1194
spec 248 5 12741
spec 12740 168 12742
imp 363 416
imp 229 12744
spec 12745 1 1194
mp 229 12746 1194
spec 251 17 3881
spec 209 168 7457
mp 12614 12749 1194
mp 12731 12750 1194
mp 287 12748 12751
mp 264 12747 12752
mp 268 12743 12753
mp 12706 1194 12754
intro 12755
= 64 12697
spec 12704 5 1194
= 10119 12702
subst 842 1 168 1194 2281
* 1 283
= 288 12761
spec 66 168 1194
spec 12762 5 12763
subst 12759 168 1 12760 12764
mp 12757 12758 12765
intro 12766
mp 12706 1194 12767
intro 12768
mp 12731 12756 12769
intro 12770
dne 12771
intro 12772
intro 12773
gen 12774
mp 12709 1194 12775
= 8 12697
imp 12777 89
all 12778
imp 12779 89
spec 6050 1 6051
spec 7612 11977 12781
mp 121 12782 1194
spec 259 1 1194
spec 258 6 12784
mp 12724 12785 12728
mp 12780 12783 12786
mp 12713 12776 12787
intro 12788
mp 12716 12730 12789
intro 12790
mp 12719 12720 12791
intro 12792
intro 12793
mp 121 1194 1194
intro 12795
intro 12796
mp 273 1194 12797
intro 12798
dne 12799
mp 121 12794 12800
intro 12801
mp 271 1194 1194
intro 12803
intro 12804
mp 273 1194 12805
intro 12806
dne 12807
mp 271 12802 12808
intro 12809
mp 274 1194 1194
intro 12811
intro 12812
mp 276 1194 12813
intro 12814
dne 12815
mp 274 12810 12816
intro 12817
mp 276 1194 6205
intro 12819
dne 12820
mp 229 12818 12821
intro 12822
mp 277 12823 1194
mp 12696 1194 12824
intro 12825
gen 12826
mp 279 1194 12827
intro 12828
dne 12829
intro 12830
gen 12831
mp 12627 12680 12832
gen 12833
mp 282 12610 12834
intro 12835
+ 8151 1
= 12837 69
imp 12838 89
all 12839
imp 12840 89
= 25 8151
imp 12842 89
all 12843
imp 12844 89
= 113 9005
imp 12846 89
all 12847
imp 12848 89
+ 9005 1
= 12850 5
imp 12851 89
all 12852
imp 12853 89
imp 12854 121
imp 12849 12855
spec 7613 8148 7614
spec 12856 59 12857
= 5 8148
spec 7464 8148 7465
= 1 8151
refl 8148
law 12862
subst 12861 8148 5 8174 12863
mp 12859 12860 12864
mp 12845 12858 12865
= 12850 148
imp 12867 89
all 12868
imp 12869 89
imp 229 12870
imp 9822 12871
= 147 9016
imp 12873 89
all 12874
imp 12875 89
imp 108 12876
imp 7664 12877
all 12878
= 1340 112
imp 12880 89
all 12881
imp 12882 89
* 364 17
+ 12884 1
= 12885 148
imp 12886 89
all 12887
imp 12888 89
imp 108 12889
imp 12883 12890
all 12891
all 12892
spec 157 5 1194
spec 12893 5 12894
spec 12879 51 12895
spec 12872 1 12896
mp 1582 12897 1711
mp 229 12898 1194
mp 12841 12866 12899
intro 12900
gen 12901
gen 12902
mp 260 12836 12903
intro 12904
+ 10729 1
= 12906 10727
imp 12907 89
all 12908
imp 12909 89
= 8883 18
imp 12911 89
all 12912
imp 12913 89
imp 12914 7610
all 12915
spec 166 5 1194
spec 12916 1 12917
spec 164 51 12918
= 169 10727
imp 12920 89
all 12921
imp 12922 89
= 12906 168
imp 12924 89
all 12925
imp 12926 89
+ 9168 1
= 12928 283
imp 12929 89
all 12930
imp 12931 89
= 12928 5
imp 12933 89
all 12934
imp 12935 89
imp 1350 12936
imp 12932 12937
+ 8329 1
= 12939 17
imp 12940 89
all 12941
imp 12942 89
= 12939 5
imp 12944 89
all 12945
imp 12946 89
imp 108 12947
imp 12943 12948
all 12949
spec 125 10727 1194
spec 12950 6 12951
spec 12938 10759 12952
= 10727 6
imp 10731 12936
spec 110 10727 1194
spec 12955 6 12956
subst 12559 6 8316 10748 12561
subst 10731 8316 6 12958 10728
mp 12954 12957 12959
mp 12927 12953 12960
= 7 10727
imp 12962 89
all 12963
imp 12964 89
= 665 168
imp 12966 89
all 12967
imp 12968 89
imp 186 1350
imp 12969 12970
spec 1548 193 1549
spec 12971 10759 12972
mp 173 12973 1194
= 193 10759
imp 10758 186
spec 110 193 1194
spec 12976 10759 12977
subst 10762 10759 216 10761 10776
subst 10758 216 10759 12979 10778
mp 12975 12978 12980
mp 12965 12974 12981
mp 12923 12961 12982
mp 12910 12919 12983
intro 12984
gen 12985
gen 12986
mp 253 12905 12987
intro 12988
= 8662 348
imp 12990 89
all 12991
imp 12992 89
* 112 64
= 12994 69
spec 12991 64 1194
* 127 8815
= 12997 1
* 238 5
* 9016 17
= 13000 10119
refl 12999
law 13002
subst 13001 238 17 1194 13003
= 1 13000
spec 9525 1 9526
spec 9051 5 13006
subst 13005 12999 12994 13007 13003
subst 12998 12999 69 13004 13008
mp 12995 12996 13009
intro 13010
mp 12993 1194 13011
intro 13012
gen 13013
mp 241 1194 13014
intro 13015
dne 13016
intro 13017
gen 13018
gen 13019
gen 13020
mp 250 12989 13021
intro 13022
+ 10291 1
= 13024 69
imp 13025 89
all 13026
imp 13027 89
= 216 10291
imp 13029 89
all 13030
imp 13031 89
= 13024 5
imp 13033 89
all 13034
imp 13035 89
imp 13036 229
imp 13032 13037
spec 12661 10291 12662
spec 13038 59 13039
= 51 10291
= 51 1
imp 13042 229
spec 110 51 1194
spec 13043 10291 13044
= 1 10291
refl 10291
law 13047
subst 13046 10291 51 10306 13048
mp 13041 13045 13049
mp 13032 13040 13050
= 13024 148
imp 13052 89
all 13053
imp 13054 89
imp 229 13055
imp 493 13056
= 7683 9016
imp 13058 89
all 13059
imp 13060 89
imp 108 13061
imp 359 13062
all 13063
spec 7698 5 7699
spec 13064 51 13065
spec 13057 1 13066
mp 225 13067 1194
mp 229 13068 1194
mp 13028 13051 13069
intro 13070
intro 13071
gen 13072
gen 13073
mp 237 13023 13074
intro 13075
imp 97 220
spec 175 0 1194
spec 13077 1 13078
mp 97 13079 2917
gen 13080
mp 221 13076 13081
intro 13082
spec 1548 1 1549
spec 1352 5 13084
spec 2147 1 2148
mp 108 13086 1194
mp 187 13087 1194
mp 186 13085 13088
mp 204 13089 1194
mp 1577 1578 13090
intro 13091
dne 13092
intro 13093
intro 13094
gen 13095
gen 13096
mp 215 13083 13097
intro 13098
mp 192 12292 1194
spec 1837 1 1194
+ 561 5
= 13102 1
= 1 133
refl 135
law 13105
subst 13104 135 17 1194 13106
subst 891 17 135 13107 2935
= 13102 128
+ 51 6057
+ 112 193
+ 127 6
= 1 13112
= 13112 1
+ 112 216
+ 127 8316
= 13116 1
+ 51 113
+ 51 5867
= 13119 216
spec 8554 1 8555
refl 13118
law 13122
subst 13120 113 6057 13121 13123
+ 127 216
+ 51 128
= 13125 13126
spec 8566 51 8567
spec 13127 1 13128
subst 13117 13118 13110 13124 13129
= 13112 128
refl 13111
law 13132
subst 13131 193 216 10778 13133
subst 13114 13115 13110 13130 13134
subst 13113 13111 13110 13135 13133
+ 8960 1
+ 8297 5
= 13138 1
+ 8297 1
= 13140 13126
spec 10166 112 10167
spec 13141 1 13142
subst 13139 13118 13110 13124 13143
= 13102 13
refl 665
law 13146
subst 13145 283 8960 9186 13147
subst 13103 13137 13110 13144 13148
subst 13103 13110 13111 13136 13149
subst 13109 193 5 11530 13150
subst 13103 135 17 13108 13151
mp 1101 13101 13152
intro 13153
mp 1839 1194 13154
intro 13155
gen 13156
mp 196 13100 13157
intro 13158
dne 13159
mp 1104 1194 13160
intro 13161
= 112 113
= 1 9172
refl 10734
law 13165
subst 13164 10734 17 11147 13166
subst 13163 0 1 12297 13167
subst 2682 25 5 1194 13168
mp 37 1194 13169
intro 13170
dne 13171
mp 1104 1194 13172
intro 13173
mp 192 13162 13174
intro 13175
dne 13176
mp 1104 1194 13177
intro 13178
gen 13179
mp 107 1194 13180
intro 13181
dne 13182
intro 13183
intro 13184
gen 13185
gen 13186
mp 211 13099 13187
intro 13188
imp 186 89
= 8 168
imp 13191 89
all 13192
imp 13193 89
imp 13190 13194
all 13195
imp 206 13196
all 13197
imp 97 89
imp 13199 2933
all 13200
ind 206
mp 97 1194 2917
intro 13203
dne 13204
intro 13205
gen 13206
mp 13201 13202 13207
= 25 283
imp 13209 89
all 13210
imp 13211 89
spec 175 1 1194
spec 174 17 13213
imp 12688 363
spec 13215 1 1194
imp 635 2691
spec 175 17 1194
spec 13217 1 13218
mp 121 13219 1194
subst 1520 193 5 11530 13220
mp 1104 1194 13221
intro 13222
mp 272 13216 13223
mp 264 13214 13224
subst 12684 193 5 11530 13225
mp 13212 1194 13226
intro 13227
gen 13228
mp 196 13100 13229
intro 13230
dne 13231
mp 13194 1194 13232
intro 13233
spec 97 6 1194
subst 12614 0 1 12297 13235
mp 13194 1194 13236
intro 13237
mp 192 13234 13238
intro 13239
dne 13240
intro 13241
gen 13242
intro 13243
gen 13244
mp 13198 13208 13245
mp 207 13189 13246
intro 13247
= 193 0
imp 13249 89
= 6 193
imp 13251 89
all 13252
imp 13253 89
imp 13250 13254
imp 198 13255
all 13256
= 0 0
imp 13258 89
= 0 193
imp 13260 89
all 13261
imp 13262 89
imp 13259 13263
ind 198
mp 13258 1194 2909
intro 13266
dne 13267
intro 13268
mp 13264 13265 13269
= 193 193
spec 13252 1 1194
refl 193
law 13273
mp 13271 13272 13274
intro 13275
intro 13276
intro 13277
gen 13278
mp 13257 13270 13279
mp 199 13248 13280
intro 13281
mp 186 13085 1194
spec 110 1 1194
spec 109 5 13284
subst 839 5 1 1194 2734
mp 842 13285 13286
mp 204 13283 13287
mp 1577 1578 13288
intro 13289
intro 13290
gen 13291
gen 13292
mp 190 13282 13293
intro 13294
nz 1
law 13296
+ 5 193
= 13298 10732
+ 1 6
= 13300 10764
= 6 0
imp 13301 13302
+ 1 168
= 13304 13
= 168 5
imp 13305 13306
all 13307
spec 46 193 1194
spec 13308 0 13309
spec 13303 5 13310
+ 17 6
= 13312 1
= 1 10734
refl 10732
law 13315
subst 13314 10732 5 10738 13316
subst 10710 5 10732 13317 1194
+ 17 8316
= 13319 1
+ 17 216
= 13321 10720
spec 8407 51 8408
spec 13322 1 13323
subst 13320 9652 10707 10718 13324
= 13312 25
refl 13298
law 13327
subst 13326 193 216 10778 13328
subst 13313 9651 10707 13325 13329
subst 13313 10707 7 10753 13330
subst 13313 7 10732 13318 13331
mp 13299 13311 13332
mp 13249 13297 13333
mp 89 1194 13334
intro 13335
gen 13336
mp 179 1194 13337
intro 13338
dne 13339
intro 13340
gen 13341
mp 182 13295 13342
intro 13343
spec 12967 1 1194
+ 283 5
= 13346 193
= 1 135
refl 25
law 13349
subst 13348 25 5 1194 13350
subst 839 5 25 13351 2734
= 13346 1
+ 51 42
s 25
s 135
= 1 13356
= 13356 1
+ 42 51
+ 5 112
+ 13360 51
= 13361 1
+ 1 10711
spec 9653 17 9655
+ 1 10729
+ 5 9168
= 13366 8
refl 13365
law 13368
subst 13367 10729 10711 11142 13369
+ 13360 1
= 13371 8405
spec 22 17 8097
spec 13372 51 13373
subst 13362 13365 13363 13370 13374
subst 13362 13363 13354 13364 13375
s 42
= 1 13361
+ 42 0
s 13379
+ 13360 0
s 13381
= 13382 193
add0 42
law 13384
refl 13380
law 13386
subst 13383 13379 42 13385 13387
addS 42 0
law 13389
subst 13362 13380 13377 13388 13390
refl 13359
law 13392
subst 13378 13359 13377 13391 13393
= 13356 193
spec 6058 1 6059
refl 13355
law 13397
subst 13395 25 42 13396 13398
subst 13358 13377 13359 13394 13399
subst 13358 13359 13354 13376 13400
subst 13357 13355 13354 13401 13398
+ 8960 5
= 13403 1
+ 51 135
= 13405 216
refl 10720
law 13407
subst 13406 25 42 13396 13408
= 13137 13118
spec 10166 17 10167
spec 13410 1 13411
subst 13404 10720 13354 13409 13412
= 13346 13
refl 169
law 13415
subst 13414 168 10711 11157 13416
subst 13353 10719 13354 13413 13417
subst 13353 13354 13355 13402 13418
subst 13347 25 5 13352 13419
mp 170 13345 13420
intro 13421
mp 12969 1194 13422
intro 13423
gen 13424
mp 107 1194 13425
intro 13426
dne 13427
intro 13428
gen 13429
gen 13430
mp 176 13344 13431
intro 13432
spec 130 1 1194
+ 113 5
= 13435 18
= 8883 113
= 5867 112
imp 13437 13438
= 5744 8
= 5743 5
imp 13440 13441
all 13442
spec 40 113 1194
spec 13443 17 13444
spec 13439 5 13445
+ 5867 17
= 13447 1
+ 1 13360
+ 133 5
= 1 13450
= 13450 1
+ 17 127
+ 13453 5
= 13454 1
+ 5 6057
spec 32 112 8423
+ 17 5867
= 13458 25
refl 8405
law 13460
subst 13459 113 6057 13121 13461
+ 13453 1
+ 17 128
= 13463 13464
spec 8054 112 8055
spec 13465 1 13466
subst 13455 8405 13456 13462 13467
subst 13455 13456 13449 13457 13468
= 13450 13
spec 8554 5 8555
refl 159
law 13472
subst 13470 135 13360 13471 13473
subst 13452 13371 13449 13469 13474
subst 13451 159 13449 13475 13473
+ 6057 5
+ 5 127
+ 13478 17
= 13479 1
+ 1 135
+ 5 133
= 13482 8
refl 13481
law 13484
subst 13483 135 13360 13471 13485
+ 13478 1
= 13487 8575
spec 22 112 8097
spec 13488 5 13489
subst 13480 13481 13449 13486 13490
= 13447 42
refl 13435
law 13493
subst 13492 113 6057 13121 13494
subst 13448 13477 13449 13491 13495
subst 13448 13449 159 13476 13496
subst 13448 159 18 1194 13497
mp 13436 13446 13498
mp 114 13434 13499
intro 13500
mp 132 1194 13501
intro 13502
gen 13503
mp 162 1194 13504
intro 13505
dne 13506
intro 13507
gen 13508
gen 13509
gen 13510
mp 167 13433 13511
intro 13512
* 364 112
+ 13514 1
= 13515 146
imp 13516 89
all 13517
imp 13518 89
* 512 127
+ 13520 1
= 13521 13514
imp 13522 89
all 13523
imp 13524 89
+ 8791 8662
+ 13514 13526
= 13527 146
spec 13523 13526 1194
+ 8816 64
+ 13520 13530
= 13531 9309
= 1 7938
refl 475
law 13534
subst 13533 475 127 1194 13535
subst 773 127 475 13536 6900
* 7938 5
+ 8816 13538
+ 13520 13539
* 7938 1
= 13540 13541
= 1 5867
refl 113
law 13544
subst 13543 113 17 1194 13545
subst 891 17 113 13546 2935
= 13540 1
+ 8791 8931
+ 7978 13549
+ 64 13550
* 475 113
* 7938 5867
= 1 13553
= 13553 1
+ 5 364
* 13556 6057
+ 17 512
* 13558 13478
= 13559 1
+ 64 8791
+ 7978 8931
+ 13561 13562
+ 8815 8816
* 127 512
+ 7997 13565
+ 13564 13566
= 13567 1
+ 8791 13562
+ 64 13569
+ 8816 13566
+ 8815 13571
= 13572 8834
+ 8816 8024
+ 7997 10151
= 13574 13575
spec 11201 7978 11202
spec 13576 8931 13577
refl 13570
law 13579
subst 13573 13569 13550 13578 13580
+ 13564 1
+ 8815 10151
= 13582 13583
spec 8951 8791 8952
spec 13584 13562 13585
subst 13568 13570 13551 13581 13586
* 5 6057
* 364 6057
+ 13588 13589
* 17 13478
* 512 13478
+ 13591 13592
= 13593 1
+ 13561 13589
+ 13564 13592
= 13596 13582
= 13592 1
+ 8313 13514
+ 8635 13520
= 13600 1
+ 7978 13514
+ 7997 13520
= 13603 8024
spec 8642 112 8643
refl 13602
law 13606
subst 13604 13514 8931 13605 13607
+ 1 13520
= 13600 13609
refl 13599
law 13611
subst 13610 8313 7978 8644 13612
subst 13601 13602 13562 13608 13613
* 512 8
+ 8635 8641
= 13615 13616
* 519 8
* 519 5
+ 13619 11345
= 13618 13620
all 13621
spec 74 364 1194
spec 13622 1 13623
spec 13617 112 13624
subst 13598 13599 13562 13614 13625
refl 13595
law 13627
subst 13597 13589 13562 13626 13628
+ 1 13592
= 13593 13630
= 13591 1
+ 59 8791
+ 69 8816
= 13634 11021
refl 13633
law 13636
subst 13635 59 64 10211 13637
spec 8165 1 8166
spec 72 112 13639
subst 13632 13633 13561 13638 13640
refl 13590
law 13642
subst 13631 13588 13561 13641 13643
subst 13594 13595 13563 13629 13644
* 13558 1
+ 70 8641
= 13646 13647
* 135 1
+ 238 59
= 13649 13650
all 13651
spec 80 5 1194
spec 13652 364 13653
spec 13648 6057 13654
subst 13560 13590 13563 13645 13655
subst 13560 13563 13551 13587 13656
* 13556 113
* 13558 5867
= 13659 13646
refl 13658
law 13661
subst 13660 113 6057 13121 13662
* 1 5867
= 13553 13664
spec 8259 5 8260
refl 13552
law 13667
subst 13665 475 13556 13666 13668
subst 13555 13658 13557 13663 13669
subst 13555 13557 13551 13657 13670
subst 13554 13552 13551 13671 13668
+ 7978 8791
+ 64 13673
+ 8931 13674
+ 7997 8816
+ 8815 13676
+ 13565 13677
= 13678 1
+ 8931 13673
+ 64 13680
+ 13565 13676
+ 8815 13682
= 13683 8834
= 13682 1
+ 8931 8791
+ 7978 13686
+ 13565 8816
+ 7997 13688
= 13689 8024
+ 13565 1
+ 1 13565
= 13691 13692
spec 15 8931 1194
spec 13693 8791 13694
refl 13687
law 13696
subst 13690 13686 13549 13695 13697
+ 13565 8024
+ 7997 13691
= 13699 13700
* 364 519
+ 13702 8
+ 13702 1
+ 5 13704
= 13703 13705
all 13706
spec 34 8931 1194
spec 13707 7978 13708
spec 13701 8791 13709
subst 13685 13687 13550 13698 13710
refl 13681
law 13712
subst 13684 13680 13550 13711 13713
+ 13565 8834
+ 8815 13691
= 13715 13716
spec 13707 64 13708
spec 13717 13673 13718
subst 13679 13681 13551 13714 13719
* 475 1
+ 8791 13721
+ 8931 13722
+ 13565 13539
= 13724 13691
= 13539 1
+ 64 7978
+ 8791 13727
+ 8815 7997
+ 8816 13729
= 13730 1
+ 8791 7978
+ 64 13732
+ 8816 7997
+ 8815 13734
= 13735 8834
spec 11022 7978 11023
refl 13733
law 13738
subst 13736 13732 13673 13737 13739
+ 8816 8834
= 13741 13583
spec 11201 64 11202
spec 13742 7978 13743
subst 13731 13733 13674 13740 13744
= 13539 10151
= 13538 1
* 13556 1
* 13558 5
= 13749 1
+ 59 8313
+ 69 8635
= 13752 1
+ 64 8313
+ 8815 8635
= 13755 8834
refl 13754
law 13757
subst 13756 8313 7978 8644 13758
= 13752 8648
refl 13751
law 13761
subst 13760 59 64 10211 13762
subst 13753 13754 13727 13759 13763
spec 13648 1 13654
subst 13750 13751 13727 13764 13765
= 13538 64
refl 13721
law 13768
subst 13767 475 13556 13666 13769
subst 13747 13748 13727 13766 13770
refl 13722
law 13772
subst 13746 13721 13727 13771 13773
subst 13726 13728 13674 13745 13774
refl 13723
law 13776
subst 13725 13722 13674 13775 13777
+ 1 13539
= 13540 13779
+ 13514 13722
refl 13781
law 13782
subst 13780 13514 8931 13605 13783
subst 13548 13723 13675 13778 13784
subst 13548 13675 13551 13720 13785
subst 13548 13551 13552 13672 13786
subst 13542 113 17 13547 13787
subst 13532 475 127 13537 13788
mp 13528 13529 13789
intro 13790
mp 13525 1194 13791
intro 13792
gen 13793
mp 116 1194 13794
intro 13795
dne 13796
mp 13519 1194 13797
intro 13798
gen 13799
mp 131 1194 13800
intro 13801
dne 13802
intro 13803
intro 13804
gen 13805
gen 13806
gen 13807
gen 13808
mp 158 13513 13809
intro 13810
+ 364 112
+ 13812 1
= 13813 133
imp 13814 89
all 13815
imp 13816 89
+ 512 127
+ 13818 1
= 13819 13812
imp 13820 89
all 13821
imp 13822 89
+ 13812 8
= 13824 133
spec 13821 8 1194
+ 13818 18
= 13827 6057
+ 7938 1
= 13827 13829
= 13827 1
+ 112 364
+ 5 13832
+ 1 13833
+ 475 113
+ 7938 5867
= 1 13836
= 13836 1
+ 13556 6057
+ 13558 13478
= 13840 1
+ 1 13832
+ 5 13842
spec 32 13832 8423
+ 364 6057
+ 5 13845
+ 512 13478
+ 17 13847
= 13848 25
= 13847 1
+ 1 13812
+ 5 13818
= 13852 8
spec 8259 112 8260
refl 13851
law 13855
subst 13853 13812 13832 13854 13856
+ 512 8
+ 5 3316
= 13858 13859
+ 519 8
+ 5 3321
= 13861 13862
all 13863
spec 34 364 1194
spec 13864 1 13865
spec 13860 112 13866
subst 13850 13851 13842 13857 13867
refl 13846
law 13869
subst 13849 13845 13842 13868 13870
+ 13558 1
+ 17 3316
= 13872 13873
spec 8054 364 8055
spec 13874 6057 13875
subst 13841 13846 13843 13871 13876
subst 13841 13843 13834 13844 13877
+ 13556 113
+ 13558 5867
= 13880 13872
refl 13879
law 13882
subst 13881 113 6057 13121 13883
+ 1 5867
= 13836 13885
refl 13835
law 13887
subst 13886 475 13556 13666 13888
subst 13838 13879 13839 13884 13889
subst 13838 13839 13834 13878 13890
subst 13837 13835 13834 13891 13888
+ 13832 13
+ 127 512
+ 13894 8106
= 13895 1
+ 1 13556
+ 112 13897
+ 5 13558
+ 127 13899
= 13900 1
+ 112 13556
+ 1 13902
+ 127 13558
+ 5 13904
= 13905 8
+ 127 25
= 13907 13464
spec 8566 5 8567
spec 13908 364 13909
refl 13903
law 13911
subst 13906 13902 13833 13910 13912
spec 8576 13556 8577
subst 13901 13903 13834 13913 13914
+ 364 13
+ 112 13916
+ 512 8106
+ 127 13918
= 13919 128
= 13918 1
+ 1 475
+ 5 7938
= 13923 8
refl 13922
law 13925
subst 13924 475 13556 13666 13926
spec 13860 5 13866
subst 13921 13922 13897 13927 13928
refl 13917
law 13930
subst 13920 13916 13897 13929 13931
+ 13894 1
+ 127 3316
= 13933 13934
+ 475 1
= 13936 8563
all 13937
spec 23 112 1194
spec 13938 364 13939
spec 13935 13 13940
subst 13896 13917 13898 13932 13941
subst 13896 13898 13834 13915 13942
+ 13832 8
+ 13894 18
= 13945 13933
refl 13944
law 13947
subst 13946 8 13 8365 13948
+ 1 18
= 13827 13950
refl 13824
law 13952
subst 13951 13812 13832 13854 13953
subst 13831 13944 13893 13949 13954
subst 13831 13893 13834 13943 13955
subst 13831 13834 13835 13892 13956
subst 13830 113 17 13547 13957
subst 13828 475 127 13537 13958
mp 13825 13826 13959
intro 13960
mp 13823 1194 13961
intro 13962
gen 13963
mp 116 1194 13964
intro 13965
dne 13966
mp 13817 1194 13967
intro 13968
gen 13969
mp 131 1194 13970
intro 13971
dne 13972
intro 13973
intro 13974
gen 13975
gen 13976
gen 13977
gen 13978
mp 145 13811 13979
intro 13980
= 8574 17
spec 12881 8 1194
+ 364 18
= 13984 1
= 13984 13
= 1 5743
subst 13987 5867 112 1194 5874
subst 971 112 5867 13988 2964
+ 1 13478
+ 5743 5
= 1 13991
= 13991 1
+ 6054 5
= 13994 1
+ 5 6931
spec 32 127 8423
+ 17 475
= 13998 25
spec 8330 1 8331
refl 8575
law 14001
subst 13999 128 6931 14000 14002
+ 6054 1
+ 17 1340
= 14004 14005
spec 8054 127 8055
spec 14006 1 14007
subst 13995 8575 13996 14003 14008
subst 13995 13996 13990 13997 14009
= 13991 13
spec 8330 5 8331
refl 8883
law 14013
subst 14011 5867 13478 14012 14014
subst 13993 13487 13990 14010 14015
subst 13992 8883 13990 14016 14014
+ 127 13
+ 364 8106
= 14019 1
+ 5 5743
= 14021 8
refl 13885
law 14023
subst 14022 5867 13478 14012 14024
all 13860
spec 34 127 1194
spec 14026 1 14027
spec 8565 5 14028
subst 14020 13885 13990 14025 14029
= 13984 1340
refl 8574
law 14032
subst 14031 8 13 8365 14033
subst 13985 14018 13990 14030 14034
subst 13985 13990 8883 14017 14035
subst 13986 5867 112 13989 14036
subst 13985 113 17 13547 14037
mp 13982 13983 14038
intro 14039
mp 12883 1194 14040
intro 14041
gen 14042
mp 116 1194 14043
intro 14044
dne 14045
mp 7610 1194 14046
intro 14047
gen 14048
mp 116 1194 14049
intro 14050
dne 14051
intro 14052
intro 14053
gen 14054
gen 14055
gen 14056
mp 126 13981 14057
intro 14058
= 10732 1
spec 106 0 1194
= 10734 1
subst 14062 5 1 1194 10738
mp 14060 14061 14063
intro 14064
intro 14065
gen 14066
gen 14067
mp 111 14059 14068
intro 14069
= 10759 193
spec 100 51 1194
= 1 6
subst 14073 193 216 10778 13274
subst 10763 216 193 14074 10761
mp 14071 14072 14075
intro 14076
gen 14077
mp 103 14070 14078
intro 14079
spec 95 1 1194
spec 3 1 1194
mp 3 14081 14082
intro 14083
gen 14084
mp 98 14080 14085
intro 14086
= 10764 1
spec 90 0 1194
mp 14088 14089 10768
intro 14090
gen 14091
mp 93 14087 14092
intro 14093
* 69 193
* 5 193
* 17 14096
= 14095 14097
imp 84 14098
all 14099
* 59 0
* 1 0
* 5 14102
= 14101 14103
ind 84
* 69 0
= 14106 1
* 5 0
* 17 0
= 14109 70
= 1 14108
mul0 1
law 14112
refl 14102
law 14114
subst 14111 14102 0 14113 14115
refl 14108
law 14117
subst 14110 0 14102 14116 14118
= 1 14109
mul0 5
law 14121
subst 14120 14108 0 14122 14118
subst 2899 14108 14103 14119 14123
mul0 59
law 14125
subst 14107 0 14103 14124 14126
mp 14104 14105 14127
* 348 6
= 14129 1
+ 82 69
* 348 5
+ 14132 348
= 14133 1
+ 83 69
+ 11452 348
= 14136 1
+ 59 5
* 17 14138
+ 69 17
* 112 14140
= 14141 238
* 17 6
= 1 14143
mulS 5 1
law 14145
refl 14096
law 14147
subst 14144 14096 14138 14146 14148
refl 14139
law 14150
subst 14142 14138 14096 14149 14151
= 1 14141
+ 69 1
* 112 14154
+ 11452 238
= 14155 14156
spec 9019 59 9020
spec 14157 5 14158
subst 14153 14139 14135 14159 14151
subst 14137 14139 14097 14152 14160
= 14133 10516
refl 14131
law 14163
subst 14162 82 83 1194 14164
subst 14134 14135 14097 14161 14165
mulS 69 1
law 14167
subst 14130 14131 14097 14166 14168
intro 14169
gen 14170
mp 14100 14128 14171
gen 14172
gen 14173
mp 87 14094 14174
intro 14175
+ 112 17
* 14177 5
= 14178 1
* 1 18
* 5 14177
= 14181 1
+ 10119 64
+ 8791 8815
= 14184 1
+ 70 64
+ 148 8815
+ 148 1
= 14187 14188
spec 66 1 1194
spec 65 5 14190
refl 14186
law 14192
subst 14189 64 59 14191 14193
+ 1 8815
= 14184 14195
spec 65 17 14190
refl 14183
law 14198
subst 14196 10119 70 14197 14199
subst 14185 14186 77 14194 14200
* 5 113
+ 8791 59
= 14202 14203
spec 73 17 8202
spec 14204 5 14205
subst 14182 14183 77 14201 14206
* 14177 1
* 1 14177
= 14208 14209
spec 66 18 1194
spec 14210 1 14211
subst 14179 14180 77 14207 14212
gen 14213
gen 14214
gen 14215
mp 81 14176 14216
intro 14217
* 17 13298
* 17 193
+ 69 14220
= 14219 14221
imp 72 14222
all 14223
* 5 10764
+ 59 14108
= 14225 14226
ind 72
* 17 10732
= 14229 1
= 69 1
+ 59 0
+ 69 0
= 14233 14154
refl 14232
law 14235
subst 14234 0 14108 14123 14236
= 1 14233
add0 59
law 14239
subst 14238 14232 59 14240 14236
subst 14231 14232 14226 14237 14241
= 14229 70
refl 14225
law 14244
subst 14243 10764 1 10768 14245
subst 14230 59 14226 14242 14246
mp 14227 14228 14247
* 112 13312
= 14249 1
* 17 9
s 18
* 112 14252
= 14253 1
+ 68 17
* 112 18
+ 14256 112
= 14257 1
+ 71 17
+ 348 148
+ 14260 112
= 14261 1
+ 70 17
+ 69 14263
+ 148 112
+ 348 14265
+ 348 1
= 14266 14267
* 112 6
= 1 14269
mulS 17 1
law 14271
refl 14220
law 14273
subst 14270 14220 14263 14272 14274
refl 14264
law 14276
subst 14268 14263 14220 14275 14277
+ 14260 1
+ 348 14188
= 14279 14280
+ 8786 5
+ 14282 1
+ 8786 8
= 14283 14284
all 14285
spec 23 69 1194
spec 14286 70 14287
spec 14281 17 14288
subst 14262 14264 14221 14278 14289
= 14257 6057
refl 14255
law 14292
subst 14291 68 71 1194 14293
subst 14258 14259 14221 14290 14294
mulS 17 8
law 14296
subst 14254 14255 14221 14295 14297
= 14249 238
addS 5 1
law 14300
refl 14219
law 14302
subst 14299 13298 9 14301 14303
subst 14250 14251 14221 14298 14304
intro 14305
gen 14306
mp 14224 14248 14307
gen 14308
gen 14309
mp 75 14218 14310
intro 14311
= 14096 12317
imp 65 14313
all 14314
= 14102 48
ind 65
= 14108 1
* 0 5
= 1 14319
spec 49 1 1194
refl 48
law 14322
subst 14320 48 0 14321 14323
subst 14318 0 48 14324 14113
mp 14316 14317 14325
= 14143 1
= 14140 1
+ 64 5
* 6 17
= 1 14330
spec 62 1 1194
spec 61 5 14332
refl 12317
law 14334
subst 14331 12317 14329 14333 14335
= 14140 42
refl 14138
law 14338
subst 14337 59 64 1194 14339
subst 14328 14329 12317 14336 14340
subst 14327 14138 12317 14341 14146
intro 14342
gen 14343
mp 14315 14326 14344
gen 14345
mp 67 14312 14346
intro 14347
* 6 193
+ 14096 193
= 14349 14350
imp 61 14351
all 14352
+ 14102 0
= 12436 14354
ind 61
= 12440 1
+ 14108 0
= 1 14358
add0 14102
law 14360
refl 14354
law 14362
subst 14359 14354 14102 14361 14363
subst 2899 14102 14354 14364 14116
subst 14357 0 14354 14365 12444
mp 14355 14356 14366
* 168 6
= 14368 1
+ 10986 168
= 14370 1
+ 60 6
+ 69 5
+ 14373 168
= 14374 1
+ 60 5
s 14376
+ 14373 17
s 14378
= 14379 1
+ 14138 1
s 14381
+ 14140 5
s 14383
= 14384 1
+ 14138 193
+ 14140 6
= 14387 13300
refl 14386
law 14389
subst 14388 14138 14096 14149 14390
= 1 14387
addS 14138 1
law 14393
subst 14392 14386 14382 14394 14390
subst 14385 14386 14350 14391 14395
= 14379 193
+ 14373 1
+ 14154 5
= 14398 14399
+ 445 1
+ 14267 5
= 14401 14402
all 14403
spec 29 59 1194
spec 14404 1 14405
spec 14400 5 14406
refl 14377
law 14408
subst 14397 14376 14381 14407 14409
subst 14380 14382 14350 14396 14410
addS 60 5
law 14412
subst 14375 14377 14350 14411 14413
= 14370 13304
subst 14415 58 60 1194 12568
subst 14371 14372 14350 14414 14416
mulS 6 1
law 14418
subst 14369 12566 14350 14417 14419
intro 14420
gen 14421
mp 14353 14367 14422
gen 14423
mp 63 14348 14424
intro 14425
* 51 193
= 14427 193
imp 56 14428
all 14429
* 51 0
= 14431 0
ind 56
mul0 51
law 14434
mp 14432 14433 14435
* 51 6
= 14437 1
+ 55 51
+ 8624 51
= 14440 1
+ 55 0
s 14442
+ 8624 0
s 14444
= 14445 1
s 55
s 8624
= 14448 193
refl 14447
law 14450
subst 14449 55 1 1194 14451
= 14445 193
add0 55
law 14454
refl 14443
law 14456
subst 14453 14442 55 14455 14457
subst 14446 14447 193 14452 14458
addS 55 0
law 14460
subst 14441 14443 193 14459 14461
mulS 51 1
law 14463
subst 14438 14439 193 14462 14464
intro 14465
gen 14466
mp 14430 14436 14467
mp 57 14426 14468
intro 14469
= 8148 1
+ 14102 1
+ 14108 5
= 14473 1
= 14473 13
refl 14472
law 14476
subst 14475 14102 0 14113 14477
subst 14474 2 1 14082 14478
mulS 1 0
law 14480
subst 14471 14472 1 14479 14481
gen 14482
mp 54 14470 14483
intro 14484
* 0 193
= 14486 0
imp 49 14487
all 14488
* 0 0
= 14490 0
ind 49
mul0 0
law 14493
mp 14491 14492 14494
* 0 6
= 14496 1
+ 48 0
+ 14319 0
= 14499 1
add0 48
law 14501
subst 14500 48 0 1194 14502
mulS 0 1
law 14504
subst 14497 14498 0 14503 14505
intro 14506
gen 14507
mp 14489 14495 14508
mp 50 14485 14509
intro 14510
= 113 25
imp 14512 1479
= 128 8
imp 14514 1504
all 14515
spec 40 17 1194
spec 14516 5 14517
spec 14513 1 14518
= 135 1
= 13360 1
spec 14 5 10760
subst 14521 13 8 14522 1194
subst 14520 42 8 14523 13396
mp 36 14519 14524
intro 14525
gen 14526
gen 14527
gen 14528
mp 47 14511 14529
intro 14530
+ 17 193
= 14532 13298
imp 14533 37
imp 38 14534
all 14535
= 10732 10764
imp 14537 104
ind 38
subst 14062 10764 1 10768 1194
subst 2144 10732 1 14540 13317
intro 14541
mp 14538 14539 14542
= 13355 9
inj 25 8
law 14545
+ 112 6
= 14547 1
subst 14548 13298 9 14301 1194
= 1 14547
addS 17 1
law 14551
refl 14532
law 14553
subst 14550 14532 13355 14552 14554
subst 13358 14532 9 14549 14555
mp 14544 14546 14556
mp 36 1194 14557
intro 14558
intro 14559
gen 14560
mp 14536 14543 14561
gen 14562
gen 14563
mp 41 14531 14564
intro 14565
+ 112 18
= 14567 1
+ 14177 5
= 14569 1
+ 8106 1
+ 17 112
+ 14572 1
= 14573 8861
spec 8054 17 8055
spec 14574 1 14575
= 14569 13
spec 6058 5 6059
refl 19
law 14579
subst 14577 18 8106 14578 14580
subst 14570 14571 31 14576 14581
= 1 14569
+ 14177 1
= 14584 8860
spec 8885 5 8886
spec 14585 1 14586
subst 14583 19 20 14587 14580
subst 14568 19 31 14582 14588
gen 14589
gen 14590
gen 14591
mp 35 14566 14592
intro 14593
+ 17 13
+ 135 17
= 1 14596
spec 8885 1 8886
spec 8053 5 14598
refl 26
law 14600
subst 14597 26 14595 14599 14601
= 14567 113
refl 20
law 14604
subst 14603 8 13 8365 14605
subst 14568 14595 26 14602 14606
subst 14570 20 26 14607 14587
gen 14608
gen 14609
gen 14610
mp 30 14594 14611
intro 14612
+ 18 193
+ 17 13298
= 14614 14615
imp 21 14616
all 14617
+ 8 0
+ 5 10764
= 14619 14620
ind 21
+ 18 0
= 14623 1
= 18 25
= 1 10732
refl 10764
law 14627
subst 14626 10764 1 10768 14628
refl 8
law 14630
subst 14625 1 10764 14629 14631
add0 8
law 14633
subst 14624 8 14620 14632 14634
mp 14621 14622 14635
+ 14177 6
= 14637 1
s 19
s 14569
= 14640 1
s 20
s 14567
= 14643 1
+ 17 9
+ 112 14252
= 14646 113
= 1 13312
subst 14648 13298 9 14301 13328
refl 14645
law 14650
subst 14647 9 13298 14649 14651
= 1 14646
addS 17 8
law 14654
subst 14653 14645 14642 14655 14651
subst 14644 14645 14615 14652 14656
= 14640 193
refl 14639
law 14659
subst 14658 19 20 1194 14660
subst 14641 14642 14615 14657 14661
addS 18 1
law 14663
subst 14638 14639 14615 14662 14664
intro 14665
gen 14666
mp 14618 14636 14667
gen 14668
gen 14669
mp 24 14613 14670
intro 14671
= 13298 10702
imp 14 14673
all 14674
= 10764 2
ind 14
+ 0 5
= 1 14678
refl 2
law 14680
subst 14679 2 1 14082 14681
subst 14060 1 2 14682 10768
mp 14676 14677 14683
= 14252 1
s 13
= 1 10705
spec 11 1 1194
spec 10 5 14688
subst 14687 10702 14686 14689 10780
= 14252 193
refl 9
law 14692
subst 14691 8 13 1194 14693
subst 14685 14686 10702 14690 14694
subst 13313 9 10702 14695 14301
intro 14696
gen 14697
mp 14675 14684 14698
gen 14699
mp 16 14672 14700
intro 14701
+ 6 193
s 13298
= 14703 14704
imp 10 14705
all 14706
+ 193 0
= 14708 10765
ind 10
+ 6 0
= 14711 1
subst 13251 1 10764 14629 13274
add0 193
law 14714
subst 14712 193 10765 14713 14715
mp 14709 14710 14716
+ 168 6
= 14718 1
s 7
s 10708
= 14721 1
s 9
s 14252
= 14724 193
refl 14723
law 14726
subst 14725 9 13298 14649 14727
= 14721 193
refl 14720
law 14730
subst 14729 7 9 1194 14731
subst 14722 14723 14704 14728 14732
addS 6 1
law 14734
subst 14719 14720 14704 14733 14735
intro 14736
gen 14737
mp 14707 14717 14738
gen 14739
mp 12 14702 14740
intro 14741
+ 0 193
= 14743 193
imp 3 14744
all 14745
+ 0 0
= 14747 0
ind 3
add0 0
law 14750
mp 14748 14749 14751
+ 0 6
= 14753 1
s 2
s 14678
= 14756 193
refl 14755
law 14758
subst 14757 2 1 1194 14759
addS 0 1
law 14761
subst 14754 14755 193 14760 14762
intro 14763
gen 14764
mp 14746 14752 14765
mp 4 14742 14766"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False)) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (n4 = n5)))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n3))))))))))))))) :=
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
