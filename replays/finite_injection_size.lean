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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n6
= 12 30
imp 31 6
all 32
imp 33 6
imp 29 34
imp 9 35
all 36
all 37
s 13
+ 39 2
= 40 30
imp 41 6
all 42
imp 43 6
= 3 30
imp 45 6
all 46
imp 47 6
* 39 20
s 49
= 12 50
imp 51 6
all 52
imp 53 6
* 2 50
+ 55 10
= 4 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 54 61
imp 62 6
* 1 20
s 64
= 12 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 10
= 4 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
= 0 10
imp 78 79
imp 63 80
imp 48 81
imp 44 82
all 83
all 84
all 85
+ 13 2
= 87 20
imp 88 6
all 89
imp 90 6
imp 86 91
imp 38 92
all 93
all 94
all 95
all 96"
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
* 222 519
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
* 222 723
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
imp 264 821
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
* 222 512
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
imp 264 1020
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
imp 264 1044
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
imp 264 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
imp 511 1045
all 1078
all 1079
= 113 561
imp 1081 89
all 1082
imp 1083 89
imp 1031 1084
imp 1080 1085
all 1086
all 1087
all 1088
imp 1077 1089
all 1090
= 7 0
imp 1092 89
all 1093
imp 1094 89
imp 264 1095
imp 511 1096
all 1097
all 1098
= 113 0
imp 1100 89
all 1101
imp 1102 89
imp 1031 1103
imp 1099 1104
all 1105
all 1106
all 1107
ind 1077
= 17 0
imp 1110 89
hyp
* 51 17
s 1113
= 7 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 5
= 112 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
imp 1127 89
all 1128
= 364 257
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 246 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
spec 274 5 1112
spec 1140 1 1141
spec 272 0 1142
= 128 0
imp 1144 89
all 1145
imp 1146 89
spec 181 1 1112
= 169 0
imp 1149 89
all 1150
imp 1151 89
imp 97 186
imp 1152 1153
= 665 17
imp 1155 89
all 1156
imp 1157 89
= 665 5
imp 1159 89
all 1160
imp 1161 89
imp 108 1162
imp 1158 1163
all 1164
spec 125 193 1112
spec 1165 0 1166
spec 1154 1 1167
= 216 364
imp 1169 89
all 1170
imp 1171 89
* 51 112
s 1173
= 7 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 5
= 127 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 1095
imp 1172 1188
imp 747 1095
imp 683 1190
all 1191
spec 1192 0 1112
spec 1189 1 1193
= 0 112
imp 1195 89
= 2 127
imp 1197 89
all 1198
imp 1199 89
= 0 1
imp 1201 89
imp 1202 283
imp 97 1203
spec 210 0 1112
spec 1204 112 1205
spec 97 112 1112
mp 1200 1206 1207
= 112 0
refl 0
law 1210
subst 191 0 112 1112 1211
mp 1209 1112 1212
intro 1213
mp 1196 1208 1214
mp 359 1194 1215
mp 1127 1216 1112
mp 1095 1168 1217
spec 97 1 1112
mp 97 1218 1219
mp 180 1148 1220
intro 1221
dne 1222
mp 1147 1112 1223
intro 1224
gen 1225
mp 1129 1143 1226
intro 1227
dne 1228
mp 1103 1112 1229
intro 1230
= 8 0
imp 1232 89
all 1233
imp 1234 89
refl 17
law 1236
subst 891 17 0 1112 1237
spec 97 0 1112
subst 1235 0 17 1238 1239
mp 1103 1112 1240
intro 1241
mp 1111 1231 1242
intro 1243
dne 1244
intro 1245
intro 1246
gen 1247
gen 1248
gen 1249
mp 1108 1109 1250
= 112 193
imp 1252 89
all 1253
spec 198 17 1112
mp 1111 1255 1112
= 128 563
imp 1257 89
all 1258
imp 1259 89
= 8 925
imp 1261 89
all 1262
imp 1263 89
refl 112
law 1265
subst 971 112 193 1112 1266
= 169 561
imp 1268 89
all 1269
imp 1270 89
= 7 384
imp 1272 89
all 1273
imp 1274 89
* 1 384
+ 1276 5
= 512 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
= 7 381
imp 1285 89
all 1286
imp 1287 89
* 1 381
+ 1289 5
= 512 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
imp 1297 37
imp 1284 1298
imp 1271 1299
imp 1057 1300
all 1301
all 1302
all 1303
s 519
= 7 1305
imp 1306 89
all 1307
imp 1308 89
imp 747 1309
imp 586 1310
all 1311
all 1312
= 7 798
imp 1314 89
all 1315
imp 1316 89
imp 264 1317
imp 511 1318
all 1319
all 1320
= 113 690
imp 1322 89
all 1323
imp 1324 89
imp 1031 1325
imp 1321 1326
all 1327
all 1328
all 1329
v n11
= 7 1331
imp 1332 89
all 1333
imp 1334 89
imp 264 1335
imp 511 1336
all 1337
all 1338
= 113 723
imp 1340 89
all 1341
imp 1342 89
imp 1031 1343
imp 1339 1344
all 1345
all 1346
all 1347
= 512 257
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 246 1353
imp 1354 89
s 690
= 7 1356
imp 1357 89
all 1358
imp 1359 89
imp 1355 1360
imp 1271 1361
all 1362
all 1363
= 665 563
imp 1365 89
all 1366
imp 1367 89
= 519 617
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 616 1373
imp 1374 89
= 519 643
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 641 1380
imp 1381 89
imp 1382 37
imp 1375 1383
imp 916 1384
imp 1368 1385
all 1386
all 1387
all 1388
imp 1389 933
imp 1364 1390
imp 1348 1391
v n12
= 7 1393
imp 1394 89
all 1395
imp 1396 89
imp 264 1397
imp 511 1398
all 1399
all 1400
= 113 798
imp 1402 89
all 1403
imp 1404 89
imp 1031 1405
imp 1401 1406
all 1407
all 1408
all 1409
s 723
= 7 1411
imp 1412 89
all 1413
imp 1414 89
imp 264 1415
imp 916 1416
all 1417
all 1418
= 665 1305
imp 1420 89
all 1421
imp 1422 89
imp 1053 1423
imp 1419 1424
imp 1410 1425
all 1426
v n13
= 7 1428
imp 1429 89
all 1430
imp 1431 89
imp 264 1432
imp 511 1433
all 1434
all 1435
= 113 1331
imp 1437 89
all 1438
imp 1439 89
imp 1031 1440
imp 1436 1441
all 1442
all 1443
all 1444
s 798
= 7 1446
imp 1447 89
all 1448
imp 1449 89
imp 264 1450
imp 916 1451
all 1452
all 1453
= 665 1356
imp 1455 89
all 1456
imp 1457 89
imp 1053 1458
imp 1454 1459
imp 1445 1460
all 1461
all 1462
spec 1063 127 1112
spec 1463 1 1464
spec 1427 17 1465
spec 1392 5 1466
mp 1330 1467 1112
imp 1297 1360
imp 740 1469
all 1470
all 1471
subst 1472 112 193 1112 1112
mp 1313 1468 1473
= 665 127
imp 1475 89
all 1476
imp 1477 89
= 169 127
imp 1479 89
all 1480
imp 1481 89
imp 528 37
imp 970 1483
imp 1482 1484
imp 1478 1485
all 1486
all 1487
all 1488
subst 1489 112 193 1112 1112
mp 1304 1474 1490
subst 1264 193 112 1267 1491
mp 1260 1112 1492
intro 1493
gen 1494
mp 1254 1256 1495
intro 1496
dne 1497
mp 1084 1112 1498
intro 1499
= 8 563
imp 1501 89
all 1502
imp 1503 89
spec 97 222 1112
subst 1504 0 17 1238 1505
mp 1084 1112 1506
intro 1507
mp 1111 1500 1508
intro 1509
dne 1510
intro 1511
intro 1512
gen 1513
gen 1514
gen 1515
intro 1516
gen 1517
mp 1091 1251 1518
intro 1519
* 561 17
s 1521
= 7 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 5
= 112 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 89
all 1536
spec 272 17 1142
= 169 690
imp 1539 89
all 1540
imp 1541 89
= 1 723
= 5 364
imp 1543 1544
imp 1543 89
imp 1546 104
imp 1547 89
imp 1545 1548
imp 1549 89
imp 1550 89
imp 772 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 264 1556
imp 1542 1557
all 1558
all 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
* 222 690
s 1566
= 7 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 5
= 723 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
= 1 798
imp 1581 809
imp 1581 89
imp 1583 104
imp 1584 89
imp 1582 1585
imp 1586 89
imp 1587 89
imp 1580 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 264 1593
imp 511 1594
all 1595
all 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 1 1331
imp 1604 809
imp 1604 89
imp 1606 104
imp 1607 89
imp 1605 1608
imp 1609 89
imp 1610 89
imp 807 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 264 1616
imp 511 1617
all 1618
all 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
all 1626
* 222 798
s 1628
= 7 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 5
= 1331 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 816
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 264 1647
imp 511 1648
all 1649
all 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
all 1657
all 1658
= 1393 800
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 797 1664
imp 1665 89
imp 1666 816
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 264 1671
imp 511 1672
all 1673
all 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
all 1681
all 1682
all 1683
spec 857 17 1112
spec 1684 5 1685
spec 1659 127 1686
spec 1627 1 1687
spec 1603 112 1688
+ 563 1
= 1690 925
imp 1691 89
all 1692
imp 1693 89
+ 925 1
= 1695 1305
imp 1696 89
all 1697
imp 1698 89
imp 1542 1021
all 1700
all 1701
= 665 723
imp 1703 89
all 1704
imp 1705 89
= 169 723
imp 1707 89
all 1708
imp 1709 89
imp 1710 1026
imp 1706 1711
all 1712
all 1713
all 1714
imp 1715 89
imp 1702 1716
imp 1717 89
+ 512 1
= 1719 519
imp 1720 89
all 1721
imp 1722 89
+ 519 1
= 1724 5
imp 1725 89
all 1726
imp 1727 89
+ 1305 1
= 1729 6
imp 1730 89
all 1731
imp 1732 89
imp 1728 1733
spec 175 364 1112
spec 1734 512 1735
imp 1136 1317
imp 1710 1737
all 1738
all 1739
= 665 798
imp 1741 89
all 1742
imp 1743 89
= 169 798
imp 1745 89
all 1746
imp 1747 89
= 512 617
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 616 1753
imp 1754 89
= 512 643
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 641 1760
imp 1761 89
imp 1762 37
imp 1755 1763
imp 1748 1764
imp 1744 1765
all 1766
all 1767
all 1768
= 1724 690
imp 1770 89
all 1771
imp 1772 89
imp 1769 1773
imp 1740 1774
imp 1748 1336
all 1776
all 1777
= 665 1331
imp 1779 89
all 1780
imp 1781 89
= 169 1331
imp 1783 89
all 1784
imp 1785 89
imp 1786 1026
imp 1782 1787
all 1788
all 1789
all 1790
+ 690 1
= 1792 723
imp 1793 89
all 1794
imp 1795 89
imp 1791 1796
imp 1778 1797
all 1798
spec 1409 364 1112
spec 1799 5 1800
spec 1775 1 1801
mp 1702 1802 1112
mp 1715 1803 1112
mp 1723 1736 1804
intro 1805
mp 1715 1112 1112
intro 1807
intro 1808
mp 1717 1112 1809
intro 1810
dne 1811
mp 1715 1806 1812
intro 1813
mp 1702 1112 1112
intro 1815
intro 1816
mp 1717 1112 1817
intro 1818
dne 1819
mp 1702 1814 1820
intro 1821
* 925 127
s 1823
= 665 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 112
= 364 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
= 665 1411
imp 1838 89
all 1839
imp 1840 89
= 169 1411
imp 1842 89
all 1843
imp 1844 89
imp 1845 997
imp 1841 1846
all 1847
all 1848
all 1849
= 169 1356
imp 1851 89
all 1852
imp 1853 89
imp 528 1415
imp 1854 1855
all 1856
all 1857
imp 699 1450
imp 1845 1859
all 1860
all 1861
= 665 1446
imp 1863 89
all 1864
imp 1865 89
= 169 1446
imp 1867 89
all 1868
imp 1869 89
imp 732 37
imp 1580 1871
imp 1870 1872
imp 1866 1873
all 1874
all 1875
all 1876
* 1305 364
s 1878
= 7 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 5
= 512 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1581 869
imp 1893 1585
imp 1894 89
imp 1895 89
imp 1580 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 747 1901
imp 1710 1902
all 1903
all 1904
imp 747 1317
imp 1710 1906
all 1907
all 1908
imp 1748 1299
imp 1744 1910
all 1911
all 1912
all 1913
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1905 1917
imp 1892 1918
imp 1877 1919
imp 1862 1920
imp 1870 921
all 1922
all 1923
s 1331
= 665 1925
imp 1926 89
all 1927
imp 1928 89
= 169 1925
imp 1930 89
all 1931
imp 1932 89
imp 1933 950
imp 1929 1934
all 1935
all 1936
all 1937
* 1356 512
s 1939
= 7 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 5
= 519 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
imp 1297 983
imp 1748 1954
all 1955
all 1956
imp 1297 879
imp 1748 1958
all 1959
all 1960
imp 1786 1484
imp 1782 1962
all 1963
all 1964
all 1965
imp 1966 89
imp 1961 1967
imp 1968 89
imp 1957 1969
imp 1953 1970
imp 1938 1971
imp 1924 1972
all 1973
imp 948 920
imp 916 1975
all 1976
all 1977
* 168 798
s 1979
= 7 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 5
= 1331 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 37
imp 1642 1994
imp 933 1995
imp 929 1996
all 1997
all 1998
all 1999
imp 1642 978
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 528 2005
imp 511 2006
all 2007
all 2008
imp 2009 1005
imp 772 2010
imp 2000 2011
imp 1978 2012
all 2013
all 2014
imp 1993 920
imp 916 2016
all 2017
all 2018
* 222 1331
s 2020
= 7 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 5
= 1393 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
* 168 1331
s 2035
= 7 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 5
= 1393 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
imp 2049 37
imp 2034 2050
imp 933 2051
imp 929 2052
all 2053
all 2054
all 2055
= 690 521
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 518 2061
imp 2062 89
imp 2034 978
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2063 2068
imp 511 2069
all 2070
all 2071
imp 2063 879
imp 511 2073
all 2074
all 2075
= 723 765
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 763 2081
imp 2082 89
= 723 692
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 689 2088
imp 2089 89
imp 2090 37
imp 2083 2091
imp 683 2092
imp 995 2093
all 2094
all 2095
all 2096
imp 2097 89
imp 2076 2098
imp 2099 89
imp 2072 2100
imp 1580 2101
imp 2056 2102
imp 2019 2103
all 2104
all 2105
all 2106
imp 2049 920
imp 916 2108
all 2109
all 2110
* 222 1393
s 2112
= 7 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 5
= 1428 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
* 168 1393
s 2127
= 7 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 5
= 1428 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 37
imp 2126 2142
imp 933 2143
imp 929 2144
all 2145
all 2146
all 2147
imp 2126 978
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 528 2153
imp 511 2154
all 2155
all 2156
imp 2157 1005
imp 807 2158
imp 2148 2159
imp 2111 2160
all 2161
all 2162
all 2163
all 2164
= 1428 725
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 722 2170
imp 2171 89
imp 2172 920
imp 916 2173
all 2174
all 2175
v n14
= 2177 800
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 797 2182
imp 2183 89
= 2177 941
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 939 2189
imp 2190 89
imp 2191 37
imp 2184 2192
imp 933 2193
imp 929 2194
all 2195
all 2196
all 2197
= 1331 963
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 961 2203
imp 2204 89
imp 2184 978
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 528 2210
imp 511 2211
all 2212
all 2213
imp 2214 1005
imp 2205 2215
imp 2198 2216
imp 2176 2217
all 2218
all 2219
all 2220
all 2221
all 2222
spec 1015 127 1112
spec 2223 112 2224
spec 2165 5 2225
spec 2107 1 2226
spec 2015 364 2227
spec 1974 512 2228
spec 1921 17 2229
mp 1858 2230 1112
mp 1850 2231 1112
mp 1837 2232 1112
mp 1560 2233 1112
mp 1718 1822 2234
mp 1699 1112 2235
intro 2236
gen 2237
mp 1562 1112 2238
intro 2239
dne 2240
mp 1694 1112 2241
intro 2242
gen 2243
mp 1565 1689 2244
intro 2245
dne 2246
mp 567 1112 2247
intro 2248
gen 2249
mp 1537 1538 2250
intro 2251
dne 2252
intro 2253
intro 2254
intro 2255
gen 2256
gen 2257
gen 2258
gen 2259
mp 1064 1520 2260
intro 2261
* 561 798
s 2263
= 7 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 5
= 1331 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 781
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 772 2282
imp 995 2283
= 169 519
imp 2285 89
all 2286
imp 2287 89
= 1 512
imp 2289 1544
imp 2289 89
imp 2291 104
imp 2292 89
imp 2290 2293
imp 2294 89
imp 2295 89
imp 2034 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 732 2301
imp 2288 2302
all 2303
spec 2304 5 1112
spec 2284 1 2305
mp 511 2306 1112
mp 528 2307 1112
imp 891 89
= 8 364
imp 2310 89
all 2311
imp 2312 89
= 128 364
imp 2314 89
all 2315
imp 2316 89
+ 364 1
= 2318 512
imp 2319 89
all 2320
imp 2321 89
= 25 512
imp 2323 89
all 2324
imp 2325 89
imp 1544 971
imp 1544 89
imp 2328 842
imp 2329 89
imp 2327 2330
imp 2331 89
imp 2332 1068
imp 899 2333
imp 2326 2334
imp 2322 2335
= 25 519
imp 2337 89
all 2338
imp 2339 89
imp 809 773
imp 809 89
imp 2342 842
imp 2343 89
imp 2341 2344
imp 2345 89
= 7 519
imp 2347 89
all 2348
imp 2349 89
imp 2346 2350
imp 2328 2351
imp 2340 2352
imp 1723 2353
all 2354
= 25 690
imp 2356 89
all 2357
imp 2358 89
= 5 519
imp 2360 839
imp 2360 89
imp 2362 842
imp 2363 89
imp 2361 2364
imp 2365 89
= 7 690
imp 2367 89
all 2368
imp 2369 89
imp 2366 2370
imp 868 2371
imp 2359 2372
imp 1325 2373
all 2374
all 2375
spec 886 127 1112
spec 2376 112 2377
spec 2355 1 2378
spec 2336 5 2379
= 1690 6
imp 2381 89
all 2382
imp 2383 89
= 2318 5
imp 2385 89
all 2386
imp 2387 89
imp 2384 2388
spec 306 112 1112
spec 2389 127 2390
* 925 723
s 2392
= 562 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 127
= 798 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
= 1695 925
imp 2407 89
all 2408
imp 2409 89
= 1729 1305
imp 2411 89
all 2412
imp 2413 89
* 1305 798
s 2415
= 7 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 5
= 1331 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 1044
imp 2414 2430
imp 2049 1309
imp 1854 2432
all 2433
spec 2434 364 1112
spec 2431 112 2435
spec 92 563 1112
mp 2410 2436 2437
mp 2406 2438 1112
mp 567 2391 2439
mp 2317 2380 2440
= 7 563
imp 2442 89
all 2443
imp 2444 89
spec 306 1 1112
spec 305 127 2446
= 562 1305
imp 2448 89
all 2449
imp 2450 89
imp 2277 1044
imp 2451 2452
spec 2434 17 1112
spec 2453 1 2454
= 1719 925
imp 2456 89
all 2457
imp 2458 89
= 562 519
imp 2460 89
all 2461
imp 2462 89
= 562 5
imp 2464 89
all 2465
imp 2466 89
imp 1728 2467
imp 2463 2468
= 1690 17
imp 2470 89
all 2471
imp 2472 89
= 1690 5
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 2473 2478
all 2479
spec 125 168 1112
spec 2480 364 2481
spec 2469 563 2482
mp 995 2483 1112
spec 102 364 1112
mp 2459 2484 2485
mp 929 2455 2486
mp 807 2487 1112
mp 2445 2447 2488
mp 2313 2441 2489
= 17 364
= 112 1
imp 2492 89
imp 2467 2493
spec 189 17 1112
spec 2494 364 2495
mp 995 2496 1112
= 562 793
imp 2498 89
all 2499
imp 2500 89
+ 799 127
= 798 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2501 2507
imp 2508 89
= 112 512
imp 2429 2510
imp 2277 2511
imp 2414 2512
imp 2451 2513
= 1690 1356
imp 2515 89
all 2516
imp 2517 89
* 563 1331
s 2519
= 7 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 5
= 1393 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
= 127 5
imp 2049 2534
imp 2533 2535
imp 1854 2536
imp 2518 2537
all 2538
imp 1845 2143
imp 1841 2540
all 2541
all 2542
spec 2543 17 1112
spec 2539 364 2544
spec 2514 112 2545
mp 929 2546 2486
mp 2410 2547 2437
subst 2277 1 112 1112 1112
mp 2509 2548 2549
mp 2406 2550 1112
mp 2491 2497 2551
intro 2552
mp 2309 2490 2553
mp 977 2554 1112
intro 2555
mp 977 1112 1112
intro 2557
intro 2558
mp 979 1112 2559
intro 2560
dne 2561
mp 977 2556 2562
intro 2563
mp 807 1112 1112
intro 2565
intro 2566
mp 979 1112 2567
intro 2568
dne 2569
mp 807 2564 2570
intro 2571
mp 980 2572 1112
mp 511 1112 2573
intro 2574
gen 2575
mp 982 2308 2576
intro 2577
dne 2578
intro 2579
intro 2580
gen 2581
gen 2582
mp 991 1112 2583
* 561 690
s 2585
= 7 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 5
= 723 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2533 2296
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2599 2604
imp 2463 2605
imp 2126 816
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 948 2611
imp 1542 2612
all 2613
spec 2614 17 1112
spec 2606 1 2615
mp 995 2616 1112
mp 772 2617 1112
= 112 17
* 561 1331
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 1393 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2289 2491
= 17 1
imp 2291 2636
imp 2637 89
imp 2635 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 89
all 2644
= 169 1567
imp 2646 89
all 2647
imp 2648 89
+ 1572 17
= 723 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
= 665 519
imp 2658 89
all 2659
imp 2660 89
= 562 690
imp 2662 89
all 2663
imp 2664 89
* 561 723
s 2666
= 7 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 5
= 798 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
* 563 1393
s 2681
= 7 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 5
= 1428 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 816
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2680 2700
imp 2665 2701
* 222 1428
s 2703
= 7 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 5
= 2177 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
= 1 690
imp 2718 2360
imp 2718 89
imp 2720 104
imp 2721 89
imp 2719 2722
imp 2723 89
imp 2724 89
imp 2717 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 1993 2730
imp 1710 2731
all 2732
spec 2733 17 1112
spec 2702 5 2734
mp 2661 2735 1112
mp 2657 2736 1112
= 562 1356
imp 2738 89
all 2739
imp 2740 89
= 1695 1411
imp 2742 89
all 2743
imp 2744 89
= 1690 1411
imp 2746 89
all 2747
imp 2748 89
* 925 1393
s 2750
= 7 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 5
= 1428 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
= 364 127
imp 2695 2765
imp 2764 2766
imp 2749 2767
imp 2745 2768
= 1729 1446
imp 2770 89
all 2771
imp 2772 89
* 1305 1428
s 2774
= 7 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 5
= 2177 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
* 168 1428
s 2789
= 7 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 5
= 2177 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
= 512 5
imp 2803 2804
imp 2788 2805
imp 1870 2806
imp 2773 2807
all 2808
* 222 2177
s 2810
= 7 2811
imp 2812 89
all 2813
imp 2814 89
v n15
* 1 2811
+ 2817 5
= 2816 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2815 2823
imp 2824 89
* 168 2177
s 2826
= 7 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 5
= 2816 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 37
imp 2825 2841
imp 1933 2842
imp 1929 2843
all 2844
all 2845
spec 2846 127 1112
spec 2809 112 2847
spec 2769 1 2848
= 1792 1356
imp 2850 89
all 2851
imp 2852 89
= 1690 690
imp 2854 89
all 2855
imp 2856 89
= 1695 723
imp 2858 89
all 2859
imp 2860 89
+ 723 1
= 2862 5
imp 2863 89
all 2864
imp 2865 89
= 1695 5
imp 2867 89
all 2868
imp 2869 89
imp 2866 2870
imp 2861 2871
= 1729 17
imp 2873 89
all 2874
imp 2875 89
= 1729 5
imp 2877 89
all 2878
imp 2879 89
imp 108 2880
imp 2876 2881
all 2882
spec 125 561 1112
spec 2883 519 2884
spec 2872 1305 2885
mp 2857 2886 1112
spec 102 519 1112
mp 2853 2887 2888
mp 2518 2849 2889
= 1690 723
imp 2891 89
all 2892
imp 2893 89
imp 2866 2477
imp 2894 2895
= 1695 17
imp 2897 89
all 2898
imp 2899 89
imp 108 2870
imp 2900 2901
all 2902
spec 125 222 1112
spec 2903 519 2904
spec 2896 1305 2905
mp 2665 2906 1112
mp 2853 2907 2888
mp 2741 2890 2908
imp 809 2491
imp 2342 37
imp 2911 89
imp 2910 2912
imp 2913 89
= 17 512
imp 2915 89
= 17 519
imp 2917 2289
imp 2917 89
imp 2919 839
imp 2920 89
imp 2918 2921
imp 2922 89
imp 2360 2289
imp 2924 2364
imp 2925 89
imp 2926 37
imp 2923 2927
imp 2342 2928
imp 2916 2929
= 112 519
imp 2931 89
= 112 690
imp 2933 808
imp 2933 89
imp 2935 891
imp 2936 89
imp 2934 2937
imp 2938 89
= 5 690
imp 2940 808
imp 2940 89
imp 2942 842
imp 2943 89
imp 2941 2944
imp 2945 89
= 112 5
imp 2946 2947
imp 2939 2948
imp 2362 2949
imp 2932 2950
all 2951
= 17 690
imp 2953 89
= 17 723
imp 2955 2718
imp 2955 89
imp 2957 839
imp 2958 89
imp 2956 2959
imp 2960 89
= 5 723
imp 2962 2718
imp 2962 89
imp 2964 842
imp 2965 89
imp 2963 2966
imp 2967 89
imp 2968 37
imp 2961 2969
imp 2942 2970
imp 2954 2971
all 2972
all 2973
= 17 798
imp 2975 891
imp 2975 89
imp 2977 839
imp 2978 89
imp 2976 2979
imp 2980 89
= 5 798
imp 2982 891
imp 2982 89
imp 2984 842
imp 2985 89
imp 2983 2986
imp 2987 89
imp 2988 37
imp 2981 2989
imp 871 2990
imp 889 2991
all 2992
all 2993
all 2994
spec 911 512 1112
spec 2995 364 2996
spec 2974 5 2997
spec 2952 1 2998
spec 2930 17 2999
= 127 519
= 364 1
imp 3002 89
imp 2870 3003
spec 189 127 1112
spec 3004 519 3005
mp 2857 3006 1112
* 1356 1331
s 3008
= 1695 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 512
= 1393 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
= 1695 2520
imp 3023 89
all 3024
imp 3025 89
+ 2525 512
= 1393 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
+ 1356 1
= 3035 1356
imp 3036 89
all 3037
imp 3038 89
+ 1411 1
= 3040 1411
imp 3041 89
all 3042
imp 3043 89
* 1411 1393
s 3045
= 7 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 5
= 1428 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
= 364 690
imp 3059 3060
imp 2764 3061
imp 3044 3062
imp 2745 3063
spec 2809 519 2847
spec 3064 364 3065
mp 2518 3066 2889
spec 92 1305 1112
mp 3039 3067 3068
subst 2764 5 364 1112 1112
mp 3034 3069 3070
mp 3022 3071 1112
mp 3001 3007 3072
intro 3073
mp 2328 3000 3074
= 127 1
imp 3076 89
imp 2477 3077
spec 189 112 1112
spec 3078 519 3079
mp 2665 3080 1112
= 1695 2621
imp 3082 89
all 3083
imp 3084 89
+ 2626 512
= 1393 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
= 127 690
imp 3059 3094
imp 2695 3095
imp 3044 3096
imp 2749 3097
= 1695 1446
imp 3099 89
all 3100
imp 3101 89
* 925 1428
s 3103
= 7 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 5
= 2177 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
= 364 5
imp 2803 3118
imp 3117 3119
imp 1870 3120
imp 3102 3121
all 3122
spec 2846 112 1112
spec 3123 519 3124
spec 3098 364 3125
mp 2741 3126 2908
mp 3039 3127 3068
subst 2695 1 364 1112 1112
mp 3093 3128 3129
mp 3022 3130 1112
mp 2931 3081 3131
intro 3132
mp 776 3075 3133
mp 2914 3134 1112
mp 2640 3135 1112
subst 2764 5 1 3136 1112
mp 2533 2909 3137
mp 2634 3138 1112
intro 3139
mp 2640 1112 1112
intro 3141
intro 3142
mp 2642 1112 3143
intro 3144
dne 3145
mp 2640 3140 3146
intro 3147
mp 2634 1112 1112
intro 3149
intro 3150
mp 2642 1112 3151
intro 3152
dne 3153
mp 2634 3148 3154
intro 3155
mp 2643 3156 1112
mp 838 1112 3157
intro 3158
gen 3159
mp 2645 2737 3160
intro 3161
dne 3162
intro 3163
mp 780 1112 1112
intro 3165
intro 3166
mp 2278 1112 3167
intro 3168
dne 3169
mp 780 3164 3170
intro 3171
mp 2277 1112 1112
intro 3173
intro 3174
mp 2278 1112 3175
intro 3176
dne 3177
mp 2277 3172 3178
intro 3179
mp 2279 3180 1112
mp 2619 1112 3181
intro 3182
gen 3183
mp 2281 2618 3184
intro 3185
dne 3186
intro 3187
intro 3188
intro 3189
intro 3190
gen 3191
gen 3192
gen 3193
mp 1002 2584 3194
intro 3195
intro 3196
intro 3197
intro 3198
intro 3199
gen 3200
gen 3201
gen 3202
gen 3203
gen 3204
gen 3205
gen 3206
mp 1016 2262 3207
intro 3208
mp 900 1112 1112
intro 3210
intro 3211
mp 902 1112 3212
intro 3213
dne 3214
mp 899 3215 1112
mp 894 1112 1112
intro 3217
intro 3218
mp 896 1112 3219
intro 3220
dne 3221
mp 893 3222 1112
refl 1
law 3224
subst 842 1 17 3223 3225
subst 2492 1 5 3216 3226
mp 37 1112 3227
intro 3228
mp 898 1112 1112
intro 3230
intro 3231
mp 902 1112 3232
intro 3233
dne 3234
mp 774 3235 1112
subst 2492 1 112 3236 3226
mp 888 1112 3237
intro 3238
dne 3239
mp 37 1112 3240
intro 3241
mp 899 3229 3242
intro 3243
dne 3244
mp 37 1112 3245
intro 3246
mp 892 1112 1112
intro 3248
intro 3249
mp 896 1112 3250
intro 3251
dne 3252
mp 890 3253 1112
subst 842 1 5 3216 3225
subst 2636 1 112 3254 3255
mp 869 1112 3256
intro 3257
dne 3258
mp 37 1112 3259
intro 3260
refl 5
law 3262
subst 839 5 127 1112 3263
subst 2492 127 5 3264 1112
mp 37 1112 3265
intro 3266
mp 899 3261 3267
intro 3268
dne 3269
mp 37 1112 3270
intro 3271
mp 893 3247 3272
intro 3273
dne 3274
intro 3275
intro 3276
intro 3277
intro 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
mp 912 3209 3284
intro 3285
= 7 364
imp 3287 89
all 3288
imp 3289 89
mp 872 1112 1112
intro 3291
intro 3292
mp 874 1112 3293
intro 3294
dne 3295
mp 871 3296 1112
subst 842 1 5 3297 3225
imp 2636 89
imp 3299 1162
imp 121 3300
spec 210 5 1112
spec 3301 112 3302
mp 866 3303 1112
mp 871 3304 1112
subst 3290 5 1 3298 3305
mp 879 1112 3306
intro 3307
mp 870 1112 1112
intro 3309
intro 3310
mp 874 1112 3311
intro 3312
dne 3313
mp 869 3314 1112
subst 842 1 17 3315 3225
imp 2493 2467
imp 635 3317
spec 210 17 1112
spec 3318 112 3319
mp 862 3320 1112
subst 891 17 112 1112 1237
subst 2636 112 17 3322 1112
mp 867 1112 3323
intro 3324
mp 889 3321 3325
subst 3290 17 1 3316 3326
mp 879 1112 3327
intro 3328
mp 871 3308 3329
intro 3330
dne 3331
intro 3332
intro 3333
intro 3334
intro 3335
gen 3336
gen 3337
gen 3338
gen 3339
mp 887 3286 3340
intro 3341
imp 1580 2296
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 379 3350
all 3351
imp 1642 2725
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 264 3357
imp 511 3358
all 3359
all 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3352 3367
imp 808 774
imp 3369 813
imp 3370 89
imp 3371 89
imp 807 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 379 3380
all 3381
imp 1543 809
imp 3383 1548
imp 3384 89
imp 3385 89
imp 2034 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 264 3391
imp 511 3392
all 3393
all 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3382 3401
all 3402
imp 1642 781
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 379 3411
all 3412
imp 264 2611
imp 511 3414
all 3415
all 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3413 3423
all 3424
all 3425
= 1393 765
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 763 3431
imp 3432 89
imp 3433 781
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 379 3441
all 3442
imp 2184 816
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 264 3448
imp 511 3449
all 3450
all 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3443 3458
all 3459
all 3460
all 3461
spec 836 127 1112
spec 3462 112 3463
spec 3426 17 3464
spec 3403 5 3465
spec 3368 1 3466
imp 528 89
all 3468
imp 699 89
all 3470
imp 3471 89
= 723 257
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 246 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
all 3482
spec 274 364 1112
spec 3483 127 3484
spec 3472 1 3485
imp 2599 2296
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 2332 89
all 3495
imp 2915 773
imp 2916 842
imp 3498 89
imp 3497 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 2931 839
imp 2932 842
imp 3506 89
imp 3505 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
all 3512
spec 852 1 1112
spec 851 127 3514
spec 3513 112 3515
spec 3504 1 3516
* 563 723
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 798 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
imp 3532 816
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
spec 3538 1 1112
= 169 759
imp 3542 89
all 3543
imp 3544 89
+ 764 17
= 690 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
imp 3553 3495
imp 3554 89
spec 3489 5 1112
mp 3553 1112 1112
mp 2332 3557 1112
intro 3558
mp 3555 3556 3559
intro 3560
mp 3491 3541 3561
intro 3562
mp 3540 1112 3563
intro 3564
gen 3565
mp 3496 3517 3566
intro 3567
dne 3568
mp 3494 1112 3569
intro 3570
gen 3571
mp 3469 3486 3572
intro 3573
dne 3574
intro 3575
gen 3576
mp 791 3467 3577
gen 3578
gen 3579
gen 3580
gen 3581
gen 3582
mp 858 3342 3583
intro 3584
imp 2619 89
imp 2619 842
= 1 1
imp 3586 3588
imp 3589 89
imp 3587 3590
imp 3591 89
spec 847 1 1112
mp 2619 1112 1112
intro 3594
dne 3595
intro 3596
mp 3587 1112 3597
intro 3225
mp 3589 3598 3599
intro 3600
mp 3592 3593 3601
intro 3602
mp 849 1112 3603
intro 3604
= 5 5
imp 2619 3606
imp 3586 104
imp 3608 89
imp 3607 3609
imp 3610 89
spec 847 5 1112
intro 3263
mp 3607 1112 3613
mp 3608 3614 3597
intro 3615
mp 3611 3612 3616
intro 3617
mp 849 1112 3618
intro 3619
mp 3586 3605 3620
intro 3621
dne 3622
gen 3623
gen 3624
gen 3625
gen 3626
mp 853 3585 3627
intro 3628
= 7 168
imp 3630 89
all 3631
imp 3632 89
imp 3633 789
all 3634
imp 916 822
all 3636
all 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3635 3644
imp 832 3645
all 3646
imp 970 978
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 1095 3655
all 3656
imp 264 3347
imp 1152 3658
all 3659
all 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3657 3667
ind 832
= 0 257
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 246 3674
imp 3675 89
imp 3676 786
imp 1152 3677
all 3678
all 3679
imp 3680 89
all 3681
imp 3682 89
spec 3665 0 1112
* 168 0
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 0 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 3652
imp 1152 3700
all 3701
all 3702
spec 3681 0 1112
= 169 17
imp 3705 89
all 3706
imp 3707 89
spec 181 5 1112
= 2 17
imp 3710 89
all 3711
imp 3712 89
= 665 0
imp 3714 89
all 3715
imp 3716 89
imp 97 1162
imp 3717 3718
= 562 17
imp 3720 89
all 3721
imp 3722 89
imp 108 2467
imp 3723 3724
all 3725
spec 125 6 1112
spec 3726 0 3727
spec 3719 5 3728
mp 1152 3729 1112
spec 97 5 1112
mp 3713 3730 3731
mp 3708 3709 3732
intro 3733
dne 3734
intro 3735
intro 3736
gen 3737
gen 3738
mp 3703 3704 3739
intro 3740
mp 3683 3684 3741
intro 3742
intro 3743
mp 3668 3669 3744
imp 226 3350
spec 3746 1 1112
= 25 168
imp 3748 89
all 3749
imp 3750 89
imp 121 186
imp 740 3752
spec 1165 5 1166
spec 3753 6 3754
mp 379 3755 1112
spec 102 5 1112
mp 3751 3756 3757
mp 3633 3747 3758
intro 3759
gen 3760
mp 791 1112 3761
imp 933 3358
all 3763
all 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 169 1305
imp 3772 89
all 3773
imp 3774 89
imp 1543 2940
imp 3776 1548
imp 3777 89
imp 3778 89
imp 2034 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 264 3784
imp 3775 3785
all 3786
all 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
* 563 690
s 3795
= 7 3796
imp 3797 89
all 3798
imp 3799 89
* 1 3796
+ 3801 5
= 723 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3800 3807
imp 3808 89
imp 3809 2296
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
= 665 222
imp 3817 89
all 3818
imp 3819 89
imp 821 89
all 3821
imp 3822 89
imp 920 3823
spec 3824 17 1112
spec 92 168 1112
mp 3820 3825 3826
imp 1581 2962
imp 3828 1585
imp 3829 89
imp 3830 89
imp 2126 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 264 3836
imp 1854 3837
all 3838
all 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
* 925 5
s 3847
= 665 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 112
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
imp 528 264
imp 1542 3862
all 3863
all 3864
imp 3865 89
imp 3861 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
* 1305 5
s 3874
= 665 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 112
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 1710 700
all 3889
all 3890
imp 3891 89
imp 3888 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 732 264
imp 683 3901
all 3902
all 3903
imp 3904 89
imp 679 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
all 3913
= 798 692
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 689 3919
imp 3920 89
imp 3921 264
imp 683 3922
all 3923
all 3924
imp 3925 89
imp 679 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
all 3934
all 3935
spec 715 17 1112
spec 3936 5 3937
spec 3914 112 3938
spec 3900 1 3939
imp 1604 2982
imp 3941 1608
imp 3942 89
imp 3943 89
imp 2717 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 264 3949
imp 1845 3950
all 3951
all 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
= 1 1393
= 5 1331
imp 3960 3961
imp 3960 89
imp 3963 104
imp 3964 89
imp 3962 3965
imp 3966 89
imp 3967 89
imp 2825 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 264 3973
imp 1870 3974
all 3975
all 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 1136 3949
imp 1845 3984
all 3985
all 3986
imp 3987 89
all 3988
imp 3989 89
spec 3981 5 1112
spec 3988 1 1112
* 561 1428
s 3993
= 7 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 5
= 2177 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 3944
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 772 4012
imp 1706 4013
imp 732 3973
imp 1748 4015
all 4016
spec 4017 5 1112
spec 4014 1 4018
mp 1542 4019 1112
imp 732 1297
imp 1748 4021
all 4022
all 4023
imp 948 528
imp 1786 4025
all 4026
all 4027
imp 624 772
imp 1706 4029
imp 4028 4030
= 169 1393
imp 4032 89
all 4033
imp 4034 89
imp 1993 699
imp 4035 4036
all 4037
all 4038
imp 1297 732
imp 1748 4040
imp 4039 4041
all 4042
imp 2049 732
imp 511 4044
all 4045
all 4046
imp 528 948
imp 740 4048
imp 4047 4049
all 4050
all 4051
= 798 521
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 518 4057
imp 4058 89
imp 2141 4059
imp 511 4060
all 4061
all 4062
= 690 643
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 641 4068
imp 4069 89
imp 4070 1993
imp 740 4071
imp 4063 4072
all 4073
all 4074
all 4075
imp 2803 528
imp 511 4077
all 4078
all 4079
imp 747 2049
imp 740 4081
imp 4080 4082
all 4083
all 4084
all 4085
all 4086
= 2816 725
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 722 4092
imp 4093 89
imp 4094 528
imp 511 4095
all 4096
all 4097
= 1428 521
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 518 4103
imp 4104 89
imp 747 4105
imp 740 4106
imp 4098 4107
all 4108
all 4109
all 4110
all 4111
all 4112
spec 756 512 1112
spec 4113 364 4114
spec 4087 112 4115
spec 4076 17 4116
spec 4052 519 4117
spec 4043 5 4118
spec 4031 1 4119
mp 4024 4120 1112
mp 1542 4121 1112
mp 264 4122 1112
mp 528 4020 4123
intro 4124
spec 3301 519 3302
= 665 6
imp 4127 89
all 4128
imp 4129 89
imp 4130 121
spec 306 5 1112
spec 4131 519 4132
mp 1854 4133 1112
mp 2359 4126 4134
mp 2362 4135 1112
mp 1542 4125 4136
mp 3836 1112 4137
intro 4138
imp 1604 2975
imp 1606 2636
imp 4141 89
imp 4140 4142
imp 4143 89
imp 4144 89
imp 2803 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
subst 839 5 519 1112 3263
* 1446 1428
s 4152
= 7 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 5
= 2177 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
imp 4166 3944
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
* 1356 112
s 4172
= 7 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 5
= 127 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
= 1690 4173
imp 4187 89
all 4188
imp 4189 89
+ 4178 364
= 127 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
* 1411 127
s 4199
= 1695 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 512
= 364 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
= 7 4200
imp 4214 89
all 4215
imp 4216 89
+ 4205 5
= 364 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 3002
imp 4213 4226
* 1446 364
s 4228
= 169 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 17
= 512 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
= 7 4229
imp 4243 89
all 4244
imp 4245 89
+ 4234 5
= 512 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
imp 4254 104
imp 4242 4255
all 4256
= 169 957
imp 4258 89
all 4259
imp 4260 89
+ 962 17
= 519 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 970 104
imp 4269 4270
all 4271
all 4272
= 690 462
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 460 4278
imp 4279 89
= 690 617
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 616 4285
imp 4286 89
imp 4287 104
imp 4280 4288
all 4289
all 4290
all 4291
spec 630 112 1112
spec 4292 17 4293
spec 4273 519 4294
spec 4257 127 4295
spec 4227 1 4296
mp 4198 4297 1112
= 169 425
imp 4299 89
all 4300
imp 4301 89
* 1 425
+ 4303 17
= 364 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4302 4309
imp 4310 89
subst 4311 5 519 1112 1112
mp 4186 4298 4312
subst 4171 127 1 4313 1112
subst 4150 519 5 4151 4314
mp 3836 1112 4315
intro 4316
mp 2362 4139 4317
intro 4318
dne 4319
intro 4320
intro 4321
gen 4322
gen 4323
mp 3840 3992 4324
intro 4325
mp 3990 3991 4326
intro 4327
intro 4328
mp 3865 1112 1112
intro 4330
intro 4331
mp 3867 1112 4332
intro 4333
dne 4334
mp 3865 4329 4335
intro 4336
mp 3861 1112 1112
intro 4338
intro 4339
mp 3867 1112 4340
intro 4341
dne 4342
mp 3861 4337 4343
intro 4344
mp 3868 4345 1112
mp 3983 1112 4346
intro 4347
gen 4348
mp 3870 1112 4349
intro 4350
dne 4351
mp 3959 1112 4352
intro 4353
gen 4354
mp 3873 3940 4355
intro 4356
dne 4357
mp 3846 1112 4358
intro 4359
gen 4360
mp 3816 3827 4361
intro 4362
dne 4363
mp 3794 1112 4364
intro 4365
gen 4366
mp 827 1112 4367
intro 4368
dne 4369
mp 3771 1112 4370
intro 4371
gen 4372
mp 830 3762 4373
intro 4374
dne 4375
intro 4376
intro 4377
gen 4378
mp 3647 3745 4379
gen 4380
gen 4381
gen 4382
gen 4383
mp 837 3629 4384
intro 4385
imp 772 89
all 4387
imp 732 89
all 4389
imp 4390 89
= 798 257
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 246 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
all 4401
spec 274 512 1112
spec 4402 364 4403
spec 4391 5 4404
= 169 384
imp 4406 89
all 4407
imp 4408 89
+ 1276 17
= 512 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
* 561 512
s 4418
= 169 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 17
= 519 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
= 7 4419
imp 4433 89
all 4434
imp 4435 89
+ 4424 5
= 519 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 104
imp 4432 4445
* 563 519
s 4447
= 169 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 17
= 690 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
= 7 4448
imp 4462 89
all 4463
imp 4464 89
+ 4453 5
= 690 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 104
imp 4461 4474
all 4475
imp 1580 104
imp 2657 4477
all 4478
all 4479
= 798 462
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 460 4485
imp 4486 89
= 798 617
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 616 4492
imp 4493 89
imp 4494 104
imp 4487 4495
all 4496
all 4497
all 4498
spec 630 364 1112
spec 4499 127 4500
spec 4480 17 4501
spec 4476 1 4502
spec 4446 5 4503
= 562 364
imp 4505 89
all 4506
imp 4507 89
imp 2599 4444
imp 4508 4509
imp 948 699
imp 683 4511
all 4512
spec 4513 17 1112
spec 4510 1 4514
mp 1478 4515 1112
mp 772 4516 1112
mp 1284 4504 4517
mp 4417 4518 1112
subst 2599 1 5 4519 1112
mp 3553 1112 4520
intro 4521
gen 4522
mp 4388 4405 4523
intro 4524
dne 4525
intro 4526
intro 4527
intro 4528
gen 4529
gen 4530
gen 4531
gen 4532
gen 4533
gen 4534
gen 4535
mp 757 4386 4536
intro 4537
imp 363 322
imp 283 4539
all 4540
+ 364 17
+ 4542 1
= 4543 5
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
imp 283 4551
imp 4552 89
imp 4553 89
all 4554
+ 512 112
+ 4556 1
= 4557 5
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 325 4562
imp 4563 89
imp 4564 89
imp 283 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
spec 335 113 1112
spec 4570 5 4571
* 563 5
s 4573
= 562 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 127
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 2288 3901
all 4588
all 4589
imp 4590 89
imp 4587 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 699 650
imp 683 4600
all 4601
all 4602
imp 4603 89
all 4604
imp 2313 322
imp 283 4606
all 4607
= 1719 5
imp 4609 89
all 4610
imp 4611 89
imp 732 650
imp 2288 4613
all 4614
all 4615
imp 4616 89
all 4617
imp 4618 89
imp 4612 4619
imp 4608 4620
imp 283 4621
imp 948 650
imp 511 4623
all 4624
all 4625
imp 4626 89
all 4627
imp 4628 89
imp 1728 4629
imp 325 4630
imp 283 4631
all 4632
= 1792 5
imp 4634 89
all 4635
imp 4636 89
= 1331 521
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 518 4642
imp 4643 89
imp 4644 650
imp 511 4645
all 4646
all 4647
imp 4648 89
all 4649
imp 4650 89
imp 4637 4651
imp 325 4652
imp 283 4653
all 4654
all 4655
spec 663 127 1112
spec 4656 112 4657
spec 4633 17 4658
spec 4622 1 4659
mp 283 4660 1112
mp 4541 4661 1112
= 2318 4542
imp 4663 89
all 4664
imp 4665 89
= 1719 4556
imp 4667 89
all 4668
imp 4669 89
imp 4561 4612
imp 4670 4671
= 1724 17
imp 4673 89
all 4674
imp 4675 89
imp 108 1728
imp 4676 4677
all 4678
+ 127 5
spec 125 127 1112
spec 4679 4680 4681
spec 4672 1 4682
= 4680 4680
spec 4664 5 1112
refl 4680
law 4686
mp 4684 4685 4687
intro 4688
mp 4666 4683 4689
mp 4547 4690 1112
mp 2388 4662 4691
= 1690 3848
imp 4693 89
all 4694
imp 4695 89
+ 3853 364
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 948 264
imp 1542 4705
all 4706
all 4707
imp 4708 89
imp 4704 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
* 563 112
s 4718
= 562 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 127
= 5 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
= 127 1290
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 1288 4737
imp 4738 89
= 112 1290
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 1288 4744
imp 4745 89
imp 4739 4746
imp 2288 4747
all 4748
all 4749
imp 4750 89
imp 4732 4751
imp 4752 89
imp 4753 89
all 4754
imp 2313 416
imp 283 4756
all 4757
= 8 512
imp 4759 89
all 4760
imp 4761 89
imp 4762 497
imp 283 4763
all 4764
= 169 1824
imp 4766 89
all 4767
imp 4768 89
+ 1829 17
= 5 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
= 364 521
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 518 4782
imp 4783 89
imp 4784 535
imp 1542 4785
all 4786
all 4787
imp 4788 89
imp 4777 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 318 4794
imp 4765 4795
imp 493 4796
imp 318 368
imp 283 4798
all 4799
= 5 4410
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4409 4805
imp 4806 89
= 512 692
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 689 4812
imp 4813 89
= 112 692
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 689 4819
imp 4820 89
imp 4814 4821
imp 511 4822
all 4823
all 4824
imp 4825 89
imp 4807 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 363 4831
imp 4800 4832
imp 359 4833
all 4834
spec 551 1 1112
spec 550 5 4836
spec 4835 112 4837
spec 4797 17 4838
mp 279 4839 1112
mp 4758 4840 1112
= 4557 17
imp 4842 89
all 4843
imp 4844 89
= 113 4556
imp 4846 89
all 4847
imp 4848 89
+ 519 127
= 128 4850
imp 4851 89
all 4852
imp 4853 89
+ 4850 1
= 4855 5
imp 4856 89
all 4857
imp 4858 89
imp 4859 635
imp 4854 4860
= 2318 17
imp 4862 89
all 4863
imp 4864 89
imp 108 2388
imp 4865 4866
all 4867
spec 125 17 1112
spec 4868 4542 4869
spec 4861 5 4870
+ 17 364
= 4872 4542
spec 4847 364 1112
+ 1 112
= 113 4875
spec 15 17 1112
spec 4876 364 4877
mp 4873 4874 4878
intro 4879
mp 4849 4871 4880
mp 4845 4881 1112
mp 117 4841 4882
= 1695 3875
imp 4884 89
all 4885
imp 4886 89
+ 3880 512
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 1993 264
imp 1710 4896
all 4897
all 4898
imp 4899 89
imp 4895 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
spec 4906 1 1112
imp 732 4746
imp 2288 4910
all 4911
all 4912
imp 4913 89
imp 4732 4914
imp 4915 89
spec 4712 17 1112
mp 4732 1112 1112
= 665 690
imp 4919 89
all 4920
imp 4921 89
= 364 963
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 961 4927
imp 4928 89
= 127 963
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 961 4934
imp 4935 89
imp 4929 4936
imp 4922 4937
= 364 692
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 689 4943
imp 4944 89
imp 4814 4945
imp 1710 4946
all 4947
spec 4948 5 1112
spec 4938 1 4949
mp 2288 4950 1112
imp 807 4929
imp 4922 4952
imp 1993 4814
imp 1710 4954
all 4955
spec 4956 5 1112
spec 4953 1 4957
mp 2288 4958 1112
mp 732 4959 1112
mp 4739 4951 4960
intro 4961
intro 4962
gen 4963
gen 4964
mp 4913 4918 4965
intro 4966
mp 4916 4917 4967
intro 4968
mp 4714 4909 4969
intro 4970
intro 4971
mp 4750 1112 1112
intro 4973
intro 4974
mp 4752 1112 4975
intro 4976
dne 4977
mp 4750 4972 4978
intro 4979
intro 4918
intro 4981
mp 4752 1112 4982
intro 4983
dne 4984
mp 4732 4980 4985
intro 4986
mp 4753 4987 1112
mp 4908 1112 4988
intro 4989
gen 4990
mp 4755 4883 4991
intro 4992
dne 4993
mp 4717 1112 4994
intro 4995
gen 4996
mp 4605 4692 4997
intro 4998
dne 4999
intro 5000
mp 4547 1112 1112
intro 5002
intro 5003
mp 4549 1112 5004
intro 5005
dne 5006
mp 4547 5001 5007
intro 5008
mp 4541 1112 1112
intro 5010
intro 5011
mp 4549 1112 5012
intro 5013
dne 5014
mp 4541 5009 5015
intro 5016
mp 4550 1112 1112
intro 5018
intro 5019
mp 4552 1112 5020
intro 5021
dne 5022
mp 4550 5017 5023
intro 5024
mp 283 1112 1112
intro 5026
intro 5027
mp 4552 1112 5028
intro 5029
dne 5030
mp 283 5025 5031
intro 5032
mp 4553 5033 1112
mp 4599 1112 5034
intro 5035
gen 5036
mp 4555 4572 5037
intro 5038
dne 5039
gen 5040
gen 5041
gen 5042
gen 5043
mp 716 4538 5044
intro 5045
imp 699 4746
imp 1482 5047
all 5048
all 5049
imp 5050 89
all 5051
imp 5052 89
imp 318 5053
all 5054
= 25 17
imp 5056 89
all 5057
imp 5058 89
spec 5054 5 1112
spec 92 5 1112
mp 5059 5060 5061
intro 5062
imp 1271 5047
all 5064
all 5065
imp 5066 89
all 5067
imp 5068 89
imp 423 5069
imp 5054 5070
all 5071
imp 1152 651
all 5073
all 5074
imp 5075 89
all 5076
imp 5077 89
imp 3713 5078
ind 5054
imp 1297 3676
imp 1152 5081
all 5082
all 5083
spec 5076 0 1112
mp 5084 5085 3739
intro 5086
intro 5087
mp 5079 5080 5088
mp 318 1112 1112
imp 732 535
imp 916 5091
all 5092
all 5093
imp 5094 89
all 5095
imp 5096 89
imp 970 89
all 5098
spec 3472 5 3485
imp 948 4821
imp 933 5101
all 5102
all 5103
imp 5104 89
all 5105
imp 5106 89
* 561 364
s 5108
= 169 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 17
= 5 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
imp 4945 4821
imp 683 5123
all 5124
all 5125
imp 5126 89
imp 5122 5127
imp 5128 89
imp 5129 89
all 5130
= 59 512
imp 5132 89
all 5133
imp 5134 89
imp 2313 5135
imp 283 5136
all 5137
* 563 512
s 5139
= 169 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 17
= 5 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
= 512 725
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 722 5158
imp 5159 89
= 112 725
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 722 5165
imp 5166 89
imp 5160 5167
imp 2288 5168
all 5169
all 5170
imp 5171 89
imp 5153 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 2313 5177
imp 5138 5178
imp 1172 5179
= 216 512
imp 5181 89
all 5182
imp 5183 89
= 59 519
imp 5185 89
all 5186
imp 5187 89
imp 318 5188
imp 283 5189
all 5190
= 5 3546
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 3545 5196
imp 5197 89
= 519 941
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 939 5203
imp 5204 89
= 112 941
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 939 5210
imp 5211 89
imp 5205 5212
imp 511 5213
all 5214
all 5215
imp 5216 89
imp 5198 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 4762 5222
imp 5191 5223
imp 5184 5224
all 5225
imp 2063 535
imp 511 5227
all 5228
all 5229
imp 5230 89
imp 507 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 318 5236
imp 500 5237
imp 493 5238
all 5239
all 5240
spec 551 5 1112
spec 5241 112 5242
spec 5226 17 5243
spec 5180 1 5244
mp 359 5245 1112
= 8 519
imp 5247 89
all 5248
imp 5249 89
imp 5250 5135
imp 283 5251
spec 5252 1 1112
mp 283 5253 1112
= 128 512
imp 5255 89
all 5256
imp 5257 89
= 25 364
imp 5259 89
all 5260
imp 5261 89
imp 2388 108
imp 5262 5263
spec 125 1 1112
spec 124 112 5265
spec 5264 364 5266
mp 363 5267 1112
mp 5258 5268 1112
mp 4762 5254 5269
intro 5270
intro 5271
gen 5272
mp 371 5246 5273
= 1724 127
imp 5275 89
all 5276
imp 5277 89
imp 4637 108
imp 2359 5279
spec 124 512 5265
spec 5280 112 5281
* 561 519
s 5283
= 7 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 5
= 690 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
= 8 690
imp 5298 89
all 5299
imp 5300 89
imp 5297 5301
= 8 723
imp 5303 89
all 5304
imp 5305 89
imp 732 5306
all 5307
= 8 798
imp 5309 89
all 5310
imp 5311 89
imp 4398 5312
all 5313
all 5314
spec 556 512 1112
spec 5315 364 5316
spec 5308 17 5317
spec 5302 1 5318
mp 970 5319 1112
mp 5250 5282 5320
mp 5278 5321 1112
mp 363 5274 5322
imp 1993 5167
imp 3775 5324
all 5325
all 5326
imp 5327 89
all 5328
imp 5329 89
spec 5328 1 1112
= 512 1573
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 1571 5336
imp 5337 89
= 127 1573
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 1571 5343
imp 5344 89
imp 5338 5345
imp 2661 5346
= 364 941
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 939 5352
imp 5353 89
imp 5205 5354
imp 1542 5355
all 5356
spec 5357 5 1112
spec 5347 1 5358
mp 683 5359 1112
imp 1642 5338
imp 2661 5361
imp 2049 5205
imp 1542 5363
all 5364
spec 5365 5 1112
spec 5362 1 5366
mp 683 5367 1112
mp 948 5368 1112
mp 4945 5360 5369
intro 5370
spec 3301 364 3302
spec 4131 364 4132
mp 933 5373 1112
mp 2326 5372 5374
mp 2328 5375 1112
mp 683 5371 5376
mp 4821 1112 5377
intro 5378
* 6 690
s 5380
= 169 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 17
= 127 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
subst 839 5 364 1112 3263
= 7 2393
imp 5396 89
all 5397
imp 5398 89
+ 2398 5
= 798 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
* 1305 690
s 5408
= 7 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 5
= 127 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
= 1690 2416
imp 5423 89
all 5424
imp 5425 89
+ 2421 364
= 1331 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 2429 3076
imp 5434 5435
= 169 3009
imp 5437 89
all 5438
imp 5439 89
+ 3014 17
= 1393 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5440 5446
imp 5447 89
= 7 3009
imp 5449 89
all 5450
imp 5451 89
+ 3014 5
= 1393 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 104
imp 5448 5461
all 5462
= 169 2113
imp 5464 89
all 5465
imp 5466 89
+ 2118 17
= 1428 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5467 5473
imp 5474 89
imp 2126 104
imp 5475 5476
all 5477
all 5478
= 2177 462
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 460 5484
imp 5485 89
= 2177 617
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 616 5491
imp 5492 89
imp 5493 104
imp 5486 5494
all 5495
all 5496
all 5497
spec 630 723 1112
spec 5498 690 5499
spec 5479 364 5500
spec 5463 112 5501
spec 5436 1 5502
mp 2406 5503 1112
mp 5407 5504 1112
subst 5422 112 1 5505 1112
intro 5506
* 6 798
s 5508
= 169 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 17
= 1331 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
refl 364
law 5523
subst 2289 364 5 5395 5524
subst 5522 5 364 5525 1112
mp 5407 5507 5526
subst 5394 364 5 5395 5527
mp 4821 1112 5528
intro 5529
mp 2328 5379 5530
intro 5531
dne 5532
intro 5533
intro 5534
gen 5535
gen 5536
mp 5104 5331 5537
intro 5538
intro 5539
mp 5126 1112 1112
intro 5541
intro 5542
mp 5128 1112 5543
intro 5544
dne 5545
mp 5126 5540 5546
intro 5547
mp 5122 1112 1112
intro 5549
intro 5550
mp 5128 1112 5551
intro 5552
dne 5553
mp 5122 5548 5554
intro 5555
mp 5129 5556 1112
mp 5330 1112 5557
intro 5558
gen 5559
mp 5131 5323 5560
intro 5561
dne 5562
mp 5107 1112 5563
intro 5564
gen 5565
mp 5099 5100 5566
intro 5567
dne 5568
mp 5097 1112 5569
intro 5570
gen 5571
mp 5052 5090 5572
intro 5573
dne 5574
intro 5575
imp 186 108
imp 3751 5577
spec 124 193 5265
spec 5578 17 5579
spec 102 1 1112
mp 102 5580 5581
mp 423 5582 1112
mp 318 5576 5583
intro 5584
intro 5585
gen 5586
mp 5072 5089 5587
mp 5055 5063 5588
intro 5589
intro 5590
intro 5591
gen 5592
gen 5593
gen 5594
gen 5595
mp 664 5046 5596
intro 5597
+ 470 5
= 5599 364
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 616 5604
imp 5605 89
+ 470 17
= 5607 364
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 460 5612
imp 5613 89
= 665 5109
imp 5615 89
all 5616
imp 5617 89
* 5109 1
+ 5619 112
= 5620 512
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
= 7 5109
imp 5628 89
all 5629
imp 5630 89
+ 5619 5
= 5632 512
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 2636
imp 5627 5640
* 5140 1
+ 5642 17
= 5643 519
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5144 5648
imp 5649 89
= 7 5140
imp 5651 89
all 5652
imp 5653 89
+ 5642 5
= 5655 519
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5654 5660
imp 5661 89
imp 5662 104
imp 5650 5663
all 5664
= 587 690
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 586 5670
imp 5671 89
= 228 690
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 226 5677
imp 5678 89
imp 5679 104
imp 5672 5680
all 5681
all 5682
spec 606 127 1112
spec 5683 241 5684
spec 5665 5 5685
spec 5641 1 5686
+ 5114 5
= 512 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5631 5693
imp 5694 89
imp 5695 5639
* 514 1
+ 5697 5
= 5698 519
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 518 5703
imp 5704 89
imp 528 5705
all 5706
= 690 257
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 246 5712
imp 5713 89
= 248 690
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 246 5719
imp 5720 89
imp 5714 5721
all 5722
all 5723
spec 611 127 1112
spec 5724 112 5725
spec 5707 17 5726
spec 5696 5 5727
mp 469 5728 1112
mp 5614 5687 5729
spec 5696 1 5727
mp 624 5731 1112
mp 5606 5730 5732
intro 5733
intro 5734
gen 5735
gen 5736
gen 5737
gen 5738
gen 5739
mp 631 5598 5740
intro 5741
mp 246 1112 1112
intro 5743
intro 5744
mp 263 1112 5745
intro 5746
dne 5747
mp 246 1112 5748
mp 261 1112 1112
intro 5750
intro 5751
mp 263 1112 5752
intro 5753
dne 5754
spec 5609 1 1112
* 428 5
+ 5757 17
= 5758 1
refl 127
law 5760
subst 773 127 257 1112 5761
= 5758 42
= 470 461
spec 66 242 1112
spec 5764 1 5765
refl 248
law 5767
subst 5763 247 256 5766 5768
subst 5759 257 127 5762 5769
mp 249 5756 5770
intro 5771
mp 5611 1112 5772
intro 5773
gen 5774
mp 260 5755 5775
intro 5776
dne 5777
mp 252 5749 5778
intro 5779
intro 5780
gen 5781
gen 5782
gen 5783
gen 5784
mp 612 5742 5785
intro 5786
imp 573 89
all 5788
+ 568 17
= 569 5790
+ 1 127
= 5792 4875
imp 5793 838
+ 1 364
= 5795 13
imp 5796 3118
all 5797
spec 46 112 1112
spec 5798 17 5799
spec 5794 568 5800
* 563 17
+ 5802 127
= 5803 1
= 512 1
* 563 1
+ 5806 112
+ 5802 112
= 5807 5808
imp 318 2636
imp 121 5810
spec 214 5 1112
spec 5811 1 5812
= 562 925
imp 5814 89
all 5815
imp 5816 89
+ 4573 112
= 5818 512
+ 5806 127
= 5820 512
imp 5821 204
imp 5819 5822
imp 5817 5823
= 1690 1305
imp 5825 89
all 5826
imp 5827 89
+ 3847 127
= 5829 519
* 925 1
+ 5831 364
= 5832 519
imp 5833 204
imp 5830 5834
imp 5828 5835
all 5836
= 1695 1356
imp 5838 89
all 5839
imp 5840 89
+ 3874 364
= 5842 690
* 1305 1
+ 5844 17
= 5845 690
imp 5846 204
imp 5843 5847
imp 5841 5848
all 5849
all 5850
= 562 1411
imp 5852 89
all 5853
imp 5854 89
* 1356 5
+ 5856 112
= 5857 723
* 1356 1
+ 5859 17
= 5860 723
imp 5861 204
imp 5858 5862
imp 5855 5863
all 5864
all 5865
all 5866
= 569 798
= 572 798
imp 5869 204
imp 5868 5870
imp 567 5871
all 5872
all 5873
all 5874
all 5875
spec 581 364 1112
spec 5876 127 5877
spec 5867 17 5878
spec 5851 112 5879
spec 5837 1 5880
spec 5824 5 5881
mp 1368 5882 1112
mp 573 5883 1112
mp 570 5884 1112
mp 108 5813 5885
= 5803 512
= 5807 512
imp 5888 318
imp 5887 5889
imp 1694 5890
+ 3847 364
= 5892 519
+ 5831 127
= 5894 519
imp 5895 204
imp 5893 5896
imp 1699 5897
all 5898
= 1729 1356
imp 5900 89
all 5901
imp 5902 89
+ 3874 512
= 5904 690
imp 5905 5847
imp 5903 5906
all 5907
all 5908
spec 5867 112 5878
spec 5909 17 5910
spec 5899 5 5911
spec 5891 1 5912
mp 567 5913 1112
mp 570 5914 1112
mp 573 5915 1112
mp 204 5886 5916
subst 839 5 1 5917 3263
subst 842 1 5 5918 3225
refl 5790
law 5920
subst 5809 5 1 5919 5921
= 1 5818
refl 572
law 5924
subst 5923 572 364 1112 5925
subst 5805 572 5790 5922 5926
subst 5804 364 5790 5927 1112
mp 5791 5801 5928
mp 2619 1112 5929
intro 5930
gen 5931
mp 5789 1112 5932
intro 5933
dne 5934
mp 37 1112 5935
intro 5936
gen 5937
mp 590 1112 5938
intro 5939
dne 5940
intro 5941
mp 598 1112 1112
intro 5943
intro 5944
mp 600 1112 5945
intro 5946
dne 5947
mp 598 5942 5948
intro 5949
mp 226 1112 1112
intro 5951
intro 5952
mp 600 1112 5953
intro 5954
dne 5955
mp 226 5950 5956
intro 5957
mp 601 5958 1112
intro 5959
mp 591 1112 1112
intro 5961
intro 5962
mp 593 1112 5963
intro 5964
dne 5965
mp 591 5960 5966
intro 5967
mp 586 1112 1112
intro 5969
intro 5970
mp 593 1112 5971
intro 5972
dne 5973
mp 586 5968 5974
intro 5975
mp 594 5976 1112
intro 5977
intro 5978
gen 5979
gen 5980
gen 5981
gen 5982
mp 607 5787 5983
intro 5984
s 5803
+ 5986 1
= 5987 5803
imp 5988 89
all 5989
imp 5990 89
spec 181 569 1112
+ 5818 1
= 5993 5803
imp 5994 89
all 5995
imp 5996 89
= 5987 5818
imp 5998 89
all 5999
imp 6000 89
* 925 112
+ 6002 364
s 6003
+ 6004 1
* 925 17
+ 6006 127
= 6005 6007
imp 6008 89
all 6009
imp 6010 89
+ 6007 1
= 6012 5
imp 6013 89
all 6014
imp 6015 89
= 6005 5
imp 6017 89
all 6018
imp 6019 89
imp 6016 6020
imp 6011 6021
* 1305 127
+ 6023 512
s 6024
+ 6025 1
= 6026 17
imp 6027 89
all 6028
imp 6029 89
= 6026 5
imp 6031 89
all 6032
imp 6033 89
imp 108 6034
imp 6030 6035
all 6036
s 569
spec 125 6038 1112
spec 6037 572 6039
spec 6022 569 6040
+ 5802 563
+ 6042 1
= 6043 5818
imp 6044 89
all 6045
imp 6046 89
= 5987 6042
imp 6048 89
all 6049
imp 6050 89
+ 6002 925
= 6005 6052
imp 6053 89
all 6054
imp 6055 89
+ 6052 1
= 6057 5
imp 6058 89
all 6059
imp 6060 89
imp 6061 6020
imp 6056 6062
+ 568 561
spec 6037 6064 6039
spec 6063 572 6065
+ 5802 561
+ 6067 1
= 6068 6042
imp 6069 89
all 6070
imp 6071 89
= 5987 6067
imp 6073 89
all 6074
imp 6075 89
+ 6002 563
= 6005 6077
imp 6078 89
all 6079
imp 6080 89
+ 6077 1
= 6082 5
imp 6083 89
all 6084
imp 6085 89
imp 6086 6020
imp 6081 6087
+ 568 222
spec 6037 6089 6039
spec 6088 6064 6090
= 6038 6089
= 5986 1
imp 6093 6020
spec 110 6038 1112
spec 6094 6089 6095
= 1 6067
addS 568 112
law 6098
refl 6089
law 6100
subst 6097 6089 6038 6099 6101
mp 6092 6096 6102
mp 6076 6091 6103
+ 5802 1
= 6105 5802
imp 6106 89
all 6107
imp 6108 89
+ 6002 1
= 6110 6002
imp 6111 89
all 6112
imp 6113 89
+ 6002 5
= 6082 6115
imp 6116 89
all 6117
imp 6118 89
imp 2477 6119
imp 6114 6120
+ 6023 1
= 6122 6023
imp 6123 89
all 6124
imp 6125 89
+ 6023 17
+ 6127 1
+ 6023 5
= 6128 6129
imp 6130 89
all 6131
imp 6132 89
imp 108 6133
imp 6126 6134
all 6135
* 1356 364
+ 6137 1
= 6138 112
imp 6139 89
all 6140
imp 6141 89
+ 6137 17
+ 6143 1
= 6144 135
imp 6145 89
all 6146
imp 6147 89
imp 108 6148
imp 6142 6149
all 6150
all 6151
spec 144 568 1112
spec 6152 568 6153
spec 6136 222 6154
spec 6121 561 6155
spec 92 568 1112
mp 6109 6156 6157
mp 567 6158 1112
mp 6072 6104 6159
mp 6051 6066 6160
+ 4573 1
= 6162 5818
imp 6163 89
all 6164
imp 6165 89
= 6043 4573
imp 6167 89
all 6168
imp 6169 89
= 6057 6006
imp 6171 89
all 6172
imp 6173 89
+ 6006 1
= 6175 5
imp 6176 89
all 6177
imp 6178 89
imp 6179 6061
imp 6174 6180
+ 6023 1305
+ 6182 1
= 6183 17
imp 6184 89
all 6185
imp 6186 89
= 6183 5
imp 6188 89
all 6189
imp 6190 89
imp 108 6191
imp 6187 6192
all 6193
spec 125 6064 1112
spec 6194 571 6195
spec 6181 572 6196
* 563 168
+ 6198 1
= 6199 4573
imp 6200 89
all 6201
imp 6202 89
= 6043 6198
imp 6204 89
all 6205
imp 6206 89
* 925 222
= 6057 6208
imp 6209 89
all 6210
imp 6211 89
+ 6208 1
= 6213 5
imp 6214 89
all 6215
imp 6216 89
imp 6217 6061
imp 6212 6218
* 561 6
spec 6194 6220 6195
spec 6219 571 6221
= 6064 6220
= 6042 1
imp 6224 6061
spec 110 6064 1112
spec 6225 6220 6226
= 1 6198
mulS 561 5
law 6229
refl 6220
law 6231
subst 6228 6220 6064 6230 6232
mp 6223 6227 6233
mp 6207 6222 6234
= 1690 563
imp 6236 89
all 6237
imp 6238 89
= 6213 3847
imp 6240 89
all 6241
imp 6242 89
imp 1162 6243
imp 2410 6244
* 1305 17
+ 6246 1
= 6247 3874
imp 6248 89
all 6249
imp 6250 89
imp 108 6251
imp 2414 6252
all 6253
= 3035 112
imp 6255 89
all 6256
imp 6257 89
* 1356 17
+ 6259 1
= 6260 148
imp 6261 89
all 6262
imp 6263 89
imp 108 6264
imp 6258 6265
all 6266
all 6267
spec 157 561 1112
spec 6268 561 6269
spec 6254 6 6270
spec 6245 1 6271
spec 92 561 1112
mp 6239 6272 6273
mp 186 6274 1112
mp 6203 6235 6275
mp 6170 6197 6276
= 572 572
spec 6164 17 1112
mp 6278 6279 5925
intro 6280
mp 6166 6277 6281
mp 6047 6161 6282
mp 6001 6041 6283
= 572 569
= 5818 1
imp 6286 6016
spec 110 572 1112
spec 6287 569 6288
= 1 5803
refl 569
law 6291
subst 6290 569 364 1112 6292
subst 6286 364 569 6293 1112
mp 6285 6289 6294
mp 5997 6284 6295
mp 5991 5992 6296
intro 6297
imp 204 89
spec 559 1 1112
spec 558 5 6300
mp 6299 6301 1112
mp 186 6298 6302
intro 6303
dne 6304
intro 6305
intro 6306
intro 6307
gen 6308
gen 6309
gen 6310
gen 6311
gen 6312
gen 6313
mp 582 5985 6314
intro 6315
imp 842 89
spec 210 1 1112
spec 209 5 6318
imp 326 318
spec 206 5 1112
spec 6320 1 6321
mp 200 6322 1112
mp 204 6319 6323
imp 2636 121
spec 110 5 1112
spec 6325 1 6326
subst 842 1 5 1112 3225
mp 104 6327 6328
mp 108 1112 6329
intro 6330
mp 6317 6324 6331
intro 6332
gen 6333
gen 6334
mp 560 6316 6335
intro 6336
+ 5 256
= 6338 127
spec 5260 256 1112
* 5 428
+ 17 6341
= 6342 1
= 25 42
spec 15 5 1112
spec 6344 256 6345
subst 6343 257 127 5762 6346
mp 6339 6340 6347
intro 6348
mp 5262 1112 6349
intro 6350
gen 6351
mp 260 5755 6352
intro 6353
dne 6354
intro 6355
gen 6356
gen 6357
gen 6358
gen 6359
mp 557 6337 6360
intro 6361
* 6 364
s 6363
* 6364 1
* 5109 17
s 6366
= 6365 6367
imp 6368 89
all 6369
imp 6370 89
imp 879 6371
all 6372
imp 6373 89
all 6374
imp 204 368
imp 283 6376
all 6377
* 6 512
s 6379
* 6380 1
* 957 17
s 6382
= 6381 6383
imp 6384 89
all 6385
imp 6386 89
imp 423 6387
all 6388
imp 6389 89
all 6390
imp 6391 89
imp 6378 6392
imp 359 6393
spec 442 17 1112
spec 6394 5 6395
mp 493 6396 1112
mp 500 6397 1112
+ 5114 112
= 5 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 5618 6404
imp 6405 89
imp 699 4821
imp 683 6407
all 6408
all 6409
imp 6410 89
imp 6406 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
s 5757
* 427 364
+ 6418 17
* 6417 6419
+ 364 6420
= 6421 462
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 460 6426
imp 6427 89
* 5140 112
s 6429
* 5139 519
+ 6431 127
* 6430 6432
+ 519 6433
= 6434 521
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 518 6439
imp 6440 89
imp 528 6441
imp 511 6442
all 6443
all 6444
imp 6445 89
imp 6428 6446
imp 6447 89
s 247
* 241 127
+ 6450 5
* 6449 6451
+ 127 6452
spec 6414 6453 1112
= 25 427
imp 6455 89
all 6456
imp 6457 89
imp 121 4130
spec 175 5 1112
spec 6459 241 6460
= 128 427
imp 6462 89
all 6463
imp 6464 89
= 113 364
imp 6466 89
all 6467
imp 6468 89
imp 2388 121
imp 6469 6470
= 128 17
imp 6472 89
all 6473
imp 6474 89
imp 108 635
imp 6475 6476
all 6477
spec 125 5 1112
spec 6478 112 6479
spec 6471 241 6480
mp 866 6481 1112
* 51 127
+ 6483 1
= 6484 427
imp 6485 89
all 6486
imp 6487 89
= 128 6483
imp 6489 89
all 6490
imp 6491 89
* 51 364
= 2318 6493
imp 6494 89
all 6495
imp 6496 89
+ 6493 1
= 6498 5
imp 6499 89
all 6500
imp 6501 89
imp 6502 2388
imp 6497 6503
= 1719 17
imp 6505 89
all 6506
imp 6507 89
imp 108 4612
imp 6508 6509
all 6510
spec 125 112 1112
spec 6511 1173 6512
spec 6504 241 6513
= 112 1173
imp 3076 2388
spec 110 112 1112
spec 6516 1173 6517
= 1 6483
spec 56 112 1112
refl 1173
law 6521
subst 6519 1173 112 6520 6522
mp 6515 6518 6523
mp 6492 6514 6524
= 128 127
imp 6526 89
all 6527
imp 6528 89
= 216 222
imp 6530 89
all 6531
imp 6532 89
= 216 561
imp 6534 89
all 6535
imp 6536 89
= 6498 568
imp 6538 89
all 6539
imp 6540 89
imp 2388 6541
imp 6537 6542
= 216 563
imp 6544 89
all 6545
imp 6546 89
+ 1113 1
= 6548 4573
imp 6549 89
all 6550
imp 6551 89
imp 108 6552
imp 6547 6553
all 6554
= 6548 148
imp 6556 89
all 6557
imp 6558 89
imp 108 6559
imp 493 6560
all 6561
all 6562
spec 157 51 1112
spec 6563 168 6564
spec 6555 112 6565
spec 6543 112 6566
spec 220 17 1112
mp 6533 6567 6568
spec 92 112 1112
mp 6529 6569 6570
mp 6488 6525 6571
mp 6465 6482 6572
mp 6458 6461 6573
mp 460 1112 6574
* 1 6451
+ 6576 127
* 6577 242
+ 6578 5
= 6453 6579
spec 6423 6577 1112
s 470
* 6582 6419
+ 364 6583
* 1 6419
+ 6585 364
* 6586 428
+ 6587 17
= 6584 6588
s 5619
* 5108 512
+ 6591 5
* 6590 6592
+ 512 6593
* 1 6592
+ 6595 512
* 6596 5109
+ 6597 5
= 6594 6598
all 6599
s 5642
* 5139 17
+ 6602 5
* 6601 6603
+ 17 6604
* 1 6603
+ 6606 17
* 6607 5140
+ 6608 5
= 6605 6609
all 6610
all 6611
spec 455 241 1112
spec 6612 127 6613
spec 6600 5 6614
spec 6589 1 6615
mp 6580 6581 6616
intro 6617
mp 6425 6575 6618
intro 6619
mp 6428 1112 6620
= 5697 6433
imp 6622 89
all 6623
imp 6624 89
* 759 1
= 6626 5
imp 6627 89
all 6628
imp 6629 89
+ 690 5
= 6631 3546
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 3545 6636
imp 6637 89
imp 6630 6638
imp 3553 6639
+ 6591 112
* 6367 6641
= 169 2586
imp 6643 89
all 6644
imp 6645 89
+ 2591 17
= 723 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
* 2586 1
= 6655 5
imp 6656 89
all 6657
imp 6658 89
+ 723 5
= 6660 6647
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6646 6665
imp 6666 89
imp 6659 6667
imp 6654 6668
all 6669
= 169 793
imp 6671 89
all 6672
imp 6673 89
+ 799 17
= 798 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
* 793 1
= 6683 5
imp 6684 89
all 6685
imp 6686 89
+ 798 5
= 6688 6675
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6674 6693
imp 6694 89
imp 6687 6695
imp 6682 6696
all 6697
all 6698
= 1331 462
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 460 6704
imp 6705 89
+ 1331 5
= 6707 462
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 460 6712
imp 6713 89
imp 474 6714
imp 6706 6715
all 6716
all 6717
all 6718
spec 488 512 1112
spec 6719 364 6720
spec 6699 5 6721
spec 6670 1 6722
spec 6640 6642 6723
mp 528 6724 1112
= 5697 6430
imp 6726 89
all 6727
imp 6728 89
* 925 519
s 6730
* 6731 127
s 6732
= 6626 6733
imp 6734 89
all 6735
imp 6736 89
* 6733 5
= 6626 6738
imp 6739 89
all 6740
imp 6741 89
imp 6737 6742
= 6655 17
imp 6744 89
all 6745
imp 6746 89
= 6655 69
imp 6748 89
all 6749
imp 6750 89
imp 6747 6751
all 6752
spec 303 6364 1112
spec 6753 6367 6754
spec 6743 6641 6755
* 6 519
s 6757
* 6758 1
= 6759 6733
imp 6760 89
all 6761
imp 6762 89
imp 1068 6763
spec 6764 5 1112
mp 511 6765 1112
mp 6729 6756 6766
mp 6625 6725 6767
intro 6768
intro 6769
gen 6770
gen 6771
mp 6445 6621 6772
intro 6773
mp 6448 6454 6774
intro 6775
mp 6416 1112 6776
intro 6777
gen 6778
mp 6375 6398 6779
intro 6780
dne 6781
intro 6782
intro 6783
intro 6784
gen 6785
gen 6786
gen 6787
gen 6788
mp 552 6362 6789
intro 6790
mp 460 1112 1112
intro 6792
intro 6793
mp 468 1112 6794
intro 6795
dne 6796
mp 460 1112 6797
mp 466 1112 1112
intro 6799
intro 6800
mp 468 1112 6801
intro 6802
dne 6803
+ 512 17
= 6805 6399
imp 6806 89
all 6807
imp 6808 89
= 5619 17
imp 6810 89
all 6811
+ 519 112
+ 5145 127
= 6813 6814
imp 6815 89
all 6816
imp 6817 89
* 8 5109
+ 6819 112
= 6805 6820
spec 6816 8 1112
* 18 5140
+ 6823 127
= 4875 6824
* 5 5109
+ 6826 112
refl 512
law 6828
subst 808 512 6827 1112 6829
* 17 5140
+ 6831 127
+ 6832 1
= 6833 6824
* 5140 5
= 1 6835
refl 5619
law 6837
subst 6836 5619 17 1112 6838
subst 891 17 5619 6839 1237
+ 6832 6835
= 6841 1
* 127 364
* 1 6843
* 1 364
* 5 6843
* 5 364
+ 6847 112
+ 6846 6848
+ 5 6849
+ 6845 6850
+ 6844 6851
+ 1 6852
= 1 6824
= 6824 1
+ 6846 6847
+ 5 6856
+ 6845 6857
+ 6844 6858
+ 1 6859
+ 6860 112
* 364 512
* 5 6862
* 5 512
* 17 6862
* 17 512
+ 6865 6866
+ 17 6867
+ 6864 6868
+ 6863 6869
+ 5 6870
+ 6871 127
= 6872 1
+ 6859 112
+ 1 6874
+ 6870 127
+ 5 6876
= 6877 8
= 6876 1
+ 6858 112
+ 6844 6880
+ 6869 127
+ 6863 6882
+ 6863 1
= 6883 6884
= 6882 1
+ 6857 112
+ 6845 6887
+ 6868 127
+ 6864 6889
+ 6864 1
= 6890 6891
= 6889 1
+ 6856 112
+ 5 6894
+ 6867 127
+ 17 6896
= 6897 25
+ 6867 1
+ 6866 1
+ 6865 6900
= 6899 6901
* 512 519
* 112 6903
+ 6904 5
+ 6905 1
+ 6904 8
= 6906 6907
all 6908
spec 23 6846 1112
spec 6909 6847 6910
spec 6902 112 6911
refl 6895
law 6913
subst 6898 6894 6849 6912 6914
+ 6868 1
+ 17 6899
= 6916 6917
+ 112 8
= 159 6919
all 6920
spec 23 5 1112
spec 6921 6856 6922
spec 6918 112 6923
subst 6893 6895 6850 6915 6924
refl 6888
law 6926
subst 6892 6887 6850 6925 6927
+ 6869 1
+ 6864 6916
= 6929 6930
* 17 519
+ 6932 5
+ 6933 1
+ 6932 8
= 6934 6935
all 6936
spec 23 6845 1112
spec 6937 6857 6938
spec 6931 112 6939
subst 6886 6888 6851 6928 6940
refl 6881
law 6942
subst 6885 6880 6851 6941 6943
+ 6870 1
+ 6863 6929
= 6945 6946
* 17 6903
+ 6948 5
+ 6949 1
+ 6948 8
= 6950 6951
all 6952
spec 23 6844 1112
spec 6953 6858 6954
spec 6947 112 6955
subst 6879 6881 6852 6944 6956
refl 6875
law 6958
subst 6878 6874 6852 6957 6959
+ 6871 1
+ 5 6945
= 6961 6962
spec 23 1 1112
spec 22 6859 6964
spec 6963 112 6965
subst 6873 6875 6853 6960 6966
= 6824 5792
= 6823 1
+ 6843 364
+ 51 6970
* 13 6971
+ 5 17
+ 6862 512
+ 51 6974
* 6973 6975
= 6976 1
+ 6844 6845
+ 1 6978
+ 6979 6857
+ 6863 6864
+ 5 6981
+ 6982 6868
= 6983 1
+ 6978 6857
+ 1 6985
+ 6981 6868
+ 5 6987
= 6988 8
+ 6981 1
+ 6863 6891
= 6990 6991
spec 6953 6845 6954
spec 6992 6857 6993
refl 6986
law 6995
subst 6989 6985 6859 6994 6996
+ 6982 1
+ 5 6990
= 6998 6999
spec 22 6978 6964
spec 7000 6857 7001
subst 6984 6986 6860 6997 7002
* 1 6971
* 5 6971
+ 7004 7005
* 5 6975
* 17 6975
+ 7007 7008
= 7009 1
+ 6979 7005
+ 6982 7008
= 7012 6998
= 7008 1
* 5 51
* 5 6970
+ 7015 7016
* 17 51
* 17 6974
+ 7018 7019
= 7020 1
+ 5 7016
+ 17 7019
= 7023 25
+ 6862 1
* 17 7025
+ 6865 70
= 7026 7027
* 112 8
+ 148 292
= 7029 7030
all 7031
spec 74 5 1112
spec 7032 6843 7033
spec 7028 364 7034
refl 7022
law 7036
subst 7024 7016 6856 7035 7037
+ 1 7019
= 7020 7039
spec 53 5 1112
refl 7017
law 7042
subst 7040 7015 5 7041 7043
subst 7021 7022 6857 7038 7044
* 17 216
+ 7018 70
= 7046 7047
spec 7032 51 7033
spec 7048 6970 7049
subst 7014 7017 6857 7045 7050
refl 7011
law 7052
subst 7013 7005 6857 7051 7053
+ 1 7008
= 7009 7055
= 7007 1
* 1 6970
+ 52 7058
* 5 6974
+ 7015 7060
= 7061 1
+ 1 7058
+ 5 7060
= 7064 8
* 5 7025
+ 6863 59
= 7066 7067
spec 74 1 1112
spec 73 6843 7069
spec 7068 364 7070
refl 7063
law 7072
subst 7065 7058 6978 7071 7073
+ 1 7060
= 7061 7075
spec 53 1 1112
refl 7059
law 7078
subst 7076 52 1 7077 7079
subst 7062 7063 6979 7074 7080
* 5 216
+ 7015 59
= 7082 7083
spec 73 51 7069
spec 7084 6970 7085
subst 7057 7059 6979 7081 7086
refl 7006
law 7088
subst 7056 7004 6979 7087 7089
subst 7010 7011 6980 7054 7090
* 6973 1
+ 59 70
= 7092 7093
spec 80 1 1112
spec 79 5 7095
spec 7094 6971 7096
subst 6977 7006 6980 7091 7097
subst 6977 6980 6860 7003 7098
* 13 5109
* 6973 5140
= 7101 7092
= 5140 1
+ 6970 51
+ 6974 51
= 7105 1
+ 51 364
+ 6843 7107
+ 6862 216
+ 51 7025
= 7109 7110
+ 6903 8
+ 6903 1
+ 5 7113
= 7112 7114
all 7115
spec 34 6843 1112
spec 7116 51 7117
spec 7111 364 7118
+ 364 51
+ 6843 7120
+ 512 51
+ 6862 7122
= 7123 7025
+ 1 512
= 1719 7125
spec 15 364 1112
spec 7126 51 7127
refl 7121
law 7129
subst 7124 7120 7107 7128 7130
+ 6974 1
+ 6862 1719
= 7132 7133
+ 6903 5
+ 7135 1
= 7136 7112
all 7137
spec 23 6843 1112
spec 7138 364 7139
spec 7134 51 7140
subst 7106 7121 7108 7131 7141
subst 7106 7108 6971 7119 7142
s 6970
= 1 7105
+ 6970 0
s 7146
+ 6974 0
s 7148
= 7149 193
add0 6970
law 7151
refl 7147
law 7153
subst 7150 7146 6970 7152 7154
addS 6970 0
law 7156
subst 7106 7147 7144 7155 7157
refl 7104
law 7159
subst 7145 7104 7144 7158 7160
= 5140 193
= 5139 1
+ 51 127
* 7164 364
* 7107 512
= 7166 1
+ 364 6843
spec 7126 6843 7127
+ 6493 6843
* 51 512
+ 7171 6862
+ 1 6862
= 7172 7173
spec 56 364 1112
refl 7170
law 7176
subst 7174 6493 364 7175 7177
* 7107 1
* 364 1
+ 55 7180
= 7179 7181
+ 51 5
* 7183 1
+ 55 59
= 7184 7185
all 7186
spec 80 51 1112
spec 7187 127 7188
spec 7182 364 7189
subst 7167 7170 7168 7178 7190
subst 7167 7168 6970 7169 7191
* 1 512
= 5139 7193
= 563 1
+ 127 51
= 2318 5795
spec 15 127 1112
spec 7197 51 7198
= 1 7120
= 7120 1
+ 127 0
s 7202
+ 364 0
s 7204
= 7205 193
add0 127
law 7207
refl 7203
law 7209
subst 7206 7202 127 7208 7210
addS 127 0
law 7212
subst 7201 7203 561 7211 7213
refl 7196
law 7215
subst 7200 7196 561 7214 7216
subst 7195 7196 7164 7199 7217
refl 5108
law 7219
subst 7194 561 7164 7218 7220
subst 7163 7165 6970 7192 7221
refl 5109
law 7223
subst 7162 5108 6970 7222 7224
subst 7103 7144 7104 7161 7225
subst 7103 7104 6971 7143 7226
refl 7100
law 7228
subst 7102 5109 6971 7227 7229
= 6823 5145
spec 6344 1 6345
refl 6819
law 7233
subst 7231 8 13 7232 7234
subst 6969 7100 6972 7230 7235
subst 6969 6972 6860 7099 7236
refl 6820
law 7238
subst 6968 6819 6860 7237 7239
subst 6855 6861 6853 6967 7240
subst 6854 6820 6853 7241 7239
+ 6850 6979
+ 6866 127
+ 6865 7244
+ 17 7245
+ 7246 6982
= 7247 1
+ 6845 6849
+ 6844 7249
+ 1 7250
+ 5 7251
+ 6864 7245
+ 6863 7253
+ 5 7254
+ 17 7255
= 7256 1
+ 5 7250
+ 1 7258
+ 17 7254
+ 5 7260
= 7261 8
= 7260 1
+ 5 7249
+ 6844 7264
+ 17 7253
+ 6863 7266
= 7267 6884
+ 17 6891
+ 6864 25
= 7269 7270
+ 5 113
= 6919 7272
all 7273
spec 34 5 1112
spec 7274 6845 7275
spec 7271 6849 7276
refl 7265
law 7278
subst 7268 7264 6851 7277 7279
+ 17 6884
+ 6863 25
= 7281 7282
spec 7274 6844 7275
spec 7283 7249 7284
subst 7263 7265 6852 7280 7285
refl 7259
law 7287
subst 7262 7258 6852 7286 7288
spec 7274 1 7275
spec 32 7250 7290
subst 7257 7259 6853 7289 7291
+ 6849 6979
+ 5 7293
+ 7245 6982
+ 17 7295
= 7296 25
= 7295 1
+ 6845 6848
+ 6844 7299
+ 1 7300
+ 6846 7301
+ 6864 7244
+ 6863 7303
+ 5 7304
+ 6865 7305
= 7306 1
+ 6846 7300
+ 1 7308
+ 6865 7304
+ 5 7310
= 7311 8
= 7310 1
+ 6846 7299
+ 6844 7314
+ 6865 7303
+ 6863 7316
= 7317 6884
+ 6865 6891
+ 6865 1
+ 6864 7320
= 7319 7321
+ 6904 1
+ 5 7323
= 6907 7324
all 7325
spec 34 6846 1112
spec 7326 6845 7327
spec 7322 6848 7328
refl 7315
law 7330
subst 7318 7314 7249 7329 7331
+ 6865 6884
+ 6863 7320
= 7333 7334
spec 7326 6844 7327
spec 7335 7299 7336
subst 7313 7315 7250 7332 7337
refl 7309
law 7339
subst 7312 7308 7250 7338 7340
+ 6865 8
+ 5 7320
= 7342 7343
spec 7326 1 7327
spec 7344 7300 7345
subst 7307 7309 7251 7341 7346
+ 6848 6979
+ 6846 7348
+ 7244 6982
+ 6865 7350
= 7351 7320
= 7350 1
+ 6845 112
+ 6844 7354
+ 1 7355
+ 6847 7356
+ 6864 127
+ 6863 7358
+ 5 7359
+ 6866 7360
= 7361 1
+ 6847 7355
+ 1 7363
+ 6866 7359
+ 5 7365
= 7366 8
= 7365 1
+ 6847 7354
+ 6844 7369
+ 6866 7358
+ 6863 7371
= 7372 6884
+ 6866 6891
+ 6864 6900
= 7374 7375
* 112 519
+ 7377 8
+ 7377 1
+ 5 7379
= 7378 7380
all 7381
spec 34 6847 1112
spec 7382 6845 7383
spec 7376 112 7384
refl 7370
law 7386
subst 7373 7369 7299 7385 7387
+ 6866 6884
+ 6863 6900
= 7389 7390
spec 7382 6844 7383
spec 7391 7354 7392
subst 7368 7370 7300 7388 7393
refl 7364
law 7395
subst 7367 7363 7300 7394 7396
+ 6866 8
+ 5 6900
= 7398 7399
spec 7382 1 7383
spec 7400 7355 7401
subst 7362 7364 7301 7397 7402
+ 112 6979
+ 6847 7404
+ 127 6982
+ 6866 7406
= 7407 6900
= 7406 1
+ 112 6978
+ 1 7410
+ 127 6981
+ 5 7412
= 7413 8
= 7412 1
+ 112 6845
+ 6844 7416
+ 127 6864
+ 6863 7418
= 7419 6884
= 128 5792
spec 15 112 1112
spec 7421 6845 7422
refl 7417
law 7424
subst 7420 7416 7354 7423 7425
+ 127 6884
+ 6863 128
= 7427 7428
+ 364 8
+ 5 2318
= 7430 7431
all 7432
spec 34 112 1112
spec 7433 6844 7434
spec 7429 6845 7435
subst 7415 7417 7355 7426 7436
refl 7411
law 7438
subst 7414 7410 7355 7437 7439
+ 127 8
+ 5 128
= 7441 7442
spec 7433 1 7434
spec 7443 6978 7444
subst 7409 7411 7356 7440 7445
refl 7405
law 7447
subst 7408 7404 7356 7446 7448
+ 7244 1
+ 6866 128
= 7450 7451
+ 7377 5
+ 7453 1
= 7454 7378
all 7455
spec 23 6847 1112
spec 7456 112 7457
spec 7452 6979 7458
subst 7353 7405 7357 7449 7459
subst 7353 7357 7301 7403 7460
refl 7349
law 7462
subst 7352 7348 7301 7461 7463
+ 7245 1
+ 6865 7450
= 7465 7466
spec 6909 6848 6910
spec 7467 6979 7468
subst 7298 7349 7302 7464 7469
subst 7298 7302 7251 7347 7470
refl 7294
law 7472
subst 7297 7293 7251 7471 7473
+ 7246 1
+ 17 7465
= 7475 7476
spec 6921 6849 6922
spec 7477 6979 7478
subst 7248 7294 7252 7474 7479
subst 7248 7252 6853 7292 7480
+ 6850 5619
+ 7246 6835
= 7483 7475
= 6835 1
* 6971 1
* 6975 5
= 7487 1
* 6970 1
+ 55 7489
* 51 5
* 6974 5
+ 7491 7492
= 7493 1
+ 1 7489
+ 5 7492
= 7496 8
= 7492 1
* 6843 1
+ 7499 7180
* 6862 5
* 512 5
+ 7501 7502
= 7503 1
+ 6844 7180
+ 6863 7502
= 7506 6884
* 512 1
= 7508 7193
spec 66 364 1112
spec 7509 1 7510
refl 7505
law 7512
subst 7507 7180 6845 7511 7513
+ 1 7502
= 7503 7515
= 7501 1
* 127 6845
* 364 6864
= 7519 1
* 1 127
* 7521 364
* 6847 1
* 5 7180
= 7523 7524
spec 86 1 1112
spec 85 127 7526
spec 7525 364 7527
* 127 1
* 7529 364
* 364 5
* 7531 512
= 7532 7193
= 7180 6845
spec 66 127 1112
spec 7534 1 7535
refl 7530
law 7537
subst 7533 7529 7521 7536 7538
= 1 7532
* 7531 1
* 364 59
= 7541 7542
* 7502 1
* 512 59
= 7544 7545
all 7546
spec 86 127 1112
spec 7547 1 7548
spec 7543 364 7549
subst 7540 7530 7518 7550 7538
subst 7520 7530 7522 7539 7551
subst 7520 7522 6844 7528 7552
* 127 7180
* 364 7502
= 7555 7180
refl 7554
law 7557
subst 7556 7180 6845 7511 7558
* 6862 1
* 364 7508
= 7560 7561
spec 7547 364 7548
spec 7562 1 7563
subst 7517 7554 7518 7559 7564
subst 7517 7518 6844 7553 7565
refl 7500
law 7567
subst 7516 7499 6844 7566 7568
subst 7504 7505 6978 7514 7569
* 6974 1
+ 7560 7508
= 7571 7572
* 7135 1
* 6903 1
+ 7575 59
= 7574 7576
all 7577
spec 80 6843 1112
spec 7578 364 7579
spec 7573 1 7580
subst 7498 7500 6978 7570 7581
refl 7495
law 7583
subst 7497 7489 6978 7582 7584
+ 1 7492
= 7493 7586
spec 56 1 1112
refl 7490
law 7589
subst 7587 55 1 7588 7590
subst 7494 7495 6979 7585 7591
* 6975 1
+ 55 7571
= 7593 7594
spec 7187 6970 7188
spec 7595 1 7596
subst 7488 7490 6979 7592 7597
= 6835 64
subst 7599 5109 6971 7227 6838
subst 7485 7486 6979 7598 7600
refl 7482
law 7602
subst 7484 5619 6979 7601 7603
+ 1 6835
= 6841 7605
= 6832 1
= 6832 5792
= 6831 1
= 6831 70
refl 6826
law 7611
subst 7610 5109 6971 7227 7612
subst 7609 7005 6857 7051 7613
refl 6827
law 7615
subst 7608 6826 6857 7614 7616
subst 7607 6887 6850 6925 7617
+ 6827 5619
refl 7619
law 7620
subst 7606 6827 6850 7618 7621
subst 6842 7482 7243 7604 7622
subst 6842 7243 6853 7481 7623
subst 6842 6853 6820 7242 7624
subst 6834 5619 17 6840 7625
subst 6825 6827 512 6830 7626
mp 6821 6822 7627
intro 7628
mp 6818 1112 7629
intro 7630
gen 7631
mp 6812 1112 7632
intro 7633
dne 7634
mp 6809 1112 7635
intro 7636
gen 7637
mp 465 6804 7638
intro 7639
dne 7640
mp 479 6798 7641
intro 7642
intro 7643
intro 7644
gen 7645
gen 7646
gen 7647
gen 7648
gen 7649
mp 489 6791 7650
intro 7651
* 127 112
+ 7653 17
* 666 7654
+ 112 7655
= 7656 1
* 5 112
* 1 7658
* 17 112
* 1 7660
* 112 112
* 17 7662
* 1 7663
+ 17 7660
+ 5 7665
+ 7664 7666
+ 7661 7667
+ 7659 7668
+ 64 7669
* 5 7654
+ 7671 112
* 7672 561
+ 7673 17
= 1 7674
= 7674 1
+ 7664 7665
+ 7661 7677
+ 7659 7678
+ 64 7679
+ 7680 5
* 5 17
* 17 127
* 5 7683
* 112 127
* 5 7685
* 127 127
* 112 7687
* 5 7688
+ 112 7685
+ 7689 7690
+ 7686 7691
+ 7684 7692
+ 7682 7693
+ 7694 17
= 7695 1
+ 7679 5
+ 64 7697
+ 7693 17
+ 7682 7699
+ 7682 1
= 7700 7701
= 7699 1
+ 7678 5
+ 7659 7704
+ 7692 17
+ 7684 7706
+ 7684 1
= 7707 7708
= 7706 1
+ 7677 5
+ 7661 7711
+ 7691 17
+ 7686 7713
+ 7686 1
= 7714 7715
= 7713 1
+ 7665 5
+ 7664 7718
+ 7690 17
+ 7689 7720
+ 7689 1
= 7721 7722
= 7720 1
+ 5 7660
+ 17 7725
+ 112 25
+ 17 113
= 7727 7728
all 7443
spec 34 17 1112
spec 7730 5 7731
spec 7729 7660 7732
+ 7660 5
+ 17 7734
+ 7685 17
+ 112 7736
= 7737 113
+ 7685 1
+ 1 7685
= 7739 7740
spec 15 7660 1112
spec 7741 5 7742
refl 7735
law 7744
subst 7738 7734 7725 7743 7745
+ 7690 1
+ 112 7739
= 7747 7748
+ 4680 1
= 7750 7441
all 7751
spec 23 17 1112
spec 7752 7660 7753
spec 7749 5 7754
subst 7724 7735 7726 7746 7755
subst 7724 7726 7666 7733 7756
refl 7719
law 7758
subst 7723 7718 7666 7757 7759
+ 7691 1
+ 7689 7747
= 7761 7762
* 364 364
* 127 7764
* 17 7765
+ 7766 5
+ 7767 1
+ 7766 8
= 7768 7769
all 7770
spec 23 7664 1112
spec 7771 7665 7772
spec 7763 5 7773
subst 7717 7719 7667 7760 7774
refl 7712
law 7776
subst 7716 7711 7667 7775 7777
+ 7692 1
+ 7686 7761
= 7779 7780
* 17 6843
+ 7782 5
+ 7783 1
+ 7782 8
= 7784 7785
all 7786
spec 23 7661 1112
spec 7787 7677 7788
spec 7781 5 7789
subst 7710 7712 7668 7778 7790
refl 7705
law 7792
subst 7709 7704 7668 7791 7793
+ 7693 1
+ 7684 7779
= 7795 7796
* 112 364
* 17 7798
+ 7799 5
+ 7800 1
+ 7799 8
= 7801 7802
all 7803
spec 23 7659 1112
spec 7804 7678 7805
spec 7797 5 7806
subst 7703 7705 7669 7794 7807
refl 7698
law 7809
subst 7702 7697 7669 7808 7810
+ 7694 1
+ 7682 7795
= 7812 7813
+ 7734 1
+ 7660 8
= 7815 7816
all 7817
spec 23 64 1112
spec 7818 7679 7819
spec 7814 5 7820
subst 7696 7698 7670 7811 7821
= 7674 42
= 7673 1
+ 7661 17
+ 64 7825
+ 51 112
* 7826 7827
+ 7686 112
+ 7682 7829
* 7830 7164
= 7831 1
+ 64 7659
+ 7833 7678
+ 7682 7684
+ 7835 1
+ 7682 7708
= 7836 7837
spec 7818 7659 7819
spec 7838 7678 7839
* 64 7827
* 7825 7827
+ 7841 7842
* 7682 7164
* 7829 7164
+ 7844 7845
= 7846 1
+ 7833 7842
+ 7835 7845
= 7849 7836
= 7845 1
+ 7661 7664
+ 7852 7665
+ 7686 7689
+ 7854 1
+ 7686 7722
= 7855 7856
spec 7787 7664 7788
spec 7857 7665 7858
* 7661 7827
* 17 7827
+ 7860 7861
* 7686 7164
* 112 7164
+ 7863 7864
= 7865 1
+ 7852 7861
+ 7854 7864
= 7868 7855
= 7864 1
+ 7018 7660
* 112 51
+ 7872 7685
= 7873 7740
spec 53 17 1112
refl 7871
law 7876
subst 7874 7018 17 7875 7877
* 112 216
+ 7872 292
= 7879 7880
* 127 8
* 127 5
+ 7883 7529
= 7882 7884
all 7885
spec 74 17 1112
spec 7886 51 7887
spec 7881 112 7888
subst 7870 7871 7665 7878 7889
refl 7867
law 7891
subst 7869 7861 7665 7890 7892
+ 1 7864
= 7865 7894
= 7863 1
* 7661 51
* 7661 112
+ 7897 7898
* 7686 51
* 7686 127
+ 7900 7901
= 7902 1
+ 7661 7898
+ 7686 7901
= 7905 7715
= 7901 1
* 7660 112
* 1 7908
* 7685 127
* 5 7910
= 7911 59
* 7685 1
* 112 7529
= 7913 7914
* 7883 1
* 127 59
= 7916 7917
all 7918
spec 86 17 1112
spec 7919 112 7920
spec 7915 112 7921
refl 7909
law 7923
subst 7912 7908 7663 7922 7924
* 7686 1
* 5 7913
= 7926 7927
spec 85 7660 7526
spec 7928 112 7929
subst 7907 7909 7664 7925 7930
refl 7904
law 7932
subst 7906 7898 7664 7931 7933
+ 1 7901
= 7902 7935
spec 53 7661 1112
refl 7899
law 7938
subst 7936 7897 7661 7937 7939
subst 7903 7904 7852 7934 7940
* 7686 216
+ 7900 7926
= 7942 7943
* 7782 8
* 7782 5
* 7782 1
+ 7946 7947
= 7945 7948
all 7949
spec 74 7661 1112
spec 7950 51 7951
spec 7944 112 7952
subst 7896 7899 7852 7941 7953
refl 7862
law 7955
subst 7895 7860 7852 7954 7956
subst 7866 7867 7853 7893 7957
* 7829 1
+ 7926 292
= 7959 7960
* 7783 1
+ 7947 59
= 7962 7963
all 7964
spec 80 7661 1112
spec 7965 17 7966
spec 7961 7827 7967
subst 7851 7862 7853 7958 7968
subst 7851 7853 7678 7859 7969
refl 7848
law 7971
subst 7850 7842 7678 7970 7972
+ 1 7845
= 7846 7974
= 7844 1
* 64 51
* 64 112
+ 7977 7978
* 7682 51
* 7682 127
+ 7980 7981
= 7982 1
+ 64 7978
+ 7682 7981
= 7985 7701
* 7682 1
* 5 70
= 7987 7988
spec 85 5 7526
spec 7989 112 7990
refl 7984
law 7992
subst 7986 7978 7659 7991 7993
+ 1 7981
= 7982 7995
spec 53 64 1112
refl 7979
law 7998
subst 7996 7977 64 7997 7999
subst 7983 7984 7833 7994 8000
* 7682 216
+ 7980 7987
= 8002 8003
* 7660 8
* 7660 5
* 7660 1
+ 8006 8007
= 8005 8008
all 8009
spec 74 64 1112
spec 8010 51 8011
spec 8004 112 8012
subst 7976 7979 7833 8001 8013
refl 7843
law 8015
subst 7975 7841 7833 8014 8016
subst 7847 7848 7834 7973 8017
* 7830 1
+ 7987 7959
= 8019 8020
* 7734 1
+ 8007 59
= 8022 8023
all 8024
spec 80 64 1112
spec 8025 7825 8026
spec 8021 7827 8027
subst 7832 7843 7834 8018 8028
subst 7832 7834 7680 7840 8029
* 7826 222
* 7830 561
= 8032 8019
= 561 1
+ 112 51
spec 7421 51 7422
= 1 7196
= 7196 1
+ 112 0
s 8039
= 7203 193
add0 112
law 8042
refl 8040
law 8044
subst 8041 8039 112 8043 8045
addS 112 0
law 8047
subst 8038 8040 222 8046 8048
refl 8035
law 8050
subst 8037 8035 222 8049 8051
subst 8034 8035 7827 8036 8052
refl 8031
law 8054
subst 8033 222 7827 8053 8055
* 1 561
= 7673 8057
= 7672 1
+ 64 7661
+ 8060 17
+ 7682 7686
+ 8062 1
+ 7682 7715
= 8063 8064
spec 7818 7661 7819
spec 8065 17 8066
= 7672 4875
= 7671 1
* 1 7725
* 5 25
+ 7682 59
= 8071 8072
spec 73 5 7069
spec 8073 7660 8074
= 7671 59
= 7654 1
= 7654 42
= 7529 7521
spec 66 112 1112
spec 8079 17 8080
refl 445
law 8082
subst 8078 348 7660 8081 8083
subst 8077 7734 7725 7743 8084
refl 448
law 8086
subst 8076 445 7725 8085 8087
subst 8069 8070 8060 8075 8088
refl 449
law 8090
subst 8068 448 8060 8089 8091
subst 8059 8061 7826 8067 8092
refl 450
law 8094
subst 8058 449 7826 8093 8095
subst 7824 8031 7828 8056 8096
subst 7824 7828 7680 8030 8097
refl 451
law 8099
subst 7823 450 7680 8098 8100
subst 7676 7681 7670 7822 8101
subst 7675 451 7670 8102 8100
+ 7664 7725
+ 7661 8104
+ 7659 8105
+ 64 8106
+ 17 8107
+ 17 7685
+ 7689 8109
+ 7686 8110
+ 7684 8111
+ 7682 8112
+ 112 8113
= 8114 1
+ 17 8106
+ 64 8116
+ 112 8112
+ 7682 8118
= 8119 7701
= 8118 1
+ 17 8105
+ 7659 8122
+ 112 8111
+ 7684 8124
= 8125 7708
= 8124 1
+ 17 8104
+ 7661 8128
+ 112 8110
+ 7686 8130
= 8131 7715
= 8130 1
+ 7664 7726
+ 112 8109
+ 7689 8135
= 8136 7722
refl 8134
law 8138
subst 8137 7726 7666 7733 8139
+ 112 7722
+ 7689 113
= 8141 8142
spec 7730 7664 7731
spec 8143 7725 8144
subst 8133 8134 7667 8140 8145
refl 8129
law 8147
subst 8132 8128 7667 8146 8148
+ 112 7715
+ 7686 113
= 8150 8151
spec 7730 7661 7731
spec 8152 8104 8153
subst 8127 8129 7668 8149 8154
refl 8123
law 8156
subst 8126 8122 7668 8155 8157
+ 112 7708
+ 7684 113
= 8159 8160
spec 7730 7659 7731
spec 8161 8105 8162
subst 8121 8123 7669 8158 8163
refl 8117
law 8165
subst 8120 8116 7669 8164 8166
+ 112 7701
+ 7682 113
= 8168 8169
spec 7730 64 7731
spec 8170 8106 8171
subst 8115 8117 7670 8167 8172
= 7656 113
= 7655 1
* 1 112
+ 1 8176
+ 51 8177
* 8178 7725
* 5 127
+ 5 8180
+ 51 8181
* 8182 8109
= 8183 1
+ 7659 7852
+ 64 8185
+ 7725 8186
+ 7684 7854
+ 7682 8188
+ 8109 8189
= 8190 1
+ 7664 7660
+ 7661 8192
+ 7659 8193
+ 64 8194
+ 5 8195
+ 7689 7685
+ 7686 8197
+ 7684 8198
+ 7682 8199
+ 17 8200
= 8201 1
+ 5 8194
+ 64 8203
+ 17 8199
+ 7682 8205
= 8206 7701
= 8205 1
+ 5 8193
+ 7659 8209
+ 17 8198
+ 7684 8211
= 8212 7708
= 8211 1
+ 5 8192
+ 7661 8215
+ 17 8197
+ 7686 8217
= 8218 7715
+ 17 7722
+ 7689 25
= 8220 8221
spec 7274 7664 7275
spec 8222 7660 8223
refl 8216
law 8225
subst 8219 8215 8104 8224 8226
+ 17 7715
+ 7686 25
= 8228 8229
spec 7274 7661 7275
spec 8230 8192 8231
subst 8214 8216 8105 8227 8232
refl 8210
law 8234
subst 8213 8209 8105 8233 8235
+ 17 7708
+ 7684 25
= 8237 8238
spec 7274 7659 7275
spec 8239 8193 8240
subst 8208 8210 8106 8236 8241
refl 8204
law 8243
subst 8207 8203 8106 8242 8244
+ 17 7701
+ 7682 25
= 8246 8247
spec 7274 64 7275
spec 8248 8194 8249
subst 8202 8204 8107 8245 8250
+ 7660 8186
+ 5 8252
+ 7685 8189
+ 17 8254
= 8255 25
= 8254 1
+ 7660 8185
+ 64 8258
+ 7685 8188
+ 7682 8260
= 8261 7701
= 8260 1
+ 7660 7852
+ 7659 8264
+ 7685 7854
+ 7684 8266
= 8267 7708
= 8266 1
+ 7660 7664
+ 7661 8270
+ 7685 7689
+ 7686 8272
= 8273 7715
spec 7741 7664 7742
refl 8271
law 8276
subst 8274 8270 8192 8275 8277
+ 7685 7715
+ 7686 7739
= 8279 8280
+ 6843 8
+ 6843 1
+ 5 8283
= 8282 8284
all 8285
spec 34 7660 1112
spec 8286 7661 8287
spec 8281 7664 8288
subst 8269 8271 8193 8278 8289
refl 8265
law 8291
subst 8268 8264 8193 8290 8292
+ 7685 7708
+ 7684 7739
= 8294 8295
spec 8286 7659 8287
spec 8296 7852 8297
subst 8263 8265 8194 8293 8298
refl 8259
law 8300
subst 8262 8258 8194 8299 8301
+ 7685 7701
+ 7682 7739
= 8303 8304
spec 8286 64 8287
spec 8305 8185 8306
subst 8257 8259 8195 8302 8307
refl 8253
law 8309
subst 8256 8252 8195 8308 8310
+ 8109 1
+ 17 7739
= 8312 8313
spec 6921 7660 6922
spec 8314 8186 8315
subst 8191 8253 8196 8311 8316
subst 8191 8196 8107 8251 8317
* 51 7725
* 8177 7725
+ 8319 8320
* 51 8109
* 8181 8109
+ 8322 8323
= 8324 1
+ 7725 8320
+ 8109 8323
= 8327 8312
= 8323 1
+ 7659 7664
+ 8060 8330
+ 7684 7689
+ 8062 8332
= 8333 1
+ 7661 8330
+ 64 8335
+ 7686 8332
+ 7682 8337
= 8338 7701
+ 7686 7708
+ 7684 7715
= 8340 8341
+ 7782 1
+ 5 8343
= 7785 8344
all 8345
spec 34 7661 1112
spec 8346 7659 8347
spec 8342 7664 8348
refl 8336
law 8350
subst 8339 8335 8185 8349 8351
spec 8065 8330 8066
subst 8334 8336 8186 8352 8353
* 8176 7725
+ 8070 8355
* 5 8109
* 8180 8109
+ 8357 8358
= 8359 1
+ 8060 8355
+ 8062 8358
= 8362 8063
= 8358 1
* 8176 5
* 8176 7660
+ 8365 8366
* 8180 17
* 8180 7685
+ 8368 8369
= 8370 1
+ 7659 8366
+ 7684 8369
= 8373 7708
= 8369 1
* 112 7660
* 1 8376
* 127 7685
* 5 8378
= 8379 59
= 8378 1
* 348 112
* 7653 127
= 8383 7521
refl 8382
law 8385
subst 8384 348 7660 8081 8386
= 1 8383
* 7653 1
* 127 292
= 8389 8390
all 7543
spec 86 112 1112
spec 8392 17 8393
spec 8391 112 8394
subst 8388 8382 8376 8395 8386
subst 8381 8382 7908 8387 8396
subst 8381 7908 7663 7922 8397
refl 8377
law 8399
subst 8380 8376 7663 8398 8400
* 8180 1
* 5 7529
= 8402 8403
spec 85 112 7526
spec 8404 7660 8405
subst 8375 8377 7664 8401 8406
refl 8372
law 8408
subst 8374 8366 7664 8407 8409
+ 1 8369
= 8370 8411
= 8368 1
* 1 148
* 5 146
= 8415 59
spec 8079 5 8080
refl 8414
law 8418
subst 8416 148 7658 8417 8419
spec 8404 5 8405
subst 8413 8414 7659 8420 8421
refl 8367
law 8423
subst 8412 8365 7659 8422 8424
subst 8371 8372 8330 8410 8425
* 8180 25
+ 8368 8402
= 8427 8428
* 17 364
* 8430 8
* 8430 5
* 8430 1
+ 8432 8433
= 8431 8434
all 8435
spec 74 8176 1112
spec 8436 5 8437
spec 8429 7660 8438
subst 8364 8367 8330 8426 8439
refl 8361
law 8441
subst 8363 8355 8330 8440 8442
+ 1 8358
= 8359 8444
refl 8356
law 8446
subst 8445 8070 8060 8075 8447
subst 8360 8361 8331 8443 8448
* 8181 1
+ 59 8402
= 8450 8451
spec 79 8176 7095
spec 8452 7725 8453
subst 8329 8356 8331 8449 8454
subst 8329 8331 8186 8354 8455
refl 8326
law 8457
subst 8328 8320 8186 8456 8458
+ 1 8323
= 8324 8460
= 8322 1
* 51 7660
+ 7491 8463
* 51 7685
+ 1113 8465
= 8466 1
+ 5 8463
+ 17 8465
= 8469 25
spec 56 7660 1112
refl 8468
law 8472
subst 8470 8463 7660 8471 8473
+ 1 8465
= 8466 8475
spec 56 5 1112
refl 8464
law 8478
subst 8476 7491 5 8477 8479
subst 8467 8468 7725 8474 8480
* 51 25
+ 1113 55
= 8482 8483
* 51 8
+ 7491 55
= 8485 8486
all 8487
spec 74 51 1112
spec 8488 5 8489
spec 8484 7660 8490
subst 8462 8464 7725 8481 8491
refl 8321
law 8493
subst 8461 8319 7725 8492 8494
subst 8325 8326 8187 8459 8495
* 8182 1
+ 55 8450
= 8497 8498
spec 7187 8177 7188
spec 8499 7725 8500
subst 8184 8321 8187 8496 8501
subst 8184 8187 8107 8318 8502
* 8178 445
* 8182 7654
= 8505 8497
refl 8504
law 8507
subst 8506 445 7725 8085 8508
* 1 7654
= 7655 8510
= 666 1
+ 8177 51
+ 8181 51
= 8514 1
+ 51 8176
+ 1 8516
+ 5 216
+ 51 8
= 8518 8519
spec 34 1 1112
spec 33 51 8521
spec 8520 8176 8522
+ 8176 51
+ 1 8524
+ 8180 51
+ 5 8526
= 8527 8
+ 8180 1
+ 1 8180
= 8529 8530
spec 15 8176 1112
spec 8531 51 8532
refl 8525
law 8534
subst 8528 8524 8516 8533 8535
+ 8181 1
+ 5 8529
= 8537 8538
spec 22 8176 6964
spec 8539 51 8540
subst 8515 8525 8517 8536 8541
subst 8515 8517 8178 8523 8542
s 8177
= 1 8514
+ 8177 0
s 8546
+ 8181 0
s 8548
= 8549 193
add0 8177
law 8551
refl 8547
law 8553
subst 8550 8546 8177 8552 8554
addS 8177 0
law 8556
subst 8515 8547 8544 8555 8557
refl 8513
law 8559
subst 8545 8513 8544 8558 8560
= 666 193
= 568 1
* 7827 1
* 7164 5
= 8565 1
+ 55 292
+ 7491 7883
= 8568 1
+ 1 292
+ 5 7883
= 8571 8
spec 8079 1 8080
refl 8570
law 8574
subst 8572 292 8176 8573 8575
+ 1 7883
= 8568 8577
refl 8567
law 8579
subst 8578 55 1 7588 8580
subst 8569 8570 8177 8576 8581
* 7164 1
+ 55 7529
= 8583 8584
spec 7187 112 7188
spec 8585 1 8586
subst 8566 8567 8177 8582 8587
= 568 64
refl 227
law 8590
subst 8589 222 7827 8053 8591
subst 8563 8564 8177 8588 8592
refl 444
law 8594
subst 8562 227 8177 8593 8595
subst 8512 8544 8513 8561 8596
subst 8512 8513 8178 8543 8597
refl 446
law 8599
subst 8511 444 8178 8598 8600
subst 8175 8504 8179 8509 8601
subst 8175 8179 8107 8503 8602
refl 447
law 8604
subst 8174 446 8107 8603 8605
subst 7657 8108 7670 8173 8606
subst 7657 7670 451 8103 8607
gen 8608
gen 8609
gen 8610
gen 8611
mp 456 7652 8612
intro 8613
imp 423 6371
all 8615
imp 8616 89
all 8617
imp 8618 89
imp 204 8619
all 8620
spec 8620 1 1112
spec 92 1 1112
mp 92 8622 8623
intro 8624
imp 226 6371
all 8626
imp 8627 89
all 8628
imp 8629 89
imp 379 8630
imp 8620 8631
all 8632
imp 1095 434
all 8634
imp 8635 89
all 8636
imp 8637 89
imp 97 8638
ind 8620
* 6 112
s 8641
* 8642 1
* 242 0
s 8644
= 8643 8645
imp 8646 89
all 8647
imp 8648 89
imp 1095 8649
all 8650
spec 8636 0 1112
mp 1095 1168 1112
mp 97 8653 1219
mp 180 1148 8654
intro 8655
dne 8656
intro 8657
gen 8658
mp 8651 8652 8659
intro 8660
intro 8661
mp 8639 8640 8662
spec 5578 5 5579
mp 102 8664 5581
mp 379 8665 1112
mp 204 1112 8666
* 5140 17
s 8668
= 6381 8669
imp 8670 89
all 8671
imp 8672 89
imp 920 8673
all 8674
imp 8675 89
all 8676
imp 8677 89
* 384 5
= 8679 6590
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
= 113 112
imp 8686 89
all 8687
imp 8688 89
* 514 5
= 8690 6601
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 879 8697
imp 6529 8698
imp 5138 8699
imp 1172 8700
imp 4762 5188
imp 283 8702
all 8703
* 685 5
s 6626
= 8705 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 379 8713
imp 5262 8714
imp 8704 8715
imp 5184 8716
all 8717
= 216 519
imp 8719 89
all 8720
imp 8721 89
= 59 690
imp 8723 89
all 8724
imp 8725 89
imp 363 8726
imp 283 8727
all 8728
* 718 5
* 1567 1
s 8731
= 8730 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 379 8739
imp 375 8740
imp 8729 8741
imp 8722 8742
all 8743
all 8744
spec 400 112 1112
spec 8745 17 8746
spec 8718 17 8747
spec 8701 5 8748
mp 359 8749 1112
mp 371 8750 1112
spec 92 17 1112
mp 8689 8751 8752
mp 740 8753 1112
* 6731 17
s 8755
= 6759 8756
imp 8757 89
all 8758
imp 8759 89
imp 2445 8760
all 8761
imp 8762 89
all 8763
imp 8764 89
* 5381 1
* 5409 17
s 8767
= 8766 8768
imp 8769 89
all 8770
imp 8771 89
imp 1044 8772
all 8773
imp 8774 89
all 8775
imp 8776 89
* 127 8756
+ 8778 17
* 6731 8779
s 8780
= 6759 8781
imp 8782 89
all 8783
imp 8784 89
imp 2445 8785
all 8786
* 17 6590
+ 8788 1
spec 8775 8789 1112
* 718 1
= 8791 5
imp 8792 89
all 8793
imp 8794 89
s 6835
* 6430 8796
* 112 8796
+ 8798 5
* 5140 8799
s 8800
= 1 8781
* 6731 1
s 8803
* 127 8804
+ 8805 1
* 6731 8806
s 8807
* 6733 8804
= 8808 8809
* 5409 1
s 8811
* 5 8812
+ 8813 1
* 5409 8814
s 8815
* 5409 5
s 8817
* 8818 8812
= 8816 8819
all 8820
spec 411 5140 1112
spec 8821 112 8822
spec 8810 5 8823
refl 8801
law 8825
subst 8802 8801 8797 8824 8826
* 6733 8756
= 6759 8828
imp 8829 89
all 8830
imp 8831 89
* 5409 364
s 8833
= 8791 8834
imp 8835 89
all 8836
imp 8837 89
* 8834 5
= 8791 8839
imp 8840 89
all 8841
imp 8842 89
imp 8838 8843
= 6683 17
imp 8845 89
all 8846
imp 8847 89
= 6683 69
imp 8849 89
all 8850
imp 8851 89
imp 8848 8852
all 8853
* 193 512
s 8855
spec 303 8856 1112
spec 8854 6430 8857
spec 8844 8796 8858
= 8766 8834
imp 8860 89
all 8861
imp 8862 89
imp 1068 8863
spec 8864 1 1112
spec 209 127 6318
mp 2445 2447 1112
mp 2313 8866 8867
mp 973 8868 1112
mp 3290 8865 8869
mp 6763 8859 8870
mp 8832 1112 8871
intro 8872
* 5409 112
s 8874
* 8834 8875
= 8766 8876
imp 8877 89
all 8878
imp 8879 89
subst 842 1 127 1112 3225
* 925 690
s 8882
* 8883 1
= 8884 5
imp 8885 89
all 8886
imp 8887 89
* 8796 6430
= 1 8828
* 6733 1
* 1 6733
= 8891 8892
spec 66 6430 1112
spec 8893 8796 8894
refl 8797
law 8896
subst 8890 8797 8889 8895 8897
* 4448 1
= 8899 8756
imp 8900 89
all 8901
imp 8902 89
= 8884 8875
imp 8904 89
all 8905
imp 8906 89
* 8875 5
= 8884 8908
imp 8909 89
all 8910
imp 8911 89
imp 8907 8912
* 1305 723
s 8914
* 8915 1
= 8916 17
imp 8917 89
all 8918
imp 8919 89
= 8916 69
imp 8921 89
all 8922
imp 8923 89
imp 8920 8924
all 8925
spec 303 4419 1112
spec 8926 8796 8927
spec 8913 6430 8928
* 4419 17
= 8930 8796
spec 8901 17 1112
mp 8931 8932 1112
intro 8933
mp 8903 8929 8934
subst 8888 8889 8797 8898 8935
subst 8880 127 1 8881 8936
mp 8832 1112 8937
intro 8938
mp 973 8873 8939
intro 8940
dne 8941
subst 8795 8797 8801 8827 8942
intro 8943
gen 8944
mp 8787 8790 8945
intro 8946
mp 8777 1112 8947
intro 8948
gen 8949
mp 8682 1112 8950
intro 8951
dne 8952
mp 8765 1112 8953
intro 8954
gen 8955
mp 8685 8754 8956
intro 8957
dne 8958
mp 8678 1112 8959
intro 8960
gen 8961
mp 8618 8667 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
mp 8633 8663 8968
mp 8621 8625 8969
intro 8970
intro 8971
gen 8972
gen 8973
mp 443 8614 8974
intro 8975
s 148
* 17 8977
+ 8978 5
* 112 8979
s 8980
= 8981 1
* 17 17
* 5 8983
* 1 8984
* 1 17
+ 8986 7682
+ 8985 8987
+ 51 8988
s 348
* 8990 8977
= 1 8991
= 8991 1
+ 51 7682
+ 51 8986
* 8994 8995
+ 51 7660
+ 51 7658
* 8997 8998
= 8999 1
+ 8985 7682
+ 8995 9001
* 5 7663
+ 9003 7660
+ 8998 9004
= 9005 1
+ 8986 9001
+ 51 9007
+ 7658 9004
+ 51 9009
= 9010 216
+ 9003 1
+ 7658 9012
+ 7658 1
+ 9003 9014
= 9013 9015
+ 7683 8
+ 7683 1
+ 5 9018
= 9017 9019
all 9020
spec 34 8986 1112
spec 9021 8985 9022
spec 9016 7682 9023
refl 9008
law 9025
subst 9011 9007 8988 9024 9026
+ 8998 1
+ 51 9014
= 9028 9029
+ 7183 1
= 9031 8519
all 9032
spec 23 51 1112
spec 9033 8986 9034
spec 9030 9001 9035
subst 9006 9008 8989 9027 9036
* 51 8995
* 7682 8995
+ 9038 9039
* 51 8998
* 7660 8998
+ 9041 9042
= 9043 1
+ 8995 9039
+ 8998 9042
= 9046 9028
= 9042 1
+ 7682 8985
+ 7660 1
+ 1 7660
= 9050 9051
spec 15 7682 1112
spec 9052 8985 9053
* 7682 8986
+ 7980 9055
* 7660 51
* 7660 7658
+ 9057 9058
= 9059 1
+ 7682 9055
+ 7660 9058
= 9062 9050
= 9058 1
* 1 8983
* 5 9065
* 5 7662
* 17 9067
= 9068 1
* 64 8983
spec 7989 8983 7990
* 59 8983
* 69 7662
* 1 7662
= 9073 9074
= 70 8986
spec 66 5 1112
spec 9076 1 9077
refl 9072
law 9079
subst 9075 59 64 9078 9080
= 1 9073
* 148 1
* 112 59
= 9083 9084
all 9085
spec 86 5 1112
spec 9086 1 9087
spec 84 8983 9088
subst 9082 9072 9066 9089 9080
subst 9069 9072 9070 9081 9090
subst 9069 9070 8985 9071 9091
* 17 8986
* 5 9093
* 112 7658
* 17 9095
= 9096 70
= 9095 1
* 8986 17
* 7658 1
* 5 292
= 9100 9101
spec 85 17 7526
spec 9102 17 9103
* 70 17
* 148 112
= 9106 8176
= 292 8176
spec 66 17 1112
spec 9108 1 9109
refl 9105
law 9111
subst 9107 70 8986 9110 9112
= 1 9106
spec 7919 1 7920
spec 9085 17 9115
subst 9114 9105 9093 9116 9112
subst 9098 9105 9099 9113 9117
subst 9098 9099 9065 9104 9118
refl 9094
law 9120
subst 9097 9093 9065 9119 9121
* 17 292
= 8007 9123
spec 9086 17 9087
spec 9124 8986 9125
subst 9064 9094 9066 9122 9126
subst 9064 9066 8985 9092 9127
refl 9061
law 9129
subst 9063 9055 8985 9128 9130
+ 1 9058
= 9059 9132
spec 53 7682 1112
refl 9056
law 9135
subst 9133 7980 7682 9134 9136
subst 9060 9061 9049 9131 9137
* 7660 216
+ 9057 8007
= 9139 9140
* 7685 8
* 7685 5
+ 9143 7913
= 9142 9144
all 9145
spec 74 7682 1112
spec 9146 51 9147
spec 9141 8986 9148
subst 9048 9056 9049 9138 9149
subst 9048 9049 9001 9054 9150
refl 9045
law 9152
subst 9047 9039 9001 9151 9153
+ 1 9042
= 9043 9155
= 9041 1
* 51 51
* 51 8986
+ 9158 9159
* 51 7658
+ 9158 9161
= 9162 1
+ 51 9159
+ 51 9161
= 9165 216
spec 56 8986 1112
refl 9164
law 9168
subst 9166 9159 8986 9167 9169
+ 1 9161
= 9162 9171
spec 56 51 1112
refl 9160
law 9174
subst 9172 9158 51 9173 9175
subst 9163 9164 8995 9170 9176
* 51 216
+ 9158 55
= 9178 9179
spec 8488 51 8489
spec 9180 8986 9181
subst 9157 9160 8995 9177 9182
refl 9040
law 9184
subst 9156 9038 8995 9183 9185
subst 9044 9045 9002 9154 9186
* 8997 1
+ 55 8007
= 9188 9189
spec 7187 7682 7188
spec 9190 8995 9191
subst 9000 9040 9002 9187 9192
subst 9000 9002 8989 9037 9193
* 8994 402
* 8997 8977
= 9196 9188
= 8977 1
+ 8986 51
+ 1 7658
= 9014 9200
spec 15 8986 1112
spec 9201 51 9202
s 8986
+ 7658 51
= 1 9205
= 9205 1
+ 8986 0
s 9208
+ 7658 0
s 9210
= 9211 193
add0 8986
law 9213
refl 9209
law 9215
subst 9212 9208 8986 9214 9216
addS 8986 0
law 9218
subst 9207 9209 9204 9217 9219
refl 9199
law 9221
subst 9206 9199 9204 9220 9222
= 8977 193
refl 402
law 9225
subst 9224 70 8986 9110 9226
subst 9198 9204 9199 9223 9227
subst 9198 9199 8995 9203 9228
refl 9195
law 9230
subst 9197 402 8995 9229 9231
* 1 8977
= 8991 9233
= 8990 1
+ 7682 51
spec 9052 51 9053
s 7682
+ 7660 51
= 1 9239
= 9239 1
+ 7682 0
s 9242
+ 7660 0
s 9244
= 9245 193
add0 7682
law 9247
refl 9243
law 9249
subst 9246 9242 7682 9248 9250
addS 7682 0
law 9252
subst 9241 9243 9238 9251 9253
refl 9236
law 9255
subst 9240 9236 9238 9254 9256
= 8990 193
spec 9108 5 9109
refl 407
law 9260
subst 9258 69 7682 9259 9261
subst 9235 9238 9236 9257 9262
subst 9235 9236 8994 9237 9263
refl 408
law 9265
subst 9234 407 8994 9264 9266
subst 8993 9195 8996 9232 9267
subst 8993 8996 8989 9194 9268
subst 8992 408 8989 9269 9266
+ 8988 51
+ 7658 7660
+ 9003 9272
+ 9273 51
= 9274 1
+ 51 8987
+ 8985 9276
+ 9003 216
+ 51 9012
= 9278 9279
* 17 7688
+ 9281 8
+ 9281 1
+ 5 9283
= 9282 9284
all 9285
spec 34 8985 1112
spec 9286 51 9287
spec 9280 8987 9288
+ 8987 51
+ 8985 9290
+ 9272 51
+ 9003 9292
= 9293 9012
= 9292 1
+ 8986 8994
+ 7658 216
= 9297 9029
spec 9021 51 9022
spec 9298 7682 9299
+ 8986 9236
+ 7658 9239
= 9302 9014
refl 9301
law 9304
subst 9303 9236 8994 9237 9305
+ 9272 1
+ 7658 9050
= 9307 9308
+ 7683 5
+ 9310 1
= 9311 9017
all 9312
spec 23 8986 1112
spec 9313 7682 9314
spec 9309 51 9315
subst 9295 9301 9296 9306 9316
subst 9295 9296 9276 9300 9317
refl 9291
law 9319
subst 9294 9290 9276 9318 9320
+ 9273 1
+ 9003 9307
= 9322 9323
+ 9281 5
+ 9325 1
= 9326 9282
all 9327
spec 23 8985 1112
spec 9328 8987 9329
spec 9324 51 9330
subst 9275 9291 9277 9321 9331
subst 9275 9277 8989 9289 9332
s 8988
= 1 9274
+ 8988 0
s 9336
+ 9273 0
s 9338
= 9339 193
add0 8988
law 9341
refl 9337
law 9343
subst 9340 9336 8988 9342 9344
addS 8988 0
law 9346
subst 9275 9337 9334 9345 9347
refl 9271
law 9349
subst 9335 9271 9334 9348 9350
= 8981 193
= 8980 1
* 1 7682
+ 9354 5
+ 1 9355
* 17 9356
* 5 7660
+ 9358 17
+ 5 9359
* 112 9360
= 9361 1
* 17 9355
+ 70 9363
* 112 9359
+ 148 9365
= 9366 1
+ 8986 9363
+ 7658 9365
= 9369 9014
= 9365 1
* 17 9354
+ 9372 69
* 112 9358
+ 9374 348
= 9375 1
+ 8985 69
+ 9003 348
= 9378 9012
refl 9377
law 9380
subst 9379 69 7682 9259 9381
+ 1 348
= 9375 9383
= 9374 1
* 17 7682
* 1 9386
* 5 8376
= 9388 59
= 8376 1
* 7682 17
spec 9124 17 9125
* 69 17
= 8382 8176
refl 9393
law 9395
subst 9394 69 7682 9259 9396
= 1 8382
* 348 1
* 112 70
= 9399 9400
spec 7919 5 7920
spec 9401 17 9402
subst 9398 9393 9386 9403 9396
subst 9390 9393 9391 9397 9404
subst 9390 9391 8984 9392 9405
refl 9387
law 9407
subst 9389 9386 8984 9406 9408
* 8986 7682
spec 9102 7682 9103
* 70 7682
* 148 7660
= 9413 7661
refl 9412
law 9415
subst 9414 70 8986 9110 9416
= 1 9413
spec 9085 7682 9115
subst 9418 9412 9372 9419 9416
subst 9385 9412 9410 9417 9420
subst 9385 9410 9387 9411 9421
subst 9385 9387 8985 9409 9422
refl 9373
law 9424
subst 9384 9372 8985 9423 9425
subst 9376 9377 9001 9382 9426
+ 9358 1
* 112 9428
+ 9374 292
= 9429 9430
spec 7886 9354 7887
spec 9431 5 9432
subst 9371 9373 9001 9427 9433
refl 9368
law 9435
subst 9370 9363 9001 9434 9436
+ 1 9365
= 9366 9438
refl 9364
law 9440
subst 9439 70 8986 9110 9441
subst 9367 9368 9007 9437 9442
spec 7886 1 7887
spec 7031 9355 9444
subst 9362 9364 9007 9443 9445
subst 9362 9007 8988 9024 9446
= 8980 292
= 8979 1
+ 9355 1
+ 9359 5
= 9451 1
+ 9354 13
+ 9358 8
+ 5 9428
= 9454 9455
* 17 7685
+ 9457 8
+ 9457 1
+ 5 9459
= 9458 9460
all 9461
spec 34 9354 1112
spec 9462 1 9463
spec 9456 5 9464
+ 9354 8
+ 9358 18
= 9467 9428
refl 9466
law 9469
subst 9468 8 13 7232 9470
+ 9359 1
+ 9358 25
= 9472 9473
+ 9457 5
+ 9475 1
= 9476 9458
all 9477
spec 23 9354 1112
spec 9478 5 9479
spec 9474 1 9480
subst 9452 9466 9453 9471 9481
subst 9452 9453 9356 9465 9482
= 8979 13
= 8978 1
* 5 8995
* 17 8998
= 9487 1
+ 5 9354
spec 6344 9354 6345
* 5 8986
+ 7015 9491
* 17 7658
+ 7018 9493
= 9494 1
+ 5 9491
+ 17 9493
= 9497 25
= 9493 1
* 64 17
spec 7989 17 7990
* 59 17
* 69 112
= 9503 8176
refl 9502
law 9505
subst 9504 59 64 9078 9506
= 1 9503
spec 84 17 9088
subst 9508 9502 9491 9509 9506
subst 9499 9502 9500 9507 9510
subst 9499 9500 9354 9501 9511
refl 9496
law 9513
subst 9498 9491 9354 9512 9514
+ 1 9493
= 9494 9516
refl 9492
law 9518
subst 9517 7015 5 7041 9519
subst 9495 9496 9489 9515 9520
spec 7048 8986 7049
subst 9488 9492 9489 9521 9522
subst 9488 9489 9355 9490 9523
= 8978 70
refl 403
law 9526
subst 9525 402 8995 9229 9527
subst 9485 9486 9355 9524 9528
refl 404
law 9530
subst 9484 403 9355 9529 9531
subst 9449 9450 9356 9483 9532
refl 405
law 9534
subst 9448 404 9356 9533 9535
subst 9353 9357 8988 9447 9536
refl 406
law 9538
subst 9352 405 8988 9537 9539
subst 8982 9334 9271 9351 9540
subst 8982 9271 8989 9333 9541
subst 8982 8989 408 9270 9542
gen 9543
gen 9544
gen 9545
mp 412 8976 9546
intro 9547
* 957 5
* 4419 1
s 9550
= 9549 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
= 58 364
imp 9559 89
all 9560
spec 5137 193 1112
spec 220 1 1112
mp 220 9562 9563
imp 635 186
imp 1482 9565
spec 1165 17 1166
spec 9566 112 9567
+ 193 5
= 9569 17
spec 421 5 1112
+ 6 17
= 9572 1
+ 51 13
+ 168 5
= 1 9575
= 9575 1
+ 51 17
+ 9578 5
= 9579 1
+ 51 18
= 9581 216
refl 8519
law 9583
subst 9582 8 13 7232 9584
+ 9578 1
+ 51 25
= 9586 9587
spec 9033 5 9034
spec 9588 1 9589
subst 9580 8519 9574 9585 9590
= 9575 13
= 168 1
+ 5 51
spec 6344 51 6345
+ 17 51
= 1 9596
= 9596 1
+ 5 0
s 9599
+ 17 0
s 9601
= 9602 193
add0 5
law 9604
refl 9600
law 9606
subst 9603 9599 5 9605 9607
addS 5 0
law 9609
subst 9598 9600 6 9608 9610
refl 9594
law 9612
subst 9597 9594 6 9611 9613
subst 9593 9594 7183 9595 9614
refl 7
law 9616
subst 9592 6 7183 9615 9617
subst 9577 9031 9574 9591 9618
subst 9576 7 9574 9619 9617
+ 216 5
spec 9033 1 9034
spec 9032 5 9622
= 9572 42
= 6 1
+ 1 51
spec 15 1 1112
spec 14 51 9627
= 1 9594
= 9594 1
+ 1 0
s 9631
= 9600 193
add0 1
law 9634
refl 9632
law 9636
subst 9633 9631 1 9635 9637
addS 1 0
law 9639
subst 9630 9632 193 9638 9640
refl 9626
law 9642
subst 9629 9626 193 9641 9643
subst 9625 9626 216 9628 9644
refl 9569
law 9646
subst 9624 193 216 9645 9647
subst 9573 9621 9574 9623 9648
subst 9573 9574 7 9620 9649
subst 9573 7 17 1112 9650
mp 9570 9571 9651
intro 9652
mp 423 9568 9653
mp 862 9654 1112
mp 879 9564 9655
* 5284 5
s 8899
= 9657 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
* 957 1
* 956 956
* 956 9667
s 9668
= 9666 9669
imp 9670 89
all 9671
= 216 956
imp 9673 89
all 9674
imp 9675 89
spec 346 380 1112
= 216 568
imp 9678 89
all 9679
imp 9680 89
imp 283 9681
imp 6537 9682
spec 290 168 1112
spec 9683 364 9684
mp 6533 9685 6568
mp 5184 9686 1112
mp 9676 9677 9687
* 3796 5
s 8884
= 9689 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
* 561 5283
* 1521 9698
+ 9699 5
* 5284 9700
= 9701 9658
imp 9702 89
all 9703
imp 9704 89
* 222 5
* 222 956
* 9706 9707
+ 9708 1
spec 9695 9709 1112
* 957 9709
* 4419 9708
s 9712
= 9711 9713
spec 9703 9708 1112
= 9701 1
* 957 9708
+ 9717 9666
* 5284 9699
+ 9719 9657
= 9720 1
+ 9717 9669
* 5283 5283
* 5283 9723
s 9724
+ 9719 9725
= 9726 1
* 513 9708
s 9728
+ 9717 9729
* 758 9699
s 9731
+ 9719 9732
= 9733 1
+ 957 513
* 9735 9708
s 9736
+ 5284 758
* 9738 9699
s 9739
* 1 9699
s 9741
= 9740 9742
= 1 4448
= 4448 1
+ 222 168
* 9746 512
s 9747
+ 561 222
* 9749 519
s 9750
= 9751 1
+ 956 513
s 9753
= 1 9738
+ 5284 1
+ 5283 1
s 9757
= 9756 9758
spec 11 956 1112
spec 9759 513 9760
refl 9735
law 9762
subst 9755 9735 9754 9761 9763
= 9751 193
* 9749 1
+ 571 227
= 9766 9767
+ 563 5
* 9769 1
+ 5806 59
= 9770 9771
all 9772
spec 80 222 1112
spec 9773 168 9774
spec 9768 512 9775
refl 9748
law 9777
subst 9765 9747 9753 9776 9778
subst 9752 9754 9735 9764 9779
* 1 519
s 9781
= 4448 9782
+ 222 17
s 9784
= 1 9749
addS 222 17
law 9787
refl 9746
law 9789
subst 9786 9746 9785 9788 9790
= 563 193
+ 561 112
= 1 9793
refl 9784
law 9795
subst 9794 9784 127 1112 9796
refl 561
law 9798
subst 9792 127 9784 9797 9799
subst 7195 9785 9746 9791 9800
refl 4419
law 9802
subst 9783 561 9746 9801 9803
subst 9745 9748 9735 9780 9804
subst 9744 4419 9735 9805 9803
refl 9737
law 9807
subst 9743 9735 4419 9806 9808
+ 9717 9728
s 9810
+ 9719 9731
s 9812
= 9813 193
= 1 9739
* 9738 1
* 5284 1
* 758 1
+ 9817 9818
= 9816 9819
+ 3796 5
* 9821 1
* 3796 1
+ 9823 59
= 9822 9824
all 9825
spec 80 957 1112
spec 9826 513 9827
spec 9820 9708 9828
refl 9736
law 9830
subst 9815 9736 9810 9829 9831
refl 9811
law 9833
subst 9814 9810 9736 9832 9834
addS 9717 9728
law 9836
subst 9734 9811 9737 9835 9837
subst 9734 9737 9713 9809 9838
+ 9719 193
= 9726 9840
= 1 9731
= 9731 1
* 168 9706
* 512 9707
* 9844 9845
* 519 9698
* 1 9847
= 9848 9724
* 222 1521
= 1 9850
= 9850 1
* 168 5
* 222 9853
* 222 17
* 561 9855
= 9856 571
refl 9854
law 9858
subst 9857 9853 512 1112 9859
+ 9358 7658
+ 7682 9861
+ 5 9862
= 1 9856
= 9856 1
+ 5 7682
* 7827 9866
* 7164 7665
= 9868 1
+ 9866 9861
+ 7665 1
+ 17 9050
= 9871 9872
spec 6921 7682 6922
spec 9873 9861 9874
* 51 9866
* 112 9866
+ 9876 9877
* 51 7665
* 127 7665
+ 9879 9880
= 9881 1
+ 9866 9877
+ 7665 9880
= 9884 9871
= 9880 1
+ 7658 9358
+ 1 7683
= 9018 9888
spec 15 7658 1112
spec 9889 9358 9890
* 112 7682
+ 148 9892
* 127 7660
+ 146 9894
= 9895 1
+ 7658 9892
+ 7683 9894
= 9898 9018
= 9894 1
* 5 348
* 17 7653
= 9902 70
refl 9901
law 9904
subst 9903 348 7660 8081 9905
* 7658 17
* 7683 1
* 17 7529
= 9908 9909
spec 9086 112 9087
spec 9910 17 9911
* 148 17
* 146 112
= 9914 8176
refl 9913
law 9916
subst 9915 148 7658 8417 9917
= 1 9914
* 146 1
* 127 70
= 9920 9921
spec 8392 5 8393
spec 9922 17 9923
subst 9919 9913 9892 9924 9917
subst 9900 9913 9907 9918 9925
subst 9900 9907 9901 9912 9926
subst 9900 9901 9358 9906 9927
refl 9897
law 9929
subst 9899 9892 9358 9928 9930
+ 1 9894
= 9895 9932
refl 9893
law 9934
subst 9933 148 7658 8417 9935
subst 9896 9897 9887 9931 9936
* 127 25
+ 146 7529
= 9938 9939
* 364 8
+ 7531 7180
= 9941 9942
all 9943
spec 74 112 1112
spec 9944 5 9945
spec 9940 7682 9946
subst 9886 9893 9887 9937 9947
subst 9886 9887 9861 9891 9948
refl 9883
law 9950
subst 9885 9877 9861 9949 9951
+ 1 9880
= 9881 9953
= 9879 1
* 51 7682
+ 7491 9956
+ 1113 8463
= 9958 1
+ 5 9956
+ 17 8463
= 9961 25
spec 56 7682 1112
refl 9960
law 9964
subst 9962 9956 7682 9963 9965
+ 1 8463
= 9958 9967
refl 9957
law 9969
subst 9968 7491 5 8477 9970
subst 9959 9960 9866 9966 9971
spec 8484 7682 8490
subst 9955 9957 9866 9972 9973
refl 9878
law 9975
subst 9954 9876 9866 9974 9976
subst 9882 9883 9870 9952 9977
spec 8585 9866 8586
subst 9869 9878 9870 9978 9979
subst 9869 9870 9863 9875 9980
* 7827 9853
* 7164 9855
= 9983 8583
= 9855 1
* 9578 5
* 7827 17
= 9987 1
+ 7491 69
+ 1113 348
= 9990 1
+ 5 69
+ 17 348
= 9993 25
refl 9992
law 9995
subst 9994 69 7682 9259 9996
= 9990 9383
refl 9989
law 9999
subst 9998 7491 5 8477 10000
subst 9991 9992 9866 9997 10001
= 8564 8567
spec 7187 17 7188
spec 10003 5 10004
subst 9988 9989 9866 10002 10005
= 9855 8986
= 222 1
spec 4876 51 4877
= 1 8035
= 8035 1
= 8040 193
add0 17
law 10013
refl 9602
law 10015
subst 10012 9601 17 10014 10016
addS 17 0
law 10018
subst 10011 9602 168 10017 10019
refl 9596
law 10021
subst 10010 9596 168 10020 10022
subst 10008 9596 9578 10009 10023
refl 9853
law 10025
subst 10007 168 9578 10024 10026
subst 9985 9986 9866 10006 10027
refl 9982
law 10029
subst 9984 9853 9866 10028 10030
* 1 9855
= 9856 10032
subst 10033 222 7827 8053 9859
subst 9865 9982 9867 10031 10034
subst 9865 9867 9863 9981 10035
subst 9864 9854 9863 10036 9859
+ 5 7658
* 9578 10038
+ 17 7683
* 7827 10040
= 10041 1
+ 7682 9358
+ 10038 10043
+ 7660 9457
+ 10040 10045
= 10046 1
+ 7658 10043
+ 5 10048
+ 7683 10045
+ 17 10050
= 10051 25
= 10050 1
+ 7682 9887
+ 7683 9457
+ 7660 10055
= 10056 9050
refl 10054
law 10058
subst 10057 9887 9861 9891 10059
+ 7683 9050
+ 7660 9018
= 10061 10062
+ 7798 8
+ 7798 1
+ 5 10065
= 10064 10066
all 10067
spec 34 7658 1112
spec 10068 7682 10069
spec 10063 9358 10070
subst 10053 10054 9862 10060 10071
refl 10049
law 10073
subst 10052 10048 9862 10072 10074
+ 10040 1
+ 17 9018
= 10076 10077
spec 6921 7658 6922
spec 10078 10043 10079
subst 10047 10049 9863 10075 10080
* 51 10038
* 17 10038
+ 10082 10083
* 51 10040
* 112 10040
+ 10085 10086
= 10087 1
+ 10038 10083
+ 10040 10086
= 10090 10076
= 10086 1
+ 69 9493
* 112 7683
+ 348 10094
= 10095 1
+ 7682 9493
+ 7660 10094
= 10098 9050
= 10094 1
* 7682 112
spec 9124 112 9125
* 348 127
= 10103 7521
refl 9503
law 10105
subst 10104 69 7682 9259 10106
= 1 10103
spec 9401 112 9402
subst 10108 9503 9493 10109 10106
subst 10100 9503 10101 10107 10110
subst 10100 10101 9358 10102 10111
refl 10097
law 10113
subst 10099 9493 9358 10112 10114
+ 1 10094
= 10095 10116
refl 10093
law 10118
subst 10117 69 7682 9259 10119
subst 10096 10097 10043 10115 10120
* 112 25
+ 348 292
= 10122 10123
spec 7886 5 7887
spec 10124 7658 10125
subst 10092 10093 10043 10121 10126
refl 10089
law 10128
subst 10091 10083 10043 10127 10129
+ 1 10086
= 10087 10131
= 10085 1
+ 7491 9161
* 51 7683
+ 1113 10135
= 10136 1
+ 5 9161
+ 17 10135
= 10139 25
spec 56 7658 1112
refl 10138
law 10142
subst 10140 9161 7658 10141 10143
+ 1 10135
= 10136 10145
refl 10134
law 10147
subst 10146 7491 5 8477 10148
subst 10137 10138 10038 10144 10149
spec 8484 7658 8490
subst 10133 10134 10038 10150 10151
refl 10084
law 10153
subst 10132 10082 10038 10152 10154
subst 10088 10089 10044 10130 10155
spec 10003 10038 10004
subst 10042 10084 10044 10156 10157
subst 10042 10044 9863 10081 10158
* 9578 9706
* 7827 1521
= 10161 8564
= 1521 1
* 7827 5
* 7164 17
= 10165 1
+ 7491 148
+ 1113 146
= 10168 1
+ 5 148
+ 17 146
= 10171 25
refl 10170
law 10173
subst 10172 148 7658 8417 10174
+ 1 146
= 10168 10176
refl 10167
law 10178
subst 10177 7491 5 8477 10179
subst 10169 10170 10038 10175 10180
spec 8585 5 8586
subst 10166 10167 10038 10181 10182
= 1521 8986
refl 9706
law 10185
subst 10184 222 7827 8053 10186
subst 10163 10164 10038 10183 10187
refl 10160
law 10189
subst 10162 9706 10038 10188 10190
* 1 1521
= 9850 10192
refl 9844
law 10194
subst 10193 168 9578 10024 10195
subst 9852 10160 10039 10191 10196
subst 9852 10039 9863 10159 10197
subst 9852 9863 9854 10037 10198
subst 9852 9854 956 9860 10199
subst 9851 9844 956 10200 10195
* 5283 1
= 10202 9724
= 1 9847
= 9847 1
* 512 222
* 10206 956
* 519 561
* 10208 5283
* 1 5283
= 10209 10210
* 519 1
= 10212 9781
spec 66 512 1112
spec 10213 222 10214
refl 10207
law 10216
subst 10211 10206 956 10215 10217
= 1 10209
* 10208 1
* 519 571
= 10220 10221
* 690 5
* 10223 1
* 690 59
= 10224 10225
all 10226
spec 86 512 1112
spec 10227 222 10228
spec 10222 956 10229
subst 10219 10207 9845 10230 10217
subst 10205 10207 9667 10218 10231
refl 9845
law 10233
subst 10204 9845 9667 10232 10234
refl 9668
law 10236
subst 10203 9667 9845 10235 10237
subst 9849 956 9844 10201 10238
* 1521 1
* 758 10240
* 9850 10212
= 10241 10242
* 2585 59
* 690 1
* 568 10245
= 10244 10246
all 10247
* 5802 59
* 4573 70
= 10249 10250
all 10251
all 10252
spec 354 168 1112
spec 10253 512 10254
spec 10248 9706 10255
spec 10243 9707 10256
subst 9843 9846 9668 10239 10257
refl 9728
law 10259
subst 9842 9728 9668 10258 10260
refl 9722
law 10262
subst 9841 9668 9728 10261 10263
subst 9727 9730 9713 9839 10264
+ 9719 1
= 9720 10266
refl 9718
law 10268
subst 10267 9666 9669 1112 10269
subst 9721 9722 9713 10265 10270
+ 9699 1
* 5284 10272
+ 9719 9817
= 10273 10274
* 3796 8
+ 9689 9823
= 10276 10277
all 10278
spec 74 957 1112
spec 10279 9708 10280
spec 10275 1 10281
subst 9716 9718 9713 10271 10282
mp 9714 9715 10283
intro 10284
mp 9705 9710 10285
intro 10286
mp 9697 1112 10287
intro 10288
gen 10289
mp 9672 9688 10290
intro 10291
dne 10292
mp 9665 1112 10293
intro 10294
gen 10295
mp 9561 9656 10296
intro 10297
dne 10298
mp 9558 1112 10299
intro 10300
gen 10301
mp 378 1112 10302
intro 10303
dne 10304
intro 10305
intro 10306
intro 10307
intro 10308
gen 10309
gen 10310
gen 10311
gen 10312
mp 401 9548 10313
intro 10314
* 7653 69
= 10316 1
* 112 83
* 112 69
* 127 10319
= 10320 1
* 112 7988
* 146 148
= 1 10323
spec 9922 70 9923
refl 350
law 10326
subst 10324 350 10322 10325 10327
= 10320 7529
= 10319 1
* 17 148
= 1 10331
= 10331 1
= 10331 70
refl 7988
law 10335
subst 10334 70 8986 9110 10336
subst 10333 9491 9354 9512 10337
subst 10332 7988 9354 10338 10336
* 17 64
= 9892 1
* 1 69
= 9901 59
refl 10342
law 10344
subst 10343 69 7682 9259 10345
* 8986 5
spec 9102 5 9103
* 70 5
= 9913 8986
refl 10349
law 10351
subst 10350 70 8986 9110 10352
= 1 9913
spec 9085 5 9115
subst 10354 10349 10340 10355 10352
subst 10341 10349 10347 10353 10356
subst 10341 10347 10342 10348 10357
subst 10341 10342 9354 10346 10358
= 10319 292
refl 83
law 10361
subst 10360 59 64 9078 10362
subst 10330 10340 9354 10359 10363
subst 10330 9354 7988 10339 10364
refl 10318
law 10366
subst 10329 83 7988 10365 10367
subst 10321 10322 350 10328 10368
spec 8391 59 8394
subst 10317 10318 350 10369 10370
gen 10371
gen 10372
gen 10373
gen 10374
mp 355 10315 10375
intro 10376
spec 337 1 1112
mp 283 10378 1112
* 168 1
* 17 8983
s 10381
= 10380 10382
imp 10383 89
all 10384
imp 10385 89
s 59
* 6 10387
= 10388 341
spec 10384 10387 1112
s 64
* 193 10391
* 1 1
* 1 10393
s 10394
= 10392 10395
subst 839 5 193 1112 3263
s 6
* 6 5
s 10399
* 10398 10400
= 10401 1
+ 10393 10394
+ 10393 10403
+ 10393 10404
+ 1 10405
+ 1 10406
+ 1 10407
+ 51 10408
+ 51 10409
* 193 193
* 193 10411
s 10412
* 6 6
* 6 10414
s 10415
= 1 10416
= 10416 1
+ 10409 51
+ 339 340
+ 339 10420
+ 339 10421
+ 5 10422
+ 5 10423
+ 5 10424
+ 51 10425
+ 10426 51
= 10427 1
+ 10408 51
+ 51 10429
+ 10425 51
+ 51 10431
= 10432 216
= 10431 1
+ 51 10407
+ 1 10435
spec 8520 10407 8522
+ 10407 51
+ 1 10438
+ 10424 51
+ 5 10440
= 10441 8
= 10440 1
+ 51 10406
+ 1 10444
spec 8520 10406 8522
+ 10406 51
+ 1 10447
+ 10423 51
+ 5 10449
= 10450 8
= 10449 1
+ 51 10405
+ 1 10453
spec 8520 10405 8522
+ 10405 51
+ 1 10456
+ 10422 51
+ 5 10458
= 10459 8
= 10458 1
+ 51 10404
+ 10393 10462
+ 339 216
+ 339 1
+ 51 10465
= 10464 10466
+ 8983 8
+ 8983 1
+ 5 10469
= 10468 10470
all 10471
spec 34 10393 1112
spec 10472 51 10473
spec 10467 10404 10474
+ 10404 51
+ 10393 10476
+ 10421 51
+ 339 10478
= 10479 10465
= 10478 1
+ 51 10403
+ 10393 10482
spec 10467 10403 10474
+ 10403 51
+ 10393 10485
+ 10420 51
+ 339 10487
= 10488 10465
= 10487 1
+ 51 10394
+ 10393 10491
spec 10467 10394 10474
+ 10394 51
+ 10393 10494
+ 340 51
+ 339 10496
= 10497 10465
+ 340 1
+ 1 340
= 10499 10500
spec 15 10394 1112
spec 10501 51 10502
refl 10495
law 10504
subst 10498 10494 10491 10503 10505
+ 10420 1
+ 339 10499
= 10507 10508
+ 8983 5
+ 10510 1
= 10511 10468
all 10512
spec 23 10393 1112
spec 10513 10394 10514
spec 10509 51 10515
subst 10490 10495 10492 10506 10516
subst 10490 10492 10482 10493 10517
refl 10486
law 10519
subst 10489 10485 10482 10518 10520
+ 10421 1
+ 339 10507
= 10522 10523
spec 10513 10403 10514
spec 10524 51 10525
subst 10481 10486 10483 10521 10526
subst 10481 10483 10462 10484 10527
refl 10477
law 10529
subst 10480 10476 10462 10528 10530
+ 10422 1
+ 339 10522
= 10532 10533
spec 10513 10404 10514
spec 10534 51 10535
subst 10461 10477 10463 10531 10536
subst 10461 10463 10453 10475 10537
refl 10457
law 10539
subst 10460 10456 10453 10538 10540
+ 10423 1
+ 5 10532
= 10542 10543
spec 22 10405 6964
spec 10544 51 10545
subst 10452 10457 10454 10541 10546
subst 10452 10454 10444 10455 10547
refl 10448
law 10549
subst 10451 10447 10444 10548 10550
+ 10424 1
+ 5 10542
= 10552 10553
spec 22 10406 6964
spec 10554 51 10555
subst 10443 10448 10445 10551 10556
subst 10443 10445 10435 10446 10557
refl 10439
law 10559
subst 10442 10438 10435 10558 10560
+ 10425 1
+ 5 10552
= 10562 10563
spec 22 10407 6964
spec 10564 51 10565
subst 10434 10439 10436 10561 10566
subst 10434 10436 10409 10437 10567
refl 10430
law 10569
subst 10433 10429 10409 10568 10570
+ 10426 1
+ 51 10562
= 10572 10573
spec 9033 10408 9034
spec 10574 51 10575
subst 10428 10430 10410 10571 10576
s 10409
= 1 10427
+ 10409 0
s 10580
+ 10426 0
s 10582
= 10583 193
add0 10409
law 10585
refl 10581
law 10587
subst 10584 10580 10409 10586 10588
addS 10409 0
law 10590
subst 10428 10581 10578 10589 10591
refl 10419
law 10593
subst 10579 10419 10578 10592 10594
= 10416 193
= 10415 1
+ 1 10393
+ 1 10598
+ 51 10599
* 216 10600
+ 5 339
+ 5 10602
+ 51 10603
* 7183 10604
= 10605 1
+ 1 10404
+ 10600 10607
+ 5 10421
+ 10604 10609
= 10610 1
+ 10599 10607
+ 51 10612
+ 10603 10609
+ 51 10614
= 10615 216
= 10614 1
+ 10598 10607
+ 1 10618
+ 10602 10609
+ 5 10620
= 10621 8
= 10620 1
+ 10393 10607
+ 1 10624
+ 339 10609
+ 5 10626
= 10627 8
+ 339 8
+ 5 10465
= 10629 10630
spec 10472 1 10473
spec 10631 10404 10632
refl 10625
law 10634
subst 10628 10624 10406 10633 10635
+ 10602 1
= 10637 10630
spec 22 10393 6964
spec 10638 10607 10639
subst 10623 10625 10407 10636 10640
refl 10619
law 10642
subst 10622 10618 10407 10641 10643
+ 10603 1
+ 5 10637
= 10645 10646
spec 22 10598 6964
spec 10647 10607 10648
subst 10617 10619 10408 10644 10649
refl 10613
law 10651
subst 10616 10612 10408 10650 10652
+ 10604 1
+ 51 10645
= 10654 10655
spec 9033 10599 9034
spec 10656 10607 10657
subst 10611 10613 10409 10653 10658
* 51 10600
* 1 10600
+ 10660 10661
* 51 10604
* 5 10604
+ 10663 10664
= 10665 1
+ 10600 10661
+ 10604 10664
= 10668 10654
= 10664 1
* 1 10599
+ 52 10671
* 5 10603
+ 7015 10673
= 10674 1
+ 1 10671
+ 5 10673
= 10677 8
= 10673 1
* 1 10598
+ 10393 10680
* 5 10602
+ 339 10682
= 10683 10465
* 5 8
+ 339 59
= 10685 10686
spec 73 1 7069
spec 10687 10393 10688
refl 10681
law 10690
subst 10684 10680 10403 10689 10691
spec 10687 10598 10688
subst 10679 10681 10404 10692 10693
refl 10676
law 10695
subst 10678 10671 10404 10694 10696
+ 1 10673
= 10674 10698
refl 10672
law 10700
subst 10699 52 1 7077 10701
subst 10675 10676 10607 10697 10702
spec 7084 10599 7085
subst 10670 10672 10607 10703 10704
refl 10667
law 10706
subst 10669 10661 10607 10705 10707
+ 1 10664
= 10665 10709
= 10663 1
* 51 10599
+ 9158 10712
* 51 10603
+ 9158 10714
= 10715 1
+ 51 10712
+ 51 10714
= 10718 216
= 10714 1
* 51 10598
+ 55 10721
* 51 10602
+ 7491 10723
= 10724 1
+ 1 10721
+ 5 10723
= 10727 8
= 10723 1
* 51 10393
+ 55 10730
* 51 339
+ 7491 10732
= 10733 1
+ 1 10730
+ 5 10732
= 10736 8
spec 56 10393 1112
refl 10735
law 10739
subst 10737 10730 10393 10738 10740
+ 1 10732
= 10733 10742
refl 10731
law 10744
subst 10743 55 1 7588 10745
subst 10734 10735 10598 10741 10746
spec 8488 1 8489
spec 8487 10393 10748
subst 10729 10731 10598 10747 10749
refl 10726
law 10751
subst 10728 10721 10598 10750 10752
+ 1 10723
= 10724 10754
refl 10722
law 10756
subst 10755 55 1 7588 10757
subst 10725 10726 10599 10753 10758
spec 8487 10598 10748
subst 10720 10722 10599 10759 10760
refl 10717
law 10762
subst 10719 10712 10599 10761 10763
+ 1 10714
= 10715 10765
refl 10713
law 10767
subst 10766 9158 51 9173 10768
subst 10716 10717 10600 10764 10769
spec 9180 10599 9181
subst 10711 10713 10600 10770 10771
refl 10662
law 10773
subst 10710 10660 10600 10772 10774
subst 10666 10667 10608 10708 10775
spec 7187 1 7188
spec 7186 10600 10777
subst 10606 10662 10608 10776 10778
subst 10606 10608 10409 10659 10779
* 216 10411
* 7183 10414
= 10782 7184
= 10414 1
* 216 216
* 7183 7183
= 10786 1
+ 216 10598
spec 9032 10598 9622
* 1 216
+ 9178 10790
* 51 7183
* 5 7183
+ 10792 10793
= 10794 1
+ 216 10790
+ 7183 10793
= 10797 9031
= 10793 1
+ 52 10393
+ 7015 339
+ 1 339
= 10801 10802
refl 10800
law 10804
subst 10803 52 1 7077 10805
spec 7084 1 7085
subst 10799 10800 10598 10806 10807
refl 10796
law 10809
subst 10798 10790 10598 10808 10810
+ 1 10793
= 10794 10812
= 10792 1
+ 9158 7491
= 10815 1
+ 51 55
+ 51 7491
= 10818 216
refl 10817
law 10820
subst 10819 55 1 7588 10821
+ 1 7491
= 10815 10823
refl 9179
law 10825
subst 10824 9158 51 9173 10826
subst 10816 10817 216 10822 10827
spec 9180 1 9181
subst 10814 9179 216 10828 10829
refl 10791
law 10831
subst 10813 9178 216 10830 10832
subst 10795 10796 10788 10811 10833
spec 7186 216 10777
subst 10787 10791 10788 10834 10835
subst 10787 10788 10600 10789 10836
* 216 193
* 7183 6
= 10839 7184
refl 10838
law 10841
subst 10840 193 216 9645 10842
* 1 6
= 10414 10844
refl 10411
law 10846
subst 10845 193 216 9645 10847
subst 10784 10838 10785 10843 10848
subst 10784 10785 10600 10837 10849
refl 10781
law 10851
subst 10783 10411 10600 10850 10852
* 1 10414
= 10415 10854
refl 10412
law 10856
subst 10855 193 216 9645 10857
subst 10597 10781 10601 10853 10858
subst 10597 10601 10409 10780 10859
refl 10413
law 10861
subst 10596 10412 10409 10860 10862
subst 10418 10578 10419 10595 10863
subst 10418 10419 10410 10577 10864
subst 10417 10413 10410 10865 10862
+ 51 216
+ 51 10598
* 10867 10868
+ 51 7183
+ 51 10602
* 10870 10871
= 10872 1
+ 1 10607
+ 51 10874
+ 10868 10875
+ 5 10609
+ 51 10877
+ 10871 10878
= 10879 1
+ 10598 10875
+ 51 10881
+ 10602 10878
+ 51 10883
= 10884 216
= 10883 1
+ 10393 10875
+ 1 10887
+ 339 10878
+ 5 10889
= 10890 8
= 10889 1
+ 10393 10874
+ 51 10893
+ 339 10877
+ 51 10895
= 10896 216
= 10895 1
spec 10631 10607 10632
subst 10898 10625 10407 10636 10899
refl 10894
law 10901
subst 10897 10893 10407 10900 10902
spec 10467 10874 10474
subst 10892 10894 10435 10903 10904
refl 10888
law 10906
subst 10891 10887 10435 10905 10907
spec 10638 10875 10639
subst 10886 10888 10436 10908 10909
subst 10886 10436 10409 10437 10910
refl 10882
law 10912
subst 10885 10881 10409 10911 10913
+ 10871 1
+ 51 10637
= 10915 10916
spec 9033 10598 9034
spec 10917 10875 10918
subst 10880 10882 10410 10914 10919
* 51 10868
* 216 10868
+ 10921 10922
* 51 10871
* 7183 10871
+ 10924 10925
= 10926 1
+ 10868 10922
+ 10871 10925
= 10929 10915
= 10925 1
+ 1 10403
+ 10868 10932
+ 5 10420
+ 10871 10934
= 10935 1
+ 10598 10932
+ 51 10937
+ 10602 10934
+ 51 10939
= 10940 216
= 10939 1
+ 10393 10932
+ 1 10943
+ 339 10934
+ 5 10945
= 10946 8
spec 10631 10403 10632
refl 10944
law 10949
subst 10947 10943 10607 10948 10950
spec 10638 10932 10639
subst 10942 10944 10874 10951 10952
refl 10938
law 10954
subst 10941 10937 10874 10953 10955
spec 10917 10932 10918
subst 10936 10938 10875 10956 10957
* 1 10868
+ 10921 10959
* 5 10871
+ 10924 10961
= 10962 1
+ 10868 10959
+ 10871 10961
= 10965 10915
= 10961 1
+ 52 10680
+ 7015 10682
= 10969 1
+ 1 10680
+ 5 10682
= 10972 8
refl 10971
law 10974
subst 10973 10680 10403 10689 10975
+ 1 10682
= 10969 10977
refl 10968
law 10979
subst 10978 52 1 7077 10980
subst 10970 10971 10932 10976 10981
spec 7084 10598 7085
subst 10967 10968 10932 10982 10983
refl 10964
law 10985
subst 10966 10959 10932 10984 10986
+ 1 10961
= 10962 10988
= 10924 1
+ 9158 10721
+ 9158 10723
= 10992 1
+ 51 10721
+ 51 10723
= 10995 216
refl 10994
law 10997
subst 10996 10721 10598 10750 10998
= 10992 10754
refl 10991
law 11001
subst 11000 9158 51 9173 11002
subst 10993 10994 10868 10999 11003
spec 9180 10598 9181
subst 10990 10991 10868 11004 11005
refl 10960
law 11007
subst 10989 10921 10868 11006 11008
subst 10963 10964 10933 10987 11009
spec 7186 10868 10777
subst 10931 10960 10933 11010 11011
subst 10931 10933 10875 10958 11012
refl 10928
law 11014
subst 10930 10922 10875 11013 11015
+ 1 10925
= 10926 11017
refl 10923
law 11019
subst 11018 10921 10868 11006 11020
subst 10927 10928 10876 11016 11021
* 10870 1
+ 55 7184
= 11023 11024
spec 7187 216 7188
spec 11025 10868 11026
subst 10873 10923 10876 11022 11027
subst 10873 10876 10410 10920 11028
* 193 1
s 11030
* 10867 11031
* 10870 10400
= 11033 11023
= 10400 1
+ 10598 51
+ 10602 51
= 11037 1
+ 51 10393
+ 1 11039
spec 8520 10393 8522
+ 10393 51
+ 1 11042
+ 339 51
+ 5 11044
= 11045 8
= 10465 10802
spec 15 10393 1112
spec 11047 51 11048
refl 11043
law 11050
subst 11046 11042 11039 11049 11051
spec 10638 51 10639
subst 11038 11043 11040 11052 11053
subst 11038 11040 10868 11041 11054
s 10598
= 1 11037
+ 10598 0
s 11058
+ 10602 0
s 11060
= 11061 193
add0 10598
law 11063
refl 11059
law 11065
subst 11062 11058 10598 11064 11066
addS 10598 0
law 11068
subst 11038 11059 11056 11067 11069
refl 11036
law 11071
subst 11057 11036 11056 11070 11072
= 10400 193
= 10399 1
* 216 1
* 7183 5
= 11077 1
+ 55 10393
+ 7491 339
= 11080 10802
refl 11079
law 11082
subst 11081 55 1 7588 11083
spec 7186 1 10777
subst 11078 11079 10598 11084 11085
= 10399 64
refl 11030
law 11088
subst 11087 193 216 9645 11089
subst 11075 11076 10598 11086 11090
refl 11031
law 11092
subst 11074 11030 10598 11091 11093
subst 11035 11056 11036 11073 11094
subst 11035 11036 10868 11055 11095
refl 11032
law 11097
subst 11034 11031 10868 11096 11098
* 1 10400
= 10401 11100
s 193
= 10398 1
+ 216 51
+ 7183 51
= 11105 1
+ 51 9626
+ 51 9594
= 11108 216
refl 11107
law 11110
subst 11109 9626 216 9628 11111
spec 9032 51 9622
subst 11106 11107 10867 11112 11113
s 216
= 1 11105
+ 216 0
s 11117
+ 7183 0
s 11119
= 11120 193
add0 216
law 11122
refl 11118
law 11124
subst 11121 11117 216 11123 11125
addS 216 0
law 11127
subst 11106 11118 11115 11126 11128
refl 11104
law 11130
subst 11116 11104 11115 11129 11131
= 10398 193
refl 11102
law 11134
subst 11133 193 216 9645 11135
subst 11103 11115 11104 11132 11136
subst 11103 11104 10867 11114 11137
* 11102 11031
refl 11139
law 11140
subst 11101 11102 10867 11138 11141
subst 10402 11032 10869 11099 11142
subst 10402 10869 10410 11029 11143
subst 10402 10410 10413 10866 11144
subst 10396 193 5 10397 11145
mp 10389 10390 11146
intro 11147
mp 10386 1112 11148
intro 11149
gen 11150
mp 196 10379 11151
intro 11152
dne 11153
intro 11154
gen 11155
mp 347 10377 11156
intro 11157
spec 198 1 1112
imp 283 1202
spec 189 0 1112
spec 11160 1 11161
mp 283 11162 1112
subst 842 1 0 1112 3225
mp 1201 11163 11164
intro 11165
mp 192 11159 11166
intro 11167
gen 11168
mp 338 11158 11169
intro 11170
= 8 222
imp 11172 89
all 11173
imp 11174 89
imp 11175 322
imp 283 11176
all 11177
imp 11178 326
imp 11179 89
imp 11180 89
imp 283 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 334 11186
all 11187
imp 1235 322
imp 283 11189
all 11190
imp 11191 200
imp 11192 89
imp 11193 89
imp 283 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
ind 334
= 59 168
imp 11201 89
all 11202
imp 11203 89
imp 1235 11204
imp 283 11205
all 11206
imp 102 89
imp 11207 11208
imp 11209 89
imp 11210 89
imp 220 11211
imp 11212 89
spec 11197 193 1112
mp 220 1112 9563
= 216 0
imp 11216 89
all 11217
imp 11218 89
spec 181 0 1112
imp 108 283
imp 279 11221
all 11222
spec 125 51 1112
spec 11223 1 11224
spec 11222 0 11225
mp 283 11226 1112
mp 1235 11227 1112
mp 11219 11220 11228
intro 11229
dne 11230
intro 11231
intro 11232
gen 11233
mp 11207 1112 11234
mp 102 11235 5581
intro 11236
mp 11210 11215 11237
intro 11238
mp 11213 11214 11239
intro 11240
mp 11199 11200 11241
= 8 561
imp 11243 89
all 11244
imp 11245 89
imp 11246 322
imp 283 11247
all 11248
imp 635 89
imp 11249 11250
imp 11251 89
imp 11252 89
imp 283 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
* 5 168
= 216 11259
imp 11260 89
all 11261
imp 11262 89
* 17 222
= 59 11264
imp 11265 89
all 11266
imp 11267 89
imp 11175 11268
imp 283 11269
all 11270
= 113 11259
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11271 11276
imp 11277 89
imp 11278 89
imp 11263 11279
imp 11280 89
spec 11256 10844 1112
= 216 168
imp 11283 89
all 11284
imp 11285 89
spec 290 1 1112
spec 289 6 11287
mp 283 11288 1112
spec 220 5 1112
mp 11286 11289 11290
mp 11263 1112 11291
= 1 168
imp 11293 89
= 70 112
imp 11295 89
all 11296
imp 11297 89
= 70 148
imp 11299 89
all 11300
imp 11301 89
imp 11298 11302
spec 303 1 1112
spec 302 5 11304
spec 11303 168 11305
imp 363 416
imp 283 11307
spec 11308 1 1112
mp 283 11309 1112
spec 305 17 2446
spec 209 168 6318
mp 11175 11312 1112
mp 11294 11313 1112
mp 226 11311 11314
mp 318 11310 11315
mp 322 11306 11316
mp 11268 1112 11317
intro 11318
= 64 11259
spec 11266 5 1112
= 8986 11264
subst 842 1 168 1112 3225
* 1 222
= 227 11324
spec 66 168 1112
spec 11325 5 11326
subst 11322 168 1 11323 11327
mp 11320 11321 11328
intro 11329
mp 11268 1112 11330
intro 11331
mp 11294 11319 11332
intro 11333
dne 11334
intro 11335
intro 11336
gen 11337
mp 11271 1112 11338
= 8 11259
imp 11340 89
all 11341
imp 11342 89
spec 4868 1 4869
spec 6477 10844 11344
mp 121 11345 1112
spec 313 1 1112
spec 312 6 11347
mp 11286 11348 11290
mp 11343 11346 11349
mp 11275 11339 11350
intro 11351
mp 11278 11292 11352
intro 11353
mp 11281 11282 11354
intro 11355
intro 11356
mp 121 1112 1112
intro 11358
intro 11359
mp 327 1112 11360
intro 11361
dne 11362
mp 121 11357 11363
intro 11364
mp 325 1112 1112
intro 11366
intro 11367
mp 327 1112 11368
intro 11369
dne 11370
mp 325 11365 11371
intro 11372
mp 328 1112 1112
intro 11374
intro 11375
mp 330 1112 11376
intro 11377
dne 11378
mp 328 11373 11379
intro 11380
mp 330 1112 5028
intro 11382
dne 11383
mp 283 11381 11384
intro 11385
mp 331 11386 1112
mp 11258 1112 11387
intro 11388
gen 11389
mp 333 1112 11390
intro 11391
dne 11392
intro 11393
gen 11394
mp 11188 11242 11395
gen 11396
mp 336 11171 11397
intro 11398
+ 7018 1
= 11400 69
imp 11401 89
all 11402
imp 11403 89
= 25 7018
imp 11405 89
all 11406
imp 11407 89
= 113 7872
imp 11409 89
all 11410
imp 11411 89
+ 7872 1
= 11413 5
imp 11414 89
all 11415
imp 11416 89
imp 11417 121
imp 11412 11418
spec 6478 7015 6479
spec 11419 59 11420
= 5 7015
spec 6325 7015 6326
= 1 7018
refl 7015
law 11425
subst 11424 7015 5 7041 11426
mp 11422 11423 11427
mp 11408 11421 11428
= 11413 148
imp 11430 89
all 11431
imp 11432 89
imp 283 11433
imp 8689 11434
= 147 7883
imp 11436 89
all 11437
imp 11438 89
imp 108 11439
imp 6529 11440
all 11441
= 2318 112
imp 11443 89
all 11444
imp 11445 89
* 364 17
+ 11447 1
= 11448 148
imp 11449 89
all 11450
imp 11451 89
imp 108 11452
imp 11446 11453
all 11454
all 11455
spec 157 5 1112
spec 11456 5 11457
spec 11442 51 11458
spec 11435 1 11459
mp 5059 11460 5061
mp 283 11461 1112
mp 11404 11429 11462
intro 11463
gen 11464
gen 11465
mp 314 11399 11466
intro 11467
+ 9596 1
= 11469 9594
imp 11470 89
all 11471
imp 11472 89
= 7750 18
imp 11474 89
all 11475
imp 11476 89
imp 11477 6475
all 11478
spec 166 5 1112
spec 11479 1 11480
spec 164 51 11481
= 169 9594
imp 11483 89
all 11484
imp 11485 89
= 11469 168
imp 11487 89
all 11488
imp 11489 89
+ 8035 1
= 11491 222
imp 11492 89
all 11493
imp 11494 89
= 11491 5
imp 11496 89
all 11497
imp 11498 89
imp 1162 11499
imp 11495 11500
+ 7196 1
= 11502 17
imp 11503 89
all 11504
imp 11505 89
= 11502 5
imp 11507 89
all 11508
imp 11509 89
imp 108 11510
imp 11506 11511
all 11512
spec 125 9594 1112
spec 11513 6 11514
spec 11501 9626 11515
= 9594 6
imp 9598 11499
spec 110 9594 1112
spec 11518 6 11519
refl 6
law 11521
subst 11293 6 7183 9615 11522
subst 9598 7183 6 11523 9595
mp 11517 11520 11524
mp 11490 11516 11525
= 7 9594
imp 11527 89
all 11528
imp 11529 89
= 665 168
imp 11531 89
all 11532
imp 11533 89
imp 186 1162
imp 11534 11535
spec 3726 193 3727
spec 11536 9626 11537
mp 173 11538 1112
= 193 9626
imp 9625 186
spec 110 193 1112
spec 11541 9626 11542
subst 9629 9626 216 9628 9643
subst 9625 216 9626 11544 9645
mp 11540 11543 11545
mp 11530 11539 11546
mp 11486 11526 11547
mp 11473 11482 11548
intro 11549
gen 11550
gen 11551
mp 307 11468 11552
intro 11553
= 7529 348
imp 11555 89
all 11556
imp 11557 89
* 112 64
= 11559 69
spec 11556 64 1112
* 127 7682
= 11562 1
* 292 5
* 7883 17
= 11565 8986
refl 11564
law 11567
subst 11566 292 17 1112 11568
= 1 11565
spec 8392 1 8393
spec 7918 5 11571
subst 11570 11564 11559 11572 11568
subst 11563 11564 69 11569 11573
mp 11560 11561 11574
intro 11575
mp 11558 1112 11576
intro 11577
gen 11578
mp 295 1112 11579
intro 11580
dne 11581
intro 11582
gen 11583
gen 11584
gen 11585
mp 304 11554 11586
intro 11587
+ 9158 1
= 11589 69
imp 11590 89
all 11591
imp 11592 89
= 216 9158
imp 11594 89
all 11595
imp 11596 89
= 11589 5
imp 11598 89
all 11599
imp 11600 89
imp 11601 283
imp 11597 11602
spec 11223 9158 11224
spec 11603 59 11604
= 51 9158
= 51 1
imp 11607 283
spec 110 51 1112
spec 11608 9158 11609
= 1 9158
refl 9158
law 11612
subst 11611 9158 51 9173 11613
mp 11606 11610 11614
mp 11597 11605 11615
= 11589 148
imp 11617 89
all 11618
imp 11619 89
imp 283 11620
imp 493 11621
= 6548 7883
imp 11623 89
all 11624
imp 11625 89
imp 108 11626
imp 359 11627
all 11628
spec 6563 5 6564
spec 11629 51 11630
spec 11622 1 11631
mp 279 11632 1112
mp 283 11633 1112
mp 11593 11616 11634
intro 11635
intro 11636
gen 11637
gen 11638
mp 291 11588 11639
intro 11640
imp 255 89
all 11642
= 5599 17
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 616 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
* 193 5
spec 239 11654 1112
spec 11653 17 11655
imp 624 89
all 11657
imp 11658 89
spec 11657 1 1112
imp 5606 624
* 381 1
+ 11662 5
= 11663 512
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 1288 11668
imp 11669 89
imp 11670 1297
all 11671
= 248 519
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 246 11677
imp 11678 89
= 519 257
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 246 11684
imp 11685 89
imp 11679 11686
all 11687
all 11688
spec 268 112 1112
spec 11689 17 11690
spec 11672 5 11691
spec 11661 1 11692
mp 255 11693 1112
mp 264 11660 11694
intro 11695
mp 11659 1112 11696
intro 11697
gen 11698
mp 11643 11656 11699
intro 11700
dne 11701
gen 11702
gen 11703
gen 11704
mp 275 11641 11705
intro 11706
mp 254 1112 5745
intro 11708
dne 11709
mp 246 1112 11710
mp 252 1112 1112
intro 11712
intro 11713
mp 254 1112 11714
intro 11715
dne 11716
spec 464 1 1112
= 1 5758
subst 11719 248 127 1112 5768
subst 3002 248 257 5769 11720
mp 258 11718 11721
intro 11722
mp 466 1112 11723
intro 11724
gen 11725
mp 251 11717 11726
intro 11727
dne 11728
mp 261 11711 11729
intro 11730
intro 11731
gen 11732
gen 11733
gen 11734
gen 11735
mp 269 11707 11736
intro 11737
= 228 168
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 226 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 238 11748
all 11749
+ 10380 5
= 11751 0
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 3633 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
ind 238
+ 58 0
= 11763 0
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 220 11768
imp 11769 89
spec 11759 0 1112
* 193 0
+ 11772 0
= 11773 0
spec 11765 0 1112
* 6 0
+ 11776 0
= 11777 1
mul0 193
law 11779
add0 11772
law 11781
subst 11778 11772 0 11780 11782
mp 11774 11775 11783
intro 11784
mp 11767 11215 11785
intro 11786
mp 11770 11771 11787
intro 11788
mp 11761 11762 11789
+ 571 5
= 11791 222
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 920 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
mp 232 1112 1112
intro 11802
intro 11803
mp 234 1112 11804
intro 11805
dne 11806
+ 5806 5
= 11808 561
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 2445 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
= 6 222
imp 11819 89
s 168
+ 11821 1
= 11822 561
imp 11823 89
all 11824
imp 11825 89
+ 571 168
= 11827 222
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
spec 11816 6 1112
imp 9593 89
s 222
+ 11837 1
= 11838 5
imp 11839 89
all 11840
imp 11841 89
imp 11836 11842
imp 1162 11843
spec 210 6 1112
spec 11844 222 11845
mp 1271 11846 1112
mp 11820 11847 1112
mp 11826 1112 11848
+ 227 6
= 11850 168
spec 11829 1 1112
+ 568 168
= 11853 1
s 228
s 5790
= 11856 193
refl 11855
law 11858
subst 11857 228 17 1112 11859
addS 227 5
law 11861
subst 11854 11855 168 11860 11862
mp 11851 11852 11863
intro 11864
mp 11831 11849 11865
intro 11866
mp 11834 11835 11867
intro 11868
mp 11818 1112 11869
intro 11870
+ 571 0
= 11872 222
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 6537 11877
imp 11878 89
spec 11816 0 1112
spec 220 112 1112
mp 6537 1112 11881
* 222 193
+ 11883 0
= 11884 168
spec 11874 193 1112
+ 6220 0
= 11887 1
+ 227 222
= 6064 1
+ 64 1
+ 64 168
= 11891 11892
= 1 561
subst 11293 6 222 1112 11522
refl 222
law 11896
subst 11894 222 6 11895 11897
+ 58 6
refl 11899
law 11900
subst 11893 6 222 11898 11901
subst 11890 11850 168 11863 11902
mulS 222 1
law 11904
add0 11883
law 11906
subst 11888 11883 11889 11905 11907
subst 11888 11889 168 11903 11908
mp 11885 11886 11909
intro 11910
mp 11876 11882 11911
intro 11912
mp 11879 11880 11913
intro 11914
mp 11818 1112 11915
intro 11916
mp 11820 11871 11917
intro 11918
dne 11919
mp 11818 1112 11920
intro 11921
gen 11922
mp 231 11807 11923
intro 11924
dne 11925
intro 11926
mp 234 1112 5953
intro 11928
dne 11929
mp 226 11927 11930
mp 11801 1112 11931
intro 11932
gen 11933
mp 237 1112 11934
intro 11935
dne 11936
intro 11937
gen 11938
mp 11750 11790 11939
gen 11940
mp 240 11738 11941
intro 11942
imp 97 220
spec 175 0 1112
spec 11944 1 11945
mp 97 11946 1219
gen 11947
mp 221 11943 11948
intro 11949
spec 3726 1 3727
spec 1164 5 11951
spec 3301 1 3302
mp 108 11953 1112
mp 187 11954 1112
mp 186 11952 11955
mp 204 11956 1112
mp 3708 3709 11957
intro 11958
dne 11959
intro 11960
intro 11961
gen 11962
gen 11963
mp 215 11950 11964
intro 11965
mp 192 11159 1112
= 562 112
imp 11968 89
all 11969
imp 11970 89
spec 11969 1 1112
+ 561 5
= 11973 1
= 1 133
refl 135
law 11976
subst 11975 135 17 1112 11977
subst 891 17 135 11978 1237
= 11973 128
+ 51 4875
+ 112 193
+ 127 6
= 1 11983
= 11983 1
+ 112 216
+ 127 7183
= 11987 1
+ 51 113
+ 51 4680
= 11990 216
spec 7421 1 7422
refl 11989
law 11993
subst 11991 113 4875 11992 11994
+ 127 216
+ 51 128
= 11996 11997
spec 7433 51 7434
spec 11998 1 11999
subst 11988 11989 11981 11995 12000
= 11983 128
refl 11982
law 12003
subst 12002 193 216 9645 12004
subst 11985 11986 11981 12001 12005
subst 11984 11982 11981 12006 12004
+ 7827 1
+ 7164 5
= 12009 1
+ 7164 1
= 12011 11997
spec 9033 112 9034
spec 12012 1 12013
subst 12010 11989 11981 11995 12014
= 11973 13
refl 665
law 12017
subst 12016 222 7827 8053 12018
subst 11974 12008 11981 12015 12019
subst 11974 11981 11982 12007 12020
subst 11980 193 5 10397 12021
subst 11974 135 17 11979 12022
mp 1155 11972 12023
intro 12024
mp 11971 1112 12025
intro 12026
gen 12027
mp 196 11967 12028
intro 12029
dne 12030
mp 1158 1112 12031
intro 12032
= 112 113
= 1 8039
refl 9601
law 12036
subst 12035 9601 17 10014 12037
subst 12034 0 1 11164 12038
subst 2492 25 5 1112 12039
mp 37 1112 12040
intro 12041
dne 12042
mp 1158 1112 12043
intro 12044
mp 192 12033 12045
intro 12046
dne 12047
mp 1158 1112 12048
intro 12049
gen 12050
mp 107 1112 12051
intro 12052
dne 12053
intro 12054
intro 12055
gen 12056
gen 12057
mp 211 11966 12058
intro 12059
imp 186 89
= 8 168
imp 12062 89
all 12063
imp 12064 89
imp 12061 12065
all 12066
imp 206 12067
all 12068
imp 97 89
imp 12070 1235
all 12071
ind 206
mp 97 1112 1219
intro 12074
dne 12075
intro 12076
gen 12077
mp 12072 12073 12078
= 25 222
imp 12080 89
all 12081
imp 12082 89
spec 175 1 1112
spec 174 17 12084
imp 11250 363
spec 12086 1 1112
= 562 6
imp 12088 89
all 12089
imp 12090 89
imp 635 12091
spec 175 17 1112
spec 12092 1 12093
mp 121 12094 1112
subst 2467 193 5 10397 12095
mp 1158 1112 12096
intro 12097
mp 326 12087 12098
mp 318 12085 12099
subst 11246 193 5 10397 12100
mp 12083 1112 12101
intro 12102
gen 12103
mp 196 11967 12104
intro 12105
dne 12106
mp 12065 1112 12107
intro 12108
spec 97 6 1112
subst 11175 0 1 11164 12110
mp 12065 1112 12111
intro 12112
mp 192 12109 12113
intro 12114
dne 12115
intro 12116
gen 12117
intro 12118
gen 12119
mp 12069 12079 12120
mp 207 12060 12121
intro 12122
= 193 0
imp 12124 89
= 6 193
imp 12126 89
all 12127
imp 12128 89
imp 12125 12129
imp 198 12130
all 12131
= 0 0
imp 12133 89
= 0 193
imp 12135 89
all 12136
imp 12137 89
imp 12134 12138
ind 198
mp 12133 1112 1211
intro 12141
dne 12142
intro 12143
mp 12139 12140 12144
= 193 193
spec 12127 1 1112
refl 193
law 12148
mp 12146 12147 12149
intro 12150
intro 12151
intro 12152
gen 12153
mp 12132 12145 12154
mp 199 12123 12155
intro 12156
mp 186 11952 1112
spec 110 1 1112
spec 109 5 12159
subst 839 5 1 1112 3263
mp 842 12160 12161
mp 204 12158 12162
mp 3708 3709 12163
intro 12164
intro 12165
gen 12166
gen 12167
mp 190 12157 12168
intro 12169
nz 1
law 12171
+ 5 193
= 12173 9599
+ 1 6
= 12175 9631
= 6 0
imp 12176 12177
+ 1 168
= 12179 13
= 168 5
imp 12180 12181
all 12182
spec 46 193 1112
spec 12183 0 12184
spec 12178 5 12185
+ 17 6
= 12187 1
= 1 9601
refl 9599
law 12190
subst 12189 9599 5 9605 12191
subst 9577 5 9599 12192 1112
+ 17 7183
= 12194 1
+ 17 216
= 12196 9587
spec 7274 51 7275
spec 12197 1 12198
subst 12195 8519 9574 9585 12199
= 12187 25
refl 12173
law 12202
subst 12201 193 216 9645 12203
subst 12188 8518 9574 12200 12204
subst 12188 9574 7 9620 12205
subst 12188 7 9599 12193 12206
mp 12174 12186 12207
mp 12124 12172 12208
mp 89 1112 12209
intro 12210
gen 12211
mp 179 1112 12212
intro 12213
dne 12214
intro 12215
gen 12216
mp 182 12170 12217
intro 12218
spec 11532 1 1112
+ 222 5
= 12221 193
= 1 135
refl 25
law 12224
subst 12223 25 5 1112 12225
subst 839 5 25 12226 3263
= 12221 1
+ 51 42
s 25
s 135
= 1 12231
= 12231 1
+ 42 51
+ 5 112
+ 12235 51
= 12236 1
+ 1 9578
spec 8520 17 8522
+ 1 9596
+ 5 8035
= 12241 8
refl 12240
law 12243
subst 12242 9596 9578 10009 12244
+ 12235 1
= 12246 7272
spec 22 17 6964
spec 12247 51 12248
subst 12237 12240 12238 12245 12249
subst 12237 12238 12229 12239 12250
s 42
= 1 12236
+ 42 0
s 12254
+ 12235 0
s 12256
= 12257 193
add0 42
law 12259
refl 12255
law 12261
subst 12258 12254 42 12260 12262
addS 42 0
law 12264
subst 12237 12255 12252 12263 12265
refl 12234
law 12267
subst 12253 12234 12252 12266 12268
= 12231 193
spec 4876 1 4877
refl 12230
law 12272
subst 12270 25 42 12271 12273
subst 12233 12252 12234 12269 12274
subst 12233 12234 12229 12251 12275
subst 12232 12230 12229 12276 12273
+ 7827 5
= 12278 1
+ 51 135
= 12280 216
refl 9587
law 12282
subst 12281 25 42 12271 12283
= 12008 11989
spec 9033 17 9034
spec 12285 1 12286
subst 12279 9587 12229 12284 12287
= 12221 13
refl 169
law 12290
subst 12289 168 9578 10024 12291
subst 12228 9586 12229 12288 12292
subst 12228 12229 12230 12277 12293
subst 12222 25 5 12227 12294
mp 170 12220 12295
intro 12296
mp 11534 1112 12297
intro 12298
gen 12299
mp 107 1112 12300
intro 12301
dne 12302
intro 12303
gen 12304
gen 12305
mp 176 12219 12306
intro 12307
spec 130 1 1112
+ 113 5
= 12310 18
= 7750 113
= 4680 112
imp 12312 12313
= 4543 8
= 4542 5
imp 12315 12316
all 12317
spec 40 113 1112
spec 12318 17 12319
spec 12314 5 12320
+ 4680 17
= 12322 1
+ 1 12235
+ 133 5
= 1 12325
= 12325 1
+ 17 127
+ 12328 5
= 12329 1
+ 5 4875
spec 32 112 7290
+ 17 4680
= 12333 25
refl 7272
law 12335
subst 12334 113 4875 11992 12336
+ 12328 1
+ 17 128
= 12338 12339
spec 6921 112 6922
spec 12340 1 12341
subst 12330 7272 12331 12337 12342
subst 12330 12331 12324 12332 12343
= 12325 13
spec 7421 5 7422
refl 159
law 12347
subst 12345 135 12235 12346 12348
subst 12327 12246 12324 12344 12349
subst 12326 159 12324 12350 12348
+ 4875 5
+ 5 127
+ 12353 17
= 12354 1
+ 1 135
+ 5 133
= 12357 8
refl 12356
law 12359
subst 12358 135 12235 12346 12360
+ 12353 1
= 12362 7442
spec 22 112 6964
spec 12363 5 12364
subst 12355 12356 12324 12361 12365
= 12322 42
refl 12310
law 12368
subst 12367 113 4875 11992 12369
subst 12323 12352 12324 12366 12370
subst 12323 12324 159 12351 12371
subst 12323 159 18 1112 12372
mp 12311 12321 12373
mp 114 12309 12374
intro 12375
mp 132 1112 12376
intro 12377
gen 12378
mp 162 1112 12379
intro 12380
dne 12381
intro 12382
gen 12383
gen 12384
gen 12385
mp 167 12308 12386
intro 12387
* 364 112
+ 12389 1
= 12390 146
imp 12391 89
all 12392
imp 12393 89
* 512 127
+ 12395 1
= 12396 12389
imp 12397 89
all 12398
imp 12399 89
+ 7658 7529
+ 12389 12401
= 12402 146
spec 12398 12401 1112
+ 7683 64
+ 12395 12405
= 12406 8176
= 1 6805
refl 475
law 12409
subst 12408 475 127 1112 12410
subst 773 127 475 12411 5761
* 6805 5
+ 7683 12413
+ 12395 12414
* 6805 1
= 12415 12416
= 1 4680
refl 113
law 12419
subst 12418 113 17 1112 12420
subst 891 17 113 12421 1237
= 12415 1
+ 7658 7798
+ 6845 12424
+ 64 12425
* 475 113
* 6805 4680
= 1 12428
= 12428 1
+ 5 364
* 12431 4875
+ 17 512
* 12433 12353
= 12434 1
+ 64 7658
+ 6845 7798
+ 12436 12437
+ 7682 7683
* 127 512
+ 6864 12440
+ 12439 12441
= 12442 1
+ 7658 12437
+ 64 12444
+ 7683 12441
+ 7682 12446
= 12447 7701
+ 7683 6891
+ 6864 9018
= 12449 12450
spec 10068 6845 10069
spec 12451 7798 12452
refl 12445
law 12454
subst 12448 12444 12425 12453 12455
+ 12439 1
+ 7682 9018
= 12457 12458
spec 7818 7658 7819
spec 12459 12437 12460
subst 12443 12445 12426 12456 12461
* 5 4875
* 364 4875
+ 12463 12464
* 17 12353
* 512 12353
+ 12466 12467
= 12468 1
+ 12436 12464
+ 12439 12467
= 12471 12457
= 12467 1
+ 7180 12389
+ 7502 12395
= 12475 1
+ 6845 12389
+ 6864 12395
= 12478 6891
spec 7509 112 7510
refl 12477
law 12481
subst 12479 12389 7798 12480 12482
+ 1 12395
= 12475 12484
refl 12474
law 12486
subst 12485 7180 6845 7511 12487
subst 12476 12477 12437 12483 12488
* 512 8
+ 7502 7508
= 12490 12491
* 519 8
* 519 5
+ 12494 10212
= 12493 12495
all 12496
spec 74 364 1112
spec 12497 1 12498
spec 12492 112 12499
subst 12473 12474 12437 12489 12500
refl 12470
law 12502
subst 12472 12464 12437 12501 12503
+ 1 12467
= 12468 12505
= 12466 1
+ 59 7658
+ 69 7683
= 12509 9888
refl 12508
law 12511
subst 12510 59 64 9078 12512
spec 7032 1 7033
spec 72 112 12514
subst 12507 12508 12436 12513 12515
refl 12465
law 12517
subst 12506 12463 12436 12516 12518
subst 12469 12470 12438 12504 12519
* 12433 1
+ 70 7508
= 12521 12522
* 135 1
+ 292 59
= 12524 12525
all 12526
spec 80 5 1112
spec 12527 364 12528
spec 12523 4875 12529
subst 12435 12465 12438 12520 12530
subst 12435 12438 12426 12462 12531
* 12431 113
* 12433 4680
= 12534 12521
refl 12533
law 12536
subst 12535 113 4875 11992 12537
* 1 4680
= 12428 12539
spec 7126 5 7127
refl 12427
law 12542
subst 12540 475 12431 12541 12543
subst 12430 12533 12432 12538 12544
subst 12430 12432 12426 12532 12545
subst 12429 12427 12426 12546 12543
+ 6845 7658
+ 64 12548
+ 7798 12549
+ 6864 7683
+ 7682 12551
+ 12440 12552
= 12553 1
+ 7798 12548
+ 64 12555
+ 12440 12551
+ 7682 12557
= 12558 7701
= 12557 1
+ 7798 7658
+ 6845 12561
+ 12440 7683
+ 6864 12563
= 12564 6891
+ 12440 1
+ 1 12440
= 12566 12567
spec 15 7798 1112
spec 12568 7658 12569
refl 12562
law 12571
subst 12565 12561 12424 12570 12572
+ 12440 6891
+ 6864 12566
= 12574 12575
* 364 519
+ 12577 8
+ 12577 1
+ 5 12579
= 12578 12580
all 12581
spec 34 7798 1112
spec 12582 6845 12583
spec 12576 7658 12584
subst 12560 12562 12425 12573 12585
refl 12556
law 12587
subst 12559 12555 12425 12586 12588
+ 12440 7701
+ 7682 12566
= 12590 12591
spec 12582 64 12583
spec 12592 12548 12593
subst 12554 12556 12426 12589 12594
* 475 1
+ 7658 12596
+ 7798 12597
+ 12440 12414
= 12599 12566
= 12414 1
+ 64 6845
+ 7658 12602
+ 7682 6864
+ 7683 12604
= 12605 1
+ 7658 6845
+ 64 12607
+ 7683 6864
+ 7682 12609
= 12610 7701
spec 9889 6845 9890
refl 12608
law 12613
subst 12611 12607 12548 12612 12614
+ 7683 7701
= 12616 12458
spec 10068 64 10069
spec 12617 6845 12618
subst 12606 12608 12549 12615 12619
= 12414 9018
= 12413 1
* 12431 1
* 12433 5
= 12624 1
+ 59 7180
+ 69 7502
= 12627 1
+ 64 7180
+ 7682 7502
= 12630 7701
refl 12629
law 12632
subst 12631 7180 6845 7511 12633
= 12627 7515
refl 12626
law 12636
subst 12635 59 64 9078 12637
subst 12628 12629 12602 12634 12638
spec 12523 1 12529
subst 12625 12626 12602 12639 12640
= 12413 64
refl 12596
law 12643
subst 12642 475 12431 12541 12644
subst 12622 12623 12602 12641 12645
refl 12597
law 12647
subst 12621 12596 12602 12646 12648
subst 12601 12603 12549 12620 12649
refl 12598
law 12651
subst 12600 12597 12549 12650 12652
+ 1 12414
= 12415 12654
+ 12389 12597
refl 12656
law 12657
subst 12655 12389 7798 12480 12658
subst 12423 12598 12550 12653 12659
subst 12423 12550 12426 12595 12660
subst 12423 12426 12427 12547 12661
subst 12417 113 17 12422 12662
subst 12407 475 127 12412 12663
mp 12403 12404 12664
intro 12665
mp 12400 1112 12666
intro 12667
gen 12668
mp 116 1112 12669
intro 12670
dne 12671
mp 12394 1112 12672
intro 12673
gen 12674
mp 131 1112 12675
intro 12676
dne 12677
intro 12678
intro 12679
gen 12680
gen 12681
gen 12682
gen 12683
mp 158 12388 12684
intro 12685
+ 364 112
+ 12687 1
= 12688 133
imp 12689 89
all 12690
imp 12691 89
+ 512 127
+ 12693 1
= 12694 12687
imp 12695 89
all 12696
imp 12697 89
+ 12687 8
= 12699 133
spec 12696 8 1112
+ 12693 18
= 12702 4875
+ 6805 1
= 12702 12704
= 12702 1
+ 112 364
+ 5 12707
+ 1 12708
+ 475 113
+ 6805 4680
= 1 12711
= 12711 1
+ 12431 4875
+ 12433 12353
= 12715 1
+ 1 12707
+ 5 12717
spec 32 12707 7290
+ 364 4875
+ 5 12720
+ 512 12353
+ 17 12722
= 12723 25
= 12722 1
+ 1 12687
+ 5 12693
= 12727 8
spec 7126 112 7127
refl 12726
law 12730
subst 12728 12687 12707 12729 12731
+ 512 8
+ 5 1719
= 12733 12734
+ 519 8
+ 5 1724
= 12736 12737
all 12738
spec 34 364 1112
spec 12739 1 12740
spec 12735 112 12741
subst 12725 12726 12717 12732 12742
refl 12721
law 12744
subst 12724 12720 12717 12743 12745
+ 12433 1
+ 17 1719
= 12747 12748
spec 6921 364 6922
spec 12749 4875 12750
subst 12716 12721 12718 12746 12751
subst 12716 12718 12709 12719 12752
+ 12431 113
+ 12433 4680
= 12755 12747
refl 12754
law 12757
subst 12756 113 4875 11992 12758
+ 1 4680
= 12711 12760
refl 12710
law 12762
subst 12761 475 12431 12541 12763
subst 12713 12754 12714 12759 12764
subst 12713 12714 12709 12753 12765
subst 12712 12710 12709 12766 12763
+ 12707 13
+ 127 512
+ 12769 6973
= 12770 1
+ 1 12431
+ 112 12772
+ 5 12433
+ 127 12774
= 12775 1
+ 112 12431
+ 1 12777
+ 127 12433
+ 5 12779
= 12780 8
+ 127 25
= 12782 12339
spec 7433 5 7434
spec 12783 364 12784
refl 12778
law 12786
subst 12781 12777 12708 12785 12787
spec 7443 12431 7444
subst 12776 12778 12709 12788 12789
+ 364 13
+ 112 12791
+ 512 6973
+ 127 12793
= 12794 128
= 12793 1
+ 1 475
+ 5 6805
= 12798 8
refl 12797
law 12800
subst 12799 475 12431 12541 12801
spec 12735 5 12741
subst 12796 12797 12772 12802 12803
refl 12792
law 12805
subst 12795 12791 12772 12804 12806
+ 12769 1
+ 127 1719
= 12808 12809
+ 475 1
= 12811 7430
all 12812
spec 23 112 1112
spec 12813 364 12814
spec 12810 13 12815
subst 12771 12792 12773 12807 12816
subst 12771 12773 12709 12790 12817
+ 12707 8
+ 12769 18
= 12820 12808
refl 12819
law 12822
subst 12821 8 13 7232 12823
+ 1 18
= 12702 12825
refl 12699
law 12827
subst 12826 12687 12707 12729 12828
subst 12706 12819 12768 12824 12829
subst 12706 12768 12709 12818 12830
subst 12706 12709 12710 12767 12831
subst 12705 113 17 12422 12832
subst 12703 475 127 12412 12833
mp 12700 12701 12834
intro 12835
mp 12698 1112 12836
intro 12837
gen 12838
mp 116 1112 12839
intro 12840
dne 12841
mp 12692 1112 12842
intro 12843
gen 12844
mp 131 1112 12845
intro 12846
dne 12847
intro 12848
intro 12849
gen 12850
gen 12851
gen 12852
gen 12853
mp 145 12686 12854
intro 12855
= 7441 17
spec 11444 8 1112
+ 364 18
= 12859 1
= 12859 13
= 1 4542
subst 12862 4680 112 1112 4687
subst 971 112 4680 12863 1266
+ 1 12353
+ 4542 5
= 1 12866
= 12866 1
+ 4872 5
= 12869 1
+ 5 5792
spec 32 127 7290
+ 17 475
= 12873 25
spec 7197 1 7198
refl 7442
law 12876
subst 12874 128 5792 12875 12877
+ 4872 1
+ 17 2318
= 12879 12880
spec 6921 127 6922
spec 12881 1 12882
subst 12870 7442 12871 12878 12883
subst 12870 12871 12865 12872 12884
= 12866 13
spec 7197 5 7198
refl 7750
law 12888
subst 12886 4680 12353 12887 12889
subst 12868 12362 12865 12885 12890
subst 12867 7750 12865 12891 12889
+ 127 13
+ 364 6973
= 12894 1
+ 5 4542
= 12896 8
refl 12760
law 12898
subst 12897 4680 12353 12887 12899
all 12735
spec 34 127 1112
spec 12901 1 12902
spec 7432 5 12903
subst 12895 12760 12865 12900 12904
= 12859 2318
refl 7441
law 12907
subst 12906 8 13 7232 12908
subst 12860 12893 12865 12905 12909
subst 12860 12865 7750 12892 12910
subst 12861 4680 112 12864 12911
subst 12860 113 17 12422 12912
mp 12857 12858 12913
intro 12914
mp 11446 1112 12915
intro 12916
gen 12917
mp 116 1112 12918
intro 12919
dne 12920
mp 6475 1112 12921
intro 12922
gen 12923
mp 116 1112 12924
intro 12925
dne 12926
intro 12927
intro 12928
gen 12929
gen 12930
gen 12931
mp 126 12856 12932
intro 12933
= 9599 1
spec 106 0 1112
= 9601 1
subst 12937 5 1 1112 9605
mp 12935 12936 12938
intro 12939
intro 12940
gen 12941
gen 12942
mp 111 12934 12943
intro 12944
= 9626 193
spec 100 51 1112
= 1 6
subst 12948 193 216 9645 12149
subst 9630 216 193 12949 9628
mp 12946 12947 12950
intro 12951
gen 12952
mp 103 12945 12953
intro 12954
spec 95 1 1112
spec 3 1 1112
mp 3 12956 12957
intro 12958
gen 12959
mp 98 12955 12960
intro 12961
= 9631 1
spec 90 0 1112
mp 12963 12964 9635
intro 12965
gen 12966
mp 93 12962 12967
intro 12968
* 69 193
* 5 193
* 17 12971
= 12970 12972
imp 84 12973
all 12974
* 59 0
* 1 0
* 5 12977
= 12976 12978
ind 84
* 69 0
= 12981 1
* 5 0
* 17 0
= 12984 70
= 1 12983
mul0 1
law 12987
refl 12977
law 12989
subst 12986 12977 0 12988 12990
refl 12983
law 12992
subst 12985 0 12977 12991 12993
= 1 12984
mul0 5
law 12996
subst 12995 12983 0 12997 12993
subst 1201 12983 12978 12994 12998
mul0 59
law 13000
subst 12982 0 12978 12999 13001
mp 12979 12980 13002
* 348 6
= 13004 1
+ 82 69
* 348 5
+ 13007 348
= 13008 1
+ 83 69
+ 10319 348
= 13011 1
+ 59 5
* 17 13013
+ 69 17
* 112 13015
= 13016 292
* 17 6
= 1 13018
mulS 5 1
law 13020
refl 12971
law 13022
subst 13019 12971 13013 13021 13023
refl 13014
law 13025
subst 13017 13013 12971 13024 13026
= 1 13016
+ 69 1
* 112 13029
+ 10319 292
= 13030 13031
spec 7886 59 7887
spec 13032 5 13033
subst 13028 13014 13010 13034 13026
subst 13012 13014 12972 13027 13035
= 13008 9383
refl 13006
law 13038
subst 13037 82 83 1112 13039
subst 13009 13010 12972 13036 13040
mulS 69 1
law 13042
subst 13005 13006 12972 13041 13043
intro 13044
gen 13045
mp 12975 13003 13046
gen 13047
gen 13048
mp 87 12969 13049
intro 13050
+ 112 17
* 13052 5
= 13053 1
* 1 18
* 5 13052
= 13056 1
+ 8986 64
+ 7658 7682
= 13059 1
+ 70 64
+ 148 7682
+ 148 1
= 13062 13063
spec 66 1 1112
spec 65 5 13065
refl 13061
law 13067
subst 13064 64 59 13066 13068
+ 1 7682
= 13059 13070
spec 65 17 13065
refl 13058
law 13073
subst 13071 8986 70 13072 13074
subst 13060 13061 77 13069 13075
* 5 113
+ 7658 59
= 13077 13078
spec 73 17 7069
spec 13079 5 13080
subst 13057 13058 77 13076 13081
* 13052 1
* 1 13052
= 13083 13084
spec 66 18 1112
spec 13085 1 13086
subst 13054 13055 77 13082 13087
gen 13088
gen 13089
gen 13090
mp 81 13051 13091
intro 13092
* 17 12173
* 17 193
+ 69 13095
= 13094 13096
imp 72 13097
all 13098
* 5 9631
+ 59 12983
= 13100 13101
ind 72
* 17 9599
= 13104 1
= 69 1
+ 59 0
+ 69 0
= 13108 13029
refl 13107
law 13110
subst 13109 0 12983 12998 13111
= 1 13108
add0 59
law 13114
subst 13113 13107 59 13115 13111
subst 13106 13107 13101 13112 13116
= 13104 70
refl 13100
law 13119
subst 13118 9631 1 9635 13120
subst 13105 59 13101 13117 13121
mp 13102 13103 13122
* 112 12187
= 13124 1
* 17 9
s 18
* 112 13127
= 13128 1
+ 68 17
* 112 18
+ 13131 112
= 13132 1
+ 71 17
+ 348 148
+ 13135 112
= 13136 1
+ 70 17
+ 69 13138
+ 148 112
+ 348 13140
+ 348 1
= 13141 13142
* 112 6
= 1 13144
mulS 17 1
law 13146
refl 13095
law 13148
subst 13145 13095 13138 13147 13149
refl 13139
law 13151
subst 13143 13138 13095 13150 13152
+ 13135 1
+ 348 13063
= 13154 13155
+ 7653 5
+ 13157 1
+ 7653 8
= 13158 13159
all 13160
spec 23 69 1112
spec 13161 70 13162
spec 13156 17 13163
subst 13137 13139 13096 13153 13164
= 13132 4875
refl 13130
law 13167
subst 13166 68 71 1112 13168
subst 13133 13134 13096 13165 13169
mulS 17 8
law 13171
subst 13129 13130 13096 13170 13172
= 13124 292
addS 5 1
law 13175
refl 13094
law 13177
subst 13174 12173 9 13176 13178
subst 13125 13126 13096 13173 13179
intro 13180
gen 13181
mp 13099 13123 13182
gen 13183
gen 13184
mp 75 13093 13185
intro 13186
= 12971 11654
imp 65 13188
all 13189
= 12977 48
ind 65
= 12983 1
* 0 5
= 1 13194
spec 49 1 1112
refl 48
law 13197
subst 13195 48 0 13196 13198
subst 13193 0 48 13199 12988
mp 13191 13192 13200
= 13018 1
= 13015 1
+ 64 5
* 6 17
= 1 13205
spec 62 1 1112
spec 61 5 13207
refl 11654
law 13209
subst 13206 11654 13204 13208 13210
= 13015 42
refl 13013
law 13213
subst 13212 59 64 1112 13214
subst 13203 13204 11654 13211 13215
subst 13202 13013 11654 13216 13021
intro 13217
gen 13218
mp 13190 13201 13219
gen 13220
mp 67 13187 13221
intro 13222
* 6 193
+ 12971 193
= 13224 13225
imp 61 13226
all 13227
+ 12977 0
= 11772 13229
ind 61
= 11776 1
+ 12983 0
= 1 13233
add0 12977
law 13235
refl 13229
law 13237
subst 13234 13229 12977 13236 13238
subst 1201 12977 13229 13239 12991
subst 13232 0 13229 13240 11780
mp 13230 13231 13241
* 168 6
= 13243 1
+ 9853 168
= 13245 1
+ 60 6
+ 69 5
+ 13248 168
= 13249 1
+ 60 5
s 13251
+ 13248 17
s 13253
= 13254 1
+ 13013 1
s 13256
+ 13015 5
s 13258
= 13259 1
+ 13013 193
+ 13015 6
= 13262 12175
refl 13261
law 13264
subst 13263 13013 12971 13024 13265
= 1 13262
addS 13013 1
law 13268
subst 13267 13261 13257 13269 13265
subst 13260 13261 13225 13266 13270
= 13254 193
+ 13248 1
+ 13029 5
= 13273 13274
+ 445 1
+ 13142 5
= 13276 13277
all 13278
spec 29 59 1112
spec 13279 1 13280
spec 13275 5 13281
refl 13252
law 13283
subst 13272 13251 13256 13282 13284
subst 13255 13257 13225 13271 13285
addS 60 5
law 13287
subst 13250 13252 13225 13286 13288
= 13245 12179
subst 13290 58 60 1112 11901
subst 13246 13247 13225 13289 13291
mulS 6 1
law 13293
subst 13244 11899 13225 13292 13294
intro 13295
gen 13296
mp 13228 13242 13297
gen 13298
mp 63 13223 13299
intro 13300
* 51 193
= 13302 193
imp 56 13303
all 13304
* 51 0
= 13306 0
ind 56
mul0 51
law 13309
mp 13307 13308 13310
* 51 6
= 13312 1
+ 55 51
+ 7491 51
= 13315 1
+ 55 0
s 13317
+ 7491 0
s 13319
= 13320 1
s 55
s 7491
= 13323 193
refl 13322
law 13325
subst 13324 55 1 1112 13326
= 13320 193
add0 55
law 13329
refl 13318
law 13331
subst 13328 13317 55 13330 13332
subst 13321 13322 193 13327 13333
addS 55 0
law 13335
subst 13316 13318 193 13334 13336
mulS 51 1
law 13338
subst 13313 13314 193 13337 13339
intro 13340
gen 13341
mp 13305 13311 13342
mp 57 13301 13343
intro 13344
= 7015 1
+ 12977 1
+ 12983 5
= 13348 1
= 13348 13
refl 13347
law 13351
subst 13350 12977 0 12988 13352
subst 13349 2 1 12957 13353
mulS 1 0
law 13355
subst 13346 13347 1 13354 13356
gen 13357
mp 54 13345 13358
intro 13359
* 0 193
= 13361 0
imp 49 13362
all 13363
* 0 0
= 13365 0
ind 49
mul0 0
law 13368
mp 13366 13367 13369
* 0 6
= 13371 1
+ 48 0
+ 13194 0
= 13374 1
add0 48
law 13376
subst 13375 48 0 1112 13377
mulS 0 1
law 13379
subst 13372 13373 0 13378 13380
intro 13381
gen 13382
mp 13364 13370 13383
mp 50 13360 13384
intro 13385
= 113 25
imp 13387 2619
= 128 8
imp 13389 2534
all 13390
spec 40 17 1112
spec 13391 5 13392
spec 13388 1 13393
= 135 1
= 12235 1
spec 14 5 9627
subst 13396 13 8 13397 1112
subst 13395 42 8 13398 12271
mp 36 13394 13399
intro 13400
gen 13401
gen 13402
gen 13403
mp 47 13386 13404
intro 13405
+ 17 193
= 13407 12173
imp 13408 37
imp 38 13409
all 13410
= 9599 9631
imp 13412 104
ind 38
subst 12937 9631 1 9635 1112
subst 2636 9599 1 13415 12192
intro 13416
mp 13413 13414 13417
= 12230 9
inj 25 8
law 13420
+ 112 6
= 13422 1
subst 13423 12173 9 13176 1112
= 1 13422
addS 17 1
law 13426
refl 13407
law 13428
subst 13425 13407 12230 13427 13429
subst 12233 13407 9 13424 13430
mp 13419 13421 13431
mp 36 1112 13432
intro 13433
intro 13434
gen 13435
mp 13411 13418 13436
gen 13437
gen 13438
mp 41 13406 13439
intro 13440
+ 112 18
= 13442 1
+ 13052 5
= 13444 1
+ 6973 1
+ 17 112
+ 13447 1
= 13448 7728
spec 6921 17 6922
spec 13449 1 13450
= 13444 13
spec 4876 5 4877
refl 19
law 13454
subst 13452 18 6973 13453 13455
subst 13445 13446 31 13451 13456
= 1 13444
+ 13052 1
= 13459 7727
spec 7752 5 7753
spec 13460 1 13461
subst 13458 19 20 13462 13455
subst 13443 19 31 13457 13463
gen 13464
gen 13465
gen 13466
mp 35 13441 13467
intro 13468
+ 17 13
+ 135 17
= 1 13471
spec 7752 1 7753
spec 6920 5 13473
refl 26
law 13475
subst 13472 26 13470 13474 13476
= 13442 113
refl 20
law 13479
subst 13478 8 13 7232 13480
subst 13443 13470 26 13477 13481
subst 13445 20 26 13482 13462
gen 13483
gen 13484
gen 13485
mp 30 13469 13486
intro 13487
+ 18 193
+ 17 12173
= 13489 13490
imp 21 13491
all 13492
+ 8 0
+ 5 9631
= 13494 13495
ind 21
+ 18 0
= 13498 1
= 18 25
= 1 9599
refl 9631
law 13502
subst 13501 9631 1 9635 13503
refl 8
law 13505
subst 13500 1 9631 13504 13506
add0 8
law 13508
subst 13499 8 13495 13507 13509
mp 13496 13497 13510
+ 13052 6
= 13512 1
s 19
s 13444
= 13515 1
s 20
s 13442
= 13518 1
+ 17 9
+ 112 13127
= 13521 113
= 1 12187
subst 13523 12173 9 13176 12203
refl 13520
law 13525
subst 13522 9 12173 13524 13526
= 1 13521
addS 17 8
law 13529
subst 13528 13520 13517 13530 13526
subst 13519 13520 13490 13527 13531
= 13515 193
refl 13514
law 13534
subst 13533 19 20 1112 13535
subst 13516 13517 13490 13532 13536
addS 18 1
law 13538
subst 13513 13514 13490 13537 13539
intro 13540
gen 13541
mp 13493 13511 13542
gen 13543
gen 13544
mp 24 13488 13545
intro 13546
= 12173 9569
imp 14 13548
all 13549
= 9631 2
ind 14
+ 0 5
= 1 13553
refl 2
law 13555
subst 13554 2 1 12957 13556
subst 12935 1 2 13557 9635
mp 13551 13552 13558
= 13127 1
s 13
= 1 9572
spec 11 1 1112
spec 10 5 13563
subst 13562 9569 13561 13564 9647
= 13127 193
refl 9
law 13567
subst 13566 8 13 1112 13568
subst 13560 13561 9569 13565 13569
subst 12188 9 9569 13570 13176
intro 13571
gen 13572
mp 13550 13559 13573
gen 13574
mp 16 13547 13575
intro 13576
+ 6 193
s 12173
= 13578 13579
imp 10 13580
all 13581
+ 193 0
= 13583 9632
ind 10
+ 6 0
= 13586 1
subst 12126 1 9631 13504 12149
add0 193
law 13589
subst 13587 193 9632 13588 13590
mp 13584 13585 13591
+ 168 6
= 13593 1
s 7
s 9575
= 13596 1
s 9
s 13127
= 13599 193
refl 13598
law 13601
subst 13600 9 12173 13524 13602
= 13596 193
refl 13595
law 13605
subst 13604 7 9 1112 13606
subst 13597 13598 13579 13603 13607
addS 6 1
law 13609
subst 13594 13595 13579 13608 13610
intro 13611
gen 13612
mp 13582 13592 13613
gen 13614
mp 12 13577 13615
intro 13616
+ 0 193
= 13618 193
imp 3 13619
all 13620
+ 0 0
= 13622 0
ind 3
add0 0
law 13625
mp 13623 13624 13626
+ 0 6
= 13628 1
s 2
s 13553
= 13631 193
refl 13630
law 13633
subst 13632 2 1 1112 13634
addS 0 1
law 13636
subst 13629 13630 193 13635 13637
intro 13638
gen 13639
mp 13621 13627 13640
mp 4 13617 13641"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))) :=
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
