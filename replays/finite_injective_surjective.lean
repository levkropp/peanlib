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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n4
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n5
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
= 12 4
imp 30 6
all 31
imp 32 6
imp 29 33
imp 9 34
all 35
all 36
s 4
+ 38 2
= 39 13
imp 40 6
all 41
imp 42 6
= 3 13
imp 44 6
all 45
imp 46 6
* 38 20
s 48
= 12 49
imp 50 6
all 51
imp 52 6
v n6
* 2 49
+ 55 10
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
* 1 20
s 64
= 12 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 10
= 54 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
= 0 10
imp 78 79
imp 63 80
imp 47 81
imp 43 82
all 83
all 84
all 85
= 12 0
imp 87 6
all 88
imp 89 6
* 11 13
s 91
= 3 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 0
= 20 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
imp 105 6
imp 33 106
imp 107 6
imp 108 6
all 109
imp 110 6
imp 90 111
all 112
imp 86 113
imp 37 114
all 115
all 116
all 117"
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
= 169 17
imp 1114 89
all 1115
imp 1116 89
hyp
spec 181 5 1118
= 25 17
imp 1120 89
all 1121
imp 1122 89
= 665 112
imp 1124 89
all 1125
imp 1126 89
= 665 5
imp 1128 89
all 1129
imp 1130 89
imp 121 1131
imp 1127 1132
= 562 17
imp 1134 89
all 1135
imp 1136 89
= 562 5
imp 1138 89
all 1139
imp 1140 89
imp 108 1141
imp 1137 1142
all 1143
spec 125 6 1118
spec 1144 5 1145
spec 1133 5 1146
= 169 425
imp 1148 89
all 1149
imp 1150 89
* 1 425
+ 1152 17
= 364 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 89
imp 423 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
= 665 364
imp 1168 89
all 1169
imp 1170 89
imp 528 37
imp 970 1172
imp 511 1173
imp 1171 1174
all 1175
all 1176
all 1177
= 169 127
imp 1179 89
all 1180
imp 1181 89
= 7 381
imp 1183 89
all 1184
imp 1185 89
* 1 381
+ 1187 5
= 512 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1195 879
imp 1182 1196
all 1197
all 1198
= 7 364
imp 1200 89
all 1201
imp 1202 89
imp 528 1203
imp 511 1204
all 1205
all 1206
imp 1100 1127
imp 423 1208
imp 1002 1209
imp 1207 1210
imp 699 879
imp 683 1212
all 1213
all 1214
= 665 519
imp 1216 89
all 1217
imp 1218 89
= 169 519
imp 1220 89
all 1221
imp 1222 89
* 283 690
s 1224
= 7 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 5
= 723 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 732 37
imp 1238 1239
imp 1223 1240
imp 1219 1241
all 1242
all 1243
all 1244
* 6 512
s 1246
= 169 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 17
= 519 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
imp 1260 89
imp 1203 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1267 1137
imp 379 1268
imp 1245 1269
imp 1215 1270
all 1271
imp 732 879
imp 511 1273
all 1274
all 1275
imp 683 950
imp 995 1277
all 1278
all 1279
all 1280
* 6 519
s 1282
= 169 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 17
= 690 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 879 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1303 1104
imp 379 1304
imp 1281 1305
imp 1276 1306
all 1307
all 1308
= 798 521
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 518 1314
imp 1315 89
imp 1316 879
imp 511 1317
all 1318
all 1319
v n11
= 1321 765
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 763 1326
imp 1327 89
= 1321 692
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 689 1333
imp 1334 89
imp 1335 37
imp 1328 1336
imp 683 1337
imp 995 1338
all 1339
all 1340
all 1341
= 723 1086
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1084 1347
imp 1348 89
imp 1349 89
imp 879 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1356 1104
imp 379 1357
imp 1342 1358
imp 1320 1359
all 1360
all 1361
all 1362
spec 1112 112 1118
spec 1363 17 1364
spec 1309 5 1365
spec 1272 5 1366
spec 1211 1 1367
mp 1199 1368 1118
mp 1178 1369 1118
mp 379 1370 1118
mp 1167 1371 1118
mp 1117 1147 1372
spec 92 5 1118
mp 1123 1373 1374
mp 1117 1119 1375
intro 1376
dne 1377
intro 1378
gen 1379
intro 1380
intro 1381
gen 1382
gen 1383
gen 1384
intro 1385
* 563 5
s 1387
= 665 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 732 325
imp 1223 1402
all 1403
all 1404
imp 1405 89
imp 1401 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
* 925 5
s 1414
= 665 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 112
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
= 169 690
imp 1429 89
all 1430
imp 1431 89
imp 948 325
imp 1432 1433
all 1434
all 1435
imp 1436 89
imp 1428 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
* 168 798
s 1446
= 7 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 5
= 1321 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
imp 1460 325
imp 683 1461
all 1462
all 1463
imp 1464 89
imp 679 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
all 1473
v n12
= 1475 692
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 689 1480
imp 1481 89
imp 1482 325
imp 683 1483
all 1484
all 1485
imp 1486 89
imp 679 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
all 1495
all 1496
spec 715 127 1118
spec 1497 112 1498
spec 1474 17 1499
spec 1445 1 1500
= 562 112
imp 1502 89
all 1503
imp 1504 89
+ 563 1
= 1506 127
imp 1507 89
all 1508
imp 1509 89
s 690
= 665 1511
imp 1512 89
all 1513
imp 1514 89
= 169 1511
imp 1516 89
all 1517
imp 1518 89
imp 1519 1026
imp 1515 1520
all 1521
all 1522
all 1523
s 519
= 169 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 1069
all 1530
all 1531
= 364 318
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 307 1537
imp 1538 89
= 7 519
imp 1540 89
all 1541
imp 1542 89
imp 1539 1543
imp 1519 1544
all 1545
all 1546
s 723
= 665 1548
imp 1549 89
all 1550
imp 1551 89
= 169 1548
imp 1553 89
all 1554
imp 1555 89
= 512 617
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 616 1561
imp 1562 89
= 512 643
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 641 1568
imp 1569 89
imp 1570 37
imp 1563 1571
imp 1556 1572
imp 1552 1573
all 1574
all 1575
all 1576
+ 925 1
= 1578 364
imp 1579 89
all 1580
imp 1581 89
imp 1577 1582
imp 1547 1583
= 7 690
imp 1585 89
all 1586
imp 1587 89
imp 325 1588
imp 1556 1589
all 1590
all 1591
s 798
= 665 1593
imp 1594 89
all 1595
imp 1596 89
= 169 1593
imp 1598 89
all 1599
imp 1600 89
imp 1601 1026
imp 1597 1602
all 1603
all 1604
all 1605
+ 1525 1
= 1607 512
imp 1608 89
all 1609
imp 1610 89
imp 1606 1611
imp 1592 1612
all 1613
spec 1077 112 1118
spec 1039 561 1615
spec 1614 5 1616
spec 1584 1 1617
imp 809 89
= 665 690
imp 1620 89
all 1621
imp 1622 89
imp 807 1543
imp 1623 1624
= 169 723
imp 1626 89
all 1627
imp 1628 89
imp 1460 1588
imp 1629 1630
all 1631
spec 1632 5 1118
spec 1625 1 1633
mp 1223 1634 1118
imp 1460 1195
imp 1629 1636
all 1637
all 1638
= 169 798
imp 1640 89
all 1641
imp 1642 89
* 168 1321
s 1644
= 7 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 5
= 1475 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 528
imp 1643 1659
all 1660
all 1661
imp 624 807
imp 1623 1663
imp 1662 1664
= 169 1321
imp 1666 89
all 1667
imp 1668 89
* 168 1475
s 1670
= 7 1671
imp 1672 89
all 1673
imp 1674 89
v n13
* 1 1671
+ 1677 5
= 1676 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1675 1683
imp 1684 89
imp 1685 699
imp 1669 1686
all 1687
all 1688
imp 1195 1460
imp 1629 1690
imp 1689 1691
all 1692
* 168 1676
s 1694
= 7 1695
imp 1696 89
all 1697
imp 1698 89
v n14
* 1 1695
+ 1701 5
= 1700 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1699 1707
imp 1708 89
imp 1709 732
imp 511 1710
all 1711
all 1712
imp 528 1658
imp 740 1714
imp 1713 1715
all 1716
all 1717
* 168 1700
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
v n15
* 1 1720
+ 1726 5
= 1725 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1724 1732
imp 1733 89
imp 1734 1316
imp 511 1735
all 1736
all 1737
= 690 643
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 641 1743
imp 1744 89
imp 1745 1685
imp 740 1746
imp 1738 1747
all 1748
all 1749
all 1750
* 168 1725
s 1752
= 7 1753
imp 1754 89
all 1755
imp 1756 89
v n16
* 1 1753
+ 1759 5
= 1758 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1757 1765
imp 1766 89
imp 1767 528
imp 511 1768
all 1769
all 1770
imp 747 1709
imp 740 1772
imp 1771 1773
all 1774
all 1775
all 1776
all 1777
v n17
= 1779 725
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 722 1784
imp 1785 89
imp 1786 528
imp 511 1787
all 1788
all 1789
= 1725 521
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 518 1795
imp 1796 89
imp 747 1797
imp 740 1798
imp 1790 1799
all 1800
all 1801
all 1802
all 1803
all 1804
spec 756 690 1118
spec 1805 519 1806
spec 1778 112 1807
spec 1751 17 1808
spec 1718 512 1809
spec 1693 5 1810
spec 1665 1 1811
mp 1639 1812 1118
mp 1223 1813 1118
mp 325 1814 1118
mp 732 1635 1815
intro 1816
= 25 519
imp 1818 89
all 1819
imp 1820 89
= 17 1
imp 1822 89
imp 1823 1131
imp 121 1824
spec 210 5 1118
spec 1825 512 1826
= 665 6
imp 1828 89
all 1829
imp 1830 89
imp 1831 121
spec 252 5 1118
spec 1832 512 1833
mp 1529 1834 1118
mp 1821 1827 1835
mp 1619 1836 1118
mp 1223 1817 1837
mp 1068 1118 1838
intro 1839
* 1525 112
s 1841
= 1506 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 364
= 127 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
= 7 1842
imp 1856 89
all 1857
imp 1858 89
+ 1847 5
= 127 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
* 1511 127
s 1868
= 169 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 17
= 364 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
= 7 1869
imp 1883 89
all 1884
imp 1885 89
+ 1874 5
= 364 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 104
imp 1882 1895
* 1548 364
s 1897
= 169 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 17
= 512 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
= 7 1898
imp 1912 89
all 1913
imp 1914 89
+ 1903 5
= 512 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1915 1921
imp 1922 89
imp 1923 104
imp 1911 1924
all 1925
= 169 957
imp 1927 89
all 1928
imp 1929 89
+ 962 17
= 519 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 970 104
imp 1938 1939
all 1940
all 1941
= 690 462
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 460 1947
imp 1948 89
= 690 617
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 616 1954
imp 1955 89
imp 1956 104
imp 1949 1957
all 1958
all 1959
all 1960
spec 630 112 1118
spec 1961 17 1962
spec 1942 512 1963
spec 1926 1 1964
spec 1896 127 1965
subst 1160 5 512 1118 1118
mp 1867 1966 1967
mp 1855 1968 1118
refl 1
law 1970
subst 842 1 127 1969 1971
subst 1543 127 1 1972 1118
mp 1068 1118 1973
intro 1974
mp 1619 1840 1975
intro 1976
dne 1977
intro 1978
intro 1979
gen 1980
gen 1981
mp 1532 1618 1982
= 17 519
imp 1984 89
= 5 519
imp 1986 89
= 562 723
imp 1988 89
all 1989
imp 1990 89
= 665 723
imp 1992 89
all 1993
imp 1994 89
* 561 798
s 1996
= 7 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 5
= 1321 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
* 283 798
s 2011
= 7 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 5
= 1321 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
= 112 17
imp 2025 2026
imp 2010 2027
imp 1995 2028
imp 1991 2029
= 1506 798
imp 2031 89
all 2032
imp 2033 89
* 563 1321
s 2035
= 7 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 5
= 1475 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
= 127 5
imp 1658 2050
imp 2049 2051
imp 1643 2052
imp 2034 2053
all 2054
= 665 1321
imp 2056 89
all 2057
imp 2058 89
* 283 1475
s 2060
= 7 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 5
= 1676 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 1685 37
imp 2074 2075
imp 1669 2076
imp 2059 2077
all 2078
all 2079
spec 2080 17 1118
spec 2055 5 2081
spec 2030 1 2082
mp 1623 2083 1118
mp 1432 2084 1118
* 561 364
s 2086
= 7 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 5
= 512 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 2010
imp 1991 2101
imp 1689 2102
= 169 1475
imp 2104 89
all 2105
imp 2106 89
imp 2107 1710
all 2108
all 2109
imp 1643 1714
imp 2110 2111
all 2112
imp 1734 948
imp 511 2114
all 2115
all 2116
imp 699 1685
imp 740 2118
imp 2117 2119
all 2120
all 2121
= 1321 521
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 518 2127
imp 2128 89
imp 1767 2129
imp 511 2130
all 2131
all 2132
= 723 643
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 641 2138
imp 2139 89
imp 2140 1709
imp 740 2141
imp 2133 2142
all 2143
all 2144
all 2145
* 168 1758
s 2147
= 7 2148
imp 2149 89
all 2150
imp 2151 89
* 1 2148
+ 2153 5
= 1779 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
imp 2161 528
imp 511 2162
all 2163
all 2164
imp 747 1734
imp 740 2166
imp 2165 2167
all 2168
all 2169
all 2170
all 2171
v n18
= 2173 725
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 722 2178
imp 2179 89
imp 2180 528
imp 511 2181
all 2182
all 2183
= 1758 521
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 518 2189
imp 2190 89
imp 747 2191
imp 740 2192
imp 2184 2193
all 2194
all 2195
all 2196
all 2197
all 2198
spec 756 723 1118
spec 2199 690 2200
spec 2172 127 2201
spec 2146 112 2202
spec 2122 519 2203
spec 2113 17 2204
spec 2103 1 2205
mp 1662 2206 1118
mp 1623 2207 1118
mp 624 2208 1118
mp 807 2085 2209
= 7 384
imp 2211 89
all 2212
imp 2213 89
* 1 384
+ 2215 5
= 512 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 2025
imp 1995 2224
imp 1689 2225
spec 2113 5 2204
spec 2226 1 2227
mp 1662 2228 1118
mp 1432 2229 1118
mp 747 2230 1118
mp 948 2210 2231
intro 2232
= 25 690
imp 2234 89
all 2235
imp 2236 89
spec 1825 519 1826
spec 1832 519 1833
mp 1519 2239 1118
mp 2237 2238 2240
mp 1987 2241 1118
mp 1432 2233 2242
mp 37 1118 2243
intro 2244
* 6 798
s 2246
= 1607 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 519
= 1321 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
imp 2260 89
imp 1020 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
= 1578 793
imp 2267 89
all 2268
imp 2269 89
+ 799 512
= 798 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
imp 1623 2279
imp 2280 89
spec 2264 17 1118
mp 1623 1118 1118
= 1578 1869
imp 2284 89
all 2285
imp 2286 89
+ 1874 512
= 364 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
* 1593 512
s 2296
= 169 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 17
= 519 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
= 7 2297
imp 2311 89
all 2312
imp 2313 89
+ 2302 5
= 519 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 2322 104
imp 2310 2323
all 2324
= 169 759
imp 2326 89
all 2327
imp 2328 89
+ 764 17
= 690 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 772 104
imp 2337 2338
all 2339
all 2340
= 723 462
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 460 2346
imp 2347 89
= 723 617
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 616 2353
imp 2354 89
imp 2355 104
imp 2348 2356
all 2357
all 2358
all 2359
spec 630 127 1118
spec 2360 112 2361
spec 2341 519 2362
spec 2325 1 2363
spec 1925 364 2364
subst 1093 5 519 1118 1118
mp 1894 2365 2366
mp 2295 2367 1118
subst 2010 1 364 2368 2209
mp 2278 2283 2369
intro 2370
mp 2281 2282 2371
intro 2372
mp 2266 1118 2373
intro 2374
dne 2375
mp 37 1118 2376
intro 2377
mp 1987 2245 2378
intro 2379
dne 2380
intro 2381
= 113 690
imp 2383 89
all 2384
imp 2385 89
= 112 1
imp 2387 89
imp 2388 1141
imp 635 2389
spec 210 17 1118
spec 2390 519 2391
= 562 6
imp 2393 89
all 2394
imp 2395 89
imp 2396 635
spec 252 17 1118
spec 2397 519 2398
mp 1515 2399 1118
mp 2386 2392 2400
mp 1985 2401 1118
mp 1623 2382 2402
mp 37 1118 2403
intro 2404
= 1578 935
imp 2406 89
all 2407
imp 2408 89
+ 940 512
= 798 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 1432 2418
imp 2419 89
spec 2264 5 1118
mp 1432 1118 1118
subst 1093 17 519 1118 1118
mp 1894 2365 2423
mp 2295 2424 1118
subst 2025 1 364 2425 2231
mp 2417 2422 2426
intro 2427
mp 2420 2421 2428
intro 2429
mp 2266 1118 2430
intro 2431
dne 2432
intro 2433
mp 1432 2434 2242
mp 37 1118 2435
intro 2436
refl 5
law 2438
subst 839 5 519 1118 2439
subst 2387 519 5 2440 1118
mp 37 1118 2441
intro 2442
mp 1987 2437 2443
intro 2444
dne 2445
mp 37 1118 2446
intro 2447
mp 1985 2405 2448
intro 2449
dne 2450
intro 2451
intro 2452
intro 2453
intro 2454
gen 2455
gen 2456
gen 2457
mp 1524 1983 2458
intro 2459
mp 1405 1118 1118
intro 2461
intro 2462
mp 1407 1118 2463
intro 2464
dne 2465
mp 1405 2460 2466
intro 2467
mp 1401 1118 1118
intro 2469
intro 2470
mp 1407 1118 2471
intro 2472
dne 2473
mp 1401 2468 2474
intro 2475
mp 1408 2476 1118
mp 1510 1118 2477
intro 2478
gen 2479
mp 1410 1118 2480
intro 2481
dne 2482
mp 1505 1118 2483
intro 2484
gen 2485
mp 1413 1501 2486
intro 2487
dne 2488
intro 2489
intro 2490
intro 2491
intro 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
mp 1113 1386 2498
intro 2499
imp 511 1045
all 2501
all 2502
= 113 561
imp 2504 89
all 2505
imp 2506 89
imp 1031 2507
imp 2503 2508
all 2509
all 2510
all 2511
imp 1077 2512
all 2513
= 7 0
imp 2515 89
all 2516
imp 2517 89
imp 325 2518
imp 511 2519
all 2520
all 2521
= 113 0
imp 2523 89
all 2524
imp 2525 89
imp 1031 2526
imp 2522 2527
all 2528
all 2529
all 2530
ind 1077
= 17 0
imp 2533 89
* 51 17
s 2535
= 7 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 5
= 112 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
all 2550
imp 1539 89
all 2552
imp 2553 89
all 2554
spec 335 5 1118
spec 2555 1 2556
spec 333 0 2557
= 128 0
imp 2559 89
all 2560
imp 2561 89
spec 181 1 1118
= 169 0
imp 2564 89
all 2565
imp 2566 89
imp 97 186
imp 2567 2568
imp 108 1131
imp 1104 2570
all 2571
spec 125 193 1118
spec 2572 0 2573
spec 2569 1 2574
= 216 364
imp 2576 89
all 2577
imp 2578 89
* 51 112
s 2580
= 7 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 5
= 127 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 2518
imp 2579 2595
imp 747 2518
imp 683 2597
all 2598
spec 2599 0 1118
spec 2596 1 2600
= 0 112
imp 2602 89
= 2 127
imp 2604 89
all 2605
imp 2606 89
= 0 1
imp 2608 89
imp 2609 229
imp 97 2610
spec 210 0 1118
spec 2611 112 2612
spec 97 112 1118
mp 2607 2613 2614
= 112 0
refl 0
law 2617
subst 191 0 112 1118 2618
mp 2616 1118 2619
intro 2620
mp 2603 2615 2621
mp 359 2601 2622
mp 2549 2623 1118
mp 2518 2575 2624
spec 97 1 1118
mp 97 2625 2626
mp 180 2563 2627
intro 2628
dne 2629
mp 2562 1118 2630
intro 2631
gen 2632
mp 2551 2558 2633
intro 2634
dne 2635
mp 2526 1118 2636
intro 2637
= 8 0
imp 2639 89
all 2640
imp 2641 89
refl 17
law 2643
subst 891 17 0 1118 2644
spec 97 0 1118
subst 2642 0 17 2645 2646
mp 2526 1118 2647
intro 2648
mp 2534 2638 2649
intro 2650
dne 2651
intro 2652
intro 2653
gen 2654
gen 2655
gen 2656
mp 2531 2532 2657
= 112 193
imp 2659 89
all 2660
spec 198 17 1118
mp 2534 2662 1118
= 128 563
imp 2664 89
all 2665
imp 2666 89
= 8 925
imp 2668 89
all 2669
imp 2670 89
refl 112
law 2672
subst 971 112 193 1118 2673
= 169 561
imp 2675 89
all 2676
imp 2677 89
imp 1195 37
imp 2223 2679
imp 2678 2680
imp 1057 2681
all 2682
all 2683
all 2684
= 7 1525
imp 2686 89
all 2687
imp 2688 89
imp 747 2689
imp 586 2690
all 2691
all 2692
= 7 798
imp 2694 89
all 2695
imp 2696 89
imp 325 2697
imp 511 2698
all 2699
all 2700
imp 1031 2386
imp 2701 2702
all 2703
all 2704
all 2705
= 7 1321
imp 2707 89
all 2708
imp 2709 89
imp 325 2710
imp 511 2711
all 2712
all 2713
= 113 723
imp 2715 89
all 2716
imp 2717 89
imp 1031 2718
imp 2714 2719
all 2720
all 2721
all 2722
= 512 318
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 307 2728
imp 2729 89
= 7 1511
imp 2731 89
all 2732
imp 2733 89
imp 2730 2734
imp 2678 2735
all 2736
all 2737
= 665 563
imp 2739 89
all 2740
imp 2741 89
= 519 617
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 616 2747
imp 2748 89
= 519 643
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 641 2754
imp 2755 89
imp 2756 37
imp 2749 2757
imp 916 2758
imp 2742 2759
all 2760
all 2761
all 2762
imp 2763 933
imp 2738 2764
imp 2723 2765
= 7 1475
imp 2767 89
all 2768
imp 2769 89
imp 325 2770
imp 511 2771
all 2772
all 2773
= 113 798
imp 2775 89
all 2776
imp 2777 89
imp 1031 2778
imp 2774 2779
all 2780
all 2781
all 2782
= 7 1548
imp 2784 89
all 2785
imp 2786 89
imp 325 2787
imp 916 2788
all 2789
all 2790
= 665 1525
imp 2792 89
all 2793
imp 2794 89
imp 1053 2795
imp 2791 2796
imp 2783 2797
all 2798
= 7 1676
imp 2800 89
all 2801
imp 2802 89
imp 325 2803
imp 511 2804
all 2805
all 2806
= 113 1321
imp 2808 89
all 2809
imp 2810 89
imp 1031 2811
imp 2807 2812
all 2813
all 2814
all 2815
= 7 1593
imp 2817 89
all 2818
imp 2819 89
imp 325 2820
imp 916 2821
all 2822
all 2823
imp 1053 1515
imp 2824 2825
imp 2816 2826
all 2827
all 2828
spec 1063 127 1118
spec 2829 1 2830
spec 2799 17 2831
spec 2766 5 2832
mp 2706 2833 1118
imp 1195 2734
imp 740 2835
all 2836
all 2837
subst 2838 112 193 1118 1118
mp 2693 2834 2839
= 665 127
imp 2841 89
all 2842
imp 2843 89
imp 1182 1173
imp 2844 2845
all 2846
all 2847
all 2848
subst 2849 112 193 1118 1118
mp 2685 2840 2850
subst 2671 193 112 2674 2851
mp 2667 1118 2852
intro 2853
gen 2854
mp 2661 2663 2855
intro 2856
dne 2857
mp 2507 1118 2858
intro 2859
= 8 563
imp 2861 89
all 2862
imp 2863 89
spec 97 283 1118
subst 2864 0 17 2645 2865
mp 2507 1118 2866
intro 2867
mp 2534 2860 2868
intro 2869
dne 2870
intro 2871
intro 2872
gen 2873
gen 2874
gen 2875
intro 2876
gen 2877
mp 2514 2658 2878
mp 1078 2500 2879
intro 2880
* 561 17
s 2882
= 7 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 5
= 112 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
imp 2896 89
all 2897
spec 333 17 2557
= 1 723
= 5 364
imp 2900 2901
imp 2900 89
imp 2903 104
imp 2904 89
imp 2902 2905
imp 2906 89
imp 2907 89
imp 772 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 325 2913
imp 1432 2914
all 2915
all 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
= 1 798
imp 2923 809
imp 2923 89
imp 2925 104
imp 2926 89
imp 2924 2927
imp 2928 89
imp 2929 89
imp 1238 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 325 2935
imp 511 2936
all 2937
all 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 1 1321
imp 2946 809
imp 2946 89
imp 2948 104
imp 2949 89
imp 2947 2950
imp 2951 89
imp 2952 89
imp 807 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 325 2958
imp 511 2959
all 2960
all 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
all 2968
imp 2025 816
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 325 2974
imp 511 2975
all 2976
all 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
all 2984
all 2985
= 1475 800
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 797 2991
imp 2992 89
imp 2993 816
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 325 2998
imp 511 2999
all 3000
all 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
all 3008
all 3009
all 3010
spec 857 17 1118
spec 3011 5 3012
spec 2986 127 3013
spec 2969 1 3014
spec 2945 112 3015
= 1506 925
imp 3017 89
all 3018
imp 3019 89
= 1578 1525
imp 3021 89
all 3022
imp 3023 89
imp 1432 1021
all 3025
all 3026
imp 1629 1026
imp 1995 3028
all 3029
all 3030
all 3031
imp 3032 89
imp 3027 3033
imp 3034 89
+ 512 1
= 3036 519
imp 3037 89
all 3038
imp 3039 89
+ 519 1
= 3041 5
imp 3042 89
all 3043
imp 3044 89
= 1607 6
imp 3046 89
all 3047
imp 3048 89
imp 3045 3049
spec 175 364 1118
spec 3050 512 3051
imp 1539 2697
imp 1629 3053
all 3054
all 3055
= 665 798
imp 3057 89
all 3058
imp 3059 89
imp 1643 1572
imp 3060 3061
all 3062
all 3063
all 3064
= 3041 690
imp 3066 89
all 3067
imp 3068 89
imp 3065 3069
imp 3056 3070
imp 1643 2711
all 3072
all 3073
imp 1669 1026
imp 2059 3075
all 3076
all 3077
all 3078
+ 690 1
= 3080 723
imp 3081 89
all 3082
imp 3083 89
imp 3079 3084
imp 3074 3085
all 3086
spec 2782 364 1118
spec 3087 5 3088
spec 3071 1 3089
mp 3027 3090 1118
mp 3032 3091 1118
mp 3040 3052 3092
intro 3093
mp 3032 1118 1118
intro 3095
intro 3096
mp 3034 1118 3097
intro 3098
dne 3099
mp 3032 3094 3100
intro 3101
mp 3027 1118 1118
intro 3103
intro 3104
mp 3034 1118 3105
intro 3106
dne 3107
mp 3027 3102 3108
intro 3109
* 925 127
s 3111
= 665 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 112
= 364 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 1556 997
imp 1552 3126
all 3127
all 3128
all 3129
imp 528 2787
imp 1519 3131
all 3132
all 3133
imp 699 2820
imp 1556 3135
all 3136
all 3137
imp 1601 1240
imp 1597 3139
all 3140
all 3141
all 3142
* 1525 364
s 3144
= 7 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 5
= 512 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 2923 869
imp 3159 2927
imp 3160 89
imp 3161 89
imp 1238 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 747 3167
imp 1629 3168
all 3169
all 3170
imp 747 2697
imp 1629 3172
all 3173
all 3174
imp 1643 2680
imp 3060 3176
all 3177
all 3178
all 3179
imp 3180 89
imp 3175 3181
imp 3182 89
imp 3171 3183
imp 3158 3184
imp 3143 3185
imp 3138 3186
imp 1601 921
all 3188
all 3189
s 1321
= 665 3191
imp 3192 89
all 3193
imp 3194 89
= 169 3191
imp 3196 89
all 3197
imp 3198 89
imp 3199 950
imp 3195 3200
all 3201
all 3202
all 3203
* 1511 512
s 3205
= 7 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 5
= 519 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
imp 1195 983
imp 1643 3220
all 3221
all 3222
imp 1643 1196
all 3224
all 3225
imp 1669 1173
imp 2059 3227
all 3228
all 3229
all 3230
imp 3231 89
imp 3226 3232
imp 3233 89
imp 3223 3234
imp 3219 3235
imp 3204 3236
imp 3190 3237
all 3238
imp 948 920
imp 916 3240
all 3241
all 3242
imp 1460 37
imp 2025 3244
imp 933 3245
imp 929 3246
all 3247
all 3248
all 3249
imp 2025 978
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 528 3255
imp 511 3256
all 3257
all 3258
imp 3259 1005
imp 772 3260
imp 3250 3261
imp 3243 3262
all 3263
all 3264
imp 1460 920
imp 916 3266
all 3267
all 3268
* 283 1321
s 3270
= 7 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 5
= 1475 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 1658 37
imp 3284 3285
imp 933 3286
imp 929 3287
all 3288
all 3289
all 3290
= 690 521
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 518 3296
imp 3297 89
imp 3284 978
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3298 3303
imp 511 3304
all 3305
all 3306
imp 3298 879
imp 511 3308
all 3309
all 3310
= 723 765
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 763 3316
imp 3317 89
= 723 692
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 689 3323
imp 3324 89
imp 3325 37
imp 3318 3326
imp 683 3327
imp 995 3328
all 3329
all 3330
all 3331
imp 3332 89
imp 3311 3333
imp 3334 89
imp 3307 3335
imp 1238 3336
imp 3291 3337
imp 3269 3338
all 3339
all 3340
all 3341
imp 1658 920
imp 916 3343
all 3344
all 3345
imp 933 2076
imp 929 3347
all 3348
all 3349
all 3350
imp 2074 978
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 528 3356
imp 511 3357
all 3358
all 3359
imp 3360 1005
imp 807 3361
imp 3351 3362
imp 3346 3363
all 3364
all 3365
all 3366
all 3367
= 1676 725
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 722 3373
imp 3374 89
imp 3375 920
imp 916 3376
all 3377
all 3378
= 1700 800
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 797 3384
imp 3385 89
= 1700 941
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 939 3391
imp 3392 89
imp 3393 37
imp 3386 3394
imp 933 3395
imp 929 3396
all 3397
all 3398
all 3399
= 1321 963
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 961 3405
imp 3406 89
imp 3386 978
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 528 3412
imp 511 3413
all 3414
all 3415
imp 3416 1005
imp 3407 3417
imp 3400 3418
imp 3379 3419
all 3420
all 3421
all 3422
all 3423
all 3424
spec 1015 127 1118
spec 3425 112 3426
spec 3368 5 3427
spec 3342 1 3428
spec 3265 364 3429
spec 3239 512 3430
spec 3187 17 3431
mp 3134 3432 1118
mp 3130 3433 1118
mp 3125 3434 1118
mp 2917 3435 1118
mp 3035 3110 3436
mp 3024 1118 3437
intro 3438
gen 3439
mp 2919 1118 3440
intro 3441
dne 3442
mp 3020 1118 3443
intro 3444
gen 3445
mp 2922 3016 3446
intro 3447
dne 3448
mp 567 1118 3449
intro 3450
gen 3451
mp 2898 2899 3452
intro 3453
dne 3454
intro 3455
intro 3456
intro 3457
gen 3458
gen 3459
gen 3460
gen 3461
mp 1064 2881 3462
intro 3463
imp 2010 781
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 772 3469
imp 995 3470
= 1 512
imp 3472 2901
imp 3472 89
imp 3474 104
imp 3475 89
imp 3473 3476
imp 3477 89
imp 3478 89
imp 3284 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 732 3484
imp 1223 3485
all 3486
spec 3487 5 1118
spec 3471 1 3488
mp 511 3489 1118
mp 528 3490 1118
imp 891 89
= 8 364
imp 3493 89
all 3494
imp 3495 89
= 128 364
imp 3497 89
all 3498
imp 3499 89
+ 364 1
= 3501 512
imp 3502 89
all 3503
imp 3504 89
= 25 512
imp 3506 89
all 3507
imp 3508 89
imp 2901 971
imp 2901 89
imp 3511 842
imp 3512 89
imp 3510 3513
imp 3514 89
imp 3515 1068
imp 899 3516
imp 3509 3517
imp 3505 3518
imp 809 773
imp 1619 842
imp 3521 89
imp 3520 3522
imp 3523 89
imp 3524 1543
imp 3511 3525
imp 1821 3526
imp 3040 3527
all 3528
imp 1986 839
imp 1987 842
imp 3531 89
imp 3530 3532
imp 3533 89
imp 3534 1588
imp 868 3535
imp 2237 3536
imp 2386 3537
all 3538
all 3539
spec 886 127 1118
spec 3540 112 3541
spec 3529 1 3542
spec 3519 5 3543
= 1506 6
imp 3545 89
all 3546
imp 3547 89
= 3501 5
imp 3549 89
all 3550
imp 3551 89
imp 3548 3552
spec 252 112 1118
spec 3553 127 3554
* 925 723
s 3556
= 562 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 127
= 798 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
= 1578 925
imp 3571 89
all 3572
imp 3573 89
= 1607 1525
imp 3575 89
all 3576
imp 3577 89
* 1525 798
s 3579
= 7 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 5
= 1321 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 1044
imp 3578 3594
imp 1658 2689
imp 1519 3596
all 3597
spec 3598 364 1118
spec 3595 112 3599
spec 92 563 1118
mp 3574 3600 3601
mp 3570 3602 1118
mp 567 3555 3603
mp 3500 3544 3604
= 7 563
imp 3606 89
all 3607
imp 3608 89
spec 252 1 1118
spec 251 127 3610
= 562 1525
imp 3612 89
all 3613
imp 3614 89
imp 2010 1044
imp 3615 3616
spec 3598 17 1118
spec 3617 1 3618
= 3036 925
imp 3620 89
all 3621
imp 3622 89
= 562 519
imp 3624 89
all 3625
imp 3626 89
imp 3045 1141
imp 3627 3628
= 1506 17
imp 3630 89
all 3631
imp 3632 89
= 1506 5
imp 3634 89
all 3635
imp 3636 89
imp 108 3637
imp 3633 3638
all 3639
spec 125 168 1118
spec 3640 364 3641
spec 3629 563 3642
mp 995 3643 1118
spec 102 364 1118
mp 3623 3644 3645
mp 929 3619 3646
mp 807 3647 1118
mp 3609 3611 3648
mp 3496 3605 3649
= 17 364
imp 1141 2388
spec 189 17 1118
spec 3652 364 3653
mp 995 3654 1118
= 562 793
imp 3656 89
all 3657
imp 3658 89
+ 799 127
= 798 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
= 112 512
imp 3593 3668
imp 2010 3669
imp 3578 3670
imp 3615 3671
= 1506 1511
imp 3673 89
all 3674
imp 3675 89
imp 1519 2052
imp 3676 3677
all 3678
imp 1556 2076
imp 1552 3680
all 3681
all 3682
spec 3683 17 1118
spec 3679 364 3684
spec 3672 112 3685
mp 929 3686 3646
mp 3574 3687 3601
subst 2010 1 112 1118 1118
mp 3667 3688 3689
mp 3570 3690 1118
mp 3651 3655 3691
intro 3692
mp 3492 3650 3693
mp 977 3694 1118
intro 3695
mp 977 1118 1118
intro 3697
intro 3698
mp 979 1118 3699
intro 3700
dne 3701
mp 977 3696 3702
intro 3703
mp 807 1118 1118
intro 3705
intro 3706
mp 979 1118 3707
intro 3708
dne 3709
mp 807 3704 3710
intro 3711
mp 980 3712 1118
mp 511 1118 3713
intro 3714
gen 3715
mp 982 3491 3716
intro 3717
dne 3718
intro 3719
intro 3720
gen 3721
gen 3722
mp 991 1118 3723
* 561 690
s 3725
= 7 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 5
= 723 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 2049 3479
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3739 3744
imp 3627 3745
imp 2074 816
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 948 3751
imp 1432 3752
all 3753
spec 3754 17 1118
spec 3746 1 3755
mp 995 3756 1118
mp 772 3757 1118
* 561 1321
s 3759
= 7 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 5
= 1475 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
imp 3472 3651
imp 3474 1822
imp 3775 89
imp 3774 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3781 89
all 3782
= 169 1225
imp 3784 89
all 3785
imp 3786 89
+ 1230 17
= 723 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
= 562 690
imp 3796 89
all 3797
imp 3798 89
* 561 723
s 3800
= 7 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 5
= 798 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
* 563 1475
s 3815
= 7 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 5
= 1676 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
imp 3829 816
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3814 3834
imp 3799 3835
* 283 1676
s 3837
= 7 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 5
= 1700 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
= 1 690
imp 3852 1986
imp 3852 89
imp 3854 104
imp 3855 89
imp 3853 3856
imp 3857 89
imp 3858 89
imp 3851 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 1460 3864
imp 1629 3865
all 3866
spec 3867 17 1118
spec 3836 5 3868
mp 1219 3869 1118
mp 3795 3870 1118
= 562 1511
imp 3872 89
all 3873
imp 3874 89
= 1578 1548
imp 3876 89
all 3877
imp 3878 89
= 1506 1548
imp 3880 89
all 3881
imp 3882 89
* 925 1475
s 3884
= 7 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 5
= 1676 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 364 127
imp 3829 3899
imp 3898 3900
imp 3883 3901
imp 3879 3902
= 1607 1593
imp 3904 89
all 3905
imp 3906 89
* 1525 1676
s 3908
= 7 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 5
= 1700 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
= 512 5
imp 1709 3923
imp 3922 3924
imp 1601 3925
imp 3907 3926
all 3927
* 283 1700
s 3929
= 7 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 5
= 1725 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
imp 1734 37
imp 3943 3944
imp 3199 3945
imp 3195 3946
all 3947
all 3948
spec 3949 127 1118
spec 3928 112 3950
spec 3903 1 3951
= 3080 1511
imp 3953 89
all 3954
imp 3955 89
= 1506 690
imp 3957 89
all 3958
imp 3959 89
= 1578 723
imp 3961 89
all 3962
imp 3963 89
+ 723 1
= 3965 5
imp 3966 89
all 3967
imp 3968 89
= 1578 5
imp 3970 89
all 3971
imp 3972 89
imp 3969 3973
imp 3964 3974
= 1607 17
imp 3976 89
all 3977
imp 3978 89
= 1607 5
imp 3980 89
all 3981
imp 3982 89
imp 108 3983
imp 3979 3984
all 3985
spec 125 561 1118
spec 3986 519 3987
spec 3975 1525 3988
mp 3960 3989 1118
spec 102 519 1118
mp 3956 3990 3991
mp 3676 3952 3992
= 1506 723
imp 3994 89
all 3995
imp 3996 89
imp 3969 3637
imp 3997 3998
= 1578 17
imp 4000 89
all 4001
imp 4002 89
imp 108 3973
imp 4003 4004
all 4005
spec 125 283 1118
spec 4006 519 4007
spec 3999 1525 4008
mp 3799 4009 1118
mp 3956 4010 3991
mp 3875 3993 4011
imp 809 3651
imp 1619 37
imp 4014 89
imp 4013 4015
imp 4016 89
= 17 512
imp 4018 89
imp 1984 3472
imp 1985 839
imp 4021 89
imp 4020 4022
imp 4023 89
imp 1986 3472
imp 4025 3532
imp 4026 89
imp 4027 37
imp 4024 4028
imp 1619 4029
imp 4019 4030
= 112 519
imp 4032 89
= 112 690
imp 4034 808
imp 4034 89
imp 4036 891
imp 4037 89
imp 4035 4038
imp 4039 89
= 5 690
imp 4041 808
imp 4041 89
imp 4043 842
imp 4044 89
imp 4042 4045
imp 4046 89
= 112 5
imp 4047 4048
imp 4040 4049
imp 1987 4050
imp 4033 4051
all 4052
= 17 690
imp 4054 89
= 17 723
imp 4056 3852
imp 4056 89
imp 4058 839
imp 4059 89
imp 4057 4060
imp 4061 89
= 5 723
imp 4063 3852
imp 4063 89
imp 4065 842
imp 4066 89
imp 4064 4067
imp 4068 89
imp 4069 37
imp 4062 4070
imp 4043 4071
imp 4055 4072
all 4073
all 4074
= 17 798
imp 4076 891
imp 4076 89
imp 4078 839
imp 4079 89
imp 4077 4080
imp 4081 89
= 5 798
imp 4083 891
imp 4083 89
imp 4085 842
imp 4086 89
imp 4084 4087
imp 4088 89
imp 4089 37
imp 4082 4090
imp 871 4091
imp 889 4092
all 4093
all 4094
all 4095
spec 911 512 1118
spec 4096 364 4097
spec 4075 5 4098
spec 4053 1 4099
spec 4031 17 4100
= 127 519
= 364 1
imp 4103 89
imp 3973 4104
spec 189 127 1118
spec 4105 519 4106
mp 3960 4107 1118
* 1511 1321
s 4109
= 1578 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 512
= 1475 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
= 1578 2036
imp 4124 89
all 4125
imp 4126 89
+ 2041 512
= 1475 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
+ 1511 1
= 4136 1511
imp 4137 89
all 4138
imp 4139 89
+ 1548 1
= 4141 1548
imp 4142 89
all 4143
imp 4144 89
* 1548 1475
s 4146
= 7 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 5
= 1676 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
= 364 690
imp 4160 4161
imp 3898 4162
imp 4145 4163
imp 3879 4164
spec 3928 519 3950
spec 4165 364 4166
mp 3676 4167 3992
spec 92 1525 1118
mp 4140 4168 4169
subst 3898 5 364 1118 1118
mp 4135 4170 4171
mp 4123 4172 1118
mp 4102 4108 4173
intro 4174
mp 3511 4101 4175
= 127 1
imp 4177 89
imp 3637 4178
spec 189 112 1118
spec 4179 519 4180
mp 3799 4181 1118
= 1578 3760
imp 4183 89
all 4184
imp 4185 89
+ 3765 512
= 1475 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
= 127 690
imp 4160 4195
imp 3829 4196
imp 4145 4197
imp 3883 4198
= 1578 1593
imp 4200 89
all 4201
imp 4202 89
* 925 1676
s 4204
= 7 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 5
= 1700 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
= 364 5
imp 1709 4219
imp 4218 4220
imp 1601 4221
imp 4203 4222
all 4223
spec 3949 112 1118
spec 4224 519 4225
spec 4199 364 4226
mp 3875 4227 4011
mp 4140 4228 4169
subst 3829 1 364 1118 1118
mp 4194 4229 4230
mp 4123 4231 1118
mp 4032 4182 4232
intro 4233
mp 776 4176 4234
mp 4017 4235 1118
mp 3778 4236 1118
subst 3898 5 1 4237 1118
mp 2049 4012 4238
mp 3773 4239 1118
intro 4240
mp 3778 1118 1118
intro 4242
intro 4243
mp 3780 1118 4244
intro 4245
dne 4246
mp 3778 4241 4247
intro 4248
mp 3773 1118 1118
intro 4250
intro 4251
mp 3780 1118 4252
intro 4253
dne 4254
mp 3773 4249 4255
intro 4256
mp 3781 4257 1118
mp 838 1118 4258
intro 4259
gen 4260
mp 3783 3871 4261
intro 4262
dne 4263
intro 4264
mp 780 1118 1118
intro 4266
intro 4267
mp 3465 1118 4268
intro 4269
dne 4270
mp 780 4265 4271
intro 4272
mp 2010 1118 1118
intro 4274
intro 4275
mp 3465 1118 4276
intro 4277
dne 4278
mp 2010 4273 4279
intro 4280
mp 3466 4281 1118
mp 2026 1118 4282
intro 4283
gen 4284
mp 3468 3758 4285
intro 4286
dne 4287
intro 4288
intro 4289
intro 4290
intro 4291
gen 4292
gen 4293
gen 4294
mp 1002 3724 4295
intro 4296
intro 4297
intro 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
gen 4305
gen 4306
gen 4307
mp 1016 3464 4308
intro 4309
mp 900 1118 1118
intro 4311
intro 4312
mp 902 1118 4313
intro 4314
dne 4315
mp 899 4316 1118
mp 894 1118 1118
intro 4318
intro 4319
mp 896 1118 4320
intro 4321
dne 4322
mp 893 4323 1118
subst 842 1 17 4324 1971
subst 2387 1 5 4317 4325
mp 37 1118 4326
intro 4327
mp 898 1118 1118
intro 4329
intro 4330
mp 902 1118 4331
intro 4332
dne 4333
mp 774 4334 1118
subst 2387 1 112 4335 4325
mp 888 1118 4336
intro 4337
dne 4338
mp 37 1118 4339
intro 4340
mp 899 4328 4341
intro 4342
dne 4343
mp 37 1118 4344
intro 4345
mp 892 1118 1118
intro 4347
intro 4348
mp 896 1118 4349
intro 4350
dne 4351
mp 890 4352 1118
subst 842 1 5 4317 1971
subst 1822 1 112 4353 4354
mp 869 1118 4355
intro 4356
dne 4357
mp 37 1118 4358
intro 4359
subst 839 5 127 1118 2439
subst 2387 127 5 4361 1118
mp 37 1118 4362
intro 4363
mp 899 4360 4364
intro 4365
dne 4366
mp 37 1118 4367
intro 4368
mp 893 4346 4369
intro 4370
dne 4371
intro 4372
intro 4373
intro 4374
intro 4375
gen 4376
gen 4377
gen 4378
gen 4379
gen 4380
mp 912 4310 4381
intro 4382
mp 872 1118 1118
intro 4384
intro 4385
mp 874 1118 4386
intro 4387
dne 4388
mp 871 4389 1118
subst 842 1 5 4390 1971
spec 1825 112 1826
mp 866 4392 1118
mp 871 4393 1118
subst 1203 5 1 4391 4394
mp 879 1118 4395
intro 4396
mp 870 1118 1118
intro 4398
intro 4399
mp 874 1118 4400
intro 4401
dne 4402
mp 869 4403 1118
subst 842 1 17 4404 1971
spec 2390 112 2391
mp 862 4406 1118
subst 891 17 112 1118 2644
subst 1822 112 17 4408 1118
mp 867 1118 4409
intro 4410
mp 889 4407 4411
subst 1203 17 1 4405 4412
mp 879 1118 4413
intro 4414
mp 871 4397 4415
intro 4416
dne 4417
intro 4418
intro 4419
intro 4420
intro 4421
gen 4422
gen 4423
gen 4424
gen 4425
mp 887 4383 4426
intro 4427
imp 1238 3479
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 379 4436
all 4437
imp 2025 3859
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 325 4443
imp 511 4444
all 4445
all 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4438 4453
imp 808 774
imp 4455 813
imp 4456 89
imp 4457 89
imp 807 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 379 4466
all 4467
imp 2900 809
imp 4469 2905
imp 4470 89
imp 4471 89
imp 3284 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 325 4477
imp 511 4478
all 4479
all 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4468 4487
all 4488
imp 2025 781
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 379 4497
all 4498
imp 325 3751
imp 511 4500
all 4501
all 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4499 4509
all 4510
all 4511
= 1475 765
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 763 4517
imp 4518 89
imp 4519 781
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 379 4527
all 4528
imp 3386 816
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 325 4534
imp 511 4535
all 4536
all 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4529 4544
all 4545
all 4546
all 4547
spec 836 127 1118
spec 4548 112 4549
spec 4512 17 4550
spec 4489 5 4551
spec 4454 1 4552
imp 528 89
all 4554
imp 699 89
all 4556
imp 4557 89
= 723 318
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 307 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
all 4568
spec 335 364 1118
spec 4569 127 4570
spec 4558 1 4571
imp 3739 3479
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 3515 89
all 4581
imp 4018 773
imp 4019 842
imp 4584 89
imp 4583 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4032 839
imp 4033 842
imp 4592 89
imp 4591 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
all 4598
spec 852 1 1118
spec 851 127 4600
spec 4599 112 4601
spec 4590 1 4602
* 563 723
s 4604
= 7 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 5
= 798 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 816
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
spec 4624 1 1118
imp 2337 4581
imp 4628 89
spec 4575 5 1118
mp 2337 1118 1118
mp 3515 4631 1118
intro 4632
mp 4629 4630 4633
intro 4634
mp 4577 4627 4635
intro 4636
mp 4626 1118 4637
intro 4638
gen 4639
mp 4582 4603 4640
intro 4641
dne 4642
mp 4580 1118 4643
intro 4644
gen 4645
mp 4555 4572 4646
intro 4647
dne 4648
intro 4649
gen 4650
mp 791 4553 4651
gen 4652
gen 4653
gen 4654
gen 4655
gen 4656
mp 858 4428 4657
intro 4658
imp 2026 89
imp 2026 842
= 1 1
imp 4660 4662
imp 4663 89
imp 4661 4664
imp 4665 89
spec 847 1 1118
mp 2026 1118 1118
intro 4668
dne 4669
intro 4670
mp 4661 1118 4671
intro 1971
mp 4663 4672 4673
intro 4674
mp 4666 4667 4675
intro 4676
mp 849 1118 4677
intro 4678
= 5 5
imp 2026 4680
imp 4660 104
imp 4682 89
imp 4681 4683
imp 4684 89
spec 847 5 1118
intro 2439
mp 4681 1118 4687
mp 4682 4688 4671
intro 4689
mp 4685 4686 4690
intro 4691
mp 849 1118 4692
intro 4693
mp 4660 4679 4694
intro 4695
dne 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 853 4659 4701
intro 4702
= 7 168
imp 4704 89
all 4705
imp 4706 89
imp 4707 789
all 4708
imp 916 822
all 4710
all 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4709 4718
imp 832 4719
all 4720
imp 970 978
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 2518 4729
all 4730
imp 325 4433
imp 2567 4732
all 4733
all 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4731 4741
ind 832
= 0 318
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 307 4748
imp 4749 89
imp 4750 786
imp 2567 4751
all 4752
all 4753
imp 4754 89
all 4755
imp 4756 89
spec 4739 0 1118
* 168 0
s 4759
= 7 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 5
= 0 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
imp 4773 4726
imp 2567 4774
all 4775
all 4776
spec 4755 0 1118
= 2 17
imp 4779 89
all 4780
imp 4781 89
= 665 0
imp 4783 89
all 4784
imp 4785 89
imp 97 1131
imp 4786 4787
spec 1144 0 1145
spec 4788 5 4789
mp 2567 4790 1118
spec 97 5 1118
mp 4782 4791 4792
mp 1117 1119 4793
intro 4794
dne 4795
intro 4796
intro 4797
gen 4798
gen 4799
mp 4777 4778 4800
intro 4801
mp 4757 4758 4802
intro 4803
intro 4804
mp 4742 4743 4805
imp 287 4436
spec 4807 1 1118
= 25 168
imp 4809 89
all 4810
imp 4811 89
imp 121 186
imp 740 4813
spec 2572 5 2573
spec 4814 6 4815
mp 379 4816 1118
spec 102 5 1118
mp 4812 4817 4818
mp 4707 4808 4819
intro 4820
gen 4821
mp 791 1118 4822
imp 933 4444
all 4824
all 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 2900 4041
imp 4833 2905
imp 4834 89
imp 4835 89
imp 3284 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 325 4841
imp 1529 4842
all 4843
all 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
* 563 690
s 4852
= 7 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 5
= 723 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
imp 4866 3479
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
= 665 283
imp 4874 89
all 4875
imp 4876 89
imp 821 89
all 4878
imp 4879 89
imp 920 4880
spec 4881 17 1118
spec 92 168 1118
mp 4877 4882 4883
imp 2923 4063
imp 4885 2927
imp 4886 89
imp 4887 89
imp 2074 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 325 4893
imp 1519 4894
all 4895
all 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 528 325
imp 1432 4904
all 4905
all 4906
imp 4907 89
imp 1428 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
* 1525 5
s 4916
= 665 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 112
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 1629 700
all 4931
all 4932
imp 4933 89
imp 4930 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 683 1402
all 4943
all 4944
imp 4945 89
imp 679 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
all 4954
= 798 692
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 689 4960
imp 4961 89
imp 4962 325
imp 683 4963
all 4964
all 4965
imp 4966 89
imp 679 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
all 4975
all 4976
spec 715 17 1118
spec 4977 5 4978
spec 4955 112 4979
spec 4942 1 4980
imp 2946 4083
imp 4982 2950
imp 4983 89
imp 4984 89
imp 3851 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 325 4990
imp 1556 4991
all 4992
all 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 1 1475
= 5 1321
imp 5001 5002
imp 5001 89
imp 5004 104
imp 5005 89
imp 5003 5006
imp 5007 89
imp 5008 89
imp 3943 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 325 5014
imp 1601 5015
all 5016
all 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 1539 4990
imp 1556 5025
all 5026
all 5027
imp 5028 89
all 5029
imp 5030 89
spec 5022 5 1118
spec 5029 1 1118
* 561 1676
s 5034
= 7 5035
imp 5036 89
all 5037
imp 5038 89
* 1 5035
+ 5040 5
= 1700 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5039 5046
imp 5047 89
imp 5048 4985
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 772 5053
imp 1995 5054
imp 732 5014
imp 1643 5056
all 5057
spec 5058 5 1118
spec 5055 1 5059
mp 1432 5060 1118
imp 732 1195
imp 1643 5062
all 5063
all 5064
imp 948 528
imp 1669 5066
all 5067
all 5068
imp 624 772
imp 1995 5070
imp 5069 5071
imp 1460 699
imp 2107 5073
all 5074
all 5075
imp 1195 732
imp 1643 5077
imp 5076 5078
all 5079
imp 1658 732
imp 511 5081
all 5082
all 5083
imp 528 948
imp 740 5085
imp 5084 5086
all 5087
all 5088
imp 1685 1316
imp 511 5090
all 5091
all 5092
imp 1745 1460
imp 740 5094
imp 5093 5095
all 5096
all 5097
all 5098
imp 1709 528
imp 511 5100
all 5101
all 5102
imp 747 1658
imp 740 5104
imp 5103 5105
all 5106
all 5107
all 5108
all 5109
= 1725 725
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 722 5115
imp 5116 89
imp 5117 528
imp 511 5118
all 5119
all 5120
= 1676 521
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 518 5126
imp 5127 89
imp 747 5128
imp 740 5129
imp 5121 5130
all 5131
all 5132
all 5133
all 5134
all 5135
spec 756 512 1118
spec 5136 364 5137
spec 5110 112 5138
spec 5099 17 5139
spec 5089 519 5140
spec 5080 5 5141
spec 5072 1 5142
mp 5065 5143 1118
mp 1432 5144 1118
mp 325 5145 1118
mp 528 5061 5146
intro 5147
mp 1432 5148 2242
mp 4893 1118 5149
intro 5150
imp 2946 4076
imp 2948 1822
imp 5153 89
imp 5152 5154
imp 5155 89
imp 5156 89
imp 1709 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
* 1593 1676
s 5163
= 7 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 5
= 1700 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 4985
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
* 1511 112
s 5183
= 7 5184
imp 5185 89
all 5186
imp 5187 89
* 1 5184
+ 5189 5
= 127 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5188 5195
imp 5196 89
= 1506 5184
imp 5198 89
all 5199
imp 5200 89
+ 5189 364
= 127 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
* 1548 127
s 5210
= 1578 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 512
= 364 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
= 7 5211
imp 5225 89
all 5226
imp 5227 89
+ 5216 5
= 364 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 4103
imp 5224 5237
* 1593 364
s 5239
= 169 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 17
= 512 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
= 7 5240
imp 5254 89
all 5255
imp 5256 89
+ 5245 5
= 512 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 104
imp 5253 5266
all 5267
spec 1942 519 1963
spec 5268 127 5269
spec 5238 1 5270
mp 5209 5271 1118
subst 1160 5 519 1118 1118
mp 5197 5272 5273
subst 5182 127 1 5274 1118
subst 5162 519 5 2440 5275
mp 4893 1118 5276
intro 5277
mp 1987 5151 5278
intro 5279
dne 5280
intro 5281
intro 5282
gen 5283
gen 5284
mp 4897 5033 5285
intro 5286
mp 5031 5032 5287
intro 5288
intro 5289
mp 4907 1118 1118
intro 5291
intro 5292
mp 4909 1118 5293
intro 5294
dne 5295
mp 4907 5290 5296
intro 5297
mp 1428 1118 1118
intro 5299
intro 5300
mp 4909 1118 5301
intro 5302
dne 5303
mp 1428 5298 5304
intro 5305
mp 4910 5306 1118
mp 5024 1118 5307
intro 5308
gen 5309
mp 4912 1118 5310
intro 5311
dne 5312
mp 5000 1118 5313
intro 5314
gen 5315
mp 4915 4981 5316
intro 5317
dne 5318
mp 4903 1118 5319
intro 5320
gen 5321
mp 4873 4884 5322
intro 5323
dne 5324
mp 4851 1118 5325
intro 5326
gen 5327
mp 827 1118 5328
intro 5329
dne 5330
mp 4832 1118 5331
intro 5332
gen 5333
mp 830 4823 5334
intro 5335
dne 5336
intro 5337
intro 5338
gen 5339
mp 4721 4806 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 837 4703 5345
intro 5346
imp 772 89
all 5348
imp 732 89
all 5350
imp 5351 89
= 798 318
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 307 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
all 5362
spec 335 512 1118
spec 5363 364 5364
spec 5352 5 5365
= 169 384
imp 5367 89
all 5368
imp 5369 89
+ 2215 17
= 512 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
* 561 512
s 5379
= 169 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 17
= 519 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
= 7 5380
imp 5394 89
all 5395
imp 5396 89
+ 5385 5
= 519 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5405 104
imp 5393 5406
* 563 519
s 5408
= 169 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 17
= 690 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
= 7 5409
imp 5423 89
all 5424
imp 5425 89
+ 5414 5
= 690 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 104
imp 5422 5435
all 5436
imp 1238 104
imp 3795 5438
all 5439
all 5440
= 798 462
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 460 5446
imp 5447 89
= 798 617
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 616 5453
imp 5454 89
imp 5455 104
imp 5448 5456
all 5457
all 5458
all 5459
spec 630 364 1118
spec 5460 127 5461
spec 5441 17 5462
spec 5437 1 5463
spec 5407 5 5464
= 562 364
imp 5466 89
all 5467
imp 5468 89
imp 3739 5405
imp 5469 5470
imp 948 699
imp 683 5472
all 5473
spec 5474 17 1118
spec 5471 1 5475
mp 2844 5476 1118
mp 772 5477 1118
mp 2223 5465 5478
mp 5378 5479 1118
subst 3739 1 5 5480 1118
mp 2337 1118 5481
intro 5482
gen 5483
mp 5349 5366 5484
intro 5485
dne 5486
intro 5487
intro 5488
intro 5489
gen 5490
gen 5491
gen 5492
gen 5493
gen 5494
gen 5495
gen 5496
mp 757 5347 5497
intro 5498
imp 363 268
imp 229 5500
all 5501
+ 364 17
+ 5503 1
= 5504 5
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 89
imp 229 5512
imp 5513 89
imp 5514 89
all 5515
+ 512 112
+ 5517 1
= 5518 5
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 271 5523
imp 5524 89
imp 5525 89
imp 229 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
spec 281 113 1118
spec 5531 5 5532
= 562 1388
imp 5534 89
all 5535
imp 5536 89
+ 1393 127
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 1406
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 699 650
imp 683 5554
all 5555
all 5556
imp 5557 89
all 5558
imp 3496 268
imp 229 5560
all 5561
= 3036 5
imp 5563 89
all 5564
imp 5565 89
imp 732 650
imp 1223 5567
all 5568
all 5569
imp 5570 89
all 5571
imp 5572 89
imp 5566 5573
imp 5562 5574
imp 229 5575
imp 948 650
imp 511 5577
all 5578
all 5579
imp 5580 89
all 5581
imp 5582 89
imp 3045 5583
imp 271 5584
imp 229 5585
all 5586
= 3080 5
imp 5588 89
all 5589
imp 5590 89
imp 2129 650
imp 511 5592
all 5593
all 5594
imp 5595 89
all 5596
imp 5597 89
imp 5591 5598
imp 271 5599
imp 229 5600
all 5601
all 5602
spec 663 127 1118
spec 5603 112 5604
spec 5587 17 5605
spec 5576 1 5606
mp 229 5607 1118
mp 5502 5608 1118
= 3501 5503
imp 5610 89
all 5611
imp 5612 89
= 3036 5517
imp 5614 89
all 5615
imp 5616 89
imp 5522 5566
imp 5617 5618
= 3041 17
imp 5620 89
all 5621
imp 5622 89
imp 108 3045
imp 5623 5624
all 5625
+ 127 5
spec 125 127 1118
spec 5626 5627 5628
spec 5619 1 5629
= 5627 5627
spec 5611 5 1118
refl 5627
law 5633
mp 5631 5632 5634
intro 5635
mp 5613 5630 5636
mp 5508 5637 1118
mp 3552 5609 5638
= 1506 1415
imp 5640 89
all 5641
imp 5642 89
+ 1420 364
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 1437
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
* 563 112
s 5660
= 562 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 127
= 5 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
= 127 1188
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 1186 5679
imp 5680 89
= 112 1188
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 1186 5686
imp 5687 89
imp 5681 5688
imp 1223 5689
all 5690
all 5691
imp 5692 89
imp 5674 5693
imp 5694 89
imp 5695 89
all 5696
imp 3496 416
imp 229 5698
all 5699
= 8 512
imp 5701 89
all 5702
imp 5703 89
imp 5704 497
imp 229 5705
all 5706
= 169 3112
imp 5708 89
all 5709
imp 5710 89
+ 3117 17
= 5 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
= 364 521
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 518 5724
imp 5725 89
imp 5726 535
imp 1432 5727
all 5728
all 5729
imp 5730 89
imp 5719 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 264 5736
imp 5707 5737
imp 493 5738
imp 264 368
imp 229 5740
all 5741
= 5 5371
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5370 5747
imp 5748 89
= 512 692
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 689 5754
imp 5755 89
= 112 692
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 689 5761
imp 5762 89
imp 5756 5763
imp 511 5764
all 5765
all 5766
imp 5767 89
imp 5749 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 363 5773
imp 5742 5774
imp 359 5775
all 5776
spec 551 1 1118
spec 550 5 5778
spec 5777 112 5779
spec 5739 17 5780
mp 225 5781 1118
mp 5700 5782 1118
= 5518 17
imp 5784 89
all 5785
imp 5786 89
= 113 5517
imp 5788 89
all 5789
imp 5790 89
+ 519 127
= 128 5792
imp 5793 89
all 5794
imp 5795 89
+ 5792 1
= 5797 5
imp 5798 89
all 5799
imp 5800 89
imp 5801 635
imp 5796 5802
= 3501 17
imp 5804 89
all 5805
imp 5806 89
imp 108 3552
imp 5807 5808
all 5809
spec 125 17 1118
spec 5810 5503 5811
spec 5803 5 5812
+ 17 364
= 5814 5503
spec 5789 364 1118
+ 1 112
= 113 5817
spec 15 17 1118
spec 5818 364 5819
mp 5815 5816 5820
intro 5821
mp 5791 5813 5822
mp 5787 5823 1118
mp 117 5783 5824
= 1578 4917
imp 5826 89
all 5827
imp 5828 89
+ 4922 512
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5829 5835
imp 5836 89
imp 1629 1461
all 5838
all 5839
imp 5840 89
imp 5837 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
spec 5847 1 1118
imp 732 5688
imp 1223 5851
all 5852
all 5853
imp 5854 89
imp 5674 5855
imp 5856 89
spec 5654 17 1118
mp 5674 1118 1118
= 364 963
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 961 5864
imp 5865 89
= 127 963
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 961 5871
imp 5872 89
imp 5866 5873
imp 1623 5874
= 364 692
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 689 5880
imp 5881 89
imp 5756 5882
imp 1629 5883
all 5884
spec 5885 5 1118
spec 5875 1 5886
mp 1223 5887 1118
imp 807 5866
imp 1623 5889
imp 1460 5756
imp 1629 5891
all 5892
spec 5893 5 1118
spec 5890 1 5894
mp 1223 5895 1118
mp 732 5896 1118
mp 5681 5888 5897
intro 5898
intro 5899
gen 5900
gen 5901
mp 5854 5859 5902
intro 5903
mp 5857 5858 5904
intro 5905
mp 5656 5850 5906
intro 5907
intro 5908
mp 5692 1118 1118
intro 5910
intro 5911
mp 5694 1118 5912
intro 5913
dne 5914
mp 5692 5909 5915
intro 5916
intro 5859
intro 5918
mp 5694 1118 5919
intro 5920
dne 5921
mp 5674 5917 5922
intro 5923
mp 5695 5924 1118
mp 5849 1118 5925
intro 5926
gen 5927
mp 5697 5825 5928
intro 5929
dne 5930
mp 5659 1118 5931
intro 5932
gen 5933
mp 5559 5639 5934
intro 5935
dne 5936
intro 5937
mp 5508 1118 1118
intro 5939
intro 5940
mp 5510 1118 5941
intro 5942
dne 5943
mp 5508 5938 5944
intro 5945
mp 5502 1118 1118
intro 5947
intro 5948
mp 5510 1118 5949
intro 5950
dne 5951
mp 5502 5946 5952
intro 5953
mp 5511 1118 1118
intro 5955
intro 5956
mp 5513 1118 5957
intro 5958
dne 5959
mp 5511 5954 5960
intro 5961
mp 229 1118 1118
intro 5963
intro 5964
mp 5513 1118 5965
intro 5966
dne 5967
mp 229 5962 5968
intro 5969
mp 5514 5970 1118
mp 5553 1118 5971
intro 5972
gen 5973
mp 5516 5533 5974
intro 5975
dne 5976
gen 5977
gen 5978
gen 5979
gen 5980
mp 716 5499 5981
intro 5982
imp 699 5688
imp 1182 5984
all 5985
all 5986
imp 5987 89
all 5988
imp 5989 89
imp 264 5990
all 5991
spec 5991 5 1118
mp 1123 5993 1374
intro 5994
imp 2678 5984
all 5996
all 5997
imp 5998 89
all 5999
imp 6000 89
imp 423 6001
imp 5991 6002
all 6003
imp 2567 651
all 6005
all 6006
imp 6007 89
all 6008
imp 6009 89
imp 4782 6010
ind 5991
imp 1195 4750
imp 2567 6013
all 6014
all 6015
spec 6008 0 1118
mp 6016 6017 4800
intro 6018
intro 6019
mp 6011 6012 6020
mp 264 1118 1118
imp 732 535
imp 916 6023
all 6024
all 6025
imp 6026 89
all 6027
imp 6028 89
imp 970 89
all 6030
spec 4558 5 4571
imp 948 5763
imp 933 6033
all 6034
all 6035
imp 6036 89
all 6037
imp 6038 89
= 169 2087
imp 6040 89
all 6041
imp 6042 89
+ 2092 17
= 5 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 5882 5763
imp 683 6052
all 6053
all 6054
imp 6055 89
imp 6051 6056
imp 6057 89
imp 6058 89
all 6059
= 59 512
imp 6061 89
all 6062
imp 6063 89
imp 3496 6064
imp 229 6065
all 6066
* 563 512
s 6068
= 169 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 17
= 5 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
= 512 725
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 722 6087
imp 6088 89
= 112 725
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 722 6094
imp 6095 89
imp 6089 6096
imp 1223 6097
all 6098
all 6099
imp 6100 89
imp 6082 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 3496 6106
imp 6067 6107
imp 2579 6108
= 216 512
imp 6110 89
all 6111
imp 6112 89
= 59 519
imp 6114 89
all 6115
imp 6116 89
imp 264 6117
imp 229 6118
all 6119
= 5 2330
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 2329 6125
imp 6126 89
= 519 941
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 939 6132
imp 6133 89
= 112 941
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 939 6139
imp 6140 89
imp 6134 6141
imp 511 6142
all 6143
all 6144
imp 6145 89
imp 6127 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 5704 6151
imp 6120 6152
imp 6113 6153
all 6154
imp 3298 535
imp 511 6156
all 6157
all 6158
imp 6159 89
imp 507 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 264 6165
imp 500 6166
imp 493 6167
all 6168
all 6169
spec 551 5 1118
spec 6170 112 6171
spec 6155 17 6172
spec 6109 1 6173
mp 359 6174 1118
= 8 519
imp 6176 89
all 6177
imp 6178 89
imp 6179 6064
imp 229 6180
spec 6181 1 1118
mp 229 6182 1118
= 128 512
imp 6184 89
all 6185
imp 6186 89
= 25 364
imp 6188 89
all 6189
imp 6190 89
imp 3552 108
imp 6191 6192
spec 125 1 1118
spec 124 112 6194
spec 6193 364 6195
mp 363 6196 1118
mp 6187 6197 1118
mp 5704 6183 6198
intro 6199
intro 6200
gen 6201
mp 371 6175 6202
= 3041 127
imp 6204 89
all 6205
imp 6206 89
imp 5591 108
imp 2237 6208
spec 124 512 6194
spec 6209 112 6210
* 561 519
s 6212
= 7 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 5
= 690 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
= 8 690
imp 6227 89
all 6228
imp 6229 89
imp 6226 6230
= 8 723
imp 6232 89
all 6233
imp 6234 89
imp 732 6235
all 6236
= 8 798
imp 6238 89
all 6239
imp 6240 89
imp 5359 6241
all 6242
all 6243
spec 556 512 1118
spec 6244 364 6245
spec 6237 17 6246
spec 6231 1 6247
mp 970 6248 1118
mp 6179 6211 6249
mp 6207 6250 1118
mp 363 6203 6251
imp 1460 6096
imp 1529 6253
all 6254
all 6255
imp 6256 89
all 6257
imp 6258 89
spec 6257 1 1118
= 512 1231
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 1229 6265
imp 6266 89
= 127 1231
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 1229 6272
imp 6273 89
imp 6267 6274
imp 1219 6275
= 364 941
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 939 6281
imp 6282 89
imp 6134 6283
imp 1432 6284
all 6285
spec 6286 5 1118
spec 6276 1 6287
mp 683 6288 1118
imp 2025 6267
imp 1219 6290
imp 1658 6134
imp 1432 6292
all 6293
spec 6294 5 1118
spec 6291 1 6295
mp 683 6296 1118
mp 948 6297 1118
mp 5882 6289 6298
intro 6299
spec 1825 364 1826
spec 1832 364 1833
mp 933 6302 1118
mp 3509 6301 6303
mp 3511 6304 1118
mp 683 6300 6305
mp 5763 1118 6306
intro 6307
* 6 690
s 6309
= 169 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 17
= 127 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
subst 839 5 364 1118 2439
= 7 3557
imp 6325 89
all 6326
imp 6327 89
+ 3562 5
= 798 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
* 1525 690
s 6337
= 7 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 5
= 127 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
= 1506 3580
imp 6352 89
all 6353
imp 6354 89
+ 3585 364
= 1321 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 3593 4177
imp 6363 6364
= 169 4110
imp 6366 89
all 6367
imp 6368 89
+ 4115 17
= 1475 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
= 7 4110
imp 6378 89
all 6379
imp 6380 89
+ 4115 5
= 1475 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 104
imp 6377 6390
all 6391
= 169 2061
imp 6393 89
all 6394
imp 6395 89
+ 2066 17
= 1676 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
imp 2074 104
imp 6404 6405
all 6406
all 6407
= 1700 462
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 460 6413
imp 6414 89
= 1700 617
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 616 6420
imp 6421 89
imp 6422 104
imp 6415 6423
all 6424
all 6425
all 6426
spec 630 723 1118
spec 6427 690 6428
spec 6408 364 6429
spec 6392 112 6430
spec 6365 1 6431
mp 3570 6432 1118
mp 6336 6433 1118
subst 6351 112 1 6434 1118
intro 6435
= 169 2247
imp 6437 89
all 6438
imp 6439 89
+ 2252 17
= 1321 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
refl 364
law 6449
subst 3472 364 5 6324 6450
subst 6448 5 364 6451 1118
mp 6336 6436 6452
subst 6323 364 5 6324 6453
mp 5763 1118 6454
intro 6455
mp 3511 6308 6456
intro 6457
dne 6458
intro 6459
intro 6460
gen 6461
gen 6462
mp 6036 6260 6463
intro 6464
intro 6465
mp 6055 1118 1118
intro 6467
intro 6468
mp 6057 1118 6469
intro 6470
dne 6471
mp 6055 6466 6472
intro 6473
mp 6051 1118 1118
intro 6475
intro 6476
mp 6057 1118 6477
intro 6478
dne 6479
mp 6051 6474 6480
intro 6481
mp 6058 6482 1118
mp 6259 1118 6483
intro 6484
gen 6485
mp 6060 6252 6486
intro 6487
dne 6488
mp 6039 1118 6489
intro 6490
gen 6491
mp 6031 6032 6492
intro 6493
dne 6494
mp 6029 1118 6495
intro 6496
gen 6497
mp 5989 6022 6498
intro 6499
dne 6500
intro 6501
imp 186 108
imp 4812 6503
spec 124 193 6194
spec 6504 17 6505
spec 102 1 1118
mp 102 6506 6507
mp 423 6508 1118
mp 264 6502 6509
intro 6510
intro 6511
gen 6512
mp 6004 6021 6513
mp 5992 5995 6514
intro 6515
intro 6516
intro 6517
gen 6518
gen 6519
gen 6520
gen 6521
mp 664 5983 6522
intro 6523
+ 470 5
= 6525 364
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 616 6530
imp 6531 89
+ 470 17
= 6533 364
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 460 6538
imp 6539 89
= 665 2087
imp 6541 89
all 6542
imp 6543 89
* 2087 1
+ 6545 112
= 6546 512
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
+ 6545 5
= 6554 512
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 2091 6559
imp 6560 89
imp 6561 1822
imp 6553 6562
* 6069 1
+ 6564 17
= 6565 519
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6073 6570
imp 6571 89
= 7 6069
imp 6573 89
all 6574
imp 6575 89
+ 6564 5
= 6577 519
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 6584 104
imp 6572 6585
all 6586
= 587 690
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 586 6592
imp 6593 89
= 289 690
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 287 6599
imp 6600 89
imp 6601 104
imp 6594 6602
all 6603
all 6604
spec 606 127 1118
spec 6605 302 6606
spec 6587 5 6607
spec 6563 1 6608
imp 2100 6561
* 514 1
+ 6611 5
= 6612 519
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 518 6617
imp 6618 89
imp 528 6619
all 6620
= 690 318
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 307 6626
imp 6627 89
= 309 690
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 307 6633
imp 6634 89
imp 6628 6635
all 6636
all 6637
spec 611 127 1118
spec 6638 112 6639
spec 6621 17 6640
spec 6610 5 6641
mp 469 6642 1118
mp 6540 6609 6643
spec 6610 1 6641
mp 624 6645 1118
mp 6532 6644 6646
intro 6647
intro 6648
gen 6649
gen 6650
gen 6651
gen 6652
gen 6653
mp 631 6524 6654
intro 6655
mp 307 1118 1118
intro 6657
intro 6658
mp 324 1118 6659
intro 6660
dne 6661
mp 307 1118 6662
mp 322 1118 1118
intro 6664
intro 6665
mp 324 1118 6666
intro 6667
dne 6668
spec 6535 1 1118
* 428 5
+ 6671 17
= 6672 1
refl 127
law 6674
subst 773 127 318 1118 6675
= 6672 42
= 470 461
spec 66 303 1118
spec 6678 1 6679
refl 309
law 6681
subst 6677 308 317 6680 6682
subst 6673 318 127 6676 6683
mp 310 6670 6684
intro 6685
mp 6537 1118 6686
intro 6687
gen 6688
mp 321 6669 6689
intro 6690
dne 6691
mp 313 6663 6692
intro 6693
intro 6694
gen 6695
gen 6696
gen 6697
gen 6698
mp 612 6656 6699
intro 6700
imp 573 89
all 6702
+ 568 17
= 569 6704
+ 1 127
= 6706 5817
imp 6707 838
+ 1 364
= 6709 13
imp 6710 4219
all 6711
spec 46 112 1118
spec 6712 17 6713
spec 6708 568 6714
* 563 17
+ 6716 127
= 6717 1
= 512 1
* 563 1
+ 6720 112
+ 6716 112
= 6721 6722
imp 264 1822
imp 121 6724
spec 214 5 1118
spec 6725 1 6726
= 562 925
imp 6728 89
all 6729
imp 6730 89
+ 1387 112
= 6732 512
+ 6720 127
= 6734 512
imp 6735 204
imp 6733 6736
imp 6731 6737
= 1506 1525
imp 6739 89
all 6740
imp 6741 89
+ 1414 127
= 6743 519
* 925 1
+ 6745 364
= 6746 519
imp 6747 204
imp 6744 6748
imp 6742 6749
all 6750
= 1578 1511
imp 6752 89
all 6753
imp 6754 89
+ 4916 364
= 6756 690
* 1525 1
+ 6758 17
= 6759 690
imp 6760 204
imp 6757 6761
imp 6755 6762
all 6763
all 6764
= 562 1548
imp 6766 89
all 6767
imp 6768 89
* 1511 5
+ 6770 112
= 6771 723
* 1511 1
+ 6773 17
= 6774 723
imp 6775 204
imp 6772 6776
imp 6769 6777
all 6778
all 6779
all 6780
= 569 798
= 572 798
imp 6783 204
imp 6782 6784
imp 567 6785
all 6786
all 6787
all 6788
all 6789
spec 581 364 1118
spec 6790 127 6791
spec 6781 17 6792
spec 6765 112 6793
spec 6751 1 6794
spec 6738 5 6795
mp 2742 6796 1118
mp 573 6797 1118
mp 570 6798 1118
mp 108 6727 6799
= 6717 512
= 6721 512
imp 6802 264
imp 6801 6803
imp 3020 6804
+ 1414 364
= 6806 519
+ 6745 127
= 6808 519
imp 6809 204
imp 6807 6810
imp 3024 6811
all 6812
= 1607 1511
imp 6814 89
all 6815
imp 6816 89
+ 4916 512
= 6818 690
imp 6819 6761
imp 6817 6820
all 6821
all 6822
spec 6781 112 6792
spec 6823 17 6824
spec 6813 5 6825
spec 6805 1 6826
mp 567 6827 1118
mp 570 6828 1118
mp 573 6829 1118
mp 204 6800 6830
subst 839 5 1 6831 2439
subst 842 1 5 6832 1971
refl 6704
law 6834
subst 6723 5 1 6833 6835
= 1 6732
refl 572
law 6838
subst 6837 572 364 1118 6839
subst 6719 572 6704 6836 6840
subst 6718 364 6704 6841 1118
mp 6705 6715 6842
mp 2026 1118 6843
intro 6844
gen 6845
mp 6703 1118 6846
intro 6847
dne 6848
mp 37 1118 6849
intro 6850
gen 6851
mp 590 1118 6852
intro 6853
dne 6854
intro 6855
mp 598 1118 1118
intro 6857
intro 6858
mp 600 1118 6859
intro 6860
dne 6861
mp 598 6856 6862
intro 6863
mp 287 1118 1118
intro 6865
intro 6866
mp 600 1118 6867
intro 6868
dne 6869
mp 287 6864 6870
intro 6871
mp 601 6872 1118
intro 6873
mp 591 1118 1118
intro 6875
intro 6876
mp 593 1118 6877
intro 6878
dne 6879
mp 591 6874 6880
intro 6881
mp 586 1118 1118
intro 6883
intro 6884
mp 593 1118 6885
intro 6886
dne 6887
mp 586 6882 6888
intro 6889
mp 594 6890 1118
intro 6891
intro 6892
gen 6893
gen 6894
gen 6895
gen 6896
mp 607 6701 6897
intro 6898
s 6717
+ 6900 1
= 6901 6717
imp 6902 89
all 6903
imp 6904 89
spec 181 569 1118
+ 6732 1
= 6907 6717
imp 6908 89
all 6909
imp 6910 89
= 6901 6732
imp 6912 89
all 6913
imp 6914 89
* 925 112
+ 6916 364
s 6917
+ 6918 1
* 925 17
+ 6920 127
= 6919 6921
imp 6922 89
all 6923
imp 6924 89
+ 6921 1
= 6926 5
imp 6927 89
all 6928
imp 6929 89
= 6919 5
imp 6931 89
all 6932
imp 6933 89
imp 6930 6934
imp 6925 6935
* 1525 127
+ 6937 512
s 6938
+ 6939 1
= 6940 17
imp 6941 89
all 6942
imp 6943 89
= 6940 5
imp 6945 89
all 6946
imp 6947 89
imp 108 6948
imp 6944 6949
all 6950
s 569
spec 125 6952 1118
spec 6951 572 6953
spec 6936 569 6954
+ 6716 563
+ 6956 1
= 6957 6732
imp 6958 89
all 6959
imp 6960 89
= 6901 6956
imp 6962 89
all 6963
imp 6964 89
+ 6916 925
= 6919 6966
imp 6967 89
all 6968
imp 6969 89
+ 6966 1
= 6971 5
imp 6972 89
all 6973
imp 6974 89
imp 6975 6934
imp 6970 6976
+ 568 561
spec 6951 6978 6953
spec 6977 572 6979
+ 6716 561
+ 6981 1
= 6982 6956
imp 6983 89
all 6984
imp 6985 89
= 6901 6981
imp 6987 89
all 6988
imp 6989 89
+ 6916 563
= 6919 6991
imp 6992 89
all 6993
imp 6994 89
+ 6991 1
= 6996 5
imp 6997 89
all 6998
imp 6999 89
imp 7000 6934
imp 6995 7001
+ 568 283
spec 6951 7003 6953
spec 7002 6978 7004
= 6952 7003
= 6900 1
imp 7007 6934
spec 110 6952 1118
spec 7008 7003 7009
= 1 6981
addS 568 112
law 7012
refl 7003
law 7014
subst 7011 7003 6952 7013 7015
mp 7006 7010 7016
mp 6990 7005 7017
+ 6716 1
= 7019 6716
imp 7020 89
all 7021
imp 7022 89
+ 6916 1
= 7024 6916
imp 7025 89
all 7026
imp 7027 89
+ 6916 5
= 6996 7029
imp 7030 89
all 7031
imp 7032 89
imp 3637 7033
imp 7028 7034
+ 6937 1
= 7036 6937
imp 7037 89
all 7038
imp 7039 89
+ 6937 17
+ 7041 1
+ 6937 5
= 7042 7043
imp 7044 89
all 7045
imp 7046 89
imp 108 7047
imp 7040 7048
all 7049
* 1511 364
+ 7051 1
= 7052 112
imp 7053 89
all 7054
imp 7055 89
+ 7051 17
+ 7057 1
= 7058 135
imp 7059 89
all 7060
imp 7061 89
imp 108 7062
imp 7056 7063
all 7064
all 7065
spec 144 568 1118
spec 7066 568 7067
spec 7050 283 7068
spec 7035 561 7069
spec 92 568 1118
mp 7023 7070 7071
mp 567 7072 1118
mp 6986 7018 7073
mp 6965 6980 7074
+ 1387 1
= 7076 6732
imp 7077 89
all 7078
imp 7079 89
= 6957 1387
imp 7081 89
all 7082
imp 7083 89
= 6971 6920
imp 7085 89
all 7086
imp 7087 89
+ 6920 1
= 7089 5
imp 7090 89
all 7091
imp 7092 89
imp 7093 6975
imp 7088 7094
+ 6937 1525
+ 7096 1
= 7097 17
imp 7098 89
all 7099
imp 7100 89
= 7097 5
imp 7102 89
all 7103
imp 7104 89
imp 108 7105
imp 7101 7106
all 7107
spec 125 6978 1118
spec 7108 571 7109
spec 7095 572 7110
* 563 168
+ 7112 1
= 7113 1387
imp 7114 89
all 7115
imp 7116 89
= 6957 7112
imp 7118 89
all 7119
imp 7120 89
* 925 283
= 6971 7122
imp 7123 89
all 7124
imp 7125 89
+ 7122 1
= 7127 5
imp 7128 89
all 7129
imp 7130 89
imp 7131 6975
imp 7126 7132
* 561 6
spec 7108 7134 7109
spec 7133 571 7135
= 6978 7134
= 6956 1
imp 7138 6975
spec 110 6978 1118
spec 7139 7134 7140
= 1 7112
mulS 561 5
law 7143
refl 7134
law 7145
subst 7142 7134 6978 7144 7146
mp 7137 7141 7147
mp 7121 7136 7148
= 1506 563
imp 7150 89
all 7151
imp 7152 89
= 7127 1414
imp 7154 89
all 7155
imp 7156 89
imp 1131 7157
imp 3574 7158
* 1525 17
+ 7160 1
= 7161 4916
imp 7162 89
all 7163
imp 7164 89
imp 108 7165
imp 3578 7166
all 7167
= 4136 112
imp 7169 89
all 7170
imp 7171 89
* 1511 17
+ 7173 1
= 7174 148
imp 7175 89
all 7176
imp 7177 89
imp 108 7178
imp 7172 7179
all 7180
all 7181
spec 157 561 1118
spec 7182 561 7183
spec 7168 6 7184
spec 7159 1 7185
spec 92 561 1118
mp 7153 7186 7187
mp 186 7188 1118
mp 7117 7149 7189
mp 7084 7111 7190
= 572 572
spec 7078 17 1118
mp 7192 7193 6839
intro 7194
mp 7080 7191 7195
mp 6961 7075 7196
mp 6915 6955 7197
= 572 569
= 6732 1
imp 7200 6930
spec 110 572 1118
spec 7201 569 7202
= 1 6717
refl 569
law 7205
subst 7204 569 364 1118 7206
subst 7200 364 569 7207 1118
mp 7199 7203 7208
mp 6911 7198 7209
mp 6905 6906 7210
intro 7211
imp 204 89
spec 559 1 1118
spec 558 5 7214
mp 7213 7215 1118
mp 186 7212 7216
intro 7217
dne 7218
intro 7219
intro 7220
intro 7221
gen 7222
gen 7223
gen 7224
gen 7225
gen 7226
gen 7227
mp 582 6899 7228
intro 7229
imp 842 89
spec 210 1 1118
spec 209 5 7232
imp 272 264
spec 206 5 1118
spec 7234 1 7235
mp 200 7236 1118
mp 204 7233 7237
imp 1822 121
spec 110 5 1118
spec 7239 1 7240
subst 842 1 5 1118 1971
mp 104 7241 7242
mp 108 1118 7243
intro 7244
mp 7231 7238 7245
intro 7246
gen 7247
gen 7248
mp 560 7230 7249
intro 7250
+ 5 317
= 7252 127
spec 6189 317 1118
* 5 428
+ 17 7255
= 7256 1
= 25 42
spec 15 5 1118
spec 7258 317 7259
subst 7257 318 127 6676 7260
mp 7253 7254 7261
intro 7262
mp 6191 1118 7263
intro 7264
gen 7265
mp 321 6669 7266
intro 7267
dne 7268
intro 7269
gen 7270
gen 7271
gen 7272
gen 7273
mp 557 7251 7274
intro 7275
* 1080 1
* 2087 17
s 7278
= 7277 7279
imp 7280 89
all 7281
imp 7282 89
imp 879 7283
all 7284
imp 7285 89
all 7286
imp 204 368
imp 229 7288
all 7289
* 1247 1
* 957 17
s 7292
= 7291 7293
imp 7294 89
all 7295
imp 7296 89
imp 423 7297
all 7298
imp 7299 89
all 7300
imp 7301 89
imp 7290 7302
imp 359 7303
spec 442 17 1118
spec 7304 5 7305
mp 493 7306 1118
mp 500 7307 1118
+ 2092 112
= 5 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 6544 7314
imp 7315 89
imp 699 5763
imp 683 7317
all 7318
all 7319
imp 7320 89
imp 7316 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
s 6671
* 427 364
+ 7328 17
* 7327 7329
+ 364 7330
= 7331 462
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 460 7336
imp 7337 89
* 6069 112
s 7339
* 6068 519
+ 7341 127
* 7340 7342
+ 519 7343
= 7344 521
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 518 7349
imp 7350 89
imp 528 7351
imp 511 7352
all 7353
all 7354
imp 7355 89
imp 7338 7356
imp 7357 89
s 308
* 302 127
+ 7360 5
* 7359 7361
+ 127 7362
spec 7324 7363 1118
= 25 427
imp 7365 89
all 7366
imp 7367 89
imp 121 1831
spec 175 5 1118
spec 7369 302 7370
= 128 427
imp 7372 89
all 7373
imp 7374 89
= 113 364
imp 7376 89
all 7377
imp 7378 89
imp 3552 121
imp 7379 7380
= 128 17
imp 7382 89
all 7383
imp 7384 89
imp 108 635
imp 7385 7386
all 7387
spec 125 5 1118
spec 7388 112 7389
spec 7381 302 7390
mp 866 7391 1118
* 51 127
+ 7393 1
= 7394 427
imp 7395 89
all 7396
imp 7397 89
= 128 7393
imp 7399 89
all 7400
imp 7401 89
* 51 364
= 3501 7403
imp 7404 89
all 7405
imp 7406 89
+ 7403 1
= 7408 5
imp 7409 89
all 7410
imp 7411 89
imp 7412 3552
imp 7407 7413
= 3036 17
imp 7415 89
all 7416
imp 7417 89
imp 108 5566
imp 7418 7419
all 7420
spec 125 112 1118
spec 7421 2580 7422
spec 7414 302 7423
= 112 2580
imp 4177 3552
spec 110 112 1118
spec 7426 2580 7427
= 1 7393
spec 56 112 1118
refl 2580
law 7431
subst 7429 2580 112 7430 7432
mp 7425 7428 7433
mp 7402 7424 7434
= 128 127
imp 7436 89
all 7437
imp 7438 89
= 216 283
imp 7440 89
all 7441
imp 7442 89
= 216 561
imp 7444 89
all 7445
imp 7446 89
= 7408 568
imp 7448 89
all 7449
imp 7450 89
imp 3552 7451
imp 7447 7452
= 216 563
imp 7454 89
all 7455
imp 7456 89
+ 2535 1
= 7458 1387
imp 7459 89
all 7460
imp 7461 89
imp 108 7462
imp 7457 7463
all 7464
= 7458 148
imp 7466 89
all 7467
imp 7468 89
imp 108 7469
imp 493 7470
all 7471
all 7472
spec 157 51 1118
spec 7473 168 7474
spec 7465 112 7475
spec 7453 112 7476
spec 220 17 1118
mp 7443 7477 7478
spec 92 112 1118
mp 7439 7479 7480
mp 7398 7435 7481
mp 7375 7392 7482
mp 7368 7371 7483
mp 460 1118 7484
* 1 7361
+ 7486 127
* 7487 303
+ 7488 5
= 7363 7489
spec 7333 7487 1118
s 470
* 7492 7329
+ 364 7493
* 1 7329
+ 7495 364
* 7496 428
+ 7497 17
= 7494 7498
s 6545
* 2086 512
+ 7501 5
* 7500 7502
+ 512 7503
* 1 7502
+ 7505 512
* 7506 2087
+ 7507 5
= 7504 7508
all 7509
s 6564
* 6068 17
+ 7512 5
* 7511 7513
+ 17 7514
* 1 7513
+ 7516 17
* 7517 6069
+ 7518 5
= 7515 7519
all 7520
all 7521
spec 455 302 1118
spec 7522 127 7523
spec 7510 5 7524
spec 7499 1 7525
mp 7490 7491 7526
intro 7527
mp 7335 7485 7528
intro 7529
mp 7338 1118 7530
= 6611 7343
imp 7532 89
all 7533
imp 7534 89
* 759 1
= 7536 5
imp 7537 89
all 7538
imp 7539 89
+ 690 5
= 7541 2330
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 2329 7546
imp 7547 89
imp 7540 7548
imp 2337 7549
+ 7501 112
* 7279 7551
= 169 3726
imp 7553 89
all 7554
imp 7555 89
+ 3731 17
= 723 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
* 3726 1
= 7565 5
imp 7566 89
all 7567
imp 7568 89
+ 723 5
= 7570 7557
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7556 7575
imp 7576 89
imp 7569 7577
imp 7564 7578
all 7579
= 169 793
imp 7581 89
all 7582
imp 7583 89
+ 799 17
= 798 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
* 793 1
= 7593 5
imp 7594 89
all 7595
imp 7596 89
+ 798 5
= 7598 7585
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7584 7603
imp 7604 89
imp 7597 7605
imp 7592 7606
all 7607
all 7608
= 1321 462
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 460 7614
imp 7615 89
+ 1321 5
= 7617 462
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 460 7622
imp 7623 89
imp 474 7624
imp 7616 7625
all 7626
all 7627
all 7628
spec 488 512 1118
spec 7629 364 7630
spec 7609 5 7631
spec 7580 1 7632
spec 7550 7552 7633
mp 528 7634 1118
= 6611 7340
imp 7636 89
all 7637
imp 7638 89
* 925 519
s 7640
* 7641 127
s 7642
= 7536 7643
imp 7644 89
all 7645
imp 7646 89
* 7643 5
= 7536 7648
imp 7649 89
all 7650
imp 7651 89
imp 7647 7652
= 7565 17
imp 7654 89
all 7655
imp 7656 89
= 7565 69
imp 7658 89
all 7659
imp 7660 89
imp 7657 7661
all 7662
spec 249 1080 1118
spec 7663 7279 7664
spec 7653 7551 7665
* 1283 1
= 7667 7643
imp 7668 89
all 7669
imp 7670 89
imp 1068 7671
spec 7672 5 1118
mp 511 7673 1118
mp 7639 7666 7674
mp 7535 7635 7675
intro 7676
intro 7677
gen 7678
gen 7679
mp 7355 7531 7680
intro 7681
mp 7358 7364 7682
intro 7683
mp 7326 1118 7684
intro 7685
gen 7686
mp 7287 7308 7687
intro 7688
dne 7689
intro 7690
intro 7691
intro 7692
gen 7693
gen 7694
gen 7695
gen 7696
mp 552 7276 7697
intro 7698
mp 460 1118 1118
intro 7700
intro 7701
mp 468 1118 7702
intro 7703
dne 7704
mp 460 1118 7705
mp 466 1118 1118
intro 7707
intro 7708
mp 468 1118 7709
intro 7710
dne 7711
+ 512 17
= 7713 7309
imp 7714 89
all 7715
imp 7716 89
= 6545 17
imp 7718 89
all 7719
+ 519 112
+ 6074 127
= 7721 7722
imp 7723 89
all 7724
imp 7725 89
* 8 2087
+ 7727 112
= 7713 7728
spec 7724 8 1118
* 18 6069
+ 7731 127
= 5817 7732
* 5 2087
+ 7734 112
refl 512
law 7736
subst 808 512 7735 1118 7737
* 17 6069
+ 7739 127
+ 7740 1
= 7741 7732
* 6069 5
= 1 7743
refl 6545
law 7745
subst 7744 6545 17 1118 7746
subst 891 17 6545 7747 2644
+ 7740 7743
= 7749 1
* 127 364
* 1 7751
* 1 364
* 5 7751
* 5 364
+ 7755 112
+ 7754 7756
+ 5 7757
+ 7753 7758
+ 7752 7759
+ 1 7760
= 1 7732
= 7732 1
+ 7754 7755
+ 5 7764
+ 7753 7765
+ 7752 7766
+ 1 7767
+ 7768 112
* 364 512
* 5 7770
* 5 512
* 17 7770
* 17 512
+ 7773 7774
+ 17 7775
+ 7772 7776
+ 7771 7777
+ 5 7778
+ 7779 127
= 7780 1
+ 7767 112
+ 1 7782
+ 7778 127
+ 5 7784
= 7785 8
= 7784 1
+ 7766 112
+ 7752 7788
+ 7777 127
+ 7771 7790
+ 7771 1
= 7791 7792
= 7790 1
+ 7765 112
+ 7753 7795
+ 7776 127
+ 7772 7797
+ 7772 1
= 7798 7799
= 7797 1
+ 7764 112
+ 5 7802
+ 7775 127
+ 17 7804
= 7805 25
+ 7775 1
+ 7774 1
+ 7773 7808
= 7807 7809
* 512 519
* 112 7811
+ 7812 5
+ 7813 1
+ 7812 8
= 7814 7815
all 7816
spec 23 7754 1118
spec 7817 7755 7818
spec 7810 112 7819
refl 7803
law 7821
subst 7806 7802 7757 7820 7822
+ 7776 1
+ 17 7807
= 7824 7825
+ 112 8
= 159 7827
all 7828
spec 23 5 1118
spec 7829 7764 7830
spec 7826 112 7831
subst 7801 7803 7758 7823 7832
refl 7796
law 7834
subst 7800 7795 7758 7833 7835
+ 7777 1
+ 7772 7824
= 7837 7838
* 17 519
+ 7840 5
+ 7841 1
+ 7840 8
= 7842 7843
all 7844
spec 23 7753 1118
spec 7845 7765 7846
spec 7839 112 7847
subst 7794 7796 7759 7836 7848
refl 7789
law 7850
subst 7793 7788 7759 7849 7851
+ 7778 1
+ 7771 7837
= 7853 7854
* 17 7811
+ 7856 5
+ 7857 1
+ 7856 8
= 7858 7859
all 7860
spec 23 7752 1118
spec 7861 7766 7862
spec 7855 112 7863
subst 7787 7789 7760 7852 7864
refl 7783
law 7866
subst 7786 7782 7760 7865 7867
+ 7779 1
+ 5 7853
= 7869 7870
spec 23 1 1118
spec 22 7767 7872
spec 7871 112 7873
subst 7781 7783 7761 7868 7874
= 7732 6706
= 7731 1
+ 7751 364
+ 51 7878
* 13 7879
+ 5 17
+ 7770 512
+ 51 7882
* 7881 7883
= 7884 1
+ 7752 7753
+ 1 7886
+ 7887 7765
+ 7771 7772
+ 5 7889
+ 7890 7776
= 7891 1
+ 7886 7765
+ 1 7893
+ 7889 7776
+ 5 7895
= 7896 8
+ 7889 1
+ 7771 7799
= 7898 7899
spec 7861 7753 7862
spec 7900 7765 7901
refl 7894
law 7903
subst 7897 7893 7767 7902 7904
+ 7890 1
+ 5 7898
= 7906 7907
spec 22 7886 7872
spec 7908 7765 7909
subst 7892 7894 7768 7905 7910
* 1 7879
* 5 7879
+ 7912 7913
* 5 7883
* 17 7883
+ 7915 7916
= 7917 1
+ 7887 7913
+ 7890 7916
= 7920 7906
= 7916 1
* 5 51
* 5 7878
+ 7923 7924
* 17 51
* 17 7882
+ 7926 7927
= 7928 1
+ 5 7924
+ 17 7927
= 7931 25
+ 7770 1
* 17 7933
+ 7773 70
= 7934 7935
* 112 8
+ 148 238
= 7937 7938
all 7939
spec 74 5 1118
spec 7940 7751 7941
spec 7936 364 7942
refl 7930
law 7944
subst 7932 7924 7764 7943 7945
+ 1 7927
= 7928 7947
spec 53 5 1118
refl 7925
law 7950
subst 7948 7923 5 7949 7951
subst 7929 7930 7765 7946 7952
* 17 216
+ 7926 70
= 7954 7955
spec 7940 51 7941
spec 7956 7878 7957
subst 7922 7925 7765 7953 7958
refl 7919
law 7960
subst 7921 7913 7765 7959 7961
+ 1 7916
= 7917 7963
= 7915 1
* 1 7878
+ 52 7966
* 5 7882
+ 7923 7968
= 7969 1
+ 1 7966
+ 5 7968
= 7972 8
* 5 7933
+ 7771 59
= 7974 7975
spec 74 1 1118
spec 73 7751 7977
spec 7976 364 7978
refl 7971
law 7980
subst 7973 7966 7886 7979 7981
+ 1 7968
= 7969 7983
spec 53 1 1118
refl 7967
law 7986
subst 7984 52 1 7985 7987
subst 7970 7971 7887 7982 7988
* 5 216
+ 7923 59
= 7990 7991
spec 73 51 7977
spec 7992 7878 7993
subst 7965 7967 7887 7989 7994
refl 7914
law 7996
subst 7964 7912 7887 7995 7997
subst 7918 7919 7888 7962 7998
* 7881 1
+ 59 70
= 8000 8001
spec 80 1 1118
spec 79 5 8003
spec 8002 7879 8004
subst 7885 7914 7888 7999 8005
subst 7885 7888 7768 7911 8006
* 13 2087
* 7881 6069
= 8009 8000
= 6069 1
+ 7878 51
+ 7882 51
= 8013 1
+ 51 364
+ 7751 8015
+ 7770 216
+ 51 7933
= 8017 8018
+ 7811 8
+ 7811 1
+ 5 8021
= 8020 8022
all 8023
spec 34 7751 1118
spec 8024 51 8025
spec 8019 364 8026
+ 364 51
+ 7751 8028
+ 512 51
+ 7770 8030
= 8031 7933
+ 1 512
= 3036 8033
spec 15 364 1118
spec 8034 51 8035
refl 8029
law 8037
subst 8032 8028 8015 8036 8038
+ 7882 1
+ 7770 3036
= 8040 8041
+ 7811 5
+ 8043 1
= 8044 8020
all 8045
spec 23 7751 1118
spec 8046 364 8047
spec 8042 51 8048
subst 8014 8029 8016 8039 8049
subst 8014 8016 7879 8027 8050
s 7878
= 1 8013
+ 7878 0
s 8054
+ 7882 0
s 8056
= 8057 193
add0 7878
law 8059
refl 8055
law 8061
subst 8058 8054 7878 8060 8062
addS 7878 0
law 8064
subst 8014 8055 8052 8063 8065
refl 8012
law 8067
subst 8053 8012 8052 8066 8068
= 6069 193
= 6068 1
+ 51 127
* 8072 364
* 8015 512
= 8074 1
+ 364 7751
spec 8034 7751 8035
+ 7403 7751
* 51 512
+ 8079 7770
+ 1 7770
= 8080 8081
spec 56 364 1118
refl 8078
law 8084
subst 8082 7403 364 8083 8085
* 8015 1
* 364 1
+ 55 8088
= 8087 8089
+ 51 5
* 8091 1
+ 55 59
= 8092 8093
all 8094
spec 80 51 1118
spec 8095 127 8096
spec 8090 364 8097
subst 8075 8078 8076 8086 8098
subst 8075 8076 7878 8077 8099
* 1 512
= 6068 8101
= 563 1
+ 127 51
= 3501 6709
spec 15 127 1118
spec 8105 51 8106
= 1 8028
= 8028 1
+ 127 0
s 8110
+ 364 0
s 8112
= 8113 193
add0 127
law 8115
refl 8111
law 8117
subst 8114 8110 127 8116 8118
addS 127 0
law 8120
subst 8109 8111 561 8119 8121
refl 8104
law 8123
subst 8108 8104 561 8122 8124
subst 8103 8104 8072 8107 8125
refl 2086
law 8127
subst 8102 561 8072 8126 8128
subst 8071 8073 7878 8100 8129
refl 2087
law 8131
subst 8070 2086 7878 8130 8132
subst 8011 8052 8012 8069 8133
subst 8011 8012 7879 8051 8134
refl 8008
law 8136
subst 8010 2087 7879 8135 8137
= 7731 6074
spec 7258 1 7259
refl 7727
law 8141
subst 8139 8 13 8140 8142
subst 7877 8008 7880 8138 8143
subst 7877 7880 7768 8007 8144
refl 7728
law 8146
subst 7876 7727 7768 8145 8147
subst 7763 7769 7761 7875 8148
subst 7762 7728 7761 8149 8147
+ 7758 7887
+ 7774 127
+ 7773 8152
+ 17 8153
+ 8154 7890
= 8155 1
+ 7753 7757
+ 7752 8157
+ 1 8158
+ 5 8159
+ 7772 8153
+ 7771 8161
+ 5 8162
+ 17 8163
= 8164 1
+ 5 8158
+ 1 8166
+ 17 8162
+ 5 8168
= 8169 8
= 8168 1
+ 5 8157
+ 7752 8172
+ 17 8161
+ 7771 8174
= 8175 7792
+ 17 7799
+ 7772 25
= 8177 8178
+ 5 113
= 7827 8180
all 8181
spec 34 5 1118
spec 8182 7753 8183
spec 8179 7757 8184
refl 8173
law 8186
subst 8176 8172 7759 8185 8187
+ 17 7792
+ 7771 25
= 8189 8190
spec 8182 7752 8183
spec 8191 8157 8192
subst 8171 8173 7760 8188 8193
refl 8167
law 8195
subst 8170 8166 7760 8194 8196
spec 8182 1 8183
spec 32 8158 8198
subst 8165 8167 7761 8197 8199
+ 7757 7887
+ 5 8201
+ 8153 7890
+ 17 8203
= 8204 25
= 8203 1
+ 7753 7756
+ 7752 8207
+ 1 8208
+ 7754 8209
+ 7772 8152
+ 7771 8211
+ 5 8212
+ 7773 8213
= 8214 1
+ 7754 8208
+ 1 8216
+ 7773 8212
+ 5 8218
= 8219 8
= 8218 1
+ 7754 8207
+ 7752 8222
+ 7773 8211
+ 7771 8224
= 8225 7792
+ 7773 7799
+ 7773 1
+ 7772 8228
= 8227 8229
+ 7812 1
+ 5 8231
= 7815 8232
all 8233
spec 34 7754 1118
spec 8234 7753 8235
spec 8230 7756 8236
refl 8223
law 8238
subst 8226 8222 8157 8237 8239
+ 7773 7792
+ 7771 8228
= 8241 8242
spec 8234 7752 8235
spec 8243 8207 8244
subst 8221 8223 8158 8240 8245
refl 8217
law 8247
subst 8220 8216 8158 8246 8248
+ 7773 8
+ 5 8228
= 8250 8251
spec 8234 1 8235
spec 8252 8208 8253
subst 8215 8217 8159 8249 8254
+ 7756 7887
+ 7754 8256
+ 8152 7890
+ 7773 8258
= 8259 8228
= 8258 1
+ 7753 112
+ 7752 8262
+ 1 8263
+ 7755 8264
+ 7772 127
+ 7771 8266
+ 5 8267
+ 7774 8268
= 8269 1
+ 7755 8263
+ 1 8271
+ 7774 8267
+ 5 8273
= 8274 8
= 8273 1
+ 7755 8262
+ 7752 8277
+ 7774 8266
+ 7771 8279
= 8280 7792
+ 7774 7799
+ 7772 7808
= 8282 8283
* 112 519
+ 8285 8
+ 8285 1
+ 5 8287
= 8286 8288
all 8289
spec 34 7755 1118
spec 8290 7753 8291
spec 8284 112 8292
refl 8278
law 8294
subst 8281 8277 8207 8293 8295
+ 7774 7792
+ 7771 7808
= 8297 8298
spec 8290 7752 8291
spec 8299 8262 8300
subst 8276 8278 8208 8296 8301
refl 8272
law 8303
subst 8275 8271 8208 8302 8304
+ 7774 8
+ 5 7808
= 8306 8307
spec 8290 1 8291
spec 8308 8263 8309
subst 8270 8272 8209 8305 8310
+ 112 7887
+ 7755 8312
+ 127 7890
+ 7774 8314
= 8315 7808
= 8314 1
+ 112 7886
+ 1 8318
+ 127 7889
+ 5 8320
= 8321 8
= 8320 1
+ 112 7753
+ 7752 8324
+ 127 7772
+ 7771 8326
= 8327 7792
= 128 6706
spec 15 112 1118
spec 8329 7753 8330
refl 8325
law 8332
subst 8328 8324 8262 8331 8333
+ 127 7792
+ 7771 128
= 8335 8336
+ 364 8
+ 5 3501
= 8338 8339
all 8340
spec 34 112 1118
spec 8341 7752 8342
spec 8337 7753 8343
subst 8323 8325 8263 8334 8344
refl 8319
law 8346
subst 8322 8318 8263 8345 8347
+ 127 8
+ 5 128
= 8349 8350
spec 8341 1 8342
spec 8351 7886 8352
subst 8317 8319 8264 8348 8353
refl 8313
law 8355
subst 8316 8312 8264 8354 8356
+ 8152 1
+ 7774 128
= 8358 8359
+ 8285 5
+ 8361 1
= 8362 8286
all 8363
spec 23 7755 1118
spec 8364 112 8365
spec 8360 7887 8366
subst 8261 8313 8265 8357 8367
subst 8261 8265 8209 8311 8368
refl 8257
law 8370
subst 8260 8256 8209 8369 8371
+ 8153 1
+ 7773 8358
= 8373 8374
spec 7817 7756 7818
spec 8375 7887 8376
subst 8206 8257 8210 8372 8377
subst 8206 8210 8159 8255 8378
refl 8202
law 8380
subst 8205 8201 8159 8379 8381
+ 8154 1
+ 17 8373
= 8383 8384
spec 7829 7757 7830
spec 8385 7887 8386
subst 8156 8202 8160 8382 8387
subst 8156 8160 7761 8200 8388
+ 7758 6545
+ 8154 7743
= 8391 8383
= 7743 1
* 7879 1
* 7883 5
= 8395 1
* 7878 1
+ 55 8397
* 51 5
* 7882 5
+ 8399 8400
= 8401 1
+ 1 8397
+ 5 8400
= 8404 8
= 8400 1
* 7751 1
+ 8407 8088
* 7770 5
* 512 5
+ 8409 8410
= 8411 1
+ 7752 8088
+ 7771 8410
= 8414 7792
* 512 1
= 8416 8101
spec 66 364 1118
spec 8417 1 8418
refl 8413
law 8420
subst 8415 8088 7753 8419 8421
+ 1 8410
= 8411 8423
= 8409 1
* 127 7753
* 364 7772
= 8427 1
* 1 127
* 8429 364
* 7755 1
* 5 8088
= 8431 8432
spec 86 1 1118
spec 85 127 8434
spec 8433 364 8435
* 127 1
* 8437 364
* 364 5
* 8439 512
= 8440 8101
= 8088 7753
spec 66 127 1118
spec 8442 1 8443
refl 8438
law 8445
subst 8441 8437 8429 8444 8446
= 1 8440
* 8439 1
* 364 59
= 8449 8450
* 8410 1
* 512 59
= 8452 8453
all 8454
spec 86 127 1118
spec 8455 1 8456
spec 8451 364 8457
subst 8448 8438 8426 8458 8446
subst 8428 8438 8430 8447 8459
subst 8428 8430 7752 8436 8460
* 127 8088
* 364 8410
= 8463 8088
refl 8462
law 8465
subst 8464 8088 7753 8419 8466
* 7770 1
* 364 8416
= 8468 8469
spec 8455 364 8456
spec 8470 1 8471
subst 8425 8462 8426 8467 8472
subst 8425 8426 7752 8461 8473
refl 8408
law 8475
subst 8424 8407 7752 8474 8476
subst 8412 8413 7886 8422 8477
* 7882 1
+ 8468 8416
= 8479 8480
* 8043 1
* 7811 1
+ 8483 59
= 8482 8484
all 8485
spec 80 7751 1118
spec 8486 364 8487
spec 8481 1 8488
subst 8406 8408 7886 8478 8489
refl 8403
law 8491
subst 8405 8397 7886 8490 8492
+ 1 8400
= 8401 8494
spec 56 1 1118
refl 8398
law 8497
subst 8495 55 1 8496 8498
subst 8402 8403 7887 8493 8499
* 7883 1
+ 55 8479
= 8501 8502
spec 8095 7878 8096
spec 8503 1 8504
subst 8396 8398 7887 8500 8505
= 7743 64
subst 8507 2087 7879 8135 7746
subst 8393 8394 7887 8506 8508
refl 8390
law 8510
subst 8392 6545 7887 8509 8511
+ 1 7743
= 7749 8513
= 7740 1
= 7740 6706
= 7739 1
= 7739 70
refl 7734
law 8519
subst 8518 2087 7879 8135 8520
subst 8517 7913 7765 7959 8521
refl 7735
law 8523
subst 8516 7734 7765 8522 8524
subst 8515 7795 7758 7833 8525
+ 7735 6545
refl 8527
law 8528
subst 8514 7735 7758 8526 8529
subst 7750 8390 8151 8512 8530
subst 7750 8151 7761 8389 8531
subst 7750 7761 7728 8150 8532
subst 7742 6545 17 7748 8533
subst 7733 7735 512 7738 8534
mp 7729 7730 8535
intro 8536
mp 7726 1118 8537
intro 8538
gen 8539
mp 7720 1118 8540
intro 8541
dne 8542
mp 7717 1118 8543
intro 8544
gen 8545
mp 465 7712 8546
intro 8547
dne 8548
mp 479 7706 8549
intro 8550
intro 8551
intro 8552
gen 8553
gen 8554
gen 8555
gen 8556
gen 8557
mp 489 7699 8558
intro 8559
* 127 112
+ 8561 17
* 666 8562
+ 112 8563
= 8564 1
* 5 112
* 1 8566
* 17 112
* 1 8568
* 112 112
* 17 8570
* 1 8571
+ 17 8568
+ 5 8573
+ 8572 8574
+ 8569 8575
+ 8567 8576
+ 64 8577
* 5 8562
+ 8579 112
* 8580 561
+ 8581 17
= 1 8582
= 8582 1
+ 8572 8573
+ 8569 8585
+ 8567 8586
+ 64 8587
+ 8588 5
* 5 17
* 17 127
* 5 8591
* 112 127
* 5 8593
* 127 127
* 112 8595
* 5 8596
+ 112 8593
+ 8597 8598
+ 8594 8599
+ 8592 8600
+ 8590 8601
+ 8602 17
= 8603 1
+ 8587 5
+ 64 8605
+ 8601 17
+ 8590 8607
+ 8590 1
= 8608 8609
= 8607 1
+ 8586 5
+ 8567 8612
+ 8600 17
+ 8592 8614
+ 8592 1
= 8615 8616
= 8614 1
+ 8585 5
+ 8569 8619
+ 8599 17
+ 8594 8621
+ 8594 1
= 8622 8623
= 8621 1
+ 8573 5
+ 8572 8626
+ 8598 17
+ 8597 8628
+ 8597 1
= 8629 8630
= 8628 1
+ 5 8568
+ 17 8633
+ 112 25
+ 17 113
= 8635 8636
all 8351
spec 34 17 1118
spec 8638 5 8639
spec 8637 8568 8640
+ 8568 5
+ 17 8642
+ 8593 17
+ 112 8644
= 8645 113
+ 8593 1
+ 1 8593
= 8647 8648
spec 15 8568 1118
spec 8649 5 8650
refl 8643
law 8652
subst 8646 8642 8633 8651 8653
+ 8598 1
+ 112 8647
= 8655 8656
+ 5627 1
= 8658 8349
all 8659
spec 23 17 1118
spec 8660 8568 8661
spec 8657 5 8662
subst 8632 8643 8634 8654 8663
subst 8632 8634 8574 8641 8664
refl 8627
law 8666
subst 8631 8626 8574 8665 8667
+ 8599 1
+ 8597 8655
= 8669 8670
* 364 364
* 127 8672
* 17 8673
+ 8674 5
+ 8675 1
+ 8674 8
= 8676 8677
all 8678
spec 23 8572 1118
spec 8679 8573 8680
spec 8671 5 8681
subst 8625 8627 8575 8668 8682
refl 8620
law 8684
subst 8624 8619 8575 8683 8685
+ 8600 1
+ 8594 8669
= 8687 8688
* 17 7751
+ 8690 5
+ 8691 1
+ 8690 8
= 8692 8693
all 8694
spec 23 8569 1118
spec 8695 8585 8696
spec 8689 5 8697
subst 8618 8620 8576 8686 8698
refl 8613
law 8700
subst 8617 8612 8576 8699 8701
+ 8601 1
+ 8592 8687
= 8703 8704
* 112 364
* 17 8706
+ 8707 5
+ 8708 1
+ 8707 8
= 8709 8710
all 8711
spec 23 8567 1118
spec 8712 8586 8713
spec 8705 5 8714
subst 8611 8613 8577 8702 8715
refl 8606
law 8717
subst 8610 8605 8577 8716 8718
+ 8602 1
+ 8590 8703
= 8720 8721
+ 8642 1
+ 8568 8
= 8723 8724
all 8725
spec 23 64 1118
spec 8726 8587 8727
spec 8722 5 8728
subst 8604 8606 8578 8719 8729
= 8582 42
= 8581 1
+ 8569 17
+ 64 8733
+ 51 112
* 8734 8735
+ 8594 112
+ 8590 8737
* 8738 8072
= 8739 1
+ 64 8567
+ 8741 8586
+ 8590 8592
+ 8743 1
+ 8590 8616
= 8744 8745
spec 8726 8567 8727
spec 8746 8586 8747
* 64 8735
* 8733 8735
+ 8749 8750
* 8590 8072
* 8737 8072
+ 8752 8753
= 8754 1
+ 8741 8750
+ 8743 8753
= 8757 8744
= 8753 1
+ 8569 8572
+ 8760 8573
+ 8594 8597
+ 8762 1
+ 8594 8630
= 8763 8764
spec 8695 8572 8696
spec 8765 8573 8766
* 8569 8735
* 17 8735
+ 8768 8769
* 8594 8072
* 112 8072
+ 8771 8772
= 8773 1
+ 8760 8769
+ 8762 8772
= 8776 8763
= 8772 1
+ 7926 8568
* 112 51
+ 8780 8593
= 8781 8648
spec 53 17 1118
refl 8779
law 8784
subst 8782 7926 17 8783 8785
* 112 216
+ 8780 238
= 8787 8788
* 127 8
* 127 5
+ 8791 8437
= 8790 8792
all 8793
spec 74 17 1118
spec 8794 51 8795
spec 8789 112 8796
subst 8778 8779 8573 8786 8797
refl 8775
law 8799
subst 8777 8769 8573 8798 8800
+ 1 8772
= 8773 8802
= 8771 1
* 8569 51
* 8569 112
+ 8805 8806
* 8594 51
* 8594 127
+ 8808 8809
= 8810 1
+ 8569 8806
+ 8594 8809
= 8813 8623
= 8809 1
* 8568 112
* 1 8816
* 8593 127
* 5 8818
= 8819 59
* 8593 1
* 112 8437
= 8821 8822
* 8791 1
* 127 59
= 8824 8825
all 8826
spec 86 17 1118
spec 8827 112 8828
spec 8823 112 8829
refl 8817
law 8831
subst 8820 8816 8571 8830 8832
* 8594 1
* 5 8821
= 8834 8835
spec 85 8568 8434
spec 8836 112 8837
subst 8815 8817 8572 8833 8838
refl 8812
law 8840
subst 8814 8806 8572 8839 8841
+ 1 8809
= 8810 8843
spec 53 8569 1118
refl 8807
law 8846
subst 8844 8805 8569 8845 8847
subst 8811 8812 8760 8842 8848
* 8594 216
+ 8808 8834
= 8850 8851
* 8690 8
* 8690 5
* 8690 1
+ 8854 8855
= 8853 8856
all 8857
spec 74 8569 1118
spec 8858 51 8859
spec 8852 112 8860
subst 8804 8807 8760 8849 8861
refl 8770
law 8863
subst 8803 8768 8760 8862 8864
subst 8774 8775 8761 8801 8865
* 8737 1
+ 8834 238
= 8867 8868
* 8691 1
+ 8855 59
= 8870 8871
all 8872
spec 80 8569 1118
spec 8873 17 8874
spec 8869 8735 8875
subst 8759 8770 8761 8866 8876
subst 8759 8761 8586 8767 8877
refl 8756
law 8879
subst 8758 8750 8586 8878 8880
+ 1 8753
= 8754 8882
= 8752 1
* 64 51
* 64 112
+ 8885 8886
* 8590 51
* 8590 127
+ 8888 8889
= 8890 1
+ 64 8886
+ 8590 8889
= 8893 8609
* 8590 1
* 5 70
= 8895 8896
spec 85 5 8434
spec 8897 112 8898
refl 8892
law 8900
subst 8894 8886 8567 8899 8901
+ 1 8889
= 8890 8903
spec 53 64 1118
refl 8887
law 8906
subst 8904 8885 64 8905 8907
subst 8891 8892 8741 8902 8908
* 8590 216
+ 8888 8895
= 8910 8911
* 8568 8
* 8568 5
* 8568 1
+ 8914 8915
= 8913 8916
all 8917
spec 74 64 1118
spec 8918 51 8919
spec 8912 112 8920
subst 8884 8887 8741 8909 8921
refl 8751
law 8923
subst 8883 8749 8741 8922 8924
subst 8755 8756 8742 8881 8925
* 8738 1
+ 8895 8867
= 8927 8928
* 8642 1
+ 8915 59
= 8930 8931
all 8932
spec 80 64 1118
spec 8933 8733 8934
spec 8929 8735 8935
subst 8740 8751 8742 8926 8936
subst 8740 8742 8588 8748 8937
* 8734 283
* 8738 561
= 8940 8927
= 561 1
+ 112 51
spec 8329 51 8330
= 1 8104
= 8104 1
+ 112 0
s 8947
= 8111 193
add0 112
law 8950
refl 8948
law 8952
subst 8949 8947 112 8951 8953
addS 112 0
law 8955
subst 8946 8948 283 8954 8956
refl 8943
law 8958
subst 8945 8943 283 8957 8959
subst 8942 8943 8735 8944 8960
refl 8939
law 8962
subst 8941 283 8735 8961 8963
* 1 561
= 8581 8965
= 8580 1
+ 64 8569
+ 8968 17
+ 8590 8594
+ 8970 1
+ 8590 8623
= 8971 8972
spec 8726 8569 8727
spec 8973 17 8974
= 8580 5817
= 8579 1
* 1 8633
* 5 25
+ 8590 59
= 8979 8980
spec 73 5 7977
spec 8981 8568 8982
= 8579 59
= 8562 1
= 8562 42
= 8437 8429
spec 66 112 1118
spec 8987 17 8988
refl 445
law 8990
subst 8986 348 8568 8989 8991
subst 8985 8642 8633 8651 8992
refl 448
law 8994
subst 8984 445 8633 8993 8995
subst 8977 8978 8968 8983 8996
refl 449
law 8998
subst 8976 448 8968 8997 8999
subst 8967 8969 8734 8975 9000
refl 450
law 9002
subst 8966 449 8734 9001 9003
subst 8732 8939 8736 8964 9004
subst 8732 8736 8588 8938 9005
refl 451
law 9007
subst 8731 450 8588 9006 9008
subst 8584 8589 8578 8730 9009
subst 8583 451 8578 9010 9008
+ 8572 8633
+ 8569 9012
+ 8567 9013
+ 64 9014
+ 17 9015
+ 17 8593
+ 8597 9017
+ 8594 9018
+ 8592 9019
+ 8590 9020
+ 112 9021
= 9022 1
+ 17 9014
+ 64 9024
+ 112 9020
+ 8590 9026
= 9027 8609
= 9026 1
+ 17 9013
+ 8567 9030
+ 112 9019
+ 8592 9032
= 9033 8616
= 9032 1
+ 17 9012
+ 8569 9036
+ 112 9018
+ 8594 9038
= 9039 8623
= 9038 1
+ 8572 8634
+ 112 9017
+ 8597 9043
= 9044 8630
refl 9042
law 9046
subst 9045 8634 8574 8641 9047
+ 112 8630
+ 8597 113
= 9049 9050
spec 8638 8572 8639
spec 9051 8633 9052
subst 9041 9042 8575 9048 9053
refl 9037
law 9055
subst 9040 9036 8575 9054 9056
+ 112 8623
+ 8594 113
= 9058 9059
spec 8638 8569 8639
spec 9060 9012 9061
subst 9035 9037 8576 9057 9062
refl 9031
law 9064
subst 9034 9030 8576 9063 9065
+ 112 8616
+ 8592 113
= 9067 9068
spec 8638 8567 8639
spec 9069 9013 9070
subst 9029 9031 8577 9066 9071
refl 9025
law 9073
subst 9028 9024 8577 9072 9074
+ 112 8609
+ 8590 113
= 9076 9077
spec 8638 64 8639
spec 9078 9014 9079
subst 9023 9025 8578 9075 9080
= 8564 113
= 8563 1
* 1 112
+ 1 9084
+ 51 9085
* 9086 8633
* 5 127
+ 5 9088
+ 51 9089
* 9090 9017
= 9091 1
+ 8567 8760
+ 64 9093
+ 8633 9094
+ 8592 8762
+ 8590 9096
+ 9017 9097
= 9098 1
+ 8572 8568
+ 8569 9100
+ 8567 9101
+ 64 9102
+ 5 9103
+ 8597 8593
+ 8594 9105
+ 8592 9106
+ 8590 9107
+ 17 9108
= 9109 1
+ 5 9102
+ 64 9111
+ 17 9107
+ 8590 9113
= 9114 8609
= 9113 1
+ 5 9101
+ 8567 9117
+ 17 9106
+ 8592 9119
= 9120 8616
= 9119 1
+ 5 9100
+ 8569 9123
+ 17 9105
+ 8594 9125
= 9126 8623
+ 17 8630
+ 8597 25
= 9128 9129
spec 8182 8572 8183
spec 9130 8568 9131
refl 9124
law 9133
subst 9127 9123 9012 9132 9134
+ 17 8623
+ 8594 25
= 9136 9137
spec 8182 8569 8183
spec 9138 9100 9139
subst 9122 9124 9013 9135 9140
refl 9118
law 9142
subst 9121 9117 9013 9141 9143
+ 17 8616
+ 8592 25
= 9145 9146
spec 8182 8567 8183
spec 9147 9101 9148
subst 9116 9118 9014 9144 9149
refl 9112
law 9151
subst 9115 9111 9014 9150 9152
+ 17 8609
+ 8590 25
= 9154 9155
spec 8182 64 8183
spec 9156 9102 9157
subst 9110 9112 9015 9153 9158
+ 8568 9094
+ 5 9160
+ 8593 9097
+ 17 9162
= 9163 25
= 9162 1
+ 8568 9093
+ 64 9166
+ 8593 9096
+ 8590 9168
= 9169 8609
= 9168 1
+ 8568 8760
+ 8567 9172
+ 8593 8762
+ 8592 9174
= 9175 8616
= 9174 1
+ 8568 8572
+ 8569 9178
+ 8593 8597
+ 8594 9180
= 9181 8623
spec 8649 8572 8650
refl 9179
law 9184
subst 9182 9178 9100 9183 9185
+ 8593 8623
+ 8594 8647
= 9187 9188
+ 7751 8
+ 7751 1
+ 5 9191
= 9190 9192
all 9193
spec 34 8568 1118
spec 9194 8569 9195
spec 9189 8572 9196
subst 9177 9179 9101 9186 9197
refl 9173
law 9199
subst 9176 9172 9101 9198 9200
+ 8593 8616
+ 8592 8647
= 9202 9203
spec 9194 8567 9195
spec 9204 8760 9205
subst 9171 9173 9102 9201 9206
refl 9167
law 9208
subst 9170 9166 9102 9207 9209
+ 8593 8609
+ 8590 8647
= 9211 9212
spec 9194 64 9195
spec 9213 9093 9214
subst 9165 9167 9103 9210 9215
refl 9161
law 9217
subst 9164 9160 9103 9216 9218
+ 9017 1
+ 17 8647
= 9220 9221
spec 7829 8568 7830
spec 9222 9094 9223
subst 9099 9161 9104 9219 9224
subst 9099 9104 9015 9159 9225
* 51 8633
* 9085 8633
+ 9227 9228
* 51 9017
* 9089 9017
+ 9230 9231
= 9232 1
+ 8633 9228
+ 9017 9231
= 9235 9220
= 9231 1
+ 8567 8572
+ 8968 9238
+ 8592 8597
+ 8970 9240
= 9241 1
+ 8569 9238
+ 64 9243
+ 8594 9240
+ 8590 9245
= 9246 8609
+ 8594 8616
+ 8592 8623
= 9248 9249
+ 8690 1
+ 5 9251
= 8693 9252
all 9253
spec 34 8569 1118
spec 9254 8567 9255
spec 9250 8572 9256
refl 9244
law 9258
subst 9247 9243 9093 9257 9259
spec 8973 9238 8974
subst 9242 9244 9094 9260 9261
* 9084 8633
+ 8978 9263
* 5 9017
* 9088 9017
+ 9265 9266
= 9267 1
+ 8968 9263
+ 8970 9266
= 9270 8971
= 9266 1
* 9084 5
* 9084 8568
+ 9273 9274
* 9088 17
* 9088 8593
+ 9276 9277
= 9278 1
+ 8567 9274
+ 8592 9277
= 9281 8616
= 9277 1
* 112 8568
* 1 9284
* 127 8593
* 5 9286
= 9287 59
= 9286 1
* 348 112
* 8561 127
= 9291 8429
refl 9290
law 9293
subst 9292 348 8568 8989 9294
= 1 9291
* 8561 1
* 127 238
= 9297 9298
all 8451
spec 86 112 1118
spec 9300 17 9301
spec 9299 112 9302
subst 9296 9290 9284 9303 9294
subst 9289 9290 8816 9295 9304
subst 9289 8816 8571 8830 9305
refl 9285
law 9307
subst 9288 9284 8571 9306 9308
* 9088 1
* 5 8437
= 9310 9311
spec 85 112 8434
spec 9312 8568 9313
subst 9283 9285 8572 9309 9314
refl 9280
law 9316
subst 9282 9274 8572 9315 9317
+ 1 9277
= 9278 9319
= 9276 1
* 1 148
* 5 146
= 9323 59
spec 8987 5 8988
refl 9322
law 9326
subst 9324 148 8566 9325 9327
spec 9312 5 9313
subst 9321 9322 8567 9328 9329
refl 9275
law 9331
subst 9320 9273 8567 9330 9332
subst 9279 9280 9238 9318 9333
* 9088 25
+ 9276 9310
= 9335 9336
* 17 364
* 9338 8
* 9338 5
* 9338 1
+ 9340 9341
= 9339 9342
all 9343
spec 74 9084 1118
spec 9344 5 9345
spec 9337 8568 9346
subst 9272 9275 9238 9334 9347
refl 9269
law 9349
subst 9271 9263 9238 9348 9350
+ 1 9266
= 9267 9352
refl 9264
law 9354
subst 9353 8978 8968 8983 9355
subst 9268 9269 9239 9351 9356
* 9089 1
+ 59 9310
= 9358 9359
spec 79 9084 8003
spec 9360 8633 9361
subst 9237 9264 9239 9357 9362
subst 9237 9239 9094 9262 9363
refl 9234
law 9365
subst 9236 9228 9094 9364 9366
+ 1 9231
= 9232 9368
= 9230 1
* 51 8568
+ 8399 9371
* 51 8593
+ 2535 9373
= 9374 1
+ 5 9371
+ 17 9373
= 9377 25
spec 56 8568 1118
refl 9376
law 9380
subst 9378 9371 8568 9379 9381
+ 1 9373
= 9374 9383
spec 56 5 1118
refl 9372
law 9386
subst 9384 8399 5 9385 9387
subst 9375 9376 8633 9382 9388
* 51 25
+ 2535 55
= 9390 9391
* 51 8
+ 8399 55
= 9393 9394
all 9395
spec 74 51 1118
spec 9396 5 9397
spec 9392 8568 9398
subst 9370 9372 8633 9389 9399
refl 9229
law 9401
subst 9369 9227 8633 9400 9402
subst 9233 9234 9095 9367 9403
* 9090 1
+ 55 9358
= 9405 9406
spec 8095 9085 8096
spec 9407 8633 9408
subst 9092 9229 9095 9404 9409
subst 9092 9095 9015 9226 9410
* 9086 445
* 9090 8562
= 9413 9405
refl 9412
law 9415
subst 9414 445 8633 8993 9416
* 1 8562
= 8563 9418
= 666 1
+ 9085 51
+ 9089 51
= 9422 1
+ 51 9084
+ 1 9424
+ 5 216
+ 51 8
= 9426 9427
spec 34 1 1118
spec 33 51 9429
spec 9428 9084 9430
+ 9084 51
+ 1 9432
+ 9088 51
+ 5 9434
= 9435 8
+ 9088 1
+ 1 9088
= 9437 9438
spec 15 9084 1118
spec 9439 51 9440
refl 9433
law 9442
subst 9436 9432 9424 9441 9443
+ 9089 1
+ 5 9437
= 9445 9446
spec 22 9084 7872
spec 9447 51 9448
subst 9423 9433 9425 9444 9449
subst 9423 9425 9086 9431 9450
s 9085
= 1 9422
+ 9085 0
s 9454
+ 9089 0
s 9456
= 9457 193
add0 9085
law 9459
refl 9455
law 9461
subst 9458 9454 9085 9460 9462
addS 9085 0
law 9464
subst 9423 9455 9452 9463 9465
refl 9421
law 9467
subst 9453 9421 9452 9466 9468
= 666 193
= 568 1
* 8735 1
* 8072 5
= 9473 1
+ 55 238
+ 8399 8791
= 9476 1
+ 1 238
+ 5 8791
= 9479 8
spec 8987 1 8988
refl 9478
law 9482
subst 9480 238 9084 9481 9483
+ 1 8791
= 9476 9485
refl 9475
law 9487
subst 9486 55 1 8496 9488
subst 9477 9478 9085 9484 9489
* 8072 1
+ 55 8437
= 9491 9492
spec 8095 112 8096
spec 9493 1 9494
subst 9474 9475 9085 9490 9495
= 568 64
refl 288
law 9498
subst 9497 283 8735 8961 9499
subst 9471 9472 9085 9496 9500
refl 444
law 9502
subst 9470 288 9085 9501 9503
subst 9420 9452 9421 9469 9504
subst 9420 9421 9086 9451 9505
refl 446
law 9507
subst 9419 444 9086 9506 9508
subst 9083 9412 9087 9417 9509
subst 9083 9087 9015 9411 9510
refl 447
law 9512
subst 9082 446 9015 9511 9513
subst 8565 9016 8578 9081 9514
subst 8565 8578 451 9011 9515
gen 9516
gen 9517
gen 9518
gen 9519
mp 456 8560 9520
intro 9521
imp 423 7283
all 9523
imp 9524 89
all 9525
imp 9526 89
imp 204 9527
all 9528
spec 9528 1 1118
spec 92 1 1118
mp 92 9530 9531
intro 9532
imp 287 7283
all 9534
imp 9535 89
all 9536
imp 9537 89
imp 379 9538
imp 9528 9539
all 9540
imp 2518 434
all 9542
imp 9543 89
all 9544
imp 9545 89
imp 97 9546
ind 9528
* 6 112
s 9549
* 9550 1
* 303 0
s 9552
= 9551 9553
imp 9554 89
all 9555
imp 9556 89
imp 2518 9557
all 9558
spec 9544 0 1118
mp 2518 2575 1118
mp 97 9561 2626
mp 180 2563 9562
intro 9563
dne 9564
intro 9565
gen 9566
mp 9559 9560 9567
intro 9568
intro 9569
mp 9547 9548 9570
spec 6504 5 6505
mp 102 9572 6507
mp 379 9573 1118
mp 204 1118 9574
* 6069 17
s 9576
= 7291 9577
imp 9578 89
all 9579
imp 9580 89
imp 920 9581
all 9582
imp 9583 89
all 9584
imp 9585 89
* 384 5
= 9587 7500
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
= 113 112
imp 9594 89
all 9595
imp 9596 89
* 514 5
= 9598 7511
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 879 9605
imp 7439 9606
imp 6067 9607
imp 2579 9608
imp 5704 6117
imp 229 9610
all 9611
* 685 5
s 7536
= 9613 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 379 9621
imp 6191 9622
imp 9612 9623
imp 6113 9624
all 9625
= 216 519
imp 9627 89
all 9628
imp 9629 89
= 59 690
imp 9631 89
all 9632
imp 9633 89
imp 363 9634
imp 229 9635
all 9636
* 718 5
* 1225 1
s 9639
= 9638 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 379 9647
imp 375 9648
imp 9637 9649
imp 9630 9650
all 9651
all 9652
spec 400 112 1118
spec 9653 17 9654
spec 9626 17 9655
spec 9609 5 9656
mp 359 9657 1118
mp 371 9658 1118
spec 92 17 1118
mp 9597 9659 9660
mp 740 9661 1118
* 7641 17
s 9663
= 7667 9664
imp 9665 89
all 9666
imp 9667 89
imp 3609 9668
all 9669
imp 9670 89
all 9671
imp 9672 89
* 6310 1
* 6338 17
s 9675
= 9674 9676
imp 9677 89
all 9678
imp 9679 89
imp 1044 9680
all 9681
imp 9682 89
all 9683
imp 9684 89
* 127 9664
+ 9686 17
* 7641 9687
s 9688
= 7667 9689
imp 9690 89
all 9691
imp 9692 89
imp 3609 9693
all 9694
* 17 7500
+ 9696 1
spec 9683 9697 1118
* 718 1
= 9699 5
imp 9700 89
all 9701
imp 9702 89
s 7743
* 7340 9704
* 112 9704
+ 9706 5
* 6069 9707
s 9708
= 1 9689
* 7641 1
s 9711
* 127 9712
+ 9713 1
* 7641 9714
s 9715
* 7643 9712
= 9716 9717
* 6338 1
s 9719
* 5 9720
+ 9721 1
* 6338 9722
s 9723
* 6338 5
s 9725
* 9726 9720
= 9724 9727
all 9728
spec 411 6069 1118
spec 9729 112 9730
spec 9718 5 9731
refl 9709
law 9733
subst 9710 9709 9705 9732 9734
* 7643 9664
= 7667 9736
imp 9737 89
all 9738
imp 9739 89
* 6338 364
s 9741
= 9699 9742
imp 9743 89
all 9744
imp 9745 89
* 9742 5
= 9699 9747
imp 9748 89
all 9749
imp 9750 89
imp 9746 9751
= 7593 17
imp 9753 89
all 9754
imp 9755 89
= 7593 69
imp 9757 89
all 9758
imp 9759 89
imp 9756 9760
all 9761
* 193 512
s 9763
spec 249 9764 1118
spec 9762 7340 9765
spec 9752 9704 9766
= 9674 9742
imp 9768 89
all 9769
imp 9770 89
imp 1068 9771
spec 9772 1 1118
spec 209 127 7232
mp 3609 3611 1118
mp 3496 9774 9775
mp 973 9776 1118
mp 1203 9773 9777
mp 7671 9767 9778
mp 9740 1118 9779
intro 9780
* 6338 112
s 9782
* 9742 9783
= 9674 9784
imp 9785 89
all 9786
imp 9787 89
subst 842 1 127 1118 1971
* 925 690
s 9790
* 9791 1
= 9792 5
imp 9793 89
all 9794
imp 9795 89
* 9704 7340
= 1 9736
* 7643 1
* 1 7643
= 9799 9800
spec 66 7340 1118
spec 9801 9704 9802
refl 9705
law 9804
subst 9798 9705 9797 9803 9805
* 5409 1
= 9807 9664
imp 9808 89
all 9809
imp 9810 89
= 9792 9783
imp 9812 89
all 9813
imp 9814 89
* 9783 5
= 9792 9816
imp 9817 89
all 9818
imp 9819 89
imp 9815 9820
* 1525 723
s 9822
* 9823 1
= 9824 17
imp 9825 89
all 9826
imp 9827 89
= 9824 69
imp 9829 89
all 9830
imp 9831 89
imp 9828 9832
all 9833
spec 249 5380 1118
spec 9834 9704 9835
spec 9821 7340 9836
* 5380 17
= 9838 9704
spec 9809 17 1118
mp 9839 9840 1118
intro 9841
mp 9811 9837 9842
subst 9796 9797 9705 9806 9843
subst 9788 127 1 9789 9844
mp 9740 1118 9845
intro 9846
mp 973 9781 9847
intro 9848
dne 9849
subst 9703 9705 9709 9735 9850
intro 9851
gen 9852
mp 9695 9698 9853
intro 9854
mp 9685 1118 9855
intro 9856
gen 9857
mp 9590 1118 9858
intro 9859
dne 9860
mp 9673 1118 9861
intro 9862
gen 9863
mp 9593 9662 9864
intro 9865
dne 9866
mp 9586 1118 9867
intro 9868
gen 9869
mp 9526 9575 9870
intro 9871
dne 9872
intro 9873
intro 9874
gen 9875
mp 9541 9571 9876
mp 9529 9533 9877
intro 9878
intro 9879
gen 9880
gen 9881
mp 443 9522 9882
intro 9883
s 148
* 17 9885
+ 9886 5
* 112 9887
s 9888
= 9889 1
* 17 17
* 5 9891
* 1 9892
* 1 17
+ 9894 8590
+ 9893 9895
+ 51 9896
s 348
* 9898 9885
= 1 9899
= 9899 1
+ 51 8590
+ 51 9894
* 9902 9903
+ 51 8568
+ 51 8566
* 9905 9906
= 9907 1
+ 9893 8590
+ 9903 9909
* 5 8571
+ 9911 8568
+ 9906 9912
= 9913 1
+ 9894 9909
+ 51 9915
+ 8566 9912
+ 51 9917
= 9918 216
+ 9911 1
+ 8566 9920
+ 8566 1
+ 9911 9922
= 9921 9923
+ 8591 8
+ 8591 1
+ 5 9926
= 9925 9927
all 9928
spec 34 9894 1118
spec 9929 9893 9930
spec 9924 8590 9931
refl 9916
law 9933
subst 9919 9915 9896 9932 9934
+ 9906 1
+ 51 9922
= 9936 9937
+ 8091 1
= 9939 9427
all 9940
spec 23 51 1118
spec 9941 9894 9942
spec 9938 9909 9943
subst 9914 9916 9897 9935 9944
* 51 9903
* 8590 9903
+ 9946 9947
* 51 9906
* 8568 9906
+ 9949 9950
= 9951 1
+ 9903 9947
+ 9906 9950
= 9954 9936
= 9950 1
+ 8590 9893
+ 8568 1
+ 1 8568
= 9958 9959
spec 15 8590 1118
spec 9960 9893 9961
* 8590 9894
+ 8888 9963
* 8568 51
* 8568 8566
+ 9965 9966
= 9967 1
+ 8590 9963
+ 8568 9966
= 9970 9958
= 9966 1
* 1 9891
* 5 9973
* 5 8570
* 17 9975
= 9976 1
* 64 9891
spec 8897 9891 8898
* 59 9891
* 69 8570
* 1 8570
= 9981 9982
= 70 9894
spec 66 5 1118
spec 9984 1 9985
refl 9980
law 9987
subst 9983 59 64 9986 9988
= 1 9981
* 148 1
* 112 59
= 9991 9992
all 9993
spec 86 5 1118
spec 9994 1 9995
spec 84 9891 9996
subst 9990 9980 9974 9997 9988
subst 9977 9980 9978 9989 9998
subst 9977 9978 9893 9979 9999
* 17 9894
* 5 10001
* 112 8566
* 17 10003
= 10004 70
= 10003 1
* 9894 17
* 8566 1
* 5 238
= 10008 10009
spec 85 17 8434
spec 10010 17 10011
* 70 17
* 148 112
= 10014 9084
= 238 9084
spec 66 17 1118
spec 10016 1 10017
refl 10013
law 10019
subst 10015 70 9894 10018 10020
= 1 10014
spec 8827 1 8828
spec 9993 17 10023
subst 10022 10013 10001 10024 10020
subst 10006 10013 10007 10021 10025
subst 10006 10007 9973 10012 10026
refl 10002
law 10028
subst 10005 10001 9973 10027 10029
* 17 238
= 8915 10031
spec 9994 17 9995
spec 10032 9894 10033
subst 9972 10002 9974 10030 10034
subst 9972 9974 9893 10000 10035
refl 9969
law 10037
subst 9971 9963 9893 10036 10038
+ 1 9966
= 9967 10040
spec 53 8590 1118
refl 9964
law 10043
subst 10041 8888 8590 10042 10044
subst 9968 9969 9957 10039 10045
* 8568 216
+ 9965 8915
= 10047 10048
* 8593 8
* 8593 5
+ 10051 8821
= 10050 10052
all 10053
spec 74 8590 1118
spec 10054 51 10055
spec 10049 9894 10056
subst 9956 9964 9957 10046 10057
subst 9956 9957 9909 9962 10058
refl 9953
law 10060
subst 9955 9947 9909 10059 10061
+ 1 9950
= 9951 10063
= 9949 1
* 51 51
* 51 9894
+ 10066 10067
* 51 8566
+ 10066 10069
= 10070 1
+ 51 10067
+ 51 10069
= 10073 216
spec 56 9894 1118
refl 10072
law 10076
subst 10074 10067 9894 10075 10077
+ 1 10069
= 10070 10079
spec 56 51 1118
refl 10068
law 10082
subst 10080 10066 51 10081 10083
subst 10071 10072 9903 10078 10084
* 51 216
+ 10066 55
= 10086 10087
spec 9396 51 9397
spec 10088 9894 10089
subst 10065 10068 9903 10085 10090
refl 9948
law 10092
subst 10064 9946 9903 10091 10093
subst 9952 9953 9910 10062 10094
* 9905 1
+ 55 8915
= 10096 10097
spec 8095 8590 8096
spec 10098 9903 10099
subst 9908 9948 9910 10095 10100
subst 9908 9910 9897 9945 10101
* 9902 402
* 9905 9885
= 10104 10096
= 9885 1
+ 9894 51
+ 1 8566
= 9922 10108
spec 15 9894 1118
spec 10109 51 10110
s 9894
+ 8566 51
= 1 10113
= 10113 1
+ 9894 0
s 10116
+ 8566 0
s 10118
= 10119 193
add0 9894
law 10121
refl 10117
law 10123
subst 10120 10116 9894 10122 10124
addS 9894 0
law 10126
subst 10115 10117 10112 10125 10127
refl 10107
law 10129
subst 10114 10107 10112 10128 10130
= 9885 193
refl 402
law 10133
subst 10132 70 9894 10018 10134
subst 10106 10112 10107 10131 10135
subst 10106 10107 9903 10111 10136
refl 10103
law 10138
subst 10105 402 9903 10137 10139
* 1 9885
= 9899 10141
= 9898 1
+ 8590 51
spec 9960 51 9961
s 8590
+ 8568 51
= 1 10147
= 10147 1
+ 8590 0
s 10150
+ 8568 0
s 10152
= 10153 193
add0 8590
law 10155
refl 10151
law 10157
subst 10154 10150 8590 10156 10158
addS 8590 0
law 10160
subst 10149 10151 10146 10159 10161
refl 10144
law 10163
subst 10148 10144 10146 10162 10164
= 9898 193
spec 10016 5 10017
refl 407
law 10168
subst 10166 69 8590 10167 10169
subst 10143 10146 10144 10165 10170
subst 10143 10144 9902 10145 10171
refl 408
law 10173
subst 10142 407 9902 10172 10174
subst 9901 10103 9904 10140 10175
subst 9901 9904 9897 10102 10176
subst 9900 408 9897 10177 10174
+ 9896 51
+ 8566 8568
+ 9911 10180
+ 10181 51
= 10182 1
+ 51 9895
+ 9893 10184
+ 9911 216
+ 51 9920
= 10186 10187
* 17 8596
+ 10189 8
+ 10189 1
+ 5 10191
= 10190 10192
all 10193
spec 34 9893 1118
spec 10194 51 10195
spec 10188 9895 10196
+ 9895 51
+ 9893 10198
+ 10180 51
+ 9911 10200
= 10201 9920
= 10200 1
+ 9894 9902
+ 8566 216
= 10205 9937
spec 9929 51 9930
spec 10206 8590 10207
+ 9894 10144
+ 8566 10147
= 10210 9922
refl 10209
law 10212
subst 10211 10144 9902 10145 10213
+ 10180 1
+ 8566 9958
= 10215 10216
+ 8591 5
+ 10218 1
= 10219 9925
all 10220
spec 23 9894 1118
spec 10221 8590 10222
spec 10217 51 10223
subst 10203 10209 10204 10214 10224
subst 10203 10204 10184 10208 10225
refl 10199
law 10227
subst 10202 10198 10184 10226 10228
+ 10181 1
+ 9911 10215
= 10230 10231
+ 10189 5
+ 10233 1
= 10234 10190
all 10235
spec 23 9893 1118
spec 10236 9895 10237
spec 10232 51 10238
subst 10183 10199 10185 10229 10239
subst 10183 10185 9897 10197 10240
s 9896
= 1 10182
+ 9896 0
s 10244
+ 10181 0
s 10246
= 10247 193
add0 9896
law 10249
refl 10245
law 10251
subst 10248 10244 9896 10250 10252
addS 9896 0
law 10254
subst 10183 10245 10242 10253 10255
refl 10179
law 10257
subst 10243 10179 10242 10256 10258
= 9889 193
= 9888 1
* 1 8590
+ 10262 5
+ 1 10263
* 17 10264
* 5 8568
+ 10266 17
+ 5 10267
* 112 10268
= 10269 1
* 17 10263
+ 70 10271
* 112 10267
+ 148 10273
= 10274 1
+ 9894 10271
+ 8566 10273
= 10277 9922
= 10273 1
* 17 10262
+ 10280 69
* 112 10266
+ 10282 348
= 10283 1
+ 9893 69
+ 9911 348
= 10286 9920
refl 10285
law 10288
subst 10287 69 8590 10167 10289
+ 1 348
= 10283 10291
= 10282 1
* 17 8590
* 1 10294
* 5 9284
= 10296 59
= 9284 1
* 8590 17
spec 10032 17 10033
* 69 17
= 9290 9084
refl 10301
law 10303
subst 10302 69 8590 10167 10304
= 1 9290
* 348 1
* 112 70
= 10307 10308
spec 8827 5 8828
spec 10309 17 10310
subst 10306 10301 10294 10311 10304
subst 10298 10301 10299 10305 10312
subst 10298 10299 9892 10300 10313
refl 10295
law 10315
subst 10297 10294 9892 10314 10316
* 9894 8590
spec 10010 8590 10011
* 70 8590
* 148 8568
= 10321 8569
refl 10320
law 10323
subst 10322 70 9894 10018 10324
= 1 10321
spec 9993 8590 10023
subst 10326 10320 10280 10327 10324
subst 10293 10320 10318 10325 10328
subst 10293 10318 10295 10319 10329
subst 10293 10295 9893 10317 10330
refl 10281
law 10332
subst 10292 10280 9893 10331 10333
subst 10284 10285 9909 10290 10334
+ 10266 1
* 112 10336
+ 10282 238
= 10337 10338
spec 8794 10262 8795
spec 10339 5 10340
subst 10279 10281 9909 10335 10341
refl 10276
law 10343
subst 10278 10271 9909 10342 10344
+ 1 10273
= 10274 10346
refl 10272
law 10348
subst 10347 70 9894 10018 10349
subst 10275 10276 9915 10345 10350
spec 8794 1 8795
spec 7939 10263 10352
subst 10270 10272 9915 10351 10353
subst 10270 9915 9896 9932 10354
= 9888 238
= 9887 1
+ 10263 1
+ 10267 5
= 10359 1
+ 10262 13
+ 10266 8
+ 5 10336
= 10362 10363
* 17 8593
+ 10365 8
+ 10365 1
+ 5 10367
= 10366 10368
all 10369
spec 34 10262 1118
spec 10370 1 10371
spec 10364 5 10372
+ 10262 8
+ 10266 18
= 10375 10336
refl 10374
law 10377
subst 10376 8 13 8140 10378
+ 10267 1
+ 10266 25
= 10380 10381
+ 10365 5
+ 10383 1
= 10384 10366
all 10385
spec 23 10262 1118
spec 10386 5 10387
spec 10382 1 10388
subst 10360 10374 10361 10379 10389
subst 10360 10361 10264 10373 10390
= 9887 13
= 9886 1
* 5 9903
* 17 9906
= 10395 1
+ 5 10262
spec 7258 10262 7259
* 5 9894
+ 7923 10399
* 17 8566
+ 7926 10401
= 10402 1
+ 5 10399
+ 17 10401
= 10405 25
= 10401 1
* 64 17
spec 8897 17 8898
* 59 17
* 69 112
= 10411 9084
refl 10410
law 10413
subst 10412 59 64 9986 10414
= 1 10411
spec 84 17 9996
subst 10416 10410 10399 10417 10414
subst 10407 10410 10408 10415 10418
subst 10407 10408 10262 10409 10419
refl 10404
law 10421
subst 10406 10399 10262 10420 10422
+ 1 10401
= 10402 10424
refl 10400
law 10426
subst 10425 7923 5 7949 10427
subst 10403 10404 10397 10423 10428
spec 7956 9894 7957
subst 10396 10400 10397 10429 10430
subst 10396 10397 10263 10398 10431
= 9886 70
refl 403
law 10434
subst 10433 402 9903 10137 10435
subst 10393 10394 10263 10432 10436
refl 404
law 10438
subst 10392 403 10263 10437 10439
subst 10357 10358 10264 10391 10440
refl 405
law 10442
subst 10356 404 10264 10441 10443
subst 10261 10265 9896 10355 10444
refl 406
law 10446
subst 10260 405 9896 10445 10447
subst 9890 10242 10179 10259 10448
subst 9890 10179 9897 10241 10449
subst 9890 9897 408 10178 10450
gen 10451
gen 10452
gen 10453
mp 412 9884 10454
intro 10455
* 957 5
* 5380 1
s 10458
= 10457 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
= 58 364
imp 10467 89
all 10468
spec 6066 193 1118
spec 220 1 1118
mp 220 10470 10471
imp 635 186
imp 1182 10473
spec 2572 17 2573
spec 10474 112 10475
+ 193 5
= 10477 17
spec 421 5 1118
+ 6 17
= 10480 1
+ 51 13
+ 168 5
= 1 10483
= 10483 1
+ 51 17
+ 10486 5
= 10487 1
+ 51 18
= 10489 216
refl 9427
law 10491
subst 10490 8 13 8140 10492
+ 10486 1
+ 51 25
= 10494 10495
spec 9941 5 9942
spec 10496 1 10497
subst 10488 9427 10482 10493 10498
= 10483 13
= 168 1
+ 5 51
spec 7258 51 7259
+ 17 51
= 1 10504
= 10504 1
+ 5 0
s 10507
+ 17 0
s 10509
= 10510 193
add0 5
law 10512
refl 10508
law 10514
subst 10511 10507 5 10513 10515
addS 5 0
law 10517
subst 10506 10508 6 10516 10518
refl 10502
law 10520
subst 10505 10502 6 10519 10521
subst 10501 10502 8091 10503 10522
refl 7
law 10524
subst 10500 6 8091 10523 10525
subst 10485 9939 10482 10499 10526
subst 10484 7 10482 10527 10525
+ 216 5
spec 9941 1 9942
spec 9940 5 10530
= 10480 42
= 6 1
+ 1 51
spec 15 1 1118
spec 14 51 10535
= 1 10502
= 10502 1
+ 1 0
s 10539
= 10508 193
add0 1
law 10542
refl 10540
law 10544
subst 10541 10539 1 10543 10545
addS 1 0
law 10547
subst 10538 10540 193 10546 10548
refl 10534
law 10550
subst 10537 10534 193 10549 10551
subst 10533 10534 216 10536 10552
refl 10477
law 10554
subst 10532 193 216 10553 10555
subst 10481 10529 10482 10531 10556
subst 10481 10482 7 10528 10557
subst 10481 7 17 1118 10558
mp 10478 10479 10559
intro 10560
mp 423 10476 10561
mp 862 10562 1118
mp 879 10472 10563
* 6213 5
s 9807
= 10565 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
* 957 1
* 956 956
* 956 10575
s 10576
= 10574 10577
imp 10578 89
all 10579
= 216 956
imp 10581 89
all 10582
imp 10583 89
spec 346 380 1118
= 216 568
imp 10586 89
all 10587
imp 10588 89
imp 229 10589
imp 7447 10590
spec 236 168 1118
spec 10591 364 10592
mp 7443 10593 7478
mp 6113 10594 1118
mp 10584 10585 10595
* 4853 5
s 9792
= 10597 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
* 561 6212
* 2882 10606
+ 10607 5
* 6213 10608
= 10609 10566
imp 10610 89
all 10611
imp 10612 89
* 283 5
* 283 956
* 10614 10615
+ 10616 1
spec 10603 10617 1118
* 957 10617
* 5380 10616
s 10620
= 10619 10621
spec 10611 10616 1118
= 10609 1
* 957 10616
+ 10625 10574
* 6213 10607
+ 10627 10565
= 10628 1
+ 10625 10577
* 6212 6212
* 6212 10631
s 10632
+ 10627 10633
= 10634 1
* 513 10616
s 10636
+ 10625 10637
* 758 10607
s 10639
+ 10627 10640
= 10641 1
+ 957 513
* 10643 10616
s 10644
+ 6213 758
* 10646 10607
s 10647
* 1 10607
s 10649
= 10648 10650
= 1 5409
= 5409 1
+ 283 168
* 10654 512
s 10655
+ 561 283
* 10657 519
s 10658
= 10659 1
+ 956 513
s 10661
= 1 10646
+ 6213 1
+ 6212 1
s 10665
= 10664 10666
spec 11 956 1118
spec 10667 513 10668
refl 10643
law 10670
subst 10663 10643 10662 10669 10671
= 10659 193
* 10657 1
+ 571 288
= 10674 10675
+ 563 5
* 10677 1
+ 6720 59
= 10678 10679
all 10680
spec 80 283 1118
spec 10681 168 10682
spec 10676 512 10683
refl 10656
law 10685
subst 10673 10655 10661 10684 10686
subst 10660 10662 10643 10672 10687
* 1 519
s 10689
= 5409 10690
+ 283 17
s 10692
= 1 10657
addS 283 17
law 10695
refl 10654
law 10697
subst 10694 10654 10693 10696 10698
= 563 193
+ 561 112
= 1 10701
refl 10692
law 10703
subst 10702 10692 127 1118 10704
refl 561
law 10706
subst 10700 127 10692 10705 10707
subst 8103 10693 10654 10699 10708
refl 5380
law 10710
subst 10691 561 10654 10709 10711
subst 10653 10656 10643 10688 10712
subst 10652 5380 10643 10713 10711
refl 10645
law 10715
subst 10651 10643 5380 10714 10716
+ 10625 10636
s 10718
+ 10627 10639
s 10720
= 10721 193
= 1 10647
* 10646 1
* 6213 1
* 758 1
+ 10725 10726
= 10724 10727
+ 4853 5
* 10729 1
* 4853 1
+ 10731 59
= 10730 10732
all 10733
spec 80 957 1118
spec 10734 513 10735
spec 10728 10616 10736
refl 10644
law 10738
subst 10723 10644 10718 10737 10739
refl 10719
law 10741
subst 10722 10718 10644 10740 10742
addS 10625 10636
law 10744
subst 10642 10719 10645 10743 10745
subst 10642 10645 10621 10717 10746
+ 10627 193
= 10634 10748
= 1 10639
= 10639 1
* 168 10614
* 512 10615
* 10752 10753
* 519 10606
* 1 10755
= 10756 10632
* 283 2882
= 1 10758
= 10758 1
* 168 5
* 283 10761
* 283 17
* 561 10763
= 10764 571
refl 10762
law 10766
subst 10765 10761 512 1118 10767
+ 10266 8566
+ 8590 10769
+ 5 10770
= 1 10764
= 10764 1
+ 5 8590
* 8735 10774
* 8072 8573
= 10776 1
+ 10774 10769
+ 8573 1
+ 17 9958
= 10779 10780
spec 7829 8590 7830
spec 10781 10769 10782
* 51 10774
* 112 10774
+ 10784 10785
* 51 8573
* 127 8573
+ 10787 10788
= 10789 1
+ 10774 10785
+ 8573 10788
= 10792 10779
= 10788 1
+ 8566 10266
+ 1 8591
= 9926 10796
spec 15 8566 1118
spec 10797 10266 10798
* 112 8590
+ 148 10800
* 127 8568
+ 146 10802
= 10803 1
+ 8566 10800
+ 8591 10802
= 10806 9926
= 10802 1
* 5 348
* 17 8561
= 10810 70
refl 10809
law 10812
subst 10811 348 8568 8989 10813
* 8566 17
* 8591 1
* 17 8437
= 10816 10817
spec 9994 112 9995
spec 10818 17 10819
* 148 17
* 146 112
= 10822 9084
refl 10821
law 10824
subst 10823 148 8566 9325 10825
= 1 10822
* 146 1
* 127 70
= 10828 10829
spec 9300 5 9301
spec 10830 17 10831
subst 10827 10821 10800 10832 10825
subst 10808 10821 10815 10826 10833
subst 10808 10815 10809 10820 10834
subst 10808 10809 10266 10814 10835
refl 10805
law 10837
subst 10807 10800 10266 10836 10838
+ 1 10802
= 10803 10840
refl 10801
law 10842
subst 10841 148 8566 9325 10843
subst 10804 10805 10795 10839 10844
* 127 25
+ 146 8437
= 10846 10847
* 364 8
+ 8439 8088
= 10849 10850
all 10851
spec 74 112 1118
spec 10852 5 10853
spec 10848 8590 10854
subst 10794 10801 10795 10845 10855
subst 10794 10795 10769 10799 10856
refl 10791
law 10858
subst 10793 10785 10769 10857 10859
+ 1 10788
= 10789 10861
= 10787 1
* 51 8590
+ 8399 10864
+ 2535 9371
= 10866 1
+ 5 10864
+ 17 9371
= 10869 25
spec 56 8590 1118
refl 10868
law 10872
subst 10870 10864 8590 10871 10873
+ 1 9371
= 10866 10875
refl 10865
law 10877
subst 10876 8399 5 9385 10878
subst 10867 10868 10774 10874 10879
spec 9392 8590 9398
subst 10863 10865 10774 10880 10881
refl 10786
law 10883
subst 10862 10784 10774 10882 10884
subst 10790 10791 10778 10860 10885
spec 9493 10774 9494
subst 10777 10786 10778 10886 10887
subst 10777 10778 10771 10783 10888
* 8735 10761
* 8072 10763
= 10891 9491
= 10763 1
* 10486 5
* 8735 17
= 10895 1
+ 8399 69
+ 2535 348
= 10898 1
+ 5 69
+ 17 348
= 10901 25
refl 10900
law 10903
subst 10902 69 8590 10167 10904
= 10898 10291
refl 10897
law 10907
subst 10906 8399 5 9385 10908
subst 10899 10900 10774 10905 10909
= 9472 9475
spec 8095 17 8096
spec 10911 5 10912
subst 10896 10897 10774 10910 10913
= 10763 9894
= 283 1
spec 5818 51 5819
= 1 8943
= 8943 1
= 8948 193
add0 17
law 10921
refl 10510
law 10923
subst 10920 10509 17 10922 10924
addS 17 0
law 10926
subst 10919 10510 168 10925 10927
refl 10504
law 10929
subst 10918 10504 168 10928 10930
subst 10916 10504 10486 10917 10931
refl 10761
law 10933
subst 10915 168 10486 10932 10934
subst 10893 10894 10774 10914 10935
refl 10890
law 10937
subst 10892 10761 10774 10936 10938
* 1 10763
= 10764 10940
subst 10941 283 8735 8961 10767
subst 10773 10890 10775 10939 10942
subst 10773 10775 10771 10889 10943
subst 10772 10762 10771 10944 10767
+ 5 8566
* 10486 10946
+ 17 8591
* 8735 10948
= 10949 1
+ 8590 10266
+ 10946 10951
+ 8568 10365
+ 10948 10953
= 10954 1
+ 8566 10951
+ 5 10956
+ 8591 10953
+ 17 10958
= 10959 25
= 10958 1
+ 8590 10795
+ 8591 10365
+ 8568 10963
= 10964 9958
refl 10962
law 10966
subst 10965 10795 10769 10799 10967
+ 8591 9958
+ 8568 9926
= 10969 10970
+ 8706 8
+ 8706 1
+ 5 10973
= 10972 10974
all 10975
spec 34 8566 1118
spec 10976 8590 10977
spec 10971 10266 10978
subst 10961 10962 10770 10968 10979
refl 10957
law 10981
subst 10960 10956 10770 10980 10982
+ 10948 1
+ 17 9926
= 10984 10985
spec 7829 8566 7830
spec 10986 10951 10987
subst 10955 10957 10771 10983 10988
* 51 10946
* 17 10946
+ 10990 10991
* 51 10948
* 112 10948
+ 10993 10994
= 10995 1
+ 10946 10991
+ 10948 10994
= 10998 10984
= 10994 1
+ 69 10401
* 112 8591
+ 348 11002
= 11003 1
+ 8590 10401
+ 8568 11002
= 11006 9958
= 11002 1
* 8590 112
spec 10032 112 10033
* 348 127
= 11011 8429
refl 10411
law 11013
subst 11012 69 8590 10167 11014
= 1 11011
spec 10309 112 10310
subst 11016 10411 10401 11017 11014
subst 11008 10411 11009 11015 11018
subst 11008 11009 10266 11010 11019
refl 11005
law 11021
subst 11007 10401 10266 11020 11022
+ 1 11002
= 11003 11024
refl 11001
law 11026
subst 11025 69 8590 10167 11027
subst 11004 11005 10951 11023 11028
* 112 25
+ 348 238
= 11030 11031
spec 8794 5 8795
spec 11032 8566 11033
subst 11000 11001 10951 11029 11034
refl 10997
law 11036
subst 10999 10991 10951 11035 11037
+ 1 10994
= 10995 11039
= 10993 1
+ 8399 10069
* 51 8591
+ 2535 11043
= 11044 1
+ 5 10069
+ 17 11043
= 11047 25
spec 56 8566 1118
refl 11046
law 11050
subst 11048 10069 8566 11049 11051
+ 1 11043
= 11044 11053
refl 11042
law 11055
subst 11054 8399 5 9385 11056
subst 11045 11046 10946 11052 11057
spec 9392 8566 9398
subst 11041 11042 10946 11058 11059
refl 10992
law 11061
subst 11040 10990 10946 11060 11062
subst 10996 10997 10952 11038 11063
spec 10911 10946 10912
subst 10950 10992 10952 11064 11065
subst 10950 10952 10771 10989 11066
* 10486 10614
* 8735 2882
= 11069 9472
= 2882 1
* 8735 5
* 8072 17
= 11073 1
+ 8399 148
+ 2535 146
= 11076 1
+ 5 148
+ 17 146
= 11079 25
refl 11078
law 11081
subst 11080 148 8566 9325 11082
+ 1 146
= 11076 11084
refl 11075
law 11086
subst 11085 8399 5 9385 11087
subst 11077 11078 10946 11083 11088
spec 9493 5 9494
subst 11074 11075 10946 11089 11090
= 2882 9894
refl 10614
law 11093
subst 11092 283 8735 8961 11094
subst 11071 11072 10946 11091 11095
refl 11068
law 11097
subst 11070 10614 10946 11096 11098
* 1 2882
= 10758 11100
refl 10752
law 11102
subst 11101 168 10486 10932 11103
subst 10760 11068 10947 11099 11104
subst 10760 10947 10771 11067 11105
subst 10760 10771 10762 10945 11106
subst 10760 10762 956 10768 11107
subst 10759 10752 956 11108 11103
* 6212 1
= 11110 10632
= 1 10755
= 10755 1
* 512 283
* 11114 956
* 519 561
* 11116 6212
* 1 6212
= 11117 11118
* 519 1
= 11120 10689
spec 66 512 1118
spec 11121 283 11122
refl 11115
law 11124
subst 11119 11114 956 11123 11125
= 1 11117
* 11116 1
* 519 571
= 11128 11129
* 690 5
* 11131 1
* 690 59
= 11132 11133
all 11134
spec 86 512 1118
spec 11135 283 11136
spec 11130 956 11137
subst 11127 11115 10753 11138 11125
subst 11113 11115 10575 11126 11139
refl 10753
law 11141
subst 11112 10753 10575 11140 11142
refl 10576
law 11144
subst 11111 10575 10753 11143 11145
subst 10757 956 10752 11109 11146
* 2882 1
* 758 11148
* 10758 11120
= 11149 11150
* 3725 59
* 690 1
* 568 11153
= 11152 11154
all 11155
* 6716 59
* 1387 70
= 11157 11158
all 11159
all 11160
spec 354 168 1118
spec 11161 512 11162
spec 11156 10614 11163
spec 11151 10615 11164
subst 10751 10754 10576 11147 11165
refl 10636
law 11167
subst 10750 10636 10576 11166 11168
refl 10630
law 11170
subst 10749 10576 10636 11169 11171
subst 10635 10638 10621 10747 11172
+ 10627 1
= 10628 11174
refl 10626
law 11176
subst 11175 10574 10577 1118 11177
subst 10629 10630 10621 11173 11178
+ 10607 1
* 6213 11180
+ 10627 10725
= 11181 11182
* 4853 8
+ 10597 10731
= 11184 11185
all 11186
spec 74 957 1118
spec 11187 10616 11188
spec 11183 1 11189
subst 10624 10626 10621 11179 11190
mp 10622 10623 11191
intro 11192
mp 10613 10618 11193
intro 11194
mp 10605 1118 11195
intro 11196
gen 11197
mp 10580 10596 11198
intro 11199
dne 11200
mp 10573 1118 11201
intro 11202
gen 11203
mp 10469 10564 11204
intro 11205
dne 11206
mp 10466 1118 11207
intro 11208
gen 11209
mp 378 1118 11210
intro 11211
dne 11212
intro 11213
intro 11214
intro 11215
intro 11216
gen 11217
gen 11218
gen 11219
gen 11220
mp 401 10456 11221
intro 11222
* 8561 69
= 11224 1
* 112 83
* 112 69
* 127 11227
= 11228 1
* 112 8896
* 146 148
= 1 11231
spec 10830 70 10831
refl 350
law 11234
subst 11232 350 11230 11233 11235
= 11228 8437
= 11227 1
* 17 148
= 1 11239
= 11239 1
= 11239 70
refl 8896
law 11243
subst 11242 70 9894 10018 11244
subst 11241 10399 10262 10420 11245
subst 11240 8896 10262 11246 11244
* 17 64
= 10800 1
* 1 69
= 10809 59
refl 11250
law 11252
subst 11251 69 8590 10167 11253
* 9894 5
spec 10010 5 10011
* 70 5
= 10821 9894
refl 11257
law 11259
subst 11258 70 9894 10018 11260
= 1 10821
spec 9993 5 10023
subst 11262 11257 11248 11263 11260
subst 11249 11257 11255 11261 11264
subst 11249 11255 11250 11256 11265
subst 11249 11250 10262 11254 11266
= 11227 238
refl 83
law 11269
subst 11268 59 64 9986 11270
subst 11238 11248 10262 11267 11271
subst 11238 10262 8896 11247 11272
refl 11226
law 11274
subst 11237 83 8896 11273 11275
subst 11229 11230 350 11236 11276
spec 9299 59 9302
subst 11225 11226 350 11277 11278
gen 11279
gen 11280
gen 11281
gen 11282
mp 355 11223 11283
intro 11284
spec 337 1 1118
mp 229 11286 1118
* 168 1
* 17 9891
s 11289
= 11288 11290
imp 11291 89
all 11292
imp 11293 89
s 59
* 6 11295
= 11296 341
spec 11292 11295 1118
s 64
* 193 11299
* 1 1
* 1 11301
s 11302
= 11300 11303
subst 839 5 193 1118 2439
s 6
* 6 5
s 11307
* 11306 11308
= 11309 1
+ 11301 11302
+ 11301 11311
+ 11301 11312
+ 1 11313
+ 1 11314
+ 1 11315
+ 51 11316
+ 51 11317
* 193 193
* 193 11319
s 11320
* 6 6
* 6 11322
s 11323
= 1 11324
= 11324 1
+ 11317 51
+ 339 340
+ 339 11328
+ 339 11329
+ 5 11330
+ 5 11331
+ 5 11332
+ 51 11333
+ 11334 51
= 11335 1
+ 11316 51
+ 51 11337
+ 11333 51
+ 51 11339
= 11340 216
= 11339 1
+ 51 11315
+ 1 11343
spec 9428 11315 9430
+ 11315 51
+ 1 11346
+ 11332 51
+ 5 11348
= 11349 8
= 11348 1
+ 51 11314
+ 1 11352
spec 9428 11314 9430
+ 11314 51
+ 1 11355
+ 11331 51
+ 5 11357
= 11358 8
= 11357 1
+ 51 11313
+ 1 11361
spec 9428 11313 9430
+ 11313 51
+ 1 11364
+ 11330 51
+ 5 11366
= 11367 8
= 11366 1
+ 51 11312
+ 11301 11370
+ 339 216
+ 339 1
+ 51 11373
= 11372 11374
+ 9891 8
+ 9891 1
+ 5 11377
= 11376 11378
all 11379
spec 34 11301 1118
spec 11380 51 11381
spec 11375 11312 11382
+ 11312 51
+ 11301 11384
+ 11329 51
+ 339 11386
= 11387 11373
= 11386 1
+ 51 11311
+ 11301 11390
spec 11375 11311 11382
+ 11311 51
+ 11301 11393
+ 11328 51
+ 339 11395
= 11396 11373
= 11395 1
+ 51 11302
+ 11301 11399
spec 11375 11302 11382
+ 11302 51
+ 11301 11402
+ 340 51
+ 339 11404
= 11405 11373
+ 340 1
+ 1 340
= 11407 11408
spec 15 11302 1118
spec 11409 51 11410
refl 11403
law 11412
subst 11406 11402 11399 11411 11413
+ 11328 1
+ 339 11407
= 11415 11416
+ 9891 5
+ 11418 1
= 11419 11376
all 11420
spec 23 11301 1118
spec 11421 11302 11422
spec 11417 51 11423
subst 11398 11403 11400 11414 11424
subst 11398 11400 11390 11401 11425
refl 11394
law 11427
subst 11397 11393 11390 11426 11428
+ 11329 1
+ 339 11415
= 11430 11431
spec 11421 11311 11422
spec 11432 51 11433
subst 11389 11394 11391 11429 11434
subst 11389 11391 11370 11392 11435
refl 11385
law 11437
subst 11388 11384 11370 11436 11438
+ 11330 1
+ 339 11430
= 11440 11441
spec 11421 11312 11422
spec 11442 51 11443
subst 11369 11385 11371 11439 11444
subst 11369 11371 11361 11383 11445
refl 11365
law 11447
subst 11368 11364 11361 11446 11448
+ 11331 1
+ 5 11440
= 11450 11451
spec 22 11313 7872
spec 11452 51 11453
subst 11360 11365 11362 11449 11454
subst 11360 11362 11352 11363 11455
refl 11356
law 11457
subst 11359 11355 11352 11456 11458
+ 11332 1
+ 5 11450
= 11460 11461
spec 22 11314 7872
spec 11462 51 11463
subst 11351 11356 11353 11459 11464
subst 11351 11353 11343 11354 11465
refl 11347
law 11467
subst 11350 11346 11343 11466 11468
+ 11333 1
+ 5 11460
= 11470 11471
spec 22 11315 7872
spec 11472 51 11473
subst 11342 11347 11344 11469 11474
subst 11342 11344 11317 11345 11475
refl 11338
law 11477
subst 11341 11337 11317 11476 11478
+ 11334 1
+ 51 11470
= 11480 11481
spec 9941 11316 9942
spec 11482 51 11483
subst 11336 11338 11318 11479 11484
s 11317
= 1 11335
+ 11317 0
s 11488
+ 11334 0
s 11490
= 11491 193
add0 11317
law 11493
refl 11489
law 11495
subst 11492 11488 11317 11494 11496
addS 11317 0
law 11498
subst 11336 11489 11486 11497 11499
refl 11327
law 11501
subst 11487 11327 11486 11500 11502
= 11324 193
= 11323 1
+ 1 11301
+ 1 11506
+ 51 11507
* 216 11508
+ 5 339
+ 5 11510
+ 51 11511
* 8091 11512
= 11513 1
+ 1 11312
+ 11508 11515
+ 5 11329
+ 11512 11517
= 11518 1
+ 11507 11515
+ 51 11520
+ 11511 11517
+ 51 11522
= 11523 216
= 11522 1
+ 11506 11515
+ 1 11526
+ 11510 11517
+ 5 11528
= 11529 8
= 11528 1
+ 11301 11515
+ 1 11532
+ 339 11517
+ 5 11534
= 11535 8
+ 339 8
+ 5 11373
= 11537 11538
spec 11380 1 11381
spec 11539 11312 11540
refl 11533
law 11542
subst 11536 11532 11314 11541 11543
+ 11510 1
= 11545 11538
spec 22 11301 7872
spec 11546 11515 11547
subst 11531 11533 11315 11544 11548
refl 11527
law 11550
subst 11530 11526 11315 11549 11551
+ 11511 1
+ 5 11545
= 11553 11554
spec 22 11506 7872
spec 11555 11515 11556
subst 11525 11527 11316 11552 11557
refl 11521
law 11559
subst 11524 11520 11316 11558 11560
+ 11512 1
+ 51 11553
= 11562 11563
spec 9941 11507 9942
spec 11564 11515 11565
subst 11519 11521 11317 11561 11566
* 51 11508
* 1 11508
+ 11568 11569
* 51 11512
* 5 11512
+ 11571 11572
= 11573 1
+ 11508 11569
+ 11512 11572
= 11576 11562
= 11572 1
* 1 11507
+ 52 11579
* 5 11511
+ 7923 11581
= 11582 1
+ 1 11579
+ 5 11581
= 11585 8
= 11581 1
* 1 11506
+ 11301 11588
* 5 11510
+ 339 11590
= 11591 11373
* 5 8
+ 339 59
= 11593 11594
spec 73 1 7977
spec 11595 11301 11596
refl 11589
law 11598
subst 11592 11588 11311 11597 11599
spec 11595 11506 11596
subst 11587 11589 11312 11600 11601
refl 11584
law 11603
subst 11586 11579 11312 11602 11604
+ 1 11581
= 11582 11606
refl 11580
law 11608
subst 11607 52 1 7985 11609
subst 11583 11584 11515 11605 11610
spec 7992 11507 7993
subst 11578 11580 11515 11611 11612
refl 11575
law 11614
subst 11577 11569 11515 11613 11615
+ 1 11572
= 11573 11617
= 11571 1
* 51 11507
+ 10066 11620
* 51 11511
+ 10066 11622
= 11623 1
+ 51 11620
+ 51 11622
= 11626 216
= 11622 1
* 51 11506
+ 55 11629
* 51 11510
+ 8399 11631
= 11632 1
+ 1 11629
+ 5 11631
= 11635 8
= 11631 1
* 51 11301
+ 55 11638
* 51 339
+ 8399 11640
= 11641 1
+ 1 11638
+ 5 11640
= 11644 8
spec 56 11301 1118
refl 11643
law 11647
subst 11645 11638 11301 11646 11648
+ 1 11640
= 11641 11650
refl 11639
law 11652
subst 11651 55 1 8496 11653
subst 11642 11643 11506 11649 11654
spec 9396 1 9397
spec 9395 11301 11656
subst 11637 11639 11506 11655 11657
refl 11634
law 11659
subst 11636 11629 11506 11658 11660
+ 1 11631
= 11632 11662
refl 11630
law 11664
subst 11663 55 1 8496 11665
subst 11633 11634 11507 11661 11666
spec 9395 11506 11656
subst 11628 11630 11507 11667 11668
refl 11625
law 11670
subst 11627 11620 11507 11669 11671
+ 1 11622
= 11623 11673
refl 11621
law 11675
subst 11674 10066 51 10081 11676
subst 11624 11625 11508 11672 11677
spec 10088 11507 10089
subst 11619 11621 11508 11678 11679
refl 11570
law 11681
subst 11618 11568 11508 11680 11682
subst 11574 11575 11516 11616 11683
spec 8095 1 8096
spec 8094 11508 11685
subst 11514 11570 11516 11684 11686
subst 11514 11516 11317 11567 11687
* 216 11319
* 8091 11322
= 11690 8092
= 11322 1
* 216 216
* 8091 8091
= 11694 1
+ 216 11506
spec 9940 11506 10530
* 1 216
+ 10086 11698
* 51 8091
* 5 8091
+ 11700 11701
= 11702 1
+ 216 11698
+ 8091 11701
= 11705 9939
= 11701 1
+ 52 11301
+ 7923 339
+ 1 339
= 11709 11710
refl 11708
law 11712
subst 11711 52 1 7985 11713
spec 7992 1 7993
subst 11707 11708 11506 11714 11715
refl 11704
law 11717
subst 11706 11698 11506 11716 11718
+ 1 11701
= 11702 11720
= 11700 1
+ 10066 8399
= 11723 1
+ 51 55
+ 51 8399
= 11726 216
refl 11725
law 11728
subst 11727 55 1 8496 11729
+ 1 8399
= 11723 11731
refl 10087
law 11733
subst 11732 10066 51 10081 11734
subst 11724 11725 216 11730 11735
spec 10088 1 10089
subst 11722 10087 216 11736 11737
refl 11699
law 11739
subst 11721 10086 216 11738 11740
subst 11703 11704 11696 11719 11741
spec 8094 216 11685
subst 11695 11699 11696 11742 11743
subst 11695 11696 11508 11697 11744
* 216 193
* 8091 6
= 11747 8092
refl 11746
law 11749
subst 11748 193 216 10553 11750
* 1 6
= 11322 11752
refl 11319
law 11754
subst 11753 193 216 10553 11755
subst 11692 11746 11693 11751 11756
subst 11692 11693 11508 11745 11757
refl 11689
law 11759
subst 11691 11319 11508 11758 11760
* 1 11322
= 11323 11762
refl 11320
law 11764
subst 11763 193 216 10553 11765
subst 11505 11689 11509 11761 11766
subst 11505 11509 11317 11688 11767
refl 11321
law 11769
subst 11504 11320 11317 11768 11770
subst 11326 11486 11327 11503 11771
subst 11326 11327 11318 11485 11772
subst 11325 11321 11318 11773 11770
+ 51 216
+ 51 11506
* 11775 11776
+ 51 8091
+ 51 11510
* 11778 11779
= 11780 1
+ 1 11515
+ 51 11782
+ 11776 11783
+ 5 11517
+ 51 11785
+ 11779 11786
= 11787 1
+ 11506 11783
+ 51 11789
+ 11510 11786
+ 51 11791
= 11792 216
= 11791 1
+ 11301 11783
+ 1 11795
+ 339 11786
+ 5 11797
= 11798 8
= 11797 1
+ 11301 11782
+ 51 11801
+ 339 11785
+ 51 11803
= 11804 216
= 11803 1
spec 11539 11515 11540
subst 11806 11533 11315 11544 11807
refl 11802
law 11809
subst 11805 11801 11315 11808 11810
spec 11375 11782 11382
subst 11800 11802 11343 11811 11812
refl 11796
law 11814
subst 11799 11795 11343 11813 11815
spec 11546 11783 11547
subst 11794 11796 11344 11816 11817
subst 11794 11344 11317 11345 11818
refl 11790
law 11820
subst 11793 11789 11317 11819 11821
+ 11779 1
+ 51 11545
= 11823 11824
spec 9941 11506 9942
spec 11825 11783 11826
subst 11788 11790 11318 11822 11827
* 51 11776
* 216 11776
+ 11829 11830
* 51 11779
* 8091 11779
+ 11832 11833
= 11834 1
+ 11776 11830
+ 11779 11833
= 11837 11823
= 11833 1
+ 1 11311
+ 11776 11840
+ 5 11328
+ 11779 11842
= 11843 1
+ 11506 11840
+ 51 11845
+ 11510 11842
+ 51 11847
= 11848 216
= 11847 1
+ 11301 11840
+ 1 11851
+ 339 11842
+ 5 11853
= 11854 8
spec 11539 11311 11540
refl 11852
law 11857
subst 11855 11851 11515 11856 11858
spec 11546 11840 11547
subst 11850 11852 11782 11859 11860
refl 11846
law 11862
subst 11849 11845 11782 11861 11863
spec 11825 11840 11826
subst 11844 11846 11783 11864 11865
* 1 11776
+ 11829 11867
* 5 11779
+ 11832 11869
= 11870 1
+ 11776 11867
+ 11779 11869
= 11873 11823
= 11869 1
+ 52 11588
+ 7923 11590
= 11877 1
+ 1 11588
+ 5 11590
= 11880 8
refl 11879
law 11882
subst 11881 11588 11311 11597 11883
+ 1 11590
= 11877 11885
refl 11876
law 11887
subst 11886 52 1 7985 11888
subst 11878 11879 11840 11884 11889
spec 7992 11506 7993
subst 11875 11876 11840 11890 11891
refl 11872
law 11893
subst 11874 11867 11840 11892 11894
+ 1 11869
= 11870 11896
= 11832 1
+ 10066 11629
+ 10066 11631
= 11900 1
+ 51 11629
+ 51 11631
= 11903 216
refl 11902
law 11905
subst 11904 11629 11506 11658 11906
= 11900 11662
refl 11899
law 11909
subst 11908 10066 51 10081 11910
subst 11901 11902 11776 11907 11911
spec 10088 11506 10089
subst 11898 11899 11776 11912 11913
refl 11868
law 11915
subst 11897 11829 11776 11914 11916
subst 11871 11872 11841 11895 11917
spec 8094 11776 11685
subst 11839 11868 11841 11918 11919
subst 11839 11841 11783 11866 11920
refl 11836
law 11922
subst 11838 11830 11783 11921 11923
+ 1 11833
= 11834 11925
refl 11831
law 11927
subst 11926 11829 11776 11914 11928
subst 11835 11836 11784 11924 11929
* 11778 1
+ 55 8092
= 11931 11932
spec 8095 216 8096
spec 11933 11776 11934
subst 11781 11831 11784 11930 11935
subst 11781 11784 11318 11828 11936
* 193 1
s 11938
* 11775 11939
* 11778 11308
= 11941 11931
= 11308 1
+ 11506 51
+ 11510 51
= 11945 1
+ 51 11301
+ 1 11947
spec 9428 11301 9430
+ 11301 51
+ 1 11950
+ 339 51
+ 5 11952
= 11953 8
= 11373 11710
spec 15 11301 1118
spec 11955 51 11956
refl 11951
law 11958
subst 11954 11950 11947 11957 11959
spec 11546 51 11547
subst 11946 11951 11948 11960 11961
subst 11946 11948 11776 11949 11962
s 11506
= 1 11945
+ 11506 0
s 11966
+ 11510 0
s 11968
= 11969 193
add0 11506
law 11971
refl 11967
law 11973
subst 11970 11966 11506 11972 11974
addS 11506 0
law 11976
subst 11946 11967 11964 11975 11977
refl 11944
law 11979
subst 11965 11944 11964 11978 11980
= 11308 193
= 11307 1
* 216 1
* 8091 5
= 11985 1
+ 55 11301
+ 8399 339
= 11988 11710
refl 11987
law 11990
subst 11989 55 1 8496 11991
spec 8094 1 11685
subst 11986 11987 11506 11992 11993
= 11307 64
refl 11938
law 11996
subst 11995 193 216 10553 11997
subst 11983 11984 11506 11994 11998
refl 11939
law 12000
subst 11982 11938 11506 11999 12001
subst 11943 11964 11944 11981 12002
subst 11943 11944 11776 11963 12003
refl 11940
law 12005
subst 11942 11939 11776 12004 12006
* 1 11308
= 11309 12008
s 193
= 11306 1
+ 216 51
+ 8091 51
= 12013 1
+ 51 10534
+ 51 10502
= 12016 216
refl 12015
law 12018
subst 12017 10534 216 10536 12019
spec 9940 51 10530
subst 12014 12015 11775 12020 12021
s 216
= 1 12013
+ 216 0
s 12025
+ 8091 0
s 12027
= 12028 193
add0 216
law 12030
refl 12026
law 12032
subst 12029 12025 216 12031 12033
addS 216 0
law 12035
subst 12014 12026 12023 12034 12036
refl 12012
law 12038
subst 12024 12012 12023 12037 12039
= 11306 193
refl 12010
law 12042
subst 12041 193 216 10553 12043
subst 12011 12023 12012 12040 12044
subst 12011 12012 11775 12022 12045
* 12010 11939
refl 12047
law 12048
subst 12009 12010 11775 12046 12049
subst 11310 11940 11777 12007 12050
subst 11310 11777 11318 11937 12051
subst 11310 11318 11321 11774 12052
subst 11304 193 5 11305 12053
mp 11297 11298 12054
intro 12055
mp 11294 1118 12056
intro 12057
gen 12058
mp 196 11287 12059
intro 12060
dne 12061
intro 12062
gen 12063
mp 347 11285 12064
intro 12065
spec 198 1 1118
imp 229 2609
spec 189 0 1118
spec 12068 1 12069
mp 229 12070 1118
subst 842 1 0 1118 1971
mp 2608 12071 12072
intro 12073
mp 192 12067 12074
intro 12075
gen 12076
mp 338 12066 12077
intro 12078
imp 316 89
all 12080
= 6525 17
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 616 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
* 193 5
spec 300 12092 1118
spec 12091 17 12093
imp 624 89
all 12095
imp 12096 89
spec 12095 1 1118
imp 6532 624
* 381 1
+ 12100 5
= 12101 512
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 1186 12106
imp 12107 89
imp 12108 1195
all 12109
= 309 519
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 307 12115
imp 12116 89
= 519 318
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 307 12122
imp 12123 89
imp 12117 12124
all 12125
all 12126
spec 329 112 1118
spec 12127 17 12128
spec 12110 5 12129
spec 12099 1 12130
mp 316 12131 1118
mp 325 12098 12132
intro 12133
mp 12097 1118 12134
intro 12135
gen 12136
mp 12081 12094 12137
intro 12138
dne 12139
gen 12140
gen 12141
gen 12142
mp 336 12079 12143
intro 12144
mp 315 1118 6659
intro 12146
dne 12147
mp 307 1118 12148
mp 313 1118 1118
intro 12150
intro 12151
mp 315 1118 12152
intro 12153
dne 12154
spec 464 1 1118
= 1 6672
subst 12157 309 127 1118 6682
subst 4103 309 318 6683 12158
mp 319 12156 12159
intro 12160
mp 466 1118 12161
intro 12162
gen 12163
mp 312 12155 12164
intro 12165
dne 12166
mp 322 12149 12167
intro 12168
intro 12169
gen 12170
gen 12171
gen 12172
gen 12173
mp 330 12145 12174
intro 12175
= 289 168
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 287 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 299 12186
all 12187
+ 11288 5
= 12189 0
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 4707 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
ind 299
+ 58 0
= 12201 0
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 220 12206
imp 12207 89
spec 12197 0 1118
mp 220 1118 10471
* 193 0
+ 12211 0
= 12212 0
spec 12203 0 1118
* 6 0
+ 12215 0
= 12216 1
mul0 193
law 12218
add0 12211
law 12220
subst 12217 12211 0 12219 12221
mp 12213 12214 12222
intro 12223
mp 12205 12210 12224
intro 12225
mp 12208 12209 12226
intro 12227
mp 12199 12200 12228
+ 571 5
= 12230 283
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 920 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
mp 293 1118 1118
intro 12241
intro 12242
mp 295 1118 12243
intro 12244
dne 12245
+ 6720 5
= 12247 561
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 3609 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
= 6 283
imp 12258 89
s 168
+ 12260 1
= 12261 561
imp 12262 89
all 12263
imp 12264 89
+ 571 168
= 12266 283
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
spec 12255 6 1118
imp 10501 89
s 283
+ 12276 1
= 12277 5
imp 12278 89
all 12279
imp 12280 89
imp 12275 12281
imp 1131 12282
spec 210 6 1118
spec 12283 283 12284
mp 2678 12285 1118
mp 12259 12286 1118
mp 12265 1118 12287
+ 288 6
= 12289 168
spec 12268 1 1118
+ 568 168
= 12292 1
s 289
s 6704
= 12295 193
refl 12294
law 12297
subst 12296 289 17 1118 12298
addS 288 5
law 12300
subst 12293 12294 168 12299 12301
mp 12290 12291 12302
intro 12303
mp 12270 12288 12304
intro 12305
mp 12273 12274 12306
intro 12307
mp 12257 1118 12308
intro 12309
+ 571 0
= 12311 283
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 7447 12316
imp 12317 89
spec 12255 0 1118
spec 220 112 1118
mp 7447 1118 12320
* 283 193
+ 12322 0
= 12323 168
spec 12313 193 1118
+ 7134 0
= 12326 1
+ 288 283
= 6978 1
+ 64 1
+ 64 168
= 12330 12331
= 1 561
= 1 168
refl 6
law 12335
subst 12334 6 283 1118 12336
refl 283
law 12338
subst 12333 283 6 12337 12339
+ 58 6
refl 12341
law 12342
subst 12332 6 283 12340 12343
subst 12329 12289 168 12302 12344
mulS 283 1
law 12346
add0 12322
law 12348
subst 12327 12322 12328 12347 12349
subst 12327 12328 168 12345 12350
mp 12324 12325 12351
intro 12352
mp 12315 12321 12353
intro 12354
mp 12318 12319 12355
intro 12356
mp 12257 1118 12357
intro 12358
mp 12259 12310 12359
intro 12360
dne 12361
mp 12257 1118 12362
intro 12363
gen 12364
mp 292 12246 12365
intro 12366
dne 12367
intro 12368
mp 295 1118 6867
intro 12370
dne 12371
mp 287 12369 12372
mp 12240 1118 12373
intro 12374
gen 12375
mp 298 1118 12376
intro 12377
dne 12378
intro 12379
gen 12380
mp 12188 12229 12381
gen 12382
mp 301 12176 12383
intro 12384
= 8 283
imp 12386 89
all 12387
imp 12388 89
imp 12389 268
imp 229 12390
all 12391
imp 12392 272
imp 12393 89
imp 12394 89
imp 229 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 280 12400
all 12401
imp 2642 268
imp 229 12403
all 12404
imp 12405 200
imp 12406 89
imp 12407 89
imp 229 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
ind 280
= 59 168
imp 12415 89
all 12416
imp 12417 89
imp 2642 12418
imp 229 12419
all 12420
imp 102 89
imp 12421 12422
imp 12423 89
imp 12424 89
imp 220 12425
imp 12426 89
spec 12411 193 1118
= 216 0
imp 12429 89
all 12430
imp 12431 89
spec 181 0 1118
imp 108 229
imp 225 12434
all 12435
spec 125 51 1118
spec 12436 1 12437
spec 12435 0 12438
mp 229 12439 1118
mp 2642 12440 1118
mp 12432 12433 12441
intro 12442
dne 12443
intro 12444
intro 12445
gen 12446
mp 12421 1118 12447
mp 102 12448 6507
intro 12449
mp 12424 12210 12450
intro 12451
mp 12427 12428 12452
intro 12453
mp 12413 12414 12454
= 8 561
imp 12456 89
all 12457
imp 12458 89
imp 12459 268
imp 229 12460
all 12461
imp 635 89
imp 12462 12463
imp 12464 89
imp 12465 89
imp 229 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
* 5 168
= 216 12472
imp 12473 89
all 12474
imp 12475 89
* 17 283
= 59 12477
imp 12478 89
all 12479
imp 12480 89
imp 12389 12481
imp 229 12482
all 12483
= 113 12472
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12484 12489
imp 12490 89
imp 12491 89
imp 12476 12492
imp 12493 89
spec 12469 11752 1118
= 216 168
imp 12496 89
all 12497
imp 12498 89
spec 236 1 1118
spec 235 6 12500
mp 229 12501 1118
spec 220 5 1118
mp 12499 12502 12503
mp 12476 1118 12504
imp 12334 89
= 70 112
imp 12507 89
all 12508
imp 12509 89
= 70 148
imp 12511 89
all 12512
imp 12513 89
imp 12510 12514
spec 249 1 1118
spec 248 5 12516
spec 12515 168 12517
imp 363 416
imp 229 12519
spec 12520 1 1118
mp 229 12521 1118
spec 251 17 3610
spec 209 168 7232
mp 12389 12524 1118
mp 12506 12525 1118
mp 287 12523 12526
mp 264 12522 12527
mp 268 12518 12528
mp 12481 1118 12529
intro 12530
= 64 12472
spec 12479 5 1118
= 9894 12477
subst 842 1 168 1118 1971
* 1 283
= 288 12536
spec 66 168 1118
spec 12537 5 12538
subst 12534 168 1 12535 12539
mp 12532 12533 12540
intro 12541
mp 12481 1118 12542
intro 12543
mp 12506 12531 12544
intro 12545
dne 12546
intro 12547
intro 12548
gen 12549
mp 12484 1118 12550
= 8 12472
imp 12552 89
all 12553
imp 12554 89
spec 5810 1 5811
spec 7387 11752 12556
mp 121 12557 1118
spec 259 1 1118
spec 258 6 12559
mp 12499 12560 12503
mp 12555 12558 12561
mp 12488 12551 12562
intro 12563
mp 12491 12505 12564
intro 12565
mp 12494 12495 12566
intro 12567
intro 12568
mp 121 1118 1118
intro 12570
intro 12571
mp 273 1118 12572
intro 12573
dne 12574
mp 121 12569 12575
intro 12576
mp 271 1118 1118
intro 12578
intro 12579
mp 273 1118 12580
intro 12581
dne 12582
mp 271 12577 12583
intro 12584
mp 274 1118 1118
intro 12586
intro 12587
mp 276 1118 12588
intro 12589
dne 12590
mp 274 12585 12591
intro 12592
mp 276 1118 5965
intro 12594
dne 12595
mp 229 12593 12596
intro 12597
mp 277 12598 1118
mp 12471 1118 12599
intro 12600
gen 12601
mp 279 1118 12602
intro 12603
dne 12604
intro 12605
gen 12606
mp 12402 12455 12607
gen 12608
mp 282 12385 12609
intro 12610
+ 7926 1
= 12612 69
imp 12613 89
all 12614
imp 12615 89
= 25 7926
imp 12617 89
all 12618
imp 12619 89
= 113 8780
imp 12621 89
all 12622
imp 12623 89
+ 8780 1
= 12625 5
imp 12626 89
all 12627
imp 12628 89
imp 12629 121
imp 12624 12630
spec 7388 7923 7389
spec 12631 59 12632
= 5 7923
spec 7239 7923 7240
= 1 7926
refl 7923
law 12637
subst 12636 7923 5 7949 12638
mp 12634 12635 12639
mp 12620 12633 12640
= 12625 148
imp 12642 89
all 12643
imp 12644 89
imp 229 12645
imp 9597 12646
= 147 8791
imp 12648 89
all 12649
imp 12650 89
imp 108 12651
imp 7439 12652
all 12653
= 3501 112
imp 12655 89
all 12656
imp 12657 89
* 364 17
+ 12659 1
= 12660 148
imp 12661 89
all 12662
imp 12663 89
imp 108 12664
imp 12658 12665
all 12666
all 12667
spec 157 5 1118
spec 12668 5 12669
spec 12654 51 12670
spec 12647 1 12671
mp 1123 12672 1374
mp 229 12673 1118
mp 12616 12641 12674
intro 12675
gen 12676
gen 12677
mp 260 12611 12678
intro 12679
+ 10504 1
= 12681 10502
imp 12682 89
all 12683
imp 12684 89
= 8658 18
imp 12686 89
all 12687
imp 12688 89
imp 12689 7385
all 12690
spec 166 5 1118
spec 12691 1 12692
spec 164 51 12693
= 169 10502
imp 12695 89
all 12696
imp 12697 89
= 12681 168
imp 12699 89
all 12700
imp 12701 89
+ 8943 1
= 12703 283
imp 12704 89
all 12705
imp 12706 89
= 12703 5
imp 12708 89
all 12709
imp 12710 89
imp 1131 12711
imp 12707 12712
+ 8104 1
= 12714 17
imp 12715 89
all 12716
imp 12717 89
= 12714 5
imp 12719 89
all 12720
imp 12721 89
imp 108 12722
imp 12718 12723
all 12724
spec 125 10502 1118
spec 12725 6 12726
spec 12713 10534 12727
= 10502 6
imp 10506 12711
spec 110 10502 1118
spec 12730 6 12731
subst 12334 6 8091 10523 12336
subst 10506 8091 6 12733 10503
mp 12729 12732 12734
mp 12702 12728 12735
= 7 10502
imp 12737 89
all 12738
imp 12739 89
= 665 168
imp 12741 89
all 12742
imp 12743 89
imp 186 1131
imp 12744 12745
spec 1144 193 1145
spec 12746 10534 12747
mp 173 12748 1118
= 193 10534
imp 10533 186
spec 110 193 1118
spec 12751 10534 12752
subst 10537 10534 216 10536 10551
subst 10533 216 10534 12754 10553
mp 12750 12753 12755
mp 12740 12749 12756
mp 12698 12736 12757
mp 12685 12694 12758
intro 12759
gen 12760
gen 12761
mp 253 12680 12762
intro 12763
= 8437 348
imp 12765 89
all 12766
imp 12767 89
* 112 64
= 12769 69
spec 12766 64 1118
* 127 8590
= 12772 1
* 238 5
* 8791 17
= 12775 9894
refl 12774
law 12777
subst 12776 238 17 1118 12778
= 1 12775
spec 9300 1 9301
spec 8826 5 12781
subst 12780 12774 12769 12782 12778
subst 12773 12774 69 12779 12783
mp 12770 12771 12784
intro 12785
mp 12768 1118 12786
intro 12787
gen 12788
mp 241 1118 12789
intro 12790
dne 12791
intro 12792
gen 12793
gen 12794
gen 12795
mp 250 12764 12796
intro 12797
+ 10066 1
= 12799 69
imp 12800 89
all 12801
imp 12802 89
= 216 10066
imp 12804 89
all 12805
imp 12806 89
= 12799 5
imp 12808 89
all 12809
imp 12810 89
imp 12811 229
imp 12807 12812
spec 12436 10066 12437
spec 12813 59 12814
= 51 10066
= 51 1
imp 12817 229
spec 110 51 1118
spec 12818 10066 12819
= 1 10066
refl 10066
law 12822
subst 12821 10066 51 10081 12823
mp 12816 12820 12824
mp 12807 12815 12825
= 12799 148
imp 12827 89
all 12828
imp 12829 89
imp 229 12830
imp 493 12831
= 7458 8791
imp 12833 89
all 12834
imp 12835 89
imp 108 12836
imp 359 12837
all 12838
spec 7473 5 7474
spec 12839 51 12840
spec 12832 1 12841
mp 225 12842 1118
mp 229 12843 1118
mp 12803 12826 12844
intro 12845
intro 12846
gen 12847
gen 12848
mp 237 12798 12849
intro 12850
imp 97 220
spec 175 0 1118
spec 12852 1 12853
mp 97 12854 2626
gen 12855
mp 221 12851 12856
intro 12857
spec 1144 1 1145
spec 2571 5 12859
spec 1825 1 1826
mp 108 12861 1118
mp 187 12862 1118
mp 186 12860 12863
mp 204 12864 1118
mp 1117 1119 12865
intro 12866
dne 12867
intro 12868
intro 12869
gen 12870
gen 12871
mp 215 12858 12872
intro 12873
mp 192 12067 1118
spec 1503 1 1118
+ 561 5
= 12877 1
= 1 133
refl 135
law 12880
subst 12879 135 17 1118 12881
subst 891 17 135 12882 2644
= 12877 128
+ 51 5817
+ 112 193
+ 127 6
= 1 12887
= 12887 1
+ 112 216
+ 127 8091
= 12891 1
+ 51 113
+ 51 5627
= 12894 216
spec 8329 1 8330
refl 12893
law 12897
subst 12895 113 5817 12896 12898
+ 127 216
+ 51 128
= 12900 12901
spec 8341 51 8342
spec 12902 1 12903
subst 12892 12893 12885 12899 12904
= 12887 128
refl 12886
law 12907
subst 12906 193 216 10553 12908
subst 12889 12890 12885 12905 12909
subst 12888 12886 12885 12910 12908
+ 8735 1
+ 8072 5
= 12913 1
+ 8072 1
= 12915 12901
spec 9941 112 9942
spec 12916 1 12917
subst 12914 12893 12885 12899 12918
= 12877 13
refl 665
law 12921
subst 12920 283 8735 8961 12922
subst 12878 12912 12885 12919 12923
subst 12878 12885 12886 12911 12924
subst 12884 193 5 11305 12925
subst 12878 135 17 12883 12926
mp 1101 12876 12927
intro 12928
mp 1505 1118 12929
intro 12930
gen 12931
mp 196 12875 12932
intro 12933
dne 12934
mp 1104 1118 12935
intro 12936
= 112 113
= 1 8947
refl 10509
law 12940
subst 12939 10509 17 10922 12941
subst 12938 0 1 12072 12942
subst 2387 25 5 1118 12943
mp 37 1118 12944
intro 12945
dne 12946
mp 1104 1118 12947
intro 12948
mp 192 12937 12949
intro 12950
dne 12951
mp 1104 1118 12952
intro 12953
gen 12954
mp 107 1118 12955
intro 12956
dne 12957
intro 12958
intro 12959
gen 12960
gen 12961
mp 211 12874 12962
intro 12963
imp 186 89
= 8 168
imp 12966 89
all 12967
imp 12968 89
imp 12965 12969
all 12970
imp 206 12971
all 12972
imp 97 89
imp 12974 2642
all 12975
ind 206
mp 97 1118 2626
intro 12978
dne 12979
intro 12980
gen 12981
mp 12976 12977 12982
= 25 283
imp 12984 89
all 12985
imp 12986 89
spec 175 1 1118
spec 174 17 12988
imp 12463 363
spec 12990 1 1118
imp 635 2396
spec 175 17 1118
spec 12992 1 12993
mp 121 12994 1118
subst 1141 193 5 11305 12995
mp 1104 1118 12996
intro 12997
mp 272 12991 12998
mp 264 12989 12999
subst 12459 193 5 11305 13000
mp 12987 1118 13001
intro 13002
gen 13003
mp 196 12875 13004
intro 13005
dne 13006
mp 12969 1118 13007
intro 13008
spec 97 6 1118
subst 12389 0 1 12072 13010
mp 12969 1118 13011
intro 13012
mp 192 13009 13013
intro 13014
dne 13015
intro 13016
gen 13017
intro 13018
gen 13019
mp 12973 12983 13020
mp 207 12964 13021
intro 13022
= 193 0
imp 13024 89
= 6 193
imp 13026 89
all 13027
imp 13028 89
imp 13025 13029
imp 198 13030
all 13031
= 0 0
imp 13033 89
= 0 193
imp 13035 89
all 13036
imp 13037 89
imp 13034 13038
ind 198
mp 13033 1118 2618
intro 13041
dne 13042
intro 13043
mp 13039 13040 13044
= 193 193
spec 13027 1 1118
refl 193
law 13048
mp 13046 13047 13049
intro 13050
intro 13051
intro 13052
gen 13053
mp 13032 13045 13054
mp 199 13023 13055
intro 13056
mp 186 12860 1118
spec 110 1 1118
spec 109 5 13059
subst 839 5 1 1118 2439
mp 842 13060 13061
mp 204 13058 13062
mp 1117 1119 13063
intro 13064
intro 13065
gen 13066
gen 13067
mp 190 13057 13068
intro 13069
nz 1
law 13071
+ 5 193
= 13073 10507
+ 1 6
= 13075 10539
= 6 0
imp 13076 13077
+ 1 168
= 13079 13
= 168 5
imp 13080 13081
all 13082
spec 46 193 1118
spec 13083 0 13084
spec 13078 5 13085
+ 17 6
= 13087 1
= 1 10509
refl 10507
law 13090
subst 13089 10507 5 10513 13091
subst 10485 5 10507 13092 1118
+ 17 8091
= 13094 1
+ 17 216
= 13096 10495
spec 8182 51 8183
spec 13097 1 13098
subst 13095 9427 10482 10493 13099
= 13087 25
refl 13073
law 13102
subst 13101 193 216 10553 13103
subst 13088 9426 10482 13100 13104
subst 13088 10482 7 10528 13105
subst 13088 7 10507 13093 13106
mp 13074 13086 13107
mp 13024 13072 13108
mp 89 1118 13109
intro 13110
gen 13111
mp 179 1118 13112
intro 13113
dne 13114
intro 13115
gen 13116
mp 182 13070 13117
intro 13118
spec 12742 1 1118
+ 283 5
= 13121 193
= 1 135
refl 25
law 13124
subst 13123 25 5 1118 13125
subst 839 5 25 13126 2439
= 13121 1
+ 51 42
s 25
s 135
= 1 13131
= 13131 1
+ 42 51
+ 5 112
+ 13135 51
= 13136 1
+ 1 10486
spec 9428 17 9430
+ 1 10504
+ 5 8943
= 13141 8
refl 13140
law 13143
subst 13142 10504 10486 10917 13144
+ 13135 1
= 13146 8180
spec 22 17 7872
spec 13147 51 13148
subst 13137 13140 13138 13145 13149
subst 13137 13138 13129 13139 13150
s 42
= 1 13136
+ 42 0
s 13154
+ 13135 0
s 13156
= 13157 193
add0 42
law 13159
refl 13155
law 13161
subst 13158 13154 42 13160 13162
addS 42 0
law 13164
subst 13137 13155 13152 13163 13165
refl 13134
law 13167
subst 13153 13134 13152 13166 13168
= 13131 193
spec 5818 1 5819
refl 13130
law 13172
subst 13170 25 42 13171 13173
subst 13133 13152 13134 13169 13174
subst 13133 13134 13129 13151 13175
subst 13132 13130 13129 13176 13173
+ 8735 5
= 13178 1
+ 51 135
= 13180 216
refl 10495
law 13182
subst 13181 25 42 13171 13183
= 12912 12893
spec 9941 17 9942
spec 13185 1 13186
subst 13179 10495 13129 13184 13187
= 13121 13
refl 169
law 13190
subst 13189 168 10486 10932 13191
subst 13128 10494 13129 13188 13192
subst 13128 13129 13130 13177 13193
subst 13122 25 5 13127 13194
mp 170 13120 13195
intro 13196
mp 12744 1118 13197
intro 13198
gen 13199
mp 107 1118 13200
intro 13201
dne 13202
intro 13203
gen 13204
gen 13205
mp 176 13119 13206
intro 13207
spec 130 1 1118
+ 113 5
= 13210 18
= 8658 113
= 5627 112
imp 13212 13213
= 5504 8
= 5503 5
imp 13215 13216
all 13217
spec 40 113 1118
spec 13218 17 13219
spec 13214 5 13220
+ 5627 17
= 13222 1
+ 1 13135
+ 133 5
= 1 13225
= 13225 1
+ 17 127
+ 13228 5
= 13229 1
+ 5 5817
spec 32 112 8198
+ 17 5627
= 13233 25
refl 8180
law 13235
subst 13234 113 5817 12896 13236
+ 13228 1
+ 17 128
= 13238 13239
spec 7829 112 7830
spec 13240 1 13241
subst 13230 8180 13231 13237 13242
subst 13230 13231 13224 13232 13243
= 13225 13
spec 8329 5 8330
refl 159
law 13247
subst 13245 135 13135 13246 13248
subst 13227 13146 13224 13244 13249
subst 13226 159 13224 13250 13248
+ 5817 5
+ 5 127
+ 13253 17
= 13254 1
+ 1 135
+ 5 133
= 13257 8
refl 13256
law 13259
subst 13258 135 13135 13246 13260
+ 13253 1
= 13262 8350
spec 22 112 7872
spec 13263 5 13264
subst 13255 13256 13224 13261 13265
= 13222 42
refl 13210
law 13268
subst 13267 113 5817 12896 13269
subst 13223 13252 13224 13266 13270
subst 13223 13224 159 13251 13271
subst 13223 159 18 1118 13272
mp 13211 13221 13273
mp 114 13209 13274
intro 13275
mp 132 1118 13276
intro 13277
gen 13278
mp 162 1118 13279
intro 13280
dne 13281
intro 13282
gen 13283
gen 13284
gen 13285
mp 167 13208 13286
intro 13287
* 364 112
+ 13289 1
= 13290 146
imp 13291 89
all 13292
imp 13293 89
* 512 127
+ 13295 1
= 13296 13289
imp 13297 89
all 13298
imp 13299 89
+ 8566 8437
+ 13289 13301
= 13302 146
spec 13298 13301 1118
+ 8591 64
+ 13295 13305
= 13306 9084
= 1 7713
refl 475
law 13309
subst 13308 475 127 1118 13310
subst 773 127 475 13311 6675
* 7713 5
+ 8591 13313
+ 13295 13314
* 7713 1
= 13315 13316
= 1 5627
refl 113
law 13319
subst 13318 113 17 1118 13320
subst 891 17 113 13321 2644
= 13315 1
+ 8566 8706
+ 7753 13324
+ 64 13325
* 475 113
* 7713 5627
= 1 13328
= 13328 1
+ 5 364
* 13331 5817
+ 17 512
* 13333 13253
= 13334 1
+ 64 8566
+ 7753 8706
+ 13336 13337
+ 8590 8591
* 127 512
+ 7772 13340
+ 13339 13341
= 13342 1
+ 8566 13337
+ 64 13344
+ 8591 13341
+ 8590 13346
= 13347 8609
+ 8591 7799
+ 7772 9926
= 13349 13350
spec 10976 7753 10977
spec 13351 8706 13352
refl 13345
law 13354
subst 13348 13344 13325 13353 13355
+ 13339 1
+ 8590 9926
= 13357 13358
spec 8726 8566 8727
spec 13359 13337 13360
subst 13343 13345 13326 13356 13361
* 5 5817
* 364 5817
+ 13363 13364
* 17 13253
* 512 13253
+ 13366 13367
= 13368 1
+ 13336 13364
+ 13339 13367
= 13371 13357
= 13367 1
+ 8088 13289
+ 8410 13295
= 13375 1
+ 7753 13289
+ 7772 13295
= 13378 7799
spec 8417 112 8418
refl 13377
law 13381
subst 13379 13289 8706 13380 13382
+ 1 13295
= 13375 13384
refl 13374
law 13386
subst 13385 8088 7753 8419 13387
subst 13376 13377 13337 13383 13388
* 512 8
+ 8410 8416
= 13390 13391
* 519 8
* 519 5
+ 13394 11120
= 13393 13395
all 13396
spec 74 364 1118
spec 13397 1 13398
spec 13392 112 13399
subst 13373 13374 13337 13389 13400
refl 13370
law 13402
subst 13372 13364 13337 13401 13403
+ 1 13367
= 13368 13405
= 13366 1
+ 59 8566
+ 69 8591
= 13409 10796
refl 13408
law 13411
subst 13410 59 64 9986 13412
spec 7940 1 7941
spec 72 112 13414
subst 13407 13408 13336 13413 13415
refl 13365
law 13417
subst 13406 13363 13336 13416 13418
subst 13369 13370 13338 13404 13419
* 13333 1
+ 70 8416
= 13421 13422
* 135 1
+ 238 59
= 13424 13425
all 13426
spec 80 5 1118
spec 13427 364 13428
spec 13423 5817 13429
subst 13335 13365 13338 13420 13430
subst 13335 13338 13326 13362 13431
* 13331 113
* 13333 5627
= 13434 13421
refl 13433
law 13436
subst 13435 113 5817 12896 13437
* 1 5627
= 13328 13439
spec 8034 5 8035
refl 13327
law 13442
subst 13440 475 13331 13441 13443
subst 13330 13433 13332 13438 13444
subst 13330 13332 13326 13432 13445
subst 13329 13327 13326 13446 13443
+ 7753 8566
+ 64 13448
+ 8706 13449
+ 7772 8591
+ 8590 13451
+ 13340 13452
= 13453 1
+ 8706 13448
+ 64 13455
+ 13340 13451
+ 8590 13457
= 13458 8609
= 13457 1
+ 8706 8566
+ 7753 13461
+ 13340 8591
+ 7772 13463
= 13464 7799
+ 13340 1
+ 1 13340
= 13466 13467
spec 15 8706 1118
spec 13468 8566 13469
refl 13462
law 13471
subst 13465 13461 13324 13470 13472
+ 13340 7799
+ 7772 13466
= 13474 13475
* 364 519
+ 13477 8
+ 13477 1
+ 5 13479
= 13478 13480
all 13481
spec 34 8706 1118
spec 13482 7753 13483
spec 13476 8566 13484
subst 13460 13462 13325 13473 13485
refl 13456
law 13487
subst 13459 13455 13325 13486 13488
+ 13340 8609
+ 8590 13466
= 13490 13491
spec 13482 64 13483
spec 13492 13448 13493
subst 13454 13456 13326 13489 13494
* 475 1
+ 8566 13496
+ 8706 13497
+ 13340 13314
= 13499 13466
= 13314 1
+ 64 7753
+ 8566 13502
+ 8590 7772
+ 8591 13504
= 13505 1
+ 8566 7753
+ 64 13507
+ 8591 7772
+ 8590 13509
= 13510 8609
spec 10797 7753 10798
refl 13508
law 13513
subst 13511 13507 13448 13512 13514
+ 8591 8609
= 13516 13358
spec 10976 64 10977
spec 13517 7753 13518
subst 13506 13508 13449 13515 13519
= 13314 9926
= 13313 1
* 13331 1
* 13333 5
= 13524 1
+ 59 8088
+ 69 8410
= 13527 1
+ 64 8088
+ 8590 8410
= 13530 8609
refl 13529
law 13532
subst 13531 8088 7753 8419 13533
= 13527 8423
refl 13526
law 13536
subst 13535 59 64 9986 13537
subst 13528 13529 13502 13534 13538
spec 13423 1 13429
subst 13525 13526 13502 13539 13540
= 13313 64
refl 13496
law 13543
subst 13542 475 13331 13441 13544
subst 13522 13523 13502 13541 13545
refl 13497
law 13547
subst 13521 13496 13502 13546 13548
subst 13501 13503 13449 13520 13549
refl 13498
law 13551
subst 13500 13497 13449 13550 13552
+ 1 13314
= 13315 13554
+ 13289 13497
refl 13556
law 13557
subst 13555 13289 8706 13380 13558
subst 13323 13498 13450 13553 13559
subst 13323 13450 13326 13495 13560
subst 13323 13326 13327 13447 13561
subst 13317 113 17 13322 13562
subst 13307 475 127 13312 13563
mp 13303 13304 13564
intro 13565
mp 13300 1118 13566
intro 13567
gen 13568
mp 116 1118 13569
intro 13570
dne 13571
mp 13294 1118 13572
intro 13573
gen 13574
mp 131 1118 13575
intro 13576
dne 13577
intro 13578
intro 13579
gen 13580
gen 13581
gen 13582
gen 13583
mp 158 13288 13584
intro 13585
+ 364 112
+ 13587 1
= 13588 133
imp 13589 89
all 13590
imp 13591 89
+ 512 127
+ 13593 1
= 13594 13587
imp 13595 89
all 13596
imp 13597 89
+ 13587 8
= 13599 133
spec 13596 8 1118
+ 13593 18
= 13602 5817
+ 7713 1
= 13602 13604
= 13602 1
+ 112 364
+ 5 13607
+ 1 13608
+ 475 113
+ 7713 5627
= 1 13611
= 13611 1
+ 13331 5817
+ 13333 13253
= 13615 1
+ 1 13607
+ 5 13617
spec 32 13607 8198
+ 364 5817
+ 5 13620
+ 512 13253
+ 17 13622
= 13623 25
= 13622 1
+ 1 13587
+ 5 13593
= 13627 8
spec 8034 112 8035
refl 13626
law 13630
subst 13628 13587 13607 13629 13631
+ 512 8
+ 5 3036
= 13633 13634
+ 519 8
+ 5 3041
= 13636 13637
all 13638
spec 34 364 1118
spec 13639 1 13640
spec 13635 112 13641
subst 13625 13626 13617 13632 13642
refl 13621
law 13644
subst 13624 13620 13617 13643 13645
+ 13333 1
+ 17 3036
= 13647 13648
spec 7829 364 7830
spec 13649 5817 13650
subst 13616 13621 13618 13646 13651
subst 13616 13618 13609 13619 13652
+ 13331 113
+ 13333 5627
= 13655 13647
refl 13654
law 13657
subst 13656 113 5817 12896 13658
+ 1 5627
= 13611 13660
refl 13610
law 13662
subst 13661 475 13331 13441 13663
subst 13613 13654 13614 13659 13664
subst 13613 13614 13609 13653 13665
subst 13612 13610 13609 13666 13663
+ 13607 13
+ 127 512
+ 13669 7881
= 13670 1
+ 1 13331
+ 112 13672
+ 5 13333
+ 127 13674
= 13675 1
+ 112 13331
+ 1 13677
+ 127 13333
+ 5 13679
= 13680 8
+ 127 25
= 13682 13239
spec 8341 5 8342
spec 13683 364 13684
refl 13678
law 13686
subst 13681 13677 13608 13685 13687
spec 8351 13331 8352
subst 13676 13678 13609 13688 13689
+ 364 13
+ 112 13691
+ 512 7881
+ 127 13693
= 13694 128
= 13693 1
+ 1 475
+ 5 7713
= 13698 8
refl 13697
law 13700
subst 13699 475 13331 13441 13701
spec 13635 5 13641
subst 13696 13697 13672 13702 13703
refl 13692
law 13705
subst 13695 13691 13672 13704 13706
+ 13669 1
+ 127 3036
= 13708 13709
+ 475 1
= 13711 8338
all 13712
spec 23 112 1118
spec 13713 364 13714
spec 13710 13 13715
subst 13671 13692 13673 13707 13716
subst 13671 13673 13609 13690 13717
+ 13607 8
+ 13669 18
= 13720 13708
refl 13719
law 13722
subst 13721 8 13 8140 13723
+ 1 18
= 13602 13725
refl 13599
law 13727
subst 13726 13587 13607 13629 13728
subst 13606 13719 13668 13724 13729
subst 13606 13668 13609 13718 13730
subst 13606 13609 13610 13667 13731
subst 13605 113 17 13322 13732
subst 13603 475 127 13312 13733
mp 13600 13601 13734
intro 13735
mp 13598 1118 13736
intro 13737
gen 13738
mp 116 1118 13739
intro 13740
dne 13741
mp 13592 1118 13742
intro 13743
gen 13744
mp 131 1118 13745
intro 13746
dne 13747
intro 13748
intro 13749
gen 13750
gen 13751
gen 13752
gen 13753
mp 145 13586 13754
intro 13755
= 8349 17
spec 12656 8 1118
+ 364 18
= 13759 1
= 13759 13
= 1 5503
subst 13762 5627 112 1118 5634
subst 971 112 5627 13763 2673
+ 1 13253
+ 5503 5
= 1 13766
= 13766 1
+ 5814 5
= 13769 1
+ 5 6706
spec 32 127 8198
+ 17 475
= 13773 25
spec 8105 1 8106
refl 8350
law 13776
subst 13774 128 6706 13775 13777
+ 5814 1
+ 17 3501
= 13779 13780
spec 7829 127 7830
spec 13781 1 13782
subst 13770 8350 13771 13778 13783
subst 13770 13771 13765 13772 13784
= 13766 13
spec 8105 5 8106
refl 8658
law 13788
subst 13786 5627 13253 13787 13789
subst 13768 13262 13765 13785 13790
subst 13767 8658 13765 13791 13789
+ 127 13
+ 364 7881
= 13794 1
+ 5 5503
= 13796 8
refl 13660
law 13798
subst 13797 5627 13253 13787 13799
all 13635
spec 34 127 1118
spec 13801 1 13802
spec 8340 5 13803
subst 13795 13660 13765 13800 13804
= 13759 3501
refl 8349
law 13807
subst 13806 8 13 8140 13808
subst 13760 13793 13765 13805 13809
subst 13760 13765 8658 13792 13810
subst 13761 5627 112 13764 13811
subst 13760 113 17 13322 13812
mp 13757 13758 13813
intro 13814
mp 12658 1118 13815
intro 13816
gen 13817
mp 116 1118 13818
intro 13819
dne 13820
mp 7385 1118 13821
intro 13822
gen 13823
mp 116 1118 13824
intro 13825
dne 13826
intro 13827
intro 13828
gen 13829
gen 13830
gen 13831
mp 126 13756 13832
intro 13833
= 10507 1
spec 106 0 1118
= 10509 1
subst 13837 5 1 1118 10513
mp 13835 13836 13838
intro 13839
intro 13840
gen 13841
gen 13842
mp 111 13834 13843
intro 13844
= 10534 193
spec 100 51 1118
= 1 6
subst 13848 193 216 10553 13049
subst 10538 216 193 13849 10536
mp 13846 13847 13850
intro 13851
gen 13852
mp 103 13845 13853
intro 13854
spec 95 1 1118
spec 3 1 1118
mp 3 13856 13857
intro 13858
gen 13859
mp 98 13855 13860
intro 13861
= 10539 1
spec 90 0 1118
mp 13863 13864 10543
intro 13865
gen 13866
mp 93 13862 13867
intro 13868
* 69 193
* 5 193
* 17 13871
= 13870 13872
imp 84 13873
all 13874
* 59 0
* 1 0
* 5 13877
= 13876 13878
ind 84
* 69 0
= 13881 1
* 5 0
* 17 0
= 13884 70
= 1 13883
mul0 1
law 13887
refl 13877
law 13889
subst 13886 13877 0 13888 13890
refl 13883
law 13892
subst 13885 0 13877 13891 13893
= 1 13884
mul0 5
law 13896
subst 13895 13883 0 13897 13893
subst 2608 13883 13878 13894 13898
mul0 59
law 13900
subst 13882 0 13878 13899 13901
mp 13879 13880 13902
* 348 6
= 13904 1
+ 82 69
* 348 5
+ 13907 348
= 13908 1
+ 83 69
+ 11227 348
= 13911 1
+ 59 5
* 17 13913
+ 69 17
* 112 13915
= 13916 238
* 17 6
= 1 13918
mulS 5 1
law 13920
refl 13871
law 13922
subst 13919 13871 13913 13921 13923
refl 13914
law 13925
subst 13917 13913 13871 13924 13926
= 1 13916
+ 69 1
* 112 13929
+ 11227 238
= 13930 13931
spec 8794 59 8795
spec 13932 5 13933
subst 13928 13914 13910 13934 13926
subst 13912 13914 13872 13927 13935
= 13908 10291
refl 13906
law 13938
subst 13937 82 83 1118 13939
subst 13909 13910 13872 13936 13940
mulS 69 1
law 13942
subst 13905 13906 13872 13941 13943
intro 13944
gen 13945
mp 13875 13903 13946
gen 13947
gen 13948
mp 87 13869 13949
intro 13950
+ 112 17
* 13952 5
= 13953 1
* 1 18
* 5 13952
= 13956 1
+ 9894 64
+ 8566 8590
= 13959 1
+ 70 64
+ 148 8590
+ 148 1
= 13962 13963
spec 66 1 1118
spec 65 5 13965
refl 13961
law 13967
subst 13964 64 59 13966 13968
+ 1 8590
= 13959 13970
spec 65 17 13965
refl 13958
law 13973
subst 13971 9894 70 13972 13974
subst 13960 13961 77 13969 13975
* 5 113
+ 8566 59
= 13977 13978
spec 73 17 7977
spec 13979 5 13980
subst 13957 13958 77 13976 13981
* 13952 1
* 1 13952
= 13983 13984
spec 66 18 1118
spec 13985 1 13986
subst 13954 13955 77 13982 13987
gen 13988
gen 13989
gen 13990
mp 81 13951 13991
intro 13992
* 17 13073
* 17 193
+ 69 13995
= 13994 13996
imp 72 13997
all 13998
* 5 10539
+ 59 13883
= 14000 14001
ind 72
* 17 10507
= 14004 1
= 69 1
+ 59 0
+ 69 0
= 14008 13929
refl 14007
law 14010
subst 14009 0 13883 13898 14011
= 1 14008
add0 59
law 14014
subst 14013 14007 59 14015 14011
subst 14006 14007 14001 14012 14016
= 14004 70
refl 14000
law 14019
subst 14018 10539 1 10543 14020
subst 14005 59 14001 14017 14021
mp 14002 14003 14022
* 112 13087
= 14024 1
* 17 9
s 18
* 112 14027
= 14028 1
+ 68 17
* 112 18
+ 14031 112
= 14032 1
+ 71 17
+ 348 148
+ 14035 112
= 14036 1
+ 70 17
+ 69 14038
+ 148 112
+ 348 14040
+ 348 1
= 14041 14042
* 112 6
= 1 14044
mulS 17 1
law 14046
refl 13995
law 14048
subst 14045 13995 14038 14047 14049
refl 14039
law 14051
subst 14043 14038 13995 14050 14052
+ 14035 1
+ 348 13963
= 14054 14055
+ 8561 5
+ 14057 1
+ 8561 8
= 14058 14059
all 14060
spec 23 69 1118
spec 14061 70 14062
spec 14056 17 14063
subst 14037 14039 13996 14053 14064
= 14032 5817
refl 14030
law 14067
subst 14066 68 71 1118 14068
subst 14033 14034 13996 14065 14069
mulS 17 8
law 14071
subst 14029 14030 13996 14070 14072
= 14024 238
addS 5 1
law 14075
refl 13994
law 14077
subst 14074 13073 9 14076 14078
subst 14025 14026 13996 14073 14079
intro 14080
gen 14081
mp 13999 14023 14082
gen 14083
gen 14084
mp 75 13993 14085
intro 14086
= 13871 12092
imp 65 14088
all 14089
= 13877 48
ind 65
= 13883 1
* 0 5
= 1 14094
spec 49 1 1118
refl 48
law 14097
subst 14095 48 0 14096 14098
subst 14093 0 48 14099 13888
mp 14091 14092 14100
= 13918 1
= 13915 1
+ 64 5
* 6 17
= 1 14105
spec 62 1 1118
spec 61 5 14107
refl 12092
law 14109
subst 14106 12092 14104 14108 14110
= 13915 42
refl 13913
law 14113
subst 14112 59 64 1118 14114
subst 14103 14104 12092 14111 14115
subst 14102 13913 12092 14116 13921
intro 14117
gen 14118
mp 14090 14101 14119
gen 14120
mp 67 14087 14121
intro 14122
* 6 193
+ 13871 193
= 14124 14125
imp 61 14126
all 14127
+ 13877 0
= 12211 14129
ind 61
= 12215 1
+ 13883 0
= 1 14133
add0 13877
law 14135
refl 14129
law 14137
subst 14134 14129 13877 14136 14138
subst 2608 13877 14129 14139 13891
subst 14132 0 14129 14140 12219
mp 14130 14131 14141
* 168 6
= 14143 1
+ 10761 168
= 14145 1
+ 60 6
+ 69 5
+ 14148 168
= 14149 1
+ 60 5
s 14151
+ 14148 17
s 14153
= 14154 1
+ 13913 1
s 14156
+ 13915 5
s 14158
= 14159 1
+ 13913 193
+ 13915 6
= 14162 13075
refl 14161
law 14164
subst 14163 13913 13871 13924 14165
= 1 14162
addS 13913 1
law 14168
subst 14167 14161 14157 14169 14165
subst 14160 14161 14125 14166 14170
= 14154 193
+ 14148 1
+ 13929 5
= 14173 14174
+ 445 1
+ 14042 5
= 14176 14177
all 14178
spec 29 59 1118
spec 14179 1 14180
spec 14175 5 14181
refl 14152
law 14183
subst 14172 14151 14156 14182 14184
subst 14155 14157 14125 14171 14185
addS 60 5
law 14187
subst 14150 14152 14125 14186 14188
= 14145 13079
subst 14190 58 60 1118 12343
subst 14146 14147 14125 14189 14191
mulS 6 1
law 14193
subst 14144 12341 14125 14192 14194
intro 14195
gen 14196
mp 14128 14142 14197
gen 14198
mp 63 14123 14199
intro 14200
* 51 193
= 14202 193
imp 56 14203
all 14204
* 51 0
= 14206 0
ind 56
mul0 51
law 14209
mp 14207 14208 14210
* 51 6
= 14212 1
+ 55 51
+ 8399 51
= 14215 1
+ 55 0
s 14217
+ 8399 0
s 14219
= 14220 1
s 55
s 8399
= 14223 193
refl 14222
law 14225
subst 14224 55 1 1118 14226
= 14220 193
add0 55
law 14229
refl 14218
law 14231
subst 14228 14217 55 14230 14232
subst 14221 14222 193 14227 14233
addS 55 0
law 14235
subst 14216 14218 193 14234 14236
mulS 51 1
law 14238
subst 14213 14214 193 14237 14239
intro 14240
gen 14241
mp 14205 14211 14242
mp 57 14201 14243
intro 14244
= 7923 1
+ 13877 1
+ 13883 5
= 14248 1
= 14248 13
refl 14247
law 14251
subst 14250 13877 0 13888 14252
subst 14249 2 1 13857 14253
mulS 1 0
law 14255
subst 14246 14247 1 14254 14256
gen 14257
mp 54 14245 14258
intro 14259
* 0 193
= 14261 0
imp 49 14262
all 14263
* 0 0
= 14265 0
ind 49
mul0 0
law 14268
mp 14266 14267 14269
* 0 6
= 14271 1
+ 48 0
+ 14094 0
= 14274 1
add0 48
law 14276
subst 14275 48 0 1118 14277
mulS 0 1
law 14279
subst 14272 14273 0 14278 14280
intro 14281
gen 14282
mp 14264 14270 14283
mp 50 14260 14284
intro 14285
= 113 25
imp 14287 2026
= 128 8
imp 14289 2050
all 14290
spec 40 17 1118
spec 14291 5 14292
spec 14288 1 14293
= 135 1
= 13135 1
spec 14 5 10535
subst 14296 13 8 14297 1118
subst 14295 42 8 14298 13171
mp 36 14294 14299
intro 14300
gen 14301
gen 14302
gen 14303
mp 47 14286 14304
intro 14305
+ 17 193
= 14307 13073
imp 14308 37
imp 38 14309
all 14310
= 10507 10539
imp 14312 104
ind 38
subst 13837 10539 1 10543 1118
subst 1822 10507 1 14315 13092
intro 14316
mp 14313 14314 14317
= 13130 9
inj 25 8
law 14320
+ 112 6
= 14322 1
subst 14323 13073 9 14076 1118
= 1 14322
addS 17 1
law 14326
refl 14307
law 14328
subst 14325 14307 13130 14327 14329
subst 13133 14307 9 14324 14330
mp 14319 14321 14331
mp 36 1118 14332
intro 14333
intro 14334
gen 14335
mp 14311 14318 14336
gen 14337
gen 14338
mp 41 14306 14339
intro 14340
+ 112 18
= 14342 1
+ 13952 5
= 14344 1
+ 7881 1
+ 17 112
+ 14347 1
= 14348 8636
spec 7829 17 7830
spec 14349 1 14350
= 14344 13
spec 5818 5 5819
refl 19
law 14354
subst 14352 18 7881 14353 14355
subst 14345 14346 31 14351 14356
= 1 14344
+ 13952 1
= 14359 8635
spec 8660 5 8661
spec 14360 1 14361
subst 14358 19 20 14362 14355
subst 14343 19 31 14357 14363
gen 14364
gen 14365
gen 14366
mp 35 14341 14367
intro 14368
+ 17 13
+ 135 17
= 1 14371
spec 8660 1 8661
spec 7828 5 14373
refl 26
law 14375
subst 14372 26 14370 14374 14376
= 14342 113
refl 20
law 14379
subst 14378 8 13 8140 14380
subst 14343 14370 26 14377 14381
subst 14345 20 26 14382 14362
gen 14383
gen 14384
gen 14385
mp 30 14369 14386
intro 14387
+ 18 193
+ 17 13073
= 14389 14390
imp 21 14391
all 14392
+ 8 0
+ 5 10539
= 14394 14395
ind 21
+ 18 0
= 14398 1
= 18 25
= 1 10507
refl 10539
law 14402
subst 14401 10539 1 10543 14403
refl 8
law 14405
subst 14400 1 10539 14404 14406
add0 8
law 14408
subst 14399 8 14395 14407 14409
mp 14396 14397 14410
+ 13952 6
= 14412 1
s 19
s 14344
= 14415 1
s 20
s 14342
= 14418 1
+ 17 9
+ 112 14027
= 14421 113
= 1 13087
subst 14423 13073 9 14076 13103
refl 14420
law 14425
subst 14422 9 13073 14424 14426
= 1 14421
addS 17 8
law 14429
subst 14428 14420 14417 14430 14426
subst 14419 14420 14390 14427 14431
= 14415 193
refl 14414
law 14434
subst 14433 19 20 1118 14435
subst 14416 14417 14390 14432 14436
addS 18 1
law 14438
subst 14413 14414 14390 14437 14439
intro 14440
gen 14441
mp 14393 14411 14442
gen 14443
gen 14444
mp 24 14388 14445
intro 14446
= 13073 10477
imp 14 14448
all 14449
= 10539 2
ind 14
+ 0 5
= 1 14453
refl 2
law 14455
subst 14454 2 1 13857 14456
subst 13835 1 2 14457 10543
mp 14451 14452 14458
= 14027 1
s 13
= 1 10480
spec 11 1 1118
spec 10 5 14463
subst 14462 10477 14461 14464 10555
= 14027 193
refl 9
law 14467
subst 14466 8 13 1118 14468
subst 14460 14461 10477 14465 14469
subst 13088 9 10477 14470 14076
intro 14471
gen 14472
mp 14450 14459 14473
gen 14474
mp 16 14447 14475
intro 14476
+ 6 193
s 13073
= 14478 14479
imp 10 14480
all 14481
+ 193 0
= 14483 10540
ind 10
+ 6 0
= 14486 1
subst 13026 1 10539 14404 13049
add0 193
law 14489
subst 14487 193 10540 14488 14490
mp 14484 14485 14491
+ 168 6
= 14493 1
s 7
s 10483
= 14496 1
s 9
s 14027
= 14499 193
refl 14498
law 14501
subst 14500 9 13073 14424 14502
= 14496 193
refl 14495
law 14505
subst 14504 7 9 1118 14506
subst 14497 14498 14479 14503 14507
addS 6 1
law 14509
subst 14494 14495 14479 14508 14510
intro 14511
gen 14512
mp 14482 14492 14513
gen 14514
mp 12 14477 14515
intro 14516
+ 0 193
= 14518 193
imp 3 14519
all 14520
+ 0 0
= 14522 0
ind 3
add0 0
law 14525
mp 14523 14524 14526
+ 0 6
= 14528 1
s 2
s 14453
= 14531 193
refl 14530
law 14533
subst 14532 2 1 1118 14534
addS 0 1
law 14536
subst 14529 14530 193 14535 14537
intro 14538
gen 14539
mp 14521 14527 14540
mp 4 14517 14541"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n3 = n4)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3))))))))))))) :=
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
