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
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n4
= 12 30
imp 31 6
all 32
imp 33 6
imp 29 34
imp 9 35
all 36
all 37
v n3
s 39
+ 40 2
= 41 13
imp 42 6
all 43
imp 44 6
= 3 13
imp 46 6
all 47
imp 48 6
* 40 20
s 50
= 12 51
imp 52 6
all 53
imp 54 6
v n8
* 2 51
+ 57 10
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 1 20
s 66
= 12 67
imp 68 6
all 69
imp 70 6
* 2 67
+ 72 10
= 56 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 71 78
imp 79 6
= 0 10
imp 80 81
imp 65 82
imp 49 83
imp 45 84
all 85
all 86
all 87
= 12 0
imp 89 6
all 90
imp 91 6
* 11 4
s 93
= 3 94
imp 95 6
all 96
imp 97 6
* 2 94
+ 99 0
= 13 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 34 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
= 41 0
imp 115 6
all 116
imp 117 6
imp 114 118
imp 92 119
imp 88 120
imp 38 121
all 122
all 123
all 124
all 125
all 126"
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
* 563 5
s 1079
= 665 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
= 169 519
imp 1094 89
all 1095
imp 1096 89
imp 732 325
imp 1097 1098
all 1099
all 1100
imp 1101 89
imp 1093 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
* 925 5
s 1110
= 665 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 112
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
= 169 690
imp 1125 89
all 1126
imp 1127 89
imp 948 325
imp 1128 1129
all 1130
all 1131
imp 1132 89
imp 1124 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
* 168 798
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
v n11
* 1 1143
+ 1149 5
= 1148 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1147 1155
imp 1156 89
imp 1157 325
imp 683 1158
all 1159
all 1160
imp 1161 89
imp 679 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
all 1170
v n12
= 1172 692
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 689 1177
imp 1178 89
imp 1179 325
imp 683 1180
all 1181
all 1182
imp 1183 89
imp 679 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
all 1192
all 1193
hyp
spec 715 127 1195
spec 1194 112 1196
spec 1171 17 1197
spec 1141 1 1198
= 562 112
imp 1200 89
all 1201
imp 1202 89
+ 563 1
= 1204 127
imp 1205 89
all 1206
imp 1207 89
s 690
= 665 1209
imp 1210 89
all 1211
imp 1212 89
= 169 1209
imp 1214 89
all 1215
imp 1216 89
imp 1217 1026
imp 1213 1218
all 1219
all 1220
all 1221
s 519
= 169 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 1069
all 1228
all 1229
= 364 318
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 307 1235
imp 1236 89
= 7 519
imp 1238 89
all 1239
imp 1240 89
imp 1237 1241
imp 1217 1242
all 1243
all 1244
s 723
= 665 1246
imp 1247 89
all 1248
imp 1249 89
= 169 1246
imp 1251 89
all 1252
imp 1253 89
= 512 617
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 616 1259
imp 1260 89
= 512 643
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 641 1266
imp 1267 89
imp 1268 37
imp 1261 1269
imp 1254 1270
imp 1250 1271
all 1272
all 1273
all 1274
+ 925 1
= 1276 364
imp 1277 89
all 1278
imp 1279 89
imp 1275 1280
imp 1245 1281
= 7 690
imp 1283 89
all 1284
imp 1285 89
imp 325 1286
imp 1254 1287
all 1288
all 1289
s 798
= 665 1291
imp 1292 89
all 1293
imp 1294 89
= 169 1291
imp 1296 89
all 1297
imp 1298 89
imp 1299 1026
imp 1295 1300
all 1301
all 1302
all 1303
+ 1223 1
= 1305 512
imp 1306 89
all 1307
imp 1308 89
imp 1304 1309
imp 1290 1310
all 1311
spec 1077 112 1195
spec 1039 561 1313
spec 1312 5 1314
spec 1282 1 1315
imp 809 89
= 665 690
imp 1318 89
all 1319
imp 1320 89
imp 807 1241
imp 1321 1322
= 169 723
imp 1324 89
all 1325
imp 1326 89
imp 1157 1286
imp 1327 1328
all 1329
spec 1330 5 1195
spec 1323 1 1331
mp 1097 1332 1195
= 7 381
imp 1334 89
all 1335
imp 1336 89
* 1 381
+ 1338 5
= 512 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1157 1346
imp 1327 1347
all 1348
all 1349
= 169 798
imp 1351 89
all 1352
imp 1353 89
* 168 1148
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 1172 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 528
imp 1354 1370
all 1371
all 1372
imp 624 807
imp 1321 1374
imp 1373 1375
= 169 1148
imp 1377 89
all 1378
imp 1379 89
* 168 1172
s 1381
= 7 1382
imp 1383 89
all 1384
imp 1385 89
v n13
* 1 1382
+ 1388 5
= 1387 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1386 1394
imp 1395 89
imp 1396 699
imp 1380 1397
all 1398
all 1399
imp 1346 1157
imp 1327 1401
imp 1400 1402
all 1403
* 168 1387
s 1405
= 7 1406
imp 1407 89
all 1408
imp 1409 89
v n14
* 1 1406
+ 1412 5
= 1411 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1410 1418
imp 1419 89
imp 1420 732
imp 511 1421
all 1422
all 1423
imp 528 1369
imp 740 1425
imp 1424 1426
all 1427
all 1428
* 168 1411
s 1430
= 7 1431
imp 1432 89
all 1433
imp 1434 89
v n15
* 1 1431
+ 1437 5
= 1436 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1435 1443
imp 1444 89
= 798 521
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 518 1450
imp 1451 89
imp 1445 1452
imp 511 1453
all 1454
all 1455
= 690 643
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 641 1461
imp 1462 89
imp 1463 1396
imp 740 1464
imp 1456 1465
all 1466
all 1467
all 1468
* 168 1436
s 1470
= 7 1471
imp 1472 89
all 1473
imp 1474 89
v n16
* 1 1471
+ 1477 5
= 1476 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1475 1483
imp 1484 89
imp 1485 528
imp 511 1486
all 1487
all 1488
imp 747 1420
imp 740 1490
imp 1489 1491
all 1492
all 1493
all 1494
all 1495
v n17
= 1497 725
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 722 1502
imp 1503 89
imp 1504 528
imp 511 1505
all 1506
all 1507
= 1436 521
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 518 1513
imp 1514 89
imp 747 1515
imp 740 1516
imp 1508 1517
all 1518
all 1519
all 1520
all 1521
all 1522
spec 756 690 1195
spec 1523 519 1524
spec 1496 112 1525
spec 1469 17 1526
spec 1429 512 1527
spec 1404 5 1528
spec 1376 1 1529
mp 1350 1530 1195
mp 1097 1531 1195
mp 325 1532 1195
mp 732 1333 1533
intro 1534
= 25 519
imp 1536 89
all 1537
imp 1538 89
= 17 1
imp 1540 89
= 665 5
imp 1542 89
all 1543
imp 1544 89
imp 1541 1545
imp 121 1546
spec 210 5 1195
spec 1547 512 1548
= 665 6
imp 1550 89
all 1551
imp 1552 89
imp 1553 121
spec 252 5 1195
spec 1554 512 1555
mp 1227 1556 1195
mp 1539 1549 1557
mp 1317 1558 1195
mp 1097 1535 1559
mp 1068 1195 1560
intro 1561
* 1223 112
s 1563
= 1204 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 364
= 127 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
= 7 1564
imp 1578 89
all 1579
imp 1580 89
+ 1569 5
= 127 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
* 1209 127
s 1590
= 169 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 17
= 364 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
= 7 1591
imp 1605 89
all 1606
imp 1607 89
+ 1596 5
= 364 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 104
imp 1604 1617
* 1246 364
s 1619
= 169 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 17
= 512 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
= 7 1620
imp 1634 89
all 1635
imp 1636 89
+ 1625 5
= 512 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 104
imp 1633 1646
all 1647
= 169 957
imp 1649 89
all 1650
imp 1651 89
+ 962 17
= 519 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 970 104
imp 1660 1661
all 1662
all 1663
= 690 462
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 460 1669
imp 1670 89
= 690 617
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 616 1676
imp 1677 89
imp 1678 104
imp 1671 1679
all 1680
all 1681
all 1682
spec 630 112 1195
spec 1683 17 1684
spec 1664 512 1685
spec 1648 1 1686
spec 1618 127 1687
= 169 425
imp 1689 89
all 1690
imp 1691 89
* 1 425
+ 1693 17
= 364 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
subst 1701 5 512 1195 1195
mp 1589 1688 1702
mp 1577 1703 1195
refl 1
law 1705
subst 842 1 127 1704 1706
subst 1241 127 1 1707 1195
mp 1068 1195 1708
intro 1709
mp 1317 1562 1710
intro 1711
dne 1712
intro 1713
intro 1714
gen 1715
gen 1716
mp 1230 1316 1717
= 17 519
imp 1719 89
= 5 519
imp 1721 89
= 562 723
imp 1723 89
all 1724
imp 1725 89
= 665 723
imp 1727 89
all 1728
imp 1729 89
* 561 798
s 1731
= 7 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 5
= 1148 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
* 283 798
s 1746
= 7 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 5
= 1148 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
= 112 17
imp 1760 1761
imp 1745 1762
imp 1730 1763
imp 1726 1764
= 1204 798
imp 1766 89
all 1767
imp 1768 89
* 563 1148
s 1770
= 7 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 5
= 1172 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
= 127 5
imp 1369 1785
imp 1784 1786
imp 1354 1787
imp 1769 1788
all 1789
= 665 1148
imp 1791 89
all 1792
imp 1793 89
* 283 1172
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 1387 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1396 37
imp 1809 1810
imp 1380 1811
imp 1794 1812
all 1813
all 1814
spec 1815 17 1195
spec 1790 5 1816
spec 1765 1 1817
mp 1321 1818 1195
mp 1128 1819 1195
* 561 364
s 1821
= 7 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 5
= 512 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 1745
imp 1726 1836
imp 1400 1837
= 169 1172
imp 1839 89
all 1840
imp 1841 89
imp 1842 1421
all 1843
all 1844
imp 1354 1425
imp 1845 1846
all 1847
imp 1445 948
imp 511 1849
all 1850
all 1851
imp 699 1396
imp 740 1853
imp 1852 1854
all 1855
all 1856
= 1148 521
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 518 1862
imp 1863 89
imp 1485 1864
imp 511 1865
all 1866
all 1867
= 723 643
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 641 1873
imp 1874 89
imp 1875 1420
imp 740 1876
imp 1868 1877
all 1878
all 1879
all 1880
* 168 1476
s 1882
= 7 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 5
= 1497 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 528
imp 511 1897
all 1898
all 1899
imp 747 1445
imp 740 1901
imp 1900 1902
all 1903
all 1904
all 1905
all 1906
v n18
= 1908 725
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 722 1913
imp 1914 89
imp 1915 528
imp 511 1916
all 1917
all 1918
= 1476 521
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 518 1924
imp 1925 89
imp 747 1926
imp 740 1927
imp 1919 1928
all 1929
all 1930
all 1931
all 1932
all 1933
spec 756 723 1195
spec 1934 690 1935
spec 1907 127 1936
spec 1881 112 1937
spec 1857 519 1938
spec 1848 17 1939
spec 1838 1 1940
mp 1373 1941 1195
mp 1321 1942 1195
mp 624 1943 1195
mp 807 1820 1944
= 7 384
imp 1946 89
all 1947
imp 1948 89
* 1 384
+ 1950 5
= 512 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 1760
imp 1730 1959
imp 1400 1960
spec 1848 5 1939
spec 1961 1 1962
mp 1373 1963 1195
mp 1128 1964 1195
mp 747 1965 1195
mp 948 1945 1966
intro 1967
= 25 690
imp 1969 89
all 1970
imp 1971 89
spec 1547 519 1548
spec 1554 519 1555
mp 1217 1974 1195
mp 1972 1973 1975
mp 1722 1976 1195
mp 1128 1968 1977
mp 37 1195 1978
intro 1979
* 6 798
s 1981
= 1305 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 519
= 1148 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1020 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 1276 793
imp 2002 89
all 2003
imp 2004 89
+ 799 512
= 798 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2005 2011
imp 2012 89
imp 2013 89
imp 1321 2014
imp 2015 89
spec 1999 17 1195
mp 1321 1195 1195
= 1276 1591
imp 2019 89
all 2020
imp 2021 89
+ 1596 512
= 364 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
* 1291 512
s 2031
= 169 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 17
= 519 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
= 7 2032
imp 2046 89
all 2047
imp 2048 89
+ 2037 5
= 519 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 104
imp 2045 2058
all 2059
= 169 759
imp 2061 89
all 2062
imp 2063 89
+ 764 17
= 690 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 772 104
imp 2072 2073
all 2074
all 2075
= 723 462
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 460 2081
imp 2082 89
= 723 617
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 616 2088
imp 2089 89
imp 2090 104
imp 2083 2091
all 2092
all 2093
all 2094
spec 630 127 1195
spec 2095 112 2096
spec 2076 519 2097
spec 2060 1 2098
spec 1647 364 2099
* 6 364
s 2101
= 169 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 17
= 512 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
subst 2115 5 519 1195 1195
mp 1616 2100 2116
mp 2030 2117 1195
subst 1745 1 364 2118 1944
mp 2013 2018 2119
intro 2120
mp 2016 2017 2121
intro 2122
mp 2001 1195 2123
intro 2124
dne 2125
mp 37 1195 2126
intro 2127
mp 1722 1980 2128
intro 2129
dne 2130
intro 2131
= 113 690
imp 2133 89
all 2134
imp 2135 89
= 112 1
imp 2137 89
= 562 5
imp 2139 89
all 2140
imp 2141 89
imp 2138 2142
imp 635 2143
spec 210 17 1195
spec 2144 519 2145
= 562 6
imp 2147 89
all 2148
imp 2149 89
imp 2150 635
spec 252 17 1195
spec 2151 519 2152
mp 1213 2153 1195
mp 2136 2146 2154
mp 1720 2155 1195
mp 1321 2132 2156
mp 37 1195 2157
intro 2158
= 1276 935
imp 2160 89
all 2161
imp 2162 89
+ 940 512
= 798 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2163 2169
imp 2170 89
imp 2171 89
imp 1128 2172
imp 2173 89
spec 1999 5 1195
mp 1128 1195 1195
subst 2115 17 519 1195 1195
mp 1616 2100 2177
mp 2030 2178 1195
subst 1760 1 364 2179 1966
mp 2171 2176 2180
intro 2181
mp 2174 2175 2182
intro 2183
mp 2001 1195 2184
intro 2185
dne 2186
intro 2187
mp 1128 2188 1977
mp 37 1195 2189
intro 2190
refl 5
law 2192
subst 839 5 519 1195 2193
subst 2137 519 5 2194 1195
mp 37 1195 2195
intro 2196
mp 1722 2191 2197
intro 2198
dne 2199
mp 37 1195 2200
intro 2201
mp 1720 2159 2202
intro 2203
dne 2204
intro 2205
intro 2206
intro 2207
intro 2208
gen 2209
gen 2210
gen 2211
mp 1222 1718 2212
intro 2213
mp 1101 1195 1195
intro 2215
intro 2216
mp 1103 1195 2217
intro 2218
dne 2219
mp 1101 2214 2220
intro 2221
mp 1093 1195 1195
intro 2223
intro 2224
mp 1103 1195 2225
intro 2226
dne 2227
mp 1093 2222 2228
intro 2229
mp 1104 2230 1195
mp 1208 1195 2231
intro 2232
gen 2233
mp 1106 1195 2234
intro 2235
dne 2236
mp 1203 1195 2237
intro 2238
gen 2239
mp 1109 1199 2240
intro 2241
dne 2242
intro 2243
intro 2244
intro 2245
intro 2246
gen 2247
gen 2248
gen 2249
gen 2250
gen 2251
intro 2252
imp 511 1045
all 2254
all 2255
= 113 561
imp 2257 89
all 2258
imp 2259 89
imp 1031 2260
imp 2256 2261
all 2262
all 2263
all 2264
imp 1077 2265
all 2266
= 7 0
imp 2268 89
all 2269
imp 2270 89
imp 325 2271
imp 511 2272
all 2273
all 2274
= 113 0
imp 2276 89
all 2277
imp 2278 89
imp 1031 2279
imp 2275 2280
all 2281
all 2282
all 2283
ind 1077
= 17 0
imp 2286 89
* 51 17
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 112 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 89
all 2303
imp 1237 89
all 2305
imp 2306 89
all 2307
spec 335 5 1195
spec 2308 1 2309
spec 333 0 2310
= 128 0
imp 2312 89
all 2313
imp 2314 89
spec 181 1 1195
= 169 0
imp 2317 89
all 2318
imp 2319 89
imp 97 186
imp 2320 2321
= 665 17
imp 2323 89
all 2324
imp 2325 89
imp 108 1545
imp 2326 2327
all 2328
spec 125 193 1195
spec 2329 0 2330
spec 2322 1 2331
= 216 364
imp 2333 89
all 2334
imp 2335 89
* 51 112
s 2337
= 7 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 5
= 127 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 2271
imp 2336 2352
imp 747 2271
imp 683 2354
all 2355
spec 2356 0 1195
spec 2353 1 2357
= 0 112
imp 2359 89
= 2 127
imp 2361 89
all 2362
imp 2363 89
= 0 1
imp 2365 89
imp 2366 229
imp 97 2367
spec 210 0 1195
spec 2368 112 2369
spec 97 112 1195
mp 2364 2370 2371
= 112 0
refl 0
law 2374
subst 191 0 112 1195 2375
mp 2373 1195 2376
intro 2377
mp 2360 2372 2378
mp 359 2358 2379
mp 2302 2380 1195
mp 2271 2332 2381
spec 97 1 1195
mp 97 2382 2383
mp 180 2316 2384
intro 2385
dne 2386
mp 2315 1195 2387
intro 2388
gen 2389
mp 2304 2311 2390
intro 2391
dne 2392
mp 2279 1195 2393
intro 2394
= 8 0
imp 2396 89
all 2397
imp 2398 89
refl 17
law 2400
subst 891 17 0 1195 2401
spec 97 0 1195
subst 2399 0 17 2402 2403
mp 2279 1195 2404
intro 2405
mp 2287 2395 2406
intro 2407
dne 2408
intro 2409
intro 2410
gen 2411
gen 2412
gen 2413
mp 2284 2285 2414
= 112 193
imp 2416 89
all 2417
spec 198 17 1195
mp 2287 2419 1195
= 128 563
imp 2421 89
all 2422
imp 2423 89
= 8 925
imp 2425 89
all 2426
imp 2427 89
refl 112
law 2429
subst 971 112 193 1195 2430
= 169 561
imp 2432 89
all 2433
imp 2434 89
imp 1346 37
imp 1958 2436
imp 2435 2437
imp 1057 2438
all 2439
all 2440
all 2441
= 7 1223
imp 2443 89
all 2444
imp 2445 89
imp 747 2446
imp 586 2447
all 2448
all 2449
= 7 798
imp 2451 89
all 2452
imp 2453 89
imp 325 2454
imp 511 2455
all 2456
all 2457
imp 1031 2136
imp 2458 2459
all 2460
all 2461
all 2462
= 7 1148
imp 2464 89
all 2465
imp 2466 89
imp 325 2467
imp 511 2468
all 2469
all 2470
= 113 723
imp 2472 89
all 2473
imp 2474 89
imp 1031 2475
imp 2471 2476
all 2477
all 2478
all 2479
= 512 318
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 307 2485
imp 2486 89
= 7 1209
imp 2488 89
all 2489
imp 2490 89
imp 2487 2491
imp 2435 2492
all 2493
all 2494
= 665 563
imp 2496 89
all 2497
imp 2498 89
= 519 617
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 616 2504
imp 2505 89
= 519 643
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 641 2511
imp 2512 89
imp 2513 37
imp 2506 2514
imp 916 2515
imp 2499 2516
all 2517
all 2518
all 2519
imp 2520 933
imp 2495 2521
imp 2480 2522
= 7 1172
imp 2524 89
all 2525
imp 2526 89
imp 325 2527
imp 511 2528
all 2529
all 2530
= 113 798
imp 2532 89
all 2533
imp 2534 89
imp 1031 2535
imp 2531 2536
all 2537
all 2538
all 2539
= 7 1246
imp 2541 89
all 2542
imp 2543 89
imp 325 2544
imp 916 2545
all 2546
all 2547
= 665 1223
imp 2549 89
all 2550
imp 2551 89
imp 1053 2552
imp 2548 2553
imp 2540 2554
all 2555
= 7 1387
imp 2557 89
all 2558
imp 2559 89
imp 325 2560
imp 511 2561
all 2562
all 2563
= 113 1148
imp 2565 89
all 2566
imp 2567 89
imp 1031 2568
imp 2564 2569
all 2570
all 2571
all 2572
= 7 1291
imp 2574 89
all 2575
imp 2576 89
imp 325 2577
imp 916 2578
all 2579
all 2580
imp 1053 1213
imp 2581 2582
imp 2573 2583
all 2584
all 2585
spec 1063 127 1195
spec 2586 1 2587
spec 2556 17 2588
spec 2523 5 2589
mp 2463 2590 1195
imp 1346 2491
imp 740 2592
all 2593
all 2594
subst 2595 112 193 1195 1195
mp 2450 2591 2596
= 665 127
imp 2598 89
all 2599
imp 2600 89
= 169 127
imp 2602 89
all 2603
imp 2604 89
imp 528 37
imp 970 2606
imp 2605 2607
imp 2601 2608
all 2609
all 2610
all 2611
subst 2612 112 193 1195 1195
mp 2442 2597 2613
subst 2428 193 112 2431 2614
mp 2424 1195 2615
intro 2616
gen 2617
mp 2418 2420 2618
intro 2619
dne 2620
mp 2260 1195 2621
intro 2622
= 8 563
imp 2624 89
all 2625
imp 2626 89
spec 97 283 1195
subst 2627 0 17 2402 2628
mp 2260 1195 2629
intro 2630
mp 2287 2623 2631
intro 2632
dne 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
intro 2639
gen 2640
mp 2267 2415 2641
mp 1078 2253 2642
intro 2643
* 561 17
s 2645
= 7 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 5
= 112 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
imp 2659 89
all 2660
spec 333 17 2310
= 1 723
= 5 364
imp 2663 2664
imp 2663 89
imp 2666 104
imp 2667 89
imp 2665 2668
imp 2669 89
imp 2670 89
imp 772 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 325 2676
imp 1128 2677
all 2678
all 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
* 283 690
s 2686
= 7 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 5
= 723 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
= 1 798
imp 2701 809
imp 2701 89
imp 2703 104
imp 2704 89
imp 2702 2705
imp 2706 89
imp 2707 89
imp 2700 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 325 2713
imp 511 2714
all 2715
all 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
= 1 1148
imp 2724 809
imp 2724 89
imp 2726 104
imp 2727 89
imp 2725 2728
imp 2729 89
imp 2730 89
imp 807 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 325 2736
imp 511 2737
all 2738
all 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
all 2746
imp 1760 816
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 325 2752
imp 511 2753
all 2754
all 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
all 2762
all 2763
= 1172 800
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 797 2769
imp 2770 89
imp 2771 816
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 325 2776
imp 511 2777
all 2778
all 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
all 2786
all 2787
all 2788
spec 857 17 1195
spec 2789 5 2790
spec 2764 127 2791
spec 2747 1 2792
spec 2723 112 2793
= 1204 925
imp 2795 89
all 2796
imp 2797 89
= 1276 1223
imp 2799 89
all 2800
imp 2801 89
imp 1128 1021
all 2803
all 2804
imp 1327 1026
imp 1730 2806
all 2807
all 2808
all 2809
imp 2810 89
imp 2805 2811
imp 2812 89
+ 512 1
= 2814 519
imp 2815 89
all 2816
imp 2817 89
+ 519 1
= 2819 5
imp 2820 89
all 2821
imp 2822 89
= 1305 6
imp 2824 89
all 2825
imp 2826 89
imp 2823 2827
spec 175 364 1195
spec 2828 512 2829
imp 1237 2454
imp 1327 2831
all 2832
all 2833
= 665 798
imp 2835 89
all 2836
imp 2837 89
imp 1354 1270
imp 2838 2839
all 2840
all 2841
all 2842
= 2819 690
imp 2844 89
all 2845
imp 2846 89
imp 2843 2847
imp 2834 2848
imp 1354 2468
all 2850
all 2851
imp 1380 1026
imp 1794 2853
all 2854
all 2855
all 2856
+ 690 1
= 2858 723
imp 2859 89
all 2860
imp 2861 89
imp 2857 2862
imp 2852 2863
all 2864
spec 2539 364 1195
spec 2865 5 2866
spec 2849 1 2867
mp 2805 2868 1195
mp 2810 2869 1195
mp 2818 2830 2870
intro 2871
mp 2810 1195 1195
intro 2873
intro 2874
mp 2812 1195 2875
intro 2876
dne 2877
mp 2810 2872 2878
intro 2879
mp 2805 1195 1195
intro 2881
intro 2882
mp 2812 1195 2883
intro 2884
dne 2885
mp 2805 2880 2886
intro 2887
* 925 127
s 2889
= 665 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 112
= 364 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 1254 997
imp 1250 2904
all 2905
all 2906
all 2907
imp 528 2544
imp 1217 2909
all 2910
all 2911
imp 699 2577
imp 1254 2913
all 2914
all 2915
imp 732 37
imp 2700 2917
imp 1299 2918
imp 1295 2919
all 2920
all 2921
all 2922
* 1223 364
s 2924
= 7 2925
imp 2926 89
all 2927
imp 2928 89
* 1 2925
+ 2930 5
= 512 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2929 2936
imp 2937 89
imp 2701 869
imp 2939 2705
imp 2940 89
imp 2941 89
imp 2700 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 747 2947
imp 1327 2948
all 2949
all 2950
imp 747 2454
imp 1327 2952
all 2953
all 2954
imp 1354 2437
imp 2838 2956
all 2957
all 2958
all 2959
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2951 2963
imp 2938 2964
imp 2923 2965
imp 2916 2966
imp 1299 921
all 2968
all 2969
s 1148
= 665 2971
imp 2972 89
all 2973
imp 2974 89
= 169 2971
imp 2976 89
all 2977
imp 2978 89
imp 2979 950
imp 2975 2980
all 2981
all 2982
all 2983
* 1209 512
s 2985
= 7 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 5
= 519 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 1346 983
imp 1354 3000
all 3001
all 3002
imp 1346 879
imp 1354 3004
all 3005
all 3006
imp 1380 2607
imp 1794 3008
all 3009
all 3010
all 3011
imp 3012 89
imp 3007 3013
imp 3014 89
imp 3003 3015
imp 2999 3016
imp 2984 3017
imp 2970 3018
all 3019
imp 948 920
imp 916 3021
all 3022
all 3023
imp 1157 37
imp 1760 3025
imp 933 3026
imp 929 3027
all 3028
all 3029
all 3030
imp 1760 978
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 528 3036
imp 511 3037
all 3038
all 3039
imp 3040 1005
imp 772 3041
imp 3031 3042
imp 3024 3043
all 3044
all 3045
imp 1157 920
imp 916 3047
all 3048
all 3049
* 283 1148
s 3051
= 7 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 5
= 1172 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 1369 37
imp 3065 3066
imp 933 3067
imp 929 3068
all 3069
all 3070
all 3071
= 690 521
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 518 3077
imp 3078 89
imp 3065 978
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3079 3084
imp 511 3085
all 3086
all 3087
imp 3079 879
imp 511 3089
all 3090
all 3091
= 723 765
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 763 3097
imp 3098 89
= 723 692
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 689 3104
imp 3105 89
imp 3106 37
imp 3099 3107
imp 683 3108
imp 995 3109
all 3110
all 3111
all 3112
imp 3113 89
imp 3092 3114
imp 3115 89
imp 3088 3116
imp 2700 3117
imp 3072 3118
imp 3050 3119
all 3120
all 3121
all 3122
imp 1369 920
imp 916 3124
all 3125
all 3126
imp 933 1811
imp 929 3128
all 3129
all 3130
all 3131
imp 1809 978
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 528 3137
imp 511 3138
all 3139
all 3140
imp 3141 1005
imp 807 3142
imp 3132 3143
imp 3127 3144
all 3145
all 3146
all 3147
all 3148
= 1387 725
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 722 3154
imp 3155 89
imp 3156 920
imp 916 3157
all 3158
all 3159
= 1411 800
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 797 3165
imp 3166 89
= 1411 941
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 939 3172
imp 3173 89
imp 3174 37
imp 3167 3175
imp 933 3176
imp 929 3177
all 3178
all 3179
all 3180
= 1148 963
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 961 3186
imp 3187 89
imp 3167 978
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 528 3193
imp 511 3194
all 3195
all 3196
imp 3197 1005
imp 3188 3198
imp 3181 3199
imp 3160 3200
all 3201
all 3202
all 3203
all 3204
all 3205
spec 1015 127 1195
spec 3206 112 3207
spec 3149 5 3208
spec 3123 1 3209
spec 3046 364 3210
spec 3020 512 3211
spec 2967 17 3212
mp 2912 3213 1195
mp 2908 3214 1195
mp 2903 3215 1195
mp 2680 3216 1195
mp 2813 2888 3217
mp 2802 1195 3218
intro 3219
gen 3220
mp 2682 1195 3221
intro 3222
dne 3223
mp 2798 1195 3224
intro 3225
gen 3226
mp 2685 2794 3227
intro 3228
dne 3229
mp 567 1195 3230
intro 3231
gen 3232
mp 2661 2662 3233
intro 3234
dne 3235
intro 3236
intro 3237
intro 3238
gen 3239
gen 3240
gen 3241
gen 3242
mp 1064 2644 3243
intro 3244
imp 1745 781
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 772 3250
imp 995 3251
= 1 512
imp 3253 2664
imp 3253 89
imp 3255 104
imp 3256 89
imp 3254 3257
imp 3258 89
imp 3259 89
imp 3065 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 732 3265
imp 1097 3266
all 3267
spec 3268 5 1195
spec 3252 1 3269
mp 511 3270 1195
mp 528 3271 1195
imp 891 89
= 8 364
imp 3274 89
all 3275
imp 3276 89
= 128 364
imp 3278 89
all 3279
imp 3280 89
+ 364 1
= 3282 512
imp 3283 89
all 3284
imp 3285 89
= 25 512
imp 3287 89
all 3288
imp 3289 89
imp 2664 971
imp 2664 89
imp 3292 842
imp 3293 89
imp 3291 3294
imp 3295 89
imp 3296 1068
imp 899 3297
imp 3290 3298
imp 3286 3299
imp 809 773
imp 1317 842
imp 3302 89
imp 3301 3303
imp 3304 89
imp 3305 1241
imp 3292 3306
imp 1539 3307
imp 2818 3308
all 3309
imp 1721 839
imp 1722 842
imp 3312 89
imp 3311 3313
imp 3314 89
imp 3315 1286
imp 868 3316
imp 1972 3317
imp 2136 3318
all 3319
all 3320
spec 886 127 1195
spec 3321 112 3322
spec 3310 1 3323
spec 3300 5 3324
= 1204 6
imp 3326 89
all 3327
imp 3328 89
= 3282 5
imp 3330 89
all 3331
imp 3332 89
imp 3329 3333
spec 252 112 1195
spec 3334 127 3335
* 925 723
s 3337
= 562 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 127
= 798 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
= 1276 925
imp 3352 89
all 3353
imp 3354 89
= 1305 1223
imp 3356 89
all 3357
imp 3358 89
* 1223 798
s 3360
= 7 3361
imp 3362 89
all 3363
imp 3364 89
* 1 3361
+ 3366 5
= 1148 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3365 3372
imp 3373 89
imp 3374 1044
imp 3359 3375
imp 1369 2446
imp 1217 3377
all 3378
spec 3379 364 1195
spec 3376 112 3380
spec 92 563 1195
mp 3355 3381 3382
mp 3351 3383 1195
mp 567 3336 3384
mp 3281 3325 3385
= 7 563
imp 3387 89
all 3388
imp 3389 89
spec 252 1 1195
spec 251 127 3391
= 562 1223
imp 3393 89
all 3394
imp 3395 89
imp 1745 1044
imp 3396 3397
spec 3379 17 1195
spec 3398 1 3399
= 2814 925
imp 3401 89
all 3402
imp 3403 89
= 562 519
imp 3405 89
all 3406
imp 3407 89
imp 2823 2142
imp 3408 3409
= 1204 17
imp 3411 89
all 3412
imp 3413 89
= 1204 5
imp 3415 89
all 3416
imp 3417 89
imp 108 3418
imp 3414 3419
all 3420
spec 125 168 1195
spec 3421 364 3422
spec 3410 563 3423
mp 995 3424 1195
spec 102 364 1195
mp 3404 3425 3426
mp 929 3400 3427
mp 807 3428 1195
mp 3390 3392 3429
mp 3277 3386 3430
= 17 364
imp 2142 2138
spec 189 17 1195
spec 3433 364 3434
mp 995 3435 1195
= 562 793
imp 3437 89
all 3438
imp 3439 89
+ 799 127
= 798 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
= 112 512
imp 3374 3449
imp 1745 3450
imp 3359 3451
imp 3396 3452
= 1204 1209
imp 3454 89
all 3455
imp 3456 89
imp 1217 1787
imp 3457 3458
all 3459
imp 1254 1811
imp 1250 3461
all 3462
all 3463
spec 3464 17 1195
spec 3460 364 3465
spec 3453 112 3466
mp 929 3467 3427
mp 3355 3468 3382
subst 1745 1 112 1195 1195
mp 3448 3469 3470
mp 3351 3471 1195
mp 3432 3436 3472
intro 3473
mp 3273 3431 3474
mp 977 3475 1195
intro 3476
mp 977 1195 1195
intro 3478
intro 3479
mp 979 1195 3480
intro 3481
dne 3482
mp 977 3477 3483
intro 3484
mp 807 1195 1195
intro 3486
intro 3487
mp 979 1195 3488
intro 3489
dne 3490
mp 807 3485 3491
intro 3492
mp 980 3493 1195
mp 511 1195 3494
intro 3495
gen 3496
mp 982 3272 3497
intro 3498
dne 3499
intro 3500
intro 3501
gen 3502
gen 3503
mp 991 1195 3504
* 561 690
s 3506
= 7 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 5
= 723 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 1784 3260
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3520 3525
imp 3408 3526
imp 1809 816
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 948 3532
imp 1128 3533
all 3534
spec 3535 17 1195
spec 3527 1 3536
mp 995 3537 1195
mp 772 3538 1195
* 561 1148
s 3540
= 7 3541
imp 3542 89
all 3543
imp 3544 89
* 1 3541
+ 3546 5
= 1172 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3545 3552
imp 3553 89
imp 3253 3432
imp 3255 1540
imp 3556 89
imp 3555 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
all 3563
= 169 2687
imp 3565 89
all 3566
imp 3567 89
+ 2692 17
= 723 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
= 665 519
imp 3577 89
all 3578
imp 3579 89
= 562 690
imp 3581 89
all 3582
imp 3583 89
* 561 723
s 3585
= 7 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 5
= 798 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
* 563 1172
s 3600
= 7 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 5
= 1387 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
imp 3614 816
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3599 3619
imp 3584 3620
* 283 1387
s 3622
= 7 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 5
= 1411 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
= 1 690
imp 3637 1721
imp 3637 89
imp 3639 104
imp 3640 89
imp 3638 3641
imp 3642 89
imp 3643 89
imp 3636 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 1157 3649
imp 1327 3650
all 3651
spec 3652 17 1195
spec 3621 5 3653
mp 3580 3654 1195
mp 3576 3655 1195
= 562 1209
imp 3657 89
all 3658
imp 3659 89
= 1276 1246
imp 3661 89
all 3662
imp 3663 89
= 1204 1246
imp 3665 89
all 3666
imp 3667 89
* 925 1172
s 3669
= 7 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 5
= 1387 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 364 127
imp 3614 3684
imp 3683 3685
imp 3668 3686
imp 3664 3687
= 1305 1291
imp 3689 89
all 3690
imp 3691 89
* 1223 1387
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 1411 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 512 5
imp 1420 3708
imp 3707 3709
imp 1299 3710
imp 3692 3711
all 3712
* 283 1411
s 3714
= 7 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 5
= 1436 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 1445 37
imp 3728 3729
imp 2979 3730
imp 2975 3731
all 3732
all 3733
spec 3734 127 1195
spec 3713 112 3735
spec 3688 1 3736
= 2858 1209
imp 3738 89
all 3739
imp 3740 89
= 1204 690
imp 3742 89
all 3743
imp 3744 89
= 1276 723
imp 3746 89
all 3747
imp 3748 89
+ 723 1
= 3750 5
imp 3751 89
all 3752
imp 3753 89
= 1276 5
imp 3755 89
all 3756
imp 3757 89
imp 3754 3758
imp 3749 3759
= 1305 17
imp 3761 89
all 3762
imp 3763 89
= 1305 5
imp 3765 89
all 3766
imp 3767 89
imp 108 3768
imp 3764 3769
all 3770
spec 125 561 1195
spec 3771 519 3772
spec 3760 1223 3773
mp 3745 3774 1195
spec 102 519 1195
mp 3741 3775 3776
mp 3457 3737 3777
= 1204 723
imp 3779 89
all 3780
imp 3781 89
imp 3754 3418
imp 3782 3783
= 1276 17
imp 3785 89
all 3786
imp 3787 89
imp 108 3758
imp 3788 3789
all 3790
spec 125 283 1195
spec 3791 519 3792
spec 3784 1223 3793
mp 3584 3794 1195
mp 3741 3795 3776
mp 3660 3778 3796
imp 809 3432
imp 1317 37
imp 3799 89
imp 3798 3800
imp 3801 89
= 17 512
imp 3803 89
imp 1719 3253
imp 1720 839
imp 3806 89
imp 3805 3807
imp 3808 89
imp 1721 3253
imp 3810 3313
imp 3811 89
imp 3812 37
imp 3809 3813
imp 1317 3814
imp 3804 3815
= 112 519
imp 3817 89
= 112 690
imp 3819 808
imp 3819 89
imp 3821 891
imp 3822 89
imp 3820 3823
imp 3824 89
= 5 690
imp 3826 808
imp 3826 89
imp 3828 842
imp 3829 89
imp 3827 3830
imp 3831 89
= 112 5
imp 3832 3833
imp 3825 3834
imp 1722 3835
imp 3818 3836
all 3837
= 17 690
imp 3839 89
= 17 723
imp 3841 3637
imp 3841 89
imp 3843 839
imp 3844 89
imp 3842 3845
imp 3846 89
= 5 723
imp 3848 3637
imp 3848 89
imp 3850 842
imp 3851 89
imp 3849 3852
imp 3853 89
imp 3854 37
imp 3847 3855
imp 3828 3856
imp 3840 3857
all 3858
all 3859
= 17 798
imp 3861 891
imp 3861 89
imp 3863 839
imp 3864 89
imp 3862 3865
imp 3866 89
= 5 798
imp 3868 891
imp 3868 89
imp 3870 842
imp 3871 89
imp 3869 3872
imp 3873 89
imp 3874 37
imp 3867 3875
imp 871 3876
imp 889 3877
all 3878
all 3879
all 3880
spec 911 512 1195
spec 3881 364 3882
spec 3860 5 3883
spec 3838 1 3884
spec 3816 17 3885
= 127 519
= 364 1
imp 3888 89
imp 3758 3889
spec 189 127 1195
spec 3890 519 3891
mp 3745 3892 1195
* 1209 1148
s 3894
= 1276 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 512
= 1172 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
= 1276 1771
imp 3909 89
all 3910
imp 3911 89
+ 1776 512
= 1172 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
+ 1209 1
= 3921 1209
imp 3922 89
all 3923
imp 3924 89
+ 1246 1
= 3926 1246
imp 3927 89
all 3928
imp 3929 89
* 1246 1172
s 3931
= 7 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 5
= 1387 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
= 364 690
imp 3945 3946
imp 3683 3947
imp 3930 3948
imp 3664 3949
spec 3713 519 3735
spec 3950 364 3951
mp 3457 3952 3777
spec 92 1223 1195
mp 3925 3953 3954
subst 3683 5 364 1195 1195
mp 3920 3955 3956
mp 3908 3957 1195
mp 3887 3893 3958
intro 3959
mp 3292 3886 3960
= 127 1
imp 3962 89
imp 3418 3963
spec 189 112 1195
spec 3964 519 3965
mp 3584 3966 1195
= 1276 3541
imp 3968 89
all 3969
imp 3970 89
+ 3546 512
= 1172 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
= 127 690
imp 3945 3980
imp 3614 3981
imp 3930 3982
imp 3668 3983
= 1276 1291
imp 3985 89
all 3986
imp 3987 89
* 925 1387
s 3989
= 7 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 5
= 1411 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
= 364 5
imp 1420 4004
imp 4003 4005
imp 1299 4006
imp 3988 4007
all 4008
spec 3734 112 1195
spec 4009 519 4010
spec 3984 364 4011
mp 3660 4012 3796
mp 3925 4013 3954
subst 3614 1 364 1195 1195
mp 3979 4014 4015
mp 3908 4016 1195
mp 3817 3967 4017
intro 4018
mp 776 3961 4019
mp 3802 4020 1195
mp 3559 4021 1195
subst 3683 5 1 4022 1195
mp 1784 3797 4023
mp 3554 4024 1195
intro 4025
mp 3559 1195 1195
intro 4027
intro 4028
mp 3561 1195 4029
intro 4030
dne 4031
mp 3559 4026 4032
intro 4033
mp 3554 1195 1195
intro 4035
intro 4036
mp 3561 1195 4037
intro 4038
dne 4039
mp 3554 4034 4040
intro 4041
mp 3562 4042 1195
mp 838 1195 4043
intro 4044
gen 4045
mp 3564 3656 4046
intro 4047
dne 4048
intro 4049
mp 780 1195 1195
intro 4051
intro 4052
mp 3246 1195 4053
intro 4054
dne 4055
mp 780 4050 4056
intro 4057
mp 1745 1195 1195
intro 4059
intro 4060
mp 3246 1195 4061
intro 4062
dne 4063
mp 1745 4058 4064
intro 4065
mp 3247 4066 1195
mp 1761 1195 4067
intro 4068
gen 4069
mp 3249 3539 4070
intro 4071
dne 4072
intro 4073
intro 4074
intro 4075
intro 4076
gen 4077
gen 4078
gen 4079
mp 1002 3505 4080
intro 4081
intro 4082
intro 4083
intro 4084
intro 4085
gen 4086
gen 4087
gen 4088
gen 4089
gen 4090
gen 4091
gen 4092
mp 1016 3245 4093
intro 4094
mp 900 1195 1195
intro 4096
intro 4097
mp 902 1195 4098
intro 4099
dne 4100
mp 899 4101 1195
mp 894 1195 1195
intro 4103
intro 4104
mp 896 1195 4105
intro 4106
dne 4107
mp 893 4108 1195
subst 842 1 17 4109 1706
subst 2137 1 5 4102 4110
mp 37 1195 4111
intro 4112
mp 898 1195 1195
intro 4114
intro 4115
mp 902 1195 4116
intro 4117
dne 4118
mp 774 4119 1195
subst 2137 1 112 4120 4110
mp 888 1195 4121
intro 4122
dne 4123
mp 37 1195 4124
intro 4125
mp 899 4113 4126
intro 4127
dne 4128
mp 37 1195 4129
intro 4130
mp 892 1195 1195
intro 4132
intro 4133
mp 896 1195 4134
intro 4135
dne 4136
mp 890 4137 1195
subst 842 1 5 4102 1706
subst 1540 1 112 4138 4139
mp 869 1195 4140
intro 4141
dne 4142
mp 37 1195 4143
intro 4144
subst 839 5 127 1195 2193
subst 2137 127 5 4146 1195
mp 37 1195 4147
intro 4148
mp 899 4145 4149
intro 4150
dne 4151
mp 37 1195 4152
intro 4153
mp 893 4131 4154
intro 4155
dne 4156
intro 4157
intro 4158
intro 4159
intro 4160
gen 4161
gen 4162
gen 4163
gen 4164
gen 4165
mp 912 4095 4166
intro 4167
= 7 364
imp 4169 89
all 4170
imp 4171 89
mp 872 1195 1195
intro 4173
intro 4174
mp 874 1195 4175
intro 4176
dne 4177
mp 871 4178 1195
subst 842 1 5 4179 1706
spec 1547 112 1548
mp 866 4181 1195
mp 871 4182 1195
subst 4172 5 1 4180 4183
mp 879 1195 4184
intro 4185
mp 870 1195 1195
intro 4187
intro 4188
mp 874 1195 4189
intro 4190
dne 4191
mp 869 4192 1195
subst 842 1 17 4193 1706
spec 2144 112 2145
mp 862 4195 1195
subst 891 17 112 1195 2401
subst 1540 112 17 4197 1195
mp 867 1195 4198
intro 4199
mp 889 4196 4200
subst 4172 17 1 4194 4201
mp 879 1195 4202
intro 4203
mp 871 4186 4204
intro 4205
dne 4206
intro 4207
intro 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
mp 887 4168 4215
intro 4216
imp 2700 3260
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 379 4225
all 4226
imp 1760 3644
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 325 4232
imp 511 4233
all 4234
all 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4227 4242
imp 808 774
imp 4244 813
imp 4245 89
imp 4246 89
imp 807 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 379 4255
all 4256
imp 2663 809
imp 4258 2668
imp 4259 89
imp 4260 89
imp 3065 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 325 4266
imp 511 4267
all 4268
all 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4257 4276
all 4277
imp 1760 781
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 379 4286
all 4287
imp 325 3532
imp 511 4289
all 4290
all 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4288 4298
all 4299
all 4300
= 1172 765
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 763 4306
imp 4307 89
imp 4308 781
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 379 4316
all 4317
imp 3167 816
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 325 4323
imp 511 4324
all 4325
all 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4318 4333
all 4334
all 4335
all 4336
spec 836 127 1195
spec 4337 112 4338
spec 4301 17 4339
spec 4278 5 4340
spec 4243 1 4341
imp 528 89
all 4343
imp 699 89
all 4345
imp 4346 89
= 723 318
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 307 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
all 4357
spec 335 364 1195
spec 4358 127 4359
spec 4347 1 4360
imp 3520 3260
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 3296 89
all 4370
imp 3803 773
imp 3804 842
imp 4373 89
imp 4372 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 3817 839
imp 3818 842
imp 4381 89
imp 4380 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
all 4387
spec 852 1 1195
spec 851 127 4389
spec 4388 112 4390
spec 4379 1 4391
* 563 723
s 4393
= 7 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 5
= 798 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
imp 4407 816
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
spec 4413 1 1195
imp 2072 4370
imp 4417 89
spec 4364 5 1195
mp 2072 1195 1195
mp 3296 4420 1195
intro 4421
mp 4418 4419 4422
intro 4423
mp 4366 4416 4424
intro 4425
mp 4415 1195 4426
intro 4427
gen 4428
mp 4371 4392 4429
intro 4430
dne 4431
mp 4369 1195 4432
intro 4433
gen 4434
mp 4344 4361 4435
intro 4436
dne 4437
intro 4438
gen 4439
mp 791 4342 4440
gen 4441
gen 4442
gen 4443
gen 4444
gen 4445
mp 858 4217 4446
intro 4447
imp 1761 89
imp 1761 842
= 1 1
imp 4449 4451
imp 4452 89
imp 4450 4453
imp 4454 89
spec 847 1 1195
mp 1761 1195 1195
intro 4457
dne 4458
intro 4459
mp 4450 1195 4460
intro 1706
mp 4452 4461 4462
intro 4463
mp 4455 4456 4464
intro 4465
mp 849 1195 4466
intro 4467
= 5 5
imp 1761 4469
imp 4449 104
imp 4471 89
imp 4470 4472
imp 4473 89
spec 847 5 1195
intro 2193
mp 4470 1195 4476
mp 4471 4477 4460
intro 4478
mp 4474 4475 4479
intro 4480
mp 849 1195 4481
intro 4482
mp 4449 4468 4483
intro 4484
dne 4485
gen 4486
gen 4487
gen 4488
gen 4489
mp 853 4448 4490
intro 4491
= 7 168
imp 4493 89
all 4494
imp 4495 89
imp 4496 789
all 4497
imp 916 822
all 4499
all 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4498 4507
imp 832 4508
all 4509
imp 970 978
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 2271 4518
all 4519
imp 325 4222
imp 2320 4521
all 4522
all 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4520 4530
ind 832
= 0 318
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 307 4537
imp 4538 89
imp 4539 786
imp 2320 4540
all 4541
all 4542
imp 4543 89
all 4544
imp 4545 89
spec 4528 0 1195
* 168 0
s 4548
= 7 4549
imp 4550 89
all 4551
imp 4552 89
* 1 4549
+ 4554 5
= 0 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4553 4560
imp 4561 89
imp 4562 4515
imp 2320 4563
all 4564
all 4565
spec 4544 0 1195
= 169 17
imp 4568 89
all 4569
imp 4570 89
spec 181 5 1195
= 2 17
imp 4573 89
all 4574
imp 4575 89
= 665 0
imp 4577 89
all 4578
imp 4579 89
imp 97 1545
imp 4580 4581
= 562 17
imp 4583 89
all 4584
imp 4585 89
imp 108 2142
imp 4586 4587
all 4588
spec 125 6 1195
spec 4589 0 4590
spec 4582 5 4591
mp 2320 4592 1195
spec 97 5 1195
mp 4576 4593 4594
mp 4571 4572 4595
intro 4596
dne 4597
intro 4598
intro 4599
gen 4600
gen 4601
mp 4566 4567 4602
intro 4603
mp 4546 4547 4604
intro 4605
intro 4606
mp 4531 4532 4607
imp 287 4225
spec 4609 1 1195
= 25 168
imp 4611 89
all 4612
imp 4613 89
imp 121 186
imp 740 4615
spec 2329 5 2330
spec 4616 6 4617
mp 379 4618 1195
spec 102 5 1195
mp 4614 4619 4620
mp 4496 4610 4621
intro 4622
gen 4623
mp 791 1195 4624
imp 933 4233
all 4626
all 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 2663 3826
imp 4635 2668
imp 4636 89
imp 4637 89
imp 3065 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 325 4643
imp 1227 4644
all 4645
all 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
* 563 690
s 4654
= 7 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 5
= 723 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 3260
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
= 665 283
imp 4676 89
all 4677
imp 4678 89
imp 821 89
all 4680
imp 4681 89
imp 920 4682
spec 4683 17 1195
spec 92 168 1195
mp 4679 4684 4685
imp 2701 3848
imp 4687 2705
imp 4688 89
imp 4689 89
imp 1809 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 325 4695
imp 1217 4696
all 4697
all 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 528 325
imp 1128 4706
all 4707
all 4708
imp 4709 89
imp 1124 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
* 1223 5
s 4718
= 665 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 112
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
imp 1327 700
all 4733
all 4734
imp 4735 89
imp 4732 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 683 1098
all 4745
all 4746
imp 4747 89
imp 679 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
all 4756
= 798 692
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 689 4762
imp 4763 89
imp 4764 325
imp 683 4765
all 4766
all 4767
imp 4768 89
imp 679 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
all 4777
all 4778
spec 715 17 1195
spec 4779 5 4780
spec 4757 112 4781
spec 4744 1 4782
imp 2724 3868
imp 4784 2728
imp 4785 89
imp 4786 89
imp 3636 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 325 4792
imp 1254 4793
all 4794
all 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 1 1172
= 5 1148
imp 4803 4804
imp 4803 89
imp 4806 104
imp 4807 89
imp 4805 4808
imp 4809 89
imp 4810 89
imp 3728 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 325 4816
imp 1299 4817
all 4818
all 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 1237 4792
imp 1254 4827
all 4828
all 4829
imp 4830 89
all 4831
imp 4832 89
spec 4824 5 1195
spec 4831 1 1195
* 561 1387
s 4836
= 7 4837
imp 4838 89
all 4839
imp 4840 89
* 1 4837
+ 4842 5
= 1411 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4841 4848
imp 4849 89
imp 4850 4787
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 772 4855
imp 1730 4856
imp 732 4816
imp 1354 4858
all 4859
spec 4860 5 1195
spec 4857 1 4861
mp 1128 4862 1195
imp 732 1346
imp 1354 4864
all 4865
all 4866
imp 948 528
imp 1380 4868
all 4869
all 4870
imp 624 772
imp 1730 4872
imp 4871 4873
imp 1157 699
imp 1842 4875
all 4876
all 4877
imp 1346 732
imp 1354 4879
imp 4878 4880
all 4881
imp 1369 732
imp 511 4883
all 4884
all 4885
imp 528 948
imp 740 4887
imp 4886 4888
all 4889
all 4890
imp 1396 1452
imp 511 4892
all 4893
all 4894
imp 1463 1157
imp 740 4896
imp 4895 4897
all 4898
all 4899
all 4900
imp 1420 528
imp 511 4902
all 4903
all 4904
imp 747 1369
imp 740 4906
imp 4905 4907
all 4908
all 4909
all 4910
all 4911
= 1436 725
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 722 4917
imp 4918 89
imp 4919 528
imp 511 4920
all 4921
all 4922
= 1387 521
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 518 4928
imp 4929 89
imp 747 4930
imp 740 4931
imp 4923 4932
all 4933
all 4934
all 4935
all 4936
all 4937
spec 756 512 1195
spec 4938 364 4939
spec 4912 112 4940
spec 4901 17 4941
spec 4891 519 4942
spec 4882 5 4943
spec 4874 1 4944
mp 4867 4945 1195
mp 1128 4946 1195
mp 325 4947 1195
mp 528 4863 4948
intro 4949
mp 1128 4950 1977
mp 4695 1195 4951
intro 4952
imp 2724 3861
imp 2726 1540
imp 4955 89
imp 4954 4956
imp 4957 89
imp 4958 89
imp 1420 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
* 1291 1387
s 4965
= 7 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 5
= 1411 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4979 4787
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
* 1209 112
s 4985
= 7 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 5
= 127 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
= 1204 4986
imp 5000 89
all 5001
imp 5002 89
+ 4991 364
= 127 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
* 1246 127
s 5012
= 1276 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 512
= 364 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
= 7 5013
imp 5027 89
all 5028
imp 5029 89
+ 5018 5
= 364 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 3888
imp 5026 5039
* 1291 364
s 5041
= 169 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 17
= 512 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
= 7 5042
imp 5056 89
all 5057
imp 5058 89
+ 5047 5
= 512 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5059 5065
imp 5066 89
imp 5067 104
imp 5055 5068
all 5069
spec 1664 519 1685
spec 5070 127 5071
spec 5040 1 5072
mp 5011 5073 1195
subst 1701 5 519 1195 1195
mp 4999 5074 5075
subst 4984 127 1 5076 1195
subst 4964 519 5 2194 5077
mp 4695 1195 5078
intro 5079
mp 1722 4953 5080
intro 5081
dne 5082
intro 5083
intro 5084
gen 5085
gen 5086
mp 4699 4835 5087
intro 5088
mp 4833 4834 5089
intro 5090
intro 5091
mp 4709 1195 1195
intro 5093
intro 5094
mp 4711 1195 5095
intro 5096
dne 5097
mp 4709 5092 5098
intro 5099
mp 1124 1195 1195
intro 5101
intro 5102
mp 4711 1195 5103
intro 5104
dne 5105
mp 1124 5100 5106
intro 5107
mp 4712 5108 1195
mp 4826 1195 5109
intro 5110
gen 5111
mp 4714 1195 5112
intro 5113
dne 5114
mp 4802 1195 5115
intro 5116
gen 5117
mp 4717 4783 5118
intro 5119
dne 5120
mp 4705 1195 5121
intro 5122
gen 5123
mp 4675 4686 5124
intro 5125
dne 5126
mp 4653 1195 5127
intro 5128
gen 5129
mp 827 1195 5130
intro 5131
dne 5132
mp 4634 1195 5133
intro 5134
gen 5135
mp 830 4625 5136
intro 5137
dne 5138
intro 5139
intro 5140
gen 5141
mp 4510 4608 5142
gen 5143
gen 5144
gen 5145
gen 5146
mp 837 4492 5147
intro 5148
imp 772 89
all 5150
imp 732 89
all 5152
imp 5153 89
= 798 318
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 307 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
all 5164
spec 335 512 1195
spec 5165 364 5166
spec 5154 5 5167
= 169 384
imp 5169 89
all 5170
imp 5171 89
+ 1950 17
= 512 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
* 561 512
s 5181
= 169 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 17
= 519 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
= 7 5182
imp 5196 89
all 5197
imp 5198 89
+ 5187 5
= 519 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 104
imp 5195 5208
* 563 519
s 5210
= 169 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 17
= 690 5217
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
= 690 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 104
imp 5224 5237
all 5238
imp 2700 104
imp 3576 5240
all 5241
all 5242
= 798 462
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 460 5248
imp 5249 89
= 798 617
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 616 5255
imp 5256 89
imp 5257 104
imp 5250 5258
all 5259
all 5260
all 5261
spec 630 364 1195
spec 5262 127 5263
spec 5243 17 5264
spec 5239 1 5265
spec 5209 5 5266
= 562 364
imp 5268 89
all 5269
imp 5270 89
imp 3520 5207
imp 5271 5272
imp 948 699
imp 683 5274
all 5275
spec 5276 17 1195
spec 5273 1 5277
mp 2601 5278 1195
mp 772 5279 1195
mp 1958 5267 5280
mp 5180 5281 1195
subst 3520 1 5 5282 1195
mp 2072 1195 5283
intro 5284
gen 5285
mp 5151 5168 5286
intro 5287
dne 5288
intro 5289
intro 5290
intro 5291
gen 5292
gen 5293
gen 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 757 5149 5299
intro 5300
imp 363 268
imp 229 5302
all 5303
+ 364 17
+ 5305 1
= 5306 5
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 89
imp 229 5314
imp 5315 89
imp 5316 89
all 5317
+ 512 112
+ 5319 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 271 5325
imp 5326 89
imp 5327 89
imp 229 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
spec 281 113 1195
spec 5333 5 5334
= 562 1080
imp 5336 89
all 5337
imp 5338 89
+ 1085 127
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 1102
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 699 650
imp 683 5356
all 5357
all 5358
imp 5359 89
all 5360
imp 3277 268
imp 229 5362
all 5363
= 2814 5
imp 5365 89
all 5366
imp 5367 89
imp 732 650
imp 1097 5369
all 5370
all 5371
imp 5372 89
all 5373
imp 5374 89
imp 5368 5375
imp 5364 5376
imp 229 5377
imp 948 650
imp 511 5379
all 5380
all 5381
imp 5382 89
all 5383
imp 5384 89
imp 2823 5385
imp 271 5386
imp 229 5387
all 5388
= 2858 5
imp 5390 89
all 5391
imp 5392 89
imp 1864 650
imp 511 5394
all 5395
all 5396
imp 5397 89
all 5398
imp 5399 89
imp 5393 5400
imp 271 5401
imp 229 5402
all 5403
all 5404
spec 663 127 1195
spec 5405 112 5406
spec 5389 17 5407
spec 5378 1 5408
mp 229 5409 1195
mp 5304 5410 1195
= 3282 5305
imp 5412 89
all 5413
imp 5414 89
= 2814 5319
imp 5416 89
all 5417
imp 5418 89
imp 5324 5368
imp 5419 5420
= 2819 17
imp 5422 89
all 5423
imp 5424 89
imp 108 2823
imp 5425 5426
all 5427
+ 127 5
spec 125 127 1195
spec 5428 5429 5430
spec 5421 1 5431
= 5429 5429
spec 5413 5 1195
refl 5429
law 5435
mp 5433 5434 5436
intro 5437
mp 5415 5432 5438
mp 5310 5439 1195
mp 3333 5411 5440
= 1204 1111
imp 5442 89
all 5443
imp 5444 89
+ 1116 364
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
imp 5453 1133
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
* 563 112
s 5462
= 562 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 127
= 5 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
= 127 1339
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 1337 5481
imp 5482 89
= 112 1339
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 1337 5488
imp 5489 89
imp 5483 5490
imp 1097 5491
all 5492
all 5493
imp 5494 89
imp 5476 5495
imp 5496 89
imp 5497 89
all 5498
imp 3277 416
imp 229 5500
all 5501
= 8 512
imp 5503 89
all 5504
imp 5505 89
imp 5506 497
imp 229 5507
all 5508
= 169 2890
imp 5510 89
all 5511
imp 5512 89
+ 2895 17
= 5 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
= 364 521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 518 5526
imp 5527 89
imp 5528 535
imp 1128 5529
all 5530
all 5531
imp 5532 89
imp 5521 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 264 5538
imp 5509 5539
imp 493 5540
imp 264 368
imp 229 5542
all 5543
= 5 5173
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5172 5549
imp 5550 89
= 512 692
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 689 5556
imp 5557 89
= 112 692
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 689 5563
imp 5564 89
imp 5558 5565
imp 511 5566
all 5567
all 5568
imp 5569 89
imp 5551 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 363 5575
imp 5544 5576
imp 359 5577
all 5578
spec 551 1 1195
spec 550 5 5580
spec 5579 112 5581
spec 5541 17 5582
mp 225 5583 1195
mp 5502 5584 1195
= 5320 17
imp 5586 89
all 5587
imp 5588 89
= 113 5319
imp 5590 89
all 5591
imp 5592 89
+ 519 127
= 128 5594
imp 5595 89
all 5596
imp 5597 89
+ 5594 1
= 5599 5
imp 5600 89
all 5601
imp 5602 89
imp 5603 635
imp 5598 5604
= 3282 17
imp 5606 89
all 5607
imp 5608 89
imp 108 3333
imp 5609 5610
all 5611
spec 125 17 1195
spec 5612 5305 5613
spec 5605 5 5614
+ 17 364
= 5616 5305
spec 5591 364 1195
+ 1 112
= 113 5619
spec 15 17 1195
spec 5620 364 5621
mp 5617 5618 5622
intro 5623
mp 5593 5615 5624
mp 5589 5625 1195
mp 117 5585 5626
= 1276 4719
imp 5628 89
all 5629
imp 5630 89
+ 4724 512
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 1327 1158
all 5640
all 5641
imp 5642 89
imp 5639 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
spec 5649 1 1195
imp 732 5490
imp 1097 5653
all 5654
all 5655
imp 5656 89
imp 5476 5657
imp 5658 89
spec 5456 17 1195
mp 5476 1195 1195
= 364 963
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 961 5666
imp 5667 89
= 127 963
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 961 5673
imp 5674 89
imp 5668 5675
imp 1321 5676
= 364 692
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 689 5682
imp 5683 89
imp 5558 5684
imp 1327 5685
all 5686
spec 5687 5 1195
spec 5677 1 5688
mp 1097 5689 1195
imp 807 5668
imp 1321 5691
imp 1157 5558
imp 1327 5693
all 5694
spec 5695 5 1195
spec 5692 1 5696
mp 1097 5697 1195
mp 732 5698 1195
mp 5483 5690 5699
intro 5700
intro 5701
gen 5702
gen 5703
mp 5656 5661 5704
intro 5705
mp 5659 5660 5706
intro 5707
mp 5458 5652 5708
intro 5709
intro 5710
mp 5494 1195 1195
intro 5712
intro 5713
mp 5496 1195 5714
intro 5715
dne 5716
mp 5494 5711 5717
intro 5718
intro 5661
intro 5720
mp 5496 1195 5721
intro 5722
dne 5723
mp 5476 5719 5724
intro 5725
mp 5497 5726 1195
mp 5651 1195 5727
intro 5728
gen 5729
mp 5499 5627 5730
intro 5731
dne 5732
mp 5461 1195 5733
intro 5734
gen 5735
mp 5361 5441 5736
intro 5737
dne 5738
intro 5739
mp 5310 1195 1195
intro 5741
intro 5742
mp 5312 1195 5743
intro 5744
dne 5745
mp 5310 5740 5746
intro 5747
mp 5304 1195 1195
intro 5749
intro 5750
mp 5312 1195 5751
intro 5752
dne 5753
mp 5304 5748 5754
intro 5755
mp 5313 1195 1195
intro 5757
intro 5758
mp 5315 1195 5759
intro 5760
dne 5761
mp 5313 5756 5762
intro 5763
mp 229 1195 1195
intro 5765
intro 5766
mp 5315 1195 5767
intro 5768
dne 5769
mp 229 5764 5770
intro 5771
mp 5316 5772 1195
mp 5355 1195 5773
intro 5774
gen 5775
mp 5318 5335 5776
intro 5777
dne 5778
gen 5779
gen 5780
gen 5781
gen 5782
mp 716 5301 5783
intro 5784
imp 699 5490
imp 2605 5786
all 5787
all 5788
imp 5789 89
all 5790
imp 5791 89
imp 264 5792
all 5793
= 25 17
imp 5795 89
all 5796
imp 5797 89
spec 5793 5 1195
spec 92 5 1195
mp 5798 5799 5800
intro 5801
imp 2435 5786
all 5803
all 5804
imp 5805 89
all 5806
imp 5807 89
imp 423 5808
imp 5793 5809
all 5810
imp 2320 651
all 5812
all 5813
imp 5814 89
all 5815
imp 5816 89
imp 4576 5817
ind 5793
imp 1346 4539
imp 2320 5820
all 5821
all 5822
spec 5815 0 1195
mp 5823 5824 4602
intro 5825
intro 5826
mp 5818 5819 5827
mp 264 1195 1195
imp 732 535
imp 916 5830
all 5831
all 5832
imp 5833 89
all 5834
imp 5835 89
imp 970 89
all 5837
spec 4347 5 4360
imp 948 5565
imp 933 5840
all 5841
all 5842
imp 5843 89
all 5844
imp 5845 89
= 169 1822
imp 5847 89
all 5848
imp 5849 89
+ 1827 17
= 5 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5684 5565
imp 683 5859
all 5860
all 5861
imp 5862 89
imp 5858 5863
imp 5864 89
imp 5865 89
all 5866
= 59 512
imp 5868 89
all 5869
imp 5870 89
imp 3277 5871
imp 229 5872
all 5873
* 563 512
s 5875
= 169 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 17
= 5 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
= 512 725
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 722 5894
imp 5895 89
= 112 725
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 722 5901
imp 5902 89
imp 5896 5903
imp 1097 5904
all 5905
all 5906
imp 5907 89
imp 5889 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 3277 5913
imp 5874 5914
imp 2336 5915
= 216 512
imp 5917 89
all 5918
imp 5919 89
= 59 519
imp 5921 89
all 5922
imp 5923 89
imp 264 5924
imp 229 5925
all 5926
= 5 2065
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 2064 5932
imp 5933 89
= 519 941
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 939 5939
imp 5940 89
= 112 941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 939 5946
imp 5947 89
imp 5941 5948
imp 511 5949
all 5950
all 5951
imp 5952 89
imp 5934 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5506 5958
imp 5927 5959
imp 5920 5960
all 5961
imp 3079 535
imp 511 5963
all 5964
all 5965
imp 5966 89
imp 507 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 264 5972
imp 500 5973
imp 493 5974
all 5975
all 5976
spec 551 5 1195
spec 5977 112 5978
spec 5962 17 5979
spec 5916 1 5980
mp 359 5981 1195
= 8 519
imp 5983 89
all 5984
imp 5985 89
imp 5986 5871
imp 229 5987
spec 5988 1 1195
mp 229 5989 1195
= 128 512
imp 5991 89
all 5992
imp 5993 89
= 25 364
imp 5995 89
all 5996
imp 5997 89
imp 3333 108
imp 5998 5999
spec 125 1 1195
spec 124 112 6001
spec 6000 364 6002
mp 363 6003 1195
mp 5994 6004 1195
mp 5506 5990 6005
intro 6006
intro 6007
gen 6008
mp 371 5982 6009
= 2819 127
imp 6011 89
all 6012
imp 6013 89
imp 5393 108
imp 1972 6015
spec 124 512 6001
spec 6016 112 6017
* 561 519
s 6019
= 7 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 5
= 690 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
= 8 690
imp 6034 89
all 6035
imp 6036 89
imp 6033 6037
= 8 723
imp 6039 89
all 6040
imp 6041 89
imp 732 6042
all 6043
= 8 798
imp 6045 89
all 6046
imp 6047 89
imp 5161 6048
all 6049
all 6050
spec 556 512 1195
spec 6051 364 6052
spec 6044 17 6053
spec 6038 1 6054
mp 970 6055 1195
mp 5986 6018 6056
mp 6014 6057 1195
mp 363 6010 6058
imp 1157 5903
imp 1227 6060
all 6061
all 6062
imp 6063 89
all 6064
imp 6065 89
spec 6064 1 1195
= 512 2693
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 2691 6072
imp 6073 89
= 127 2693
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 2691 6079
imp 6080 89
imp 6074 6081
imp 3580 6082
= 364 941
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 939 6088
imp 6089 89
imp 5941 6090
imp 1128 6091
all 6092
spec 6093 5 1195
spec 6083 1 6094
mp 683 6095 1195
imp 1760 6074
imp 3580 6097
imp 1369 5941
imp 1128 6099
all 6100
spec 6101 5 1195
spec 6098 1 6102
mp 683 6103 1195
mp 948 6104 1195
mp 5684 6096 6105
intro 6106
spec 1547 364 1548
spec 1554 364 1555
mp 933 6109 1195
mp 3290 6108 6110
mp 3292 6111 1195
mp 683 6107 6112
mp 5565 1195 6113
intro 6114
* 6 690
s 6116
= 169 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 17
= 127 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
subst 839 5 364 1195 2193
= 7 3338
imp 6132 89
all 6133
imp 6134 89
+ 3343 5
= 798 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
* 1223 690
s 6144
= 7 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 5
= 127 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
= 1204 3361
imp 6159 89
all 6160
imp 6161 89
+ 3366 364
= 1148 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6162 6168
imp 6169 89
imp 3374 3962
imp 6170 6171
= 169 3895
imp 6173 89
all 6174
imp 6175 89
+ 3900 17
= 1172 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6176 6182
imp 6183 89
= 7 3895
imp 6185 89
all 6186
imp 6187 89
+ 3900 5
= 1172 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 104
imp 6184 6197
all 6198
= 169 1796
imp 6200 89
all 6201
imp 6202 89
+ 1801 17
= 1387 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 1809 104
imp 6211 6212
all 6213
all 6214
= 1411 462
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 460 6220
imp 6221 89
= 1411 617
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 616 6227
imp 6228 89
imp 6229 104
imp 6222 6230
all 6231
all 6232
all 6233
spec 630 723 1195
spec 6234 690 6235
spec 6215 364 6236
spec 6199 112 6237
spec 6172 1 6238
mp 3351 6239 1195
mp 6143 6240 1195
subst 6158 112 1 6241 1195
intro 6242
= 169 1982
imp 6244 89
all 6245
imp 6246 89
+ 1987 17
= 1148 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
refl 364
law 6256
subst 3253 364 5 6131 6257
subst 6255 5 364 6258 1195
mp 6143 6243 6259
subst 6130 364 5 6131 6260
mp 5565 1195 6261
intro 6262
mp 3292 6115 6263
intro 6264
dne 6265
intro 6266
intro 6267
gen 6268
gen 6269
mp 5843 6067 6270
intro 6271
intro 6272
mp 5862 1195 1195
intro 6274
intro 6275
mp 5864 1195 6276
intro 6277
dne 6278
mp 5862 6273 6279
intro 6280
mp 5858 1195 1195
intro 6282
intro 6283
mp 5864 1195 6284
intro 6285
dne 6286
mp 5858 6281 6287
intro 6288
mp 5865 6289 1195
mp 6066 1195 6290
intro 6291
gen 6292
mp 5867 6059 6293
intro 6294
dne 6295
mp 5846 1195 6296
intro 6297
gen 6298
mp 5838 5839 6299
intro 6300
dne 6301
mp 5836 1195 6302
intro 6303
gen 6304
mp 5791 5829 6305
intro 6306
dne 6307
intro 6308
imp 186 108
imp 4614 6310
spec 124 193 6001
spec 6311 17 6312
spec 102 1 1195
mp 102 6313 6314
mp 423 6315 1195
mp 264 6309 6316
intro 6317
intro 6318
gen 6319
mp 5811 5828 6320
mp 5794 5802 6321
intro 6322
intro 6323
intro 6324
gen 6325
gen 6326
gen 6327
gen 6328
mp 664 5785 6329
intro 6330
+ 470 5
= 6332 364
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 616 6337
imp 6338 89
+ 470 17
= 6340 364
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 460 6345
imp 6346 89
= 665 1822
imp 6348 89
all 6349
imp 6350 89
* 1822 1
+ 6352 112
= 6353 512
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
+ 6352 5
= 6361 512
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 1826 6366
imp 6367 89
imp 6368 1540
imp 6360 6369
* 5876 1
+ 6371 17
= 6372 519
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 5880 6377
imp 6378 89
= 7 5876
imp 6380 89
all 6381
imp 6382 89
+ 6371 5
= 6384 519
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 6391 104
imp 6379 6392
all 6393
= 587 690
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 586 6399
imp 6400 89
= 289 690
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 287 6406
imp 6407 89
imp 6408 104
imp 6401 6409
all 6410
all 6411
spec 606 127 1195
spec 6412 302 6413
spec 6394 5 6414
spec 6370 1 6415
imp 1835 6368
* 514 1
+ 6418 5
= 6419 519
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 518 6424
imp 6425 89
imp 528 6426
all 6427
= 690 318
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 307 6433
imp 6434 89
= 309 690
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 307 6440
imp 6441 89
imp 6435 6442
all 6443
all 6444
spec 611 127 1195
spec 6445 112 6446
spec 6428 17 6447
spec 6417 5 6448
mp 469 6449 1195
mp 6347 6416 6450
spec 6417 1 6448
mp 624 6452 1195
mp 6339 6451 6453
intro 6454
intro 6455
gen 6456
gen 6457
gen 6458
gen 6459
gen 6460
mp 631 6331 6461
intro 6462
mp 307 1195 1195
intro 6464
intro 6465
mp 324 1195 6466
intro 6467
dne 6468
mp 307 1195 6469
mp 322 1195 1195
intro 6471
intro 6472
mp 324 1195 6473
intro 6474
dne 6475
spec 6342 1 1195
* 428 5
+ 6478 17
= 6479 1
refl 127
law 6481
subst 773 127 318 1195 6482
= 6479 42
= 470 461
spec 66 303 1195
spec 6485 1 6486
refl 309
law 6488
subst 6484 308 317 6487 6489
subst 6480 318 127 6483 6490
mp 310 6477 6491
intro 6492
mp 6344 1195 6493
intro 6494
gen 6495
mp 321 6476 6496
intro 6497
dne 6498
mp 313 6470 6499
intro 6500
intro 6501
gen 6502
gen 6503
gen 6504
gen 6505
mp 612 6463 6506
intro 6507
imp 573 89
all 6509
+ 568 17
= 569 6511
+ 1 127
= 6513 5619
imp 6514 838
+ 1 364
= 6516 13
imp 6517 4004
all 6518
spec 46 112 1195
spec 6519 17 6520
spec 6515 568 6521
* 563 17
+ 6523 127
= 6524 1
= 512 1
* 563 1
+ 6527 112
+ 6523 112
= 6528 6529
imp 264 1540
imp 121 6531
spec 214 5 1195
spec 6532 1 6533
= 562 925
imp 6535 89
all 6536
imp 6537 89
+ 1079 112
= 6539 512
+ 6527 127
= 6541 512
imp 6542 204
imp 6540 6543
imp 6538 6544
= 1204 1223
imp 6546 89
all 6547
imp 6548 89
+ 1110 127
= 6550 519
* 925 1
+ 6552 364
= 6553 519
imp 6554 204
imp 6551 6555
imp 6549 6556
all 6557
= 1276 1209
imp 6559 89
all 6560
imp 6561 89
+ 4718 364
= 6563 690
* 1223 1
+ 6565 17
= 6566 690
imp 6567 204
imp 6564 6568
imp 6562 6569
all 6570
all 6571
= 562 1246
imp 6573 89
all 6574
imp 6575 89
* 1209 5
+ 6577 112
= 6578 723
* 1209 1
+ 6580 17
= 6581 723
imp 6582 204
imp 6579 6583
imp 6576 6584
all 6585
all 6586
all 6587
= 569 798
= 572 798
imp 6590 204
imp 6589 6591
imp 567 6592
all 6593
all 6594
all 6595
all 6596
spec 581 364 1195
spec 6597 127 6598
spec 6588 17 6599
spec 6572 112 6600
spec 6558 1 6601
spec 6545 5 6602
mp 2499 6603 1195
mp 573 6604 1195
mp 570 6605 1195
mp 108 6534 6606
= 6524 512
= 6528 512
imp 6609 264
imp 6608 6610
imp 2798 6611
+ 1110 364
= 6613 519
+ 6552 127
= 6615 519
imp 6616 204
imp 6614 6617
imp 2802 6618
all 6619
= 1305 1209
imp 6621 89
all 6622
imp 6623 89
+ 4718 512
= 6625 690
imp 6626 6568
imp 6624 6627
all 6628
all 6629
spec 6588 112 6599
spec 6630 17 6631
spec 6620 5 6632
spec 6612 1 6633
mp 567 6634 1195
mp 570 6635 1195
mp 573 6636 1195
mp 204 6607 6637
subst 839 5 1 6638 2193
subst 842 1 5 6639 1706
refl 6511
law 6641
subst 6530 5 1 6640 6642
= 1 6539
refl 572
law 6645
subst 6644 572 364 1195 6646
subst 6526 572 6511 6643 6647
subst 6525 364 6511 6648 1195
mp 6512 6522 6649
mp 1761 1195 6650
intro 6651
gen 6652
mp 6510 1195 6653
intro 6654
dne 6655
mp 37 1195 6656
intro 6657
gen 6658
mp 590 1195 6659
intro 6660
dne 6661
intro 6662
mp 598 1195 1195
intro 6664
intro 6665
mp 600 1195 6666
intro 6667
dne 6668
mp 598 6663 6669
intro 6670
mp 287 1195 1195
intro 6672
intro 6673
mp 600 1195 6674
intro 6675
dne 6676
mp 287 6671 6677
intro 6678
mp 601 6679 1195
intro 6680
mp 591 1195 1195
intro 6682
intro 6683
mp 593 1195 6684
intro 6685
dne 6686
mp 591 6681 6687
intro 6688
mp 586 1195 1195
intro 6690
intro 6691
mp 593 1195 6692
intro 6693
dne 6694
mp 586 6689 6695
intro 6696
mp 594 6697 1195
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
mp 607 6508 6704
intro 6705
s 6524
+ 6707 1
= 6708 6524
imp 6709 89
all 6710
imp 6711 89
spec 181 569 1195
+ 6539 1
= 6714 6524
imp 6715 89
all 6716
imp 6717 89
= 6708 6539
imp 6719 89
all 6720
imp 6721 89
* 925 112
+ 6723 364
s 6724
+ 6725 1
* 925 17
+ 6727 127
= 6726 6728
imp 6729 89
all 6730
imp 6731 89
+ 6728 1
= 6733 5
imp 6734 89
all 6735
imp 6736 89
= 6726 5
imp 6738 89
all 6739
imp 6740 89
imp 6737 6741
imp 6732 6742
* 1223 127
+ 6744 512
s 6745
+ 6746 1
= 6747 17
imp 6748 89
all 6749
imp 6750 89
= 6747 5
imp 6752 89
all 6753
imp 6754 89
imp 108 6755
imp 6751 6756
all 6757
s 569
spec 125 6759 1195
spec 6758 572 6760
spec 6743 569 6761
+ 6523 563
+ 6763 1
= 6764 6539
imp 6765 89
all 6766
imp 6767 89
= 6708 6763
imp 6769 89
all 6770
imp 6771 89
+ 6723 925
= 6726 6773
imp 6774 89
all 6775
imp 6776 89
+ 6773 1
= 6778 5
imp 6779 89
all 6780
imp 6781 89
imp 6782 6741
imp 6777 6783
+ 568 561
spec 6758 6785 6760
spec 6784 572 6786
+ 6523 561
+ 6788 1
= 6789 6763
imp 6790 89
all 6791
imp 6792 89
= 6708 6788
imp 6794 89
all 6795
imp 6796 89
+ 6723 563
= 6726 6798
imp 6799 89
all 6800
imp 6801 89
+ 6798 1
= 6803 5
imp 6804 89
all 6805
imp 6806 89
imp 6807 6741
imp 6802 6808
+ 568 283
spec 6758 6810 6760
spec 6809 6785 6811
= 6759 6810
= 6707 1
imp 6814 6741
spec 110 6759 1195
spec 6815 6810 6816
= 1 6788
addS 568 112
law 6819
refl 6810
law 6821
subst 6818 6810 6759 6820 6822
mp 6813 6817 6823
mp 6797 6812 6824
+ 6523 1
= 6826 6523
imp 6827 89
all 6828
imp 6829 89
+ 6723 1
= 6831 6723
imp 6832 89
all 6833
imp 6834 89
+ 6723 5
= 6803 6836
imp 6837 89
all 6838
imp 6839 89
imp 3418 6840
imp 6835 6841
+ 6744 1
= 6843 6744
imp 6844 89
all 6845
imp 6846 89
+ 6744 17
+ 6848 1
+ 6744 5
= 6849 6850
imp 6851 89
all 6852
imp 6853 89
imp 108 6854
imp 6847 6855
all 6856
* 1209 364
+ 6858 1
= 6859 112
imp 6860 89
all 6861
imp 6862 89
+ 6858 17
+ 6864 1
= 6865 135
imp 6866 89
all 6867
imp 6868 89
imp 108 6869
imp 6863 6870
all 6871
all 6872
spec 144 568 1195
spec 6873 568 6874
spec 6857 283 6875
spec 6842 561 6876
spec 92 568 1195
mp 6830 6877 6878
mp 567 6879 1195
mp 6793 6825 6880
mp 6772 6787 6881
+ 1079 1
= 6883 6539
imp 6884 89
all 6885
imp 6886 89
= 6764 1079
imp 6888 89
all 6889
imp 6890 89
= 6778 6727
imp 6892 89
all 6893
imp 6894 89
+ 6727 1
= 6896 5
imp 6897 89
all 6898
imp 6899 89
imp 6900 6782
imp 6895 6901
+ 6744 1223
+ 6903 1
= 6904 17
imp 6905 89
all 6906
imp 6907 89
= 6904 5
imp 6909 89
all 6910
imp 6911 89
imp 108 6912
imp 6908 6913
all 6914
spec 125 6785 1195
spec 6915 571 6916
spec 6902 572 6917
* 563 168
+ 6919 1
= 6920 1079
imp 6921 89
all 6922
imp 6923 89
= 6764 6919
imp 6925 89
all 6926
imp 6927 89
* 925 283
= 6778 6929
imp 6930 89
all 6931
imp 6932 89
+ 6929 1
= 6934 5
imp 6935 89
all 6936
imp 6937 89
imp 6938 6782
imp 6933 6939
* 561 6
spec 6915 6941 6916
spec 6940 571 6942
= 6785 6941
= 6763 1
imp 6945 6782
spec 110 6785 1195
spec 6946 6941 6947
= 1 6919
mulS 561 5
law 6950
refl 6941
law 6952
subst 6949 6941 6785 6951 6953
mp 6944 6948 6954
mp 6928 6943 6955
= 1204 563
imp 6957 89
all 6958
imp 6959 89
= 6934 1110
imp 6961 89
all 6962
imp 6963 89
imp 1545 6964
imp 3355 6965
* 1223 17
+ 6967 1
= 6968 4718
imp 6969 89
all 6970
imp 6971 89
imp 108 6972
imp 3359 6973
all 6974
= 3921 112
imp 6976 89
all 6977
imp 6978 89
* 1209 17
+ 6980 1
= 6981 148
imp 6982 89
all 6983
imp 6984 89
imp 108 6985
imp 6979 6986
all 6987
all 6988
spec 157 561 1195
spec 6989 561 6990
spec 6975 6 6991
spec 6966 1 6992
spec 92 561 1195
mp 6960 6993 6994
mp 186 6995 1195
mp 6924 6956 6996
mp 6891 6918 6997
= 572 572
spec 6885 17 1195
mp 6999 7000 6646
intro 7001
mp 6887 6998 7002
mp 6768 6882 7003
mp 6722 6762 7004
= 572 569
= 6539 1
imp 7007 6737
spec 110 572 1195
spec 7008 569 7009
= 1 6524
refl 569
law 7012
subst 7011 569 364 1195 7013
subst 7007 364 569 7014 1195
mp 7006 7010 7015
mp 6718 7005 7016
mp 6712 6713 7017
intro 7018
imp 204 89
spec 559 1 1195
spec 558 5 7021
mp 7020 7022 1195
mp 186 7019 7023
intro 7024
dne 7025
intro 7026
intro 7027
intro 7028
gen 7029
gen 7030
gen 7031
gen 7032
gen 7033
gen 7034
mp 582 6706 7035
intro 7036
imp 842 89
spec 210 1 1195
spec 209 5 7039
imp 272 264
spec 206 5 1195
spec 7041 1 7042
mp 200 7043 1195
mp 204 7040 7044
imp 1540 121
spec 110 5 1195
spec 7046 1 7047
subst 842 1 5 1195 1706
mp 104 7048 7049
mp 108 1195 7050
intro 7051
mp 7038 7045 7052
intro 7053
gen 7054
gen 7055
mp 560 7037 7056
intro 7057
+ 5 317
= 7059 127
spec 5996 317 1195
* 5 428
+ 17 7062
= 7063 1
= 25 42
spec 15 5 1195
spec 7065 317 7066
subst 7064 318 127 6483 7067
mp 7060 7061 7068
intro 7069
mp 5998 1195 7070
intro 7071
gen 7072
mp 321 6476 7073
intro 7074
dne 7075
intro 7076
gen 7077
gen 7078
gen 7079
gen 7080
mp 557 7058 7081
intro 7082
* 2102 1
* 1822 17
s 7085
= 7084 7086
imp 7087 89
all 7088
imp 7089 89
imp 879 7090
all 7091
imp 7092 89
all 7093
imp 204 368
imp 229 7095
all 7096
* 6 512
s 7098
* 7099 1
* 957 17
s 7101
= 7100 7102
imp 7103 89
all 7104
imp 7105 89
imp 423 7106
all 7107
imp 7108 89
all 7109
imp 7110 89
imp 7097 7111
imp 359 7112
spec 442 17 1195
spec 7113 5 7114
mp 493 7115 1195
mp 500 7116 1195
+ 1827 112
= 5 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 6351 7123
imp 7124 89
imp 699 5565
imp 683 7126
all 7127
all 7128
imp 7129 89
imp 7125 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
s 6478
* 427 364
+ 7137 17
* 7136 7138
+ 364 7139
= 7140 462
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 460 7145
imp 7146 89
* 5876 112
s 7148
* 5875 519
+ 7150 127
* 7149 7151
+ 519 7152
= 7153 521
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 518 7158
imp 7159 89
imp 528 7160
imp 511 7161
all 7162
all 7163
imp 7164 89
imp 7147 7165
imp 7166 89
s 308
* 302 127
+ 7169 5
* 7168 7170
+ 127 7171
spec 7133 7172 1195
= 25 427
imp 7174 89
all 7175
imp 7176 89
imp 121 1553
spec 175 5 1195
spec 7178 302 7179
= 128 427
imp 7181 89
all 7182
imp 7183 89
= 113 364
imp 7185 89
all 7186
imp 7187 89
imp 3333 121
imp 7188 7189
= 128 17
imp 7191 89
all 7192
imp 7193 89
imp 108 635
imp 7194 7195
all 7196
spec 125 5 1195
spec 7197 112 7198
spec 7190 302 7199
mp 866 7200 1195
* 51 127
+ 7202 1
= 7203 427
imp 7204 89
all 7205
imp 7206 89
= 128 7202
imp 7208 89
all 7209
imp 7210 89
* 51 364
= 3282 7212
imp 7213 89
all 7214
imp 7215 89
+ 7212 1
= 7217 5
imp 7218 89
all 7219
imp 7220 89
imp 7221 3333
imp 7216 7222
= 2814 17
imp 7224 89
all 7225
imp 7226 89
imp 108 5368
imp 7227 7228
all 7229
spec 125 112 1195
spec 7230 2337 7231
spec 7223 302 7232
= 112 2337
imp 3962 3333
spec 110 112 1195
spec 7235 2337 7236
= 1 7202
spec 56 112 1195
refl 2337
law 7240
subst 7238 2337 112 7239 7241
mp 7234 7237 7242
mp 7211 7233 7243
= 128 127
imp 7245 89
all 7246
imp 7247 89
= 216 283
imp 7249 89
all 7250
imp 7251 89
= 216 561
imp 7253 89
all 7254
imp 7255 89
= 7217 568
imp 7257 89
all 7258
imp 7259 89
imp 3333 7260
imp 7256 7261
= 216 563
imp 7263 89
all 7264
imp 7265 89
+ 2288 1
= 7267 1079
imp 7268 89
all 7269
imp 7270 89
imp 108 7271
imp 7266 7272
all 7273
= 7267 148
imp 7275 89
all 7276
imp 7277 89
imp 108 7278
imp 493 7279
all 7280
all 7281
spec 157 51 1195
spec 7282 168 7283
spec 7274 112 7284
spec 7262 112 7285
spec 220 17 1195
mp 7252 7286 7287
spec 92 112 1195
mp 7248 7288 7289
mp 7207 7244 7290
mp 7184 7201 7291
mp 7177 7180 7292
mp 460 1195 7293
* 1 7170
+ 7295 127
* 7296 303
+ 7297 5
= 7172 7298
spec 7142 7296 1195
s 470
* 7301 7138
+ 364 7302
* 1 7138
+ 7304 364
* 7305 428
+ 7306 17
= 7303 7307
s 6352
* 1821 512
+ 7310 5
* 7309 7311
+ 512 7312
* 1 7311
+ 7314 512
* 7315 1822
+ 7316 5
= 7313 7317
all 7318
s 6371
* 5875 17
+ 7321 5
* 7320 7322
+ 17 7323
* 1 7322
+ 7325 17
* 7326 5876
+ 7327 5
= 7324 7328
all 7329
all 7330
spec 455 302 1195
spec 7331 127 7332
spec 7319 5 7333
spec 7308 1 7334
mp 7299 7300 7335
intro 7336
mp 7144 7294 7337
intro 7338
mp 7147 1195 7339
= 6418 7152
imp 7341 89
all 7342
imp 7343 89
* 759 1
= 7345 5
imp 7346 89
all 7347
imp 7348 89
+ 690 5
= 7350 2065
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 2064 7355
imp 7356 89
imp 7349 7357
imp 2072 7358
+ 7310 112
* 7086 7360
= 169 3507
imp 7362 89
all 7363
imp 7364 89
+ 3512 17
= 723 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
* 3507 1
= 7374 5
imp 7375 89
all 7376
imp 7377 89
+ 723 5
= 7379 7366
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7365 7384
imp 7385 89
imp 7378 7386
imp 7373 7387
all 7388
= 169 793
imp 7390 89
all 7391
imp 7392 89
+ 799 17
= 798 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7393 7399
imp 7400 89
* 793 1
= 7402 5
imp 7403 89
all 7404
imp 7405 89
+ 798 5
= 7407 7394
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7393 7412
imp 7413 89
imp 7406 7414
imp 7401 7415
all 7416
all 7417
= 1148 462
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 460 7423
imp 7424 89
+ 1148 5
= 7426 462
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 460 7431
imp 7432 89
imp 474 7433
imp 7425 7434
all 7435
all 7436
all 7437
spec 488 512 1195
spec 7438 364 7439
spec 7418 5 7440
spec 7389 1 7441
spec 7359 7361 7442
mp 528 7443 1195
= 6418 7149
imp 7445 89
all 7446
imp 7447 89
* 925 519
s 7449
* 7450 127
s 7451
= 7345 7452
imp 7453 89
all 7454
imp 7455 89
* 7452 5
= 7345 7457
imp 7458 89
all 7459
imp 7460 89
imp 7456 7461
= 7374 17
imp 7463 89
all 7464
imp 7465 89
= 7374 69
imp 7467 89
all 7468
imp 7469 89
imp 7466 7470
all 7471
spec 249 2102 1195
spec 7472 7086 7473
spec 7462 7360 7474
* 6 519
s 7476
* 7477 1
= 7478 7452
imp 7479 89
all 7480
imp 7481 89
imp 1068 7482
spec 7483 5 1195
mp 511 7484 1195
mp 7448 7475 7485
mp 7344 7444 7486
intro 7487
intro 7488
gen 7489
gen 7490
mp 7164 7340 7491
intro 7492
mp 7167 7173 7493
intro 7494
mp 7135 1195 7495
intro 7496
gen 7497
mp 7094 7117 7498
intro 7499
dne 7500
intro 7501
intro 7502
intro 7503
gen 7504
gen 7505
gen 7506
gen 7507
mp 552 7083 7508
intro 7509
mp 460 1195 1195
intro 7511
intro 7512
mp 468 1195 7513
intro 7514
dne 7515
mp 460 1195 7516
mp 466 1195 1195
intro 7518
intro 7519
mp 468 1195 7520
intro 7521
dne 7522
+ 512 17
= 7524 7118
imp 7525 89
all 7526
imp 7527 89
= 6352 17
imp 7529 89
all 7530
+ 519 112
+ 5881 127
= 7532 7533
imp 7534 89
all 7535
imp 7536 89
* 8 1822
+ 7538 112
= 7524 7539
spec 7535 8 1195
* 18 5876
+ 7542 127
= 5619 7543
* 5 1822
+ 7545 112
refl 512
law 7547
subst 808 512 7546 1195 7548
* 17 5876
+ 7550 127
+ 7551 1
= 7552 7543
* 5876 5
= 1 7554
refl 6352
law 7556
subst 7555 6352 17 1195 7557
subst 891 17 6352 7558 2401
+ 7551 7554
= 7560 1
* 127 364
* 1 7562
* 1 364
* 5 7562
* 5 364
+ 7566 112
+ 7565 7567
+ 5 7568
+ 7564 7569
+ 7563 7570
+ 1 7571
= 1 7543
= 7543 1
+ 7565 7566
+ 5 7575
+ 7564 7576
+ 7563 7577
+ 1 7578
+ 7579 112
* 364 512
* 5 7581
* 5 512
* 17 7581
* 17 512
+ 7584 7585
+ 17 7586
+ 7583 7587
+ 7582 7588
+ 5 7589
+ 7590 127
= 7591 1
+ 7578 112
+ 1 7593
+ 7589 127
+ 5 7595
= 7596 8
= 7595 1
+ 7577 112
+ 7563 7599
+ 7588 127
+ 7582 7601
+ 7582 1
= 7602 7603
= 7601 1
+ 7576 112
+ 7564 7606
+ 7587 127
+ 7583 7608
+ 7583 1
= 7609 7610
= 7608 1
+ 7575 112
+ 5 7613
+ 7586 127
+ 17 7615
= 7616 25
+ 7586 1
+ 7585 1
+ 7584 7619
= 7618 7620
* 512 519
* 112 7622
+ 7623 5
+ 7624 1
+ 7623 8
= 7625 7626
all 7627
spec 23 7565 1195
spec 7628 7566 7629
spec 7621 112 7630
refl 7614
law 7632
subst 7617 7613 7568 7631 7633
+ 7587 1
+ 17 7618
= 7635 7636
+ 112 8
= 159 7638
all 7639
spec 23 5 1195
spec 7640 7575 7641
spec 7637 112 7642
subst 7612 7614 7569 7634 7643
refl 7607
law 7645
subst 7611 7606 7569 7644 7646
+ 7588 1
+ 7583 7635
= 7648 7649
* 17 519
+ 7651 5
+ 7652 1
+ 7651 8
= 7653 7654
all 7655
spec 23 7564 1195
spec 7656 7576 7657
spec 7650 112 7658
subst 7605 7607 7570 7647 7659
refl 7600
law 7661
subst 7604 7599 7570 7660 7662
+ 7589 1
+ 7582 7648
= 7664 7665
* 17 7622
+ 7667 5
+ 7668 1
+ 7667 8
= 7669 7670
all 7671
spec 23 7563 1195
spec 7672 7577 7673
spec 7666 112 7674
subst 7598 7600 7571 7663 7675
refl 7594
law 7677
subst 7597 7593 7571 7676 7678
+ 7590 1
+ 5 7664
= 7680 7681
spec 23 1 1195
spec 22 7578 7683
spec 7682 112 7684
subst 7592 7594 7572 7679 7685
= 7543 6513
= 7542 1
+ 7562 364
+ 51 7689
* 13 7690
+ 5 17
+ 7581 512
+ 51 7693
* 7692 7694
= 7695 1
+ 7563 7564
+ 1 7697
+ 7698 7576
+ 7582 7583
+ 5 7700
+ 7701 7587
= 7702 1
+ 7697 7576
+ 1 7704
+ 7700 7587
+ 5 7706
= 7707 8
+ 7700 1
+ 7582 7610
= 7709 7710
spec 7672 7564 7673
spec 7711 7576 7712
refl 7705
law 7714
subst 7708 7704 7578 7713 7715
+ 7701 1
+ 5 7709
= 7717 7718
spec 22 7697 7683
spec 7719 7576 7720
subst 7703 7705 7579 7716 7721
* 1 7690
* 5 7690
+ 7723 7724
* 5 7694
* 17 7694
+ 7726 7727
= 7728 1
+ 7698 7724
+ 7701 7727
= 7731 7717
= 7727 1
* 5 51
* 5 7689
+ 7734 7735
* 17 51
* 17 7693
+ 7737 7738
= 7739 1
+ 5 7735
+ 17 7738
= 7742 25
+ 7581 1
* 17 7744
+ 7584 70
= 7745 7746
* 112 8
+ 148 238
= 7748 7749
all 7750
spec 74 5 1195
spec 7751 7562 7752
spec 7747 364 7753
refl 7741
law 7755
subst 7743 7735 7575 7754 7756
+ 1 7738
= 7739 7758
spec 53 5 1195
refl 7736
law 7761
subst 7759 7734 5 7760 7762
subst 7740 7741 7576 7757 7763
* 17 216
+ 7737 70
= 7765 7766
spec 7751 51 7752
spec 7767 7689 7768
subst 7733 7736 7576 7764 7769
refl 7730
law 7771
subst 7732 7724 7576 7770 7772
+ 1 7727
= 7728 7774
= 7726 1
* 1 7689
+ 52 7777
* 5 7693
+ 7734 7779
= 7780 1
+ 1 7777
+ 5 7779
= 7783 8
* 5 7744
+ 7582 59
= 7785 7786
spec 74 1 1195
spec 73 7562 7788
spec 7787 364 7789
refl 7782
law 7791
subst 7784 7777 7697 7790 7792
+ 1 7779
= 7780 7794
spec 53 1 1195
refl 7778
law 7797
subst 7795 52 1 7796 7798
subst 7781 7782 7698 7793 7799
* 5 216
+ 7734 59
= 7801 7802
spec 73 51 7788
spec 7803 7689 7804
subst 7776 7778 7698 7800 7805
refl 7725
law 7807
subst 7775 7723 7698 7806 7808
subst 7729 7730 7699 7773 7809
* 7692 1
+ 59 70
= 7811 7812
spec 80 1 1195
spec 79 5 7814
spec 7813 7690 7815
subst 7696 7725 7699 7810 7816
subst 7696 7699 7579 7722 7817
* 13 1822
* 7692 5876
= 7820 7811
= 5876 1
+ 7689 51
+ 7693 51
= 7824 1
+ 51 364
+ 7562 7826
+ 7581 216
+ 51 7744
= 7828 7829
+ 7622 8
+ 7622 1
+ 5 7832
= 7831 7833
all 7834
spec 34 7562 1195
spec 7835 51 7836
spec 7830 364 7837
+ 364 51
+ 7562 7839
+ 512 51
+ 7581 7841
= 7842 7744
+ 1 512
= 2814 7844
spec 15 364 1195
spec 7845 51 7846
refl 7840
law 7848
subst 7843 7839 7826 7847 7849
+ 7693 1
+ 7581 2814
= 7851 7852
+ 7622 5
+ 7854 1
= 7855 7831
all 7856
spec 23 7562 1195
spec 7857 364 7858
spec 7853 51 7859
subst 7825 7840 7827 7850 7860
subst 7825 7827 7690 7838 7861
s 7689
= 1 7824
+ 7689 0
s 7865
+ 7693 0
s 7867
= 7868 193
add0 7689
law 7870
refl 7866
law 7872
subst 7869 7865 7689 7871 7873
addS 7689 0
law 7875
subst 7825 7866 7863 7874 7876
refl 7823
law 7878
subst 7864 7823 7863 7877 7879
= 5876 193
= 5875 1
+ 51 127
* 7883 364
* 7826 512
= 7885 1
+ 364 7562
spec 7845 7562 7846
+ 7212 7562
* 51 512
+ 7890 7581
+ 1 7581
= 7891 7892
spec 56 364 1195
refl 7889
law 7895
subst 7893 7212 364 7894 7896
* 7826 1
* 364 1
+ 55 7899
= 7898 7900
+ 51 5
* 7902 1
+ 55 59
= 7903 7904
all 7905
spec 80 51 1195
spec 7906 127 7907
spec 7901 364 7908
subst 7886 7889 7887 7897 7909
subst 7886 7887 7689 7888 7910
* 1 512
= 5875 7912
= 563 1
+ 127 51
= 3282 6516
spec 15 127 1195
spec 7916 51 7917
= 1 7839
= 7839 1
+ 127 0
s 7921
+ 364 0
s 7923
= 7924 193
add0 127
law 7926
refl 7922
law 7928
subst 7925 7921 127 7927 7929
addS 127 0
law 7931
subst 7920 7922 561 7930 7932
refl 7915
law 7934
subst 7919 7915 561 7933 7935
subst 7914 7915 7883 7918 7936
refl 1821
law 7938
subst 7913 561 7883 7937 7939
subst 7882 7884 7689 7911 7940
refl 1822
law 7942
subst 7881 1821 7689 7941 7943
subst 7822 7863 7823 7880 7944
subst 7822 7823 7690 7862 7945
refl 7819
law 7947
subst 7821 1822 7690 7946 7948
= 7542 5881
spec 7065 1 7066
refl 7538
law 7952
subst 7950 8 13 7951 7953
subst 7688 7819 7691 7949 7954
subst 7688 7691 7579 7818 7955
refl 7539
law 7957
subst 7687 7538 7579 7956 7958
subst 7574 7580 7572 7686 7959
subst 7573 7539 7572 7960 7958
+ 7569 7698
+ 7585 127
+ 7584 7963
+ 17 7964
+ 7965 7701
= 7966 1
+ 7564 7568
+ 7563 7968
+ 1 7969
+ 5 7970
+ 7583 7964
+ 7582 7972
+ 5 7973
+ 17 7974
= 7975 1
+ 5 7969
+ 1 7977
+ 17 7973
+ 5 7979
= 7980 8
= 7979 1
+ 5 7968
+ 7563 7983
+ 17 7972
+ 7582 7985
= 7986 7603
+ 17 7610
+ 7583 25
= 7988 7989
+ 5 113
= 7638 7991
all 7992
spec 34 5 1195
spec 7993 7564 7994
spec 7990 7568 7995
refl 7984
law 7997
subst 7987 7983 7570 7996 7998
+ 17 7603
+ 7582 25
= 8000 8001
spec 7993 7563 7994
spec 8002 7968 8003
subst 7982 7984 7571 7999 8004
refl 7978
law 8006
subst 7981 7977 7571 8005 8007
spec 7993 1 7994
spec 32 7969 8009
subst 7976 7978 7572 8008 8010
+ 7568 7698
+ 5 8012
+ 7964 7701
+ 17 8014
= 8015 25
= 8014 1
+ 7564 7567
+ 7563 8018
+ 1 8019
+ 7565 8020
+ 7583 7963
+ 7582 8022
+ 5 8023
+ 7584 8024
= 8025 1
+ 7565 8019
+ 1 8027
+ 7584 8023
+ 5 8029
= 8030 8
= 8029 1
+ 7565 8018
+ 7563 8033
+ 7584 8022
+ 7582 8035
= 8036 7603
+ 7584 7610
+ 7584 1
+ 7583 8039
= 8038 8040
+ 7623 1
+ 5 8042
= 7626 8043
all 8044
spec 34 7565 1195
spec 8045 7564 8046
spec 8041 7567 8047
refl 8034
law 8049
subst 8037 8033 7968 8048 8050
+ 7584 7603
+ 7582 8039
= 8052 8053
spec 8045 7563 8046
spec 8054 8018 8055
subst 8032 8034 7969 8051 8056
refl 8028
law 8058
subst 8031 8027 7969 8057 8059
+ 7584 8
+ 5 8039
= 8061 8062
spec 8045 1 8046
spec 8063 8019 8064
subst 8026 8028 7970 8060 8065
+ 7567 7698
+ 7565 8067
+ 7963 7701
+ 7584 8069
= 8070 8039
= 8069 1
+ 7564 112
+ 7563 8073
+ 1 8074
+ 7566 8075
+ 7583 127
+ 7582 8077
+ 5 8078
+ 7585 8079
= 8080 1
+ 7566 8074
+ 1 8082
+ 7585 8078
+ 5 8084
= 8085 8
= 8084 1
+ 7566 8073
+ 7563 8088
+ 7585 8077
+ 7582 8090
= 8091 7603
+ 7585 7610
+ 7583 7619
= 8093 8094
* 112 519
+ 8096 8
+ 8096 1
+ 5 8098
= 8097 8099
all 8100
spec 34 7566 1195
spec 8101 7564 8102
spec 8095 112 8103
refl 8089
law 8105
subst 8092 8088 8018 8104 8106
+ 7585 7603
+ 7582 7619
= 8108 8109
spec 8101 7563 8102
spec 8110 8073 8111
subst 8087 8089 8019 8107 8112
refl 8083
law 8114
subst 8086 8082 8019 8113 8115
+ 7585 8
+ 5 7619
= 8117 8118
spec 8101 1 8102
spec 8119 8074 8120
subst 8081 8083 8020 8116 8121
+ 112 7698
+ 7566 8123
+ 127 7701
+ 7585 8125
= 8126 7619
= 8125 1
+ 112 7697
+ 1 8129
+ 127 7700
+ 5 8131
= 8132 8
= 8131 1
+ 112 7564
+ 7563 8135
+ 127 7583
+ 7582 8137
= 8138 7603
= 128 6513
spec 15 112 1195
spec 8140 7564 8141
refl 8136
law 8143
subst 8139 8135 8073 8142 8144
+ 127 7603
+ 7582 128
= 8146 8147
+ 364 8
+ 5 3282
= 8149 8150
all 8151
spec 34 112 1195
spec 8152 7563 8153
spec 8148 7564 8154
subst 8134 8136 8074 8145 8155
refl 8130
law 8157
subst 8133 8129 8074 8156 8158
+ 127 8
+ 5 128
= 8160 8161
spec 8152 1 8153
spec 8162 7697 8163
subst 8128 8130 8075 8159 8164
refl 8124
law 8166
subst 8127 8123 8075 8165 8167
+ 7963 1
+ 7585 128
= 8169 8170
+ 8096 5
+ 8172 1
= 8173 8097
all 8174
spec 23 7566 1195
spec 8175 112 8176
spec 8171 7698 8177
subst 8072 8124 8076 8168 8178
subst 8072 8076 8020 8122 8179
refl 8068
law 8181
subst 8071 8067 8020 8180 8182
+ 7964 1
+ 7584 8169
= 8184 8185
spec 7628 7567 7629
spec 8186 7698 8187
subst 8017 8068 8021 8183 8188
subst 8017 8021 7970 8066 8189
refl 8013
law 8191
subst 8016 8012 7970 8190 8192
+ 7965 1
+ 17 8184
= 8194 8195
spec 7640 7568 7641
spec 8196 7698 8197
subst 7967 8013 7971 8193 8198
subst 7967 7971 7572 8011 8199
+ 7569 6352
+ 7965 7554
= 8202 8194
= 7554 1
* 7690 1
* 7694 5
= 8206 1
* 7689 1
+ 55 8208
* 51 5
* 7693 5
+ 8210 8211
= 8212 1
+ 1 8208
+ 5 8211
= 8215 8
= 8211 1
* 7562 1
+ 8218 7899
* 7581 5
* 512 5
+ 8220 8221
= 8222 1
+ 7563 7899
+ 7582 8221
= 8225 7603
* 512 1
= 8227 7912
spec 66 364 1195
spec 8228 1 8229
refl 8224
law 8231
subst 8226 7899 7564 8230 8232
+ 1 8221
= 8222 8234
= 8220 1
* 127 7564
* 364 7583
= 8238 1
* 1 127
* 8240 364
* 7566 1
* 5 7899
= 8242 8243
spec 86 1 1195
spec 85 127 8245
spec 8244 364 8246
* 127 1
* 8248 364
* 364 5
* 8250 512
= 8251 7912
= 7899 7564
spec 66 127 1195
spec 8253 1 8254
refl 8249
law 8256
subst 8252 8248 8240 8255 8257
= 1 8251
* 8250 1
* 364 59
= 8260 8261
* 8221 1
* 512 59
= 8263 8264
all 8265
spec 86 127 1195
spec 8266 1 8267
spec 8262 364 8268
subst 8259 8249 8237 8269 8257
subst 8239 8249 8241 8258 8270
subst 8239 8241 7563 8247 8271
* 127 7899
* 364 8221
= 8274 7899
refl 8273
law 8276
subst 8275 7899 7564 8230 8277
* 7581 1
* 364 8227
= 8279 8280
spec 8266 364 8267
spec 8281 1 8282
subst 8236 8273 8237 8278 8283
subst 8236 8237 7563 8272 8284
refl 8219
law 8286
subst 8235 8218 7563 8285 8287
subst 8223 8224 7697 8233 8288
* 7693 1
+ 8279 8227
= 8290 8291
* 7854 1
* 7622 1
+ 8294 59
= 8293 8295
all 8296
spec 80 7562 1195
spec 8297 364 8298
spec 8292 1 8299
subst 8217 8219 7697 8289 8300
refl 8214
law 8302
subst 8216 8208 7697 8301 8303
+ 1 8211
= 8212 8305
spec 56 1 1195
refl 8209
law 8308
subst 8306 55 1 8307 8309
subst 8213 8214 7698 8304 8310
* 7694 1
+ 55 8290
= 8312 8313
spec 7906 7689 7907
spec 8314 1 8315
subst 8207 8209 7698 8311 8316
= 7554 64
subst 8318 1822 7690 7946 7557
subst 8204 8205 7698 8317 8319
refl 8201
law 8321
subst 8203 6352 7698 8320 8322
+ 1 7554
= 7560 8324
= 7551 1
= 7551 6513
= 7550 1
= 7550 70
refl 7545
law 8330
subst 8329 1822 7690 7946 8331
subst 8328 7724 7576 7770 8332
refl 7546
law 8334
subst 8327 7545 7576 8333 8335
subst 8326 7606 7569 7644 8336
+ 7546 6352
refl 8338
law 8339
subst 8325 7546 7569 8337 8340
subst 7561 8201 7962 8323 8341
subst 7561 7962 7572 8200 8342
subst 7561 7572 7539 7961 8343
subst 7553 6352 17 7559 8344
subst 7544 7546 512 7549 8345
mp 7540 7541 8346
intro 8347
mp 7537 1195 8348
intro 8349
gen 8350
mp 7531 1195 8351
intro 8352
dne 8353
mp 7528 1195 8354
intro 8355
gen 8356
mp 465 7523 8357
intro 8358
dne 8359
mp 479 7517 8360
intro 8361
intro 8362
intro 8363
gen 8364
gen 8365
gen 8366
gen 8367
gen 8368
mp 489 7510 8369
intro 8370
* 127 112
+ 8372 17
* 666 8373
+ 112 8374
= 8375 1
* 5 112
* 1 8377
* 17 112
* 1 8379
* 112 112
* 17 8381
* 1 8382
+ 17 8379
+ 5 8384
+ 8383 8385
+ 8380 8386
+ 8378 8387
+ 64 8388
* 5 8373
+ 8390 112
* 8391 561
+ 8392 17
= 1 8393
= 8393 1
+ 8383 8384
+ 8380 8396
+ 8378 8397
+ 64 8398
+ 8399 5
* 5 17
* 17 127
* 5 8402
* 112 127
* 5 8404
* 127 127
* 112 8406
* 5 8407
+ 112 8404
+ 8408 8409
+ 8405 8410
+ 8403 8411
+ 8401 8412
+ 8413 17
= 8414 1
+ 8398 5
+ 64 8416
+ 8412 17
+ 8401 8418
+ 8401 1
= 8419 8420
= 8418 1
+ 8397 5
+ 8378 8423
+ 8411 17
+ 8403 8425
+ 8403 1
= 8426 8427
= 8425 1
+ 8396 5
+ 8380 8430
+ 8410 17
+ 8405 8432
+ 8405 1
= 8433 8434
= 8432 1
+ 8384 5
+ 8383 8437
+ 8409 17
+ 8408 8439
+ 8408 1
= 8440 8441
= 8439 1
+ 5 8379
+ 17 8444
+ 112 25
+ 17 113
= 8446 8447
all 8162
spec 34 17 1195
spec 8449 5 8450
spec 8448 8379 8451
+ 8379 5
+ 17 8453
+ 8404 17
+ 112 8455
= 8456 113
+ 8404 1
+ 1 8404
= 8458 8459
spec 15 8379 1195
spec 8460 5 8461
refl 8454
law 8463
subst 8457 8453 8444 8462 8464
+ 8409 1
+ 112 8458
= 8466 8467
+ 5429 1
= 8469 8160
all 8470
spec 23 17 1195
spec 8471 8379 8472
spec 8468 5 8473
subst 8443 8454 8445 8465 8474
subst 8443 8445 8385 8452 8475
refl 8438
law 8477
subst 8442 8437 8385 8476 8478
+ 8410 1
+ 8408 8466
= 8480 8481
* 364 364
* 127 8483
* 17 8484
+ 8485 5
+ 8486 1
+ 8485 8
= 8487 8488
all 8489
spec 23 8383 1195
spec 8490 8384 8491
spec 8482 5 8492
subst 8436 8438 8386 8479 8493
refl 8431
law 8495
subst 8435 8430 8386 8494 8496
+ 8411 1
+ 8405 8480
= 8498 8499
* 17 7562
+ 8501 5
+ 8502 1
+ 8501 8
= 8503 8504
all 8505
spec 23 8380 1195
spec 8506 8396 8507
spec 8500 5 8508
subst 8429 8431 8387 8497 8509
refl 8424
law 8511
subst 8428 8423 8387 8510 8512
+ 8412 1
+ 8403 8498
= 8514 8515
* 112 364
* 17 8517
+ 8518 5
+ 8519 1
+ 8518 8
= 8520 8521
all 8522
spec 23 8378 1195
spec 8523 8397 8524
spec 8516 5 8525
subst 8422 8424 8388 8513 8526
refl 8417
law 8528
subst 8421 8416 8388 8527 8529
+ 8413 1
+ 8401 8514
= 8531 8532
+ 8453 1
+ 8379 8
= 8534 8535
all 8536
spec 23 64 1195
spec 8537 8398 8538
spec 8533 5 8539
subst 8415 8417 8389 8530 8540
= 8393 42
= 8392 1
+ 8380 17
+ 64 8544
+ 51 112
* 8545 8546
+ 8405 112
+ 8401 8548
* 8549 7883
= 8550 1
+ 64 8378
+ 8552 8397
+ 8401 8403
+ 8554 1
+ 8401 8427
= 8555 8556
spec 8537 8378 8538
spec 8557 8397 8558
* 64 8546
* 8544 8546
+ 8560 8561
* 8401 7883
* 8548 7883
+ 8563 8564
= 8565 1
+ 8552 8561
+ 8554 8564
= 8568 8555
= 8564 1
+ 8380 8383
+ 8571 8384
+ 8405 8408
+ 8573 1
+ 8405 8441
= 8574 8575
spec 8506 8383 8507
spec 8576 8384 8577
* 8380 8546
* 17 8546
+ 8579 8580
* 8405 7883
* 112 7883
+ 8582 8583
= 8584 1
+ 8571 8580
+ 8573 8583
= 8587 8574
= 8583 1
+ 7737 8379
* 112 51
+ 8591 8404
= 8592 8459
spec 53 17 1195
refl 8590
law 8595
subst 8593 7737 17 8594 8596
* 112 216
+ 8591 238
= 8598 8599
* 127 8
* 127 5
+ 8602 8248
= 8601 8603
all 8604
spec 74 17 1195
spec 8605 51 8606
spec 8600 112 8607
subst 8589 8590 8384 8597 8608
refl 8586
law 8610
subst 8588 8580 8384 8609 8611
+ 1 8583
= 8584 8613
= 8582 1
* 8380 51
* 8380 112
+ 8616 8617
* 8405 51
* 8405 127
+ 8619 8620
= 8621 1
+ 8380 8617
+ 8405 8620
= 8624 8434
= 8620 1
* 8379 112
* 1 8627
* 8404 127
* 5 8629
= 8630 59
* 8404 1
* 112 8248
= 8632 8633
* 8602 1
* 127 59
= 8635 8636
all 8637
spec 86 17 1195
spec 8638 112 8639
spec 8634 112 8640
refl 8628
law 8642
subst 8631 8627 8382 8641 8643
* 8405 1
* 5 8632
= 8645 8646
spec 85 8379 8245
spec 8647 112 8648
subst 8626 8628 8383 8644 8649
refl 8623
law 8651
subst 8625 8617 8383 8650 8652
+ 1 8620
= 8621 8654
spec 53 8380 1195
refl 8618
law 8657
subst 8655 8616 8380 8656 8658
subst 8622 8623 8571 8653 8659
* 8405 216
+ 8619 8645
= 8661 8662
* 8501 8
* 8501 5
* 8501 1
+ 8665 8666
= 8664 8667
all 8668
spec 74 8380 1195
spec 8669 51 8670
spec 8663 112 8671
subst 8615 8618 8571 8660 8672
refl 8581
law 8674
subst 8614 8579 8571 8673 8675
subst 8585 8586 8572 8612 8676
* 8548 1
+ 8645 238
= 8678 8679
* 8502 1
+ 8666 59
= 8681 8682
all 8683
spec 80 8380 1195
spec 8684 17 8685
spec 8680 8546 8686
subst 8570 8581 8572 8677 8687
subst 8570 8572 8397 8578 8688
refl 8567
law 8690
subst 8569 8561 8397 8689 8691
+ 1 8564
= 8565 8693
= 8563 1
* 64 51
* 64 112
+ 8696 8697
* 8401 51
* 8401 127
+ 8699 8700
= 8701 1
+ 64 8697
+ 8401 8700
= 8704 8420
* 8401 1
* 5 70
= 8706 8707
spec 85 5 8245
spec 8708 112 8709
refl 8703
law 8711
subst 8705 8697 8378 8710 8712
+ 1 8700
= 8701 8714
spec 53 64 1195
refl 8698
law 8717
subst 8715 8696 64 8716 8718
subst 8702 8703 8552 8713 8719
* 8401 216
+ 8699 8706
= 8721 8722
* 8379 8
* 8379 5
* 8379 1
+ 8725 8726
= 8724 8727
all 8728
spec 74 64 1195
spec 8729 51 8730
spec 8723 112 8731
subst 8695 8698 8552 8720 8732
refl 8562
law 8734
subst 8694 8560 8552 8733 8735
subst 8566 8567 8553 8692 8736
* 8549 1
+ 8706 8678
= 8738 8739
* 8453 1
+ 8726 59
= 8741 8742
all 8743
spec 80 64 1195
spec 8744 8544 8745
spec 8740 8546 8746
subst 8551 8562 8553 8737 8747
subst 8551 8553 8399 8559 8748
* 8545 283
* 8549 561
= 8751 8738
= 561 1
+ 112 51
spec 8140 51 8141
= 1 7915
= 7915 1
+ 112 0
s 8758
= 7922 193
add0 112
law 8761
refl 8759
law 8763
subst 8760 8758 112 8762 8764
addS 112 0
law 8766
subst 8757 8759 283 8765 8767
refl 8754
law 8769
subst 8756 8754 283 8768 8770
subst 8753 8754 8546 8755 8771
refl 8750
law 8773
subst 8752 283 8546 8772 8774
* 1 561
= 8392 8776
= 8391 1
+ 64 8380
+ 8779 17
+ 8401 8405
+ 8781 1
+ 8401 8434
= 8782 8783
spec 8537 8380 8538
spec 8784 17 8785
= 8391 5619
= 8390 1
* 1 8444
* 5 25
+ 8401 59
= 8790 8791
spec 73 5 7788
spec 8792 8379 8793
= 8390 59
= 8373 1
= 8373 42
= 8248 8240
spec 66 112 1195
spec 8798 17 8799
refl 445
law 8801
subst 8797 348 8379 8800 8802
subst 8796 8453 8444 8462 8803
refl 448
law 8805
subst 8795 445 8444 8804 8806
subst 8788 8789 8779 8794 8807
refl 449
law 8809
subst 8787 448 8779 8808 8810
subst 8778 8780 8545 8786 8811
refl 450
law 8813
subst 8777 449 8545 8812 8814
subst 8543 8750 8547 8775 8815
subst 8543 8547 8399 8749 8816
refl 451
law 8818
subst 8542 450 8399 8817 8819
subst 8395 8400 8389 8541 8820
subst 8394 451 8389 8821 8819
+ 8383 8444
+ 8380 8823
+ 8378 8824
+ 64 8825
+ 17 8826
+ 17 8404
+ 8408 8828
+ 8405 8829
+ 8403 8830
+ 8401 8831
+ 112 8832
= 8833 1
+ 17 8825
+ 64 8835
+ 112 8831
+ 8401 8837
= 8838 8420
= 8837 1
+ 17 8824
+ 8378 8841
+ 112 8830
+ 8403 8843
= 8844 8427
= 8843 1
+ 17 8823
+ 8380 8847
+ 112 8829
+ 8405 8849
= 8850 8434
= 8849 1
+ 8383 8445
+ 112 8828
+ 8408 8854
= 8855 8441
refl 8853
law 8857
subst 8856 8445 8385 8452 8858
+ 112 8441
+ 8408 113
= 8860 8861
spec 8449 8383 8450
spec 8862 8444 8863
subst 8852 8853 8386 8859 8864
refl 8848
law 8866
subst 8851 8847 8386 8865 8867
+ 112 8434
+ 8405 113
= 8869 8870
spec 8449 8380 8450
spec 8871 8823 8872
subst 8846 8848 8387 8868 8873
refl 8842
law 8875
subst 8845 8841 8387 8874 8876
+ 112 8427
+ 8403 113
= 8878 8879
spec 8449 8378 8450
spec 8880 8824 8881
subst 8840 8842 8388 8877 8882
refl 8836
law 8884
subst 8839 8835 8388 8883 8885
+ 112 8420
+ 8401 113
= 8887 8888
spec 8449 64 8450
spec 8889 8825 8890
subst 8834 8836 8389 8886 8891
= 8375 113
= 8374 1
* 1 112
+ 1 8895
+ 51 8896
* 8897 8444
* 5 127
+ 5 8899
+ 51 8900
* 8901 8828
= 8902 1
+ 8378 8571
+ 64 8904
+ 8444 8905
+ 8403 8573
+ 8401 8907
+ 8828 8908
= 8909 1
+ 8383 8379
+ 8380 8911
+ 8378 8912
+ 64 8913
+ 5 8914
+ 8408 8404
+ 8405 8916
+ 8403 8917
+ 8401 8918
+ 17 8919
= 8920 1
+ 5 8913
+ 64 8922
+ 17 8918
+ 8401 8924
= 8925 8420
= 8924 1
+ 5 8912
+ 8378 8928
+ 17 8917
+ 8403 8930
= 8931 8427
= 8930 1
+ 5 8911
+ 8380 8934
+ 17 8916
+ 8405 8936
= 8937 8434
+ 17 8441
+ 8408 25
= 8939 8940
spec 7993 8383 7994
spec 8941 8379 8942
refl 8935
law 8944
subst 8938 8934 8823 8943 8945
+ 17 8434
+ 8405 25
= 8947 8948
spec 7993 8380 7994
spec 8949 8911 8950
subst 8933 8935 8824 8946 8951
refl 8929
law 8953
subst 8932 8928 8824 8952 8954
+ 17 8427
+ 8403 25
= 8956 8957
spec 7993 8378 7994
spec 8958 8912 8959
subst 8927 8929 8825 8955 8960
refl 8923
law 8962
subst 8926 8922 8825 8961 8963
+ 17 8420
+ 8401 25
= 8965 8966
spec 7993 64 7994
spec 8967 8913 8968
subst 8921 8923 8826 8964 8969
+ 8379 8905
+ 5 8971
+ 8404 8908
+ 17 8973
= 8974 25
= 8973 1
+ 8379 8904
+ 64 8977
+ 8404 8907
+ 8401 8979
= 8980 8420
= 8979 1
+ 8379 8571
+ 8378 8983
+ 8404 8573
+ 8403 8985
= 8986 8427
= 8985 1
+ 8379 8383
+ 8380 8989
+ 8404 8408
+ 8405 8991
= 8992 8434
spec 8460 8383 8461
refl 8990
law 8995
subst 8993 8989 8911 8994 8996
+ 8404 8434
+ 8405 8458
= 8998 8999
+ 7562 8
+ 7562 1
+ 5 9002
= 9001 9003
all 9004
spec 34 8379 1195
spec 9005 8380 9006
spec 9000 8383 9007
subst 8988 8990 8912 8997 9008
refl 8984
law 9010
subst 8987 8983 8912 9009 9011
+ 8404 8427
+ 8403 8458
= 9013 9014
spec 9005 8378 9006
spec 9015 8571 9016
subst 8982 8984 8913 9012 9017
refl 8978
law 9019
subst 8981 8977 8913 9018 9020
+ 8404 8420
+ 8401 8458
= 9022 9023
spec 9005 64 9006
spec 9024 8904 9025
subst 8976 8978 8914 9021 9026
refl 8972
law 9028
subst 8975 8971 8914 9027 9029
+ 8828 1
+ 17 8458
= 9031 9032
spec 7640 8379 7641
spec 9033 8905 9034
subst 8910 8972 8915 9030 9035
subst 8910 8915 8826 8970 9036
* 51 8444
* 8896 8444
+ 9038 9039
* 51 8828
* 8900 8828
+ 9041 9042
= 9043 1
+ 8444 9039
+ 8828 9042
= 9046 9031
= 9042 1
+ 8378 8383
+ 8779 9049
+ 8403 8408
+ 8781 9051
= 9052 1
+ 8380 9049
+ 64 9054
+ 8405 9051
+ 8401 9056
= 9057 8420
+ 8405 8427
+ 8403 8434
= 9059 9060
+ 8501 1
+ 5 9062
= 8504 9063
all 9064
spec 34 8380 1195
spec 9065 8378 9066
spec 9061 8383 9067
refl 9055
law 9069
subst 9058 9054 8904 9068 9070
spec 8784 9049 8785
subst 9053 9055 8905 9071 9072
* 8895 8444
+ 8789 9074
* 5 8828
* 8899 8828
+ 9076 9077
= 9078 1
+ 8779 9074
+ 8781 9077
= 9081 8782
= 9077 1
* 8895 5
* 8895 8379
+ 9084 9085
* 8899 17
* 8899 8404
+ 9087 9088
= 9089 1
+ 8378 9085
+ 8403 9088
= 9092 8427
= 9088 1
* 112 8379
* 1 9095
* 127 8404
* 5 9097
= 9098 59
= 9097 1
* 348 112
* 8372 127
= 9102 8240
refl 9101
law 9104
subst 9103 348 8379 8800 9105
= 1 9102
* 8372 1
* 127 238
= 9108 9109
all 8262
spec 86 112 1195
spec 9111 17 9112
spec 9110 112 9113
subst 9107 9101 9095 9114 9105
subst 9100 9101 8627 9106 9115
subst 9100 8627 8382 8641 9116
refl 9096
law 9118
subst 9099 9095 8382 9117 9119
* 8899 1
* 5 8248
= 9121 9122
spec 85 112 8245
spec 9123 8379 9124
subst 9094 9096 8383 9120 9125
refl 9091
law 9127
subst 9093 9085 8383 9126 9128
+ 1 9088
= 9089 9130
= 9087 1
* 1 148
* 5 146
= 9134 59
spec 8798 5 8799
refl 9133
law 9137
subst 9135 148 8377 9136 9138
spec 9123 5 9124
subst 9132 9133 8378 9139 9140
refl 9086
law 9142
subst 9131 9084 8378 9141 9143
subst 9090 9091 9049 9129 9144
* 8899 25
+ 9087 9121
= 9146 9147
* 17 364
* 9149 8
* 9149 5
* 9149 1
+ 9151 9152
= 9150 9153
all 9154
spec 74 8895 1195
spec 9155 5 9156
spec 9148 8379 9157
subst 9083 9086 9049 9145 9158
refl 9080
law 9160
subst 9082 9074 9049 9159 9161
+ 1 9077
= 9078 9163
refl 9075
law 9165
subst 9164 8789 8779 8794 9166
subst 9079 9080 9050 9162 9167
* 8900 1
+ 59 9121
= 9169 9170
spec 79 8895 7814
spec 9171 8444 9172
subst 9048 9075 9050 9168 9173
subst 9048 9050 8905 9073 9174
refl 9045
law 9176
subst 9047 9039 8905 9175 9177
+ 1 9042
= 9043 9179
= 9041 1
* 51 8379
+ 8210 9182
* 51 8404
+ 2288 9184
= 9185 1
+ 5 9182
+ 17 9184
= 9188 25
spec 56 8379 1195
refl 9187
law 9191
subst 9189 9182 8379 9190 9192
+ 1 9184
= 9185 9194
spec 56 5 1195
refl 9183
law 9197
subst 9195 8210 5 9196 9198
subst 9186 9187 8444 9193 9199
* 51 25
+ 2288 55
= 9201 9202
* 51 8
+ 8210 55
= 9204 9205
all 9206
spec 74 51 1195
spec 9207 5 9208
spec 9203 8379 9209
subst 9181 9183 8444 9200 9210
refl 9040
law 9212
subst 9180 9038 8444 9211 9213
subst 9044 9045 8906 9178 9214
* 8901 1
+ 55 9169
= 9216 9217
spec 7906 8896 7907
spec 9218 8444 9219
subst 8903 9040 8906 9215 9220
subst 8903 8906 8826 9037 9221
* 8897 445
* 8901 8373
= 9224 9216
refl 9223
law 9226
subst 9225 445 8444 8804 9227
* 1 8373
= 8374 9229
= 666 1
+ 8896 51
+ 8900 51
= 9233 1
+ 51 8895
+ 1 9235
+ 5 216
+ 51 8
= 9237 9238
spec 34 1 1195
spec 33 51 9240
spec 9239 8895 9241
+ 8895 51
+ 1 9243
+ 8899 51
+ 5 9245
= 9246 8
+ 8899 1
+ 1 8899
= 9248 9249
spec 15 8895 1195
spec 9250 51 9251
refl 9244
law 9253
subst 9247 9243 9235 9252 9254
+ 8900 1
+ 5 9248
= 9256 9257
spec 22 8895 7683
spec 9258 51 9259
subst 9234 9244 9236 9255 9260
subst 9234 9236 8897 9242 9261
s 8896
= 1 9233
+ 8896 0
s 9265
+ 8900 0
s 9267
= 9268 193
add0 8896
law 9270
refl 9266
law 9272
subst 9269 9265 8896 9271 9273
addS 8896 0
law 9275
subst 9234 9266 9263 9274 9276
refl 9232
law 9278
subst 9264 9232 9263 9277 9279
= 666 193
= 568 1
* 8546 1
* 7883 5
= 9284 1
+ 55 238
+ 8210 8602
= 9287 1
+ 1 238
+ 5 8602
= 9290 8
spec 8798 1 8799
refl 9289
law 9293
subst 9291 238 8895 9292 9294
+ 1 8602
= 9287 9296
refl 9286
law 9298
subst 9297 55 1 8307 9299
subst 9288 9289 8896 9295 9300
* 7883 1
+ 55 8248
= 9302 9303
spec 7906 112 7907
spec 9304 1 9305
subst 9285 9286 8896 9301 9306
= 568 64
refl 288
law 9309
subst 9308 283 8546 8772 9310
subst 9282 9283 8896 9307 9311
refl 444
law 9313
subst 9281 288 8896 9312 9314
subst 9231 9263 9232 9280 9315
subst 9231 9232 8897 9262 9316
refl 446
law 9318
subst 9230 444 8897 9317 9319
subst 8894 9223 8898 9228 9320
subst 8894 8898 8826 9222 9321
refl 447
law 9323
subst 8893 446 8826 9322 9324
subst 8376 8827 8389 8892 9325
subst 8376 8389 451 8822 9326
gen 9327
gen 9328
gen 9329
gen 9330
mp 456 8371 9331
intro 9332
imp 423 7090
all 9334
imp 9335 89
all 9336
imp 9337 89
imp 204 9338
all 9339
spec 9339 1 1195
spec 92 1 1195
mp 92 9341 9342
intro 9343
imp 287 7090
all 9345
imp 9346 89
all 9347
imp 9348 89
imp 379 9349
imp 9339 9350
all 9351
imp 2271 434
all 9353
imp 9354 89
all 9355
imp 9356 89
imp 97 9357
ind 9339
* 6 112
s 9360
* 9361 1
* 303 0
s 9363
= 9362 9364
imp 9365 89
all 9366
imp 9367 89
imp 2271 9368
all 9369
spec 9355 0 1195
mp 2271 2332 1195
mp 97 9372 2383
mp 180 2316 9373
intro 9374
dne 9375
intro 9376
gen 9377
mp 9370 9371 9378
intro 9379
intro 9380
mp 9358 9359 9381
spec 6311 5 6312
mp 102 9383 6314
mp 379 9384 1195
mp 204 1195 9385
* 5876 17
s 9387
= 7100 9388
imp 9389 89
all 9390
imp 9391 89
imp 920 9392
all 9393
imp 9394 89
all 9395
imp 9396 89
* 384 5
= 9398 7309
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
= 113 112
imp 9405 89
all 9406
imp 9407 89
* 514 5
= 9409 7320
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 879 9416
imp 7248 9417
imp 5874 9418
imp 2336 9419
imp 5506 5924
imp 229 9421
all 9422
* 685 5
s 7345
= 9424 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 379 9432
imp 5998 9433
imp 9423 9434
imp 5920 9435
all 9436
= 216 519
imp 9438 89
all 9439
imp 9440 89
= 59 690
imp 9442 89
all 9443
imp 9444 89
imp 363 9445
imp 229 9446
all 9447
* 718 5
* 2687 1
s 9450
= 9449 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 379 9458
imp 375 9459
imp 9448 9460
imp 9441 9461
all 9462
all 9463
spec 400 112 1195
spec 9464 17 9465
spec 9437 17 9466
spec 9420 5 9467
mp 359 9468 1195
mp 371 9469 1195
spec 92 17 1195
mp 9408 9470 9471
mp 740 9472 1195
* 7450 17
s 9474
= 7478 9475
imp 9476 89
all 9477
imp 9478 89
imp 3390 9479
all 9480
imp 9481 89
all 9482
imp 9483 89
* 6117 1
* 6145 17
s 9486
= 9485 9487
imp 9488 89
all 9489
imp 9490 89
imp 1044 9491
all 9492
imp 9493 89
all 9494
imp 9495 89
* 127 9475
+ 9497 17
* 7450 9498
s 9499
= 7478 9500
imp 9501 89
all 9502
imp 9503 89
imp 3390 9504
all 9505
* 17 7309
+ 9507 1
spec 9494 9508 1195
* 718 1
= 9510 5
imp 9511 89
all 9512
imp 9513 89
s 7554
* 7149 9515
* 112 9515
+ 9517 5
* 5876 9518
s 9519
= 1 9500
* 7450 1
s 9522
* 127 9523
+ 9524 1
* 7450 9525
s 9526
* 7452 9523
= 9527 9528
* 6145 1
s 9530
* 5 9531
+ 9532 1
* 6145 9533
s 9534
* 6145 5
s 9536
* 9537 9531
= 9535 9538
all 9539
spec 411 5876 1195
spec 9540 112 9541
spec 9529 5 9542
refl 9520
law 9544
subst 9521 9520 9516 9543 9545
* 7452 9475
= 7478 9547
imp 9548 89
all 9549
imp 9550 89
* 6145 364
s 9552
= 9510 9553
imp 9554 89
all 9555
imp 9556 89
* 9553 5
= 9510 9558
imp 9559 89
all 9560
imp 9561 89
imp 9557 9562
= 7402 17
imp 9564 89
all 9565
imp 9566 89
= 7402 69
imp 9568 89
all 9569
imp 9570 89
imp 9567 9571
all 9572
* 193 512
s 9574
spec 249 9575 1195
spec 9573 7149 9576
spec 9563 9515 9577
= 9485 9553
imp 9579 89
all 9580
imp 9581 89
imp 1068 9582
spec 9583 1 1195
spec 209 127 7039
mp 3390 3392 1195
mp 3277 9585 9586
mp 973 9587 1195
mp 4172 9584 9588
mp 7482 9578 9589
mp 9551 1195 9590
intro 9591
* 6145 112
s 9593
* 9553 9594
= 9485 9595
imp 9596 89
all 9597
imp 9598 89
subst 842 1 127 1195 1706
* 925 690
s 9601
* 9602 1
= 9603 5
imp 9604 89
all 9605
imp 9606 89
* 9515 7149
= 1 9547
* 7452 1
* 1 7452
= 9610 9611
spec 66 7149 1195
spec 9612 9515 9613
refl 9516
law 9615
subst 9609 9516 9608 9614 9616
* 5211 1
= 9618 9475
imp 9619 89
all 9620
imp 9621 89
= 9603 9594
imp 9623 89
all 9624
imp 9625 89
* 9594 5
= 9603 9627
imp 9628 89
all 9629
imp 9630 89
imp 9626 9631
* 1223 723
s 9633
* 9634 1
= 9635 17
imp 9636 89
all 9637
imp 9638 89
= 9635 69
imp 9640 89
all 9641
imp 9642 89
imp 9639 9643
all 9644
spec 249 5182 1195
spec 9645 9515 9646
spec 9632 7149 9647
* 5182 17
= 9649 9515
spec 9620 17 1195
mp 9650 9651 1195
intro 9652
mp 9622 9648 9653
subst 9607 9608 9516 9617 9654
subst 9599 127 1 9600 9655
mp 9551 1195 9656
intro 9657
mp 973 9592 9658
intro 9659
dne 9660
subst 9514 9516 9520 9546 9661
intro 9662
gen 9663
mp 9506 9509 9664
intro 9665
mp 9496 1195 9666
intro 9667
gen 9668
mp 9401 1195 9669
intro 9670
dne 9671
mp 9484 1195 9672
intro 9673
gen 9674
mp 9404 9473 9675
intro 9676
dne 9677
mp 9397 1195 9678
intro 9679
gen 9680
mp 9337 9386 9681
intro 9682
dne 9683
intro 9684
intro 9685
gen 9686
mp 9352 9382 9687
mp 9340 9344 9688
intro 9689
intro 9690
gen 9691
gen 9692
mp 443 9333 9693
intro 9694
s 148
* 17 9696
+ 9697 5
* 112 9698
s 9699
= 9700 1
* 17 17
* 5 9702
* 1 9703
* 1 17
+ 9705 8401
+ 9704 9706
+ 51 9707
s 348
* 9709 9696
= 1 9710
= 9710 1
+ 51 8401
+ 51 9705
* 9713 9714
+ 51 8379
+ 51 8377
* 9716 9717
= 9718 1
+ 9704 8401
+ 9714 9720
* 5 8382
+ 9722 8379
+ 9717 9723
= 9724 1
+ 9705 9720
+ 51 9726
+ 8377 9723
+ 51 9728
= 9729 216
+ 9722 1
+ 8377 9731
+ 8377 1
+ 9722 9733
= 9732 9734
+ 8402 8
+ 8402 1
+ 5 9737
= 9736 9738
all 9739
spec 34 9705 1195
spec 9740 9704 9741
spec 9735 8401 9742
refl 9727
law 9744
subst 9730 9726 9707 9743 9745
+ 9717 1
+ 51 9733
= 9747 9748
+ 7902 1
= 9750 9238
all 9751
spec 23 51 1195
spec 9752 9705 9753
spec 9749 9720 9754
subst 9725 9727 9708 9746 9755
* 51 9714
* 8401 9714
+ 9757 9758
* 51 9717
* 8379 9717
+ 9760 9761
= 9762 1
+ 9714 9758
+ 9717 9761
= 9765 9747
= 9761 1
+ 8401 9704
+ 8379 1
+ 1 8379
= 9769 9770
spec 15 8401 1195
spec 9771 9704 9772
* 8401 9705
+ 8699 9774
* 8379 51
* 8379 8377
+ 9776 9777
= 9778 1
+ 8401 9774
+ 8379 9777
= 9781 9769
= 9777 1
* 1 9702
* 5 9784
* 5 8381
* 17 9786
= 9787 1
* 64 9702
spec 8708 9702 8709
* 59 9702
* 69 8381
* 1 8381
= 9792 9793
= 70 9705
spec 66 5 1195
spec 9795 1 9796
refl 9791
law 9798
subst 9794 59 64 9797 9799
= 1 9792
* 148 1
* 112 59
= 9802 9803
all 9804
spec 86 5 1195
spec 9805 1 9806
spec 84 9702 9807
subst 9801 9791 9785 9808 9799
subst 9788 9791 9789 9800 9809
subst 9788 9789 9704 9790 9810
* 17 9705
* 5 9812
* 112 8377
* 17 9814
= 9815 70
= 9814 1
* 9705 17
* 8377 1
* 5 238
= 9819 9820
spec 85 17 8245
spec 9821 17 9822
* 70 17
* 148 112
= 9825 8895
= 238 8895
spec 66 17 1195
spec 9827 1 9828
refl 9824
law 9830
subst 9826 70 9705 9829 9831
= 1 9825
spec 8638 1 8639
spec 9804 17 9834
subst 9833 9824 9812 9835 9831
subst 9817 9824 9818 9832 9836
subst 9817 9818 9784 9823 9837
refl 9813
law 9839
subst 9816 9812 9784 9838 9840
* 17 238
= 8726 9842
spec 9805 17 9806
spec 9843 9705 9844
subst 9783 9813 9785 9841 9845
subst 9783 9785 9704 9811 9846
refl 9780
law 9848
subst 9782 9774 9704 9847 9849
+ 1 9777
= 9778 9851
spec 53 8401 1195
refl 9775
law 9854
subst 9852 8699 8401 9853 9855
subst 9779 9780 9768 9850 9856
* 8379 216
+ 9776 8726
= 9858 9859
* 8404 8
* 8404 5
+ 9862 8632
= 9861 9863
all 9864
spec 74 8401 1195
spec 9865 51 9866
spec 9860 9705 9867
subst 9767 9775 9768 9857 9868
subst 9767 9768 9720 9773 9869
refl 9764
law 9871
subst 9766 9758 9720 9870 9872
+ 1 9761
= 9762 9874
= 9760 1
* 51 51
* 51 9705
+ 9877 9878
* 51 8377
+ 9877 9880
= 9881 1
+ 51 9878
+ 51 9880
= 9884 216
spec 56 9705 1195
refl 9883
law 9887
subst 9885 9878 9705 9886 9888
+ 1 9880
= 9881 9890
spec 56 51 1195
refl 9879
law 9893
subst 9891 9877 51 9892 9894
subst 9882 9883 9714 9889 9895
* 51 216
+ 9877 55
= 9897 9898
spec 9207 51 9208
spec 9899 9705 9900
subst 9876 9879 9714 9896 9901
refl 9759
law 9903
subst 9875 9757 9714 9902 9904
subst 9763 9764 9721 9873 9905
* 9716 1
+ 55 8726
= 9907 9908
spec 7906 8401 7907
spec 9909 9714 9910
subst 9719 9759 9721 9906 9911
subst 9719 9721 9708 9756 9912
* 9713 402
* 9716 9696
= 9915 9907
= 9696 1
+ 9705 51
+ 1 8377
= 9733 9919
spec 15 9705 1195
spec 9920 51 9921
s 9705
+ 8377 51
= 1 9924
= 9924 1
+ 9705 0
s 9927
+ 8377 0
s 9929
= 9930 193
add0 9705
law 9932
refl 9928
law 9934
subst 9931 9927 9705 9933 9935
addS 9705 0
law 9937
subst 9926 9928 9923 9936 9938
refl 9918
law 9940
subst 9925 9918 9923 9939 9941
= 9696 193
refl 402
law 9944
subst 9943 70 9705 9829 9945
subst 9917 9923 9918 9942 9946
subst 9917 9918 9714 9922 9947
refl 9914
law 9949
subst 9916 402 9714 9948 9950
* 1 9696
= 9710 9952
= 9709 1
+ 8401 51
spec 9771 51 9772
s 8401
+ 8379 51
= 1 9958
= 9958 1
+ 8401 0
s 9961
+ 8379 0
s 9963
= 9964 193
add0 8401
law 9966
refl 9962
law 9968
subst 9965 9961 8401 9967 9969
addS 8401 0
law 9971
subst 9960 9962 9957 9970 9972
refl 9955
law 9974
subst 9959 9955 9957 9973 9975
= 9709 193
spec 9827 5 9828
refl 407
law 9979
subst 9977 69 8401 9978 9980
subst 9954 9957 9955 9976 9981
subst 9954 9955 9713 9956 9982
refl 408
law 9984
subst 9953 407 9713 9983 9985
subst 9712 9914 9715 9951 9986
subst 9712 9715 9708 9913 9987
subst 9711 408 9708 9988 9985
+ 9707 51
+ 8377 8379
+ 9722 9991
+ 9992 51
= 9993 1
+ 51 9706
+ 9704 9995
+ 9722 216
+ 51 9731
= 9997 9998
* 17 8407
+ 10000 8
+ 10000 1
+ 5 10002
= 10001 10003
all 10004
spec 34 9704 1195
spec 10005 51 10006
spec 9999 9706 10007
+ 9706 51
+ 9704 10009
+ 9991 51
+ 9722 10011
= 10012 9731
= 10011 1
+ 9705 9713
+ 8377 216
= 10016 9748
spec 9740 51 9741
spec 10017 8401 10018
+ 9705 9955
+ 8377 9958
= 10021 9733
refl 10020
law 10023
subst 10022 9955 9713 9956 10024
+ 9991 1
+ 8377 9769
= 10026 10027
+ 8402 5
+ 10029 1
= 10030 9736
all 10031
spec 23 9705 1195
spec 10032 8401 10033
spec 10028 51 10034
subst 10014 10020 10015 10025 10035
subst 10014 10015 9995 10019 10036
refl 10010
law 10038
subst 10013 10009 9995 10037 10039
+ 9992 1
+ 9722 10026
= 10041 10042
+ 10000 5
+ 10044 1
= 10045 10001
all 10046
spec 23 9704 1195
spec 10047 9706 10048
spec 10043 51 10049
subst 9994 10010 9996 10040 10050
subst 9994 9996 9708 10008 10051
s 9707
= 1 9993
+ 9707 0
s 10055
+ 9992 0
s 10057
= 10058 193
add0 9707
law 10060
refl 10056
law 10062
subst 10059 10055 9707 10061 10063
addS 9707 0
law 10065
subst 9994 10056 10053 10064 10066
refl 9990
law 10068
subst 10054 9990 10053 10067 10069
= 9700 193
= 9699 1
* 1 8401
+ 10073 5
+ 1 10074
* 17 10075
* 5 8379
+ 10077 17
+ 5 10078
* 112 10079
= 10080 1
* 17 10074
+ 70 10082
* 112 10078
+ 148 10084
= 10085 1
+ 9705 10082
+ 8377 10084
= 10088 9733
= 10084 1
* 17 10073
+ 10091 69
* 112 10077
+ 10093 348
= 10094 1
+ 9704 69
+ 9722 348
= 10097 9731
refl 10096
law 10099
subst 10098 69 8401 9978 10100
+ 1 348
= 10094 10102
= 10093 1
* 17 8401
* 1 10105
* 5 9095
= 10107 59
= 9095 1
* 8401 17
spec 9843 17 9844
* 69 17
= 9101 8895
refl 10112
law 10114
subst 10113 69 8401 9978 10115
= 1 9101
* 348 1
* 112 70
= 10118 10119
spec 8638 5 8639
spec 10120 17 10121
subst 10117 10112 10105 10122 10115
subst 10109 10112 10110 10116 10123
subst 10109 10110 9703 10111 10124
refl 10106
law 10126
subst 10108 10105 9703 10125 10127
* 9705 8401
spec 9821 8401 9822
* 70 8401
* 148 8379
= 10132 8380
refl 10131
law 10134
subst 10133 70 9705 9829 10135
= 1 10132
spec 9804 8401 9834
subst 10137 10131 10091 10138 10135
subst 10104 10131 10129 10136 10139
subst 10104 10129 10106 10130 10140
subst 10104 10106 9704 10128 10141
refl 10092
law 10143
subst 10103 10091 9704 10142 10144
subst 10095 10096 9720 10101 10145
+ 10077 1
* 112 10147
+ 10093 238
= 10148 10149
spec 8605 10073 8606
spec 10150 5 10151
subst 10090 10092 9720 10146 10152
refl 10087
law 10154
subst 10089 10082 9720 10153 10155
+ 1 10084
= 10085 10157
refl 10083
law 10159
subst 10158 70 9705 9829 10160
subst 10086 10087 9726 10156 10161
spec 8605 1 8606
spec 7750 10074 10163
subst 10081 10083 9726 10162 10164
subst 10081 9726 9707 9743 10165
= 9699 238
= 9698 1
+ 10074 1
+ 10078 5
= 10170 1
+ 10073 13
+ 10077 8
+ 5 10147
= 10173 10174
* 17 8404
+ 10176 8
+ 10176 1
+ 5 10178
= 10177 10179
all 10180
spec 34 10073 1195
spec 10181 1 10182
spec 10175 5 10183
+ 10073 8
+ 10077 18
= 10186 10147
refl 10185
law 10188
subst 10187 8 13 7951 10189
+ 10078 1
+ 10077 25
= 10191 10192
+ 10176 5
+ 10194 1
= 10195 10177
all 10196
spec 23 10073 1195
spec 10197 5 10198
spec 10193 1 10199
subst 10171 10185 10172 10190 10200
subst 10171 10172 10075 10184 10201
= 9698 13
= 9697 1
* 5 9714
* 17 9717
= 10206 1
+ 5 10073
spec 7065 10073 7066
* 5 9705
+ 7734 10210
* 17 8377
+ 7737 10212
= 10213 1
+ 5 10210
+ 17 10212
= 10216 25
= 10212 1
* 64 17
spec 8708 17 8709
* 59 17
* 69 112
= 10222 8895
refl 10221
law 10224
subst 10223 59 64 9797 10225
= 1 10222
spec 84 17 9807
subst 10227 10221 10210 10228 10225
subst 10218 10221 10219 10226 10229
subst 10218 10219 10073 10220 10230
refl 10215
law 10232
subst 10217 10210 10073 10231 10233
+ 1 10212
= 10213 10235
refl 10211
law 10237
subst 10236 7734 5 7760 10238
subst 10214 10215 10208 10234 10239
spec 7767 9705 7768
subst 10207 10211 10208 10240 10241
subst 10207 10208 10074 10209 10242
= 9697 70
refl 403
law 10245
subst 10244 402 9714 9948 10246
subst 10204 10205 10074 10243 10247
refl 404
law 10249
subst 10203 403 10074 10248 10250
subst 10168 10169 10075 10202 10251
refl 405
law 10253
subst 10167 404 10075 10252 10254
subst 10072 10076 9707 10166 10255
refl 406
law 10257
subst 10071 405 9707 10256 10258
subst 9701 10053 9990 10070 10259
subst 9701 9990 9708 10052 10260
subst 9701 9708 408 9989 10261
gen 10262
gen 10263
gen 10264
mp 412 9695 10265
intro 10266
* 957 5
* 5182 1
s 10269
= 10268 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
= 58 364
imp 10278 89
all 10279
spec 5873 193 1195
spec 220 1 1195
mp 220 10281 10282
imp 635 186
imp 2605 10284
spec 2329 17 2330
spec 10285 112 10286
+ 193 5
= 10288 17
spec 421 5 1195
+ 6 17
= 10291 1
+ 51 13
+ 168 5
= 1 10294
= 10294 1
+ 51 17
+ 10297 5
= 10298 1
+ 51 18
= 10300 216
refl 9238
law 10302
subst 10301 8 13 7951 10303
+ 10297 1
+ 51 25
= 10305 10306
spec 9752 5 9753
spec 10307 1 10308
subst 10299 9238 10293 10304 10309
= 10294 13
= 168 1
+ 5 51
spec 7065 51 7066
+ 17 51
= 1 10315
= 10315 1
+ 5 0
s 10318
+ 17 0
s 10320
= 10321 193
add0 5
law 10323
refl 10319
law 10325
subst 10322 10318 5 10324 10326
addS 5 0
law 10328
subst 10317 10319 6 10327 10329
refl 10313
law 10331
subst 10316 10313 6 10330 10332
subst 10312 10313 7902 10314 10333
refl 7
law 10335
subst 10311 6 7902 10334 10336
subst 10296 9750 10293 10310 10337
subst 10295 7 10293 10338 10336
+ 216 5
spec 9752 1 9753
spec 9751 5 10341
= 10291 42
= 6 1
+ 1 51
spec 15 1 1195
spec 14 51 10346
= 1 10313
= 10313 1
+ 1 0
s 10350
= 10319 193
add0 1
law 10353
refl 10351
law 10355
subst 10352 10350 1 10354 10356
addS 1 0
law 10358
subst 10349 10351 193 10357 10359
refl 10345
law 10361
subst 10348 10345 193 10360 10362
subst 10344 10345 216 10347 10363
refl 10288
law 10365
subst 10343 193 216 10364 10366
subst 10292 10340 10293 10342 10367
subst 10292 10293 7 10339 10368
subst 10292 7 17 1195 10369
mp 10289 10290 10370
intro 10371
mp 423 10287 10372
mp 862 10373 1195
mp 879 10283 10374
* 6020 5
s 9618
= 10376 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
* 957 1
* 956 956
* 956 10386
s 10387
= 10385 10388
imp 10389 89
all 10390
= 216 956
imp 10392 89
all 10393
imp 10394 89
spec 346 380 1195
= 216 568
imp 10397 89
all 10398
imp 10399 89
imp 229 10400
imp 7256 10401
spec 236 168 1195
spec 10402 364 10403
mp 7252 10404 7287
mp 5920 10405 1195
mp 10395 10396 10406
* 4655 5
s 9603
= 10408 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
* 561 6019
* 2645 10417
+ 10418 5
* 6020 10419
= 10420 10377
imp 10421 89
all 10422
imp 10423 89
* 283 5
* 283 956
* 10425 10426
+ 10427 1
spec 10414 10428 1195
* 957 10428
* 5182 10427
s 10431
= 10430 10432
spec 10422 10427 1195
= 10420 1
* 957 10427
+ 10436 10385
* 6020 10418
+ 10438 10376
= 10439 1
+ 10436 10388
* 6019 6019
* 6019 10442
s 10443
+ 10438 10444
= 10445 1
* 513 10427
s 10447
+ 10436 10448
* 758 10418
s 10450
+ 10438 10451
= 10452 1
+ 957 513
* 10454 10427
s 10455
+ 6020 758
* 10457 10418
s 10458
* 1 10418
s 10460
= 10459 10461
= 1 5211
= 5211 1
+ 283 168
* 10465 512
s 10466
+ 561 283
* 10468 519
s 10469
= 10470 1
+ 956 513
s 10472
= 1 10457
+ 6020 1
+ 6019 1
s 10476
= 10475 10477
spec 11 956 1195
spec 10478 513 10479
refl 10454
law 10481
subst 10474 10454 10473 10480 10482
= 10470 193
* 10468 1
+ 571 288
= 10485 10486
+ 563 5
* 10488 1
+ 6527 59
= 10489 10490
all 10491
spec 80 283 1195
spec 10492 168 10493
spec 10487 512 10494
refl 10467
law 10496
subst 10484 10466 10472 10495 10497
subst 10471 10473 10454 10483 10498
* 1 519
s 10500
= 5211 10501
+ 283 17
s 10503
= 1 10468
addS 283 17
law 10506
refl 10465
law 10508
subst 10505 10465 10504 10507 10509
= 563 193
+ 561 112
= 1 10512
refl 10503
law 10514
subst 10513 10503 127 1195 10515
refl 561
law 10517
subst 10511 127 10503 10516 10518
subst 7914 10504 10465 10510 10519
refl 5182
law 10521
subst 10502 561 10465 10520 10522
subst 10464 10467 10454 10499 10523
subst 10463 5182 10454 10524 10522
refl 10456
law 10526
subst 10462 10454 5182 10525 10527
+ 10436 10447
s 10529
+ 10438 10450
s 10531
= 10532 193
= 1 10458
* 10457 1
* 6020 1
* 758 1
+ 10536 10537
= 10535 10538
+ 4655 5
* 10540 1
* 4655 1
+ 10542 59
= 10541 10543
all 10544
spec 80 957 1195
spec 10545 513 10546
spec 10539 10427 10547
refl 10455
law 10549
subst 10534 10455 10529 10548 10550
refl 10530
law 10552
subst 10533 10529 10455 10551 10553
addS 10436 10447
law 10555
subst 10453 10530 10456 10554 10556
subst 10453 10456 10432 10528 10557
+ 10438 193
= 10445 10559
= 1 10450
= 10450 1
* 168 10425
* 512 10426
* 10563 10564
* 519 10417
* 1 10566
= 10567 10443
* 283 2645
= 1 10569
= 10569 1
* 168 5
* 283 10572
* 283 17
* 561 10574
= 10575 571
refl 10573
law 10577
subst 10576 10572 512 1195 10578
+ 10077 8377
+ 8401 10580
+ 5 10581
= 1 10575
= 10575 1
+ 5 8401
* 8546 10585
* 7883 8384
= 10587 1
+ 10585 10580
+ 8384 1
+ 17 9769
= 10590 10591
spec 7640 8401 7641
spec 10592 10580 10593
* 51 10585
* 112 10585
+ 10595 10596
* 51 8384
* 127 8384
+ 10598 10599
= 10600 1
+ 10585 10596
+ 8384 10599
= 10603 10590
= 10599 1
+ 8377 10077
+ 1 8402
= 9737 10607
spec 15 8377 1195
spec 10608 10077 10609
* 112 8401
+ 148 10611
* 127 8379
+ 146 10613
= 10614 1
+ 8377 10611
+ 8402 10613
= 10617 9737
= 10613 1
* 5 348
* 17 8372
= 10621 70
refl 10620
law 10623
subst 10622 348 8379 8800 10624
* 8377 17
* 8402 1
* 17 8248
= 10627 10628
spec 9805 112 9806
spec 10629 17 10630
* 148 17
* 146 112
= 10633 8895
refl 10632
law 10635
subst 10634 148 8377 9136 10636
= 1 10633
* 146 1
* 127 70
= 10639 10640
spec 9111 5 9112
spec 10641 17 10642
subst 10638 10632 10611 10643 10636
subst 10619 10632 10626 10637 10644
subst 10619 10626 10620 10631 10645
subst 10619 10620 10077 10625 10646
refl 10616
law 10648
subst 10618 10611 10077 10647 10649
+ 1 10613
= 10614 10651
refl 10612
law 10653
subst 10652 148 8377 9136 10654
subst 10615 10616 10606 10650 10655
* 127 25
+ 146 8248
= 10657 10658
* 364 8
+ 8250 7899
= 10660 10661
all 10662
spec 74 112 1195
spec 10663 5 10664
spec 10659 8401 10665
subst 10605 10612 10606 10656 10666
subst 10605 10606 10580 10610 10667
refl 10602
law 10669
subst 10604 10596 10580 10668 10670
+ 1 10599
= 10600 10672
= 10598 1
* 51 8401
+ 8210 10675
+ 2288 9182
= 10677 1
+ 5 10675
+ 17 9182
= 10680 25
spec 56 8401 1195
refl 10679
law 10683
subst 10681 10675 8401 10682 10684
+ 1 9182
= 10677 10686
refl 10676
law 10688
subst 10687 8210 5 9196 10689
subst 10678 10679 10585 10685 10690
spec 9203 8401 9209
subst 10674 10676 10585 10691 10692
refl 10597
law 10694
subst 10673 10595 10585 10693 10695
subst 10601 10602 10589 10671 10696
spec 9304 10585 9305
subst 10588 10597 10589 10697 10698
subst 10588 10589 10582 10594 10699
* 8546 10572
* 7883 10574
= 10702 9302
= 10574 1
* 10297 5
* 8546 17
= 10706 1
+ 8210 69
+ 2288 348
= 10709 1
+ 5 69
+ 17 348
= 10712 25
refl 10711
law 10714
subst 10713 69 8401 9978 10715
= 10709 10102
refl 10708
law 10718
subst 10717 8210 5 9196 10719
subst 10710 10711 10585 10716 10720
= 9283 9286
spec 7906 17 7907
spec 10722 5 10723
subst 10707 10708 10585 10721 10724
= 10574 9705
= 283 1
spec 5620 51 5621
= 1 8754
= 8754 1
= 8759 193
add0 17
law 10732
refl 10321
law 10734
subst 10731 10320 17 10733 10735
addS 17 0
law 10737
subst 10730 10321 168 10736 10738
refl 10315
law 10740
subst 10729 10315 168 10739 10741
subst 10727 10315 10297 10728 10742
refl 10572
law 10744
subst 10726 168 10297 10743 10745
subst 10704 10705 10585 10725 10746
refl 10701
law 10748
subst 10703 10572 10585 10747 10749
* 1 10574
= 10575 10751
subst 10752 283 8546 8772 10578
subst 10584 10701 10586 10750 10753
subst 10584 10586 10582 10700 10754
subst 10583 10573 10582 10755 10578
+ 5 8377
* 10297 10757
+ 17 8402
* 8546 10759
= 10760 1
+ 8401 10077
+ 10757 10762
+ 8379 10176
+ 10759 10764
= 10765 1
+ 8377 10762
+ 5 10767
+ 8402 10764
+ 17 10769
= 10770 25
= 10769 1
+ 8401 10606
+ 8402 10176
+ 8379 10774
= 10775 9769
refl 10773
law 10777
subst 10776 10606 10580 10610 10778
+ 8402 9769
+ 8379 9737
= 10780 10781
+ 8517 8
+ 8517 1
+ 5 10784
= 10783 10785
all 10786
spec 34 8377 1195
spec 10787 8401 10788
spec 10782 10077 10789
subst 10772 10773 10581 10779 10790
refl 10768
law 10792
subst 10771 10767 10581 10791 10793
+ 10759 1
+ 17 9737
= 10795 10796
spec 7640 8377 7641
spec 10797 10762 10798
subst 10766 10768 10582 10794 10799
* 51 10757
* 17 10757
+ 10801 10802
* 51 10759
* 112 10759
+ 10804 10805
= 10806 1
+ 10757 10802
+ 10759 10805
= 10809 10795
= 10805 1
+ 69 10212
* 112 8402
+ 348 10813
= 10814 1
+ 8401 10212
+ 8379 10813
= 10817 9769
= 10813 1
* 8401 112
spec 9843 112 9844
* 348 127
= 10822 8240
refl 10222
law 10824
subst 10823 69 8401 9978 10825
= 1 10822
spec 10120 112 10121
subst 10827 10222 10212 10828 10825
subst 10819 10222 10820 10826 10829
subst 10819 10820 10077 10821 10830
refl 10816
law 10832
subst 10818 10212 10077 10831 10833
+ 1 10813
= 10814 10835
refl 10812
law 10837
subst 10836 69 8401 9978 10838
subst 10815 10816 10762 10834 10839
* 112 25
+ 348 238
= 10841 10842
spec 8605 5 8606
spec 10843 8377 10844
subst 10811 10812 10762 10840 10845
refl 10808
law 10847
subst 10810 10802 10762 10846 10848
+ 1 10805
= 10806 10850
= 10804 1
+ 8210 9880
* 51 8402
+ 2288 10854
= 10855 1
+ 5 9880
+ 17 10854
= 10858 25
spec 56 8377 1195
refl 10857
law 10861
subst 10859 9880 8377 10860 10862
+ 1 10854
= 10855 10864
refl 10853
law 10866
subst 10865 8210 5 9196 10867
subst 10856 10857 10757 10863 10868
spec 9203 8377 9209
subst 10852 10853 10757 10869 10870
refl 10803
law 10872
subst 10851 10801 10757 10871 10873
subst 10807 10808 10763 10849 10874
spec 10722 10757 10723
subst 10761 10803 10763 10875 10876
subst 10761 10763 10582 10800 10877
* 10297 10425
* 8546 2645
= 10880 9283
= 2645 1
* 8546 5
* 7883 17
= 10884 1
+ 8210 148
+ 2288 146
= 10887 1
+ 5 148
+ 17 146
= 10890 25
refl 10889
law 10892
subst 10891 148 8377 9136 10893
+ 1 146
= 10887 10895
refl 10886
law 10897
subst 10896 8210 5 9196 10898
subst 10888 10889 10757 10894 10899
spec 9304 5 9305
subst 10885 10886 10757 10900 10901
= 2645 9705
refl 10425
law 10904
subst 10903 283 8546 8772 10905
subst 10882 10883 10757 10902 10906
refl 10879
law 10908
subst 10881 10425 10757 10907 10909
* 1 2645
= 10569 10911
refl 10563
law 10913
subst 10912 168 10297 10743 10914
subst 10571 10879 10758 10910 10915
subst 10571 10758 10582 10878 10916
subst 10571 10582 10573 10756 10917
subst 10571 10573 956 10579 10918
subst 10570 10563 956 10919 10914
* 6019 1
= 10921 10443
= 1 10566
= 10566 1
* 512 283
* 10925 956
* 519 561
* 10927 6019
* 1 6019
= 10928 10929
* 519 1
= 10931 10500
spec 66 512 1195
spec 10932 283 10933
refl 10926
law 10935
subst 10930 10925 956 10934 10936
= 1 10928
* 10927 1
* 519 571
= 10939 10940
* 690 5
* 10942 1
* 690 59
= 10943 10944
all 10945
spec 86 512 1195
spec 10946 283 10947
spec 10941 956 10948
subst 10938 10926 10564 10949 10936
subst 10924 10926 10386 10937 10950
refl 10564
law 10952
subst 10923 10564 10386 10951 10953
refl 10387
law 10955
subst 10922 10386 10564 10954 10956
subst 10568 956 10563 10920 10957
* 2645 1
* 758 10959
* 10569 10931
= 10960 10961
* 3506 59
* 690 1
* 568 10964
= 10963 10965
all 10966
* 6523 59
* 1079 70
= 10968 10969
all 10970
all 10971
spec 354 168 1195
spec 10972 512 10973
spec 10967 10425 10974
spec 10962 10426 10975
subst 10562 10565 10387 10958 10976
refl 10447
law 10978
subst 10561 10447 10387 10977 10979
refl 10441
law 10981
subst 10560 10387 10447 10980 10982
subst 10446 10449 10432 10558 10983
+ 10438 1
= 10439 10985
refl 10437
law 10987
subst 10986 10385 10388 1195 10988
subst 10440 10441 10432 10984 10989
+ 10418 1
* 6020 10991
+ 10438 10536
= 10992 10993
* 4655 8
+ 10408 10542
= 10995 10996
all 10997
spec 74 957 1195
spec 10998 10427 10999
spec 10994 1 11000
subst 10435 10437 10432 10990 11001
mp 10433 10434 11002
intro 11003
mp 10424 10429 11004
intro 11005
mp 10416 1195 11006
intro 11007
gen 11008
mp 10391 10407 11009
intro 11010
dne 11011
mp 10384 1195 11012
intro 11013
gen 11014
mp 10280 10375 11015
intro 11016
dne 11017
mp 10277 1195 11018
intro 11019
gen 11020
mp 378 1195 11021
intro 11022
dne 11023
intro 11024
intro 11025
intro 11026
intro 11027
gen 11028
gen 11029
gen 11030
gen 11031
mp 401 10267 11032
intro 11033
* 8372 69
= 11035 1
* 112 83
* 112 69
* 127 11038
= 11039 1
* 112 8707
* 146 148
= 1 11042
spec 10641 70 10642
refl 350
law 11045
subst 11043 350 11041 11044 11046
= 11039 8248
= 11038 1
* 17 148
= 1 11050
= 11050 1
= 11050 70
refl 8707
law 11054
subst 11053 70 9705 9829 11055
subst 11052 10210 10073 10231 11056
subst 11051 8707 10073 11057 11055
* 17 64
= 10611 1
* 1 69
= 10620 59
refl 11061
law 11063
subst 11062 69 8401 9978 11064
* 9705 5
spec 9821 5 9822
* 70 5
= 10632 9705
refl 11068
law 11070
subst 11069 70 9705 9829 11071
= 1 10632
spec 9804 5 9834
subst 11073 11068 11059 11074 11071
subst 11060 11068 11066 11072 11075
subst 11060 11066 11061 11067 11076
subst 11060 11061 10073 11065 11077
= 11038 238
refl 83
law 11080
subst 11079 59 64 9797 11081
subst 11049 11059 10073 11078 11082
subst 11049 10073 8707 11058 11083
refl 11037
law 11085
subst 11048 83 8707 11084 11086
subst 11040 11041 350 11047 11087
spec 9110 59 9113
subst 11036 11037 350 11088 11089
gen 11090
gen 11091
gen 11092
gen 11093
mp 355 11034 11094
intro 11095
spec 337 1 1195
mp 229 11097 1195
* 168 1
* 17 9702
s 11100
= 11099 11101
imp 11102 89
all 11103
imp 11104 89
s 59
* 6 11106
= 11107 341
spec 11103 11106 1195
s 64
* 193 11110
* 1 1
* 1 11112
s 11113
= 11111 11114
subst 839 5 193 1195 2193
s 6
* 6 5
s 11118
* 11117 11119
= 11120 1
+ 11112 11113
+ 11112 11122
+ 11112 11123
+ 1 11124
+ 1 11125
+ 1 11126
+ 51 11127
+ 51 11128
* 193 193
* 193 11130
s 11131
* 6 6
* 6 11133
s 11134
= 1 11135
= 11135 1
+ 11128 51
+ 339 340
+ 339 11139
+ 339 11140
+ 5 11141
+ 5 11142
+ 5 11143
+ 51 11144
+ 11145 51
= 11146 1
+ 11127 51
+ 51 11148
+ 11144 51
+ 51 11150
= 11151 216
= 11150 1
+ 51 11126
+ 1 11154
spec 9239 11126 9241
+ 11126 51
+ 1 11157
+ 11143 51
+ 5 11159
= 11160 8
= 11159 1
+ 51 11125
+ 1 11163
spec 9239 11125 9241
+ 11125 51
+ 1 11166
+ 11142 51
+ 5 11168
= 11169 8
= 11168 1
+ 51 11124
+ 1 11172
spec 9239 11124 9241
+ 11124 51
+ 1 11175
+ 11141 51
+ 5 11177
= 11178 8
= 11177 1
+ 51 11123
+ 11112 11181
+ 339 216
+ 339 1
+ 51 11184
= 11183 11185
+ 9702 8
+ 9702 1
+ 5 11188
= 11187 11189
all 11190
spec 34 11112 1195
spec 11191 51 11192
spec 11186 11123 11193
+ 11123 51
+ 11112 11195
+ 11140 51
+ 339 11197
= 11198 11184
= 11197 1
+ 51 11122
+ 11112 11201
spec 11186 11122 11193
+ 11122 51
+ 11112 11204
+ 11139 51
+ 339 11206
= 11207 11184
= 11206 1
+ 51 11113
+ 11112 11210
spec 11186 11113 11193
+ 11113 51
+ 11112 11213
+ 340 51
+ 339 11215
= 11216 11184
+ 340 1
+ 1 340
= 11218 11219
spec 15 11113 1195
spec 11220 51 11221
refl 11214
law 11223
subst 11217 11213 11210 11222 11224
+ 11139 1
+ 339 11218
= 11226 11227
+ 9702 5
+ 11229 1
= 11230 11187
all 11231
spec 23 11112 1195
spec 11232 11113 11233
spec 11228 51 11234
subst 11209 11214 11211 11225 11235
subst 11209 11211 11201 11212 11236
refl 11205
law 11238
subst 11208 11204 11201 11237 11239
+ 11140 1
+ 339 11226
= 11241 11242
spec 11232 11122 11233
spec 11243 51 11244
subst 11200 11205 11202 11240 11245
subst 11200 11202 11181 11203 11246
refl 11196
law 11248
subst 11199 11195 11181 11247 11249
+ 11141 1
+ 339 11241
= 11251 11252
spec 11232 11123 11233
spec 11253 51 11254
subst 11180 11196 11182 11250 11255
subst 11180 11182 11172 11194 11256
refl 11176
law 11258
subst 11179 11175 11172 11257 11259
+ 11142 1
+ 5 11251
= 11261 11262
spec 22 11124 7683
spec 11263 51 11264
subst 11171 11176 11173 11260 11265
subst 11171 11173 11163 11174 11266
refl 11167
law 11268
subst 11170 11166 11163 11267 11269
+ 11143 1
+ 5 11261
= 11271 11272
spec 22 11125 7683
spec 11273 51 11274
subst 11162 11167 11164 11270 11275
subst 11162 11164 11154 11165 11276
refl 11158
law 11278
subst 11161 11157 11154 11277 11279
+ 11144 1
+ 5 11271
= 11281 11282
spec 22 11126 7683
spec 11283 51 11284
subst 11153 11158 11155 11280 11285
subst 11153 11155 11128 11156 11286
refl 11149
law 11288
subst 11152 11148 11128 11287 11289
+ 11145 1
+ 51 11281
= 11291 11292
spec 9752 11127 9753
spec 11293 51 11294
subst 11147 11149 11129 11290 11295
s 11128
= 1 11146
+ 11128 0
s 11299
+ 11145 0
s 11301
= 11302 193
add0 11128
law 11304
refl 11300
law 11306
subst 11303 11299 11128 11305 11307
addS 11128 0
law 11309
subst 11147 11300 11297 11308 11310
refl 11138
law 11312
subst 11298 11138 11297 11311 11313
= 11135 193
= 11134 1
+ 1 11112
+ 1 11317
+ 51 11318
* 216 11319
+ 5 339
+ 5 11321
+ 51 11322
* 7902 11323
= 11324 1
+ 1 11123
+ 11319 11326
+ 5 11140
+ 11323 11328
= 11329 1
+ 11318 11326
+ 51 11331
+ 11322 11328
+ 51 11333
= 11334 216
= 11333 1
+ 11317 11326
+ 1 11337
+ 11321 11328
+ 5 11339
= 11340 8
= 11339 1
+ 11112 11326
+ 1 11343
+ 339 11328
+ 5 11345
= 11346 8
+ 339 8
+ 5 11184
= 11348 11349
spec 11191 1 11192
spec 11350 11123 11351
refl 11344
law 11353
subst 11347 11343 11125 11352 11354
+ 11321 1
= 11356 11349
spec 22 11112 7683
spec 11357 11326 11358
subst 11342 11344 11126 11355 11359
refl 11338
law 11361
subst 11341 11337 11126 11360 11362
+ 11322 1
+ 5 11356
= 11364 11365
spec 22 11317 7683
spec 11366 11326 11367
subst 11336 11338 11127 11363 11368
refl 11332
law 11370
subst 11335 11331 11127 11369 11371
+ 11323 1
+ 51 11364
= 11373 11374
spec 9752 11318 9753
spec 11375 11326 11376
subst 11330 11332 11128 11372 11377
* 51 11319
* 1 11319
+ 11379 11380
* 51 11323
* 5 11323
+ 11382 11383
= 11384 1
+ 11319 11380
+ 11323 11383
= 11387 11373
= 11383 1
* 1 11318
+ 52 11390
* 5 11322
+ 7734 11392
= 11393 1
+ 1 11390
+ 5 11392
= 11396 8
= 11392 1
* 1 11317
+ 11112 11399
* 5 11321
+ 339 11401
= 11402 11184
* 5 8
+ 339 59
= 11404 11405
spec 73 1 7788
spec 11406 11112 11407
refl 11400
law 11409
subst 11403 11399 11122 11408 11410
spec 11406 11317 11407
subst 11398 11400 11123 11411 11412
refl 11395
law 11414
subst 11397 11390 11123 11413 11415
+ 1 11392
= 11393 11417
refl 11391
law 11419
subst 11418 52 1 7796 11420
subst 11394 11395 11326 11416 11421
spec 7803 11318 7804
subst 11389 11391 11326 11422 11423
refl 11386
law 11425
subst 11388 11380 11326 11424 11426
+ 1 11383
= 11384 11428
= 11382 1
* 51 11318
+ 9877 11431
* 51 11322
+ 9877 11433
= 11434 1
+ 51 11431
+ 51 11433
= 11437 216
= 11433 1
* 51 11317
+ 55 11440
* 51 11321
+ 8210 11442
= 11443 1
+ 1 11440
+ 5 11442
= 11446 8
= 11442 1
* 51 11112
+ 55 11449
* 51 339
+ 8210 11451
= 11452 1
+ 1 11449
+ 5 11451
= 11455 8
spec 56 11112 1195
refl 11454
law 11458
subst 11456 11449 11112 11457 11459
+ 1 11451
= 11452 11461
refl 11450
law 11463
subst 11462 55 1 8307 11464
subst 11453 11454 11317 11460 11465
spec 9207 1 9208
spec 9206 11112 11467
subst 11448 11450 11317 11466 11468
refl 11445
law 11470
subst 11447 11440 11317 11469 11471
+ 1 11442
= 11443 11473
refl 11441
law 11475
subst 11474 55 1 8307 11476
subst 11444 11445 11318 11472 11477
spec 9206 11317 11467
subst 11439 11441 11318 11478 11479
refl 11436
law 11481
subst 11438 11431 11318 11480 11482
+ 1 11433
= 11434 11484
refl 11432
law 11486
subst 11485 9877 51 9892 11487
subst 11435 11436 11319 11483 11488
spec 9899 11318 9900
subst 11430 11432 11319 11489 11490
refl 11381
law 11492
subst 11429 11379 11319 11491 11493
subst 11385 11386 11327 11427 11494
spec 7906 1 7907
spec 7905 11319 11496
subst 11325 11381 11327 11495 11497
subst 11325 11327 11128 11378 11498
* 216 11130
* 7902 11133
= 11501 7903
= 11133 1
* 216 216
* 7902 7902
= 11505 1
+ 216 11317
spec 9751 11317 10341
* 1 216
+ 9897 11509
* 51 7902
* 5 7902
+ 11511 11512
= 11513 1
+ 216 11509
+ 7902 11512
= 11516 9750
= 11512 1
+ 52 11112
+ 7734 339
+ 1 339
= 11520 11521
refl 11519
law 11523
subst 11522 52 1 7796 11524
spec 7803 1 7804
subst 11518 11519 11317 11525 11526
refl 11515
law 11528
subst 11517 11509 11317 11527 11529
+ 1 11512
= 11513 11531
= 11511 1
+ 9877 8210
= 11534 1
+ 51 55
+ 51 8210
= 11537 216
refl 11536
law 11539
subst 11538 55 1 8307 11540
+ 1 8210
= 11534 11542
refl 9898
law 11544
subst 11543 9877 51 9892 11545
subst 11535 11536 216 11541 11546
spec 9899 1 9900
subst 11533 9898 216 11547 11548
refl 11510
law 11550
subst 11532 9897 216 11549 11551
subst 11514 11515 11507 11530 11552
spec 7905 216 11496
subst 11506 11510 11507 11553 11554
subst 11506 11507 11319 11508 11555
* 216 193
* 7902 6
= 11558 7903
refl 11557
law 11560
subst 11559 193 216 10364 11561
* 1 6
= 11133 11563
refl 11130
law 11565
subst 11564 193 216 10364 11566
subst 11503 11557 11504 11562 11567
subst 11503 11504 11319 11556 11568
refl 11500
law 11570
subst 11502 11130 11319 11569 11571
* 1 11133
= 11134 11573
refl 11131
law 11575
subst 11574 193 216 10364 11576
subst 11316 11500 11320 11572 11577
subst 11316 11320 11128 11499 11578
refl 11132
law 11580
subst 11315 11131 11128 11579 11581
subst 11137 11297 11138 11314 11582
subst 11137 11138 11129 11296 11583
subst 11136 11132 11129 11584 11581
+ 51 216
+ 51 11317
* 11586 11587
+ 51 7902
+ 51 11321
* 11589 11590
= 11591 1
+ 1 11326
+ 51 11593
+ 11587 11594
+ 5 11328
+ 51 11596
+ 11590 11597
= 11598 1
+ 11317 11594
+ 51 11600
+ 11321 11597
+ 51 11602
= 11603 216
= 11602 1
+ 11112 11594
+ 1 11606
+ 339 11597
+ 5 11608
= 11609 8
= 11608 1
+ 11112 11593
+ 51 11612
+ 339 11596
+ 51 11614
= 11615 216
= 11614 1
spec 11350 11326 11351
subst 11617 11344 11126 11355 11618
refl 11613
law 11620
subst 11616 11612 11126 11619 11621
spec 11186 11593 11193
subst 11611 11613 11154 11622 11623
refl 11607
law 11625
subst 11610 11606 11154 11624 11626
spec 11357 11594 11358
subst 11605 11607 11155 11627 11628
subst 11605 11155 11128 11156 11629
refl 11601
law 11631
subst 11604 11600 11128 11630 11632
+ 11590 1
+ 51 11356
= 11634 11635
spec 9752 11317 9753
spec 11636 11594 11637
subst 11599 11601 11129 11633 11638
* 51 11587
* 216 11587
+ 11640 11641
* 51 11590
* 7902 11590
+ 11643 11644
= 11645 1
+ 11587 11641
+ 11590 11644
= 11648 11634
= 11644 1
+ 1 11122
+ 11587 11651
+ 5 11139
+ 11590 11653
= 11654 1
+ 11317 11651
+ 51 11656
+ 11321 11653
+ 51 11658
= 11659 216
= 11658 1
+ 11112 11651
+ 1 11662
+ 339 11653
+ 5 11664
= 11665 8
spec 11350 11122 11351
refl 11663
law 11668
subst 11666 11662 11326 11667 11669
spec 11357 11651 11358
subst 11661 11663 11593 11670 11671
refl 11657
law 11673
subst 11660 11656 11593 11672 11674
spec 11636 11651 11637
subst 11655 11657 11594 11675 11676
* 1 11587
+ 11640 11678
* 5 11590
+ 11643 11680
= 11681 1
+ 11587 11678
+ 11590 11680
= 11684 11634
= 11680 1
+ 52 11399
+ 7734 11401
= 11688 1
+ 1 11399
+ 5 11401
= 11691 8
refl 11690
law 11693
subst 11692 11399 11122 11408 11694
+ 1 11401
= 11688 11696
refl 11687
law 11698
subst 11697 52 1 7796 11699
subst 11689 11690 11651 11695 11700
spec 7803 11317 7804
subst 11686 11687 11651 11701 11702
refl 11683
law 11704
subst 11685 11678 11651 11703 11705
+ 1 11680
= 11681 11707
= 11643 1
+ 9877 11440
+ 9877 11442
= 11711 1
+ 51 11440
+ 51 11442
= 11714 216
refl 11713
law 11716
subst 11715 11440 11317 11469 11717
= 11711 11473
refl 11710
law 11720
subst 11719 9877 51 9892 11721
subst 11712 11713 11587 11718 11722
spec 9899 11317 9900
subst 11709 11710 11587 11723 11724
refl 11679
law 11726
subst 11708 11640 11587 11725 11727
subst 11682 11683 11652 11706 11728
spec 7905 11587 11496
subst 11650 11679 11652 11729 11730
subst 11650 11652 11594 11677 11731
refl 11647
law 11733
subst 11649 11641 11594 11732 11734
+ 1 11644
= 11645 11736
refl 11642
law 11738
subst 11737 11640 11587 11725 11739
subst 11646 11647 11595 11735 11740
* 11589 1
+ 55 7903
= 11742 11743
spec 7906 216 7907
spec 11744 11587 11745
subst 11592 11642 11595 11741 11746
subst 11592 11595 11129 11639 11747
* 193 1
s 11749
* 11586 11750
* 11589 11119
= 11752 11742
= 11119 1
+ 11317 51
+ 11321 51
= 11756 1
+ 51 11112
+ 1 11758
spec 9239 11112 9241
+ 11112 51
+ 1 11761
+ 339 51
+ 5 11763
= 11764 8
= 11184 11521
spec 15 11112 1195
spec 11766 51 11767
refl 11762
law 11769
subst 11765 11761 11758 11768 11770
spec 11357 51 11358
subst 11757 11762 11759 11771 11772
subst 11757 11759 11587 11760 11773
s 11317
= 1 11756
+ 11317 0
s 11777
+ 11321 0
s 11779
= 11780 193
add0 11317
law 11782
refl 11778
law 11784
subst 11781 11777 11317 11783 11785
addS 11317 0
law 11787
subst 11757 11778 11775 11786 11788
refl 11755
law 11790
subst 11776 11755 11775 11789 11791
= 11119 193
= 11118 1
* 216 1
* 7902 5
= 11796 1
+ 55 11112
+ 8210 339
= 11799 11521
refl 11798
law 11801
subst 11800 55 1 8307 11802
spec 7905 1 11496
subst 11797 11798 11317 11803 11804
= 11118 64
refl 11749
law 11807
subst 11806 193 216 10364 11808
subst 11794 11795 11317 11805 11809
refl 11750
law 11811
subst 11793 11749 11317 11810 11812
subst 11754 11775 11755 11792 11813
subst 11754 11755 11587 11774 11814
refl 11751
law 11816
subst 11753 11750 11587 11815 11817
* 1 11119
= 11120 11819
s 193
= 11117 1
+ 216 51
+ 7902 51
= 11824 1
+ 51 10345
+ 51 10313
= 11827 216
refl 11826
law 11829
subst 11828 10345 216 10347 11830
spec 9751 51 10341
subst 11825 11826 11586 11831 11832
s 216
= 1 11824
+ 216 0
s 11836
+ 7902 0
s 11838
= 11839 193
add0 216
law 11841
refl 11837
law 11843
subst 11840 11836 216 11842 11844
addS 216 0
law 11846
subst 11825 11837 11834 11845 11847
refl 11823
law 11849
subst 11835 11823 11834 11848 11850
= 11117 193
refl 11821
law 11853
subst 11852 193 216 10364 11854
subst 11822 11834 11823 11851 11855
subst 11822 11823 11586 11833 11856
* 11821 11750
refl 11858
law 11859
subst 11820 11821 11586 11857 11860
subst 11121 11751 11588 11818 11861
subst 11121 11588 11129 11748 11862
subst 11121 11129 11132 11585 11863
subst 11115 193 5 11116 11864
mp 11108 11109 11865
intro 11866
mp 11105 1195 11867
intro 11868
gen 11869
mp 196 11098 11870
intro 11871
dne 11872
intro 11873
gen 11874
mp 347 11096 11875
intro 11876
spec 198 1 1195
imp 229 2366
spec 189 0 1195
spec 11879 1 11880
mp 229 11881 1195
subst 842 1 0 1195 1706
mp 2365 11882 11883
intro 11884
mp 192 11878 11885
intro 11886
gen 11887
mp 338 11877 11888
intro 11889
imp 316 89
all 11891
= 6332 17
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 616 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
* 193 5
spec 300 11903 1195
spec 11902 17 11904
imp 624 89
all 11906
imp 11907 89
spec 11906 1 1195
imp 6339 624
* 381 1
+ 11911 5
= 11912 512
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 1337 11917
imp 11918 89
imp 11919 1346
all 11920
= 309 519
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 307 11926
imp 11927 89
= 519 318
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 307 11933
imp 11934 89
imp 11928 11935
all 11936
all 11937
spec 329 112 1195
spec 11938 17 11939
spec 11921 5 11940
spec 11910 1 11941
mp 316 11942 1195
mp 325 11909 11943
intro 11944
mp 11908 1195 11945
intro 11946
gen 11947
mp 11892 11905 11948
intro 11949
dne 11950
gen 11951
gen 11952
gen 11953
mp 336 11890 11954
intro 11955
mp 315 1195 6466
intro 11957
dne 11958
mp 307 1195 11959
mp 313 1195 1195
intro 11961
intro 11962
mp 315 1195 11963
intro 11964
dne 11965
spec 464 1 1195
= 1 6479
subst 11968 309 127 1195 6489
subst 3888 309 318 6490 11969
mp 319 11967 11970
intro 11971
mp 466 1195 11972
intro 11973
gen 11974
mp 312 11966 11975
intro 11976
dne 11977
mp 322 11960 11978
intro 11979
intro 11980
gen 11981
gen 11982
gen 11983
gen 11984
mp 330 11956 11985
intro 11986
= 289 168
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 287 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 299 11997
all 11998
+ 11099 5
= 12000 0
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 4496 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
ind 299
+ 58 0
= 12012 0
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 220 12017
imp 12018 89
spec 12008 0 1195
mp 220 1195 10282
* 193 0
+ 12022 0
= 12023 0
spec 12014 0 1195
* 6 0
+ 12026 0
= 12027 1
mul0 193
law 12029
add0 12022
law 12031
subst 12028 12022 0 12030 12032
mp 12024 12025 12033
intro 12034
mp 12016 12021 12035
intro 12036
mp 12019 12020 12037
intro 12038
mp 12010 12011 12039
+ 571 5
= 12041 283
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 920 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
mp 293 1195 1195
intro 12052
intro 12053
mp 295 1195 12054
intro 12055
dne 12056
+ 6527 5
= 12058 561
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 3390 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
= 6 283
imp 12069 89
s 168
+ 12071 1
= 12072 561
imp 12073 89
all 12074
imp 12075 89
+ 571 168
= 12077 283
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
spec 12066 6 1195
imp 10312 89
s 283
+ 12087 1
= 12088 5
imp 12089 89
all 12090
imp 12091 89
imp 12086 12092
imp 1545 12093
spec 210 6 1195
spec 12094 283 12095
mp 2435 12096 1195
mp 12070 12097 1195
mp 12076 1195 12098
+ 288 6
= 12100 168
spec 12079 1 1195
+ 568 168
= 12103 1
s 289
s 6511
= 12106 193
refl 12105
law 12108
subst 12107 289 17 1195 12109
addS 288 5
law 12111
subst 12104 12105 168 12110 12112
mp 12101 12102 12113
intro 12114
mp 12081 12099 12115
intro 12116
mp 12084 12085 12117
intro 12118
mp 12068 1195 12119
intro 12120
+ 571 0
= 12122 283
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 7256 12127
imp 12128 89
spec 12066 0 1195
spec 220 112 1195
mp 7256 1195 12131
* 283 193
+ 12133 0
= 12134 168
spec 12124 193 1195
+ 6941 0
= 12137 1
+ 288 283
= 6785 1
+ 64 1
+ 64 168
= 12141 12142
= 1 561
= 1 168
refl 6
law 12146
subst 12145 6 283 1195 12147
refl 283
law 12149
subst 12144 283 6 12148 12150
+ 58 6
refl 12152
law 12153
subst 12143 6 283 12151 12154
subst 12140 12100 168 12113 12155
mulS 283 1
law 12157
add0 12133
law 12159
subst 12138 12133 12139 12158 12160
subst 12138 12139 168 12156 12161
mp 12135 12136 12162
intro 12163
mp 12126 12132 12164
intro 12165
mp 12129 12130 12166
intro 12167
mp 12068 1195 12168
intro 12169
mp 12070 12121 12170
intro 12171
dne 12172
mp 12068 1195 12173
intro 12174
gen 12175
mp 292 12057 12176
intro 12177
dne 12178
intro 12179
mp 295 1195 6674
intro 12181
dne 12182
mp 287 12180 12183
mp 12051 1195 12184
intro 12185
gen 12186
mp 298 1195 12187
intro 12188
dne 12189
intro 12190
gen 12191
mp 11999 12040 12192
gen 12193
mp 301 11987 12194
intro 12195
= 8 283
imp 12197 89
all 12198
imp 12199 89
imp 12200 268
imp 229 12201
all 12202
imp 12203 272
imp 12204 89
imp 12205 89
imp 229 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 280 12211
all 12212
imp 2399 268
imp 229 12214
all 12215
imp 12216 200
imp 12217 89
imp 12218 89
imp 229 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
ind 280
= 59 168
imp 12226 89
all 12227
imp 12228 89
imp 2399 12229
imp 229 12230
all 12231
imp 102 89
imp 12232 12233
imp 12234 89
imp 12235 89
imp 220 12236
imp 12237 89
spec 12222 193 1195
= 216 0
imp 12240 89
all 12241
imp 12242 89
spec 181 0 1195
imp 108 229
imp 225 12245
all 12246
spec 125 51 1195
spec 12247 1 12248
spec 12246 0 12249
mp 229 12250 1195
mp 2399 12251 1195
mp 12243 12244 12252
intro 12253
dne 12254
intro 12255
intro 12256
gen 12257
mp 12232 1195 12258
mp 102 12259 6314
intro 12260
mp 12235 12021 12261
intro 12262
mp 12238 12239 12263
intro 12264
mp 12224 12225 12265
= 8 561
imp 12267 89
all 12268
imp 12269 89
imp 12270 268
imp 229 12271
all 12272
imp 635 89
imp 12273 12274
imp 12275 89
imp 12276 89
imp 229 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
* 5 168
= 216 12283
imp 12284 89
all 12285
imp 12286 89
* 17 283
= 59 12288
imp 12289 89
all 12290
imp 12291 89
imp 12200 12292
imp 229 12293
all 12294
= 113 12283
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 12295 12300
imp 12301 89
imp 12302 89
imp 12287 12303
imp 12304 89
spec 12280 11563 1195
= 216 168
imp 12307 89
all 12308
imp 12309 89
spec 236 1 1195
spec 235 6 12311
mp 229 12312 1195
spec 220 5 1195
mp 12310 12313 12314
mp 12287 1195 12315
imp 12145 89
= 70 112
imp 12318 89
all 12319
imp 12320 89
= 70 148
imp 12322 89
all 12323
imp 12324 89
imp 12321 12325
spec 249 1 1195
spec 248 5 12327
spec 12326 168 12328
imp 363 416
imp 229 12330
spec 12331 1 1195
mp 229 12332 1195
spec 251 17 3391
spec 209 168 7039
mp 12200 12335 1195
mp 12317 12336 1195
mp 287 12334 12337
mp 264 12333 12338
mp 268 12329 12339
mp 12292 1195 12340
intro 12341
= 64 12283
spec 12290 5 1195
= 9705 12288
subst 842 1 168 1195 1706
* 1 283
= 288 12347
spec 66 168 1195
spec 12348 5 12349
subst 12345 168 1 12346 12350
mp 12343 12344 12351
intro 12352
mp 12292 1195 12353
intro 12354
mp 12317 12342 12355
intro 12356
dne 12357
intro 12358
intro 12359
gen 12360
mp 12295 1195 12361
= 8 12283
imp 12363 89
all 12364
imp 12365 89
spec 5612 1 5613
spec 7196 11563 12367
mp 121 12368 1195
spec 259 1 1195
spec 258 6 12370
mp 12310 12371 12314
mp 12366 12369 12372
mp 12299 12362 12373
intro 12374
mp 12302 12316 12375
intro 12376
mp 12305 12306 12377
intro 12378
intro 12379
mp 121 1195 1195
intro 12381
intro 12382
mp 273 1195 12383
intro 12384
dne 12385
mp 121 12380 12386
intro 12387
mp 271 1195 1195
intro 12389
intro 12390
mp 273 1195 12391
intro 12392
dne 12393
mp 271 12388 12394
intro 12395
mp 274 1195 1195
intro 12397
intro 12398
mp 276 1195 12399
intro 12400
dne 12401
mp 274 12396 12402
intro 12403
mp 276 1195 5767
intro 12405
dne 12406
mp 229 12404 12407
intro 12408
mp 277 12409 1195
mp 12282 1195 12410
intro 12411
gen 12412
mp 279 1195 12413
intro 12414
dne 12415
intro 12416
gen 12417
mp 12213 12266 12418
gen 12419
mp 282 12196 12420
intro 12421
+ 7737 1
= 12423 69
imp 12424 89
all 12425
imp 12426 89
= 25 7737
imp 12428 89
all 12429
imp 12430 89
= 113 8591
imp 12432 89
all 12433
imp 12434 89
+ 8591 1
= 12436 5
imp 12437 89
all 12438
imp 12439 89
imp 12440 121
imp 12435 12441
spec 7197 7734 7198
spec 12442 59 12443
= 5 7734
spec 7046 7734 7047
= 1 7737
refl 7734
law 12448
subst 12447 7734 5 7760 12449
mp 12445 12446 12450
mp 12431 12444 12451
= 12436 148
imp 12453 89
all 12454
imp 12455 89
imp 229 12456
imp 9408 12457
= 147 8602
imp 12459 89
all 12460
imp 12461 89
imp 108 12462
imp 7248 12463
all 12464
= 3282 112
imp 12466 89
all 12467
imp 12468 89
* 364 17
+ 12470 1
= 12471 148
imp 12472 89
all 12473
imp 12474 89
imp 108 12475
imp 12469 12476
all 12477
all 12478
spec 157 5 1195
spec 12479 5 12480
spec 12465 51 12481
spec 12458 1 12482
mp 5798 12483 5800
mp 229 12484 1195
mp 12427 12452 12485
intro 12486
gen 12487
gen 12488
mp 260 12422 12489
intro 12490
+ 10315 1
= 12492 10313
imp 12493 89
all 12494
imp 12495 89
= 8469 18
imp 12497 89
all 12498
imp 12499 89
imp 12500 7194
all 12501
spec 166 5 1195
spec 12502 1 12503
spec 164 51 12504
= 169 10313
imp 12506 89
all 12507
imp 12508 89
= 12492 168
imp 12510 89
all 12511
imp 12512 89
+ 8754 1
= 12514 283
imp 12515 89
all 12516
imp 12517 89
= 12514 5
imp 12519 89
all 12520
imp 12521 89
imp 1545 12522
imp 12518 12523
+ 7915 1
= 12525 17
imp 12526 89
all 12527
imp 12528 89
= 12525 5
imp 12530 89
all 12531
imp 12532 89
imp 108 12533
imp 12529 12534
all 12535
spec 125 10313 1195
spec 12536 6 12537
spec 12524 10345 12538
= 10313 6
imp 10317 12522
spec 110 10313 1195
spec 12541 6 12542
subst 12145 6 7902 10334 12147
subst 10317 7902 6 12544 10314
mp 12540 12543 12545
mp 12513 12539 12546
= 7 10313
imp 12548 89
all 12549
imp 12550 89
= 665 168
imp 12552 89
all 12553
imp 12554 89
imp 186 1545
imp 12555 12556
spec 4589 193 4590
spec 12557 10345 12558
mp 173 12559 1195
= 193 10345
imp 10344 186
spec 110 193 1195
spec 12562 10345 12563
subst 10348 10345 216 10347 10362
subst 10344 216 10345 12565 10364
mp 12561 12564 12566
mp 12551 12560 12567
mp 12509 12547 12568
mp 12496 12505 12569
intro 12570
gen 12571
gen 12572
mp 253 12491 12573
intro 12574
= 8248 348
imp 12576 89
all 12577
imp 12578 89
* 112 64
= 12580 69
spec 12577 64 1195
* 127 8401
= 12583 1
* 238 5
* 8602 17
= 12586 9705
refl 12585
law 12588
subst 12587 238 17 1195 12589
= 1 12586
spec 9111 1 9112
spec 8637 5 12592
subst 12591 12585 12580 12593 12589
subst 12584 12585 69 12590 12594
mp 12581 12582 12595
intro 12596
mp 12579 1195 12597
intro 12598
gen 12599
mp 241 1195 12600
intro 12601
dne 12602
intro 12603
gen 12604
gen 12605
gen 12606
mp 250 12575 12607
intro 12608
+ 9877 1
= 12610 69
imp 12611 89
all 12612
imp 12613 89
= 216 9877
imp 12615 89
all 12616
imp 12617 89
= 12610 5
imp 12619 89
all 12620
imp 12621 89
imp 12622 229
imp 12618 12623
spec 12247 9877 12248
spec 12624 59 12625
= 51 9877
= 51 1
imp 12628 229
spec 110 51 1195
spec 12629 9877 12630
= 1 9877
refl 9877
law 12633
subst 12632 9877 51 9892 12634
mp 12627 12631 12635
mp 12618 12626 12636
= 12610 148
imp 12638 89
all 12639
imp 12640 89
imp 229 12641
imp 493 12642
= 7267 8602
imp 12644 89
all 12645
imp 12646 89
imp 108 12647
imp 359 12648
all 12649
spec 7282 5 7283
spec 12650 51 12651
spec 12643 1 12652
mp 225 12653 1195
mp 229 12654 1195
mp 12614 12637 12655
intro 12656
intro 12657
gen 12658
gen 12659
mp 237 12609 12660
intro 12661
imp 97 220
spec 175 0 1195
spec 12663 1 12664
mp 97 12665 2383
gen 12666
mp 221 12662 12667
intro 12668
spec 4589 1 4590
spec 2328 5 12670
spec 1547 1 1548
mp 108 12672 1195
mp 187 12673 1195
mp 186 12671 12674
mp 204 12675 1195
mp 4571 4572 12676
intro 12677
dne 12678
intro 12679
intro 12680
gen 12681
gen 12682
mp 215 12669 12683
intro 12684
mp 192 11878 1195
spec 1201 1 1195
+ 561 5
= 12688 1
= 1 133
refl 135
law 12691
subst 12690 135 17 1195 12692
subst 891 17 135 12693 2401
= 12688 128
+ 51 5619
+ 112 193
+ 127 6
= 1 12698
= 12698 1
+ 112 216
+ 127 7902
= 12702 1
+ 51 113
+ 51 5429
= 12705 216
spec 8140 1 8141
refl 12704
law 12708
subst 12706 113 5619 12707 12709
+ 127 216
+ 51 128
= 12711 12712
spec 8152 51 8153
spec 12713 1 12714
subst 12703 12704 12696 12710 12715
= 12698 128
refl 12697
law 12718
subst 12717 193 216 10364 12719
subst 12700 12701 12696 12716 12720
subst 12699 12697 12696 12721 12719
+ 8546 1
+ 7883 5
= 12724 1
+ 7883 1
= 12726 12712
spec 9752 112 9753
spec 12727 1 12728
subst 12725 12704 12696 12710 12729
= 12688 13
refl 665
law 12732
subst 12731 283 8546 8772 12733
subst 12689 12723 12696 12730 12734
subst 12689 12696 12697 12722 12735
subst 12695 193 5 11116 12736
subst 12689 135 17 12694 12737
mp 2323 12687 12738
intro 12739
mp 1203 1195 12740
intro 12741
gen 12742
mp 196 12686 12743
intro 12744
dne 12745
mp 2326 1195 12746
intro 12747
= 112 113
= 1 8758
refl 10320
law 12751
subst 12750 10320 17 10733 12752
subst 12749 0 1 11883 12753
subst 2137 25 5 1195 12754
mp 37 1195 12755
intro 12756
dne 12757
mp 2326 1195 12758
intro 12759
mp 192 12748 12760
intro 12761
dne 12762
mp 2326 1195 12763
intro 12764
gen 12765
mp 107 1195 12766
intro 12767
dne 12768
intro 12769
intro 12770
gen 12771
gen 12772
mp 211 12685 12773
intro 12774
imp 186 89
= 8 168
imp 12777 89
all 12778
imp 12779 89
imp 12776 12780
all 12781
imp 206 12782
all 12783
imp 97 89
imp 12785 2399
all 12786
ind 206
mp 97 1195 2383
intro 12789
dne 12790
intro 12791
gen 12792
mp 12787 12788 12793
= 25 283
imp 12795 89
all 12796
imp 12797 89
spec 175 1 1195
spec 174 17 12799
imp 12274 363
spec 12801 1 1195
imp 635 2150
spec 175 17 1195
spec 12803 1 12804
mp 121 12805 1195
subst 2142 193 5 11116 12806
mp 2326 1195 12807
intro 12808
mp 272 12802 12809
mp 264 12800 12810
subst 12270 193 5 11116 12811
mp 12798 1195 12812
intro 12813
gen 12814
mp 196 12686 12815
intro 12816
dne 12817
mp 12780 1195 12818
intro 12819
spec 97 6 1195
subst 12200 0 1 11883 12821
mp 12780 1195 12822
intro 12823
mp 192 12820 12824
intro 12825
dne 12826
intro 12827
gen 12828
intro 12829
gen 12830
mp 12784 12794 12831
mp 207 12775 12832
intro 12833
= 193 0
imp 12835 89
= 6 193
imp 12837 89
all 12838
imp 12839 89
imp 12836 12840
imp 198 12841
all 12842
= 0 0
imp 12844 89
= 0 193
imp 12846 89
all 12847
imp 12848 89
imp 12845 12849
ind 198
mp 12844 1195 2375
intro 12852
dne 12853
intro 12854
mp 12850 12851 12855
= 193 193
spec 12838 1 1195
refl 193
law 12859
mp 12857 12858 12860
intro 12861
intro 12862
intro 12863
gen 12864
mp 12843 12856 12865
mp 199 12834 12866
intro 12867
mp 186 12671 1195
spec 110 1 1195
spec 109 5 12870
subst 839 5 1 1195 2193
mp 842 12871 12872
mp 204 12869 12873
mp 4571 4572 12874
intro 12875
intro 12876
gen 12877
gen 12878
mp 190 12868 12879
intro 12880
nz 1
law 12882
+ 5 193
= 12884 10318
+ 1 6
= 12886 10350
= 6 0
imp 12887 12888
+ 1 168
= 12890 13
= 168 5
imp 12891 12892
all 12893
spec 46 193 1195
spec 12894 0 12895
spec 12889 5 12896
+ 17 6
= 12898 1
= 1 10320
refl 10318
law 12901
subst 12900 10318 5 10324 12902
subst 10296 5 10318 12903 1195
+ 17 7902
= 12905 1
+ 17 216
= 12907 10306
spec 7993 51 7994
spec 12908 1 12909
subst 12906 9238 10293 10304 12910
= 12898 25
refl 12884
law 12913
subst 12912 193 216 10364 12914
subst 12899 9237 10293 12911 12915
subst 12899 10293 7 10339 12916
subst 12899 7 10318 12904 12917
mp 12885 12897 12918
mp 12835 12883 12919
mp 89 1195 12920
intro 12921
gen 12922
mp 179 1195 12923
intro 12924
dne 12925
intro 12926
gen 12927
mp 182 12881 12928
intro 12929
spec 12553 1 1195
+ 283 5
= 12932 193
= 1 135
refl 25
law 12935
subst 12934 25 5 1195 12936
subst 839 5 25 12937 2193
= 12932 1
+ 51 42
s 25
s 135
= 1 12942
= 12942 1
+ 42 51
+ 5 112
+ 12946 51
= 12947 1
+ 1 10297
spec 9239 17 9241
+ 1 10315
+ 5 8754
= 12952 8
refl 12951
law 12954
subst 12953 10315 10297 10728 12955
+ 12946 1
= 12957 7991
spec 22 17 7683
spec 12958 51 12959
subst 12948 12951 12949 12956 12960
subst 12948 12949 12940 12950 12961
s 42
= 1 12947
+ 42 0
s 12965
+ 12946 0
s 12967
= 12968 193
add0 42
law 12970
refl 12966
law 12972
subst 12969 12965 42 12971 12973
addS 42 0
law 12975
subst 12948 12966 12963 12974 12976
refl 12945
law 12978
subst 12964 12945 12963 12977 12979
= 12942 193
spec 5620 1 5621
refl 12941
law 12983
subst 12981 25 42 12982 12984
subst 12944 12963 12945 12980 12985
subst 12944 12945 12940 12962 12986
subst 12943 12941 12940 12987 12984
+ 8546 5
= 12989 1
+ 51 135
= 12991 216
refl 10306
law 12993
subst 12992 25 42 12982 12994
= 12723 12704
spec 9752 17 9753
spec 12996 1 12997
subst 12990 10306 12940 12995 12998
= 12932 13
refl 169
law 13001
subst 13000 168 10297 10743 13002
subst 12939 10305 12940 12999 13003
subst 12939 12940 12941 12988 13004
subst 12933 25 5 12938 13005
mp 170 12931 13006
intro 13007
mp 12555 1195 13008
intro 13009
gen 13010
mp 107 1195 13011
intro 13012
dne 13013
intro 13014
gen 13015
gen 13016
mp 176 12930 13017
intro 13018
spec 130 1 1195
+ 113 5
= 13021 18
= 8469 113
= 5429 112
imp 13023 13024
= 5306 8
= 5305 5
imp 13026 13027
all 13028
spec 40 113 1195
spec 13029 17 13030
spec 13025 5 13031
+ 5429 17
= 13033 1
+ 1 12946
+ 133 5
= 1 13036
= 13036 1
+ 17 127
+ 13039 5
= 13040 1
+ 5 5619
spec 32 112 8009
+ 17 5429
= 13044 25
refl 7991
law 13046
subst 13045 113 5619 12707 13047
+ 13039 1
+ 17 128
= 13049 13050
spec 7640 112 7641
spec 13051 1 13052
subst 13041 7991 13042 13048 13053
subst 13041 13042 13035 13043 13054
= 13036 13
spec 8140 5 8141
refl 159
law 13058
subst 13056 135 12946 13057 13059
subst 13038 12957 13035 13055 13060
subst 13037 159 13035 13061 13059
+ 5619 5
+ 5 127
+ 13064 17
= 13065 1
+ 1 135
+ 5 133
= 13068 8
refl 13067
law 13070
subst 13069 135 12946 13057 13071
+ 13064 1
= 13073 8161
spec 22 112 7683
spec 13074 5 13075
subst 13066 13067 13035 13072 13076
= 13033 42
refl 13021
law 13079
subst 13078 113 5619 12707 13080
subst 13034 13063 13035 13077 13081
subst 13034 13035 159 13062 13082
subst 13034 159 18 1195 13083
mp 13022 13032 13084
mp 114 13020 13085
intro 13086
mp 132 1195 13087
intro 13088
gen 13089
mp 162 1195 13090
intro 13091
dne 13092
intro 13093
gen 13094
gen 13095
gen 13096
mp 167 13019 13097
intro 13098
* 364 112
+ 13100 1
= 13101 146
imp 13102 89
all 13103
imp 13104 89
* 512 127
+ 13106 1
= 13107 13100
imp 13108 89
all 13109
imp 13110 89
+ 8377 8248
+ 13100 13112
= 13113 146
spec 13109 13112 1195
+ 8402 64
+ 13106 13116
= 13117 8895
= 1 7524
refl 475
law 13120
subst 13119 475 127 1195 13121
subst 773 127 475 13122 6482
* 7524 5
+ 8402 13124
+ 13106 13125
* 7524 1
= 13126 13127
= 1 5429
refl 113
law 13130
subst 13129 113 17 1195 13131
subst 891 17 113 13132 2401
= 13126 1
+ 8377 8517
+ 7564 13135
+ 64 13136
* 475 113
* 7524 5429
= 1 13139
= 13139 1
+ 5 364
* 13142 5619
+ 17 512
* 13144 13064
= 13145 1
+ 64 8377
+ 7564 8517
+ 13147 13148
+ 8401 8402
* 127 512
+ 7583 13151
+ 13150 13152
= 13153 1
+ 8377 13148
+ 64 13155
+ 8402 13152
+ 8401 13157
= 13158 8420
+ 8402 7610
+ 7583 9737
= 13160 13161
spec 10787 7564 10788
spec 13162 8517 13163
refl 13156
law 13165
subst 13159 13155 13136 13164 13166
+ 13150 1
+ 8401 9737
= 13168 13169
spec 8537 8377 8538
spec 13170 13148 13171
subst 13154 13156 13137 13167 13172
* 5 5619
* 364 5619
+ 13174 13175
* 17 13064
* 512 13064
+ 13177 13178
= 13179 1
+ 13147 13175
+ 13150 13178
= 13182 13168
= 13178 1
+ 7899 13100
+ 8221 13106
= 13186 1
+ 7564 13100
+ 7583 13106
= 13189 7610
spec 8228 112 8229
refl 13188
law 13192
subst 13190 13100 8517 13191 13193
+ 1 13106
= 13186 13195
refl 13185
law 13197
subst 13196 7899 7564 8230 13198
subst 13187 13188 13148 13194 13199
* 512 8
+ 8221 8227
= 13201 13202
* 519 8
* 519 5
+ 13205 10931
= 13204 13206
all 13207
spec 74 364 1195
spec 13208 1 13209
spec 13203 112 13210
subst 13184 13185 13148 13200 13211
refl 13181
law 13213
subst 13183 13175 13148 13212 13214
+ 1 13178
= 13179 13216
= 13177 1
+ 59 8377
+ 69 8402
= 13220 10607
refl 13219
law 13222
subst 13221 59 64 9797 13223
spec 7751 1 7752
spec 72 112 13225
subst 13218 13219 13147 13224 13226
refl 13176
law 13228
subst 13217 13174 13147 13227 13229
subst 13180 13181 13149 13215 13230
* 13144 1
+ 70 8227
= 13232 13233
* 135 1
+ 238 59
= 13235 13236
all 13237
spec 80 5 1195
spec 13238 364 13239
spec 13234 5619 13240
subst 13146 13176 13149 13231 13241
subst 13146 13149 13137 13173 13242
* 13142 113
* 13144 5429
= 13245 13232
refl 13244
law 13247
subst 13246 113 5619 12707 13248
* 1 5429
= 13139 13250
spec 7845 5 7846
refl 13138
law 13253
subst 13251 475 13142 13252 13254
subst 13141 13244 13143 13249 13255
subst 13141 13143 13137 13243 13256
subst 13140 13138 13137 13257 13254
+ 7564 8377
+ 64 13259
+ 8517 13260
+ 7583 8402
+ 8401 13262
+ 13151 13263
= 13264 1
+ 8517 13259
+ 64 13266
+ 13151 13262
+ 8401 13268
= 13269 8420
= 13268 1
+ 8517 8377
+ 7564 13272
+ 13151 8402
+ 7583 13274
= 13275 7610
+ 13151 1
+ 1 13151
= 13277 13278
spec 15 8517 1195
spec 13279 8377 13280
refl 13273
law 13282
subst 13276 13272 13135 13281 13283
+ 13151 7610
+ 7583 13277
= 13285 13286
* 364 519
+ 13288 8
+ 13288 1
+ 5 13290
= 13289 13291
all 13292
spec 34 8517 1195
spec 13293 7564 13294
spec 13287 8377 13295
subst 13271 13273 13136 13284 13296
refl 13267
law 13298
subst 13270 13266 13136 13297 13299
+ 13151 8420
+ 8401 13277
= 13301 13302
spec 13293 64 13294
spec 13303 13259 13304
subst 13265 13267 13137 13300 13305
* 475 1
+ 8377 13307
+ 8517 13308
+ 13151 13125
= 13310 13277
= 13125 1
+ 64 7564
+ 8377 13313
+ 8401 7583
+ 8402 13315
= 13316 1
+ 8377 7564
+ 64 13318
+ 8402 7583
+ 8401 13320
= 13321 8420
spec 10608 7564 10609
refl 13319
law 13324
subst 13322 13318 13259 13323 13325
+ 8402 8420
= 13327 13169
spec 10787 64 10788
spec 13328 7564 13329
subst 13317 13319 13260 13326 13330
= 13125 9737
= 13124 1
* 13142 1
* 13144 5
= 13335 1
+ 59 7899
+ 69 8221
= 13338 1
+ 64 7899
+ 8401 8221
= 13341 8420
refl 13340
law 13343
subst 13342 7899 7564 8230 13344
= 13338 8234
refl 13337
law 13347
subst 13346 59 64 9797 13348
subst 13339 13340 13313 13345 13349
spec 13234 1 13240
subst 13336 13337 13313 13350 13351
= 13124 64
refl 13307
law 13354
subst 13353 475 13142 13252 13355
subst 13333 13334 13313 13352 13356
refl 13308
law 13358
subst 13332 13307 13313 13357 13359
subst 13312 13314 13260 13331 13360
refl 13309
law 13362
subst 13311 13308 13260 13361 13363
+ 1 13125
= 13126 13365
+ 13100 13308
refl 13367
law 13368
subst 13366 13100 8517 13191 13369
subst 13134 13309 13261 13364 13370
subst 13134 13261 13137 13306 13371
subst 13134 13137 13138 13258 13372
subst 13128 113 17 13133 13373
subst 13118 475 127 13123 13374
mp 13114 13115 13375
intro 13376
mp 13111 1195 13377
intro 13378
gen 13379
mp 116 1195 13380
intro 13381
dne 13382
mp 13105 1195 13383
intro 13384
gen 13385
mp 131 1195 13386
intro 13387
dne 13388
intro 13389
intro 13390
gen 13391
gen 13392
gen 13393
gen 13394
mp 158 13099 13395
intro 13396
+ 364 112
+ 13398 1
= 13399 133
imp 13400 89
all 13401
imp 13402 89
+ 512 127
+ 13404 1
= 13405 13398
imp 13406 89
all 13407
imp 13408 89
+ 13398 8
= 13410 133
spec 13407 8 1195
+ 13404 18
= 13413 5619
+ 7524 1
= 13413 13415
= 13413 1
+ 112 364
+ 5 13418
+ 1 13419
+ 475 113
+ 7524 5429
= 1 13422
= 13422 1
+ 13142 5619
+ 13144 13064
= 13426 1
+ 1 13418
+ 5 13428
spec 32 13418 8009
+ 364 5619
+ 5 13431
+ 512 13064
+ 17 13433
= 13434 25
= 13433 1
+ 1 13398
+ 5 13404
= 13438 8
spec 7845 112 7846
refl 13437
law 13441
subst 13439 13398 13418 13440 13442
+ 512 8
+ 5 2814
= 13444 13445
+ 519 8
+ 5 2819
= 13447 13448
all 13449
spec 34 364 1195
spec 13450 1 13451
spec 13446 112 13452
subst 13436 13437 13428 13443 13453
refl 13432
law 13455
subst 13435 13431 13428 13454 13456
+ 13144 1
+ 17 2814
= 13458 13459
spec 7640 364 7641
spec 13460 5619 13461
subst 13427 13432 13429 13457 13462
subst 13427 13429 13420 13430 13463
+ 13142 113
+ 13144 5429
= 13466 13458
refl 13465
law 13468
subst 13467 113 5619 12707 13469
+ 1 5429
= 13422 13471
refl 13421
law 13473
subst 13472 475 13142 13252 13474
subst 13424 13465 13425 13470 13475
subst 13424 13425 13420 13464 13476
subst 13423 13421 13420 13477 13474
+ 13418 13
+ 127 512
+ 13480 7692
= 13481 1
+ 1 13142
+ 112 13483
+ 5 13144
+ 127 13485
= 13486 1
+ 112 13142
+ 1 13488
+ 127 13144
+ 5 13490
= 13491 8
+ 127 25
= 13493 13050
spec 8152 5 8153
spec 13494 364 13495
refl 13489
law 13497
subst 13492 13488 13419 13496 13498
spec 8162 13142 8163
subst 13487 13489 13420 13499 13500
+ 364 13
+ 112 13502
+ 512 7692
+ 127 13504
= 13505 128
= 13504 1
+ 1 475
+ 5 7524
= 13509 8
refl 13508
law 13511
subst 13510 475 13142 13252 13512
spec 13446 5 13452
subst 13507 13508 13483 13513 13514
refl 13503
law 13516
subst 13506 13502 13483 13515 13517
+ 13480 1
+ 127 2814
= 13519 13520
+ 475 1
= 13522 8149
all 13523
spec 23 112 1195
spec 13524 364 13525
spec 13521 13 13526
subst 13482 13503 13484 13518 13527
subst 13482 13484 13420 13501 13528
+ 13418 8
+ 13480 18
= 13531 13519
refl 13530
law 13533
subst 13532 8 13 7951 13534
+ 1 18
= 13413 13536
refl 13410
law 13538
subst 13537 13398 13418 13440 13539
subst 13417 13530 13479 13535 13540
subst 13417 13479 13420 13529 13541
subst 13417 13420 13421 13478 13542
subst 13416 113 17 13133 13543
subst 13414 475 127 13123 13544
mp 13411 13412 13545
intro 13546
mp 13409 1195 13547
intro 13548
gen 13549
mp 116 1195 13550
intro 13551
dne 13552
mp 13403 1195 13553
intro 13554
gen 13555
mp 131 1195 13556
intro 13557
dne 13558
intro 13559
intro 13560
gen 13561
gen 13562
gen 13563
gen 13564
mp 145 13397 13565
intro 13566
= 8160 17
spec 12467 8 1195
+ 364 18
= 13570 1
= 13570 13
= 1 5305
subst 13573 5429 112 1195 5436
subst 971 112 5429 13574 2430
+ 1 13064
+ 5305 5
= 1 13577
= 13577 1
+ 5616 5
= 13580 1
+ 5 6513
spec 32 127 8009
+ 17 475
= 13584 25
spec 7916 1 7917
refl 8161
law 13587
subst 13585 128 6513 13586 13588
+ 5616 1
+ 17 3282
= 13590 13591
spec 7640 127 7641
spec 13592 1 13593
subst 13581 8161 13582 13589 13594
subst 13581 13582 13576 13583 13595
= 13577 13
spec 7916 5 7917
refl 8469
law 13599
subst 13597 5429 13064 13598 13600
subst 13579 13073 13576 13596 13601
subst 13578 8469 13576 13602 13600
+ 127 13
+ 364 7692
= 13605 1
+ 5 5305
= 13607 8
refl 13471
law 13609
subst 13608 5429 13064 13598 13610
all 13446
spec 34 127 1195
spec 13612 1 13613
spec 8151 5 13614
subst 13606 13471 13576 13611 13615
= 13570 3282
refl 8160
law 13618
subst 13617 8 13 7951 13619
subst 13571 13604 13576 13616 13620
subst 13571 13576 8469 13603 13621
subst 13572 5429 112 13575 13622
subst 13571 113 17 13133 13623
mp 13568 13569 13624
intro 13625
mp 12469 1195 13626
intro 13627
gen 13628
mp 116 1195 13629
intro 13630
dne 13631
mp 7194 1195 13632
intro 13633
gen 13634
mp 116 1195 13635
intro 13636
dne 13637
intro 13638
intro 13639
gen 13640
gen 13641
gen 13642
mp 126 13567 13643
intro 13644
= 10318 1
spec 106 0 1195
= 10320 1
subst 13648 5 1 1195 10324
mp 13646 13647 13649
intro 13650
intro 13651
gen 13652
gen 13653
mp 111 13645 13654
intro 13655
= 10345 193
spec 100 51 1195
= 1 6
subst 13659 193 216 10364 12860
subst 10349 216 193 13660 10347
mp 13657 13658 13661
intro 13662
gen 13663
mp 103 13656 13664
intro 13665
spec 95 1 1195
spec 3 1 1195
mp 3 13667 13668
intro 13669
gen 13670
mp 98 13666 13671
intro 13672
= 10350 1
spec 90 0 1195
mp 13674 13675 10354
intro 13676
gen 13677
mp 93 13673 13678
intro 13679
* 69 193
* 5 193
* 17 13682
= 13681 13683
imp 84 13684
all 13685
* 59 0
* 1 0
* 5 13688
= 13687 13689
ind 84
* 69 0
= 13692 1
* 5 0
* 17 0
= 13695 70
= 1 13694
mul0 1
law 13698
refl 13688
law 13700
subst 13697 13688 0 13699 13701
refl 13694
law 13703
subst 13696 0 13688 13702 13704
= 1 13695
mul0 5
law 13707
subst 13706 13694 0 13708 13704
subst 2365 13694 13689 13705 13709
mul0 59
law 13711
subst 13693 0 13689 13710 13712
mp 13690 13691 13713
* 348 6
= 13715 1
+ 82 69
* 348 5
+ 13718 348
= 13719 1
+ 83 69
+ 11038 348
= 13722 1
+ 59 5
* 17 13724
+ 69 17
* 112 13726
= 13727 238
* 17 6
= 1 13729
mulS 5 1
law 13731
refl 13682
law 13733
subst 13730 13682 13724 13732 13734
refl 13725
law 13736
subst 13728 13724 13682 13735 13737
= 1 13727
+ 69 1
* 112 13740
+ 11038 238
= 13741 13742
spec 8605 59 8606
spec 13743 5 13744
subst 13739 13725 13721 13745 13737
subst 13723 13725 13683 13738 13746
= 13719 10102
refl 13717
law 13749
subst 13748 82 83 1195 13750
subst 13720 13721 13683 13747 13751
mulS 69 1
law 13753
subst 13716 13717 13683 13752 13754
intro 13755
gen 13756
mp 13686 13714 13757
gen 13758
gen 13759
mp 87 13680 13760
intro 13761
+ 112 17
* 13763 5
= 13764 1
* 1 18
* 5 13763
= 13767 1
+ 9705 64
+ 8377 8401
= 13770 1
+ 70 64
+ 148 8401
+ 148 1
= 13773 13774
spec 66 1 1195
spec 65 5 13776
refl 13772
law 13778
subst 13775 64 59 13777 13779
+ 1 8401
= 13770 13781
spec 65 17 13776
refl 13769
law 13784
subst 13782 9705 70 13783 13785
subst 13771 13772 77 13780 13786
* 5 113
+ 8377 59
= 13788 13789
spec 73 17 7788
spec 13790 5 13791
subst 13768 13769 77 13787 13792
* 13763 1
* 1 13763
= 13794 13795
spec 66 18 1195
spec 13796 1 13797
subst 13765 13766 77 13793 13798
gen 13799
gen 13800
gen 13801
mp 81 13762 13802
intro 13803
* 17 12884
* 17 193
+ 69 13806
= 13805 13807
imp 72 13808
all 13809
* 5 10350
+ 59 13694
= 13811 13812
ind 72
* 17 10318
= 13815 1
= 69 1
+ 59 0
+ 69 0
= 13819 13740
refl 13818
law 13821
subst 13820 0 13694 13709 13822
= 1 13819
add0 59
law 13825
subst 13824 13818 59 13826 13822
subst 13817 13818 13812 13823 13827
= 13815 70
refl 13811
law 13830
subst 13829 10350 1 10354 13831
subst 13816 59 13812 13828 13832
mp 13813 13814 13833
* 112 12898
= 13835 1
* 17 9
s 18
* 112 13838
= 13839 1
+ 68 17
* 112 18
+ 13842 112
= 13843 1
+ 71 17
+ 348 148
+ 13846 112
= 13847 1
+ 70 17
+ 69 13849
+ 148 112
+ 348 13851
+ 348 1
= 13852 13853
* 112 6
= 1 13855
mulS 17 1
law 13857
refl 13806
law 13859
subst 13856 13806 13849 13858 13860
refl 13850
law 13862
subst 13854 13849 13806 13861 13863
+ 13846 1
+ 348 13774
= 13865 13866
+ 8372 5
+ 13868 1
+ 8372 8
= 13869 13870
all 13871
spec 23 69 1195
spec 13872 70 13873
spec 13867 17 13874
subst 13848 13850 13807 13864 13875
= 13843 5619
refl 13841
law 13878
subst 13877 68 71 1195 13879
subst 13844 13845 13807 13876 13880
mulS 17 8
law 13882
subst 13840 13841 13807 13881 13883
= 13835 238
addS 5 1
law 13886
refl 13805
law 13888
subst 13885 12884 9 13887 13889
subst 13836 13837 13807 13884 13890
intro 13891
gen 13892
mp 13810 13834 13893
gen 13894
gen 13895
mp 75 13804 13896
intro 13897
= 13682 11903
imp 65 13899
all 13900
= 13688 48
ind 65
= 13694 1
* 0 5
= 1 13905
spec 49 1 1195
refl 48
law 13908
subst 13906 48 0 13907 13909
subst 13904 0 48 13910 13699
mp 13902 13903 13911
= 13729 1
= 13726 1
+ 64 5
* 6 17
= 1 13916
spec 62 1 1195
spec 61 5 13918
refl 11903
law 13920
subst 13917 11903 13915 13919 13921
= 13726 42
refl 13724
law 13924
subst 13923 59 64 1195 13925
subst 13914 13915 11903 13922 13926
subst 13913 13724 11903 13927 13732
intro 13928
gen 13929
mp 13901 13912 13930
gen 13931
mp 67 13898 13932
intro 13933
* 6 193
+ 13682 193
= 13935 13936
imp 61 13937
all 13938
+ 13688 0
= 12022 13940
ind 61
= 12026 1
+ 13694 0
= 1 13944
add0 13688
law 13946
refl 13940
law 13948
subst 13945 13940 13688 13947 13949
subst 2365 13688 13940 13950 13702
subst 13943 0 13940 13951 12030
mp 13941 13942 13952
* 168 6
= 13954 1
+ 10572 168
= 13956 1
+ 60 6
+ 69 5
+ 13959 168
= 13960 1
+ 60 5
s 13962
+ 13959 17
s 13964
= 13965 1
+ 13724 1
s 13967
+ 13726 5
s 13969
= 13970 1
+ 13724 193
+ 13726 6
= 13973 12886
refl 13972
law 13975
subst 13974 13724 13682 13735 13976
= 1 13973
addS 13724 1
law 13979
subst 13978 13972 13968 13980 13976
subst 13971 13972 13936 13977 13981
= 13965 193
+ 13959 1
+ 13740 5
= 13984 13985
+ 445 1
+ 13853 5
= 13987 13988
all 13989
spec 29 59 1195
spec 13990 1 13991
spec 13986 5 13992
refl 13963
law 13994
subst 13983 13962 13967 13993 13995
subst 13966 13968 13936 13982 13996
addS 60 5
law 13998
subst 13961 13963 13936 13997 13999
= 13956 12890
subst 14001 58 60 1195 12154
subst 13957 13958 13936 14000 14002
mulS 6 1
law 14004
subst 13955 12152 13936 14003 14005
intro 14006
gen 14007
mp 13939 13953 14008
gen 14009
mp 63 13934 14010
intro 14011
* 51 193
= 14013 193
imp 56 14014
all 14015
* 51 0
= 14017 0
ind 56
mul0 51
law 14020
mp 14018 14019 14021
* 51 6
= 14023 1
+ 55 51
+ 8210 51
= 14026 1
+ 55 0
s 14028
+ 8210 0
s 14030
= 14031 1
s 55
s 8210
= 14034 193
refl 14033
law 14036
subst 14035 55 1 1195 14037
= 14031 193
add0 55
law 14040
refl 14029
law 14042
subst 14039 14028 55 14041 14043
subst 14032 14033 193 14038 14044
addS 55 0
law 14046
subst 14027 14029 193 14045 14047
mulS 51 1
law 14049
subst 14024 14025 193 14048 14050
intro 14051
gen 14052
mp 14016 14022 14053
mp 57 14012 14054
intro 14055
= 7734 1
+ 13688 1
+ 13694 5
= 14059 1
= 14059 13
refl 14058
law 14062
subst 14061 13688 0 13699 14063
subst 14060 2 1 13668 14064
mulS 1 0
law 14066
subst 14057 14058 1 14065 14067
gen 14068
mp 54 14056 14069
intro 14070
* 0 193
= 14072 0
imp 49 14073
all 14074
* 0 0
= 14076 0
ind 49
mul0 0
law 14079
mp 14077 14078 14080
* 0 6
= 14082 1
+ 48 0
+ 13905 0
= 14085 1
add0 48
law 14087
subst 14086 48 0 1195 14088
mulS 0 1
law 14090
subst 14083 14084 0 14089 14091
intro 14092
gen 14093
mp 14075 14081 14094
mp 50 14071 14095
intro 14096
= 113 25
imp 14098 1761
= 128 8
imp 14100 1785
all 14101
spec 40 17 1195
spec 14102 5 14103
spec 14099 1 14104
= 135 1
= 12946 1
spec 14 5 10346
subst 14107 13 8 14108 1195
subst 14106 42 8 14109 12982
mp 36 14105 14110
intro 14111
gen 14112
gen 14113
gen 14114
mp 47 14097 14115
intro 14116
+ 17 193
= 14118 12884
imp 14119 37
imp 38 14120
all 14121
= 10318 10350
imp 14123 104
ind 38
subst 13648 10350 1 10354 1195
subst 1540 10318 1 14126 12903
intro 14127
mp 14124 14125 14128
= 12941 9
inj 25 8
law 14131
+ 112 6
= 14133 1
subst 14134 12884 9 13887 1195
= 1 14133
addS 17 1
law 14137
refl 14118
law 14139
subst 14136 14118 12941 14138 14140
subst 12944 14118 9 14135 14141
mp 14130 14132 14142
mp 36 1195 14143
intro 14144
intro 14145
gen 14146
mp 14122 14129 14147
gen 14148
gen 14149
mp 41 14117 14150
intro 14151
+ 112 18
= 14153 1
+ 13763 5
= 14155 1
+ 7692 1
+ 17 112
+ 14158 1
= 14159 8447
spec 7640 17 7641
spec 14160 1 14161
= 14155 13
spec 5620 5 5621
refl 19
law 14165
subst 14163 18 7692 14164 14166
subst 14156 14157 31 14162 14167
= 1 14155
+ 13763 1
= 14170 8446
spec 8471 5 8472
spec 14171 1 14172
subst 14169 19 20 14173 14166
subst 14154 19 31 14168 14174
gen 14175
gen 14176
gen 14177
mp 35 14152 14178
intro 14179
+ 17 13
+ 135 17
= 1 14182
spec 8471 1 8472
spec 7639 5 14184
refl 26
law 14186
subst 14183 26 14181 14185 14187
= 14153 113
refl 20
law 14190
subst 14189 8 13 7951 14191
subst 14154 14181 26 14188 14192
subst 14156 20 26 14193 14173
gen 14194
gen 14195
gen 14196
mp 30 14180 14197
intro 14198
+ 18 193
+ 17 12884
= 14200 14201
imp 21 14202
all 14203
+ 8 0
+ 5 10350
= 14205 14206
ind 21
+ 18 0
= 14209 1
= 18 25
= 1 10318
refl 10350
law 14213
subst 14212 10350 1 10354 14214
refl 8
law 14216
subst 14211 1 10350 14215 14217
add0 8
law 14219
subst 14210 8 14206 14218 14220
mp 14207 14208 14221
+ 13763 6
= 14223 1
s 19
s 14155
= 14226 1
s 20
s 14153
= 14229 1
+ 17 9
+ 112 13838
= 14232 113
= 1 12898
subst 14234 12884 9 13887 12914
refl 14231
law 14236
subst 14233 9 12884 14235 14237
= 1 14232
addS 17 8
law 14240
subst 14239 14231 14228 14241 14237
subst 14230 14231 14201 14238 14242
= 14226 193
refl 14225
law 14245
subst 14244 19 20 1195 14246
subst 14227 14228 14201 14243 14247
addS 18 1
law 14249
subst 14224 14225 14201 14248 14250
intro 14251
gen 14252
mp 14204 14222 14253
gen 14254
gen 14255
mp 24 14199 14256
intro 14257
= 12884 10288
imp 14 14259
all 14260
= 10350 2
ind 14
+ 0 5
= 1 14264
refl 2
law 14266
subst 14265 2 1 13668 14267
subst 13646 1 2 14268 10354
mp 14262 14263 14269
= 13838 1
s 13
= 1 10291
spec 11 1 1195
spec 10 5 14274
subst 14273 10288 14272 14275 10366
= 13838 193
refl 9
law 14278
subst 14277 8 13 1195 14279
subst 14271 14272 10288 14276 14280
subst 12899 9 10288 14281 13887
intro 14282
gen 14283
mp 14261 14270 14284
gen 14285
mp 16 14258 14286
intro 14287
+ 6 193
s 12884
= 14289 14290
imp 10 14291
all 14292
+ 193 0
= 14294 10351
ind 10
+ 6 0
= 14297 1
subst 12837 1 10350 14215 12860
add0 193
law 14300
subst 14298 193 10351 14299 14301
mp 14295 14296 14302
+ 168 6
= 14304 1
s 7
s 10294
= 14307 1
s 9
s 13838
= 14310 193
refl 14309
law 14312
subst 14311 9 12884 14235 14313
= 14307 193
refl 14306
law 14316
subst 14315 7 9 1195 14317
subst 14308 14309 14290 14314 14318
addS 6 1
law 14320
subst 14305 14306 14290 14319 14321
intro 14322
gen 14323
mp 14293 14303 14324
gen 14325
mp 12 14288 14326
intro 14327
+ 0 193
= 14329 193
imp 3 14330
all 14331
+ 0 0
= 14333 0
ind 3
add0 0
law 14336
mp 14334 14335 14337
+ 0 6
= 14339 1
s 2
s 14264
= 14342 193
refl 14341
law 14344
subst 14343 2 1 1195 14345
addS 0 1
law 14347
subst 14340 14341 193 14346 14348
intro 14349
gen 14350
mp 14332 14338 14351
mp 4 14328 14352"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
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
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6)))))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))) → False) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))))) :=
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
