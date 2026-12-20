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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
s 11
+ 12 2
v n8
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n9
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n4
s 31
= 13 32
imp 33 7
all 34
imp 35 7
imp 30 36
imp 10 37
all 38
all 39
v n3
s 41
+ 42 2
v n6
s 44
= 43 45
imp 46 7
all 47
imp 48 7
= 3 45
imp 50 7
all 51
imp 52 7
* 42 21
s 54
= 13 55
imp 56 7
all 57
imp 58 7
v n10
* 2 55
+ 61 11
= 60 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 59 67
imp 68 7
* 1 21
s 70
= 13 71
imp 72 7
all 73
imp 74 7
* 2 71
+ 76 11
= 60 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 75 82
imp 83 7
= 0 11
imp 84 85
imp 69 86
imp 53 87
imp 49 88
all 89
all 90
all 91
* 42 44
s 93
= 13 94
imp 95 7
all 96
imp 97 7
v n7
* 2 94
+ 100 11
= 99 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 98 106
imp 107 7
= 3 4
imp 109 7
all 110
imp 111 7
* 1 44
s 113
= 13 114
imp 115 7
all 116
imp 117 7
* 2 114
+ 119 11
= 99 120
imp 121 7
all 122
imp 123 7
imp 124 7
imp 118 125
imp 126 7
= 2 31
= 11 41
imp 128 129
imp 128 7
= 11 2
imp 131 132
imp 133 7
imp 130 134
imp 135 7
imp 136 7
imp 69 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 127 142
imp 112 143
all 144
all 145
= 13 31
imp 147 7
all 148
imp 149 7
imp 127 150
imp 112 151
all 152
all 153
= 43 44
imp 155 7
all 156
imp 157 7
= 3 44
imp 159 7
all 160
imp 161 7
* 42 99
s 163
= 13 164
imp 165 7
all 166
imp 167 7
* 2 164
+ 169 11
= 14 170
imp 171 7
all 172
imp 173 7
imp 174 7
imp 168 175
imp 176 7
* 1 99
s 178
= 13 179
imp 180 7
all 181
imp 182 7
* 2 179
+ 184 11
= 14 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 183 190
imp 191 7
imp 192 85
imp 177 193
imp 162 194
imp 158 195
all 196
all 197
all 198
imp 199 7
imp 154 200
imp 201 7
imp 146 202
imp 108 203
imp 92 204
imp 40 205
all 206
all 207
all 208
all 209
all 210
all 211
all 212"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 8 6
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
s 17
+ 93 1
= 94 5
imp 95 44
all 96
imp 97 44
imp 54 44
imp 98 99
all 100
all 101
= 1 0
imp 103 44
s 1
= 5 105
imp 106 44
all 107
imp 108 44
imp 104 109
all 110
imp 99 98
imp 58 112
all 113
all 114
v n4
= 63 116
imp 117 44
all 118
imp 119 44
= 25 116
imp 121 44
all 122
imp 123 44
= 5 17
imp 125 44
= 5 62
= 1 17
imp 127 128
imp 127 44
= 1 5
imp 130 131
imp 132 44
imp 129 133
imp 134 44
= 7 116
imp 136 44
all 137
imp 138 44
imp 135 139
imp 126 140
imp 124 141
imp 120 142
all 143
all 144
all 145
all 146
= 94 6
imp 148 44
all 149
imp 150 44
imp 151 58
all 152
all 153
= 17 62
imp 155 44
= 17 116
= 1 62
imp 157 158
imp 157 44
imp 160 128
imp 161 44
imp 159 162
imp 163 44
= 5 116
imp 165 158
imp 165 44
imp 167 131
imp 168 44
imp 166 169
imp 170 44
imp 171 32
imp 164 172
imp 130 173
imp 156 174
all 175
all 176
all 177
all 178
all 179
s 62
+ 181 1
v n6
= 182 183
imp 184 44
all 185
imp 186 44
= 94 183
imp 188 44
all 189
imp 190 44
v n7
* 181 192
s 193
= 7 194
imp 195 44
all 196
imp 197 44
v n8
* 1 194
+ 200 5
= 199 201
imp 202 44
all 203
imp 204 44
imp 205 44
imp 198 206
imp 207 44
* 93 192
s 209
= 7 210
imp 211 44
all 212
imp 213 44
* 1 210
+ 215 5
= 199 216
imp 217 44
all 218
imp 219 44
imp 220 44
imp 214 221
imp 222 44
imp 223 32
imp 208 224
imp 191 225
imp 187 226
all 227
all 228
all 229
v n5
= 94 231
imp 232 44
all 233
imp 234 44
* 93 183
s 236
= 7 237
imp 238 44
all 239
imp 240 44
* 1 237
+ 242 5
= 192 243
imp 244 44
all 245
imp 246 44
imp 247 44
imp 241 248
imp 249 44
imp 250 139
imp 235 251
all 252
all 253
hyp
v n9
* 181 256
s 257
= 7 258
imp 259 44
all 260
imp 261 44
v n10
* 1 258
+ 264 5
= 263 265
imp 266 44
all 267
imp 268 44
imp 269 44
imp 262 270
imp 271 44
= 1 116
imp 273 127
imp 273 44
imp 275 54
imp 276 44
imp 274 277
imp 278 44
imp 279 44
imp 272 280
imp 281 44
imp 282 44
all 283
s 116
* 285 263
s 286
= 7 287
imp 288 44
all 289
imp 290 44
v n11
* 1 287
+ 293 5
= 292 294
imp 295 44
all 296
imp 297 44
imp 298 44
imp 291 299
imp 300 44
= 1 231
imp 302 165
imp 302 44
imp 304 54
imp 305 44
imp 303 306
imp 307 44
imp 308 44
imp 301 309
imp 310 44
imp 311 44
all 312
imp 313 44
imp 208 314
imp 187 315
= 94 192
imp 317 44
all 318
imp 319 44
* 93 199
s 321
= 7 322
imp 323 44
all 324
imp 325 44
* 1 322
+ 327 5
= 256 328
imp 329 44
all 330
imp 331 44
imp 332 44
imp 326 333
imp 334 44
* 181 292
s 336
= 7 337
imp 338 44
all 339
imp 340 44
v n12
* 1 337
+ 343 5
= 342 344
imp 345 44
all 346
imp 347 44
imp 348 44
imp 341 349
imp 350 44
= 1 183
= 5 231
imp 352 353
imp 352 44
imp 355 54
imp 356 44
imp 354 357
imp 358 44
imp 359 44
imp 351 360
imp 361 44
imp 362 44
all 363
imp 364 44
imp 335 365
imp 320 366
all 367
spec 368 5 255
spec 316 1 369
mp 235 370 255
mp 250 371 255
imp 158 44
= 8 231
imp 374 44
all 375
imp 376 44
+ 116 1
= 378 231
imp 379 44
all 380
imp 381 44
+ 231 1
= 383 183
imp 384 44
all 385
imp 386 44
= 25 183
imp 388 44
all 389
imp 390 44
imp 353 273
imp 353 44
imp 393 131
imp 394 44
imp 392 395
imp 396 44
= 7 183
imp 398 44
all 399
imp 400 44
imp 397 401
imp 167 402
imp 391 403
imp 387 404
+ 183 1
= 406 192
imp 407 44
all 408
imp 409 44
= 25 192
imp 411 44
all 412
imp 413 44
= 5 183
imp 415 302
imp 415 44
imp 417 131
imp 418 44
imp 416 419
imp 420 44
= 7 192
imp 422 44
all 423
imp 424 44
imp 421 425
imp 393 426
imp 414 427
imp 410 428
all 429
= 63 199
imp 431 44
all 432
imp 433 44
= 25 199
imp 435 44
all 436
imp 437 44
= 5 192
imp 439 128
imp 439 44
imp 441 131
imp 442 44
imp 440 443
imp 444 44
= 7 199
imp 446 44
all 447
imp 448 44
imp 445 449
imp 126 450
imp 438 451
imp 434 452
all 453
all 454
spec 146 116 255
spec 455 62 456
spec 430 1 457
spec 405 5 458
+ 285 1
s 231
= 460 461
imp 462 44
all 463
imp 464 44
+ 461 1
= 466 6
imp 467 44
all 468
imp 469 44
= 383 5
imp 471 44
all 472
imp 473 44
imp 470 474
spec 153 62 255
spec 475 116 476
s 183
* 478 256
s 479
= 460 480
imp 481 44
all 482
imp 483 44
* 1 480
+ 485 116
= 263 486
imp 487 44
all 488
imp 489 44
imp 490 44
imp 484 491
imp 492 44
+ 478 1
= 494 478
imp 495 44
all 496
imp 497 44
s 192
+ 499 1
= 500 499
imp 501 44
all 502
imp 503 44
* 499 263
s 505
= 7 506
imp 507 44
all 508
imp 509 44
* 1 506
+ 511 5
= 292 512
imp 513 44
all 514
imp 515 44
imp 516 44
imp 510 517
imp 518 44
= 7 478
imp 520 44
all 521
imp 522 44
imp 519 523
imp 504 524
s 199
= 94 526
imp 527 44
all 528
imp 529 44
* 93 292
s 531
= 7 532
imp 533 44
all 534
imp 535 44
* 1 532
+ 537 5
= 342 538
imp 539 44
all 540
imp 541 44
imp 542 44
imp 536 543
imp 544 44
= 7 499
imp 546 44
all 547
imp 548 44
imp 545 549
imp 530 550
all 551
spec 552 231 255
spec 525 62 553
spec 47 461 255
mp 498 554 555
mp 493 556 255
mp 465 477 557
mp 382 459 558
= 7 461
imp 560 44
all 561
imp 562 44
spec 153 1 255
spec 152 116 564
= 182 478
imp 566 44
all 567
imp 568 44
= 460 499
imp 570 44
all 571
imp 572 44
imp 301 523
imp 573 574
spec 552 17 255
spec 575 1 576
= 406 478
imp 578 44
all 579
imp 580 44
= 460 192
imp 582 44
all 583
imp 584 44
+ 192 1
= 586 5
imp 587 44
all 588
imp 589 44
= 460 5
imp 591 44
all 592
imp 593 44
imp 590 594
imp 585 595
= 466 17
imp 597 44
all 598
imp 599 44
= 466 5
imp 601 44
all 602
imp 603 44
imp 58 604
imp 600 605
all 606
spec 75 93 255
spec 607 231 608
spec 596 461 609
mp 187 610 255
spec 52 231 255
mp 581 611 612
mp 569 577 613
mp 272 614 255
mp 563 565 615
mp 377 559 616
= 17 231
= 62 1
imp 619 44
imp 594 620
spec 101 17 255
spec 621 231 622
mp 187 623 255
= 460 258
imp 625 44
all 626
imp 627 44
+ 264 116
= 263 629
imp 630 44
all 631
imp 632 44
imp 633 44
imp 628 634
imp 635 44
= 62 183
imp 519 637
imp 301 638
imp 504 639
imp 573 640
= 466 526
imp 642 44
all 643
imp 644 44
* 461 292
s 646
= 7 647
imp 648 44
all 649
imp 650 44
* 1 647
+ 652 5
= 342 653
imp 654 44
all 655
imp 656 44
imp 657 44
imp 651 658
imp 659 44
= 116 5
imp 545 661
imp 660 662
imp 530 663
imp 645 664
all 665
s 256
= 182 667
imp 668 44
all 669
imp 670 44
= 94 667
imp 672 44
all 673
imp 674 44
* 181 342
s 676
= 7 677
imp 678 44
all 679
imp 680 44
v n13
* 1 677
+ 683 5
= 682 684
imp 685 44
all 686
imp 687 44
imp 688 44
imp 681 689
imp 690 44
* 93 342
s 692
= 7 693
imp 694 44
all 695
imp 696 44
* 1 693
+ 698 5
= 682 699
imp 700 44
all 701
imp 702 44
imp 703 44
imp 697 704
imp 705 44
imp 706 32
imp 691 707
imp 675 708
imp 671 709
all 710
all 711
spec 712 17 255
spec 666 231 713
spec 641 62 714
mp 569 715 613
mp 498 716 555
subst 301 1 62 255 255
mp 636 717 718
mp 493 719 255
mp 618 624 720
intro 721
mp 373 617 722
mp 279 723 255
intro 724
mp 279 255 255
intro 726
intro 727
mp 281 255 728
intro 729
dne 730
mp 279 725 731
intro 732
mp 272 255 255
intro 734
intro 735
mp 281 255 736
intro 737
dne 738
mp 272 733 739
intro 740
mp 282 741 255
mp 235 255 742
intro 743
gen 744
mp 284 372 745
intro 746
dne 747
intro 748
intro 749
gen 750
gen 751
mp 254 255 752
* 285 199
s 754
= 7 755
imp 756 44
all 757
imp 758 44
* 1 755
+ 760 5
= 256 761
imp 762 44
all 763
imp 764 44
imp 765 44
imp 759 766
imp 767 44
imp 660 360
imp 769 44
imp 770 44
all 771
imp 772 44
imp 768 773
imp 585 774
= 94 199
imp 776 44
all 777
imp 778 44
* 93 256
s 780
= 7 781
imp 782 44
all 783
imp 784 44
* 1 781
+ 786 5
= 263 787
imp 788 44
all 789
imp 790 44
imp 791 44
imp 785 792
imp 793 44
= 1 192
imp 795 415
imp 795 44
imp 797 54
imp 798 44
imp 796 799
imp 800 44
imp 801 44
imp 691 802
imp 803 44
imp 804 44
all 805
imp 806 44
imp 794 807
imp 779 808
all 809
spec 810 17 255
spec 775 1 811
mp 187 812 255
mp 208 813 255
= 62 17
* 285 292
s 816
= 7 817
imp 818 44
all 819
imp 820 44
* 1 817
+ 822 5
= 342 823
imp 824 44
all 825
imp 826 44
imp 827 44
imp 821 828
imp 829 44
imp 352 618
= 17 1
imp 355 832
imp 833 44
imp 831 834
imp 835 44
imp 836 44
imp 830 837
imp 838 44
imp 839 44
all 840
* 181 199
s 842
= 94 843
imp 844 44
all 845
imp 846 44
* 1 843
+ 848 17
= 256 849
imp 850 44
all 851
imp 852 44
imp 853 44
imp 847 854
imp 855 44
= 182 192
imp 857 44
all 858
imp 859 44
= 460 199
imp 861 44
all 862
imp 863 44
* 285 256
s 865
= 7 866
imp 867 44
all 868
imp 869 44
* 1 866
+ 871 5
= 263 872
imp 873 44
all 874
imp 875 44
imp 876 44
imp 870 877
imp 878 44
* 461 342
s 880
= 7 881
imp 882 44
all 883
imp 884 44
* 1 881
+ 886 5
= 682 887
imp 888 44
all 889
imp 890 44
imp 891 44
imp 885 892
imp 893 44
imp 894 802
imp 895 44
imp 896 44
all 897
imp 898 44
imp 879 899
imp 864 900
= 94 256
imp 902 44
all 903
imp 904 44
* 93 263
s 906
= 7 907
imp 908 44
all 909
imp 910 44
* 1 907
+ 912 5
= 292 913
imp 914 44
all 915
imp 916 44
imp 917 44
imp 911 918
imp 919 44
* 181 682
s 921
= 7 922
imp 923 44
all 924
imp 925 44
v n14
* 1 922
+ 928 5
= 927 929
imp 930 44
all 931
imp 932 44
imp 933 44
imp 926 934
imp 935 44
= 1 199
imp 937 439
imp 937 44
imp 939 54
imp 940 44
imp 938 941
imp 942 44
imp 943 44
imp 936 944
imp 945 44
imp 946 44
all 947
imp 948 44
imp 920 949
imp 905 950
all 951
spec 952 17 255
spec 901 5 953
mp 860 954 255
mp 856 955 255
= 116 62
= 460 526
imp 958 44
all 959
imp 960 44
= 494 667
imp 962 44
all 963
imp 964 44
= 466 667
imp 966 44
all 967
imp 968 44
* 478 342
s 970
= 7 971
imp 972 44
all 973
imp 974 44
* 1 971
+ 976 5
= 682 977
imp 978 44
all 979
imp 980 44
imp 981 44
imp 975 982
imp 983 44
= 231 116
imp 894 985
imp 984 986
imp 969 987
imp 965 988
s 263
= 500 990
imp 991 44
all 992
imp 993 44
= 94 990
imp 995 44
all 996
imp 997 44
* 499 682
s 999
= 7 1000
imp 1001 44
all 1002
imp 1003 44
* 1 1000
+ 1005 5
= 927 1006
imp 1007 44
all 1008
imp 1009 44
imp 1010 44
imp 1004 1011
imp 1012 44
* 93 682
s 1014
= 7 1015
imp 1016 44
all 1017
imp 1018 44
* 1 1015
+ 1020 5
= 927 1021
imp 1022 44
all 1023
imp 1024 44
imp 1025 44
imp 1019 1026
imp 1027 44
= 183 5
imp 1028 1029
imp 1013 1030
imp 998 1031
imp 994 1032
all 1033
s 292
= 182 1035
imp 1036 44
all 1037
imp 1038 44
= 94 1035
imp 1040 44
all 1041
imp 1042 44
* 181 927
s 1044
= 7 1045
imp 1046 44
all 1047
imp 1048 44
v n15
* 1 1045
+ 1051 5
= 1050 1052
imp 1053 44
all 1054
imp 1055 44
imp 1056 44
imp 1049 1057
imp 1058 44
* 93 927
s 1060
= 7 1061
imp 1062 44
all 1063
imp 1064 44
* 1 1061
+ 1066 5
= 1050 1067
imp 1068 44
all 1069
imp 1070 44
imp 1071 44
imp 1065 1072
imp 1073 44
imp 1074 32
imp 1059 1075
imp 1043 1076
imp 1039 1077
all 1078
all 1079
spec 1080 116 255
spec 1034 62 1081
spec 989 1 1082
+ 199 1
= 1084 526
imp 1085 44
all 1086
imp 1087 44
= 466 199
imp 1089 44
all 1090
imp 1091 44
= 494 256
imp 1093 44
all 1094
imp 1095 44
+ 256 1
= 1097 5
imp 1098 44
all 1099
imp 1100 44
= 494 5
imp 1102 44
all 1103
imp 1104 44
imp 1101 1105
imp 1096 1106
= 500 17
imp 1108 44
all 1109
imp 1110 44
= 500 5
imp 1112 44
all 1113
imp 1114 44
imp 58 1115
imp 1111 1116
all 1117
spec 75 285 255
spec 1118 192 1119
spec 1107 499 1120
mp 1092 1121 255
spec 52 192 255
mp 1088 1122 1123
mp 645 1083 1124
= 466 256
imp 1126 44
all 1127
imp 1128 44
imp 1101 604
imp 1129 1130
= 494 17
imp 1132 44
all 1133
imp 1134 44
imp 58 1105
imp 1135 1136
all 1137
spec 75 181 255
spec 1138 192 1139
spec 1131 499 1140
mp 864 1141 255
mp 1088 1142 1123
mp 961 1125 1143
imp 415 618
imp 417 32
imp 1146 44
imp 1145 1147
imp 1148 44
= 17 183
imp 1150 44
= 17 192
imp 1152 352
imp 1152 44
imp 1154 128
imp 1155 44
imp 1153 1156
imp 1157 44
imp 439 352
imp 1159 443
imp 1160 44
imp 1161 32
imp 1158 1162
imp 417 1163
imp 1151 1164
= 62 192
imp 1166 44
= 62 199
imp 1168 795
imp 1168 44
imp 1170 158
imp 1171 44
imp 1169 1172
imp 1173 44
= 5 199
imp 1175 795
imp 1175 44
imp 1177 131
imp 1178 44
imp 1176 1179
imp 1180 44
= 62 5
imp 1181 1182
imp 1174 1183
imp 441 1184
imp 1167 1185
all 1186
= 17 199
imp 1188 44
= 17 256
imp 1190 937
imp 1190 44
imp 1192 128
imp 1193 44
imp 1191 1194
imp 1195 44
= 5 256
imp 1197 937
imp 1197 44
imp 1199 131
imp 1200 44
imp 1198 1201
imp 1202 44
imp 1203 32
imp 1196 1204
imp 1177 1205
imp 1189 1206
all 1207
all 1208
= 17 263
imp 1210 158
imp 1210 44
imp 1212 128
imp 1213 44
imp 1211 1214
imp 1215 44
= 5 263
imp 1217 158
imp 1217 44
imp 1219 131
imp 1220 44
imp 1218 1221
imp 1222 44
imp 1223 32
imp 1216 1224
imp 130 1225
imp 156 1226
all 1227
all 1228
all 1229
spec 179 183 255
spec 1230 231 1231
spec 1209 5 1232
spec 1187 1 1233
spec 1165 17 1234
= 116 192
= 231 1
imp 1237 44
imp 1105 1238
spec 101 116 255
spec 1239 192 1240
mp 1092 1241 255
* 526 292
s 1243
= 494 1244
imp 1245 44
all 1246
imp 1247 44
* 1 1244
+ 1249 183
= 342 1250
imp 1251 44
all 1252
imp 1253 44
imp 1254 44
imp 1248 1255
imp 1256 44
= 494 647
imp 1258 44
all 1259
imp 1260 44
+ 652 183
= 342 1262
imp 1263 44
all 1264
imp 1265 44
imp 1266 44
imp 1261 1267
imp 1268 44
+ 526 1
= 1270 526
imp 1271 44
all 1272
imp 1273 44
+ 667 1
= 1275 667
imp 1276 44
all 1277
imp 1278 44
* 667 342
s 1280
= 7 1281
imp 1282 44
all 1283
imp 1284 44
* 1 1281
+ 1286 5
= 682 1287
imp 1288 44
all 1289
imp 1290 44
imp 1291 44
imp 1285 1292
imp 1293 44
= 231 199
imp 1294 1295
imp 984 1296
imp 1279 1297
imp 965 1298
spec 1034 192 1081
spec 1299 231 1300
mp 645 1301 1124
spec 47 499 255
mp 1274 1302 1303
subst 984 5 231 255 255
mp 1269 1304 1305
mp 1257 1306 255
mp 1236 1242 1307
intro 1308
mp 393 1235 1309
= 116 1
imp 1311 44
imp 604 1312
spec 101 62 255
spec 1313 192 1314
mp 864 1315 255
= 494 817
imp 1317 44
all 1318
imp 1319 44
+ 822 183
= 342 1321
imp 1322 44
all 1323
imp 1324 44
imp 1325 44
imp 1320 1326
imp 1327 44
= 116 199
imp 1294 1329
imp 894 1330
imp 1279 1331
imp 969 1332
= 494 990
imp 1334 44
all 1335
imp 1336 44
* 478 682
s 1338
= 7 1339
imp 1340 44
all 1341
imp 1342 44
* 1 1339
+ 1344 5
= 927 1345
imp 1346 44
all 1347
imp 1348 44
imp 1349 44
imp 1343 1350
imp 1351 44
= 231 5
imp 1028 1353
imp 1352 1354
imp 998 1355
imp 1337 1356
all 1357
spec 1080 62 255
spec 1358 192 1359
spec 1333 231 1360
mp 961 1361 1143
mp 1274 1362 1303
subst 894 1 231 255 255
mp 1328 1363 1364
mp 1257 1365 255
mp 1166 1316 1366
intro 1367
mp 304 1310 1368
mp 1149 1369 255
mp 836 1370 255
subst 984 5 1 1371 255
mp 660 1144 1372
mp 830 1373 255
intro 1374
mp 836 255 255
intro 1376
intro 1377
mp 838 255 1378
intro 1379
dne 1380
mp 836 1375 1381
intro 1382
mp 830 255 255
intro 1384
intro 1385
mp 838 255 1386
intro 1387
dne 1388
mp 830 1383 1389
intro 1390
mp 839 1391 255
mp 957 255 1392
intro 1393
gen 1394
mp 841 956 1395
intro 1396
dne 1397
intro 1398
mp 308 255 255
intro 1400
intro 1401
mp 310 255 1402
intro 1403
dne 1404
mp 308 1399 1405
intro 1406
mp 301 255 255
intro 1408
intro 1409
mp 310 255 1410
intro 1411
dne 1412
mp 301 1407 1413
intro 1414
mp 311 1415 255
mp 815 255 1416
intro 1417
gen 1418
mp 313 814 1419
intro 1420
dne 1421
intro 1422
intro 1423
intro 1424
intro 1425
gen 1426
gen 1427
gen 1428
mp 230 753 1429
intro 1430
intro 1431
intro 1432
intro 1433
intro 1434
gen 1435
gen 1436
gen 1437
gen 1438
gen 1439
gen 1440
gen 1441
intro 1442
mp 168 255 255
intro 1444
intro 1445
mp 170 255 1446
intro 1447
dne 1448
mp 167 1449 255
mp 161 255 255
intro 1451
intro 1452
mp 163 255 1453
intro 1454
dne 1455
mp 160 1456 255
refl 1
law 1458
subst 131 1 17 1457 1459
subst 619 1 5 1450 1460
mp 32 255 1461
intro 1462
mp 166 255 255
intro 1464
intro 1465
mp 170 255 1466
intro 1467
dne 1468
mp 165 1469 255
subst 619 1 62 1470 1460
mp 155 255 1471
intro 1472
dne 1473
mp 32 255 1474
intro 1475
mp 167 1463 1476
intro 1477
dne 1478
mp 32 255 1479
intro 1480
mp 159 255 255
intro 1482
intro 1483
mp 163 255 1484
intro 1485
dne 1486
mp 157 1487 255
subst 131 1 5 1450 1459
subst 832 1 62 1488 1489
mp 127 255 1490
intro 1491
dne 1492
mp 32 255 1493
intro 1494
refl 5
law 1496
subst 128 5 116 255 1497
subst 619 116 5 1498 255
mp 32 255 1499
intro 1500
mp 167 1495 1501
intro 1502
dne 1503
mp 32 255 1504
intro 1505
mp 160 1481 1506
intro 1507
dne 1508
intro 1509
intro 1510
intro 1511
intro 1512
gen 1513
gen 1514
gen 1515
gen 1516
gen 1517
mp 180 1443 1518
intro 1519
s 0
+ 17 1521
+ 1522 1
+ 5 1521
= 1523 1524
imp 1525 44
all 1526
imp 1527 44
+ 116 5
+ 1529 1
= 1530 18
imp 1531 44
all 1532
imp 1533 44
= 378 17
imp 1535 44
all 1536
imp 1537 44
imp 1534 1538
all 1539
spec 85 5 255
spec 1540 1 1541
spec 83 1521 1542
= 94 1524
imp 1544 44
all 1545
imp 1546 44
= 1523 93
imp 1548 44
all 1549
imp 1550 44
+ 62 1521
+ 1552 1
= 1553 181
imp 1554 44
all 1555
imp 1556 44
= 182 5
imp 1558 44
all 1559
imp 1560 44
= 1553 5
imp 1562 44
all 1563
imp 1564 44
imp 1561 1565
imp 1557 1566
+ 1 1521
+ 116 1521
+ 1569 1
= 1570 17
imp 1571 44
all 1572
imp 1573 44
= 1570 5
imp 1575 44
all 1576
imp 1577 44
imp 58 1578
imp 1574 1579
all 1580
spec 75 1524 255
spec 1581 6 1582
spec 1567 1568 1583
= 1524 6
= 1522 1
imp 1586 1565
spec 60 1524 255
spec 1587 6 1588
+ 1521 5
= 1 93
= 93 1
= 25 37
spec 15 5 255
spec 1593 1521 1594
= 1 1522
+ 5 0
s 1597
+ 17 0
s 1599
= 1600 105
add0 5
law 1602
refl 1598
law 1604
subst 1601 1597 5 1603 1605
addS 5 0
law 1607
subst 1586 1598 6 1606 1608
refl 1524
law 1610
subst 1596 1524 6 1609 1611
subst 1592 1524 1590 1595 1612
refl 6
law 1614
subst 1591 6 1590 1613 1615
subst 1586 1590 6 1616 1595
mp 1585 1589 1617
mp 1551 1584 1618
= 7 1524
imp 1620 44
all 1621
imp 1622 44
= 182 93
imp 1624 44
all 1625
imp 1626 44
imp 98 1561
imp 1627 1628
= 460 17
imp 1630 44
all 1631
imp 1632 44
imp 58 594
imp 1633 1634
all 1635
spec 75 6 255
spec 1636 105 1637
spec 1629 1568 1638
mp 151 1639 255
= 105 1568
= 6 1
imp 1642 98
spec 60 105 255
spec 1643 1568 1644
+ 1521 1
= 1 1524
spec 15 1 255
spec 14 1521 1648
refl 1568
law 1650
subst 1647 1568 1646 1649 1651
= 1524 1
+ 1 0
s 1654
= 1598 105
add0 1
law 1657
refl 1655
law 1659
subst 1656 1654 1 1658 1660
addS 1 0
law 1662
subst 1653 1655 105 1661 1663
subst 1647 1568 105 1664 1651
subst 1642 1568 1646 1649 1665
subst 1642 1646 1568 1652 1666
mp 1641 1645 1667
mp 1623 1640 1668
mp 1547 1619 1669
mp 1528 1543 1670
intro 1671
gen 1672
gen 1673
mp 154 1520 1674
intro 1675
= 7 231
imp 1677 44
all 1678
imp 1679 44
mp 132 255 255
intro 1681
intro 1682
mp 134 255 1683
intro 1684
dne 1685
mp 130 1686 255
subst 131 1 5 1687 1459
imp 832 44
imp 1689 1561
imp 71 1690
spec 114 5 255
spec 1691 62 1692
mp 124 1693 255
mp 130 1694 255
subst 1680 5 1 1688 1695
mp 139 255 1696
intro 1697
mp 129 255 255
intro 1699
intro 1700
mp 134 255 1701
intro 1702
dne 1703
mp 127 1704 255
subst 131 1 17 1705 1459
= 378 5
imp 1707 44
all 1708
imp 1709 44
imp 620 594
imp 1710 1711
spec 114 17 255
spec 1712 62 1713
mp 120 1714 255
refl 17
law 1716
subst 158 17 62 255 1717
subst 832 62 17 1718 255
mp 125 255 1719
intro 1720
mp 156 1715 1721
subst 1680 17 1 1706 1722
mp 139 255 1723
intro 1724
mp 130 1698 1725
intro 1726
dne 1727
intro 1728
intro 1729
intro 1730
intro 1731
gen 1732
gen 1733
gen 1734
gen 1735
mp 147 1676 1736
intro 1737
= 182 17
imp 1739 44
all 1740
imp 1741 44
spec 110 1 255
mp 104 1743 255
= 460 62
imp 1745 44
all 1746
imp 1747 44
spec 1746 1 255
+ 285 5
= 1750 1
+ 116 17
= 1 1752
refl 77
law 1754
subst 1753 77 17 255 1755
subst 158 17 77 1756 1717
= 1750 378
subst 128 5 105 255 1497
+ 1 62
+ 1521 1760
+ 62 105
+ 116 6
= 1 1763
= 1763 1
+ 62 1646
+ 116 1590
= 1767 1
+ 1521 63
+ 1521 1529
= 1770 1646
+ 1 116
= 378 1772
spec 15 62 255
spec 1773 1 1774
refl 1769
law 1776
subst 1771 63 1760 1775 1777
+ 116 1646
+ 1521 378
= 1779 1780
+ 231 8
+ 5 383
= 1782 1783
all 1784
spec 29 62 255
spec 1785 1521 1786
spec 1781 1 1787
subst 1768 1769 1761 1778 1788
= 1763 378
refl 1762
law 1791
subst 1790 105 1646 1666 1792
subst 1765 1766 1761 1789 1793
subst 1764 1762 1761 1794 1792
+ 1521 62
+ 1796 1
+ 1521 116
+ 1798 5
= 1799 1
+ 1798 1
= 1801 1780
+ 1590 1
+ 1521 8
= 1803 1804
all 1805
spec 23 1521 255
spec 1806 62 1807
spec 1802 1 1808
subst 1800 1769 1761 1778 1809
= 1750 13
= 285 1
spec 1773 1521 1774
= 1 1569
= 1569 1
+ 62 0
s 1816
+ 116 0
s 1818
= 1819 105
add0 62
law 1821
refl 1817
law 1823
subst 1820 1816 62 1822 1824
addS 62 0
law 1826
subst 1815 1817 181 1825 1827
refl 1552
law 1829
subst 1814 1552 181 1828 1830
subst 1812 1552 1796 1813 1831
refl 182
law 1833
subst 1811 181 1796 1832 1834
subst 1751 1797 1761 1810 1835
subst 1751 1761 1762 1795 1836
subst 1758 105 5 1759 1837
subst 1751 77 17 1757 1838
mp 1739 1749 1839
intro 1840
mp 1748 255 1841
intro 1842
gen 1843
mp 108 1744 1844
intro 1845
dne 1846
mp 1742 255 1847
intro 1848
= 62 63
subst 131 1 0 255 1459
= 1 1816
add0 17
law 1853
refl 1599
law 1855
subst 1852 1599 17 1854 1856
subst 1850 0 1 1851 1857
subst 619 25 5 255 1858
mp 32 255 1859
intro 1860
dne 1861
mp 1742 255 1862
intro 1863
mp 104 1849 1864
intro 1865
dne 1866
mp 1742 255 1867
intro 1868
gen 1869
mp 57 255 1870
intro 1871
dne 1872
intro 1873
intro 1874
gen 1875
gen 1876
mp 115 1738 1877
intro 1878
= 105 0
imp 1880 44
= 6 105
imp 1882 44
all 1883
imp 1884 44
imp 1881 1885
imp 110 1886
all 1887
= 0 0
imp 1889 44
= 0 105
imp 1891 44
all 1892
imp 1893 44
imp 1890 1894
ind 110
refl 0
law 1897
mp 1889 255 1898
intro 1899
dne 1900
intro 1901
mp 1895 1896 1902
= 105 105
spec 1883 1 255
refl 105
law 1906
mp 1904 1905 1907
intro 1908
intro 1909
intro 1910
gen 1911
mp 1888 1903 1912
mp 111 1879 1913
intro 1914
= 94 17
imp 1916 44
all 1917
imp 1918 44
spec 91 5 255
= 8 17
imp 1921 44
all 1922
imp 1923 44
imp 58 1561
imp 1742 1925
spec 1636 1 1637
spec 1926 5 1927
mp 98 1928 255
spec 60 1 255
spec 59 5 1930
subst 128 5 1 255 1497
mp 131 1931 1932
mp 1924 1929 1933
mp 1919 1920 1934
intro 1935
intro 1936
gen 1937
gen 1938
mp 102 1915 1939
intro 1940
nz 1
law 1942
+ 5 105
= 1944 1597
+ 1 6
= 1946 1654
= 6 0
imp 1947 1948
+ 1 93
= 1950 13
= 93 5
imp 1951 1952
all 1953
spec 41 105 255
spec 1954 0 1955
spec 1949 5 1956
+ 17 6
= 1958 1
+ 93 5
= 1960 1
= 1 1599
refl 1597
law 1963
subst 1962 1597 5 1603 1964
subst 1961 5 1597 1965 255
+ 1521 13
= 1 1960
+ 1521 17
+ 1969 5
= 1970 1
+ 1521 18
= 1972 1646
spec 1593 1 1594
refl 1804
law 1975
subst 1973 8 13 1974 1976
+ 1969 1
+ 1521 25
= 1978 1979
spec 1806 5 1807
spec 1980 1 1981
subst 1971 1804 1967 1977 1982
= 1960 13
refl 7
law 1985
subst 1984 6 1590 1613 1986
subst 1961 1803 1967 1983 1987
subst 1968 7 1967 1988 1986
+ 5 1646
+ 17 1590
= 1991 1
+ 17 1646
= 1993 1979
+ 62 8
+ 5 63
= 1995 1996
all 1997
spec 29 5 255
spec 1998 1521 1999
spec 1994 1 2000
subst 1992 1804 1967 1977 2001
= 1958 25
refl 1944
law 2004
subst 2003 105 1646 1666 2005
subst 1959 1990 1967 2002 2006
subst 1959 1967 7 1989 2007
subst 1959 7 1597 1966 2008
mp 1945 1957 2009
mp 1880 1943 2010
mp 44 255 2011
intro 2012
gen 2013
mp 89 255 2014
intro 2015
dne 2016
intro 2017
gen 2018
mp 92 1941 2019
intro 2020
= 378 62
imp 2022 44
all 2023
imp 2024 44
spec 2023 1 255
+ 63 5
= 2027 18
= 1530 63
= 1529 62
imp 2029 2030
+ 231 17
+ 2032 1
= 2033 8
= 2032 5
imp 2034 2035
all 2036
spec 35 63 255
spec 2037 17 2038
spec 2031 5 2039
+ 1529 17
= 2041 1
+ 5 62
+ 1 2043
+ 1752 5
= 1 2045
= 2045 1
+ 2043 1
+ 17 116
+ 2049 5
= 2050 1
+ 5 1760
spec 1998 1 1999
spec 27 62 2053
+ 17 1529
= 2055 25
refl 1996
law 2057
subst 2056 63 1760 1775 2058
+ 2049 1
+ 17 378
= 2060 2061
= 78 1995
all 2063
spec 23 5 255
spec 2064 62 2065
spec 2062 1 2066
subst 2051 1996 2052 2059 2067
subst 2051 2052 2044 2054 2068
= 2045 13
spec 1773 5 1774
refl 78
law 2072
subst 2070 77 2043 2071 2073
subst 2047 2048 2044 2069 2074
subst 2046 78 2044 2075 2073
+ 1760 5
+ 5 116
+ 2078 17
= 2079 1
+ 1 77
+ 5 1752
= 2082 8
refl 2081
law 2084
subst 2083 77 2043 2071 2085
+ 2078 1
+ 5 378
= 2087 2088
spec 23 1 255
spec 22 62 2090
spec 2089 5 2091
subst 2080 2081 2044 2086 2092
= 2041 37
refl 2027
law 2095
subst 2094 63 1760 1775 2096
subst 2042 2077 2044 2093 2097
subst 2042 2044 78 2076 2098
subst 2042 78 18 255 2099
mp 2028 2040 2100
mp 64 2026 2101
intro 2102
mp 2025 255 2103
intro 2104
gen 2105
mp 81 255 2106
intro 2107
dne 2108
intro 2109
gen 2110
gen 2111
gen 2112
mp 86 2021 2113
intro 2114
= 383 62
imp 2116 44
all 2117
imp 2118 44
+ 116 8
= 2120 17
spec 2117 8 255
+ 231 18
= 2123 1
= 1 1529
refl 63
law 2126
subst 2125 63 17 255 2127
subst 158 17 63 2128 1717
= 2123 13
= 1 2032
refl 1529
law 2132
subst 2131 1529 62 255 2133
refl 62
law 2135
subst 273 62 1529 2134 2136
+ 1 2078
+ 2032 5
= 1 2139
= 2139 1
+ 17 231
+ 2142 5
= 2143 1
+ 5 1772
spec 27 116 2053
+ 231 5
+ 17 2147
= 2148 25
+ 1 231
= 383 2150
spec 15 116 255
spec 2151 1 2152
refl 2088
law 2154
subst 2149 378 1772 2153 2155
+ 2142 1
+ 17 383
= 2157 2158
spec 2064 116 2065
spec 2159 1 2160
subst 2144 2088 2145 2156 2161
subst 2144 2145 2138 2146 2162
= 2139 13
spec 2151 5 2152
refl 1530
law 2166
subst 2164 1529 2078 2165 2167
subst 2141 2087 2138 2163 2168
subst 2140 1530 2138 2169 2167
+ 116 13
+ 5 17
+ 231 2172
= 2173 1
+ 1 1529
+ 5 2032
= 2176 8
refl 2175
law 2178
subst 2177 1529 2078 2165 2179
+ 183 8
+ 5 406
= 2181 2182
all 2183
spec 29 116 255
spec 2184 1 2185
spec 1784 5 2186
subst 2174 2175 2138 2180 2187
= 2123 383
refl 2120
law 2190
subst 2189 8 13 1974 2191
subst 2124 2171 2138 2188 2192
subst 2124 2138 1530 2170 2193
subst 2130 1529 62 2137 2194
subst 2124 63 17 2129 2195
mp 2121 2122 2196
intro 2197
mp 2119 255 2198
intro 2199
gen 2200
mp 66 255 2201
intro 2202
dne 2203
mp 1538 255 2204
intro 2205
gen 2206
mp 66 255 2207
intro 2208
dne 2209
intro 2210
intro 2211
gen 2212
gen 2213
gen 2214
mp 76 2115 2215
intro 2216
= 1597 1
spec 56 0 255
= 1599 1
subst 2220 5 1 255 1603
mp 2218 2219 2221
intro 2222
intro 2223
gen 2224
gen 2225
mp 61 2217 2226
intro 2227
= 1568 105
spec 50 1521 255
= 1 6
subst 2231 105 1646 1666 1907
subst 1653 1646 105 2232 1649
mp 2229 2230 2233
intro 2234
gen 2235
mp 53 2228 2236
intro 2237
= 1654 1
spec 45 0 255
mp 2239 2240 1658
intro 2241
gen 2242
mp 48 2238 2243
intro 2244
= 63 25
imp 2246 815
= 378 8
imp 2248 661
all 2249
spec 35 17 255
spec 2250 5 2251
spec 2247 1 2252
= 77 1
= 2043 1
spec 14 5 1648
subst 2255 13 8 2256 255
= 63 1760
spec 15 17 255
spec 2258 1 2259
subst 2254 37 8 2257 2260
mp 31 2253 2261
intro 2262
gen 2263
gen 2264
gen 2265
mp 42 2245 2266
intro 2267
+ 17 105
= 2269 1944
imp 2270 32
imp 33 2271
all 2272
= 1597 1654
imp 2274 54
ind 33
subst 2220 1654 1 1658 255
subst 832 1597 1 2277 1965
intro 2278
mp 2275 2276 2279
s 25
= 2281 9
inj 25 8
law 2283
s 77
= 2285 1
+ 62 6
= 2287 1
addS 5 1
law 2289
subst 2288 1944 9 2290 255
= 1 2287
addS 17 1
law 2293
refl 2269
law 2295
subst 2292 2269 2281 2294 2296
subst 2286 2269 9 2291 2297
mp 2282 2284 2298
mp 31 255 2299
intro 2300
intro 2301
gen 2302
mp 2273 2280 2303
gen 2304
gen 2305
mp 36 2268 2306
intro 2307
+ 62 18
= 2309 1
+ 62 17
+ 2311 5
= 2312 1
+ 2172 1
+ 17 62
+ 2315 1
+ 17 63
= 2316 2317
spec 2064 17 2065
spec 2318 1 2319
= 2312 13
spec 2258 5 2259
refl 19
law 2323
subst 2321 18 2172 2322 2324
subst 2313 2314 26 2320 2325
= 1 2312
+ 2311 1
+ 62 25
= 2328 2329
= 1530 2120
all 2331
spec 23 17 255
spec 2332 5 2333
spec 2330 1 2334
subst 2327 19 20 2335 2324
subst 2310 19 26 2326 2336
gen 2337
gen 2338
gen 2339
mp 30 2308 2340
intro 2341
+ 18 105
+ 17 1944
= 2343 2344
imp 21 2345
all 2346
+ 8 0
+ 5 1654
= 2348 2349
ind 21
+ 18 0
= 2352 1
= 18 25
= 1 1597
refl 1654
law 2356
subst 2355 1654 1 1658 2357
refl 8
law 2359
subst 2354 1 1654 2358 2360
add0 8
law 2362
subst 2353 8 2349 2361 2363
mp 2350 2351 2364
+ 2311 6
= 2366 1
s 19
s 2312
= 2369 1
s 20
s 2309
= 2372 1
+ 17 9
s 18
+ 62 2375
= 2376 63
= 1 1958
subst 2378 1944 9 2290 2005
refl 2374
law 2380
subst 2377 9 1944 2379 2381
= 1 2376
addS 17 8
law 2384
subst 2383 2374 2371 2385 2381
subst 2373 2374 2344 2382 2386
= 2369 105
refl 2368
law 2389
subst 2388 19 20 255 2390
subst 2370 2371 2344 2387 2391
addS 18 1
law 2393
subst 2367 2368 2344 2392 2394
intro 2395
gen 2396
mp 2347 2365 2397
gen 2398
gen 2399
mp 24 2342 2400
intro 2401
+ 105 5
= 1944 2403
imp 14 2404
all 2405
= 1654 2
ind 14
+ 0 5
= 1 2409
spec 3 1 255
refl 2
law 2412
subst 2410 2 1 2411 2413
subst 2218 1 2 2414 1658
mp 2407 2408 2415
= 2375 1
s 13
+ 6 17
= 1 2419
spec 11 1 255
spec 10 5 2421
refl 2403
law 2423
subst 2420 2403 2418 2422 2424
= 2375 105
refl 9
law 2427
subst 2426 8 13 255 2428
subst 2417 2418 2403 2425 2429
subst 1959 9 2403 2430 2290
intro 2431
gen 2432
mp 2406 2416 2433
gen 2434
mp 16 2402 2435
intro 2436
+ 6 105
s 1944
= 2438 2439
imp 10 2440
all 2441
+ 105 0
= 2443 1655
ind 10
+ 6 0
= 2446 1
subst 1882 1 1654 2358 1907
add0 105
law 2449
subst 2447 105 1655 2448 2450
mp 2444 2445 2451
+ 93 6
= 2453 1
s 7
s 1960
= 2456 1
s 9
s 2375
= 2459 105
refl 2458
law 2461
subst 2460 9 1944 2379 2462
= 2456 105
refl 2455
law 2465
subst 2464 7 9 255 2466
subst 2457 2458 2439 2463 2467
addS 6 1
law 2469
subst 2454 2455 2439 2468 2470
intro 2471
gen 2472
mp 2442 2452 2473
gen 2474
mp 12 2437 2475
intro 2476
+ 0 105
= 2478 105
imp 3 2479
all 2480
+ 0 0
= 2482 0
ind 3
add0 0
law 2485
mp 2483 2484 2486
+ 0 6
= 2488 1
s 2
s 2409
= 2491 105
refl 2490
law 2493
subst 2492 2 1 255 2494
addS 0 1
law 2496
subst 2489 2490 105 2495 2497
intro 2498
gen 2499
mp 2481 2487 2500
mp 4 2477 2501"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 18
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 18 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n5)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n4)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((n9 = n5) → (n8 = n6)) → ((((n9 = n5) → False) → (n8 = n9)) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n5))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n4))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (n7 = n8)))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ (((n9 = n5) → (n8 = n6)) ∧ (((n9 = n5) → False) → (n8 = n9))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (n7 = n8)))))))))))))))))))) :=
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
