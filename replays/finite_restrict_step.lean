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
v n9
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
v n6
= 40 41
imp 42 6
all 43
imp 44 6
= 3 41
imp 46 6
all 47
imp 48 6
* 39 20
s 50
= 12 51
imp 52 6
all 53
imp 54 6
* 2 51
+ 56 10
= 4 57
imp 58 6
all 59
imp 60 6
imp 61 6
imp 55 62
imp 63 6
* 1 20
s 65
= 12 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 10
= 4 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
= 0 10
imp 79 80
imp 64 81
imp 49 82
imp 45 83
all 84
all 85
all 86
+ 13 2
v n7
= 88 89
imp 90 6
all 91
imp 92 6
imp 87 93
imp 38 94
all 95
all 96
all 97
s 4
= 3 99
imp 100 6
all 101
imp 102 6
s 41
= 12 104
imp 105 6
all 106
imp 107 6
imp 29 108
imp 103 109
all 110
all 111
= 40 104
imp 113 6
all 114
imp 115 6
= 3 104
imp 117 6
all 118
imp 119 6
imp 120 82
imp 116 121
all 122
all 123
all 124
s 20
= 40 126
imp 127 6
all 128
imp 129 6
imp 125 130
imp 112 131
imp 98 132
all 133
all 134
all 135
all 136"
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
* 561 17
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 112 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
all 1032
= 364 257
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 246 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
all 1043
hyp
spec 274 5 1045
spec 1044 1 1046
spec 272 17 1047
= 169 690
imp 1049 89
all 1050
imp 1051 89
= 1 723
= 5 364
imp 1053 1054
imp 1053 89
imp 1056 104
imp 1057 89
imp 1055 1058
imp 1059 89
imp 1060 89
imp 772 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 264 1066
imp 1052 1067
all 1068
all 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
* 222 690
s 1076
= 7 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 5
= 723 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
= 1 798
imp 1091 809
imp 1091 89
imp 1093 104
imp 1094 89
imp 1092 1095
imp 1096 89
imp 1097 89
imp 1090 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 264 1103
imp 511 1104
all 1105
all 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
v n11
= 1 1114
imp 1115 809
imp 1115 89
imp 1117 104
imp 1118 89
imp 1116 1119
imp 1120 89
imp 1121 89
imp 807 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 264 1127
imp 511 1128
all 1129
all 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
all 1137
* 222 798
s 1139
= 7 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 5
= 1114 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 816
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 264 1158
imp 511 1159
all 1160
all 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
all 1168
all 1169
v n12
= 1171 800
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 797 1176
imp 1177 89
imp 1178 816
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 264 1183
imp 511 1184
all 1185
all 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
all 1193
all 1194
all 1195
spec 857 17 1045
spec 1196 5 1197
spec 1170 127 1198
spec 1138 1 1199
spec 1113 112 1200
+ 563 1
= 1202 925
imp 1203 89
all 1204
imp 1205 89
+ 925 1
s 519
= 1207 1208
imp 1209 89
all 1210
imp 1211 89
= 7 723
imp 1213 89
all 1214
imp 1215 89
imp 264 1216
imp 1052 1217
all 1218
all 1219
= 665 723
imp 1221 89
all 1222
imp 1223 89
= 169 723
imp 1225 89
all 1226
imp 1227 89
imp 747 37
imp 624 1229
imp 1228 1230
imp 1224 1231
all 1232
all 1233
all 1234
imp 1235 89
imp 1220 1236
imp 1237 89
+ 512 1
= 1239 519
imp 1240 89
all 1241
imp 1242 89
+ 519 1
= 1244 5
imp 1245 89
all 1246
imp 1247 89
+ 1208 1
= 1249 6
imp 1250 89
all 1251
imp 1252 89
imp 1248 1253
spec 175 364 1045
spec 1254 512 1255
= 7 798
imp 1257 89
all 1258
imp 1259 89
imp 1040 1260
imp 1228 1261
all 1262
all 1263
= 665 798
imp 1265 89
all 1266
imp 1267 89
= 169 798
imp 1269 89
all 1270
imp 1271 89
= 512 617
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 616 1277
imp 1278 89
= 512 643
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 641 1284
imp 1285 89
imp 1286 37
imp 1279 1287
imp 1272 1288
imp 1268 1289
all 1290
all 1291
all 1292
= 1244 690
imp 1294 89
all 1295
imp 1296 89
imp 1293 1297
imp 1264 1298
= 7 1114
imp 1300 89
all 1301
imp 1302 89
imp 264 1303
imp 1272 1304
all 1305
all 1306
= 665 1114
imp 1308 89
all 1309
imp 1310 89
= 169 1114
imp 1312 89
all 1313
imp 1314 89
imp 1315 1230
imp 1311 1316
all 1317
all 1318
all 1319
+ 690 1
= 1321 723
imp 1322 89
all 1323
imp 1324 89
imp 1320 1325
imp 1307 1326
all 1327
= 7 1171
imp 1329 89
all 1330
imp 1331 89
imp 264 1332
imp 511 1333
all 1334
all 1335
imp 683 1230
imp 995 1337
all 1338
all 1339
all 1340
= 113 798
imp 1342 89
all 1343
imp 1344 89
imp 1341 1345
imp 1336 1346
all 1347
all 1348
spec 1349 364 1045
spec 1328 5 1350
spec 1299 1 1351
mp 1220 1352 1045
mp 1235 1353 1045
mp 1243 1256 1354
intro 1355
mp 1235 1045 1045
intro 1357
intro 1358
mp 1237 1045 1359
intro 1360
dne 1361
mp 1235 1356 1362
intro 1363
mp 1220 1045 1045
intro 1365
intro 1366
mp 1237 1045 1367
intro 1368
dne 1369
mp 1220 1364 1370
intro 1371
* 925 127
s 1373
= 665 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 112
= 364 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
s 723
= 665 1388
imp 1389 89
all 1390
imp 1391 89
= 169 1388
imp 1393 89
all 1394
imp 1395 89
imp 1396 997
imp 1392 1397
all 1398
all 1399
all 1400
s 690
= 169 1402
imp 1403 89
all 1404
imp 1405 89
= 7 1388
imp 1407 89
all 1408
imp 1409 89
imp 528 1410
imp 1406 1411
all 1412
all 1413
s 798
= 7 1415
imp 1416 89
all 1417
imp 1418 89
imp 699 1419
imp 1396 1420
all 1421
all 1422
= 665 1415
imp 1424 89
all 1425
imp 1426 89
= 169 1415
imp 1428 89
all 1429
imp 1430 89
imp 732 37
imp 1090 1432
imp 1431 1433
imp 1427 1434
all 1435
all 1436
all 1437
* 1208 364
s 1439
= 7 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 5
= 512 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1091 869
imp 1454 1095
imp 1455 89
imp 1456 89
imp 1090 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 747 1462
imp 1228 1463
all 1464
all 1465
imp 747 1260
imp 1228 1467
all 1468
all 1469
= 7 384
imp 1471 89
all 1472
imp 1473 89
* 1 384
+ 1475 5
= 512 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
= 7 381
imp 1484 89
all 1485
imp 1486 89
* 1 381
+ 1488 5
= 512 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 37
imp 1483 1497
imp 1272 1498
imp 1268 1499
all 1500
all 1501
all 1502
imp 1503 89
imp 1470 1504
imp 1505 89
imp 1466 1506
imp 1453 1507
imp 1438 1508
imp 1423 1509
imp 1431 921
all 1511
all 1512
s 1114
= 665 1514
imp 1515 89
all 1516
imp 1517 89
= 169 1514
imp 1519 89
all 1520
imp 1521 89
imp 1522 950
imp 1518 1523
all 1524
all 1525
all 1526
* 1402 512
s 1528
= 7 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 5
= 519 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1496 983
imp 1272 1543
all 1544
all 1545
imp 1496 879
imp 1272 1547
all 1548
all 1549
imp 528 37
imp 970 1551
imp 1315 1552
imp 1311 1553
all 1554
all 1555
all 1556
imp 1557 89
imp 1550 1558
imp 1559 89
imp 1546 1560
imp 1542 1561
imp 1527 1562
imp 1513 1563
all 1564
imp 948 920
imp 916 1566
all 1567
all 1568
* 168 798
s 1570
= 7 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 5
= 1114 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 37
imp 1153 1585
imp 933 1586
imp 929 1587
all 1588
all 1589
all 1590
imp 1153 978
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 528 1596
imp 511 1597
all 1598
all 1599
imp 1600 1005
imp 772 1601
imp 1591 1602
imp 1569 1603
all 1604
all 1605
imp 1584 920
imp 916 1607
all 1608
all 1609
* 222 1114
s 1611
= 7 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 5
= 1171 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
* 168 1114
s 1626
= 7 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 5
= 1171 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 37
imp 1625 1641
imp 933 1642
imp 929 1643
all 1644
all 1645
all 1646
= 690 521
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 518 1652
imp 1653 89
imp 1625 978
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1654 1659
imp 511 1660
all 1661
all 1662
imp 1654 879
imp 511 1664
all 1665
all 1666
= 723 765
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 763 1672
imp 1673 89
= 723 692
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 689 1679
imp 1680 89
imp 1681 37
imp 1674 1682
imp 683 1683
imp 995 1684
all 1685
all 1686
all 1687
imp 1688 89
imp 1667 1689
imp 1690 89
imp 1663 1691
imp 1090 1692
imp 1647 1693
imp 1610 1694
all 1695
all 1696
all 1697
imp 1640 920
imp 916 1699
all 1700
all 1701
* 222 1171
s 1703
= 7 1704
imp 1705 89
all 1706
imp 1707 89
v n13
* 1 1704
+ 1710 5
= 1709 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1708 1716
imp 1717 89
* 168 1171
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 1709 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1733 37
imp 1718 1734
imp 933 1735
imp 929 1736
all 1737
all 1738
all 1739
imp 1718 978
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 528 1745
imp 511 1746
all 1747
all 1748
imp 1749 1005
imp 807 1750
imp 1740 1751
imp 1702 1752
all 1753
all 1754
all 1755
all 1756
= 1709 725
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 722 1762
imp 1763 89
imp 1764 920
imp 916 1765
all 1766
all 1767
v n14
= 1769 800
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 797 1774
imp 1775 89
= 1769 941
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 939 1781
imp 1782 89
imp 1783 37
imp 1776 1784
imp 933 1785
imp 929 1786
all 1787
all 1788
all 1789
= 1114 963
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 961 1795
imp 1796 89
imp 1776 978
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 528 1802
imp 511 1803
all 1804
all 1805
imp 1806 1005
imp 1797 1807
imp 1790 1808
imp 1768 1809
all 1810
all 1811
all 1812
all 1813
all 1814
spec 1015 127 1045
spec 1815 112 1816
spec 1757 5 1817
spec 1698 1 1818
spec 1606 364 1819
spec 1565 512 1820
spec 1510 17 1821
mp 1414 1822 1045
mp 1401 1823 1045
mp 1387 1824 1045
mp 1070 1825 1045
mp 1238 1372 1826
mp 1212 1045 1827
intro 1828
gen 1829
mp 1072 1045 1830
intro 1831
dne 1832
mp 1206 1045 1833
intro 1834
gen 1835
mp 1075 1201 1836
intro 1837
dne 1838
mp 567 1045 1839
intro 1840
gen 1841
mp 1033 1048 1842
intro 1843
dne 1844
intro 1845
intro 1846
intro 1847
gen 1848
gen 1849
gen 1850
gen 1851
intro 1852
* 561 798
s 1854
= 7 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 5
= 1114 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
imp 1868 781
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 772 1873
imp 995 1874
= 169 519
imp 1876 89
all 1877
imp 1878 89
= 1 512
imp 1880 1054
imp 1880 89
imp 1882 104
imp 1883 89
imp 1881 1884
imp 1885 89
imp 1886 89
imp 1625 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 732 1892
imp 1879 1893
all 1894
spec 1895 5 1045
spec 1875 1 1896
mp 511 1897 1045
mp 528 1898 1045
imp 891 89
= 8 364
imp 1901 89
all 1902
imp 1903 89
= 128 364
imp 1905 89
all 1906
imp 1907 89
+ 364 1
= 1909 512
imp 1910 89
all 1911
imp 1912 89
= 25 512
imp 1914 89
all 1915
imp 1916 89
imp 1054 971
imp 1054 89
imp 1919 842
imp 1920 89
imp 1918 1921
imp 1922 89
= 7 512
imp 1924 89
all 1925
imp 1926 89
imp 1923 1927
imp 899 1928
imp 1917 1929
imp 1913 1930
= 25 519
imp 1932 89
all 1933
imp 1934 89
imp 809 773
imp 809 89
imp 1937 842
imp 1938 89
imp 1936 1939
imp 1940 89
= 7 519
imp 1942 89
all 1943
imp 1944 89
imp 1941 1945
imp 1919 1946
imp 1935 1947
imp 1243 1948
all 1949
= 113 690
imp 1951 89
all 1952
imp 1953 89
= 25 690
imp 1955 89
all 1956
imp 1957 89
= 5 519
imp 1959 839
imp 1959 89
imp 1961 842
imp 1962 89
imp 1960 1963
imp 1964 89
= 7 690
imp 1966 89
all 1967
imp 1968 89
imp 1965 1969
imp 868 1970
imp 1958 1971
imp 1954 1972
all 1973
all 1974
spec 886 127 1045
spec 1975 112 1976
spec 1950 1 1977
spec 1931 5 1978
= 1202 6
imp 1980 89
all 1981
imp 1982 89
= 1909 5
imp 1984 89
all 1985
imp 1986 89
imp 1983 1987
spec 306 112 1045
spec 1988 127 1989
* 925 723
s 1991
= 562 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 127
= 798 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
= 1207 925
imp 2006 89
all 2007
imp 2008 89
= 1249 1208
imp 2010 89
all 2011
imp 2012 89
* 1208 798
s 2014
= 7 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 5
= 1114 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
= 7 925
imp 2029 89
all 2030
imp 2031 89
imp 2028 2032
imp 2013 2033
= 7 1208
imp 2035 89
all 2036
imp 2037 89
imp 1640 2038
imp 1406 2039
all 2040
spec 2041 364 1045
spec 2034 112 2042
spec 92 563 1045
mp 2009 2043 2044
mp 2005 2045 1045
mp 567 1990 2046
mp 1908 1979 2047
= 7 563
imp 2049 89
all 2050
imp 2051 89
spec 306 1 1045
spec 305 127 2053
= 562 1208
imp 2055 89
all 2056
imp 2057 89
imp 1868 2032
imp 2058 2059
spec 2041 17 1045
spec 2060 1 2061
= 1239 925
imp 2063 89
all 2064
imp 2065 89
= 562 519
imp 2067 89
all 2068
imp 2069 89
= 562 5
imp 2071 89
all 2072
imp 2073 89
imp 1248 2074
imp 2070 2075
= 1202 17
imp 2077 89
all 2078
imp 2079 89
= 1202 5
imp 2081 89
all 2082
imp 2083 89
imp 108 2084
imp 2080 2085
all 2086
spec 125 168 1045
spec 2087 364 2088
spec 2076 563 2089
mp 995 2090 1045
spec 102 364 1045
mp 2066 2091 2092
mp 929 2062 2093
mp 807 2094 1045
mp 2052 2054 2095
mp 1904 2048 2096
= 17 364
= 112 1
imp 2099 89
imp 2074 2100
spec 189 17 1045
spec 2101 364 2102
mp 995 2103 1045
= 562 793
imp 2105 89
all 2106
imp 2107 89
+ 799 127
= 798 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
= 112 512
imp 2028 2117
imp 1868 2118
imp 2013 2119
imp 2058 2120
= 1202 1402
imp 2122 89
all 2123
imp 2124 89
* 563 1114
s 2126
= 7 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 5
= 1171 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
= 127 5
imp 1640 2141
imp 2140 2142
imp 1406 2143
imp 2125 2144
all 2145
imp 1396 1735
imp 1392 2147
all 2148
all 2149
spec 2150 17 1045
spec 2146 364 2151
spec 2121 112 2152
mp 929 2153 2093
mp 2009 2154 2044
subst 1868 1 112 1045 1045
mp 2116 2155 2156
mp 2005 2157 1045
mp 2098 2104 2158
intro 2159
mp 1900 2097 2160
mp 977 2161 1045
intro 2162
mp 977 1045 1045
intro 2164
intro 2165
mp 979 1045 2166
intro 2167
dne 2168
mp 977 2163 2169
intro 2170
mp 807 1045 1045
intro 2172
intro 2173
mp 979 1045 2174
intro 2175
dne 2176
mp 807 2171 2177
intro 2178
mp 980 2179 1045
mp 511 1045 2180
intro 2181
gen 2182
mp 982 1899 2183
intro 2184
dne 2185
intro 2186
intro 2187
gen 2188
gen 2189
mp 991 1045 2190
* 561 690
s 2192
= 7 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 5
= 723 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
imp 2140 1887
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2206 2211
imp 2070 2212
imp 1718 816
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 948 2218
imp 1052 2219
all 2220
spec 2221 17 1045
spec 2213 1 2222
mp 995 2223 1045
mp 772 2224 1045
= 112 17
* 561 1114
s 2227
= 7 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 5
= 1171 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 1880 2098
= 17 1
imp 1882 2243
imp 2244 89
imp 2242 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
all 2251
= 169 1077
imp 2253 89
all 2254
imp 2255 89
+ 1082 17
= 723 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
= 665 519
imp 2265 89
all 2266
imp 2267 89
= 562 690
imp 2269 89
all 2270
imp 2271 89
* 561 723
s 2273
= 7 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 5
= 798 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
* 563 1171
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 1709 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 816
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2287 2307
imp 2272 2308
* 222 1709
s 2310
= 7 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 5
= 1769 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
= 1 690
imp 2325 1959
imp 2325 89
imp 2327 104
imp 2328 89
imp 2326 2329
imp 2330 89
imp 2331 89
imp 2324 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 1584 2337
imp 1228 2338
all 2339
spec 2340 17 1045
spec 2309 5 2341
mp 2268 2342 1045
mp 2264 2343 1045
= 562 1402
imp 2345 89
all 2346
imp 2347 89
= 1207 1388
imp 2349 89
all 2350
imp 2351 89
= 1202 1388
imp 2353 89
all 2354
imp 2355 89
* 925 1171
s 2357
= 7 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 5
= 1709 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
= 364 127
imp 2302 2372
imp 2371 2373
imp 2356 2374
imp 2352 2375
= 1249 1415
imp 2377 89
all 2378
imp 2379 89
* 1208 1709
s 2381
= 7 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 5
= 1769 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
* 168 1709
s 2396
= 7 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 5
= 1769 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
= 512 5
imp 2410 2411
imp 2395 2412
imp 1431 2413
imp 2380 2414
all 2415
* 222 1769
s 2417
= 7 2418
imp 2419 89
all 2420
imp 2421 89
v n15
* 1 2418
+ 2424 5
= 2423 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2422 2430
imp 2431 89
* 168 1769
s 2433
= 7 2434
imp 2435 89
all 2436
imp 2437 89
* 1 2434
+ 2439 5
= 2423 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2438 2445
imp 2446 89
imp 2447 37
imp 2432 2448
imp 1522 2449
imp 1518 2450
all 2451
all 2452
spec 2453 127 1045
spec 2416 112 2454
spec 2376 1 2455
= 1321 1402
imp 2457 89
all 2458
imp 2459 89
= 1202 690
imp 2461 89
all 2462
imp 2463 89
= 1207 723
imp 2465 89
all 2466
imp 2467 89
+ 723 1
= 2469 5
imp 2470 89
all 2471
imp 2472 89
= 1207 5
imp 2474 89
all 2475
imp 2476 89
imp 2473 2477
imp 2468 2478
= 1249 17
imp 2480 89
all 2481
imp 2482 89
= 1249 5
imp 2484 89
all 2485
imp 2486 89
imp 108 2487
imp 2483 2488
all 2489
spec 125 561 1045
spec 2490 519 2491
spec 2479 1208 2492
mp 2464 2493 1045
spec 102 519 1045
mp 2460 2494 2495
mp 2125 2456 2496
= 1202 723
imp 2498 89
all 2499
imp 2500 89
imp 2473 2084
imp 2501 2502
= 1207 17
imp 2504 89
all 2505
imp 2506 89
imp 108 2477
imp 2507 2508
all 2509
spec 125 222 1045
spec 2510 519 2511
spec 2503 1208 2512
mp 2272 2513 1045
mp 2460 2514 2495
mp 2348 2497 2515
imp 809 2098
imp 1937 37
imp 2518 89
imp 2517 2519
imp 2520 89
= 17 512
imp 2522 89
= 17 519
imp 2524 1880
imp 2524 89
imp 2526 839
imp 2527 89
imp 2525 2528
imp 2529 89
imp 1959 1880
imp 2531 1963
imp 2532 89
imp 2533 37
imp 2530 2534
imp 1937 2535
imp 2523 2536
= 112 519
imp 2538 89
= 112 690
imp 2540 808
imp 2540 89
imp 2542 891
imp 2543 89
imp 2541 2544
imp 2545 89
= 5 690
imp 2547 808
imp 2547 89
imp 2549 842
imp 2550 89
imp 2548 2551
imp 2552 89
= 112 5
imp 2553 2554
imp 2546 2555
imp 1961 2556
imp 2539 2557
all 2558
= 17 690
imp 2560 89
= 17 723
imp 2562 2325
imp 2562 89
imp 2564 839
imp 2565 89
imp 2563 2566
imp 2567 89
= 5 723
imp 2569 2325
imp 2569 89
imp 2571 842
imp 2572 89
imp 2570 2573
imp 2574 89
imp 2575 37
imp 2568 2576
imp 2549 2577
imp 2561 2578
all 2579
all 2580
= 17 798
imp 2582 891
imp 2582 89
imp 2584 839
imp 2585 89
imp 2583 2586
imp 2587 89
= 5 798
imp 2589 891
imp 2589 89
imp 2591 842
imp 2592 89
imp 2590 2593
imp 2594 89
imp 2595 37
imp 2588 2596
imp 871 2597
imp 889 2598
all 2599
all 2600
all 2601
spec 911 512 1045
spec 2602 364 2603
spec 2581 5 2604
spec 2559 1 2605
spec 2537 17 2606
= 127 519
= 364 1
imp 2609 89
imp 2477 2610
spec 189 127 1045
spec 2611 519 2612
mp 2464 2613 1045
* 1402 1114
s 2615
= 1207 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 512
= 1171 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
= 1207 2127
imp 2630 89
all 2631
imp 2632 89
+ 2132 512
= 1171 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
+ 1402 1
= 2642 1402
imp 2643 89
all 2644
imp 2645 89
+ 1388 1
= 2647 1388
imp 2648 89
all 2649
imp 2650 89
* 1388 1171
s 2652
= 7 2653
imp 2654 89
all 2655
imp 2656 89
* 1 2653
+ 2658 5
= 1709 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2657 2664
imp 2665 89
= 364 690
imp 2666 2667
imp 2371 2668
imp 2651 2669
imp 2352 2670
spec 2416 519 2454
spec 2671 364 2672
mp 2125 2673 2496
spec 92 1208 1045
mp 2646 2674 2675
subst 2371 5 364 1045 1045
mp 2641 2676 2677
mp 2629 2678 1045
mp 2608 2614 2679
intro 2680
mp 1919 2607 2681
= 127 1
imp 2683 89
imp 2084 2684
spec 189 112 1045
spec 2685 519 2686
mp 2272 2687 1045
= 1207 2228
imp 2689 89
all 2690
imp 2691 89
+ 2233 512
= 1171 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
= 127 690
imp 2666 2701
imp 2302 2702
imp 2651 2703
imp 2356 2704
= 1207 1415
imp 2706 89
all 2707
imp 2708 89
* 925 1709
s 2710
= 7 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 5
= 1769 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
= 364 5
imp 2410 2725
imp 2724 2726
imp 1431 2727
imp 2709 2728
all 2729
spec 2453 112 1045
spec 2730 519 2731
spec 2705 364 2732
mp 2348 2733 2515
mp 2646 2734 2675
subst 2302 1 364 1045 1045
mp 2700 2735 2736
mp 2629 2737 1045
mp 2538 2688 2738
intro 2739
mp 776 2682 2740
mp 2521 2741 1045
mp 2247 2742 1045
subst 2371 5 1 2743 1045
mp 2140 2516 2744
mp 2241 2745 1045
intro 2746
mp 2247 1045 1045
intro 2748
intro 2749
mp 2249 1045 2750
intro 2751
dne 2752
mp 2247 2747 2753
intro 2754
mp 2241 1045 1045
intro 2756
intro 2757
mp 2249 1045 2758
intro 2759
dne 2760
mp 2241 2755 2761
intro 2762
mp 2250 2763 1045
mp 838 1045 2764
intro 2765
gen 2766
mp 2252 2344 2767
intro 2768
dne 2769
intro 2770
mp 780 1045 1045
intro 2772
intro 2773
mp 1869 1045 2774
intro 2775
dne 2776
mp 780 2771 2777
intro 2778
mp 1868 1045 1045
intro 2780
intro 2781
mp 1869 1045 2782
intro 2783
dne 2784
mp 1868 2779 2785
intro 2786
mp 1870 2787 1045
mp 2226 1045 2788
intro 2789
gen 2790
mp 1872 2225 2791
intro 2792
dne 2793
intro 2794
intro 2795
intro 2796
intro 2797
gen 2798
gen 2799
gen 2800
mp 1002 2191 2801
intro 2802
intro 2803
intro 2804
intro 2805
intro 2806
gen 2807
gen 2808
gen 2809
gen 2810
gen 2811
gen 2812
gen 2813
mp 1016 1853 2814
intro 2815
mp 900 1045 1045
intro 2817
intro 2818
mp 902 1045 2819
intro 2820
dne 2821
mp 899 2822 1045
mp 894 1045 1045
intro 2824
intro 2825
mp 896 1045 2826
intro 2827
dne 2828
mp 893 2829 1045
refl 1
law 2831
subst 842 1 17 2830 2832
subst 2099 1 5 2823 2833
mp 37 1045 2834
intro 2835
mp 898 1045 1045
intro 2837
intro 2838
mp 902 1045 2839
intro 2840
dne 2841
mp 774 2842 1045
subst 2099 1 112 2843 2833
mp 888 1045 2844
intro 2845
dne 2846
mp 37 1045 2847
intro 2848
mp 899 2836 2849
intro 2850
dne 2851
mp 37 1045 2852
intro 2853
mp 892 1045 1045
intro 2855
intro 2856
mp 896 1045 2857
intro 2858
dne 2859
mp 890 2860 1045
subst 842 1 5 2823 2832
subst 2243 1 112 2861 2862
mp 869 1045 2863
intro 2864
dne 2865
mp 37 1045 2866
intro 2867
refl 5
law 2869
subst 839 5 127 1045 2870
subst 2099 127 5 2871 1045
mp 37 1045 2872
intro 2873
mp 899 2868 2874
intro 2875
dne 2876
mp 37 1045 2877
intro 2878
mp 893 2854 2879
intro 2880
dne 2881
intro 2882
intro 2883
intro 2884
intro 2885
gen 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 912 2816 2891
intro 2892
= 7 364
imp 2894 89
all 2895
imp 2896 89
mp 872 1045 1045
intro 2898
intro 2899
mp 874 1045 2900
intro 2901
dne 2902
mp 871 2903 1045
subst 842 1 5 2904 2832
imp 2243 89
= 665 5
imp 2907 89
all 2908
imp 2909 89
imp 2906 2910
imp 121 2911
spec 210 5 1045
spec 2912 112 2913
mp 866 2914 1045
mp 871 2915 1045
subst 2897 5 1 2905 2916
mp 879 1045 2917
intro 2918
mp 870 1045 1045
intro 2920
intro 2921
mp 874 1045 2922
intro 2923
dne 2924
mp 869 2925 1045
subst 842 1 17 2926 2832
imp 2100 2074
imp 635 2928
spec 210 17 1045
spec 2929 112 2930
mp 862 2931 1045
refl 17
law 2933
subst 891 17 112 1045 2934
subst 2243 112 17 2935 1045
mp 867 1045 2936
intro 2937
mp 889 2932 2938
subst 2897 17 1 2927 2939
mp 879 1045 2940
intro 2941
mp 871 2919 2942
intro 2943
dne 2944
intro 2945
intro 2946
intro 2947
intro 2948
gen 2949
gen 2950
gen 2951
gen 2952
mp 887 2893 2953
intro 2954
imp 1090 1887
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 379 2963
all 2964
imp 1153 2332
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 264 2970
imp 511 2971
all 2972
all 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2965 2980
imp 808 774
imp 2982 813
imp 2983 89
imp 2984 89
imp 807 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 379 2993
all 2994
imp 1053 809
imp 2996 1058
imp 2997 89
imp 2998 89
imp 1625 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 264 3004
imp 511 3005
all 3006
all 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2995 3014
all 3015
imp 1153 781
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 379 3024
all 3025
imp 264 2218
imp 511 3027
all 3028
all 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3026 3036
all 3037
all 3038
= 1171 765
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 763 3044
imp 3045 89
imp 3046 781
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 379 3054
all 3055
imp 1776 816
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 264 3061
imp 511 3062
all 3063
all 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3056 3071
all 3072
all 3073
all 3074
spec 836 127 1045
spec 3075 112 3076
spec 3039 17 3077
spec 3016 5 3078
spec 2981 1 3079
imp 528 89
all 3081
imp 699 89
all 3083
imp 3084 89
= 723 257
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 246 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
all 3095
spec 274 364 1045
spec 3096 127 3097
spec 3085 1 3098
imp 2206 1887
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 1923 89
all 3108
imp 2522 773
imp 2523 842
imp 3111 89
imp 3110 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 2538 839
imp 2539 842
imp 3119 89
imp 3118 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
all 3125
spec 852 1 1045
spec 851 127 3127
spec 3126 112 3128
spec 3117 1 3129
* 563 723
s 3131
= 7 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 5
= 798 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 816
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
spec 3151 1 1045
= 169 759
imp 3155 89
all 3156
imp 3157 89
+ 764 17
= 690 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 3108
imp 3167 89
spec 3102 5 1045
mp 3166 1045 1045
mp 1923 3170 1045
intro 3171
mp 3168 3169 3172
intro 3173
mp 3104 3154 3174
intro 3175
mp 3153 1045 3176
intro 3177
gen 3178
mp 3109 3130 3179
intro 3180
dne 3181
mp 3107 1045 3182
intro 3183
gen 3184
mp 3082 3099 3185
intro 3186
dne 3187
intro 3188
gen 3189
mp 791 3080 3190
gen 3191
gen 3192
gen 3193
gen 3194
gen 3195
mp 858 2955 3196
intro 3197
imp 2226 89
imp 2226 842
= 1 1
imp 3199 3201
imp 3202 89
imp 3200 3203
imp 3204 89
spec 847 1 1045
mp 2226 1045 1045
intro 3207
dne 3208
intro 3209
mp 3200 1045 3210
intro 2832
mp 3202 3211 3212
intro 3213
mp 3205 3206 3214
intro 3215
mp 849 1045 3216
intro 3217
= 5 5
imp 2226 3219
imp 3199 104
imp 3221 89
imp 3220 3222
imp 3223 89
spec 847 5 1045
intro 2870
mp 3220 1045 3226
mp 3221 3227 3210
intro 3228
mp 3224 3225 3229
intro 3230
mp 849 1045 3231
intro 3232
mp 3199 3218 3233
intro 3234
dne 3235
gen 3236
gen 3237
gen 3238
gen 3239
mp 853 3198 3240
intro 3241
= 7 168
imp 3243 89
all 3244
imp 3245 89
imp 3246 789
all 3247
imp 916 822
all 3249
all 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3248 3257
imp 832 3258
all 3259
= 7 0
imp 3261 89
all 3262
imp 3263 89
imp 970 978
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3264 3272
all 3273
= 169 0
imp 3275 89
all 3276
imp 3277 89
imp 264 2960
imp 3278 3279
all 3280
all 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3274 3288
ind 832
= 0 257
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 246 3295
imp 3296 89
imp 3297 786
imp 3278 3298
all 3299
all 3300
imp 3301 89
all 3302
imp 3303 89
spec 3286 0 1045
* 168 0
s 3306
= 7 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 5
= 0 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 3269
imp 3278 3321
all 3322
all 3323
spec 3302 0 1045
= 169 17
imp 3326 89
all 3327
imp 3328 89
spec 181 5 1045
= 2 17
imp 3331 89
all 3332
imp 3333 89
= 665 0
imp 3335 89
all 3336
imp 3337 89
imp 97 2910
imp 3338 3339
= 562 17
imp 3341 89
all 3342
imp 3343 89
imp 108 2074
imp 3344 3345
all 3346
spec 125 6 1045
spec 3347 0 3348
spec 3340 5 3349
mp 3278 3350 1045
spec 97 5 1045
mp 3334 3351 3352
mp 3329 3330 3353
intro 3354
dne 3355
intro 3356
intro 3357
gen 3358
gen 3359
mp 3324 3325 3360
intro 3361
mp 3304 3305 3362
intro 3363
intro 3364
mp 3289 3290 3365
imp 226 2963
spec 3367 1 1045
= 25 168
imp 3369 89
all 3370
imp 3371 89
imp 121 186
imp 740 3373
= 665 17
imp 3375 89
all 3376
imp 3377 89
imp 108 2910
imp 3378 3379
all 3380
spec 125 193 1045
spec 3381 5 3382
spec 3374 6 3383
mp 379 3384 1045
spec 102 5 1045
mp 3372 3385 3386
mp 3246 3368 3387
intro 3388
gen 3389
mp 791 1045 3390
imp 933 2971
all 3392
all 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
= 169 1208
imp 3401 89
all 3402
imp 3403 89
imp 1053 2547
imp 3405 1058
imp 3406 89
imp 3407 89
imp 1625 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 264 3413
imp 3404 3414
all 3415
all 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
* 563 690
s 3424
= 7 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 5
= 723 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3438 1887
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
= 665 222
imp 3446 89
all 3447
imp 3448 89
imp 821 89
all 3450
imp 3451 89
imp 920 3452
spec 3453 17 1045
spec 92 168 1045
mp 3449 3454 3455
imp 1091 2569
imp 3457 1095
imp 3458 89
imp 3459 89
imp 1718 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 264 3465
imp 1406 3466
all 3467
all 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
* 925 5
s 3476
= 665 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 112
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 528 264
imp 1052 3491
all 3492
all 3493
imp 3494 89
imp 3490 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
* 1208 5
s 3503
= 665 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 112
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 1228 700
all 3518
all 3519
imp 3520 89
imp 3517 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 732 264
imp 683 3530
all 3531
all 3532
imp 3533 89
imp 679 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
all 3542
= 798 692
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 689 3548
imp 3549 89
imp 3550 264
imp 683 3551
all 3552
all 3553
imp 3554 89
imp 679 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
all 3563
all 3564
spec 715 17 1045
spec 3565 5 3566
spec 3543 112 3567
spec 3529 1 3568
imp 1115 2589
imp 3570 1119
imp 3571 89
imp 3572 89
imp 2324 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 264 3578
imp 1396 3579
all 3580
all 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
= 1 1171
= 5 1114
imp 3589 3590
imp 3589 89
imp 3592 104
imp 3593 89
imp 3591 3594
imp 3595 89
imp 3596 89
imp 2432 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 264 3602
imp 1431 3603
all 3604
all 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 1040 3578
imp 1396 3613
all 3614
all 3615
imp 3616 89
all 3617
imp 3618 89
spec 3610 5 1045
spec 3617 1 1045
* 561 1709
s 3622
= 7 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 5
= 1769 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
imp 3636 3573
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 772 3641
imp 1224 3642
imp 732 3602
imp 1272 3644
all 3645
spec 3646 5 1045
spec 3643 1 3647
mp 1052 3648 1045
imp 732 1496
imp 1272 3650
all 3651
all 3652
imp 948 528
imp 1315 3654
all 3655
all 3656
imp 624 772
imp 1224 3658
imp 3657 3659
= 169 1171
imp 3661 89
all 3662
imp 3663 89
imp 1584 699
imp 3664 3665
all 3666
all 3667
imp 1496 732
imp 1272 3669
imp 3668 3670
all 3671
imp 1640 732
imp 511 3673
all 3674
all 3675
imp 528 948
imp 740 3677
imp 3676 3678
all 3679
all 3680
= 798 521
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 518 3686
imp 3687 89
imp 1733 3688
imp 511 3689
all 3690
all 3691
= 690 643
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 641 3697
imp 3698 89
imp 3699 1584
imp 740 3700
imp 3692 3701
all 3702
all 3703
all 3704
imp 2410 528
imp 511 3706
all 3707
all 3708
imp 747 1640
imp 740 3710
imp 3709 3711
all 3712
all 3713
all 3714
all 3715
= 2423 725
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 722 3721
imp 3722 89
imp 3723 528
imp 511 3724
all 3725
all 3726
= 1709 521
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 518 3732
imp 3733 89
imp 747 3734
imp 740 3735
imp 3727 3736
all 3737
all 3738
all 3739
all 3740
all 3741
spec 756 512 1045
spec 3742 364 3743
spec 3716 112 3744
spec 3705 17 3745
spec 3681 519 3746
spec 3672 5 3747
spec 3660 1 3748
mp 3653 3749 1045
mp 1052 3750 1045
mp 264 3751 1045
mp 528 3649 3752
intro 3753
spec 2912 519 2913
= 665 6
imp 3756 89
all 3757
imp 3758 89
imp 3759 121
spec 306 5 1045
spec 3760 519 3761
mp 1406 3762 1045
mp 1958 3755 3763
mp 1961 3764 1045
mp 1052 3754 3765
mp 3465 1045 3766
intro 3767
imp 1115 2582
imp 1117 2243
imp 3770 89
imp 3769 3771
imp 3772 89
imp 3773 89
imp 2410 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
subst 839 5 519 1045 2870
* 1415 1709
s 3781
= 7 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 5
= 1769 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 3573
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
* 1402 112
s 3801
= 7 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 5
= 127 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
= 1202 3802
imp 3816 89
all 3817
imp 3818 89
+ 3807 364
= 127 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
* 1388 127
s 3828
= 1207 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 512
= 364 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
= 7 3829
imp 3843 89
all 3844
imp 3845 89
+ 3834 5
= 364 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 2609
imp 3842 3855
* 1415 364
s 3857
= 169 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 17
= 512 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
= 7 3858
imp 3872 89
all 3873
imp 3874 89
+ 3863 5
= 512 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 104
imp 3871 3884
all 3885
= 169 957
imp 3887 89
all 3888
imp 3889 89
+ 962 17
= 519 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 970 104
imp 3898 3899
all 3900
all 3901
= 690 462
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 460 3907
imp 3908 89
= 690 617
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 616 3914
imp 3915 89
imp 3916 104
imp 3909 3917
all 3918
all 3919
all 3920
spec 630 112 1045
spec 3921 17 3922
spec 3902 519 3923
spec 3886 127 3924
spec 3856 1 3925
mp 3827 3926 1045
= 169 425
imp 3928 89
all 3929
imp 3930 89
* 1 425
+ 3932 17
= 364 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
subst 3940 5 519 1045 1045
mp 3815 3927 3941
subst 3800 127 1 3942 1045
subst 3779 519 5 3780 3943
mp 3465 1045 3944
intro 3945
mp 1961 3768 3946
intro 3947
dne 3948
intro 3949
intro 3950
gen 3951
gen 3952
mp 3469 3621 3953
intro 3954
mp 3619 3620 3955
intro 3956
intro 3957
mp 3494 1045 1045
intro 3959
intro 3960
mp 3496 1045 3961
intro 3962
dne 3963
mp 3494 3958 3964
intro 3965
mp 3490 1045 1045
intro 3967
intro 3968
mp 3496 1045 3969
intro 3970
dne 3971
mp 3490 3966 3972
intro 3973
mp 3497 3974 1045
mp 3612 1045 3975
intro 3976
gen 3977
mp 3499 1045 3978
intro 3979
dne 3980
mp 3588 1045 3981
intro 3982
gen 3983
mp 3502 3569 3984
intro 3985
dne 3986
mp 3475 1045 3987
intro 3988
gen 3989
mp 3445 3456 3990
intro 3991
dne 3992
mp 3423 1045 3993
intro 3994
gen 3995
mp 827 1045 3996
intro 3997
dne 3998
mp 3400 1045 3999
intro 4000
gen 4001
mp 830 3391 4002
intro 4003
dne 4004
intro 4005
intro 4006
gen 4007
mp 3260 3366 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 837 3242 4013
intro 4014
imp 772 89
all 4016
imp 732 89
all 4018
imp 4019 89
= 798 257
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 246 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
all 4030
spec 274 512 1045
spec 4031 364 4032
spec 4020 5 4033
= 169 384
imp 4035 89
all 4036
imp 4037 89
+ 1475 17
= 512 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
* 561 512
s 4047
= 169 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 17
= 519 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
= 7 4048
imp 4062 89
all 4063
imp 4064 89
+ 4053 5
= 519 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 104
imp 4061 4074
* 563 519
s 4076
= 169 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 17
= 690 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
= 7 4077
imp 4091 89
all 4092
imp 4093 89
+ 4082 5
= 690 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 104
imp 4090 4103
all 4104
imp 1090 104
imp 2264 4106
all 4107
all 4108
= 798 462
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 460 4114
imp 4115 89
= 798 617
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 616 4121
imp 4122 89
imp 4123 104
imp 4116 4124
all 4125
all 4126
all 4127
spec 630 364 1045
spec 4128 127 4129
spec 4109 17 4130
spec 4105 1 4131
spec 4075 5 4132
= 665 127
imp 4134 89
all 4135
imp 4136 89
= 562 364
imp 4138 89
all 4139
imp 4140 89
imp 2206 4073
imp 4141 4142
imp 948 699
imp 683 4144
all 4145
spec 4146 17 1045
spec 4143 1 4147
mp 4137 4148 1045
mp 772 4149 1045
mp 1483 4133 4150
mp 4046 4151 1045
subst 2206 1 5 4152 1045
mp 3166 1045 4153
intro 4154
gen 4155
mp 4017 4034 4156
intro 4157
dne 4158
intro 4159
intro 4160
intro 4161
gen 4162
gen 4163
gen 4164
gen 4165
gen 4166
gen 4167
gen 4168
mp 757 4015 4169
intro 4170
imp 363 322
imp 283 4172
all 4173
+ 364 17
+ 4175 1
= 4176 5
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
imp 4183 89
imp 283 4184
imp 4185 89
imp 4186 89
all 4187
+ 512 112
+ 4189 1
= 4190 5
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 325 4195
imp 4196 89
imp 4197 89
imp 283 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
spec 335 113 1045
spec 4203 5 4204
* 563 5
s 4206
= 562 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 127
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 1879 3530
all 4221
all 4222
imp 4223 89
imp 4220 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 699 650
imp 683 4233
all 4234
all 4235
imp 4236 89
all 4237
imp 1904 322
imp 283 4239
all 4240
= 1239 5
imp 4242 89
all 4243
imp 4244 89
imp 732 650
imp 1879 4246
all 4247
all 4248
imp 4249 89
all 4250
imp 4251 89
imp 4245 4252
imp 4241 4253
imp 283 4254
imp 948 650
imp 511 4256
all 4257
all 4258
imp 4259 89
all 4260
imp 4261 89
imp 1248 4262
imp 325 4263
imp 283 4264
all 4265
= 1321 5
imp 4267 89
all 4268
imp 4269 89
= 1114 521
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 518 4275
imp 4276 89
imp 4277 650
imp 511 4278
all 4279
all 4280
imp 4281 89
all 4282
imp 4283 89
imp 4270 4284
imp 325 4285
imp 283 4286
all 4287
all 4288
spec 663 127 1045
spec 4289 112 4290
spec 4266 17 4291
spec 4255 1 4292
mp 283 4293 1045
mp 4174 4294 1045
= 1909 4175
imp 4296 89
all 4297
imp 4298 89
= 1239 4189
imp 4300 89
all 4301
imp 4302 89
imp 4194 4245
imp 4303 4304
= 1244 17
imp 4306 89
all 4307
imp 4308 89
imp 108 1248
imp 4309 4310
all 4311
+ 127 5
spec 125 127 1045
spec 4312 4313 4314
spec 4305 1 4315
= 4313 4313
spec 4297 5 1045
refl 4313
law 4319
mp 4317 4318 4320
intro 4321
mp 4299 4316 4322
mp 4180 4323 1045
mp 1987 4295 4324
= 1202 3477
imp 4326 89
all 4327
imp 4328 89
+ 3482 364
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 948 264
imp 1052 4338
all 4339
all 4340
imp 4341 89
imp 4337 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
* 563 112
s 4351
= 562 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 127
= 5 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
= 127 1489
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 1487 4370
imp 4371 89
= 112 1489
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 1487 4377
imp 4378 89
imp 4372 4379
imp 1879 4380
all 4381
all 4382
imp 4383 89
imp 4365 4384
imp 4385 89
imp 4386 89
all 4387
imp 1904 416
imp 283 4389
all 4390
= 8 512
imp 4392 89
all 4393
imp 4394 89
imp 4395 497
imp 283 4396
all 4397
= 169 1374
imp 4399 89
all 4400
imp 4401 89
+ 1379 17
= 5 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
= 364 521
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 518 4415
imp 4416 89
imp 4417 535
imp 1052 4418
all 4419
all 4420
imp 4421 89
imp 4410 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 318 4427
imp 4398 4428
imp 493 4429
imp 318 368
imp 283 4431
all 4432
= 5 4039
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4038 4438
imp 4439 89
= 512 692
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 689 4445
imp 4446 89
= 112 692
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 689 4452
imp 4453 89
imp 4447 4454
imp 511 4455
all 4456
all 4457
imp 4458 89
imp 4440 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 363 4464
imp 4433 4465
imp 359 4466
all 4467
spec 551 1 1045
spec 550 5 4469
spec 4468 112 4470
spec 4430 17 4471
mp 279 4472 1045
mp 4391 4473 1045
= 4190 17
imp 4475 89
all 4476
imp 4477 89
= 113 4189
imp 4479 89
all 4480
imp 4481 89
+ 519 127
= 128 4483
imp 4484 89
all 4485
imp 4486 89
+ 4483 1
= 4488 5
imp 4489 89
all 4490
imp 4491 89
imp 4492 635
imp 4487 4493
= 1909 17
imp 4495 89
all 4496
imp 4497 89
imp 108 1987
imp 4498 4499
all 4500
spec 125 17 1045
spec 4501 4175 4502
spec 4494 5 4503
+ 17 364
= 4505 4175
spec 4480 364 1045
+ 1 112
= 113 4508
spec 15 17 1045
spec 4509 364 4510
mp 4506 4507 4511
intro 4512
mp 4482 4504 4513
mp 4478 4514 1045
mp 117 4474 4515
= 1207 3504
imp 4517 89
all 4518
imp 4519 89
+ 3509 512
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 1584 264
imp 1228 4529
all 4530
all 4531
imp 4532 89
imp 4528 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
spec 4539 1 1045
imp 732 4379
imp 1879 4543
all 4544
all 4545
imp 4546 89
imp 4365 4547
imp 4548 89
spec 4345 17 1045
mp 4365 1045 1045
= 665 690
imp 4552 89
all 4553
imp 4554 89
= 364 963
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 961 4560
imp 4561 89
= 127 963
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 961 4567
imp 4568 89
imp 4562 4569
imp 4555 4570
= 364 692
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 689 4576
imp 4577 89
imp 4447 4578
imp 1228 4579
all 4580
spec 4581 5 1045
spec 4571 1 4582
mp 1879 4583 1045
imp 807 4562
imp 4555 4585
imp 1584 4447
imp 1228 4587
all 4588
spec 4589 5 1045
spec 4586 1 4590
mp 1879 4591 1045
mp 732 4592 1045
mp 4372 4584 4593
intro 4594
intro 4595
gen 4596
gen 4597
mp 4546 4551 4598
intro 4599
mp 4549 4550 4600
intro 4601
mp 4347 4542 4602
intro 4603
intro 4604
mp 4383 1045 1045
intro 4606
intro 4607
mp 4385 1045 4608
intro 4609
dne 4610
mp 4383 4605 4611
intro 4612
intro 4551
intro 4614
mp 4385 1045 4615
intro 4616
dne 4617
mp 4365 4613 4618
intro 4619
mp 4386 4620 1045
mp 4541 1045 4621
intro 4622
gen 4623
mp 4388 4516 4624
intro 4625
dne 4626
mp 4350 1045 4627
intro 4628
gen 4629
mp 4238 4325 4630
intro 4631
dne 4632
intro 4633
mp 4180 1045 1045
intro 4635
intro 4636
mp 4182 1045 4637
intro 4638
dne 4639
mp 4180 4634 4640
intro 4641
mp 4174 1045 1045
intro 4643
intro 4644
mp 4182 1045 4645
intro 4646
dne 4647
mp 4174 4642 4648
intro 4649
mp 4183 1045 1045
intro 4651
intro 4652
mp 4185 1045 4653
intro 4654
dne 4655
mp 4183 4650 4656
intro 4657
mp 283 1045 1045
intro 4659
intro 4660
mp 4185 1045 4661
intro 4662
dne 4663
mp 283 4658 4664
intro 4665
mp 4186 4666 1045
mp 4232 1045 4667
intro 4668
gen 4669
mp 4188 4205 4670
intro 4671
dne 4672
gen 4673
gen 4674
gen 4675
gen 4676
mp 716 4171 4677
intro 4678
= 169 127
imp 4680 89
all 4681
imp 4682 89
imp 699 4379
imp 4683 4684
all 4685
all 4686
imp 4687 89
all 4688
imp 4689 89
imp 318 4690
all 4691
= 25 17
imp 4693 89
all 4694
imp 4695 89
spec 4691 5 1045
spec 92 5 1045
mp 4696 4697 4698
intro 4699
= 169 561
imp 4701 89
all 4702
imp 4703 89
imp 4704 4684
all 4705
all 4706
imp 4707 89
all 4708
imp 4709 89
imp 423 4710
imp 4691 4711
all 4712
imp 3278 651
all 4714
all 4715
imp 4716 89
all 4717
imp 4718 89
imp 3334 4719
ind 4691
imp 1496 3297
imp 3278 4722
all 4723
all 4724
spec 4717 0 1045
mp 4725 4726 3360
intro 4727
intro 4728
mp 4720 4721 4729
mp 318 1045 1045
imp 732 535
imp 916 4732
all 4733
all 4734
imp 4735 89
all 4736
imp 4737 89
imp 970 89
all 4739
spec 3085 5 3098
imp 948 4454
imp 933 4742
all 4743
all 4744
imp 4745 89
all 4746
imp 4747 89
* 561 364
s 4749
= 169 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 17
= 5 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
imp 4578 4454
imp 683 4764
all 4765
all 4766
imp 4767 89
imp 4763 4768
imp 4769 89
imp 4770 89
all 4771
= 216 364
imp 4773 89
all 4774
imp 4775 89
= 59 512
imp 4777 89
all 4778
imp 4779 89
imp 1904 4780
imp 283 4781
all 4782
* 563 512
s 4784
= 169 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 17
= 5 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
= 512 725
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 722 4803
imp 4804 89
= 112 725
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 722 4810
imp 4811 89
imp 4805 4812
imp 1879 4813
all 4814
all 4815
imp 4816 89
imp 4798 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 1904 4822
imp 4783 4823
imp 4776 4824
= 216 512
imp 4826 89
all 4827
imp 4828 89
= 59 519
imp 4830 89
all 4831
imp 4832 89
imp 318 4833
imp 283 4834
all 4835
= 5 3159
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 3158 4841
imp 4842 89
= 519 941
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 939 4848
imp 4849 89
= 112 941
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 939 4855
imp 4856 89
imp 4850 4857
imp 511 4858
all 4859
all 4860
imp 4861 89
imp 4843 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4395 4867
imp 4836 4868
imp 4829 4869
all 4870
imp 1654 535
imp 511 4872
all 4873
all 4874
imp 4875 89
imp 507 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 318 4881
imp 500 4882
imp 493 4883
all 4884
all 4885
spec 551 5 1045
spec 4886 112 4887
spec 4871 17 4888
spec 4825 1 4889
mp 359 4890 1045
= 8 519
imp 4892 89
all 4893
imp 4894 89
imp 4895 4780
imp 283 4896
spec 4897 1 1045
mp 283 4898 1045
= 128 512
imp 4900 89
all 4901
imp 4902 89
= 25 364
imp 4904 89
all 4905
imp 4906 89
imp 1987 108
imp 4907 4908
spec 125 1 1045
spec 124 112 4910
spec 4909 364 4911
mp 363 4912 1045
mp 4903 4913 1045
mp 4395 4899 4914
intro 4915
intro 4916
gen 4917
mp 371 4891 4918
= 1244 127
imp 4920 89
all 4921
imp 4922 89
imp 4270 108
imp 1958 4924
spec 124 512 4910
spec 4925 112 4926
* 561 519
s 4928
= 7 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 5
= 690 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
= 8 690
imp 4943 89
all 4944
imp 4945 89
imp 4942 4946
= 8 723
imp 4948 89
all 4949
imp 4950 89
imp 732 4951
all 4952
= 8 798
imp 4954 89
all 4955
imp 4956 89
imp 4027 4957
all 4958
all 4959
spec 556 512 1045
spec 4960 364 4961
spec 4953 17 4962
spec 4947 1 4963
mp 970 4964 1045
mp 4895 4927 4965
mp 4923 4966 1045
mp 363 4919 4967
imp 1584 4812
imp 3404 4969
all 4970
all 4971
imp 4972 89
all 4973
imp 4974 89
spec 4973 1 1045
= 512 1083
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 1081 4981
imp 4982 89
= 127 1083
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 1081 4988
imp 4989 89
imp 4983 4990
imp 2268 4991
= 364 941
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 939 4997
imp 4998 89
imp 4850 4999
imp 1052 5000
all 5001
spec 5002 5 1045
spec 4992 1 5003
mp 683 5004 1045
imp 1153 4983
imp 2268 5006
imp 1640 4850
imp 1052 5008
all 5009
spec 5010 5 1045
spec 5007 1 5011
mp 683 5012 1045
mp 948 5013 1045
mp 4578 5005 5014
intro 5015
spec 2912 364 2913
spec 3760 364 3761
mp 933 5018 1045
mp 1917 5017 5019
mp 1919 5020 1045
mp 683 5016 5021
mp 4454 1045 5022
intro 5023
* 6 690
s 5025
= 169 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 17
= 127 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
subst 839 5 364 1045 2870
= 7 1992
imp 5041 89
all 5042
imp 5043 89
+ 1997 5
= 798 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
* 1208 690
s 5053
= 7 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 5
= 127 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
= 1202 2015
imp 5068 89
all 5069
imp 5070 89
+ 2020 364
= 1114 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 2028 2683
imp 5079 5080
= 169 2616
imp 5082 89
all 5083
imp 5084 89
+ 2621 17
= 1171 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
= 7 2616
imp 5094 89
all 5095
imp 5096 89
+ 2621 5
= 1171 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 104
imp 5093 5106
all 5107
= 169 1704
imp 5109 89
all 5110
imp 5111 89
+ 1710 17
= 1709 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 1718 104
imp 5120 5121
all 5122
all 5123
= 1769 462
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 460 5129
imp 5130 89
= 1769 617
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 616 5136
imp 5137 89
imp 5138 104
imp 5131 5139
all 5140
all 5141
all 5142
spec 630 723 1045
spec 5143 690 5144
spec 5124 364 5145
spec 5108 112 5146
spec 5081 1 5147
mp 2005 5148 1045
mp 5052 5149 1045
subst 5067 112 1 5150 1045
intro 5151
* 6 798
s 5153
= 169 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 17
= 1114 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
refl 364
law 5168
subst 1880 364 5 5040 5169
subst 5167 5 364 5170 1045
mp 5052 5152 5171
subst 5039 364 5 5040 5172
mp 4454 1045 5173
intro 5174
mp 1919 5024 5175
intro 5176
dne 5177
intro 5178
intro 5179
gen 5180
gen 5181
mp 4745 4976 5182
intro 5183
intro 5184
mp 4767 1045 1045
intro 5186
intro 5187
mp 4769 1045 5188
intro 5189
dne 5190
mp 4767 5185 5191
intro 5192
mp 4763 1045 1045
intro 5194
intro 5195
mp 4769 1045 5196
intro 5197
dne 5198
mp 4763 5193 5199
intro 5200
mp 4770 5201 1045
mp 4975 1045 5202
intro 5203
gen 5204
mp 4772 4968 5205
intro 5206
dne 5207
mp 4748 1045 5208
intro 5209
gen 5210
mp 4740 4741 5211
intro 5212
dne 5213
mp 4738 1045 5214
intro 5215
gen 5216
mp 4689 4731 5217
intro 5218
dne 5219
intro 5220
imp 186 108
imp 3372 5222
spec 124 193 4910
spec 5223 17 5224
spec 102 1 1045
mp 102 5225 5226
mp 423 5227 1045
mp 318 5221 5228
intro 5229
intro 5230
gen 5231
mp 4713 4730 5232
mp 4692 4700 5233
intro 5234
intro 5235
intro 5236
gen 5237
gen 5238
gen 5239
gen 5240
mp 664 4679 5241
intro 5242
+ 470 5
= 5244 364
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 616 5249
imp 5250 89
+ 470 17
= 5252 364
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 460 5257
imp 5258 89
= 665 4750
imp 5260 89
all 5261
imp 5262 89
* 4750 1
+ 5264 112
= 5265 512
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
= 7 4750
imp 5273 89
all 5274
imp 5275 89
+ 5264 5
= 5277 512
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 2243
imp 5272 5285
* 4785 1
+ 5287 17
= 5288 519
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 4789 5293
imp 5294 89
= 7 4785
imp 5296 89
all 5297
imp 5298 89
+ 5287 5
= 5300 519
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 104
imp 5295 5308
all 5309
= 587 690
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 586 5315
imp 5316 89
= 228 690
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 226 5322
imp 5323 89
imp 5324 104
imp 5317 5325
all 5326
all 5327
spec 606 127 1045
spec 5328 241 5329
spec 5310 5 5330
spec 5286 1 5331
+ 4755 5
= 512 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5276 5338
imp 5339 89
imp 5340 5284
* 514 1
+ 5342 5
= 5343 519
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 518 5348
imp 5349 89
imp 528 5350
all 5351
= 690 257
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 246 5357
imp 5358 89
= 248 690
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 246 5364
imp 5365 89
imp 5359 5366
all 5367
all 5368
spec 611 127 1045
spec 5369 112 5370
spec 5352 17 5371
spec 5341 5 5372
mp 469 5373 1045
mp 5259 5332 5374
spec 5341 1 5372
mp 624 5376 1045
mp 5251 5375 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
gen 5383
gen 5384
mp 631 5243 5385
intro 5386
mp 246 1045 1045
intro 5388
intro 5389
mp 263 1045 5390
intro 5391
dne 5392
mp 246 1045 5393
mp 261 1045 1045
intro 5395
intro 5396
mp 263 1045 5397
intro 5398
dne 5399
spec 5254 1 1045
* 428 5
+ 5402 17
= 5403 1
refl 127
law 5405
subst 773 127 257 1045 5406
= 5403 42
= 470 461
spec 66 242 1045
spec 5409 1 5410
refl 248
law 5412
subst 5408 247 256 5411 5413
subst 5404 257 127 5407 5414
mp 249 5401 5415
intro 5416
mp 5256 1045 5417
intro 5418
gen 5419
mp 260 5400 5420
intro 5421
dne 5422
mp 252 5394 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 612 5387 5430
intro 5431
imp 573 89
all 5433
+ 568 17
= 569 5435
+ 1 127
= 5437 4508
imp 5438 838
+ 1 364
= 5440 13
imp 5441 2725
all 5442
spec 46 112 1045
spec 5443 17 5444
spec 5439 568 5445
* 563 17
+ 5447 127
= 5448 1
= 512 1
* 563 1
+ 5451 112
+ 5447 112
= 5452 5453
imp 318 2243
imp 121 5455
spec 214 5 1045
spec 5456 1 5457
= 665 563
imp 5459 89
all 5460
imp 5461 89
= 562 925
imp 5463 89
all 5464
imp 5465 89
+ 4206 112
= 5467 512
+ 5451 127
= 5469 512
imp 5470 204
imp 5468 5471
imp 5466 5472
= 1202 1208
imp 5474 89
all 5475
imp 5476 89
+ 3476 127
= 5478 519
* 925 1
+ 5480 364
= 5481 519
imp 5482 204
imp 5479 5483
imp 5477 5484
all 5485
= 1207 1402
imp 5487 89
all 5488
imp 5489 89
+ 3503 364
= 5491 690
* 1208 1
+ 5493 17
= 5494 690
imp 5495 204
imp 5492 5496
imp 5490 5497
all 5498
all 5499
= 562 1388
imp 5501 89
all 5502
imp 5503 89
* 1402 5
+ 5505 112
= 5506 723
* 1402 1
+ 5508 17
= 5509 723
imp 5510 204
imp 5507 5511
imp 5504 5512
all 5513
all 5514
all 5515
= 569 798
= 572 798
imp 5518 204
imp 5517 5519
imp 567 5520
all 5521
all 5522
all 5523
all 5524
spec 581 364 1045
spec 5525 127 5526
spec 5516 17 5527
spec 5500 112 5528
spec 5486 1 5529
spec 5473 5 5530
mp 5462 5531 1045
mp 573 5532 1045
mp 570 5533 1045
mp 108 5458 5534
= 5448 512
= 5452 512
imp 5537 318
imp 5536 5538
imp 1206 5539
+ 3476 364
= 5541 519
+ 5480 127
= 5543 519
imp 5544 204
imp 5542 5545
imp 1212 5546
all 5547
= 1249 1402
imp 5549 89
all 5550
imp 5551 89
+ 3503 512
= 5553 690
imp 5554 5496
imp 5552 5555
all 5556
all 5557
spec 5516 112 5527
spec 5558 17 5559
spec 5548 5 5560
spec 5540 1 5561
mp 567 5562 1045
mp 570 5563 1045
mp 573 5564 1045
mp 204 5535 5565
subst 839 5 1 5566 2870
subst 842 1 5 5567 2832
refl 5435
law 5569
subst 5454 5 1 5568 5570
= 1 5467
refl 572
law 5573
subst 5572 572 364 1045 5574
subst 5450 572 5435 5571 5575
subst 5449 364 5435 5576 1045
mp 5436 5446 5577
mp 2226 1045 5578
intro 5579
gen 5580
mp 5434 1045 5581
intro 5582
dne 5583
mp 37 1045 5584
intro 5585
gen 5586
mp 590 1045 5587
intro 5588
dne 5589
intro 5590
mp 598 1045 1045
intro 5592
intro 5593
mp 600 1045 5594
intro 5595
dne 5596
mp 598 5591 5597
intro 5598
mp 226 1045 1045
intro 5600
intro 5601
mp 600 1045 5602
intro 5603
dne 5604
mp 226 5599 5605
intro 5606
mp 601 5607 1045
intro 5608
mp 591 1045 1045
intro 5610
intro 5611
mp 593 1045 5612
intro 5613
dne 5614
mp 591 5609 5615
intro 5616
mp 586 1045 1045
intro 5618
intro 5619
mp 593 1045 5620
intro 5621
dne 5622
mp 586 5617 5623
intro 5624
mp 594 5625 1045
intro 5626
intro 5627
gen 5628
gen 5629
gen 5630
gen 5631
mp 607 5432 5632
intro 5633
s 5448
+ 5635 1
= 5636 5448
imp 5637 89
all 5638
imp 5639 89
spec 181 569 1045
+ 5467 1
= 5642 5448
imp 5643 89
all 5644
imp 5645 89
= 5636 5467
imp 5647 89
all 5648
imp 5649 89
* 925 112
+ 5651 364
s 5652
+ 5653 1
* 925 17
+ 5655 127
= 5654 5656
imp 5657 89
all 5658
imp 5659 89
+ 5656 1
= 5661 5
imp 5662 89
all 5663
imp 5664 89
= 5654 5
imp 5666 89
all 5667
imp 5668 89
imp 5665 5669
imp 5660 5670
* 1208 127
+ 5672 512
s 5673
+ 5674 1
= 5675 17
imp 5676 89
all 5677
imp 5678 89
= 5675 5
imp 5680 89
all 5681
imp 5682 89
imp 108 5683
imp 5679 5684
all 5685
s 569
spec 125 5687 1045
spec 5686 572 5688
spec 5671 569 5689
+ 5447 563
+ 5691 1
= 5692 5467
imp 5693 89
all 5694
imp 5695 89
= 5636 5691
imp 5697 89
all 5698
imp 5699 89
+ 5651 925
= 5654 5701
imp 5702 89
all 5703
imp 5704 89
+ 5701 1
= 5706 5
imp 5707 89
all 5708
imp 5709 89
imp 5710 5669
imp 5705 5711
+ 568 561
spec 5686 5713 5688
spec 5712 572 5714
+ 5447 561
+ 5716 1
= 5717 5691
imp 5718 89
all 5719
imp 5720 89
= 5636 5716
imp 5722 89
all 5723
imp 5724 89
+ 5651 563
= 5654 5726
imp 5727 89
all 5728
imp 5729 89
+ 5726 1
= 5731 5
imp 5732 89
all 5733
imp 5734 89
imp 5735 5669
imp 5730 5736
+ 568 222
spec 5686 5738 5688
spec 5737 5713 5739
= 5687 5738
= 5635 1
imp 5742 5669
spec 110 5687 1045
spec 5743 5738 5744
= 1 5716
addS 568 112
law 5747
refl 5738
law 5749
subst 5746 5738 5687 5748 5750
mp 5741 5745 5751
mp 5725 5740 5752
+ 5447 1
= 5754 5447
imp 5755 89
all 5756
imp 5757 89
+ 5651 1
= 5759 5651
imp 5760 89
all 5761
imp 5762 89
+ 5651 5
= 5731 5764
imp 5765 89
all 5766
imp 5767 89
imp 2084 5768
imp 5763 5769
+ 5672 1
= 5771 5672
imp 5772 89
all 5773
imp 5774 89
+ 5672 17
+ 5776 1
+ 5672 5
= 5777 5778
imp 5779 89
all 5780
imp 5781 89
imp 108 5782
imp 5775 5783
all 5784
* 1402 364
+ 5786 1
= 5787 112
imp 5788 89
all 5789
imp 5790 89
+ 5786 17
+ 5792 1
= 5793 135
imp 5794 89
all 5795
imp 5796 89
imp 108 5797
imp 5791 5798
all 5799
all 5800
spec 144 568 1045
spec 5801 568 5802
spec 5785 222 5803
spec 5770 561 5804
spec 92 568 1045
mp 5758 5805 5806
mp 567 5807 1045
mp 5721 5753 5808
mp 5700 5715 5809
+ 4206 1
= 5811 5467
imp 5812 89
all 5813
imp 5814 89
= 5692 4206
imp 5816 89
all 5817
imp 5818 89
= 5706 5655
imp 5820 89
all 5821
imp 5822 89
+ 5655 1
= 5824 5
imp 5825 89
all 5826
imp 5827 89
imp 5828 5710
imp 5823 5829
+ 5672 1208
+ 5831 1
= 5832 17
imp 5833 89
all 5834
imp 5835 89
= 5832 5
imp 5837 89
all 5838
imp 5839 89
imp 108 5840
imp 5836 5841
all 5842
spec 125 5713 1045
spec 5843 571 5844
spec 5830 572 5845
* 563 168
+ 5847 1
= 5848 4206
imp 5849 89
all 5850
imp 5851 89
= 5692 5847
imp 5853 89
all 5854
imp 5855 89
* 925 222
= 5706 5857
imp 5858 89
all 5859
imp 5860 89
+ 5857 1
= 5862 5
imp 5863 89
all 5864
imp 5865 89
imp 5866 5710
imp 5861 5867
* 561 6
spec 5843 5869 5844
spec 5868 571 5870
= 5713 5869
= 5691 1
imp 5873 5710
spec 110 5713 1045
spec 5874 5869 5875
= 1 5847
mulS 561 5
law 5878
refl 5869
law 5880
subst 5877 5869 5713 5879 5881
mp 5872 5876 5882
mp 5856 5871 5883
= 1202 563
imp 5885 89
all 5886
imp 5887 89
= 5862 3476
imp 5889 89
all 5890
imp 5891 89
imp 2910 5892
imp 2009 5893
* 1208 17
+ 5895 1
= 5896 3503
imp 5897 89
all 5898
imp 5899 89
imp 108 5900
imp 2013 5901
all 5902
= 2642 112
imp 5904 89
all 5905
imp 5906 89
* 1402 17
+ 5908 1
= 5909 148
imp 5910 89
all 5911
imp 5912 89
imp 108 5913
imp 5907 5914
all 5915
all 5916
spec 157 561 1045
spec 5917 561 5918
spec 5903 6 5919
spec 5894 1 5920
spec 92 561 1045
mp 5888 5921 5922
mp 186 5923 1045
mp 5852 5884 5924
mp 5819 5846 5925
= 572 572
spec 5813 17 1045
mp 5927 5928 5574
intro 5929
mp 5815 5926 5930
mp 5696 5810 5931
mp 5650 5690 5932
= 572 569
= 5467 1
imp 5935 5665
spec 110 572 1045
spec 5936 569 5937
= 1 5448
refl 569
law 5940
subst 5939 569 364 1045 5941
subst 5935 364 569 5942 1045
mp 5934 5938 5943
mp 5646 5933 5944
mp 5640 5641 5945
intro 5946
imp 204 89
spec 559 1 1045
spec 558 5 5949
mp 5948 5950 1045
mp 186 5947 5951
intro 5952
dne 5953
intro 5954
intro 5955
intro 5956
gen 5957
gen 5958
gen 5959
gen 5960
gen 5961
gen 5962
mp 582 5634 5963
intro 5964
imp 842 89
spec 210 1 1045
spec 209 5 5967
imp 326 318
spec 206 5 1045
spec 5969 1 5970
mp 200 5971 1045
mp 204 5968 5972
imp 2243 121
spec 110 5 1045
spec 5974 1 5975
subst 842 1 5 1045 2832
mp 104 5976 5977
mp 108 1045 5978
intro 5979
mp 5966 5973 5980
intro 5981
gen 5982
gen 5983
mp 560 5965 5984
intro 5985
+ 5 256
= 5987 127
spec 4905 256 1045
* 5 428
+ 17 5990
= 5991 1
= 25 42
spec 15 5 1045
spec 5993 256 5994
subst 5992 257 127 5407 5995
mp 5988 5989 5996
intro 5997
mp 4907 1045 5998
intro 5999
gen 6000
mp 260 5400 6001
intro 6002
dne 6003
intro 6004
gen 6005
gen 6006
gen 6007
gen 6008
mp 557 5986 6009
intro 6010
* 6 364
s 6012
* 6013 1
* 4750 17
s 6015
= 6014 6016
imp 6017 89
all 6018
imp 6019 89
imp 879 6020
all 6021
imp 6022 89
all 6023
imp 204 368
imp 283 6025
all 6026
* 6 512
s 6028
* 6029 1
* 957 17
s 6031
= 6030 6032
imp 6033 89
all 6034
imp 6035 89
imp 423 6036
all 6037
imp 6038 89
all 6039
imp 6040 89
imp 6027 6041
imp 359 6042
spec 442 17 1045
spec 6043 5 6044
mp 493 6045 1045
mp 500 6046 1045
+ 4755 112
= 5 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 5263 6053
imp 6054 89
imp 699 4454
imp 683 6056
all 6057
all 6058
imp 6059 89
imp 6055 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
s 5402
* 427 364
+ 6067 17
* 6066 6068
+ 364 6069
= 6070 462
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 460 6075
imp 6076 89
* 4785 112
s 6078
* 4784 519
+ 6080 127
* 6079 6081
+ 519 6082
= 6083 521
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 518 6088
imp 6089 89
imp 528 6090
imp 511 6091
all 6092
all 6093
imp 6094 89
imp 6077 6095
imp 6096 89
s 247
* 241 127
+ 6099 5
* 6098 6100
+ 127 6101
spec 6063 6102 1045
= 25 427
imp 6104 89
all 6105
imp 6106 89
imp 121 3759
spec 175 5 1045
spec 6108 241 6109
= 128 427
imp 6111 89
all 6112
imp 6113 89
= 113 364
imp 6115 89
all 6116
imp 6117 89
imp 1987 121
imp 6118 6119
= 128 17
imp 6121 89
all 6122
imp 6123 89
imp 108 635
imp 6124 6125
all 6126
spec 125 5 1045
spec 6127 112 6128
spec 6120 241 6129
mp 866 6130 1045
* 51 127
+ 6132 1
= 6133 427
imp 6134 89
all 6135
imp 6136 89
= 128 6132
imp 6138 89
all 6139
imp 6140 89
* 51 364
= 1909 6142
imp 6143 89
all 6144
imp 6145 89
+ 6142 1
= 6147 5
imp 6148 89
all 6149
imp 6150 89
imp 6151 1987
imp 6146 6152
= 1239 17
imp 6154 89
all 6155
imp 6156 89
imp 108 4245
imp 6157 6158
all 6159
* 51 112
spec 125 112 1045
spec 6160 6161 6162
spec 6153 241 6163
= 112 6161
imp 2683 1987
spec 110 112 1045
spec 6166 6161 6167
= 1 6132
spec 56 112 1045
refl 6161
law 6171
subst 6169 6161 112 6170 6172
mp 6165 6168 6173
mp 6141 6164 6174
= 128 127
imp 6176 89
all 6177
imp 6178 89
= 216 222
imp 6180 89
all 6181
imp 6182 89
= 216 561
imp 6184 89
all 6185
imp 6186 89
= 6147 568
imp 6188 89
all 6189
imp 6190 89
imp 1987 6191
imp 6187 6192
= 216 563
imp 6194 89
all 6195
imp 6196 89
* 51 17
+ 6198 1
= 6199 4206
imp 6200 89
all 6201
imp 6202 89
imp 108 6203
imp 6197 6204
all 6205
= 6199 148
imp 6207 89
all 6208
imp 6209 89
imp 108 6210
imp 493 6211
all 6212
all 6213
spec 157 51 1045
spec 6214 168 6215
spec 6206 112 6216
spec 6193 112 6217
spec 220 17 1045
mp 6183 6218 6219
spec 92 112 1045
mp 6179 6220 6221
mp 6137 6175 6222
mp 6114 6131 6223
mp 6107 6110 6224
mp 460 1045 6225
* 1 6100
+ 6227 127
* 6228 242
+ 6229 5
= 6102 6230
spec 6072 6228 1045
s 470
* 6233 6068
+ 364 6234
* 1 6068
+ 6236 364
* 6237 428
+ 6238 17
= 6235 6239
s 5264
* 4749 512
+ 6242 5
* 6241 6243
+ 512 6244
* 1 6243
+ 6246 512
* 6247 4750
+ 6248 5
= 6245 6249
all 6250
s 5287
* 4784 17
+ 6253 5
* 6252 6254
+ 17 6255
* 1 6254
+ 6257 17
* 6258 4785
+ 6259 5
= 6256 6260
all 6261
all 6262
spec 455 241 1045
spec 6263 127 6264
spec 6251 5 6265
spec 6240 1 6266
mp 6231 6232 6267
intro 6268
mp 6074 6226 6269
intro 6270
mp 6077 1045 6271
= 5342 6082
imp 6273 89
all 6274
imp 6275 89
* 759 1
= 6277 5
imp 6278 89
all 6279
imp 6280 89
+ 690 5
= 6282 3159
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 3158 6287
imp 6288 89
imp 6281 6289
imp 3166 6290
+ 6242 112
* 6016 6292
= 169 2193
imp 6294 89
all 6295
imp 6296 89
+ 2198 17
= 723 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
* 2193 1
= 6306 5
imp 6307 89
all 6308
imp 6309 89
+ 723 5
= 6311 6298
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6297 6316
imp 6317 89
imp 6310 6318
imp 6305 6319
all 6320
= 169 793
imp 6322 89
all 6323
imp 6324 89
+ 799 17
= 798 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
* 793 1
= 6334 5
imp 6335 89
all 6336
imp 6337 89
+ 798 5
= 6339 6326
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6325 6344
imp 6345 89
imp 6338 6346
imp 6333 6347
all 6348
all 6349
= 1114 462
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 460 6355
imp 6356 89
+ 1114 5
= 6358 462
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 460 6363
imp 6364 89
imp 474 6365
imp 6357 6366
all 6367
all 6368
all 6369
spec 488 512 1045
spec 6370 364 6371
spec 6350 5 6372
spec 6321 1 6373
spec 6291 6293 6374
mp 528 6375 1045
= 5342 6079
imp 6377 89
all 6378
imp 6379 89
* 925 519
s 6381
* 6382 127
s 6383
= 6277 6384
imp 6385 89
all 6386
imp 6387 89
* 6384 5
= 6277 6389
imp 6390 89
all 6391
imp 6392 89
imp 6388 6393
= 6306 17
imp 6395 89
all 6396
imp 6397 89
= 6306 69
imp 6399 89
all 6400
imp 6401 89
imp 6398 6402
all 6403
spec 303 6013 1045
spec 6404 6016 6405
spec 6394 6292 6406
* 6 519
s 6408
* 6409 1
= 6410 6384
imp 6411 89
all 6412
imp 6413 89
imp 1927 6414
spec 6415 5 1045
mp 511 6416 1045
mp 6380 6407 6417
mp 6276 6376 6418
intro 6419
intro 6420
gen 6421
gen 6422
mp 6094 6272 6423
intro 6424
mp 6097 6103 6425
intro 6426
mp 6065 1045 6427
intro 6428
gen 6429
mp 6024 6047 6430
intro 6431
dne 6432
intro 6433
intro 6434
intro 6435
gen 6436
gen 6437
gen 6438
gen 6439
mp 552 6011 6440
intro 6441
mp 460 1045 1045
intro 6443
intro 6444
mp 468 1045 6445
intro 6446
dne 6447
mp 460 1045 6448
mp 466 1045 1045
intro 6450
intro 6451
mp 468 1045 6452
intro 6453
dne 6454
+ 512 17
= 6456 6048
imp 6457 89
all 6458
imp 6459 89
= 5264 17
imp 6461 89
all 6462
+ 519 112
+ 4790 127
= 6464 6465
imp 6466 89
all 6467
imp 6468 89
* 8 4750
+ 6470 112
= 6456 6471
spec 6467 8 1045
* 18 4785
+ 6474 127
= 4508 6475
* 5 4750
+ 6477 112
refl 512
law 6479
subst 808 512 6478 1045 6480
* 17 4785
+ 6482 127
+ 6483 1
= 6484 6475
* 4785 5
= 1 6486
refl 5264
law 6488
subst 6487 5264 17 1045 6489
subst 891 17 5264 6490 2934
+ 6483 6486
= 6492 1
* 127 364
* 1 6494
* 1 364
* 5 6494
* 5 364
+ 6498 112
+ 6497 6499
+ 5 6500
+ 6496 6501
+ 6495 6502
+ 1 6503
= 1 6475
= 6475 1
+ 6497 6498
+ 5 6507
+ 6496 6508
+ 6495 6509
+ 1 6510
+ 6511 112
* 364 512
* 5 6513
* 5 512
* 17 6513
* 17 512
+ 6516 6517
+ 17 6518
+ 6515 6519
+ 6514 6520
+ 5 6521
+ 6522 127
= 6523 1
+ 6510 112
+ 1 6525
+ 6521 127
+ 5 6527
= 6528 8
= 6527 1
+ 6509 112
+ 6495 6531
+ 6520 127
+ 6514 6533
+ 6514 1
= 6534 6535
= 6533 1
+ 6508 112
+ 6496 6538
+ 6519 127
+ 6515 6540
+ 6515 1
= 6541 6542
= 6540 1
+ 6507 112
+ 5 6545
+ 6518 127
+ 17 6547
= 6548 25
+ 6518 1
+ 6517 1
+ 6516 6551
= 6550 6552
* 512 519
* 112 6554
+ 6555 5
+ 6556 1
+ 6555 8
= 6557 6558
all 6559
spec 23 6497 1045
spec 6560 6498 6561
spec 6553 112 6562
refl 6546
law 6564
subst 6549 6545 6500 6563 6565
+ 6519 1
+ 17 6550
= 6567 6568
+ 112 8
= 159 6570
all 6571
spec 23 5 1045
spec 6572 6507 6573
spec 6569 112 6574
subst 6544 6546 6501 6566 6575
refl 6539
law 6577
subst 6543 6538 6501 6576 6578
+ 6520 1
+ 6515 6567
= 6580 6581
* 17 519
+ 6583 5
+ 6584 1
+ 6583 8
= 6585 6586
all 6587
spec 23 6496 1045
spec 6588 6508 6589
spec 6582 112 6590
subst 6537 6539 6502 6579 6591
refl 6532
law 6593
subst 6536 6531 6502 6592 6594
+ 6521 1
+ 6514 6580
= 6596 6597
* 17 6554
+ 6599 5
+ 6600 1
+ 6599 8
= 6601 6602
all 6603
spec 23 6495 1045
spec 6604 6509 6605
spec 6598 112 6606
subst 6530 6532 6503 6595 6607
refl 6526
law 6609
subst 6529 6525 6503 6608 6610
+ 6522 1
+ 5 6596
= 6612 6613
spec 23 1 1045
spec 22 6510 6615
spec 6614 112 6616
subst 6524 6526 6504 6611 6617
= 6475 5437
= 6474 1
+ 6494 364
+ 51 6621
* 13 6622
+ 5 17
+ 6513 512
+ 51 6625
* 6624 6626
= 6627 1
+ 6495 6496
+ 1 6629
+ 6630 6508
+ 6514 6515
+ 5 6632
+ 6633 6519
= 6634 1
+ 6629 6508
+ 1 6636
+ 6632 6519
+ 5 6638
= 6639 8
+ 6632 1
+ 6514 6542
= 6641 6642
spec 6604 6496 6605
spec 6643 6508 6644
refl 6637
law 6646
subst 6640 6636 6510 6645 6647
+ 6633 1
+ 5 6641
= 6649 6650
spec 22 6629 6615
spec 6651 6508 6652
subst 6635 6637 6511 6648 6653
* 1 6622
* 5 6622
+ 6655 6656
* 5 6626
* 17 6626
+ 6658 6659
= 6660 1
+ 6630 6656
+ 6633 6659
= 6663 6649
= 6659 1
* 5 51
* 5 6621
+ 6666 6667
* 17 51
* 17 6625
+ 6669 6670
= 6671 1
+ 5 6667
+ 17 6670
= 6674 25
+ 6513 1
* 17 6676
+ 6516 70
= 6677 6678
* 112 8
+ 148 292
= 6680 6681
all 6682
spec 74 5 1045
spec 6683 6494 6684
spec 6679 364 6685
refl 6673
law 6687
subst 6675 6667 6507 6686 6688
+ 1 6670
= 6671 6690
spec 53 5 1045
refl 6668
law 6693
subst 6691 6666 5 6692 6694
subst 6672 6673 6508 6689 6695
* 17 216
+ 6669 70
= 6697 6698
spec 6683 51 6684
spec 6699 6621 6700
subst 6665 6668 6508 6696 6701
refl 6662
law 6703
subst 6664 6656 6508 6702 6704
+ 1 6659
= 6660 6706
= 6658 1
* 1 6621
+ 52 6709
* 5 6625
+ 6666 6711
= 6712 1
+ 1 6709
+ 5 6711
= 6715 8
* 5 6676
+ 6514 59
= 6717 6718
spec 74 1 1045
spec 73 6494 6720
spec 6719 364 6721
refl 6714
law 6723
subst 6716 6709 6629 6722 6724
+ 1 6711
= 6712 6726
spec 53 1 1045
refl 6710
law 6729
subst 6727 52 1 6728 6730
subst 6713 6714 6630 6725 6731
* 5 216
+ 6666 59
= 6733 6734
spec 73 51 6720
spec 6735 6621 6736
subst 6708 6710 6630 6732 6737
refl 6657
law 6739
subst 6707 6655 6630 6738 6740
subst 6661 6662 6631 6705 6741
* 6624 1
+ 59 70
= 6743 6744
spec 80 1 1045
spec 79 5 6746
spec 6745 6622 6747
subst 6628 6657 6631 6742 6748
subst 6628 6631 6511 6654 6749
* 13 4750
* 6624 4785
= 6752 6743
= 4785 1
+ 6621 51
+ 6625 51
= 6756 1
+ 51 364
+ 6494 6758
+ 6513 216
+ 51 6676
= 6760 6761
+ 6554 8
+ 6554 1
+ 5 6764
= 6763 6765
all 6766
spec 34 6494 1045
spec 6767 51 6768
spec 6762 364 6769
+ 364 51
+ 6494 6771
+ 512 51
+ 6513 6773
= 6774 6676
+ 1 512
= 1239 6776
spec 15 364 1045
spec 6777 51 6778
refl 6772
law 6780
subst 6775 6771 6758 6779 6781
+ 6625 1
+ 6513 1239
= 6783 6784
+ 6554 5
+ 6786 1
= 6787 6763
all 6788
spec 23 6494 1045
spec 6789 364 6790
spec 6785 51 6791
subst 6757 6772 6759 6782 6792
subst 6757 6759 6622 6770 6793
s 6621
= 1 6756
+ 6621 0
s 6797
+ 6625 0
s 6799
= 6800 193
add0 6621
law 6802
refl 6798
law 6804
subst 6801 6797 6621 6803 6805
addS 6621 0
law 6807
subst 6757 6798 6795 6806 6808
refl 6755
law 6810
subst 6796 6755 6795 6809 6811
= 4785 193
= 4784 1
+ 51 127
* 6815 364
* 6758 512
= 6817 1
+ 364 6494
spec 6777 6494 6778
+ 6142 6494
* 51 512
+ 6822 6513
+ 1 6513
= 6823 6824
spec 56 364 1045
refl 6821
law 6827
subst 6825 6142 364 6826 6828
* 6758 1
* 364 1
+ 55 6831
= 6830 6832
+ 51 5
* 6834 1
+ 55 59
= 6835 6836
all 6837
spec 80 51 1045
spec 6838 127 6839
spec 6833 364 6840
subst 6818 6821 6819 6829 6841
subst 6818 6819 6621 6820 6842
* 1 512
= 4784 6844
= 563 1
+ 127 51
= 1909 5440
spec 15 127 1045
spec 6848 51 6849
= 1 6771
= 6771 1
+ 127 0
s 6853
+ 364 0
s 6855
= 6856 193
add0 127
law 6858
refl 6854
law 6860
subst 6857 6853 127 6859 6861
addS 127 0
law 6863
subst 6852 6854 561 6862 6864
refl 6847
law 6866
subst 6851 6847 561 6865 6867
subst 6846 6847 6815 6850 6868
refl 4749
law 6870
subst 6845 561 6815 6869 6871
subst 6814 6816 6621 6843 6872
refl 4750
law 6874
subst 6813 4749 6621 6873 6875
subst 6754 6795 6755 6812 6876
subst 6754 6755 6622 6794 6877
refl 6751
law 6879
subst 6753 4750 6622 6878 6880
= 6474 4790
spec 5993 1 5994
refl 6470
law 6884
subst 6882 8 13 6883 6885
subst 6620 6751 6623 6881 6886
subst 6620 6623 6511 6750 6887
refl 6471
law 6889
subst 6619 6470 6511 6888 6890
subst 6506 6512 6504 6618 6891
subst 6505 6471 6504 6892 6890
+ 6501 6630
+ 6517 127
+ 6516 6895
+ 17 6896
+ 6897 6633
= 6898 1
+ 6496 6500
+ 6495 6900
+ 1 6901
+ 5 6902
+ 6515 6896
+ 6514 6904
+ 5 6905
+ 17 6906
= 6907 1
+ 5 6901
+ 1 6909
+ 17 6905
+ 5 6911
= 6912 8
= 6911 1
+ 5 6900
+ 6495 6915
+ 17 6904
+ 6514 6917
= 6918 6535
+ 17 6542
+ 6515 25
= 6920 6921
+ 5 113
= 6570 6923
all 6924
spec 34 5 1045
spec 6925 6496 6926
spec 6922 6500 6927
refl 6916
law 6929
subst 6919 6915 6502 6928 6930
+ 17 6535
+ 6514 25
= 6932 6933
spec 6925 6495 6926
spec 6934 6900 6935
subst 6914 6916 6503 6931 6936
refl 6910
law 6938
subst 6913 6909 6503 6937 6939
spec 6925 1 6926
spec 32 6901 6941
subst 6908 6910 6504 6940 6942
+ 6500 6630
+ 5 6944
+ 6896 6633
+ 17 6946
= 6947 25
= 6946 1
+ 6496 6499
+ 6495 6950
+ 1 6951
+ 6497 6952
+ 6515 6895
+ 6514 6954
+ 5 6955
+ 6516 6956
= 6957 1
+ 6497 6951
+ 1 6959
+ 6516 6955
+ 5 6961
= 6962 8
= 6961 1
+ 6497 6950
+ 6495 6965
+ 6516 6954
+ 6514 6967
= 6968 6535
+ 6516 6542
+ 6516 1
+ 6515 6971
= 6970 6972
+ 6555 1
+ 5 6974
= 6558 6975
all 6976
spec 34 6497 1045
spec 6977 6496 6978
spec 6973 6499 6979
refl 6966
law 6981
subst 6969 6965 6900 6980 6982
+ 6516 6535
+ 6514 6971
= 6984 6985
spec 6977 6495 6978
spec 6986 6950 6987
subst 6964 6966 6901 6983 6988
refl 6960
law 6990
subst 6963 6959 6901 6989 6991
+ 6516 8
+ 5 6971
= 6993 6994
spec 6977 1 6978
spec 6995 6951 6996
subst 6958 6960 6902 6992 6997
+ 6499 6630
+ 6497 6999
+ 6895 6633
+ 6516 7001
= 7002 6971
= 7001 1
+ 6496 112
+ 6495 7005
+ 1 7006
+ 6498 7007
+ 6515 127
+ 6514 7009
+ 5 7010
+ 6517 7011
= 7012 1
+ 6498 7006
+ 1 7014
+ 6517 7010
+ 5 7016
= 7017 8
= 7016 1
+ 6498 7005
+ 6495 7020
+ 6517 7009
+ 6514 7022
= 7023 6535
+ 6517 6542
+ 6515 6551
= 7025 7026
* 112 519
+ 7028 8
+ 7028 1
+ 5 7030
= 7029 7031
all 7032
spec 34 6498 1045
spec 7033 6496 7034
spec 7027 112 7035
refl 7021
law 7037
subst 7024 7020 6950 7036 7038
+ 6517 6535
+ 6514 6551
= 7040 7041
spec 7033 6495 7034
spec 7042 7005 7043
subst 7019 7021 6951 7039 7044
refl 7015
law 7046
subst 7018 7014 6951 7045 7047
+ 6517 8
+ 5 6551
= 7049 7050
spec 7033 1 7034
spec 7051 7006 7052
subst 7013 7015 6952 7048 7053
+ 112 6630
+ 6498 7055
+ 127 6633
+ 6517 7057
= 7058 6551
= 7057 1
+ 112 6629
+ 1 7061
+ 127 6632
+ 5 7063
= 7064 8
= 7063 1
+ 112 6496
+ 6495 7067
+ 127 6515
+ 6514 7069
= 7070 6535
= 128 5437
spec 15 112 1045
spec 7072 6496 7073
refl 7068
law 7075
subst 7071 7067 7005 7074 7076
+ 127 6535
+ 6514 128
= 7078 7079
+ 364 8
+ 5 1909
= 7081 7082
all 7083
spec 34 112 1045
spec 7084 6495 7085
spec 7080 6496 7086
subst 7066 7068 7006 7077 7087
refl 7062
law 7089
subst 7065 7061 7006 7088 7090
+ 127 8
+ 5 128
= 7092 7093
spec 7084 1 7085
spec 7094 6629 7095
subst 7060 7062 7007 7091 7096
refl 7056
law 7098
subst 7059 7055 7007 7097 7099
+ 6895 1
+ 6517 128
= 7101 7102
+ 7028 5
+ 7104 1
= 7105 7029
all 7106
spec 23 6498 1045
spec 7107 112 7108
spec 7103 6630 7109
subst 7004 7056 7008 7100 7110
subst 7004 7008 6952 7054 7111
refl 7000
law 7113
subst 7003 6999 6952 7112 7114
+ 6896 1
+ 6516 7101
= 7116 7117
spec 6560 6499 6561
spec 7118 6630 7119
subst 6949 7000 6953 7115 7120
subst 6949 6953 6902 6998 7121
refl 6945
law 7123
subst 6948 6944 6902 7122 7124
+ 6897 1
+ 17 7116
= 7126 7127
spec 6572 6500 6573
spec 7128 6630 7129
subst 6899 6945 6903 7125 7130
subst 6899 6903 6504 6943 7131
+ 6501 5264
+ 6897 6486
= 7134 7126
= 6486 1
* 6622 1
* 6626 5
= 7138 1
* 6621 1
+ 55 7140
* 51 5
* 6625 5
+ 7142 7143
= 7144 1
+ 1 7140
+ 5 7143
= 7147 8
= 7143 1
* 6494 1
+ 7150 6831
* 6513 5
* 512 5
+ 7152 7153
= 7154 1
+ 6495 6831
+ 6514 7153
= 7157 6535
* 512 1
= 7159 6844
spec 66 364 1045
spec 7160 1 7161
refl 7156
law 7163
subst 7158 6831 6496 7162 7164
+ 1 7153
= 7154 7166
= 7152 1
* 127 6496
* 364 6515
= 7170 1
* 1 127
* 7172 364
* 6498 1
* 5 6831
= 7174 7175
spec 86 1 1045
spec 85 127 7177
spec 7176 364 7178
* 127 1
* 7180 364
* 364 5
* 7182 512
= 7183 6844
= 6831 6496
spec 66 127 1045
spec 7185 1 7186
refl 7181
law 7188
subst 7184 7180 7172 7187 7189
= 1 7183
* 7182 1
* 364 59
= 7192 7193
* 7153 1
* 512 59
= 7195 7196
all 7197
spec 86 127 1045
spec 7198 1 7199
spec 7194 364 7200
subst 7191 7181 7169 7201 7189
subst 7171 7181 7173 7190 7202
subst 7171 7173 6495 7179 7203
* 127 6831
* 364 7153
= 7206 6831
refl 7205
law 7208
subst 7207 6831 6496 7162 7209
* 6513 1
* 364 7159
= 7211 7212
spec 7198 364 7199
spec 7213 1 7214
subst 7168 7205 7169 7210 7215
subst 7168 7169 6495 7204 7216
refl 7151
law 7218
subst 7167 7150 6495 7217 7219
subst 7155 7156 6629 7165 7220
* 6625 1
+ 7211 7159
= 7222 7223
* 6786 1
* 6554 1
+ 7226 59
= 7225 7227
all 7228
spec 80 6494 1045
spec 7229 364 7230
spec 7224 1 7231
subst 7149 7151 6629 7221 7232
refl 7146
law 7234
subst 7148 7140 6629 7233 7235
+ 1 7143
= 7144 7237
spec 56 1 1045
refl 7141
law 7240
subst 7238 55 1 7239 7241
subst 7145 7146 6630 7236 7242
* 6626 1
+ 55 7222
= 7244 7245
spec 6838 6621 6839
spec 7246 1 7247
subst 7139 7141 6630 7243 7248
= 6486 64
subst 7250 4750 6622 6878 6489
subst 7136 7137 6630 7249 7251
refl 7133
law 7253
subst 7135 5264 6630 7252 7254
+ 1 6486
= 6492 7256
= 6483 1
= 6483 5437
= 6482 1
= 6482 70
refl 6477
law 7262
subst 7261 4750 6622 6878 7263
subst 7260 6656 6508 6702 7264
refl 6478
law 7266
subst 7259 6477 6508 7265 7267
subst 7258 6538 6501 6576 7268
+ 6478 5264
refl 7270
law 7271
subst 7257 6478 6501 7269 7272
subst 6493 7133 6894 7255 7273
subst 6493 6894 6504 7132 7274
subst 6493 6504 6471 6893 7275
subst 6485 5264 17 6491 7276
subst 6476 6478 512 6481 7277
mp 6472 6473 7278
intro 7279
mp 6469 1045 7280
intro 7281
gen 7282
mp 6463 1045 7283
intro 7284
dne 7285
mp 6460 1045 7286
intro 7287
gen 7288
mp 465 6455 7289
intro 7290
dne 7291
mp 479 6449 7292
intro 7293
intro 7294
intro 7295
gen 7296
gen 7297
gen 7298
gen 7299
gen 7300
mp 489 6442 7301
intro 7302
* 127 112
+ 7304 17
* 666 7305
+ 112 7306
= 7307 1
* 5 112
* 1 7309
* 17 112
* 1 7311
* 112 112
* 17 7313
* 1 7314
+ 17 7311
+ 5 7316
+ 7315 7317
+ 7312 7318
+ 7310 7319
+ 64 7320
* 5 7305
+ 7322 112
* 7323 561
+ 7324 17
= 1 7325
= 7325 1
+ 7315 7316
+ 7312 7328
+ 7310 7329
+ 64 7330
+ 7331 5
* 5 17
* 17 127
* 5 7334
* 112 127
* 5 7336
* 127 127
* 112 7338
* 5 7339
+ 112 7336
+ 7340 7341
+ 7337 7342
+ 7335 7343
+ 7333 7344
+ 7345 17
= 7346 1
+ 7330 5
+ 64 7348
+ 7344 17
+ 7333 7350
+ 7333 1
= 7351 7352
= 7350 1
+ 7329 5
+ 7310 7355
+ 7343 17
+ 7335 7357
+ 7335 1
= 7358 7359
= 7357 1
+ 7328 5
+ 7312 7362
+ 7342 17
+ 7337 7364
+ 7337 1
= 7365 7366
= 7364 1
+ 7316 5
+ 7315 7369
+ 7341 17
+ 7340 7371
+ 7340 1
= 7372 7373
= 7371 1
+ 5 7311
+ 17 7376
+ 112 25
+ 17 113
= 7378 7379
all 7094
spec 34 17 1045
spec 7381 5 7382
spec 7380 7311 7383
+ 7311 5
+ 17 7385
+ 7336 17
+ 112 7387
= 7388 113
+ 7336 1
+ 1 7336
= 7390 7391
spec 15 7311 1045
spec 7392 5 7393
refl 7386
law 7395
subst 7389 7385 7376 7394 7396
+ 7341 1
+ 112 7390
= 7398 7399
+ 4313 1
= 7401 7092
all 7402
spec 23 17 1045
spec 7403 7311 7404
spec 7400 5 7405
subst 7375 7386 7377 7397 7406
subst 7375 7377 7317 7384 7407
refl 7370
law 7409
subst 7374 7369 7317 7408 7410
+ 7342 1
+ 7340 7398
= 7412 7413
* 364 364
* 127 7415
* 17 7416
+ 7417 5
+ 7418 1
+ 7417 8
= 7419 7420
all 7421
spec 23 7315 1045
spec 7422 7316 7423
spec 7414 5 7424
subst 7368 7370 7318 7411 7425
refl 7363
law 7427
subst 7367 7362 7318 7426 7428
+ 7343 1
+ 7337 7412
= 7430 7431
* 17 6494
+ 7433 5
+ 7434 1
+ 7433 8
= 7435 7436
all 7437
spec 23 7312 1045
spec 7438 7328 7439
spec 7432 5 7440
subst 7361 7363 7319 7429 7441
refl 7356
law 7443
subst 7360 7355 7319 7442 7444
+ 7344 1
+ 7335 7430
= 7446 7447
* 112 364
* 17 7449
+ 7450 5
+ 7451 1
+ 7450 8
= 7452 7453
all 7454
spec 23 7310 1045
spec 7455 7329 7456
spec 7448 5 7457
subst 7354 7356 7320 7445 7458
refl 7349
law 7460
subst 7353 7348 7320 7459 7461
+ 7345 1
+ 7333 7446
= 7463 7464
+ 7385 1
+ 7311 8
= 7466 7467
all 7468
spec 23 64 1045
spec 7469 7330 7470
spec 7465 5 7471
subst 7347 7349 7321 7462 7472
= 7325 42
= 7324 1
+ 7312 17
+ 64 7476
+ 51 112
* 7477 7478
+ 7337 112
+ 7333 7480
* 7481 6815
= 7482 1
+ 64 7310
+ 7484 7329
+ 7333 7335
+ 7486 1
+ 7333 7359
= 7487 7488
spec 7469 7310 7470
spec 7489 7329 7490
* 64 7478
* 7476 7478
+ 7492 7493
* 7333 6815
* 7480 6815
+ 7495 7496
= 7497 1
+ 7484 7493
+ 7486 7496
= 7500 7487
= 7496 1
+ 7312 7315
+ 7503 7316
+ 7337 7340
+ 7505 1
+ 7337 7373
= 7506 7507
spec 7438 7315 7439
spec 7508 7316 7509
* 7312 7478
* 17 7478
+ 7511 7512
* 7337 6815
* 112 6815
+ 7514 7515
= 7516 1
+ 7503 7512
+ 7505 7515
= 7519 7506
= 7515 1
+ 6669 7311
* 112 51
+ 7523 7336
= 7524 7391
spec 53 17 1045
refl 7522
law 7527
subst 7525 6669 17 7526 7528
* 112 216
+ 7523 292
= 7530 7531
* 127 8
* 127 5
+ 7534 7180
= 7533 7535
all 7536
spec 74 17 1045
spec 7537 51 7538
spec 7532 112 7539
subst 7521 7522 7316 7529 7540
refl 7518
law 7542
subst 7520 7512 7316 7541 7543
+ 1 7515
= 7516 7545
= 7514 1
* 7312 51
* 7312 112
+ 7548 7549
* 7337 51
* 7337 127
+ 7551 7552
= 7553 1
+ 7312 7549
+ 7337 7552
= 7556 7366
= 7552 1
* 7311 112
* 1 7559
* 7336 127
* 5 7561
= 7562 59
* 7336 1
* 112 7180
= 7564 7565
* 7534 1
* 127 59
= 7567 7568
all 7569
spec 86 17 1045
spec 7570 112 7571
spec 7566 112 7572
refl 7560
law 7574
subst 7563 7559 7314 7573 7575
* 7337 1
* 5 7564
= 7577 7578
spec 85 7311 7177
spec 7579 112 7580
subst 7558 7560 7315 7576 7581
refl 7555
law 7583
subst 7557 7549 7315 7582 7584
+ 1 7552
= 7553 7586
spec 53 7312 1045
refl 7550
law 7589
subst 7587 7548 7312 7588 7590
subst 7554 7555 7503 7585 7591
* 7337 216
+ 7551 7577
= 7593 7594
* 7433 8
* 7433 5
* 7433 1
+ 7597 7598
= 7596 7599
all 7600
spec 74 7312 1045
spec 7601 51 7602
spec 7595 112 7603
subst 7547 7550 7503 7592 7604
refl 7513
law 7606
subst 7546 7511 7503 7605 7607
subst 7517 7518 7504 7544 7608
* 7480 1
+ 7577 292
= 7610 7611
* 7434 1
+ 7598 59
= 7613 7614
all 7615
spec 80 7312 1045
spec 7616 17 7617
spec 7612 7478 7618
subst 7502 7513 7504 7609 7619
subst 7502 7504 7329 7510 7620
refl 7499
law 7622
subst 7501 7493 7329 7621 7623
+ 1 7496
= 7497 7625
= 7495 1
* 64 51
* 64 112
+ 7628 7629
* 7333 51
* 7333 127
+ 7631 7632
= 7633 1
+ 64 7629
+ 7333 7632
= 7636 7352
* 7333 1
* 5 70
= 7638 7639
spec 85 5 7177
spec 7640 112 7641
refl 7635
law 7643
subst 7637 7629 7310 7642 7644
+ 1 7632
= 7633 7646
spec 53 64 1045
refl 7630
law 7649
subst 7647 7628 64 7648 7650
subst 7634 7635 7484 7645 7651
* 7333 216
+ 7631 7638
= 7653 7654
* 7311 8
* 7311 5
* 7311 1
+ 7657 7658
= 7656 7659
all 7660
spec 74 64 1045
spec 7661 51 7662
spec 7655 112 7663
subst 7627 7630 7484 7652 7664
refl 7494
law 7666
subst 7626 7492 7484 7665 7667
subst 7498 7499 7485 7624 7668
* 7481 1
+ 7638 7610
= 7670 7671
* 7385 1
+ 7658 59
= 7673 7674
all 7675
spec 80 64 1045
spec 7676 7476 7677
spec 7672 7478 7678
subst 7483 7494 7485 7669 7679
subst 7483 7485 7331 7491 7680
* 7477 222
* 7481 561
= 7683 7670
= 561 1
+ 112 51
spec 7072 51 7073
= 1 6847
= 6847 1
+ 112 0
s 7690
= 6854 193
add0 112
law 7693
refl 7691
law 7695
subst 7692 7690 112 7694 7696
addS 112 0
law 7698
subst 7689 7691 222 7697 7699
refl 7686
law 7701
subst 7688 7686 222 7700 7702
subst 7685 7686 7478 7687 7703
refl 7682
law 7705
subst 7684 222 7478 7704 7706
* 1 561
= 7324 7708
= 7323 1
+ 64 7312
+ 7711 17
+ 7333 7337
+ 7713 1
+ 7333 7366
= 7714 7715
spec 7469 7312 7470
spec 7716 17 7717
= 7323 4508
= 7322 1
* 1 7376
* 5 25
+ 7333 59
= 7722 7723
spec 73 5 6720
spec 7724 7311 7725
= 7322 59
= 7305 1
= 7305 42
= 7180 7172
spec 66 112 1045
spec 7730 17 7731
refl 445
law 7733
subst 7729 348 7311 7732 7734
subst 7728 7385 7376 7394 7735
refl 448
law 7737
subst 7727 445 7376 7736 7738
subst 7720 7721 7711 7726 7739
refl 449
law 7741
subst 7719 448 7711 7740 7742
subst 7710 7712 7477 7718 7743
refl 450
law 7745
subst 7709 449 7477 7744 7746
subst 7475 7682 7479 7707 7747
subst 7475 7479 7331 7681 7748
refl 451
law 7750
subst 7474 450 7331 7749 7751
subst 7327 7332 7321 7473 7752
subst 7326 451 7321 7753 7751
+ 7315 7376
+ 7312 7755
+ 7310 7756
+ 64 7757
+ 17 7758
+ 17 7336
+ 7340 7760
+ 7337 7761
+ 7335 7762
+ 7333 7763
+ 112 7764
= 7765 1
+ 17 7757
+ 64 7767
+ 112 7763
+ 7333 7769
= 7770 7352
= 7769 1
+ 17 7756
+ 7310 7773
+ 112 7762
+ 7335 7775
= 7776 7359
= 7775 1
+ 17 7755
+ 7312 7779
+ 112 7761
+ 7337 7781
= 7782 7366
= 7781 1
+ 7315 7377
+ 112 7760
+ 7340 7786
= 7787 7373
refl 7785
law 7789
subst 7788 7377 7317 7384 7790
+ 112 7373
+ 7340 113
= 7792 7793
spec 7381 7315 7382
spec 7794 7376 7795
subst 7784 7785 7318 7791 7796
refl 7780
law 7798
subst 7783 7779 7318 7797 7799
+ 112 7366
+ 7337 113
= 7801 7802
spec 7381 7312 7382
spec 7803 7755 7804
subst 7778 7780 7319 7800 7805
refl 7774
law 7807
subst 7777 7773 7319 7806 7808
+ 112 7359
+ 7335 113
= 7810 7811
spec 7381 7310 7382
spec 7812 7756 7813
subst 7772 7774 7320 7809 7814
refl 7768
law 7816
subst 7771 7767 7320 7815 7817
+ 112 7352
+ 7333 113
= 7819 7820
spec 7381 64 7382
spec 7821 7757 7822
subst 7766 7768 7321 7818 7823
= 7307 113
= 7306 1
* 1 112
+ 1 7827
+ 51 7828
* 7829 7376
* 5 127
+ 5 7831
+ 51 7832
* 7833 7760
= 7834 1
+ 7310 7503
+ 64 7836
+ 7376 7837
+ 7335 7505
+ 7333 7839
+ 7760 7840
= 7841 1
+ 7315 7311
+ 7312 7843
+ 7310 7844
+ 64 7845
+ 5 7846
+ 7340 7336
+ 7337 7848
+ 7335 7849
+ 7333 7850
+ 17 7851
= 7852 1
+ 5 7845
+ 64 7854
+ 17 7850
+ 7333 7856
= 7857 7352
= 7856 1
+ 5 7844
+ 7310 7860
+ 17 7849
+ 7335 7862
= 7863 7359
= 7862 1
+ 5 7843
+ 7312 7866
+ 17 7848
+ 7337 7868
= 7869 7366
+ 17 7373
+ 7340 25
= 7871 7872
spec 6925 7315 6926
spec 7873 7311 7874
refl 7867
law 7876
subst 7870 7866 7755 7875 7877
+ 17 7366
+ 7337 25
= 7879 7880
spec 6925 7312 6926
spec 7881 7843 7882
subst 7865 7867 7756 7878 7883
refl 7861
law 7885
subst 7864 7860 7756 7884 7886
+ 17 7359
+ 7335 25
= 7888 7889
spec 6925 7310 6926
spec 7890 7844 7891
subst 7859 7861 7757 7887 7892
refl 7855
law 7894
subst 7858 7854 7757 7893 7895
+ 17 7352
+ 7333 25
= 7897 7898
spec 6925 64 6926
spec 7899 7845 7900
subst 7853 7855 7758 7896 7901
+ 7311 7837
+ 5 7903
+ 7336 7840
+ 17 7905
= 7906 25
= 7905 1
+ 7311 7836
+ 64 7909
+ 7336 7839
+ 7333 7911
= 7912 7352
= 7911 1
+ 7311 7503
+ 7310 7915
+ 7336 7505
+ 7335 7917
= 7918 7359
= 7917 1
+ 7311 7315
+ 7312 7921
+ 7336 7340
+ 7337 7923
= 7924 7366
spec 7392 7315 7393
refl 7922
law 7927
subst 7925 7921 7843 7926 7928
+ 7336 7366
+ 7337 7390
= 7930 7931
+ 6494 8
+ 6494 1
+ 5 7934
= 7933 7935
all 7936
spec 34 7311 1045
spec 7937 7312 7938
spec 7932 7315 7939
subst 7920 7922 7844 7929 7940
refl 7916
law 7942
subst 7919 7915 7844 7941 7943
+ 7336 7359
+ 7335 7390
= 7945 7946
spec 7937 7310 7938
spec 7947 7503 7948
subst 7914 7916 7845 7944 7949
refl 7910
law 7951
subst 7913 7909 7845 7950 7952
+ 7336 7352
+ 7333 7390
= 7954 7955
spec 7937 64 7938
spec 7956 7836 7957
subst 7908 7910 7846 7953 7958
refl 7904
law 7960
subst 7907 7903 7846 7959 7961
+ 7760 1
+ 17 7390
= 7963 7964
spec 6572 7311 6573
spec 7965 7837 7966
subst 7842 7904 7847 7962 7967
subst 7842 7847 7758 7902 7968
* 51 7376
* 7828 7376
+ 7970 7971
* 51 7760
* 7832 7760
+ 7973 7974
= 7975 1
+ 7376 7971
+ 7760 7974
= 7978 7963
= 7974 1
+ 7310 7315
+ 7711 7981
+ 7335 7340
+ 7713 7983
= 7984 1
+ 7312 7981
+ 64 7986
+ 7337 7983
+ 7333 7988
= 7989 7352
+ 7337 7359
+ 7335 7366
= 7991 7992
+ 7433 1
+ 5 7994
= 7436 7995
all 7996
spec 34 7312 1045
spec 7997 7310 7998
spec 7993 7315 7999
refl 7987
law 8001
subst 7990 7986 7836 8000 8002
spec 7716 7981 7717
subst 7985 7987 7837 8003 8004
* 7827 7376
+ 7721 8006
* 5 7760
* 7831 7760
+ 8008 8009
= 8010 1
+ 7711 8006
+ 7713 8009
= 8013 7714
= 8009 1
* 7827 5
* 7827 7311
+ 8016 8017
* 7831 17
* 7831 7336
+ 8019 8020
= 8021 1
+ 7310 8017
+ 7335 8020
= 8024 7359
= 8020 1
* 112 7311
* 1 8027
* 127 7336
* 5 8029
= 8030 59
= 8029 1
* 348 112
* 7304 127
= 8034 7172
refl 8033
law 8036
subst 8035 348 7311 7732 8037
= 1 8034
* 7304 1
* 127 292
= 8040 8041
all 7194
spec 86 112 1045
spec 8043 17 8044
spec 8042 112 8045
subst 8039 8033 8027 8046 8037
subst 8032 8033 7559 8038 8047
subst 8032 7559 7314 7573 8048
refl 8028
law 8050
subst 8031 8027 7314 8049 8051
* 7831 1
* 5 7180
= 8053 8054
spec 85 112 7177
spec 8055 7311 8056
subst 8026 8028 7315 8052 8057
refl 8023
law 8059
subst 8025 8017 7315 8058 8060
+ 1 8020
= 8021 8062
= 8019 1
* 1 148
* 5 146
= 8066 59
spec 7730 5 7731
refl 8065
law 8069
subst 8067 148 7309 8068 8070
spec 8055 5 8056
subst 8064 8065 7310 8071 8072
refl 8018
law 8074
subst 8063 8016 7310 8073 8075
subst 8022 8023 7981 8061 8076
* 7831 25
+ 8019 8053
= 8078 8079
* 17 364
* 8081 8
* 8081 5
* 8081 1
+ 8083 8084
= 8082 8085
all 8086
spec 74 7827 1045
spec 8087 5 8088
spec 8080 7311 8089
subst 8015 8018 7981 8077 8090
refl 8012
law 8092
subst 8014 8006 7981 8091 8093
+ 1 8009
= 8010 8095
refl 8007
law 8097
subst 8096 7721 7711 7726 8098
subst 8011 8012 7982 8094 8099
* 7832 1
+ 59 8053
= 8101 8102
spec 79 7827 6746
spec 8103 7376 8104
subst 7980 8007 7982 8100 8105
subst 7980 7982 7837 8005 8106
refl 7977
law 8108
subst 7979 7971 7837 8107 8109
+ 1 7974
= 7975 8111
= 7973 1
* 51 7311
+ 7142 8114
* 51 7336
+ 6198 8116
= 8117 1
+ 5 8114
+ 17 8116
= 8120 25
spec 56 7311 1045
refl 8119
law 8123
subst 8121 8114 7311 8122 8124
+ 1 8116
= 8117 8126
spec 56 5 1045
refl 8115
law 8129
subst 8127 7142 5 8128 8130
subst 8118 8119 7376 8125 8131
* 51 25
+ 6198 55
= 8133 8134
* 51 8
+ 7142 55
= 8136 8137
all 8138
spec 74 51 1045
spec 8139 5 8140
spec 8135 7311 8141
subst 8113 8115 7376 8132 8142
refl 7972
law 8144
subst 8112 7970 7376 8143 8145
subst 7976 7977 7838 8110 8146
* 7833 1
+ 55 8101
= 8148 8149
spec 6838 7828 6839
spec 8150 7376 8151
subst 7835 7972 7838 8147 8152
subst 7835 7838 7758 7969 8153
* 7829 445
* 7833 7305
= 8156 8148
refl 8155
law 8158
subst 8157 445 7376 7736 8159
* 1 7305
= 7306 8161
= 666 1
+ 7828 51
+ 7832 51
= 8165 1
+ 51 7827
+ 1 8167
+ 5 216
+ 51 8
= 8169 8170
spec 34 1 1045
spec 33 51 8172
spec 8171 7827 8173
+ 7827 51
+ 1 8175
+ 7831 51
+ 5 8177
= 8178 8
+ 7831 1
+ 1 7831
= 8180 8181
spec 15 7827 1045
spec 8182 51 8183
refl 8176
law 8185
subst 8179 8175 8167 8184 8186
+ 7832 1
+ 5 8180
= 8188 8189
spec 22 7827 6615
spec 8190 51 8191
subst 8166 8176 8168 8187 8192
subst 8166 8168 7829 8174 8193
s 7828
= 1 8165
+ 7828 0
s 8197
+ 7832 0
s 8199
= 8200 193
add0 7828
law 8202
refl 8198
law 8204
subst 8201 8197 7828 8203 8205
addS 7828 0
law 8207
subst 8166 8198 8195 8206 8208
refl 8164
law 8210
subst 8196 8164 8195 8209 8211
= 666 193
= 568 1
* 7478 1
* 6815 5
= 8216 1
+ 55 292
+ 7142 7534
= 8219 1
+ 1 292
+ 5 7534
= 8222 8
spec 7730 1 7731
refl 8221
law 8225
subst 8223 292 7827 8224 8226
+ 1 7534
= 8219 8228
refl 8218
law 8230
subst 8229 55 1 7239 8231
subst 8220 8221 7828 8227 8232
* 6815 1
+ 55 7180
= 8234 8235
spec 6838 112 6839
spec 8236 1 8237
subst 8217 8218 7828 8233 8238
= 568 64
refl 227
law 8241
subst 8240 222 7478 7704 8242
subst 8214 8215 7828 8239 8243
refl 444
law 8245
subst 8213 227 7828 8244 8246
subst 8163 8195 8164 8212 8247
subst 8163 8164 7829 8194 8248
refl 446
law 8250
subst 8162 444 7829 8249 8251
subst 7826 8155 7830 8160 8252
subst 7826 7830 7758 8154 8253
refl 447
law 8255
subst 7825 446 7758 8254 8256
subst 7308 7759 7321 7824 8257
subst 7308 7321 451 7754 8258
gen 8259
gen 8260
gen 8261
gen 8262
mp 456 7303 8263
intro 8264
imp 423 6020
all 8266
imp 8267 89
all 8268
imp 8269 89
imp 204 8270
all 8271
spec 8271 1 1045
spec 92 1 1045
mp 92 8273 8274
intro 8275
imp 226 6020
all 8277
imp 8278 89
all 8279
imp 8280 89
imp 379 8281
imp 8271 8282
all 8283
imp 3264 434
all 8285
imp 8286 89
all 8287
imp 8288 89
imp 97 8289
ind 8271
* 6 112
s 8292
* 8293 1
* 242 0
s 8295
= 8294 8296
imp 8297 89
all 8298
imp 8299 89
imp 3264 8300
all 8301
spec 8287 0 1045
spec 181 1 1045
imp 97 186
imp 3278 8305
spec 3381 0 3382
spec 8306 1 8307
mp 3264 8308 1045
spec 97 1 1045
mp 97 8309 8310
mp 180 8304 8311
intro 8312
dne 8313
intro 8314
gen 8315
mp 8302 8303 8316
intro 8317
intro 8318
mp 8290 8291 8319
spec 5223 5 5224
mp 102 8321 5226
mp 379 8322 1045
mp 204 1045 8323
* 4785 17
s 8325
= 6030 8326
imp 8327 89
all 8328
imp 8329 89
imp 920 8330
all 8331
imp 8332 89
all 8333
imp 8334 89
* 384 5
= 8336 6241
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
= 113 112
imp 8343 89
all 8344
imp 8345 89
* 514 5
= 8347 6252
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 879 8354
imp 6179 8355
imp 4783 8356
imp 4776 8357
imp 4395 4833
imp 283 8359
all 8360
* 685 5
s 6277
= 8362 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 379 8370
imp 4907 8371
imp 8361 8372
imp 4829 8373
all 8374
= 216 519
imp 8376 89
all 8377
imp 8378 89
= 59 690
imp 8380 89
all 8381
imp 8382 89
imp 363 8383
imp 283 8384
all 8385
* 718 5
* 1077 1
s 8388
= 8387 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 379 8396
imp 375 8397
imp 8386 8398
imp 8379 8399
all 8400
all 8401
spec 400 112 1045
spec 8402 17 8403
spec 8375 17 8404
spec 8358 5 8405
mp 359 8406 1045
mp 371 8407 1045
spec 92 17 1045
mp 8346 8408 8409
mp 740 8410 1045
* 6382 17
s 8412
= 6410 8413
imp 8414 89
all 8415
imp 8416 89
imp 2052 8417
all 8418
imp 8419 89
all 8420
imp 8421 89
* 5026 1
* 5054 17
s 8424
= 8423 8425
imp 8426 89
all 8427
imp 8428 89
imp 2032 8429
all 8430
imp 8431 89
all 8432
imp 8433 89
* 127 8413
+ 8435 17
* 6382 8436
s 8437
= 6410 8438
imp 8439 89
all 8440
imp 8441 89
imp 2052 8442
all 8443
* 17 6241
+ 8445 1
spec 8432 8446 1045
* 718 1
= 8448 5
imp 8449 89
all 8450
imp 8451 89
s 6486
* 6079 8453
* 112 8453
+ 8455 5
* 4785 8456
s 8457
= 1 8438
* 6382 1
s 8460
* 127 8461
+ 8462 1
* 6382 8463
s 8464
* 6384 8461
= 8465 8466
* 5054 1
s 8468
* 5 8469
+ 8470 1
* 5054 8471
s 8472
* 5054 5
s 8474
* 8475 8469
= 8473 8476
all 8477
spec 411 4785 1045
spec 8478 112 8479
spec 8467 5 8480
refl 8458
law 8482
subst 8459 8458 8454 8481 8483
* 6384 8413
= 6410 8485
imp 8486 89
all 8487
imp 8488 89
* 5054 364
s 8490
= 8448 8491
imp 8492 89
all 8493
imp 8494 89
* 8491 5
= 8448 8496
imp 8497 89
all 8498
imp 8499 89
imp 8495 8500
= 6334 17
imp 8502 89
all 8503
imp 8504 89
= 6334 69
imp 8506 89
all 8507
imp 8508 89
imp 8505 8509
all 8510
* 193 512
s 8512
spec 303 8513 1045
spec 8511 6079 8514
spec 8501 8453 8515
= 8423 8491
imp 8517 89
all 8518
imp 8519 89
imp 1927 8520
spec 8521 1 1045
spec 209 127 5967
mp 2052 2054 1045
mp 1904 8523 8524
mp 973 8525 1045
mp 2897 8522 8526
mp 6414 8516 8527
mp 8489 1045 8528
intro 8529
* 5054 112
s 8531
* 8491 8532
= 8423 8533
imp 8534 89
all 8535
imp 8536 89
subst 842 1 127 1045 2832
* 925 690
s 8539
* 8540 1
= 8541 5
imp 8542 89
all 8543
imp 8544 89
* 8453 6079
= 1 8485
* 6384 1
* 1 6384
= 8548 8549
spec 66 6079 1045
spec 8550 8453 8551
refl 8454
law 8553
subst 8547 8454 8546 8552 8554
* 4077 1
= 8556 8413
imp 8557 89
all 8558
imp 8559 89
= 8541 8532
imp 8561 89
all 8562
imp 8563 89
* 8532 5
= 8541 8565
imp 8566 89
all 8567
imp 8568 89
imp 8564 8569
* 1208 723
s 8571
* 8572 1
= 8573 17
imp 8574 89
all 8575
imp 8576 89
= 8573 69
imp 8578 89
all 8579
imp 8580 89
imp 8577 8581
all 8582
spec 303 4048 1045
spec 8583 8453 8584
spec 8570 6079 8585
* 4048 17
= 8587 8453
spec 8558 17 1045
mp 8588 8589 1045
intro 8590
mp 8560 8586 8591
subst 8545 8546 8454 8555 8592
subst 8537 127 1 8538 8593
mp 8489 1045 8594
intro 8595
mp 973 8530 8596
intro 8597
dne 8598
subst 8452 8454 8458 8484 8599
intro 8600
gen 8601
mp 8444 8447 8602
intro 8603
mp 8434 1045 8604
intro 8605
gen 8606
mp 8339 1045 8607
intro 8608
dne 8609
mp 8422 1045 8610
intro 8611
gen 8612
mp 8342 8411 8613
intro 8614
dne 8615
mp 8335 1045 8616
intro 8617
gen 8618
mp 8269 8324 8619
intro 8620
dne 8621
intro 8622
intro 8623
gen 8624
mp 8284 8320 8625
mp 8272 8276 8626
intro 8627
intro 8628
gen 8629
gen 8630
mp 443 8265 8631
intro 8632
s 148
* 17 8634
+ 8635 5
* 112 8636
s 8637
= 8638 1
* 17 17
* 5 8640
* 1 8641
* 1 17
+ 8643 7333
+ 8642 8644
+ 51 8645
s 348
* 8647 8634
= 1 8648
= 8648 1
+ 51 7333
+ 51 8643
* 8651 8652
+ 51 7311
+ 51 7309
* 8654 8655
= 8656 1
+ 8642 7333
+ 8652 8658
* 5 7314
+ 8660 7311
+ 8655 8661
= 8662 1
+ 8643 8658
+ 51 8664
+ 7309 8661
+ 51 8666
= 8667 216
+ 8660 1
+ 7309 8669
+ 7309 1
+ 8660 8671
= 8670 8672
+ 7334 8
+ 7334 1
+ 5 8675
= 8674 8676
all 8677
spec 34 8643 1045
spec 8678 8642 8679
spec 8673 7333 8680
refl 8665
law 8682
subst 8668 8664 8645 8681 8683
+ 8655 1
+ 51 8671
= 8685 8686
+ 6834 1
= 8688 8170
all 8689
spec 23 51 1045
spec 8690 8643 8691
spec 8687 8658 8692
subst 8663 8665 8646 8684 8693
* 51 8652
* 7333 8652
+ 8695 8696
* 51 8655
* 7311 8655
+ 8698 8699
= 8700 1
+ 8652 8696
+ 8655 8699
= 8703 8685
= 8699 1
+ 7333 8642
+ 7311 1
+ 1 7311
= 8707 8708
spec 15 7333 1045
spec 8709 8642 8710
* 7333 8643
+ 7631 8712
* 7311 51
* 7311 7309
+ 8714 8715
= 8716 1
+ 7333 8712
+ 7311 8715
= 8719 8707
= 8715 1
* 1 8640
* 5 8722
* 5 7313
* 17 8724
= 8725 1
* 64 8640
spec 7640 8640 7641
* 59 8640
* 69 7313
* 1 7313
= 8730 8731
= 70 8643
spec 66 5 1045
spec 8733 1 8734
refl 8729
law 8736
subst 8732 59 64 8735 8737
= 1 8730
* 148 1
* 112 59
= 8740 8741
all 8742
spec 86 5 1045
spec 8743 1 8744
spec 84 8640 8745
subst 8739 8729 8723 8746 8737
subst 8726 8729 8727 8738 8747
subst 8726 8727 8642 8728 8748
* 17 8643
* 5 8750
* 112 7309
* 17 8752
= 8753 70
= 8752 1
* 8643 17
* 7309 1
* 5 292
= 8757 8758
spec 85 17 7177
spec 8759 17 8760
* 70 17
* 148 112
= 8763 7827
= 292 7827
spec 66 17 1045
spec 8765 1 8766
refl 8762
law 8768
subst 8764 70 8643 8767 8769
= 1 8763
spec 7570 1 7571
spec 8742 17 8772
subst 8771 8762 8750 8773 8769
subst 8755 8762 8756 8770 8774
subst 8755 8756 8722 8761 8775
refl 8751
law 8777
subst 8754 8750 8722 8776 8778
* 17 292
= 7658 8780
spec 8743 17 8744
spec 8781 8643 8782
subst 8721 8751 8723 8779 8783
subst 8721 8723 8642 8749 8784
refl 8718
law 8786
subst 8720 8712 8642 8785 8787
+ 1 8715
= 8716 8789
spec 53 7333 1045
refl 8713
law 8792
subst 8790 7631 7333 8791 8793
subst 8717 8718 8706 8788 8794
* 7311 216
+ 8714 7658
= 8796 8797
* 7336 8
* 7336 5
+ 8800 7564
= 8799 8801
all 8802
spec 74 7333 1045
spec 8803 51 8804
spec 8798 8643 8805
subst 8705 8713 8706 8795 8806
subst 8705 8706 8658 8711 8807
refl 8702
law 8809
subst 8704 8696 8658 8808 8810
+ 1 8699
= 8700 8812
= 8698 1
* 51 51
* 51 8643
+ 8815 8816
* 51 7309
+ 8815 8818
= 8819 1
+ 51 8816
+ 51 8818
= 8822 216
spec 56 8643 1045
refl 8821
law 8825
subst 8823 8816 8643 8824 8826
+ 1 8818
= 8819 8828
spec 56 51 1045
refl 8817
law 8831
subst 8829 8815 51 8830 8832
subst 8820 8821 8652 8827 8833
* 51 216
+ 8815 55
= 8835 8836
spec 8139 51 8140
spec 8837 8643 8838
subst 8814 8817 8652 8834 8839
refl 8697
law 8841
subst 8813 8695 8652 8840 8842
subst 8701 8702 8659 8811 8843
* 8654 1
+ 55 7658
= 8845 8846
spec 6838 7333 6839
spec 8847 8652 8848
subst 8657 8697 8659 8844 8849
subst 8657 8659 8646 8694 8850
* 8651 402
* 8654 8634
= 8853 8845
= 8634 1
+ 8643 51
+ 1 7309
= 8671 8857
spec 15 8643 1045
spec 8858 51 8859
s 8643
+ 7309 51
= 1 8862
= 8862 1
+ 8643 0
s 8865
+ 7309 0
s 8867
= 8868 193
add0 8643
law 8870
refl 8866
law 8872
subst 8869 8865 8643 8871 8873
addS 8643 0
law 8875
subst 8864 8866 8861 8874 8876
refl 8856
law 8878
subst 8863 8856 8861 8877 8879
= 8634 193
refl 402
law 8882
subst 8881 70 8643 8767 8883
subst 8855 8861 8856 8880 8884
subst 8855 8856 8652 8860 8885
refl 8852
law 8887
subst 8854 402 8652 8886 8888
* 1 8634
= 8648 8890
= 8647 1
+ 7333 51
spec 8709 51 8710
s 7333
+ 7311 51
= 1 8896
= 8896 1
+ 7333 0
s 8899
+ 7311 0
s 8901
= 8902 193
add0 7333
law 8904
refl 8900
law 8906
subst 8903 8899 7333 8905 8907
addS 7333 0
law 8909
subst 8898 8900 8895 8908 8910
refl 8893
law 8912
subst 8897 8893 8895 8911 8913
= 8647 193
spec 8765 5 8766
refl 407
law 8917
subst 8915 69 7333 8916 8918
subst 8892 8895 8893 8914 8919
subst 8892 8893 8651 8894 8920
refl 408
law 8922
subst 8891 407 8651 8921 8923
subst 8650 8852 8653 8889 8924
subst 8650 8653 8646 8851 8925
subst 8649 408 8646 8926 8923
+ 8645 51
+ 7309 7311
+ 8660 8929
+ 8930 51
= 8931 1
+ 51 8644
+ 8642 8933
+ 8660 216
+ 51 8669
= 8935 8936
* 17 7339
+ 8938 8
+ 8938 1
+ 5 8940
= 8939 8941
all 8942
spec 34 8642 1045
spec 8943 51 8944
spec 8937 8644 8945
+ 8644 51
+ 8642 8947
+ 8929 51
+ 8660 8949
= 8950 8669
= 8949 1
+ 8643 8651
+ 7309 216
= 8954 8686
spec 8678 51 8679
spec 8955 7333 8956
+ 8643 8893
+ 7309 8896
= 8959 8671
refl 8958
law 8961
subst 8960 8893 8651 8894 8962
+ 8929 1
+ 7309 8707
= 8964 8965
+ 7334 5
+ 8967 1
= 8968 8674
all 8969
spec 23 8643 1045
spec 8970 7333 8971
spec 8966 51 8972
subst 8952 8958 8953 8963 8973
subst 8952 8953 8933 8957 8974
refl 8948
law 8976
subst 8951 8947 8933 8975 8977
+ 8930 1
+ 8660 8964
= 8979 8980
+ 8938 5
+ 8982 1
= 8983 8939
all 8984
spec 23 8642 1045
spec 8985 8644 8986
spec 8981 51 8987
subst 8932 8948 8934 8978 8988
subst 8932 8934 8646 8946 8989
s 8645
= 1 8931
+ 8645 0
s 8993
+ 8930 0
s 8995
= 8996 193
add0 8645
law 8998
refl 8994
law 9000
subst 8997 8993 8645 8999 9001
addS 8645 0
law 9003
subst 8932 8994 8991 9002 9004
refl 8928
law 9006
subst 8992 8928 8991 9005 9007
= 8638 193
= 8637 1
* 1 7333
+ 9011 5
+ 1 9012
* 17 9013
* 5 7311
+ 9015 17
+ 5 9016
* 112 9017
= 9018 1
* 17 9012
+ 70 9020
* 112 9016
+ 148 9022
= 9023 1
+ 8643 9020
+ 7309 9022
= 9026 8671
= 9022 1
* 17 9011
+ 9029 69
* 112 9015
+ 9031 348
= 9032 1
+ 8642 69
+ 8660 348
= 9035 8669
refl 9034
law 9037
subst 9036 69 7333 8916 9038
+ 1 348
= 9032 9040
= 9031 1
* 17 7333
* 1 9043
* 5 8027
= 9045 59
= 8027 1
* 7333 17
spec 8781 17 8782
* 69 17
= 8033 7827
refl 9050
law 9052
subst 9051 69 7333 8916 9053
= 1 8033
* 348 1
* 112 70
= 9056 9057
spec 7570 5 7571
spec 9058 17 9059
subst 9055 9050 9043 9060 9053
subst 9047 9050 9048 9054 9061
subst 9047 9048 8641 9049 9062
refl 9044
law 9064
subst 9046 9043 8641 9063 9065
* 8643 7333
spec 8759 7333 8760
* 70 7333
* 148 7311
= 9070 7312
refl 9069
law 9072
subst 9071 70 8643 8767 9073
= 1 9070
spec 8742 7333 8772
subst 9075 9069 9029 9076 9073
subst 9042 9069 9067 9074 9077
subst 9042 9067 9044 9068 9078
subst 9042 9044 8642 9066 9079
refl 9030
law 9081
subst 9041 9029 8642 9080 9082
subst 9033 9034 8658 9039 9083
+ 9015 1
* 112 9085
+ 9031 292
= 9086 9087
spec 7537 9011 7538
spec 9088 5 9089
subst 9028 9030 8658 9084 9090
refl 9025
law 9092
subst 9027 9020 8658 9091 9093
+ 1 9022
= 9023 9095
refl 9021
law 9097
subst 9096 70 8643 8767 9098
subst 9024 9025 8664 9094 9099
spec 7537 1 7538
spec 6682 9012 9101
subst 9019 9021 8664 9100 9102
subst 9019 8664 8645 8681 9103
= 8637 292
= 8636 1
+ 9012 1
+ 9016 5
= 9108 1
+ 9011 13
+ 9015 8
+ 5 9085
= 9111 9112
* 17 7336
+ 9114 8
+ 9114 1
+ 5 9116
= 9115 9117
all 9118
spec 34 9011 1045
spec 9119 1 9120
spec 9113 5 9121
+ 9011 8
+ 9015 18
= 9124 9085
refl 9123
law 9126
subst 9125 8 13 6883 9127
+ 9016 1
+ 9015 25
= 9129 9130
+ 9114 5
+ 9132 1
= 9133 9115
all 9134
spec 23 9011 1045
spec 9135 5 9136
spec 9131 1 9137
subst 9109 9123 9110 9128 9138
subst 9109 9110 9013 9122 9139
= 8636 13
= 8635 1
* 5 8652
* 17 8655
= 9144 1
+ 5 9011
spec 5993 9011 5994
* 5 8643
+ 6666 9148
* 17 7309
+ 6669 9150
= 9151 1
+ 5 9148
+ 17 9150
= 9154 25
= 9150 1
* 64 17
spec 7640 17 7641
* 59 17
* 69 112
= 9160 7827
refl 9159
law 9162
subst 9161 59 64 8735 9163
= 1 9160
spec 84 17 8745
subst 9165 9159 9148 9166 9163
subst 9156 9159 9157 9164 9167
subst 9156 9157 9011 9158 9168
refl 9153
law 9170
subst 9155 9148 9011 9169 9171
+ 1 9150
= 9151 9173
refl 9149
law 9175
subst 9174 6666 5 6692 9176
subst 9152 9153 9146 9172 9177
spec 6699 8643 6700
subst 9145 9149 9146 9178 9179
subst 9145 9146 9012 9147 9180
= 8635 70
refl 403
law 9183
subst 9182 402 8652 8886 9184
subst 9142 9143 9012 9181 9185
refl 404
law 9187
subst 9141 403 9012 9186 9188
subst 9106 9107 9013 9140 9189
refl 405
law 9191
subst 9105 404 9013 9190 9192
subst 9010 9014 8645 9104 9193
refl 406
law 9195
subst 9009 405 8645 9194 9196
subst 8639 8991 8928 9008 9197
subst 8639 8928 8646 8990 9198
subst 8639 8646 408 8927 9199
gen 9200
gen 9201
gen 9202
mp 412 8633 9203
intro 9204
* 957 5
* 4048 1
s 9207
= 9206 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
= 58 364
imp 9216 89
all 9217
spec 4782 193 1045
spec 220 1 1045
mp 220 9219 9220
imp 635 186
imp 4683 9222
spec 3381 17 3382
spec 9223 112 9224
+ 193 5
= 9226 17
spec 421 5 1045
+ 6 17
= 9229 1
+ 51 13
+ 168 5
= 1 9232
= 9232 1
+ 51 17
+ 9235 5
= 9236 1
+ 51 18
= 9238 216
refl 8170
law 9240
subst 9239 8 13 6883 9241
+ 9235 1
+ 51 25
= 9243 9244
spec 8690 5 8691
spec 9245 1 9246
subst 9237 8170 9231 9242 9247
= 9232 13
= 168 1
+ 5 51
spec 5993 51 5994
+ 17 51
= 1 9253
= 9253 1
+ 5 0
s 9256
+ 17 0
s 9258
= 9259 193
add0 5
law 9261
refl 9257
law 9263
subst 9260 9256 5 9262 9264
addS 5 0
law 9266
subst 9255 9257 6 9265 9267
refl 9251
law 9269
subst 9254 9251 6 9268 9270
subst 9250 9251 6834 9252 9271
refl 7
law 9273
subst 9249 6 6834 9272 9274
subst 9234 8688 9231 9248 9275
subst 9233 7 9231 9276 9274
+ 216 5
spec 8690 1 8691
spec 8689 5 9279
= 9229 42
= 6 1
+ 1 51
spec 15 1 1045
spec 14 51 9284
= 1 9251
= 9251 1
+ 1 0
s 9288
= 9257 193
add0 1
law 9291
refl 9289
law 9293
subst 9290 9288 1 9292 9294
addS 1 0
law 9296
subst 9287 9289 193 9295 9297
refl 9283
law 9299
subst 9286 9283 193 9298 9300
subst 9282 9283 216 9285 9301
refl 9226
law 9303
subst 9281 193 216 9302 9304
subst 9230 9278 9231 9280 9305
subst 9230 9231 7 9277 9306
subst 9230 7 17 1045 9307
mp 9227 9228 9308
intro 9309
mp 423 9225 9310
mp 862 9311 1045
mp 879 9221 9312
* 4929 5
s 8556
= 9314 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
* 957 1
* 956 956
* 956 9324
s 9325
= 9323 9326
imp 9327 89
all 9328
= 216 956
imp 9330 89
all 9331
imp 9332 89
spec 346 380 1045
= 216 568
imp 9335 89
all 9336
imp 9337 89
imp 283 9338
imp 6187 9339
spec 290 168 1045
spec 9340 364 9341
mp 6183 9342 6219
mp 4829 9343 1045
mp 9333 9334 9344
* 3425 5
s 8541
= 9346 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
* 561 4928
* 1017 9355
+ 9356 5
* 4929 9357
= 9358 9315
imp 9359 89
all 9360
imp 9361 89
* 222 5
* 222 956
* 9363 9364
+ 9365 1
spec 9352 9366 1045
* 957 9366
* 4048 9365
s 9369
= 9368 9370
spec 9360 9365 1045
= 9358 1
* 957 9365
+ 9374 9323
* 4929 9356
+ 9376 9314
= 9377 1
+ 9374 9326
* 4928 4928
* 4928 9380
s 9381
+ 9376 9382
= 9383 1
* 513 9365
s 9385
+ 9374 9386
* 758 9356
s 9388
+ 9376 9389
= 9390 1
+ 957 513
* 9392 9365
s 9393
+ 4929 758
* 9395 9356
s 9396
* 1 9356
s 9398
= 9397 9399
= 1 4077
= 4077 1
+ 222 168
* 9403 512
s 9404
+ 561 222
* 9406 519
s 9407
= 9408 1
+ 956 513
s 9410
= 1 9395
+ 4929 1
+ 4928 1
s 9414
= 9413 9415
spec 11 956 1045
spec 9416 513 9417
refl 9392
law 9419
subst 9412 9392 9411 9418 9420
= 9408 193
* 9406 1
+ 571 227
= 9423 9424
+ 563 5
* 9426 1
+ 5451 59
= 9427 9428
all 9429
spec 80 222 1045
spec 9430 168 9431
spec 9425 512 9432
refl 9405
law 9434
subst 9422 9404 9410 9433 9435
subst 9409 9411 9392 9421 9436
* 1 519
s 9438
= 4077 9439
+ 222 17
s 9441
= 1 9406
addS 222 17
law 9444
refl 9403
law 9446
subst 9443 9403 9442 9445 9447
= 563 193
+ 561 112
= 1 9450
refl 9441
law 9452
subst 9451 9441 127 1045 9453
refl 561
law 9455
subst 9449 127 9441 9454 9456
subst 6846 9442 9403 9448 9457
refl 4048
law 9459
subst 9440 561 9403 9458 9460
subst 9402 9405 9392 9437 9461
subst 9401 4048 9392 9462 9460
refl 9394
law 9464
subst 9400 9392 4048 9463 9465
+ 9374 9385
s 9467
+ 9376 9388
s 9469
= 9470 193
= 1 9396
* 9395 1
* 4929 1
* 758 1
+ 9474 9475
= 9473 9476
+ 3425 5
* 9478 1
* 3425 1
+ 9480 59
= 9479 9481
all 9482
spec 80 957 1045
spec 9483 513 9484
spec 9477 9365 9485
refl 9393
law 9487
subst 9472 9393 9467 9486 9488
refl 9468
law 9490
subst 9471 9467 9393 9489 9491
addS 9374 9385
law 9493
subst 9391 9468 9394 9492 9494
subst 9391 9394 9370 9466 9495
+ 9376 193
= 9383 9497
= 1 9388
= 9388 1
* 168 9363
* 512 9364
* 9501 9502
* 519 9355
* 1 9504
= 9505 9381
* 222 1017
= 1 9507
= 9507 1
* 168 5
* 222 9510
* 222 17
* 561 9512
= 9513 571
refl 9511
law 9515
subst 9514 9510 512 1045 9516
+ 9015 7309
+ 7333 9518
+ 5 9519
= 1 9513
= 9513 1
+ 5 7333
* 7478 9523
* 6815 7316
= 9525 1
+ 9523 9518
+ 7316 1
+ 17 8707
= 9528 9529
spec 6572 7333 6573
spec 9530 9518 9531
* 51 9523
* 112 9523
+ 9533 9534
* 51 7316
* 127 7316
+ 9536 9537
= 9538 1
+ 9523 9534
+ 7316 9537
= 9541 9528
= 9537 1
+ 7309 9015
+ 1 7334
= 8675 9545
spec 15 7309 1045
spec 9546 9015 9547
* 112 7333
+ 148 9549
* 127 7311
+ 146 9551
= 9552 1
+ 7309 9549
+ 7334 9551
= 9555 8675
= 9551 1
* 5 348
* 17 7304
= 9559 70
refl 9558
law 9561
subst 9560 348 7311 7732 9562
* 7309 17
* 7334 1
* 17 7180
= 9565 9566
spec 8743 112 8744
spec 9567 17 9568
* 148 17
* 146 112
= 9571 7827
refl 9570
law 9573
subst 9572 148 7309 8068 9574
= 1 9571
* 146 1
* 127 70
= 9577 9578
spec 8043 5 8044
spec 9579 17 9580
subst 9576 9570 9549 9581 9574
subst 9557 9570 9564 9575 9582
subst 9557 9564 9558 9569 9583
subst 9557 9558 9015 9563 9584
refl 9554
law 9586
subst 9556 9549 9015 9585 9587
+ 1 9551
= 9552 9589
refl 9550
law 9591
subst 9590 148 7309 8068 9592
subst 9553 9554 9544 9588 9593
* 127 25
+ 146 7180
= 9595 9596
* 364 8
+ 7182 6831
= 9598 9599
all 9600
spec 74 112 1045
spec 9601 5 9602
spec 9597 7333 9603
subst 9543 9550 9544 9594 9604
subst 9543 9544 9518 9548 9605
refl 9540
law 9607
subst 9542 9534 9518 9606 9608
+ 1 9537
= 9538 9610
= 9536 1
* 51 7333
+ 7142 9613
+ 6198 8114
= 9615 1
+ 5 9613
+ 17 8114
= 9618 25
spec 56 7333 1045
refl 9617
law 9621
subst 9619 9613 7333 9620 9622
+ 1 8114
= 9615 9624
refl 9614
law 9626
subst 9625 7142 5 8128 9627
subst 9616 9617 9523 9623 9628
spec 8135 7333 8141
subst 9612 9614 9523 9629 9630
refl 9535
law 9632
subst 9611 9533 9523 9631 9633
subst 9539 9540 9527 9609 9634
spec 8236 9523 8237
subst 9526 9535 9527 9635 9636
subst 9526 9527 9520 9532 9637
* 7478 9510
* 6815 9512
= 9640 8234
= 9512 1
* 9235 5
* 7478 17
= 9644 1
+ 7142 69
+ 6198 348
= 9647 1
+ 5 69
+ 17 348
= 9650 25
refl 9649
law 9652
subst 9651 69 7333 8916 9653
= 9647 9040
refl 9646
law 9656
subst 9655 7142 5 8128 9657
subst 9648 9649 9523 9654 9658
= 8215 8218
spec 6838 17 6839
spec 9660 5 9661
subst 9645 9646 9523 9659 9662
= 9512 8643
= 222 1
spec 4509 51 4510
= 1 7686
= 7686 1
= 7691 193
add0 17
law 9670
refl 9259
law 9672
subst 9669 9258 17 9671 9673
addS 17 0
law 9675
subst 9668 9259 168 9674 9676
refl 9253
law 9678
subst 9667 9253 168 9677 9679
subst 9665 9253 9235 9666 9680
refl 9510
law 9682
subst 9664 168 9235 9681 9683
subst 9642 9643 9523 9663 9684
refl 9639
law 9686
subst 9641 9510 9523 9685 9687
* 1 9512
= 9513 9689
subst 9690 222 7478 7704 9516
subst 9522 9639 9524 9688 9691
subst 9522 9524 9520 9638 9692
subst 9521 9511 9520 9693 9516
+ 5 7309
* 9235 9695
+ 17 7334
* 7478 9697
= 9698 1
+ 7333 9015
+ 9695 9700
+ 7311 9114
+ 9697 9702
= 9703 1
+ 7309 9700
+ 5 9705
+ 7334 9702
+ 17 9707
= 9708 25
= 9707 1
+ 7333 9544
+ 7334 9114
+ 7311 9712
= 9713 8707
refl 9711
law 9715
subst 9714 9544 9518 9548 9716
+ 7334 8707
+ 7311 8675
= 9718 9719
+ 7449 8
+ 7449 1
+ 5 9722
= 9721 9723
all 9724
spec 34 7309 1045
spec 9725 7333 9726
spec 9720 9015 9727
subst 9710 9711 9519 9717 9728
refl 9706
law 9730
subst 9709 9705 9519 9729 9731
+ 9697 1
+ 17 8675
= 9733 9734
spec 6572 7309 6573
spec 9735 9700 9736
subst 9704 9706 9520 9732 9737
* 51 9695
* 17 9695
+ 9739 9740
* 51 9697
* 112 9697
+ 9742 9743
= 9744 1
+ 9695 9740
+ 9697 9743
= 9747 9733
= 9743 1
+ 69 9150
* 112 7334
+ 348 9751
= 9752 1
+ 7333 9150
+ 7311 9751
= 9755 8707
= 9751 1
* 7333 112
spec 8781 112 8782
* 348 127
= 9760 7172
refl 9160
law 9762
subst 9761 69 7333 8916 9763
= 1 9760
spec 9058 112 9059
subst 9765 9160 9150 9766 9763
subst 9757 9160 9758 9764 9767
subst 9757 9758 9015 9759 9768
refl 9754
law 9770
subst 9756 9150 9015 9769 9771
+ 1 9751
= 9752 9773
refl 9750
law 9775
subst 9774 69 7333 8916 9776
subst 9753 9754 9700 9772 9777
* 112 25
+ 348 292
= 9779 9780
spec 7537 5 7538
spec 9781 7309 9782
subst 9749 9750 9700 9778 9783
refl 9746
law 9785
subst 9748 9740 9700 9784 9786
+ 1 9743
= 9744 9788
= 9742 1
+ 7142 8818
* 51 7334
+ 6198 9792
= 9793 1
+ 5 8818
+ 17 9792
= 9796 25
spec 56 7309 1045
refl 9795
law 9799
subst 9797 8818 7309 9798 9800
+ 1 9792
= 9793 9802
refl 9791
law 9804
subst 9803 7142 5 8128 9805
subst 9794 9795 9695 9801 9806
spec 8135 7309 8141
subst 9790 9791 9695 9807 9808
refl 9741
law 9810
subst 9789 9739 9695 9809 9811
subst 9745 9746 9701 9787 9812
spec 9660 9695 9661
subst 9699 9741 9701 9813 9814
subst 9699 9701 9520 9738 9815
* 9235 9363
* 7478 1017
= 9818 8215
= 1017 1
* 7478 5
* 6815 17
= 9822 1
+ 7142 148
+ 6198 146
= 9825 1
+ 5 148
+ 17 146
= 9828 25
refl 9827
law 9830
subst 9829 148 7309 8068 9831
+ 1 146
= 9825 9833
refl 9824
law 9835
subst 9834 7142 5 8128 9836
subst 9826 9827 9695 9832 9837
spec 8236 5 8237
subst 9823 9824 9695 9838 9839
= 1017 8643
refl 9363
law 9842
subst 9841 222 7478 7704 9843
subst 9820 9821 9695 9840 9844
refl 9817
law 9846
subst 9819 9363 9695 9845 9847
* 1 1017
= 9507 9849
refl 9501
law 9851
subst 9850 168 9235 9681 9852
subst 9509 9817 9696 9848 9853
subst 9509 9696 9520 9816 9854
subst 9509 9520 9511 9694 9855
subst 9509 9511 956 9517 9856
subst 9508 9501 956 9857 9852
* 4928 1
= 9859 9381
= 1 9504
= 9504 1
* 512 222
* 9863 956
* 519 561
* 9865 4928
* 1 4928
= 9866 9867
* 519 1
= 9869 9438
spec 66 512 1045
spec 9870 222 9871
refl 9864
law 9873
subst 9868 9863 956 9872 9874
= 1 9866
* 9865 1
* 519 571
= 9877 9878
* 690 5
* 9880 1
* 690 59
= 9881 9882
all 9883
spec 86 512 1045
spec 9884 222 9885
spec 9879 956 9886
subst 9876 9864 9502 9887 9874
subst 9862 9864 9324 9875 9888
refl 9502
law 9890
subst 9861 9502 9324 9889 9891
refl 9325
law 9893
subst 9860 9324 9502 9892 9894
subst 9506 956 9501 9858 9895
* 1017 1
* 758 9897
* 9507 9869
= 9898 9899
* 2192 59
* 690 1
* 568 9902
= 9901 9903
all 9904
* 5447 59
* 4206 70
= 9906 9907
all 9908
all 9909
spec 354 168 1045
spec 9910 512 9911
spec 9905 9363 9912
spec 9900 9364 9913
subst 9500 9503 9325 9896 9914
refl 9385
law 9916
subst 9499 9385 9325 9915 9917
refl 9379
law 9919
subst 9498 9325 9385 9918 9920
subst 9384 9387 9370 9496 9921
+ 9376 1
= 9377 9923
refl 9375
law 9925
subst 9924 9323 9326 1045 9926
subst 9378 9379 9370 9922 9927
+ 9356 1
* 4929 9929
+ 9376 9474
= 9930 9931
* 3425 8
+ 9346 9480
= 9933 9934
all 9935
spec 74 957 1045
spec 9936 9365 9937
spec 9932 1 9938
subst 9373 9375 9370 9928 9939
mp 9371 9372 9940
intro 9941
mp 9362 9367 9942
intro 9943
mp 9354 1045 9944
intro 9945
gen 9946
mp 9329 9345 9947
intro 9948
dne 9949
mp 9322 1045 9950
intro 9951
gen 9952
mp 9218 9313 9953
intro 9954
dne 9955
mp 9215 1045 9956
intro 9957
gen 9958
mp 378 1045 9959
intro 9960
dne 9961
intro 9962
intro 9963
intro 9964
intro 9965
gen 9966
gen 9967
gen 9968
gen 9969
mp 401 9205 9970
intro 9971
* 7304 69
= 9973 1
* 112 83
* 112 69
* 127 9976
= 9977 1
* 112 7639
* 146 148
= 1 9980
spec 9579 70 9580
refl 350
law 9983
subst 9981 350 9979 9982 9984
= 9977 7180
= 9976 1
* 17 148
= 1 9988
= 9988 1
= 9988 70
refl 7639
law 9992
subst 9991 70 8643 8767 9993
subst 9990 9148 9011 9169 9994
subst 9989 7639 9011 9995 9993
* 17 64
= 9549 1
* 1 69
= 9558 59
refl 9999
law 10001
subst 10000 69 7333 8916 10002
* 8643 5
spec 8759 5 8760
* 70 5
= 9570 8643
refl 10006
law 10008
subst 10007 70 8643 8767 10009
= 1 9570
spec 8742 5 8772
subst 10011 10006 9997 10012 10009
subst 9998 10006 10004 10010 10013
subst 9998 10004 9999 10005 10014
subst 9998 9999 9011 10003 10015
= 9976 292
refl 83
law 10018
subst 10017 59 64 8735 10019
subst 9987 9997 9011 10016 10020
subst 9987 9011 7639 9996 10021
refl 9975
law 10023
subst 9986 83 7639 10022 10024
subst 9978 9979 350 9985 10025
spec 8042 59 8045
subst 9974 9975 350 10026 10027
gen 10028
gen 10029
gen 10030
gen 10031
mp 355 9972 10032
intro 10033
spec 337 1 1045
mp 283 10035 1045
* 168 1
* 17 8640
s 10038
= 10037 10039
imp 10040 89
all 10041
imp 10042 89
s 59
* 6 10044
= 10045 341
spec 10041 10044 1045
s 64
* 193 10048
* 1 1
* 1 10050
s 10051
= 10049 10052
subst 839 5 193 1045 2870
s 6
* 6 5
s 10056
* 10055 10057
= 10058 1
+ 10050 10051
+ 10050 10060
+ 10050 10061
+ 1 10062
+ 1 10063
+ 1 10064
+ 51 10065
+ 51 10066
* 193 193
* 193 10068
s 10069
* 6 6
* 6 10071
s 10072
= 1 10073
= 10073 1
+ 10066 51
+ 339 340
+ 339 10077
+ 339 10078
+ 5 10079
+ 5 10080
+ 5 10081
+ 51 10082
+ 10083 51
= 10084 1
+ 10065 51
+ 51 10086
+ 10082 51
+ 51 10088
= 10089 216
= 10088 1
+ 51 10064
+ 1 10092
spec 8171 10064 8173
+ 10064 51
+ 1 10095
+ 10081 51
+ 5 10097
= 10098 8
= 10097 1
+ 51 10063
+ 1 10101
spec 8171 10063 8173
+ 10063 51
+ 1 10104
+ 10080 51
+ 5 10106
= 10107 8
= 10106 1
+ 51 10062
+ 1 10110
spec 8171 10062 8173
+ 10062 51
+ 1 10113
+ 10079 51
+ 5 10115
= 10116 8
= 10115 1
+ 51 10061
+ 10050 10119
+ 339 216
+ 339 1
+ 51 10122
= 10121 10123
+ 8640 8
+ 8640 1
+ 5 10126
= 10125 10127
all 10128
spec 34 10050 1045
spec 10129 51 10130
spec 10124 10061 10131
+ 10061 51
+ 10050 10133
+ 10078 51
+ 339 10135
= 10136 10122
= 10135 1
+ 51 10060
+ 10050 10139
spec 10124 10060 10131
+ 10060 51
+ 10050 10142
+ 10077 51
+ 339 10144
= 10145 10122
= 10144 1
+ 51 10051
+ 10050 10148
spec 10124 10051 10131
+ 10051 51
+ 10050 10151
+ 340 51
+ 339 10153
= 10154 10122
+ 340 1
+ 1 340
= 10156 10157
spec 15 10051 1045
spec 10158 51 10159
refl 10152
law 10161
subst 10155 10151 10148 10160 10162
+ 10077 1
+ 339 10156
= 10164 10165
+ 8640 5
+ 10167 1
= 10168 10125
all 10169
spec 23 10050 1045
spec 10170 10051 10171
spec 10166 51 10172
subst 10147 10152 10149 10163 10173
subst 10147 10149 10139 10150 10174
refl 10143
law 10176
subst 10146 10142 10139 10175 10177
+ 10078 1
+ 339 10164
= 10179 10180
spec 10170 10060 10171
spec 10181 51 10182
subst 10138 10143 10140 10178 10183
subst 10138 10140 10119 10141 10184
refl 10134
law 10186
subst 10137 10133 10119 10185 10187
+ 10079 1
+ 339 10179
= 10189 10190
spec 10170 10061 10171
spec 10191 51 10192
subst 10118 10134 10120 10188 10193
subst 10118 10120 10110 10132 10194
refl 10114
law 10196
subst 10117 10113 10110 10195 10197
+ 10080 1
+ 5 10189
= 10199 10200
spec 22 10062 6615
spec 10201 51 10202
subst 10109 10114 10111 10198 10203
subst 10109 10111 10101 10112 10204
refl 10105
law 10206
subst 10108 10104 10101 10205 10207
+ 10081 1
+ 5 10199
= 10209 10210
spec 22 10063 6615
spec 10211 51 10212
subst 10100 10105 10102 10208 10213
subst 10100 10102 10092 10103 10214
refl 10096
law 10216
subst 10099 10095 10092 10215 10217
+ 10082 1
+ 5 10209
= 10219 10220
spec 22 10064 6615
spec 10221 51 10222
subst 10091 10096 10093 10218 10223
subst 10091 10093 10066 10094 10224
refl 10087
law 10226
subst 10090 10086 10066 10225 10227
+ 10083 1
+ 51 10219
= 10229 10230
spec 8690 10065 8691
spec 10231 51 10232
subst 10085 10087 10067 10228 10233
s 10066
= 1 10084
+ 10066 0
s 10237
+ 10083 0
s 10239
= 10240 193
add0 10066
law 10242
refl 10238
law 10244
subst 10241 10237 10066 10243 10245
addS 10066 0
law 10247
subst 10085 10238 10235 10246 10248
refl 10076
law 10250
subst 10236 10076 10235 10249 10251
= 10073 193
= 10072 1
+ 1 10050
+ 1 10255
+ 51 10256
* 216 10257
+ 5 339
+ 5 10259
+ 51 10260
* 6834 10261
= 10262 1
+ 1 10061
+ 10257 10264
+ 5 10078
+ 10261 10266
= 10267 1
+ 10256 10264
+ 51 10269
+ 10260 10266
+ 51 10271
= 10272 216
= 10271 1
+ 10255 10264
+ 1 10275
+ 10259 10266
+ 5 10277
= 10278 8
= 10277 1
+ 10050 10264
+ 1 10281
+ 339 10266
+ 5 10283
= 10284 8
+ 339 8
+ 5 10122
= 10286 10287
spec 10129 1 10130
spec 10288 10061 10289
refl 10282
law 10291
subst 10285 10281 10063 10290 10292
+ 10259 1
= 10294 10287
spec 22 10050 6615
spec 10295 10264 10296
subst 10280 10282 10064 10293 10297
refl 10276
law 10299
subst 10279 10275 10064 10298 10300
+ 10260 1
+ 5 10294
= 10302 10303
spec 22 10255 6615
spec 10304 10264 10305
subst 10274 10276 10065 10301 10306
refl 10270
law 10308
subst 10273 10269 10065 10307 10309
+ 10261 1
+ 51 10302
= 10311 10312
spec 8690 10256 8691
spec 10313 10264 10314
subst 10268 10270 10066 10310 10315
* 51 10257
* 1 10257
+ 10317 10318
* 51 10261
* 5 10261
+ 10320 10321
= 10322 1
+ 10257 10318
+ 10261 10321
= 10325 10311
= 10321 1
* 1 10256
+ 52 10328
* 5 10260
+ 6666 10330
= 10331 1
+ 1 10328
+ 5 10330
= 10334 8
= 10330 1
* 1 10255
+ 10050 10337
* 5 10259
+ 339 10339
= 10340 10122
* 5 8
+ 339 59
= 10342 10343
spec 73 1 6720
spec 10344 10050 10345
refl 10338
law 10347
subst 10341 10337 10060 10346 10348
spec 10344 10255 10345
subst 10336 10338 10061 10349 10350
refl 10333
law 10352
subst 10335 10328 10061 10351 10353
+ 1 10330
= 10331 10355
refl 10329
law 10357
subst 10356 52 1 6728 10358
subst 10332 10333 10264 10354 10359
spec 6735 10256 6736
subst 10327 10329 10264 10360 10361
refl 10324
law 10363
subst 10326 10318 10264 10362 10364
+ 1 10321
= 10322 10366
= 10320 1
* 51 10256
+ 8815 10369
* 51 10260
+ 8815 10371
= 10372 1
+ 51 10369
+ 51 10371
= 10375 216
= 10371 1
* 51 10255
+ 55 10378
* 51 10259
+ 7142 10380
= 10381 1
+ 1 10378
+ 5 10380
= 10384 8
= 10380 1
* 51 10050
+ 55 10387
* 51 339
+ 7142 10389
= 10390 1
+ 1 10387
+ 5 10389
= 10393 8
spec 56 10050 1045
refl 10392
law 10396
subst 10394 10387 10050 10395 10397
+ 1 10389
= 10390 10399
refl 10388
law 10401
subst 10400 55 1 7239 10402
subst 10391 10392 10255 10398 10403
spec 8139 1 8140
spec 8138 10050 10405
subst 10386 10388 10255 10404 10406
refl 10383
law 10408
subst 10385 10378 10255 10407 10409
+ 1 10380
= 10381 10411
refl 10379
law 10413
subst 10412 55 1 7239 10414
subst 10382 10383 10256 10410 10415
spec 8138 10255 10405
subst 10377 10379 10256 10416 10417
refl 10374
law 10419
subst 10376 10369 10256 10418 10420
+ 1 10371
= 10372 10422
refl 10370
law 10424
subst 10423 8815 51 8830 10425
subst 10373 10374 10257 10421 10426
spec 8837 10256 8838
subst 10368 10370 10257 10427 10428
refl 10319
law 10430
subst 10367 10317 10257 10429 10431
subst 10323 10324 10265 10365 10432
spec 6838 1 6839
spec 6837 10257 10434
subst 10263 10319 10265 10433 10435
subst 10263 10265 10066 10316 10436
* 216 10068
* 6834 10071
= 10439 6835
= 10071 1
* 216 216
* 6834 6834
= 10443 1
+ 216 10255
spec 8689 10255 9279
* 1 216
+ 8835 10447
* 51 6834
* 5 6834
+ 10449 10450
= 10451 1
+ 216 10447
+ 6834 10450
= 10454 8688
= 10450 1
+ 52 10050
+ 6666 339
+ 1 339
= 10458 10459
refl 10457
law 10461
subst 10460 52 1 6728 10462
spec 6735 1 6736
subst 10456 10457 10255 10463 10464
refl 10453
law 10466
subst 10455 10447 10255 10465 10467
+ 1 10450
= 10451 10469
= 10449 1
+ 8815 7142
= 10472 1
+ 51 55
+ 51 7142
= 10475 216
refl 10474
law 10477
subst 10476 55 1 7239 10478
+ 1 7142
= 10472 10480
refl 8836
law 10482
subst 10481 8815 51 8830 10483
subst 10473 10474 216 10479 10484
spec 8837 1 8838
subst 10471 8836 216 10485 10486
refl 10448
law 10488
subst 10470 8835 216 10487 10489
subst 10452 10453 10445 10468 10490
spec 6837 216 10434
subst 10444 10448 10445 10491 10492
subst 10444 10445 10257 10446 10493
* 216 193
* 6834 6
= 10496 6835
refl 10495
law 10498
subst 10497 193 216 9302 10499
* 1 6
= 10071 10501
refl 10068
law 10503
subst 10502 193 216 9302 10504
subst 10441 10495 10442 10500 10505
subst 10441 10442 10257 10494 10506
refl 10438
law 10508
subst 10440 10068 10257 10507 10509
* 1 10071
= 10072 10511
refl 10069
law 10513
subst 10512 193 216 9302 10514
subst 10254 10438 10258 10510 10515
subst 10254 10258 10066 10437 10516
refl 10070
law 10518
subst 10253 10069 10066 10517 10519
subst 10075 10235 10076 10252 10520
subst 10075 10076 10067 10234 10521
subst 10074 10070 10067 10522 10519
+ 51 216
+ 51 10255
* 10524 10525
+ 51 6834
+ 51 10259
* 10527 10528
= 10529 1
+ 1 10264
+ 51 10531
+ 10525 10532
+ 5 10266
+ 51 10534
+ 10528 10535
= 10536 1
+ 10255 10532
+ 51 10538
+ 10259 10535
+ 51 10540
= 10541 216
= 10540 1
+ 10050 10532
+ 1 10544
+ 339 10535
+ 5 10546
= 10547 8
= 10546 1
+ 10050 10531
+ 51 10550
+ 339 10534
+ 51 10552
= 10553 216
= 10552 1
spec 10288 10264 10289
subst 10555 10282 10064 10293 10556
refl 10551
law 10558
subst 10554 10550 10064 10557 10559
spec 10124 10531 10131
subst 10549 10551 10092 10560 10561
refl 10545
law 10563
subst 10548 10544 10092 10562 10564
spec 10295 10532 10296
subst 10543 10545 10093 10565 10566
subst 10543 10093 10066 10094 10567
refl 10539
law 10569
subst 10542 10538 10066 10568 10570
+ 10528 1
+ 51 10294
= 10572 10573
spec 8690 10255 8691
spec 10574 10532 10575
subst 10537 10539 10067 10571 10576
* 51 10525
* 216 10525
+ 10578 10579
* 51 10528
* 6834 10528
+ 10581 10582
= 10583 1
+ 10525 10579
+ 10528 10582
= 10586 10572
= 10582 1
+ 1 10060
+ 10525 10589
+ 5 10077
+ 10528 10591
= 10592 1
+ 10255 10589
+ 51 10594
+ 10259 10591
+ 51 10596
= 10597 216
= 10596 1
+ 10050 10589
+ 1 10600
+ 339 10591
+ 5 10602
= 10603 8
spec 10288 10060 10289
refl 10601
law 10606
subst 10604 10600 10264 10605 10607
spec 10295 10589 10296
subst 10599 10601 10531 10608 10609
refl 10595
law 10611
subst 10598 10594 10531 10610 10612
spec 10574 10589 10575
subst 10593 10595 10532 10613 10614
* 1 10525
+ 10578 10616
* 5 10528
+ 10581 10618
= 10619 1
+ 10525 10616
+ 10528 10618
= 10622 10572
= 10618 1
+ 52 10337
+ 6666 10339
= 10626 1
+ 1 10337
+ 5 10339
= 10629 8
refl 10628
law 10631
subst 10630 10337 10060 10346 10632
+ 1 10339
= 10626 10634
refl 10625
law 10636
subst 10635 52 1 6728 10637
subst 10627 10628 10589 10633 10638
spec 6735 10255 6736
subst 10624 10625 10589 10639 10640
refl 10621
law 10642
subst 10623 10616 10589 10641 10643
+ 1 10618
= 10619 10645
= 10581 1
+ 8815 10378
+ 8815 10380
= 10649 1
+ 51 10378
+ 51 10380
= 10652 216
refl 10651
law 10654
subst 10653 10378 10255 10407 10655
= 10649 10411
refl 10648
law 10658
subst 10657 8815 51 8830 10659
subst 10650 10651 10525 10656 10660
spec 8837 10255 8838
subst 10647 10648 10525 10661 10662
refl 10617
law 10664
subst 10646 10578 10525 10663 10665
subst 10620 10621 10590 10644 10666
spec 6837 10525 10434
subst 10588 10617 10590 10667 10668
subst 10588 10590 10532 10615 10669
refl 10585
law 10671
subst 10587 10579 10532 10670 10672
+ 1 10582
= 10583 10674
refl 10580
law 10676
subst 10675 10578 10525 10663 10677
subst 10584 10585 10533 10673 10678
* 10527 1
+ 55 6835
= 10680 10681
spec 6838 216 6839
spec 10682 10525 10683
subst 10530 10580 10533 10679 10684
subst 10530 10533 10067 10577 10685
* 193 1
s 10687
* 10524 10688
* 10527 10057
= 10690 10680
= 10057 1
+ 10255 51
+ 10259 51
= 10694 1
+ 51 10050
+ 1 10696
spec 8171 10050 8173
+ 10050 51
+ 1 10699
+ 339 51
+ 5 10701
= 10702 8
= 10122 10459
spec 15 10050 1045
spec 10704 51 10705
refl 10700
law 10707
subst 10703 10699 10696 10706 10708
spec 10295 51 10296
subst 10695 10700 10697 10709 10710
subst 10695 10697 10525 10698 10711
s 10255
= 1 10694
+ 10255 0
s 10715
+ 10259 0
s 10717
= 10718 193
add0 10255
law 10720
refl 10716
law 10722
subst 10719 10715 10255 10721 10723
addS 10255 0
law 10725
subst 10695 10716 10713 10724 10726
refl 10693
law 10728
subst 10714 10693 10713 10727 10729
= 10057 193
= 10056 1
* 216 1
* 6834 5
= 10734 1
+ 55 10050
+ 7142 339
= 10737 10459
refl 10736
law 10739
subst 10738 55 1 7239 10740
spec 6837 1 10434
subst 10735 10736 10255 10741 10742
= 10056 64
refl 10687
law 10745
subst 10744 193 216 9302 10746
subst 10732 10733 10255 10743 10747
refl 10688
law 10749
subst 10731 10687 10255 10748 10750
subst 10692 10713 10693 10730 10751
subst 10692 10693 10525 10712 10752
refl 10689
law 10754
subst 10691 10688 10525 10753 10755
* 1 10057
= 10058 10757
s 193
= 10055 1
+ 216 51
+ 6834 51
= 10762 1
+ 51 9283
+ 51 9251
= 10765 216
refl 10764
law 10767
subst 10766 9283 216 9285 10768
spec 8689 51 9279
subst 10763 10764 10524 10769 10770
s 216
= 1 10762
+ 216 0
s 10774
+ 6834 0
s 10776
= 10777 193
add0 216
law 10779
refl 10775
law 10781
subst 10778 10774 216 10780 10782
addS 216 0
law 10784
subst 10763 10775 10772 10783 10785
refl 10761
law 10787
subst 10773 10761 10772 10786 10788
= 10055 193
refl 10759
law 10791
subst 10790 193 216 9302 10792
subst 10760 10772 10761 10789 10793
subst 10760 10761 10524 10771 10794
* 10759 10688
refl 10796
law 10797
subst 10758 10759 10524 10795 10798
subst 10059 10689 10526 10756 10799
subst 10059 10526 10067 10686 10800
subst 10059 10067 10070 10523 10801
subst 10053 193 5 10054 10802
mp 10046 10047 10803
intro 10804
mp 10043 1045 10805
intro 10806
gen 10807
mp 196 10036 10808
intro 10809
dne 10810
intro 10811
gen 10812
mp 347 10034 10813
intro 10814
spec 198 1 1045
= 0 1
imp 10817 89
imp 283 10818
spec 189 0 1045
spec 10819 1 10820
mp 283 10821 1045
subst 842 1 0 1045 2832
mp 10817 10822 10823
intro 10824
mp 192 10816 10825
intro 10826
gen 10827
mp 338 10815 10828
intro 10829
= 8 222
imp 10831 89
all 10832
imp 10833 89
imp 10834 322
imp 283 10835
all 10836
imp 10837 326
imp 10838 89
imp 10839 89
imp 283 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 334 10845
all 10846
= 8 0
imp 10848 89
all 10849
imp 10850 89
imp 10851 322
imp 283 10852
all 10853
imp 10854 200
imp 10855 89
imp 10856 89
imp 283 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
ind 334
= 59 168
imp 10864 89
all 10865
imp 10866 89
imp 10851 10867
imp 283 10868
all 10869
imp 102 89
imp 10870 10871
imp 10872 89
imp 10873 89
imp 220 10874
imp 10875 89
spec 10860 193 1045
mp 220 1045 9220
= 216 0
imp 10879 89
all 10880
imp 10881 89
spec 181 0 1045
imp 108 283
imp 279 10884
all 10885
spec 125 51 1045
spec 10886 1 10887
spec 10885 0 10888
mp 283 10889 1045
mp 10851 10890 1045
mp 10882 10883 10891
intro 10892
dne 10893
intro 10894
intro 10895
gen 10896
mp 10870 1045 10897
mp 102 10898 5226
intro 10899
mp 10873 10878 10900
intro 10901
mp 10876 10877 10902
intro 10903
mp 10862 10863 10904
= 8 561
imp 10906 89
all 10907
imp 10908 89
imp 10909 322
imp 283 10910
all 10911
imp 635 89
imp 10912 10913
imp 10914 89
imp 10915 89
imp 283 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
* 5 168
= 216 10922
imp 10923 89
all 10924
imp 10925 89
* 17 222
= 59 10927
imp 10928 89
all 10929
imp 10930 89
imp 10834 10931
imp 283 10932
all 10933
= 113 10922
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10934 10939
imp 10940 89
imp 10941 89
imp 10926 10942
imp 10943 89
spec 10919 10501 1045
= 216 168
imp 10946 89
all 10947
imp 10948 89
spec 290 1 1045
spec 289 6 10950
mp 283 10951 1045
spec 220 5 1045
mp 10949 10952 10953
mp 10926 1045 10954
= 1 168
imp 10956 89
= 70 112
imp 10958 89
all 10959
imp 10960 89
= 70 148
imp 10962 89
all 10963
imp 10964 89
imp 10961 10965
spec 303 1 1045
spec 302 5 10967
spec 10966 168 10968
imp 363 416
imp 283 10970
spec 10971 1 1045
mp 283 10972 1045
spec 305 17 2053
spec 209 168 5967
mp 10834 10975 1045
mp 10957 10976 1045
mp 226 10974 10977
mp 318 10973 10978
mp 322 10969 10979
mp 10931 1045 10980
intro 10981
= 64 10922
spec 10929 5 1045
= 8643 10927
subst 842 1 168 1045 2832
* 1 222
= 227 10987
spec 66 168 1045
spec 10988 5 10989
subst 10985 168 1 10986 10990
mp 10983 10984 10991
intro 10992
mp 10931 1045 10993
intro 10994
mp 10957 10982 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
mp 10934 1045 11001
= 8 10922
imp 11003 89
all 11004
imp 11005 89
spec 4501 1 4502
spec 6126 10501 11007
mp 121 11008 1045
spec 313 1 1045
spec 312 6 11010
mp 10949 11011 10953
mp 11006 11009 11012
mp 10938 11002 11013
intro 11014
mp 10941 10955 11015
intro 11016
mp 10944 10945 11017
intro 11018
intro 11019
mp 121 1045 1045
intro 11021
intro 11022
mp 327 1045 11023
intro 11024
dne 11025
mp 121 11020 11026
intro 11027
mp 325 1045 1045
intro 11029
intro 11030
mp 327 1045 11031
intro 11032
dne 11033
mp 325 11028 11034
intro 11035
mp 328 1045 1045
intro 11037
intro 11038
mp 330 1045 11039
intro 11040
dne 11041
mp 328 11036 11042
intro 11043
mp 330 1045 4661
intro 11045
dne 11046
mp 283 11044 11047
intro 11048
mp 331 11049 1045
mp 10921 1045 11050
intro 11051
gen 11052
mp 333 1045 11053
intro 11054
dne 11055
intro 11056
gen 11057
mp 10847 10905 11058
gen 11059
mp 336 10830 11060
intro 11061
+ 6669 1
= 11063 69
imp 11064 89
all 11065
imp 11066 89
= 25 6669
imp 11068 89
all 11069
imp 11070 89
= 113 7523
imp 11072 89
all 11073
imp 11074 89
+ 7523 1
= 11076 5
imp 11077 89
all 11078
imp 11079 89
imp 11080 121
imp 11075 11081
spec 6127 6666 6128
spec 11082 59 11083
= 5 6666
spec 5974 6666 5975
= 1 6669
refl 6666
law 11088
subst 11087 6666 5 6692 11089
mp 11085 11086 11090
mp 11071 11084 11091
= 11076 148
imp 11093 89
all 11094
imp 11095 89
imp 283 11096
imp 8346 11097
= 147 7534
imp 11099 89
all 11100
imp 11101 89
imp 108 11102
imp 6179 11103
all 11104
= 1909 112
imp 11106 89
all 11107
imp 11108 89
* 364 17
+ 11110 1
= 11111 148
imp 11112 89
all 11113
imp 11114 89
imp 108 11115
imp 11109 11116
all 11117
all 11118
spec 157 5 1045
spec 11119 5 11120
spec 11105 51 11121
spec 11098 1 11122
mp 4696 11123 4698
mp 283 11124 1045
mp 11067 11092 11125
intro 11126
gen 11127
gen 11128
mp 314 11062 11129
intro 11130
+ 9253 1
= 11132 9251
imp 11133 89
all 11134
imp 11135 89
= 7401 18
imp 11137 89
all 11138
imp 11139 89
imp 11140 6124
all 11141
spec 166 5 1045
spec 11142 1 11143
spec 164 51 11144
= 169 9251
imp 11146 89
all 11147
imp 11148 89
= 11132 168
imp 11150 89
all 11151
imp 11152 89
+ 7686 1
= 11154 222
imp 11155 89
all 11156
imp 11157 89
= 11154 5
imp 11159 89
all 11160
imp 11161 89
imp 2910 11162
imp 11158 11163
+ 6847 1
= 11165 17
imp 11166 89
all 11167
imp 11168 89
= 11165 5
imp 11170 89
all 11171
imp 11172 89
imp 108 11173
imp 11169 11174
all 11175
spec 125 9251 1045
spec 11176 6 11177
spec 11164 9283 11178
= 9251 6
imp 9255 11162
spec 110 9251 1045
spec 11181 6 11182
refl 6
law 11184
subst 10956 6 6834 9272 11185
subst 9255 6834 6 11186 9252
mp 11180 11183 11187
mp 11153 11179 11188
= 7 9251
imp 11190 89
all 11191
imp 11192 89
= 665 168
imp 11194 89
all 11195
imp 11196 89
imp 186 2910
imp 11197 11198
spec 3347 193 3348
spec 11199 9283 11200
mp 173 11201 1045
= 193 9283
imp 9282 186
spec 110 193 1045
spec 11204 9283 11205
subst 9286 9283 216 9285 9300
subst 9282 216 9283 11207 9302
mp 11203 11206 11208
mp 11193 11202 11209
mp 11149 11189 11210
mp 11136 11145 11211
intro 11212
gen 11213
gen 11214
mp 307 11131 11215
intro 11216
= 7180 348
imp 11218 89
all 11219
imp 11220 89
* 112 64
= 11222 69
spec 11219 64 1045
* 127 7333
= 11225 1
* 292 5
* 7534 17
= 11228 8643
refl 11227
law 11230
subst 11229 292 17 1045 11231
= 1 11228
spec 8043 1 8044
spec 7569 5 11234
subst 11233 11227 11222 11235 11231
subst 11226 11227 69 11232 11236
mp 11223 11224 11237
intro 11238
mp 11221 1045 11239
intro 11240
gen 11241
mp 295 1045 11242
intro 11243
dne 11244
intro 11245
gen 11246
gen 11247
gen 11248
mp 304 11217 11249
intro 11250
+ 8815 1
= 11252 69
imp 11253 89
all 11254
imp 11255 89
= 216 8815
imp 11257 89
all 11258
imp 11259 89
= 11252 5
imp 11261 89
all 11262
imp 11263 89
imp 11264 283
imp 11260 11265
spec 10886 8815 10887
spec 11266 59 11267
= 51 8815
= 51 1
imp 11270 283
spec 110 51 1045
spec 11271 8815 11272
= 1 8815
refl 8815
law 11275
subst 11274 8815 51 8830 11276
mp 11269 11273 11277
mp 11260 11268 11278
= 11252 148
imp 11280 89
all 11281
imp 11282 89
imp 283 11283
imp 493 11284
= 6199 7534
imp 11286 89
all 11287
imp 11288 89
imp 108 11289
imp 359 11290
all 11291
spec 6214 5 6215
spec 11292 51 11293
spec 11285 1 11294
mp 279 11295 1045
mp 283 11296 1045
mp 11256 11279 11297
intro 11298
intro 11299
gen 11300
gen 11301
mp 291 11251 11302
intro 11303
imp 255 89
all 11305
= 5244 17
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 616 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
* 193 5
spec 239 11317 1045
spec 11316 17 11318
imp 624 89
all 11320
imp 11321 89
spec 11320 1 1045
imp 5251 624
* 381 1
+ 11325 5
= 11326 512
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 1487 11331
imp 11332 89
imp 11333 1496
all 11334
= 248 519
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 246 11340
imp 11341 89
= 519 257
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 246 11347
imp 11348 89
imp 11342 11349
all 11350
all 11351
spec 268 112 1045
spec 11352 17 11353
spec 11335 5 11354
spec 11324 1 11355
mp 255 11356 1045
mp 264 11323 11357
intro 11358
mp 11322 1045 11359
intro 11360
gen 11361
mp 11306 11319 11362
intro 11363
dne 11364
gen 11365
gen 11366
gen 11367
mp 275 11304 11368
intro 11369
mp 254 1045 5390
intro 11371
dne 11372
mp 246 1045 11373
mp 252 1045 1045
intro 11375
intro 11376
mp 254 1045 11377
intro 11378
dne 11379
spec 464 1 1045
= 1 5403
subst 11382 248 127 1045 5413
subst 2609 248 257 5414 11383
mp 258 11381 11384
intro 11385
mp 466 1045 11386
intro 11387
gen 11388
mp 251 11380 11389
intro 11390
dne 11391
mp 261 11374 11392
intro 11393
intro 11394
gen 11395
gen 11396
gen 11397
gen 11398
mp 269 11370 11399
intro 11400
= 228 168
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 226 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 238 11411
all 11412
+ 10037 5
= 11414 0
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 3246 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
ind 238
+ 58 0
= 11426 0
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 220 11431
imp 11432 89
spec 11422 0 1045
* 193 0
+ 11435 0
= 11436 0
spec 11428 0 1045
* 6 0
+ 11439 0
= 11440 1
mul0 193
law 11442
add0 11435
law 11444
subst 11441 11435 0 11443 11445
mp 11437 11438 11446
intro 11447
mp 11430 10878 11448
intro 11449
mp 11433 11434 11450
intro 11451
mp 11424 11425 11452
+ 571 5
= 11454 222
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 920 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
mp 232 1045 1045
intro 11465
intro 11466
mp 234 1045 11467
intro 11468
dne 11469
+ 5451 5
= 11471 561
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 2052 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
= 6 222
imp 11482 89
s 168
+ 11484 1
= 11485 561
imp 11486 89
all 11487
imp 11488 89
+ 571 168
= 11490 222
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
spec 11479 6 1045
imp 9250 89
s 222
+ 11500 1
= 11501 5
imp 11502 89
all 11503
imp 11504 89
imp 11499 11505
imp 2910 11506
spec 210 6 1045
spec 11507 222 11508
mp 4704 11509 1045
mp 11483 11510 1045
mp 11489 1045 11511
+ 227 6
= 11513 168
spec 11492 1 1045
+ 568 168
= 11516 1
s 228
s 5435
= 11519 193
refl 11518
law 11521
subst 11520 228 17 1045 11522
addS 227 5
law 11524
subst 11517 11518 168 11523 11525
mp 11514 11515 11526
intro 11527
mp 11494 11512 11528
intro 11529
mp 11497 11498 11530
intro 11531
mp 11481 1045 11532
intro 11533
+ 571 0
= 11535 222
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 6187 11540
imp 11541 89
spec 11479 0 1045
spec 220 112 1045
mp 6187 1045 11544
* 222 193
+ 11546 0
= 11547 168
spec 11537 193 1045
+ 5869 0
= 11550 1
+ 227 222
= 5713 1
+ 64 1
+ 64 168
= 11554 11555
= 1 561
subst 10956 6 222 1045 11185
refl 222
law 11559
subst 11557 222 6 11558 11560
+ 58 6
refl 11562
law 11563
subst 11556 6 222 11561 11564
subst 11553 11513 168 11526 11565
mulS 222 1
law 11567
add0 11546
law 11569
subst 11551 11546 11552 11568 11570
subst 11551 11552 168 11566 11571
mp 11548 11549 11572
intro 11573
mp 11539 11545 11574
intro 11575
mp 11542 11543 11576
intro 11577
mp 11481 1045 11578
intro 11579
mp 11483 11534 11580
intro 11581
dne 11582
mp 11481 1045 11583
intro 11584
gen 11585
mp 231 11470 11586
intro 11587
dne 11588
intro 11589
mp 234 1045 5602
intro 11591
dne 11592
mp 226 11590 11593
mp 11464 1045 11594
intro 11595
gen 11596
mp 237 1045 11597
intro 11598
dne 11599
intro 11600
gen 11601
mp 11413 11453 11602
gen 11603
mp 240 11401 11604
intro 11605
imp 97 220
spec 175 0 1045
spec 11607 1 11608
mp 97 11609 8310
gen 11610
mp 221 11606 11611
intro 11612
spec 3347 1 3348
spec 3380 5 11614
spec 2912 1 2913
mp 108 11616 1045
mp 187 11617 1045
mp 186 11615 11618
mp 204 11619 1045
mp 3329 3330 11620
intro 11621
dne 11622
intro 11623
intro 11624
gen 11625
gen 11626
mp 215 11613 11627
intro 11628
mp 192 10816 1045
= 562 112
imp 11631 89
all 11632
imp 11633 89
spec 11632 1 1045
+ 561 5
= 11636 1
= 1 133
refl 135
law 11639
subst 11638 135 17 1045 11640
subst 891 17 135 11641 2934
= 11636 128
+ 51 4508
+ 112 193
+ 127 6
= 1 11646
= 11646 1
+ 112 216
+ 127 6834
= 11650 1
+ 51 113
+ 51 4313
= 11653 216
spec 7072 1 7073
refl 11652
law 11656
subst 11654 113 4508 11655 11657
+ 127 216
+ 51 128
= 11659 11660
spec 7084 51 7085
spec 11661 1 11662
subst 11651 11652 11644 11658 11663
= 11646 128
refl 11645
law 11666
subst 11665 193 216 9302 11667
subst 11648 11649 11644 11664 11668
subst 11647 11645 11644 11669 11667
+ 7478 1
+ 6815 5
= 11672 1
+ 6815 1
= 11674 11660
spec 8690 112 8691
spec 11675 1 11676
subst 11673 11652 11644 11658 11677
= 11636 13
refl 665
law 11680
subst 11679 222 7478 7704 11681
subst 11637 11671 11644 11678 11682
subst 11637 11644 11645 11670 11683
subst 11643 193 5 10054 11684
subst 11637 135 17 11642 11685
mp 3375 11635 11686
intro 11687
mp 11634 1045 11688
intro 11689
gen 11690
mp 196 11630 11691
intro 11692
dne 11693
mp 3378 1045 11694
intro 11695
= 112 113
= 1 7690
refl 9258
law 11699
subst 11698 9258 17 9671 11700
subst 11697 0 1 10823 11701
subst 2099 25 5 1045 11702
mp 37 1045 11703
intro 11704
dne 11705
mp 3378 1045 11706
intro 11707
mp 192 11696 11708
intro 11709
dne 11710
mp 3378 1045 11711
intro 11712
gen 11713
mp 107 1045 11714
intro 11715
dne 11716
intro 11717
intro 11718
gen 11719
gen 11720
mp 211 11629 11721
intro 11722
imp 186 89
= 8 168
imp 11725 89
all 11726
imp 11727 89
imp 11724 11728
all 11729
imp 206 11730
all 11731
imp 97 89
imp 11733 10851
all 11734
ind 206
mp 97 1045 8310
intro 11737
dne 11738
intro 11739
gen 11740
mp 11735 11736 11741
= 25 222
imp 11743 89
all 11744
imp 11745 89
spec 175 1 1045
spec 174 17 11747
imp 10913 363
spec 11749 1 1045
= 562 6
imp 11751 89
all 11752
imp 11753 89
imp 635 11754
spec 175 17 1045
spec 11755 1 11756
mp 121 11757 1045
subst 2074 193 5 10054 11758
mp 3378 1045 11759
intro 11760
mp 326 11750 11761
mp 318 11748 11762
subst 10909 193 5 10054 11763
mp 11746 1045 11764
intro 11765
gen 11766
mp 196 11630 11767
intro 11768
dne 11769
mp 11728 1045 11770
intro 11771
spec 97 6 1045
subst 10834 0 1 10823 11773
mp 11728 1045 11774
intro 11775
mp 192 11772 11776
intro 11777
dne 11778
intro 11779
gen 11780
intro 11781
gen 11782
mp 11732 11742 11783
mp 207 11723 11784
intro 11785
= 193 0
imp 11787 89
= 6 193
imp 11789 89
all 11790
imp 11791 89
imp 11788 11792
imp 198 11793
all 11794
= 0 0
imp 11796 89
= 0 193
imp 11798 89
all 11799
imp 11800 89
imp 11797 11801
ind 198
refl 0
law 11804
mp 11796 1045 11805
intro 11806
dne 11807
intro 11808
mp 11802 11803 11809
= 193 193
spec 11790 1 1045
refl 193
law 11813
mp 11811 11812 11814
intro 11815
intro 11816
intro 11817
gen 11818
mp 11795 11810 11819
mp 199 11786 11820
intro 11821
mp 186 11615 1045
spec 110 1 1045
spec 109 5 11824
subst 839 5 1 1045 2870
mp 842 11825 11826
mp 204 11823 11827
mp 3329 3330 11828
intro 11829
intro 11830
gen 11831
gen 11832
mp 190 11822 11833
intro 11834
nz 1
law 11836
+ 5 193
= 11838 9256
+ 1 6
= 11840 9288
= 6 0
imp 11841 11842
+ 1 168
= 11844 13
= 168 5
imp 11845 11846
all 11847
spec 46 193 1045
spec 11848 0 11849
spec 11843 5 11850
+ 17 6
= 11852 1
= 1 9258
refl 9256
law 11855
subst 11854 9256 5 9262 11856
subst 9234 5 9256 11857 1045
+ 17 6834
= 11859 1
+ 17 216
= 11861 9244
spec 6925 51 6926
spec 11862 1 11863
subst 11860 8170 9231 9242 11864
= 11852 25
refl 11838
law 11867
subst 11866 193 216 9302 11868
subst 11853 8169 9231 11865 11869
subst 11853 9231 7 9277 11870
subst 11853 7 9256 11858 11871
mp 11839 11851 11872
mp 11787 11837 11873
mp 89 1045 11874
intro 11875
gen 11876
mp 179 1045 11877
intro 11878
dne 11879
intro 11880
gen 11881
mp 182 11835 11882
intro 11883
spec 11195 1 1045
+ 222 5
= 11886 193
= 1 135
refl 25
law 11889
subst 11888 25 5 1045 11890
subst 839 5 25 11891 2870
= 11886 1
+ 51 42
s 25
s 135
= 1 11896
= 11896 1
+ 42 51
+ 5 112
+ 11900 51
= 11901 1
+ 1 9235
spec 8171 17 8173
+ 1 9253
+ 5 7686
= 11906 8
refl 11905
law 11908
subst 11907 9253 9235 9666 11909
+ 11900 1
= 11911 6923
spec 22 17 6615
spec 11912 51 11913
subst 11902 11905 11903 11910 11914
subst 11902 11903 11894 11904 11915
s 42
= 1 11901
+ 42 0
s 11919
+ 11900 0
s 11921
= 11922 193
add0 42
law 11924
refl 11920
law 11926
subst 11923 11919 42 11925 11927
addS 42 0
law 11929
subst 11902 11920 11917 11928 11930
refl 11899
law 11932
subst 11918 11899 11917 11931 11933
= 11896 193
spec 4509 1 4510
refl 11895
law 11937
subst 11935 25 42 11936 11938
subst 11898 11917 11899 11934 11939
subst 11898 11899 11894 11916 11940
subst 11897 11895 11894 11941 11938
+ 7478 5
= 11943 1
+ 51 135
= 11945 216
refl 9244
law 11947
subst 11946 25 42 11936 11948
= 11671 11652
spec 8690 17 8691
spec 11950 1 11951
subst 11944 9244 11894 11949 11952
= 11886 13
refl 169
law 11955
subst 11954 168 9235 9681 11956
subst 11893 9243 11894 11953 11957
subst 11893 11894 11895 11942 11958
subst 11887 25 5 11892 11959
mp 170 11885 11960
intro 11961
mp 11197 1045 11962
intro 11963
gen 11964
mp 107 1045 11965
intro 11966
dne 11967
intro 11968
gen 11969
gen 11970
mp 176 11884 11971
intro 11972
spec 130 1 1045
+ 113 5
= 11975 18
= 7401 113
= 4313 112
imp 11977 11978
= 4176 8
= 4175 5
imp 11980 11981
all 11982
spec 40 113 1045
spec 11983 17 11984
spec 11979 5 11985
+ 4313 17
= 11987 1
+ 1 11900
+ 133 5
= 1 11990
= 11990 1
+ 17 127
+ 11993 5
= 11994 1
+ 5 4508
spec 32 112 6941
+ 17 4313
= 11998 25
refl 6923
law 12000
subst 11999 113 4508 11655 12001
+ 11993 1
+ 17 128
= 12003 12004
spec 6572 112 6573
spec 12005 1 12006
subst 11995 6923 11996 12002 12007
subst 11995 11996 11989 11997 12008
= 11990 13
spec 7072 5 7073
refl 159
law 12012
subst 12010 135 11900 12011 12013
subst 11992 11911 11989 12009 12014
subst 11991 159 11989 12015 12013
+ 4508 5
+ 5 127
+ 12018 17
= 12019 1
+ 1 135
+ 5 133
= 12022 8
refl 12021
law 12024
subst 12023 135 11900 12011 12025
+ 12018 1
= 12027 7093
spec 22 112 6615
spec 12028 5 12029
subst 12020 12021 11989 12026 12030
= 11987 42
refl 11975
law 12033
subst 12032 113 4508 11655 12034
subst 11988 12017 11989 12031 12035
subst 11988 11989 159 12016 12036
subst 11988 159 18 1045 12037
mp 11976 11986 12038
mp 114 11974 12039
intro 12040
mp 132 1045 12041
intro 12042
gen 12043
mp 162 1045 12044
intro 12045
dne 12046
intro 12047
gen 12048
gen 12049
gen 12050
mp 167 11973 12051
intro 12052
* 364 112
+ 12054 1
= 12055 146
imp 12056 89
all 12057
imp 12058 89
* 512 127
+ 12060 1
= 12061 12054
imp 12062 89
all 12063
imp 12064 89
+ 7309 7180
+ 12054 12066
= 12067 146
spec 12063 12066 1045
+ 7334 64
+ 12060 12070
= 12071 7827
= 1 6456
refl 475
law 12074
subst 12073 475 127 1045 12075
subst 773 127 475 12076 5406
* 6456 5
+ 7334 12078
+ 12060 12079
* 6456 1
= 12080 12081
= 1 4313
refl 113
law 12084
subst 12083 113 17 1045 12085
subst 891 17 113 12086 2934
= 12080 1
+ 7309 7449
+ 6496 12089
+ 64 12090
* 475 113
* 6456 4313
= 1 12093
= 12093 1
+ 5 364
* 12096 4508
+ 17 512
* 12098 12018
= 12099 1
+ 64 7309
+ 6496 7449
+ 12101 12102
+ 7333 7334
* 127 512
+ 6515 12105
+ 12104 12106
= 12107 1
+ 7309 12102
+ 64 12109
+ 7334 12106
+ 7333 12111
= 12112 7352
+ 7334 6542
+ 6515 8675
= 12114 12115
spec 9725 6496 9726
spec 12116 7449 12117
refl 12110
law 12119
subst 12113 12109 12090 12118 12120
+ 12104 1
+ 7333 8675
= 12122 12123
spec 7469 7309 7470
spec 12124 12102 12125
subst 12108 12110 12091 12121 12126
* 5 4508
* 364 4508
+ 12128 12129
* 17 12018
* 512 12018
+ 12131 12132
= 12133 1
+ 12101 12129
+ 12104 12132
= 12136 12122
= 12132 1
+ 6831 12054
+ 7153 12060
= 12140 1
+ 6496 12054
+ 6515 12060
= 12143 6542
spec 7160 112 7161
refl 12142
law 12146
subst 12144 12054 7449 12145 12147
+ 1 12060
= 12140 12149
refl 12139
law 12151
subst 12150 6831 6496 7162 12152
subst 12141 12142 12102 12148 12153
* 512 8
+ 7153 7159
= 12155 12156
* 519 8
* 519 5
+ 12159 9869
= 12158 12160
all 12161
spec 74 364 1045
spec 12162 1 12163
spec 12157 112 12164
subst 12138 12139 12102 12154 12165
refl 12135
law 12167
subst 12137 12129 12102 12166 12168
+ 1 12132
= 12133 12170
= 12131 1
+ 59 7309
+ 69 7334
= 12174 9545
refl 12173
law 12176
subst 12175 59 64 8735 12177
spec 6683 1 6684
spec 72 112 12179
subst 12172 12173 12101 12178 12180
refl 12130
law 12182
subst 12171 12128 12101 12181 12183
subst 12134 12135 12103 12169 12184
* 12098 1
+ 70 7159
= 12186 12187
* 135 1
+ 292 59
= 12189 12190
all 12191
spec 80 5 1045
spec 12192 364 12193
spec 12188 4508 12194
subst 12100 12130 12103 12185 12195
subst 12100 12103 12091 12127 12196
* 12096 113
* 12098 4313
= 12199 12186
refl 12198
law 12201
subst 12200 113 4508 11655 12202
* 1 4313
= 12093 12204
spec 6777 5 6778
refl 12092
law 12207
subst 12205 475 12096 12206 12208
subst 12095 12198 12097 12203 12209
subst 12095 12097 12091 12197 12210
subst 12094 12092 12091 12211 12208
+ 6496 7309
+ 64 12213
+ 7449 12214
+ 6515 7334
+ 7333 12216
+ 12105 12217
= 12218 1
+ 7449 12213
+ 64 12220
+ 12105 12216
+ 7333 12222
= 12223 7352
= 12222 1
+ 7449 7309
+ 6496 12226
+ 12105 7334
+ 6515 12228
= 12229 6542
+ 12105 1
+ 1 12105
= 12231 12232
spec 15 7449 1045
spec 12233 7309 12234
refl 12227
law 12236
subst 12230 12226 12089 12235 12237
+ 12105 6542
+ 6515 12231
= 12239 12240
* 364 519
+ 12242 8
+ 12242 1
+ 5 12244
= 12243 12245
all 12246
spec 34 7449 1045
spec 12247 6496 12248
spec 12241 7309 12249
subst 12225 12227 12090 12238 12250
refl 12221
law 12252
subst 12224 12220 12090 12251 12253
+ 12105 7352
+ 7333 12231
= 12255 12256
spec 12247 64 12248
spec 12257 12213 12258
subst 12219 12221 12091 12254 12259
* 475 1
+ 7309 12261
+ 7449 12262
+ 12105 12079
= 12264 12231
= 12079 1
+ 64 6496
+ 7309 12267
+ 7333 6515
+ 7334 12269
= 12270 1
+ 7309 6496
+ 64 12272
+ 7334 6515
+ 7333 12274
= 12275 7352
spec 9546 6496 9547
refl 12273
law 12278
subst 12276 12272 12213 12277 12279
+ 7334 7352
= 12281 12123
spec 9725 64 9726
spec 12282 6496 12283
subst 12271 12273 12214 12280 12284
= 12079 8675
= 12078 1
* 12096 1
* 12098 5
= 12289 1
+ 59 6831
+ 69 7153
= 12292 1
+ 64 6831
+ 7333 7153
= 12295 7352
refl 12294
law 12297
subst 12296 6831 6496 7162 12298
= 12292 7166
refl 12291
law 12301
subst 12300 59 64 8735 12302
subst 12293 12294 12267 12299 12303
spec 12188 1 12194
subst 12290 12291 12267 12304 12305
= 12078 64
refl 12261
law 12308
subst 12307 475 12096 12206 12309
subst 12287 12288 12267 12306 12310
refl 12262
law 12312
subst 12286 12261 12267 12311 12313
subst 12266 12268 12214 12285 12314
refl 12263
law 12316
subst 12265 12262 12214 12315 12317
+ 1 12079
= 12080 12319
+ 12054 12262
refl 12321
law 12322
subst 12320 12054 7449 12145 12323
subst 12088 12263 12215 12318 12324
subst 12088 12215 12091 12260 12325
subst 12088 12091 12092 12212 12326
subst 12082 113 17 12087 12327
subst 12072 475 127 12077 12328
mp 12068 12069 12329
intro 12330
mp 12065 1045 12331
intro 12332
gen 12333
mp 116 1045 12334
intro 12335
dne 12336
mp 12059 1045 12337
intro 12338
gen 12339
mp 131 1045 12340
intro 12341
dne 12342
intro 12343
intro 12344
gen 12345
gen 12346
gen 12347
gen 12348
mp 158 12053 12349
intro 12350
+ 364 112
+ 12352 1
= 12353 133
imp 12354 89
all 12355
imp 12356 89
+ 512 127
+ 12358 1
= 12359 12352
imp 12360 89
all 12361
imp 12362 89
+ 12352 8
= 12364 133
spec 12361 8 1045
+ 12358 18
= 12367 4508
+ 6456 1
= 12367 12369
= 12367 1
+ 112 364
+ 5 12372
+ 1 12373
+ 475 113
+ 6456 4313
= 1 12376
= 12376 1
+ 12096 4508
+ 12098 12018
= 12380 1
+ 1 12372
+ 5 12382
spec 32 12372 6941
+ 364 4508
+ 5 12385
+ 512 12018
+ 17 12387
= 12388 25
= 12387 1
+ 1 12352
+ 5 12358
= 12392 8
spec 6777 112 6778
refl 12391
law 12395
subst 12393 12352 12372 12394 12396
+ 512 8
+ 5 1239
= 12398 12399
+ 519 8
+ 5 1244
= 12401 12402
all 12403
spec 34 364 1045
spec 12404 1 12405
spec 12400 112 12406
subst 12390 12391 12382 12397 12407
refl 12386
law 12409
subst 12389 12385 12382 12408 12410
+ 12098 1
+ 17 1239
= 12412 12413
spec 6572 364 6573
spec 12414 4508 12415
subst 12381 12386 12383 12411 12416
subst 12381 12383 12374 12384 12417
+ 12096 113
+ 12098 4313
= 12420 12412
refl 12419
law 12422
subst 12421 113 4508 11655 12423
+ 1 4313
= 12376 12425
refl 12375
law 12427
subst 12426 475 12096 12206 12428
subst 12378 12419 12379 12424 12429
subst 12378 12379 12374 12418 12430
subst 12377 12375 12374 12431 12428
+ 12372 13
+ 127 512
+ 12434 6624
= 12435 1
+ 1 12096
+ 112 12437
+ 5 12098
+ 127 12439
= 12440 1
+ 112 12096
+ 1 12442
+ 127 12098
+ 5 12444
= 12445 8
+ 127 25
= 12447 12004
spec 7084 5 7085
spec 12448 364 12449
refl 12443
law 12451
subst 12446 12442 12373 12450 12452
spec 7094 12096 7095
subst 12441 12443 12374 12453 12454
+ 364 13
+ 112 12456
+ 512 6624
+ 127 12458
= 12459 128
= 12458 1
+ 1 475
+ 5 6456
= 12463 8
refl 12462
law 12465
subst 12464 475 12096 12206 12466
spec 12400 5 12406
subst 12461 12462 12437 12467 12468
refl 12457
law 12470
subst 12460 12456 12437 12469 12471
+ 12434 1
+ 127 1239
= 12473 12474
+ 475 1
= 12476 7081
all 12477
spec 23 112 1045
spec 12478 364 12479
spec 12475 13 12480
subst 12436 12457 12438 12472 12481
subst 12436 12438 12374 12455 12482
+ 12372 8
+ 12434 18
= 12485 12473
refl 12484
law 12487
subst 12486 8 13 6883 12488
+ 1 18
= 12367 12490
refl 12364
law 12492
subst 12491 12352 12372 12394 12493
subst 12371 12484 12433 12489 12494
subst 12371 12433 12374 12483 12495
subst 12371 12374 12375 12432 12496
subst 12370 113 17 12087 12497
subst 12368 475 127 12077 12498
mp 12365 12366 12499
intro 12500
mp 12363 1045 12501
intro 12502
gen 12503
mp 116 1045 12504
intro 12505
dne 12506
mp 12357 1045 12507
intro 12508
gen 12509
mp 131 1045 12510
intro 12511
dne 12512
intro 12513
intro 12514
gen 12515
gen 12516
gen 12517
gen 12518
mp 145 12351 12519
intro 12520
= 7092 17
spec 11107 8 1045
+ 364 18
= 12524 1
= 12524 13
= 1 4175
subst 12527 4313 112 1045 4320
refl 112
law 12529
subst 971 112 4313 12528 12530
+ 1 12018
+ 4175 5
= 1 12533
= 12533 1
+ 4505 5
= 12536 1
+ 5 5437
spec 32 127 6941
+ 17 475
= 12540 25
spec 6848 1 6849
refl 7093
law 12543
subst 12541 128 5437 12542 12544
+ 4505 1
+ 17 1909
= 12546 12547
spec 6572 127 6573
spec 12548 1 12549
subst 12537 7093 12538 12545 12550
subst 12537 12538 12532 12539 12551
= 12533 13
spec 6848 5 6849
refl 7401
law 12555
subst 12553 4313 12018 12554 12556
subst 12535 12027 12532 12552 12557
subst 12534 7401 12532 12558 12556
+ 127 13
+ 364 6624
= 12561 1
+ 5 4175
= 12563 8
refl 12425
law 12565
subst 12564 4313 12018 12554 12566
all 12400
spec 34 127 1045
spec 12568 1 12569
spec 7083 5 12570
subst 12562 12425 12532 12567 12571
= 12524 1909
refl 7092
law 12574
subst 12573 8 13 6883 12575
subst 12525 12560 12532 12572 12576
subst 12525 12532 7401 12559 12577
subst 12526 4313 112 12531 12578
subst 12525 113 17 12087 12579
mp 12522 12523 12580
intro 12581
mp 11109 1045 12582
intro 12583
gen 12584
mp 116 1045 12585
intro 12586
dne 12587
mp 6124 1045 12588
intro 12589
gen 12590
mp 116 1045 12591
intro 12592
dne 12593
intro 12594
intro 12595
gen 12596
gen 12597
gen 12598
mp 126 12521 12599
intro 12600
= 9256 1
spec 106 0 1045
= 9258 1
subst 12604 5 1 1045 9262
mp 12602 12603 12605
intro 12606
intro 12607
gen 12608
gen 12609
mp 111 12601 12610
intro 12611
= 9283 193
spec 100 51 1045
= 1 6
subst 12615 193 216 9302 11814
subst 9287 216 193 12616 9285
mp 12613 12614 12617
intro 12618
gen 12619
mp 103 12612 12620
intro 12621
spec 95 1 1045
spec 3 1 1045
mp 3 12623 12624
intro 12625
gen 12626
mp 98 12622 12627
intro 12628
= 9288 1
spec 90 0 1045
mp 12630 12631 9292
intro 12632
gen 12633
mp 93 12629 12634
intro 12635
* 69 193
* 5 193
* 17 12638
= 12637 12639
imp 84 12640
all 12641
* 59 0
* 1 0
* 5 12644
= 12643 12645
ind 84
* 69 0
= 12648 1
* 5 0
* 17 0
= 12651 70
= 1 12650
mul0 1
law 12654
refl 12644
law 12656
subst 12653 12644 0 12655 12657
refl 12650
law 12659
subst 12652 0 12644 12658 12660
= 1 12651
mul0 5
law 12663
subst 12662 12650 0 12664 12660
subst 10817 12650 12645 12661 12665
mul0 59
law 12667
subst 12649 0 12645 12666 12668
mp 12646 12647 12669
* 348 6
= 12671 1
+ 82 69
* 348 5
+ 12674 348
= 12675 1
+ 83 69
+ 9976 348
= 12678 1
+ 59 5
* 17 12680
+ 69 17
* 112 12682
= 12683 292
* 17 6
= 1 12685
mulS 5 1
law 12687
refl 12638
law 12689
subst 12686 12638 12680 12688 12690
refl 12681
law 12692
subst 12684 12680 12638 12691 12693
= 1 12683
+ 69 1
* 112 12696
+ 9976 292
= 12697 12698
spec 7537 59 7538
spec 12699 5 12700
subst 12695 12681 12677 12701 12693
subst 12679 12681 12639 12694 12702
= 12675 9040
refl 12673
law 12705
subst 12704 82 83 1045 12706
subst 12676 12677 12639 12703 12707
mulS 69 1
law 12709
subst 12672 12673 12639 12708 12710
intro 12711
gen 12712
mp 12642 12670 12713
gen 12714
gen 12715
mp 87 12636 12716
intro 12717
+ 112 17
* 12719 5
= 12720 1
* 1 18
* 5 12719
= 12723 1
+ 8643 64
+ 7309 7333
= 12726 1
+ 70 64
+ 148 7333
+ 148 1
= 12729 12730
spec 66 1 1045
spec 65 5 12732
refl 12728
law 12734
subst 12731 64 59 12733 12735
+ 1 7333
= 12726 12737
spec 65 17 12732
refl 12725
law 12740
subst 12738 8643 70 12739 12741
subst 12727 12728 77 12736 12742
* 5 113
+ 7309 59
= 12744 12745
spec 73 17 6720
spec 12746 5 12747
subst 12724 12725 77 12743 12748
* 12719 1
* 1 12719
= 12750 12751
spec 66 18 1045
spec 12752 1 12753
subst 12721 12722 77 12749 12754
gen 12755
gen 12756
gen 12757
mp 81 12718 12758
intro 12759
* 17 11838
* 17 193
+ 69 12762
= 12761 12763
imp 72 12764
all 12765
* 5 9288
+ 59 12650
= 12767 12768
ind 72
* 17 9256
= 12771 1
= 69 1
+ 59 0
+ 69 0
= 12775 12696
refl 12774
law 12777
subst 12776 0 12650 12665 12778
= 1 12775
add0 59
law 12781
subst 12780 12774 59 12782 12778
subst 12773 12774 12768 12779 12783
= 12771 70
refl 12767
law 12786
subst 12785 9288 1 9292 12787
subst 12772 59 12768 12784 12788
mp 12769 12770 12789
* 112 11852
= 12791 1
* 17 9
s 18
* 112 12794
= 12795 1
+ 68 17
* 112 18
+ 12798 112
= 12799 1
+ 71 17
+ 348 148
+ 12802 112
= 12803 1
+ 70 17
+ 69 12805
+ 148 112
+ 348 12807
+ 348 1
= 12808 12809
* 112 6
= 1 12811
mulS 17 1
law 12813
refl 12762
law 12815
subst 12812 12762 12805 12814 12816
refl 12806
law 12818
subst 12810 12805 12762 12817 12819
+ 12802 1
+ 348 12730
= 12821 12822
+ 7304 5
+ 12824 1
+ 7304 8
= 12825 12826
all 12827
spec 23 69 1045
spec 12828 70 12829
spec 12823 17 12830
subst 12804 12806 12763 12820 12831
= 12799 4508
refl 12797
law 12834
subst 12833 68 71 1045 12835
subst 12800 12801 12763 12832 12836
mulS 17 8
law 12838
subst 12796 12797 12763 12837 12839
= 12791 292
addS 5 1
law 12842
refl 12761
law 12844
subst 12841 11838 9 12843 12845
subst 12792 12793 12763 12840 12846
intro 12847
gen 12848
mp 12766 12790 12849
gen 12850
gen 12851
mp 75 12760 12852
intro 12853
= 12638 11317
imp 65 12855
all 12856
= 12644 48
ind 65
= 12650 1
* 0 5
= 1 12861
spec 49 1 1045
refl 48
law 12864
subst 12862 48 0 12863 12865
subst 12860 0 48 12866 12655
mp 12858 12859 12867
= 12685 1
= 12682 1
+ 64 5
* 6 17
= 1 12872
spec 62 1 1045
spec 61 5 12874
refl 11317
law 12876
subst 12873 11317 12871 12875 12877
= 12682 42
refl 12680
law 12880
subst 12879 59 64 1045 12881
subst 12870 12871 11317 12878 12882
subst 12869 12680 11317 12883 12688
intro 12884
gen 12885
mp 12857 12868 12886
gen 12887
mp 67 12854 12888
intro 12889
* 6 193
+ 12638 193
= 12891 12892
imp 61 12893
all 12894
+ 12644 0
= 11435 12896
ind 61
= 11439 1
+ 12650 0
= 1 12900
add0 12644
law 12902
refl 12896
law 12904
subst 12901 12896 12644 12903 12905
subst 10817 12644 12896 12906 12658
subst 12899 0 12896 12907 11443
mp 12897 12898 12908
* 168 6
= 12910 1
+ 9510 168
= 12912 1
+ 60 6
+ 69 5
+ 12915 168
= 12916 1
+ 60 5
s 12918
+ 12915 17
s 12920
= 12921 1
+ 12680 1
s 12923
+ 12682 5
s 12925
= 12926 1
+ 12680 193
+ 12682 6
= 12929 11840
refl 12928
law 12931
subst 12930 12680 12638 12691 12932
= 1 12929
addS 12680 1
law 12935
subst 12934 12928 12924 12936 12932
subst 12927 12928 12892 12933 12937
= 12921 193
+ 12915 1
+ 12696 5
= 12940 12941
+ 445 1
+ 12809 5
= 12943 12944
all 12945
spec 29 59 1045
spec 12946 1 12947
spec 12942 5 12948
refl 12919
law 12950
subst 12939 12918 12923 12949 12951
subst 12922 12924 12892 12938 12952
addS 60 5
law 12954
subst 12917 12919 12892 12953 12955
= 12912 11844
subst 12957 58 60 1045 11564
subst 12913 12914 12892 12956 12958
mulS 6 1
law 12960
subst 12911 11562 12892 12959 12961
intro 12962
gen 12963
mp 12895 12909 12964
gen 12965
mp 63 12890 12966
intro 12967
* 51 193
= 12969 193
imp 56 12970
all 12971
* 51 0
= 12973 0
ind 56
mul0 51
law 12976
mp 12974 12975 12977
* 51 6
= 12979 1
+ 55 51
+ 7142 51
= 12982 1
+ 55 0
s 12984
+ 7142 0
s 12986
= 12987 1
s 55
s 7142
= 12990 193
refl 12989
law 12992
subst 12991 55 1 1045 12993
= 12987 193
add0 55
law 12996
refl 12985
law 12998
subst 12995 12984 55 12997 12999
subst 12988 12989 193 12994 13000
addS 55 0
law 13002
subst 12983 12985 193 13001 13003
mulS 51 1
law 13005
subst 12980 12981 193 13004 13006
intro 13007
gen 13008
mp 12972 12978 13009
mp 57 12968 13010
intro 13011
= 6666 1
+ 12644 1
+ 12650 5
= 13015 1
= 13015 13
refl 13014
law 13018
subst 13017 12644 0 12655 13019
subst 13016 2 1 12624 13020
mulS 1 0
law 13022
subst 13013 13014 1 13021 13023
gen 13024
mp 54 13012 13025
intro 13026
* 0 193
= 13028 0
imp 49 13029
all 13030
* 0 0
= 13032 0
ind 49
mul0 0
law 13035
mp 13033 13034 13036
* 0 6
= 13038 1
+ 48 0
+ 12861 0
= 13041 1
add0 48
law 13043
subst 13042 48 0 1045 13044
mulS 0 1
law 13046
subst 13039 13040 0 13045 13047
intro 13048
gen 13049
mp 13031 13037 13050
mp 50 13027 13051
intro 13052
= 113 25
imp 13054 2226
= 128 8
imp 13056 2141
all 13057
spec 40 17 1045
spec 13058 5 13059
spec 13055 1 13060
= 135 1
= 11900 1
spec 14 5 9284
subst 13063 13 8 13064 1045
subst 13062 42 8 13065 11936
mp 36 13061 13066
intro 13067
gen 13068
gen 13069
gen 13070
mp 47 13053 13071
intro 13072
+ 17 193
= 13074 11838
imp 13075 37
imp 38 13076
all 13077
= 9256 9288
imp 13079 104
ind 38
subst 12604 9288 1 9292 1045
subst 2243 9256 1 13082 11857
intro 13083
mp 13080 13081 13084
= 11895 9
inj 25 8
law 13087
+ 112 6
= 13089 1
subst 13090 11838 9 12843 1045
= 1 13089
addS 17 1
law 13093
refl 13074
law 13095
subst 13092 13074 11895 13094 13096
subst 11898 13074 9 13091 13097
mp 13086 13088 13098
mp 36 1045 13099
intro 13100
intro 13101
gen 13102
mp 13078 13085 13103
gen 13104
gen 13105
mp 41 13073 13106
intro 13107
+ 112 18
= 13109 1
+ 12719 5
= 13111 1
+ 6624 1
+ 17 112
+ 13114 1
= 13115 7379
spec 6572 17 6573
spec 13116 1 13117
= 13111 13
spec 4509 5 4510
refl 19
law 13121
subst 13119 18 6624 13120 13122
subst 13112 13113 31 13118 13123
= 1 13111
+ 12719 1
= 13126 7378
spec 7403 5 7404
spec 13127 1 13128
subst 13125 19 20 13129 13122
subst 13110 19 31 13124 13130
gen 13131
gen 13132
gen 13133
mp 35 13108 13134
intro 13135
+ 17 13
+ 135 17
= 1 13138
spec 7403 1 7404
spec 6571 5 13140
refl 26
law 13142
subst 13139 26 13137 13141 13143
= 13109 113
refl 20
law 13146
subst 13145 8 13 6883 13147
subst 13110 13137 26 13144 13148
subst 13112 20 26 13149 13129
gen 13150
gen 13151
gen 13152
mp 30 13136 13153
intro 13154
+ 18 193
+ 17 11838
= 13156 13157
imp 21 13158
all 13159
+ 8 0
+ 5 9288
= 13161 13162
ind 21
+ 18 0
= 13165 1
= 18 25
= 1 9256
refl 9288
law 13169
subst 13168 9288 1 9292 13170
refl 8
law 13172
subst 13167 1 9288 13171 13173
add0 8
law 13175
subst 13166 8 13162 13174 13176
mp 13163 13164 13177
+ 12719 6
= 13179 1
s 19
s 13111
= 13182 1
s 20
s 13109
= 13185 1
+ 17 9
+ 112 12794
= 13188 113
= 1 11852
subst 13190 11838 9 12843 11868
refl 13187
law 13192
subst 13189 9 11838 13191 13193
= 1 13188
addS 17 8
law 13196
subst 13195 13187 13184 13197 13193
subst 13186 13187 13157 13194 13198
= 13182 193
refl 13181
law 13201
subst 13200 19 20 1045 13202
subst 13183 13184 13157 13199 13203
addS 18 1
law 13205
subst 13180 13181 13157 13204 13206
intro 13207
gen 13208
mp 13160 13178 13209
gen 13210
gen 13211
mp 24 13155 13212
intro 13213
= 11838 9226
imp 14 13215
all 13216
= 9288 2
ind 14
+ 0 5
= 1 13220
refl 2
law 13222
subst 13221 2 1 12624 13223
subst 12602 1 2 13224 9292
mp 13218 13219 13225
= 12794 1
s 13
= 1 9229
spec 11 1 1045
spec 10 5 13230
subst 13229 9226 13228 13231 9304
= 12794 193
refl 9
law 13234
subst 13233 8 13 1045 13235
subst 13227 13228 9226 13232 13236
subst 11853 9 9226 13237 12843
intro 13238
gen 13239
mp 13217 13226 13240
gen 13241
mp 16 13214 13242
intro 13243
+ 6 193
s 11838
= 13245 13246
imp 10 13247
all 13248
+ 193 0
= 13250 9289
ind 10
+ 6 0
= 13253 1
subst 11789 1 9288 13171 11814
add0 193
law 13256
subst 13254 193 9289 13255 13257
mp 13251 13252 13258
+ 168 6
= 13260 1
s 7
s 9232
= 13263 1
s 9
s 12794
= 13266 193
refl 13265
law 13268
subst 13267 9 11838 13191 13269
= 13263 193
refl 13262
law 13272
subst 13271 7 9 1045 13273
subst 13264 13265 13246 13270 13274
addS 6 1
law 13276
subst 13261 13262 13246 13275 13277
intro 13278
gen 13279
mp 13249 13259 13280
gen 13281
mp 12 13244 13282
intro 13283
+ 0 193
= 13285 193
imp 3 13286
all 13287
+ 0 0
= 13289 0
ind 3
add0 0
law 13292
mp 13290 13291 13293
+ 0 6
= 13295 1
s 2
s 13220
= 13298 193
refl 13297
law 13300
subst 13299 2 1 1045 13301
addS 0 1
law 13303
subst 13296 13297 193 13302 13304
intro 13305
gen 13306
mp 13288 13294 13307
mp 4 13284 13308"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → ((∀ n7 : Nat, (((n4 + n7) = n0) → False)) → False)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n0)) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n1)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n8) * n6))) + n9)))) → (n7 = n8)))))))) → (∃ n7 : Nat, ((n4 + n7) = n0))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n1))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n0))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n1))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0)))))))))) :=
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
