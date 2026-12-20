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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n2
v n3
* 5 6
v n0
+ 7 8
= 9 0
imp 10 3
all 11
imp 12 3
s 6
+ 14 8
s 1
+ 0 16
= 15 17
imp 18 3
all 19
imp 20 3
imp 13 21
imp 4 22
all 23
all 24
all 25"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
* 101 17
+ 107 1
* 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
s 17
+ 120 1
= 121 6
imp 122 68
all 123
imp 124 68
imp 82 125
all 126
all 127
= 1 0
imp 129 68
s 1
= 5 131
imp 132 68
all 133
imp 134 68
imp 130 135
all 136
imp 78 68
= 121 5
imp 139 68
all 140
imp 141 68
imp 138 142
imp 82 143
all 144
all 145
+ 39 1
= 147 5
imp 148 68
all 149
imp 150 68
= 25 54
imp 152 68
all 153
imp 154 68
imp 151 155
all 156
all 157
+ 5 39
= 7 159
imp 160 68
all 161
imp 162 68
s 86
+ 164 1
= 165 6
imp 166 68
all 167
imp 168 68
s 101
+ 170 1
= 171 120
imp 172 68
all 173
imp 174 68
= 171 5
imp 176 68
all 177
imp 178 68
imp 142 179
imp 175 180
+ 1 39
v n5
s 183
+ 184 1
= 185 17
imp 186 68
all 187
imp 188 68
= 185 5
imp 190 68
all 191
imp 192 68
imp 82 193
imp 189 194
all 195
hyp
spec 99 120 197
spec 196 131 198
spec 181 182 199
= 102 5
imp 201 68
all 202
imp 203 68
= 171 6
imp 205 68
all 206
imp 207 68
imp 204 208
spec 127 17 197
spec 209 1 210
* 17 86
+ 212 1
= 213 5
imp 214 68
all 215
imp 216 68
= 87 212
imp 218 68
all 219
imp 220 68
* 86 101
= 102 222
imp 223 68
all 224
imp 225 68
+ 222 1
= 227 5
imp 228 68
all 229
imp 230 68
imp 231 204
imp 226 232
+ 183 1
= 234 17
imp 235 68
all 236
imp 237 68
= 234 5
imp 239 68
all 240
imp 241 68
imp 82 242
imp 238 243
all 244
* 5 17
spec 99 17 197
spec 245 246 247
spec 233 1 248
= 87 86
imp 250 68
all 251
imp 252 68
= 102 101
imp 254 68
all 255
imp 256 68
imp 204 204
imp 257 258
spec 245 17 247
spec 259 246 260
= 17 17
= 86 1
imp 263 204
spec 84 17 197
spec 264 17 265
refl 17
law 267
mp 262 266 268
mp 253 261 269
* 86 17
+ 271 1
= 272 212
imp 273 68
all 274
imp 275 68
= 87 271
imp 277 68
all 278
imp 279 68
* 101 86
= 102 281
imp 282 68
all 283
imp 284 68
+ 281 1
= 286 5
imp 287 68
all 288
imp 289 68
imp 290 204
imp 285 291
spec 245 54 247
spec 292 246 293
= 147 17
imp 295 68
all 296
imp 297 68
* 101 5
= 102 299
imp 300 68
all 301
imp 302 68
imp 151 303
spec 157 17 197
spec 304 5 305
= 0 5
imp 307 68
= 2 17
imp 309 68
all 310
imp 311 68
= 0 1
imp 313 68
imp 314 151
imp 76 315
spec 145 0 197
spec 316 5 317
spec 76 5 197
mp 312 318 319
= 5 0
refl 0
law 322
subst 129 0 5 197 323
mp 321 197 324
intro 325
mp 308 320 326
mp 298 306 327
mp 280 294 328
= 54 246
= 271 1
imp 331 290
spec 84 54 197
spec 332 246 333
* 86 1
* 1 86
= 335 336
spec 51 17 197
spec 337 5 338
mp 330 334 339
mp 276 329 340
mp 221 270 341
mp 221 249 342
mp 217 343 197
mp 95 211 344
mp 169 200 345
+ 131 0
= 347 182
spec 161 0 197
+ 6 0
= 350 1
= 1 159
spec 15 1 197
spec 14 39 353
refl 182
law 355
subst 352 182 147 354 356
+ 147 0
add0 147
law 359
+ 1 0
= 350 361
= 6 1
= 159 1
s 361
+ 5 0
s 366
= 367 131
add0 1
law 369
refl 365
law 371
subst 368 361 1 370 372
addS 1 0
law 374
subst 364 365 131 373 375
subst 352 182 131 376 356
subst 363 182 147 354 377
refl 347
law 379
subst 362 131 147 378 380
subst 351 358 147 360 381
subst 351 147 182 357 382
mp 348 349 383
intro 384
mp 163 346 385
intro 386
intro 387
gen 388
gen 389
gen 390
intro 391
* 17 39
+ 393 1
= 394 54
imp 395 68
all 396
imp 397 68
= 25 393
imp 399 68
all 400
imp 401 68
* 86 39
= 87 403
imp 404 68
all 405
imp 406 68
+ 403 1
= 408 5
imp 409 68
all 410
imp 411 68
imp 412 95
imp 407 413
= 102 17
imp 415 68
all 416
imp 417 68
imp 82 204
imp 418 419
all 420
* 5 39
spec 99 5 197
spec 421 422 423
spec 414 44 424
= 5 422
= 17 1
imp 427 95
spec 84 5 197
spec 428 422 429
= 1 393
spec 41 5 197
refl 422
law 433
subst 431 422 5 432 434
mp 426 430 435
mp 402 425 436
= 25 17
imp 438 68
all 439
imp 440 68
= 408 109
imp 442 68
all 443
imp 444 68
imp 151 445
imp 253 446
= 108 299
imp 448 68
all 449
imp 450 68
imp 82 451
imp 257 452
all 453
= 234 86
imp 455 68
all 456
imp 457 68
* 183 17
+ 459 1
= 460 109
imp 461 68
all 462
imp 463 68
imp 82 464
imp 458 465
all 466
all 467
spec 118 5 197
spec 468 5 469
spec 454 39 470
spec 447 1 471
spec 71 5 197
mp 441 472 473
mp 151 474 197
mp 398 437 475
intro 476
gen 477
gen 478
mp 158 392 479
intro 480
= 165 17
imp 482 68
all 483
imp 484 68
spec 136 1 197
mp 130 486 197
= 171 86
imp 488 68
all 489
imp 490 68
spec 489 1 197
+ 170 5
= 493 1
+ 86 5
= 1 86
+ 101 17
= 1 497
refl 495
law 499
subst 498 495 17 197 500
subst 496 17 495 501 268
= 493 102
= 1 17
refl 5
law 505
subst 504 5 131 197 506
+ 1 86
+ 39 508
+ 86 131
+ 101 6
= 1 511
= 511 1
+ 86 147
+ 39 5
+ 101 515
= 516 1
+ 39 87
+ 101 5
+ 39 519
= 520 147
+ 1 101
= 102 522
spec 15 86 197
spec 523 1 524
refl 518
law 526
subst 521 87 508 525 527
+ 101 147
+ 39 102
= 529 530
+ 183 8
+ 5 234
= 532 533
all 534
spec 34 86 197
spec 535 39 536
spec 531 1 537
subst 517 518 509 528 538
= 511 102
refl 510
law 541
subst 540 131 147 378 542
subst 513 514 509 539 543
subst 512 510 509 544 542
+ 39 86
+ 546 1
+ 39 101
+ 548 5
= 549 1
+ 548 1
= 551 530
+ 515 1
+ 39 8
= 553 554
all 555
spec 23 39 197
spec 556 86 557
spec 552 1 558
subst 550 518 509 528 559
= 493 13
= 170 1
+ 86 39
spec 523 39 524
+ 101 39
= 1 565
= 565 1
+ 86 0
s 568
+ 101 0
s 570
= 571 131
add0 86
law 573
refl 569
law 575
subst 572 568 86 574 576
addS 86 0
law 578
subst 567 569 164 577 579
refl 563
law 581
subst 566 563 164 580 582
subst 562 563 546 564 583
refl 165
law 585
subst 561 164 546 584 586
subst 494 547 509 560 587
subst 494 509 510 545 588
subst 503 131 5 507 589
subst 494 495 17 502 590
mp 482 492 591
intro 592
mp 491 197 593
intro 594
gen 595
mp 134 487 596
intro 597
dne 598
mp 485 197 599
intro 600
= 17 5
= 86 87
= 1 5
refl 1
law 605
subst 604 1 0 197 606
= 1 568
+ 17 0
add0 17
law 610
refl 609
law 612
subst 608 609 17 611 613
subst 603 0 1 607 614
subst 263 25 5 197 615
mp 602 197 616
intro 617
dne 618
mp 485 197 619
intro 620
mp 130 601 621
intro 622
dne 623
mp 485 197 624
intro 625
gen 626
mp 81 197 627
intro 628
dne 629
intro 630
intro 631
gen 632
gen 633
mp 146 481 634
intro 635
= 131 0
imp 637 68
= 6 131
imp 639 68
all 640
imp 641 68
imp 638 642
imp 136 643
all 644
= 0 0
imp 646 68
= 0 131
imp 648 68
all 649
imp 650 68
imp 647 651
ind 136
mp 646 197 323
intro 654
dne 655
intro 656
mp 652 653 657
= 131 131
spec 640 1 197
refl 131
law 661
mp 659 660 662
intro 663
intro 664
intro 665
gen 666
mp 645 658 667
mp 137 636 668
intro 669
= 165 120
imp 671 68
all 672
imp 673 68
spec 672 1 197
+ 164 5
= 676 131
= 1 495
refl 25
law 679
subst 678 25 5 197 680
subst 504 5 25 681 506
= 676 1
+ 1 17
+ 39 684
s 25
s 495
= 1 687
= 687 1
+ 684 39
+ 5 86
+ 691 39
= 692 1
+ 39 17
+ 1 694
+ 5 147
= 696 554
spec 34 1 197
spec 33 39 698
spec 697 17 699
+ 17 39
+ 1 701
+ 5 563
= 703 8
= 87 508
spec 15 17 197
spec 705 39 706
refl 702
law 708
subst 704 701 694 707 709
+ 691 1
+ 5 87
= 711 712
spec 23 1 197
spec 22 17 714
spec 713 39 715
subst 693 702 695 710 716
subst 693 695 685 700 717
s 684
= 1 692
+ 684 0
s 721
+ 691 0
s 723
= 724 131
add0 684
law 726
refl 722
law 728
subst 725 721 684 727 729
addS 684 0
law 731
subst 693 722 719 730 732
refl 690
law 734
subst 720 690 719 733 735
= 687 131
spec 705 1 706
refl 686
law 739
subst 737 25 684 738 740
subst 689 719 690 736 741
subst 689 690 685 718 742
subst 688 686 685 743 740
+ 694 1
+ 546 5
= 746 1
+ 39 25
+ 39 495
= 749 147
refl 748
law 751
subst 750 25 684 738 752
= 547 518
spec 556 17 557
spec 754 1 755
subst 747 748 685 753 756
= 676 13
= 164 1
= 1 563
= 563 1
s 609
= 569 131
refl 762
law 764
subst 763 609 17 611 765
addS 17 0
law 767
subst 761 762 120 766 768
refl 701
law 770
subst 760 701 120 769 771
subst 759 701 694 707 772
refl 121
law 774
subst 758 120 694 773 775
subst 683 745 685 757 776
subst 683 685 686 744 777
subst 677 25 5 682 778
mp 122 675 779
intro 780
mp 674 197 781
intro 782
gen 783
mp 81 197 784
intro 785
dne 786
intro 787
gen 788
gen 789
mp 128 670 790
intro 791
* 183 86
+ 793 1
= 794 107
imp 795 68
all 796
imp 797 68
v n6
* 799 101
+ 800 1
= 801 793
imp 802 68
all 803
imp 804 68
* 5 86
* 101 1
+ 806 807
+ 793 808
= 809 107
spec 803 808 197
* 17 101
+ 812 49
+ 800 813
= 814 336
+ 183 5
= 1 183
+ 799 17
= 1 818
refl 816
law 820
subst 819 816 101 197 821
refl 101
law 823
subst 817 101 816 822 824
* 818 5
+ 812 826
+ 800 827
* 818 1
= 828 829
= 1 519
refl 87
law 832
subst 831 87 17 197 833
subst 496 17 87 834 268
= 828 1
* 1 183
* 86 183
+ 806 838
+ 837 839
+ 49 840
* 816 87
* 818 519
= 1 843
= 843 1
+ 5 183
* 846 508
+ 17 799
+ 5 101
* 848 849
= 850 1
+ 49 806
+ 837 838
+ 852 853
+ 246 812
* 5 799
* 101 799
+ 856 857
+ 855 858
= 859 1
+ 806 853
+ 49 861
+ 812 858
+ 246 863
+ 246 1
= 864 865
+ 856 1
+ 812 867
+ 812 1
+ 856 869
= 868 870
+ 838 8
+ 838 1
+ 5 873
= 872 874
all 875
spec 34 806 197
spec 876 837 877
spec 871 838 878
refl 862
law 880
subst 866 861 840 879 881
+ 855 1
+ 246 869
= 883 884
+ 212 5
+ 886 1
+ 212 8
= 887 888
all 889
spec 23 49 197
spec 890 806 891
spec 885 853 892
subst 860 862 841 882 893
* 5 508
* 183 508
+ 895 896
* 17 849
* 799 849
+ 898 899
= 900 1
+ 852 896
+ 855 899
= 903 883
= 899 1
* 183 1
+ 906 793
* 799 5
+ 908 800
= 909 1
+ 837 793
+ 856 800
= 912 867
* 799 1
* 1 799
= 914 915
spec 51 183 197
spec 916 86 917
refl 911
law 919
subst 913 793 838 918 920
+ 1 800
= 909 922
spec 916 1 917
refl 907
law 925
subst 923 906 837 924 926
subst 910 911 853 921 927
* 799 8
+ 908 914
= 929 930
v n7
* 932 8
* 932 5
* 932 1
+ 934 935
= 933 936
all 937
spec 59 183 197
spec 938 1 939
spec 931 86 940
subst 905 907 853 928 941
refl 902
law 943
subst 904 896 853 942 944
+ 1 899
= 900 946
= 898 1
+ 44 806
+ 54 812
+ 1 812
= 950 951
* 1 17
= 55 953
spec 51 5 197
spec 954 1 955
refl 949
law 957
subst 952 44 49 956 958
* 86 8
+ 109 335
= 960 961
all 962
spec 59 5 197
spec 963 1 964
spec 57 86 965
subst 948 949 852 959 966
refl 897
law 968
subst 947 895 852 967 969
subst 901 902 854 945 970
* 848 1
+ 55 914
= 972 973
* 495 1
+ 335 44
= 975 976
all 977
spec 65 5 197
spec 978 183 979
spec 974 508 980
subst 851 897 854 971 981
subst 851 854 841 894 982
* 846 87
* 848 519
= 985 972
refl 984
law 987
subst 986 87 508 525 988
* 1 519
= 843 990
+ 799 1
+ 1 799
= 992 993
spec 15 183 197
spec 994 5 995
refl 842
law 997
subst 991 816 846 996 998
subst 845 984 847 989 999
subst 845 847 841 983 1000
subst 844 842 841 1001 998
+ 837 806
+ 49 1003
+ 838 1004
+ 856 812
+ 246 1006
+ 857 1007
= 1008 1
+ 838 1003
+ 49 1010
+ 857 1006
+ 246 1012
= 1013 865
= 1012 1
+ 838 806
+ 837 1016
+ 857 812
+ 856 1018
= 1019 867
+ 857 1
+ 1 857
= 1021 1022
spec 15 838 197
spec 1023 806 1024
refl 1017
law 1026
subst 1020 1016 839 1025 1027
+ 857 867
+ 856 1021
= 1029 1030
* 183 932
+ 1032 8
+ 1032 1
+ 5 1034
= 1033 1035
all 1036
spec 34 838 197
spec 1037 837 1038
spec 1031 806 1039
subst 1015 1017 840 1028 1040
refl 1011
law 1042
subst 1014 1010 840 1041 1043
+ 857 865
+ 246 1021
= 1045 1046
spec 1037 49 1038
spec 1047 1003 1048
subst 1009 1011 841 1044 1049
* 816 1
+ 806 1051
+ 838 1052
+ 857 827
= 1054 1021
= 827 1
+ 49 837
+ 806 1057
+ 246 856
+ 812 1059
= 1060 1
+ 806 837
+ 49 1062
+ 812 856
+ 246 1064
= 1065 865
= 869 951
spec 15 806 197
spec 1067 837 1068
refl 1063
law 1070
subst 1066 1062 1003 1069 1071
+ 812 865
= 1073 884
spec 876 49 877
spec 1074 837 1075
subst 1061 1063 1004 1072 1076
= 827 869
= 826 1
* 846 1
* 848 5
= 1081 1
+ 44 906
+ 54 908
= 1084 1
+ 49 906
+ 246 908
= 1087 865
refl 1086
law 1089
subst 1088 906 837 924 1090
+ 1 908
= 1084 1092
refl 1083
law 1094
subst 1093 44 49 956 1095
subst 1085 1086 1057 1091 1096
spec 974 1 980
subst 1082 1083 1057 1097 1098
= 826 49
refl 1051
law 1101
subst 1100 816 846 996 1102
subst 1079 1080 1057 1099 1103
refl 1052
law 1105
subst 1078 1051 1057 1104 1106
subst 1056 1058 1004 1077 1107
refl 1053
law 1109
subst 1055 1052 1004 1108 1110
+ 1 827
= 828 1112
+ 793 1052
refl 1114
law 1115
subst 1113 793 838 918 1116
subst 836 1053 1005 1111 1117
subst 836 1005 841 1050 1118
subst 836 841 842 1002 1119
subst 830 87 17 835 1120
subst 815 816 101 825 1121
mp 810 811 1122
intro 1123
mp 805 197 1124
intro 1125
gen 1126
mp 90 197 1127
intro 1128
dne 1129
mp 798 197 1130
intro 1131
gen 1132
mp 105 197 1133
intro 1134
dne 1135
intro 1136
intro 1137
gen 1138
gen 1139
gen 1140
gen 1141
mp 119 792 1142
intro 1143
+ 101 8
= 1145 17
spec 456 8 197
+ 183 18
= 1148 1
= 1148 13
= 1 101
+ 183 17
= 1 1152
refl 519
law 1154
subst 1153 519 86 197 1155
refl 86
law 1157
subst 1151 86 519 1156 1158
+ 1 849
+ 519 1
+ 1152 5
= 1 1162
= 1162 1
+ 849 1
+ 17 183
+ 1166 5
= 1167 1
+ 5 522
+ 86 8
= 1170 712
all 1171
spec 34 5 197
spec 1172 1 1173
spec 32 101 1174
+ 5 102
+ 17 816
= 1177 25
+ 1 183
= 234 1179
spec 15 101 197
spec 1180 1 1181
refl 1176
law 1183
subst 1178 102 522 1182 1184
+ 1166 1
+ 17 234
= 1186 1187
+ 495 1
= 1189 1170
all 1190
spec 23 5 197
spec 1191 101 1192
spec 1188 1 1193
subst 1168 1176 1169 1185 1194
subst 1168 1169 1160 1175 1195
= 1162 13
spec 1180 5 1181
refl 1161
law 1199
subst 1197 519 849 1198 1200
subst 1164 1165 1160 1196 1201
subst 1163 1161 1160 1202 1200
+ 101 13
+ 5 17
+ 183 1205
= 1206 1
+ 1 519
+ 5 1152
= 1209 8
refl 1208
law 1211
subst 1210 519 849 1198 1212
+ 799 8
+ 5 992
= 1214 1215
all 1216
spec 34 101 197
spec 1217 1 1218
spec 534 5 1219
subst 1207 1208 1160 1213 1220
= 1148 234
= 25 684
spec 15 5 197
spec 1223 1 1224
refl 1145
law 1226
subst 1222 8 13 1225 1227
subst 1149 1204 1160 1221 1228
subst 1149 1160 1161 1203 1229
subst 1150 519 86 1159 1230
subst 1149 87 17 835 1231
mp 1146 1147 1232
intro 1233
mp 458 197 1234
intro 1235
gen 1236
mp 90 197 1237
intro 1238
dne 1239
mp 418 197 1240
intro 1241
gen 1242
mp 90 197 1243
intro 1244
dne 1245
intro 1246
intro 1247
gen 1248
gen 1249
gen 1250
mp 100 1144 1251
intro 1252
= 366 1
spec 80 0 197
= 609 1
add0 5
law 1257
subst 1256 5 1 197 1258
mp 1254 1255 1259
intro 1260
intro 1261
gen 1262
gen 1263
mp 85 1253 1264
intro 1265
spec 74 1 197
spec 3 1 197
mp 3 1267 1268
intro 1269
gen 1270
mp 77 1266 1271
intro 1272
= 361 1
spec 69 0 197
mp 1274 1275 370
intro 1276
gen 1277
mp 72 1273 1278
intro 1279
+ 86 17
* 1281 5
= 1282 1
* 1 18
* 5 1281
= 1285 1
+ 953 49
+ 806 246
= 1288 1
+ 55 49
+ 109 246
+ 109 1
= 1291 1292
spec 51 1 197
spec 50 5 1294
refl 1290
law 1296
subst 1293 49 44 1295 1297
+ 1 246
= 1288 1299
spec 50 17 1294
refl 1287
law 1302
subst 1300 953 55 1301 1303
subst 1289 1290 62 1298 1304
* 5 87
+ 806 44
= 1306 1307
spec 59 1 197
spec 58 17 1309
spec 1308 5 1310
subst 1286 1287 62 1305 1311
* 1281 1
* 1 1281
= 1313 1314
spec 51 18 197
spec 1315 1 1316
subst 1283 1284 62 1312 1317
gen 1318
gen 1319
gen 1320
mp 66 1280 1321
intro 1322
+ 5 131
* 17 1324
* 17 131
+ 54 1326
= 1325 1327
imp 57 1328
all 1329
* 5 361
* 5 0
+ 44 1332
= 1331 1333
ind 57
* 17 366
= 1336 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1340 1341
* 17 0
= 1 1343
mul0 5
law 1345
refl 1332
law 1347
subst 1344 1332 0 1346 1348
refl 1339
law 1350
subst 1342 0 1332 1349 1351
= 1 1340
add0 44
law 1354
subst 1353 1339 44 1355 1351
subst 1338 1339 1333 1352 1356
= 1336 55
refl 1331
law 1359
subst 1358 361 1 370 1360
subst 1337 44 1333 1357 1361
mp 1334 1335 1362
+ 17 6
* 86 1364
= 1365 1
* 17 9
s 18
* 86 1368
= 1369 1
+ 53 17
* 86 18
+ 1372 86
= 1373 1
+ 56 17
+ 271 109
+ 1376 86
= 1377 1
+ 55 17
+ 54 1379
+ 109 86
+ 271 1381
= 1382 272
* 86 6
= 1 1384
mulS 17 1
law 1386
refl 1326
law 1388
subst 1385 1326 1379 1387 1389
refl 1380
law 1391
subst 1383 1379 1326 1390 1392
+ 1376 1
+ 271 1292
= 1394 1395
+ 281 5
+ 1397 1
+ 281 8
= 1398 1399
all 1400
spec 23 54 197
spec 1401 55 1402
spec 1396 17 1403
subst 1378 1380 1327 1393 1404
= 1373 508
refl 1371
law 1407
subst 1406 53 56 197 1408
subst 1374 1375 1327 1405 1409
mulS 17 8
law 1411
subst 1370 1371 1327 1410 1412
= 1365 335
addS 5 1
law 1415
refl 1325
law 1417
subst 1414 1324 9 1416 1418
subst 1366 1367 1327 1413 1419
intro 1420
gen 1421
mp 1330 1363 1422
gen 1423
gen 1424
mp 60 1323 1425
intro 1426
* 5 131
* 131 5
= 1428 1429
imp 50 1430
all 1431
* 1 0
= 1433 36
ind 50
= 1332 1
* 0 5
= 1 1437
spec 37 1 197
refl 36
law 1440
subst 1438 36 0 1439 1441
mul0 1
law 1443
subst 1436 0 36 1442 1444
mp 1434 1435 1445
* 17 6
= 1447 1
+ 44 5
+ 54 17
= 1450 1
+ 49 5
* 6 17
= 1 1453
spec 47 1 197
spec 46 5 1455
refl 1429
law 1457
subst 1454 1429 1452 1456 1458
= 1450 684
refl 1449
law 1461
subst 1460 44 49 197 1462
subst 1451 1452 1429 1459 1463
mulS 5 1
law 1465
subst 1448 1449 1429 1464 1466
intro 1467
gen 1468
mp 1432 1446 1469
gen 1470
mp 52 1427 1471
intro 1472
* 6 131
+ 1428 131
= 1474 1475
imp 46 1476
all 1477
* 131 0
+ 1433 0
= 1479 1480
ind 46
* 6 0
= 1483 1
+ 1332 0
= 1 1485
add0 1433
law 1487
refl 1480
law 1489
subst 1486 1480 1433 1488 1490
= 1 1332
refl 1433
law 1493
subst 1492 1433 0 1444 1494
subst 313 1433 1480 1491 1495
mul0 131
law 1497
subst 1484 0 1480 1496 1498
mp 1481 1482 1499
* 120 6
= 1501 1
+ 43 6
* 120 5
+ 1504 120
= 1505 1
+ 45 6
+ 54 5
+ 1508 120
= 1509 1
+ 45 5
s 1511
+ 1508 17
s 1513
= 1514 1
+ 1449 1
s 1516
+ 1450 5
s 1518
= 1519 1
+ 1449 131
+ 1450 6
+ 1 6
= 1522 1523
= 1 1447
refl 1428
law 1526
subst 1525 1428 1449 1466 1527
refl 1521
law 1529
subst 1524 1449 1428 1528 1530
= 1 1522
addS 1449 1
law 1533
subst 1532 1521 1517 1534 1530
subst 1520 1521 1475 1531 1535
= 1514 131
+ 1508 1
+ 1341 5
= 1538 1539
+ 271 5
+ 1541 1
+ 272 5
= 1542 1543
all 1544
spec 29 44 197
spec 1545 1 1546
spec 1540 5 1547
refl 1512
law 1549
subst 1537 1511 1516 1548 1550
subst 1515 1517 1475 1536 1551
addS 45 5
law 1553
subst 1510 1512 1475 1552 1554
+ 1 120
= 1505 1556
refl 1503
law 1558
subst 1557 43 45 197 1559
subst 1506 1507 1475 1555 1560
mulS 6 1
law 1562
subst 1502 1503 1475 1561 1563
intro 1564
gen 1565
mp 1478 1500 1566
gen 1567
mp 48 1473 1568
intro 1569
= 422 1
+ 1433 1
+ 1332 5
= 1573 1
= 1573 13
refl 1572
law 1576
subst 1575 1433 0 1444 1577
subst 1574 2 1 1268 1578
mulS 1 0
law 1580
subst 1571 1572 1 1579 1581
gen 1582
mp 42 1570 1583
intro 1584
* 0 131
= 1586 0
imp 37 1587
all 1588
* 0 0
= 1590 0
ind 37
mul0 0
law 1593
mp 1591 1592 1594
* 0 6
= 1596 1
+ 36 0
+ 1437 0
= 1599 1
add0 36
law 1601
subst 1600 36 0 197 1602
mulS 0 1
law 1604
subst 1597 1598 0 1603 1605
intro 1606
gen 1607
mp 1589 1595 1608
mp 38 1585 1609
intro 1610
+ 86 18
= 1612 1
+ 1281 5
= 1614 1
+ 1205 1
+ 17 86
+ 1617 1
+ 17 87
= 1618 1619
spec 1191 17 1192
spec 1620 1 1621
= 1614 13
spec 705 5 706
refl 19
law 1625
subst 1623 18 1205 1624 1626
subst 1615 1616 31 1622 1627
= 1 1614
+ 1281 1
+ 86 25
= 1630 1631
= 1161 1145
all 1633
spec 23 17 197
spec 1634 5 1635
spec 1632 1 1636
subst 1629 19 20 1637 1626
subst 1613 19 31 1628 1638
gen 1639
gen 1640
gen 1641
mp 35 1611 1642
intro 1643
+ 17 13
+ 495 17
= 1 1646
spec 1634 1 1635
spec 1190 5 1648
refl 26
law 1650
subst 1647 26 1645 1649 1651
= 1612 87
refl 20
law 1654
subst 1653 8 13 1225 1655
subst 1613 1645 26 1652 1656
subst 1615 20 26 1657 1637
gen 1658
gen 1659
gen 1660
mp 30 1644 1661
intro 1662
+ 18 131
+ 17 1324
= 1664 1665
imp 21 1666
all 1667
+ 8 0
+ 5 361
= 1669 1670
ind 21
+ 18 0
= 1673 1
= 18 25
= 1 366
refl 361
law 1677
subst 1676 361 1 370 1678
refl 8
law 1680
subst 1675 1 361 1679 1681
add0 8
law 1683
subst 1674 8 1670 1682 1684
mp 1671 1672 1685
+ 1281 6
= 1687 1
s 19
s 1614
= 1690 1
s 20
s 1612
= 1693 1
+ 17 9
+ 86 1368
= 1696 87
= 1 1364
refl 1324
law 1699
subst 1698 1324 9 1416 1700
refl 1695
law 1702
subst 1697 9 1324 1701 1703
= 1 1696
addS 17 8
law 1706
subst 1705 1695 1692 1707 1703
subst 1694 1695 1665 1704 1708
= 1690 131
refl 1689
law 1711
subst 1710 19 20 197 1712
subst 1691 1692 1665 1709 1713
addS 18 1
law 1715
subst 1688 1689 1665 1714 1716
intro 1717
gen 1718
mp 1668 1686 1719
gen 1720
gen 1721
mp 24 1663 1722
intro 1723
+ 131 5
= 1324 1725
imp 14 1726
all 1727
= 361 2
ind 14
+ 0 5
= 1 1731
refl 2
law 1733
subst 1732 2 1 1268 1734
subst 1254 1 2 1735 370
mp 1729 1730 1736
= 1364 1
= 1368 1
s 13
+ 6 17
= 1 1741
spec 11 1 197
spec 10 5 1743
refl 1725
law 1745
subst 1742 1725 1740 1744 1746
= 1368 131
refl 9
law 1749
subst 1748 8 13 197 1750
subst 1739 1740 1725 1747 1751
subst 1738 9 1725 1752 1416
intro 1753
gen 1754
mp 1728 1737 1755
gen 1756
mp 16 1724 1757
intro 1758
+ 6 131
s 1324
= 1760 1761
imp 10 1762
all 1763
= 347 365
ind 10
subst 639 1 361 1679 662
add0 131
law 1768
subst 351 131 365 1767 1769
mp 1765 1766 1770
+ 120 6
= 1772 1
s 7
+ 120 5
s 1775
= 1776 1
s 9
s 1368
= 1779 131
refl 1778
law 1781
subst 1780 9 1324 1701 1782
= 1776 131
refl 1774
law 1785
subst 1784 7 9 197 1786
subst 1777 1778 1761 1783 1787
addS 6 1
law 1789
subst 1773 1774 1761 1788 1790
intro 1791
gen 1792
mp 1764 1771 1793
gen 1794
mp 12 1759 1795
intro 1796
+ 0 131
= 1798 131
imp 3 1799
all 1800
+ 0 0
= 1802 0
ind 3
add0 0
law 1805
mp 1803 1804 1806
+ 0 6
= 1808 1
s 2
s 1731
= 1811 131
refl 1810
law 1813
subst 1812 2 1 197 1814
addS 0 1
law 1816
subst 1809 1810 131 1815 1817
intro 1818
gen 1819
mp 1801 1807 1820
mp 4 1797 1821"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((∀ n3 : Nat, ((((n1 * n0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (n2 + (Nat.succ 0))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∃ n3 : Nat, (((n1 * n0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (n2 + (Nat.succ 0))))))))) :=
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
