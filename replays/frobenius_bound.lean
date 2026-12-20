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
  peanis_table% "v n5
z
= 0 1
bot
imp 2 3
v n4
= 5 1
imp 6 3
s 1
v n0
+ 8 9
v n6
= 10 11
imp 12 3
all 13
imp 14 3
v n1
+ 8 16
= 17 0
imp 15 18
+ 11 9
= 20 8
imp 21 3
all 22
imp 23 3
= 16 1
imp 24 25
imp 26 3
imp 19 27
imp 28 3
= 10 0
imp 30 3
all 31
imp 32 3
= 10 5
imp 33 34
+ 0 9
= 36 8
imp 37 3
all 38
imp 39 3
= 9 1
imp 40 41
imp 42 3
imp 35 43
imp 44 3
v n2
* 46 16
+ 47 9
= 48 5
imp 49 3
all 50
imp 51 3
v n3
s 53
+ 54 9
= 55 0
imp 56 3
all 57
imp 58 3
* 11 53
s 60
+ 61 9
+ 5 0
= 62 63
imp 64 3
all 65
imp 66 3
imp 59 67
imp 52 68
imp 45 69
imp 29 70
imp 7 71
imp 4 72
all 73
all 74
all 75
all 76
all 77
all 78"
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
* 0 1
= 42 0
all 43
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
= 8 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 2 5
imp 79 74
all 80
imp 81 74
all 82
= 5 1
= 25 5
imp 85 74
all 86
imp 87 74
imp 84 88
all 89
all 90
v n3
+ 92 1
= 93 17
imp 94 74
all 95
imp 96 74
= 93 5
imp 98 74
all 99
imp 100 74
imp 88 101
imp 97 102
all 103
all 104
all 105
v n4
+ 107 1
= 108 92
imp 109 74
all 110
imp 111 74
+ 107 17
+ 113 1
+ 92 5
= 114 115
imp 116 74
all 117
imp 118 74
imp 88 119
imp 112 120
all 121
all 122
all 123
all 124
* 107 17
+ 126 1
* 92 5
= 127 128
imp 129 74
all 130
imp 131 74
imp 88 132
imp 112 133
all 134
all 135
all 136
all 137
+ 115 1
= 139 18
imp 140 74
all 141
imp 142 74
imp 143 97
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 74
all 151
imp 152 74
imp 88 153
all 154
all 155
= 1 0
imp 157 74
s 1
= 5 159
imp 160 74
all 161
imp 162 74
imp 158 163
all 164
imp 84 74
= 149 5
imp 167 74
all 168
imp 169 74
imp 166 170
imp 88 171
all 172
all 173
imp 153 88
all 175
all 176
v n6
* 178 5
s 179
+ 180 1
v n5
+ 107 182
= 181 183
imp 184 74
all 185
imp 186 74
* 178 92
s 188
+ 189 1
= 190 180
imp 191 74
all 192
imp 193 74
v n7
* 195 107
s 196
+ 197 1
* 195 17
s 199
= 198 200
imp 201 74
all 202
imp 203 74
+ 200 1
= 205 5
imp 206 74
all 207
imp 208 74
= 198 5
imp 210 74
all 211
imp 212 74
imp 209 213
imp 204 214
+ 92 107
v n8
* 217 182
s 218
+ 219 1
= 220 17
imp 221 74
all 222
imp 223 74
= 220 5
imp 225 74
all 226
imp 227 74
imp 88 228
imp 224 229
all 230
* 182 1
s 232
* 182 17
s 234
hyp
spec 105 235 236
spec 231 233 237
spec 215 216 238
+ 188 1
= 240 179
imp 241 74
all 242
imp 243 74
+ 196 1
= 245 5
imp 246 74
all 247
imp 248 74
= 198 6
imp 250 74
all 251
imp 252 74
imp 249 253
spec 155 234 236
spec 254 232 255
+ 178 1
= 257 178
imp 258 74
all 259
imp 260 74
+ 195 1
= 262 195
imp 263 74
all 264
imp 265 74
= 108 5
imp 267 74
all 268
imp 269 74
* 195 5
= 245 271
imp 272 74
all 273
imp 274 74
imp 270 275
imp 266 276
+ 217 1
= 278 217
imp 279 74
all 280
imp 281 74
* 217 17
+ 283 1
* 217 5
= 284 285
imp 286 74
all 287
imp 288 74
imp 88 289
imp 282 290
all 291
v n9
+ 293 1
= 294 92
imp 295 74
all 296
imp 297 74
* 293 17
+ 299 1
= 300 128
imp 301 74
all 302
imp 303 74
imp 88 304
imp 298 305
all 306
all 307
spec 137 182 236
spec 308 182 309
spec 292 17 310
spec 277 1 311
spec 77 182 236
mp 261 312 313
s 92
+ 315 1
= 316 6
imp 317 74
all 318
imp 319 74
s 107
+ 321 1
= 322 6
imp 323 74
all 324
imp 325 74
imp 326 270
spec 176 17 236
spec 327 1 328
= 322 5
imp 330 74
all 331
imp 332 74
= 182 1
+ 45 1
= 1 6
= 6 1
+ 1 45
spec 15 1 236
spec 14 45 339
+ 5 45
= 1 341
= 341 1
+ 1 0
s 344
+ 5 0
s 346
= 347 159
add0 1
law 349
refl 345
law 351
subst 348 344 1 350 352
addS 1 0
law 354
subst 343 345 159 353 355
refl 338
law 357
subst 342 338 159 356 358
subst 337 338 335 340 359
refl 159
law 361
subst 336 159 335 360 362
+ 45 5
= 1 364
= 335 182
imp 366 74
all 367
imp 368 74
= 335 107
imp 369 370
+ 182 1
= 372 45
imp 373 74
all 374
imp 375 74
imp 376 157
imp 377 74
imp 371 378
mp 371 236 236
intro 380
intro 381
mp 379 236 382
intro 383
dne 384
= 0 107
imp 386 74
= 2 182
imp 388 74
all 389
imp 390 74
= 0 1
imp 392 74
= 335 5
imp 394 74
all 395
imp 396 74
imp 393 397
imp 82 398
spec 173 0 236
spec 399 107 400
spec 82 107 236
mp 391 401 402
= 107 0
refl 0
law 405
subst 157 0 107 236 406
mp 404 236 407
intro 408
mp 387 403 409
mp 369 385 410
refl 335
law 412
subst 365 335 107 411 413
subst 334 335 159 363 414
subst 333 107 159 415 236
mp 320 329 416
mp 101 314 417
mp 244 256 418
mp 194 239 419
+ 60 364
+ 421 1
= 422 183
imp 423 74
all 424
imp 425 74
= 181 421
imp 427 74
all 428
imp 429 74
* 92 17
+ 45 17
+ 431 432
= 205 433
imp 434 74
all 435
imp 436 74
+ 433 1
= 438 5
imp 439 74
all 440
imp 441 74
imp 442 209
imp 437 443
* 217 92
s 445
+ 446 1
= 447 17
imp 448 74
all 449
imp 450 74
= 447 5
imp 452 74
all 453
imp 454 74
imp 88 455
imp 451 456
all 457
+ 50 335
spec 105 233 236
spec 458 459 460
spec 444 216 461
= 233 459
= 180 1
imp 464 209
spec 90 233 236
spec 465 459 466
* 364 1
s 468
* 432 5
s 470
= 471 1
+ 1 55
+ 45 473
= 1 421
= 421 1
+ 55 335
* 5 17
+ 478 364
= 479 1
+ 55 1
+ 45 481
+ 478 5
+ 45 483
= 484 335
+ 478 1
+ 1 478
= 486 487
spec 15 55 236
spec 488 1 489
refl 482
law 491
subst 485 481 473 490 492
+ 478 335
+ 45 486
= 494 495
* 17 92
+ 497 8
+ 497 1
+ 5 499
= 498 500
all 501
spec 34 55 236
spec 502 45 503
spec 496 1 504
subst 480 482 474 493 505
+ 1 364
= 421 507
* 1 17
= 61 509
spec 57 5 236
spec 510 1 511
refl 459
law 513
subst 508 50 55 512 514
subst 476 477 474 506 515
subst 475 459 474 516 514
+ 473 45
+ 5 478
+ 519 45
= 520 1
+ 45 55
+ 1 522
+ 5 335
+ 45 8
= 524 525
spec 34 1 236
spec 33 45 527
spec 526 55 528
+ 55 45
+ 1 530
+ 478 45
+ 5 532
= 533 8
spec 488 45 489
refl 531
law 536
subst 534 530 522 535 537
+ 519 1
+ 5 486
= 539 540
spec 23 1 236
spec 22 55 542
spec 541 45 543
subst 521 531 523 538 544
subst 521 523 474 529 545
s 473
= 1 520
+ 473 0
s 549
+ 519 0
s 551
= 552 159
add0 473
law 554
refl 550
law 556
subst 553 549 473 555 557
addS 473 0
law 559
subst 521 550 547 558 560
refl 518
law 562
subst 548 518 547 561 563
= 471 159
= 470 1
+ 46 50
* 45 5
+ 568 60
= 569 1
+ 1 50
+ 5 60
= 572 8
refl 571
law 574
subst 573 50 55 512 575
+ 1 60
= 569 577
spec 47 1 236
refl 567
law 580
subst 578 46 1 579 581
subst 570 571 473 576 582
* 432 1
+ 46 61
= 584 585
= 468 567
all 587
spec 71 45 236
spec 588 5 589
spec 586 1 590
subst 566 567 473 583 591
refl 469
law 593
subst 565 468 473 592 594
subst 472 547 518 564 595
subst 472 518 474 546 596
subst 472 474 459 517 597
= 180 159
= 179 55
= 1 432
= 335 178
imp 602 74
all 603
imp 604 74
= 364 182
imp 605 606
= 257 45
imp 608 74
all 609
imp 610 74
= 5 0
imp 611 612
imp 613 74
imp 607 614
mp 607 236 236
intro 616
intro 617
mp 615 236 618
intro 619
dne 620
= 0 182
imp 622 74
= 2 178
imp 624 74
all 625
imp 626 74
spec 399 182 400
spec 82 182 236
mp 627 628 629
= 182 0
subst 157 0 182 236 406
mp 631 236 632
intro 633
mp 623 630 634
mp 605 621 635
refl 364
law 637
subst 601 364 182 636 638
refl 232
law 640
subst 600 182 364 639 641
refl 233
law 643
subst 599 232 468 642 644
subst 464 469 459 598 645
mp 463 467 646
mp 430 462 647
+ 183 1
= 649 183
imp 650 74
all 651
imp 652 74
+ 182 178
= 438 654
imp 655 74
all 656
imp 657 74
+ 654 1
= 659 5
imp 660 74
all 661
imp 662 74
imp 663 442
imp 658 664
* 107 92
+ 45 92
+ 666 667
+ 668 1
= 669 17
imp 670 74
all 671
imp 672 74
= 669 5
imp 674 74
all 675
imp 676 74
imp 88 677
imp 673 678
all 679
spec 105 459 236
spec 680 216 681
spec 665 216 682
+ 364 1
= 684 182
imp 685 74
all 686
imp 687 74
+ 60 1
= 689 107
imp 690 74
all 691
imp 692 74
+ 431 1
= 694 182
imp 695 74
all 696
imp 697 74
+ 432 1
= 699 5
imp 700 74
all 701
imp 702 74
+ 182 5
= 438 704
imp 705 74
all 706
imp 707 74
imp 703 708
imp 698 709
+ 666 1
= 711 178
imp 712 74
all 713
imp 714 74
+ 666 17
+ 716 1
+ 178 5
= 717 718
imp 719 74
all 720
imp 721 74
imp 88 722
imp 715 723
all 724
* 182 107
+ 726 1
= 727 92
imp 728 74
all 729
imp 730 74
+ 726 17
+ 732 1
= 733 115
imp 734 74
all 735
imp 736 74
imp 88 737
imp 731 738
all 739
all 740
spec 124 50 236
spec 741 92 742
spec 725 335 743
spec 710 107 744
mp 693 745 236
= 364 1
imp 747 703
spec 90 335 236
spec 748 107 749
mp 370 750 411
mp 688 746 751
mp 426 683 752
= 216 216
= 183 1
imp 755 663
spec 90 216 236
spec 756 216 757
refl 216
law 759
mp 754 758 760
mp 653 753 761
mp 426 648 762
mp 187 420 763
intro 764
intro 765
intro 766
intro 767
intro 768
intro 769
gen 770
gen 771
gen 772
gen 773
gen 774
gen 775
intro 776
+ 17 45
+ 778 1
= 779 341
imp 780 74
all 781
imp 782 74
+ 107 5
+ 784 1
= 785 18
imp 786 74
all 787
imp 788 74
= 108 17
imp 790 74
all 791
imp 792 74
imp 789 793
all 794
spec 146 5 236
spec 795 1 796
spec 144 45 797
= 149 341
imp 799 74
all 800
imp 801 74
= 779 148
imp 803 74
all 804
imp 805 74
+ 92 45
+ 807 1
= 808 315
imp 809 74
all 810
imp 811 74
= 316 5
imp 813 74
all 814
imp 815 74
= 808 5
imp 817 74
all 818
imp 819 74
imp 816 820
imp 812 821
+ 107 45
+ 823 1
= 824 17
imp 825 74
all 826
imp 827 74
= 824 5
imp 829 74
all 830
imp 831 74
imp 88 832
imp 828 833
all 834
spec 105 341 236
spec 835 6 836
spec 822 338 837
= 341 6
= 778 1
imp 840 820
spec 90 341 236
spec 841 6 842
= 1 148
= 148 1
+ 1 17
= 25 846
spec 15 5 236
spec 847 45 848
= 1 778
+ 17 0
s 851
= 852 159
add0 5
law 854
refl 347
law 856
subst 853 346 5 855 857
addS 5 0
law 859
subst 840 347 6 858 860
refl 341
law 862
subst 850 341 6 861 863
subst 845 341 364 849 864
refl 6
law 866
subst 844 6 364 865 867
subst 840 364 6 868 849
mp 839 843 869
mp 806 838 870
= 7 341
imp 872 74
all 873
imp 874 74
= 316 148
imp 876 74
all 877
imp 878 74
imp 170 816
imp 879 880
= 322 17
imp 882 74
all 883
imp 884 74
imp 88 333
imp 885 886
all 887
spec 105 6 236
spec 888 159 889
spec 881 338 890
mp 153 891 236
= 159 338
imp 337 170
spec 90 159 236
spec 894 338 895
subst 342 338 335 340 358
subst 337 335 338 897 360
mp 893 896 898
mp 875 892 899
mp 802 871 900
mp 783 798 901
intro 902
gen 903
gen 904
mp 177 777 905
intro 906
= 316 17
imp 908 74
all 909
imp 910 74
spec 164 1 236
mp 158 912 236
= 322 92
imp 914 74
all 915
imp 916 74
spec 915 1 236
+ 321 5
= 919 1
= 1 92
= 1 113
refl 115
law 923
subst 922 115 17 236 924
refl 17
law 926
subst 921 17 115 925 927
= 919 108
= 1 17
refl 5
law 931
subst 930 5 159 236 932
+ 1 92
+ 45 934
+ 92 159
+ 107 6
= 1 937
= 937 1
+ 92 335
+ 107 364
= 941 1
+ 45 93
+ 45 784
= 944 335
+ 1 107
= 108 946
spec 15 92 236
spec 947 1 948
refl 943
law 950
subst 945 93 934 949 951
+ 107 335
+ 45 108
= 953 954
+ 182 8
+ 5 372
= 956 957
all 958
spec 34 92 236
spec 959 45 960
spec 955 1 961
subst 942 943 935 952 962
= 937 108
refl 936
law 965
subst 964 159 335 360 966
subst 939 940 935 963 967
subst 938 936 935 968 966
+ 667 1
+ 45 107
+ 971 5
= 972 1
+ 971 1
= 974 954
= 684 525
all 976
spec 23 45 236
spec 977 92 978
spec 975 1 979
subst 973 943 935 952 980
= 919 13
= 321 1
spec 947 45 948
= 1 823
= 823 1
+ 92 0
s 987
+ 107 0
s 989
= 990 159
add0 92
law 992
refl 988
law 994
subst 991 987 92 993 995
addS 92 0
law 997
subst 986 988 315 996 998
refl 807
law 1000
subst 985 807 315 999 1001
subst 983 807 667 984 1002
refl 316
law 1004
subst 982 315 667 1003 1005
subst 920 970 935 981 1006
subst 920 935 936 969 1007
subst 929 159 5 933 1008
subst 920 115 17 928 1009
mp 908 918 1010
intro 1011
mp 917 236 1012
intro 1013
gen 1014
mp 162 913 1015
intro 1016
dne 1017
mp 911 236 1018
intro 1019
= 92 1
= 92 93
= 1 5
refl 1
law 1024
subst 1023 1 0 236 1025
= 1 987
add0 17
law 1028
refl 851
law 1030
subst 1027 851 17 1029 1031
subst 1022 0 1 1026 1032
subst 1021 25 5 236 1033
mp 37 236 1034
intro 1035
dne 1036
mp 911 236 1037
intro 1038
mp 158 1020 1039
intro 1040
dne 1041
mp 911 236 1042
intro 1043
gen 1044
mp 87 236 1045
intro 1046
dne 1047
intro 1048
intro 1049
gen 1050
gen 1051
mp 174 907 1052
intro 1053
= 159 0
imp 1055 74
= 6 159
imp 1057 74
all 1058
imp 1059 74
imp 1056 1060
imp 164 1061
all 1062
= 0 0
imp 1064 74
= 0 159
imp 1066 74
all 1067
imp 1068 74
imp 1065 1069
ind 164
mp 1064 236 406
intro 1072
dne 1073
intro 1074
mp 1070 1071 1075
= 159 159
spec 1058 1 236
mp 1077 1078 362
intro 1079
intro 1080
intro 1081
gen 1082
mp 1063 1076 1083
mp 165 1054 1084
intro 1085
spec 877 1 236
+ 315 5
= 1088 159
= 1 115
refl 25
law 1091
subst 1090 25 5 236 1092
subst 930 5 25 1093 932
= 1088 1
+ 45 846
s 25
s 115
= 1 1098
= 1098 1
+ 846 45
+ 5 92
+ 1102 45
= 1103 1
+ 1 432
spec 526 17 528
+ 1 778
+ 5 807
= 1108 8
= 93 934
spec 15 17 236
spec 1110 45 1111
refl 1107
law 1113
subst 1109 778 432 1112 1114
+ 1102 1
+ 5 93
= 1116 1117
spec 22 17 542
spec 1118 45 1119
subst 1104 1107 1105 1115 1120
subst 1104 1105 1096 1106 1121
s 846
= 1 1103
+ 846 0
s 1125
+ 1102 0
s 1127
= 1128 159
add0 846
law 1130
refl 1126
law 1132
subst 1129 1125 846 1131 1133
addS 846 0
law 1135
subst 1104 1126 1123 1134 1136
refl 1101
law 1138
subst 1124 1101 1123 1137 1139
= 1098 159
spec 1110 1 1111
refl 1097
law 1143
subst 1141 25 846 1142 1144
subst 1100 1123 1101 1140 1145
subst 1100 1101 1096 1122 1146
subst 1099 1097 1096 1147 1144
+ 667 5
= 1149 1
+ 45 25
+ 45 115
= 1152 335
refl 1151
law 1154
subst 1153 25 846 1142 1155
= 970 943
spec 977 17 978
spec 1157 1 1158
subst 1150 1151 1096 1156 1159
= 1088 13
= 315 1
= 1 807
= 807 1
= 988 159
refl 852
law 1166
subst 1165 851 17 1029 1167
addS 17 0
law 1169
subst 1164 852 148 1168 1170
refl 778
law 1172
subst 1163 778 148 1171 1173
subst 1162 778 432 1112 1174
refl 149
law 1176
subst 1161 148 432 1175 1177
subst 1095 699 1096 1160 1178
subst 1095 1096 1097 1148 1179
subst 1089 25 5 1094 1180
mp 150 1087 1181
intro 1182
mp 879 236 1183
intro 1184
gen 1185
mp 87 236 1186
intro 1187
dne 1188
intro 1189
gen 1190
gen 1191
mp 156 1086 1192
intro 1193
spec 110 1 236
+ 93 5
= 1196 18
= 785 93
= 784 92
imp 1198 1199
+ 182 17
+ 1201 1
= 1202 8
= 1201 5
imp 1203 1204
all 1205
spec 40 93 236
spec 1206 17 1207
spec 1200 5 1208
+ 784 17
= 1210 1
+ 1 1102
+ 113 5
= 1 1213
= 1213 1
+ 17 107
+ 1216 5
= 1217 1
+ 5 934
+ 92 8
= 1220 1117
all 1221
spec 34 5 236
spec 1222 1 1223
spec 32 92 1224
+ 17 784
= 1226 25
refl 1117
law 1228
subst 1227 93 934 949 1229
+ 1216 1
+ 17 108
= 1231 1232
= 139 1220
all 1234
spec 23 5 236
spec 1235 92 1236
spec 1233 1 1237
subst 1218 1117 1219 1230 1238
subst 1218 1219 1212 1225 1239
= 1213 13
spec 947 5 948
refl 139
law 1243
subst 1241 115 1102 1242 1244
subst 1215 1116 1212 1240 1245
subst 1214 139 1212 1246 1244
+ 934 5
+ 5 107
+ 1249 17
= 1250 1
+ 1 115
+ 5 113
= 1253 8
refl 1252
law 1255
subst 1254 115 1102 1242 1256
+ 1249 1
+ 5 108
= 1258 1259
spec 22 92 542
spec 1260 5 1261
subst 1251 1252 1212 1257 1262
= 1210 846
refl 1196
law 1265
subst 1264 93 934 949 1266
subst 1211 1248 1212 1263 1267
subst 1211 1212 139 1247 1268
subst 1211 139 18 236 1269
mp 1197 1209 1270
mp 94 1195 1271
intro 1272
mp 112 236 1273
intro 1274
gen 1275
mp 142 236 1276
intro 1277
dne 1278
intro 1279
gen 1280
gen 1281
gen 1282
mp 147 1194 1283
intro 1284
* 182 92
+ 1286 1
= 1287 126
imp 1288 74
all 1289
imp 1290 74
* 178 107
+ 1292 1
= 1293 1286
imp 1294 74
all 1295
imp 1296 74
* 5 92
* 107 1
+ 1298 1299
+ 1286 1300
= 1301 126
spec 1295 1300 236
* 17 107
+ 1304 55
+ 1292 1305
* 1 92
= 1306 1307
= 1 182
+ 178 17
= 1 1310
refl 704
law 1312
subst 1311 704 107 236 1313
refl 107
law 1315
subst 1309 107 704 1314 1316
* 1310 5
+ 1304 1318
+ 1292 1319
* 1310 1
= 1320 1321
= 1 784
refl 93
law 1324
subst 1323 93 17 236 1325
subst 921 17 93 1326 927
= 1320 1
* 1 182
* 92 182
+ 1298 1330
+ 1329 1331
+ 55 1332
* 704 93
* 1310 784
= 1 1335
= 1335 1
+ 5 182
* 1338 934
+ 17 178
* 1340 1249
= 1341 1
+ 55 1298
+ 1329 1330
+ 1343 1344
+ 478 1304
* 5 178
* 107 178
+ 1347 1348
+ 1346 1349
= 1350 1
+ 1298 1344
+ 55 1352
+ 1304 1349
+ 478 1354
= 1355 486
+ 1347 1
+ 1304 1357
+ 1304 1
+ 1347 1359
= 1358 1360
+ 1330 8
+ 1330 1
+ 5 1363
= 1362 1364
all 1365
spec 34 1298 236
spec 1366 1329 1367
spec 1361 1330 1368
refl 1353
law 1370
subst 1356 1352 1332 1369 1371
+ 1346 1
+ 478 1359
= 1373 1374
+ 497 5
+ 1376 1
= 1377 498
all 1378
spec 23 55 236
spec 1379 1298 1380
spec 1375 1344 1381
subst 1351 1353 1333 1372 1382
* 5 934
* 182 934
+ 1384 1385
* 17 1249
* 178 1249
+ 1387 1388
= 1389 1
+ 1343 1385
+ 1346 1388
= 1392 1373
= 1388 1
+ 232 1286
+ 179 1292
= 1396 1
+ 1329 1286
+ 1347 1292
= 1399 1357
* 178 1
* 1 178
= 1401 1402
spec 57 182 236
spec 1403 92 1404
refl 1398
law 1406
subst 1400 1286 1330 1405 1407
+ 1 1292
= 1396 1409
spec 1403 1 1404
refl 1395
law 1412
subst 1410 232 1329 1411 1413
subst 1397 1398 1344 1408 1414
* 178 8
+ 179 1401
= 1416 1417
* 195 8
* 195 1
+ 271 1420
= 1419 1421
all 1422
spec 65 182 236
spec 1423 1 1424
spec 1418 92 1425
subst 1394 1395 1344 1415 1426
refl 1391
law 1428
subst 1393 1385 1344 1427 1429
+ 1 1388
= 1389 1431
= 1387 1
+ 50 1298
+ 60 1304
+ 1 1304
= 1435 1436
refl 1434
law 1438
subst 1437 50 55 512 1439
* 92 8
* 92 1
+ 128 1442
= 1441 1443
all 1444
spec 65 5 236
spec 1445 1 1446
spec 63 92 1447
subst 1433 1434 1343 1440 1448
refl 1386
law 1450
subst 1432 1384 1343 1449 1451
subst 1390 1391 1345 1430 1452
* 1340 1
+ 61 1401
= 1454 1455
* 115 1
+ 1442 50
= 1457 1458
all 1459
spec 71 5 236
spec 1460 182 1461
spec 1456 934 1462
subst 1342 1386 1345 1453 1463
subst 1342 1345 1333 1383 1464
* 1338 93
* 1340 784
= 1467 1454
refl 1466
law 1469
subst 1468 93 934 949 1470
* 1 784
= 1335 1472
+ 1 178
= 257 1474
spec 15 182 236
spec 1475 5 1476
refl 1334
law 1478
subst 1473 704 1338 1477 1479
subst 1337 1466 1339 1471 1480
subst 1337 1339 1333 1465 1481
subst 1336 1334 1333 1482 1479
+ 1329 1298
+ 55 1484
+ 1330 1485
+ 1347 1304
+ 478 1487
+ 1348 1488
= 1489 1
+ 1330 1484
+ 55 1491
+ 1348 1487
+ 478 1493
= 1494 486
= 1493 1
+ 1330 1298
+ 1329 1497
+ 1348 1304
+ 1347 1499
= 1500 1357
+ 1348 1
+ 1 1348
= 1502 1503
spec 15 1330 236
spec 1504 1298 1505
refl 1498
law 1507
subst 1501 1497 1331 1506 1508
+ 1348 1357
+ 1347 1502
= 1510 1511
* 182 195
+ 1513 8
+ 1513 1
+ 5 1515
= 1514 1516
all 1517
spec 34 1330 236
spec 1518 1329 1519
spec 1512 1298 1520
subst 1496 1498 1332 1509 1521
refl 1492
law 1523
subst 1495 1491 1332 1522 1524
+ 1348 486
+ 478 1502
= 1526 1527
spec 1518 55 1519
spec 1528 1484 1529
subst 1490 1492 1333 1525 1530
* 704 1
+ 1298 1532
+ 1330 1533
+ 1348 1319
= 1535 1502
= 1319 1
+ 55 1329
+ 1298 1538
+ 478 1347
+ 1304 1540
= 1541 1
+ 1298 1329
+ 55 1543
+ 1304 1347
+ 478 1545
= 1546 486
= 1359 1436
spec 15 1298 236
spec 1548 1329 1549
refl 1544
law 1551
subst 1547 1543 1484 1550 1552
+ 1304 486
= 1554 1374
spec 1366 55 1367
spec 1555 1329 1556
subst 1542 1544 1485 1553 1557
= 1319 1359
= 1318 1
* 1338 1
* 1340 5
= 1562 1
+ 50 232
+ 60 179
= 1565 1
+ 55 232
+ 478 179
= 1568 486
refl 1567
law 1570
subst 1569 232 1329 1411 1571
+ 1 179
= 1565 1573
refl 1564
law 1575
subst 1574 50 55 512 1576
subst 1566 1567 1538 1572 1577
spec 1456 1 1462
subst 1563 1564 1538 1578 1579
= 1318 55
refl 1532
law 1582
subst 1581 704 1338 1477 1583
subst 1560 1561 1538 1580 1584
refl 1533
law 1586
subst 1559 1532 1538 1585 1587
subst 1537 1539 1485 1558 1588
refl 1534
law 1590
subst 1536 1533 1485 1589 1591
+ 1 1319
= 1320 1593
+ 1286 1533
refl 1595
law 1596
subst 1594 1286 1330 1405 1597
subst 1328 1534 1486 1592 1598
subst 1328 1486 1333 1531 1599
subst 1328 1333 1334 1483 1600
subst 1322 93 17 1327 1601
subst 1308 704 107 1317 1602
mp 1302 1303 1603
intro 1604
mp 1297 236 1605
intro 1606
gen 1607
mp 96 236 1608
intro 1609
dne 1610
mp 1291 236 1611
intro 1612
gen 1613
mp 111 236 1614
intro 1615
dne 1616
intro 1617
intro 1618
gen 1619
gen 1620
gen 1621
gen 1622
mp 138 1285 1623
intro 1624
+ 182 92
+ 1626 1
= 1627 113
imp 1628 74
all 1629
imp 1630 74
+ 178 107
+ 1632 1
= 1633 1626
imp 1634 74
all 1635
imp 1636 74
+ 1626 8
= 1638 113
spec 1635 8 236
+ 1632 18
= 1641 934
+ 1310 1
= 1641 1643
= 1641 1
+ 92 182
+ 5 1646
+ 1 1647
+ 704 93
+ 1310 784
= 1 1650
= 1650 1
+ 1338 934
+ 1340 1249
= 1654 1
+ 1 1646
+ 5 1656
spec 32 1646 1224
+ 182 934
+ 5 1659
+ 178 1249
+ 17 1661
= 1662 25
= 1661 1
+ 1 1626
+ 5 1632
= 1666 8
spec 1475 92 1476
refl 1665
law 1669
subst 1667 1626 1646 1668 1670
+ 178 8
+ 5 257
= 1672 1673
+ 195 8
+ 5 262
= 1675 1676
all 1677
spec 34 182 236
spec 1678 1 1679
spec 1674 92 1680
subst 1664 1665 1656 1671 1681
refl 1660
law 1683
subst 1663 1659 1656 1682 1684
+ 1340 1
+ 17 257
= 1686 1687
spec 1235 182 1236
spec 1688 934 1689
subst 1655 1660 1657 1685 1690
subst 1655 1657 1648 1658 1691
+ 1338 93
+ 1340 784
= 1694 1686
refl 1693
law 1696
subst 1695 93 934 949 1697
+ 1 784
= 1650 1699
refl 1649
law 1701
subst 1700 704 1338 1477 1702
subst 1652 1693 1653 1698 1703
subst 1652 1653 1648 1692 1704
subst 1651 1649 1648 1705 1702
+ 1646 13
+ 107 178
+ 5 17
+ 1708 1709
= 1710 1
+ 1 1338
+ 92 1712
+ 5 1340
+ 107 1714
= 1715 1
+ 92 1338
+ 1 1717
+ 107 1340
+ 5 1719
= 1720 8
+ 107 25
= 1722 1232
spec 959 5 960
spec 1723 182 1724
refl 1718
law 1726
subst 1721 1717 1647 1725 1727
+ 107 8
= 1729 1259
spec 959 1 960
spec 1730 1338 1731
subst 1716 1718 1648 1728 1732
+ 182 13
+ 92 1734
+ 178 1709
+ 107 1736
= 1737 108
= 1736 1
+ 1 704
+ 5 1310
= 1741 8
refl 1740
law 1743
subst 1742 704 1338 1477 1744
spec 1674 5 1680
subst 1739 1740 1712 1745 1746
refl 1735
law 1748
subst 1738 1734 1712 1747 1749
+ 1708 1
+ 107 257
= 1751 1752
+ 704 1
= 1754 956
all 1755
spec 23 92 236
spec 1756 182 1757
spec 1753 13 1758
subst 1711 1735 1713 1750 1759
subst 1711 1713 1648 1733 1760
+ 1646 8
+ 1708 18
= 1763 1751
spec 847 1 848
refl 1762
law 1766
subst 1764 8 13 1765 1767
+ 1 18
= 1641 1769
refl 1638
law 1771
subst 1770 1626 1646 1668 1772
subst 1645 1762 1707 1768 1773
subst 1645 1707 1648 1761 1774
subst 1645 1648 1649 1706 1775
subst 1644 93 17 1327 1776
subst 1642 704 107 1317 1777
mp 1639 1640 1778
intro 1779
mp 1637 236 1780
intro 1781
gen 1782
mp 96 236 1783
intro 1784
dne 1785
mp 1631 236 1786
intro 1787
gen 1788
mp 111 236 1789
intro 1790
dne 1791
intro 1792
intro 1793
gen 1794
gen 1795
gen 1796
gen 1797
mp 125 1625 1798
intro 1799
= 372 92
imp 1801 74
all 1802
imp 1803 74
= 1729 17
spec 1802 8 236
+ 182 18
= 1807 1
= 1807 13
= 1 107
= 1 1201
refl 784
law 1812
subst 1811 784 92 236 1813
refl 92
law 1815
subst 1810 92 784 1814 1816
+ 1 1249
+ 1201 5
= 1 1819
= 1819 1
+ 17 182
+ 1822 5
= 1823 1
+ 5 946
spec 32 107 1224
+ 17 704
= 1827 25
+ 1 182
= 372 1829
spec 15 107 236
spec 1830 1 1831
refl 1259
law 1833
subst 1828 108 946 1832 1834
+ 1822 1
+ 17 372
= 1836 1837
spec 1235 107 1236
spec 1838 1 1839
subst 1824 1259 1825 1835 1840
subst 1824 1825 1818 1826 1841
= 1819 13
spec 1830 5 1831
refl 785
law 1845
subst 1843 784 1249 1844 1846
subst 1821 1258 1818 1842 1847
subst 1820 785 1818 1848 1846
+ 107 13
+ 182 1709
= 1851 1
+ 5 1201
= 1853 8
refl 1699
law 1855
subst 1854 784 1249 1844 1856
all 1674
spec 34 107 236
spec 1858 1 1859
spec 958 5 1860
subst 1852 1699 1818 1857 1861
= 1807 372
refl 1729
law 1864
subst 1863 8 13 1765 1865
subst 1808 1850 1818 1862 1866
subst 1808 1818 785 1849 1867
subst 1809 784 92 1817 1868
subst 1808 93 17 1327 1869
mp 1805 1806 1870
intro 1871
mp 1804 236 1872
intro 1873
gen 1874
mp 96 236 1875
intro 1876
dne 1877
mp 793 236 1878
intro 1879
gen 1880
mp 96 236 1881
intro 1882
dne 1883
intro 1884
intro 1885
gen 1886
gen 1887
gen 1888
mp 106 1800 1889
intro 1890
= 346 1
spec 86 0 236
= 851 1
subst 1894 5 1 236 855
mp 1892 1893 1895
intro 1896
intro 1897
gen 1898
gen 1899
mp 91 1891 1900
intro 1901
spec 80 1 236
spec 3 1 236
mp 3 1903 1904
intro 1905
gen 1906
mp 83 1902 1907
intro 1908
= 344 1
spec 75 0 236
mp 1910 1911 350
intro 1912
gen 1913
mp 78 1909 1914
intro 1915
+ 92 17
* 1917 5
= 1918 1
* 1 18
* 5 1917
= 1921 1
+ 509 55
+ 1298 478
= 1924 1
+ 61 55
+ 128 478
+ 128 1
= 1927 1928
spec 57 1 236
spec 56 5 1930
refl 1926
law 1932
subst 1929 55 50 1931 1933
= 1924 487
spec 56 17 1930
refl 1923
law 1937
subst 1935 509 61 1936 1938
subst 1925 1926 68 1934 1939
* 5 93
+ 1298 50
= 1941 1942
spec 65 1 236
spec 64 17 1944
spec 1943 5 1945
subst 1922 1923 68 1940 1946
* 1917 1
* 1 1917
= 1948 1949
spec 57 18 236
spec 1950 1 1951
subst 1919 1920 68 1947 1952
gen 1953
gen 1954
gen 1955
mp 72 1916 1956
intro 1957
+ 5 159
* 17 1959
* 17 159
+ 60 1961
= 1960 1962
imp 63 1963
all 1964
* 5 344
* 5 0
+ 50 1967
= 1966 1968
ind 63
* 17 346
= 1971 1
= 60 1
+ 50 0
+ 60 0
= 1975 689
* 17 0
= 1 1977
mul0 5
law 1979
refl 1967
law 1981
subst 1978 1967 0 1980 1982
refl 1974
law 1984
subst 1976 0 1967 1983 1985
= 1 1975
add0 50
law 1988
subst 1987 1974 50 1989 1985
subst 1973 1974 1968 1986 1990
= 1971 61
refl 1966
law 1993
subst 1992 344 1 350 1994
subst 1972 50 1968 1991 1995
mp 1969 1970 1996
+ 17 6
* 92 1998
= 1999 1
* 17 9
s 18
* 92 2002
= 2003 1
+ 59 17
* 92 18
+ 2006 92
= 2007 1
+ 62 17
+ 431 128
+ 2010 92
= 2011 1
+ 61 17
+ 60 2013
+ 128 92
+ 431 2015
= 2016 694
* 92 6
= 1 2018
mulS 17 1
law 2020
refl 1961
law 2022
subst 2019 1961 2013 2021 2023
refl 2014
law 2025
subst 2017 2013 1961 2024 2026
+ 2010 1
+ 431 1928
= 2028 2029
+ 666 5
+ 2031 1
+ 666 8
= 2032 2033
all 2034
spec 23 60 236
spec 2035 61 2036
spec 2030 17 2037
subst 2012 2014 1962 2027 2038
= 2007 934
refl 2005
law 2041
subst 2040 59 62 236 2042
subst 2008 2009 1962 2039 2043
mulS 17 8
law 2045
subst 2004 2005 1962 2044 2046
= 1999 1442
addS 5 1
law 2049
refl 1960
law 2051
subst 2048 1959 9 2050 2052
subst 2000 2001 1962 2047 2053
intro 2054
gen 2055
mp 1965 1997 2056
gen 2057
gen 2058
mp 66 1958 2059
intro 2060
* 5 159
* 159 5
= 2062 2063
imp 56 2064
all 2065
* 1 0
= 2067 42
ind 56
= 1967 1
* 0 5
= 1 2071
spec 43 1 236
refl 42
law 2074
subst 2072 42 0 2073 2075
mul0 1
law 2077
subst 2070 0 42 2076 2078
mp 2068 2069 2079
* 17 6
= 2081 1
+ 50 5
+ 60 17
= 2084 1
+ 55 5
* 6 17
= 1 2087
spec 53 1 236
spec 52 5 2089
refl 2063
law 2091
subst 2088 2063 2086 2090 2092
= 2084 846
refl 2083
law 2095
subst 2094 50 55 236 2096
subst 2085 2086 2063 2093 2097
mulS 5 1
law 2099
subst 2082 2083 2063 2098 2100
intro 2101
gen 2102
mp 2066 2080 2103
gen 2104
mp 58 2061 2105
intro 2106
* 6 159
+ 2062 159
= 2108 2109
imp 52 2110
all 2111
* 159 0
+ 2067 0
= 2113 2114
ind 52
* 6 0
= 2117 1
+ 1967 0
= 1 2119
add0 2067
law 2121
refl 2114
law 2123
subst 2120 2114 2067 2122 2124
= 1 1967
refl 2067
law 2127
subst 2126 2067 0 2078 2128
subst 392 2067 2114 2125 2129
mul0 159
law 2131
subst 2118 0 2114 2130 2132
mp 2115 2116 2133
* 148 6
= 2135 1
+ 49 6
* 148 5
+ 2138 148
= 2139 1
+ 51 6
+ 60 5
+ 2142 148
= 2143 1
+ 51 5
s 2145
+ 2142 17
s 2147
= 2148 1
+ 2083 1
s 2150
+ 2084 5
s 2152
= 2153 1
+ 2083 159
+ 2084 6
+ 1 6
= 2156 2157
= 1 2081
refl 2062
law 2160
subst 2159 2062 2083 2100 2161
refl 2155
law 2163
subst 2158 2083 2062 2162 2164
= 1 2156
addS 2083 1
law 2167
subst 2166 2155 2151 2168 2164
subst 2154 2155 2109 2165 2169
= 2148 159
+ 2142 1
+ 689 5
= 2172 2173
+ 431 5
+ 2175 1
+ 694 5
= 2176 2177
all 2178
spec 29 50 236
spec 2179 1 2180
spec 2174 5 2181
refl 2146
law 2183
subst 2171 2145 2150 2182 2184
subst 2149 2151 2109 2170 2185
addS 51 5
law 2187
subst 2144 2146 2109 2186 2188
+ 1 148
= 2139 2190
refl 2137
law 2192
subst 2191 49 51 236 2193
subst 2140 2141 2109 2189 2194
mulS 6 1
law 2196
subst 2136 2137 2109 2195 2197
intro 2198
gen 2199
mp 2112 2134 2200
gen 2201
mp 54 2107 2202
intro 2203
* 45 159
= 2205 159
imp 47 2206
all 2207
* 45 0
= 2209 0
ind 47
mul0 45
law 2212
mp 2210 2211 2213
* 45 6
= 2215 1
+ 46 45
+ 568 45
= 2218 1
+ 46 0
s 2220
+ 568 0
s 2222
= 2223 1
s 46
s 568
= 2226 159
refl 2225
law 2228
subst 2227 46 1 236 2229
= 2223 159
add0 46
law 2232
refl 2221
law 2234
subst 2231 2220 46 2233 2235
subst 2224 2225 159 2230 2236
addS 46 0
law 2238
subst 2219 2221 159 2237 2239
mulS 45 1
law 2241
subst 2216 2217 159 2240 2242
intro 2243
gen 2244
mp 2208 2214 2245
mp 48 2204 2246
intro 2247
* 0 159
= 2249 0
imp 43 2250
all 2251
* 0 0
= 2253 0
ind 43
mul0 0
law 2256
mp 2254 2255 2257
* 0 6
= 2259 1
+ 42 0
+ 2071 0
= 2262 1
add0 42
law 2264
subst 2263 42 0 236 2265
mulS 0 1
law 2267
subst 2260 2261 0 2266 2268
intro 2269
gen 2270
mp 2252 2258 2271
mp 44 2248 2272
intro 2273
+ 17 159
= 2275 1959
imp 2276 37
imp 38 2277
all 2278
= 346 344
imp 2280 84
ind 38
= 17 1
subst 1894 344 1 350 236
= 1 851
refl 346
law 2286
subst 2285 346 5 855 2287
subst 2283 346 1 2284 2288
intro 2289
mp 2281 2282 2290
= 1097 9
inj 25 8
law 2293
+ 92 6
= 2295 1
subst 2296 1959 9 2050 236
= 1 2295
addS 17 1
law 2299
refl 2275
law 2301
subst 2298 2275 1097 2300 2302
subst 1100 2275 9 2297 2303
mp 2292 2294 2304
mp 36 236 2305
intro 2306
intro 2307
gen 2308
mp 2279 2291 2309
gen 2310
gen 2311
mp 41 2274 2312
intro 2313
+ 92 18
= 2315 1
+ 1917 5
= 2317 1
+ 1709 1
+ 17 92
+ 2320 1
+ 17 93
= 2321 2322
spec 1235 17 1236
spec 2323 1 2324
= 2317 13
spec 1110 5 1111
refl 19
law 2328
subst 2326 18 1709 2327 2329
subst 2318 2319 31 2325 2330
= 1 2317
+ 1917 1
+ 92 25
= 2333 2334
= 785 1729
all 2336
spec 23 17 236
spec 2337 5 2338
spec 2335 1 2339
subst 2332 19 20 2340 2329
subst 2316 19 31 2331 2341
gen 2342
gen 2343
gen 2344
mp 35 2314 2345
intro 2346
+ 17 13
+ 115 17
= 1 2349
spec 2337 1 2338
spec 1234 5 2351
refl 26
law 2353
subst 2350 26 2348 2352 2354
= 2315 93
refl 20
law 2357
subst 2356 8 13 1765 2358
subst 2316 2348 26 2355 2359
subst 2318 20 26 2360 2340
gen 2361
gen 2362
gen 2363
mp 30 2347 2364
intro 2365
+ 18 159
+ 17 1959
= 2367 2368
imp 21 2369
all 2370
+ 8 0
+ 5 344
= 2372 2373
ind 21
+ 18 0
= 2376 1
= 18 25
= 1 346
refl 344
law 2380
subst 2379 344 1 350 2381
refl 8
law 2383
subst 2378 1 344 2382 2384
add0 8
law 2386
subst 2377 8 2373 2385 2387
mp 2374 2375 2388
+ 1917 6
= 2390 1
s 19
s 2317
= 2393 1
s 20
s 2315
= 2396 1
+ 17 9
+ 92 2002
= 2399 93
= 1 1998
refl 1959
law 2402
subst 2401 1959 9 2050 2403
refl 2398
law 2405
subst 2400 9 1959 2404 2406
= 1 2399
addS 17 8
law 2409
subst 2408 2398 2395 2410 2406
subst 2397 2398 2368 2407 2411
= 2393 159
refl 2392
law 2414
subst 2413 19 20 236 2415
subst 2394 2395 2368 2412 2416
addS 18 1
law 2418
subst 2391 2392 2368 2417 2419
intro 2420
gen 2421
mp 2371 2389 2422
gen 2423
gen 2424
mp 24 2366 2425
intro 2426
+ 159 5
= 1959 2428
imp 14 2429
all 2430
= 344 2
ind 14
+ 0 5
= 1 2434
refl 2
law 2436
subst 2435 2 1 1904 2437
subst 1892 1 2 2438 350
mp 2432 2433 2439
= 1998 1
= 2002 1
s 13
+ 6 17
= 1 2444
spec 11 1 236
spec 10 5 2446
refl 2428
law 2448
subst 2445 2428 2443 2447 2449
= 2002 159
refl 9
law 2452
subst 2451 8 13 236 2453
subst 2442 2443 2428 2450 2454
subst 2441 9 2428 2455 2050
intro 2456
gen 2457
mp 2431 2440 2458
gen 2459
mp 16 2427 2460
intro 2461
+ 6 159
s 1959
= 2463 2464
imp 10 2465
all 2466
+ 159 0
= 2468 345
ind 10
+ 6 0
= 2471 1
subst 1057 1 344 2382 362
add0 159
law 2474
subst 2472 159 345 2473 2475
mp 2469 2470 2476
+ 148 6
= 2478 1
s 7
+ 148 5
s 2481
= 2482 1
s 9
s 2002
= 2485 159
refl 2484
law 2487
subst 2486 9 1959 2404 2488
= 2482 159
refl 2480
law 2491
subst 2490 7 9 236 2492
subst 2483 2484 2464 2489 2493
addS 6 1
law 2495
subst 2479 2480 2464 2494 2496
intro 2497
gen 2498
mp 2467 2477 2499
gen 2500
mp 12 2462 2501
intro 2502
+ 0 159
= 2504 159
imp 3 2505
all 2506
+ 0 0
= 2508 0
ind 3
add0 0
law 2511
mp 2509 2510 2512
+ 0 6
= 2514 1
s 2
s 2434
= 2517 159
refl 2516
law 2519
subst 2518 2 1 236 2520
addS 0 1
law 2522
subst 2515 2516 159 2521 2523
intro 2524
gen 2525
mp 2507 2513 2526
mp 4 2503 2527"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((Nat.succ 0) + n4) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((n4 * n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (n0 * n3)) + n6) = (n2 + n1)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (((Nat.succ 0) + n4) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n5 = 0))) → ((∃ n6 : Nat, (((n4 * n5) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) → (∃ n6 : Nat, (((Nat.succ (n0 * n3)) + n6) = (n2 + n1))))))))))))))) :=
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
