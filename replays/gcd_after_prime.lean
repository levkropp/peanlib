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
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
* 27 3
v n4
= 28 29
imp 30 7
all 31
imp 32 7
v n3
= 28 34
imp 35 7
all 36
imp 37 7
= 12 5
imp 39 7
all 40
imp 41 7
= 12 29
imp 43 7
all 44
imp 45 7
= 12 34
imp 47 7
all 48
imp 49 7
imp 46 50
imp 42 51
all 52
imp 53 7
imp 38 54
imp 55 7
imp 56 7
imp 33 57
imp 58 7
* 5 29
= 12 60
imp 61 7
all 62
imp 63 7
* 13 5
= 12 65
imp 66 7
all 67
imp 68 7
= 12 27
imp 70 7
all 71
imp 72 7
imp 46 73
imp 69 74
all 75
imp 76 7
imp 50 77
imp 78 7
imp 79 7
imp 64 80
imp 81 7
= 3 11
imp 83 7
* 29 11
= 3 85
imp 84 86
imp 82 87
imp 59 88
imp 26 89
all 90
all 91
all 92
all 93
all 94"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
= 48 5
imp 233 86
all 234
imp 235 86
imp 236 193
all 237
* 114 1
= 239 17
imp 240 86
all 241
imp 242 86
= 239 66
imp 244 86
all 245
imp 246 86
imp 243 247
all 248
all 249
all 250
= 17 0
imp 252 86
* 114 17
* 254 1
= 255 150
imp 256 86
all 257
imp 258 86
= 67 5
imp 260 86
all 261
imp 262 86
imp 259 263
imp 253 264
all 265
all 266
all 267
imp 218 86
all 269
imp 270 86
imp 271 193
all 272
= 56 17
imp 274 86
all 275
imp 276 86
imp 277 277
imp 94 278
all 279
imp 280 86
imp 89 281
imp 282 86
imp 283 86
imp 94 284
imp 285 86
all 286
+ 51 1
= 288 5
imp 289 86
all 290
imp 291 86
imp 292 199
all 293
= 288 6
imp 295 86
all 296
imp 297 86
all 298
s 114
= 7 300
imp 301 86
all 302
imp 303 86
* 300 1
+ 305 5
= 306 17
imp 307 86
all 308
imp 309 86
imp 310 86
imp 304 311
imp 312 86
imp 313 86
all 314
imp 315 86
all 316
all 317
= 7 114
imp 319 86
all 320
imp 321 86
+ 66 1
= 323 114
imp 324 86
imp 322 325
imp 326 86
imp 327 86
all 328
imp 329 86
imp 330 86
all 331
imp 332 86
imp 292 333
all 334
all 335
= 1 114
imp 252 337
= 288 114
imp 339 86
all 340
imp 341 86
+ 239 5
= 343 129
imp 344 86
all 345
imp 346 86
imp 347 86
imp 322 348
imp 349 86
imp 342 350
imp 351 86
imp 338 352
imp 353 86
imp 327 354
all 355
all 356
all 357
all 358
= 5 0
= 1 17
imp 360 361
= 288 17
imp 363 86
all 364
imp 365 86
= 7 17
imp 367 86
all 368
imp 369 86
+ 67 5
= 371 114
imp 372 86
all 373
imp 374 86
imp 375 86
imp 370 376
imp 377 86
imp 366 378
imp 379 86
imp 362 380
imp 381 86
imp 382 86
all 383
imp 384 86
all 385
all 386
imp 175 110
all 388
all 389
= 56 114
imp 391 86
all 392
imp 393 86
= 56 129
imp 395 86
all 396
imp 397 86
imp 394 277
imp 398 399
all 400
imp 401 86
imp 277 402
imp 403 86
imp 404 86
imp 394 405
imp 406 86
imp 398 277
imp 394 408
all 409
imp 410 86
imp 394 411
imp 412 86
imp 413 86
imp 277 414
imp 415 86
imp 407 416
all 417
all 418
all 419
= 239 18
imp 421 86
all 422
imp 423 86
= 239 5
imp 425 86
all 426
imp 427 86
imp 424 428
imp 243 429
all 430
all 431
all 432
imp 424 243
imp 428 434
all 435
all 436
all 437
+ 17 150
+ 0 239
= 439 440
imp 441 86
all 442
imp 443 86
imp 444 86
all 445
imp 446 86
imp 447 263
all 448
all 449
v n5
* 451 5
+ 129 452
* 451 1
+ 114 454
= 453 455
imp 456 86
all 457
imp 458 86
imp 459 86
all 460
imp 461 86
+ 114 452
+ 17 454
= 463 464
imp 465 86
all 466
imp 467 86
imp 468 86
all 469
imp 470 86
= 453 464
imp 472 86
all 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 471 478
imp 462 479
all 480
all 481
all 482
all 483
* 129 5
+ 114 485
* 129 1
+ 17 487
= 486 488
imp 489 86
all 490
imp 491 86
imp 492 86
all 493
imp 494 86
+ 17 485
+ 114 487
= 496 497
imp 498 86
all 499
imp 500 86
imp 501 86
all 502
imp 503 86
imp 495 504
all 505
all 506
all 507
= 487 114
imp 509 86
all 510
imp 511 86
imp 495 471
imp 512 513
all 514
all 515
all 516
all 517
imp 263 447
all 519
all 520
= 56 451
imp 522 86
all 523
imp 524 86
imp 525 277
imp 398 526
all 527
imp 528 86
imp 398 529
imp 530 86
imp 531 86
imp 394 532
imp 533 86
imp 394 526
all 535
imp 536 86
imp 398 537
imp 538 86
imp 539 86
imp 277 540
imp 541 86
imp 534 542
imp 462 543
all 544
all 545
all 546
all 547
imp 252 360
= 7 129
imp 550 86
all 551
imp 552 86
+ 254 1
= 554 129
imp 555 86
imp 553 556
imp 557 86
imp 558 86
all 559
imp 560 86
imp 342 561
imp 562 86
imp 549 563
imp 564 86
imp 327 565
all 566
all 567
all 568
all 569
imp 360 193
imp 366 330
imp 572 86
imp 571 573
imp 574 86
imp 575 86
all 576
imp 577 86
all 578
all 579
imp 202 370
all 581
all 582
s 129
+ 584 1
s 451
= 585 586
imp 587 86
all 588
imp 589 86
* 584 5
+ 591 114
= 592 451
* 584 1
+ 594 17
= 595 451
imp 596 206
imp 593 597
imp 590 598
all 599
all 600
all 601
all 602
all 603
all 604
+ 300 1
= 606 451
imp 607 86
all 608
imp 609 86
* 129 114
+ 611 17
= 612 451
imp 613 86
imp 610 614
imp 615 86
= 7 451
imp 617 86
all 618
imp 619 86
+ 485 1
= 621 451
imp 622 86
imp 620 623
imp 624 86
= 114 5
= 17 1
imp 627 86
imp 626 628
imp 629 86
imp 625 630
imp 616 631
all 632
all 633
all 634
all 635
all 636
all 637
imp 354 327
imp 565 639
imp 342 640
all 641
all 642
all 643
all 644
imp 354 324
imp 565 646
all 647
all 648
all 649
all 650
+ 129 239
= 439 652
imp 653 86
all 654
imp 655 86
imp 656 86
all 657
imp 658 86
imp 382 659
all 660
all 661
all 662
= 114 0
= 5 17
imp 664 665
= 288 129
imp 667 86
all 668
imp 669 86
= 171 129
imp 671 86
all 672
imp 673 86
+ 487 17
= 675 114
imp 676 86
all 677
imp 678 86
imp 679 86
imp 674 680
imp 681 86
imp 670 682
imp 683 86
imp 666 684
imp 685 86
imp 525 408
all 687
imp 688 86
imp 394 689
imp 690 86
imp 691 86
imp 398 692
imp 693 86
imp 542 694
imp 686 695
all 696
all 697
all 698
all 699
= 25 114
imp 701 86
all 702
imp 703 86
imp 407 86
all 705
imp 706 86
imp 704 707
all 708
all 709
all 710
all 707
all 712
imp 263 428
imp 243 714
all 715
all 716
all 717
imp 263 259
all 719
all 720
all 721
= 239 451
imp 723 86
all 724
imp 725 86
= 239 129
imp 727 86
all 728
imp 729 86
v n6
= 56 731
imp 732 86
all 733
imp 734 86
imp 525 398
imp 735 736
all 737
imp 738 86
imp 730 739
imp 740 86
imp 741 86
imp 726 742
imp 743 86
* 17 451
= 56 745
imp 746 86
all 747
imp 748 86
* 17 129
= 56 750
imp 751 86
all 752
imp 753 86
* 17 114
= 56 755
imp 756 86
all 757
imp 758 86
imp 754 759
imp 749 760
imp 744 761
all 762
all 763
all 764
all 765
all 766
imp 360 86
= 67 114
imp 769 86
all 770
imp 771 86
* 451 129
= 67 773
imp 774 86
all 775
imp 776 86
* 731 451
= 56 778
imp 779 86
all 780
imp 781 86
imp 782 408
all 783
imp 784 86
imp 394 785
= 56 773
imp 787 86
all 788
imp 789 86
imp 786 86
imp 791 86
imp 790 792
hyp
mp 791 794 794
intro 795
intro 796
mp 793 794 797
intro 798
dne 799
mp 784 794 794
intro 801
intro 802
mp 786 800 803
intro 804
dne 805
spec 783 5 806
* 114 129
= 1 773
* 1 451
= 454 810
spec 63 129 794
spec 811 114 812
refl 611
law 814
subst 809 611 808 813 815
= 67 129
imp 817 86
all 818
imp 819 86
= 239 452
imp 821 86
all 822
imp 823 86
imp 726 824
= 487 17
imp 826 86
all 827
imp 828 86
= 487 66
imp 830 86
all 831
imp 832 86
imp 829 833
all 834
spec 250 5 794
spec 835 114 836
spec 825 129 837
imp 398 394
imp 525 839
all 840
imp 841 86
imp 772 842
imp 843 86
imp 844 86
imp 820 845
mp 820 794 794
intro 847
intro 848
mp 846 794 849
intro 850
dne 851
mp 820 838 852
subst 428 808 611 816 853
mp 777 807 854
mp 844 794 794
intro 856
intro 857
mp 846 794 858
intro 859
dne 860
mp 772 794 794
intro 862
intro 863
mp 843 861 864
intro 865
dne 866
mp 772 855 867
* 451 17
= 5 869
* 731 114
= 239 871
= 1 5
= 1 51
imp 874 86
v n7
= 56 876
imp 877 86
all 878
imp 879 86
= 1 731
imp 875 881
imp 880 882
s 51
+ 884 1
= 885 731
imp 886 86
all 887
imp 888 86
all 883
imp 890 86
imp 889 891
mp 890 794 794
intro 893
intro 894
mp 892 794 895
intro 896
dne 897
spec 883 1 898
* 150 1
* 114 731
= 900 901
imp 902 86
all 903
imp 904 86
imp 664 86
* 148 1
= 907 485
imp 908 86
all 909
imp 910 86
imp 911 263
imp 906 912
= 129 0
imp 914 86
* 869 1
= 916 452
imp 917 86
all 918
imp 919 86
imp 920 263
imp 915 921
all 922
spec 267 17 794
spec 923 1 924
spec 913 451 925
mp 253 926 794
= 907 5
imp 928 86
all 929
imp 930 86
* 731 1
* 1 731
= 932 933
spec 63 451 794
spec 934 17 935
* 876 129
= 56 937
imp 938 86
all 939
imp 940 86
= 1 150
refl 67
law 943
subst 942 67 5 794 944
* 731 129
= 67 946
imp 947 86
all 948
imp 949 86
= 67 778
imp 951 86
all 952
imp 953 86
= 487 731
imp 955 86
all 956
imp 957 86
= 487 451
imp 959 86
all 960
imp 961 86
imp 735 525
imp 880 963
all 964
imp 965 86
imp 962 966
imp 967 86
imp 968 86
imp 958 969
imp 970 86
* 876 731
= 56 972
imp 973 86
all 974
imp 975 86
* 876 451
= 56 977
imp 978 86
all 979
imp 980 86
imp 981 941
imp 976 982
imp 971 983
= 454 876
imp 985 86
all 986
imp 987 86
= 454 731
imp 989 86
all 990
imp 991 86
v n8
= 56 993
imp 994 86
all 995
imp 996 86
imp 880 735
imp 997 998
all 999
imp 1000 86
imp 992 1001
imp 1002 86
imp 1003 86
imp 988 1004
imp 1005 86
* 17 876
= 56 1007
imp 1008 86
all 1009
imp 1010 86
* 17 731
= 56 1012
imp 1013 86
all 1014
imp 1015 86
imp 1016 749
imp 1011 1017
imp 1006 1018
all 1019
= 239 993
imp 1021 86
all 1022
imp 1023 86
= 239 876
imp 1025 86
all 1026
imp 1027 86
v n9
= 56 1029
imp 1030 86
all 1031
imp 1032 86
imp 997 398
imp 1033 1034
all 1035
imp 1036 86
imp 1028 1037
imp 1038 86
imp 1039 86
imp 1024 1040
imp 1041 86
* 17 993
= 56 1043
imp 1044 86
all 1045
imp 1046 86
imp 1011 759
imp 1047 1048
imp 1042 1049
all 1050
all 1051
= 239 1029
imp 1053 86
all 1054
imp 1055 86
v n10
= 56 1057
imp 1058 86
all 1059
imp 1060 86
imp 1061 736
all 1062
imp 1063 86
imp 730 1064
imp 1065 86
imp 1066 86
imp 1056 1067
imp 1068 86
* 17 1029
= 56 1070
imp 1071 86
all 1072
imp 1073 86
imp 1074 760
imp 1069 1075
all 1076
all 1077
all 1078
spec 766 129 794
spec 1079 114 1080
spec 1052 17 1081
spec 1020 451 1082
spec 984 5 1083
mp 744 1084 794
imp 525 394
imp 976 1086
all 1087
imp 1088 86
imp 820 1089
imp 1090 86
imp 1091 86
imp 954 1092
mp 954 794 794
intro 1094
intro 1095
mp 1093 794 1096
intro 1097
dne 1098
mp 954 1085 1099
* 114 451
* 451 114
= 1 946
spec 934 114 935
refl 1102
law 1105
subst 1103 1102 1101 1104 1106
spec 825 451 837
mp 1091 794 794
intro 1109
intro 1110
mp 1093 794 1111
intro 1112
dne 1113
mp 1090 1114 849
intro 1115
dne 1116
mp 820 1108 1117
subst 428 1101 1102 1107 1118
mp 950 1100 1119
subst 941 5 67 945 1120
subst 931 869 745 936 1121
mp 905 927 1122
mp 735 899 1123
= 239 114
refl 1
law 1126
subst 873 1 51 794 1127
spec 53 17 794
subst 1125 51 1 1128 1129
subst 627 67 17 1130 945
mp 665 794 1131
intro 1132
mp 875 1124 1133
subst 873 1 451 1134 1127
= 1 871
refl 869
law 1137
subst 1136 869 745 936 1138
subst 872 451 1 1135 1139
subst 627 67 869 1140 945
mp 870 794 1141
intro 1142
gen 1143
mp 262 868 1144
intro 1145
dne 1146
intro 1147
refl 5
law 1149
subst 361 5 0 794 1150
spec 237 1 794
subst 277 5 0 794 868
mp 236 1152 1153
subst 106 0 5 1151 1154
mp 873 794 1155
intro 1156
mp 768 1148 1157
intro 1158
intro 1159
intro 1160
intro 1161
gen 1162
gen 1163
gen 1164
gen 1165
gen 1166
intro 1167
= 56 901
imp 1169 86
all 1170
imp 1171 86
= 56 1101
imp 1173 86
all 1174
imp 1175 86
* 129 876
= 56 1177
imp 1178 86
all 1179
imp 1180 86
* 129 731
= 56 1182
imp 1183 86
all 1184
imp 1185 86
imp 1186 277
imp 1181 1187
all 1188
imp 1189 86
imp 1176 1190
imp 1191 86
imp 1192 86
imp 1172 1193
imp 1194 86
imp 1195 86
all 1196
* 451 993
= 56 1198
imp 1199 86
all 1200
imp 1201 86
imp 1202 399
all 1203
imp 1204 86
imp 277 1205
imp 1206 86
imp 1207 86
imp 1181 1208
imp 1209 86
imp 1210 86
all 1211
imp 1212 86
* 5 114
* 5 129
spec 712 1215 794
spec 1213 1214 1216
= 67 808
imp 1218 86
all 1219
imp 1220 86
= 239 1101
imp 1222 86
all 1223
imp 1224 86
= 239 901
imp 1226 86
all 1227
imp 1228 86
mp 1192 794 794
intro 1230
intro 1231
mp 1194 794 1232
intro 1233
dne 1234
mp 1189 794 794
intro 1236
intro 1237
mp 1191 1235 1238
intro 1239
dne 1240
spec 1188 17 1241
= 745 745
spec 1227 451 794
refl 745
law 1245
mp 1243 1244 1246
intro 1247
mp 1229 1242 1248
= 750 750
spec 1223 129 794
refl 750
law 1252
mp 1250 1251 1253
intro 1254
mp 1225 1249 1255
* 129 451
= 239 1257
imp 1258 86
all 1259
imp 1260 86
= 67 1257
imp 1262 86
all 1263
imp 1264 86
= 487 5
imp 1266 86
all 1267
imp 1268 86
imp 428 1269
imp 512 1270
= 454 17
imp 1272 86
all 1273
imp 1274 86
= 454 5
imp 1276 86
all 1277
imp 1278 86
imp 263 1279
imp 1275 1280
all 1281
spec 717 17 794
spec 1282 5 1283
spec 1271 808 1284
= 239 1182
imp 1286 86
all 1287
imp 1288 86
= 239 1177
imp 1290 86
all 1291
imp 1292 86
* 451 876
= 56 1294
imp 1295 86
all 1296
imp 1297 86
imp 1298 394
imp 1202 1299
= 67 1182
imp 1301 86
all 1302
imp 1303 86
all 1300
imp 1305 86
imp 1304 1306
= 67 1177
imp 1308 86
all 1309
imp 1310 86
imp 1307 86
imp 1312 86
imp 1311 1313
mp 1312 794 794
intro 1315
intro 1316
mp 1314 794 1317
intro 1318
dne 1319
mp 1305 794 794
intro 1321
intro 1322
mp 1307 1320 1323
intro 1324
dne 1325
spec 1300 17 1326
mp 1293 1327 794
mp 1289 1328 794
mp 243 1285 1329
* 451 731
= 56 1331
imp 1332 86
all 1333
imp 1334 86
imp 263 920
* 731 17
* 1337 1
* 731 5
= 1338 1339
imp 1340 86
all 1341
imp 1342 86
imp 263 1343
all 1344
spec 721 114 794
spec 1345 1 1346
spec 1336 129 1347
mp 1003 794 794
intro 1349
intro 1350
mp 1005 794 1351
intro 1352
dne 1353
mp 1000 794 794
intro 1355
intro 1356
mp 1002 1354 1357
intro 1358
dne 1359
spec 999 1 1360
* 485 1
= 1362 1177
imp 1363 86
all 1364
imp 1365 86
= 451 0
imp 1367 86
imp 1343 263
imp 1368 1369
all 1370
spec 267 114 794
spec 1371 1 1372
spec 922 731 1373
mp 906 1374 794
= 1 485
refl 239
law 1377
subst 1376 239 5 794 1378
mp 1311 794 794
intro 1380
intro 1381
mp 1314 794 1382
intro 1383
dne 1384
subst 1202 5 239 1379 1385
mp 1366 1375 1386
mp 880 1361 1387
= 1362 1182
imp 1389 86
all 1390
imp 1391 86
spec 922 451 1373
mp 906 1393 794
mp 1304 794 794
intro 1395
intro 1396
mp 1307 1320 1397
intro 1398
dne 1399
subst 1298 5 239 1379 1400
mp 1392 1394 1401
mp 735 1388 1402
mp 525 1348 1403
subst 1335 239 5 794 1404
mp 1265 1330 1405
mp 1261 794 1406
intro 1407
gen 1408
mp 427 1256 1409
intro 1410
dne 1411
mp 1221 794 1412
intro 1413
gen 1414
mp 1197 1217 1415
intro 1416
dne 1417
mp 759 794 1418
intro 1419
* 5 17
= 1 755
* 1 114
= 1423 0
spec 49 17 794
subst 1424 0 5 1151 1425
refl 1421
law 1427
subst 1422 1421 0 1426 1428
spec 94 1 794
subst 263 0 1421 1429 1430
mp 759 794 1431
intro 1432
mp 768 1420 1433
intro 1434
dne 1435
intro 1436
intro 1437
intro 1438
gen 1439
gen 1440
gen 1441
gen 1442
gen 1443
mp 767 1168 1444
intro 1445
* 611 1
= 1447 148
imp 1448 86
all 1449
imp 1450 86
spec 1449 1 794
* 611 5
= 1453 1
* 114 67
* 129 150
= 1456 487
refl 1455
law 1458
subst 1457 67 5 794 1459
* 1 755
= 1 1456
= 1456 1
* 1 17
* 114 1464
* 129 1214
= 1466 1
* 1 254
* 5 611
= 1469 56
* 1 129
= 487 1471
spec 63 114 794
spec 1472 17 1473
refl 1468
law 1475
subst 1470 254 755 1474 1476
* 1423 17
* 1215 1
* 5 487
= 1479 1480
spec 83 1 794
spec 82 114 1482
spec 1481 17 1483
* 239 17
* 485 114
= 1486 1423
spec 1472 1 1473
refl 1485
law 1489
subst 1487 239 1423 1488 1490
= 1 1486
* 129 56
= 1362 1493
* 452 1
* 451 56
= 1495 1496
all 1497
spec 83 114 794
spec 1498 1 1499
spec 1494 17 1500
subst 1492 1485 1465 1501 1490
subst 1467 1485 1478 1491 1502
subst 1467 1478 1468 1484 1503
subst 1467 1468 1461 1477 1504
= 239 1423
spec 63 17 794
spec 1506 1 1507
subst 1457 67 1464 1508 1459
subst 1463 1465 1461 1505 1509
subst 1462 1455 1461 1510 1459
* 755 1
* 808 5
= 1513 1
* 17 1423
* 114 1215
= 1516 1
* 1464 114
* 1214 1
* 5 239
= 1519 1520
spec 82 17 1482
spec 1521 114 1522
* 67 114
* 150 129
= 1525 1471
refl 1524
law 1527
subst 1526 67 1464 1508 1528
= 1 1525
* 114 56
= 900 1531
all 1494
spec 83 17 794
spec 1533 1 1534
spec 1532 114 1535
subst 1530 1524 1515 1536 1528
subst 1517 1524 1518 1529 1537
subst 1517 1518 1461 1523 1538
* 17 239
* 114 485
= 1541 239
refl 1540
law 1543
subst 1542 239 1423 1488 1544
* 808 1
* 114 487
= 1546 1547
spec 1533 114 1534
spec 1548 1 1549
subst 1514 1540 1515 1545 1550
subst 1514 1515 1461 1539 1551
= 1453 61
refl 255
law 1554
subst 1553 254 755 1474 1555
subst 1454 1512 1461 1552 1556
subst 1454 1461 1455 1511 1557
subst 1454 1455 150 1460 1558
mp 256 1452 1559
intro 1560
mp 1451 794 1561
intro 1562
gen 1563
mp 262 794 1564
intro 1565
dne 1566
intro 1567
gen 1568
gen 1569
gen 1570
mp 722 1446 1571
intro 1572
= 454 114
imp 1574 86
all 1575
imp 1576 86
= 1493 17
spec 1575 56 794
* 451 66
= 1580 1
* 869 5
= 1582 1
= 1582 61
refl 1362
law 1585
subst 1584 485 114 794 1586
subst 1583 239 17 794 1587
= 1 1582
* 451 67
= 916 1590
* 1339 1
* 731 56
= 1592 1593
all 1594
spec 83 129 794
spec 1595 5 1596
spec 1591 1 1597
subst 1589 1362 1493 1598 1586
subst 1581 1362 17 1588 1599
mp 1578 1579 1600
intro 1601
mp 1577 794 1602
intro 1603
gen 1604
mp 242 794 1605
intro 1606
dne 1607
mp 829 794 1608
intro 1609
gen 1610
mp 242 794 1611
intro 1612
dne 1613
intro 1614
intro 1615
gen 1616
gen 1617
gen 1618
mp 718 1573 1619
intro 1620
= 25 17
imp 1622 86
all 1623
imp 1624 86
= 115 114
imp 1626 86
all 1627
imp 1628 86
imp 525 399
all 1630
imp 1631 86
imp 277 1632
imp 1633 86
imp 1634 86
imp 398 1635
imp 1636 86
imp 1637 86
all 1638
imp 1639 86
imp 1629 1640
= 25 129
imp 1642 86
all 1643
imp 1644 86
imp 1645 707
all 1646
spec 710 5 794
spec 1647 5 1648
spec 1641 1 1649
spec 99 5 794
mp 1625 1650 1651
gen 1652
gen 1653
mp 713 1621 1654
intro 1655
= 25 300
imp 1657 86
all 1658
imp 1659 86
imp 1660 707
all 1661
all 1662
imp 710 1663
all 1664
= 25 0
imp 1666 86
all 1667
imp 1668 86
imp 1669 707
all 1670
all 1671
ind 710
imp 394 278
all 1674
imp 1675 86
imp 89 1676
imp 1677 86
imp 1678 86
imp 277 1679
imp 1680 86
spec 705 1 794
= 67 17
imp 1683 86
all 1684
imp 1685 86
imp 394 394
imp 277 1687
all 1688
imp 1689 86
imp 1686 1690
imp 1691 86
imp 1692 86
imp 263 1693
imp 1694 86
spec 272 5 794
mp 1669 1696 794
subst 361 5 0 1697 1150
spec 286 1 794
subst 1695 0 5 1698 1699
mp 1681 1682 1700
intro 1701
intro 1702
gen 1703
gen 1704
mp 1672 1673 1705
imp 252 873
= 343 17
imp 1708 86
all 1709
imp 1710 86
imp 1711 86
imp 322 1712
imp 1713 86
imp 342 1714
imp 1715 86
imp 1707 1716
imp 1717 86
imp 1718 86
all 1719
spec 386 1 794
spec 385 5 1721
imp 694 86
all 1723
imp 1724 86
imp 542 86
all 1726
= 8 129
imp 1728 86
all 1729
imp 1730 86
= 25 451
imp 1732 86
all 1733
imp 1734 86
imp 1735 707
= 25 731
imp 1737 86
all 1738
imp 1739 86
imp 1740 707
all 1741
spec 1742 1 794
spec 1736 17 1743
= 7 584
imp 1745 86
all 1746
imp 1747 86
spec 389 1 794
spec 388 114 1749
= 115 584
imp 1751 86
all 1752
imp 1753 86
= 130 5
imp 1755 86
all 1756
imp 1757 86
imp 1758 188
imp 674 1759
= 606 17
imp 1761 86
all 1762
imp 1763 86
= 606 5
imp 1765 86
all 1766
imp 1767 86
imp 110 1768
imp 1764 1769
all 1770
spec 127 195 794
spec 1771 17 1772
spec 1760 300 1773
mp 1715 794 794
intro 1775
intro 1776
mp 1717 794 1777
intro 1778
dne 1779
= 0 17
imp 1781 86
= 2 114
imp 1783 86
all 1784
imp 1785 86
= 0 1
imp 1787 86
imp 1788 292
imp 104 1789
spec 212 0 794
spec 1790 17 1791
spec 104 17 794
mp 1786 1792 1793
refl 0
law 1795
subst 193 0 17 794 1796
mp 252 794 1797
intro 1798
mp 1782 1794 1799
mp 342 1780 1800
mp 322 794 794
intro 1802
intro 1803
mp 1713 1801 1804
intro 1805
dne 1806
mp 322 1774 1807
mp 1754 1808 794
mp 1748 1750 1809
mp 1731 1744 1810
imp 735 526
all 1812
imp 1813 86
imp 398 1814
imp 1815 86
imp 1816 86
imp 525 1817
imp 1818 86
imp 1819 86
all 1820
imp 1821 86
spec 1820 1 794
= 17 114
imp 914 1824
= 288 451
imp 1826 86
all 1827
imp 1828 86
+ 454 114
= 1830 129
imp 1831 86
all 1832
imp 1833 86
imp 1834 86
imp 610 1835
imp 1836 86
imp 1829 1837
imp 1838 86
imp 1825 1839
imp 1840 86
imp 735 277
imp 398 1842
all 1843
imp 1844 86
imp 525 1845
imp 1846 86
imp 1847 86
imp 394 1848
imp 1849 86
imp 1850 1819
imp 1841 1851
= 5 129
imp 1367 1853
= 288 731
imp 1855 86
all 1856
imp 1857 86
= 171 731
imp 1859 86
all 1860
imp 1861 86
+ 932 17
= 1863 451
imp 1864 86
all 1865
imp 1866 86
imp 1867 86
imp 1862 1868
imp 1869 86
imp 1858 1870
imp 1871 86
imp 1854 1872
imp 1873 86
imp 880 277
imp 394 1875
all 1876
imp 1877 86
imp 735 1878
imp 1879 86
imp 1880 86
imp 277 1881
imp 1882 86
imp 880 1842
all 1884
imp 1885 86
imp 525 1886
imp 1887 86
imp 1888 86
imp 735 1889
imp 1890 86
imp 1883 1891
imp 1874 1892
all 1893
= 731 0
imp 1895 665
= 288 876
imp 1897 86
all 1898
imp 1899 86
= 171 876
imp 1901 86
all 1902
imp 1903 86
* 876 1
+ 1905 17
= 1906 114
imp 1907 86
all 1908
imp 1909 86
imp 1910 86
imp 1904 1911
imp 1912 86
imp 1900 1913
imp 1914 86
imp 1896 1915
imp 1916 86
imp 997 277
imp 394 1918
all 1919
imp 1920 86
imp 880 1921
imp 1922 86
imp 1923 86
imp 277 1924
imp 1925 86
imp 997 408
all 1927
imp 1928 86
imp 394 1929
imp 1930 86
imp 1931 86
imp 880 1932
imp 1933 86
imp 1926 1934
imp 1917 1935
all 1936
all 1937
spec 699 114 794
spec 1938 17 1939
spec 1894 5 1940
spec 1852 1 1941
mp 686 1942 794
mp 542 1943 794
mp 694 1823 1944
intro 1945
mp 1822 794 1946
intro 1947
gen 1948
mp 1727 1811 1949
intro 1950
dne 1951
mp 1725 794 1952
intro 1953
gen 1954
mp 1720 1722 1955
intro 1956
dne 1957
mp 707 794 1958
intro 1959
subst 1695 0 5 1151 1699
mp 1681 1682 1961
intro 1962
mp 707 794 1963
intro 1964
mp 768 1960 1965
intro 1966
dne 1967
intro 1968
gen 1969
gen 1970
intro 1971
gen 1972
mp 1665 1706 1973
mp 711 1656 1974
intro 1975
imp 525 1842
all 1977
imp 1978 86
imp 525 1979
imp 1980 86
imp 1981 86
imp 398 1982
imp 1983 86
imp 1984 1819
imp 735 399
all 1986
imp 1987 86
imp 277 1988
imp 1989 86
imp 1990 86
imp 525 1991
imp 1992 86
imp 394 1842
all 1994
imp 1995 86
imp 525 1996
imp 1997 86
imp 1998 86
imp 277 1999
imp 2000 86
imp 1993 2001
all 2002
spec 419 17 794
spec 2003 114 2004
spec 1985 1 2005
+ 129 454
= 463 2007
imp 2008 86
all 2009
imp 2010 86
imp 2011 86
all 2012
imp 2013 86
+ 129 1339
+ 451 932
= 2015 2016
imp 2017 86
all 2018
imp 2019 86
imp 2020 86
all 2021
imp 2022 86
imp 1850 1984
imp 2023 2024
* 876 5
+ 451 2026
+ 114 1905
= 2027 2028
imp 2029 86
all 2030
imp 2031 86
imp 2032 86
all 2033
imp 2034 86
imp 525 1875
all 2036
imp 2037 86
imp 735 2038
imp 2039 86
imp 2040 86
imp 398 2041
imp 2042 86
imp 2043 1883
imp 2035 2044
all 2045
* 993 5
+ 129 2047
* 993 1
+ 114 2049
= 2048 2050
imp 2051 86
all 2052
imp 2053 86
imp 2054 86
all 2055
imp 2056 86
imp 398 1918
all 2058
imp 2059 86
imp 880 2060
imp 2061 86
imp 2062 86
imp 394 2063
imp 2064 86
imp 2065 1926
imp 2057 2066
all 2067
all 2068
spec 547 114 794
spec 2069 5 2070
spec 2046 17 2071
spec 2025 1 2072
imp 914 337
+ 454 5
= 2075 129
imp 2076 86
all 2077
imp 2078 86
imp 2079 86
imp 620 2080
imp 2081 86
imp 1829 2082
imp 2083 86
imp 2074 2084
imp 2085 86
+ 17 1339
= 2087 2016
imp 2088 86
all 2089
imp 2090 86
imp 2091 86
all 2092
imp 2093 86
imp 2086 2094
= 1 129
imp 360 2096
= 371 451
imp 2098 86
all 2099
imp 2100 86
imp 2101 86
imp 370 2102
imp 2103 86
imp 366 2104
imp 2105 86
imp 2097 2106
imp 2107 86
+ 731 239
= 439 2109
imp 2110 86
all 2111
imp 2112 86
imp 2113 86
all 2114
imp 2115 86
imp 2108 2116
all 2117
spec 662 17 794
spec 2118 114 2119
spec 2095 5 2120
mp 686 2121 794
mp 2014 2073 2122
mp 542 2123 794
mp 534 2006 2124
intro 2125
intro 2126
gen 2127
gen 2128
gen 2129
gen 2130
mp 700 1976 2131
intro 2132
imp 252 193
+ 150 1
= 2135 129
imp 2136 86
imp 553 2137
imp 2138 86
imp 2139 86
all 2140
imp 2141 86
imp 342 2142
imp 2143 86
imp 2134 2144
imp 2145 86
imp 2146 86
all 2147
= 323 451
imp 2149 86
imp 322 2150
imp 2151 86
imp 2152 86
all 2153
imp 2154 86
imp 366 2155
imp 2156 86
imp 571 2157
imp 2158 86
imp 2159 86
all 2160
imp 2161 86
spec 579 17 794
spec 2162 5 2163
+ 451 487
= 486 2165
imp 2166 86
all 2167
imp 2168 86
imp 2169 86
all 2170
imp 2171 86
spec 2170 1 794
+ 5 67
* 17 0
+ 114 2175
= 2174 2176
spec 654 0 794
= 439 1
+ 150 17
= 2180 1
* 114 0
+ 129 2182
= 1 2183
= 2183 1
+ 114 0
add0 114
law 2187
= 2183 130
mul0 17
law 2190
refl 2176
law 2192
subst 2189 2175 0 2191 2193
subst 2185 2186 114 2188 2194
subst 2184 2176 114 2195 2193
= 5 114
imp 252 2197
= 171 114
imp 2199 86
all 2200
imp 2201 86
+ 239 17
= 2203 129
imp 2204 86
all 2205
imp 2206 86
imp 2207 86
imp 2202 2208
imp 2209 86
imp 342 2210
imp 2211 86
imp 2198 2212
imp 2213 86
imp 664 360
= 149 451
imp 2216 86
imp 620 2217
imp 2218 86
imp 2219 86
all 2220
imp 2221 86
imp 670 2222
imp 2223 86
imp 2215 2224
imp 2225 86
imp 664 2096
+ 487 5
= 2228 451
imp 2229 86
all 2230
imp 2231 86
imp 2232 86
imp 553 2233
imp 2234 86
imp 670 2235
imp 2236 86
imp 2227 2237
imp 2238 86
imp 2239 2136
imp 2226 2240
imp 914 360
= 7 731
imp 2243 86
all 2244
imp 2245 86
+ 869 1
= 2247 731
imp 2248 86
imp 2246 2249
imp 2250 86
imp 2251 86
all 2252
imp 2253 86
imp 1829 2254
imp 2255 86
imp 2242 2256
imp 2257 86
= 1 451
imp 914 2259
= 2075 731
imp 2261 86
all 2262
imp 2263 86
imp 2264 86
imp 620 2265
imp 2266 86
imp 1829 2267
imp 2268 86
imp 2260 2269
imp 2270 86
imp 2271 622
imp 2258 2272
all 2273
= 554 876
imp 2275 86
imp 553 2276
imp 2277 86
imp 2278 86
all 2279
imp 2280 86
imp 342 2281
imp 2282 86
imp 549 2283
imp 2284 86
imp 252 881
= 343 876
imp 2287 86
all 2288
imp 2289 86
imp 2290 86
imp 322 2291
imp 2292 86
imp 342 2293
imp 2294 86
imp 2286 2295
imp 2296 86
= 323 731
imp 2297 2298
imp 2285 2299
all 2300
all 2301
spec 650 114 794
spec 2302 17 2303
spec 2274 1 2304
spec 2241 5 2305
mp 2146 2306 794
mp 2214 2307 794
subst 2181 114 2176 2196 2308
+ 1464 5
= 1 2180
= 2180 42
refl 371
law 2313
subst 2312 67 1464 1508 2314
subst 2311 371 2310 2315 2314
+ 5 1464
= 25 42
spec 15 5 794
spec 2318 1464 2319
= 439 25
refl 2174
law 2322
subst 2321 67 1464 1508 2323
subst 2179 2317 2310 2320 2324
subst 2179 2310 371 2316 2325
subst 2179 371 2176 2309 2326
mp 2177 2178 2327
intro 2328
mp 656 2173 2329
intro 2330
mp 2172 794 2331
intro 2332
gen 2333
mp 2148 2164 2334
intro 2335
dne 2336
intro 2337
gen 2338
gen 2339
gen 2340
mp 663 2133 2341
intro 2342
imp 664 252
+ 611 1
= 2345 451
imp 2346 86
imp 620 2347
imp 2348 86
imp 2349 86
all 2350
imp 2351 86
imp 670 2352
imp 2353 86
imp 2344 2354
imp 2355 86
imp 2239 558
imp 2356 2357
imp 670 2358
imp 2271 625
imp 2258 2360
imp 1829 2361
all 2362
imp 2298 86
imp 322 2364
imp 2365 86
imp 2297 2366
imp 2285 2367
imp 342 2368
all 2369
all 2370
spec 644 114 794
spec 2371 17 2372
spec 2363 5 2373
spec 2359 1 2374
mp 342 2375 1800
mp 565 2376 794
mp 354 2377 794
mp 324 794 794
intro 2379
intro 2380
mp 326 2378 2381
intro 2382
dne 2383
mp 324 794 2384
intro 2385
+ 254 5
= 2387 1
mp 338 794 794
intro 2389
intro 2390
mp 353 794 2391
intro 2392
dne 2393
mp 252 2394 794
spec 3 1 794
= 2387 13
= 254 1
* 0 5
spec 49 5 794
= 254 1464
refl 66
law 2402
subst 2401 17 0 794 2403
subst 2398 2399 0 2400 2404
refl 323
law 2406
subst 2397 66 0 2405 2407
subst 2388 2 1 2396 2408
subst 2388 1 114 2395 2409
mp 324 794 2410
intro 2411
mp 253 2386 2412
intro 2413
dne 2414
intro 2415
intro 2416
gen 2417
gen 2418
gen 2419
gen 2420
mp 651 2343 2421
intro 2422
mp 562 794 794
intro 2424
intro 2425
mp 564 794 2426
intro 2427
dne 2428
mp 342 2429 794
= 2387 129
imp 2431 86
imp 674 2432
imp 2433 86
= 675 451
imp 2435 86
all 2436
imp 2437 86
imp 2438 86
imp 674 2439
imp 2440 86
imp 610 2436
imp 2442 86
+ 773 1
= 2444 731
imp 2445 86
imp 2246 2446
imp 2447 86
= 114 1
imp 665 86
imp 2449 2450
= 171 451
imp 2452 86
all 2453
imp 2454 86
+ 611 5
= 2456 451
imp 2457 86
imp 2455 2458
imp 2459 86
= 606 731
imp 2461 86
all 2462
imp 2463 86
+ 773 17
= 2465 731
imp 2466 86
imp 2464 2467
imp 2468 86
+ 452 1
= 2470 731
imp 2471 86
imp 2246 2472
imp 2473 86
= 129 5
imp 2475 628
imp 2476 86
imp 2474 2477
imp 2469 2478
= 585 876
imp 2480 86
all 2481
imp 2482 86
+ 778 114
= 2484 876
imp 2485 86
imp 2483 2486
imp 2487 86
= 7 876
imp 2489 86
all 2490
imp 2491 86
+ 1339 1
= 2493 876
imp 2494 86
imp 2492 2495
imp 2496 86
= 451 5
imp 2449 86
imp 2498 2499
imp 2500 86
imp 2497 2501
imp 2488 2502
all 2503
= 606 993
imp 2505 86
all 2506
imp 2507 86
+ 972 17
= 2509 993
imp 2510 86
imp 2508 2511
imp 2512 86
= 7 993
imp 2514 86
all 2515
imp 2516 86
+ 2026 1
= 2518 993
imp 2519 86
imp 2517 2520
imp 2521 86
= 731 5
imp 2523 628
imp 2524 86
imp 2522 2525
imp 2513 2526
all 2527
all 2528
= 606 1029
imp 2530 86
all 2531
imp 2532 86
* 993 114
+ 2534 17
= 2535 1029
imp 2536 86
imp 2533 2537
imp 2538 86
= 7 1029
imp 2540 86
all 2541
imp 2542 86
+ 2047 1
= 2544 1029
imp 2545 86
imp 2543 2546
imp 2547 86
imp 2548 630
imp 2539 2549
all 2550
all 2551
all 2552
= 612 1057
imp 2554 86
imp 610 2555
imp 2556 86
= 621 1057
imp 2558 86
imp 620 2559
imp 2560 86
imp 2561 630
imp 2557 2562
all 2563
all 2564
all 2565
all 2566
spec 637 451 794
spec 2567 129 2568
spec 2553 114 2569
spec 2529 5 2570
spec 2504 1 2571
spec 2479 17 2572
mp 2460 2573 794
mp 2443 2574 794
mp 665 794 794
intro 2576
intro 2577
mp 2451 2575 2578
intro 2579
dne 2580
subst 2448 5 17 2581 794
intro 2582
mp 610 794 794
mp 2435 2584 794
intro 2585
mp 2443 2583 2586
mp 616 794 2587
intro 2588
gen 2589
mp 2437 794 2590
intro 2591
dne 2592
intro 2593
mp 2438 794 794
intro 2595
intro 2596
mp 2440 794 2597
intro 2598
dne 2599
mp 2438 2594 2600
intro 2601
mp 674 794 794
intro 2603
intro 2604
mp 2440 794 2605
intro 2606
dne 2607
mp 674 2602 2608
intro 2609
imp 664 1853
imp 670 2441
imp 2612 86
imp 2611 2613
mp 2612 794 794
intro 2615
intro 2616
mp 2614 794 2617
intro 2618
dne 2619
mp 670 2620 794
mp 2441 2610 2621
intro 2622
mp 555 794 794
intro 2624
intro 2625
mp 557 794 2626
intro 2627
dne 2628
mp 555 2623 2629
intro 2630
mp 553 794 794
intro 2632
intro 2633
mp 557 794 2634
intro 2635
dne 2636
mp 553 2631 2637
intro 2638
mp 558 2639 794
mp 2434 794 2640
intro 2641
gen 2642
mp 560 2430 2643
intro 2644
dne 2645
intro 2646
intro 2647
intro 2648
gen 2649
gen 2650
gen 2651
gen 2652
mp 645 2423 2653
intro 2654
= 451 195
imp 2656 86
all 2657
spec 293 129 794
= 288 300
imp 2660 86
all 2661
imp 2662 86
= 288 584
imp 2664 86
all 2665
imp 2666 86
= 585 5
imp 2668 86
all 2669
imp 2670 86
imp 2671 292
imp 2667 2672
imp 110 292
imp 366 2674
all 2675
spec 127 51 794
spec 2676 170 2677
spec 2673 129 2678
imp 104 298
spec 177 0 794
spec 2680 17 2681
mp 1786 2682 1793
mp 2663 2679 2683
intro 2584
intro 2685
mp 615 794 2686
intro 2687
dne 2688
mp 610 2684 2689
mp 1829 2659 2690
= 129 17
imp 626 86
imp 2692 2693
imp 2694 86
= 585 6
imp 2696 86
all 2697
imp 2698 86
* 195 129
+ 2700 114
= 2701 731
imp 2702 86
imp 2699 2703
imp 2704 86
* 195 17
+ 2706 5
= 2707 731
imp 2708 86
imp 175 2709
imp 2710 86
= 115 451
imp 2712 86
all 2713
imp 2714 86
+ 451 1
= 2716 114
imp 2717 86
all 2718
imp 2719 86
+ 731 1
= 2721 5
imp 2722 86
all 2723
imp 2724 86
= 8 731
imp 2726 86
all 2727
imp 2728 86
= 451 1
imp 2729 2730
imp 2725 2731
spec 216 129 794
spec 2732 17 2733
= 606 170
imp 2735 86
all 2736
imp 2737 86
* 6 114
+ 2739 17
= 2740 876
+ 55 129
= 2742 876
imp 2743 1731
imp 2741 2744
imp 2738 2745
= 585 300
imp 2747 86
all 2748
imp 2749 86
* 170 5
+ 2751 114
= 2752 993
* 170 1
+ 2754 451
= 2755 993
imp 2756 206
imp 2753 2757
imp 2750 2758
all 2759
+ 586 1
= 2761 584
imp 2762 86
all 2763
imp 2764 86
* 300 5
+ 2766 129
= 2767 1029
+ 305 17
= 2769 1029
imp 2770 206
imp 2768 2771
imp 2765 2772
all 2773
all 2774
= 592 1057
= 595 1057
imp 2777 206
imp 2776 2778
imp 590 2779
all 2780
all 2781
all 2782
v n11
= 592 2784
= 595 2784
imp 2786 206
imp 2785 2787
imp 590 2788
all 2789
all 2790
all 2791
all 2792
spec 604 731 794
spec 2793 1 2794
spec 2783 5 2795
spec 2775 114 2796
spec 2760 17 2797
spec 2746 129 2798
mp 175 2799 794
mp 2708 2800 794
mp 2702 2801 794
mp 2720 2734 2802
= 2761 170
imp 2804 86
all 2805
imp 2806 86
* 6 451
+ 2808 129
= 2809 876
+ 55 17
= 2811 876
imp 2812 2729
imp 2810 2813
imp 2807 2814
s 731
+ 2816 1
= 2817 300
imp 2818 86
all 2819
imp 2820 86
+ 2751 451
= 2822 993
+ 2754 114
= 2824 993
imp 2825 206
imp 2823 2826
imp 2821 2827
all 2828
s 876
+ 2830 1
= 2831 584
imp 2832 86
all 2833
imp 2834 86
+ 2766 731
= 2836 1029
imp 2837 2771
imp 2835 2838
all 2839
all 2840
spec 2783 114 2795
spec 2841 5 2842
spec 2829 129 2843
spec 2815 17 2844
mp 2699 2845 794
mp 2702 2846 794
mp 2708 2847 794
mp 2715 2803 2848
mp 2692 794 2849
+ 2700 5
= 2701 2851
+ 1 129
= 2853 42
imp 2854 2692
+ 1 451
= 2856 13
imp 2857 2498
all 2858
spec 46 114 794
spec 2859 5 2860
spec 2855 2700 2861
= 2809 1
= 876 1
= 2740 2811
refl 129
law 2866
subst 2259 129 17 2849 2867
refl 2707
law 2869
subst 2865 17 129 2868 2870
= 1 2740
subst 2872 2707 731 794 2870
subst 2864 2707 2851 2871 2873
subst 2863 731 2851 2874 794
mp 2852 2862 2875
mp 626 2850 2876
intro 2877
intro 2878
mp 2708 794 794
intro 2880
intro 2881
mp 2710 794 2882
intro 2883
dne 2884
mp 2708 2879 2885
intro 2886
mp 175 794 794
intro 2888
intro 2889
mp 2710 794 2890
intro 2891
dne 2892
mp 175 2887 2893
intro 2894
+ 1423 17
= 2896 876
imp 2897 86
imp 1768 2898
imp 2899 86
subst 2900 451 195 794 794
mp 2711 2895 2901
intro 2902
mp 2702 794 794
intro 2904
intro 2905
mp 2704 794 2906
intro 2907
dne 2908
mp 2702 2903 2909
intro 2910
mp 2699 794 794
intro 2912
intro 2913
mp 2704 794 2914
intro 2915
dne 2916
mp 2699 2911 2917
intro 2918
= 2761 5
imp 2920 86
all 2921
imp 2922 86
+ 810 129
= 2924 876
imp 2925 86
imp 2923 2926
imp 2927 86
subst 2928 451 195 794 794
mp 2705 2919 2929
mp 2695 794 2930
intro 2931
gen 2932
mp 2658 2691 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 638 2655 2944
intro 2945
* 586 17
+ 2947 129
s 2948
+ 2949 1
= 2950 2948
imp 2951 86
all 2952
imp 2953 86
spec 183 592 794
* 586 5
+ 2956 114
+ 2957 1
= 2958 2948
imp 2959 86
all 2960
imp 2961 86
= 2950 2957
imp 2963 86
all 2964
imp 2965 86
* 2816 114
+ 2967 451
s 2968
+ 2969 1
* 2816 17
+ 2971 129
= 2970 2972
imp 2973 86
all 2974
imp 2975 86
+ 2972 1
= 2977 5
imp 2978 86
all 2979
imp 2980 86
= 2970 5
imp 2982 86
all 2983
imp 2984 86
imp 2981 2985
imp 2976 2986
* 2830 129
+ 2988 731
s 2989
+ 2990 1
= 2991 17
imp 2992 86
all 2993
imp 2994 86
= 2991 5
imp 2996 86
all 2997
imp 2998 86
imp 110 2999
imp 2995 3000
all 3001
s 592
spec 127 3003 794
spec 3002 595 3004
spec 2987 592 3005
+ 2947 586
+ 3007 1
= 3008 2957
imp 3009 86
all 3010
imp 3011 86
= 2950 3007
imp 3013 86
all 3014
imp 3015 86
+ 2967 2816
= 2970 3017
imp 3018 86
all 3019
imp 3020 86
+ 3017 1
= 3022 5
imp 3023 86
all 3024
imp 3025 86
imp 3026 2985
imp 3021 3027
+ 591 584
spec 3002 3029 3004
spec 3028 595 3030
+ 2947 584
+ 3032 1
= 3033 3007
imp 3034 86
all 3035
imp 3036 86
= 2950 3032
imp 3038 86
all 3039
imp 3040 86
+ 2967 586
= 2970 3042
imp 3043 86
all 3044
imp 3045 86
+ 3042 1
= 3047 5
imp 3048 86
all 3049
imp 3050 86
imp 3051 2985
imp 3046 3052
+ 591 300
spec 3002 3054 3004
spec 3053 3029 3055
= 3003 3054
= 2949 1
imp 3058 2985
spec 112 3003 794
spec 3059 3054 3060
= 1 3032
addS 591 114
law 3063
refl 3054
law 3065
subst 3062 3054 3003 3064 3066
mp 3057 3061 3067
mp 3041 3056 3068
+ 2947 1
= 3070 2947
imp 3071 86
all 3072
imp 3073 86
+ 2967 1
= 3075 2967
imp 3076 86
all 3077
imp 3078 86
+ 2967 5
= 3047 3080
imp 3081 86
all 3082
imp 3083 86
imp 2923 3084
imp 3079 3085
+ 2988 1
= 3087 2988
imp 3088 86
all 3089
imp 3090 86
+ 2988 17
+ 3092 1
+ 2988 5
= 3093 3094
imp 3095 86
all 3096
imp 3097 86
imp 110 3098
imp 3091 3099
all 3100
s 993
* 3102 451
+ 3103 1
= 3104 114
imp 3105 86
all 3106
imp 3107 86
+ 3103 17
+ 3109 1
= 3110 137
imp 3111 86
all 3112
imp 3113 86
imp 110 3114
imp 3108 3115
all 3116
all 3117
spec 146 591 794
spec 3118 591 3119
spec 3101 300 3120
spec 3086 584 3121
spec 99 591 794
mp 3074 3122 3123
mp 590 3124 794
mp 3037 3069 3125
mp 3016 3031 3126
+ 2956 1
= 3128 2957
imp 3129 86
all 3130
imp 3131 86
= 3008 2956
imp 3133 86
all 3134
imp 3135 86
= 3022 2971
imp 3137 86
all 3138
imp 3139 86
+ 2971 1
= 3141 5
imp 3142 86
all 3143
imp 3144 86
imp 3145 3026
imp 3140 3146
+ 2988 2830
+ 3148 1
= 3149 17
imp 3150 86
all 3151
imp 3152 86
= 3149 5
imp 3154 86
all 3155
imp 3156 86
imp 110 3157
imp 3153 3158
all 3159
spec 127 3029 794
spec 3160 594 3161
spec 3147 595 3162
* 586 170
+ 3164 1
= 3165 2956
imp 3166 86
all 3167
imp 3168 86
= 3008 3164
imp 3170 86
all 3171
imp 3172 86
* 2816 300
= 3022 3174
imp 3175 86
all 3176
imp 3177 86
+ 3174 1
= 3179 5
imp 3180 86
all 3181
imp 3182 86
imp 3183 3026
imp 3178 3184
* 584 6
spec 3160 3186 3161
spec 3185 594 3187
= 3029 3186
= 3007 1
imp 3190 3026
spec 112 3029 794
spec 3191 3186 3192
= 1 3164
mulS 584 5
law 3195
refl 3186
law 3197
subst 3194 3186 3029 3196 3198
mp 3189 3193 3199
mp 3173 3188 3200
= 2761 586
imp 3202 86
all 3203
imp 3204 86
= 2817 2816
imp 3206 86
all 3207
imp 3208 86
* 2816 5
= 3179 3210
imp 3211 86
all 3212
imp 3213 86
imp 1768 3214
imp 3209 3215
= 2831 2830
imp 3217 86
all 3218
imp 3219 86
* 2830 17
+ 3221 1
* 2830 5
= 3222 3223
imp 3224 86
all 3225
imp 3226 86
imp 110 3227
imp 3220 3228
all 3229
+ 3102 1
= 3231 114
imp 3232 86
all 3233
imp 3234 86
* 3102 17
+ 3236 1
= 3237 150
imp 3238 86
all 3239
imp 3240 86
imp 110 3241
imp 3235 3242
all 3243
all 3244
spec 159 584 794
spec 3245 584 3246
spec 3230 6 3247
spec 3216 1 3248
spec 99 584 794
mp 3205 3249 3250
mp 188 3251 794
mp 3169 3201 3252
mp 3136 3163 3253
= 595 595
spec 3130 17 794
refl 595
law 3257
mp 3255 3256 3258
intro 3259
mp 3132 3254 3260
mp 3012 3127 3261
mp 2966 3006 3262
= 595 592
= 2957 1
imp 3265 2981
spec 112 595 794
spec 3266 592 3267
= 1 2948
refl 592
law 3270
subst 3269 592 451 794 3271
subst 3265 451 592 3272 794
mp 3264 3268 3273
mp 2962 3263 3274
mp 2954 2955 3275
intro 3276
imp 206 86
spec 582 1 794
spec 581 5 3279
mp 3278 3280 794
mp 188 3277 3281
intro 3282
dne 3283
intro 3284
intro 3285
intro 3286
gen 3287
gen 3288
gen 3289
gen 3290
gen 3291
gen 3292
mp 605 2946 3293
intro 3294
imp 873 86
spec 212 1 794
spec 211 5 3297
imp 123 86
= 8 114
imp 3300 86
all 3301
imp 3302 86
imp 3299 3303
spec 208 5 794
spec 3304 1 3305
mp 202 3306 794
mp 206 3298 3307
imp 627 123
spec 112 5 794
spec 3309 1 3310
subst 873 1 5 794 1127
mp 106 3311 3312
mp 110 794 3313
intro 3314
mp 3296 3308 3315
intro 3316
gen 3317
gen 3318
mp 583 3295 3319
intro 3320
= 323 129
imp 3322 86
imp 322 3323
imp 3324 86
imp 3325 86
all 3326
imp 3327 86
imp 3328 86
all 3329
imp 3330 86
imp 292 3331
spec 335 5 794
spec 3332 1 3333
spec 1790 1 1791
spec 104 1 794
mp 104 3335 3336
subst 193 0 1 794 1796
mp 193 794 3338
intro 3339
mp 1788 3337 3340
mp 292 3334 3341
imp 2148 86
imp 664 193
imp 625 86
all 3345
imp 3346 86
imp 670 3347
imp 3348 86
imp 3344 3349
imp 3350 86
imp 3351 86
all 3352
imp 3353 86
spec 3352 5 794
imp 558 2356
imp 625 2258
all 3357
imp 2366 2285
all 3359
all 3360
spec 569 114 794
spec 3361 17 3362
spec 3358 5 3363
spec 3356 1 3364
mp 327 3365 794
mp 565 3355 3366
intro 3367
mp 3354 794 3368
intro 3369
gen 3370
mp 329 794 3371
intro 3372
dne 3373
mp 3343 794 3374
intro 3375
gen 3376
mp 332 3342 3377
intro 3378
dne 3379
mp 578 794 3380
intro 3381
= 0 0
imp 193 3383
* 5 0
+ 3385 1
= 3386 17
imp 3387 86
imp 370 3388
imp 3389 86
imp 3390 86
all 3391
imp 3392 86
imp 292 3393
imp 3394 86
imp 3384 3395
imp 3396 86
spec 576 0 794
intro 1796
mp 3384 794 3399
imp 292 1788
spec 191 0 794
spec 3401 1 3402
mp 292 3403 794
subst 873 1 0 794 1127
mp 1787 3404 3405
intro 3406
dne 3407
intro 3408
mp 3394 3400 3409
intro 3410
mp 3397 3398 3411
intro 3412
mp 578 794 3413
intro 3414
mp 194 3382 3415
intro 3416
dne 3417
gen 3418
gen 3419
mp 580 3321 3420
intro 3421
spec 3401 17 3402
= 288 170
imp 3424 86
all 3425
imp 3426 86
imp 188 292
imp 3427 3428
spec 2676 195 2677
spec 3429 17 3430
spec 2680 1 2681
mp 104 3432 3336
mp 298 3431 3433
mp 326 794 1804
intro 3435
dne 3436
mp 322 3434 3437
mp 342 3423 3438
refl 17
law 3440
subst 337 17 0 794 3441
mp 1781 3439 3442
intro 3443
dne 3444
intro 3445
mp 549 794 3446
spec 559 1 794
mp 327 3448 794
intro 3449
intro 3450
mp 562 3447 3451
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
gen 3457
mp 570 3422 3458
intro 3459
+ 114 66
+ 0 67
= 3461 3462
imp 3463 86
all 3464
imp 3465 86
imp 3466 86
all 3467
imp 3468 86
spec 449 1 794
spec 448 5 3470
+ 129 66
= 3472 3462
imp 3473 86
all 3474
imp 3475 86
imp 3476 86
all 3477
imp 3478 86
+ 129 67
= 3461 3480
imp 3481 86
all 3482
imp 3483 86
imp 3484 86
all 3485
imp 3486 86
+ 129 150
+ 451 239
= 3488 3489
imp 3490 86
all 3491
imp 3492 86
imp 3493 86
all 3494
imp 3495 86
+ 451 150
+ 17 239
= 3497 3498
imp 3499 86
all 3500
imp 3501 86
imp 3502 86
all 3503
imp 3504 86
= 3488 3498
imp 3506 86
all 3507
imp 3508 86
imp 3509 86
all 3510
imp 3511 86
imp 3505 3512
imp 3496 3513
+ 451 485
= 3515 497
imp 3516 86
all 3517
imp 3518 86
imp 3519 86
all 3520
imp 3521 86
= 3515 488
imp 3523 86
all 3524
imp 3525 86
imp 3526 86
all 3527
imp 3528 86
imp 495 3529
imp 3522 3530
all 3531
spec 483 1 794
spec 482 5 3533
spec 3532 17 3534
spec 3514 0 3535
+ 114 67
= 3472 3537
imp 3538 86
all 3539
imp 3540 86
imp 3541 86
all 3542
imp 3543 86
= 439 3489
imp 3545 86
all 3546
imp 3547 86
imp 3548 86
all 3549
imp 3550 86
imp 3505 3551
spec 507 1 794
spec 506 17 3553
spec 3552 5 3554
= 67 451
imp 3556 86
all 3557
imp 3558 86
+ 451 1339
+ 17 932
= 3560 3561
imp 3562 86
all 3563
imp 3564 86
imp 3565 86
all 3566
imp 3567 86
imp 3568 3505
imp 3559 3569
= 239 731
imp 3571 86
all 3572
imp 3573 86
+ 114 2026
+ 17 1905
= 3575 3576
imp 3577 86
all 3578
imp 3579 86
imp 3580 86
all 3581
imp 3582 86
imp 3583 495
imp 3574 3584
all 3585
spec 517 1 794
spec 516 114 3587
spec 3586 17 3588
spec 3570 5 3589
mp 531 794 794
intro 3591
intro 3592
mp 533 794 3593
intro 3594
dne 3595
mp 398 794 794
intro 3597
intro 3598
mp 530 3596 3599
intro 3600
dne 3601
mp 398 3590 3602
mp 462 3603 794
mp 3544 3555 3604
mp 3487 3536 3605
spec 520 1 794
spec 519 17 3607
mp 394 794 794
intro 3609
intro 3610
mp 533 794 3611
intro 3612
dne 3613
mp 394 3608 3614
mp 3479 3606 3615
mp 3469 3471 3616
mp 277 794 3617
mp 398 794 3602
imp 735 394
imp 525 3620
all 3621
imp 3622 86
imp 3559 3623
imp 3624 86
imp 3625 86
imp 820 3626
mp 3625 794 794
intro 3628
intro 3629
mp 3627 794 3630
intro 3631
dne 3632
mp 3622 794 794
intro 3634
intro 3635
mp 3624 3633 3636
intro 3637
dne 3638
spec 3621 1 3639
+ 451 66
= 3641 3462
imp 3642 86
all 3643
imp 3644 86
imp 3645 86
all 3646
imp 3647 86
spec 448 114 3470
= 3641 3480
imp 3650 86
all 3651
imp 3652 86
imp 3653 86
all 3654
imp 3655 86
+ 731 150
= 3657 3489
imp 3658 86
all 3659
imp 3660 86
imp 3661 86
all 3662
imp 3663 86
= 3657 3498
imp 3665 86
all 3666
imp 3667 86
imp 3668 86
all 3669
imp 3670 86
imp 3505 3671
imp 3664 3672
+ 876 485
= 3674 497
imp 3675 86
all 3676
imp 3677 86
imp 3678 86
all 3679
imp 3680 86
= 3674 488
imp 3682 86
all 3683
imp 3684 86
imp 3685 86
all 3686
imp 3687 86
imp 495 3688
imp 3681 3689
all 3690
spec 482 114 3533
spec 3691 17 3692
spec 3673 0 3693
+ 451 67
= 3472 3695
imp 3696 86
all 3697
imp 3698 86
imp 3699 86
all 3700
imp 3701 86
spec 3552 114 3554
= 67 731
imp 3704 86
all 3705
imp 3706 86
= 2027 3576
imp 3708 86
all 3709
imp 3710 86
imp 3711 86
all 3712
imp 3713 86
imp 3714 3505
imp 3707 3715
+ 114 2047
+ 17 2049
= 3717 3718
imp 3719 86
all 3720
imp 3721 86
imp 3722 86
all 3723
imp 3724 86
imp 3725 495
imp 1028 3726
all 3727
spec 516 129 3587
spec 3728 17 3729
spec 3716 114 3730
mp 525 3731 794
+ 129 932
= 3560 3733
imp 3734 86
all 3735
imp 3736 86
imp 3737 86
all 3738
imp 3739 86
+ 731 2026
= 3741 3576
imp 3742 86
all 3743
imp 3744 86
imp 3745 86
all 3746
imp 3747 86
+ 17 2026
+ 731 1905
= 3749 3750
imp 3751 86
all 3752
imp 3753 86
imp 3754 86
all 3755
imp 3756 86
imp 3748 3757
+ 17 2047
= 3759 2050
imp 3760 86
all 3761
imp 3762 86
imp 3763 86
all 3764
imp 3765 86
imp 3725 3766
all 3767
spec 507 129 794
spec 3768 114 3769
spec 3758 17 3770
mp 3740 3771 794
mp 2023 3732 3772
mp 3702 3703 3773
mp 3656 3694 3774
mp 394 3608 794
mp 3479 3775 3776
mp 3648 3649 3777
mp 398 3640 3778
mp 525 3779 794
intro 3780
intro 3781
gen 3782
mp 536 3619 3783
intro 3784
mp 539 3618 3785
intro 3786
intro 3787
intro 3788
gen 3789
gen 3790
gen 3791
gen 3792
mp 548 3460 3793
intro 3794
+ 0 487
= 486 3796
imp 3797 86
all 3798
imp 3799 86
imp 3800 86
all 3801
imp 3802 86
+ 17 2182
= 3804 440
imp 3805 86
all 3806
imp 3807 86
spec 3801 0 794
+ 5 2175
= 3810 3462
spec 3806 1 794
= 3804 1
= 150 1
+ 0 150
= 1 3815
= 3815 1
+ 0 1464
spec 3 1464 794
= 3815 2
refl 3462
law 3821
subst 3820 67 1464 1508 3822
subst 3817 3818 1464 3819 3823
subst 3816 3462 1464 3824 3822
subst 3814 1464 3462 3825 1508
subst 627 67 3462 3826 945
+ 5 0
add0 5
law 3829
= 3804 25
refl 3810
law 3832
subst 3831 2175 0 2191 3833
subst 3813 3828 5 3830 3834
subst 3813 5 3462 3827 3835
mp 3811 3812 3836
intro 3837
mp 3808 3809 3838
intro 3839
mp 3803 794 3840
intro 3841
gen 3842
mp 262 794 3843
intro 3844
dne 3845
intro 3846
gen 3847
gen 3848
mp 521 3795 3849
intro 3850
+ 114 932
= 2015 3852
imp 3853 86
all 3854
imp 3855 86
imp 3856 86
all 3857
imp 3858 86
+ 129 1905
= 2027 3860
imp 3861 86
all 3862
imp 3863 86
imp 3864 86
all 3865
imp 3866 86
+ 731 2047
+ 451 2049
= 3868 3869
imp 3870 86
all 3871
imp 3872 86
imp 3873 86
all 3874
imp 3875 86
* 876 254
+ 451 3877
= 3878 3860
imp 3879 86
all 3880
imp 3881 86
spec 3874 66 794
* 731 66
+ 129 3884
* 731 67
+ 114 3886
= 3885 3887
spec 3880 67 794
= 3878 1
* 1337 5
+ 129 3891
* 876 114
* 3893 17
+ 451 3894
= 3895 1
+ 451 1337
= 3897 1
= 2015 1
+ 114 1338
* 3893 5
+ 129 3901
= 3902 1
* 1 1012
+ 3904 114
* 876 150
+ 129 3906
= 1 3907
= 3907 1
+ 114 3904
= 130 2853
spec 15 114 794
spec 3911 3904 3912
= 3907 130
= 3906 1
* 731 1464
* 876 1214
= 3917 1
* 1 1337
* 5 3893
= 3920 56
* 1 876
= 1905 3922
spec 63 731 794
spec 3923 17 3924
refl 3919
law 3926
subst 3921 1337 1012 3925 3927
* 933 17
* 5 876
* 3930 1
* 5 1905
= 3931 3932
spec 82 731 1482
spec 3933 17 3934
* 932 17
* 2026 114
= 3937 1423
spec 3923 1 3924
refl 3936
law 3940
subst 3938 932 933 3939 3941
= 1 3937
* 2026 1
* 876 56
= 3944 3945
* 2047 1
* 993 56
= 3947 3948
all 3949
spec 83 731 794
spec 3950 1 3951
spec 3946 17 3952
subst 3943 3936 3916 3953 3941
subst 3918 3936 3929 3942 3954
subst 3918 3929 3919 3935 3955
subst 3918 3919 3904 3928 3956
= 3906 1905
refl 3886
law 3959
subst 3958 67 1464 1508 3960
subst 3915 3916 3904 3957 3961
refl 3887
law 3963
subst 3914 3886 3904 3962 3964
subst 3909 3910 3905 3913 3965
subst 3908 3887 3905 3966 3964
= 3902 130
= 3901 1
* 1012 1
* 114 876
* 3971 5
= 3972 1
* 17 933
* 114 3930
= 3975 1
* 1464 731
spec 1521 731 1522
* 67 731
* 150 876
= 3980 3922
refl 3979
law 3982
subst 3981 67 1464 1508 3983
= 1 3980
spec 1532 731 1535
subst 3985 3979 3974 3986 3983
subst 3976 3979 3977 3984 3987
subst 3976 3977 3904 3978 3988
* 17 932
* 114 2026
= 3991 239
refl 3990
law 3993
subst 3992 932 933 3939 3994
* 3971 1
* 114 1905
= 3996 3997
spec 1533 731 1534
spec 3998 1 3999
subst 3973 3990 3974 3995 4000
subst 3973 3974 3904 3989 4001
= 3901 61
refl 1338
law 4004
subst 4003 1337 1012 3925 4005
subst 3969 3970 3904 4002 4006
refl 3900
law 4008
subst 3968 1338 3904 4007 4009
subst 3903 3910 3905 3913 4010
subst 3903 3905 3887 3967 4011
+ 129 61
= 2015 4013
= 1 3893
refl 1337
law 4016
subst 4015 1337 451 794 4017
refl 455
law 4019
subst 4014 451 1337 4018 4020
subst 3899 3900 3887 4012 4021
subst 3898 455 3887 4022 794
+ 451 1464
= 3895 4024
refl 3892
law 4026
subst 4025 1337 451 794 4027
subst 3896 453 3887 4023 4028
* 5 1012
+ 4030 129
= 1 3895
+ 129 4030
= 2716 2856
spec 15 129 794
spec 4034 4030 4035
= 3895 2716
= 3894 1
* 1012 5
* 3971 17
= 4040 1
* 5 731
* 17 4042
* 114 1007
= 4044 1
* 1421 731
= 1512 1540
all 1532
spec 83 5 794
spec 4048 17 4049
spec 4047 731 4050
* 66 731
* 254 876
= 4053 3922
spec 1506 5 1507
refl 4052
law 4056
subst 4054 66 1421 4055 4057
= 1 4053
= 255 1455
spec 1533 5 1534
spec 4060 731 4061
subst 4059 4052 4043 4062 4057
subst 4045 4052 4046 4058 4063
subst 4045 4046 4030 4051 4064
* 17 1339
* 876 17
* 114 4067
= 4068 239
spec 3923 5 3924
refl 4066
law 4071
subst 4069 1339 4042 4070 4072
spec 3998 5 3999
subst 4041 4066 4043 4073 4074
subst 4041 4043 4030 4065 4075
= 3894 1464
refl 3891
law 4078
subst 4077 1337 1012 3925 4079
subst 4038 4039 4030 4076 4080
subst 4037 3891 4030 4081 4027
subst 3896 4033 4031 4036 4082
subst 4032 3892 4031 4083 4027
= 3878 2716
= 3877 1
* 731 1421
* 876 755
= 4088 1
* 5 1337
* 17 3893
= 4091 67
refl 4090
law 4093
subst 4092 1337 1012 3925 4094
* 4042 17
* 1007 1
* 17 1905
= 4097 4098
spec 4048 731 4049
spec 4099 17 4100
* 1339 17
* 4067 114
= 4103 1423
refl 4102
law 4105
subst 4104 1339 4042 4070 4106
= 1 4103
* 4067 1
* 876 67
= 4109 4110
spec 3950 5 3951
spec 4111 17 4112
subst 4108 4102 4087 4113 4106
subst 4089 4102 4096 4107 4114
subst 4089 4096 4090 4101 4115
subst 4089 4090 4030 4095 4116
= 3877 1905
refl 3884
law 4119
subst 4118 66 1421 4055 4120
subst 4086 4087 4030 4117 4121
refl 3885
law 4123
subst 4085 3884 4030 4122 4124
subst 3890 4033 4031 4036 4125
subst 3890 4031 3892 4084 4126
subst 3890 3892 3887 4029 4127
mp 3888 3889 4128
intro 4129
mp 3882 3883 4130
intro 4131
mp 3876 794 4132
intro 4133
gen 4134
mp 458 794 4135
intro 4136
dne 4137
mp 3867 794 4138
intro 4139
gen 4140
mp 461 794 4141
intro 4142
dne 4143
mp 3859 794 4144
intro 4145
gen 4146
mp 511 794 4147
intro 4148
dne 4149
intro 4150
intro 4151
gen 4152
gen 4153
gen 4154
gen 4155
mp 518 3851 4156
intro 4157
spec 2021 1 794
= 488 486
spec 2009 5 794
+ 129 869
= 1 4162
refl 486
law 4164
subst 4163 486 488 794 4165
mp 4160 4161 4166
intro 4167
mp 2011 4159 4168
intro 4169
mp 2023 794 4170
intro 4171
gen 4172
mp 491 794 4173
intro 4174
dne 4175
mp 2014 794 4176
intro 4177
gen 4178
mp 494 794 4179
intro 4180
dne 4181
intro 4182
gen 4183
gen 4184
gen 4185
mp 508 4158 4186
intro 4187
= 3560 3852
imp 4189 86
all 4190
imp 4191 86
imp 4192 86
all 4193
imp 4194 86
= 3741 3860
imp 4196 86
all 4197
imp 4198 86
imp 4199 86
all 4200
imp 4201 86
+ 876 2047
= 4203 3869
imp 4204 86
all 4205
imp 4206 86
imp 4207 86
all 4208
imp 4209 86
* 1029 5
+ 993 4211
* 1029 1
+ 731 4213
= 4212 4214
imp 4215 86
all 4216
imp 4217 86
imp 4218 86
all 4219
imp 4220 86
* 993 135
+ 876 4222
= 4223 3869
imp 4224 86
all 4225
imp 4226 86
spec 4219 137 794
* 876 137
+ 731 4229
* 876 25
+ 129 4231
= 4230 4232
spec 4225 25 794
= 4223 1
+ 731 3893
+ 4236 2026
* 993 129
+ 876 4238
* 993 17
+ 4239 4240
= 4241 1
+ 451 4067
+ 4243 2026
+ 731 2534
+ 4245 4240
= 4246 1
+ 2027 4067
+ 731 4240
+ 4249 2534
= 4250 1
+ 3860 4067
+ 451 2047
+ 4253 2534
= 4254 1
+ 1007 129
+ 3922 4256
* 993 137
+ 451 4258
= 1 4259
= 4259 1
+ 3922 1007
+ 129 4262
* 5 993
* 114 993
+ 4264 4265
+ 451 4266
= 4267 1
+ 129 1007
+ 3922 4269
+ 451 4265
+ 4264 4271
+ 4264 1
= 4272 4273
spec 4034 1007 4035
refl 4270
law 4276
subst 4274 4269 4256 4275 4277
+ 451 4273
+ 4264 2716
= 4279 4280
+ 731 8
+ 5 2721
= 4282 4283
all 4284
spec 34 129 794
spec 4285 3922 4286
spec 4281 1007 4287
subst 4268 4270 4257 4278 4288
= 4259 2716
= 4258 1
* 876 42
+ 5 114
* 993 4293
= 4294 1
+ 1905 4067
+ 2047 2534
= 4297 1
+ 3922 4067
+ 4264 2534
= 4300 4273
* 1 993
= 2049 4302
spec 63 876 794
spec 4303 17 4304
refl 4299
law 4306
subst 4301 4067 1007 4305 4307
+ 1 2534
= 4297 4309
spec 4303 1 4304
refl 4296
law 4312
subst 4310 1905 3922 4311 4313
subst 4298 4299 4262 4308 4314
* 993 8
+ 2047 2049
= 4316 4317
* 1029 8
+ 4211 4213
= 4319 4320
all 4321
spec 71 876 794
spec 4322 1 4323
spec 4318 17 4324
subst 4295 4296 4262 4315 4325
= 4258 2049
+ 1 114
= 115 4328
spec 15 17 794
spec 4329 1 4330
refl 4231
law 4332
subst 4327 25 42 4331 4333
subst 4291 4292 4262 4326 4334
refl 4232
law 4336
subst 4290 4231 4262 4335 4337
subst 4261 4263 4257 4289 4338
subst 4260 4232 4257 4339 4337
+ 3922 129
+ 4341 1007
+ 4264 451
+ 4343 4265
= 4344 1
+ 4343 1
= 4346 4280
+ 1070 5
+ 4348 1
+ 1070 8
= 4349 4350
all 4351
spec 23 3922 794
spec 4352 129 4353
spec 4347 1007 4354
subst 4345 4270 4257 4278 4355
+ 4341 4067
+ 4343 2534
= 4358 4346
refl 4357
law 4360
subst 4359 4067 1007 4305 4361
= 4254 4309
= 4253 1
+ 129 3922
spec 4034 3922 4035
= 4253 2716
refl 3860
law 4368
subst 4367 1905 3922 4311 4369
subst 4364 4365 4341 4366 4370
refl 4252
law 4372
subst 4363 3860 4341 4371 4373
subst 4255 4357 4342 4362 4374
subst 4255 4342 4257 4356 4375
subst 4255 4257 4232 4340 4376
= 4250 4309
refl 4248
law 4379
subst 4378 2027 3860 794 4380
subst 4251 4252 4232 4377 4381
+ 1007 451
+ 3930 4383
= 1 4250
+ 3930 451
+ 4386 1007
+ 1043 731
+ 4388 4265
= 4389 1
+ 451 1007
+ 3930 4391
+ 731 4265
+ 1043 4393
+ 1043 1
= 4394 4395
+ 1 731
= 2721 4397
spec 15 451 794
spec 4398 1007 4399
refl 4392
law 4401
subst 4396 4391 4383 4400 4402
+ 4388 1
+ 1043 2721
= 4404 4405
* 114 1029
+ 4407 5
+ 4408 1
+ 4407 8
= 4409 4410
all 4411
spec 23 3930 794
spec 4412 451 4413
spec 4406 1007 4414
subst 4390 4392 4384 4403 4415
+ 4386 4067
+ 4388 2534
= 4418 4404
refl 4417
law 4420
subst 4419 4067 1007 4305 4421
= 4249 1
+ 451 3930
spec 4398 3930 4399
= 4249 2721
spec 4303 5 4304
refl 2027
law 4428
subst 4426 2026 3930 4427 4429
subst 4423 4424 4386 4425 4430
subst 4378 2027 4386 4431 4380
subst 4251 4417 4387 4422 4432
subst 4251 4387 4384 4416 4433
subst 4385 4248 4384 4434 4380
+ 4383 3930
+ 4265 731
+ 4437 1043
= 4438 1
+ 1007 4386
+ 4265 4395
+ 4265 1
+ 1043 4442
= 4441 4443
* 129 1029
+ 4445 8
+ 4445 1
+ 5 4447
= 4446 4448
all 4449
spec 34 1007 794
spec 4450 3930 4451
spec 4444 451 4452
+ 1007 4424
+ 731 1043
+ 4265 4455
= 4456 4442
refl 4454
law 4458
subst 4457 4424 4386 4425 4459
+ 4437 1
+ 4265 2721
= 4461 4462
+ 4445 5
+ 4464 1
= 4465 4446
all 4466
spec 23 1007 794
spec 4467 451 4468
spec 4463 3930 4469
subst 4439 4454 4440 4460 4470
subst 4439 4440 4384 4453 4471
+ 4383 2026
+ 4437 4240
= 4474 4461
refl 4473
law 4476
subst 4475 2026 3930 4427 4477
+ 1 4240
= 4246 4479
= 4245 1
= 4245 2721
refl 4243
law 4483
subst 4482 4067 1007 4305 4484
subst 4481 4391 4383 4400 4485
refl 4244
law 4487
subst 4480 4243 4383 4486 4488
subst 4247 4473 4436 4478 4489
subst 4247 4436 4384 4472 4490
subst 4247 4384 4248 4435 4491
subst 4247 4248 4232 4382 4492
= 4241 4479
refl 4237
law 4495
subst 4494 4236 4243 794 4496
subst 4242 4244 4232 4493 4497
+ 3971 731
+ 3930 4499
= 1 4241
+ 4499 3930
* 129 993
+ 4503 876
+ 4504 1043
= 4505 1
+ 3930 731
+ 3971 4507
+ 4503 4395
+ 4503 1
+ 1043 4510
= 4509 4511
* 451 1029
+ 4513 8
+ 4513 1
+ 5 4515
= 4514 4516
all 4517
spec 34 3971 794
spec 4518 3930 4519
spec 4512 731 4520
+ 731 3930
+ 3971 4522
+ 876 1043
+ 4503 4524
= 4525 4510
+ 876 1
+ 1 876
= 4527 4528
spec 15 731 794
spec 4529 3930 4530
refl 4523
law 4532
subst 4526 4522 4507 4531 4533
+ 4504 1
+ 4503 4527
= 4535 4536
+ 4513 5
+ 4538 1
= 4539 4514
all 4540
spec 23 3971 794
spec 4541 731 4542
spec 4537 3930 4543
subst 4506 4523 4508 4534 4544
subst 4506 4508 4500 4521 4545
+ 4499 2026
+ 4504 4240
= 4548 4535
refl 4547
law 4550
subst 4549 2026 3930 4427 4551
= 4239 1
+ 731 3971
spec 4529 3971 4530
= 4239 4527
spec 4303 114 4304
refl 4236
law 4558
subst 4556 3893 3971 4557 4559
subst 4553 4554 4499 4555 4560
subst 4494 4236 4499 4561 4496
subst 4242 4547 4502 4552 4562
subst 4242 4502 4500 4546 4563
subst 4501 4237 4500 4564 4496
+ 3930 3971
+ 731 4566
+ 1043 4503
+ 876 4568
= 4569 1
+ 3930 4554
+ 876 4503
+ 1043 4572
= 4573 4395
refl 4571
law 4575
subst 4574 4554 4499 4555 4576
+ 876 4395
+ 1043 4527
= 4578 4579
+ 993 8
+ 993 1
+ 5 4582
= 4581 4583
all 4584
spec 34 731 794
spec 4585 3930 4586
spec 4580 3971 4587
subst 4570 4571 4500 4577 4588
= 4223 4527
= 4222 1
* 876 4293
+ 17 129
* 993 4593
= 4594 1
+ 2026 3893
+ 4240 4238
= 4597 1
+ 3930 3893
+ 1043 4238
= 4600 4395
refl 4599
law 4602
subst 4601 3893 3971 4557 4603
+ 1 4238
= 4597 4605
refl 4596
law 4607
subst 4606 2026 3930 4427 4608
subst 4598 4599 4566 4604 4609
* 993 25
+ 4240 2049
= 4611 4612
spec 4322 5 4323
spec 4613 114 4614
subst 4595 4596 4566 4610 4615
= 4222 2049
spec 3911 5 3912
refl 4229
law 4619
subst 4617 137 4293 4618 4620
subst 4591 4592 4566 4616 4621
refl 4230
law 4623
subst 4590 4229 4566 4622 4624
subst 4235 4567 4500 4589 4625
subst 4235 4500 4237 4565 4626
subst 4235 4237 4232 4498 4627
mp 4233 4234 4628
intro 4629
mp 4227 4228 4630
intro 4631
mp 4221 794 4632
intro 4633
gen 4634
mp 3863 794 4635
intro 4636
dne 4637
mp 4210 794 4638
intro 4639
gen 4640
mp 3866 794 4641
intro 4642
dne 4643
mp 4202 794 4644
intro 4645
gen 4646
mp 458 794 4647
intro 4648
dne 4649
mp 4195 794 4650
intro 4651
gen 4652
mp 461 794 4653
intro 4654
dne 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
mp 484 4188 4662
intro 4663
+ 114 148
= 487 4665
imp 4666 86
all 4667
imp 4668 86
= 487 148
imp 4670 86
all 4671
imp 4672 86
+ 129 5
= 454 4674
imp 4675 86
all 4676
imp 4677 86
= 454 129
imp 4679 86
all 4680
imp 4681 86
imp 4678 4682
imp 1279 4683
= 932 5
imp 4685 86
all 4686
imp 4687 86
= 932 18
imp 4689 86
all 4690
imp 4691 86
= 932 17
imp 4693 86
all 4694
imp 4695 86
imp 4692 4696
imp 4688 4697
all 4698
spec 437 114 794
spec 4699 17 4700
spec 4684 150 4701
= 150 150
spec 4671 5 794
refl 150
law 4705
mp 4703 4704 4706
intro 4707
mp 4673 4702 4708
= 239 439
spec 4667 1 794
= 485 1
= 1 4665
refl 439
law 4714
subst 4713 439 440 794 4715
+ 0 485
= 1 4717
= 4717 1
+ 0 1423
spec 3 1423 794
= 4717 2
refl 440
law 4723
subst 4722 239 1423 1488 4724
subst 4719 4720 1423 4721 4725
subst 4718 440 1423 4726 4724
subst 4712 1423 440 4727 1488
subst 4712 440 439 4716 4728
mp 4710 4711 4729
intro 4730
mp 4669 4709 4731
mp 512 794 4732
intro 4733
gen 4734
mp 443 794 4735
intro 4736
dne 4737
mp 243 794 4738
intro 4739
gen 4740
mp 446 794 4741
intro 4742
dne 4743
intro 4744
gen 4745
gen 4746
mp 450 4664 4747
intro 4748
+ 5 17
= 239 4750
imp 4751 86
all 4752
imp 4753 86
= 487 18
imp 4755 86
all 4756
imp 4757 86
imp 4758 1269
imp 829 4759
= 454 18
imp 4761 86
all 4762
imp 4763 86
imp 4764 1279
imp 1275 4765
all 4766
spec 432 17 794
spec 4767 1 4768
spec 4760 5 4769
mp 428 4770 794
spec 2318 1 2319
subst 1269 8 13 4772 794
mp 4754 4771 4773
intro 4774
intro 4775
gen 4776
gen 4777
gen 4778
mp 438 4749 4779
intro 4780
+ 114 17
= 487 4782
imp 4783 86
all 4784
+ 129 114
+ 4786 1
= 4787 129
imp 4788 86
all 4789
imp 4790 86
spec 94 129 794
subst 4688 0 17 3442 4792
intro 4793
= 115 0
imp 4795 86
all 4796
imp 4797 86
spec 272 17 794
+ 114 129
+ 4800 1
+ 0 129
= 4801 4802
imp 4803 86
all 4804
imp 4805 86
+ 4674 1
+ 0 5
= 4807 4808
imp 4809 86
all 4810
imp 4811 86
= 130 0
imp 4813 86
all 4814
imp 4815 86
imp 4812 4816
+ 451 5
+ 4818 1
= 4819 18
imp 4820 86
all 4821
imp 4822 86
= 2716 17
imp 4824 86
all 4825
imp 4826 86
imp 4823 4827
all 4828
spec 168 17 794
spec 4829 0 4830
spec 4817 114 4831
= 4787 4802
imp 4833 86
all 4834
imp 4835 86
= 4801 4786
imp 4837 86
all 4838
imp 4839 86
+ 129 451
+ 4841 1
+ 451 129
= 4842 4843
imp 4844 86
all 4845
imp 4846 86
+ 4843 1
= 4848 5
imp 4849 86
all 4850
imp 4851 86
= 4842 5
imp 4853 86
all 4854
imp 4855 86
imp 4852 4856
imp 4847 4857
+ 0 114
+ 451 731
+ 4860 1
= 4861 17
imp 4862 86
all 4863
imp 4864 86
= 4861 5
imp 4866 86
all 4867
imp 4868 86
imp 110 4869
imp 4865 4870
all 4871
+ 17 114
spec 127 4873 794
spec 4872 4782 4874
spec 4858 4859 4875
= 4873 4782
= 4800 1
imp 4878 4856
spec 112 4873 794
spec 4879 4782 4880
= 1 4786
spec 3911 17 3912
refl 4782
law 4884
subst 4882 4782 4873 4883 4885
mp 4877 4881 4886
mp 4840 4876 4887
= 130 4802
imp 4889 86
all 4890
imp 4891 86
= 4848 451
imp 4893 86
all 4894
imp 4895 86
= 2716 5
imp 4897 86
all 4898
imp 4899 86
imp 4900 4852
imp 4896 4901
+ 731 451
+ 4903 1
= 4904 17
imp 4905 86
all 4906
imp 4907 86
= 4904 5
imp 4909 86
all 4910
imp 4911 86
imp 110 4912
imp 4908 4913
all 4914
spec 127 4782 794
spec 4915 114 4916
spec 4902 4859 4917
mp 4791 4918 794
= 114 4859
= 129 1
imp 4921 4900
spec 112 114 794
spec 4922 4859 4923
= 1 4802
spec 3 114 794
refl 4859
law 4927
subst 4925 4859 114 4926 4928
mp 4920 4924 4929
mp 4892 4919 4930
mp 4836 4888 4931
mp 4806 4832 4932
mp 4798 4799 4933
mp 252 4794 4934
intro 4935
= 2470 129
imp 4937 86
all 4938
imp 4939 86
= 4787 452
imp 4941 86
all 4942
imp 4943 86
= 4848 1337
imp 4945 86
all 4946
imp 4947 86
+ 1337 1
= 4949 5
imp 4950 86
all 4951
imp 4952 86
imp 4953 4852
imp 4948 4954
spec 4915 487 4916
spec 4955 114 4956
= 4782 487
= 4786 1
imp 4959 4852
spec 112 4782 794
spec 4960 487 4961
= 1 452
refl 487
law 4964
subst 4963 487 4782 794 4965
mp 4958 4962 4966
mp 4944 4957 4967
= 2247 129
imp 4969 86
all 4970
imp 4971 86
= 2470 869
imp 4973 86
all 4974
imp 4975 86
= 4949 871
imp 4977 86
all 4978
imp 4979 86
+ 871 1
= 4981 5
imp 4982 86
all 4983
imp 4984 86
imp 4985 4953
imp 4980 4986
+ 3893 1
= 4988 17
imp 4989 86
all 4990
imp 4991 86
= 4988 5
imp 4993 86
all 4994
imp 4995 86
imp 110 4996
imp 4992 4997
all 4998
spec 127 487 794
spec 4999 485 5000
spec 4987 114 5001
= 2716 451
imp 5003 86
all 5004
imp 5005 86
= 2721 731
imp 5007 86
all 5008
imp 5009 86
= 4949 1339
imp 5011 86
all 5012
imp 5013 86
imp 110 5014
imp 5010 5015
= 4527 876
imp 5017 86
all 5018
imp 5019 86
+ 4067 1
= 5021 2026
imp 5022 86
all 5023
imp 5024 86
imp 110 5025
imp 5020 5026
all 5027
= 4582 114
imp 5029 86
all 5030
imp 5031 86
+ 4240 1
= 5033 150
imp 5034 86
all 5035
imp 5036 86
imp 110 5037
imp 5032 5038
all 5039
all 5040
spec 159 129 794
spec 5041 129 5042
spec 5028 1 5043
spec 5016 5 5044
spec 99 129 794
mp 5006 5045 5046
mp 206 5047 3307
mp 4976 5002 5048
= 485 114
= 869 1
imp 5051 4985
spec 112 485 794
spec 5052 114 5053
mp 5050 5054 794
mp 4972 5049 5055
mp 4940 4968 5056
mp 4791 4936 5057
mp 1577 794 5058
intro 5059
= 932 129
imp 5061 86
all 5062
imp 5063 86
spec 5062 1 794
= 2007 4786
+ 1 1339
= 5067 2853
= 1339 129
imp 5068 5069
+ 1 4067
= 5071 13
= 4067 5
imp 5072 5073
all 5074
spec 46 454 794
spec 5075 114 5076
spec 5070 129 5077
= 3560 1
+ 869 454
+ 871 1339
= 5081 1
* 451 25
* 731 137
= 5084 1
= 5084 932
refl 5083
law 5087
subst 5086 25 5 794 5088
subst 5085 452 4786 794 5089
= 1 5084
* 731 115
+ 871 932
= 5092 5093
* 876 8
+ 2026 1905
= 5095 5096
all 5097
spec 71 451 794
spec 5098 17 5099
spec 5094 1 5100
subst 5091 5083 5080 5101 5088
subst 5082 5083 4786 5090 5102
= 3560 5067
subst 1136 869 129 794 1138
refl 2007
law 5106
subst 5104 129 869 5105 5107
subst 5079 5080 4786 5103 5108
mp 5066 5078 5109
mp 1574 5065 5110
intro 5111
mp 5064 794 5112
intro 5113
gen 5114
mp 109 794 5115
intro 5116
dne 5117
mp 1577 794 5118
intro 5119
mp 202 5060 5120
intro 5121
dne 5122
mp 1577 794 5123
intro 5124
gen 5125
mp 4785 794 5126
intro 5127
dne 5128
mp 829 794 5129
intro 5130
gen 5131
mp 242 794 5132
intro 5133
dne 5134
intro 5135
intro 5136
gen 5137
gen 5138
gen 5139
mp 433 4781 5140
intro 5141
mp 404 794 794
intro 5143
intro 5144
mp 406 794 5145
intro 5146
dne 5147
mp 277 794 794
intro 5149
intro 5150
mp 403 5148 5151
intro 5152
dne 5153
mp 277 794 5154
mp 406 794 3611
intro 5156
dne 5157
mp 394 794 5158
mp 841 794 794
intro 5160
intro 5161
mp 843 861 5162
intro 5163
dne 5164
spec 840 1 5165
mp 398 5166 794
mp 394 5167 794
intro 5168
intro 5169
gen 5170
mp 410 5159 5171
intro 5172
mp 413 5155 5173
intro 5174
intro 5175
gen 5176
gen 5177
gen 5178
mp 420 5142 5179
intro 5180
+ 17 51
+ 5182 1
+ 5 51
= 5183 5184
imp 5185 86
all 5186
imp 5187 86
= 4807 18
imp 5189 86
all 5190
imp 5191 86
= 130 17
imp 5193 86
all 5194
imp 5195 86
imp 5192 5196
all 5197
spec 168 5 794
spec 5198 1 5199
spec 166 51 5200
= 171 5184
imp 5202 86
all 5203
imp 5204 86
= 5183 170
imp 5206 86
all 5207
imp 5208 86
+ 114 51
+ 5210 1
= 5211 300
imp 5212 86
all 5213
imp 5214 86
= 5211 5
imp 5216 86
all 5217
imp 5218 86
imp 1768 5219
imp 5215 5220
+ 1 51
+ 129 51
+ 5223 1
= 5224 17
imp 5225 86
all 5226
imp 5227 86
= 5224 5
imp 5229 86
all 5230
imp 5231 86
imp 110 5232
imp 5228 5233
all 5234
spec 127 5184 794
spec 5235 6 5236
spec 5221 5222 5237
= 5184 6
= 5182 1
imp 5240 5219
spec 112 5184 794
spec 5241 6 5242
+ 51 5
= 1 170
= 170 1
spec 2318 51 2319
= 1 5182
s 3828
+ 17 0
s 5250
= 5251 195
refl 5249
law 5253
subst 5252 3828 5 3830 5254
addS 5 0
law 5256
subst 5240 5249 6 5255 5257
refl 5184
law 5259
subst 5248 5184 6 5258 5260
subst 5246 5184 5244 5247 5261
refl 6
law 5263
subst 5245 6 5244 5262 5264
subst 5240 5244 6 5265 5247
mp 5239 5243 5266
mp 5209 5238 5267
= 7 5184
imp 5269 86
all 5270
imp 5271 86
imp 188 1768
imp 2738 5273
= 585 17
imp 5275 86
all 5276
imp 5277 86
imp 110 2671
imp 5278 5279
all 5280
spec 127 6 794
spec 5281 195 5282
spec 5274 5222 5283
mp 175 5284 794
= 195 5222
= 6 1
imp 5287 188
spec 112 195 794
spec 5288 5222 5289
= 1 5184
spec 15 1 794
spec 14 51 5292
refl 5222
law 5294
subst 5291 5222 288 5293 5295
= 5184 1
+ 1 0
s 5298
= 5249 195
add0 1
law 5301
refl 5299
law 5303
subst 5300 5298 1 5302 5304
addS 1 0
law 5306
subst 5297 5299 195 5305 5307
subst 5291 5222 195 5308 5295
subst 5287 5222 288 5293 5309
subst 5287 288 5222 5296 5310
mp 5286 5290 5311
mp 5272 5285 5312
mp 5205 5268 5313
mp 5188 5201 5314
intro 5315
gen 5316
gen 5317
mp 390 5181 5318
intro 5319
imp 354 86
all 5321
imp 5322 86
imp 2239 86
all 5324
imp 5325 86
spec 5324 1 794
imp 558 2239
imp 625 2271
all 5329
imp 2366 2297
all 5331
all 5332
spec 358 114 794
spec 5333 17 5334
spec 5330 5 5335
spec 5328 1 5336
mp 327 5337 794
mp 354 5327 5338
intro 5339
mp 5326 794 5340
intro 5341
gen 5342
mp 329 794 5343
intro 5344
dne 5345
mp 5323 794 5346
intro 5347
gen 5348
mp 332 3342 5349
intro 5350
dne 5351
mp 385 794 5352
intro 5353
= 5 5
imp 193 5355
+ 56 17
= 5357 17
imp 5358 86
all 5359
imp 5360 86
imp 5361 86
imp 188 5362
imp 5363 86
imp 292 5364
imp 5365 86
imp 5356 5366
imp 5367 86
spec 383 5 794
intro 1150
mp 5356 794 5370
mp 5365 5371 3409
intro 5372
mp 5368 5369 5373
intro 5374
mp 385 794 5375
intro 5376
mp 194 5354 5377
intro 5378
dne 5379
gen 5380
gen 5381
mp 387 5320 5382
intro 5383
mp 338 794 3446
mp 322 794 3437
spec 345 5 794
mp 326 794 2381
intro 5388
dne 5389
mp 324 5387 5390
intro 5391
mp 347 5386 5392
intro 5393
intro 5394
mp 351 5385 5395
intro 5396
intro 5397
gen 5398
gen 5399
gen 5400
gen 5401
mp 359 5384 5402
intro 5403
spec 293 1 794
mp 292 5405 794
imp 2142 86
all 5407
imp 5408 86
imp 2155 86
all 5410
imp 5411 86
subst 361 5 195 794 1150
= 7 170
imp 5414 86
all 5415
imp 5416 86
+ 2754 5
= 5418 129
imp 5419 86
all 5420
imp 5421 86
imp 5422 86
imp 5417 5423
imp 5424 86
imp 5425 86
all 5426
spec 317 1 794
spec 316 17 5428
+ 2766 1
= 5430 451
imp 5431 86
imp 1748 5432
imp 5433 86
imp 5434 86
all 5435
imp 5436 86
imp 5437 86
all 5438
imp 5439 86
= 7 586
imp 5441 86
all 5442
imp 5443 86
+ 591 1
= 5445 731
imp 5446 86
imp 5444 5447
imp 5448 86
imp 5449 86
all 5450
imp 5451 86
imp 5452 86
all 5453
imp 5454 86
spec 5453 1 794
= 171 300
imp 5457 86
all 5458
imp 5459 86
imp 5460 5420
imp 5461 86
spec 5435 5 794
mp 5460 794 794
mp 5419 5464 794
intro 5465
mp 5462 5463 5466
intro 5467
mp 5437 5456 5468
intro 5469
mp 5455 794 5470
intro 5471
gen 5472
mp 5421 794 5473
intro 5474
dne 5475
intro 5476
mp 5422 794 794
intro 5478
intro 5479
mp 5424 794 5480
intro 5481
dne 5482
mp 5422 5477 5483
intro 5484
mp 5417 794 794
intro 5486
intro 5487
mp 5424 794 5488
intro 5489
dne 5490
mp 5417 5485 5491
intro 5492
mp 5425 5493 794
mp 5440 794 5494
intro 5495
gen 5496
mp 5427 5429 5497
intro 5498
dne 5499
subst 5412 195 5 5413 5500
mp 5409 794 5501
intro 5502
gen 5503
mp 198 5406 5504
intro 5505
dne 5506
intro 5507
gen 5508
gen 5509
mp 336 5404 5510
intro 5511
= 306 170
imp 5513 86
all 5514
imp 5515 86
imp 5516 86
imp 304 5517
imp 5518 86
imp 5519 86
all 5520
imp 5521 86
imp 316 5522
all 5523
= 5418 0
imp 5525 86
all 5526
imp 5527 86
imp 5528 86
imp 5417 5529
imp 5530 86
imp 5531 86
all 5532
imp 5533 86
ind 316
+ 55 0
= 5536 0
imp 5537 86
all 5538
imp 5539 86
imp 5540 86
imp 298 5541
imp 5542 86
spec 5532 0 794
spec 298 1 794
mp 298 794 5545
* 195 0
+ 5547 0
= 5548 0
spec 5538 0 794
* 6 0
+ 5551 0
= 5552 1
mul0 195
law 5554
add0 5547
law 5556
subst 5553 5547 0 5555 5557
mp 5549 5550 5558
intro 5559
mp 5540 5546 5560
intro 5561
mp 5543 5544 5562
intro 5563
mp 5534 5535 5564
+ 594 5
= 5566 300
imp 5567 86
all 5568
imp 5569 86
imp 5570 86
imp 1748 5571
imp 5572 86
imp 5573 86
all 5574
imp 5575 86
mp 310 794 794
intro 5577
intro 5578
mp 312 794 5579
intro 5580
dne 5581
* 586 1
+ 5583 5
= 5584 584
imp 5585 86
all 5586
imp 5587 86
imp 5588 86
imp 5444 5589
imp 5590 86
imp 5591 86
all 5592
imp 5593 86
= 6 300
imp 5595 86
s 170
+ 5597 1
= 5598 584
imp 5599 86
all 5600
imp 5601 86
+ 594 170
= 5603 300
imp 5604 86
all 5605
imp 5606 86
imp 5607 86
imp 5602 5608
imp 5609 86
spec 5592 6 794
= 171 584
imp 5612 86
all 5613
imp 5614 86
imp 5246 86
s 300
+ 5617 1
= 5618 5
imp 5619 86
all 5620
imp 5621 86
imp 5616 5622
imp 1768 5623
spec 212 6 794
spec 5624 300 5625
mp 5615 5626 794
mp 5596 5627 794
mp 5602 794 5628
+ 305 6
= 5630 170
spec 5605 1 794
+ 591 170
= 5633 1
s 306
+ 591 17
s 5636
= 5637 195
refl 5635
law 5639
subst 5638 306 17 794 5640
addS 305 5
law 5642
subst 5634 5635 170 5641 5643
mp 5631 5632 5644
intro 5645
mp 5607 5629 5646
intro 5647
mp 5610 5611 5648
intro 5649
mp 5594 794 5650
intro 5651
+ 594 0
= 5653 300
imp 5654 86
all 5655
imp 5656 86
imp 5657 86
imp 2667 5658
imp 5659 86
spec 5592 0 794
spec 298 114 794
mp 2667 794 5662
* 300 195
+ 5664 0
= 5665 170
spec 5655 195 794
+ 3186 0
= 5668 1
+ 305 300
= 3029 1
+ 61 1
+ 61 170
= 5672 5673
= 1 584
subst 5245 6 300 794 5264
refl 300
law 5677
subst 5675 300 6 5676 5678
+ 55 6
refl 5680
law 5681
subst 5674 6 300 5679 5682
subst 5671 5630 170 5644 5683
mulS 300 1
law 5685
add0 5664
law 5687
subst 5669 5664 5670 5686 5688
subst 5669 5670 170 5684 5689
mp 5666 5667 5690
intro 5691
mp 5657 5663 5692
intro 5693
mp 5660 5661 5694
intro 5695
mp 5594 794 5696
intro 5697
mp 5596 5652 5698
intro 5699
dne 5700
mp 5594 794 5701
intro 5702
gen 5703
mp 309 5582 5704
intro 5705
dne 5706
intro 5707
mp 304 794 794
intro 5709
intro 5710
mp 312 794 5711
intro 5712
dne 5713
mp 304 5708 5714
mp 5576 794 5715
intro 5716
gen 5717
mp 315 794 5718
intro 5719
dne 5720
intro 5721
gen 5722
mp 5524 5565 5723
gen 5724
mp 318 5512 5725
intro 5726
gen 3433
mp 299 5727 5728
intro 5729
spec 200 1 794
mp 194 5731 3407
intro 5732
gen 5733
mp 294 5730 5734
intro 5735
mp 94 794 1430
spec 89 1 794
mp 89 794 5738
intro 794
intro 5740
gen 5741
mp 280 5739 5742
intro 5743
mp 283 5737 5744
intro 5745
gen 5746
mp 287 5736 5747
intro 5748
spec 216 1 794
spec 215 0 5750
mp 271 5751 794
mp 104 5752 3336
intro 5753
gen 5754
mp 273 5749 5755
intro 5756
spec 241 1 794
= 129 195
imp 5759 86
all 5760
spec 200 114 794
mp 906 5762 794
= 150 17
* 150 195
= 5765 222
* 148 195
* 114 195
= 5767 5768
= 148 114
imp 5769 5770
* 1102 195
= 5772 223
= 1102 5
imp 5773 5774
all 5775
spec 231 150 794
spec 5776 17 5777
spec 5771 1 5778
= 907 239
* 148 451
= 5781 1
* 773 17
= 5783 1
spec 811 17 812
subst 5784 148 750 5785 794
* 5 808
= 1 5783
* 1257 17
= 5789 1
* 129 745
= 5791 1
* 1214 129
* 750 1
* 17 487
= 5794 5795
spec 4048 114 4049
spec 5796 129 5797
= 5781 810
spec 1472 5 1473
refl 1525
law 5801
subst 5799 150 1214 5800 5802
= 1 5781
* 129 67
= 907 5805
spec 1498 5 1499
spec 5806 129 5807
subst 5804 1525 1516 5808 5802
subst 5792 1525 5793 5803 5809
subst 5792 5793 5787 5798 5810
* 129 869
= 5812 487
spec 811 5 812
refl 1541
law 5815
subst 5813 485 1215 5814 5816
* 1257 1
* 129 454
= 5818 5819
spec 1498 129 1499
spec 5820 5 5821
subst 5790 1541 1516 5817 5822
subst 5790 1516 5787 5811 5823
= 5783 1464
refl 1453
law 5826
subst 5825 611 808 813 5827
subst 5784 1513 5787 5824 5828
subst 5788 1453 5787 5829 5827
subst 5782 5793 5787 5798 5803
subst 5782 5787 1453 5830 5831
subst 5782 1453 750 5786 5832
subst 5780 129 195 794 5833
mp 5766 5779 5834
mp 5764 794 5835
intro 5836
gen 5837
mp 5761 5763 5838
intro 5839
dne 5840
mp 260 5758 5841
intro 5842
mp 243 794 5843
intro 5844
gen 5845
mp 258 794 5846
intro 5847
dne 5848
intro 5849
intro 5850
gen 5851
gen 5852
gen 5853
mp 268 5757 5854
intro 5855
= 487 254
imp 5857 86
all 5858
imp 5859 86
* 114 61
= 5861 66
spec 5858 61 794
* 129 1421
= 5864 1
* 239 5
* 485 17
= 5867 1464
refl 5866
law 5869
subst 5868 239 17 794 5870
= 1 5867
spec 1494 5 1500
subst 5872 5866 5861 5873 5870
subst 5865 5866 66 5871 5874
mp 5862 5863 5875
intro 5876
mp 5860 794 5877
intro 5878
gen 5879
mp 242 794 5880
intro 5881
dne 5882
intro 5883
gen 5884
gen 5885
gen 5886
mp 251 5856 5887
intro 5888
spec 49 1 794
= 1 2399
refl 48
law 5892
subst 5891 48 5 794 5893
subst 627 48 0 5890 5894
mp 360 794 5895
intro 5896
gen 5897
mp 235 794 5898
intro 5899
dne 5900
intro 5901
gen 5902
mp 238 5889 5903
intro 5904
imp 119 86
= 223 222
= 115 129
imp 5908 86
all 5909
imp 5910 86
= 222 5768
imp 5912 1824
imp 5911 5913
= 5768 223
imp 5915 626
imp 5196 5916
all 5917
spec 228 5 794
spec 5918 17 5919
spec 5914 1 5920
imp 1758 86
imp 5922 1731
spec 208 17 794
spec 5923 5 5924
mp 5906 5925 794
mp 704 5921 5926
* 114 6
= 1 5928
refl 222
law 5930
subst 5929 222 223 794 5931
mp 5907 5927 5932
subst 361 5 17 5933 1150
mp 37 794 5934
intro 5935
= 5768 222
= 114 17
imp 5937 5938
imp 134 5939
* 129 195
= 5941 223
imp 5942 2475
imp 4827 5943
all 5944
spec 228 17 794
spec 5945 5 5946
spec 5940 1 5947
mp 119 5948 794
mp 224 5949 794
mp 37 794 5950
intro 5951
mp 5906 5936 5952
intro 5953
dne 5954
intro 5955
gen 5956
gen 5957
gen 5958
mp 232 5905 5959
intro 5960
* 1 6
= 5962 0
= 129 130
+ 129 0
= 1 5965
refl 2186
law 5967
subst 5966 2186 114 2188 5968
subst 5964 0 1 3405 5969
subst 4921 115 17 794 5970
intro 5971
= 5672 0
+ 1421 1
= 5974 0
imp 5975 193
spec 220 61 794
spec 5976 1 5977
+ 1421 5
= 5979 1
* 5 170
= 1 5981
mulS 1 5
law 5983
refl 5962
law 5985
subst 5982 5962 5672 5984 5986
subst 5980 5962 0 794 5987
mp 5973 5978 5988
mp 193 5972 5989
intro 5990
+ 5928 5962
+ 5928 0
= 5992 5993
+ 1 5981
= 5995 5298
= 5981 0
imp 5996 5997
* 17 300
+ 1 5999
= 6000 13
= 5999 5
imp 6001 6002
all 6003
spec 46 5962 794
spec 6004 0 6005
spec 5998 5928 6006
* 129 170
+ 6008 5981
= 6009 1
* 115 6
* 4674 170
= 6012 1
* 17 6
* 114 170
= 6015 1
+ 6008 0
= 1 6017
add0 5928
law 6019
refl 5993
law 6021
subst 6018 5993 5928 6020 6022
= 1 6008
refl 5928
law 6025
subst 6024 5928 6014 794 6026
subst 6016 5928 5993 6023 6027
* 1 170
= 6012 6029
refl 6011
law 6031
subst 6030 115 17 794 6032
subst 6013 6014 5993 6028 6033
+ 1214 114
+ 61 6035
+ 1 6036
= 1 6012
* 4328 5244
+ 5 129
+ 51 17
* 6040 6041
= 6042 1
+ 1 61
+ 6044 6035
+ 5 1421
+ 6046 1
+ 5 5974
= 6047 6048
spec 23 1 794
spec 22 61 6050
spec 6049 6035 6051
* 1 5244
* 114 5244
+ 6053 6054
* 5 6041
* 129 6041
+ 6056 6057
= 6058 1
+ 6044 6054
+ 6046 6057
= 6061 6047
= 6057 1
+ 114 1214
spec 3911 1214 3912
* 114 51
+ 6066 150
* 129 51
+ 6068 148
= 6069 1
+ 114 150
+ 129 148
= 6072 130
refl 6071
law 6074
subst 6073 150 1214 5800 6075
+ 1 148
= 6069 6077
spec 53 114 794
refl 6067
law 6080
subst 6078 6066 114 6079 6081
subst 6070 6071 6064 6076 6082
* 129 288
+ 6068 487
= 6084 6085
* 451 8
+ 452 454
= 6087 6088
all 6089
spec 71 114 794
spec 6090 51 6091
spec 6086 5 6092
subst 6063 6067 6064 6083 6093
subst 6063 6064 6035 6065 6094
refl 6060
law 6096
subst 6062 6054 6035 6095 6097
+ 1 6057
= 6058 6099
= 6056 1
+ 52 61
* 5 51
+ 6103 1421
+ 1 1421
= 6104 6105
spec 53 1 794
refl 6102
law 6108
subst 6106 52 1 6107 6109
* 5 288
+ 6103 56
= 6111 6112
spec 71 1 794
spec 70 51 6114
spec 6113 5 6115
subst 6101 6102 6044 6110 6116
refl 6055
law 6118
subst 6100 6053 6044 6117 6119
subst 6059 6060 6045 6098 6120
* 6040 1
+ 56 487
= 6122 6123
spec 77 1 794
spec 76 114 6125
spec 6124 5244 6126
subst 6043 6055 6045 6121 6127
subst 6043 6045 6037 6052 6128
* 4328 6
* 6040 170
= 6131 6122
refl 6130
law 6133
subst 6132 6 5244 5262 6134
spec 3911 1 3912
subst 6030 115 4328 6136 6032
subst 6013 6130 6039 6135 6137
subst 6013 6039 6037 6129 6138
subst 6038 6011 6037 6139 6032
+ 6035 6044
+ 750 129
+ 6142 6046
= 6143 1
+ 61 114
+ 1 6145
+ 1214 6146
+ 1421 129
+ 5 6148
+ 750 6149
= 6150 1
+ 1214 6145
+ 1 6152
+ 750 6148
+ 5 6154
= 6155 8
+ 750 5974
+ 750 1
+ 1421 6158
= 6157 6159
+ 1101 8
+ 1101 1
+ 5 6162
= 6161 6163
all 6164
spec 34 1214 794
spec 6165 61 6166
spec 6160 114 6167
refl 6153
law 6169
subst 6156 6152 6036 6168 6170
+ 750 8
+ 5 6158
= 6172 6173
spec 6165 1 6166
spec 6174 6145 6175
subst 6151 6153 6037 6171 6176
+ 114 6044
+ 1214 6178
+ 129 6046
+ 750 6180
= 6181 6158
= 6180 1
+ 114 61
+ 1 6184
+ 129 1421
+ 5 6186
= 6187 8
spec 3911 61 3912
refl 6185
law 6190
subst 6188 6184 6145 6189 6191
+ 129 8
+ 5 130
= 6193 6194
+ 451 8
+ 5 2716
= 6196 6197
all 6198
spec 34 114 794
spec 6199 1 6200
spec 6195 61 6201
subst 6183 6185 6146 6192 6202
refl 6179
law 6204
subst 6182 6178 6146 6203 6205
+ 6142 1
+ 750 130
= 6207 6208
+ 1101 5
+ 6210 1
= 6211 6161
all 6212
spec 23 1214 794
spec 6213 114 6214
spec 6209 6044 6215
subst 6144 6179 6147 6206 6216
subst 6144 6147 6037 6177 6217
+ 6035 5962
+ 6142 5981
= 6220 6207
= 5981 1
= 5981 56
subst 6223 6 5244 5262 5986
subst 6222 6053 6044 6117 6224
refl 6219
law 6226
subst 6221 5962 6044 6225 6227
= 6009 5995
= 6008 1
= 6008 487
subst 6231 6 5244 5262 6026
subst 6230 6054 6035 6095 6232
refl 5992
law 6234
subst 6229 5928 6035 6233 6235
subst 6010 6219 6141 6228 6236
subst 6010 6141 6037 6218 6237
subst 6010 6037 6011 6140 6238
subst 6010 6011 5993 6034 6239
mp 5994 6007 6240
mp 5963 5991 6241
mp 5938 794 6242
intro 6243
gen 6244
mp 118 794 6245
intro 6246
dne 6247
intro 6248
intro 6249
gen 6250
gen 6251
gen 6252
mp 229 5961 6253
intro 6254
+ 5 195
= 6256 0
= 195 0
imp 6257 6258
imp 219 6259
all 6260
= 5298 0
imp 6262 3383
ind 219
mp 6263 6264 3399
= 9 0
nz 8
law 6267
s 18
= 6269 1
+ 17 6
= 1 6271
addS 5 1
law 6273
refl 6256
law 6275
subst 6272 6256 9 6274 6276
subst 6270 6256 0 794 6277
mp 6266 6268 6278
intro 6279
dne 6280
intro 6281
intro 6282
gen 6283
mp 6261 6265 6284
gen 6285
mp 221 6255 6286
intro 6287
= 171 17
imp 6289 86
all 6290
imp 6291 86
spec 183 5 794
spec 5281 1 5282
spec 1770 5 6294
imp 628 1768
imp 123 6296
spec 212 5 794
spec 6297 1 6298
mp 110 6299 794
mp 189 6300 794
mp 188 6295 6301
mp 206 6302 794
mp 6292 6293 6303
intro 6304
dne 6305
intro 6306
intro 6307
gen 6308
gen 6309
mp 217 6288 6310
intro 6311
mp 194 5731 794
= 585 114
imp 6314 86
all 6315
imp 6316 86
spec 6315 1 794
+ 584 5
= 6319 1
= 1 135
refl 137
law 6322
subst 6321 137 17 794 6323
subst 337 17 137 6324 3441
= 6319 130
+ 51 4328
+ 114 195
+ 129 6
= 1 6329
= 6329 1
+ 114 288
+ 129 5244
= 6333 1
+ 51 115
+ 51 4674
= 6336 288
refl 6335
law 6338
subst 6337 115 4328 6136 6339
+ 129 288
+ 51 130
= 6341 6342
spec 6199 51 6200
spec 6343 1 6344
subst 6334 6335 6327 6340 6345
= 6329 130
refl 6328
law 6348
subst 6347 195 288 5310 6349
subst 6331 6332 6327 6346 6350
subst 6330 6328 6327 6351 6349
+ 51 114
+ 6353 1
+ 51 129
+ 6355 5
= 6356 1
+ 6355 1
= 6358 6342
+ 5244 1
+ 51 8
= 6360 6361
all 6362
spec 23 51 794
spec 6363 114 6364
spec 6359 1 6365
subst 6357 6335 6327 6340 6366
= 6319 13
= 584 1
spec 3911 51 3912
= 1 5223
= 5223 1
s 2186
s 5965
= 6374 195
refl 6373
law 6376
subst 6375 2186 114 2188 6377
addS 114 0
law 6379
subst 6372 6373 300 6378 6380
refl 5210
law 6382
subst 6371 5210 300 6381 6383
subst 6369 5210 6353 6370 6384
refl 606
law 6386
subst 6368 300 6353 6385 6387
subst 6320 6354 6327 6367 6388
subst 6320 6327 6328 6352 6389
subst 6326 195 5 5413 6390
subst 6320 137 17 6325 6391
mp 1761 6318 6392
intro 6393
mp 6317 794 6394
intro 6395
gen 6396
mp 198 6313 6397
intro 6398
dne 6399
mp 1764 794 6400
intro 6401
= 114 115
= 1 2186
add0 17
law 6405
refl 5250
law 6407
subst 6404 5250 17 6406 6408
subst 6403 0 1 3405 6409
subst 2449 25 5 794 6410
mp 37 794 6411
intro 6412
dne 6413
mp 1764 794 6414
intro 6415
mp 194 6402 6416
intro 6417
dne 6418
mp 1764 794 6419
intro 6420
gen 6421
mp 109 794 6422
intro 6423
dne 6424
intro 6425
intro 6426
gen 6427
gen 6428
mp 213 6312 6429
intro 6430
imp 188 86
= 8 170
imp 6433 86
all 6434
imp 6435 86
imp 6432 6436
all 6437
imp 208 6438
all 6439
imp 104 86
imp 6441 271
all 6442
ind 208
mp 104 794 3336
intro 6445
dne 6446
intro 6447
gen 6448
mp 6443 6444 6449
= 8 584
imp 6451 86
all 6452
imp 6453 86
spec 177 1 794
spec 176 17 6455
spec 5923 1 794
imp 1758 2699
spec 177 17 794
spec 6458 1 6459
mp 123 6460 794
subst 2671 195 5 5413 6461
mp 1764 794 6462
intro 6463
mp 3299 6457 6464
mp 3303 6456 6465
subst 6454 195 5 5413 6466
mp 1660 794 6467
intro 6468
gen 6469
mp 198 6313 6470
intro 6471
dne 6472
mp 6436 794 6473
intro 6474
= 8 300
imp 6476 86
all 6477
imp 6478 86
spec 104 6 794
subst 6479 0 1 3405 6480
mp 6436 794 6481
intro 6482
mp 194 6475 6483
intro 6484
dne 6485
intro 6486
gen 6487
intro 6488
gen 6489
mp 6440 6450 6490
mp 209 6431 6491
intro 6492
imp 6258 86
= 6 195
imp 6495 86
all 6496
imp 6497 86
imp 6494 6498
imp 200 6499
all 6500
imp 3383 86
= 0 195
imp 6503 86
all 6504
imp 6505 86
imp 6502 6506
ind 200
mp 3383 794 1796
intro 6509
dne 6510
intro 6511
mp 6507 6508 6512
= 195 195
spec 6496 1 794
refl 195
law 6516
mp 6514 6515 6517
intro 6518
intro 6519
intro 6520
gen 6521
mp 6501 6513 6522
mp 201 6493 6523
intro 6524
mp 188 6295 794
spec 112 1 794
spec 111 5 6527
subst 361 5 1 794 1150
mp 873 6528 6529
mp 206 6526 6530
mp 6292 6293 6531
intro 6532
intro 6533
gen 6534
gen 6535
mp 192 6525 6536
intro 6537
nz 1
law 6539
= 6256 3828
+ 1 6
= 6542 5298
= 6 0
imp 6543 6544
+ 1 170
= 6546 13
= 170 5
imp 6547 6548
all 6549
spec 46 195 794
spec 6550 0 6551
spec 6545 5 6552
= 6271 1
+ 170 5
= 6555 1
= 1 5250
refl 3828
law 6558
subst 6557 3828 5 3830 6559
subst 6556 5 3828 6560 794
+ 51 13
= 1 6555
+ 6041 5
= 6564 1
+ 51 18
= 6566 288
refl 6361
law 6568
subst 6567 8 13 4772 6569
+ 6041 1
+ 51 25
= 6571 6572
spec 6363 5 6364
spec 6573 1 6574
subst 6565 6361 6562 6570 6575
= 6555 13
refl 7
law 6578
subst 6577 6 5244 5262 6579
subst 6556 6360 6562 6576 6580
subst 6563 7 6562 6581 6579
+ 5 288
+ 17 5244
= 6584 1
+ 17 288
= 6586 6572
+ 114 8
+ 5 115
= 6588 6589
all 6590
spec 34 5 794
spec 6591 51 6592
spec 6587 1 6593
subst 6585 6361 6562 6570 6594
= 6271 25
subst 6596 195 288 5310 6276
subst 6554 6583 6562 6595 6597
subst 6554 6562 7 6582 6598
subst 6554 7 3828 6561 6599
mp 6541 6553 6600
mp 6258 6540 6601
mp 86 794 6602
intro 6603
gen 6604
mp 181 794 6605
intro 6606
dne 6607
intro 6608
gen 6609
mp 184 6538 6610
intro 6611
spec 2736 1 794
+ 300 5
= 6614 195
= 1 137
refl 25
law 6617
subst 6616 25 5 794 6618
subst 361 5 25 6619 1150
= 6614 1
+ 51 42
s 25
s 137
= 1 6624
= 6624 1
+ 42 51
+ 4293 51
= 6628 1
+ 1 6041
= 6583 6361
spec 34 1 794
spec 33 51 6632
spec 6631 17 6633
+ 1 5182
+ 5 5210
= 6636 8
spec 4329 51 4330
refl 6635
law 6639
subst 6637 5182 6041 6638 6640
+ 4293 1
= 6642 6589
spec 22 17 6050
spec 6643 51 6644
subst 6629 6635 6630 6641 6645
subst 6629 6630 6622 6634 6646
s 42
= 1 6628
+ 42 0
s 6650
+ 4293 0
s 6652
= 6653 195
add0 42
law 6655
refl 6651
law 6657
subst 6654 6650 42 6656 6658
addS 42 0
law 6660
subst 6629 6651 6648 6659 6661
refl 6627
law 6663
subst 6649 6627 6648 6662 6664
= 6624 195
refl 6623
law 6667
subst 6666 25 42 4331 6668
subst 6626 6648 6627 6665 6669
subst 6626 6627 6622 6647 6670
subst 6625 6623 6622 6671 6668
+ 6353 5
= 6673 1
+ 51 137
= 6675 288
refl 6572
law 6677
subst 6676 25 42 4331 6678
= 6354 6335
spec 6363 17 6364
spec 6680 1 6681
subst 6674 6572 6622 6679 6682
= 6614 13
= 300 1
= 1 5210
= 5210 1
= 6373 195
refl 5251
law 6689
subst 6688 5250 17 6406 6690
addS 17 0
law 6692
subst 6687 5251 170 6691 6693
refl 5182
law 6695
subst 6686 5182 170 6694 6696
subst 6685 5182 6041 6638 6697
refl 171
law 6699
subst 6684 170 6041 6698 6700
subst 6621 6571 6622 6683 6701
subst 6621 6622 6623 6672 6702
subst 6615 25 5 6620 6703
mp 172 6613 6704
intro 6705
mp 2738 794 6706
intro 6707
gen 6708
mp 109 794 6709
intro 6710
dne 6711
intro 6712
gen 6713
gen 6714
mp 178 6612 6715
intro 6716
spec 132 1 794
+ 115 5
= 6719 18
= 4807 115
= 4674 114
imp 6721 6722
+ 451 17
+ 6724 1
= 6725 8
= 6724 5
imp 6726 6727
all 6728
spec 40 115 794
spec 6729 17 6730
spec 6723 5 6731
+ 4674 17
= 6733 1
+ 1 4293
+ 135 5
= 1 6736
= 6736 1
+ 4593 5
= 6739 1
+ 5 4328
spec 6591 1 6592
spec 32 114 6742
+ 17 4674
= 6744 25
refl 6589
law 6746
subst 6745 115 4328 6136 6747
+ 4593 1
+ 17 130
= 6749 6750
= 161 6588
all 6752
spec 23 5 794
spec 6753 114 6754
spec 6751 1 6755
subst 6740 6589 6741 6748 6756
subst 6740 6741 6735 6743 6757
= 6736 13
refl 161
law 6760
subst 6759 137 4293 4618 6761
subst 6738 6642 6735 6758 6762
subst 6737 161 6735 6763 6761
+ 4328 5
+ 6040 17
= 6766 1
+ 1 137
+ 5 135
= 6769 8
refl 6768
law 6771
subst 6770 137 4293 4618 6772
+ 6040 1
= 6774 6194
spec 22 114 6050
spec 6775 5 6776
subst 6767 6768 6735 6773 6777
= 6733 42
refl 6719
law 6780
subst 6779 115 4328 6136 6781
subst 6734 6765 6735 6778 6782
subst 6734 6735 161 6764 6783
subst 6734 161 18 794 6784
mp 6720 6732 6785
mp 116 6718 6786
intro 6787
mp 134 794 6788
intro 6789
gen 6790
mp 164 794 6791
intro 6792
dne 6793
intro 6794
gen 6795
gen 6796
gen 6797
mp 169 6717 6798
intro 6799
+ 1102 1
= 6801 148
imp 6802 86
all 6803
imp 6804 86
+ 946 1
= 6806 1102
imp 6807 86
all 6808
imp 6809 86
+ 1214 487
+ 1102 6811
= 6812 148
spec 6808 6811 794
+ 750 61
+ 946 6815
= 6816 1423
+ 731 17
= 1 6818
refl 4818
law 6820
subst 6819 4818 129 794 6821
subst 2259 129 4818 6822 2867
* 6818 5
+ 750 6824
+ 946 6825
* 6818 1
= 6826 6827
= 1 4674
refl 115
law 6830
subst 6829 115 17 794 6831
subst 337 17 115 6832 3441
= 6826 1
+ 1214 1101
+ 810 6835
+ 61 6836
* 4818 115
* 6818 4674
= 1 6839
= 6839 1
+ 5 451
* 6842 4328
+ 17 731
* 6844 6040
= 6845 1
+ 61 1214
+ 810 1101
+ 6847 6848
+ 1421 750
+ 4042 1182
+ 6850 6851
= 6852 1
+ 1214 6848
+ 61 6854
+ 750 6851
+ 1421 6856
= 6857 5974
+ 4042 1
+ 750 6859
+ 4042 6158
= 6860 6861
spec 6165 810 6166
spec 6862 1101 6863
refl 6855
law 6865
subst 6858 6854 6836 6864 6866
+ 6850 1
= 6868 6159
+ 755 5
+ 6870 1
+ 755 8
= 6871 6872
all 6873
spec 23 61 794
spec 6874 1214 6875
spec 6869 6848 6876
subst 6853 6855 6837 6867 6877
* 5 4328
* 451 4328
+ 6879 6880
* 17 6040
* 731 6040
+ 6882 6883
= 6884 1
+ 6847 6880
+ 6850 6883
= 6887 6868
= 6883 1
+ 454 1102
+ 1339 946
= 6891 1
+ 810 1102
+ 4042 946
= 6894 6859
refl 6893
law 6896
subst 6895 1102 1101 1104 6897
+ 1 946
= 6891 6899
spec 934 1 935
refl 6890
law 6902
subst 6900 454 810 6901 6903
subst 6892 6893 6848 6898 6904
* 731 8
+ 1339 932
= 6906 6907
spec 5098 1 5099
spec 6908 114 6909
subst 6889 6890 6848 6905 6910
refl 6886
law 6912
subst 6888 6880 6848 6911 6913
+ 1 6883
= 6884 6915
= 6882 1
+ 56 1214
+ 66 750
+ 1 750
= 6919 6920
= 67 1464
spec 63 5 794
spec 6922 1 6923
refl 6918
law 6925
subst 6921 56 61 6924 6926
* 114 8
+ 150 239
= 6928 6929
all 6930
spec 71 5 794
spec 6931 1 6932
spec 69 114 6933
subst 6917 6918 6847 6927 6934
refl 6881
law 6936
subst 6916 6879 6847 6935 6937
subst 6885 6886 6849 6914 6938
* 6844 1
+ 67 932
= 6940 6941
* 137 1
+ 239 56
= 6943 6944
all 6945
spec 77 5 794
spec 6946 451 6947
spec 6942 4328 6948
subst 6846 6881 6849 6939 6949
subst 6846 6849 6837 6878 6950
* 6842 115
* 6844 4674
= 6953 6940
refl 6952
law 6955
subst 6954 115 4328 6136 6956
* 1 4674
= 6839 6958
spec 4398 5 4399
refl 6838
law 6961
subst 6959 4818 6842 6960 6962
subst 6841 6952 6843 6957 6963
subst 6841 6843 6837 6951 6964
subst 6840 6838 6837 6965 6962
+ 810 1214
+ 61 6967
+ 1101 6968
+ 4042 750
+ 1421 6970
+ 1182 6971
= 6972 1
+ 1101 6967
+ 61 6974
+ 1182 6970
+ 1421 6976
= 6977 5974
= 6976 1
+ 1101 1214
+ 810 6980
+ 1182 750
+ 4042 6982
= 6983 6859
+ 1182 1
+ 1 1182
= 6985 6986
spec 15 1101 794
spec 6987 1214 6988
refl 6981
law 6990
subst 6984 6980 6835 6989 6991
+ 1182 6859
+ 4042 6985
= 6993 6994
+ 1294 8
+ 1294 1
+ 5 6997
= 6996 6998
all 6999
spec 34 1101 794
spec 7000 810 7001
spec 6995 1214 7002
subst 6979 6981 6836 6992 7003
refl 6975
law 7005
subst 6978 6974 6836 7004 7006
+ 1182 5974
+ 1421 6985
= 7008 7009
spec 7000 61 7001
spec 7010 6967 7011
subst 6973 6975 6837 7007 7012
* 4818 1
+ 1214 7014
+ 1101 7015
+ 1182 6825
= 7017 6985
= 6825 1
+ 61 810
+ 1214 7020
+ 1421 4042
+ 750 7022
= 7023 1
+ 1214 810
+ 61 7025
+ 750 4042
+ 1421 7027
= 7028 5974
= 6158 6920
spec 15 1214 794
spec 7030 810 7031
refl 7026
law 7033
subst 7029 7025 6967 7032 7034
spec 6160 810 6167
subst 7024 7026 6968 7035 7036
= 6825 6158
= 6824 1
* 6842 1
* 6844 5
= 7041 1
+ 56 454
+ 66 1339
= 7044 1
+ 61 454
+ 1421 1339
= 7047 5974
refl 7046
law 7049
subst 7048 454 810 6901 7050
= 7044 5067
refl 7043
law 7053
subst 7052 56 61 6924 7054
subst 7045 7046 7020 7051 7055
spec 6942 1 6948
subst 7042 7043 7020 7056 7057
= 6824 61
refl 7014
law 7060
subst 7059 4818 6842 6960 7061
subst 7039 7040 7020 7058 7062
refl 7015
law 7064
subst 7038 7014 7020 7063 7065
subst 7019 7021 6968 7037 7066
refl 7016
law 7068
subst 7018 7015 6968 7067 7069
+ 1 6825
= 6826 7071
+ 1102 7015
refl 7073
law 7074
subst 7072 1102 1101 1104 7075
subst 6834 7016 6969 7070 7076
subst 6834 6969 6837 7013 7077
subst 6834 6837 6838 6966 7078
subst 6828 115 17 6833 7079
subst 6817 4818 129 6823 7080
mp 6813 6814 7081
intro 7082
mp 6810 794 7083
intro 7084
gen 7085
mp 118 794 7086
intro 7087
dne 7088
mp 6805 794 7089
intro 7090
gen 7091
mp 133 794 7092
intro 7093
dne 7094
intro 7095
intro 7096
gen 7097
gen 7098
gen 7099
gen 7100
mp 160 6800 7101
intro 7102
+ 451 114
+ 7104 1
= 7105 135
imp 7106 86
all 7107
imp 7108 86
+ 731 129
+ 7110 1
= 7111 7104
imp 7112 86
all 7113
imp 7114 86
+ 7104 8
= 7116 135
spec 7113 8 794
+ 7110 18
= 7119 4328
+ 6818 1
= 7119 7121
= 7119 1
+ 114 451
+ 5 7124
+ 1 7125
+ 4818 115
+ 6818 4674
= 1 7128
= 7128 1
+ 6842 4328
+ 6844 6040
= 7132 1
+ 1 7124
+ 5 7134
spec 32 7124 6742
+ 451 4328
+ 5 7137
+ 731 6040
+ 17 7139
= 7140 25
= 7139 1
+ 1 7104
+ 5 7110
= 7144 8
spec 4398 114 4399
refl 7143
law 7147
subst 7145 7104 7124 7146 7148
+ 876 8
+ 5 4527
= 7150 7151
all 7152
spec 34 451 794
spec 7153 1 7154
spec 4284 114 7155
subst 7142 7143 7134 7149 7156
refl 7138
law 7158
subst 7141 7137 7134 7157 7159
+ 6844 1
+ 17 2721
= 7161 7162
spec 6753 451 6754
spec 7163 4328 7164
subst 7133 7138 7135 7160 7165
subst 7133 7135 7126 7136 7166
+ 6842 115
+ 6844 4674
= 7169 7161
refl 7168
law 7171
subst 7170 115 4328 6136 7172
+ 1 4674
= 7128 7174
refl 7127
law 7176
subst 7175 4818 6842 6960 7177
subst 7130 7168 7131 7173 7178
subst 7130 7131 7126 7167 7179
subst 7129 7127 7126 7180 7177
+ 7124 13
+ 129 731
+ 7183 4750
= 7184 1
+ 1 6842
+ 114 7186
+ 5 6844
+ 129 7188
= 7189 1
+ 114 6842
+ 1 7191
+ 129 6844
+ 5 7193
= 7194 8
+ 129 25
= 7196 6750
spec 6199 5 6200
spec 7197 451 7198
refl 7192
law 7200
subst 7195 7191 7125 7199 7201
spec 6195 6842 6201
subst 7190 7192 7126 7202 7203
+ 451 13
+ 114 7205
+ 731 4750
+ 129 7207
= 7208 130
= 7207 1
+ 1 4818
+ 5 6818
= 7212 8
refl 7211
law 7214
subst 7213 4818 6842 6960 7215
spec 4284 5 7155
subst 7210 7211 7186 7216 7217
refl 7206
law 7219
subst 7209 7205 7186 7218 7220
+ 7183 1
+ 129 2721
= 7222 7223
= 4819 6196
all 7225
spec 23 114 794
spec 7226 451 7227
spec 7224 13 7228
subst 7185 7206 7187 7221 7229
subst 7185 7187 7126 7204 7230
+ 7124 8
+ 7183 18
= 7233 7222
refl 7232
law 7235
subst 7234 8 13 4772 7236
+ 1 18
= 7119 7238
refl 7116
law 7240
subst 7239 7104 7124 7146 7241
subst 7123 7232 7182 7237 7242
subst 7123 7182 7126 7231 7243
subst 7123 7126 7127 7181 7244
subst 7122 115 17 6833 7245
subst 7120 4818 129 6823 7246
mp 7117 7118 7247
intro 7248
mp 7115 794 7249
intro 7250
gen 7251
mp 118 794 7252
intro 7253
dne 7254
mp 7109 794 7255
intro 7256
gen 7257
mp 133 794 7258
intro 7259
dne 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
mp 147 7103 7267
intro 7268
= 6193 17
spec 2718 8 794
+ 451 18
= 7272 1
= 7272 13
= 1 6724
refl 4674
law 7276
subst 7275 4674 114 794 7277
refl 114
law 7279
subst 2096 114 4674 7278 7280
+ 1 6040
+ 6724 5
= 1 7283
= 7283 1
+ 17 451
+ 7286 5
= 7287 1
+ 5 2853
spec 32 129 6742
+ 17 4818
= 7291 25
spec 4034 1 4035
refl 6194
law 7294
subst 7292 130 2853 7293 7295
+ 7286 1
+ 17 2716
= 7297 7298
spec 6753 129 6754
spec 7299 1 7300
subst 7288 6194 7289 7296 7301
subst 7288 7289 7282 7290 7302
= 7283 13
spec 4034 5 4035
refl 4807
law 7306
subst 7304 4674 6040 7305 7307
subst 7285 6774 7282 7303 7308
subst 7284 4807 7282 7309 7307
+ 129 13
+ 451 4750
= 7312 1
+ 5 6724
= 7314 8
refl 7174
law 7316
subst 7315 4674 6040 7305 7317
spec 4285 1 4286
spec 6198 5 7319
subst 7313 7174 7282 7318 7320
= 7272 2716
refl 6193
law 7323
subst 7322 8 13 4772 7324
subst 7273 7311 7282 7321 7325
subst 7273 7282 4807 7310 7326
subst 7274 4674 114 7281 7327
subst 7273 115 17 6833 7328
mp 7270 7271 7329
intro 7330
mp 2720 794 7331
intro 7332
gen 7333
mp 118 794 7334
intro 7335
dne 7336
mp 5196 794 7337
intro 7338
gen 7339
mp 118 794 7340
intro 7341
dne 7342
intro 7343
intro 7344
gen 7345
gen 7346
gen 7347
mp 128 7269 7348
intro 7349
= 3828 1
spec 108 0 794
= 5250 1
subst 7353 5 1 794 3830
mp 7351 7352 7354
intro 7355
intro 7356
gen 7357
gen 7358
mp 113 7350 7359
intro 7360
spec 102 1 794
mp 3 7362 2396
intro 7363
gen 7364
mp 105 7361 7365
intro 7366
= 5298 1
spec 97 0 794
mp 7368 7369 5302
intro 7370
gen 7371
mp 100 7367 7372
intro 7373
* 1 0
= 7375 0
spec 92 0 794
mul0 1
law 7378
mp 7376 7377 7379
intro 7380
gen 7381
mp 95 7374 7382
intro 7383
spec 87 51 794
mp 53 7385 6107
intro 7386
gen 7387
mp 90 7384 7388
intro 7389
* 66 195
* 17 223
= 7391 7392
imp 81 7393
all 7394
* 56 0
* 5 7375
= 7396 7397
ind 81
* 66 0
= 7400 1
= 2175 67
= 1 3385
refl 7375
law 7404
subst 7403 7375 0 7379 7405
refl 3385
law 7407
subst 7402 0 7375 7406 7408
= 1 2175
mul0 5
law 7411
subst 7410 3385 0 7412 7408
subst 1787 3385 7397 7409 7413
mul0 56
law 7415
subst 7401 0 7397 7414 7416
mp 7398 7399 7417
* 254 6
= 7419 1
+ 79 66
* 254 5
+ 7422 254
= 7423 1
+ 80 66
* 114 66
+ 7426 254
= 7427 1
+ 56 5
* 17 7429
+ 66 17
* 114 7431
= 7432 239
= 1 6014
mulS 5 1
law 7435
refl 223
law 7437
subst 7434 223 7429 7436 7438
refl 7430
law 7440
subst 7433 7429 223 7439 7441
= 1 7432
* 114 323
+ 7426 239
= 7444 7445
* 129 8
+ 485 487
= 7447 7448
all 7449
spec 71 17 794
spec 7450 56 7451
spec 7446 5 7452
subst 7443 7430 7425 7453 7441
subst 7428 7430 7392 7442 7454
+ 1 254
= 7423 7456
refl 7421
law 7458
subst 7457 79 80 794 7459
subst 7424 7425 7392 7455 7460
mulS 66 1
law 7462
subst 7420 7421 7392 7461 7463
intro 7464
gen 7465
mp 7395 7418 7466
gen 7467
gen 7468
mp 84 7390 7469
intro 7470
* 4782 5
= 7472 1
* 1 18
* 5 4782
= 7475 1
+ 1464 61
+ 1214 1421
= 7478 1
+ 67 61
+ 150 1421
= 7481 2135
spec 63 1 794
spec 62 5 7483
refl 7480
law 7485
subst 7482 61 56 7484 7486
= 7478 6105
spec 62 17 7483
refl 7477
law 7490
subst 7488 1464 67 7489 7491
subst 7479 7480 74 7487 7492
* 5 115
+ 1214 56
= 7494 7495
spec 70 17 6114
spec 7496 5 7497
subst 7476 7477 74 7493 7498
* 4782 1
* 1 4782
= 7500 7501
spec 63 18 794
spec 7502 1 7503
subst 7473 7474 74 7499 7504
gen 7505
gen 7506
gen 7507
mp 78 7471 7508
intro 7509
* 17 6256
+ 66 222
= 7511 7512
imp 69 7513
all 7514
* 5 5298
+ 56 3385
= 7516 7517
ind 69
* 17 3828
= 7520 1
= 66 1
+ 56 0
+ 66 0
= 7524 323
refl 7523
law 7526
subst 7525 0 3385 7413 7527
= 1 7524
add0 56
law 7530
subst 7529 7523 56 7531 7527
subst 7522 7523 7517 7528 7532
= 7520 67
refl 7516
law 7535
subst 7534 5298 1 5302 7536
subst 7521 56 7517 7533 7537
mp 7518 7519 7538
* 114 6271
= 7540 1
* 17 9
* 114 6269
= 7543 1
+ 65 17
* 114 18
+ 7546 114
= 7547 1
+ 68 17
+ 254 150
+ 7550 114
= 7551 1
+ 67 17
+ 66 7553
+ 150 114
+ 254 7555
= 7556 554
mulS 17 1
law 7558
subst 5929 222 7553 7559 5931
refl 7554
law 7561
subst 7557 7553 222 7560 7562
+ 7550 1
+ 254 2135
= 7564 7565
+ 2456 1
+ 611 8
= 7567 7568
all 7569
spec 23 66 794
spec 7570 67 7571
spec 7566 17 7572
subst 7552 7554 7512 7563 7573
= 7547 4328
refl 7545
law 7576
subst 7575 65 68 794 7577
subst 7548 7549 7512 7574 7578
mulS 17 8
law 7580
subst 7544 7545 7512 7579 7581
= 7540 239
refl 7511
law 7584
subst 7583 6256 9 6274 7585
subst 7541 7542 7512 7582 7586
intro 7587
gen 7588
mp 7515 7539 7589
gen 7590
gen 7591
mp 72 7510 7592
intro 7593
* 195 5
= 223 7595
imp 62 7596
all 7597
= 7375 48
ind 62
= 3385 1
subst 5891 48 0 5890 5893
subst 7601 0 48 7602 7379
mp 7599 7600 7603
= 6014 1
= 7431 1
+ 61 5
* 6 17
= 1 7608
spec 59 1 794
spec 58 5 7610
refl 7595
law 7612
subst 7609 7595 7607 7611 7613
= 7431 42
refl 7429
law 7616
subst 7615 56 61 794 7617
subst 7606 7607 7595 7614 7618
subst 7605 7429 7595 7619 7436
intro 7620
gen 7621
mp 7598 7604 7622
gen 7623
mp 64 7594 7624
intro 7625
* 6 195
+ 223 195
= 7627 7628
imp 58 7629
all 7630
+ 7375 0
= 5547 7632
ind 58
= 5551 1
+ 3385 0
= 1 7636
add0 7375
law 7638
refl 7632
law 7640
subst 7637 7632 7375 7639 7641
subst 1787 7375 7632 7642 7406
subst 7635 0 7632 7643 5555
mp 7633 7634 7644
* 170 6
= 7646 1
+ 2751 170
= 7648 1
+ 57 6
+ 66 5
+ 7651 170
= 7652 1
+ 57 5
s 7654
+ 7651 17
s 7656
= 7657 1
+ 7429 1
s 7659
+ 7431 5
s 7661
= 7662 1
+ 7429 195
+ 7431 6
= 7665 6542
refl 7664
law 7667
subst 7666 7429 223 7439 7668
= 1 7665
addS 7429 1
law 7671
subst 7670 7664 7660 7672 7668
subst 7663 7664 7628 7669 7673
= 7657 195
+ 7651 1
+ 323 5
= 7676 7677
+ 2387 1
+ 554 5
= 7679 7680
all 7681
spec 29 56 794
spec 7682 1 7683
spec 7678 5 7684
refl 7655
law 7686
subst 7675 7654 7659 7685 7687
subst 7658 7660 7628 7674 7688
addS 57 5
law 7690
subst 7653 7655 7628 7689 7691
= 7648 6546
subst 7693 55 57 794 5682
subst 7649 7650 7628 7692 7694
mulS 6 1
law 7696
subst 7647 5680 7628 7695 7697
intro 7698
gen 7699
mp 7631 7645 7700
gen 7701
mp 60 7626 7702
intro 7703
= 6103 1
+ 7375 1
+ 3385 5
= 7707 1
= 7707 13
refl 7706
law 7710
subst 7709 7375 0 7379 7711
subst 7708 2 1 2396 7712
mulS 1 0
law 7714
subst 7705 7706 1 7713 7715
gen 7716
mp 54 7704 7717
intro 7718
* 0 195
= 7720 0
imp 49 7721
all 7722
* 0 0
= 7724 0
ind 49
mul0 0
law 7727
mp 7725 7726 7728
* 0 6
= 7730 1
+ 48 0
+ 2399 0
= 7733 1
add0 48
law 7735
subst 7734 48 0 794 7736
mulS 0 1
law 7738
subst 7731 7732 0 7737 7739
intro 7740
gen 7741
mp 7723 7729 7742
mp 50 7719 7743
intro 7744
= 115 25
imp 7746 5938
= 130 8
imp 7748 2475
all 7749
spec 40 17 794
spec 7750 5 7751
spec 7747 1 7752
= 137 1
= 4293 1
spec 14 5 5292
subst 7755 13 8 7756 794
subst 7754 42 8 7757 4331
mp 36 7753 7758
intro 7759
gen 7760
gen 7761
gen 7762
mp 47 7745 7763
intro 7764
+ 17 195
= 7766 6256
imp 7767 37
imp 38 7768
all 7769
= 3828 5298
imp 7771 106
ind 38
subst 7353 5298 1 5302 794
subst 627 3828 1 7774 6560
intro 7775
mp 7772 7773 7776
= 6623 9
inj 25 8
law 7779
+ 114 6
= 7781 1
subst 7782 6256 9 6274 794
= 1 7781
addS 17 1
law 7785
refl 7766
law 7787
subst 7784 7766 6623 7786 7788
subst 6626 7766 9 7783 7789
mp 7778 7780 7790
mp 36 794 7791
intro 7792
intro 7793
gen 7794
mp 7770 7777 7795
gen 7796
gen 7797
mp 41 7765 7798
intro 7799
+ 114 18
= 7801 1
+ 4782 5
= 7803 1
+ 4750 1
+ 4873 1
+ 17 115
= 7806 7807
spec 6753 17 6754
spec 7808 1 7809
= 7803 13
spec 4329 5 4330
refl 19
law 7813
subst 7811 18 4750 7812 7814
subst 7804 7805 31 7810 7815
= 1 7803
+ 4782 1
+ 114 25
= 7818 7819
= 4807 6193
all 7821
spec 23 17 794
spec 7822 5 7823
spec 7820 1 7824
subst 7817 19 20 7825 7814
subst 7802 19 31 7816 7826
gen 7827
gen 7828
gen 7829
mp 35 7800 7830
intro 7831
+ 17 13
+ 137 17
= 1 7834
spec 7822 1 7823
spec 6752 5 7836
refl 26
law 7838
subst 7835 26 7833 7837 7839
= 7801 115
refl 20
law 7842
subst 7841 8 13 4772 7843
subst 7802 7833 26 7840 7844
subst 7804 20 26 7845 7825
gen 7846
gen 7847
gen 7848
mp 30 7832 7849
intro 7850
+ 18 195
+ 17 6256
= 7852 7853
imp 21 7854
all 7855
+ 8 0
+ 5 5298
= 7857 7858
ind 21
+ 18 0
= 7861 1
= 18 25
= 1 3828
refl 5298
law 7865
subst 7864 5298 1 5302 7866
refl 8
law 7868
subst 7863 1 5298 7867 7869
add0 8
law 7871
subst 7862 8 7858 7870 7872
mp 7859 7860 7873
+ 4782 6
= 7875 1
s 19
s 7803
= 7878 1
s 20
s 7801
= 7881 1
+ 17 9
+ 114 6269
= 7884 115
refl 7883
law 7886
subst 7885 9 6256 6277 7887
= 1 7884
addS 17 8
law 7890
subst 7889 7883 7880 7891 7887
subst 7882 7883 7853 7888 7892
= 7878 195
refl 7877
law 7895
subst 7894 19 20 794 7896
subst 7879 7880 7853 7893 7897
addS 18 1
law 7899
subst 7876 7877 7853 7898 7900
intro 7901
gen 7902
mp 7856 7874 7903
gen 7904
gen 7905
mp 24 7851 7906
intro 7907
+ 195 5
= 6256 7909
imp 14 7910
all 7911
= 5298 2
ind 14
= 1 4808
refl 2
law 7916
subst 7915 2 1 2396 7917
subst 7351 1 2 7918 5302
mp 7913 7914 7919
s 13
+ 6 17
= 1 7922
spec 11 1 794
spec 10 5 7924
refl 7909
law 7926
subst 7923 7909 7921 7925 7927
= 6269 195
refl 9
law 7930
subst 7929 8 13 794 7931
subst 6270 7921 7909 7928 7932
subst 6554 9 7909 7933 6274
intro 7934
gen 7935
mp 7912 7920 7936
gen 7937
mp 16 7908 7938
intro 7939
+ 6 195
s 6256
= 7941 7942
imp 10 7943
all 7944
+ 195 0
= 7946 5299
ind 10
+ 6 0
= 7949 1
subst 6495 1 5298 7867 6517
add0 195
law 7952
subst 7950 195 5299 7951 7953
mp 7947 7948 7954
+ 170 6
= 7956 1
s 7
s 6555
= 7959 1
s 9
s 6269
= 7962 195
refl 7961
law 7964
subst 7963 9 6256 6277 7965
= 7959 195
refl 7958
law 7968
subst 7967 7 9 794 7969
subst 7960 7961 7942 7966 7970
addS 6 1
law 7972
subst 7957 7958 7942 7971 7973
intro 7974
gen 7975
mp 7945 7955 7976
gen 7977
mp 12 7940 7978
intro 7979
+ 0 195
= 7981 195
imp 3 7982
all 7983
+ 0 0
= 7985 0
ind 3
add0 0
law 7988
mp 7986 7987 7989
+ 0 6
= 7991 1
s 2
s 4808
= 7994 195
refl 7993
law 7996
subst 7995 2 1 794 7997
addS 0 1
law 7999
subst 7992 7993 195 7998 8000
intro 8001
gen 8002
mp 7984 7990 8003
mp 4 7980 8004"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 3 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((n4 = n3) → False) → (n4 = (n0 * n3))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (n0 * n1))) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (((n4 = n3) → False) → (n4 = (n0 * n3))))))))))) :=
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
