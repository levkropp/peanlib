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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
= 10 0
imp 15 5
all 16
imp 17 5
v n4
= 10 19
imp 20 5
all 21
imp 22 5
imp 14 18
imp 23 24
all 25
imp 26 5
imp 18 27
imp 28 5
imp 29 5
imp 14 30
imp 31 5
imp 32 5
all 33
imp 34 5
imp 8 35
all 36
all 37
all 38"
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
imp 218 86
all 219
imp 220 86
imp 221 193
all 222
= 56 17
imp 224 86
all 225
imp 226 86
imp 227 227
imp 94 228
all 229
imp 230 86
imp 89 231
imp 232 86
imp 233 86
imp 94 234
imp 235 86
all 236
+ 51 1
= 238 5
imp 239 86
all 240
imp 241 86
imp 242 199
all 243
= 238 6
imp 245 86
all 246
imp 247 86
all 248
s 114
= 7 250
imp 251 86
all 252
imp 253 86
* 250 1
+ 255 5
= 256 17
imp 257 86
all 258
imp 259 86
imp 260 86
imp 254 261
imp 262 86
imp 263 86
all 264
imp 265 86
all 266
all 267
= 7 114
imp 269 86
all 270
imp 271 86
+ 66 1
= 273 114
imp 274 86
imp 272 275
imp 276 86
imp 277 86
all 278
imp 279 86
imp 280 86
all 281
imp 282 86
imp 242 283
all 284
all 285
= 17 0
= 1 114
imp 287 288
= 238 114
imp 290 86
all 291
imp 292 86
* 114 1
+ 294 5
= 295 129
imp 296 86
all 297
imp 298 86
imp 299 86
imp 272 300
imp 301 86
imp 293 302
imp 303 86
imp 289 304
imp 305 86
imp 277 306
all 307
all 308
all 309
all 310
= 5 0
= 1 17
imp 312 313
= 238 17
imp 315 86
all 316
imp 317 86
= 7 17
imp 319 86
all 320
imp 321 86
+ 67 5
= 323 114
imp 324 86
all 325
imp 326 86
imp 327 86
imp 322 328
imp 329 86
imp 318 330
imp 331 86
imp 314 332
imp 333 86
imp 334 86
all 335
imp 336 86
all 337
all 338
imp 175 110
all 340
all 341
= 56 114
imp 343 86
all 344
imp 345 86
= 56 129
imp 347 86
all 348
imp 349 86
imp 346 227
imp 350 351
all 352
imp 353 86
imp 227 354
imp 355 86
imp 356 86
imp 346 357
imp 358 86
imp 350 227
imp 346 360
all 361
imp 362 86
imp 346 363
imp 364 86
imp 365 86
imp 227 366
imp 367 86
imp 359 368
all 369
all 370
all 371
= 294 17
imp 373 86
all 374
imp 375 86
= 294 18
imp 377 86
all 378
imp 379 86
= 294 5
imp 381 86
all 382
imp 383 86
imp 380 384
imp 376 385
all 386
all 387
all 388
imp 380 376
imp 384 390
all 391
all 392
all 393
+ 17 150
+ 0 294
= 395 396
imp 397 86
all 398
imp 399 86
imp 400 86
all 401
imp 402 86
= 67 5
imp 404 86
all 405
imp 406 86
imp 403 407
all 408
all 409
v n5
* 411 5
+ 129 412
* 411 1
+ 114 414
= 413 415
imp 416 86
all 417
imp 418 86
imp 419 86
all 420
imp 421 86
+ 114 412
+ 17 414
= 423 424
imp 425 86
all 426
imp 427 86
imp 428 86
all 429
imp 430 86
= 413 424
imp 432 86
all 433
imp 434 86
imp 435 86
all 436
imp 437 86
imp 431 438
imp 422 439
all 440
all 441
all 442
all 443
* 129 5
+ 114 445
* 129 1
+ 17 447
= 446 448
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
+ 17 445
+ 114 447
= 456 457
imp 458 86
all 459
imp 460 86
imp 461 86
all 462
imp 463 86
imp 455 464
all 465
all 466
all 467
= 447 114
imp 469 86
all 470
imp 471 86
imp 455 431
imp 472 473
all 474
all 475
all 476
all 477
imp 407 403
all 479
all 480
= 56 411
imp 482 86
all 483
imp 484 86
imp 485 227
imp 350 486
all 487
imp 488 86
imp 350 489
imp 490 86
imp 491 86
imp 346 492
imp 493 86
imp 346 486
all 495
imp 496 86
imp 350 497
imp 498 86
imp 499 86
imp 227 500
imp 501 86
imp 494 502
imp 422 503
all 504
all 505
all 506
all 507
imp 287 312
= 7 129
imp 510 86
all 511
imp 512 86
* 114 17
+ 514 1
= 515 129
imp 516 86
imp 513 517
imp 518 86
imp 519 86
all 520
imp 521 86
imp 293 522
imp 523 86
imp 509 524
imp 525 86
imp 277 526
all 527
all 528
all 529
all 530
imp 312 193
imp 318 280
imp 533 86
imp 532 534
imp 535 86
imp 536 86
all 537
imp 538 86
all 539
all 540
imp 202 322
all 542
all 543
s 129
+ 545 1
s 411
= 546 547
imp 548 86
all 549
imp 550 86
* 545 5
+ 552 114
= 553 411
* 545 1
+ 555 17
= 556 411
imp 557 206
imp 554 558
imp 551 559
all 560
all 561
all 562
all 563
all 564
all 565
+ 250 1
= 567 411
imp 568 86
all 569
imp 570 86
* 129 114
+ 572 17
= 573 411
imp 574 86
imp 571 575
imp 576 86
= 7 411
imp 578 86
all 579
imp 580 86
+ 445 1
= 582 411
imp 583 86
imp 581 584
imp 585 86
= 114 5
= 17 1
imp 588 86
imp 587 589
imp 590 86
imp 586 591
imp 577 592
all 593
all 594
all 595
all 596
all 597
all 598
imp 306 277
imp 526 600
imp 293 601
all 602
all 603
all 604
all 605
imp 306 274
imp 526 607
all 608
all 609
all 610
all 611
+ 129 294
= 395 613
imp 614 86
all 615
imp 616 86
imp 617 86
all 618
imp 619 86
imp 334 620
all 621
all 622
all 623
= 114 0
= 5 17
imp 625 626
= 238 129
imp 628 86
all 629
imp 630 86
= 171 129
imp 632 86
all 633
imp 634 86
+ 447 17
= 636 114
imp 637 86
all 638
imp 639 86
imp 640 86
imp 635 641
imp 642 86
imp 631 643
imp 644 86
imp 627 645
imp 646 86
imp 485 360
all 648
imp 649 86
imp 346 650
imp 651 86
imp 652 86
imp 350 653
imp 654 86
imp 502 655
imp 647 656
all 657
all 658
all 659
all 660
= 25 114
imp 662 86
all 663
imp 664 86
imp 359 86
all 666
imp 667 86
imp 665 668
all 669
all 670
= 25 250
imp 672 86
all 673
imp 674 86
imp 675 668
all 676
all 677
imp 671 678
all 679
= 25 0
imp 681 86
all 682
imp 683 86
imp 684 668
all 685
all 686
ind 671
imp 346 228
all 689
imp 690 86
imp 89 691
imp 692 86
imp 693 86
imp 227 694
imp 695 86
hyp
spec 666 1 697
= 67 17
imp 699 86
all 700
imp 701 86
imp 346 346
imp 227 703
all 704
imp 705 86
imp 702 706
imp 707 86
imp 708 86
imp 407 709
imp 710 86
spec 222 5 697
mp 684 712 697
refl 5
law 714
subst 313 5 0 713 715
spec 236 1 697
subst 711 0 5 716 717
mp 696 698 718
intro 719
intro 720
gen 721
gen 722
mp 687 688 723
imp 312 86
= 1 5
imp 287 726
= 295 17
imp 728 86
all 729
imp 730 86
imp 731 86
imp 272 732
imp 733 86
imp 293 734
imp 735 86
imp 727 736
imp 737 86
imp 738 86
all 739
spec 338 1 697
spec 337 5 741
imp 655 86
all 743
imp 744 86
imp 502 86
all 746
= 8 129
imp 748 86
all 749
imp 750 86
= 25 411
imp 752 86
all 753
imp 754 86
imp 755 668
v n6
= 25 757
imp 758 86
all 759
imp 760 86
imp 761 668
all 762
spec 763 1 697
spec 756 17 764
= 7 545
imp 766 86
all 767
imp 768 86
spec 341 1 697
spec 340 114 770
= 115 545
imp 772 86
all 773
imp 774 86
= 130 5
imp 776 86
all 777
imp 778 86
imp 779 188
imp 635 780
= 567 17
imp 782 86
all 783
imp 784 86
= 567 5
imp 786 86
all 787
imp 788 86
imp 110 789
imp 785 790
all 791
spec 127 195 697
spec 792 17 793
spec 781 250 794
mp 735 697 697
intro 796
intro 797
mp 737 697 798
intro 799
dne 800
= 0 17
imp 802 86
= 2 114
imp 804 86
all 805
imp 806 86
= 0 1
imp 808 86
imp 809 242
imp 104 810
spec 212 0 697
spec 811 17 812
spec 104 17 697
mp 807 813 814
refl 0
law 816
subst 193 0 17 697 817
mp 287 697 818
intro 819
mp 803 815 820
mp 293 801 821
mp 272 697 697
intro 823
intro 824
mp 733 822 825
intro 826
dne 827
mp 272 795 828
mp 775 829 697
mp 769 771 830
mp 751 765 831
= 56 757
imp 833 86
all 834
imp 835 86
imp 836 486
all 837
imp 838 86
imp 350 839
imp 840 86
imp 841 86
imp 485 842
imp 843 86
imp 844 86
all 845
imp 846 86
spec 845 1 697
= 129 0
= 17 114
imp 849 850
= 238 411
imp 852 86
all 853
imp 854 86
+ 414 114
= 856 129
imp 857 86
all 858
imp 859 86
imp 860 86
imp 571 861
imp 862 86
imp 855 863
imp 864 86
imp 851 865
imp 866 86
imp 836 227
imp 350 868
all 869
imp 870 86
imp 485 871
imp 872 86
imp 873 86
imp 346 874
imp 875 86
imp 876 844
imp 867 877
= 411 0
= 5 129
imp 879 880
= 238 757
imp 882 86
all 883
imp 884 86
= 171 757
imp 886 86
all 887
imp 888 86
* 757 1
+ 890 17
= 891 411
imp 892 86
all 893
imp 894 86
imp 895 86
imp 889 896
imp 897 86
imp 885 898
imp 899 86
imp 881 900
imp 901 86
v n7
= 56 903
imp 904 86
all 905
imp 906 86
imp 907 227
imp 346 908
all 909
imp 910 86
imp 836 911
imp 912 86
imp 913 86
imp 227 914
imp 915 86
imp 907 868
all 917
imp 918 86
imp 485 919
imp 920 86
imp 921 86
imp 836 922
imp 923 86
imp 916 924
imp 902 925
all 926
= 757 0
imp 928 626
= 238 903
imp 930 86
all 931
imp 932 86
= 171 903
imp 934 86
all 935
imp 936 86
* 903 1
+ 938 17
= 939 114
imp 940 86
all 941
imp 942 86
imp 943 86
imp 937 944
imp 945 86
imp 933 946
imp 947 86
imp 929 948
imp 949 86
v n8
= 56 951
imp 952 86
all 953
imp 954 86
imp 955 227
imp 346 956
all 957
imp 958 86
imp 907 959
imp 960 86
imp 961 86
imp 227 962
imp 963 86
imp 955 360
all 965
imp 966 86
imp 346 967
imp 968 86
imp 969 86
imp 907 970
imp 971 86
imp 964 972
imp 950 973
all 974
all 975
spec 660 114 697
spec 976 17 977
spec 927 5 978
spec 878 1 979
mp 647 980 697
mp 502 981 697
mp 655 848 982
intro 983
mp 847 697 984
intro 985
gen 986
mp 747 832 987
intro 988
dne 989
mp 745 697 990
intro 991
gen 992
mp 740 742 993
intro 994
dne 995
mp 668 697 996
intro 997
subst 313 5 0 697 715
subst 711 0 5 999 717
mp 696 698 1000
intro 1001
mp 668 697 1002
intro 1003
mp 725 998 1004
intro 1005
dne 1006
intro 1007
gen 1008
gen 1009
intro 1010
gen 1011
mp 680 724 1012
intro 1013
imp 485 868
all 1015
imp 1016 86
imp 485 1017
imp 1018 86
imp 1019 86
imp 350 1020
imp 1021 86
imp 1022 844
imp 836 351
all 1024
imp 1025 86
imp 227 1026
imp 1027 86
imp 1028 86
imp 485 1029
imp 1030 86
imp 346 868
all 1032
imp 1033 86
imp 485 1034
imp 1035 86
imp 1036 86
imp 227 1037
imp 1038 86
imp 1031 1039
all 1040
spec 371 17 697
spec 1041 114 1042
spec 1023 1 1043
+ 129 414
= 423 1045
imp 1046 86
all 1047
imp 1048 86
imp 1049 86
all 1050
imp 1051 86
* 757 5
+ 129 1053
+ 411 890
= 1054 1055
imp 1056 86
all 1057
imp 1058 86
imp 1059 86
all 1060
imp 1061 86
imp 876 1022
imp 1062 1063
* 903 5
+ 411 1065
+ 114 938
= 1066 1067
imp 1068 86
all 1069
imp 1070 86
imp 1071 86
all 1072
imp 1073 86
imp 485 908
all 1075
imp 1076 86
imp 836 1077
imp 1078 86
imp 1079 86
imp 350 1080
imp 1081 86
imp 1082 916
imp 1074 1083
all 1084
* 951 5
+ 129 1086
* 951 1
+ 114 1088
= 1087 1089
imp 1090 86
all 1091
imp 1092 86
imp 1093 86
all 1094
imp 1095 86
imp 350 956
all 1097
imp 1098 86
imp 907 1099
imp 1100 86
imp 1101 86
imp 346 1102
imp 1103 86
imp 1104 964
imp 1096 1105
all 1106
all 1107
spec 507 114 697
spec 1108 5 1109
spec 1085 17 1110
spec 1064 1 1111
imp 849 288
+ 414 5
= 1114 129
imp 1115 86
all 1116
imp 1117 86
imp 1118 86
imp 581 1119
imp 1120 86
imp 855 1121
imp 1122 86
imp 1113 1123
imp 1124 86
+ 17 1053
= 1126 1055
imp 1127 86
all 1128
imp 1129 86
imp 1130 86
all 1131
imp 1132 86
imp 1125 1133
= 1 129
imp 312 1135
= 323 411
imp 1137 86
all 1138
imp 1139 86
imp 1140 86
imp 322 1141
imp 1142 86
imp 318 1143
imp 1144 86
imp 1136 1145
imp 1146 86
+ 757 294
= 395 1148
imp 1149 86
all 1150
imp 1151 86
imp 1152 86
all 1153
imp 1154 86
imp 1147 1155
all 1156
spec 623 17 697
spec 1157 114 1158
spec 1134 5 1159
mp 647 1160 697
mp 1052 1112 1161
mp 502 1162 697
mp 494 1044 1163
intro 1164
intro 1165
gen 1166
gen 1167
gen 1168
gen 1169
mp 661 1014 1170
intro 1171
imp 287 193
+ 150 1
= 1174 129
imp 1175 86
imp 513 1176
imp 1177 86
imp 1178 86
all 1179
imp 1180 86
imp 293 1181
imp 1182 86
imp 1173 1183
imp 1184 86
imp 1185 86
all 1186
= 273 411
imp 1188 86
imp 272 1189
imp 1190 86
imp 1191 86
all 1192
imp 1193 86
imp 318 1194
imp 1195 86
imp 532 1196
imp 1197 86
imp 1198 86
all 1199
imp 1200 86
spec 540 17 697
spec 1201 5 1202
+ 411 447
= 446 1204
imp 1205 86
all 1206
imp 1207 86
imp 1208 86
all 1209
imp 1210 86
spec 1209 1 697
+ 5 67
* 17 0
+ 114 1214
= 1213 1215
spec 615 0 697
= 395 1
+ 150 17
= 1219 1
* 114 0
+ 129 1221
= 1 1222
= 1222 1
+ 114 0
add0 114
law 1226
= 1222 130
mul0 17
law 1229
refl 1215
law 1231
subst 1228 1214 0 1230 1232
subst 1224 1225 114 1227 1233
subst 1223 1215 114 1234 1232
= 5 114
imp 287 1236
= 171 114
imp 1238 86
all 1239
imp 1240 86
+ 294 17
= 1242 129
imp 1243 86
all 1244
imp 1245 86
imp 1246 86
imp 1241 1247
imp 1248 86
imp 293 1249
imp 1250 86
imp 1237 1251
imp 1252 86
imp 625 312
= 149 411
imp 1255 86
imp 581 1256
imp 1257 86
imp 1258 86
all 1259
imp 1260 86
imp 631 1261
imp 1262 86
imp 1254 1263
imp 1264 86
imp 625 1135
+ 447 5
= 1267 411
imp 1268 86
all 1269
imp 1270 86
imp 1271 86
imp 513 1272
imp 1273 86
imp 631 1274
imp 1275 86
imp 1266 1276
imp 1277 86
imp 1278 1175
imp 1265 1279
imp 849 312
= 7 757
imp 1282 86
all 1283
imp 1284 86
* 411 17
+ 1286 1
= 1287 757
imp 1288 86
imp 1285 1289
imp 1290 86
imp 1291 86
all 1292
imp 1293 86
imp 855 1294
imp 1295 86
imp 1281 1296
imp 1297 86
= 1 411
imp 849 1299
= 1114 757
imp 1301 86
all 1302
imp 1303 86
imp 1304 86
imp 581 1305
imp 1306 86
imp 855 1307
imp 1308 86
imp 1300 1309
imp 1310 86
imp 1311 583
imp 1298 1312
all 1313
= 515 903
imp 1315 86
imp 513 1316
imp 1317 86
imp 1318 86
all 1319
imp 1320 86
imp 293 1321
imp 1322 86
imp 509 1323
imp 1324 86
= 1 757
imp 287 1326
= 295 903
imp 1328 86
all 1329
imp 1330 86
imp 1331 86
imp 272 1332
imp 1333 86
imp 293 1334
imp 1335 86
imp 1327 1336
imp 1337 86
= 273 757
imp 1338 1339
imp 1325 1340
all 1341
all 1342
spec 611 114 697
spec 1343 17 1344
spec 1314 1 1345
spec 1280 5 1346
mp 1185 1347 697
mp 1253 1348 697
subst 1220 114 1215 1235 1349
* 1 17
+ 1351 5
= 1 1219
= 1219 42
* 1 114
= 294 1355
spec 63 17 697
spec 1356 1 1357
refl 323
law 1359
subst 1354 67 1351 1358 1360
subst 1353 323 1352 1361 1360
+ 5 1351
= 25 42
spec 15 5 697
spec 1364 1351 1365
= 395 25
refl 1213
law 1368
subst 1367 67 1351 1358 1369
subst 1218 1363 1352 1366 1370
subst 1218 1352 323 1362 1371
subst 1218 323 1215 1350 1372
mp 1216 1217 1373
intro 1374
mp 617 1212 1375
intro 1376
mp 1211 697 1377
intro 1378
gen 1379
mp 1187 1203 1380
intro 1381
dne 1382
intro 1383
gen 1384
gen 1385
gen 1386
mp 624 1172 1387
intro 1388
imp 287 86
imp 625 287
+ 572 1
= 1392 411
imp 1393 86
imp 581 1394
imp 1395 86
imp 1396 86
all 1397
imp 1398 86
imp 631 1399
imp 1400 86
imp 1391 1401
imp 1402 86
imp 1278 519
imp 1403 1404
imp 631 1405
imp 1311 586
imp 1298 1407
imp 855 1408
all 1409
imp 1339 86
imp 272 1411
imp 1412 86
imp 1338 1413
imp 1325 1414
imp 293 1415
all 1416
all 1417
spec 605 114 697
spec 1418 17 1419
spec 1410 5 1420
spec 1406 1 1421
mp 293 1422 821
mp 526 1423 697
mp 306 1424 697
mp 274 697 697
intro 1426
intro 1427
mp 276 1425 1428
intro 1429
dne 1430
mp 274 697 1431
intro 1432
+ 514 5
= 1434 1
mp 289 697 697
intro 1436
intro 1437
mp 305 697 1438
intro 1439
dne 1440
mp 287 1441 697
spec 3 1 697
= 1434 13
= 514 1
* 0 5
spec 49 5 697
= 514 1351
refl 66
law 1449
subst 1448 17 0 697 1450
subst 1445 1446 0 1447 1451
refl 273
law 1453
subst 1444 66 0 1452 1454
subst 1435 2 1 1443 1455
subst 1435 1 114 1442 1456
mp 274 697 1457
intro 1458
mp 1390 1433 1459
intro 1460
dne 1461
intro 1462
intro 1463
gen 1464
gen 1465
gen 1466
gen 1467
mp 612 1389 1468
intro 1469
mp 523 697 697
intro 1471
intro 1472
mp 525 697 1473
intro 1474
dne 1475
mp 293 1476 697
= 1434 129
imp 1478 86
imp 635 1479
imp 1480 86
= 636 411
imp 1482 86
all 1483
imp 1484 86
imp 1485 86
imp 635 1486
imp 1487 86
imp 571 1483
imp 1489 86
* 411 129
+ 1491 1
= 1492 757
imp 1493 86
imp 1285 1494
imp 1495 86
= 114 1
imp 626 86
imp 1497 1498
= 171 411
imp 1500 86
all 1501
imp 1502 86
+ 572 5
= 1504 411
imp 1505 86
imp 1503 1506
imp 1507 86
= 567 757
imp 1509 86
all 1510
imp 1511 86
+ 1491 17
= 1513 757
imp 1514 86
imp 1512 1515
imp 1516 86
+ 412 1
= 1518 757
imp 1519 86
imp 1285 1520
imp 1521 86
= 129 5
imp 1523 589
imp 1524 86
imp 1522 1525
imp 1517 1526
= 546 903
imp 1528 86
all 1529
imp 1530 86
* 757 411
+ 1532 114
= 1533 903
imp 1534 86
imp 1531 1535
imp 1536 86
= 7 903
imp 1538 86
all 1539
imp 1540 86
+ 1053 1
= 1542 903
imp 1543 86
imp 1541 1544
imp 1545 86
= 411 5
imp 1497 86
imp 1547 1548
imp 1549 86
imp 1546 1550
imp 1537 1551
all 1552
= 567 951
imp 1554 86
all 1555
imp 1556 86
* 903 757
+ 1558 17
= 1559 951
imp 1560 86
imp 1557 1561
imp 1562 86
= 7 951
imp 1564 86
all 1565
imp 1566 86
+ 1065 1
= 1568 951
imp 1569 86
imp 1567 1570
imp 1571 86
= 757 5
imp 1573 589
imp 1574 86
imp 1572 1575
imp 1563 1576
all 1577
all 1578
v n9
= 567 1580
imp 1581 86
all 1582
imp 1583 86
* 951 114
+ 1585 17
= 1586 1580
imp 1587 86
imp 1584 1588
imp 1589 86
= 7 1580
imp 1591 86
all 1592
imp 1593 86
+ 1086 1
= 1595 1580
imp 1596 86
imp 1594 1597
imp 1598 86
imp 1599 591
imp 1590 1600
all 1601
all 1602
all 1603
v n10
= 573 1605
imp 1606 86
imp 571 1607
imp 1608 86
= 582 1605
imp 1610 86
imp 581 1611
imp 1612 86
imp 1613 591
imp 1609 1614
all 1615
all 1616
all 1617
all 1618
spec 598 411 697
spec 1619 129 1620
spec 1604 114 1621
spec 1579 5 1622
spec 1553 1 1623
spec 1527 17 1624
mp 1508 1625 697
mp 1490 1626 697
mp 626 697 697
intro 1628
intro 1629
mp 1499 1627 1630
intro 1631
dne 1632
subst 1496 5 17 1633 697
intro 1634
mp 571 697 697
mp 1482 1636 697
intro 1637
mp 1490 1635 1638
mp 577 697 1639
intro 1640
gen 1641
mp 1484 697 1642
intro 1643
dne 1644
intro 1645
mp 1485 697 697
intro 1647
intro 1648
mp 1487 697 1649
intro 1650
dne 1651
mp 1485 1646 1652
intro 1653
mp 635 697 697
intro 1655
intro 1656
mp 1487 697 1657
intro 1658
dne 1659
mp 635 1654 1660
intro 1661
imp 625 880
imp 631 1488
imp 1664 86
imp 1663 1665
mp 1664 697 697
intro 1667
intro 1668
mp 1666 697 1669
intro 1670
dne 1671
mp 631 1672 697
mp 1488 1662 1673
intro 1674
mp 516 697 697
intro 1676
intro 1677
mp 518 697 1678
intro 1679
dne 1680
mp 516 1675 1681
intro 1682
mp 513 697 697
intro 1684
intro 1685
mp 518 697 1686
intro 1687
dne 1688
mp 513 1683 1689
intro 1690
mp 519 1691 697
mp 1481 697 1692
intro 1693
gen 1694
mp 521 1477 1695
intro 1696
dne 1697
intro 1698
intro 1699
intro 1700
gen 1701
gen 1702
gen 1703
gen 1704
mp 606 1470 1705
intro 1706
= 411 195
imp 1708 86
all 1709
spec 243 129 697
= 238 250
imp 1712 86
all 1713
imp 1714 86
= 238 545
imp 1716 86
all 1717
imp 1718 86
= 546 5
imp 1720 86
all 1721
imp 1722 86
imp 1723 242
imp 1719 1724
imp 110 242
imp 318 1726
all 1727
spec 127 51 697
spec 1728 170 1729
spec 1725 129 1730
imp 104 248
spec 177 0 697
spec 1732 17 1733
mp 807 1734 814
mp 1715 1731 1735
intro 1636
intro 1737
mp 576 697 1738
intro 1739
dne 1740
mp 571 1736 1741
mp 855 1711 1742
= 129 17
imp 587 86
imp 1744 1745
imp 1746 86
= 546 6
imp 1748 86
all 1749
imp 1750 86
* 195 129
+ 1752 114
= 1753 757
imp 1754 86
imp 1751 1755
imp 1756 86
* 195 17
+ 1758 5
= 1759 757
imp 1760 86
imp 175 1761
imp 1762 86
= 115 411
imp 1764 86
all 1765
imp 1766 86
+ 411 1
= 1768 114
imp 1769 86
all 1770
imp 1771 86
+ 757 1
= 1773 5
imp 1774 86
all 1775
imp 1776 86
= 8 757
imp 1778 86
all 1779
imp 1780 86
= 411 1
imp 1781 1782
imp 1777 1783
spec 216 129 697
spec 1784 17 1785
= 567 170
imp 1787 86
all 1788
imp 1789 86
* 6 114
+ 1791 17
= 1792 903
+ 55 129
= 1794 903
imp 1795 751
imp 1793 1796
imp 1790 1797
= 546 250
imp 1799 86
all 1800
imp 1801 86
* 170 5
+ 1803 114
= 1804 951
* 170 1
+ 1806 411
= 1807 951
imp 1808 206
imp 1805 1809
imp 1802 1810
all 1811
+ 547 1
= 1813 545
imp 1814 86
all 1815
imp 1816 86
* 250 5
+ 1818 129
= 1819 1580
+ 255 17
= 1821 1580
imp 1822 206
imp 1820 1823
imp 1817 1824
all 1825
all 1826
= 553 1605
= 556 1605
imp 1829 206
imp 1828 1830
imp 551 1831
all 1832
all 1833
all 1834
v n11
= 553 1836
= 556 1836
imp 1838 206
imp 1837 1839
imp 551 1840
all 1841
all 1842
all 1843
all 1844
spec 565 757 697
spec 1845 1 1846
spec 1835 5 1847
spec 1827 114 1848
spec 1812 17 1849
spec 1798 129 1850
mp 175 1851 697
mp 1760 1852 697
mp 1754 1853 697
mp 1772 1786 1854
= 1813 170
imp 1856 86
all 1857
imp 1858 86
* 6 411
+ 1860 129
= 1861 903
+ 55 17
= 1863 903
imp 1864 1781
imp 1862 1865
imp 1859 1866
s 757
+ 1868 1
= 1869 250
imp 1870 86
all 1871
imp 1872 86
+ 1803 411
= 1874 951
+ 1806 114
= 1876 951
imp 1877 206
imp 1875 1878
imp 1873 1879
all 1880
s 903
+ 1882 1
= 1883 545
imp 1884 86
all 1885
imp 1886 86
+ 1818 757
= 1888 1580
imp 1889 1823
imp 1887 1890
all 1891
all 1892
spec 1835 114 1847
spec 1893 5 1894
spec 1881 129 1895
spec 1867 17 1896
mp 1751 1897 697
mp 1754 1898 697
mp 1760 1899 697
mp 1767 1855 1900
mp 1744 697 1901
+ 1752 5
= 1753 1903
+ 1 129
= 1905 42
imp 1906 1744
+ 1 411
= 1908 13
imp 1909 1547
all 1910
spec 46 114 697
spec 1911 5 1912
spec 1907 1752 1913
= 1861 1
= 903 1
= 1792 1863
refl 129
law 1918
subst 1299 129 17 1901 1919
refl 1759
law 1921
subst 1917 17 129 1920 1922
= 1 1792
subst 1924 1759 757 697 1922
subst 1916 1759 1903 1923 1925
subst 1915 757 1903 1926 697
mp 1904 1914 1927
mp 587 1902 1928
intro 1929
intro 1930
mp 1760 697 697
intro 1932
intro 1933
mp 1762 697 1934
intro 1935
dne 1936
mp 1760 1931 1937
intro 1938
mp 175 697 697
intro 1940
intro 1941
mp 1762 697 1942
intro 1943
dne 1944
mp 175 1939 1945
intro 1946
+ 1355 17
= 1948 903
imp 1949 86
imp 789 1950
imp 1951 86
subst 1952 411 195 697 697
mp 1763 1947 1953
intro 1954
mp 1754 697 697
intro 1956
intro 1957
mp 1756 697 1958
intro 1959
dne 1960
mp 1754 1955 1961
intro 1962
mp 1751 697 697
intro 1964
intro 1965
mp 1756 697 1966
intro 1967
dne 1968
mp 1751 1963 1969
intro 1970
= 1813 5
imp 1972 86
all 1973
imp 1974 86
* 1 411
+ 1976 129
= 1977 903
imp 1978 86
imp 1975 1979
imp 1980 86
subst 1981 411 195 697 697
mp 1757 1971 1982
mp 1747 697 1983
intro 1984
gen 1985
mp 1710 1743 1986
intro 1987
dne 1988
intro 1989
intro 1990
gen 1991
gen 1992
gen 1993
gen 1994
gen 1995
gen 1996
mp 599 1707 1997
intro 1998
* 547 17
+ 2000 129
s 2001
+ 2002 1
= 2003 2001
imp 2004 86
all 2005
imp 2006 86
spec 183 553 697
* 547 5
+ 2009 114
+ 2010 1
= 2011 2001
imp 2012 86
all 2013
imp 2014 86
= 2003 2010
imp 2016 86
all 2017
imp 2018 86
* 1868 114
+ 2020 411
s 2021
+ 2022 1
* 1868 17
+ 2024 129
= 2023 2025
imp 2026 86
all 2027
imp 2028 86
+ 2025 1
= 2030 5
imp 2031 86
all 2032
imp 2033 86
= 2023 5
imp 2035 86
all 2036
imp 2037 86
imp 2034 2038
imp 2029 2039
* 1882 129
+ 2041 757
s 2042
+ 2043 1
= 2044 17
imp 2045 86
all 2046
imp 2047 86
= 2044 5
imp 2049 86
all 2050
imp 2051 86
imp 110 2052
imp 2048 2053
all 2054
s 553
spec 127 2056 697
spec 2055 556 2057
spec 2040 553 2058
+ 2000 547
+ 2060 1
= 2061 2010
imp 2062 86
all 2063
imp 2064 86
= 2003 2060
imp 2066 86
all 2067
imp 2068 86
+ 2020 1868
= 2023 2070
imp 2071 86
all 2072
imp 2073 86
+ 2070 1
= 2075 5
imp 2076 86
all 2077
imp 2078 86
imp 2079 2038
imp 2074 2080
+ 552 545
spec 2055 2082 2057
spec 2081 556 2083
+ 2000 545
+ 2085 1
= 2086 2060
imp 2087 86
all 2088
imp 2089 86
= 2003 2085
imp 2091 86
all 2092
imp 2093 86
+ 2020 547
= 2023 2095
imp 2096 86
all 2097
imp 2098 86
+ 2095 1
= 2100 5
imp 2101 86
all 2102
imp 2103 86
imp 2104 2038
imp 2099 2105
+ 552 250
spec 2055 2107 2057
spec 2106 2082 2108
= 2056 2107
= 2002 1
imp 2111 2038
spec 112 2056 697
spec 2112 2107 2113
= 1 2085
addS 552 114
law 2116
refl 2107
law 2118
subst 2115 2107 2056 2117 2119
mp 2110 2114 2120
mp 2094 2109 2121
+ 2000 1
= 2123 2000
imp 2124 86
all 2125
imp 2126 86
+ 2020 1
= 2128 2020
imp 2129 86
all 2130
imp 2131 86
+ 2020 5
= 2100 2133
imp 2134 86
all 2135
imp 2136 86
imp 1975 2137
imp 2132 2138
+ 2041 1
= 2140 2041
imp 2141 86
all 2142
imp 2143 86
+ 2041 17
+ 2145 1
+ 2041 5
= 2146 2147
imp 2148 86
all 2149
imp 2150 86
imp 110 2151
imp 2144 2152
all 2153
s 951
* 2155 411
+ 2156 1
= 2157 114
imp 2158 86
all 2159
imp 2160 86
+ 2156 17
+ 2162 1
= 2163 137
imp 2164 86
all 2165
imp 2166 86
imp 110 2167
imp 2161 2168
all 2169
all 2170
spec 146 552 697
spec 2171 552 2172
spec 2154 250 2173
spec 2139 545 2174
spec 99 552 697
mp 2127 2175 2176
mp 551 2177 697
mp 2090 2122 2178
mp 2069 2084 2179
+ 2009 1
= 2181 2010
imp 2182 86
all 2183
imp 2184 86
= 2061 2009
imp 2186 86
all 2187
imp 2188 86
= 2075 2024
imp 2190 86
all 2191
imp 2192 86
+ 2024 1
= 2194 5
imp 2195 86
all 2196
imp 2197 86
imp 2198 2079
imp 2193 2199
+ 2041 1882
+ 2201 1
= 2202 17
imp 2203 86
all 2204
imp 2205 86
= 2202 5
imp 2207 86
all 2208
imp 2209 86
imp 110 2210
imp 2206 2211
all 2212
spec 127 2082 697
spec 2213 555 2214
spec 2200 556 2215
* 547 170
+ 2217 1
= 2218 2009
imp 2219 86
all 2220
imp 2221 86
= 2061 2217
imp 2223 86
all 2224
imp 2225 86
* 1868 250
= 2075 2227
imp 2228 86
all 2229
imp 2230 86
+ 2227 1
= 2232 5
imp 2233 86
all 2234
imp 2235 86
imp 2236 2079
imp 2231 2237
* 545 6
spec 2213 2239 2214
spec 2238 555 2240
= 2082 2239
= 2060 1
imp 2243 2079
spec 112 2082 697
spec 2244 2239 2245
= 1 2217
mulS 545 5
law 2248
refl 2239
law 2250
subst 2247 2239 2082 2249 2251
mp 2242 2246 2252
mp 2226 2241 2253
= 1813 547
imp 2255 86
all 2256
imp 2257 86
= 1869 1868
imp 2259 86
all 2260
imp 2261 86
* 1868 5
= 2232 2263
imp 2264 86
all 2265
imp 2266 86
imp 789 2267
imp 2262 2268
= 1883 1882
imp 2270 86
all 2271
imp 2272 86
* 1882 17
+ 2274 1
* 1882 5
= 2275 2276
imp 2277 86
all 2278
imp 2279 86
imp 110 2280
imp 2273 2281
all 2282
+ 2155 1
= 2284 114
imp 2285 86
all 2286
imp 2287 86
* 2155 17
+ 2289 1
= 2290 150
imp 2291 86
all 2292
imp 2293 86
imp 110 2294
imp 2288 2295
all 2296
all 2297
spec 159 545 697
spec 2298 545 2299
spec 2283 6 2300
spec 2269 1 2301
spec 99 545 697
mp 2258 2302 2303
mp 188 2304 697
mp 2222 2254 2305
mp 2189 2216 2306
= 556 556
spec 2183 17 697
refl 556
law 2310
mp 2308 2309 2311
intro 2312
mp 2185 2307 2313
mp 2065 2180 2314
mp 2019 2059 2315
= 556 553
= 2010 1
imp 2318 2034
spec 112 556 697
spec 2319 553 2320
= 1 2001
refl 553
law 2323
subst 2322 553 411 697 2324
subst 2318 411 553 2325 697
mp 2317 2321 2326
mp 2015 2316 2327
mp 2007 2008 2328
intro 2329
imp 206 86
spec 543 1 697
spec 542 5 2332
mp 2331 2333 697
mp 188 2330 2334
intro 2335
dne 2336
intro 2337
intro 2338
intro 2339
gen 2340
gen 2341
gen 2342
gen 2343
gen 2344
gen 2345
mp 566 1999 2346
intro 2347
imp 726 86
spec 212 1 697
spec 211 5 2350
imp 123 86
= 8 114
imp 2353 86
all 2354
imp 2355 86
imp 2352 2356
spec 208 5 697
spec 2357 1 2358
mp 202 2359 697
mp 206 2351 2360
imp 588 123
spec 112 5 697
spec 2362 1 2363
refl 1
law 2365
subst 726 1 5 697 2366
mp 106 2364 2367
mp 110 697 2368
intro 2369
mp 2349 2361 2370
intro 2371
gen 2372
gen 2373
mp 544 2348 2374
intro 2375
= 273 129
imp 2377 86
imp 272 2378
imp 2379 86
imp 2380 86
all 2381
imp 2382 86
imp 2383 86
all 2384
imp 2385 86
imp 242 2386
spec 285 5 697
spec 2387 1 2388
spec 811 1 812
spec 104 1 697
mp 104 2390 2391
subst 193 0 1 697 817
mp 193 697 2393
intro 2394
mp 809 2392 2395
mp 242 2389 2396
imp 1187 86
imp 625 193
imp 586 86
all 2400
imp 2401 86
imp 631 2402
imp 2403 86
imp 2399 2404
imp 2405 86
imp 2406 86
all 2407
imp 2408 86
spec 2407 5 697
imp 519 1403
imp 586 1298
all 2412
imp 1413 1325
all 2414
all 2415
spec 530 114 697
spec 2416 17 2417
spec 2413 5 2418
spec 2411 1 2419
mp 277 2420 697
mp 526 2410 2421
intro 2422
mp 2409 697 2423
intro 2424
gen 2425
mp 279 697 2426
intro 2427
dne 2428
mp 2398 697 2429
intro 2430
gen 2431
mp 282 2397 2432
intro 2433
dne 2434
mp 539 697 2435
intro 2436
= 0 0
imp 193 2438
* 5 0
+ 2440 1
= 2441 17
imp 2442 86
imp 322 2443
imp 2444 86
imp 2445 86
all 2446
imp 2447 86
imp 242 2448
imp 2449 86
imp 2439 2450
imp 2451 86
spec 537 0 697
intro 817
mp 2439 697 2454
imp 242 809
spec 191 0 697
spec 2456 1 2457
mp 242 2458 697
subst 726 1 0 697 2366
mp 808 2459 2460
intro 2461
dne 2462
intro 2463
mp 2449 2455 2464
intro 2465
mp 2452 2453 2466
intro 2467
mp 539 697 2468
intro 2469
mp 194 2437 2470
intro 2471
dne 2472
gen 2473
gen 2474
mp 541 2376 2475
intro 2476
spec 2456 17 2457
= 238 170
imp 2479 86
all 2480
imp 2481 86
imp 188 242
imp 2482 2483
spec 1728 195 1729
spec 2484 17 2485
spec 1732 1 1733
mp 104 2487 2391
mp 248 2486 2488
mp 276 697 825
intro 2490
dne 2491
mp 272 2489 2492
mp 293 2478 2493
refl 17
law 2495
subst 288 17 0 697 2496
mp 802 2494 2497
intro 2498
dne 2499
intro 2500
mp 509 697 2501
spec 520 1 697
mp 277 2503 697
intro 2504
intro 2505
mp 523 2502 2506
intro 2507
intro 2508
gen 2509
gen 2510
gen 2511
gen 2512
mp 531 2477 2513
intro 2514
+ 114 66
+ 0 67
= 2516 2517
imp 2518 86
all 2519
imp 2520 86
imp 2521 86
all 2522
imp 2523 86
spec 409 1 697
spec 408 5 2525
+ 129 66
= 2527 2517
imp 2528 86
all 2529
imp 2530 86
imp 2531 86
all 2532
imp 2533 86
+ 129 67
= 2516 2535
imp 2536 86
all 2537
imp 2538 86
imp 2539 86
all 2540
imp 2541 86
+ 129 150
+ 411 294
= 2543 2544
imp 2545 86
all 2546
imp 2547 86
imp 2548 86
all 2549
imp 2550 86
+ 411 150
+ 17 294
= 2552 2553
imp 2554 86
all 2555
imp 2556 86
imp 2557 86
all 2558
imp 2559 86
= 2543 2553
imp 2561 86
all 2562
imp 2563 86
imp 2564 86
all 2565
imp 2566 86
imp 2560 2567
imp 2551 2568
+ 411 445
= 2570 457
imp 2571 86
all 2572
imp 2573 86
imp 2574 86
all 2575
imp 2576 86
= 2570 448
imp 2578 86
all 2579
imp 2580 86
imp 2581 86
all 2582
imp 2583 86
imp 455 2584
imp 2577 2585
all 2586
spec 443 1 697
spec 442 5 2588
spec 2587 17 2589
spec 2569 0 2590
+ 114 67
= 2527 2592
imp 2593 86
all 2594
imp 2595 86
imp 2596 86
all 2597
imp 2598 86
= 395 2544
imp 2600 86
all 2601
imp 2602 86
imp 2603 86
all 2604
imp 2605 86
imp 2560 2606
spec 467 1 697
spec 466 17 2608
spec 2607 5 2609
= 67 411
imp 2611 86
all 2612
imp 2613 86
+ 411 1053
+ 17 890
= 2615 2616
imp 2617 86
all 2618
imp 2619 86
imp 2620 86
all 2621
imp 2622 86
imp 2623 2560
imp 2614 2624
= 294 757
imp 2626 86
all 2627
imp 2628 86
+ 114 1065
+ 17 938
= 2630 2631
imp 2632 86
all 2633
imp 2634 86
imp 2635 86
all 2636
imp 2637 86
imp 2638 455
imp 2629 2639
all 2640
spec 477 1 697
spec 476 114 2642
spec 2641 17 2643
spec 2625 5 2644
mp 491 697 697
intro 2646
intro 2647
mp 493 697 2648
intro 2649
dne 2650
mp 350 697 697
intro 2652
intro 2653
mp 490 2651 2654
intro 2655
dne 2656
mp 350 2645 2657
mp 422 2658 697
mp 2599 2610 2659
mp 2542 2591 2660
spec 480 1 697
spec 479 17 2662
mp 346 697 697
intro 2664
intro 2665
mp 493 697 2666
intro 2667
dne 2668
mp 346 2663 2669
mp 2534 2661 2670
mp 2524 2526 2671
mp 227 697 2672
mp 350 697 2657
imp 836 346
imp 485 2675
all 2676
imp 2677 86
imp 2614 2678
= 67 129
imp 2680 86
all 2681
imp 2682 86
imp 2679 86
imp 2684 86
imp 2683 2685
mp 2684 697 697
intro 2687
intro 2688
mp 2686 697 2689
intro 2690
dne 2691
mp 2677 697 697
intro 2693
intro 2694
mp 2679 2692 2695
intro 2696
dne 2697
spec 2676 1 2698
+ 411 66
= 2700 2517
imp 2701 86
all 2702
imp 2703 86
imp 2704 86
all 2705
imp 2706 86
spec 408 114 2525
= 2700 2535
imp 2709 86
all 2710
imp 2711 86
imp 2712 86
all 2713
imp 2714 86
+ 757 150
= 2716 2544
imp 2717 86
all 2718
imp 2719 86
imp 2720 86
all 2721
imp 2722 86
= 2716 2553
imp 2724 86
all 2725
imp 2726 86
imp 2727 86
all 2728
imp 2729 86
imp 2560 2730
imp 2723 2731
+ 903 445
= 2733 457
imp 2734 86
all 2735
imp 2736 86
imp 2737 86
all 2738
imp 2739 86
= 2733 448
imp 2741 86
all 2742
imp 2743 86
imp 2744 86
all 2745
imp 2746 86
imp 455 2747
imp 2740 2748
all 2749
spec 442 114 2588
spec 2750 17 2751
spec 2732 0 2752
+ 411 67
= 2527 2754
imp 2755 86
all 2756
imp 2757 86
imp 2758 86
all 2759
imp 2760 86
spec 2607 114 2609
= 67 757
imp 2763 86
all 2764
imp 2765 86
= 1066 2631
imp 2767 86
all 2768
imp 2769 86
imp 2770 86
all 2771
imp 2772 86
imp 2773 2560
imp 2766 2774
= 294 903
imp 2776 86
all 2777
imp 2778 86
+ 114 1086
+ 17 1088
= 2780 2781
imp 2782 86
all 2783
imp 2784 86
imp 2785 86
all 2786
imp 2787 86
imp 2788 455
imp 2779 2789
all 2790
spec 476 129 2642
spec 2791 17 2792
spec 2775 114 2793
mp 485 2794 697
+ 129 890
= 2615 2796
imp 2797 86
all 2798
imp 2799 86
imp 2800 86
all 2801
imp 2802 86
+ 757 1065
= 2804 2631
imp 2805 86
all 2806
imp 2807 86
imp 2808 86
all 2809
imp 2810 86
+ 17 1065
+ 757 938
= 2812 2813
imp 2814 86
all 2815
imp 2816 86
imp 2817 86
all 2818
imp 2819 86
imp 2811 2820
+ 17 1086
= 2822 1089
imp 2823 86
all 2824
imp 2825 86
imp 2826 86
all 2827
imp 2828 86
imp 2788 2829
all 2830
spec 467 129 697
spec 2831 114 2832
spec 2821 17 2833
mp 2803 2834 697
mp 1062 2795 2835
mp 2761 2762 2836
mp 2715 2753 2837
mp 346 2663 697
mp 2534 2838 2839
mp 2707 2708 2840
mp 350 2699 2841
mp 485 2842 697
intro 2843
intro 2844
gen 2845
mp 496 2674 2846
intro 2847
mp 499 2673 2848
intro 2849
intro 2850
intro 2851
gen 2852
gen 2853
gen 2854
gen 2855
mp 508 2515 2856
intro 2857
+ 0 447
= 446 2859
imp 2860 86
all 2861
imp 2862 86
imp 2863 86
all 2864
imp 2865 86
+ 17 1221
= 2867 396
imp 2868 86
all 2869
imp 2870 86
spec 2864 0 697
+ 5 1214
= 2873 2517
spec 2869 1 697
= 2867 1
= 150 1
+ 0 150
= 1 2878
= 2878 1
+ 0 1351
spec 3 1351 697
= 2878 2
refl 2517
law 2884
subst 2883 67 1351 1358 2885
subst 2880 2881 1351 2882 2886
subst 2879 2517 1351 2887 2885
subst 2877 1351 2517 2888 1358
= 1 150
refl 67
law 2891
subst 2890 67 5 697 2892
subst 588 67 2517 2889 2893
+ 5 0
add0 5
law 2896
= 2867 25
refl 2873
law 2899
subst 2898 1214 0 1230 2900
subst 2876 2895 5 2897 2901
subst 2876 5 2517 2894 2902
mp 2874 2875 2903
intro 2904
mp 2871 2872 2905
intro 2906
mp 2866 697 2907
intro 2908
gen 2909
mp 406 697 2910
intro 2911
dne 2912
intro 2913
gen 2914
gen 2915
mp 481 2858 2916
intro 2917
+ 114 890
= 1054 2919
imp 2920 86
all 2921
imp 2922 86
imp 2923 86
all 2924
imp 2925 86
+ 129 938
= 1066 2927
imp 2928 86
all 2929
imp 2930 86
imp 2931 86
all 2932
imp 2933 86
+ 757 1086
+ 411 1088
= 2935 2936
imp 2937 86
all 2938
imp 2939 86
imp 2940 86
all 2941
imp 2942 86
* 903 514
+ 411 2944
= 2945 2927
imp 2946 86
all 2947
imp 2948 86
spec 2941 66 697
* 757 66
+ 129 2951
* 757 67
+ 114 2953
= 2952 2954
spec 2947 67 697
= 2945 1
* 757 17
* 2958 5
+ 129 2959
* 903 114
* 2961 17
+ 411 2962
= 2963 1
+ 411 2958
= 2965 1
= 1054 1
* 2958 1
+ 114 2968
* 2961 5
+ 129 2970
= 2971 1
* 17 757
* 1 2973
+ 2974 114
* 903 150
+ 129 2976
= 1 2977
= 2977 1
+ 114 2974
= 130 1905
spec 15 114 697
spec 2981 2974 2982
= 2977 130
= 2976 1
* 757 1351
* 5 114
* 903 2987
= 2988 1
* 1 2958
* 5 2961
= 2991 56
* 1 903
= 938 2993
spec 63 757 697
spec 2994 17 2995
refl 2990
law 2997
subst 2992 2958 2973 2996 2998
* 1 757
* 3000 17
* 5 903
* 3002 1
* 5 938
= 3003 3004
spec 83 1 697
spec 82 757 3006
spec 3005 17 3007
* 890 17
* 1065 114
= 3010 1355
spec 2994 1 2995
refl 3009
law 3013
subst 3011 890 3000 3012 3014
= 1 3010
* 1065 1
* 903 56
= 3017 3018
* 1086 1
* 951 56
= 3020 3021
all 3022
spec 83 757 697
spec 3023 1 3024
spec 3019 17 3025
subst 3016 3009 2986 3026 3014
subst 2989 3009 3001 3015 3027
subst 2989 3001 2990 3008 3028
subst 2989 2990 2974 2999 3029
= 2976 938
refl 2953
law 3032
subst 3031 67 1351 1358 3033
subst 2985 2986 2974 3030 3034
refl 2954
law 3036
subst 2984 2953 2974 3035 3037
subst 2979 2980 2975 2983 3038
subst 2978 2954 2975 3039 3037
= 2971 130
= 2970 1
* 2973 1
* 114 903
* 3044 5
= 3045 1
* 17 3000
* 114 3002
= 3048 1
* 1351 757
* 2987 1
* 5 294
= 3051 3052
spec 82 17 3006
spec 3053 757 3054
* 67 757
* 150 903
= 3057 2993
refl 3056
law 3059
subst 3058 67 1351 1358 3060
= 1 3057
* 150 1
* 114 56
= 3063 3064
* 445 1
* 129 56
= 3066 3067
all 3068
spec 83 17 697
spec 3069 1 3070
spec 3065 757 3071
subst 3062 3056 3047 3072 3060
subst 3049 3056 3050 3061 3073
subst 3049 3050 2974 3055 3074
* 17 890
* 114 1065
= 3077 294
refl 3076
law 3079
subst 3078 890 3000 3012 3080
* 3044 1
* 114 938
= 3082 3083
spec 3069 757 3070
spec 3084 1 3085
subst 3046 3076 3047 3081 3086
subst 3046 3047 2974 3075 3087
= 2970 61
refl 2968
law 3090
subst 3089 2958 2973 2996 3091
subst 3042 3043 2974 3088 3092
refl 2969
law 3094
subst 3041 2968 2974 3093 3095
subst 2972 2980 2975 2983 3096
subst 2972 2975 2954 3040 3097
+ 129 61
= 1054 3099
= 1 2961
refl 2958
law 3102
subst 3101 2958 411 697 3103
refl 415
law 3105
subst 3100 411 2958 3104 3106
subst 2967 2969 2954 3098 3107
subst 2966 415 2954 3108 697
+ 411 1351
= 2963 3110
refl 2960
law 3112
subst 3111 2958 411 697 3113
subst 2964 413 2954 3109 3114
* 5 2973
+ 3116 129
= 1 2963
+ 129 3116
= 1768 1908
spec 15 129 697
spec 3120 3116 3121
= 2963 1768
= 2962 1
* 2973 5
* 3044 17
= 3126 1
* 5 757
* 17 3128
* 17 903
* 114 3130
= 3131 1
* 5 17
* 3133 757
* 17 114
* 3135 1
* 17 294
= 3136 3137
all 3065
spec 83 5 697
spec 3139 17 3140
spec 3138 757 3141
* 66 757
* 514 903
= 3144 2993
spec 1356 5 1357
refl 3143
law 3147
subst 3145 66 3133 3146 3148
= 1 3144
* 514 1
* 114 67
= 3151 3152
spec 3069 5 3070
spec 3153 757 3154
subst 3150 3143 3129 3155 3148
subst 3132 3143 3134 3149 3156
subst 3132 3134 3116 3142 3157
* 17 1053
* 903 17
* 114 3160
= 3161 294
spec 2994 5 2995
refl 3159
law 3164
subst 3162 1053 3128 3163 3165
spec 3084 5 3085
subst 3127 3159 3129 3166 3167
subst 3127 3129 3116 3158 3168
= 2962 1351
refl 2959
law 3171
subst 3170 2958 2973 2996 3172
subst 3124 3125 3116 3169 3173
subst 3123 2959 3116 3174 3113
subst 2964 3119 3117 3122 3175
subst 3118 2960 3117 3176 3113
= 2945 1768
= 2944 1
* 757 3133
* 903 3135
= 3181 1
* 5 2958
* 17 2961
= 3184 67
refl 3183
law 3186
subst 3185 2958 2973 2996 3187
* 3128 17
* 3130 1
* 17 938
= 3190 3191
spec 3139 757 3140
spec 3192 17 3193
* 1053 17
* 3160 114
= 3196 1355
refl 3195
law 3198
subst 3197 1053 3128 3163 3199
= 1 3196
* 3160 1
* 903 67
= 3202 3203
spec 3023 5 3024
spec 3204 17 3205
subst 3201 3195 3180 3206 3199
subst 3182 3195 3189 3200 3207
subst 3182 3189 3183 3194 3208
subst 3182 3183 3116 3188 3209
= 2944 938
refl 2951
law 3212
subst 3211 66 3133 3146 3213
subst 3179 3180 3116 3210 3214
refl 2952
law 3216
subst 3178 2951 3116 3215 3217
subst 2957 3119 3117 3122 3218
subst 2957 3117 2960 3177 3219
subst 2957 2960 2954 3115 3220
mp 2955 2956 3221
intro 3222
mp 2949 2950 3223
intro 3224
mp 2943 697 3225
intro 3226
gen 3227
mp 418 697 3228
intro 3229
dne 3230
mp 2934 697 3231
intro 3232
gen 3233
mp 421 697 3234
intro 3235
dne 3236
mp 2926 697 3237
intro 3238
gen 3239
mp 471 697 3240
intro 3241
dne 3242
intro 3243
intro 3244
gen 3245
gen 3246
gen 3247
gen 3248
mp 478 2918 3249
intro 3250
spec 1060 1 697
= 448 446
spec 1047 5 697
+ 129 1286
= 1 3255
refl 446
law 3257
subst 3256 446 448 697 3258
mp 3253 3254 3259
intro 3260
mp 1049 3252 3261
intro 3262
mp 1062 697 3263
intro 3264
gen 3265
mp 451 697 3266
intro 3267
dne 3268
mp 1052 697 3269
intro 3270
gen 3271
mp 454 697 3272
intro 3273
dne 3274
intro 3275
gen 3276
gen 3277
gen 3278
mp 468 3251 3279
intro 3280
= 2615 2919
imp 3282 86
all 3283
imp 3284 86
imp 3285 86
all 3286
imp 3287 86
= 2804 2927
imp 3289 86
all 3290
imp 3291 86
imp 3292 86
all 3293
imp 3294 86
+ 903 1086
= 3296 2936
imp 3297 86
all 3298
imp 3299 86
imp 3300 86
all 3301
imp 3302 86
* 1580 5
+ 951 3304
* 1580 1
+ 757 3306
= 3305 3307
imp 3308 86
all 3309
imp 3310 86
imp 3311 86
all 3312
imp 3313 86
* 951 135
+ 903 3315
= 3316 2936
imp 3317 86
all 3318
imp 3319 86
spec 3312 137 697
* 903 137
+ 757 3322
* 903 25
+ 129 3324
= 3323 3325
spec 3318 25 697
= 3316 1
+ 757 2961
+ 3329 1065
* 951 129
+ 903 3331
* 951 17
+ 3332 3333
= 3334 1
+ 411 3160
+ 3336 1065
+ 757 1585
+ 3338 3333
= 3339 1
+ 1066 3160
+ 757 3333
+ 3342 1585
= 3343 1
+ 2927 3160
+ 411 1086
+ 3346 1585
= 3347 1
+ 3130 129
+ 2993 3349
* 951 137
+ 411 3351
= 1 3352
= 3352 1
+ 2993 3130
+ 129 3355
* 5 951
* 114 951
+ 3357 3358
+ 411 3359
= 3360 1
+ 129 3130
+ 2993 3362
+ 411 3358
+ 3357 3364
+ 3357 1
= 3365 3366
spec 3120 3130 3121
refl 3363
law 3369
subst 3367 3362 3349 3368 3370
+ 411 3366
+ 3357 1768
= 3372 3373
+ 757 8
+ 5 1773
= 3375 3376
all 3377
spec 34 129 697
spec 3378 2993 3379
spec 3374 3130 3380
subst 3361 3363 3350 3371 3381
= 3352 1768
= 3351 1
* 903 42
+ 5 114
* 951 3386
= 3387 1
+ 938 3160
+ 1086 1585
= 3390 1
+ 2993 3160
+ 3357 1585
= 3393 3366
* 1 951
= 1088 3395
spec 63 903 697
spec 3396 17 3397
refl 3392
law 3399
subst 3394 3160 3130 3398 3400
+ 1 1585
= 3390 3402
spec 3396 1 3397
refl 3389
law 3405
subst 3403 938 2993 3404 3406
subst 3391 3392 3355 3401 3407
* 951 8
+ 1086 1088
= 3409 3410
* 1580 8
+ 3304 3306
= 3412 3413
all 3414
spec 71 903 697
spec 3415 1 3416
spec 3411 17 3417
subst 3388 3389 3355 3408 3418
= 3351 1088
+ 1 114
= 115 3421
spec 15 17 697
spec 3422 1 3423
refl 3324
law 3425
subst 3420 25 42 3424 3426
subst 3384 3385 3355 3419 3427
refl 3325
law 3429
subst 3383 3324 3355 3428 3430
subst 3354 3356 3350 3382 3431
subst 3353 3325 3350 3432 3430
+ 2993 129
+ 3434 3130
+ 3357 411
+ 3436 3358
= 3437 1
+ 3436 1
= 3439 3373
* 17 1580
+ 3441 5
+ 3442 1
+ 3441 8
= 3443 3444
all 3445
spec 23 2993 697
spec 3446 129 3447
spec 3440 3130 3448
subst 3438 3363 3350 3371 3449
+ 3434 3160
+ 3436 1585
= 3452 3439
refl 3451
law 3454
subst 3453 3160 3130 3398 3455
= 3347 3402
= 3346 1
+ 129 2993
spec 3120 2993 3121
= 3346 1768
refl 2927
law 3462
subst 3461 938 2993 3404 3463
subst 3458 3459 3434 3460 3464
refl 3345
law 3466
subst 3457 2927 3434 3465 3467
subst 3348 3451 3435 3456 3468
subst 3348 3435 3350 3450 3469
subst 3348 3350 3325 3433 3470
= 3343 3402
refl 3341
law 3473
subst 3472 1066 2927 697 3474
subst 3344 3345 3325 3471 3475
+ 3130 411
+ 3002 3477
= 1 3343
+ 3002 411
+ 3480 3130
* 17 951
+ 3482 757
+ 3483 3358
= 3484 1
+ 411 3130
+ 3002 3486
+ 757 3358
+ 3482 3488
+ 3482 1
= 3489 3490
+ 1 757
= 1773 3492
spec 15 411 697
spec 3493 3130 3494
refl 3487
law 3496
subst 3491 3486 3477 3495 3497
+ 3483 1
+ 3482 1773
= 3499 3500
* 114 1580
+ 3502 5
+ 3503 1
+ 3502 8
= 3504 3505
all 3506
spec 23 3002 697
spec 3507 411 3508
spec 3501 3130 3509
subst 3485 3487 3478 3498 3510
+ 3480 3160
+ 3483 1585
= 3513 3499
refl 3512
law 3515
subst 3514 3160 3130 3398 3516
= 3342 1
+ 411 3002
spec 3493 3002 3494
= 3342 1773
spec 3396 5 3397
refl 1066
law 3523
subst 3521 1065 3002 3522 3524
subst 3518 3519 3480 3520 3525
subst 3472 1066 3480 3526 3474
subst 3344 3512 3481 3517 3527
subst 3344 3481 3478 3511 3528
subst 3479 3341 3478 3529 3474
+ 3477 3002
+ 3358 757
+ 3532 3482
= 3533 1
+ 3130 3480
+ 3358 3490
+ 3358 1
+ 3482 3537
= 3536 3538
* 129 1580
+ 3540 8
+ 3540 1
+ 5 3542
= 3541 3543
all 3544
spec 34 3130 697
spec 3545 3002 3546
spec 3539 411 3547
+ 3130 3519
+ 757 3482
+ 3358 3550
= 3551 3537
refl 3549
law 3553
subst 3552 3519 3480 3520 3554
+ 3532 1
+ 3358 1773
= 3556 3557
+ 3540 5
+ 3559 1
= 3560 3541
all 3561
spec 23 3130 697
spec 3562 411 3563
spec 3558 3002 3564
subst 3534 3549 3535 3555 3565
subst 3534 3535 3478 3548 3566
+ 3477 1065
+ 3532 3333
= 3569 3556
refl 3568
law 3571
subst 3570 1065 3002 3522 3572
+ 1 3333
= 3339 3574
= 3338 1
= 3338 1773
refl 3336
law 3578
subst 3577 3160 3130 3398 3579
subst 3576 3486 3477 3495 3580
refl 3337
law 3582
subst 3575 3336 3477 3581 3583
subst 3340 3568 3531 3573 3584
subst 3340 3531 3478 3567 3585
subst 3340 3478 3341 3530 3586
subst 3340 3341 3325 3476 3587
= 3334 3574
refl 3330
law 3590
subst 3589 3329 3336 697 3591
subst 3335 3337 3325 3588 3592
+ 3044 757
+ 3002 3594
= 1 3334
+ 3594 3002
* 129 951
+ 3598 903
+ 3599 3482
= 3600 1
+ 3002 757
+ 3044 3602
+ 3598 3490
+ 3598 1
+ 3482 3605
= 3604 3606
* 411 1580
+ 3608 8
+ 3608 1
+ 5 3610
= 3609 3611
all 3612
spec 34 3044 697
spec 3613 3002 3614
spec 3607 757 3615
+ 757 3002
+ 3044 3617
+ 903 3482
+ 3598 3619
= 3620 3605
+ 903 1
+ 1 903
= 3622 3623
spec 15 757 697
spec 3624 3002 3625
refl 3618
law 3627
subst 3621 3617 3602 3626 3628
+ 3599 1
+ 3598 3622
= 3630 3631
+ 3608 5
+ 3633 1
= 3634 3609
all 3635
spec 23 3044 697
spec 3636 757 3637
spec 3632 3002 3638
subst 3601 3618 3603 3629 3639
subst 3601 3603 3595 3616 3640
+ 3594 1065
+ 3599 3333
= 3643 3630
refl 3642
law 3645
subst 3644 1065 3002 3522 3646
= 3332 1
+ 757 3044
spec 3624 3044 3625
= 3332 3622
spec 3396 114 3397
refl 3329
law 3653
subst 3651 2961 3044 3652 3654
subst 3648 3649 3594 3650 3655
subst 3589 3329 3594 3656 3591
subst 3335 3642 3597 3647 3657
subst 3335 3597 3595 3641 3658
subst 3596 3330 3595 3659 3591
+ 3002 3044
+ 757 3661
+ 3482 3598
+ 903 3663
= 3664 1
+ 3002 3649
+ 903 3598
+ 3482 3667
= 3668 3490
refl 3666
law 3670
subst 3669 3649 3594 3650 3671
+ 903 3490
+ 3482 3622
= 3673 3674
+ 951 8
+ 951 1
+ 5 3677
= 3676 3678
all 3679
spec 34 757 697
spec 3680 3002 3681
spec 3675 3044 3682
subst 3665 3666 3595 3672 3683
= 3316 3622
= 3315 1
* 903 3386
+ 17 129
* 951 3688
= 3689 1
+ 1065 2961
+ 3333 3331
= 3692 1
+ 3002 2961
+ 3482 3331
= 3695 3490
refl 3694
law 3697
subst 3696 2961 3044 3652 3698
+ 1 3331
= 3692 3700
refl 3691
law 3702
subst 3701 1065 3002 3522 3703
subst 3693 3694 3661 3699 3704
* 951 25
+ 3333 1088
= 3706 3707
spec 3415 5 3416
spec 3708 114 3709
subst 3690 3691 3661 3705 3710
= 3315 1088
spec 2981 5 2982
refl 3322
law 3714
subst 3712 137 3386 3713 3715
subst 3686 3687 3661 3711 3716
refl 3323
law 3718
subst 3685 3322 3661 3717 3719
subst 3328 3662 3595 3684 3720
subst 3328 3595 3330 3660 3721
subst 3328 3330 3325 3593 3722
mp 3326 3327 3723
intro 3724
mp 3320 3321 3725
intro 3726
mp 3314 697 3727
intro 3728
gen 3729
mp 2930 697 3730
intro 3731
dne 3732
mp 3303 697 3733
intro 3734
gen 3735
mp 2933 697 3736
intro 3737
dne 3738
mp 3295 697 3739
intro 3740
gen 3741
mp 418 697 3742
intro 3743
dne 3744
mp 3288 697 3745
intro 3746
gen 3747
mp 421 697 3748
intro 3749
dne 3750
intro 3751
intro 3752
gen 3753
gen 3754
gen 3755
gen 3756
mp 444 3281 3757
intro 3758
+ 114 148
= 447 3760
imp 3761 86
all 3762
imp 3763 86
= 447 148
imp 3765 86
all 3766
imp 3767 86
= 414 5
imp 3769 86
all 3770
imp 3771 86
+ 129 5
= 414 3773
imp 3774 86
all 3775
imp 3776 86
= 414 129
imp 3778 86
all 3779
imp 3780 86
imp 3777 3781
imp 3772 3782
= 890 5
imp 3784 86
all 3785
imp 3786 86
= 890 18
imp 3788 86
all 3789
imp 3790 86
= 890 17
imp 3792 86
all 3793
imp 3794 86
imp 3791 3795
imp 3787 3796
all 3797
spec 393 114 697
spec 3798 17 3799
spec 3783 150 3800
= 150 150
spec 3766 5 697
refl 150
law 3804
mp 3802 3803 3805
intro 3806
mp 3768 3801 3807
= 294 395
spec 3762 1 697
= 445 1
= 1 3760
refl 395
law 3813
subst 3812 395 396 697 3814
+ 0 445
= 1 3816
= 3816 1
+ 0 1355
spec 3 1355 697
= 3816 2
* 1 129
= 447 3822
spec 63 114 697
spec 3823 1 3824
refl 396
law 3826
subst 3821 294 1355 3825 3827
subst 3818 3819 1355 3820 3828
subst 3817 396 1355 3829 3827
subst 3811 1355 396 3830 3825
subst 3811 396 395 3815 3831
mp 3809 3810 3832
intro 3833
mp 3764 3808 3834
mp 472 697 3835
intro 3836
gen 3837
mp 399 697 3838
intro 3839
dne 3840
mp 376 697 3841
intro 3842
gen 3843
mp 402 697 3844
intro 3845
dne 3846
intro 3847
gen 3848
gen 3849
mp 410 3759 3850
intro 3851
+ 5 17
= 294 3853
imp 3854 86
all 3855
imp 3856 86
= 447 17
imp 3858 86
all 3859
imp 3860 86
= 447 18
imp 3862 86
all 3863
imp 3864 86
= 447 5
imp 3866 86
all 3867
imp 3868 86
imp 3865 3869
imp 3861 3870
= 414 17
imp 3872 86
all 3873
imp 3874 86
= 414 18
imp 3876 86
all 3877
imp 3878 86
imp 3879 3772
imp 3875 3880
all 3881
spec 388 17 697
spec 3882 1 3883
spec 3871 5 3884
mp 384 3885 697
spec 1364 1 1365
subst 3869 8 13 3887 697
mp 3857 3886 3888
intro 3889
intro 3890
gen 3891
gen 3892
gen 3893
mp 394 3852 3894
intro 3895
+ 114 17
= 447 3897
imp 3898 86
all 3899
= 414 114
imp 3901 86
all 3902
imp 3903 86
+ 129 114
+ 3905 1
= 3906 129
imp 3907 86
all 3908
imp 3909 86
spec 94 129 697
subst 3787 0 17 2497 3911
intro 3912
= 115 0
imp 3914 86
all 3915
imp 3916 86
spec 222 17 697
+ 114 129
+ 3919 1
+ 0 129
= 3920 3921
imp 3922 86
all 3923
imp 3924 86
+ 3773 1
+ 0 5
= 3926 3927
imp 3928 86
all 3929
imp 3930 86
= 130 0
imp 3932 86
all 3933
imp 3934 86
imp 3931 3935
+ 411 5
+ 3937 1
= 3938 18
imp 3939 86
all 3940
imp 3941 86
= 1768 17
imp 3943 86
all 3944
imp 3945 86
imp 3942 3946
all 3947
spec 168 17 697
spec 3948 0 3949
spec 3936 114 3950
= 3906 3921
imp 3952 86
all 3953
imp 3954 86
= 3920 3905
imp 3956 86
all 3957
imp 3958 86
+ 129 411
+ 3960 1
+ 411 129
= 3961 3962
imp 3963 86
all 3964
imp 3965 86
+ 3962 1
= 3967 5
imp 3968 86
all 3969
imp 3970 86
= 3961 5
imp 3972 86
all 3973
imp 3974 86
imp 3971 3975
imp 3966 3976
+ 0 114
+ 411 757
+ 3979 1
= 3980 17
imp 3981 86
all 3982
imp 3983 86
= 3980 5
imp 3985 86
all 3986
imp 3987 86
imp 110 3988
imp 3984 3989
all 3990
+ 17 114
spec 127 3992 697
spec 3991 3897 3993
spec 3977 3978 3994
= 3992 3897
= 3919 1
imp 3997 3975
spec 112 3992 697
spec 3998 3897 3999
= 1 3905
spec 2981 17 2982
refl 3897
law 4003
subst 4001 3897 3992 4002 4004
mp 3996 4000 4005
mp 3959 3995 4006
= 130 3921
imp 4008 86
all 4009
imp 4010 86
= 3967 411
imp 4012 86
all 4013
imp 4014 86
= 1768 5
imp 4016 86
all 4017
imp 4018 86
imp 4019 3971
imp 4015 4020
+ 757 411
+ 4022 1
= 4023 17
imp 4024 86
all 4025
imp 4026 86
= 4023 5
imp 4028 86
all 4029
imp 4030 86
imp 110 4031
imp 4027 4032
all 4033
spec 127 3897 697
spec 4034 114 4035
spec 4021 3978 4036
mp 3910 4037 697
= 114 3978
= 129 1
imp 4040 4019
spec 112 114 697
spec 4041 3978 4042
= 1 3921
spec 3 114 697
refl 3978
law 4046
subst 4044 3978 114 4045 4047
mp 4039 4043 4048
mp 4011 4038 4049
mp 3955 4007 4050
mp 3925 3951 4051
mp 3917 3918 4052
mp 287 3913 4053
intro 4054
= 1518 129
imp 4056 86
all 4057
imp 4058 86
= 3906 412
imp 4060 86
all 4061
imp 4062 86
= 3967 2958
imp 4064 86
all 4065
imp 4066 86
+ 2958 1
= 4068 5
imp 4069 86
all 4070
imp 4071 86
imp 4072 3971
imp 4067 4073
spec 4034 447 4035
spec 4074 114 4075
= 3897 447
= 3905 1
imp 4078 3971
spec 112 3897 697
spec 4079 447 4080
= 1 412
refl 447
law 4083
subst 4082 447 3897 697 4084
mp 4077 4081 4085
mp 4063 4076 4086
= 1287 129
imp 4088 86
all 4089
imp 4090 86
= 1518 1286
imp 4092 86
all 4093
imp 4094 86
* 757 114
= 4068 4096
imp 4097 86
all 4098
imp 4099 86
+ 4096 1
= 4101 5
imp 4102 86
all 4103
imp 4104 86
imp 4105 4072
imp 4100 4106
+ 2961 1
= 4108 17
imp 4109 86
all 4110
imp 4111 86
= 4108 5
imp 4113 86
all 4114
imp 4115 86
imp 110 4116
imp 4112 4117
all 4118
spec 127 447 697
spec 4119 445 4120
spec 4107 114 4121
= 1768 411
imp 4123 86
all 4124
imp 4125 86
= 1773 757
imp 4127 86
all 4128
imp 4129 86
= 4068 1053
imp 4131 86
all 4132
imp 4133 86
imp 110 4134
imp 4130 4135
= 3622 903
imp 4137 86
all 4138
imp 4139 86
+ 3160 1
= 4141 1065
imp 4142 86
all 4143
imp 4144 86
imp 110 4145
imp 4140 4146
all 4147
= 3677 114
imp 4149 86
all 4150
imp 4151 86
+ 3333 1
= 4153 150
imp 4154 86
all 4155
imp 4156 86
imp 110 4157
imp 4152 4158
all 4159
all 4160
spec 159 129 697
spec 4161 129 4162
spec 4148 1 4163
spec 4136 5 4164
spec 99 129 697
mp 4126 4165 4166
mp 206 4167 2360
mp 4095 4122 4168
= 445 114
= 1286 1
imp 4171 4105
spec 112 445 697
spec 4172 114 4173
mp 4170 4174 697
mp 4091 4169 4175
mp 4059 4087 4176
mp 3910 4055 4177
mp 3904 697 4178
intro 4179
= 890 129
imp 4181 86
all 4182
imp 4183 86
spec 4182 1 697
= 1045 3905
+ 1 1053
= 4187 1905
= 1053 129
imp 4188 4189
+ 1 3160
= 4191 13
= 3160 5
imp 4192 4193
all 4194
spec 46 414 697
spec 4195 114 4196
spec 4190 129 4197
= 2615 1
+ 1286 414
+ 4096 1053
= 4201 1
* 411 25
* 757 137
= 4204 1
= 4204 890
refl 4203
law 4207
subst 4206 25 5 697 4208
subst 4205 412 3905 697 4209
= 1 4204
* 757 115
+ 4096 890
= 4212 4213
* 903 8
+ 1065 938
= 4215 4216
all 4217
spec 71 411 697
spec 4218 17 4219
spec 4214 1 4220
subst 4211 4203 4200 4221 4208
subst 4202 4203 3905 4210 4222
= 2615 4187
= 1 4096
refl 1286
law 4226
subst 4225 1286 129 697 4227
refl 1045
law 4229
subst 4224 129 1286 4228 4230
subst 4199 4200 3905 4223 4231
mp 4186 4198 4232
mp 3901 4185 4233
intro 4234
mp 4184 697 4235
intro 4236
gen 4237
mp 109 697 4238
intro 4239
dne 4240
mp 3904 697 4241
intro 4242
mp 202 4180 4243
intro 4244
dne 4245
mp 3904 697 4246
intro 4247
gen 4248
mp 3900 697 4249
intro 4250
dne 4251
mp 3861 697 4252
intro 4253
gen 4254
mp 375 697 4255
intro 4256
dne 4257
intro 4258
intro 4259
gen 4260
gen 4261
gen 4262
mp 389 3896 4263
intro 4264
mp 356 697 697
intro 4266
intro 4267
mp 358 697 4268
intro 4269
dne 4270
mp 227 697 697
intro 4272
intro 4273
mp 355 4271 4274
intro 4275
dne 4276
mp 227 697 4277
mp 358 697 2666
intro 4279
dne 4280
mp 346 697 4281
imp 350 346
imp 485 4283
= 67 114
imp 4285 86
all 4286
imp 4287 86
all 4284
imp 4289 86
imp 4288 4290
imp 4291 86
imp 4292 86
imp 2683 4293
mp 4292 697 697
intro 4295
intro 4296
mp 4294 697 4297
intro 4298
dne 4299
mp 4289 697 697
intro 4301
intro 4302
mp 4291 4300 4303
intro 4304
dne 4305
spec 4284 1 4306
mp 350 4307 697
mp 346 4308 697
intro 4309
intro 4310
gen 4311
mp 362 4282 4312
intro 4313
mp 365 4278 4314
intro 4315
intro 4316
gen 4317
gen 4318
gen 4319
mp 372 4265 4320
intro 4321
+ 17 51
+ 4323 1
+ 5 51
= 4324 4325
imp 4326 86
all 4327
imp 4328 86
= 3926 18
imp 4330 86
all 4331
imp 4332 86
= 130 17
imp 4334 86
all 4335
imp 4336 86
imp 4333 4337
all 4338
spec 168 5 697
spec 4339 1 4340
spec 166 51 4341
= 171 4325
imp 4343 86
all 4344
imp 4345 86
= 4324 170
imp 4347 86
all 4348
imp 4349 86
+ 114 51
+ 4351 1
= 4352 250
imp 4353 86
all 4354
imp 4355 86
= 4352 5
imp 4357 86
all 4358
imp 4359 86
imp 789 4360
imp 4356 4361
+ 1 51
+ 129 51
+ 4364 1
= 4365 17
imp 4366 86
all 4367
imp 4368 86
= 4365 5
imp 4370 86
all 4371
imp 4372 86
imp 110 4373
imp 4369 4374
all 4375
spec 127 4325 697
spec 4376 6 4377
spec 4362 4363 4378
= 4325 6
= 4323 1
imp 4381 4360
spec 112 4325 697
spec 4382 6 4383
+ 51 5
= 1 170
= 170 1
spec 1364 51 1365
= 1 4323
s 2895
+ 17 0
s 4391
= 4392 195
refl 4390
law 4394
subst 4393 2895 5 2897 4395
addS 5 0
law 4397
subst 4381 4390 6 4396 4398
refl 4325
law 4400
subst 4389 4325 6 4399 4401
subst 4387 4325 4385 4388 4402
refl 6
law 4404
subst 4386 6 4385 4403 4405
subst 4381 4385 6 4406 4388
mp 4380 4384 4407
mp 4350 4379 4408
= 7 4325
imp 4410 86
all 4411
imp 4412 86
imp 188 789
imp 1790 4414
= 546 17
imp 4416 86
all 4417
imp 4418 86
imp 110 1723
imp 4419 4420
all 4421
spec 127 6 697
spec 4422 195 4423
spec 4415 4363 4424
mp 175 4425 697
= 195 4363
= 6 1
imp 4428 188
spec 112 195 697
spec 4429 4363 4430
= 1 4325
spec 15 1 697
spec 14 51 4433
refl 4363
law 4435
subst 4432 4363 238 4434 4436
= 4325 1
+ 1 0
s 4439
= 4390 195
add0 1
law 4442
refl 4440
law 4444
subst 4441 4439 1 4443 4445
addS 1 0
law 4447
subst 4438 4440 195 4446 4448
subst 4432 4363 195 4449 4436
subst 4428 4363 238 4434 4450
subst 4428 238 4363 4437 4451
mp 4427 4431 4452
mp 4413 4426 4453
mp 4346 4409 4454
mp 4329 4342 4455
intro 4456
gen 4457
gen 4458
mp 342 4322 4459
intro 4460
imp 306 86
all 4462
imp 4463 86
imp 1278 86
all 4465
imp 4466 86
spec 4465 1 697
imp 519 1278
imp 586 1311
all 4470
imp 1413 1338
all 4472
all 4473
spec 310 114 697
spec 4474 17 4475
spec 4471 5 4476
spec 4469 1 4477
mp 277 4478 697
mp 306 4468 4479
intro 4480
mp 4467 697 4481
intro 4482
gen 4483
mp 279 697 4484
intro 4485
dne 4486
mp 4464 697 4487
intro 4488
gen 4489
mp 282 2397 4490
intro 4491
dne 4492
mp 337 697 4493
intro 4494
= 5 5
imp 193 4496
+ 56 17
= 4498 17
imp 4499 86
all 4500
imp 4501 86
imp 4502 86
imp 188 4503
imp 4504 86
imp 242 4505
imp 4506 86
imp 4497 4507
imp 4508 86
spec 335 5 697
intro 715
mp 4497 697 4511
mp 4506 4512 2464
intro 4513
mp 4509 4510 4514
intro 4515
mp 337 697 4516
intro 4517
mp 194 4495 4518
intro 4519
dne 4520
gen 4521
gen 4522
mp 339 4461 4523
intro 4524
mp 289 697 2501
mp 272 697 2492
spec 297 5 697
mp 276 697 1428
intro 4529
dne 4530
mp 274 4528 4531
intro 4532
mp 299 4527 4533
intro 4534
intro 4535
mp 303 4526 4536
intro 4537
intro 4538
gen 4539
gen 4540
gen 4541
gen 4542
mp 311 4525 4543
intro 4544
spec 243 1 697
mp 242 4546 697
imp 1181 86
all 4548
imp 4549 86
imp 1194 86
all 4551
imp 4552 86
subst 313 5 195 697 715
= 7 170
imp 4555 86
all 4556
imp 4557 86
+ 1806 5
= 4559 129
imp 4560 86
all 4561
imp 4562 86
imp 4563 86
imp 4558 4564
imp 4565 86
imp 4566 86
all 4567
spec 267 1 697
spec 266 17 4569
+ 1818 1
= 4571 411
imp 4572 86
imp 769 4573
imp 4574 86
imp 4575 86
all 4576
imp 4577 86
imp 4578 86
all 4579
imp 4580 86
= 7 547
imp 4582 86
all 4583
imp 4584 86
+ 552 1
= 4586 757
imp 4587 86
imp 4585 4588
imp 4589 86
imp 4590 86
all 4591
imp 4592 86
imp 4593 86
all 4594
imp 4595 86
spec 4594 1 697
= 171 250
imp 4598 86
all 4599
imp 4600 86
imp 4601 4561
imp 4602 86
spec 4576 5 697
mp 4601 697 697
mp 4560 4605 697
intro 4606
mp 4603 4604 4607
intro 4608
mp 4578 4597 4609
intro 4610
mp 4596 697 4611
intro 4612
gen 4613
mp 4562 697 4614
intro 4615
dne 4616
intro 4617
mp 4563 697 697
intro 4619
intro 4620
mp 4565 697 4621
intro 4622
dne 4623
mp 4563 4618 4624
intro 4625
mp 4558 697 697
intro 4627
intro 4628
mp 4565 697 4629
intro 4630
dne 4631
mp 4558 4626 4632
intro 4633
mp 4566 4634 697
mp 4581 697 4635
intro 4636
gen 4637
mp 4568 4570 4638
intro 4639
dne 4640
subst 4553 195 5 4554 4641
mp 4550 697 4642
intro 4643
gen 4644
mp 198 4547 4645
intro 4646
dne 4647
intro 4648
gen 4649
gen 4650
mp 286 4545 4651
intro 4652
= 256 170
imp 4654 86
all 4655
imp 4656 86
imp 4657 86
imp 254 4658
imp 4659 86
imp 4660 86
all 4661
imp 4662 86
imp 266 4663
all 4664
= 4559 0
imp 4666 86
all 4667
imp 4668 86
imp 4669 86
imp 4558 4670
imp 4671 86
imp 4672 86
all 4673
imp 4674 86
ind 266
+ 55 0
= 4677 0
imp 4678 86
all 4679
imp 4680 86
imp 4681 86
imp 248 4682
imp 4683 86
spec 4673 0 697
spec 248 1 697
mp 248 697 4686
* 195 0
+ 4688 0
= 4689 0
spec 4679 0 697
* 6 0
+ 4692 0
= 4693 1
mul0 195
law 4695
add0 4688
law 4697
subst 4694 4688 0 4696 4698
mp 4690 4691 4699
intro 4700
mp 4681 4687 4701
intro 4702
mp 4684 4685 4703
intro 4704
mp 4675 4676 4705
+ 555 5
= 4707 250
imp 4708 86
all 4709
imp 4710 86
imp 4711 86
imp 769 4712
imp 4713 86
imp 4714 86
all 4715
imp 4716 86
mp 260 697 697
intro 4718
intro 4719
mp 262 697 4720
intro 4721
dne 4722
* 547 1
+ 4724 5
= 4725 545
imp 4726 86
all 4727
imp 4728 86
imp 4729 86
imp 4585 4730
imp 4731 86
imp 4732 86
all 4733
imp 4734 86
= 6 250
imp 4736 86
s 170
+ 4738 1
= 4739 545
imp 4740 86
all 4741
imp 4742 86
+ 555 170
= 4744 250
imp 4745 86
all 4746
imp 4747 86
imp 4748 86
imp 4743 4749
imp 4750 86
spec 4733 6 697
= 171 545
imp 4753 86
all 4754
imp 4755 86
imp 4387 86
s 250
+ 4758 1
= 4759 5
imp 4760 86
all 4761
imp 4762 86
imp 4757 4763
imp 789 4764
spec 212 6 697
spec 4765 250 4766
mp 4756 4767 697
mp 4737 4768 697
mp 4743 697 4769
+ 255 6
= 4771 170
spec 4746 1 697
+ 552 170
= 4774 1
s 256
+ 552 17
s 4777
= 4778 195
refl 4776
law 4780
subst 4779 256 17 697 4781
addS 255 5
law 4783
subst 4775 4776 170 4782 4784
mp 4772 4773 4785
intro 4786
mp 4748 4770 4787
intro 4788
mp 4751 4752 4789
intro 4790
mp 4735 697 4791
intro 4792
+ 555 0
= 4794 250
imp 4795 86
all 4796
imp 4797 86
imp 4798 86
imp 1719 4799
imp 4800 86
spec 4733 0 697
spec 248 114 697
mp 1719 697 4803
* 250 195
+ 4805 0
= 4806 170
spec 4796 195 697
+ 2239 0
= 4809 1
+ 255 250
= 2082 1
+ 61 1
+ 61 170
= 4813 4814
= 1 545
subst 4386 6 250 697 4405
refl 250
law 4818
subst 4816 250 6 4817 4819
+ 55 6
refl 4821
law 4822
subst 4815 6 250 4820 4823
subst 4812 4771 170 4785 4824
mulS 250 1
law 4826
add0 4805
law 4828
subst 4810 4805 4811 4827 4829
subst 4810 4811 170 4825 4830
mp 4807 4808 4831
intro 4832
mp 4798 4804 4833
intro 4834
mp 4801 4802 4835
intro 4836
mp 4735 697 4837
intro 4838
mp 4737 4793 4839
intro 4840
dne 4841
mp 4735 697 4842
intro 4843
gen 4844
mp 259 4723 4845
intro 4846
dne 4847
intro 4848
mp 254 697 697
intro 4850
intro 4851
mp 262 697 4852
intro 4853
dne 4854
mp 254 4849 4855
mp 4717 697 4856
intro 4857
gen 4858
mp 265 697 4859
intro 4860
dne 4861
intro 4862
gen 4863
mp 4665 4706 4864
gen 4865
mp 268 4653 4866
intro 4867
gen 2488
mp 249 4868 4869
intro 4870
spec 200 1 697
mp 194 4872 2462
intro 4873
gen 4874
mp 244 4871 4875
intro 4876
spec 94 1 697
mp 94 697 4878
spec 89 1 697
mp 89 697 4880
intro 697
intro 4882
gen 4883
mp 230 4881 4884
intro 4885
mp 233 4879 4886
intro 4887
gen 4888
mp 237 4877 4889
intro 4890
spec 216 1 697
spec 215 0 4892
mp 221 4893 697
mp 104 4894 2391
intro 4895
gen 4896
mp 223 4891 4897
intro 4898
= 171 17
imp 4900 86
all 4901
imp 4902 86
spec 183 5 697
spec 4422 1 4423
spec 791 5 4905
imp 589 789
imp 123 4907
spec 212 5 697
spec 4908 1 4909
mp 110 4910 697
mp 189 4911 697
mp 188 4906 4912
mp 206 4913 697
mp 4903 4904 4914
intro 4915
dne 4916
intro 4917
intro 4918
gen 4919
gen 4920
mp 217 4899 4921
intro 4922
mp 194 4872 697
= 546 114
imp 4925 86
all 4926
imp 4927 86
spec 4926 1 697
+ 545 5
= 4930 1
= 1 135
refl 137
law 4933
subst 4932 137 17 697 4934
subst 288 17 137 4935 2496
= 4930 130
+ 51 3421
+ 114 195
+ 129 6
= 1 4940
= 4940 1
+ 114 238
+ 129 4385
= 4944 1
+ 51 115
+ 51 3773
= 4947 238
spec 2981 1 2982
refl 4946
law 4950
subst 4948 115 3421 4949 4951
+ 129 238
+ 51 130
= 4953 4954
+ 411 8
+ 5 1768
= 4956 4957
all 4958
spec 34 114 697
spec 4959 51 4960
spec 4955 1 4961
subst 4945 4946 4938 4952 4962
= 4940 130
refl 4939
law 4965
subst 4964 195 238 4451 4966
subst 4942 4943 4938 4963 4967
subst 4941 4939 4938 4968 4966
+ 51 114
+ 4970 1
+ 51 129
+ 4972 5
= 4973 1
+ 4972 1
= 4975 4954
+ 4385 1
+ 51 8
= 4977 4978
all 4979
spec 23 51 697
spec 4980 114 4981
spec 4976 1 4982
subst 4974 4946 4938 4952 4983
= 4930 13
= 545 1
spec 2981 51 2982
= 1 4364
= 4364 1
s 1225
+ 129 0
s 4991
= 4992 195
refl 4990
law 4994
subst 4993 1225 114 1227 4995
addS 114 0
law 4997
subst 4989 4990 250 4996 4998
refl 4351
law 5000
subst 4988 4351 250 4999 5001
subst 4986 4351 4970 4987 5002
refl 567
law 5004
subst 4985 250 4970 5003 5005
subst 4931 4971 4938 4984 5006
subst 4931 4938 4939 4969 5007
subst 4937 195 5 4554 5008
subst 4931 137 17 4936 5009
mp 782 4929 5010
intro 5011
mp 4928 697 5012
intro 5013
gen 5014
mp 198 4924 5015
intro 5016
dne 5017
mp 785 697 5018
intro 5019
= 114 115
= 1 1225
add0 17
law 5023
refl 4391
law 5025
subst 5022 4391 17 5024 5026
subst 5021 0 1 2460 5027
subst 1497 25 5 697 5028
mp 37 697 5029
intro 5030
dne 5031
mp 785 697 5032
intro 5033
mp 194 5020 5034
intro 5035
dne 5036
mp 785 697 5037
intro 5038
gen 5039
mp 109 697 5040
intro 5041
dne 5042
intro 5043
intro 5044
gen 5045
gen 5046
mp 213 4923 5047
intro 5048
imp 188 86
= 8 170
imp 5051 86
all 5052
imp 5053 86
imp 5050 5054
all 5055
imp 208 5056
all 5057
imp 104 86
imp 5059 221
all 5060
ind 208
mp 104 697 2391
intro 5063
dne 5064
intro 5065
gen 5066
mp 5061 5062 5067
= 8 545
imp 5069 86
all 5070
imp 5071 86
spec 177 1 697
spec 176 17 5073
imp 779 86
imp 5075 751
spec 5076 1 697
imp 779 1751
spec 177 17 697
spec 5078 1 5079
mp 123 5080 697
subst 1723 195 5 4554 5081
mp 785 697 5082
intro 5083
mp 2352 5077 5084
mp 2356 5074 5085
subst 5072 195 5 4554 5086
mp 675 697 5087
intro 5088
gen 5089
mp 198 4924 5090
intro 5091
dne 5092
mp 5054 697 5093
intro 5094
= 8 250
imp 5096 86
all 5097
imp 5098 86
spec 104 6 697
subst 5099 0 1 2460 5100
mp 5054 697 5101
intro 5102
mp 194 5095 5103
intro 5104
dne 5105
intro 5106
gen 5107
intro 5108
gen 5109
mp 5058 5068 5110
mp 209 5049 5111
intro 5112
= 195 0
imp 5114 86
= 6 195
imp 5116 86
all 5117
imp 5118 86
imp 5115 5119
imp 200 5120
all 5121
imp 2438 86
= 0 195
imp 5124 86
all 5125
imp 5126 86
imp 5123 5127
ind 200
mp 2438 697 817
intro 5130
dne 5131
intro 5132
mp 5128 5129 5133
= 195 195
spec 5117 1 697
refl 195
law 5137
mp 5135 5136 5138
intro 5139
intro 5140
intro 5141
gen 5142
mp 5122 5134 5143
mp 201 5113 5144
intro 5145
mp 188 4906 697
spec 112 1 697
spec 111 5 5148
subst 313 5 1 697 715
mp 726 5149 5150
mp 206 5147 5151
mp 4903 4904 5152
intro 5153
intro 5154
gen 5155
gen 5156
mp 192 5146 5157
intro 5158
nz 1
law 5160
+ 5 195
= 5162 2895
+ 1 6
= 5164 4439
= 6 0
imp 5165 5166
+ 1 170
= 5168 13
= 170 5
imp 5169 5170
all 5171
spec 46 195 697
spec 5172 0 5173
spec 5167 5 5174
+ 17 6
= 5176 1
+ 170 5
= 5178 1
= 1 4391
refl 2895
law 5181
subst 5180 2895 5 2897 5182
subst 5179 5 2895 5183 697
+ 51 13
= 1 5178
+ 51 17
+ 5187 5
= 5188 1
+ 51 18
= 5190 238
refl 4978
law 5192
subst 5191 8 13 3887 5193
+ 5187 1
+ 51 25
= 5195 5196
spec 4980 5 4981
spec 5197 1 5198
subst 5189 4978 5185 5194 5199
= 5178 13
refl 7
law 5202
subst 5201 6 4385 4403 5203
subst 5179 4977 5185 5200 5204
subst 5186 7 5185 5205 5203
+ 5 238
+ 17 4385
= 5208 1
+ 17 238
= 5210 5196
+ 114 8
+ 5 115
= 5212 5213
all 5214
spec 34 5 697
spec 5215 51 5216
spec 5211 1 5217
subst 5209 4978 5185 5194 5218
= 5176 25
refl 5162
law 5221
subst 5220 195 238 4451 5222
subst 5177 5207 5185 5219 5223
subst 5177 5185 7 5206 5224
subst 5177 7 2895 5184 5225
mp 5163 5175 5226
mp 5114 5161 5227
mp 86 697 5228
intro 5229
gen 5230
mp 181 697 5231
intro 5232
dne 5233
intro 5234
gen 5235
mp 184 5159 5236
intro 5237
spec 1788 1 697
+ 250 5
= 5240 195
= 1 137
refl 25
law 5243
subst 5242 25 5 697 5244
subst 313 5 25 5245 715
= 5240 1
+ 51 42
s 25
s 137
= 1 5250
= 5250 1
+ 42 51
+ 3386 51
= 5254 1
+ 1 5187
= 5207 4978
spec 34 1 697
spec 33 51 5258
spec 5257 17 5259
+ 1 4323
+ 5 4351
= 5262 8
spec 3422 51 3423
refl 5261
law 5265
subst 5263 4323 5187 5264 5266
+ 3386 1
= 5268 5213
spec 23 1 697
spec 22 17 5270
spec 5269 51 5271
subst 5255 5261 5256 5267 5272
subst 5255 5256 5248 5260 5273
s 42
= 1 5254
+ 42 0
s 5277
+ 3386 0
s 5279
= 5280 195
add0 42
law 5282
refl 5278
law 5284
subst 5281 5277 42 5283 5285
addS 42 0
law 5287
subst 5255 5278 5275 5286 5288
refl 5253
law 5290
subst 5276 5253 5275 5289 5291
= 5250 195
refl 5249
law 5294
subst 5293 25 42 3424 5295
subst 5252 5275 5253 5292 5296
subst 5252 5253 5248 5274 5297
subst 5251 5249 5248 5298 5295
+ 4970 5
= 5300 1
+ 51 137
= 5302 238
refl 5196
law 5304
subst 5303 25 42 3424 5305
= 4971 4946
spec 4980 17 4981
spec 5307 1 5308
subst 5301 5196 5248 5306 5309
= 5240 13
= 250 1
= 1 4351
= 4351 1
= 4990 195
refl 4392
law 5316
subst 5315 4391 17 5024 5317
addS 17 0
law 5319
subst 5314 4392 170 5318 5320
refl 4323
law 5322
subst 5313 4323 170 5321 5323
subst 5312 4323 5187 5264 5324
refl 171
law 5326
subst 5311 170 5187 5325 5327
subst 5247 5195 5248 5310 5328
subst 5247 5248 5249 5299 5329
subst 5241 25 5 5246 5330
mp 172 5239 5331
intro 5332
mp 1790 697 5333
intro 5334
gen 5335
mp 109 697 5336
intro 5337
dne 5338
intro 5339
gen 5340
gen 5341
mp 178 5238 5342
intro 5343
spec 132 1 697
+ 115 5
= 5346 18
= 3926 115
= 3773 114
imp 5348 5349
+ 411 17
+ 5351 1
= 5352 8
= 5351 5
imp 5353 5354
all 5355
spec 40 115 697
spec 5356 17 5357
spec 5350 5 5358
+ 3773 17
= 5360 1
+ 1 3386
+ 135 5
= 1 5363
= 5363 1
+ 3688 5
= 5366 1
+ 5 3421
spec 5215 1 5216
spec 32 114 5369
+ 17 3773
= 5371 25
refl 5213
law 5373
subst 5372 115 3421 4949 5374
+ 3688 1
+ 17 130
= 5376 5377
= 161 5212
all 5379
spec 23 5 697
spec 5380 114 5381
spec 5378 1 5382
subst 5367 5213 5368 5375 5383
subst 5367 5368 5362 5370 5384
= 5363 13
refl 161
law 5387
subst 5386 137 3386 3713 5388
subst 5365 5268 5362 5385 5389
subst 5364 161 5362 5390 5388
+ 3421 5
+ 5 129
+ 5393 17
= 5394 1
+ 1 137
+ 5 135
= 5397 8
refl 5396
law 5399
subst 5398 137 3386 3713 5400
+ 5393 1
+ 5 130
= 5402 5403
spec 22 114 5270
spec 5404 5 5405
subst 5395 5396 5362 5401 5406
= 5360 42
refl 5346
law 5409
subst 5408 115 3421 4949 5410
subst 5361 5392 5362 5407 5411
subst 5361 5362 161 5391 5412
subst 5361 161 18 697 5413
mp 5347 5359 5414
mp 116 5345 5415
intro 5416
mp 134 697 5417
intro 5418
gen 5419
mp 164 697 5420
intro 5421
dne 5422
intro 5423
gen 5424
gen 5425
gen 5426
mp 169 5344 5427
intro 5428
* 411 114
+ 5430 1
= 5431 148
imp 5432 86
all 5433
imp 5434 86
* 757 129
+ 5436 1
= 5437 5430
imp 5438 86
all 5439
imp 5440 86
+ 2987 447
+ 5430 5442
= 5443 148
spec 5439 5442 697
* 17 129
+ 5446 61
+ 5436 5447
= 5448 1355
+ 757 17
= 1 5450
refl 3937
law 5452
subst 5451 3937 129 697 5453
subst 1299 129 3937 5454 1919
* 5450 5
+ 5446 5456
+ 5436 5457
* 5450 1
= 5458 5459
= 1 3773
refl 115
law 5462
subst 5461 115 17 697 5463
subst 288 17 115 5464 2496
= 5458 1
* 114 411
+ 2987 5467
+ 1976 5468
+ 61 5469
* 3937 115
* 5450 3773
= 1 5472
= 5472 1
+ 5 411
* 5475 3421
+ 17 757
* 5477 5393
= 5478 1
+ 61 2987
+ 1976 5467
+ 5480 5481
+ 3133 5446
* 129 757
+ 3128 5484
+ 5483 5485
= 5486 1
+ 2987 5481
+ 61 5488
+ 5446 5485
+ 3133 5490
+ 3133 1
= 5491 5492
+ 3128 1
+ 5446 5494
+ 5446 1
+ 3128 5496
= 5495 5497
+ 5467 8
+ 5467 1
+ 5 5500
= 5499 5501
all 5502
spec 34 2987 697
spec 5503 1976 5504
spec 5498 5467 5505
refl 5489
law 5507
subst 5493 5488 5469 5506 5508
+ 5483 1
+ 3133 5496
= 5510 5511
+ 3135 5
+ 5513 1
+ 3135 8
= 5514 5515
all 5516
spec 23 61 697
spec 5517 2987 5518
spec 5512 5481 5519
subst 5487 5489 5470 5509 5520
* 5 3421
* 411 3421
+ 5522 5523
* 17 5393
* 757 5393
+ 5525 5526
= 5527 1
+ 5480 5523
+ 5483 5526
= 5530 5510
= 5526 1
+ 414 5430
+ 1053 5436
= 5534 1
+ 1976 5430
+ 3128 5436
= 5537 5494
= 890 3000
spec 63 411 697
spec 5539 114 5540
refl 5536
law 5542
subst 5538 5430 5467 5541 5543
+ 1 5436
= 5534 5545
spec 5539 1 5540
refl 5533
law 5548
subst 5546 414 1976 5547 5549
subst 5535 5536 5481 5544 5550
* 757 8
+ 1053 890
= 5552 5553
spec 4218 1 4219
spec 5554 114 5555
subst 5532 5533 5481 5551 5556
refl 5529
law 5558
subst 5531 5523 5481 5557 5559
+ 1 5526
= 5527 5561
= 5525 1
+ 56 2987
+ 66 5446
+ 1 5446
= 5565 5566
= 67 1351
spec 63 5 697
spec 5568 1 5569
refl 5564
law 5571
subst 5567 56 61 5570 5572
* 114 8
+ 150 294
= 5574 5575
all 5576
spec 71 5 697
spec 5577 1 5578
spec 69 114 5579
subst 5563 5564 5480 5573 5580
refl 5524
law 5582
subst 5562 5522 5480 5581 5583
subst 5528 5529 5482 5560 5584
* 5477 1
+ 67 890
= 5586 5587
* 137 1
+ 294 56
= 5589 5590
all 5591
spec 77 5 697
spec 5592 411 5593
spec 5588 3421 5594
subst 5479 5524 5482 5585 5595
subst 5479 5482 5470 5521 5596
* 5475 115
* 5477 3773
= 5599 5586
refl 5598
law 5601
subst 5600 115 3421 4949 5602
* 1 3773
= 5472 5604
spec 3493 5 3494
refl 5471
law 5607
subst 5605 3937 5475 5606 5608
subst 5474 5598 5476 5603 5609
subst 5474 5476 5470 5597 5610
subst 5473 5471 5470 5611 5608
+ 1976 2987
+ 61 5613
+ 5467 5614
+ 3128 5446
+ 3133 5616
+ 5484 5617
= 5618 1
+ 5467 5613
+ 61 5620
+ 5484 5616
+ 3133 5622
= 5623 5492
= 5622 1
+ 5467 2987
+ 1976 5626
+ 5484 5446
+ 3128 5628
= 5629 5494
+ 5484 1
+ 1 5484
= 5631 5632
spec 15 5467 697
spec 5633 2987 5634
refl 5627
law 5636
subst 5630 5626 5468 5635 5637
+ 5484 5494
+ 3128 5631
= 5639 5640
* 411 903
+ 5642 8
+ 5642 1
+ 5 5644
= 5643 5645
all 5646
spec 34 5467 697
spec 5647 1976 5648
spec 5641 2987 5649
subst 5625 5627 5469 5638 5650
refl 5621
law 5652
subst 5624 5620 5469 5651 5653
+ 5484 5492
+ 3133 5631
= 5655 5656
spec 5647 61 5648
spec 5657 5613 5658
subst 5619 5621 5470 5654 5659
* 3937 1
+ 2987 5661
+ 5467 5662
+ 5484 5457
= 5664 5631
= 5457 1
+ 61 1976
+ 2987 5667
+ 3133 3128
+ 5446 5669
= 5670 1
+ 2987 1976
+ 61 5672
+ 5446 3128
+ 3133 5674
= 5675 5492
= 5496 5566
spec 15 2987 697
spec 5677 1976 5678
refl 5673
law 5680
subst 5676 5672 5613 5679 5681
+ 5446 5492
= 5683 5511
spec 5503 61 5504
spec 5684 1976 5685
subst 5671 5673 5614 5682 5686
= 5457 5496
= 5456 1
* 5475 1
* 5477 5
= 5691 1
+ 56 414
+ 66 1053
= 5694 1
+ 61 414
+ 3133 1053
= 5697 5492
refl 5696
law 5699
subst 5698 414 1976 5547 5700
= 5694 4187
refl 5693
law 5703
subst 5702 56 61 5570 5704
subst 5695 5696 5667 5701 5705
spec 5588 1 5594
subst 5692 5693 5667 5706 5707
= 5456 61
refl 5661
law 5710
subst 5709 3937 5475 5606 5711
subst 5689 5690 5667 5708 5712
refl 5662
law 5714
subst 5688 5661 5667 5713 5715
subst 5666 5668 5614 5687 5716
refl 5663
law 5718
subst 5665 5662 5614 5717 5719
+ 1 5457
= 5458 5721
+ 5430 5662
refl 5723
law 5724
subst 5722 5430 5467 5541 5725
subst 5466 5663 5615 5720 5726
subst 5466 5615 5470 5660 5727
subst 5466 5470 5471 5612 5728
subst 5460 115 17 5465 5729
subst 5449 3937 129 5455 5730
mp 5444 5445 5731
intro 5732
mp 5441 697 5733
intro 5734
gen 5735
mp 118 697 5736
intro 5737
dne 5738
mp 5435 697 5739
intro 5740
gen 5741
mp 133 697 5742
intro 5743
dne 5744
intro 5745
intro 5746
gen 5747
gen 5748
gen 5749
gen 5750
mp 160 5429 5751
intro 5752
+ 411 114
+ 5754 1
= 5755 135
imp 5756 86
all 5757
imp 5758 86
+ 757 129
+ 5760 1
= 5761 5754
imp 5762 86
all 5763
imp 5764 86
+ 5754 8
= 5766 135
spec 5763 8 697
+ 5760 18
= 5769 3421
+ 5450 1
= 5769 5771
= 5769 1
+ 114 411
+ 5 5774
+ 1 5775
+ 3937 115
+ 5450 3773
= 1 5778
= 5778 1
+ 5475 3421
+ 5477 5393
= 5782 1
+ 1 5774
+ 5 5784
spec 32 5774 5369
+ 411 3421
+ 5 5787
+ 757 5393
+ 17 5789
= 5790 25
= 5789 1
+ 1 5754
+ 5 5760
= 5794 8
spec 3493 114 3494
refl 5793
law 5797
subst 5795 5754 5774 5796 5798
+ 903 8
+ 5 3622
= 5800 5801
all 5802
spec 34 411 697
spec 5803 1 5804
spec 3377 114 5805
subst 5792 5793 5784 5799 5806
refl 5788
law 5808
subst 5791 5787 5784 5807 5809
+ 5477 1
+ 17 1773
= 5811 5812
spec 5380 411 5381
spec 5813 3421 5814
subst 5783 5788 5785 5810 5815
subst 5783 5785 5776 5786 5816
+ 5475 115
+ 5477 3773
= 5819 5811
refl 5818
law 5821
subst 5820 115 3421 4949 5822
+ 1 3773
= 5778 5824
refl 5777
law 5826
subst 5825 3937 5475 5606 5827
subst 5780 5818 5781 5823 5828
subst 5780 5781 5776 5817 5829
subst 5779 5777 5776 5830 5827
+ 5774 13
+ 129 757
+ 5833 3853
= 5834 1
+ 1 5475
+ 114 5836
+ 5 5477
+ 129 5838
= 5839 1
+ 114 5475
+ 1 5841
+ 129 5477
+ 5 5843
= 5844 8
+ 129 25
= 5846 5377
spec 4959 5 4960
spec 5847 411 5848
refl 5842
law 5850
subst 5845 5841 5775 5849 5851
+ 129 8
= 5853 5403
spec 4959 1 4960
spec 5854 5475 5855
subst 5840 5842 5776 5852 5856
+ 411 13
+ 114 5858
+ 757 3853
+ 129 5860
= 5861 130
= 5860 1
+ 1 3937
+ 5 5450
= 5865 8
refl 5864
law 5867
subst 5866 3937 5475 5606 5868
spec 3377 5 5805
subst 5863 5864 5836 5869 5870
refl 5859
law 5872
subst 5862 5858 5836 5871 5873
+ 5833 1
+ 129 1773
= 5875 5876
= 3938 4956
all 5878
spec 23 114 697
spec 5879 411 5880
spec 5877 13 5881
subst 5835 5859 5837 5874 5882
subst 5835 5837 5776 5857 5883
+ 5774 8
+ 5833 18
= 5886 5875
refl 5885
law 5888
subst 5887 8 13 3887 5889
+ 1 18
= 5769 5891
refl 5766
law 5893
subst 5892 5754 5774 5796 5894
subst 5773 5885 5832 5890 5895
subst 5773 5832 5776 5884 5896
subst 5773 5776 5777 5831 5897
subst 5772 115 17 5465 5898
subst 5770 3937 129 5455 5899
mp 5767 5768 5900
intro 5901
mp 5765 697 5902
intro 5903
gen 5904
mp 118 697 5905
intro 5906
dne 5907
mp 5759 697 5908
intro 5909
gen 5910
mp 133 697 5911
intro 5912
dne 5913
intro 5914
intro 5915
gen 5916
gen 5917
gen 5918
gen 5919
mp 147 5753 5920
intro 5921
= 5853 17
spec 1770 8 697
+ 411 18
= 5925 1
= 5925 13
= 1 5351
refl 3773
law 5929
subst 5928 3773 114 697 5930
refl 114
law 5932
subst 1135 114 3773 5931 5933
+ 1 5393
+ 5351 5
= 1 5936
= 5936 1
+ 17 411
+ 5939 5
= 5940 1
+ 5 1905
spec 32 129 5369
+ 17 3937
= 5944 25
spec 3120 1 3121
refl 5403
law 5947
subst 5945 130 1905 5946 5948
+ 5939 1
+ 17 1768
= 5950 5951
spec 5380 129 5381
spec 5952 1 5953
subst 5941 5403 5942 5949 5954
subst 5941 5942 5935 5943 5955
= 5936 13
spec 3120 5 3121
refl 3926
law 5959
subst 5957 3773 5393 5958 5960
subst 5938 5402 5935 5956 5961
subst 5937 3926 5935 5962 5960
+ 129 13
+ 411 3853
= 5965 1
+ 5 5351
= 5967 8
refl 5824
law 5969
subst 5968 3773 5393 5958 5970
spec 3378 1 3379
spec 4958 5 5972
subst 5966 5824 5935 5971 5973
= 5925 1768
refl 5853
law 5976
subst 5975 8 13 3887 5977
subst 5926 5964 5935 5974 5978
subst 5926 5935 3926 5963 5979
subst 5927 3773 114 5934 5980
subst 5926 115 17 5465 5981
mp 5923 5924 5982
intro 5983
mp 1772 697 5984
intro 5985
gen 5986
mp 118 697 5987
intro 5988
dne 5989
mp 4337 697 5990
intro 5991
gen 5992
mp 118 697 5993
intro 5994
dne 5995
intro 5996
intro 5997
gen 5998
gen 5999
gen 6000
mp 128 5922 6001
intro 6002
= 2895 1
spec 108 0 697
= 4391 1
subst 6006 5 1 697 2897
mp 6004 6005 6007
intro 6008
intro 6009
gen 6010
gen 6011
mp 113 6003 6012
intro 6013
spec 102 1 697
mp 3 6015 1443
intro 6016
gen 6017
mp 105 6014 6018
intro 6019
= 4439 1
spec 97 0 697
mp 6021 6022 4443
intro 6023
gen 6024
mp 100 6020 6025
intro 6026
* 1 0
= 6028 0
spec 92 0 697
mul0 1
law 6031
mp 6029 6030 6032
intro 6033
gen 6034
mp 95 6027 6035
intro 6036
spec 87 51 697
spec 53 1 697
mp 53 6038 6039
intro 6040
gen 6041
mp 90 6037 6042
intro 6043
* 66 195
* 5 195
* 17 6046
= 6045 6047
imp 81 6048
all 6049
* 56 0
* 5 6028
= 6051 6052
ind 81
* 66 0
= 6055 1
= 1214 67
= 1 2440
refl 6028
law 6059
subst 6058 6028 0 6032 6060
refl 2440
law 6062
subst 6057 0 6028 6061 6063
= 1 1214
mul0 5
law 6066
subst 6065 2440 0 6067 6063
subst 808 2440 6052 6064 6068
mul0 56
law 6070
subst 6056 0 6052 6069 6071
mp 6053 6054 6072
* 514 6
= 6074 1
+ 79 66
* 514 5
+ 6077 514
= 6078 1
+ 80 66
* 114 66
+ 6081 514
= 6082 1
+ 56 5
* 17 6084
+ 66 17
* 114 6086
= 6087 294
* 17 6
= 1 6089
mulS 5 1
law 6091
refl 6046
law 6093
subst 6090 6046 6084 6092 6094
refl 6085
law 6096
subst 6088 6084 6046 6095 6097
= 1 6087
* 114 273
+ 6081 294
= 6100 6101
* 129 8
+ 445 447
= 6103 6104
all 6105
spec 71 17 697
spec 6106 56 6107
spec 6102 5 6108
subst 6099 6085 6080 6109 6097
subst 6083 6085 6047 6098 6110
+ 1 514
= 6078 6112
refl 6076
law 6114
subst 6113 79 80 697 6115
subst 6079 6080 6047 6111 6116
mulS 66 1
law 6118
subst 6075 6076 6047 6117 6119
intro 6120
gen 6121
mp 6050 6073 6122
gen 6123
gen 6124
mp 84 6044 6125
intro 6126
* 3897 5
= 6128 1
* 1 18
* 5 3897
= 6131 1
+ 1351 61
+ 2987 3133
= 6134 1
+ 67 61
+ 150 3133
= 6137 1174
spec 63 1 697
spec 62 5 6139
refl 6136
law 6141
subst 6138 61 56 6140 6142
+ 1 3133
= 6134 6144
spec 62 17 6139
refl 6133
law 6147
subst 6145 1351 67 6146 6148
subst 6135 6136 74 6143 6149
* 5 115
+ 2987 56
= 6151 6152
spec 71 1 697
spec 70 17 6154
spec 6153 5 6155
subst 6132 6133 74 6150 6156
* 3897 1
* 1 3897
= 6158 6159
spec 63 18 697
spec 6160 1 6161
subst 6129 6130 74 6157 6162
gen 6163
gen 6164
gen 6165
mp 78 6127 6166
intro 6167
* 17 5162
* 17 195
+ 66 6170
= 6169 6171
imp 69 6172
all 6173
* 5 4439
+ 56 2440
= 6175 6176
ind 69
* 17 2895
= 6179 1
= 66 1
+ 56 0
+ 66 0
= 6183 273
refl 6182
law 6185
subst 6184 0 2440 6068 6186
= 1 6183
add0 56
law 6189
subst 6188 6182 56 6190 6186
subst 6181 6182 6176 6187 6191
= 6179 67
refl 6175
law 6194
subst 6193 4439 1 4443 6195
subst 6180 56 6176 6192 6196
mp 6177 6178 6197
* 114 5176
= 6199 1
* 17 9
s 18
* 114 6202
= 6203 1
+ 65 17
* 114 18
+ 6206 114
= 6207 1
+ 68 17
+ 514 150
+ 6210 114
= 6211 1
+ 67 17
+ 66 6213
+ 150 114
+ 514 6215
= 6216 515
* 114 6
= 1 6218
mulS 17 1
law 6220
refl 6170
law 6222
subst 6219 6170 6213 6221 6223
refl 6214
law 6225
subst 6217 6213 6170 6224 6226
+ 6210 1
+ 514 1174
= 6228 6229
+ 1504 1
+ 572 8
= 6231 6232
all 6233
spec 23 66 697
spec 6234 67 6235
spec 6230 17 6236
subst 6212 6214 6171 6227 6237
= 6207 3421
refl 6205
law 6240
subst 6239 65 68 697 6241
subst 6208 6209 6171 6238 6242
mulS 17 8
law 6244
subst 6204 6205 6171 6243 6245
= 6199 294
addS 5 1
law 6248
refl 6169
law 6250
subst 6247 5162 9 6249 6251
subst 6200 6201 6171 6246 6252
intro 6253
gen 6254
mp 6174 6198 6255
gen 6256
gen 6257
mp 72 6168 6258
intro 6259
* 195 5
= 6046 6261
imp 62 6262
all 6263
= 6028 48
ind 62
= 2440 1
= 1 1446
spec 49 1 697
refl 48
law 6270
subst 6268 48 0 6269 6271
subst 6267 0 48 6272 6032
mp 6265 6266 6273
= 6089 1
= 6086 1
+ 61 5
* 6 17
= 1 6278
spec 59 1 697
spec 58 5 6280
refl 6261
law 6282
subst 6279 6261 6277 6281 6283
= 6086 42
refl 6084
law 6286
subst 6285 56 61 697 6287
subst 6276 6277 6261 6284 6288
subst 6275 6084 6261 6289 6092
intro 6290
gen 6291
mp 6264 6274 6292
gen 6293
mp 64 6260 6294
intro 6295
* 6 195
+ 6046 195
= 6297 6298
imp 58 6299
all 6300
+ 6028 0
= 4688 6302
ind 58
= 4692 1
+ 2440 0
= 1 6306
add0 6028
law 6308
refl 6302
law 6310
subst 6307 6302 6028 6309 6311
subst 808 6028 6302 6312 6061
subst 6305 0 6302 6313 4696
mp 6303 6304 6314
* 170 6
= 6316 1
+ 1803 170
= 6318 1
+ 57 6
+ 66 5
+ 6321 170
= 6322 1
+ 57 5
s 6324
+ 6321 17
s 6326
= 6327 1
+ 6084 1
s 6329
+ 6086 5
s 6331
= 6332 1
+ 6084 195
+ 6086 6
= 6335 5164
refl 6334
law 6337
subst 6336 6084 6046 6095 6338
= 1 6335
addS 6084 1
law 6341
subst 6340 6334 6330 6342 6338
subst 6333 6334 6298 6339 6343
= 6327 195
+ 6321 1
+ 273 5
= 6346 6347
+ 1434 1
+ 515 5
= 6349 6350
all 6351
spec 29 56 697
spec 6352 1 6353
spec 6348 5 6354
refl 6325
law 6356
subst 6345 6324 6329 6355 6357
subst 6328 6330 6298 6344 6358
addS 57 5
law 6360
subst 6323 6325 6298 6359 6361
= 6318 5168
subst 6363 55 57 697 4823
subst 6319 6320 6298 6362 6364
mulS 6 1
law 6366
subst 6317 4821 6298 6365 6367
intro 6368
gen 6369
mp 6301 6315 6370
gen 6371
mp 60 6296 6372
intro 6373
* 5 51
= 6375 1
+ 6028 1
+ 2440 5
= 6378 1
= 6378 13
refl 6377
law 6381
subst 6380 6028 0 6032 6382
subst 6379 2 1 1443 6383
mulS 1 0
law 6385
subst 6376 6377 1 6384 6386
gen 6387
mp 54 6374 6388
intro 6389
* 0 195
= 6391 0
imp 49 6392
all 6393
* 0 0
= 6395 0
ind 49
mul0 0
law 6398
mp 6396 6397 6399
* 0 6
= 6401 1
+ 48 0
+ 1446 0
= 6404 1
add0 48
law 6406
subst 6405 48 0 697 6407
mulS 0 1
law 6409
subst 6402 6403 0 6408 6410
intro 6411
gen 6412
mp 6394 6400 6413
mp 50 6390 6414
intro 6415
= 115 25
= 114 17
imp 6417 6418
= 130 8
imp 6420 1523
all 6421
spec 40 17 697
spec 6422 5 6423
spec 6419 1 6424
= 137 1
= 3386 1
spec 14 5 4433
subst 6427 13 8 6428 697
subst 6426 42 8 6429 3424
mp 36 6425 6430
intro 6431
gen 6432
gen 6433
gen 6434
mp 47 6416 6435
intro 6436
+ 17 195
= 6438 5162
imp 6439 37
imp 38 6440
all 6441
= 2895 4439
imp 6443 106
ind 38
subst 6006 4439 1 4443 697
subst 588 2895 1 6446 5183
intro 6447
mp 6444 6445 6448
= 5249 9
inj 25 8
law 6451
+ 114 6
= 6453 1
subst 6454 5162 9 6249 697
= 1 6453
addS 17 1
law 6457
refl 6438
law 6459
subst 6456 6438 5249 6458 6460
subst 5252 6438 9 6455 6461
mp 6450 6452 6462
mp 36 697 6463
intro 6464
intro 6465
gen 6466
mp 6442 6449 6467
gen 6468
gen 6469
mp 41 6437 6470
intro 6471
+ 114 18
= 6473 1
+ 3897 5
= 6475 1
+ 3853 1
+ 3992 1
+ 17 115
= 6478 6479
spec 5380 17 5381
spec 6480 1 6481
= 6475 13
spec 3422 5 3423
refl 19
law 6485
subst 6483 18 3853 6484 6486
subst 6476 6477 31 6482 6487
= 1 6475
+ 3897 1
+ 114 25
= 6490 6491
= 3926 5853
all 6493
spec 23 17 697
spec 6494 5 6495
spec 6492 1 6496
subst 6489 19 20 6497 6486
subst 6474 19 31 6488 6498
gen 6499
gen 6500
gen 6501
mp 35 6472 6502
intro 6503
+ 17 13
+ 137 17
= 1 6506
spec 6494 1 6495
spec 5379 5 6508
refl 26
law 6510
subst 6507 26 6505 6509 6511
= 6473 115
refl 20
law 6514
subst 6513 8 13 3887 6515
subst 6474 6505 26 6512 6516
subst 6476 20 26 6517 6497
gen 6518
gen 6519
gen 6520
mp 30 6504 6521
intro 6522
+ 18 195
+ 17 5162
= 6524 6525
imp 21 6526
all 6527
+ 8 0
+ 5 4439
= 6529 6530
ind 21
+ 18 0
= 6533 1
= 18 25
= 1 2895
refl 4439
law 6537
subst 6536 4439 1 4443 6538
refl 8
law 6540
subst 6535 1 4439 6539 6541
add0 8
law 6543
subst 6534 8 6530 6542 6544
mp 6531 6532 6545
+ 3897 6
= 6547 1
s 19
s 6475
= 6550 1
s 20
s 6473
= 6553 1
+ 17 9
+ 114 6202
= 6556 115
= 1 5176
subst 6558 5162 9 6249 5222
refl 6555
law 6560
subst 6557 9 5162 6559 6561
= 1 6556
addS 17 8
law 6564
subst 6563 6555 6552 6565 6561
subst 6554 6555 6525 6562 6566
= 6550 195
refl 6549
law 6569
subst 6568 19 20 697 6570
subst 6551 6552 6525 6567 6571
addS 18 1
law 6573
subst 6548 6549 6525 6572 6574
intro 6575
gen 6576
mp 6528 6546 6577
gen 6578
gen 6579
mp 24 6523 6580
intro 6581
+ 195 5
= 5162 6583
imp 14 6584
all 6585
= 4439 2
ind 14
= 1 3927
refl 2
law 6590
subst 6589 2 1 1443 6591
subst 6004 1 2 6592 4443
mp 6587 6588 6593
= 6202 1
s 13
+ 6 17
= 1 6597
spec 11 1 697
spec 10 5 6599
refl 6583
law 6601
subst 6598 6583 6596 6600 6602
= 6202 195
refl 9
law 6605
subst 6604 8 13 697 6606
subst 6595 6596 6583 6603 6607
subst 5177 9 6583 6608 6249
intro 6609
gen 6610
mp 6586 6594 6611
gen 6612
mp 16 6582 6613
intro 6614
+ 6 195
s 5162
= 6616 6617
imp 10 6618
all 6619
+ 195 0
= 6621 4440
ind 10
+ 6 0
= 6624 1
subst 5116 1 4439 6539 5138
add0 195
law 6627
subst 6625 195 4440 6626 6628
mp 6622 6623 6629
+ 170 6
= 6631 1
s 7
s 5178
= 6634 1
s 9
s 6202
= 6637 195
refl 6636
law 6639
subst 6638 9 5162 6559 6640
= 6634 195
refl 6633
law 6643
subst 6642 7 9 697 6644
subst 6635 6636 6617 6641 6645
addS 6 1
law 6647
subst 6632 6633 6617 6646 6648
intro 6649
gen 6650
mp 6620 6630 6651
gen 6652
mp 12 6615 6653
intro 6654
+ 0 195
= 6656 195
imp 3 6657
all 6658
+ 0 0
= 6660 0
ind 3
add0 0
law 6663
mp 6661 6662 6664
+ 0 6
= 6666 1
s 2
s 3927
= 6669 195
refl 6668
law 6671
subst 6670 2 1 697 6672
addS 0 1
law 6674
subst 6667 6668 195 6673 6675
intro 6676
gen 6677
mp 6659 6665 6678
mp 4 6655 6679"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) :=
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
