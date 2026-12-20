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
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n4
= 2 20
imp 21 5
all 22
imp 23 5
v n2
= 2 25
imp 26 5
all 27
imp 28 5
imp 24 29
imp 8 30
all 31
imp 32 5
imp 13 33
imp 34 5
imp 35 5
imp 24 36
imp 37 5
* 9 25
= 2 39
imp 40 5
all 41
imp 42 5
* 20 9
= 2 44
imp 45 5
all 46
imp 47 5
imp 48 29
imp 8 49
all 50
imp 51 5
imp 43 52
imp 53 5
imp 54 5
imp 24 55
imp 56 5
imp 38 57
imp 19 58
all 59
all 60
all 61
all 62"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
* 122 1
= 241 17
imp 242 89
all 243
imp 244 89
= 241 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
all 252
imp 226 89
all 254
imp 255 89
imp 256 201
all 257
= 59 17
imp 259 89
all 260
imp 261 89
imp 262 262
imp 102 263
all 264
imp 265 89
imp 92 266
imp 267 89
imp 268 89
imp 102 269
imp 270 89
all 271
+ 51 1
= 273 5
imp 274 89
all 275
imp 276 89
imp 277 207
all 278
= 273 6
imp 280 89
all 281
imp 282 89
all 283
s 122
= 7 285
imp 286 89
all 287
imp 288 89
* 285 1
+ 290 5
= 291 17
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
all 302
= 7 122
imp 304 89
all 305
imp 306 89
+ 69 1
= 308 122
imp 309 89
imp 307 310
imp 311 89
imp 312 89
all 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 277 318
all 319
all 320
= 17 0
= 1 122
imp 322 323
= 273 122
imp 325 89
all 326
imp 327 89
+ 241 5
= 329 137
imp 330 89
all 331
imp 332 89
imp 333 89
imp 307 334
imp 335 89
imp 328 336
imp 337 89
imp 324 338
imp 339 89
imp 312 340
all 341
all 342
all 343
all 344
= 5 0
= 1 17
imp 346 347
= 273 17
imp 349 89
all 350
imp 351 89
= 7 17
imp 353 89
all 354
imp 355 89
+ 70 5
= 357 122
imp 358 89
all 359
imp 360 89
imp 361 89
imp 356 362
imp 363 89
imp 352 364
imp 365 89
imp 348 366
imp 367 89
imp 368 89
all 369
imp 370 89
all 371
all 372
imp 183 118
all 374
all 375
= 59 122
imp 377 89
all 378
imp 379 89
= 59 137
imp 381 89
all 382
imp 383 89
imp 380 262
imp 384 385
all 386
imp 387 89
imp 262 388
imp 389 89
imp 390 89
imp 380 391
imp 392 89
imp 384 262
imp 380 394
all 395
imp 396 89
imp 380 397
imp 398 89
imp 399 89
imp 262 400
imp 401 89
imp 393 402
all 403
all 404
all 405
= 241 18
imp 407 89
all 408
imp 409 89
= 241 5
imp 411 89
all 412
imp 413 89
imp 410 414
imp 245 415
all 416
all 417
all 418
imp 410 245
imp 414 420
all 421
all 422
all 423
+ 17 158
+ 0 241
= 425 426
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
= 70 5
imp 434 89
all 435
imp 436 89
imp 433 437
all 438
all 439
v n5
* 441 5
+ 137 442
* 441 1
+ 122 444
= 443 445
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
+ 122 442
+ 17 444
= 453 454
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
= 443 454
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 461 468
imp 452 469
all 470
all 471
all 472
all 473
* 137 5
+ 122 475
* 137 1
+ 17 477
= 476 478
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
+ 17 475
+ 122 477
= 486 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 485 494
all 495
all 496
all 497
= 477 122
imp 499 89
all 500
imp 501 89
imp 485 461
imp 502 503
all 504
all 505
all 506
all 507
imp 437 433
all 509
all 510
= 59 441
imp 512 89
all 513
imp 514 89
imp 515 262
imp 384 516
all 517
imp 518 89
imp 384 519
imp 520 89
imp 521 89
imp 380 522
imp 523 89
imp 380 516
all 525
imp 526 89
imp 384 527
imp 528 89
imp 529 89
imp 262 530
imp 531 89
imp 524 532
imp 452 533
all 534
all 535
all 536
all 537
imp 322 346
= 7 137
imp 540 89
all 541
imp 542 89
* 122 17
+ 544 1
= 545 137
imp 546 89
imp 543 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 328 552
imp 553 89
imp 539 554
imp 555 89
imp 312 556
all 557
all 558
all 559
all 560
imp 346 201
imp 352 315
imp 563 89
imp 562 564
imp 565 89
imp 566 89
all 567
imp 568 89
all 569
all 570
imp 210 356
all 572
all 573
s 137
+ 575 1
s 441
= 576 577
imp 578 89
all 579
imp 580 89
* 575 5
+ 582 122
= 583 441
* 575 1
+ 585 17
= 586 441
imp 587 214
imp 584 588
imp 581 589
all 590
all 591
all 592
all 593
all 594
all 595
+ 285 1
= 597 441
imp 598 89
all 599
imp 600 89
* 137 122
+ 602 17
= 603 441
imp 604 89
imp 601 605
imp 606 89
= 7 441
imp 608 89
all 609
imp 610 89
+ 475 1
= 612 441
imp 613 89
imp 611 614
imp 615 89
= 122 5
= 17 1
imp 618 89
imp 617 619
imp 620 89
imp 616 621
imp 607 622
all 623
all 624
all 625
all 626
all 627
all 628
imp 340 312
imp 556 630
imp 328 631
all 632
all 633
all 634
all 635
imp 340 309
imp 556 637
all 638
all 639
all 640
all 641
+ 137 241
= 425 643
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 368 650
all 651
all 652
all 653
= 122 0
= 5 17
imp 655 656
= 273 137
imp 658 89
all 659
imp 660 89
= 179 137
imp 662 89
all 663
imp 664 89
+ 477 17
= 666 122
imp 667 89
all 668
imp 669 89
imp 670 89
imp 665 671
imp 672 89
imp 661 673
imp 674 89
imp 657 675
imp 676 89
imp 515 394
all 678
imp 679 89
imp 380 680
imp 681 89
imp 682 89
imp 384 683
imp 684 89
imp 532 685
imp 677 686
all 687
all 688
all 689
all 690
= 25 122
imp 692 89
all 693
imp 694 89
imp 393 89
all 696
imp 697 89
imp 695 698
all 699
all 700
all 701
all 698
all 703
imp 437 414
imp 245 705
all 706
all 707
all 708
* 544 1
= 710 158
imp 711 89
all 712
imp 713 89
imp 437 714
all 715
all 716
all 717
imp 322 89
imp 714 437
imp 719 720
all 721
all 722
all 723
= 241 441
imp 725 89
all 726
imp 727 89
= 241 137
imp 729 89
all 730
imp 731 89
v n6
= 59 733
imp 734 89
all 735
imp 736 89
imp 515 384
imp 737 738
all 739
imp 740 89
imp 732 741
imp 742 89
imp 743 89
imp 728 744
imp 745 89
* 17 441
= 59 747
imp 748 89
all 749
imp 750 89
* 17 137
= 59 752
imp 753 89
all 754
imp 755 89
* 17 122
= 59 757
imp 758 89
all 759
imp 760 89
imp 756 761
imp 751 762
imp 746 763
all 764
all 765
all 766
all 767
all 768
imp 114 437
all 770
all 771
= 1 51
imp 262 773
imp 380 774
all 775
= 55 17
imp 777 89
all 778
imp 779 89
= 59 51
imp 781 89
all 782
imp 783 89
imp 262 784
imp 380 785
all 786
imp 787 89
imp 97 788
imp 789 89
imp 790 89
imp 780 791
imp 792 89
imp 776 793
all 794
all 795
imp 380 773
imp 262 797
all 798
= 59 544
imp 800 89
all 801
imp 802 89
imp 803 380
imp 380 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 384 774
all 813
imp 776 814
imp 245 815
all 816
all 817
all 818
= 59 602
imp 820 89
all 821
imp 822 89
imp 823 262
imp 515 824
all 825
imp 826 89
imp 803 827
imp 828 89
hyp
mp 384 830 830
intro 831
intro 832
mp 684 830 833
intro 834
dne 835
mp 384 830 836
= 70 137
imp 838 89
all 839
imp 840 89
= 70 475
imp 842 89
all 843
imp 844 89
imp 841 845
spec 252 1 830
spec 251 17 847
spec 846 5 848
mp 682 830 830
intro 850
intro 851
mp 684 830 852
intro 853
dne 854
mp 380 830 830
intro 856
intro 857
mp 681 855 858
intro 859
dne 860
mp 380 849 861
mp 803 830 862
imp 515 380
imp 737 864
all 865
imp 866 89
imp 841 867
= 70 441
imp 869 89
all 870
imp 871 89
imp 868 89
imp 873 89
imp 872 874
mp 873 830 830
intro 876
intro 877
mp 875 830 878
intro 879
dne 880
mp 866 830 830
intro 882
intro 883
mp 868 881 884
intro 885
dne 886
spec 865 1 887
mp 515 888 830
imp 823 384
imp 384 823
imp 891 89
imp 890 892
imp 384 773
imp 262 894
all 895
imp 515 773
imp 262 897
all 898
* 441 137
= 59 900
imp 901 89
all 902
imp 903 89
imp 904 515
imp 515 904
imp 906 89
imp 905 907
imp 908 89
imp 899 909
* 733 17
= 59 911
imp 912 89
all 913
imp 914 89
imp 915 737
imp 737 915
imp 917 89
imp 916 918
imp 919 89
imp 799 920
all 921
spec 811 122 830
spec 922 17 923
spec 910 1 924
imp 737 894
all 926
= 70 733
imp 928 89
all 929
imp 930 89
v n7
= 59 932
imp 933 89
all 934
imp 935 89
imp 936 774
all 937
imp 938 776
imp 931 939
spec 818 1 830
spec 817 137 941
spec 940 17 942
mp 515 943 830
mp 927 944 830
mp 896 925 945
mp 890 830 830
intro 947
intro 948
mp 893 946 949
intro 950
dne 951
mp 823 952 830
mp 384 889 953
intro 954
intro 955
gen 956
mp 826 863 957
intro 958
mp 829 837 959
intro 960
intro 961
intro 962
gen 963
gen 964
gen 965
gen 966
intro 967
imp 384 797
spec 969 1 830
= 444 5
imp 971 89
all 972
imp 973 89
imp 974 437
imp 872 975
spec 708 1 830
spec 707 122 977
spec 976 17 978
mp 384 979 830
mp 502 980 830
mp 380 970 981
mp 262 982 830
intro 983
intro 984
gen 985
intro 986
intro 987
gen 988
gen 989
gen 990
mp 819 968 991
intro 992
* 17 51
spec 53 17 830
= 59 158
imp 996 89
all 997
imp 998 89
imp 380 784
imp 262 1000
all 1001
imp 1002 89
imp 780 1003
imp 1004 89
imp 1005 89
imp 97 1006
imp 1007 89
= 55 122
imp 1009 89
all 1010
imp 1011 89
imp 384 784
imp 380 1013
all 1014
imp 1015 89
imp 1012 1016
imp 1017 89
imp 1018 89
imp 780 1019
imp 1020 89
= 59 156
imp 1022 89
all 1023
imp 1024 89
* 137 51
= 59 1026
imp 1027 89
all 1028
imp 1029 89
imp 823 1030
imp 1025 1031
imp 1021 1032
= 55 137
imp 1034 89
all 1035
imp 1036 89
imp 515 784
imp 384 1038
all 1039
imp 1040 89
imp 1037 1041
imp 1042 89
imp 1043 89
imp 1012 1044
imp 1045 89
= 59 994
imp 1047 89
all 1048
imp 1049 89
imp 756 1050
imp 761 1051
imp 1046 1052
all 1053
imp 737 384
imp 515 1055
all 1056
imp 1057 89
imp 728 1058
imp 1059 89
imp 1060 89
imp 732 1061
imp 1062 89
imp 751 761
imp 756 1064
imp 1063 1065
all 1066
all 1067
spec 768 1 830
spec 767 5 1069
spec 1068 51 1070
spec 1054 17 1071
spec 1033 1 1072
spec 795 1 830
spec 794 5 1074
mp 799 1075 830
mp 1008 1073 1076
* 1 17
= 1078 70
spec 997 17 830
= 1 158
* 1 122
= 241 1082
spec 66 17 830
spec 1083 1 1084
refl 70
law 1086
subst 1081 70 1078 1085 1087
mp 1079 1080 1088
intro 1089
mp 999 1077 1090
mp 803 1091 830
subst 437 994 17 995 1092
intro 1093
mp 804 830 1094
mp 380 849 830
intro 1096
mp 805 1095 1097
intro 1098
intro 1099
gen 1100
gen 1101
gen 1102
mp 812 993 1103
intro 1104
spec 97 5 830
mp 780 830 1106
spec 97 1 830
mp 97 830 1108
spec 771 1 830
spec 770 51 1110
mp 380 970 830
mp 262 1112 830
mp 773 1111 1113
intro 1114
intro 1115
gen 1116
mp 787 1109 1117
intro 1118
mp 790 1107 1119
intro 1120
intro 1121
gen 1122
gen 1123
mp 796 1105 1124
intro 1125
spec 92 5 830
subst 414 5 1 830 1127
intro 1128
gen 1129
gen 1130
mp 772 1126 1131
intro 1132
imp 346 89
* 122 733
= 59 1135
imp 1136 89
all 1137
imp 1138 89
* 122 441
= 59 1140
imp 1141 89
all 1142
imp 1143 89
* 137 932
= 59 1145
imp 1146 89
all 1147
imp 1148 89
* 137 733
= 59 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 262
imp 1149 1155
all 1156
imp 1157 89
imp 1144 1158
imp 1159 89
imp 1160 89
imp 1139 1161
imp 1162 89
imp 1163 89
all 1164
v n8
* 441 1166
= 59 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 385
all 1172
imp 1173 89
imp 262 1174
imp 1175 89
imp 1176 89
imp 1149 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
* 5 122
* 5 137
spec 703 1184 830
spec 1182 1183 1185
* 122 137
= 70 1187
imp 1188 89
all 1189
imp 1190 89
= 241 1140
imp 1192 89
all 1193
imp 1194 89
= 241 1135
imp 1196 89
all 1197
imp 1198 89
mp 1160 830 830
intro 1200
intro 1201
mp 1162 830 1202
intro 1203
dne 1204
mp 1157 830 830
intro 1206
intro 1207
mp 1159 1205 1208
intro 1209
dne 1210
spec 1156 17 1211
= 747 747
spec 1197 441 830
refl 747
law 1215
mp 1213 1214 1216
intro 1217
mp 1199 1212 1218
= 752 752
spec 1193 137 830
refl 752
law 1222
mp 1220 1221 1223
intro 1224
mp 1195 1219 1225
* 137 441
= 241 1227
imp 1228 89
all 1229
imp 1230 89
= 70 1227
imp 1232 89
all 1233
imp 1234 89
= 477 5
imp 1236 89
all 1237
imp 1238 89
imp 414 1239
imp 502 1240
= 444 17
imp 1242 89
all 1243
imp 1244 89
imp 437 974
imp 1245 1246
all 1247
spec 708 17 830
spec 1248 5 1249
spec 1241 1187 1250
= 241 1150
imp 1252 89
all 1253
imp 1254 89
= 241 1145
imp 1256 89
all 1257
imp 1258 89
* 441 932
= 59 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 380
imp 1171 1265
= 70 1150
imp 1267 89
all 1268
imp 1269 89
all 1266
imp 1271 89
imp 1270 1272
= 70 1145
imp 1274 89
all 1275
imp 1276 89
imp 1273 89
imp 1278 89
imp 1277 1279
mp 1278 830 830
intro 1281
intro 1282
mp 1280 830 1283
intro 1284
dne 1285
mp 1271 830 830
intro 1287
intro 1288
mp 1273 1286 1289
intro 1290
dne 1291
spec 1266 17 1292
mp 1259 1293 830
mp 1255 1294 830
mp 245 1251 1295
* 441 733
= 59 1297
imp 1298 89
all 1299
imp 1300 89
* 441 17
* 1302 1
= 1303 442
imp 1304 89
all 1305
imp 1306 89
imp 437 1307
* 911 1
* 733 5
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
imp 437 1314
all 1315
spec 717 122 830
spec 1316 1 1317
spec 1308 137 1318
= 59 1166
imp 1320 89
all 1321
imp 1322 89
imp 936 737
imp 1323 1324
= 444 733
imp 1326 89
all 1327
imp 1328 89
all 1325
imp 1330 89
imp 1329 1331
= 444 932
imp 1333 89
all 1334
imp 1335 89
imp 1332 89
imp 1337 89
imp 1336 1338
mp 1337 830 830
intro 1340
intro 1341
mp 1339 830 1342
intro 1343
dne 1344
mp 1330 830 830
intro 1346
intro 1347
mp 1332 1345 1348
intro 1349
dne 1350
spec 1325 1 1351
* 475 1
= 1353 1145
imp 1354 89
all 1355
imp 1356 89
imp 655 89
= 137 0
imp 1359 89
imp 1307 437
imp 1360 1361
= 441 0
imp 1363 89
imp 1314 437
imp 1364 1365
all 1366
spec 723 122 830
spec 1367 1 1368
spec 1362 733 1369
mp 1358 1370 830
= 1 475
refl 241
law 1373
subst 1372 241 5 830 1374
mp 1277 830 830
intro 1376
intro 1377
mp 1280 830 1378
intro 1379
dne 1380
subst 1171 5 241 1375 1381
mp 1357 1371 1382
mp 936 1352 1383
= 1353 1150
imp 1385 89
all 1386
imp 1387 89
spec 1362 441 1369
mp 1358 1389 830
mp 1270 830 830
intro 1391
intro 1392
mp 1273 1286 1393
intro 1394
dne 1395
subst 1264 5 241 1375 1396
mp 1388 1390 1397
mp 737 1384 1398
mp 515 1319 1399
subst 1301 241 5 830 1400
mp 1235 1296 1401
mp 1231 830 1402
intro 1403
gen 1404
mp 413 1226 1405
intro 1406
dne 1407
mp 1191 830 1408
intro 1409
gen 1410
mp 1165 1186 1411
intro 1412
dne 1413
mp 761 830 1414
intro 1415
* 5 17
= 1 757
= 1082 0
refl 5
law 1420
subst 347 5 0 830 1421
spec 49 17 830
subst 1419 0 5 1422 1423
refl 1417
law 1425
subst 1418 1417 0 1424 1426
spec 102 1 830
subst 437 0 1417 1427 1428
mp 761 830 1429
intro 1430
mp 1134 1416 1431
intro 1432
dne 1433
intro 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
gen 1441
mp 769 1133 1442
intro 1443
spec 243 1 830
= 137 203
imp 1446 89
all 1447
spec 208 122 830
mp 1358 1449 830
= 158 17
* 158 203
= 1452 230
* 156 203
* 122 203
= 1454 1455
= 156 122
imp 1456 1457
* 441 122
* 1459 203
= 1460 231
= 1459 5
imp 1461 1462
all 1463
spec 239 158 830
spec 1464 17 1465
spec 1458 1 1466
* 156 1
= 1468 241
* 156 441
= 1470 1
* 602 5
* 900 17
= 1473 1
* 1 441
= 444 1475
spec 66 137 830
spec 1476 17 1477
subst 1474 156 752 1478 830
* 5 1187
= 1 1473
* 1187 5
* 1227 17
= 1483 1
* 122 1184
* 137 747
= 1486 1
* 1183 137
* 752 1
* 17 477
= 1489 1490
* 158 1
* 122 59
= 1492 1493
all 1494
spec 86 5 830
spec 1495 122 1496
spec 1491 137 1497
* 158 137
= 1470 1475
* 1 137
= 477 1501
spec 66 122 830
spec 1502 5 1503
refl 1499
law 1505
subst 1500 158 1183 1504 1506
= 1 1470
* 137 70
= 1468 1509
* 442 1
* 441 59
= 1511 1512
all 1513
spec 86 122 830
spec 1514 5 1515
spec 1510 137 1516
subst 1508 1499 1485 1517 1506
subst 1487 1499 1488 1507 1518
subst 1487 1488 1480 1498 1519
* 122 475
* 137 1302
= 1522 477
spec 1476 5 1477
refl 1521
law 1525
subst 1523 475 1184 1524 1526
* 1227 1
* 137 444
= 1528 1529
spec 1514 137 1515
spec 1530 5 1531
subst 1484 1521 1485 1527 1532
subst 1484 1485 1480 1520 1533
= 1473 1078
spec 1476 122 1477
refl 1472
law 1537
subst 1535 602 1187 1536 1538
subst 1474 1482 1480 1534 1539
subst 1481 1472 1480 1540 1538
subst 1471 1488 1480 1498 1507
subst 1471 1480 1472 1541 1542
subst 1471 1472 752 1479 1543
subst 1469 137 203 830 1544
mp 1453 1467 1545
mp 1451 830 1546
intro 1547
gen 1548
mp 1448 1450 1549
intro 1550
dne 1551
mp 434 1445 1552
intro 1553
mp 245 830 1554
intro 1555
gen 1556
mp 713 830 1557
intro 1558
dne 1559
intro 1560
intro 1561
gen 1562
gen 1563
gen 1564
mp 724 1444 1565
intro 1566
* 602 1
= 1568 156
imp 1569 89
all 1570
imp 1571 89
spec 1570 1 830
= 1472 1
* 122 70
* 137 158
= 1576 477
refl 1575
law 1578
subst 1577 70 5 830 1579
* 1 757
= 1 1576
= 1576 1
* 122 1078
* 137 1183
= 1585 1
* 1 544
* 5 602
= 1588 59
spec 1502 17 1503
refl 1587
law 1591
subst 1589 544 757 1590 1592
* 1082 17
* 1184 1
* 5 477
= 1595 1596
spec 86 1 830
spec 85 122 1598
spec 1597 17 1599
* 241 17
* 475 122
= 1602 1082
spec 1502 1 1503
refl 1601
law 1605
subst 1603 241 1082 1604 1606
= 1 1602
* 137 59
= 1353 1609
spec 1514 1 1515
spec 1610 17 1611
subst 1608 1601 1584 1612 1606
subst 1586 1601 1594 1607 1613
subst 1586 1594 1587 1600 1614
subst 1586 1587 1581 1593 1615
subst 1577 70 1078 1085 1579
subst 1583 1584 1581 1616 1617
subst 1582 1575 1581 1618 1579
* 757 1
= 1482 1
* 17 1082
= 1485 1
* 1078 122
* 1183 1
* 5 241
= 1625 1626
spec 85 17 1598
spec 1627 122 1628
* 70 122
= 1499 1501
refl 1630
law 1632
subst 1631 70 1078 1085 1633
= 1 1499
all 1610
spec 86 17 830
spec 1636 1 1637
spec 1494 122 1638
subst 1635 1630 1622 1639 1633
subst 1623 1630 1624 1634 1640
subst 1623 1624 1581 1629 1641
* 17 241
= 1521 241
refl 1643
law 1645
subst 1644 241 1082 1604 1646
* 1187 1
* 122 477
= 1648 1649
spec 1636 122 1637
spec 1650 1 1651
subst 1621 1643 1622 1647 1652
subst 1621 1622 1581 1642 1653
= 1472 64
refl 710
law 1656
subst 1655 544 757 1590 1657
subst 1574 1620 1581 1654 1658
subst 1574 1581 1575 1619 1659
subst 1574 1575 158 1580 1660
mp 711 1573 1661
intro 1662
mp 1572 830 1663
intro 1664
gen 1665
mp 436 830 1666
intro 1667
dne 1668
intro 1669
gen 1670
gen 1671
gen 1672
mp 718 1567 1673
intro 1674
= 477 17
imp 1676 89
all 1677
imp 1678 89
= 444 122
imp 1680 89
all 1681
imp 1682 89
= 1609 17
spec 1681 59 830
* 441 69
= 1686 1
* 1302 5
= 1688 1
= 1688 64
refl 1353
law 1691
subst 1690 475 122 830 1692
subst 1689 241 17 830 1693
= 1 1688
* 441 70
= 1303 1696
* 1310 1
* 733 59
= 1698 1699
all 1700
spec 86 137 830
spec 1701 5 1702
spec 1697 1 1703
subst 1695 1353 1609 1704 1692
subst 1687 1353 17 1694 1705
mp 1684 1685 1706
intro 1707
mp 1683 830 1708
intro 1709
gen 1710
mp 244 830 1711
intro 1712
dne 1713
mp 1679 830 1714
intro 1715
gen 1716
mp 244 830 1717
intro 1718
dne 1719
intro 1720
intro 1721
gen 1722
gen 1723
gen 1724
mp 709 1675 1725
intro 1726
= 25 17
imp 1728 89
all 1729
imp 1730 89
= 123 122
imp 1732 89
all 1733
imp 1734 89
imp 515 385
all 1736
imp 1737 89
imp 262 1738
imp 1739 89
imp 1740 89
imp 384 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1735 1746
= 25 137
imp 1748 89
all 1749
imp 1750 89
imp 1751 698
all 1752
spec 701 5 830
spec 1753 5 1754
spec 1747 1 1755
spec 107 5 830
mp 1731 1756 1757
gen 1758
gen 1759
mp 704 1727 1760
intro 1761
= 25 285
imp 1763 89
all 1764
imp 1765 89
imp 1766 698
all 1767
all 1768
imp 701 1769
all 1770
= 25 0
imp 1772 89
all 1773
imp 1774 89
imp 1775 698
all 1776
all 1777
ind 701
imp 380 263
all 1780
imp 1781 89
imp 92 1782
imp 1783 89
imp 1784 89
imp 262 1785
imp 1786 89
spec 696 1 830
= 70 17
imp 1789 89
all 1790
imp 1791 89
imp 380 380
imp 262 1793
all 1794
imp 1795 89
imp 1792 1796
imp 1797 89
imp 1798 89
imp 437 1799
imp 1800 89
spec 257 5 830
mp 1775 1802 830
subst 347 5 0 1803 1421
spec 271 1 830
subst 1801 0 5 1804 1805
mp 1787 1788 1806
intro 1807
intro 1808
gen 1809
gen 1810
mp 1778 1779 1811
= 1 5
imp 322 1813
= 329 17
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 307 1819
imp 1820 89
imp 328 1821
imp 1822 89
imp 1814 1823
imp 1824 89
imp 1825 89
all 1826
spec 372 1 830
spec 371 5 1828
imp 685 89
all 1830
imp 1831 89
imp 532 89
all 1833
= 8 137
imp 1835 89
all 1836
imp 1837 89
= 25 441
imp 1839 89
all 1840
imp 1841 89
imp 1842 698
= 25 733
imp 1844 89
all 1845
imp 1846 89
imp 1847 698
all 1848
spec 1849 1 830
spec 1843 17 1850
= 7 575
imp 1852 89
all 1853
imp 1854 89
spec 375 1 830
spec 374 122 1856
= 123 575
imp 1858 89
all 1859
imp 1860 89
= 138 5
imp 1862 89
all 1863
imp 1864 89
imp 1865 196
imp 665 1866
= 597 17
imp 1868 89
all 1869
imp 1870 89
= 597 5
imp 1872 89
all 1873
imp 1874 89
imp 118 1875
imp 1871 1876
all 1877
spec 135 203 830
spec 1878 17 1879
spec 1867 285 1880
mp 1822 830 830
intro 1882
intro 1883
mp 1824 830 1884
intro 1885
dne 1886
= 0 17
imp 1888 89
= 2 122
imp 1890 89
all 1891
imp 1892 89
= 0 1
imp 1894 89
imp 1895 277
imp 112 1896
spec 220 0 830
spec 1897 17 1898
spec 112 17 830
mp 1893 1899 1900
refl 0
law 1902
subst 201 0 17 830 1903
mp 322 830 1904
intro 1905
mp 1889 1901 1906
mp 328 1887 1907
mp 307 830 830
intro 1909
intro 1910
mp 1820 1908 1911
intro 1912
dne 1913
mp 307 1881 1914
mp 1861 1915 830
mp 1855 1857 1916
mp 1838 1851 1917
imp 737 516
all 1919
imp 1920 89
imp 384 1921
imp 1922 89
imp 1923 89
imp 515 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
spec 1927 1 830
= 17 122
imp 1359 1931
= 273 441
imp 1933 89
all 1934
imp 1935 89
+ 444 122
= 1937 137
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 601 1942
imp 1943 89
imp 1936 1944
imp 1945 89
imp 1932 1946
imp 1947 89
imp 737 262
imp 384 1949
all 1950
imp 1951 89
imp 515 1952
imp 1953 89
imp 1954 89
imp 380 1955
imp 1956 89
imp 1957 1926
imp 1948 1958
= 5 137
imp 1363 1960
= 273 733
imp 1962 89
all 1963
imp 1964 89
= 179 733
imp 1966 89
all 1967
imp 1968 89
* 733 1
+ 1970 17
= 1971 441
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1969 1976
imp 1977 89
imp 1965 1978
imp 1979 89
imp 1961 1980
imp 1981 89
imp 936 262
imp 380 1983
all 1984
imp 1985 89
imp 737 1986
imp 1987 89
imp 1988 89
imp 262 1989
imp 1990 89
imp 936 1949
all 1992
imp 1993 89
imp 515 1994
imp 1995 89
imp 1996 89
imp 737 1997
imp 1998 89
imp 1991 1999
imp 1982 2000
all 2001
= 733 0
imp 2003 656
= 273 932
imp 2005 89
all 2006
imp 2007 89
= 179 932
imp 2009 89
all 2010
imp 2011 89
* 932 1
+ 2013 17
= 2014 122
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2008 2021
imp 2022 89
imp 2004 2023
imp 2024 89
imp 1323 262
imp 380 2026
all 2027
imp 2028 89
imp 936 2029
imp 2030 89
imp 2031 89
imp 262 2032
imp 2033 89
imp 1323 394
all 2035
imp 2036 89
imp 380 2037
imp 2038 89
imp 2039 89
imp 936 2040
imp 2041 89
imp 2034 2042
imp 2025 2043
all 2044
all 2045
spec 690 122 830
spec 2046 17 2047
spec 2002 5 2048
spec 1959 1 2049
mp 677 2050 830
mp 532 2051 830
mp 685 1930 2052
intro 2053
mp 1929 830 2054
intro 2055
gen 2056
mp 1834 1918 2057
intro 2058
dne 2059
mp 1832 830 2060
intro 2061
gen 2062
mp 1827 1829 2063
intro 2064
dne 2065
mp 698 830 2066
intro 2067
subst 1801 0 5 1422 1805
mp 1787 1788 2069
intro 2070
mp 698 830 2071
intro 2072
mp 1134 2068 2073
intro 2074
dne 2075
intro 2076
gen 2077
gen 2078
intro 2079
gen 2080
mp 1771 1812 2081
mp 702 1762 2082
intro 2083
imp 515 1949
all 2085
imp 2086 89
imp 515 2087
imp 2088 89
imp 2089 89
imp 384 2090
imp 2091 89
imp 2092 1926
imp 737 385
all 2094
imp 2095 89
imp 262 2096
imp 2097 89
imp 2098 89
imp 515 2099
imp 2100 89
imp 380 1949
all 2102
imp 2103 89
imp 515 2104
imp 2105 89
imp 2106 89
imp 262 2107
imp 2108 89
imp 2101 2109
all 2110
spec 405 17 830
spec 2111 122 2112
spec 2093 1 2113
+ 137 444
= 453 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
+ 137 1310
+ 441 1970
= 2123 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1957 2092
imp 2131 2132
* 932 5
+ 441 2134
+ 122 2013
= 2135 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 515 1983
all 2144
imp 2145 89
imp 737 2146
imp 2147 89
imp 2148 89
imp 384 2149
imp 2150 89
imp 2151 1991
imp 2143 2152
all 2153
* 1166 5
+ 137 2155
* 1166 1
+ 122 2157
= 2156 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 384 2026
all 2166
imp 2167 89
imp 936 2168
imp 2169 89
imp 2170 89
imp 380 2171
imp 2172 89
imp 2173 2034
imp 2165 2174
all 2175
all 2176
spec 537 122 830
spec 2177 5 2178
spec 2154 17 2179
spec 2133 1 2180
imp 1359 323
+ 444 5
= 2183 137
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 611 2188
imp 2189 89
imp 1936 2190
imp 2191 89
imp 2182 2192
imp 2193 89
+ 17 1310
= 2195 2124
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2194 2202
= 1 137
imp 346 2204
= 357 441
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 356 2210
imp 2211 89
imp 352 2212
imp 2213 89
imp 2205 2214
imp 2215 89
+ 733 241
= 425 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2216 2224
all 2225
spec 653 17 830
spec 2226 122 2227
spec 2203 5 2228
mp 677 2229 830
mp 2122 2181 2230
mp 532 2231 830
mp 524 2114 2232
intro 2233
intro 2234
gen 2235
gen 2236
gen 2237
gen 2238
mp 691 2084 2239
intro 2240
imp 322 201
+ 158 1
= 2243 137
imp 2244 89
imp 543 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 328 2250
imp 2251 89
imp 2242 2252
imp 2253 89
imp 2254 89
all 2255
= 308 441
imp 2257 89
imp 307 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 352 2263
imp 2264 89
imp 562 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
spec 570 17 830
spec 2270 5 2271
+ 441 477
= 476 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
spec 2278 1 830
+ 5 70
* 17 0
+ 122 2283
= 2282 2284
spec 645 0 830
= 425 1
+ 158 17
= 2288 1
* 122 0
+ 137 2290
= 1 2291
= 2291 1
+ 122 0
add0 122
law 2295
= 2291 138
mul0 17
law 2298
refl 2284
law 2300
subst 2297 2283 0 2299 2301
subst 2293 2294 122 2296 2302
subst 2292 2284 122 2303 2301
= 5 122
imp 322 2305
= 179 122
imp 2307 89
all 2308
imp 2309 89
+ 241 17
= 2311 137
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 328 2318
imp 2319 89
imp 2306 2320
imp 2321 89
imp 655 346
= 157 441
imp 2324 89
imp 611 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 661 2330
imp 2331 89
imp 2323 2332
imp 2333 89
imp 655 2204
+ 477 5
= 2336 441
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 543 2341
imp 2342 89
imp 661 2343
imp 2344 89
imp 2335 2345
imp 2346 89
imp 2347 2244
imp 2334 2348
imp 1359 346
= 7 733
imp 2351 89
all 2352
imp 2353 89
+ 1302 1
= 2355 733
imp 2356 89
imp 2354 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1936 2362
imp 2363 89
imp 2350 2364
imp 2365 89
= 1 441
imp 1359 2367
= 2183 733
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 611 2373
imp 2374 89
imp 1936 2375
imp 2376 89
imp 2368 2377
imp 2378 89
imp 2379 613
imp 2366 2380
all 2381
= 545 932
imp 2383 89
imp 543 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 328 2389
imp 2390 89
imp 539 2391
imp 2392 89
= 1 733
imp 322 2394
= 329 932
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 307 2400
imp 2401 89
imp 328 2402
imp 2403 89
imp 2395 2404
imp 2405 89
= 308 733
imp 2406 2407
imp 2393 2408
all 2409
all 2410
spec 641 122 830
spec 2411 17 2412
spec 2382 1 2413
spec 2349 5 2414
mp 2254 2415 830
mp 2322 2416 830
subst 2289 122 2284 2304 2417
+ 1078 5
= 1 2288
= 2288 42
refl 357
law 2422
subst 2421 70 1078 1085 2423
subst 2420 357 2419 2424 2423
+ 5 1078
= 25 42
spec 15 5 830
spec 2427 1078 2428
= 425 25
refl 2282
law 2431
subst 2430 70 1078 1085 2432
subst 2287 2426 2419 2429 2433
subst 2287 2419 357 2425 2434
subst 2287 357 2284 2418 2435
mp 2285 2286 2436
intro 2437
mp 647 2281 2438
intro 2439
mp 2280 830 2440
intro 2441
gen 2442
mp 2256 2272 2443
intro 2444
dne 2445
intro 2446
gen 2447
gen 2448
gen 2449
mp 654 2241 2450
intro 2451
imp 655 322
+ 602 1
= 2454 441
imp 2455 89
imp 611 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 661 2461
imp 2462 89
imp 2453 2463
imp 2464 89
imp 2347 549
imp 2465 2466
imp 661 2467
imp 2379 616
imp 2366 2469
imp 1936 2470
all 2471
imp 2407 89
imp 307 2473
imp 2474 89
imp 2406 2475
imp 2393 2476
imp 328 2477
all 2478
all 2479
spec 635 122 830
spec 2480 17 2481
spec 2472 5 2482
spec 2468 1 2483
mp 328 2484 1907
mp 556 2485 830
mp 340 2486 830
mp 309 830 830
intro 2488
intro 2489
mp 311 2487 2490
intro 2491
dne 2492
mp 309 830 2493
intro 2494
+ 544 5
= 2496 1
mp 324 830 830
intro 2498
intro 2499
mp 339 830 2500
intro 2501
dne 2502
mp 322 2503 830
spec 3 1 830
= 2496 13
= 544 1
* 0 5
spec 49 5 830
= 544 1078
refl 69
law 2511
subst 2510 17 0 830 2512
subst 2507 2508 0 2509 2513
refl 308
law 2515
subst 2506 69 0 2514 2516
subst 2497 2 1 2505 2517
subst 2497 1 122 2504 2518
mp 309 830 2519
intro 2520
mp 719 2495 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 642 2452 2530
intro 2531
mp 553 830 830
intro 2533
intro 2534
mp 555 830 2535
intro 2536
dne 2537
mp 328 2538 830
= 2496 137
imp 2540 89
imp 665 2541
imp 2542 89
= 666 441
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 665 2548
imp 2549 89
imp 601 2545
imp 2551 89
+ 900 1
= 2553 733
imp 2554 89
imp 2354 2555
imp 2556 89
= 122 1
imp 656 89
imp 2558 2559
= 179 441
imp 2561 89
all 2562
imp 2563 89
+ 602 5
= 2565 441
imp 2566 89
imp 2564 2567
imp 2568 89
= 597 733
imp 2570 89
all 2571
imp 2572 89
+ 900 17
= 2574 733
imp 2575 89
imp 2573 2576
imp 2577 89
+ 442 1
= 2579 733
imp 2580 89
imp 2354 2581
imp 2582 89
= 137 5
imp 2584 619
imp 2585 89
imp 2583 2586
imp 2578 2587
= 576 932
imp 2589 89
all 2590
imp 2591 89
* 733 441
+ 2593 122
= 2594 932
imp 2595 89
imp 2592 2596
imp 2597 89
= 7 932
imp 2599 89
all 2600
imp 2601 89
+ 1310 1
= 2603 932
imp 2604 89
imp 2602 2605
imp 2606 89
= 441 5
imp 2558 89
imp 2608 2609
imp 2610 89
imp 2607 2611
imp 2598 2612
all 2613
= 597 1166
imp 2615 89
all 2616
imp 2617 89
* 932 733
+ 2619 17
= 2620 1166
imp 2621 89
imp 2618 2622
imp 2623 89
= 7 1166
imp 2625 89
all 2626
imp 2627 89
+ 2134 1
= 2629 1166
imp 2630 89
imp 2628 2631
imp 2632 89
= 733 5
imp 2634 619
imp 2635 89
imp 2633 2636
imp 2624 2637
all 2638
all 2639
v n9
= 597 2641
imp 2642 89
all 2643
imp 2644 89
* 1166 122
+ 2646 17
= 2647 2641
imp 2648 89
imp 2645 2649
imp 2650 89
= 7 2641
imp 2652 89
all 2653
imp 2654 89
+ 2155 1
= 2656 2641
imp 2657 89
imp 2655 2658
imp 2659 89
imp 2660 621
imp 2651 2661
all 2662
all 2663
all 2664
v n10
= 603 2666
imp 2667 89
imp 601 2668
imp 2669 89
= 612 2666
imp 2671 89
imp 611 2672
imp 2673 89
imp 2674 621
imp 2670 2675
all 2676
all 2677
all 2678
all 2679
spec 628 441 830
spec 2680 137 2681
spec 2665 122 2682
spec 2640 5 2683
spec 2614 1 2684
spec 2588 17 2685
mp 2569 2686 830
mp 2552 2687 830
mp 656 830 830
intro 2689
intro 2690
mp 2560 2688 2691
intro 2692
dne 2693
subst 2557 5 17 2694 830
intro 2695
mp 601 830 830
mp 2544 2697 830
intro 2698
mp 2552 2696 2699
mp 607 830 2700
intro 2701
gen 2702
mp 2546 830 2703
intro 2704
dne 2705
intro 2706
mp 2547 830 830
intro 2708
intro 2709
mp 2549 830 2710
intro 2711
dne 2712
mp 2547 2707 2713
intro 2714
mp 665 830 830
intro 2716
intro 2717
mp 2549 830 2718
intro 2719
dne 2720
mp 665 2715 2721
intro 2722
imp 655 1960
imp 661 2550
imp 2725 89
imp 2724 2726
mp 2725 830 830
intro 2728
intro 2729
mp 2727 830 2730
intro 2731
dne 2732
mp 661 2733 830
mp 2550 2723 2734
intro 2735
mp 546 830 830
intro 2737
intro 2738
mp 548 830 2739
intro 2740
dne 2741
mp 546 2736 2742
intro 2743
mp 543 830 830
intro 2745
intro 2746
mp 548 830 2747
intro 2748
dne 2749
mp 543 2744 2750
intro 2751
mp 549 2752 830
mp 2543 830 2753
intro 2754
gen 2755
mp 551 2539 2756
intro 2757
dne 2758
intro 2759
intro 2760
intro 2761
gen 2762
gen 2763
gen 2764
gen 2765
mp 636 2532 2766
intro 2767
= 441 203
imp 2769 89
all 2770
spec 278 137 830
= 273 285
imp 2773 89
all 2774
imp 2775 89
= 273 575
imp 2777 89
all 2778
imp 2779 89
= 576 5
imp 2781 89
all 2782
imp 2783 89
imp 2784 277
imp 2780 2785
imp 118 277
imp 352 2787
all 2788
spec 135 51 830
spec 2789 178 2790
spec 2786 137 2791
imp 112 283
spec 185 0 830
spec 2793 17 2794
mp 1893 2795 1900
mp 2776 2792 2796
intro 2697
intro 2798
mp 606 830 2799
intro 2800
dne 2801
mp 601 2797 2802
mp 1936 2772 2803
= 137 17
imp 617 89
imp 2805 2806
imp 2807 89
= 576 6
imp 2809 89
all 2810
imp 2811 89
* 203 137
+ 2813 122
= 2814 733
imp 2815 89
imp 2812 2816
imp 2817 89
* 203 17
+ 2819 5
= 2820 733
imp 2821 89
imp 183 2822
imp 2823 89
= 123 441
imp 2825 89
all 2826
imp 2827 89
+ 441 1
= 2829 122
imp 2830 89
all 2831
imp 2832 89
+ 733 1
= 2834 5
imp 2835 89
all 2836
imp 2837 89
= 8 733
imp 2839 89
all 2840
imp 2841 89
= 441 1
imp 2842 2843
imp 2838 2844
spec 224 137 830
spec 2845 17 2846
= 597 178
imp 2848 89
all 2849
imp 2850 89
* 6 122
+ 2852 17
= 2853 932
+ 58 137
= 2855 932
imp 2856 1838
imp 2854 2857
imp 2851 2858
= 576 285
imp 2860 89
all 2861
imp 2862 89
* 178 5
+ 2864 122
= 2865 1166
* 178 1
+ 2867 441
= 2868 1166
imp 2869 214
imp 2866 2870
imp 2863 2871
all 2872
+ 577 1
= 2874 575
imp 2875 89
all 2876
imp 2877 89
* 285 5
+ 2879 137
= 2880 2641
+ 290 17
= 2882 2641
imp 2883 214
imp 2881 2884
imp 2878 2885
all 2886
all 2887
= 583 2666
= 586 2666
imp 2890 214
imp 2889 2891
imp 581 2892
all 2893
all 2894
all 2895
v n11
= 583 2897
= 586 2897
imp 2899 214
imp 2898 2900
imp 581 2901
all 2902
all 2903
all 2904
all 2905
spec 595 733 830
spec 2906 1 2907
spec 2896 5 2908
spec 2888 122 2909
spec 2873 17 2910
spec 2859 137 2911
mp 183 2912 830
mp 2821 2913 830
mp 2815 2914 830
mp 2833 2847 2915
= 2874 178
imp 2917 89
all 2918
imp 2919 89
* 6 441
+ 2921 137
= 2922 932
+ 58 17
= 2924 932
imp 2925 2842
imp 2923 2926
imp 2920 2927
s 733
+ 2929 1
= 2930 285
imp 2931 89
all 2932
imp 2933 89
+ 2864 441
= 2935 1166
+ 2867 122
= 2937 1166
imp 2938 214
imp 2936 2939
imp 2934 2940
all 2941
s 932
+ 2943 1
= 2944 575
imp 2945 89
all 2946
imp 2947 89
+ 2879 733
= 2949 2641
imp 2950 2884
imp 2948 2951
all 2952
all 2953
spec 2896 122 2908
spec 2954 5 2955
spec 2942 137 2956
spec 2928 17 2957
mp 2812 2958 830
mp 2815 2959 830
mp 2821 2960 830
mp 2828 2916 2961
mp 2805 830 2962
+ 2813 5
= 2814 2964
+ 1 137
= 2966 42
imp 2967 2805
+ 1 441
= 2969 13
imp 2970 2608
all 2971
spec 46 122 830
spec 2972 5 2973
spec 2968 2813 2974
= 2922 1
= 932 1
= 2853 2924
refl 137
law 2979
subst 2367 137 17 2962 2980
refl 2820
law 2982
subst 2978 17 137 2981 2983
= 1 2853
subst 2985 2820 733 830 2983
subst 2977 2820 2964 2984 2986
subst 2976 733 2964 2987 830
mp 2965 2975 2988
mp 617 2963 2989
intro 2990
intro 2991
mp 2821 830 830
intro 2993
intro 2994
mp 2823 830 2995
intro 2996
dne 2997
mp 2821 2992 2998
intro 2999
mp 183 830 830
intro 3001
intro 3002
mp 2823 830 3003
intro 3004
dne 3005
mp 183 3000 3006
intro 3007
+ 1082 17
= 3009 932
imp 3010 89
imp 1875 3011
imp 3012 89
subst 3013 441 203 830 830
mp 2824 3008 3014
intro 3015
mp 2815 830 830
intro 3017
intro 3018
mp 2817 830 3019
intro 3020
dne 3021
mp 2815 3016 3022
intro 3023
mp 2812 830 830
intro 3025
intro 3026
mp 2817 830 3027
intro 3028
dne 3029
mp 2812 3024 3030
intro 3031
= 2874 5
imp 3033 89
all 3034
imp 3035 89
+ 1475 137
= 3037 932
imp 3038 89
imp 3036 3039
imp 3040 89
subst 3041 441 203 830 830
mp 2818 3032 3042
mp 2808 830 3043
intro 3044
gen 3045
mp 2771 2804 3046
intro 3047
dne 3048
intro 3049
intro 3050
gen 3051
gen 3052
gen 3053
gen 3054
gen 3055
gen 3056
mp 629 2768 3057
intro 3058
* 577 17
+ 3060 137
s 3061
+ 3062 1
= 3063 3061
imp 3064 89
all 3065
imp 3066 89
spec 191 583 830
* 577 5
+ 3069 122
+ 3070 1
= 3071 3061
imp 3072 89
all 3073
imp 3074 89
= 3063 3070
imp 3076 89
all 3077
imp 3078 89
* 2929 122
+ 3080 441
s 3081
+ 3082 1
* 2929 17
+ 3084 137
= 3083 3085
imp 3086 89
all 3087
imp 3088 89
+ 3085 1
= 3090 5
imp 3091 89
all 3092
imp 3093 89
= 3083 5
imp 3095 89
all 3096
imp 3097 89
imp 3094 3098
imp 3089 3099
* 2943 137
+ 3101 733
s 3102
+ 3103 1
= 3104 17
imp 3105 89
all 3106
imp 3107 89
= 3104 5
imp 3109 89
all 3110
imp 3111 89
imp 118 3112
imp 3108 3113
all 3114
s 583
spec 135 3116 830
spec 3115 586 3117
spec 3100 583 3118
+ 3060 577
+ 3120 1
= 3121 3070
imp 3122 89
all 3123
imp 3124 89
= 3063 3120
imp 3126 89
all 3127
imp 3128 89
+ 3080 2929
= 3083 3130
imp 3131 89
all 3132
imp 3133 89
+ 3130 1
= 3135 5
imp 3136 89
all 3137
imp 3138 89
imp 3139 3098
imp 3134 3140
+ 582 575
spec 3115 3142 3117
spec 3141 586 3143
+ 3060 575
+ 3145 1
= 3146 3120
imp 3147 89
all 3148
imp 3149 89
= 3063 3145
imp 3151 89
all 3152
imp 3153 89
+ 3080 577
= 3083 3155
imp 3156 89
all 3157
imp 3158 89
+ 3155 1
= 3160 5
imp 3161 89
all 3162
imp 3163 89
imp 3164 3098
imp 3159 3165
+ 582 285
spec 3115 3167 3117
spec 3166 3142 3168
= 3116 3167
= 3062 1
imp 3171 3098
spec 120 3116 830
spec 3172 3167 3173
= 1 3145
addS 582 122
law 3176
refl 3167
law 3178
subst 3175 3167 3116 3177 3179
mp 3170 3174 3180
mp 3154 3169 3181
+ 3060 1
= 3183 3060
imp 3184 89
all 3185
imp 3186 89
+ 3080 1
= 3188 3080
imp 3189 89
all 3190
imp 3191 89
+ 3080 5
= 3160 3193
imp 3194 89
all 3195
imp 3196 89
imp 3036 3197
imp 3192 3198
+ 3101 1
= 3200 3101
imp 3201 89
all 3202
imp 3203 89
+ 3101 17
+ 3205 1
+ 3101 5
= 3206 3207
imp 3208 89
all 3209
imp 3210 89
imp 118 3211
imp 3204 3212
all 3213
s 1166
* 3215 441
+ 3216 1
= 3217 122
imp 3218 89
all 3219
imp 3220 89
+ 3216 17
+ 3222 1
= 3223 145
imp 3224 89
all 3225
imp 3226 89
imp 118 3227
imp 3221 3228
all 3229
all 3230
spec 154 582 830
spec 3231 582 3232
spec 3214 285 3233
spec 3199 575 3234
spec 107 582 830
mp 3187 3235 3236
mp 581 3237 830
mp 3150 3182 3238
mp 3129 3144 3239
+ 3069 1
= 3241 3070
imp 3242 89
all 3243
imp 3244 89
= 3121 3069
imp 3246 89
all 3247
imp 3248 89
= 3135 3084
imp 3250 89
all 3251
imp 3252 89
+ 3084 1
= 3254 5
imp 3255 89
all 3256
imp 3257 89
imp 3258 3139
imp 3253 3259
+ 3101 2943
+ 3261 1
= 3262 17
imp 3263 89
all 3264
imp 3265 89
= 3262 5
imp 3267 89
all 3268
imp 3269 89
imp 118 3270
imp 3266 3271
all 3272
spec 135 3142 830
spec 3273 585 3274
spec 3260 586 3275
* 577 178
+ 3277 1
= 3278 3069
imp 3279 89
all 3280
imp 3281 89
= 3121 3277
imp 3283 89
all 3284
imp 3285 89
* 2929 285
= 3135 3287
imp 3288 89
all 3289
imp 3290 89
+ 3287 1
= 3292 5
imp 3293 89
all 3294
imp 3295 89
imp 3296 3139
imp 3291 3297
* 575 6
spec 3273 3299 3274
spec 3298 585 3300
= 3142 3299
= 3120 1
imp 3303 3139
spec 120 3142 830
spec 3304 3299 3305
= 1 3277
mulS 575 5
law 3308
refl 3299
law 3310
subst 3307 3299 3142 3309 3311
mp 3302 3306 3312
mp 3286 3301 3313
= 2874 577
imp 3315 89
all 3316
imp 3317 89
= 2930 2929
imp 3319 89
all 3320
imp 3321 89
* 2929 5
= 3292 3323
imp 3324 89
all 3325
imp 3326 89
imp 1875 3327
imp 3322 3328
= 2944 2943
imp 3330 89
all 3331
imp 3332 89
* 2943 17
+ 3334 1
* 2943 5
= 3335 3336
imp 3337 89
all 3338
imp 3339 89
imp 118 3340
imp 3333 3341
all 3342
+ 3215 1
= 3344 122
imp 3345 89
all 3346
imp 3347 89
* 3215 17
+ 3349 1
= 3350 158
imp 3351 89
all 3352
imp 3353 89
imp 118 3354
imp 3348 3355
all 3356
all 3357
spec 167 575 830
spec 3358 575 3359
spec 3343 6 3360
spec 3329 1 3361
spec 107 575 830
mp 3318 3362 3363
mp 196 3364 830
mp 3282 3314 3365
mp 3249 3276 3366
= 586 586
spec 3243 17 830
refl 586
law 3370
mp 3368 3369 3371
intro 3372
mp 3245 3367 3373
mp 3125 3240 3374
mp 3079 3119 3375
= 586 583
= 3070 1
imp 3378 3094
spec 120 586 830
spec 3379 583 3380
= 1 3061
refl 583
law 3383
subst 3382 583 441 830 3384
subst 3378 441 583 3385 830
mp 3377 3381 3386
mp 3075 3376 3387
mp 3067 3068 3388
intro 3389
imp 214 89
spec 573 1 830
spec 572 5 3392
mp 3391 3393 830
mp 196 3390 3394
intro 3395
dne 3396
intro 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
gen 3403
gen 3404
gen 3405
mp 596 3059 3406
intro 3407
imp 1813 89
spec 220 1 830
spec 219 5 3410
imp 131 89
= 8 122
imp 3413 89
all 3414
imp 3415 89
imp 3412 3416
spec 216 5 830
spec 3417 1 3418
mp 210 3419 830
mp 214 3411 3420
imp 618 131
spec 120 5 830
spec 3422 1 3423
refl 1
law 3425
subst 1813 1 5 830 3426
mp 114 3424 3427
mp 118 830 3428
intro 3429
mp 3409 3421 3430
intro 3431
gen 3432
gen 3433
mp 574 3408 3434
intro 3435
= 308 137
imp 3437 89
imp 307 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 277 3446
spec 320 5 830
spec 3447 1 3448
spec 1897 1 1898
spec 112 1 830
mp 112 3450 3451
subst 201 0 1 830 1903
mp 201 830 3453
intro 3454
mp 1895 3452 3455
mp 277 3449 3456
imp 2256 89
imp 655 201
imp 616 89
all 3460
imp 3461 89
imp 661 3462
imp 3463 89
imp 3459 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
spec 3467 5 830
imp 549 2465
imp 616 2366
all 3472
imp 2475 2393
all 3474
all 3475
spec 560 122 830
spec 3476 17 3477
spec 3473 5 3478
spec 3471 1 3479
mp 312 3480 830
mp 556 3470 3481
intro 3482
mp 3469 830 3483
intro 3484
gen 3485
mp 314 830 3486
intro 3487
dne 3488
mp 3458 830 3489
intro 3490
gen 3491
mp 317 3457 3492
intro 3493
dne 3494
mp 569 830 3495
intro 3496
= 0 0
imp 201 3498
* 5 0
+ 3500 1
= 3501 17
imp 3502 89
imp 356 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 277 3508
imp 3509 89
imp 3499 3510
imp 3511 89
spec 567 0 830
intro 1903
mp 3499 830 3514
imp 277 1895
spec 199 0 830
spec 3516 1 3517
mp 277 3518 830
subst 1813 1 0 830 3426
mp 1894 3519 3520
intro 3521
dne 3522
intro 3523
mp 3509 3515 3524
intro 3525
mp 3512 3513 3526
intro 3527
mp 569 830 3528
intro 3529
mp 202 3497 3530
intro 3531
dne 3532
gen 3533
gen 3534
mp 571 3436 3535
intro 3536
spec 3516 17 3517
= 273 178
imp 3539 89
all 3540
imp 3541 89
imp 196 277
imp 3542 3543
spec 2789 203 2790
spec 3544 17 3545
spec 2793 1 2794
mp 112 3547 3451
mp 283 3546 3548
mp 311 830 1911
intro 3550
dne 3551
mp 307 3549 3552
mp 328 3538 3553
refl 17
law 3555
subst 323 17 0 830 3556
mp 1888 3554 3557
intro 3558
dne 3559
intro 3560
mp 539 830 3561
spec 550 1 830
mp 312 3563 830
intro 3564
intro 3565
mp 553 3562 3566
intro 3567
intro 3568
gen 3569
gen 3570
gen 3571
gen 3572
mp 561 3537 3573
intro 3574
+ 122 69
+ 0 70
= 3576 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
spec 439 1 830
spec 438 5 3585
+ 137 69
= 3587 3577
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
+ 137 70
= 3576 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
+ 137 158
+ 441 241
= 3603 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 441 158
+ 17 241
= 3612 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
= 3603 3613
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3620 3627
imp 3611 3628
+ 441 475
= 3630 487
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
= 3630 478
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 485 3644
imp 3637 3645
all 3646
spec 473 1 830
spec 472 5 3648
spec 3647 17 3649
spec 3629 0 3650
+ 122 70
= 3587 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 425 3604
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3620 3666
spec 497 1 830
spec 496 17 3668
spec 3667 5 3669
+ 441 1310
+ 17 1970
= 3671 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 3620
imp 872 3680
= 241 733
imp 3682 89
all 3683
imp 3684 89
+ 122 2134
+ 17 2013
= 3686 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 485
imp 3685 3695
all 3696
spec 507 1 830
spec 506 122 3698
spec 3697 17 3699
spec 3681 5 3700
mp 521 830 830
intro 3702
intro 3703
mp 523 830 3704
intro 3705
dne 3706
mp 520 3707 833
intro 3708
dne 3709
mp 384 3701 3710
mp 452 3711 830
mp 3659 3670 3712
mp 3602 3651 3713
spec 510 1 830
spec 509 17 3715
mp 523 830 858
intro 3717
dne 3718
mp 380 3716 3719
mp 3594 3714 3720
mp 3584 3586 3721
mp 262 830 3722
mp 384 830 3710
imp 737 380
imp 515 3725
all 3726
imp 3727 89
imp 872 3728
imp 3729 89
imp 3730 89
imp 841 3731
mp 3730 830 830
intro 3733
intro 3734
mp 3732 830 3735
intro 3736
dne 3737
mp 3727 830 830
intro 3739
intro 3740
mp 3729 3738 3741
intro 3742
dne 3743
spec 3726 1 3744
+ 441 69
= 3746 3577
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
spec 438 122 3585
= 3746 3595
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
+ 733 158
= 3762 3604
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 3762 3613
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3620 3776
imp 3769 3777
+ 932 475
= 3779 487
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 3779 478
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 485 3793
imp 3786 3794
all 3795
spec 472 122 3648
spec 3796 17 3797
spec 3778 0 3798
+ 441 70
= 3587 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
spec 3667 122 3669
= 2135 3687
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 3620
imp 931 3816
= 241 932
imp 3818 89
all 3819
imp 3820 89
+ 122 2155
+ 17 2157
= 3822 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 485
imp 3821 3831
all 3832
spec 506 137 3698
spec 3833 17 3834
spec 3817 122 3835
mp 515 3836 830
+ 137 1970
= 3671 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
+ 733 2134
= 3846 3687
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
+ 17 2134
+ 733 2013
= 3854 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3853 3862
+ 17 2155
= 3864 2158
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3830 3871
all 3872
spec 497 137 830
spec 3873 122 3874
spec 3863 17 3875
mp 3845 3876 830
mp 2131 3837 3877
mp 3807 3808 3878
mp 3761 3799 3879
mp 380 3716 830
mp 3594 3880 3881
mp 3753 3754 3882
mp 384 3745 3883
mp 515 3884 830
intro 3885
intro 3886
gen 3887
mp 526 3724 3888
intro 3889
mp 529 3723 3890
intro 3891
intro 3892
intro 3893
gen 3894
gen 3895
gen 3896
gen 3897
mp 538 3575 3898
intro 3899
+ 0 477
= 476 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
+ 17 2290
= 3909 426
imp 3910 89
all 3911
imp 3912 89
spec 3906 0 830
+ 5 2283
= 3915 3577
spec 3911 1 830
= 3909 1
= 158 1
+ 0 158
= 1 3920
= 3920 1
+ 0 1078
spec 3 1078 830
= 3920 2
refl 3577
law 3926
subst 3925 70 1078 1085 3927
subst 3922 3923 1078 3924 3928
subst 3921 3577 1078 3929 3927
subst 3919 1078 3577 3930 1085
subst 1081 70 5 830 1087
subst 618 70 3577 3931 3932
+ 5 0
add0 5
law 3935
= 3909 25
refl 3915
law 3938
subst 3937 2283 0 2299 3939
subst 3918 3934 5 3936 3940
subst 3918 5 3577 3933 3941
mp 3916 3917 3942
intro 3943
mp 3913 3914 3944
intro 3945
mp 3908 830 3946
intro 3947
gen 3948
mp 436 830 3949
intro 3950
dne 3951
intro 3952
gen 3953
gen 3954
mp 511 3900 3955
intro 3956
+ 122 1970
= 2123 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
+ 137 2013
= 2135 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
+ 733 2155
+ 441 2157
= 3974 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
* 932 544
+ 441 3983
= 3984 3966
imp 3985 89
all 3986
imp 3987 89
spec 3980 69 830
* 733 69
+ 137 3990
* 733 70
+ 122 3992
= 3991 3993
spec 3986 70 830
= 3984 1
* 911 5
+ 137 3997
* 932 122
* 3999 17
+ 441 4000
= 4001 1
+ 441 911
= 4003 1
= 2123 1
+ 122 1309
* 3999 5
+ 137 4007
= 4008 1
* 17 733
* 1 4010
+ 4011 122
* 932 158
+ 137 4013
= 1 4014
= 4014 1
+ 122 4011
= 138 2966
spec 15 122 830
spec 4018 4011 4019
= 4014 138
= 4013 1
* 733 1078
* 932 1183
= 4024 1
* 1 911
* 5 3999
= 4027 59
* 1 932
= 2013 4029
spec 66 733 830
spec 4030 17 4031
refl 4026
law 4033
subst 4028 911 4010 4032 4034
* 1 733
* 4036 17
* 5 932
* 4038 1
* 5 2013
= 4039 4040
spec 85 733 1598
spec 4041 17 4042
* 1970 17
* 2134 122
= 4045 1082
spec 4030 1 4031
refl 4044
law 4048
subst 4046 1970 4036 4047 4049
= 1 4045
* 2134 1
* 932 59
= 4052 4053
* 2155 1
* 1166 59
= 4055 4056
all 4057
spec 86 733 830
spec 4058 1 4059
spec 4054 17 4060
subst 4051 4044 4023 4061 4049
subst 4025 4044 4037 4050 4062
subst 4025 4037 4026 4043 4063
subst 4025 4026 4011 4035 4064
= 4013 2013
refl 3992
law 4067
subst 4066 70 1078 1085 4068
subst 4022 4023 4011 4065 4069
refl 3993
law 4071
subst 4021 3992 4011 4070 4072
subst 4016 4017 4012 4020 4073
subst 4015 3993 4012 4074 4072
= 4008 138
= 4007 1
* 4010 1
* 122 932
* 4079 5
= 4080 1
* 17 4036
* 122 4038
= 4083 1
* 1078 733
spec 1627 733 1628
* 70 733
* 158 932
= 4088 4029
refl 4087
law 4090
subst 4089 70 1078 1085 4091
= 1 4088
spec 1494 733 1638
subst 4093 4087 4082 4094 4091
subst 4084 4087 4085 4092 4095
subst 4084 4085 4011 4086 4096
* 17 1970
* 122 2134
= 4099 241
refl 4098
law 4101
subst 4100 1970 4036 4047 4102
* 4079 1
* 122 2013
= 4104 4105
spec 1636 733 1637
spec 4106 1 4107
subst 4081 4098 4082 4103 4108
subst 4081 4082 4011 4097 4109
= 4007 64
refl 1309
law 4112
subst 4111 911 4010 4032 4113
subst 4077 4078 4011 4110 4114
refl 4006
law 4116
subst 4076 1309 4011 4115 4117
subst 4009 4017 4012 4020 4118
subst 4009 4012 3993 4075 4119
+ 137 64
= 2123 4121
= 1 3999
refl 911
law 4124
subst 4123 911 441 830 4125
refl 445
law 4127
subst 4122 441 911 4126 4128
subst 4005 4006 3993 4120 4129
subst 4004 445 3993 4130 830
+ 441 1078
= 4001 4132
refl 3998
law 4134
subst 4133 911 441 830 4135
subst 4002 443 3993 4131 4136
* 5 4010
+ 4138 137
= 1 4001
+ 137 4138
= 2829 2969
spec 15 137 830
spec 4142 4138 4143
= 4001 2829
= 4000 1
* 4010 5
* 4079 17
= 4148 1
* 5 733
* 17 4150
* 17 932
* 122 4152
= 4153 1
* 1417 733
= 1620 1643
spec 1495 17 1496
spec 4156 733 4157
* 69 733
* 544 932
= 4160 4029
spec 1083 5 1084
refl 4159
law 4163
subst 4161 69 1417 4162 4164
= 1 4160
= 710 1575
spec 1636 5 1637
spec 4167 733 4168
subst 4166 4159 4151 4169 4164
subst 4154 4159 4155 4165 4170
subst 4154 4155 4138 4158 4171
* 17 1310
* 932 17
* 122 4174
= 4175 241
spec 4030 5 4031
refl 4173
law 4178
subst 4176 1310 4150 4177 4179
spec 4106 5 4107
subst 4149 4173 4151 4180 4181
subst 4149 4151 4138 4172 4182
= 4000 1078
refl 3997
law 4185
subst 4184 911 4010 4032 4186
subst 4146 4147 4138 4183 4187
subst 4145 3997 4138 4188 4135
subst 4002 4141 4139 4144 4189
subst 4140 3998 4139 4190 4135
= 3984 2829
= 3983 1
* 733 1417
* 932 757
= 4195 1
* 5 911
* 17 3999
= 4198 70
refl 4197
law 4200
subst 4199 911 4010 4032 4201
* 4150 17
* 4152 1
* 17 2013
= 4204 4205
spec 1495 733 1496
spec 4206 17 4207
* 1310 17
* 4174 122
= 4210 1082
refl 4209
law 4212
subst 4211 1310 4150 4177 4213
= 1 4210
* 4174 1
* 932 70
= 4216 4217
spec 4058 5 4059
spec 4218 17 4219
subst 4215 4209 4194 4220 4213
subst 4196 4209 4203 4214 4221
subst 4196 4203 4197 4208 4222
subst 4196 4197 4138 4202 4223
= 3983 2013
refl 3990
law 4226
subst 4225 69 1417 4162 4227
subst 4193 4194 4138 4224 4228
refl 3991
law 4230
subst 4192 3990 4138 4229 4231
subst 3996 4141 4139 4144 4232
subst 3996 4139 3998 4191 4233
subst 3996 3998 3993 4137 4234
mp 3994 3995 4235
intro 4236
mp 3988 3989 4237
intro 4238
mp 3982 830 4239
intro 4240
gen 4241
mp 448 830 4242
intro 4243
dne 4244
mp 3973 830 4245
intro 4246
gen 4247
mp 451 830 4248
intro 4249
dne 4250
mp 3965 830 4251
intro 4252
gen 4253
mp 501 830 4254
intro 4255
dne 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
mp 508 3957 4263
intro 4264
spec 2129 1 830
= 478 476
spec 2117 5 830
+ 137 1302
= 1 4269
refl 476
law 4271
subst 4270 476 478 830 4272
mp 4267 4268 4273
intro 4274
mp 2119 4266 4275
intro 4276
mp 2131 830 4277
intro 4278
gen 4279
mp 481 830 4280
intro 4281
dne 4282
mp 2122 830 4283
intro 4284
gen 4285
mp 484 830 4286
intro 4287
dne 4288
intro 4289
gen 4290
gen 4291
gen 4292
mp 498 4265 4293
intro 4294
= 3671 3958
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 3846 3966
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
+ 932 2155
= 4310 3975
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
* 2641 5
+ 1166 4318
* 2641 1
+ 733 4320
= 4319 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
* 1166 143
+ 932 4329
= 4330 3975
imp 4331 89
all 4332
imp 4333 89
spec 4326 145 830
* 932 145
+ 733 4336
* 932 25
+ 137 4338
= 4337 4339
spec 4332 25 830
= 4330 1
+ 733 3999
+ 4343 2134
* 1166 137
+ 932 4345
* 1166 17
+ 4346 4347
= 4348 1
+ 441 4174
+ 4350 2134
+ 733 2646
+ 4352 4347
= 4353 1
+ 2135 4174
+ 733 4347
+ 4356 2646
= 4357 1
+ 3966 4174
+ 441 2155
+ 4360 2646
= 4361 1
+ 4152 137
+ 4029 4363
* 1166 145
+ 441 4365
= 1 4366
= 4366 1
+ 4029 4152
+ 137 4369
* 5 1166
* 122 1166
+ 4371 4372
+ 441 4373
= 4374 1
+ 137 4152
+ 4029 4376
+ 441 4372
+ 4371 4378
+ 4371 1
= 4379 4380
spec 4142 4152 4143
refl 4377
law 4383
subst 4381 4376 4363 4382 4384
+ 441 4380
+ 4371 2829
= 4386 4387
+ 733 8
+ 5 2834
= 4389 4390
all 4391
spec 34 137 830
spec 4392 4029 4393
spec 4388 4152 4394
subst 4375 4377 4364 4385 4395
= 4366 2829
= 4365 1
* 932 42
+ 5 122
* 1166 4400
= 4401 1
+ 2013 4174
+ 2155 2646
= 4404 1
+ 4029 4174
+ 4371 2646
= 4407 4380
* 1 1166
= 2157 4409
spec 66 932 830
spec 4410 17 4411
refl 4406
law 4413
subst 4408 4174 4152 4412 4414
+ 1 2646
= 4404 4416
spec 4410 1 4411
refl 4403
law 4419
subst 4417 2013 4029 4418 4420
subst 4405 4406 4369 4415 4421
* 1166 8
+ 2155 2157
= 4423 4424
* 2641 8
+ 4318 4320
= 4426 4427
all 4428
spec 74 932 830
spec 4429 1 4430
spec 4425 17 4431
subst 4402 4403 4369 4422 4432
= 4365 2157
+ 1 122
= 123 4435
spec 15 17 830
spec 4436 1 4437
refl 4338
law 4439
subst 4434 25 42 4438 4440
subst 4398 4399 4369 4433 4441
refl 4339
law 4443
subst 4397 4338 4369 4442 4444
subst 4368 4370 4364 4396 4445
subst 4367 4339 4364 4446 4444
+ 4029 137
+ 4448 4152
+ 4371 441
+ 4450 4372
= 4451 1
+ 4450 1
= 4453 4387
* 17 2641
+ 4455 5
+ 4456 1
+ 4455 8
= 4457 4458
all 4459
spec 23 4029 830
spec 4460 137 4461
spec 4454 4152 4462
subst 4452 4377 4364 4385 4463
+ 4448 4174
+ 4450 2646
= 4466 4453
refl 4465
law 4468
subst 4467 4174 4152 4412 4469
= 4361 4416
= 4360 1
+ 137 4029
spec 4142 4029 4143
= 4360 2829
refl 3966
law 4476
subst 4475 2013 4029 4418 4477
subst 4472 4473 4448 4474 4478
refl 4359
law 4480
subst 4471 3966 4448 4479 4481
subst 4362 4465 4449 4470 4482
subst 4362 4449 4364 4464 4483
subst 4362 4364 4339 4447 4484
= 4357 4416
refl 4355
law 4487
subst 4486 2135 3966 830 4488
subst 4358 4359 4339 4485 4489
+ 4152 441
+ 4038 4491
= 1 4357
+ 4038 441
+ 4494 4152
* 17 1166
+ 4496 733
+ 4497 4372
= 4498 1
+ 441 4152
+ 4038 4500
+ 733 4372
+ 4496 4502
+ 4496 1
= 4503 4504
+ 1 733
= 2834 4506
spec 15 441 830
spec 4507 4152 4508
refl 4501
law 4510
subst 4505 4500 4491 4509 4511
+ 4497 1
+ 4496 2834
= 4513 4514
* 122 2641
+ 4516 5
+ 4517 1
+ 4516 8
= 4518 4519
all 4520
spec 23 4038 830
spec 4521 441 4522
spec 4515 4152 4523
subst 4499 4501 4492 4512 4524
+ 4494 4174
+ 4497 2646
= 4527 4513
refl 4526
law 4529
subst 4528 4174 4152 4412 4530
= 4356 1
+ 441 4038
spec 4507 4038 4508
= 4356 2834
spec 4410 5 4411
refl 2135
law 4537
subst 4535 2134 4038 4536 4538
subst 4532 4533 4494 4534 4539
subst 4486 2135 4494 4540 4488
subst 4358 4526 4495 4531 4541
subst 4358 4495 4492 4525 4542
subst 4493 4355 4492 4543 4488
+ 4491 4038
+ 4372 733
+ 4546 4496
= 4547 1
+ 4152 4494
+ 4372 4504
+ 4372 1
+ 4496 4551
= 4550 4552
* 137 2641
+ 4554 8
+ 4554 1
+ 5 4556
= 4555 4557
all 4558
spec 34 4152 830
spec 4559 4038 4560
spec 4553 441 4561
+ 4152 4533
+ 733 4496
+ 4372 4564
= 4565 4551
refl 4563
law 4567
subst 4566 4533 4494 4534 4568
+ 4546 1
+ 4372 2834
= 4570 4571
+ 4554 5
+ 4573 1
= 4574 4555
all 4575
spec 23 4152 830
spec 4576 441 4577
spec 4572 4038 4578
subst 4548 4563 4549 4569 4579
subst 4548 4549 4492 4562 4580
+ 4491 2134
+ 4546 4347
= 4583 4570
refl 4582
law 4585
subst 4584 2134 4038 4536 4586
+ 1 4347
= 4353 4588
= 4352 1
= 4352 2834
refl 4350
law 4592
subst 4591 4174 4152 4412 4593
subst 4590 4500 4491 4509 4594
refl 4351
law 4596
subst 4589 4350 4491 4595 4597
subst 4354 4582 4545 4587 4598
subst 4354 4545 4492 4581 4599
subst 4354 4492 4355 4544 4600
subst 4354 4355 4339 4490 4601
= 4348 4588
refl 4344
law 4604
subst 4603 4343 4350 830 4605
subst 4349 4351 4339 4602 4606
+ 4079 733
+ 4038 4608
= 1 4348
+ 4608 4038
* 137 1166
+ 4612 932
+ 4613 4496
= 4614 1
+ 4038 733
+ 4079 4616
+ 4612 4504
+ 4612 1
+ 4496 4619
= 4618 4620
* 441 2641
+ 4622 8
+ 4622 1
+ 5 4624
= 4623 4625
all 4626
spec 34 4079 830
spec 4627 4038 4628
spec 4621 733 4629
+ 733 4038
+ 4079 4631
+ 932 4496
+ 4612 4633
= 4634 4619
+ 932 1
+ 1 932
= 4636 4637
spec 15 733 830
spec 4638 4038 4639
refl 4632
law 4641
subst 4635 4631 4616 4640 4642
+ 4613 1
+ 4612 4636
= 4644 4645
+ 4622 5
+ 4647 1
= 4648 4623
all 4649
spec 23 4079 830
spec 4650 733 4651
spec 4646 4038 4652
subst 4615 4632 4617 4643 4653
subst 4615 4617 4609 4630 4654
+ 4608 2134
+ 4613 4347
= 4657 4644
refl 4656
law 4659
subst 4658 2134 4038 4536 4660
= 4346 1
+ 733 4079
spec 4638 4079 4639
= 4346 4636
spec 4410 122 4411
refl 4343
law 4667
subst 4665 3999 4079 4666 4668
subst 4662 4663 4608 4664 4669
subst 4603 4343 4608 4670 4605
subst 4349 4656 4611 4661 4671
subst 4349 4611 4609 4655 4672
subst 4610 4344 4609 4673 4605
+ 4038 4079
+ 733 4675
+ 4496 4612
+ 932 4677
= 4678 1
+ 4038 4663
+ 932 4612
+ 4496 4681
= 4682 4504
refl 4680
law 4684
subst 4683 4663 4608 4664 4685
+ 932 4504
+ 4496 4636
= 4687 4688
+ 1166 8
+ 1166 1
+ 5 4691
= 4690 4692
all 4693
spec 34 733 830
spec 4694 4038 4695
spec 4689 4079 4696
subst 4679 4680 4609 4686 4697
= 4330 4636
= 4329 1
* 932 4400
+ 17 137
* 1166 4702
= 4703 1
+ 2134 3999
+ 4347 4345
= 4706 1
+ 4038 3999
+ 4496 4345
= 4709 4504
refl 4708
law 4711
subst 4710 3999 4079 4666 4712
+ 1 4345
= 4706 4714
refl 4705
law 4716
subst 4715 2134 4038 4536 4717
subst 4707 4708 4675 4713 4718
* 1166 25
+ 4347 2157
= 4720 4721
spec 4429 5 4430
spec 4722 122 4723
subst 4704 4705 4675 4719 4724
= 4329 2157
spec 4018 5 4019
refl 4336
law 4728
subst 4726 145 4400 4727 4729
subst 4700 4701 4675 4725 4730
refl 4337
law 4732
subst 4699 4336 4675 4731 4733
subst 4342 4676 4609 4698 4734
subst 4342 4609 4344 4674 4735
subst 4342 4344 4339 4607 4736
mp 4340 4341 4737
intro 4738
mp 4334 4335 4739
intro 4740
mp 4328 830 4741
intro 4742
gen 4743
mp 3969 830 4744
intro 4745
dne 4746
mp 4317 830 4747
intro 4748
gen 4749
mp 3972 830 4750
intro 4751
dne 4752
mp 4309 830 4753
intro 4754
gen 4755
mp 448 830 4756
intro 4757
dne 4758
mp 4302 830 4759
intro 4760
gen 4761
mp 451 830 4762
intro 4763
dne 4764
intro 4765
intro 4766
gen 4767
gen 4768
gen 4769
gen 4770
mp 474 4295 4771
intro 4772
+ 122 156
= 477 4774
imp 4775 89
all 4776
imp 4777 89
= 477 156
imp 4779 89
all 4780
imp 4781 89
+ 137 5
= 444 4783
imp 4784 89
all 4785
imp 4786 89
= 444 137
imp 4788 89
all 4789
imp 4790 89
imp 4787 4791
imp 974 4792
= 1970 5
imp 4794 89
all 4795
imp 4796 89
= 1970 18
imp 4798 89
all 4799
imp 4800 89
= 1970 17
imp 4802 89
all 4803
imp 4804 89
imp 4801 4805
imp 4797 4806
all 4807
spec 423 122 830
spec 4808 17 4809
spec 4793 158 4810
= 158 158
spec 4780 5 830
refl 158
law 4814
mp 4812 4813 4815
intro 4816
mp 4782 4811 4817
= 241 425
spec 4776 1 830
= 475 1
= 1 4774
refl 425
law 4823
subst 4822 425 426 830 4824
+ 0 475
= 1 4826
= 4826 1
+ 0 1082
spec 3 1082 830
= 4826 2
refl 426
law 4832
subst 4831 241 1082 1604 4833
subst 4828 4829 1082 4830 4834
subst 4827 426 1082 4835 4833
subst 4821 1082 426 4836 1604
subst 4821 426 425 4825 4837
mp 4819 4820 4838
intro 4839
mp 4778 4818 4840
mp 502 830 4841
intro 4842
gen 4843
mp 429 830 4844
intro 4845
dne 4846
mp 245 830 4847
intro 4848
gen 4849
mp 432 830 4850
intro 4851
dne 4852
intro 4853
gen 4854
gen 4855
mp 440 4773 4856
intro 4857
+ 5 17
= 241 4859
imp 4860 89
all 4861
imp 4862 89
= 477 18
imp 4864 89
all 4865
imp 4866 89
imp 4867 1239
imp 1679 4868
= 444 18
imp 4870 89
all 4871
imp 4872 89
imp 4873 974
imp 1245 4874
all 4875
spec 418 17 830
spec 4876 1 4877
spec 4869 5 4878
mp 414 4879 830
spec 2427 1 2428
subst 1239 8 13 4881 830
mp 4863 4880 4882
intro 4883
intro 4884
gen 4885
gen 4886
gen 4887
mp 424 4858 4888
intro 4889
+ 122 17
= 477 4891
imp 4892 89
all 4893
+ 137 122
+ 4895 1
= 4896 137
imp 4897 89
all 4898
imp 4899 89
spec 102 137 830
subst 4797 0 17 3557 4901
intro 4902
= 123 0
imp 4904 89
all 4905
imp 4906 89
spec 257 17 830
+ 122 137
+ 4909 1
+ 0 137
= 4910 4911
imp 4912 89
all 4913
imp 4914 89
+ 4783 1
+ 0 5
= 4916 4917
imp 4918 89
all 4919
imp 4920 89
= 138 0
imp 4922 89
all 4923
imp 4924 89
imp 4921 4925
+ 441 5
+ 4927 1
= 4928 18
imp 4929 89
all 4930
imp 4931 89
= 2829 17
imp 4933 89
all 4934
imp 4935 89
imp 4932 4936
all 4937
spec 176 17 830
spec 4938 0 4939
spec 4926 122 4940
= 4896 4911
imp 4942 89
all 4943
imp 4944 89
= 4910 4895
imp 4946 89
all 4947
imp 4948 89
+ 137 441
+ 4950 1
+ 441 137
= 4951 4952
imp 4953 89
all 4954
imp 4955 89
+ 4952 1
= 4957 5
imp 4958 89
all 4959
imp 4960 89
= 4951 5
imp 4962 89
all 4963
imp 4964 89
imp 4961 4965
imp 4956 4966
+ 0 122
+ 441 733
+ 4969 1
= 4970 17
imp 4971 89
all 4972
imp 4973 89
= 4970 5
imp 4975 89
all 4976
imp 4977 89
imp 118 4978
imp 4974 4979
all 4980
+ 17 122
spec 135 4982 830
spec 4981 4891 4983
spec 4967 4968 4984
= 4982 4891
= 4909 1
imp 4987 4965
spec 120 4982 830
spec 4988 4891 4989
= 1 4895
spec 4018 17 4019
refl 4891
law 4993
subst 4991 4891 4982 4992 4994
mp 4986 4990 4995
mp 4949 4985 4996
= 138 4911
imp 4998 89
all 4999
imp 5000 89
= 4957 441
imp 5002 89
all 5003
imp 5004 89
= 2829 5
imp 5006 89
all 5007
imp 5008 89
imp 5009 4961
imp 5005 5010
+ 733 441
+ 5012 1
= 5013 17
imp 5014 89
all 5015
imp 5016 89
= 5013 5
imp 5018 89
all 5019
imp 5020 89
imp 118 5021
imp 5017 5022
all 5023
spec 135 4891 830
spec 5024 122 5025
spec 5011 4968 5026
mp 4900 5027 830
= 122 4968
= 137 1
imp 5030 5009
spec 120 122 830
spec 5031 4968 5032
= 1 4911
spec 3 122 830
refl 4968
law 5036
subst 5034 4968 122 5035 5037
mp 5029 5033 5038
mp 5001 5028 5039
mp 4945 4997 5040
mp 4915 4941 5041
mp 4907 4908 5042
mp 322 4903 5043
intro 5044
= 2579 137
imp 5046 89
all 5047
imp 5048 89
= 4896 442
imp 5050 89
all 5051
imp 5052 89
= 4957 911
imp 5054 89
all 5055
imp 5056 89
+ 911 1
= 5058 5
imp 5059 89
all 5060
imp 5061 89
imp 5062 4961
imp 5057 5063
spec 5024 477 5025
spec 5064 122 5065
= 4891 477
= 4895 1
imp 5068 4961
spec 120 4891 830
spec 5069 477 5070
= 1 442
refl 477
law 5073
subst 5072 477 4891 830 5074
mp 5067 5071 5075
mp 5053 5066 5076
= 2355 137
imp 5078 89
all 5079
imp 5080 89
= 2579 1302
imp 5082 89
all 5083
imp 5084 89
* 733 122
= 5058 5086
imp 5087 89
all 5088
imp 5089 89
+ 5086 1
= 5091 5
imp 5092 89
all 5093
imp 5094 89
imp 5095 5062
imp 5090 5096
+ 3999 1
= 5098 17
imp 5099 89
all 5100
imp 5101 89
= 5098 5
imp 5103 89
all 5104
imp 5105 89
imp 118 5106
imp 5102 5107
all 5108
spec 135 477 830
spec 5109 475 5110
spec 5097 122 5111
= 2829 441
imp 5113 89
all 5114
imp 5115 89
= 2834 733
imp 5117 89
all 5118
imp 5119 89
= 5058 1310
imp 5121 89
all 5122
imp 5123 89
imp 118 5124
imp 5120 5125
= 4636 932
imp 5127 89
all 5128
imp 5129 89
+ 4174 1
= 5131 2134
imp 5132 89
all 5133
imp 5134 89
imp 118 5135
imp 5130 5136
all 5137
= 4691 122
imp 5139 89
all 5140
imp 5141 89
+ 4347 1
= 5143 158
imp 5144 89
all 5145
imp 5146 89
imp 118 5147
imp 5142 5148
all 5149
all 5150
spec 167 137 830
spec 5151 137 5152
spec 5138 1 5153
spec 5126 5 5154
spec 107 137 830
mp 5116 5155 5156
mp 214 5157 3420
mp 5085 5112 5158
= 475 122
= 1302 1
imp 5161 5095
spec 120 475 830
spec 5162 122 5163
mp 5160 5164 830
mp 5081 5159 5165
mp 5049 5077 5166
mp 4900 5045 5167
mp 1683 830 5168
intro 5169
= 1970 137
imp 5171 89
all 5172
imp 5173 89
spec 5172 1 830
= 2115 4895
+ 1 1310
= 5177 2966
= 1310 137
imp 5178 5179
+ 1 4174
= 5181 13
= 4174 5
imp 5182 5183
all 5184
spec 46 444 830
spec 5185 122 5186
spec 5180 137 5187
= 3671 1
+ 1302 444
+ 5086 1310
= 5191 1
* 441 25
* 733 145
= 5194 1
= 5194 1970
refl 5193
law 5197
subst 5196 25 5 830 5198
subst 5195 442 4895 830 5199
= 1 5194
* 733 123
+ 5086 1970
= 5202 5203
* 932 8
+ 2134 2013
= 5205 5206
all 5207
spec 74 441 830
spec 5208 17 5209
spec 5204 1 5210
subst 5201 5193 5190 5211 5198
subst 5192 5193 4895 5200 5212
= 3671 5177
= 1 5086
refl 1302
law 5216
subst 5215 1302 137 830 5217
refl 2115
law 5219
subst 5214 137 1302 5218 5220
subst 5189 5190 4895 5213 5221
mp 5176 5188 5222
mp 1680 5175 5223
intro 5224
mp 5174 830 5225
intro 5226
gen 5227
mp 117 830 5228
intro 5229
dne 5230
mp 1683 830 5231
intro 5232
mp 210 5170 5233
intro 5234
dne 5235
mp 1683 830 5236
intro 5237
gen 5238
mp 4894 830 5239
intro 5240
dne 5241
mp 1679 830 5242
intro 5243
gen 5244
mp 244 830 5245
intro 5246
dne 5247
intro 5248
intro 5249
gen 5250
gen 5251
gen 5252
mp 419 4890 5253
intro 5254
mp 390 830 830
intro 5256
intro 5257
mp 392 830 5258
intro 5259
dne 5260
mp 262 830 830
intro 5262
intro 5263
mp 389 5261 5264
intro 5265
dne 5266
mp 262 830 5267
mp 392 830 858
intro 5269
dne 5270
mp 380 830 5271
imp 384 380
imp 515 5273
= 70 122
imp 5275 89
all 5276
imp 5277 89
all 5274
imp 5279 89
imp 5278 5280
imp 5281 89
imp 5282 89
imp 841 5283
mp 5282 830 830
intro 5285
intro 5286
mp 5284 830 5287
intro 5288
dne 5289
mp 5279 830 830
intro 5291
intro 5292
mp 5281 5290 5293
intro 5294
dne 5295
spec 5274 1 5296
mp 384 5297 830
mp 380 5298 830
intro 5299
intro 5300
gen 5301
mp 396 5272 5302
intro 5303
mp 399 5268 5304
intro 5305
intro 5306
gen 5307
gen 5308
gen 5309
mp 406 5255 5310
intro 5311
+ 17 51
+ 5313 1
+ 5 51
= 5314 5315
imp 5316 89
all 5317
imp 5318 89
= 4916 18
imp 5320 89
all 5321
imp 5322 89
= 138 17
imp 5324 89
all 5325
imp 5326 89
imp 5323 5327
all 5328
spec 176 5 830
spec 5329 1 5330
spec 174 51 5331
= 179 5315
imp 5333 89
all 5334
imp 5335 89
= 5314 178
imp 5337 89
all 5338
imp 5339 89
+ 122 51
+ 5341 1
= 5342 285
imp 5343 89
all 5344
imp 5345 89
= 5342 5
imp 5347 89
all 5348
imp 5349 89
imp 1875 5350
imp 5346 5351
+ 1 51
+ 137 51
+ 5354 1
= 5355 17
imp 5356 89
all 5357
imp 5358 89
= 5355 5
imp 5360 89
all 5361
imp 5362 89
imp 118 5363
imp 5359 5364
all 5365
spec 135 5315 830
spec 5366 6 5367
spec 5352 5353 5368
= 5315 6
= 5313 1
imp 5371 5350
spec 120 5315 830
spec 5372 6 5373
+ 51 5
= 1 178
= 178 1
spec 2427 51 2428
= 1 5313
s 3934
+ 17 0
s 5381
= 5382 203
refl 5380
law 5384
subst 5383 3934 5 3936 5385
addS 5 0
law 5387
subst 5371 5380 6 5386 5388
refl 5315
law 5390
subst 5379 5315 6 5389 5391
subst 5377 5315 5375 5378 5392
refl 6
law 5394
subst 5376 6 5375 5393 5395
subst 5371 5375 6 5396 5378
mp 5370 5374 5397
mp 5340 5369 5398
= 7 5315
imp 5400 89
all 5401
imp 5402 89
imp 196 1875
imp 2851 5404
= 576 17
imp 5406 89
all 5407
imp 5408 89
imp 118 2784
imp 5409 5410
all 5411
spec 135 6 830
spec 5412 203 5413
spec 5405 5353 5414
mp 183 5415 830
= 203 5353
= 6 1
imp 5418 196
spec 120 203 830
spec 5419 5353 5420
= 1 5315
spec 15 1 830
spec 14 51 5423
refl 5353
law 5425
subst 5422 5353 273 5424 5426
= 5315 1
+ 1 0
s 5429
= 5380 203
add0 1
law 5432
refl 5430
law 5434
subst 5431 5429 1 5433 5435
addS 1 0
law 5437
subst 5428 5430 203 5436 5438
subst 5422 5353 203 5439 5426
subst 5418 5353 273 5424 5440
subst 5418 273 5353 5427 5441
mp 5417 5421 5442
mp 5403 5416 5443
mp 5336 5399 5444
mp 5319 5332 5445
intro 5446
gen 5447
gen 5448
mp 376 5312 5449
intro 5450
imp 340 89
all 5452
imp 5453 89
imp 2347 89
all 5455
imp 5456 89
spec 5455 1 830
imp 549 2347
imp 616 2379
all 5460
imp 2475 2406
all 5462
all 5463
spec 344 122 830
spec 5464 17 5465
spec 5461 5 5466
spec 5459 1 5467
mp 312 5468 830
mp 340 5458 5469
intro 5470
mp 5457 830 5471
intro 5472
gen 5473
mp 314 830 5474
intro 5475
dne 5476
mp 5454 830 5477
intro 5478
gen 5479
mp 317 3457 5480
intro 5481
dne 5482
mp 371 830 5483
intro 5484
= 5 5
imp 201 5486
+ 59 17
= 5488 17
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 196 5493
imp 5494 89
imp 277 5495
imp 5496 89
imp 5487 5497
imp 5498 89
spec 369 5 830
intro 1421
mp 5487 830 5501
mp 5496 5502 3524
intro 5503
mp 5499 5500 5504
intro 5505
mp 371 830 5506
intro 5507
mp 202 5485 5508
intro 5509
dne 5510
gen 5511
gen 5512
mp 373 5451 5513
intro 5514
mp 324 830 3561
mp 307 830 3552
spec 331 5 830
mp 311 830 2490
intro 5519
dne 5520
mp 309 5518 5521
intro 5522
mp 333 5517 5523
intro 5524
intro 5525
mp 337 5516 5526
intro 5527
intro 5528
gen 5529
gen 5530
gen 5531
gen 5532
mp 345 5515 5533
intro 5534
spec 278 1 830
mp 277 5536 830
imp 2250 89
all 5538
imp 5539 89
imp 2263 89
all 5541
imp 5542 89
subst 347 5 203 830 1421
= 7 178
imp 5545 89
all 5546
imp 5547 89
+ 2867 5
= 5549 137
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
all 5557
spec 302 1 830
spec 301 17 5559
+ 2879 1
= 5561 441
imp 5562 89
imp 1855 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 7 577
imp 5572 89
all 5573
imp 5574 89
+ 582 1
= 5576 733
imp 5577 89
imp 5575 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
spec 5584 1 830
= 179 285
imp 5588 89
all 5589
imp 5590 89
imp 5591 5551
imp 5592 89
spec 5566 5 830
mp 5591 830 830
mp 5550 5595 830
intro 5596
mp 5593 5594 5597
intro 5598
mp 5568 5587 5599
intro 5600
mp 5586 830 5601
intro 5602
gen 5603
mp 5552 830 5604
intro 5605
dne 5606
intro 5607
mp 5553 830 830
intro 5609
intro 5610
mp 5555 830 5611
intro 5612
dne 5613
mp 5553 5608 5614
intro 5615
mp 5548 830 830
intro 5617
intro 5618
mp 5555 830 5619
intro 5620
dne 5621
mp 5548 5616 5622
intro 5623
mp 5556 5624 830
mp 5571 830 5625
intro 5626
gen 5627
mp 5558 5560 5628
intro 5629
dne 5630
subst 5543 203 5 5544 5631
mp 5540 830 5632
intro 5633
gen 5634
mp 206 5537 5635
intro 5636
dne 5637
intro 5638
gen 5639
gen 5640
mp 321 5535 5641
intro 5642
= 291 178
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 289 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 301 5653
all 5654
= 5549 0
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5548 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
ind 301
+ 58 0
= 5667 0
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 283 5672
imp 5673 89
spec 5663 0 830
spec 283 1 830
mp 283 830 5676
* 203 0
+ 5678 0
= 5679 0
spec 5669 0 830
* 6 0
+ 5682 0
= 5683 1
mul0 203
law 5685
add0 5678
law 5687
subst 5684 5678 0 5686 5688
mp 5680 5681 5689
intro 5690
mp 5671 5677 5691
intro 5692
mp 5674 5675 5693
intro 5694
mp 5665 5666 5695
+ 585 5
= 5697 285
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 1855 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
mp 295 830 830
intro 5708
intro 5709
mp 297 830 5710
intro 5711
dne 5712
* 577 1
+ 5714 5
= 5715 575
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5575 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
= 6 285
imp 5726 89
s 178
+ 5728 1
= 5729 575
imp 5730 89
all 5731
imp 5732 89
+ 585 178
= 5734 285
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
spec 5723 6 830
= 179 575
imp 5743 89
all 5744
imp 5745 89
imp 5377 89
s 285
+ 5748 1
= 5749 5
imp 5750 89
all 5751
imp 5752 89
imp 5747 5753
imp 1875 5754
spec 220 6 830
spec 5755 285 5756
mp 5746 5757 830
mp 5727 5758 830
mp 5733 830 5759
+ 290 6
= 5761 178
spec 5736 1 830
+ 582 178
= 5764 1
s 291
+ 582 17
s 5767
= 5768 203
refl 5766
law 5770
subst 5769 291 17 830 5771
addS 290 5
law 5773
subst 5765 5766 178 5772 5774
mp 5762 5763 5775
intro 5776
mp 5738 5760 5777
intro 5778
mp 5741 5742 5779
intro 5780
mp 5725 830 5781
intro 5782
+ 585 0
= 5784 285
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 2780 5789
imp 5790 89
spec 5723 0 830
spec 283 122 830
mp 2780 830 5793
* 285 203
+ 5795 0
= 5796 178
spec 5786 203 830
+ 3299 0
= 5799 1
+ 290 285
= 3142 1
+ 64 1
+ 64 178
= 5803 5804
= 1 575
subst 5376 6 285 830 5395
refl 285
law 5808
subst 5806 285 6 5807 5809
+ 58 6
refl 5811
law 5812
subst 5805 6 285 5810 5813
subst 5802 5761 178 5775 5814
mulS 285 1
law 5816
add0 5795
law 5818
subst 5800 5795 5801 5817 5819
subst 5800 5801 178 5815 5820
mp 5797 5798 5821
intro 5822
mp 5788 5794 5823
intro 5824
mp 5791 5792 5825
intro 5826
mp 5725 830 5827
intro 5828
mp 5727 5783 5829
intro 5830
dne 5831
mp 5725 830 5832
intro 5833
gen 5834
mp 294 5713 5835
intro 5836
dne 5837
intro 5838
mp 289 830 830
intro 5840
intro 5841
mp 297 830 5842
intro 5843
dne 5844
mp 289 5839 5845
mp 5707 830 5846
intro 5847
gen 5848
mp 300 830 5849
intro 5850
dne 5851
intro 5852
gen 5853
mp 5655 5696 5854
gen 5855
mp 303 5643 5856
intro 5857
gen 3548
mp 284 5858 5859
intro 5860
spec 208 1 830
mp 202 5862 3522
intro 5863
gen 5864
mp 279 5861 5865
intro 5866
mp 102 830 1428
spec 92 1 830
mp 92 830 5869
intro 830
intro 5871
gen 5872
mp 265 5870 5873
intro 5874
mp 268 5868 5875
intro 5876
gen 5877
mp 272 5867 5878
intro 5879
spec 224 1 830
spec 223 0 5881
mp 256 5882 830
mp 112 5883 3451
intro 5884
gen 5885
mp 258 5880 5886
intro 5887
= 477 544
imp 5889 89
all 5890
imp 5891 89
* 122 64
= 5893 69
spec 5890 64 830
* 137 1417
= 5896 1
* 241 5
* 475 17
= 5899 1078
refl 5898
law 5901
subst 5900 241 17 830 5902
= 1 5899
spec 1610 5 1611
subst 5904 5898 5893 5905 5902
subst 5897 5898 69 5903 5906
mp 5894 5895 5907
intro 5908
mp 5892 830 5909
intro 5910
gen 5911
mp 244 830 5912
intro 5913
dne 5914
intro 5915
gen 5916
gen 5917
gen 5918
mp 253 5888 5919
intro 5920
imp 127 89
= 231 230
= 123 137
imp 5924 89
all 5925
imp 5926 89
= 230 1455
imp 5928 1931
imp 5927 5929
= 1455 231
imp 5931 617
imp 5327 5932
all 5933
spec 236 5 830
spec 5934 17 5935
spec 5930 1 5936
imp 1865 89
imp 5938 1838
spec 216 17 830
spec 5939 5 5940
mp 5922 5941 830
mp 695 5937 5942
* 122 6
= 1 5944
refl 230
law 5946
subst 5945 230 231 830 5947
mp 5923 5943 5948
subst 347 5 17 5949 1421
mp 37 830 5950
intro 5951
= 1455 230
= 122 17
imp 5953 5954
imp 142 5955
* 137 203
= 5957 231
imp 5958 2584
imp 4936 5959
all 5960
spec 236 17 830
spec 5961 5 5962
spec 5956 1 5963
mp 127 5964 830
mp 232 5965 830
mp 37 830 5966
intro 5967
mp 5922 5952 5968
intro 5969
dne 5970
intro 5971
gen 5972
gen 5973
gen 5974
mp 240 5921 5975
intro 5976
* 1 6
= 5978 0
= 137 138
+ 137 0
= 1 5981
refl 2294
law 5983
subst 5982 2294 122 2296 5984
subst 5980 0 1 3520 5985
subst 5030 123 17 830 5986
intro 5987
= 5803 0
+ 1417 1
= 5990 0
imp 5991 201
spec 228 64 830
spec 5992 1 5993
+ 1417 5
= 5995 1
* 5 178
= 1 5997
mulS 1 5
law 5999
refl 5978
law 6001
subst 5998 5978 5803 6000 6002
subst 5996 5978 0 830 6003
mp 5989 5994 6004
mp 201 5988 6005
intro 6006
+ 5944 5978
+ 5944 0
= 6008 6009
+ 1 5997
= 6011 5429
= 5997 0
imp 6012 6013
* 17 285
+ 1 6015
= 6016 13
= 6015 5
imp 6017 6018
all 6019
spec 46 5978 830
spec 6020 0 6021
spec 6014 5944 6022
* 137 178
+ 6024 5997
= 6025 1
* 123 6
* 4783 178
= 6028 1
* 17 6
* 122 178
= 6031 1
+ 6024 0
= 1 6033
add0 5944
law 6035
refl 6009
law 6037
subst 6034 6009 5944 6036 6038
= 1 6024
refl 5944
law 6041
subst 6040 5944 6030 830 6042
subst 6032 5944 6009 6039 6043
* 1 178
= 6028 6045
refl 6027
law 6047
subst 6046 123 17 830 6048
subst 6029 6030 6009 6044 6049
+ 1183 122
+ 64 6051
+ 1 6052
= 1 6028
* 4435 5375
+ 5 137
+ 51 17
* 6056 6057
= 6058 1
+ 1 64
+ 6060 6051
+ 5 1417
+ 6062 1
+ 5 5990
= 6063 6064
spec 23 1 830
spec 22 64 6066
spec 6065 6051 6067
* 1 5375
* 122 5375
+ 6069 6070
* 5 6057
* 137 6057
+ 6072 6073
= 6074 1
+ 6060 6070
+ 6062 6073
= 6077 6063
= 6073 1
+ 122 1183
spec 4018 1183 4019
* 122 51
+ 6082 158
+ 1026 156
= 6084 1
+ 122 158
+ 137 156
= 6087 138
refl 6086
law 6089
subst 6088 158 1183 1504 6090
+ 1 156
= 6084 6092
spec 53 122 830
refl 6083
law 6095
subst 6093 6082 122 6094 6096
subst 6085 6086 6080 6091 6097
* 137 273
+ 1026 477
= 6099 6100
* 441 8
+ 442 444
= 6102 6103
all 6104
spec 74 122 830
spec 6105 51 6106
spec 6101 5 6107
subst 6079 6083 6080 6098 6108
subst 6079 6080 6051 6081 6109
refl 6076
law 6111
subst 6078 6070 6051 6110 6112
+ 1 6073
= 6074 6114
= 6072 1
+ 52 64
* 5 51
+ 6118 1417
+ 1 1417
= 6119 6120
spec 53 1 830
refl 6117
law 6123
subst 6121 52 1 6122 6124
* 5 273
+ 6118 59
= 6126 6127
spec 74 1 830
spec 73 51 6129
spec 6128 5 6130
subst 6116 6117 6060 6125 6131
refl 6071
law 6133
subst 6115 6069 6060 6132 6134
subst 6075 6076 6061 6113 6135
* 6056 1
+ 59 477
= 6137 6138
spec 80 1 830
spec 79 122 6140
spec 6139 5375 6141
subst 6059 6071 6061 6136 6142
subst 6059 6061 6053 6068 6143
* 4435 6
* 6056 178
= 6146 6137
refl 6145
law 6148
subst 6147 6 5375 5393 6149
spec 4018 1 4019
subst 6046 123 4435 6151 6048
subst 6029 6145 6055 6150 6152
subst 6029 6055 6053 6144 6153
subst 6054 6027 6053 6154 6048
+ 6051 6060
+ 752 137
+ 6157 6062
= 6158 1
+ 64 122
+ 1 6160
+ 1183 6161
+ 1417 137
+ 5 6163
+ 752 6164
= 6165 1
+ 1183 6160
+ 1 6167
+ 752 6163
+ 5 6169
= 6170 8
+ 752 5990
+ 752 1
+ 1417 6173
= 6172 6174
+ 1140 8
+ 1140 1
+ 5 6177
= 6176 6178
all 6179
spec 34 1183 830
spec 6180 64 6181
spec 6175 122 6182
refl 6168
law 6184
subst 6171 6167 6052 6183 6185
+ 752 8
+ 5 6173
= 6187 6188
spec 6180 1 6181
spec 6189 6160 6190
subst 6166 6168 6053 6186 6191
+ 122 6060
+ 1183 6193
+ 137 6062
+ 752 6195
= 6196 6173
= 6195 1
+ 122 64
+ 1 6199
+ 137 1417
+ 5 6201
= 6202 8
spec 4018 64 4019
refl 6200
law 6205
subst 6203 6199 6160 6204 6206
+ 137 8
+ 5 138
= 6208 6209
+ 441 8
+ 5 2829
= 6211 6212
all 6213
spec 34 122 830
spec 6214 1 6215
spec 6210 64 6216
subst 6198 6200 6161 6207 6217
refl 6194
law 6219
subst 6197 6193 6161 6218 6220
+ 6157 1
+ 752 138
= 6222 6223
+ 1140 5
+ 6225 1
= 6226 6176
all 6227
spec 23 1183 830
spec 6228 122 6229
spec 6224 6060 6230
subst 6159 6194 6162 6221 6231
subst 6159 6162 6053 6192 6232
+ 6051 5978
+ 6157 5997
= 6235 6222
= 5997 1
= 5997 59
subst 6238 6 5375 5393 6002
subst 6237 6069 6060 6132 6239
refl 6234
law 6241
subst 6236 5978 6060 6240 6242
= 6025 6011
= 6024 1
= 6024 477
subst 6246 6 5375 5393 6042
subst 6245 6070 6051 6110 6247
refl 6008
law 6249
subst 6244 5944 6051 6248 6250
subst 6026 6234 6156 6243 6251
subst 6026 6156 6053 6233 6252
subst 6026 6053 6027 6155 6253
subst 6026 6027 6009 6050 6254
mp 6010 6023 6255
mp 5979 6007 6256
mp 5954 830 6257
intro 6258
gen 6259
mp 126 830 6260
intro 6261
dne 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 237 5977 6268
intro 6269
+ 5 203
= 6271 0
= 203 0
imp 6272 6273
imp 227 6274
all 6275
= 5429 0
imp 6277 3498
ind 227
mp 6278 6279 3514
= 9 0
nz 8
law 6282
s 18
= 6284 1
+ 17 6
= 1 6286
addS 5 1
law 6288
refl 6271
law 6290
subst 6287 6271 9 6289 6291
subst 6285 6271 0 830 6292
mp 6281 6283 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
mp 6276 6280 6299
gen 6300
mp 229 6270 6301
intro 6302
= 179 17
imp 6304 89
all 6305
imp 6306 89
spec 191 5 830
spec 5412 1 5413
spec 1877 5 6309
imp 619 1875
imp 131 6311
spec 220 5 830
spec 6312 1 6313
mp 118 6314 830
mp 197 6315 830
mp 196 6310 6316
mp 214 6317 830
mp 6307 6308 6318
intro 6319
dne 6320
intro 6321
intro 6322
gen 6323
gen 6324
mp 225 6303 6325
intro 6326
mp 202 5862 830
= 576 122
imp 6329 89
all 6330
imp 6331 89
spec 6330 1 830
+ 575 5
= 6334 1
= 1 143
refl 145
law 6337
subst 6336 145 17 830 6338
subst 323 17 145 6339 3556
= 6334 138
+ 51 4435
+ 122 203
+ 137 6
= 1 6344
= 6344 1
+ 122 273
+ 137 5375
= 6348 1
+ 51 123
+ 51 4783
= 6351 273
refl 6350
law 6353
subst 6352 123 4435 6151 6354
+ 137 273
+ 51 138
= 6356 6357
spec 6214 51 6215
spec 6358 1 6359
subst 6349 6350 6342 6355 6360
= 6344 138
refl 6343
law 6363
subst 6362 203 273 5441 6364
subst 6346 6347 6342 6361 6365
subst 6345 6343 6342 6366 6364
+ 51 122
+ 6368 1
+ 51 137
+ 6370 5
= 6371 1
+ 6370 1
= 6373 6357
+ 5375 1
+ 51 8
= 6375 6376
all 6377
spec 23 51 830
spec 6378 122 6379
spec 6374 1 6380
subst 6372 6350 6342 6355 6381
= 6334 13
= 575 1
spec 4018 51 4019
= 1 5354
= 5354 1
s 2294
s 5981
= 6389 203
refl 6388
law 6391
subst 6390 2294 122 2296 6392
addS 122 0
law 6394
subst 6387 6388 285 6393 6395
refl 5341
law 6397
subst 6386 5341 285 6396 6398
subst 6384 5341 6368 6385 6399
refl 597
law 6401
subst 6383 285 6368 6400 6402
subst 6335 6369 6342 6382 6403
subst 6335 6342 6343 6367 6404
subst 6341 203 5 5544 6405
subst 6335 145 17 6340 6406
mp 1868 6333 6407
intro 6408
mp 6332 830 6409
intro 6410
gen 6411
mp 206 6328 6412
intro 6413
dne 6414
mp 1871 830 6415
intro 6416
= 122 123
= 1 2294
add0 17
law 6420
refl 5381
law 6422
subst 6419 5381 17 6421 6423
subst 6418 0 1 3520 6424
subst 2558 25 5 830 6425
mp 37 830 6426
intro 6427
dne 6428
mp 1871 830 6429
intro 6430
mp 202 6417 6431
intro 6432
dne 6433
mp 1871 830 6434
intro 6435
gen 6436
mp 117 830 6437
intro 6438
dne 6439
intro 6440
intro 6441
gen 6442
gen 6443
mp 221 6327 6444
intro 6445
imp 196 89
= 8 178
imp 6448 89
all 6449
imp 6450 89
imp 6447 6451
all 6452
imp 216 6453
all 6454
imp 112 89
imp 6456 256
all 6457
ind 216
mp 112 830 3451
intro 6460
dne 6461
intro 6462
gen 6463
mp 6458 6459 6464
= 8 575
imp 6466 89
all 6467
imp 6468 89
spec 185 1 830
spec 184 17 6470
spec 5939 1 830
imp 1865 2812
spec 185 17 830
spec 6473 1 6474
mp 131 6475 830
subst 2784 203 5 5544 6476
mp 1871 830 6477
intro 6478
mp 3412 6472 6479
mp 3416 6471 6480
subst 6469 203 5 5544 6481
mp 1766 830 6482
intro 6483
gen 6484
mp 206 6328 6485
intro 6486
dne 6487
mp 6451 830 6488
intro 6489
= 8 285
imp 6491 89
all 6492
imp 6493 89
spec 112 6 830
subst 6494 0 1 3520 6495
mp 6451 830 6496
intro 6497
mp 202 6490 6498
intro 6499
dne 6500
intro 6501
gen 6502
intro 6503
gen 6504
mp 6455 6465 6505
mp 217 6446 6506
intro 6507
imp 6273 89
= 6 203
imp 6510 89
all 6511
imp 6512 89
imp 6509 6513
imp 208 6514
all 6515
imp 3498 89
= 0 203
imp 6518 89
all 6519
imp 6520 89
imp 6517 6521
ind 208
mp 3498 830 1903
intro 6524
dne 6525
intro 6526
mp 6522 6523 6527
= 203 203
spec 6511 1 830
refl 203
law 6531
mp 6529 6530 6532
intro 6533
intro 6534
intro 6535
gen 6536
mp 6516 6528 6537
mp 209 6508 6538
intro 6539
mp 196 6310 830
spec 120 1 830
spec 119 5 6542
subst 347 5 1 830 1421
mp 1813 6543 6544
mp 214 6541 6545
mp 6307 6308 6546
intro 6547
intro 6548
gen 6549
gen 6550
mp 200 6540 6551
intro 6552
nz 1
law 6554
= 6271 3934
+ 1 6
= 6557 5429
= 6 0
imp 6558 6559
+ 1 178
= 6561 13
= 178 5
imp 6562 6563
all 6564
spec 46 203 830
spec 6565 0 6566
spec 6560 5 6567
= 6286 1
+ 178 5
= 6570 1
= 1 5381
refl 3934
law 6573
subst 6572 3934 5 3936 6574
subst 6571 5 3934 6575 830
+ 51 13
= 1 6570
+ 6057 5
= 6579 1
+ 51 18
= 6581 273
refl 6376
law 6583
subst 6582 8 13 4881 6584
+ 6057 1
+ 51 25
= 6586 6587
spec 6378 5 6379
spec 6588 1 6589
subst 6580 6376 6577 6585 6590
= 6570 13
refl 7
law 6593
subst 6592 6 5375 5393 6594
subst 6571 6375 6577 6591 6595
subst 6578 7 6577 6596 6594
+ 5 273
+ 17 5375
= 6599 1
+ 17 273
= 6601 6587
+ 122 8
+ 5 123
= 6603 6604
all 6605
spec 34 5 830
spec 6606 51 6607
spec 6602 1 6608
subst 6600 6376 6577 6585 6609
= 6286 25
subst 6611 203 273 5441 6291
subst 6569 6598 6577 6610 6612
subst 6569 6577 7 6597 6613
subst 6569 7 3934 6576 6614
mp 6556 6568 6615
mp 6273 6555 6616
mp 89 830 6617
intro 6618
gen 6619
mp 189 830 6620
intro 6621
dne 6622
intro 6623
gen 6624
mp 192 6553 6625
intro 6626
spec 2849 1 830
+ 285 5
= 6629 203
= 1 145
refl 25
law 6632
subst 6631 25 5 830 6633
subst 347 5 25 6634 1421
= 6629 1
+ 51 42
s 25
s 145
= 1 6639
= 6639 1
+ 42 51
+ 4400 51
= 6643 1
+ 1 6057
= 6598 6376
spec 34 1 830
spec 33 51 6647
spec 6646 17 6648
+ 1 5313
+ 5 5341
= 6651 8
spec 4436 51 4437
refl 6650
law 6654
subst 6652 5313 6057 6653 6655
+ 4400 1
= 6657 6604
spec 22 17 6066
spec 6658 51 6659
subst 6644 6650 6645 6656 6660
subst 6644 6645 6637 6649 6661
s 42
= 1 6643
+ 42 0
s 6665
+ 4400 0
s 6667
= 6668 203
add0 42
law 6670
refl 6666
law 6672
subst 6669 6665 42 6671 6673
addS 42 0
law 6675
subst 6644 6666 6663 6674 6676
refl 6642
law 6678
subst 6664 6642 6663 6677 6679
= 6639 203
refl 6638
law 6682
subst 6681 25 42 4438 6683
subst 6641 6663 6642 6680 6684
subst 6641 6642 6637 6662 6685
subst 6640 6638 6637 6686 6683
+ 6368 5
= 6688 1
+ 51 145
= 6690 273
refl 6587
law 6692
subst 6691 25 42 4438 6693
= 6369 6350
spec 6378 17 6379
spec 6695 1 6696
subst 6689 6587 6637 6694 6697
= 6629 13
= 285 1
= 1 5341
= 5341 1
= 6388 203
refl 5382
law 6704
subst 6703 5381 17 6421 6705
addS 17 0
law 6707
subst 6702 5382 178 6706 6708
refl 5313
law 6710
subst 6701 5313 178 6709 6711
subst 6700 5313 6057 6653 6712
refl 179
law 6714
subst 6699 178 6057 6713 6715
subst 6636 6586 6637 6698 6716
subst 6636 6637 6638 6687 6717
subst 6630 25 5 6635 6718
mp 180 6628 6719
intro 6720
mp 2851 830 6721
intro 6722
gen 6723
mp 117 830 6724
intro 6725
dne 6726
intro 6727
gen 6728
gen 6729
mp 186 6627 6730
intro 6731
spec 140 1 830
+ 123 5
= 6734 18
= 4916 123
= 4783 122
imp 6736 6737
+ 441 17
+ 6739 1
= 6740 8
= 6739 5
imp 6741 6742
all 6743
spec 40 123 830
spec 6744 17 6745
spec 6738 5 6746
+ 4783 17
= 6748 1
+ 1 4400
+ 143 5
= 1 6751
= 6751 1
+ 4702 5
= 6754 1
+ 5 4435
spec 6606 1 6607
spec 32 122 6757
+ 17 4783
= 6759 25
refl 6604
law 6761
subst 6760 123 4435 6151 6762
+ 4702 1
+ 17 138
= 6764 6765
= 169 6603
all 6767
spec 23 5 830
spec 6768 122 6769
spec 6766 1 6770
subst 6755 6604 6756 6763 6771
subst 6755 6756 6750 6758 6772
= 6751 13
refl 169
law 6775
subst 6774 145 4400 4727 6776
subst 6753 6657 6750 6773 6777
subst 6752 169 6750 6778 6776
+ 4435 5
+ 6056 17
= 6781 1
+ 1 145
+ 5 143
= 6784 8
refl 6783
law 6786
subst 6785 145 4400 4727 6787
+ 6056 1
= 6789 6209
spec 22 122 6066
spec 6790 5 6791
subst 6782 6783 6750 6788 6792
= 6748 42
refl 6734
law 6795
subst 6794 123 4435 6151 6796
subst 6749 6780 6750 6793 6797
subst 6749 6750 169 6779 6798
subst 6749 169 18 830 6799
mp 6735 6747 6800
mp 124 6733 6801
intro 6802
mp 142 830 6803
intro 6804
gen 6805
mp 172 830 6806
intro 6807
dne 6808
intro 6809
gen 6810
gen 6811
gen 6812
mp 177 6732 6813
intro 6814
+ 1459 1
= 6816 156
imp 6817 89
all 6818
imp 6819 89
* 733 137
+ 6821 1
= 6822 1459
imp 6823 89
all 6824
imp 6825 89
+ 1183 477
+ 1459 6827
= 6828 156
spec 6824 6827 830
+ 752 64
+ 6821 6831
= 6832 1082
+ 733 17
= 1 6834
refl 4927
law 6836
subst 6835 4927 137 830 6837
subst 2367 137 4927 6838 2980
* 6834 5
+ 752 6840
+ 6821 6841
* 6834 1
= 6842 6843
= 1 4783
refl 123
law 6846
subst 6845 123 17 830 6847
subst 323 17 123 6848 3556
= 6842 1
+ 1183 1140
+ 1475 6851
+ 64 6852
* 4927 123
* 6834 4783
= 1 6855
= 6855 1
+ 5 441
* 6858 4435
+ 17 733
* 6860 6056
= 6861 1
+ 64 1183
+ 1475 1140
+ 6863 6864
+ 1417 752
+ 4150 1150
+ 6866 6867
= 6868 1
+ 1183 6864
+ 64 6870
+ 752 6867
+ 1417 6872
= 6873 5990
+ 4150 1
+ 752 6875
+ 4150 6173
= 6876 6877
spec 6180 1475 6181
spec 6878 1140 6879
refl 6871
law 6881
subst 6874 6870 6852 6880 6882
+ 6866 1
= 6884 6174
+ 757 5
+ 6886 1
+ 757 8
= 6887 6888
all 6889
spec 23 64 830
spec 6890 1183 6891
spec 6885 6864 6892
subst 6869 6871 6853 6883 6893
* 5 4435
* 441 4435
+ 6895 6896
* 17 6056
* 733 6056
+ 6898 6899
= 6900 1
+ 6863 6896
+ 6866 6899
= 6903 6884
= 6899 1
+ 444 1459
+ 1310 6821
= 6907 1
+ 1475 1459
+ 4150 6821
= 6910 6875
= 1970 4036
spec 66 441 830
spec 6912 122 6913
refl 6909
law 6915
subst 6911 1459 1140 6914 6916
+ 1 6821
= 6907 6918
spec 6912 1 6913
refl 6906
law 6921
subst 6919 444 1475 6920 6922
subst 6908 6909 6864 6917 6923
* 733 8
+ 1310 1970
= 6925 6926
spec 5208 1 5209
spec 6927 122 6928
subst 6905 6906 6864 6924 6929
refl 6902
law 6931
subst 6904 6896 6864 6930 6932
+ 1 6899
= 6900 6934
= 6898 1
+ 59 1183
+ 69 752
+ 1 752
= 6938 6939
= 70 1078
spec 66 5 830
spec 6941 1 6942
refl 6937
law 6944
subst 6940 59 64 6943 6945
* 122 8
+ 158 241
= 6947 6948
all 6949
spec 74 5 830
spec 6950 1 6951
spec 72 122 6952
subst 6936 6937 6863 6946 6953
refl 6897
law 6955
subst 6935 6895 6863 6954 6956
subst 6901 6902 6865 6933 6957
* 6860 1
+ 70 1970
= 6959 6960
* 145 1
+ 241 59
= 6962 6963
all 6964
spec 80 5 830
spec 6965 441 6966
spec 6961 4435 6967
subst 6862 6897 6865 6958 6968
subst 6862 6865 6853 6894 6969
* 6858 123
* 6860 4783
= 6972 6959
refl 6971
law 6974
subst 6973 123 4435 6151 6975
* 1 4783
= 6855 6977
spec 4507 5 4508
refl 6854
law 6980
subst 6978 4927 6858 6979 6981
subst 6857 6971 6859 6976 6982
subst 6857 6859 6853 6970 6983
subst 6856 6854 6853 6984 6981
+ 1475 1183
+ 64 6986
+ 1140 6987
+ 4150 752
+ 1417 6989
+ 1150 6990
= 6991 1
+ 1140 6986
+ 64 6993
+ 1150 6989
+ 1417 6995
= 6996 5990
= 6995 1
+ 1140 1183
+ 1475 6999
+ 1150 752
+ 4150 7001
= 7002 6875
+ 1150 1
+ 1 1150
= 7004 7005
spec 15 1140 830
spec 7006 1183 7007
refl 7000
law 7009
subst 7003 6999 6851 7008 7010
+ 1150 6875
+ 4150 7004
= 7012 7013
+ 1260 8
+ 1260 1
+ 5 7016
= 7015 7017
all 7018
spec 34 1140 830
spec 7019 1475 7020
spec 7014 1183 7021
subst 6998 7000 6852 7011 7022
refl 6994
law 7024
subst 6997 6993 6852 7023 7025
+ 1150 5990
+ 1417 7004
= 7027 7028
spec 7019 64 7020
spec 7029 6986 7030
subst 6992 6994 6853 7026 7031
* 4927 1
+ 1183 7033
+ 1140 7034
+ 1150 6841
= 7036 7004
= 6841 1
+ 64 1475
+ 1183 7039
+ 1417 4150
+ 752 7041
= 7042 1
+ 1183 1475
+ 64 7044
+ 752 4150
+ 1417 7046
= 7047 5990
= 6173 6939
spec 15 1183 830
spec 7049 1475 7050
refl 7045
law 7052
subst 7048 7044 6986 7051 7053
spec 6175 1475 6182
subst 7043 7045 6987 7054 7055
= 6841 6173
= 6840 1
* 6858 1
* 6860 5
= 7060 1
+ 59 444
+ 69 1310
= 7063 1
+ 64 444
+ 1417 1310
= 7066 5990
refl 7065
law 7068
subst 7067 444 1475 6920 7069
= 7063 5177
refl 7062
law 7072
subst 7071 59 64 6943 7073
subst 7064 7065 7039 7070 7074
spec 6961 1 6967
subst 7061 7062 7039 7075 7076
= 6840 64
refl 7033
law 7079
subst 7078 4927 6858 6979 7080
subst 7058 7059 7039 7077 7081
refl 7034
law 7083
subst 7057 7033 7039 7082 7084
subst 7038 7040 6987 7056 7085
refl 7035
law 7087
subst 7037 7034 6987 7086 7088
+ 1 6841
= 6842 7090
+ 1459 7034
refl 7092
law 7093
subst 7091 1459 1140 6914 7094
subst 6850 7035 6988 7089 7095
subst 6850 6988 6853 7032 7096
subst 6850 6853 6854 6985 7097
subst 6844 123 17 6849 7098
subst 6833 4927 137 6839 7099
mp 6829 6830 7100
intro 7101
mp 6826 830 7102
intro 7103
gen 7104
mp 126 830 7105
intro 7106
dne 7107
mp 6820 830 7108
intro 7109
gen 7110
mp 141 830 7111
intro 7112
dne 7113
intro 7114
intro 7115
gen 7116
gen 7117
gen 7118
gen 7119
mp 168 6815 7120
intro 7121
+ 441 122
+ 7123 1
= 7124 143
imp 7125 89
all 7126
imp 7127 89
+ 733 137
+ 7129 1
= 7130 7123
imp 7131 89
all 7132
imp 7133 89
+ 7123 8
= 7135 143
spec 7132 8 830
+ 7129 18
= 7138 4435
+ 6834 1
= 7138 7140
= 7138 1
+ 122 441
+ 5 7143
+ 1 7144
+ 4927 123
+ 6834 4783
= 1 7147
= 7147 1
+ 6858 4435
+ 6860 6056
= 7151 1
+ 1 7143
+ 5 7153
spec 32 7143 6757
+ 441 4435
+ 5 7156
+ 733 6056
+ 17 7158
= 7159 25
= 7158 1
+ 1 7123
+ 5 7129
= 7163 8
spec 4507 122 4508
refl 7162
law 7166
subst 7164 7123 7143 7165 7167
+ 932 8
+ 5 4636
= 7169 7170
all 7171
spec 34 441 830
spec 7172 1 7173
spec 4391 122 7174
subst 7161 7162 7153 7168 7175
refl 7157
law 7177
subst 7160 7156 7153 7176 7178
+ 6860 1
+ 17 2834
= 7180 7181
spec 6768 441 6769
spec 7182 4435 7183
subst 7152 7157 7154 7179 7184
subst 7152 7154 7145 7155 7185
+ 6858 123
+ 6860 4783
= 7188 7180
refl 7187
law 7190
subst 7189 123 4435 6151 7191
+ 1 4783
= 7147 7193
refl 7146
law 7195
subst 7194 4927 6858 6979 7196
subst 7149 7187 7150 7192 7197
subst 7149 7150 7145 7186 7198
subst 7148 7146 7145 7199 7196
+ 7143 13
+ 137 733
+ 7202 4859
= 7203 1
+ 1 6858
+ 122 7205
+ 5 6860
+ 137 7207
= 7208 1
+ 122 6858
+ 1 7210
+ 137 6860
+ 5 7212
= 7213 8
+ 137 25
= 7215 6765
spec 6214 5 6215
spec 7216 441 7217
refl 7211
law 7219
subst 7214 7210 7144 7218 7220
spec 6210 6858 6216
subst 7209 7211 7145 7221 7222
+ 441 13
+ 122 7224
+ 733 4859
+ 137 7226
= 7227 138
= 7226 1
+ 1 4927
+ 5 6834
= 7231 8
refl 7230
law 7233
subst 7232 4927 6858 6979 7234
spec 4391 5 7174
subst 7229 7230 7205 7235 7236
refl 7225
law 7238
subst 7228 7224 7205 7237 7239
+ 7202 1
+ 137 2834
= 7241 7242
= 4928 6211
all 7244
spec 23 122 830
spec 7245 441 7246
spec 7243 13 7247
subst 7204 7225 7206 7240 7248
subst 7204 7206 7145 7223 7249
+ 7143 8
+ 7202 18
= 7252 7241
refl 7251
law 7254
subst 7253 8 13 4881 7255
+ 1 18
= 7138 7257
refl 7135
law 7259
subst 7258 7123 7143 7165 7260
subst 7142 7251 7201 7256 7261
subst 7142 7201 7145 7250 7262
subst 7142 7145 7146 7200 7263
subst 7141 123 17 6849 7264
subst 7139 4927 137 6839 7265
mp 7136 7137 7266
intro 7267
mp 7134 830 7268
intro 7269
gen 7270
mp 126 830 7271
intro 7272
dne 7273
mp 7128 830 7274
intro 7275
gen 7276
mp 141 830 7277
intro 7278
dne 7279
intro 7280
intro 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 155 7122 7286
intro 7287
= 6208 17
spec 2831 8 830
+ 441 18
= 7291 1
= 7291 13
= 1 6739
refl 4783
law 7295
subst 7294 4783 122 830 7296
refl 122
law 7298
subst 2204 122 4783 7297 7299
+ 1 6056
+ 6739 5
= 1 7302
= 7302 1
+ 17 441
+ 7305 5
= 7306 1
+ 5 2966
spec 32 137 6757
+ 17 4927
= 7310 25
spec 4142 1 4143
refl 6209
law 7313
subst 7311 138 2966 7312 7314
+ 7305 1
+ 17 2829
= 7316 7317
spec 6768 137 6769
spec 7318 1 7319
subst 7307 6209 7308 7315 7320
subst 7307 7308 7301 7309 7321
= 7302 13
spec 4142 5 4143
refl 4916
law 7325
subst 7323 4783 6056 7324 7326
subst 7304 6789 7301 7322 7327
subst 7303 4916 7301 7328 7326
+ 137 13
+ 441 4859
= 7331 1
+ 5 6739
= 7333 8
refl 7193
law 7335
subst 7334 4783 6056 7324 7336
spec 4392 1 4393
spec 6213 5 7338
subst 7332 7193 7301 7337 7339
= 7291 2829
refl 6208
law 7342
subst 7341 8 13 4881 7343
subst 7292 7330 7301 7340 7344
subst 7292 7301 4916 7329 7345
subst 7293 4783 122 7300 7346
subst 7292 123 17 6849 7347
mp 7289 7290 7348
intro 7349
mp 2833 830 7350
intro 7351
gen 7352
mp 126 830 7353
intro 7354
dne 7355
mp 5327 830 7356
intro 7357
gen 7358
mp 126 830 7359
intro 7360
dne 7361
intro 7362
intro 7363
gen 7364
gen 7365
gen 7366
mp 136 7288 7367
intro 7368
= 3934 1
spec 116 0 830
= 5381 1
subst 7372 5 1 830 3936
mp 7370 7371 7373
intro 7374
intro 7375
gen 7376
gen 7377
mp 121 7369 7378
intro 7379
spec 110 1 830
mp 3 7381 2505
intro 7382
gen 7383
mp 113 7380 7384
intro 7385
= 5429 1
spec 105 0 830
mp 7387 7388 5433
intro 7389
gen 7390
mp 108 7386 7391
intro 7392
* 1 0
= 7394 0
spec 100 0 830
mul0 1
law 7397
mp 7395 7396 7398
intro 7399
gen 7400
mp 103 7393 7401
intro 7402
spec 95 1 830
spec 56 1 830
mp 56 7404 7405
intro 7406
gen 7407
mp 98 7403 7408
intro 7409
spec 90 51 830
mp 53 7411 6122
intro 7412
gen 7413
mp 93 7410 7414
intro 7415
* 69 203
* 17 231
= 7417 7418
imp 84 7419
all 7420
* 59 0
* 5 7394
= 7422 7423
ind 84
* 69 0
= 7426 1
= 2283 70
= 1 3500
refl 7394
law 7430
subst 7429 7394 0 7398 7431
refl 3500
law 7433
subst 7428 0 7394 7432 7434
= 1 2283
mul0 5
law 7437
subst 7436 3500 0 7438 7434
subst 1894 3500 7423 7435 7439
mul0 59
law 7441
subst 7427 0 7423 7440 7442
mp 7424 7425 7443
* 544 6
= 7445 1
+ 82 69
* 544 5
+ 7448 544
= 7449 1
+ 83 69
* 122 69
+ 7452 544
= 7453 1
+ 59 5
* 17 7455
+ 69 17
* 122 7457
= 7458 241
= 1 6030
mulS 5 1
law 7461
refl 231
law 7463
subst 7460 231 7455 7462 7464
refl 7456
law 7466
subst 7459 7455 231 7465 7467
= 1 7458
* 122 308
+ 7452 241
= 7470 7471
* 137 8
+ 475 477
= 7473 7474
all 7475
spec 74 17 830
spec 7476 59 7477
spec 7472 5 7478
subst 7469 7456 7451 7479 7467
subst 7454 7456 7418 7468 7480
+ 1 544
= 7449 7482
refl 7447
law 7484
subst 7483 82 83 830 7485
subst 7450 7451 7418 7481 7486
mulS 69 1
law 7488
subst 7446 7447 7418 7487 7489
intro 7490
gen 7491
mp 7421 7444 7492
gen 7493
gen 7494
mp 87 7416 7495
intro 7496
* 4891 5
= 7498 1
* 1 18
* 5 4891
= 7501 1
+ 1078 64
+ 1183 1417
= 7504 1
+ 70 64
+ 158 1417
= 7507 2243
spec 66 1 830
spec 65 5 7509
refl 7506
law 7511
subst 7508 64 59 7510 7512
= 7504 6120
spec 65 17 7509
refl 7503
law 7516
subst 7514 1078 70 7515 7517
subst 7505 7506 77 7513 7518
* 5 123
+ 1183 59
= 7520 7521
spec 73 17 6129
spec 7522 5 7523
subst 7502 7503 77 7519 7524
* 4891 1
* 1 4891
= 7526 7527
spec 66 18 830
spec 7528 1 7529
subst 7499 7500 77 7525 7530
gen 7531
gen 7532
gen 7533
mp 81 7497 7534
intro 7535
* 17 6271
+ 69 230
= 7537 7538
imp 72 7539
all 7540
* 5 5429
+ 59 3500
= 7542 7543
ind 72
* 17 3934
= 7546 1
= 69 1
+ 59 0
+ 69 0
= 7550 308
refl 7549
law 7552
subst 7551 0 3500 7439 7553
= 1 7550
add0 59
law 7556
subst 7555 7549 59 7557 7553
subst 7548 7549 7543 7554 7558
= 7546 70
refl 7542
law 7561
subst 7560 5429 1 5433 7562
subst 7547 59 7543 7559 7563
mp 7544 7545 7564
* 122 6286
= 7566 1
* 17 9
* 122 6284
= 7569 1
+ 68 17
* 122 18
+ 7572 122
= 7573 1
+ 71 17
+ 544 158
+ 7576 122
= 7577 1
+ 70 17
+ 69 7579
+ 158 122
+ 544 7581
= 7582 545
mulS 17 1
law 7584
subst 5945 230 7579 7585 5947
refl 7580
law 7587
subst 7583 7579 230 7586 7588
+ 7576 1
+ 544 2243
= 7590 7591
+ 2565 1
+ 602 8
= 7593 7594
all 7595
spec 23 69 830
spec 7596 70 7597
spec 7592 17 7598
subst 7578 7580 7538 7589 7599
= 7573 4435
refl 7571
law 7602
subst 7601 68 71 830 7603
subst 7574 7575 7538 7600 7604
mulS 17 8
law 7606
subst 7570 7571 7538 7605 7607
= 7566 241
refl 7537
law 7610
subst 7609 6271 9 6289 7611
subst 7567 7568 7538 7608 7612
intro 7613
gen 7614
mp 7541 7565 7615
gen 7616
gen 7617
mp 75 7536 7618
intro 7619
* 203 5
= 231 7621
imp 65 7622
all 7623
= 7394 48
ind 65
= 3500 1
= 1 2508
spec 49 1 830
refl 48
law 7630
subst 7628 48 0 7629 7631
subst 7627 0 48 7632 7398
mp 7625 7626 7633
= 6030 1
= 7457 1
+ 64 5
* 6 17
= 1 7638
spec 62 1 830
spec 61 5 7640
refl 7621
law 7642
subst 7639 7621 7637 7641 7643
= 7457 42
refl 7455
law 7646
subst 7645 59 64 830 7647
subst 7636 7637 7621 7644 7648
subst 7635 7455 7621 7649 7462
intro 7650
gen 7651
mp 7624 7634 7652
gen 7653
mp 67 7620 7654
intro 7655
* 6 203
+ 231 203
= 7657 7658
imp 61 7659
all 7660
+ 7394 0
= 5678 7662
ind 61
= 5682 1
+ 3500 0
= 1 7666
add0 7394
law 7668
refl 7662
law 7670
subst 7667 7662 7394 7669 7671
subst 1894 7394 7662 7672 7432
subst 7665 0 7662 7673 5686
mp 7663 7664 7674
* 178 6
= 7676 1
+ 2864 178
= 7678 1
+ 60 6
+ 69 5
+ 7681 178
= 7682 1
+ 60 5
s 7684
+ 7681 17
s 7686
= 7687 1
+ 7455 1
s 7689
+ 7457 5
s 7691
= 7692 1
+ 7455 203
+ 7457 6
= 7695 6557
refl 7694
law 7697
subst 7696 7455 231 7465 7698
= 1 7695
addS 7455 1
law 7701
subst 7700 7694 7690 7702 7698
subst 7693 7694 7658 7699 7703
= 7687 203
+ 7681 1
+ 308 5
= 7706 7707
+ 2496 1
+ 545 5
= 7709 7710
all 7711
spec 29 59 830
spec 7712 1 7713
spec 7708 5 7714
refl 7685
law 7716
subst 7705 7684 7689 7715 7717
subst 7688 7690 7658 7704 7718
addS 60 5
law 7720
subst 7683 7685 7658 7719 7721
= 7678 6561
subst 7723 58 60 830 5813
subst 7679 7680 7658 7722 7724
mulS 6 1
law 7726
subst 7677 5811 7658 7725 7727
intro 7728
gen 7729
mp 7661 7675 7730
gen 7731
mp 63 7656 7732
intro 7733
* 51 203
= 7735 203
imp 56 7736
all 7737
* 51 0
= 7739 0
ind 56
mul0 51
law 7742
mp 7740 7741 7743
* 51 6
= 7745 1
+ 55 51
* 51 5
+ 7748 51
= 7749 1
+ 55 0
s 7751
+ 7748 0
s 7753
= 7754 1
s 55
s 7748
= 7757 203
refl 7756
law 7759
subst 7758 55 1 830 7760
= 7754 203
add0 55
law 7763
refl 7752
law 7765
subst 7762 7751 55 7764 7766
subst 7755 7756 203 7761 7767
addS 55 0
law 7769
subst 7750 7752 203 7768 7770
mulS 51 1
law 7772
subst 7746 7747 203 7771 7773
intro 7774
gen 7775
mp 7738 7744 7776
mp 57 7734 7777
intro 7778
= 6118 1
+ 7394 1
+ 3500 5
= 7782 1
= 7782 13
refl 7781
law 7785
subst 7784 7394 0 7398 7786
subst 7783 2 1 2505 7787
mulS 1 0
law 7789
subst 7780 7781 1 7788 7790
gen 7791
mp 54 7779 7792
intro 7793
* 0 203
= 7795 0
imp 49 7796
all 7797
* 0 0
= 7799 0
ind 49
mul0 0
law 7802
mp 7800 7801 7803
* 0 6
= 7805 1
+ 48 0
+ 2508 0
= 7808 1
add0 48
law 7810
subst 7809 48 0 830 7811
mulS 0 1
law 7813
subst 7806 7807 0 7812 7814
intro 7815
gen 7816
mp 7798 7804 7817
mp 50 7794 7818
intro 7819
= 123 25
imp 7821 5954
= 138 8
imp 7823 2584
all 7824
spec 40 17 830
spec 7825 5 7826
spec 7822 1 7827
= 145 1
= 4400 1
spec 14 5 5423
subst 7830 13 8 7831 830
subst 7829 42 8 7832 4438
mp 36 7828 7833
intro 7834
gen 7835
gen 7836
gen 7837
mp 47 7820 7838
intro 7839
+ 17 203
= 7841 6271
imp 7842 37
imp 38 7843
all 7844
= 3934 5429
imp 7846 114
ind 38
subst 7372 5429 1 5433 830
subst 618 3934 1 7849 6575
intro 7850
mp 7847 7848 7851
= 6638 9
inj 25 8
law 7854
+ 122 6
= 7856 1
subst 7857 6271 9 6289 830
= 1 7856
addS 17 1
law 7860
refl 7841
law 7862
subst 7859 7841 6638 7861 7863
subst 6641 7841 9 7858 7864
mp 7853 7855 7865
mp 36 830 7866
intro 7867
intro 7868
gen 7869
mp 7845 7852 7870
gen 7871
gen 7872
mp 41 7840 7873
intro 7874
+ 122 18
= 7876 1
+ 4891 5
= 7878 1
+ 4859 1
+ 4982 1
+ 17 123
= 7881 7882
spec 6768 17 6769
spec 7883 1 7884
= 7878 13
spec 4436 5 4437
refl 19
law 7888
subst 7886 18 4859 7887 7889
subst 7879 7880 31 7885 7890
= 1 7878
+ 4891 1
+ 122 25
= 7893 7894
= 4916 6208
all 7896
spec 23 17 830
spec 7897 5 7898
spec 7895 1 7899
subst 7892 19 20 7900 7889
subst 7877 19 31 7891 7901
gen 7902
gen 7903
gen 7904
mp 35 7875 7905
intro 7906
+ 17 13
+ 145 17
= 1 7909
spec 7897 1 7898
spec 6767 5 7911
refl 26
law 7913
subst 7910 26 7908 7912 7914
= 7876 123
refl 20
law 7917
subst 7916 8 13 4881 7918
subst 7877 7908 26 7915 7919
subst 7879 20 26 7920 7900
gen 7921
gen 7922
gen 7923
mp 30 7907 7924
intro 7925
+ 18 203
+ 17 6271
= 7927 7928
imp 21 7929
all 7930
+ 8 0
+ 5 5429
= 7932 7933
ind 21
+ 18 0
= 7936 1
= 18 25
= 1 3934
refl 5429
law 7940
subst 7939 5429 1 5433 7941
refl 8
law 7943
subst 7938 1 5429 7942 7944
add0 8
law 7946
subst 7937 8 7933 7945 7947
mp 7934 7935 7948
+ 4891 6
= 7950 1
s 19
s 7878
= 7953 1
s 20
s 7876
= 7956 1
+ 17 9
+ 122 6284
= 7959 123
refl 7958
law 7961
subst 7960 9 6271 6292 7962
= 1 7959
addS 17 8
law 7965
subst 7964 7958 7955 7966 7962
subst 7957 7958 7928 7963 7967
= 7953 203
refl 7952
law 7970
subst 7969 19 20 830 7971
subst 7954 7955 7928 7968 7972
addS 18 1
law 7974
subst 7951 7952 7928 7973 7975
intro 7976
gen 7977
mp 7931 7949 7978
gen 7979
gen 7980
mp 24 7926 7981
intro 7982
+ 203 5
= 6271 7984
imp 14 7985
all 7986
= 5429 2
ind 14
= 1 4917
refl 2
law 7991
subst 7990 2 1 2505 7992
subst 7370 1 2 7993 5433
mp 7988 7989 7994
s 13
+ 6 17
= 1 7997
spec 11 1 830
spec 10 5 7999
refl 7984
law 8001
subst 7998 7984 7996 8000 8002
= 6284 203
refl 9
law 8005
subst 8004 8 13 830 8006
subst 6285 7996 7984 8003 8007
subst 6569 9 7984 8008 6289
intro 8009
gen 8010
mp 7987 7995 8011
gen 8012
mp 16 7983 8013
intro 8014
+ 6 203
s 6271
= 8016 8017
imp 10 8018
all 8019
+ 203 0
= 8021 5430
ind 10
+ 6 0
= 8024 1
subst 6510 1 5429 7942 6532
add0 203
law 8027
subst 8025 203 5430 8026 8028
mp 8022 8023 8029
+ 178 6
= 8031 1
s 7
s 6570
= 8034 1
s 9
s 6284
= 8037 203
refl 8036
law 8039
subst 8038 9 6271 6292 8040
= 8034 203
refl 8033
law 8043
subst 8042 7 9 830 8044
subst 8035 8036 8017 8041 8045
addS 6 1
law 8047
subst 8032 8033 8017 8046 8048
intro 8049
gen 8050
mp 8020 8030 8051
gen 8052
mp 12 8015 8053
intro 8054
+ 0 203
= 8056 203
imp 3 8057
all 8058
+ 0 0
= 8060 0
ind 3
add0 0
law 8063
mp 8061 8062 8064
+ 0 6
= 8066 1
s 2
s 4917
= 8069 203
refl 8068
law 8071
subst 8070 2 1 830 8072
addS 0 1
law 8074
subst 8067 8068 203 8073 8075
intro 8076
gen 8077
mp 8059 8065 8078
mp 4 8055 8079"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 12
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 12 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = (n1 * n2)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n1 * n2)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = (n1 * n2))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = (n1 * n2))) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) :=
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
