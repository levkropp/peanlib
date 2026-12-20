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
  peanis_table% "v n4
v n5
v n1
* 1 2
+ 0 3
v n3
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
* 2 6
= 17 5
imp 18 10
all 19
imp 20 10
= 17 0
imp 22 10
all 23
imp 24 10
= 17 1
imp 26 10
all 27
imp 28 10
v n2
= 17 30
imp 31 10
all 32
imp 33 10
imp 29 34
imp 25 35
all 36
imp 37 10
imp 25 38
imp 39 10
imp 40 10
imp 21 41
imp 42 10
imp 21 35
all 44
imp 45 10
imp 25 46
imp 47 10
imp 48 10
imp 34 49
imp 50 10
imp 43 51
imp 16 52
all 53
all 54
all 55
all 56"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 120
imp 310 82
all 311
imp 312 82
= 52 105
imp 314 82
all 315
imp 316 82
= 52 239
imp 318 82
all 319
imp 320 82
= 52 17
imp 322 82
all 323
imp 324 82
imp 321 325
imp 317 326
all 327
imp 328 82
imp 313 329
imp 330 82
hyp
+ 105 62
+ 0 63
= 333 334
imp 335 82
all 336
imp 337 82
imp 338 82
all 339
imp 340 82
spec 237 1 332
spec 236 5 342
+ 120 62
= 344 334
imp 345 82
all 346
imp 347 82
imp 348 82
all 349
imp 350 82
+ 120 63
= 333 352
imp 353 82
all 354
imp 355 82
imp 356 82
all 357
imp 358 82
+ 120 128
+ 239 200
= 360 361
imp 362 82
all 363
imp 364 82
imp 365 82
all 366
imp 367 82
+ 239 128
+ 17 200
= 369 370
imp 371 82
all 372
imp 373 82
imp 374 82
all 375
imp 376 82
= 360 370
imp 378 82
all 379
imp 380 82
imp 381 82
all 382
imp 383 82
imp 377 384
imp 368 385
+ 239 273
= 387 285
imp 388 82
all 389
imp 390 82
imp 391 82
all 392
imp 393 82
= 387 276
imp 395 82
all 396
imp 397 82
imp 398 82
all 399
imp 400 82
imp 283 401
imp 394 402
all 403
spec 271 1 332
spec 270 5 405
spec 404 17 406
spec 386 0 407
+ 105 63
= 344 409
imp 410 82
all 411
imp 412 82
imp 413 82
all 414
imp 415 82
= 223 361
imp 417 82
all 418
imp 419 82
imp 420 82
all 421
imp 422 82
imp 377 423
spec 295 1 332
spec 294 17 425
spec 424 5 426
= 63 239
imp 428 82
all 429
imp 430 82
v n6
* 432 5
+ 239 433
* 432 1
+ 17 435
= 434 436
imp 437 82
all 438
imp 439 82
imp 440 82
all 441
imp 442 82
imp 443 377
imp 431 444
= 200 432
imp 446 82
all 447
imp 448 82
v n7
* 450 5
+ 105 451
* 450 1
+ 17 453
= 452 454
imp 455 82
all 456
imp 457 82
imp 458 82
all 459
imp 460 82
imp 461 283
imp 449 462
all 463
spec 305 1 332
spec 304 105 465
spec 464 17 466
spec 445 5 467
imp 313 326
all 469
imp 470 82
imp 313 471
imp 472 82
imp 473 82
imp 317 474
mp 473 332 332
intro 476
intro 477
mp 475 332 478
intro 479
dne 480
mp 313 332 332
intro 482
intro 483
mp 472 481 484
intro 485
dne 486
mp 313 468 487
mp 250 488 332
mp 416 427 489
mp 359 408 490
spec 308 1 332
spec 307 17 492
mp 317 332 332
intro 494
intro 495
mp 475 332 496
intro 497
dne 498
mp 317 493 499
mp 351 491 500
mp 341 343 501
mp 325 332 502
mp 313 332 487
= 52 432
imp 505 82
all 506
imp 507 82
imp 508 317
imp 321 509
all 510
imp 511 82
imp 431 512
= 63 120
imp 514 82
all 515
imp 516 82
imp 513 82
imp 518 82
imp 517 519
mp 518 332 332
intro 521
intro 522
mp 520 332 523
intro 524
dne 525
mp 511 332 332
intro 527
intro 528
mp 513 526 529
intro 530
dne 531
spec 510 1 532
+ 239 62
= 534 334
imp 535 82
all 536
imp 537 82
imp 538 82
all 539
imp 540 82
spec 236 105 342
= 534 352
imp 543 82
all 544
imp 545 82
imp 546 82
all 547
imp 548 82
+ 432 128
= 550 361
imp 551 82
all 552
imp 553 82
imp 554 82
all 555
imp 556 82
= 550 370
imp 558 82
all 559
imp 560 82
imp 561 82
all 562
imp 563 82
imp 377 564
imp 557 565
+ 450 273
= 567 285
imp 568 82
all 569
imp 570 82
imp 571 82
all 572
imp 573 82
= 567 276
imp 575 82
all 576
imp 577 82
imp 578 82
all 579
imp 580 82
imp 283 581
imp 574 582
all 583
spec 270 105 405
spec 584 17 585
spec 566 0 586
+ 239 63
= 344 588
imp 589 82
all 590
imp 591 82
imp 592 82
all 593
imp 594 82
spec 424 105 426
+ 120 433
+ 239 435
= 597 598
imp 599 82
all 600
imp 601 82
imp 602 82
all 603
imp 604 82
= 63 432
imp 606 82
all 607
imp 608 82
+ 239 451
= 610 454
imp 611 82
all 612
imp 613 82
imp 614 82
all 615
imp 616 82
imp 617 377
imp 609 618
= 200 450
imp 620 82
all 621
imp 622 82
v n8
* 624 5
+ 105 625
* 624 1
+ 17 627
= 626 628
imp 629 82
all 630
imp 631 82
imp 632 82
all 633
imp 634 82
imp 635 283
imp 623 636
all 637
spec 304 120 465
spec 638 17 639
spec 619 105 640
mp 321 641 332
+ 120 435
= 434 643
imp 644 82
all 645
imp 646 82
imp 647 82
all 648
imp 649 82
+ 432 451
= 651 454
imp 652 82
all 653
imp 654 82
imp 655 82
all 656
imp 657 82
+ 17 451
+ 432 453
= 659 660
imp 661 82
all 662
imp 663 82
imp 664 82
all 665
imp 666 82
imp 658 667
+ 17 625
+ 105 627
= 669 670
imp 671 82
all 672
imp 673 82
imp 674 82
all 675
imp 676 82
imp 635 677
all 678
spec 295 120 332
spec 679 105 680
spec 668 17 681
mp 650 682 332
mp 605 642 683
mp 595 596 684
mp 549 587 685
mp 317 493 332
mp 351 686 687
mp 541 542 688
mp 313 533 689
mp 321 690 332
intro 691
intro 692
gen 693
mp 328 504 694
intro 695
mp 331 503 696
intro 697
intro 698
intro 699
gen 700
gen 701
gen 702
gen 703
intro 704
+ 0 275
= 274 706
imp 707 82
all 708
imp 709 82
imp 710 82
all 711
imp 712 82
* 105 0
+ 17 714
= 715 224
imp 716 82
all 717
imp 718 82
spec 711 0 332
* 17 0
+ 5 721
= 722 334
spec 717 1 332
= 715 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 729
= 729 1
+ 0 728
spec 3 728 332
= 729 2
* 1 105
= 200 735
spec 59 17 332
spec 736 1 737
refl 334
law 739
subst 734 63 728 738 740
subst 731 732 728 733 741
subst 730 334 728 742 740
subst 727 728 334 743 738
= 1 128
refl 63
law 746
subst 745 63 5 332 747
subst 726 63 334 744 748
+ 5 0
add0 5
law 751
= 715 25
mul0 17
law 754
refl 722
law 756
subst 753 721 0 755 757
subst 725 750 5 752 758
subst 725 5 334 749 759
mp 723 724 760
intro 761
mp 719 720 762
intro 763
mp 713 332 764
intro 765
gen 766
mp 234 332 767
intro 768
dne 769
intro 770
gen 771
gen 772
mp 309 705 773
intro 774
+ 105 435
= 597 776
imp 777 82
all 778
imp 779 82
imp 780 82
all 781
imp 782 82
+ 120 453
= 610 784
imp 785 82
all 786
imp 787 82
imp 788 82
all 789
imp 790 82
+ 432 625
+ 239 627
= 792 793
imp 794 82
all 795
imp 796 82
imp 797 82
all 798
imp 799 82
* 105 17
* 450 801
+ 239 802
= 803 784
imp 804 82
all 805
imp 806 82
spec 798 62 332
* 432 62
+ 120 809
* 432 63
+ 105 811
= 810 812
spec 805 63 332
= 803 1
* 432 17
* 816 5
+ 120 817
* 450 105
* 819 17
+ 239 820
= 821 1
+ 239 816
= 823 1
= 597 1
* 816 1
+ 105 826
* 819 5
+ 120 828
= 829 1
* 17 432
* 1 831
+ 832 105
* 450 128
+ 120 834
= 1 835
= 835 1
+ 105 832
+ 1 120
= 121 839
spec 15 105 332
spec 840 832 841
= 835 121
= 834 1
* 432 728
* 5 105
* 450 846
= 847 1
* 1 816
* 5 819
= 850 52
* 1 450
= 453 852
spec 59 432 332
spec 853 17 854
refl 849
law 856
subst 851 816 831 855 857
* 1 432
* 859 17
* 5 450
* 861 1
* 5 453
= 862 863
spec 79 1 332
spec 78 432 865
spec 864 17 866
* 435 17
* 451 105
= 869 735
spec 853 1 854
refl 868
law 872
subst 870 435 859 871 873
= 1 869
* 451 1
* 450 52
= 876 877
* 625 1
* 624 52
= 879 880
all 881
spec 79 432 332
spec 882 1 883
spec 878 17 884
subst 875 868 845 885 873
subst 848 868 860 874 886
subst 848 860 849 867 887
subst 848 849 832 858 888
= 834 453
refl 811
law 891
subst 890 63 728 738 892
subst 844 845 832 889 893
refl 812
law 895
subst 843 811 832 894 896
subst 837 838 833 842 897
subst 836 812 833 898 896
= 829 121
= 828 1
* 831 1
* 105 450
* 903 5
= 904 1
* 17 859
* 105 861
= 907 1
* 728 432
* 846 1
* 5 200
= 910 911
spec 78 17 865
spec 912 432 913
* 63 432
* 128 450
= 916 852
refl 915
law 918
subst 917 63 728 738 919
= 1 916
* 128 1
* 105 52
= 922 923
* 273 1
* 120 52
= 925 926
all 927
spec 79 17 332
spec 928 1 929
spec 924 432 930
subst 921 915 906 931 919
subst 908 915 909 920 932
subst 908 909 832 914 933
* 17 435
* 105 451
= 936 200
refl 935
law 938
subst 937 435 859 871 939
* 903 1
* 105 453
= 941 942
spec 928 432 929
spec 943 1 944
subst 905 935 906 940 945
subst 905 906 832 934 946
= 828 57
refl 826
law 949
subst 948 816 831 855 950
subst 901 902 832 947 951
refl 827
law 953
subst 900 826 832 952 954
subst 830 838 833 842 955
subst 830 833 812 899 956
+ 120 57
= 597 958
= 1 819
refl 816
law 961
subst 960 816 239 332 962
refl 243
law 964
subst 959 239 816 963 965
subst 825 827 812 957 966
subst 824 243 812 967 332
+ 239 728
= 821 969
refl 818
law 971
subst 970 816 239 332 972
subst 822 241 812 968 973
* 5 831
+ 975 120
= 1 821
+ 120 975
+ 239 1
+ 1 239
= 979 980
spec 15 120 332
spec 981 975 982
= 821 979
= 820 1
* 831 5
* 903 17
= 987 1
* 5 432
* 17 989
* 17 450
* 105 991
= 992 1
* 5 17
* 994 432
* 17 105
* 996 1
* 17 200
= 997 998
all 924
spec 79 5 332
spec 1000 17 1001
spec 999 432 1002
* 62 432
* 801 450
= 1005 852
spec 736 5 737
refl 1004
law 1008
subst 1006 62 994 1007 1009
= 1 1005
* 801 1
* 105 63
= 1012 1013
spec 928 5 929
spec 1014 432 1015
subst 1011 1004 990 1016 1009
subst 993 1004 995 1010 1017
subst 993 995 975 1003 1018
* 17 433
* 450 17
* 105 1021
= 1022 200
spec 853 5 854
refl 1020
law 1025
subst 1023 433 989 1024 1026
spec 943 5 944
subst 988 1020 990 1027 1028
subst 988 990 975 1019 1029
= 820 728
refl 817
law 1032
subst 1031 816 831 855 1033
subst 985 986 975 1030 1034
subst 984 817 975 1035 972
subst 822 978 976 983 1036
subst 977 818 976 1037 972
= 803 979
= 802 1
* 432 994
* 450 996
= 1042 1
* 5 816
* 17 819
= 1045 63
refl 1044
law 1047
subst 1046 816 831 855 1048
* 989 17
* 991 1
* 17 453
= 1051 1052
spec 1000 432 1001
spec 1053 17 1054
* 433 17
* 1021 105
= 1057 735
refl 1056
law 1059
subst 1058 433 989 1024 1060
= 1 1057
* 1021 1
* 450 63
= 1063 1064
spec 882 5 883
spec 1065 17 1066
subst 1062 1056 1041 1067 1060
subst 1043 1056 1050 1061 1068
subst 1043 1050 1044 1055 1069
subst 1043 1044 975 1049 1070
= 802 453
refl 809
law 1073
subst 1072 62 994 1007 1074
subst 1040 1041 975 1071 1075
refl 810
law 1077
subst 1039 809 975 1076 1078
subst 815 978 976 983 1079
subst 815 976 818 1038 1080
subst 815 818 812 974 1081
mp 813 814 1082
intro 1083
mp 807 808 1084
intro 1085
mp 800 332 1086
intro 1087
gen 1088
mp 246 332 1089
intro 1090
dne 1091
mp 791 332 1092
intro 1093
gen 1094
mp 249 332 1095
intro 1096
dne 1097
mp 783 332 1098
intro 1099
gen 1100
mp 299 332 1101
intro 1102
dne 1103
intro 1104
intro 1105
gen 1106
gen 1107
gen 1108
gen 1109
mp 306 775 1110
intro 1111
+ 120 242
= 251 1113
imp 1114 82
all 1115
imp 1116 82
imp 1117 82
all 1118
imp 1119 82
spec 603 1 332
= 276 274
spec 1115 5 332
* 239 17
+ 120 1124
= 1 1125
refl 274
law 1127
subst 1126 274 276 332 1128
mp 1122 1123 1129
intro 1130
mp 1117 1121 1131
intro 1132
mp 605 332 1133
intro 1134
gen 1135
mp 279 332 1136
intro 1137
dne 1138
mp 1120 332 1139
intro 1140
gen 1141
mp 282 332 1142
intro 1143
dne 1144
intro 1145
gen 1146
gen 1147
gen 1148
mp 296 1112 1149
intro 1150
= 434 776
imp 1152 82
all 1153
imp 1154 82
imp 1155 82
all 1156
imp 1157 82
= 651 784
imp 1159 82
all 1160
imp 1161 82
imp 1162 82
all 1163
imp 1164 82
+ 450 625
= 1166 793
imp 1167 82
all 1168
imp 1169 82
imp 1170 82
all 1171
imp 1172 82
v n9
* 1174 5
+ 624 1175
* 1174 1
+ 432 1177
= 1176 1178
imp 1179 82
all 1180
imp 1181 82
imp 1182 82
all 1183
imp 1184 82
+ 120 17
* 624 1186
+ 450 1187
= 1188 793
imp 1189 82
all 1190
imp 1191 82
spec 1183 139 332
* 450 139
+ 432 1194
* 450 25
+ 120 1196
= 1195 1197
spec 1190 25 332
= 1188 1
+ 432 819
+ 1201 451
* 624 120
+ 450 1203
* 624 17
+ 1204 1205
= 1206 1
+ 239 1021
+ 1208 451
* 624 105
+ 432 1210
+ 1211 1205
= 1212 1
+ 610 1021
+ 432 1205
+ 1215 1210
= 1216 1
+ 784 1021
+ 239 625
+ 1219 1210
= 1220 1
+ 991 120
+ 852 1222
* 624 139
+ 239 1224
= 1 1225
= 1225 1
+ 852 991
+ 120 1228
* 5 624
* 105 624
+ 1230 1231
+ 239 1232
= 1233 1
+ 120 991
+ 852 1235
+ 239 1231
+ 1230 1237
+ 1230 1
= 1238 1239
spec 981 991 982
refl 1236
law 1242
subst 1240 1235 1222 1241 1243
+ 239 1239
+ 1230 979
= 1245 1246
+ 432 8
+ 432 1
+ 5 1249
= 1248 1250
all 1251
spec 34 120 332
spec 1252 852 1253
spec 1247 991 1254
subst 1234 1236 1223 1244 1255
= 1225 979
= 1224 1
* 450 42
+ 5 105
* 624 1260
= 1261 1
+ 453 1021
+ 625 1210
= 1264 1
+ 852 1021
+ 1230 1210
= 1267 1239
* 1 624
= 627 1269
spec 59 450 332
spec 1270 17 1271
refl 1266
law 1273
subst 1268 1021 991 1272 1274
+ 1 1210
= 1264 1276
spec 1270 1 1271
refl 1263
law 1279
subst 1277 453 852 1278 1280
subst 1265 1266 1228 1275 1281
* 624 8
+ 625 627
= 1283 1284
* 1174 8
+ 1175 1177
= 1286 1287
all 1288
spec 67 450 332
spec 1289 1 1290
spec 1285 17 1291
subst 1262 1263 1228 1282 1292
= 1224 627
+ 1 105
= 106 1295
spec 15 17 332
spec 1296 1 1297
refl 1196
law 1299
subst 1294 25 42 1298 1300
subst 1258 1259 1228 1293 1301
refl 1197
law 1303
subst 1257 1196 1228 1302 1304
subst 1227 1229 1223 1256 1305
subst 1226 1197 1223 1306 1304
+ 852 120
+ 1308 991
+ 1230 239
+ 1310 1231
= 1311 1
+ 1310 1
= 1313 1246
* 17 1174
+ 1315 5
+ 1316 1
+ 1315 8
= 1317 1318
all 1319
spec 23 852 332
spec 1320 120 1321
spec 1314 991 1322
subst 1312 1236 1223 1244 1323
+ 1308 1021
+ 1310 1210
= 1326 1313
refl 1325
law 1328
subst 1327 1021 991 1272 1329
= 1220 1276
= 1219 1
+ 120 852
spec 981 852 982
= 1219 979
refl 784
law 1336
subst 1335 453 852 1278 1337
subst 1332 1333 1308 1334 1338
refl 1218
law 1340
subst 1331 784 1308 1339 1341
subst 1221 1325 1309 1330 1342
subst 1221 1309 1223 1324 1343
subst 1221 1223 1197 1307 1344
= 1216 1276
refl 1214
law 1347
subst 1346 610 784 332 1348
subst 1217 1218 1197 1345 1349
+ 991 239
+ 861 1351
= 1 1216
+ 861 239
+ 1354 991
* 17 624
+ 1356 432
+ 1357 1231
= 1358 1
+ 239 991
+ 861 1360
+ 432 1231
+ 1356 1362
+ 1356 1
= 1363 1364
+ 1 432
= 1249 1366
spec 15 239 332
spec 1367 991 1368
refl 1361
law 1370
subst 1365 1360 1351 1369 1371
+ 1357 1
+ 1356 1249
= 1373 1374
* 105 1174
+ 1376 5
+ 1377 1
+ 1376 8
= 1378 1379
all 1380
spec 23 861 332
spec 1381 239 1382
spec 1375 991 1383
subst 1359 1361 1352 1372 1384
+ 1354 1021
+ 1357 1210
= 1387 1373
refl 1386
law 1389
subst 1388 1021 991 1272 1390
= 1215 1
+ 239 861
spec 1367 861 1368
= 1215 1249
spec 1270 5 1271
refl 610
law 1397
subst 1395 451 861 1396 1398
subst 1392 1393 1354 1394 1399
subst 1346 610 1354 1400 1348
subst 1217 1386 1355 1391 1401
subst 1217 1355 1352 1385 1402
subst 1353 1214 1352 1403 1348
+ 1351 861
+ 1231 432
+ 1406 1356
= 1407 1
+ 991 1354
+ 1231 1364
+ 1231 1
+ 1356 1411
= 1410 1412
* 120 1174
+ 1414 8
+ 1414 1
+ 5 1416
= 1415 1417
all 1418
spec 34 991 332
spec 1419 861 1420
spec 1413 239 1421
+ 991 1393
+ 432 1356
+ 1231 1424
= 1425 1411
refl 1423
law 1427
subst 1426 1393 1354 1394 1428
+ 1406 1
+ 1231 1249
= 1430 1431
+ 1414 5
+ 1433 1
= 1434 1415
all 1435
spec 23 991 332
spec 1436 239 1437
spec 1432 861 1438
subst 1408 1423 1409 1429 1439
subst 1408 1409 1352 1422 1440
+ 1351 451
+ 1406 1205
= 1443 1430
refl 1442
law 1445
subst 1444 451 861 1396 1446
+ 1 1205
= 1212 1448
= 1211 1
= 1211 1249
refl 1208
law 1452
subst 1451 1021 991 1272 1453
subst 1450 1360 1351 1369 1454
refl 1209
law 1456
subst 1449 1208 1351 1455 1457
subst 1213 1442 1405 1447 1458
subst 1213 1405 1352 1441 1459
subst 1213 1352 1214 1404 1460
subst 1213 1214 1197 1350 1461
= 1206 1448
refl 1202
law 1464
subst 1463 1201 1208 332 1465
subst 1207 1209 1197 1462 1466
+ 903 432
+ 861 1468
= 1 1206
+ 1468 861
* 120 624
+ 1472 450
+ 1473 1356
= 1474 1
+ 861 432
+ 903 1476
+ 1472 1364
+ 1472 1
+ 1356 1479
= 1478 1480
* 239 1174
+ 1482 8
+ 1482 1
+ 5 1484
= 1483 1485
all 1486
spec 34 903 332
spec 1487 861 1488
spec 1481 432 1489
+ 432 861
+ 903 1491
+ 450 1356
+ 1472 1493
= 1494 1479
+ 450 1
+ 1 450
= 1496 1497
spec 15 432 332
spec 1498 861 1499
refl 1492
law 1501
subst 1495 1491 1476 1500 1502
+ 1473 1
+ 1472 1496
= 1504 1505
+ 1482 5
+ 1507 1
= 1508 1483
all 1509
spec 23 903 332
spec 1510 432 1511
spec 1506 861 1512
subst 1475 1492 1477 1503 1513
subst 1475 1477 1469 1490 1514
+ 1468 451
+ 1473 1205
= 1517 1504
refl 1516
law 1519
subst 1518 451 861 1396 1520
= 1204 1
+ 432 903
spec 1498 903 1499
= 1204 1496
spec 1270 105 1271
refl 1201
law 1527
subst 1525 819 903 1526 1528
subst 1522 1523 1468 1524 1529
subst 1463 1201 1468 1530 1465
subst 1207 1516 1471 1521 1531
subst 1207 1471 1469 1515 1532
subst 1470 1202 1469 1533 1465
+ 861 903
+ 432 1535
+ 1356 1472
+ 450 1537
= 1538 1
+ 861 1523
+ 450 1472
+ 1356 1541
= 1542 1364
refl 1540
law 1544
subst 1543 1523 1468 1524 1545
+ 450 1364
+ 1356 1496
= 1547 1548
+ 624 8
+ 624 1
+ 5 1551
= 1550 1552
all 1553
spec 34 432 332
spec 1554 861 1555
spec 1549 903 1556
subst 1539 1540 1469 1546 1557
= 1188 1496
= 1187 1
* 450 1260
+ 17 120
* 624 1562
= 1563 1
+ 451 819
+ 1205 1203
= 1566 1
+ 861 819
+ 1356 1203
= 1569 1364
refl 1568
law 1571
subst 1570 819 903 1526 1572
+ 1 1203
= 1566 1574
refl 1565
law 1576
subst 1575 451 861 1396 1577
subst 1567 1568 1535 1573 1578
* 624 25
+ 1205 627
= 1580 1581
spec 1289 5 1290
spec 1582 105 1583
subst 1564 1565 1535 1579 1584
= 1187 627
spec 840 5 841
refl 1194
law 1588
subst 1586 139 1260 1587 1589
subst 1560 1561 1535 1585 1590
refl 1195
law 1592
subst 1559 1194 1535 1591 1593
subst 1200 1536 1469 1558 1594
subst 1200 1469 1202 1534 1595
subst 1200 1202 1197 1467 1596
mp 1198 1199 1597
intro 1598
mp 1192 1193 1599
intro 1600
mp 1185 332 1601
intro 1602
gen 1603
mp 787 332 1604
intro 1605
dne 1606
mp 1173 332 1607
intro 1608
gen 1609
mp 790 332 1610
intro 1611
dne 1612
mp 1165 332 1613
intro 1614
gen 1615
mp 246 332 1616
intro 1617
dne 1618
mp 1158 332 1619
intro 1620
gen 1621
mp 249 332 1622
intro 1623
dne 1624
intro 1625
intro 1626
gen 1627
gen 1628
gen 1629
gen 1630
mp 272 1151 1631
intro 1632
+ 105 126
= 275 1634
imp 1635 82
all 1636
imp 1637 82
= 275 126
imp 1639 82
all 1640
imp 1641 82
= 242 5
imp 1643 82
all 1644
imp 1645 82
+ 120 5
= 242 1647
imp 1648 82
all 1649
imp 1650 82
= 242 120
imp 1652 82
all 1653
imp 1654 82
imp 1651 1655
imp 1646 1656
= 435 5
imp 1658 82
all 1659
imp 1660 82
= 435 18
imp 1662 82
all 1663
imp 1664 82
= 435 17
imp 1666 82
all 1667
imp 1668 82
imp 1665 1669
imp 1661 1670
all 1671
spec 221 105 332
spec 1672 17 1673
spec 1657 128 1674
= 128 128
spec 1640 5 332
refl 128
law 1678
mp 1676 1677 1679
intro 1680
mp 1642 1675 1681
= 200 223
spec 1636 1 332
= 273 1
= 1 1634
refl 223
law 1687
subst 1686 223 224 332 1688
+ 0 273
= 1 1690
= 1690 1
+ 0 735
spec 3 735 332
= 1690 2
* 1 120
= 275 1696
spec 59 105 332
spec 1697 1 1698
refl 224
law 1700
subst 1695 200 735 1699 1701
subst 1692 1693 735 1694 1702
subst 1691 224 735 1703 1701
subst 1685 735 224 1704 1699
subst 1685 224 223 1689 1705
mp 1683 1684 1706
intro 1707
mp 1638 1682 1708
mp 300 332 1709
intro 1710
gen 1711
mp 227 332 1712
intro 1713
dne 1714
mp 204 332 1715
intro 1716
gen 1717
mp 230 332 1718
intro 1719
dne 1720
intro 1721
gen 1722
gen 1723
mp 238 1633 1724
intro 1725
+ 5 17
= 200 1727
imp 1728 82
all 1729
imp 1730 82
= 275 17
imp 1732 82
all 1733
imp 1734 82
= 275 18
imp 1736 82
all 1737
imp 1738 82
= 275 5
imp 1740 82
all 1741
imp 1742 82
imp 1739 1743
imp 1735 1744
= 242 17
imp 1746 82
all 1747
imp 1748 82
= 242 18
imp 1750 82
all 1751
imp 1752 82
imp 1753 1646
imp 1749 1754
all 1755
spec 216 17 332
spec 1756 1 1757
spec 1745 5 1758
mp 212 1759 332
= 25 42
spec 15 5 332
spec 1761 1 1762
subst 1743 8 13 1763 332
mp 1731 1760 1764
intro 1765
intro 1766
gen 1767
gen 1768
gen 1769
mp 222 1726 1770
intro 1771
+ 105 17
= 275 1773
imp 1774 82
all 1775
= 242 105
imp 1777 82
all 1778
imp 1779 82
+ 120 105
+ 1781 1
= 1782 120
imp 1783 82
all 1784
imp 1785 82
= 17 0
= 1 105
refl 17
law 1789
subst 1788 17 0 332 1790
spec 85 120 332
subst 1661 0 17 1791 1792
intro 1793
= 106 0
imp 1795 82
all 1796
imp 1797 82
spec 198 17 332
+ 105 120
+ 1800 1
+ 0 120
= 1801 1802
imp 1803 82
all 1804
imp 1805 82
+ 1647 1
+ 0 5
= 1807 1808
imp 1809 82
all 1810
imp 1811 82
= 121 0
imp 1813 82
all 1814
imp 1815 82
imp 1812 1816
+ 239 5
+ 1818 1
= 1819 18
imp 1820 82
all 1821
imp 1822 82
= 979 17
imp 1824 82
all 1825
imp 1826 82
imp 1823 1827
all 1828
spec 147 17 332
spec 1829 0 1830
spec 1817 105 1831
= 1782 1802
imp 1833 82
all 1834
imp 1835 82
= 1801 1781
imp 1837 82
all 1838
imp 1839 82
+ 120 239
+ 1841 1
+ 239 120
= 1842 1843
imp 1844 82
all 1845
imp 1846 82
+ 1843 1
= 1848 5
imp 1849 82
all 1850
imp 1851 82
= 1842 5
imp 1853 82
all 1854
imp 1855 82
imp 1852 1856
imp 1847 1857
+ 0 105
+ 239 432
+ 1860 1
= 1861 17
imp 1862 82
all 1863
imp 1864 82
= 1861 5
imp 1866 82
all 1867
imp 1868 82
imp 101 1869
imp 1865 1870
all 1871
+ 17 105
spec 118 1873 332
spec 1872 1773 1874
spec 1858 1859 1875
= 1873 1773
= 1800 1
imp 1878 1856
spec 103 1873 332
spec 1879 1773 1880
= 1 1781
spec 840 17 841
refl 1773
law 1884
subst 1882 1773 1873 1883 1885
mp 1877 1881 1886
mp 1840 1876 1887
= 121 1802
imp 1889 82
all 1890
imp 1891 82
= 1848 239
imp 1893 82
all 1894
imp 1895 82
= 979 5
imp 1897 82
all 1898
imp 1899 82
imp 1900 1852
imp 1896 1901
+ 432 239
+ 1903 1
= 1904 17
imp 1905 82
all 1906
imp 1907 82
= 1904 5
imp 1909 82
all 1910
imp 1911 82
imp 101 1912
imp 1908 1913
all 1914
spec 118 1773 332
spec 1915 105 1916
spec 1902 1859 1917
mp 1786 1918 332
= 105 1859
= 120 1
imp 1921 1900
spec 103 105 332
spec 1922 1859 1923
= 1 1802
spec 3 105 332
refl 1859
law 1927
subst 1925 1859 105 1926 1928
mp 1920 1924 1929
mp 1892 1919 1930
mp 1836 1888 1931
mp 1806 1832 1932
mp 1798 1799 1933
mp 1787 1794 1934
intro 1935
+ 240 1
= 1937 120
imp 1938 82
all 1939
imp 1940 82
= 1782 240
imp 1942 82
all 1943
imp 1944 82
= 1848 816
imp 1946 82
all 1947
imp 1948 82
+ 816 1
= 1950 5
imp 1951 82
all 1952
imp 1953 82
imp 1954 1852
imp 1949 1955
spec 1915 275 1916
spec 1956 105 1957
= 1773 275
= 1781 1
imp 1960 1852
spec 103 1773 332
spec 1961 275 1962
= 1 240
refl 275
law 1965
subst 1964 275 1773 332 1966
mp 1959 1963 1967
mp 1945 1958 1968
+ 1124 1
= 1970 120
imp 1971 82
all 1972
imp 1973 82
= 1937 1124
imp 1975 82
all 1976
imp 1977 82
* 432 105
= 1950 1979
imp 1980 82
all 1981
imp 1982 82
+ 1979 1
= 1984 5
imp 1985 82
all 1986
imp 1987 82
imp 1988 1954
imp 1983 1989
+ 819 1
= 1991 17
imp 1992 82
all 1993
imp 1994 82
= 1991 5
imp 1996 82
all 1997
imp 1998 82
imp 101 1999
imp 1995 2000
all 2001
spec 118 275 332
spec 2002 273 2003
spec 1990 105 2004
= 979 239
imp 2006 82
all 2007
imp 2008 82
= 1249 432
imp 2010 82
all 2011
imp 2012 82
= 1950 433
imp 2014 82
all 2015
imp 2016 82
imp 101 2017
imp 2013 2018
= 1496 450
imp 2020 82
all 2021
imp 2022 82
+ 1021 1
= 2024 451
imp 2025 82
all 2026
imp 2027 82
imp 101 2028
imp 2023 2029
all 2030
= 1551 105
imp 2032 82
all 2033
imp 2034 82
+ 1205 1
= 2036 128
imp 2037 82
all 2038
imp 2039 82
imp 101 2040
imp 2035 2041
all 2042
all 2043
spec 137 120 332
spec 2044 120 2045
spec 2031 1 2046
spec 2019 5 2047
spec 90 120 332
mp 2009 2048 2049
imp 114 82
= 8 105
imp 2052 82
all 2053
imp 2054 82
imp 2051 2055
spec 179 5 332
spec 2056 1 2057
mp 173 2058 332
mp 177 2050 2059
mp 1978 2005 2060
= 273 105
= 1124 1
imp 2063 1988
spec 103 273 332
spec 2064 105 2065
mp 2062 2066 332
mp 1974 2061 2067
mp 1941 1969 2068
mp 1786 1936 2069
mp 1780 332 2070
intro 2071
= 435 120
imp 2073 82
all 2074
imp 2075 82
spec 2074 1 332
= 1113 1781
+ 1 433
= 2079 839
= 433 120
imp 2080 2081
+ 1 1021
= 2083 13
= 1021 5
imp 2084 2085
all 2086
spec 46 242 332
spec 2087 105 2088
spec 2082 120 2089
= 434 1
+ 1124 242
+ 1979 433
= 2093 1
* 239 25
* 432 139
= 2096 1
= 2096 435
refl 2095
law 2099
subst 2098 25 5 332 2100
subst 2097 240 1781 332 2101
= 1 2096
* 432 106
+ 1979 435
= 2104 2105
* 450 8
+ 451 453
= 2107 2108
all 2109
spec 67 239 332
spec 2110 17 2111
spec 2106 1 2112
subst 2103 2095 2092 2113 2100
subst 2094 2095 1781 2102 2114
= 434 2079
= 1 1979
refl 1124
law 2118
subst 2117 1124 120 332 2119
refl 1113
law 2121
subst 2116 120 1124 2120 2122
subst 2091 2092 1781 2115 2123
mp 2078 2090 2124
mp 1777 2077 2125
intro 2126
mp 2076 332 2127
intro 2128
gen 2129
mp 100 332 2130
intro 2131
dne 2132
mp 1780 332 2133
intro 2134
mp 173 2072 2135
intro 2136
dne 2137
mp 1780 332 2138
intro 2139
gen 2140
mp 1776 332 2141
intro 2142
dne 2143
mp 1735 332 2144
intro 2145
gen 2146
mp 203 332 2147
intro 2148
dne 2149
intro 2150
intro 2151
gen 2152
gen 2153
gen 2154
mp 217 1772 2155
intro 2156
spec 192 1 332
spec 191 0 2158
mp 197 2159 332
spec 95 1 332
mp 95 2160 2161
intro 2162
gen 2163
mp 199 2157 2164
intro 2165
= 150 17
imp 2167 82
all 2168
imp 2169 82
spec 162 5 332
s 105
+ 2172 1
= 2173 17
imp 2174 82
all 2175
imp 2176 82
= 2173 5
imp 2178 82
all 2179
imp 2180 82
imp 101 2181
imp 2177 2182
s 120
+ 2184 1
= 2185 17
imp 2186 82
all 2187
imp 2188 82
= 2185 5
imp 2190 82
all 2191
imp 2192 82
imp 101 2193
imp 2189 2194
all 2195
spec 118 6 332
spec 2196 1 2197
spec 2183 5 2198
imp 726 82
imp 2200 2181
imp 114 2201
spec 188 5 332
spec 2202 1 2203
mp 101 2204 332
mp 181 2205 332
mp 185 2199 2206
mp 177 2207 332
mp 2170 2171 2208
intro 2209
dne 2210
intro 2211
intro 2212
gen 2213
gen 2214
mp 193 2166 2215
intro 2216
spec 171 1 332
mp 165 2218 332
= 2185 105
imp 2220 82
all 2221
imp 2222 82
spec 2221 1 332
+ 2184 5
= 2225 1
= 1 1186
refl 139
law 2228
subst 2227 139 17 332 2229
subst 1788 17 139 2230 1790
= 2225 121
= 1 17
refl 5
law 2234
subst 2233 5 166 332 2235
s 0
+ 2237 1295
+ 105 166
+ 120 6
= 1 2240
= 2240 1
+ 2237 1
+ 105 2243
+ 2237 5
+ 120 2245
= 2246 1
+ 2237 106
+ 2237 1647
= 2249 2243
spec 840 1 841
refl 2248
law 2252
subst 2250 106 1295 2251 2253
+ 120 2243
+ 2237 121
= 2255 2256
+ 239 8
+ 5 979
= 2258 2259
all 2260
spec 34 105 332
spec 2261 2237 2262
spec 2257 1 2263
subst 2247 2248 2238 2254 2264
= 2240 121
= 6 1
+ 1 2237
spec 15 1 332
spec 14 2237 2269
+ 5 2237
= 1 2271
= 2271 1
+ 1 0
s 2274
s 750
= 2276 166
add0 1
law 2278
refl 2275
law 2280
subst 2277 2274 1 2279 2281
addS 1 0
law 2283
subst 2273 2275 166 2282 2284
refl 2268
law 2286
subst 2272 2268 166 2285 2287
subst 2267 2268 2243 2270 2288
refl 2239
law 2290
subst 2266 166 2243 2289 2291
subst 2242 2244 2238 2265 2292
subst 2241 2239 2238 2293 2291
+ 2237 105
+ 2295 1
+ 2237 120
+ 2297 5
= 2298 1
+ 2297 1
= 2300 2256
+ 2245 1
+ 2237 8
= 2302 2303
all 2304
spec 23 2237 332
spec 2305 105 2306
spec 2301 1 2307
subst 2299 2248 2238 2254 2308
= 2225 13
= 2184 1
+ 105 2237
spec 840 2237 841
+ 120 2237
= 1 2314
= 2314 1
+ 105 0
s 2317
+ 120 0
s 2319
= 2320 166
add0 105
law 2322
refl 2318
law 2324
subst 2321 2317 105 2323 2325
addS 105 0
law 2327
subst 2316 2318 2172 2326 2328
refl 2312
law 2330
subst 2315 2312 2172 2329 2331
subst 2311 2312 2295 2313 2332
refl 2173
law 2334
subst 2310 2172 2295 2333 2335
subst 2226 2296 2238 2309 2336
subst 2226 2238 2239 2294 2337
subst 2232 166 5 2236 2338
subst 2226 139 17 2231 2339
mp 2174 2224 2340
intro 2341
mp 2223 332 2342
intro 2343
gen 2344
mp 169 2219 2345
intro 2346
dne 2347
mp 2177 332 2348
intro 2349
= 105 1
= 105 106
= 1 5
refl 1
law 2354
subst 2353 1 0 332 2355
= 1 2317
+ 17 0
add0 17
law 2359
refl 2358
law 2361
subst 2357 2358 17 2360 2362
subst 2352 0 1 2356 2363
subst 2351 25 5 332 2364
mp 37 332 2365
intro 2366
dne 2367
mp 2177 332 2368
intro 2369
mp 165 2350 2370
intro 2371
dne 2372
mp 2177 332 2373
intro 2374
gen 2375
mp 100 332 2376
intro 2377
dne 2378
intro 2379
intro 2380
gen 2381
gen 2382
mp 189 2217 2383
intro 2384
imp 185 82
= 8 149
imp 2387 82
all 2388
imp 2389 82
imp 2386 2390
all 2391
imp 179 2392
all 2393
imp 95 82
imp 2395 197
all 2396
ind 179
mp 95 332 2161
intro 2399
dne 2400
intro 2401
gen 2402
mp 2397 2398 2403
= 25 2172
imp 2405 82
all 2406
imp 2407 82
= 8 2184
imp 2409 82
all 2410
imp 2411 82
spec 156 1 332
spec 155 17 2413
= 121 5
imp 2415 82
all 2416
imp 2417 82
imp 2418 82
= 8 120
imp 2420 82
all 2421
imp 2422 82
imp 2419 2423
spec 2424 1 332
= 2185 6
imp 2426 82
all 2427
imp 2428 82
imp 2418 2429
spec 156 17 332
spec 2430 1 2431
mp 114 2432 332
subst 2193 166 5 2236 2433
mp 2177 332 2434
intro 2435
mp 2051 2425 2436
mp 2055 2414 2437
subst 2412 166 5 2236 2438
mp 2408 332 2439
intro 2440
gen 2441
mp 169 2219 2442
intro 2443
dne 2444
mp 2390 332 2445
intro 2446
= 8 2172
imp 2448 82
all 2449
imp 2450 82
spec 95 6 332
subst 2451 0 1 2356 2452
mp 2390 332 2453
intro 2454
mp 165 2447 2455
intro 2456
dne 2457
intro 2458
gen 2459
intro 2460
gen 2461
mp 2394 2404 2462
mp 180 2385 2463
intro 2464
= 166 0
imp 2466 82
= 6 166
imp 2468 82
all 2469
imp 2470 82
imp 2467 2471
imp 171 2472
all 2473
= 0 0
imp 2475 82
= 0 166
imp 2477 82
all 2478
imp 2479 82
imp 2476 2480
ind 171
refl 0
law 2483
mp 2475 332 2484
intro 2485
dne 2486
intro 2487
mp 2481 2482 2488
= 166 166
spec 2469 1 332
refl 166
law 2492
mp 2490 2491 2493
intro 2494
intro 2495
intro 2496
gen 2497
mp 2474 2489 2498
mp 172 2465 2499
intro 2500
nz 1
law 2502
+ 5 166
= 2504 750
+ 1 6
= 2506 2274
= 6 0
imp 2507 2508
+ 1 149
= 2510 13
= 149 5
imp 2511 2512
all 2513
spec 46 166 332
spec 2514 0 2515
spec 2509 5 2516
+ 17 6
= 2518 1
+ 149 5
= 2520 1
= 1 2358
refl 750
law 2523
subst 2522 750 5 752 2524
subst 2521 5 750 2525 332
+ 2237 13
= 1 2520
+ 2237 17
+ 2529 5
= 2530 1
+ 2237 18
= 2532 2243
refl 2303
law 2534
subst 2533 8 13 1763 2535
+ 2529 1
+ 2237 25
= 2537 2538
spec 2305 5 2306
spec 2539 1 2540
subst 2531 2303 2527 2536 2541
= 2520 13
= 149 1
spec 1761 2237 1762
+ 17 2237
= 1 2546
= 2546 1
s 2358
= 2549 166
refl 2276
law 2551
subst 2550 750 5 752 2552
addS 5 0
law 2554
subst 2548 2276 6 2553 2555
refl 2271
law 2557
subst 2547 2271 6 2556 2558
subst 2544 2271 2245 2545 2559
refl 7
law 2561
subst 2543 6 2245 2560 2562
subst 2521 2302 2527 2542 2563
subst 2528 7 2527 2564 2562
+ 5 2243
+ 17 2245
= 2567 1
+ 17 2243
= 2569 2538
+ 105 8
+ 5 106
= 2571 2572
all 2573
spec 34 5 332
spec 2574 2237 2575
spec 2570 1 2576
subst 2568 2303 2527 2536 2577
= 2518 25
refl 2504
law 2580
subst 2579 166 2243 2289 2581
subst 2519 2566 2527 2578 2582
subst 2519 2527 7 2565 2583
subst 2519 7 750 2526 2584
mp 2505 2517 2585
mp 2466 2503 2586
mp 82 332 2587
intro 2588
gen 2589
mp 160 332 2590
intro 2591
dne 2592
intro 2593
gen 2594
mp 163 2501 2595
intro 2596
= 2173 149
imp 2598 82
all 2599
imp 2600 82
spec 2599 1 332
+ 2172 5
= 2603 166
= 1 139
refl 25
law 2606
subst 2605 25 5 332 2607
subst 2233 5 25 2608 2235
= 2603 1
+ 2237 42
s 25
s 139
= 1 2613
= 2613 1
+ 42 2237
+ 1260 2237
= 2617 1
+ 1 2529
= 2566 2303
spec 34 1 332
spec 33 2237 2621
spec 2620 17 2622
+ 1 2546
+ 5 2312
= 2625 8
spec 1296 2237 1297
refl 2624
law 2628
subst 2626 2546 2529 2627 2629
+ 1260 1
= 2631 2572
spec 23 1 332
spec 22 17 2633
spec 2632 2237 2634
subst 2618 2624 2619 2630 2635
subst 2618 2619 2611 2623 2636
s 42
= 1 2617
+ 42 0
s 2640
+ 1260 0
s 2642
= 2643 166
add0 42
law 2645
refl 2641
law 2647
subst 2644 2640 42 2646 2648
addS 42 0
law 2650
subst 2618 2641 2638 2649 2651
refl 2616
law 2653
subst 2639 2616 2638 2652 2654
= 2613 166
refl 2612
law 2657
subst 2656 25 42 1298 2658
subst 2615 2638 2616 2655 2659
subst 2615 2616 2611 2637 2660
subst 2614 2612 2611 2661 2658
+ 2295 5
= 2663 1
+ 2237 139
= 2665 2243
refl 2538
law 2667
subst 2666 25 42 1298 2668
= 2296 2248
spec 2305 17 2306
spec 2670 1 2671
subst 2664 2538 2611 2669 2672
= 2603 13
= 2172 1
= 1 2312
= 2312 1
= 2318 166
refl 2549
law 2679
subst 2678 2358 17 2360 2680
addS 17 0
law 2682
subst 2677 2549 149 2681 2683
refl 2546
law 2685
subst 2676 2546 149 2684 2686
subst 2675 2546 2529 2627 2687
refl 150
law 2689
subst 2674 149 2529 2688 2690
subst 2610 2537 2611 2673 2691
subst 2610 2611 2612 2662 2692
subst 2604 25 5 2609 2693
mp 151 2602 2694
intro 2695
mp 2601 332 2696
intro 2697
gen 2698
mp 100 332 2699
intro 2700
dne 2701
intro 2702
gen 2703
gen 2704
mp 157 2597 2705
intro 2706
spec 123 1 332
+ 106 5
= 2709 18
= 1807 106
= 1647 105
imp 2711 2712
+ 239 17
+ 2714 1
= 2715 8
= 2714 5
imp 2716 2717
all 2718
spec 40 106 332
spec 2719 17 2720
spec 2713 5 2721
+ 1647 17
= 2723 1
+ 1 1260
+ 1186 5
= 1 2726
= 2726 1
+ 1562 5
= 2729 1
+ 5 1295
spec 2574 1 2575
spec 32 105 2732
+ 17 1647
= 2734 25
refl 2572
law 2736
subst 2735 106 1295 2251 2737
+ 1562 1
+ 17 121
= 2739 2740
= 140 2571
all 2742
spec 23 5 332
spec 2743 105 2744
spec 2741 1 2745
subst 2730 2572 2731 2738 2746
subst 2730 2731 2725 2733 2747
= 2726 13
refl 140
law 2750
subst 2749 139 1260 1587 2751
subst 2728 2631 2725 2748 2752
subst 2727 140 2725 2753 2751
+ 1295 5
+ 5 120
+ 2756 17
= 2757 1
+ 1 139
+ 5 1186
= 2760 8
refl 2759
law 2762
subst 2761 139 1260 1587 2763
+ 2756 1
+ 5 121
= 2765 2766
spec 22 105 2633
spec 2767 5 2768
subst 2758 2759 2725 2764 2769
= 2723 42
refl 2709
law 2772
subst 2771 106 1295 2251 2773
subst 2724 2755 2725 2770 2774
subst 2724 2725 140 2754 2775
subst 2724 140 18 332 2776
mp 2710 2722 2777
mp 107 2708 2778
intro 2779
mp 125 332 2780
intro 2781
gen 2782
mp 143 332 2783
intro 2784
dne 2785
intro 2786
gen 2787
gen 2788
gen 2789
mp 148 2707 2790
intro 2791
* 239 105
+ 2793 1
= 2794 126
imp 2795 82
all 2796
imp 2797 82
* 432 120
+ 2799 1
= 2800 2793
imp 2801 82
all 2802
imp 2803 82
+ 846 275
+ 2793 2805
= 2806 126
spec 2802 2805 332
* 17 120
+ 2809 57
+ 2799 2810
= 2811 735
= 1 239
+ 432 17
= 1 2814
refl 1818
law 2816
subst 2815 1818 120 332 2817
refl 120
law 2819
subst 2813 120 1818 2818 2820
* 2814 5
+ 2809 2822
+ 2799 2823
* 2814 1
= 2824 2825
= 1 1647
refl 106
law 2828
subst 2827 106 17 332 2829
subst 1788 17 106 2830 1790
= 2824 1
* 1 239
* 105 239
+ 846 2834
+ 2833 2835
+ 57 2836
* 1818 106
* 2814 1647
= 1 2839
= 2839 1
+ 5 239
* 2842 1295
+ 17 432
* 2844 2756
= 2845 1
+ 57 846
+ 2833 2834
+ 2847 2848
+ 994 2809
* 120 432
+ 989 2851
+ 2850 2852
= 2853 1
+ 846 2848
+ 57 2855
+ 2809 2852
+ 994 2857
+ 994 1
= 2858 2859
+ 989 1
+ 2809 2861
+ 2809 1
+ 989 2863
= 2862 2864
+ 2834 8
+ 2834 1
+ 5 2867
= 2866 2868
all 2869
spec 34 846 332
spec 2870 2833 2871
spec 2865 2834 2872
refl 2856
law 2874
subst 2860 2855 2836 2873 2875
+ 2850 1
+ 994 2863
= 2877 2878
+ 996 5
+ 2880 1
+ 996 8
= 2881 2882
all 2883
spec 23 57 332
spec 2884 846 2885
spec 2879 2848 2886
subst 2854 2856 2837 2876 2887
* 5 1295
* 239 1295
+ 2889 2890
* 17 2756
* 432 2756
+ 2892 2893
= 2894 1
+ 2847 2890
+ 2850 2893
= 2897 2877
= 2893 1
+ 242 2793
+ 433 2799
= 2901 1
+ 2833 2793
+ 989 2799
= 2904 2861
= 435 859
spec 59 239 332
spec 2906 105 2907
refl 2903
law 2909
subst 2905 2793 2834 2908 2910
+ 1 2799
= 2901 2912
spec 2906 1 2907
refl 2900
law 2915
subst 2913 242 2833 2914 2916
subst 2902 2903 2848 2911 2917
* 432 8
+ 433 435
= 2919 2920
spec 2110 1 2111
spec 2921 105 2922
subst 2899 2900 2848 2918 2923
refl 2896
law 2925
subst 2898 2890 2848 2924 2926
+ 1 2893
= 2894 2928
= 2892 1
+ 52 846
+ 62 2809
+ 1 2809
= 2932 2933
= 63 728
spec 59 5 332
spec 2935 1 2936
refl 2931
law 2938
subst 2934 52 57 2937 2939
* 105 8
+ 128 200
= 2941 2942
all 2943
spec 67 5 332
spec 2944 1 2945
spec 65 105 2946
subst 2930 2931 2847 2940 2947
refl 2891
law 2949
subst 2929 2889 2847 2948 2950
subst 2895 2896 2849 2927 2951
* 2844 1
+ 63 435
= 2953 2954
* 139 1
+ 200 52
= 2956 2957
all 2958
spec 73 5 332
spec 2959 239 2960
spec 2955 1295 2961
subst 2846 2891 2849 2952 2962
subst 2846 2849 2837 2888 2963
* 2842 106
* 2844 1647
= 2966 2953
refl 2965
law 2968
subst 2967 106 1295 2251 2969
* 1 1647
= 2839 2971
spec 1367 5 1368
refl 2838
law 2974
subst 2972 1818 2842 2973 2975
subst 2841 2965 2843 2970 2976
subst 2841 2843 2837 2964 2977
subst 2840 2838 2837 2978 2975
+ 2833 846
+ 57 2980
+ 2834 2981
+ 989 2809
+ 994 2983
+ 2851 2984
= 2985 1
+ 2834 2980
+ 57 2987
+ 2851 2983
+ 994 2989
= 2990 2859
= 2989 1
+ 2834 846
+ 2833 2993
+ 2851 2809
+ 989 2995
= 2996 2861
+ 2851 1
+ 1 2851
= 2998 2999
spec 15 2834 332
spec 3000 846 3001
refl 2994
law 3003
subst 2997 2993 2835 3002 3004
+ 2851 2861
+ 989 2998
= 3006 3007
* 239 450
+ 3009 8
+ 3009 1
+ 5 3011
= 3010 3012
all 3013
spec 34 2834 332
spec 3014 2833 3015
spec 3008 846 3016
subst 2992 2994 2836 3005 3017
refl 2988
law 3019
subst 2991 2987 2836 3018 3020
+ 2851 2859
+ 994 2998
= 3022 3023
spec 3014 57 3015
spec 3024 2980 3025
subst 2986 2988 2837 3021 3026
* 1818 1
+ 846 3028
+ 2834 3029
+ 2851 2823
= 3031 2998
= 2823 1
+ 57 2833
+ 846 3034
+ 994 989
+ 2809 3036
= 3037 1
+ 846 2833
+ 57 3039
+ 2809 989
+ 994 3041
= 3042 2859
= 2863 2933
spec 15 846 332
spec 3044 2833 3045
refl 3040
law 3047
subst 3043 3039 2980 3046 3048
+ 2809 2859
= 3050 2878
spec 2870 57 2871
spec 3051 2833 3052
subst 3038 3040 2981 3049 3053
= 2823 2863
= 2822 1
* 2842 1
* 2844 5
= 3058 1
+ 52 242
+ 62 433
= 3061 1
+ 57 242
+ 994 433
= 3064 2859
refl 3063
law 3066
subst 3065 242 2833 2914 3067
= 3061 2079
refl 3060
law 3070
subst 3069 52 57 2937 3071
subst 3062 3063 3034 3068 3072
spec 2955 1 2961
subst 3059 3060 3034 3073 3074
= 2822 57
refl 3028
law 3077
subst 3076 1818 2842 2973 3078
subst 3056 3057 3034 3075 3079
refl 3029
law 3081
subst 3055 3028 3034 3080 3082
subst 3033 3035 2981 3054 3083
refl 3030
law 3085
subst 3032 3029 2981 3084 3086
+ 1 2823
= 2824 3088
+ 2793 3029
refl 3090
law 3091
subst 3089 2793 2834 2908 3092
subst 2832 3030 2982 3087 3093
subst 2832 2982 2837 3027 3094
subst 2832 2837 2838 2979 3095
subst 2826 106 17 2831 3096
subst 2812 1818 120 2821 3097
mp 2807 2808 3098
intro 3099
mp 2804 332 3100
intro 3101
gen 3102
mp 109 332 3103
intro 3104
dne 3105
mp 2798 332 3106
intro 3107
gen 3108
mp 124 332 3109
intro 3110
dne 3111
intro 3112
intro 3113
gen 3114
gen 3115
gen 3116
gen 3117
mp 138 2792 3118
intro 3119
= 121 17
imp 3121 82
all 3122
imp 3123 82
= 979 105
imp 3125 82
all 3126
imp 3127 82
+ 120 8
= 3129 17
spec 3126 8 332
+ 239 18
= 3132 1
= 3132 13
= 1 120
= 1 2714
refl 1647
law 3137
subst 3136 1647 105 332 3138
refl 105
law 3140
subst 3135 105 1647 3139 3141
+ 1 2756
+ 2714 5
= 1 3144
= 3144 1
+ 17 239
+ 3147 5
= 3148 1
+ 5 839
spec 32 120 2732
+ 17 1818
= 3152 25
spec 981 1 982
refl 2766
law 3155
subst 3153 121 839 3154 3156
+ 3147 1
+ 17 979
= 3158 3159
spec 2743 120 2744
spec 3160 1 3161
subst 3149 2766 3150 3157 3162
subst 3149 3150 3143 3151 3163
= 3144 13
spec 981 5 982
refl 1807
law 3167
subst 3165 1647 2756 3166 3168
subst 3146 2765 3143 3164 3169
subst 3145 1807 3143 3170 3168
+ 120 13
+ 239 1727
= 3173 1
+ 1 1647
+ 5 2714
= 3176 8
refl 3175
law 3178
subst 3177 1647 2756 3166 3179
spec 1252 1 1253
spec 2260 5 3181
subst 3174 3175 3143 3180 3182
= 3132 979
refl 3129
law 3185
subst 3184 8 13 1763 3186
subst 3133 3172 3143 3183 3187
subst 3133 3143 1807 3171 3188
subst 3134 1647 105 3142 3189
subst 3133 106 17 2831 3190
mp 3130 3131 3191
intro 3192
mp 3128 332 3193
intro 3194
gen 3195
mp 109 332 3196
intro 3197
dne 3198
mp 3124 332 3199
intro 3200
gen 3201
mp 109 332 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
gen 3208
gen 3209
mp 119 3120 3210
intro 3211
= 750 1
spec 99 0 332
= 2358 1
subst 3215 5 1 332 752
mp 3213 3214 3216
intro 3217
intro 3218
gen 3219
gen 3220
mp 104 3212 3221
intro 3222
spec 93 1 332
spec 3 1 332
mp 3 3224 3225
intro 3226
gen 3227
mp 96 3223 3228
intro 3229
= 2274 1
spec 88 0 332
mp 3231 3232 2279
intro 3233
gen 3234
mp 91 3230 3235
intro 3236
* 1 0
= 3238 0
spec 83 0 332
mul0 1
law 3241
mp 3239 3240 3242
intro 3243
gen 3244
mp 86 3237 3245
intro 3246
* 62 166
* 5 166
* 17 3249
= 3248 3250
imp 77 3251
all 3252
* 52 0
* 5 3238
= 3254 3255
ind 77
* 62 0
= 3258 1
= 0 1
* 5 0
= 721 63
= 1 3261
refl 3238
law 3264
subst 3263 3238 0 3242 3265
refl 3261
law 3267
subst 3262 0 3238 3266 3268
= 1 721
mul0 5
law 3271
subst 3270 3261 0 3272 3268
subst 3260 3261 3255 3269 3273
mul0 52
law 3275
subst 3259 0 3255 3274 3276
mp 3256 3257 3277
* 801 6
= 3279 1
+ 75 62
* 801 5
+ 3282 801
= 3283 1
+ 76 62
* 105 62
+ 3286 801
= 3287 1
+ 52 5
* 17 3289
+ 62 17
* 105 3291
= 3292 200
* 17 6
= 1 3294
mulS 5 1
law 3296
refl 3249
law 3298
subst 3295 3249 3289 3297 3299
refl 3290
law 3301
subst 3293 3289 3249 3300 3302
= 1 3292
+ 62 1
* 105 3305
+ 3286 200
= 3306 3307
* 120 8
+ 273 275
= 3309 3310
all 3311
spec 67 17 332
spec 3312 52 3313
spec 3308 5 3314
subst 3304 3290 3285 3315 3302
subst 3288 3290 3250 3303 3316
+ 1 801
= 3283 3318
refl 3281
law 3320
subst 3319 75 76 332 3321
subst 3284 3285 3250 3317 3322
mulS 62 1
law 3324
subst 3280 3281 3250 3323 3325
intro 3326
gen 3327
mp 3253 3278 3328
gen 3329
gen 3330
mp 80 3247 3331
intro 3332
* 1773 5
= 3334 1
* 1 18
* 5 1773
= 3337 1
+ 728 57
+ 846 994
= 3340 1
+ 63 57
+ 128 994
+ 128 1
= 3343 3344
spec 59 1 332
spec 58 5 3346
refl 3342
law 3348
subst 3345 57 52 3347 3349
+ 1 994
= 3340 3351
spec 58 17 3346
refl 3339
law 3354
subst 3352 728 63 3353 3355
subst 3341 3342 70 3350 3356
* 5 106
+ 846 52
= 3358 3359
spec 67 1 332
spec 66 17 3361
spec 3360 5 3362
subst 3338 3339 70 3357 3363
* 1773 1
* 1 1773
= 3365 3366
spec 59 18 332
spec 3367 1 3368
subst 3335 3336 70 3364 3369
gen 3370
gen 3371
gen 3372
mp 74 3333 3373
intro 3374
* 17 2504
* 17 166
+ 62 3377
= 3376 3378
imp 65 3379
all 3380
* 5 2274
+ 52 3261
= 3382 3383
ind 65
* 17 750
= 3386 1
= 62 1
+ 52 0
+ 62 0
= 3390 3305
refl 3389
law 3392
subst 3391 0 3261 3273 3393
= 1 3390
add0 52
law 3396
subst 3395 3389 52 3397 3393
subst 3388 3389 3383 3394 3398
= 3386 63
refl 3382
law 3401
subst 3400 2274 1 2279 3402
subst 3387 52 3383 3399 3403
mp 3384 3385 3404
* 105 2518
= 3406 1
* 17 9
s 18
* 105 3409
= 3410 1
+ 61 17
* 105 18
+ 3413 105
= 3414 1
+ 64 17
+ 801 128
+ 3417 105
= 3418 1
+ 63 17
+ 62 3420
+ 128 105
+ 801 3422
+ 801 1
= 3423 3424
* 105 6
= 1 3426
mulS 17 1
law 3428
refl 3377
law 3430
subst 3427 3377 3420 3429 3431
refl 3421
law 3433
subst 3425 3420 3377 3432 3434
+ 3417 1
+ 801 3344
= 3436 3437
* 120 105
+ 3439 5
+ 3440 1
+ 3439 8
= 3441 3442
all 3443
spec 23 62 332
spec 3444 63 3445
spec 3438 17 3446
subst 3419 3421 3378 3435 3447
= 3414 1295
refl 3412
law 3450
subst 3449 61 64 332 3451
subst 3415 3416 3378 3448 3452
mulS 17 8
law 3454
subst 3411 3412 3378 3453 3455
= 3406 200
addS 5 1
law 3458
refl 3376
law 3460
subst 3457 2504 9 3459 3461
subst 3407 3408 3378 3456 3462
intro 3463
gen 3464
mp 3381 3405 3465
gen 3466
gen 3467
mp 68 3375 3468
intro 3469
* 166 5
= 3249 3471
imp 58 3472
all 3473
= 3238 48
ind 58
= 3261 1
* 0 5
= 1 3478
spec 49 1 332
refl 48
law 3481
subst 3479 48 0 3480 3482
subst 3477 0 48 3483 3242
mp 3475 3476 3484
= 3294 1
= 3291 1
+ 57 5
* 6 17
= 1 3489
spec 55 1 332
spec 54 5 3491
refl 3471
law 3493
subst 3490 3471 3488 3492 3494
= 3291 42
refl 3289
law 3497
subst 3496 52 57 332 3498
subst 3487 3488 3471 3495 3499
subst 3486 3289 3471 3500 3297
intro 3501
gen 3502
mp 3474 3485 3503
gen 3504
mp 60 3470 3505
intro 3506
* 6 166
+ 3249 166
= 3508 3509
imp 54 3510
all 3511
* 166 0
+ 3238 0
= 3513 3514
ind 54
* 6 0
= 3517 1
+ 3261 0
= 1 3519
add0 3238
law 3521
refl 3514
law 3523
subst 3520 3514 3238 3522 3524
subst 3260 3238 3514 3525 3266
mul0 166
law 3527
subst 3518 0 3514 3526 3528
mp 3515 3516 3529
* 149 6
= 3531 1
+ 51 6
* 149 5
+ 3534 149
= 3535 1
+ 53 6
+ 62 5
+ 3538 149
= 3539 1
+ 53 5
s 3541
+ 3538 17
s 3543
= 3544 1
+ 3289 1
s 3546
+ 3291 5
s 3548
= 3549 1
+ 3289 166
+ 3291 6
= 3552 2506
refl 3551
law 3554
subst 3553 3289 3249 3300 3555
= 1 3552
addS 3289 1
law 3558
subst 3557 3551 3547 3559 3555
subst 3550 3551 3509 3556 3560
= 3544 166
+ 3538 1
+ 3305 5
= 3563 3564
+ 801 5
+ 3566 1
+ 3424 5
= 3567 3568
all 3569
spec 29 52 332
spec 3570 1 3571
spec 3565 5 3572
refl 3542
law 3574
subst 3562 3541 3546 3573 3575
subst 3545 3547 3509 3561 3576
addS 53 5
law 3578
subst 3540 3542 3509 3577 3579
= 3535 2510
refl 3533
law 3582
subst 3581 51 53 332 3583
subst 3536 3537 3509 3580 3584
mulS 6 1
law 3586
subst 3532 3533 3509 3585 3587
intro 3588
gen 3589
mp 3512 3530 3590
gen 3591
mp 56 3507 3592
intro 3593
* 0 166
= 3595 0
imp 49 3596
all 3597
* 0 0
= 3599 0
ind 49
mul0 0
law 3602
mp 3600 3601 3603
* 0 6
= 3605 1
+ 48 0
+ 3478 0
= 3608 1
add0 48
law 3610
subst 3609 48 0 332 3611
mulS 0 1
law 3613
subst 3606 3607 0 3612 3614
intro 3615
gen 3616
mp 3598 3604 3617
mp 50 3594 3618
intro 3619
= 106 25
= 105 17
imp 3621 3622
= 121 8
= 120 5
imp 3624 3625
all 3626
spec 40 17 332
spec 3627 5 3628
spec 3623 1 3629
= 139 1
= 1260 1
spec 14 5 2269
subst 3632 13 8 3633 332
subst 3631 42 8 3634 1298
mp 36 3630 3635
intro 3636
gen 3637
gen 3638
gen 3639
mp 47 3620 3640
intro 3641
+ 17 166
= 3643 2504
imp 3644 37
imp 38 3645
all 3646
= 750 2274
imp 3648 97
ind 38
subst 3215 2274 1 2279 332
subst 726 750 1 3651 2525
intro 3652
mp 3649 3650 3653
= 2612 9
inj 25 8
law 3656
+ 105 6
= 3658 1
subst 3659 2504 9 3459 332
= 1 3658
addS 17 1
law 3662
refl 3643
law 3664
subst 3661 3643 2612 3663 3665
subst 2615 3643 9 3660 3666
mp 3655 3657 3667
mp 36 332 3668
intro 3669
intro 3670
gen 3671
mp 3647 3654 3672
gen 3673
gen 3674
mp 41 3642 3675
intro 3676
+ 105 18
= 3678 1
+ 1773 5
= 3680 1
+ 1727 1
+ 1873 1
+ 17 106
= 3683 3684
spec 2743 17 2744
spec 3685 1 3686
= 3680 13
spec 1296 5 1297
refl 19
law 3690
subst 3688 18 1727 3689 3691
subst 3681 3682 31 3687 3692
= 1 3680
+ 1773 1
+ 105 25
= 3695 3696
= 1807 3129
all 3698
spec 23 17 332
spec 3699 5 3700
spec 3697 1 3701
subst 3694 19 20 3702 3691
subst 3679 19 31 3693 3703
gen 3704
gen 3705
gen 3706
mp 35 3677 3707
intro 3708
+ 17 13
+ 139 17
= 1 3711
spec 3699 1 3700
spec 2742 5 3713
refl 26
law 3715
subst 3712 26 3710 3714 3716
= 3678 106
refl 20
law 3719
subst 3718 8 13 1763 3720
subst 3679 3710 26 3717 3721
subst 3681 20 26 3722 3702
gen 3723
gen 3724
gen 3725
mp 30 3709 3726
intro 3727
+ 18 166
+ 17 2504
= 3729 3730
imp 21 3731
all 3732
+ 8 0
+ 5 2274
= 3734 3735
ind 21
+ 18 0
= 3738 1
= 18 25
= 1 750
refl 2274
law 3742
subst 3741 2274 1 2279 3743
refl 8
law 3745
subst 3740 1 2274 3744 3746
add0 8
law 3748
subst 3739 8 3735 3747 3749
mp 3736 3737 3750
+ 1773 6
= 3752 1
s 19
s 3680
= 3755 1
s 20
s 3678
= 3758 1
+ 17 9
+ 105 3409
= 3761 106
= 1 2518
subst 3763 2504 9 3459 2581
refl 3760
law 3765
subst 3762 9 2504 3764 3766
= 1 3761
addS 17 8
law 3769
subst 3768 3760 3757 3770 3766
subst 3759 3760 3730 3767 3771
= 3755 166
refl 3754
law 3774
subst 3773 19 20 332 3775
subst 3756 3757 3730 3772 3776
addS 18 1
law 3778
subst 3753 3754 3730 3777 3779
intro 3780
gen 3781
mp 3733 3751 3782
gen 3783
gen 3784
mp 24 3728 3785
intro 3786
+ 166 5
= 2504 3788
imp 14 3789
all 3790
= 2274 2
ind 14
= 1 1808
refl 2
law 3795
subst 3794 2 1 3225 3796
subst 3213 1 2 3797 2279
mp 3792 3793 3798
= 3409 1
s 13
+ 6 17
= 1 3802
spec 11 1 332
spec 10 5 3804
refl 3788
law 3806
subst 3803 3788 3801 3805 3807
= 3409 166
refl 9
law 3810
subst 3809 8 13 332 3811
subst 3800 3801 3788 3808 3812
subst 2519 9 3788 3813 3459
intro 3814
gen 3815
mp 3791 3799 3816
gen 3817
mp 16 3787 3818
intro 3819
+ 6 166
s 2504
= 3821 3822
imp 10 3823
all 3824
+ 166 0
= 3826 2275
ind 10
+ 6 0
= 3829 1
subst 2468 1 2274 3744 2493
add0 166
law 3832
subst 3830 166 2275 3831 3833
mp 3827 3828 3834
+ 149 6
= 3836 1
s 7
s 2520
= 3839 1
s 9
s 3409
= 3842 166
refl 3841
law 3844
subst 3843 9 2504 3764 3845
= 3839 166
refl 3838
law 3848
subst 3847 7 9 332 3849
subst 3840 3841 3822 3846 3850
addS 6 1
law 3852
subst 3837 3838 3822 3851 3853
intro 3854
gen 3855
mp 3825 3835 3856
gen 3857
mp 12 3820 3858
intro 3859
+ 0 166
= 3861 166
imp 3 3862
all 3863
+ 0 0
= 3865 0
ind 3
add0 0
law 3868
mp 3866 3867 3869
+ 0 6
= 3871 1
s 2
s 1808
= 3874 166
refl 3873
law 3876
subst 3875 2 1 332 3877
addS 0 1
law 3879
subst 3872 3873 166 3878 3880
intro 3881
gen 3882
mp 3864 3870 3883
mp 4 3860 3884"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) :=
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
