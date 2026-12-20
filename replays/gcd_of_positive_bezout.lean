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
v n0
* 0 1
v n4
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
v n2
* 14 1
v n1
* 9 16
+ 17 3
= 15 18
* 16 1
= 20 0
imp 21 5
all 22
imp 23 5
= 20 3
imp 25 5
all 26
imp 27 5
v n6
= 20 29
imp 30 5
all 31
imp 32 5
imp 28 33
imp 24 34
all 35
imp 36 5
imp 13 37
imp 38 5
imp 39 5
imp 8 40
imp 41 5
imp 19 42
imp 13 43
imp 8 44
all 45
all 46
all 47
all 48
all 49"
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
= 200 62
imp 218 82
all 219
imp 220 82
imp 204 221
all 222
all 223
all 224
v n5
* 226 1
= 227 105
imp 228 82
all 229
imp 230 82
= 52 226
imp 232 82
all 233
imp 234 82
= 52 120
imp 236 82
all 237
imp 238 82
v n6
= 52 240
imp 241 82
all 242
imp 243 82
imp 239 244
imp 235 245
all 246
imp 247 82
imp 231 248
imp 249 82
= 227 120
imp 251 82
all 252
imp 253 82
hyp
mp 254 255 255
mp 231 255 255
* 226 105
+ 258 240
= 52 259
imp 260 82
all 261
imp 262 82
= 52 258
imp 264 82
all 265
imp 266 82
* 240 120
= 63 268
imp 269 82
all 270
imp 271 82
+ 268 5
= 63 273
imp 274 82
all 275
imp 276 82
= 63 5
imp 278 82
all 279
imp 280 82
imp 277 281
imp 272 282
spec 216 1 255
spec 215 126 284
spec 283 226 285
= 63 240
imp 287 82
all 288
imp 289 82
* 240 5
= 63 291
imp 292 82
all 293
imp 294 82
imp 290 295
spec 224 1 255
spec 223 120 297
spec 296 17 298
mp 235 299 255
mp 267 286 300
+ 126 226
= 63 226
imp 303 82
all 304
imp 305 82
* 226 5
= 63 307
imp 308 82
all 309
imp 310 82
imp 306 311
spec 223 105 297
spec 312 5 313
mp 239 314 255
subst 281 128 302 255 315
mp 263 301 316
intro 317
intro 318
gen 319
mp 247 257 320
intro 321
mp 250 256 322
intro 323
intro 324
intro 325
intro 326
gen 327
gen 328
gen 329
gen 330
gen 331
intro 332
* 120 1
* 105 17
= 334 335
imp 336 82
all 337
imp 338 82
* 105 57
= 340 62
spec 337 57 255
* 5 17
* 120 343
= 344 1
* 200 5
* 120 5
* 347 17
* 1 17
= 348 349
refl 346
law 351
subst 350 200 17 255 352
= 1 348
* 347 1
* 120 52
= 355 356
* 307 1
* 226 52
= 358 359
all 360
spec 79 105 255
spec 361 1 362
spec 357 5 363
subst 354 346 340 364 352
subst 345 346 62 353 365
mp 341 342 366
intro 367
mp 339 255 368
intro 369
gen 370
mp 203 255 371
intro 372
dne 373
intro 374
gen 375
gen 376
gen 377
mp 225 333 378
intro 379
= 334 17
imp 381 82
all 382
imp 383 82
+ 105 17
= 334 385
imp 386 82
all 387
+ 120 105
+ 389 1
= 390 120
imp 391 82
all 392
imp 393 82
= 17 0
* 240 1
= 396 5
imp 397 82
all 398
imp 399 82
= 1 105
refl 17
law 402
subst 401 17 0 255 403
spec 85 120 255
subst 400 0 17 404 405
intro 406
= 106 0
imp 408 82
all 409
imp 410 82
spec 198 17 255
+ 105 120
+ 413 1
+ 0 120
= 414 415
imp 416 82
all 417
imp 418 82
+ 120 5
+ 420 1
+ 0 5
= 421 422
imp 423 82
all 424
imp 425 82
= 121 0
imp 427 82
all 428
imp 429 82
imp 426 430
+ 226 5
+ 432 1
= 433 18
imp 434 82
all 435
imp 436 82
+ 226 1
= 438 17
imp 439 82
all 440
imp 441 82
imp 437 442
all 443
spec 147 17 255
spec 444 0 445
spec 431 105 446
= 390 415
imp 448 82
all 449
imp 450 82
= 414 389
imp 452 82
all 453
imp 454 82
+ 120 226
+ 456 1
+ 226 120
= 457 458
imp 459 82
all 460
imp 461 82
+ 458 1
= 463 5
imp 464 82
all 465
imp 466 82
= 457 5
imp 468 82
all 469
imp 470 82
imp 467 471
imp 462 472
+ 0 105
+ 226 240
+ 475 1
= 476 17
imp 477 82
all 478
imp 479 82
= 476 5
imp 481 82
all 482
imp 483 82
imp 101 484
imp 480 485
all 486
+ 17 105
spec 118 488 255
spec 487 385 489
spec 473 474 490
= 488 385
= 413 1
imp 493 471
spec 103 488 255
spec 494 385 495
= 1 389
+ 1 120
= 121 498
spec 15 105 255
spec 499 17 500
refl 385
law 502
subst 497 385 488 501 503
mp 492 496 504
mp 455 491 505
= 121 415
imp 507 82
all 508
imp 509 82
= 463 226
imp 511 82
all 512
imp 513 82
= 438 5
imp 515 82
all 516
imp 517 82
imp 518 467
imp 514 519
+ 240 226
+ 521 1
= 522 17
imp 523 82
all 524
imp 525 82
= 522 5
imp 527 82
all 528
imp 529 82
imp 101 530
imp 526 531
all 532
spec 118 385 255
spec 533 105 534
spec 520 474 535
mp 394 536 255
= 105 474
= 120 1
imp 539 518
spec 103 105 255
spec 540 474 541
= 1 415
spec 3 105 255
refl 474
law 545
subst 543 474 105 544 546
mp 538 542 547
mp 510 537 548
mp 451 506 549
mp 419 447 550
mp 411 412 551
mp 395 407 552
intro 553
+ 307 1
= 555 120
imp 556 82
all 557
imp 558 82
= 390 307
imp 560 82
all 561
imp 562 82
* 240 17
= 463 564
imp 565 82
all 566
imp 567 82
+ 564 1
= 569 5
imp 570 82
all 571
imp 572 82
imp 573 467
imp 568 574
spec 533 334 534
spec 575 105 576
= 385 334
= 389 1
imp 579 467
spec 103 385 255
spec 580 334 581
= 1 307
refl 334
law 584
subst 583 334 385 255 585
mp 578 582 586
mp 563 577 587
* 226 17
+ 589 1
= 590 120
imp 591 82
all 592
imp 593 82
= 555 589
imp 595 82
all 596
imp 597 82
* 240 105
= 569 599
imp 600 82
all 601
imp 602 82
+ 599 1
= 604 5
imp 605 82
all 606
imp 607 82
imp 608 573
imp 603 609
v n7
* 611 105
+ 612 1
= 613 17
imp 614 82
all 615
imp 616 82
= 613 5
imp 618 82
all 619
imp 620 82
imp 101 621
imp 617 622
all 623
spec 118 334 255
spec 624 347 625
spec 610 105 626
= 438 226
imp 628 82
all 629
imp 630 82
+ 240 1
= 632 240
imp 633 82
all 634
imp 635 82
= 569 291
imp 637 82
all 638
imp 639 82
imp 101 640
imp 636 641
+ 611 1
= 643 611
imp 644 82
all 645
imp 646 82
* 611 17
+ 648 1
* 611 5
= 649 650
imp 651 82
all 652
imp 653 82
imp 101 654
imp 647 655
all 656
v n8
+ 658 1
= 659 105
imp 660 82
all 661
imp 662 82
* 658 17
+ 664 1
= 665 128
imp 666 82
all 667
imp 668 82
imp 101 669
imp 663 670
all 671
all 672
spec 137 120 255
spec 673 120 674
spec 657 1 675
spec 642 5 676
spec 90 120 255
mp 631 677 678
imp 114 82
= 8 105
imp 681 82
all 682
imp 683 82
imp 680 684
spec 179 5 255
spec 685 1 686
mp 173 687 255
mp 177 679 688
mp 598 627 689
= 347 105
= 589 1
imp 692 608
spec 103 347 255
spec 693 105 694
mp 691 695 255
mp 594 690 696
mp 559 588 697
mp 394 554 698
mp 231 255 699
intro 700
= 396 120
imp 702 82
all 703
imp 704 82
spec 703 1 255
+ 120 227
= 707 389
+ 1 291
= 709 498
= 291 120
imp 710 711
+ 1 648
= 713 13
= 648 5
imp 714 715
all 716
spec 46 227 255
spec 717 105 718
spec 712 120 719
+ 226 291
= 721 1
+ 589 227
+ 599 291
= 724 1
* 226 25
* 240 139
= 727 1
= 727 396
refl 726
law 730
subst 729 25 5 255 731
subst 728 307 389 255 732
= 1 727
* 240 106
+ 599 396
= 735 736
* 611 8
* 611 1
+ 650 739
= 738 740
all 741
spec 67 226 255
spec 742 17 743
spec 737 1 744
subst 734 726 723 745 731
subst 725 726 389 733 746
= 721 709
= 1 599
refl 589
law 750
subst 749 589 120 255 751
refl 707
law 753
subst 748 120 589 752 754
subst 722 723 389 747 755
mp 708 720 756
mp 228 706 757
intro 758
mp 705 255 759
intro 760
gen 761
mp 100 255 762
intro 763
dne 764
mp 231 255 765
intro 766
mp 173 701 767
intro 768
dne 769
mp 231 255 770
intro 771
gen 772
mp 388 255 773
intro 774
dne 775
mp 384 255 776
intro 777
gen 778
mp 203 255 779
intro 780
dne 781
intro 782
intro 783
gen 784
gen 785
gen 786
mp 217 380 787
intro 788
spec 192 1 255
spec 191 0 790
mp 197 791 255
spec 95 1 255
mp 95 792 793
intro 794
gen 795
mp 199 789 796
intro 797
= 150 17
imp 799 82
all 800
imp 801 82
spec 162 5 255
s 105
+ 804 1
= 805 17
imp 806 82
all 807
imp 808 82
= 805 5
imp 810 82
all 811
imp 812 82
imp 101 813
imp 809 814
s 120
+ 816 1
= 817 17
imp 818 82
all 819
imp 820 82
= 817 5
imp 822 82
all 823
imp 824 82
imp 101 825
imp 821 826
all 827
spec 118 6 255
spec 828 1 829
spec 815 5 830
= 17 1
imp 832 82
imp 833 813
imp 114 834
spec 188 5 255
spec 835 1 836
mp 101 837 255
mp 181 838 255
mp 185 831 839
mp 177 840 255
mp 802 803 841
intro 842
dne 843
intro 844
intro 845
gen 846
gen 847
mp 193 798 848
intro 849
spec 171 1 255
mp 165 851 255
= 817 105
imp 853 82
all 854
imp 855 82
spec 854 1 255
+ 816 5
= 858 1
+ 120 17
= 1 860
refl 139
law 862
subst 861 139 17 255 863
subst 401 17 139 864 403
= 858 121
= 1 17
refl 5
law 868
subst 867 5 166 255 869
s 0
+ 1 105
+ 871 872
+ 105 166
+ 120 6
= 1 875
= 875 1
+ 871 1
+ 105 878
+ 871 5
+ 120 880
= 881 1
+ 871 106
+ 871 420
= 884 878
spec 499 1 500
refl 883
law 887
subst 885 106 872 886 888
+ 120 878
+ 871 121
= 890 891
+ 226 8
+ 5 438
= 893 894
all 895
spec 34 105 255
spec 896 871 897
spec 892 1 898
subst 882 883 873 889 899
= 875 121
= 6 1
+ 1 871
spec 15 1 255
spec 14 871 904
+ 5 871
= 1 906
= 906 1
+ 1 0
s 909
+ 5 0
s 911
= 912 166
add0 1
law 914
refl 910
law 916
subst 913 909 1 915 917
addS 1 0
law 919
subst 908 910 166 918 920
refl 903
law 922
subst 907 903 166 921 923
subst 902 903 878 905 924
refl 874
law 926
subst 901 166 878 925 927
subst 877 879 873 900 928
subst 876 874 873 929 927
+ 871 105
+ 931 1
+ 871 120
+ 933 5
= 934 1
+ 933 1
= 936 891
+ 880 1
+ 871 8
= 938 939
all 940
spec 23 871 255
spec 941 105 942
spec 937 1 943
subst 935 883 873 889 944
= 858 13
= 816 1
+ 105 871
spec 499 871 500
+ 120 871
= 1 950
= 950 1
+ 105 0
s 953
+ 120 0
s 955
= 956 166
add0 105
law 958
refl 954
law 960
subst 957 953 105 959 961
addS 105 0
law 963
subst 952 954 804 962 964
refl 948
law 966
subst 951 948 804 965 967
subst 947 948 931 949 968
refl 805
law 970
subst 946 804 931 969 971
subst 859 932 873 945 972
subst 859 873 874 930 973
subst 866 166 5 870 974
subst 859 139 17 865 975
mp 806 857 976
intro 977
mp 856 255 978
intro 979
gen 980
mp 169 852 981
intro 982
dne 983
mp 809 255 984
intro 985
= 105 1
= 105 106
= 1 5
refl 1
law 990
subst 989 1 0 255 991
= 1 953
+ 17 0
add0 17
law 995
refl 994
law 997
subst 993 994 17 996 998
subst 988 0 1 992 999
subst 987 25 5 255 1000
mp 37 255 1001
intro 1002
dne 1003
mp 809 255 1004
intro 1005
mp 165 986 1006
intro 1007
dne 1008
mp 809 255 1009
intro 1010
gen 1011
mp 100 255 1012
intro 1013
dne 1014
intro 1015
intro 1016
gen 1017
gen 1018
mp 189 850 1019
intro 1020
imp 185 82
= 8 149
imp 1023 82
all 1024
imp 1025 82
imp 1022 1026
all 1027
imp 179 1028
all 1029
imp 95 82
imp 1031 197
all 1032
ind 179
mp 95 255 793
intro 1035
dne 1036
intro 1037
gen 1038
mp 1033 1034 1039
= 25 804
imp 1041 82
all 1042
imp 1043 82
= 8 816
imp 1045 82
all 1046
imp 1047 82
spec 156 1 255
spec 155 17 1049
= 121 5
imp 1051 82
all 1052
imp 1053 82
imp 1054 82
= 8 120
imp 1056 82
all 1057
imp 1058 82
imp 1055 1059
spec 1060 1 255
= 817 6
imp 1062 82
all 1063
imp 1064 82
imp 1054 1065
spec 156 17 255
spec 1066 1 1067
mp 114 1068 255
subst 825 166 5 870 1069
mp 809 255 1070
intro 1071
mp 680 1061 1072
mp 684 1050 1073
subst 1048 166 5 870 1074
mp 1044 255 1075
intro 1076
gen 1077
mp 169 852 1078
intro 1079
dne 1080
mp 1026 255 1081
intro 1082
= 8 804
imp 1084 82
all 1085
imp 1086 82
spec 95 6 255
subst 1087 0 1 992 1088
mp 1026 255 1089
intro 1090
mp 165 1083 1091
intro 1092
dne 1093
intro 1094
gen 1095
intro 1096
gen 1097
mp 1030 1040 1098
mp 180 1021 1099
intro 1100
= 166 0
imp 1102 82
= 6 166
imp 1104 82
all 1105
imp 1106 82
imp 1103 1107
imp 171 1108
all 1109
= 0 0
imp 1111 82
= 0 166
imp 1113 82
all 1114
imp 1115 82
imp 1112 1116
ind 171
refl 0
law 1119
mp 1111 255 1120
intro 1121
dne 1122
intro 1123
mp 1117 1118 1124
= 166 166
spec 1105 1 255
refl 166
law 1128
mp 1126 1127 1129
intro 1130
intro 1131
intro 1132
gen 1133
mp 1110 1125 1134
mp 172 1101 1135
intro 1136
nz 1
law 1138
+ 5 166
= 1140 911
+ 1 6
= 1142 909
= 6 0
imp 1143 1144
+ 1 149
= 1146 13
= 149 5
imp 1147 1148
all 1149
spec 46 166 255
spec 1150 0 1151
spec 1145 5 1152
+ 17 6
= 1154 1
+ 149 5
= 1156 1
= 1 994
add0 5
law 1159
refl 911
law 1161
subst 1158 911 5 1160 1162
subst 1157 5 911 1163 255
+ 871 13
= 1 1156
+ 871 17
+ 1167 5
= 1168 1
+ 871 18
= 1170 878
= 25 42
spec 15 5 255
spec 1172 1 1173
refl 939
law 1175
subst 1171 8 13 1174 1176
+ 1167 1
+ 871 25
= 1178 1179
spec 941 5 942
spec 1180 1 1181
subst 1169 939 1165 1177 1182
= 1156 13
= 149 1
spec 1172 871 1173
+ 17 871
= 1 1187
= 1187 1
s 994
= 1190 166
refl 912
law 1192
subst 1191 911 5 1160 1193
addS 5 0
law 1195
subst 1189 912 6 1194 1196
refl 906
law 1198
subst 1188 906 6 1197 1199
subst 1185 906 880 1186 1200
refl 7
law 1202
subst 1184 6 880 1201 1203
subst 1157 938 1165 1183 1204
subst 1166 7 1165 1205 1203
+ 5 878
+ 17 880
= 1208 1
+ 17 878
= 1210 1179
+ 105 8
+ 5 106
= 1212 1213
all 1214
spec 34 5 255
spec 1215 871 1216
spec 1211 1 1217
subst 1209 939 1165 1177 1218
= 1154 25
refl 1140
law 1221
subst 1220 166 878 925 1222
subst 1155 1207 1165 1219 1223
subst 1155 1165 7 1206 1224
subst 1155 7 911 1164 1225
mp 1141 1153 1226
mp 1102 1139 1227
mp 82 255 1228
intro 1229
gen 1230
mp 160 255 1231
intro 1232
dne 1233
intro 1234
gen 1235
mp 163 1137 1236
intro 1237
= 805 149
imp 1239 82
all 1240
imp 1241 82
spec 1240 1 255
+ 804 5
= 1244 166
= 1 139
refl 25
law 1247
subst 1246 25 5 255 1248
subst 867 5 25 1249 869
= 1244 1
+ 871 42
s 25
s 139
= 1 1254
= 1254 1
+ 42 871
+ 5 105
+ 1258 871
= 1259 1
+ 1 1167
= 1207 939
spec 34 1 255
spec 33 871 1263
spec 1262 17 1264
+ 1 1187
+ 5 948
= 1267 8
= 106 872
spec 15 17 255
spec 1269 871 1270
refl 1266
law 1272
subst 1268 1187 1167 1271 1273
+ 1258 1
= 1275 1213
spec 23 1 255
spec 22 17 1277
spec 1276 871 1278
subst 1260 1266 1261 1274 1279
subst 1260 1261 1252 1265 1280
s 42
= 1 1259
+ 42 0
s 1284
+ 1258 0
s 1286
= 1287 166
add0 42
law 1289
refl 1285
law 1291
subst 1288 1284 42 1290 1292
addS 42 0
law 1294
subst 1260 1285 1282 1293 1295
refl 1257
law 1297
subst 1283 1257 1282 1296 1298
= 1254 166
spec 1269 1 1270
refl 1253
law 1302
subst 1300 25 42 1301 1303
subst 1256 1282 1257 1299 1304
subst 1256 1257 1252 1281 1305
subst 1255 1253 1252 1306 1303
+ 931 5
= 1308 1
+ 871 139
= 1310 878
refl 1179
law 1312
subst 1311 25 42 1301 1313
= 932 883
spec 941 17 942
spec 1315 1 1316
subst 1309 1179 1252 1314 1317
= 1244 13
= 804 1
= 1 948
= 948 1
= 954 166
refl 1190
law 1324
subst 1323 994 17 996 1325
addS 17 0
law 1327
subst 1322 1190 149 1326 1328
refl 1187
law 1330
subst 1321 1187 149 1329 1331
subst 1320 1187 1167 1271 1332
refl 150
law 1334
subst 1319 149 1167 1333 1335
subst 1251 1178 1252 1318 1336
subst 1251 1252 1253 1307 1337
subst 1245 25 5 1250 1338
mp 151 1243 1339
intro 1340
mp 1242 255 1341
intro 1342
gen 1343
mp 100 255 1344
intro 1345
dne 1346
intro 1347
gen 1348
gen 1349
mp 157 1238 1350
intro 1351
spec 123 1 255
+ 106 5
= 1354 18
= 421 106
= 420 105
imp 1356 1357
+ 226 17
+ 1359 1
= 1360 8
= 1359 5
imp 1361 1362
all 1363
spec 40 106 255
spec 1364 17 1365
spec 1358 5 1366
+ 420 17
= 1368 1
+ 1 1258
+ 860 5
= 1 1371
= 1371 1
+ 17 120
+ 1374 5
= 1375 1
+ 5 872
spec 1215 1 1216
spec 32 105 1378
+ 17 420
= 1380 25
refl 1213
law 1382
subst 1381 106 872 886 1383
+ 1374 1
+ 17 121
= 1385 1386
= 140 1212
all 1388
spec 23 5 255
spec 1389 105 1390
spec 1387 1 1391
subst 1376 1213 1377 1384 1392
subst 1376 1377 1370 1379 1393
= 1371 13
spec 499 5 500
refl 140
law 1397
subst 1395 139 1258 1396 1398
subst 1373 1275 1370 1394 1399
subst 1372 140 1370 1400 1398
+ 872 5
+ 5 120
+ 1403 17
= 1404 1
+ 1 139
+ 5 860
= 1407 8
refl 1406
law 1409
subst 1408 139 1258 1396 1410
+ 1403 1
+ 5 121
= 1412 1413
spec 22 105 1277
spec 1414 5 1415
subst 1405 1406 1370 1411 1416
= 1368 42
refl 1354
law 1419
subst 1418 106 872 886 1420
subst 1369 1402 1370 1417 1421
subst 1369 1370 140 1401 1422
subst 1369 140 18 255 1423
mp 1355 1367 1424
mp 107 1353 1425
intro 1426
mp 125 255 1427
intro 1428
gen 1429
mp 143 255 1430
intro 1431
dne 1432
intro 1433
gen 1434
gen 1435
gen 1436
mp 148 1352 1437
intro 1438
+ 258 1
= 1440 126
imp 1441 82
all 1442
imp 1443 82
+ 268 1
= 1445 258
imp 1446 82
all 1447
imp 1448 82
* 5 105
+ 1450 334
+ 258 1451
= 1452 126
spec 1447 1451 255
* 17 120
+ 1455 57
+ 268 1456
* 1 105
= 1457 1458
= 1 226
+ 240 17
= 1 1461
refl 432
law 1463
subst 1462 432 120 255 1464
refl 120
law 1466
subst 1460 120 432 1465 1467
* 1461 5
+ 1455 1469
+ 268 1470
* 1461 1
= 1471 1472
= 1 420
refl 106
law 1475
subst 1474 106 17 255 1476
subst 401 17 106 1477 403
= 1471 1
* 1 226
* 105 226
+ 1450 1481
+ 1480 1482
+ 57 1483
* 432 106
* 1461 420
= 1 1486
= 1486 1
+ 5 226
* 1489 872
+ 17 240
* 1491 1403
= 1492 1
+ 57 1450
+ 1480 1481
+ 1494 1495
+ 343 1455
* 5 240
* 120 240
+ 1498 1499
+ 1497 1500
= 1501 1
+ 1450 1495
+ 57 1503
+ 1455 1500
+ 343 1505
+ 343 1
= 1506 1507
+ 1498 1
+ 1455 1509
+ 1455 1
+ 1498 1511
= 1510 1512
+ 1481 8
+ 1481 1
+ 5 1515
= 1514 1516
all 1517
spec 34 1450 255
spec 1518 1480 1519
spec 1513 1481 1520
refl 1504
law 1522
subst 1508 1503 1483 1521 1523
+ 1497 1
+ 343 1511
= 1525 1526
* 17 105
+ 1528 5
+ 1529 1
+ 1528 8
= 1530 1531
all 1532
spec 23 57 255
spec 1533 1450 1534
spec 1527 1495 1535
subst 1502 1504 1484 1524 1536
* 5 872
* 226 872
+ 1538 1539
* 17 1403
* 240 1403
+ 1541 1542
= 1543 1
+ 1494 1539
+ 1497 1542
= 1546 1525
= 1542 1
+ 227 258
+ 291 268
= 1550 1
+ 1480 258
+ 1498 268
= 1553 1509
* 1 240
= 396 1555
spec 59 226 255
spec 1556 105 1557
refl 1552
law 1559
subst 1554 258 1481 1558 1560
+ 1 268
= 1550 1562
spec 1556 1 1557
refl 1549
law 1565
subst 1563 227 1480 1564 1566
subst 1551 1552 1495 1561 1567
* 240 8
+ 291 396
= 1569 1570
spec 742 1 743
spec 1571 105 1572
subst 1548 1549 1495 1568 1573
refl 1545
law 1575
subst 1547 1539 1495 1574 1576
+ 1 1542
= 1543 1578
= 1541 1
+ 52 1450
+ 62 1455
+ 1 1455
= 1582 1583
= 63 349
spec 59 5 255
spec 1585 1 1586
refl 1581
law 1588
subst 1584 52 57 1587 1589
* 105 8
+ 128 200
= 1591 1592
all 1593
spec 67 5 255
spec 1594 1 1595
spec 65 105 1596
subst 1580 1581 1494 1590 1597
refl 1540
law 1599
subst 1579 1538 1494 1598 1600
subst 1544 1545 1496 1577 1601
* 1491 1
+ 63 396
= 1603 1604
* 139 1
+ 200 52
= 1606 1607
all 1608
spec 73 5 255
spec 1609 226 1610
spec 1605 872 1611
subst 1493 1540 1496 1602 1612
subst 1493 1496 1484 1537 1613
* 1489 106
* 1491 420
= 1616 1603
refl 1615
law 1618
subst 1617 106 872 886 1619
* 1 420
= 1486 1621
+ 1 240
= 632 1623
spec 15 226 255
spec 1624 5 1625
refl 1485
law 1627
subst 1622 432 1489 1626 1628
subst 1488 1615 1490 1620 1629
subst 1488 1490 1484 1614 1630
subst 1487 1485 1484 1631 1628
+ 1480 1450
+ 57 1633
+ 1481 1634
+ 1498 1455
+ 343 1636
+ 1499 1637
= 1638 1
+ 1481 1633
+ 57 1640
+ 1499 1636
+ 343 1642
= 1643 1507
= 1642 1
+ 1481 1450
+ 1480 1646
+ 1499 1455
+ 1498 1648
= 1649 1509
+ 1499 1
+ 1 1499
= 1651 1652
spec 15 1481 255
spec 1653 1450 1654
refl 1647
law 1656
subst 1650 1646 1482 1655 1657
+ 1499 1509
+ 1498 1651
= 1659 1660
* 226 611
+ 1662 8
+ 1662 1
+ 5 1664
= 1663 1665
all 1666
spec 34 1481 255
spec 1667 1480 1668
spec 1661 1450 1669
subst 1645 1647 1483 1658 1670
refl 1641
law 1672
subst 1644 1640 1483 1671 1673
+ 1499 1507
+ 343 1651
= 1675 1676
spec 1667 57 1668
spec 1677 1633 1678
subst 1639 1641 1484 1674 1679
* 432 1
+ 1450 1681
+ 1481 1682
+ 1499 1470
= 1684 1651
= 1470 1
+ 57 1480
+ 1450 1687
+ 343 1498
+ 1455 1689
= 1690 1
+ 1450 1480
+ 57 1692
+ 1455 1498
+ 343 1694
= 1695 1507
= 1511 1583
spec 15 1450 255
spec 1697 1480 1698
refl 1693
law 1700
subst 1696 1692 1633 1699 1701
+ 1455 1507
= 1703 1526
spec 1518 57 1519
spec 1704 1480 1705
subst 1691 1693 1634 1702 1706
= 1470 1511
= 1469 1
* 1489 1
* 1491 5
= 1711 1
+ 52 227
+ 62 291
= 1714 1
+ 57 227
+ 343 291
= 1717 1507
refl 1716
law 1719
subst 1718 227 1480 1564 1720
= 1714 709
refl 1713
law 1723
subst 1722 52 57 1587 1724
subst 1715 1716 1687 1721 1725
spec 1605 1 1611
subst 1712 1713 1687 1726 1727
= 1469 57
refl 1681
law 1730
subst 1729 432 1489 1626 1731
subst 1709 1710 1687 1728 1732
refl 1682
law 1734
subst 1708 1681 1687 1733 1735
subst 1686 1688 1634 1707 1736
refl 1683
law 1738
subst 1685 1682 1634 1737 1739
+ 1 1470
= 1471 1741
+ 258 1682
refl 1743
law 1744
subst 1742 258 1481 1558 1745
subst 1479 1683 1635 1740 1746
subst 1479 1635 1484 1680 1747
subst 1479 1484 1485 1632 1748
subst 1473 106 17 1478 1749
subst 1459 432 120 1468 1750
mp 1453 1454 1751
intro 1752
mp 1449 255 1753
intro 1754
gen 1755
mp 109 255 1756
intro 1757
dne 1758
mp 1444 255 1759
intro 1760
gen 1761
mp 124 255 1762
intro 1763
dne 1764
intro 1765
intro 1766
gen 1767
gen 1768
gen 1769
gen 1770
mp 138 1439 1771
intro 1772
= 121 17
imp 1774 82
all 1775
imp 1776 82
= 438 105
imp 1778 82
all 1779
imp 1780 82
+ 120 8
= 1782 17
spec 1779 8 255
+ 226 18
= 1785 1
= 1785 13
= 1 120
= 1 1359
refl 420
law 1790
subst 1789 420 105 255 1791
refl 105
law 1793
subst 1788 105 420 1792 1794
+ 1 1403
+ 1359 5
= 1 1797
= 1797 1
+ 17 226
+ 1800 5
= 1801 1
+ 5 498
spec 32 120 1378
+ 17 432
= 1805 25
+ 1 226
= 438 1807
spec 15 120 255
spec 1808 1 1809
refl 1413
law 1811
subst 1806 121 498 1810 1812
+ 1800 1
+ 17 438
= 1814 1815
spec 1389 120 1390
spec 1816 1 1817
subst 1802 1413 1803 1813 1818
subst 1802 1803 1796 1804 1819
= 1797 13
spec 1808 5 1809
refl 421
law 1823
subst 1821 420 1403 1822 1824
subst 1799 1412 1796 1820 1825
subst 1798 421 1796 1826 1824
+ 120 13
+ 5 17
+ 226 1829
= 1830 1
+ 1 420
+ 5 1359
= 1833 8
refl 1832
law 1835
subst 1834 420 1403 1822 1836
+ 240 8
+ 5 632
= 1838 1839
all 1840
spec 34 120 255
spec 1841 1 1842
spec 895 5 1843
subst 1831 1832 1796 1837 1844
= 1785 438
refl 1782
law 1847
subst 1846 8 13 1174 1848
subst 1786 1828 1796 1845 1849
subst 1786 1796 421 1827 1850
subst 1787 420 105 1795 1851
subst 1786 106 17 1478 1852
mp 1783 1784 1853
intro 1854
mp 1781 255 1855
intro 1856
gen 1857
mp 109 255 1858
intro 1859
dne 1860
mp 1777 255 1861
intro 1862
gen 1863
mp 109 255 1864
intro 1865
dne 1866
intro 1867
intro 1868
gen 1869
gen 1870
gen 1871
mp 119 1773 1872
intro 1873
= 911 1
spec 99 0 255
= 994 1
subst 1877 5 1 255 1160
mp 1875 1876 1878
intro 1879
intro 1880
gen 1881
gen 1882
mp 104 1874 1883
intro 1884
spec 93 1 255
spec 3 1 255
mp 3 1886 1887
intro 1888
gen 1889
mp 96 1885 1890
intro 1891
= 909 1
spec 88 0 255
mp 1893 1894 915
intro 1895
gen 1896
mp 91 1892 1897
intro 1898
* 1 0
= 1900 0
spec 83 0 255
mul0 1
law 1903
mp 1901 1902 1904
intro 1905
gen 1906
mp 86 1899 1907
intro 1908
* 62 166
* 5 166
* 17 1911
= 1910 1912
imp 77 1913
all 1914
* 52 0
* 5 1900
= 1916 1917
ind 77
* 62 0
= 1920 1
= 0 1
* 5 0
* 17 0
= 1924 63
= 1 1923
refl 1900
law 1927
subst 1926 1900 0 1904 1928
refl 1923
law 1930
subst 1925 0 1900 1929 1931
= 1 1924
mul0 5
law 1934
subst 1933 1923 0 1935 1931
subst 1922 1923 1917 1932 1936
mul0 52
law 1938
subst 1921 0 1917 1937 1939
mp 1918 1919 1940
* 335 6
= 1942 1
+ 75 62
* 335 5
+ 1945 335
= 1946 1
+ 76 62
* 105 62
+ 1949 335
= 1950 1
+ 52 5
* 17 1952
+ 62 17
* 105 1954
= 1955 200
* 17 6
= 1 1957
mulS 5 1
law 1959
refl 1911
law 1961
subst 1958 1911 1952 1960 1962
refl 1953
law 1964
subst 1956 1952 1911 1963 1965
= 1 1955
+ 62 1
* 105 1968
+ 1949 200
= 1969 1970
* 120 8
+ 347 334
= 1972 1973
all 1974
spec 67 17 255
spec 1975 52 1976
spec 1971 5 1977
subst 1967 1953 1948 1978 1965
subst 1951 1953 1912 1966 1979
+ 1 335
= 1946 1981
refl 1944
law 1983
subst 1982 75 76 255 1984
subst 1947 1948 1912 1980 1985
mulS 62 1
law 1987
subst 1943 1944 1912 1986 1988
intro 1989
gen 1990
mp 1915 1941 1991
gen 1992
gen 1993
mp 80 1909 1994
intro 1995
* 385 5
= 1997 1
* 1 18
* 5 385
= 2000 1
+ 349 57
+ 1450 343
= 2003 1
+ 63 57
+ 128 343
+ 128 1
= 2006 2007
spec 59 1 255
spec 58 5 2009
refl 2005
law 2011
subst 2008 57 52 2010 2012
+ 1 343
= 2003 2014
spec 58 17 2009
refl 2002
law 2017
subst 2015 349 63 2016 2018
subst 2004 2005 70 2013 2019
* 5 106
+ 1450 52
= 2021 2022
spec 67 1 255
spec 66 17 2024
spec 2023 5 2025
subst 2001 2002 70 2020 2026
* 385 1
* 1 385
= 2028 2029
spec 59 18 255
spec 2030 1 2031
subst 1998 1999 70 2027 2032
gen 2033
gen 2034
gen 2035
mp 74 1996 2036
intro 2037
* 17 1140
* 17 166
+ 62 2040
= 2039 2041
imp 65 2042
all 2043
* 5 909
+ 52 1923
= 2045 2046
ind 65
* 17 911
= 2049 1
= 62 1
+ 52 0
+ 62 0
= 2053 1968
refl 2052
law 2055
subst 2054 0 1923 1936 2056
= 1 2053
add0 52
law 2059
subst 2058 2052 52 2060 2056
subst 2051 2052 2046 2057 2061
= 2049 63
refl 2045
law 2064
subst 2063 909 1 915 2065
subst 2050 52 2046 2062 2066
mp 2047 2048 2067
* 105 1154
= 2069 1
* 17 9
s 18
* 105 2072
= 2073 1
+ 61 17
* 105 18
+ 2076 105
= 2077 1
+ 64 17
+ 335 128
+ 2080 105
= 2081 1
+ 63 17
+ 62 2083
+ 128 105
+ 335 2085
+ 335 1
= 2086 2087
* 105 6
= 1 2089
mulS 17 1
law 2091
refl 2040
law 2093
subst 2090 2040 2083 2092 2094
refl 2084
law 2096
subst 2088 2083 2040 2095 2097
+ 2080 1
+ 335 2007
= 2099 2100
* 120 105
+ 2102 5
+ 2103 1
+ 2102 8
= 2104 2105
all 2106
spec 23 62 255
spec 2107 63 2108
spec 2101 17 2109
subst 2082 2084 2041 2098 2110
= 2077 872
refl 2075
law 2113
subst 2112 61 64 255 2114
subst 2078 2079 2041 2111 2115
mulS 17 8
law 2117
subst 2074 2075 2041 2116 2118
= 2069 200
addS 5 1
law 2121
refl 2039
law 2123
subst 2120 1140 9 2122 2124
subst 2070 2071 2041 2119 2125
intro 2126
gen 2127
mp 2044 2068 2128
gen 2129
gen 2130
mp 68 2038 2131
intro 2132
* 166 5
= 1911 2134
imp 58 2135
all 2136
= 1900 48
ind 58
= 1923 1
* 0 5
= 1 2141
spec 49 1 255
refl 48
law 2144
subst 2142 48 0 2143 2145
subst 2140 0 48 2146 1904
mp 2138 2139 2147
= 1957 1
= 1954 1
+ 57 5
* 6 17
= 1 2152
spec 55 1 255
spec 54 5 2154
refl 2134
law 2156
subst 2153 2134 2151 2155 2157
= 1954 42
refl 1952
law 2160
subst 2159 52 57 255 2161
subst 2150 2151 2134 2158 2162
subst 2149 1952 2134 2163 1960
intro 2164
gen 2165
mp 2137 2148 2166
gen 2167
mp 60 2133 2168
intro 2169
* 6 166
+ 1911 166
= 2171 2172
imp 54 2173
all 2174
* 166 0
+ 1900 0
= 2176 2177
ind 54
* 6 0
= 2180 1
+ 1923 0
= 1 2182
add0 1900
law 2184
refl 2177
law 2186
subst 2183 2177 1900 2185 2187
subst 1922 1900 2177 2188 1929
mul0 166
law 2190
subst 2181 0 2177 2189 2191
mp 2178 2179 2192
* 149 6
= 2194 1
+ 51 6
* 149 5
+ 2197 149
= 2198 1
+ 53 6
+ 62 5
+ 2201 149
= 2202 1
+ 53 5
s 2204
+ 2201 17
s 2206
= 2207 1
+ 1952 1
s 2209
+ 1954 5
s 2211
= 2212 1
+ 1952 166
+ 1954 6
= 2215 1142
refl 2214
law 2217
subst 2216 1952 1911 1963 2218
= 1 2215
addS 1952 1
law 2221
subst 2220 2214 2210 2222 2218
subst 2213 2214 2172 2219 2223
= 2207 166
+ 2201 1
+ 1968 5
= 2226 2227
+ 335 5
+ 2229 1
+ 2087 5
= 2230 2231
all 2232
spec 29 52 255
spec 2233 1 2234
spec 2228 5 2235
refl 2205
law 2237
subst 2225 2204 2209 2236 2238
subst 2208 2210 2172 2224 2239
addS 53 5
law 2241
subst 2203 2205 2172 2240 2242
= 2198 1146
refl 2196
law 2245
subst 2244 51 53 255 2246
subst 2199 2200 2172 2243 2247
mulS 6 1
law 2249
subst 2195 2196 2172 2248 2250
intro 2251
gen 2252
mp 2175 2193 2253
gen 2254
mp 56 2170 2255
intro 2256
* 0 166
= 2258 0
imp 49 2259
all 2260
* 0 0
= 2262 0
ind 49
mul0 0
law 2265
mp 2263 2264 2266
* 0 6
= 2268 1
+ 48 0
+ 2141 0
= 2271 1
add0 48
law 2273
subst 2272 48 0 255 2274
mulS 0 1
law 2276
subst 2269 2270 0 2275 2277
intro 2278
gen 2279
mp 2261 2267 2280
mp 50 2257 2281
intro 2282
= 106 25
= 105 17
imp 2284 2285
= 121 8
= 120 5
imp 2287 2288
all 2289
spec 40 17 255
spec 2290 5 2291
spec 2286 1 2292
= 139 1
= 1258 1
spec 14 5 904
subst 2295 13 8 2296 255
subst 2294 42 8 2297 1301
mp 36 2293 2298
intro 2299
gen 2300
gen 2301
gen 2302
mp 47 2283 2303
intro 2304
+ 17 166
= 2306 1140
imp 2307 37
imp 38 2308
all 2309
= 911 909
imp 2311 97
ind 38
subst 1877 909 1 915 255
subst 832 911 1 2314 1163
intro 2315
mp 2312 2313 2316
= 1253 9
inj 25 8
law 2319
+ 105 6
= 2321 1
subst 2322 1140 9 2122 255
= 1 2321
addS 17 1
law 2325
refl 2306
law 2327
subst 2324 2306 1253 2326 2328
subst 1256 2306 9 2323 2329
mp 2318 2320 2330
mp 36 255 2331
intro 2332
intro 2333
gen 2334
mp 2310 2317 2335
gen 2336
gen 2337
mp 41 2305 2338
intro 2339
+ 105 18
= 2341 1
+ 385 5
= 2343 1
+ 1829 1
+ 488 1
+ 17 106
= 2346 2347
spec 1389 17 1390
spec 2348 1 2349
= 2343 13
spec 1269 5 1270
refl 19
law 2353
subst 2351 18 1829 2352 2354
subst 2344 2345 31 2350 2355
= 1 2343
+ 385 1
+ 105 25
= 2358 2359
= 421 1782
all 2361
spec 23 17 255
spec 2362 5 2363
spec 2360 1 2364
subst 2357 19 20 2365 2354
subst 2342 19 31 2356 2366
gen 2367
gen 2368
gen 2369
mp 35 2340 2370
intro 2371
+ 17 13
+ 139 17
= 1 2374
spec 2362 1 2363
spec 1388 5 2376
refl 26
law 2378
subst 2375 26 2373 2377 2379
= 2341 106
refl 20
law 2382
subst 2381 8 13 1174 2383
subst 2342 2373 26 2380 2384
subst 2344 20 26 2385 2365
gen 2386
gen 2387
gen 2388
mp 30 2372 2389
intro 2390
+ 18 166
+ 17 1140
= 2392 2393
imp 21 2394
all 2395
+ 8 0
+ 5 909
= 2397 2398
ind 21
+ 18 0
= 2401 1
= 18 25
= 1 911
refl 909
law 2405
subst 2404 909 1 915 2406
refl 8
law 2408
subst 2403 1 909 2407 2409
add0 8
law 2411
subst 2402 8 2398 2410 2412
mp 2399 2400 2413
+ 385 6
= 2415 1
s 19
s 2343
= 2418 1
s 20
s 2341
= 2421 1
+ 17 9
+ 105 2072
= 2424 106
= 1 1154
subst 2426 1140 9 2122 1222
refl 2423
law 2428
subst 2425 9 1140 2427 2429
= 1 2424
addS 17 8
law 2432
subst 2431 2423 2420 2433 2429
subst 2422 2423 2393 2430 2434
= 2418 166
refl 2417
law 2437
subst 2436 19 20 255 2438
subst 2419 2420 2393 2435 2439
addS 18 1
law 2441
subst 2416 2417 2393 2440 2442
intro 2443
gen 2444
mp 2396 2414 2445
gen 2446
gen 2447
mp 24 2391 2448
intro 2449
+ 166 5
= 1140 2451
imp 14 2452
all 2453
= 909 2
ind 14
= 1 422
refl 2
law 2458
subst 2457 2 1 1887 2459
subst 1875 1 2 2460 915
mp 2455 2456 2461
= 2072 1
s 13
+ 6 17
= 1 2465
spec 11 1 255
spec 10 5 2467
refl 2451
law 2469
subst 2466 2451 2464 2468 2470
= 2072 166
refl 9
law 2473
subst 2472 8 13 255 2474
subst 2463 2464 2451 2471 2475
subst 1155 9 2451 2476 2122
intro 2477
gen 2478
mp 2454 2462 2479
gen 2480
mp 16 2450 2481
intro 2482
+ 6 166
s 1140
= 2484 2485
imp 10 2486
all 2487
+ 166 0
= 2489 910
ind 10
+ 6 0
= 2492 1
subst 1104 1 909 2407 1129
add0 166
law 2495
subst 2493 166 910 2494 2496
mp 2490 2491 2497
+ 149 6
= 2499 1
s 7
s 1156
= 2502 1
s 9
s 2072
= 2505 166
refl 2504
law 2507
subst 2506 9 1140 2427 2508
= 2502 166
refl 2501
law 2511
subst 2510 7 9 255 2512
subst 2503 2504 2485 2509 2513
addS 6 1
law 2515
subst 2500 2501 2485 2514 2516
intro 2517
gen 2518
mp 2488 2498 2519
gen 2520
mp 12 2483 2521
intro 2522
+ 0 166
= 2524 166
imp 3 2525
all 2526
+ 0 0
= 2528 0
ind 3
add0 0
law 2531
mp 2529 2530 2532
+ 0 6
= 2534 1
s 2
s 422
= 2537 166
refl 2536
law 2539
subst 2538 2 1 255 2540
addS 0 1
law 2542
subst 2535 2536 166 2541 2543
intro 2544
gen 2545
mp 2527 2533 2546
mp 4 2523 2547"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → (((n2 * n4) = ((n1 * n3) + n0)) → ((((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False)))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → (((n2 * n4) = ((n1 * n3) + n0)) → ((∃ n5 : Nat, ((n0 * n5) = n1)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n0))))))))))))))) :=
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
