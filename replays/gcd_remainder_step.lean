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
  peanis_table% "v n3
z
= 0 1
v n1
v n2
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n4
= 9 10
bot
imp 11 12
all 13
imp 14 12
s 4
+ 16 8
= 17 10
imp 18 12
all 19
imp 20 12
* 10 8
+ 22 4
= 23 0
imp 24 12
all 25
imp 26 12
imp 27 12
imp 21 28
imp 29 12
imp 15 30
imp 31 12
imp 6 32
imp 33 12
* 3 8
= 35 4
imp 36 12
all 37
imp 38 12
= 35 10
imp 40 12
all 41
imp 42 12
= 35 0
imp 44 12
all 45
imp 46 12
v n5
= 35 48
imp 49 12
all 50
imp 51 12
imp 52 39
imp 47 53
all 54
imp 55 12
imp 43 56
imp 57 12
imp 58 12
imp 39 59
imp 60 12
imp 43 39
imp 52 62
all 63
imp 64 12
imp 47 65
imp 66 12
imp 67 12
imp 43 68
imp 69 12
imp 61 70
imp 34 71
all 72
all 73
all 74
all 75"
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
+ 120 17
+ 126 1
+ 105 5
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
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
+ 128 1
= 152 18
imp 153 82
all 154
imp 155 82
imp 156 110
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 82
all 164
imp 165 82
imp 101 166
all 167
all 168
= 7 5
imp 170 82
all 171
imp 172 82
imp 173 82
all 174
= 162 5
imp 176 82
all 177
imp 178 82
imp 97 82
imp 179 180
all 181
all 182
= 1 0
imp 184 82
s 1
= 5 186
imp 187 82
all 188
imp 189 82
imp 185 190
all 191
imp 101 82
= 8 17
imp 194 82
all 195
imp 196 82
imp 193 197
all 198
all 199
imp 180 179
imp 101 201
all 202
all 203
imp 197 97
imp 101 205
all 206
all 207
= 52 105
imp 209 82
all 210
imp 211 82
= 52 17
imp 213 82
all 214
imp 215 82
= 52 120
imp 217 82
all 218
imp 219 82
imp 212 216
imp 220 221
all 222
imp 223 82
imp 216 224
imp 225 82
imp 226 82
imp 212 227
imp 228 82
imp 220 216
imp 212 230
all 231
imp 232 82
imp 212 233
imp 234 82
imp 235 82
imp 216 236
imp 237 82
imp 229 238
all 239
all 240
all 241
= 8 0
imp 243 82
all 244
imp 245 82
imp 246 184
all 247
* 105 1
= 249 17
imp 250 82
all 251
imp 252 82
= 249 18
imp 254 82
all 255
imp 256 82
= 249 5
imp 258 82
all 259
imp 260 82
imp 257 261
imp 253 262
all 263
all 264
all 265
imp 257 253
imp 261 267
all 268
all 269
all 270
+ 17 141
+ 0 249
= 272 273
imp 274 82
all 275
imp 276 82
imp 277 82
all 278
imp 279 82
= 63 5
imp 281 82
all 282
imp 283 82
imp 280 284
all 285
all 286
v n5
* 288 5
+ 120 289
* 288 1
+ 105 291
= 290 292
imp 293 82
all 294
imp 295 82
imp 296 82
all 297
imp 298 82
+ 105 289
+ 17 291
= 300 301
imp 302 82
all 303
imp 304 82
imp 305 82
all 306
imp 307 82
= 290 301
imp 309 82
all 310
imp 311 82
imp 312 82
all 313
imp 314 82
imp 308 315
imp 299 316
all 317
all 318
all 319
all 320
* 120 5
+ 105 322
* 120 1
+ 17 324
= 323 325
imp 326 82
all 327
imp 328 82
imp 329 82
all 330
imp 331 82
+ 17 322
+ 105 324
= 333 334
imp 335 82
all 336
imp 337 82
imp 338 82
all 339
imp 340 82
imp 332 341
all 342
all 343
all 344
= 324 105
imp 346 82
all 347
imp 348 82
imp 332 308
imp 349 350
all 351
all 352
all 353
all 354
imp 284 280
all 356
all 357
= 52 288
imp 359 82
all 360
imp 361 82
imp 362 216
imp 220 363
all 364
imp 365 82
imp 220 366
imp 367 82
imp 368 82
imp 212 369
imp 370 82
imp 212 363
all 372
imp 373 82
imp 220 374
imp 375 82
imp 376 82
imp 216 377
imp 378 82
imp 371 379
imp 299 380
all 381
all 382
all 383
all 384
s 0
+ 386 1
= 387 5
imp 388 82
all 389
imp 390 82
imp 391 190
all 392
= 387 6
imp 394 82
all 395
imp 396 82
all 397
s 105
= 7 399
imp 400 82
all 401
imp 402 82
* 399 1
+ 404 5
= 405 17
imp 406 82
all 407
imp 408 82
imp 409 82
imp 403 410
imp 411 82
imp 412 82
all 413
imp 414 82
all 415
all 416
= 7 105
imp 418 82
all 419
imp 420 82
+ 62 1
= 422 105
imp 423 82
imp 421 424
imp 425 82
imp 426 82
all 427
imp 428 82
imp 429 82
all 430
imp 431 82
imp 391 432
all 433
all 434
= 17 0
= 5 0
imp 436 437
= 387 105
imp 439 82
all 440
imp 441 82
= 7 120
imp 443 82
all 444
imp 445 82
* 105 17
+ 447 1
= 448 120
imp 449 82
imp 446 450
imp 451 82
imp 452 82
all 453
imp 454 82
imp 442 455
imp 456 82
imp 438 457
imp 458 82
imp 426 459
all 460
all 461
all 462
all 463
imp 437 184
= 387 17
imp 466 82
all 467
imp 468 82
imp 469 429
imp 470 82
imp 465 471
imp 472 82
imp 473 82
all 474
imp 475 82
all 476
all 477
= 7 17
imp 479 82
all 480
imp 481 82
imp 193 482
all 483
all 484
s 120
+ 486 1
s 288
= 487 488
imp 489 82
all 490
imp 491 82
* 486 5
+ 493 105
= 494 288
* 486 1
+ 496 17
= 497 288
imp 498 197
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 399 1
= 508 288
imp 509 82
all 510
imp 511 82
* 120 105
+ 513 17
= 514 288
imp 515 82
imp 512 516
imp 517 82
= 7 288
imp 519 82
all 520
imp 521 82
+ 322 1
= 523 288
imp 524 82
imp 522 525
imp 526 82
= 105 5
= 17 1
imp 529 82
imp 528 530
imp 531 82
imp 527 532
imp 518 533
all 534
all 535
all 536
all 537
all 538
all 539
= 1 105
imp 436 541
+ 249 5
= 543 120
imp 544 82
all 545
imp 546 82
imp 547 82
imp 421 548
imp 549 82
imp 442 550
imp 551 82
imp 542 552
imp 553 82
imp 554 426
imp 459 555
imp 442 556
all 557
all 558
all 559
all 560
imp 554 423
imp 459 562
all 563
all 564
all 565
all 566
= 1 17
imp 437 568
+ 63 5
= 570 105
imp 571 82
all 572
imp 573 82
imp 574 82
imp 482 575
imp 576 82
imp 469 577
imp 578 82
imp 569 579
imp 580 82
+ 120 249
= 272 582
imp 583 82
all 584
imp 585 82
imp 586 82
all 587
imp 588 82
imp 581 589
all 590
all 591
all 592
v n6
= 52 594
imp 595 82
all 596
imp 597 82
imp 598 216
imp 362 599
all 600
imp 601 82
imp 362 602
imp 603 82
imp 604 82
imp 220 605
imp 606 82
imp 598 363
all 608
imp 609 82
imp 220 610
imp 611 82
imp 612 82
imp 362 613
imp 614 82
imp 607 615
imp 598 221
all 617
imp 618 82
imp 216 619
imp 620 82
imp 621 82
imp 362 622
imp 623 82
imp 212 599
all 625
imp 626 82
imp 362 627
imp 628 82
imp 629 82
imp 216 630
imp 631 82
imp 624 632
all 633
hyp
spec 241 17 635
spec 634 105 636
spec 616 1 637
+ 120 291
= 300 639
imp 640 82
all 641
imp 642 82
imp 643 82
all 644
imp 645 82
* 594 5
+ 120 647
* 594 1
+ 288 649
= 648 650
imp 651 82
all 652
imp 653 82
imp 654 82
all 655
imp 656 82
imp 220 599
all 658
imp 659 82
imp 362 660
imp 661 82
imp 662 82
imp 212 663
imp 664 82
imp 665 607
imp 657 666
v n7
* 668 5
+ 288 669
* 668 1
+ 105 671
= 670 672
imp 673 82
all 674
imp 675 82
imp 676 82
all 677
imp 678 82
= 52 668
imp 680 82
all 681
imp 682 82
imp 683 216
imp 362 684
all 685
imp 686 82
imp 598 687
imp 688 82
imp 689 82
imp 220 690
imp 691 82
imp 212 684
all 693
imp 694 82
imp 598 695
imp 696 82
imp 697 82
imp 216 698
imp 699 82
imp 692 700
imp 679 701
all 702
v n8
* 704 5
+ 120 705
* 704 1
+ 105 707
= 706 708
imp 709 82
all 710
imp 711 82
imp 712 82
all 713
imp 714 82
= 52 704
imp 716 82
all 717
imp 718 82
imp 719 216
imp 220 720
all 721
imp 722 82
imp 683 723
imp 724 82
imp 725 82
imp 212 726
imp 727 82
imp 212 720
all 729
imp 730 82
imp 683 731
imp 732 82
imp 733 82
imp 216 734
imp 735 82
imp 728 736
imp 715 737
all 738
all 739
spec 384 105 635
spec 740 5 741
spec 703 17 742
spec 667 1 743
= 105 0
= 5 17
imp 745 746
= 387 120
imp 748 82
all 749
imp 750 82
= 162 120
imp 752 82
all 753
imp 754 82
+ 324 17
= 756 105
imp 757 82
all 758
imp 759 82
imp 760 82
imp 755 761
imp 762 82
imp 751 763
imp 764 82
imp 747 765
imp 766 82
= 120 0
imp 768 541
= 387 288
imp 770 82
all 771
imp 772 82
+ 291 5
= 774 120
imp 775 82
all 776
imp 777 82
imp 778 82
imp 522 779
imp 780 82
imp 773 781
imp 782 82
imp 769 783
imp 784 82
+ 17 647
= 786 650
imp 787 82
all 788
imp 789 82
imp 790 82
all 791
imp 792 82
imp 785 793
= 1 120
imp 437 795
= 570 288
imp 797 82
all 798
imp 799 82
imp 800 82
imp 482 801
imp 802 82
imp 469 803
imp 804 82
imp 796 805
imp 806 82
+ 594 249
= 272 808
imp 809 82
all 810
imp 811 82
imp 812 82
all 813
imp 814 82
imp 807 815
all 816
spec 592 17 635
spec 817 105 818
spec 794 5 819
mp 767 820 635
mp 646 744 821
mp 379 822 635
mp 371 638 823
intro 824
intro 825
gen 826
gen 827
gen 828
gen 829
intro 830
imp 436 184
+ 141 1
= 833 120
imp 834 82
imp 446 835
imp 836 82
imp 837 82
all 838
imp 839 82
imp 442 840
imp 841 82
imp 832 842
imp 843 82
imp 844 82
all 845
= 422 288
imp 847 82
imp 421 848
imp 849 82
imp 850 82
all 851
imp 852 82
imp 469 853
imp 854 82
imp 465 855
imp 856 82
imp 857 82
all 858
imp 859 82
spec 477 17 635
spec 860 5 861
+ 288 324
= 323 863
imp 864 82
all 865
imp 866 82
imp 867 82
all 868
imp 869 82
spec 868 1 635
+ 5 63
* 17 0
+ 105 873
= 872 874
spec 584 0 635
= 272 1
+ 141 17
= 878 1
* 105 0
+ 120 880
= 1 881
= 881 1
+ 105 0
add0 105
law 885
= 881 121
mul0 17
law 888
refl 874
law 890
subst 887 873 0 889 891
subst 883 884 105 886 892
subst 882 874 105 893 891
= 5 105
imp 436 895
= 162 105
imp 897 82
all 898
imp 899 82
+ 249 17
= 901 120
imp 902 82
all 903
imp 904 82
imp 905 82
imp 900 906
imp 907 82
imp 442 908
imp 909 82
imp 896 910
imp 911 82
imp 745 437
= 140 288
imp 914 82
imp 522 915
imp 916 82
imp 917 82
all 918
imp 919 82
imp 751 920
imp 921 82
imp 913 922
imp 923 82
imp 745 795
+ 324 5
= 926 288
imp 927 82
all 928
imp 929 82
imp 930 82
imp 446 931
imp 932 82
imp 751 933
imp 934 82
imp 925 935
imp 936 82
imp 937 834
imp 924 938
imp 768 437
= 7 594
imp 941 82
all 942
imp 943 82
* 288 17
+ 945 1
= 946 594
imp 947 82
imp 944 948
imp 949 82
imp 950 82
all 951
imp 952 82
imp 773 953
imp 954 82
imp 940 955
imp 956 82
= 1 288
imp 768 958
= 774 594
imp 960 82
all 961
imp 962 82
imp 963 82
imp 522 964
imp 965 82
imp 773 966
imp 967 82
imp 959 968
imp 969 82
imp 970 524
imp 957 971
all 972
= 448 668
imp 974 82
imp 446 975
imp 976 82
imp 977 82
all 978
imp 979 82
imp 442 980
imp 981 82
imp 438 982
imp 983 82
= 1 594
imp 436 985
= 543 668
imp 987 82
all 988
imp 989 82
imp 990 82
imp 421 991
imp 992 82
imp 442 993
imp 994 82
imp 986 995
imp 996 82
= 422 594
imp 997 998
imp 984 999
all 1000
all 1001
spec 566 105 635
spec 1002 17 1003
spec 973 1 1004
spec 939 5 1005
mp 844 1006 635
mp 912 1007 635
subst 879 105 874 894 1008
* 1 17
+ 1010 5
= 1 878
= 878 42
* 1 105
= 249 1014
spec 59 17 635
spec 1015 1 1016
refl 570
law 1018
subst 1013 63 1010 1017 1019
subst 1012 570 1011 1020 1019
+ 5 1010
= 25 42
spec 15 5 635
spec 1023 1010 1024
= 272 25
refl 872
law 1027
subst 1026 63 1010 1017 1028
subst 877 1022 1011 1025 1029
subst 877 1011 570 1021 1030
subst 877 570 874 1009 1031
mp 875 876 1032
intro 1033
mp 586 871 1034
intro 1035
mp 870 635 1036
intro 1037
gen 1038
mp 846 862 1039
intro 1040
dne 1041
intro 1042
gen 1043
gen 1044
gen 1045
mp 593 831 1046
intro 1047
imp 436 82
imp 745 436
+ 513 1
= 1051 288
imp 1052 82
imp 522 1053
imp 1054 82
imp 1055 82
all 1056
imp 1057 82
imp 751 1058
imp 1059 82
imp 1050 1060
imp 1061 82
imp 937 452
imp 1062 1063
imp 751 1064
imp 970 527
imp 957 1066
imp 773 1067
all 1068
imp 998 82
imp 421 1070
imp 1071 82
imp 997 1072
imp 984 1073
imp 442 1074
all 1075
all 1076
spec 560 105 635
spec 1077 17 1078
spec 1069 5 1079
spec 1065 1 1080
= 0 17
imp 1082 82
= 2 105
imp 1084 82
all 1085
imp 1086 82
= 0 1
imp 1088 82
imp 1089 391
imp 95 1090
spec 203 0 635
spec 1091 17 1092
spec 95 17 635
mp 1087 1093 1094
refl 0
law 1096
subst 184 0 17 635 1097
mp 436 635 1098
intro 1099
mp 1083 1095 1100
mp 442 1081 1101
mp 459 1102 635
mp 554 1103 635
mp 423 635 635
intro 1105
intro 1106
mp 425 1104 1107
intro 1108
dne 1109
mp 423 635 1110
intro 1111
+ 447 5
= 1113 1
mp 542 635 635
intro 1115
intro 1116
mp 553 635 1117
intro 1118
dne 1119
mp 436 1120 635
spec 3 1 635
= 1113 13
= 447 1
* 0 5
spec 49 5 635
= 447 1010
refl 62
law 1128
subst 1127 17 0 635 1129
subst 1124 1125 0 1126 1130
refl 422
law 1132
subst 1123 62 0 1131 1133
subst 1114 2 1 1122 1134
subst 1114 1 105 1121 1135
mp 423 635 1136
intro 1137
mp 1049 1112 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
gen 1146
mp 567 1048 1147
intro 1148
mp 456 635 635
intro 1150
intro 1151
mp 458 635 1152
intro 1153
dne 1154
mp 442 1155 635
= 1113 120
imp 1157 82
imp 755 1158
imp 1159 82
= 756 288
imp 1161 82
all 1162
imp 1163 82
imp 1164 82
imp 755 1165
imp 1166 82
imp 512 1162
imp 1168 82
* 288 120
+ 1170 1
= 1171 594
imp 1172 82
imp 944 1173
imp 1174 82
= 105 1
imp 746 82
imp 1176 1177
= 162 288
imp 1179 82
all 1180
imp 1181 82
+ 513 5
= 1183 288
imp 1184 82
imp 1182 1185
imp 1186 82
= 508 594
imp 1188 82
all 1189
imp 1190 82
+ 1170 17
= 1192 594
imp 1193 82
imp 1191 1194
imp 1195 82
+ 289 1
= 1197 594
imp 1198 82
imp 944 1199
imp 1200 82
= 120 5
imp 1202 530
imp 1203 82
imp 1201 1204
imp 1196 1205
= 487 668
imp 1207 82
all 1208
imp 1209 82
* 594 288
+ 1211 105
= 1212 668
imp 1213 82
imp 1210 1214
imp 1215 82
= 7 668
imp 1217 82
all 1218
imp 1219 82
+ 647 1
= 1221 668
imp 1222 82
imp 1220 1223
imp 1224 82
= 288 5
imp 1176 82
imp 1226 1227
imp 1228 82
imp 1225 1229
imp 1216 1230
all 1231
= 508 704
imp 1233 82
all 1234
imp 1235 82
* 668 594
+ 1237 17
= 1238 704
imp 1239 82
imp 1236 1240
imp 1241 82
= 7 704
imp 1243 82
all 1244
imp 1245 82
+ 669 1
= 1247 704
imp 1248 82
imp 1246 1249
imp 1250 82
= 594 5
imp 1252 530
imp 1253 82
imp 1251 1254
imp 1242 1255
all 1256
all 1257
v n9
= 508 1259
imp 1260 82
all 1261
imp 1262 82
* 704 105
+ 1264 17
= 1265 1259
imp 1266 82
imp 1263 1267
imp 1268 82
= 7 1259
imp 1270 82
all 1271
imp 1272 82
+ 705 1
= 1274 1259
imp 1275 82
imp 1273 1276
imp 1277 82
imp 1278 532
imp 1269 1279
all 1280
all 1281
all 1282
v n10
= 514 1284
imp 1285 82
imp 512 1286
imp 1287 82
= 523 1284
imp 1289 82
imp 522 1290
imp 1291 82
imp 1292 532
imp 1288 1293
all 1294
all 1295
all 1296
all 1297
spec 539 288 635
spec 1298 120 1299
spec 1283 105 1300
spec 1258 5 1301
spec 1232 1 1302
spec 1206 17 1303
mp 1187 1304 635
mp 1169 1305 635
mp 746 635 635
intro 1307
intro 1308
mp 1178 1306 1309
intro 1310
dne 1311
subst 1175 5 17 1312 635
intro 1313
mp 512 635 635
mp 1161 1315 635
intro 1316
mp 1169 1314 1317
mp 518 635 1318
intro 1319
gen 1320
mp 1163 635 1321
intro 1322
dne 1323
intro 1324
mp 1164 635 635
intro 1326
intro 1327
mp 1166 635 1328
intro 1329
dne 1330
mp 1164 1325 1331
intro 1332
mp 755 635 635
intro 1334
intro 1335
mp 1166 635 1336
intro 1337
dne 1338
mp 755 1333 1339
intro 1340
= 5 120
imp 745 1342
imp 751 1167
imp 1344 82
imp 1343 1345
mp 1344 635 635
intro 1347
intro 1348
mp 1346 635 1349
intro 1350
dne 1351
mp 751 1352 635
mp 1167 1341 1353
intro 1354
mp 449 635 635
intro 1356
intro 1357
mp 451 635 1358
intro 1359
dne 1360
mp 449 1355 1361
intro 1362
mp 446 635 635
intro 1364
intro 1365
mp 451 635 1366
intro 1367
dne 1368
mp 446 1363 1369
intro 1370
mp 452 1371 635
mp 1160 635 1372
intro 1373
gen 1374
mp 454 1156 1375
intro 1376
dne 1377
intro 1378
intro 1379
intro 1380
gen 1381
gen 1382
gen 1383
gen 1384
mp 561 1149 1385
intro 1386
= 288 186
imp 1388 82
all 1389
spec 392 120 635
= 387 399
imp 1392 82
all 1393
imp 1394 82
= 387 486
imp 1396 82
all 1397
imp 1398 82
= 487 5
imp 1400 82
all 1401
imp 1402 82
imp 1403 391
imp 1399 1404
imp 101 391
imp 469 1406
all 1407
spec 118 386 635
spec 1408 161 1409
spec 1405 120 1410
imp 95 397
spec 168 0 635
spec 1412 17 1413
mp 1087 1414 1094
mp 1395 1411 1415
intro 1315
intro 1417
mp 517 635 1418
intro 1419
dne 1420
mp 512 1416 1421
mp 773 1391 1422
= 120 17
imp 528 82
imp 1424 1425
imp 1426 82
= 487 6
imp 1428 82
all 1429
imp 1430 82
* 186 120
+ 1432 105
= 1433 594
imp 1434 82
imp 1431 1435
imp 1436 82
* 186 17
+ 1438 5
= 1439 594
imp 1440 82
imp 166 1441
imp 1442 82
= 106 288
imp 1444 82
all 1445
imp 1446 82
+ 288 1
= 1448 105
imp 1449 82
all 1450
imp 1451 82
+ 594 1
= 1453 5
imp 1454 82
all 1455
imp 1456 82
= 8 594
imp 1458 82
all 1459
imp 1460 82
= 288 1
imp 1461 1462
imp 1457 1463
spec 207 120 635
spec 1464 17 1465
= 508 161
imp 1467 82
all 1468
imp 1469 82
* 6 105
+ 1471 17
= 1472 668
+ 51 120
= 1474 668
= 8 120
imp 1476 82
all 1477
imp 1478 82
imp 1475 1479
imp 1473 1480
imp 1470 1481
= 487 399
imp 1483 82
all 1484
imp 1485 82
* 161 5
+ 1487 105
= 1488 704
* 161 1
+ 1490 288
= 1491 704
imp 1492 197
imp 1489 1493
imp 1486 1494
all 1495
+ 488 1
= 1497 486
imp 1498 82
all 1499
imp 1500 82
* 399 5
+ 1502 120
= 1503 1259
+ 404 17
= 1505 1259
imp 1506 197
imp 1504 1507
imp 1501 1508
all 1509
all 1510
= 494 1284
= 497 1284
imp 1513 197
imp 1512 1514
imp 492 1515
all 1516
all 1517
all 1518
v n11
= 494 1520
= 497 1520
imp 1522 197
imp 1521 1523
imp 492 1524
all 1525
all 1526
all 1527
all 1528
spec 506 594 635
spec 1529 1 1530
spec 1519 5 1531
spec 1511 105 1532
spec 1496 17 1533
spec 1482 120 1534
mp 166 1535 635
mp 1440 1536 635
mp 1434 1537 635
mp 1452 1466 1538
= 1497 161
imp 1540 82
all 1541
imp 1542 82
* 6 288
+ 1544 120
= 1545 668
+ 51 17
= 1547 668
imp 1548 1461
imp 1546 1549
imp 1543 1550
s 594
+ 1552 1
= 1553 399
imp 1554 82
all 1555
imp 1556 82
+ 1487 288
= 1558 704
+ 1490 105
= 1560 704
imp 1561 197
imp 1559 1562
imp 1557 1563
all 1564
s 668
+ 1566 1
= 1567 486
imp 1568 82
all 1569
imp 1570 82
+ 1502 594
= 1572 1259
imp 1573 1507
imp 1571 1574
all 1575
all 1576
spec 1519 105 1531
spec 1577 5 1578
spec 1565 120 1579
spec 1551 17 1580
mp 1431 1581 635
mp 1434 1582 635
mp 1440 1583 635
mp 1447 1539 1584
mp 1424 635 1585
+ 1432 5
= 1433 1587
+ 1 120
= 1589 42
imp 1590 1424
+ 1 288
= 1592 13
imp 1593 1226
all 1594
spec 46 105 635
spec 1595 5 1596
spec 1591 1432 1597
= 1545 1
= 668 1
= 1472 1547
refl 120
law 1602
subst 958 120 17 1585 1603
refl 1439
law 1605
subst 1601 17 120 1604 1606
= 1 1472
subst 1608 1439 594 635 1606
subst 1600 1439 1587 1607 1609
subst 1599 594 1587 1610 635
mp 1588 1598 1611
mp 528 1586 1612
intro 1613
intro 1614
mp 1440 635 635
intro 1616
intro 1617
mp 1442 635 1618
intro 1619
dne 1620
mp 1440 1615 1621
intro 1622
mp 166 635 635
intro 1624
intro 1625
mp 1442 635 1626
intro 1627
dne 1628
mp 166 1623 1629
intro 1630
= 508 5
imp 1632 82
all 1633
imp 1634 82
+ 1014 17
= 1636 668
imp 1637 82
imp 1635 1638
imp 1639 82
subst 1640 288 186 635 635
mp 1443 1631 1641
intro 1642
mp 1434 635 635
intro 1644
intro 1645
mp 1436 635 1646
intro 1647
dne 1648
mp 1434 1643 1649
intro 1650
mp 1431 635 635
intro 1652
intro 1653
mp 1436 635 1654
intro 1655
dne 1656
mp 1431 1651 1657
intro 1658
= 1497 5
imp 1660 82
all 1661
imp 1662 82
* 1 288
+ 1664 120
= 1665 668
imp 1666 82
imp 1663 1667
imp 1668 82
subst 1669 288 186 635 635
mp 1437 1659 1670
mp 1427 635 1671
intro 1672
gen 1673
mp 1390 1423 1674
intro 1675
dne 1676
intro 1677
intro 1678
gen 1679
gen 1680
gen 1681
gen 1682
gen 1683
gen 1684
mp 540 1387 1685
intro 1686
* 488 17
+ 1688 120
s 1689
+ 1690 1
= 1691 1689
imp 1692 82
all 1693
imp 1694 82
spec 174 494 635
* 488 5
+ 1697 105
+ 1698 1
= 1699 1689
imp 1700 82
all 1701
imp 1702 82
= 1691 1698
imp 1704 82
all 1705
imp 1706 82
* 1552 105
+ 1708 288
s 1709
+ 1710 1
* 1552 17
+ 1712 120
= 1711 1713
imp 1714 82
all 1715
imp 1716 82
+ 1713 1
= 1718 5
imp 1719 82
all 1720
imp 1721 82
= 1711 5
imp 1723 82
all 1724
imp 1725 82
imp 1722 1726
imp 1717 1727
* 1566 120
+ 1729 594
s 1730
+ 1731 1
= 1732 17
imp 1733 82
all 1734
imp 1735 82
= 1732 5
imp 1737 82
all 1738
imp 1739 82
imp 101 1740
imp 1736 1741
all 1742
s 494
spec 118 1744 635
spec 1743 497 1745
spec 1728 494 1746
+ 1688 488
+ 1748 1
= 1749 1698
imp 1750 82
all 1751
imp 1752 82
= 1691 1748
imp 1754 82
all 1755
imp 1756 82
+ 1708 1552
= 1711 1758
imp 1759 82
all 1760
imp 1761 82
+ 1758 1
= 1763 5
imp 1764 82
all 1765
imp 1766 82
imp 1767 1726
imp 1762 1768
+ 493 486
spec 1743 1770 1745
spec 1769 497 1771
+ 1688 486
+ 1773 1
= 1774 1748
imp 1775 82
all 1776
imp 1777 82
= 1691 1773
imp 1779 82
all 1780
imp 1781 82
+ 1708 488
= 1711 1783
imp 1784 82
all 1785
imp 1786 82
+ 1783 1
= 1788 5
imp 1789 82
all 1790
imp 1791 82
imp 1792 1726
imp 1787 1793
+ 493 399
spec 1743 1795 1745
spec 1794 1770 1796
= 1744 1795
= 1690 1
imp 1799 1726
spec 103 1744 635
spec 1800 1795 1801
= 1 1773
addS 493 105
law 1804
refl 1795
law 1806
subst 1803 1795 1744 1805 1807
mp 1798 1802 1808
mp 1782 1797 1809
+ 1688 1
= 1811 1688
imp 1812 82
all 1813
imp 1814 82
+ 1708 1
= 1816 1708
imp 1817 82
all 1818
imp 1819 82
+ 1708 5
= 1788 1821
imp 1822 82
all 1823
imp 1824 82
imp 1663 1825
imp 1820 1826
+ 1729 1
= 1828 1729
imp 1829 82
all 1830
imp 1831 82
+ 1729 17
+ 1833 1
+ 1729 5
= 1834 1835
imp 1836 82
all 1837
imp 1838 82
imp 101 1839
imp 1832 1840
all 1841
s 704
* 1843 288
+ 1844 1
= 1845 105
imp 1846 82
all 1847
imp 1848 82
+ 1844 17
+ 1850 1
= 1851 128
imp 1852 82
all 1853
imp 1854 82
imp 101 1855
imp 1849 1856
all 1857
all 1858
spec 137 493 635
spec 1859 493 1860
spec 1842 399 1861
spec 1827 486 1862
spec 90 493 635
mp 1815 1863 1864
mp 492 1865 635
mp 1778 1810 1866
mp 1757 1772 1867
+ 1697 1
= 1869 1698
imp 1870 82
all 1871
imp 1872 82
= 1749 1697
imp 1874 82
all 1875
imp 1876 82
= 1763 1712
imp 1878 82
all 1879
imp 1880 82
+ 1712 1
= 1882 5
imp 1883 82
all 1884
imp 1885 82
imp 1886 1767
imp 1881 1887
+ 1729 1566
+ 1889 1
= 1890 17
imp 1891 82
all 1892
imp 1893 82
= 1890 5
imp 1895 82
all 1896
imp 1897 82
imp 101 1898
imp 1894 1899
all 1900
spec 118 1770 635
spec 1901 496 1902
spec 1888 497 1903
* 488 161
+ 1905 1
= 1906 1697
imp 1907 82
all 1908
imp 1909 82
= 1749 1905
imp 1911 82
all 1912
imp 1913 82
* 1552 399
= 1763 1915
imp 1916 82
all 1917
imp 1918 82
+ 1915 1
= 1920 5
imp 1921 82
all 1922
imp 1923 82
imp 1924 1767
imp 1919 1925
* 486 6
spec 1901 1927 1902
spec 1926 496 1928
= 1770 1927
= 1748 1
imp 1931 1767
spec 103 1770 635
spec 1932 1927 1933
= 1 1905
mulS 486 5
law 1936
refl 1927
law 1938
subst 1935 1927 1770 1937 1939
mp 1930 1934 1940
mp 1914 1929 1941
= 1497 488
imp 1943 82
all 1944
imp 1945 82
= 1553 1552
imp 1947 82
all 1948
imp 1949 82
* 1552 5
= 1920 1951
imp 1952 82
all 1953
imp 1954 82
imp 1635 1955
imp 1950 1956
= 1567 1566
imp 1958 82
all 1959
imp 1960 82
* 1566 17
+ 1962 1
* 1566 5
= 1963 1964
imp 1965 82
all 1966
imp 1967 82
imp 101 1968
imp 1961 1969
all 1970
+ 1843 1
= 1972 105
imp 1973 82
all 1974
imp 1975 82
* 1843 17
+ 1977 1
= 1978 141
imp 1979 82
all 1980
imp 1981 82
imp 101 1982
imp 1976 1983
all 1984
all 1985
spec 150 486 635
spec 1986 486 1987
spec 1971 6 1988
spec 1957 1 1989
spec 90 486 635
mp 1946 1990 1991
mp 179 1992 635
mp 1910 1942 1993
mp 1877 1904 1994
= 497 497
spec 1871 17 635
refl 497
law 1998
mp 1996 1997 1999
intro 2000
mp 1873 1995 2001
mp 1753 1868 2002
mp 1707 1747 2003
= 497 494
= 1698 1
imp 2006 1722
spec 103 497 635
spec 2007 494 2008
= 1 1689
refl 494
law 2011
subst 2010 494 288 635 2012
subst 2006 288 494 2013 635
mp 2005 2009 2014
mp 1703 2004 2015
mp 1695 1696 2016
intro 2017
imp 197 82
spec 484 1 635
spec 483 5 2020
mp 2019 2021 635
mp 179 2018 2022
intro 2023
dne 2024
intro 2025
intro 2026
intro 2027
gen 2028
gen 2029
gen 2030
gen 2031
gen 2032
gen 2033
mp 507 1687 2034
intro 2035
= 1 5
imp 2037 82
spec 203 1 635
spec 202 5 2039
imp 114 82
= 8 105
imp 2042 82
all 2043
imp 2044 82
imp 2041 2045
spec 199 5 635
spec 2046 1 2047
mp 193 2048 635
mp 197 2040 2049
imp 529 114
spec 103 5 635
spec 2051 1 2052
refl 1
law 2054
subst 2037 1 5 635 2055
mp 97 2053 2056
mp 101 635 2057
intro 2058
mp 2038 2050 2059
intro 2060
gen 2061
gen 2062
mp 485 2036 2063
intro 2064
= 422 120
imp 2066 82
imp 421 2067
imp 2068 82
imp 2069 82
all 2070
imp 2071 82
imp 2072 82
all 2073
imp 2074 82
imp 391 2075
spec 434 5 635
spec 2076 1 2077
spec 1091 1 1092
spec 95 1 635
mp 95 2079 2080
subst 184 0 1 635 1097
mp 184 635 2082
intro 2083
mp 1089 2081 2084
mp 391 2078 2085
imp 846 82
imp 745 184
imp 527 82
all 2089
imp 2090 82
imp 751 2091
imp 2092 82
imp 2088 2093
imp 2094 82
imp 2095 82
all 2096
imp 2097 82
spec 2096 5 635
imp 452 1062
imp 527 957
all 2101
imp 1072 984
all 2103
all 2104
spec 463 105 635
spec 2105 17 2106
spec 2102 5 2107
spec 2100 1 2108
mp 426 2109 635
mp 459 2099 2110
intro 2111
mp 2098 635 2112
intro 2113
gen 2114
mp 428 635 2115
intro 2116
dne 2117
mp 2087 635 2118
intro 2119
gen 2120
mp 431 2086 2121
intro 2122
dne 2123
mp 476 635 2124
intro 2125
= 0 0
imp 184 2127
* 5 0
+ 2129 1
= 2130 17
imp 2131 82
imp 482 2132
imp 2133 82
imp 2134 82
all 2135
imp 2136 82
imp 391 2137
imp 2138 82
imp 2128 2139
imp 2140 82
spec 474 0 635
intro 1097
mp 2128 635 2143
imp 391 1089
spec 182 0 635
spec 2145 1 2146
mp 391 2147 635
subst 2037 1 0 635 2055
mp 1088 2148 2149
intro 2150
dne 2151
intro 2152
mp 2138 2144 2153
intro 2154
mp 2141 2142 2155
intro 2156
mp 476 635 2157
intro 2158
mp 185 2126 2159
intro 2160
dne 2161
gen 2162
gen 2163
mp 478 2065 2164
intro 2165
spec 2145 17 2146
= 387 161
imp 2168 82
all 2169
imp 2170 82
imp 179 391
imp 2171 2172
spec 1408 186 1409
spec 2173 17 2174
spec 1412 1 1413
mp 95 2176 2080
mp 397 2175 2177
mp 421 635 635
intro 2179
intro 2180
mp 425 635 2181
intro 2182
dne 2183
mp 421 2178 2184
mp 442 2167 2185
refl 17
law 2187
subst 541 17 0 635 2188
mp 1082 2186 2189
intro 2190
dne 2191
intro 2192
mp 438 635 2193
spec 453 1 635
mp 426 2195 635
intro 2196
intro 2197
mp 456 2194 2198
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
gen 2204
mp 464 2166 2205
intro 2206
spec 392 1 635
mp 391 2208 635
imp 840 82
all 2210
imp 2211 82
imp 853 82
all 2213
imp 2214 82
refl 5
law 2216
subst 568 5 186 635 2217
= 7 161
imp 2219 82
all 2220
imp 2221 82
+ 1490 5
= 2223 120
imp 2224 82
all 2225
imp 2226 82
imp 2227 82
imp 2222 2228
imp 2229 82
imp 2230 82
all 2231
spec 416 1 635
spec 415 17 2233
= 7 486
imp 2235 82
all 2236
imp 2237 82
+ 1502 1
= 2239 288
imp 2240 82
imp 2238 2241
imp 2242 82
imp 2243 82
all 2244
imp 2245 82
imp 2246 82
all 2247
imp 2248 82
= 7 488
imp 2250 82
all 2251
imp 2252 82
+ 493 1
= 2254 594
imp 2255 82
imp 2253 2256
imp 2257 82
imp 2258 82
all 2259
imp 2260 82
imp 2261 82
all 2262
imp 2263 82
spec 2262 1 635
= 162 399
imp 2266 82
all 2267
imp 2268 82
imp 2269 2225
imp 2270 82
spec 2244 5 635
mp 2269 635 635
mp 2224 2273 635
intro 2274
mp 2271 2272 2275
intro 2276
mp 2246 2265 2277
intro 2278
mp 2264 635 2279
intro 2280
gen 2281
mp 2226 635 2282
intro 2283
dne 2284
intro 2285
mp 2227 635 635
intro 2287
intro 2288
mp 2229 635 2289
intro 2290
dne 2291
mp 2227 2286 2292
intro 2293
mp 2222 635 635
intro 2295
intro 2296
mp 2229 635 2297
intro 2298
dne 2299
mp 2222 2294 2300
intro 2301
mp 2230 2302 635
mp 2249 635 2303
intro 2304
gen 2305
mp 2232 2234 2306
intro 2307
dne 2308
subst 2215 186 5 2218 2309
mp 2212 635 2310
intro 2311
gen 2312
mp 189 2209 2313
intro 2314
dne 2315
intro 2316
gen 2317
gen 2318
mp 435 2207 2319
intro 2320
= 405 161
imp 2322 82
all 2323
imp 2324 82
imp 2325 82
imp 403 2326
imp 2327 82
imp 2328 82
all 2329
imp 2330 82
imp 415 2331
all 2332
= 2223 0
imp 2334 82
all 2335
imp 2336 82
imp 2337 82
imp 2222 2338
imp 2339 82
imp 2340 82
all 2341
imp 2342 82
ind 415
+ 51 0
= 2345 0
imp 2346 82
all 2347
imp 2348 82
imp 2349 82
imp 397 2350
imp 2351 82
spec 2341 0 635
spec 397 1 635
mp 397 635 2354
* 186 0
+ 2356 0
= 2357 0
spec 2347 0 635
* 6 0
+ 2360 0
= 2361 1
mul0 186
law 2363
add0 2356
law 2365
subst 2362 2356 0 2364 2366
mp 2358 2359 2367
intro 2368
mp 2349 2355 2369
intro 2370
mp 2352 2353 2371
intro 2372
mp 2343 2344 2373
+ 496 5
= 2375 399
imp 2376 82
all 2377
imp 2378 82
imp 2379 82
imp 2238 2380
imp 2381 82
imp 2382 82
all 2383
imp 2384 82
mp 409 635 635
intro 2386
intro 2387
mp 411 635 2388
intro 2389
dne 2390
* 488 1
+ 2392 5
= 2393 486
imp 2394 82
all 2395
imp 2396 82
imp 2397 82
imp 2253 2398
imp 2399 82
imp 2400 82
all 2401
imp 2402 82
= 6 399
imp 2404 82
s 161
+ 2406 1
= 2407 486
imp 2408 82
all 2409
imp 2410 82
+ 496 161
= 2412 399
imp 2413 82
all 2414
imp 2415 82
imp 2416 82
imp 2411 2417
imp 2418 82
spec 2401 6 635
= 162 486
imp 2421 82
all 2422
imp 2423 82
= 161 1
imp 2425 82
s 399
+ 2427 1
= 2428 5
imp 2429 82
all 2430
imp 2431 82
imp 2426 2432
imp 1635 2433
spec 203 6 635
spec 2434 399 2435
mp 2424 2436 635
mp 2405 2437 635
mp 2411 635 2438
+ 404 6
= 2440 161
spec 2414 1 635
+ 493 161
= 2443 1
s 405
+ 493 17
s 2446
= 2447 186
refl 2445
law 2449
subst 2448 405 17 635 2450
addS 404 5
law 2452
subst 2444 2445 161 2451 2453
mp 2441 2442 2454
intro 2455
mp 2416 2439 2456
intro 2457
mp 2419 2420 2458
intro 2459
mp 2403 635 2460
intro 2461
+ 496 0
= 2463 399
imp 2464 82
all 2465
imp 2466 82
imp 2467 82
imp 1399 2468
imp 2469 82
spec 2401 0 635
spec 397 105 635
mp 1399 635 2472
* 399 186
+ 2474 0
= 2475 161
spec 2465 186 635
+ 1927 0
= 2478 1
+ 404 399
= 1770 1
+ 57 1
+ 57 161
= 2482 2483
= 1 486
= 1 161
refl 6
law 2487
subst 2486 6 399 635 2488
refl 399
law 2490
subst 2485 399 6 2489 2491
+ 51 6
refl 2493
law 2494
subst 2484 6 399 2492 2495
subst 2481 2440 161 2454 2496
mulS 399 1
law 2498
add0 2474
law 2500
subst 2479 2474 2480 2499 2501
subst 2479 2480 161 2497 2502
mp 2476 2477 2503
intro 2504
mp 2467 2473 2505
intro 2506
mp 2470 2471 2507
intro 2508
mp 2403 635 2509
intro 2510
mp 2405 2462 2511
intro 2512
dne 2513
mp 2403 635 2514
intro 2515
gen 2516
mp 408 2391 2517
intro 2518
dne 2519
intro 2520
mp 403 635 635
intro 2522
intro 2523
mp 411 635 2524
intro 2525
dne 2526
mp 403 2521 2527
mp 2385 635 2528
intro 2529
gen 2530
mp 414 635 2531
intro 2532
dne 2533
intro 2534
gen 2535
mp 2333 2374 2536
gen 2537
mp 417 2321 2538
intro 2539
gen 2177
mp 398 2540 2541
intro 2542
spec 191 1 635
mp 185 2544 2151
intro 2545
gen 2546
mp 393 2543 2547
intro 2548
+ 105 62
+ 0 63
= 2550 2551
imp 2552 82
all 2553
imp 2554 82
imp 2555 82
all 2556
imp 2557 82
spec 286 1 635
spec 285 5 2559
+ 120 62
= 2561 2551
imp 2562 82
all 2563
imp 2564 82
imp 2565 82
all 2566
imp 2567 82
+ 120 63
= 2550 2569
imp 2570 82
all 2571
imp 2572 82
imp 2573 82
all 2574
imp 2575 82
+ 120 141
+ 288 249
= 2577 2578
imp 2579 82
all 2580
imp 2581 82
imp 2582 82
all 2583
imp 2584 82
+ 288 141
+ 17 249
= 2586 2587
imp 2588 82
all 2589
imp 2590 82
imp 2591 82
all 2592
imp 2593 82
= 2577 2587
imp 2595 82
all 2596
imp 2597 82
imp 2598 82
all 2599
imp 2600 82
imp 2594 2601
imp 2585 2602
+ 288 322
= 2604 334
imp 2605 82
all 2606
imp 2607 82
imp 2608 82
all 2609
imp 2610 82
= 2604 325
imp 2612 82
all 2613
imp 2614 82
imp 2615 82
all 2616
imp 2617 82
imp 332 2618
imp 2611 2619
all 2620
spec 320 1 635
spec 319 5 2622
spec 2621 17 2623
spec 2603 0 2624
+ 105 63
= 2561 2626
imp 2627 82
all 2628
imp 2629 82
imp 2630 82
all 2631
imp 2632 82
= 272 2578
imp 2634 82
all 2635
imp 2636 82
imp 2637 82
all 2638
imp 2639 82
imp 2594 2640
spec 344 1 635
spec 343 17 2642
spec 2641 5 2643
= 63 288
imp 2645 82
all 2646
imp 2647 82
+ 288 647
+ 17 649
= 2649 2650
imp 2651 82
all 2652
imp 2653 82
imp 2654 82
all 2655
imp 2656 82
imp 2657 2594
imp 2648 2658
= 249 594
imp 2660 82
all 2661
imp 2662 82
+ 105 669
+ 17 671
= 2664 2665
imp 2666 82
all 2667
imp 2668 82
imp 2669 82
all 2670
imp 2671 82
imp 2672 332
imp 2663 2673
all 2674
spec 354 1 635
spec 353 105 2676
spec 2675 17 2677
spec 2659 5 2678
mp 368 635 635
intro 2680
intro 2681
mp 370 635 2682
intro 2683
dne 2684
mp 220 635 635
intro 2686
intro 2687
mp 367 2685 2688
intro 2689
dne 2690
mp 220 2679 2691
mp 299 2692 635
mp 2633 2644 2693
mp 2576 2625 2694
spec 357 1 635
spec 356 17 2696
mp 212 635 635
intro 2698
intro 2699
mp 370 635 2700
intro 2701
dne 2702
mp 212 2697 2703
mp 2568 2695 2704
mp 2558 2560 2705
mp 216 635 2706
mp 220 635 2691
imp 598 212
imp 362 2709
all 2710
imp 2711 82
imp 2648 2712
= 63 120
imp 2714 82
all 2715
imp 2716 82
imp 2713 82
imp 2718 82
imp 2717 2719
mp 2718 635 635
intro 2721
intro 2722
mp 2720 635 2723
intro 2724
dne 2725
mp 2711 635 635
intro 2727
intro 2728
mp 2713 2726 2729
intro 2730
dne 2731
spec 2710 1 2732
+ 288 62
= 2734 2551
imp 2735 82
all 2736
imp 2737 82
imp 2738 82
all 2739
imp 2740 82
spec 285 105 2559
= 2734 2569
imp 2743 82
all 2744
imp 2745 82
imp 2746 82
all 2747
imp 2748 82
+ 594 141
= 2750 2578
imp 2751 82
all 2752
imp 2753 82
imp 2754 82
all 2755
imp 2756 82
= 2750 2587
imp 2758 82
all 2759
imp 2760 82
imp 2761 82
all 2762
imp 2763 82
imp 2594 2764
imp 2757 2765
+ 668 322
= 2767 334
imp 2768 82
all 2769
imp 2770 82
imp 2771 82
all 2772
imp 2773 82
= 2767 325
imp 2775 82
all 2776
imp 2777 82
imp 2778 82
all 2779
imp 2780 82
imp 332 2781
imp 2774 2782
all 2783
spec 319 105 2622
spec 2784 17 2785
spec 2766 0 2786
+ 288 63
= 2561 2788
imp 2789 82
all 2790
imp 2791 82
imp 2792 82
all 2793
imp 2794 82
spec 2641 105 2643
= 63 594
imp 2797 82
all 2798
imp 2799 82
= 670 2665
imp 2801 82
all 2802
imp 2803 82
imp 2804 82
all 2805
imp 2806 82
imp 2807 2594
imp 2800 2808
= 249 668
imp 2810 82
all 2811
imp 2812 82
+ 105 705
+ 17 707
= 2814 2815
imp 2816 82
all 2817
imp 2818 82
imp 2819 82
all 2820
imp 2821 82
imp 2822 332
imp 2813 2823
all 2824
spec 353 120 2676
spec 2825 17 2826
spec 2809 105 2827
mp 362 2828 635
+ 120 649
= 2649 2830
imp 2831 82
all 2832
imp 2833 82
imp 2834 82
all 2835
imp 2836 82
+ 594 669
= 2838 2665
imp 2839 82
all 2840
imp 2841 82
imp 2842 82
all 2843
imp 2844 82
+ 17 669
+ 594 671
= 2846 2847
imp 2848 82
all 2849
imp 2850 82
imp 2851 82
all 2852
imp 2853 82
imp 2845 2854
+ 17 705
= 2856 708
imp 2857 82
all 2858
imp 2859 82
imp 2860 82
all 2861
imp 2862 82
imp 2822 2863
all 2864
spec 344 120 635
spec 2865 105 2866
spec 2855 17 2867
mp 2837 2868 635
mp 657 2829 2869
mp 2795 2796 2870
mp 2749 2787 2871
mp 212 2697 635
mp 2568 2872 2873
mp 2741 2742 2874
mp 220 2733 2875
mp 362 2876 635
intro 2877
intro 2878
gen 2879
mp 373 2708 2880
intro 2881
mp 376 2707 2882
intro 2883
intro 2884
intro 2885
gen 2886
gen 2887
gen 2888
gen 2889
mp 385 2549 2890
intro 2891
+ 0 324
= 323 2893
imp 2894 82
all 2895
imp 2896 82
imp 2897 82
all 2898
imp 2899 82
+ 17 880
= 2901 273
imp 2902 82
all 2903
imp 2904 82
spec 2898 0 635
+ 5 873
= 2907 2551
spec 2903 1 635
= 2901 1
= 141 1
+ 0 141
= 1 2912
= 2912 1
+ 0 1010
spec 3 1010 635
= 2912 2
refl 2551
law 2918
subst 2917 63 1010 1017 2919
subst 2914 2915 1010 2916 2920
subst 2913 2551 1010 2921 2919
subst 2911 1010 2551 2922 1017
= 1 141
refl 63
law 2925
subst 2924 63 5 635 2926
subst 529 63 2551 2923 2927
+ 5 0
add0 5
law 2930
= 2901 25
refl 2907
law 2933
subst 2932 873 0 889 2934
subst 2910 2929 5 2931 2935
subst 2910 5 2551 2928 2936
mp 2908 2909 2937
intro 2938
mp 2905 2906 2939
intro 2940
mp 2900 635 2941
intro 2942
gen 2943
mp 283 635 2944
intro 2945
dne 2946
intro 2947
gen 2948
gen 2949
mp 358 2892 2950
intro 2951
+ 105 649
= 648 2953
imp 2954 82
all 2955
imp 2956 82
imp 2957 82
all 2958
imp 2959 82
+ 120 671
= 670 2961
imp 2962 82
all 2963
imp 2964 82
imp 2965 82
all 2966
imp 2967 82
+ 594 705
+ 288 707
= 2969 2970
imp 2971 82
all 2972
imp 2973 82
imp 2974 82
all 2975
imp 2976 82
* 668 447
+ 288 2978
= 2979 2961
imp 2980 82
all 2981
imp 2982 82
spec 2975 62 635
* 594 62
+ 120 2985
* 594 63
+ 105 2987
= 2986 2988
spec 2981 63 635
= 2979 1
* 594 17
* 2992 5
+ 120 2993
* 668 105
* 2995 17
+ 288 2996
= 2997 1
+ 288 2992
= 2999 1
= 648 1
* 2992 1
+ 105 3002
* 2995 5
+ 120 3004
= 3005 1
* 17 594
* 1 3007
+ 3008 105
* 668 141
+ 120 3010
= 1 3011
= 3011 1
+ 105 3008
= 121 1589
spec 15 105 635
spec 3015 3008 3016
= 3011 121
= 3010 1
* 594 1010
* 5 105
* 668 3021
= 3022 1
* 1 2992
* 5 2995
= 3025 52
* 1 668
= 671 3027
spec 59 594 635
spec 3028 17 3029
refl 3024
law 3031
subst 3026 2992 3007 3030 3032
* 1 594
* 3034 17
* 5 668
* 3036 1
* 5 671
= 3037 3038
spec 79 1 635
spec 78 594 3040
spec 3039 17 3041
* 649 17
* 669 105
= 3044 1014
spec 3028 1 3029
refl 3043
law 3047
subst 3045 649 3034 3046 3048
= 1 3044
* 669 1
* 668 52
= 3051 3052
* 705 1
* 704 52
= 3054 3055
all 3056
spec 79 594 635
spec 3057 1 3058
spec 3053 17 3059
subst 3050 3043 3020 3060 3048
subst 3023 3043 3035 3049 3061
subst 3023 3035 3024 3042 3062
subst 3023 3024 3008 3033 3063
= 3010 671
refl 2987
law 3066
subst 3065 63 1010 1017 3067
subst 3019 3020 3008 3064 3068
refl 2988
law 3070
subst 3018 2987 3008 3069 3071
subst 3013 3014 3009 3017 3072
subst 3012 2988 3009 3073 3071
= 3005 121
= 3004 1
* 3007 1
* 105 668
* 3078 5
= 3079 1
* 17 3034
* 105 3036
= 3082 1
* 1010 594
* 3021 1
* 5 249
= 3085 3086
spec 78 17 3040
spec 3087 594 3088
* 63 594
* 141 668
= 3091 3027
refl 3090
law 3093
subst 3092 63 1010 1017 3094
= 1 3091
* 141 1
* 105 52
= 3097 3098
* 322 1
* 120 52
= 3100 3101
all 3102
spec 79 17 635
spec 3103 1 3104
spec 3099 594 3105
subst 3096 3090 3081 3106 3094
subst 3083 3090 3084 3095 3107
subst 3083 3084 3008 3089 3108
* 17 649
* 105 669
= 3111 249
refl 3110
law 3113
subst 3112 649 3034 3046 3114
* 3078 1
* 105 671
= 3116 3117
spec 3103 594 3104
spec 3118 1 3119
subst 3080 3110 3081 3115 3120
subst 3080 3081 3008 3109 3121
= 3004 57
refl 3002
law 3124
subst 3123 2992 3007 3030 3125
subst 3076 3077 3008 3122 3126
refl 3003
law 3128
subst 3075 3002 3008 3127 3129
subst 3006 3014 3009 3017 3130
subst 3006 3009 2988 3074 3131
+ 120 57
= 648 3133
= 1 2995
refl 2992
law 3136
subst 3135 2992 288 635 3137
refl 292
law 3139
subst 3134 288 2992 3138 3140
subst 3001 3003 2988 3132 3141
subst 3000 292 2988 3142 635
+ 288 1010
= 2997 3144
refl 2994
law 3146
subst 3145 2992 288 635 3147
subst 2998 290 2988 3143 3148
* 5 3007
+ 3150 120
= 1 2997
+ 120 3150
= 1448 1592
spec 15 120 635
spec 3154 3150 3155
= 2997 1448
= 2996 1
* 3007 5
* 3078 17
= 3160 1
* 5 594
* 17 3162
* 17 668
* 105 3164
= 3165 1
* 5 17
* 3167 594
* 17 105
* 3169 1
* 17 249
= 3170 3171
all 3099
spec 79 5 635
spec 3173 17 3174
spec 3172 594 3175
* 62 594
* 447 668
= 3178 3027
spec 1015 5 1016
refl 3177
law 3181
subst 3179 62 3167 3180 3182
= 1 3178
* 447 1
* 105 63
= 3185 3186
spec 3103 5 3104
spec 3187 594 3188
subst 3184 3177 3163 3189 3182
subst 3166 3177 3168 3183 3190
subst 3166 3168 3150 3176 3191
* 17 647
* 668 17
* 105 3194
= 3195 249
spec 3028 5 3029
refl 3193
law 3198
subst 3196 647 3162 3197 3199
spec 3118 5 3119
subst 3161 3193 3163 3200 3201
subst 3161 3163 3150 3192 3202
= 2996 1010
refl 2993
law 3205
subst 3204 2992 3007 3030 3206
subst 3158 3159 3150 3203 3207
subst 3157 2993 3150 3208 3147
subst 2998 3153 3151 3156 3209
subst 3152 2994 3151 3210 3147
= 2979 1448
= 2978 1
* 594 3167
* 668 3169
= 3215 1
* 5 2992
* 17 2995
= 3218 63
refl 3217
law 3220
subst 3219 2992 3007 3030 3221
* 3162 17
* 3164 1
* 17 671
= 3224 3225
spec 3173 594 3174
spec 3226 17 3227
* 647 17
* 3194 105
= 3230 1014
refl 3229
law 3232
subst 3231 647 3162 3197 3233
= 1 3230
* 3194 1
* 668 63
= 3236 3237
spec 3057 5 3058
spec 3238 17 3239
subst 3235 3229 3214 3240 3233
subst 3216 3229 3223 3234 3241
subst 3216 3223 3217 3228 3242
subst 3216 3217 3150 3222 3243
= 2978 671
refl 2985
law 3246
subst 3245 62 3167 3180 3247
subst 3213 3214 3150 3244 3248
refl 2986
law 3250
subst 3212 2985 3150 3249 3251
subst 2991 3153 3151 3156 3252
subst 2991 3151 2994 3211 3253
subst 2991 2994 2988 3149 3254
mp 2989 2990 3255
intro 3256
mp 2983 2984 3257
intro 3258
mp 2977 635 3259
intro 3260
gen 3261
mp 295 635 3262
intro 3263
dne 3264
mp 2968 635 3265
intro 3266
gen 3267
mp 298 635 3268
intro 3269
dne 3270
mp 2960 635 3271
intro 3272
gen 3273
mp 348 635 3274
intro 3275
dne 3276
intro 3277
intro 3278
gen 3279
gen 3280
gen 3281
gen 3282
mp 355 2952 3283
intro 3284
spec 655 1 635
= 325 323
spec 641 5 635
+ 120 945
= 1 3289
refl 323
law 3291
subst 3290 323 325 635 3292
mp 3287 3288 3293
intro 3294
mp 643 3286 3295
intro 3296
mp 657 635 3297
intro 3298
gen 3299
mp 328 635 3300
intro 3301
dne 3302
mp 646 635 3303
intro 3304
gen 3305
mp 331 635 3306
intro 3307
dne 3308
intro 3309
gen 3310
gen 3311
gen 3312
mp 345 3285 3313
intro 3314
= 2649 2953
imp 3316 82
all 3317
imp 3318 82
imp 3319 82
all 3320
imp 3321 82
= 2838 2961
imp 3323 82
all 3324
imp 3325 82
imp 3326 82
all 3327
imp 3328 82
+ 668 705
= 3330 2970
imp 3331 82
all 3332
imp 3333 82
imp 3334 82
all 3335
imp 3336 82
* 1259 5
+ 704 3338
* 1259 1
+ 594 3340
= 3339 3341
imp 3342 82
all 3343
imp 3344 82
imp 3345 82
all 3346
imp 3347 82
* 704 126
+ 668 3349
= 3350 2970
imp 3351 82
all 3352
imp 3353 82
spec 3346 128 635
* 668 128
+ 594 3356
* 668 25
+ 120 3358
= 3357 3359
spec 3352 25 635
= 3350 1
+ 594 2995
+ 3363 669
* 704 120
+ 668 3365
* 704 17
+ 3366 3367
= 3368 1
+ 288 3194
+ 3370 669
+ 594 1264
+ 3372 3367
= 3373 1
+ 670 3194
+ 594 3367
+ 3376 1264
= 3377 1
+ 2961 3194
+ 288 705
+ 3380 1264
= 3381 1
+ 3164 120
+ 3027 3383
* 704 128
+ 288 3385
= 1 3386
= 3386 1
+ 3027 3164
+ 120 3389
* 5 704
* 105 704
+ 3391 3392
+ 288 3393
= 3394 1
+ 120 3164
+ 3027 3396
+ 288 3392
+ 3391 3398
+ 3391 1
= 3399 3400
spec 3154 3164 3155
refl 3397
law 3403
subst 3401 3396 3383 3402 3404
+ 288 3400
+ 3391 1448
= 3406 3407
+ 594 8
+ 5 1453
= 3409 3410
all 3411
spec 34 120 635
spec 3412 3027 3413
spec 3408 3164 3414
subst 3395 3397 3384 3405 3415
= 3386 1448
= 3385 1
* 668 42
+ 5 105
* 704 3420
= 3421 1
+ 671 3194
+ 705 1264
= 3424 1
+ 3027 3194
+ 3391 1264
= 3427 3400
* 1 704
= 707 3429
spec 59 668 635
spec 3430 17 3431
refl 3426
law 3433
subst 3428 3194 3164 3432 3434
+ 1 1264
= 3424 3436
spec 3430 1 3431
refl 3423
law 3439
subst 3437 671 3027 3438 3440
subst 3425 3426 3389 3435 3441
* 704 8
+ 705 707
= 3443 3444
* 1259 8
+ 3338 3340
= 3446 3447
all 3448
spec 67 668 635
spec 3449 1 3450
spec 3445 17 3451
subst 3422 3423 3389 3442 3452
= 3385 707
+ 1 105
= 106 3455
spec 15 17 635
spec 3456 1 3457
refl 3358
law 3459
subst 3454 25 42 3458 3460
subst 3418 3419 3389 3453 3461
refl 3359
law 3463
subst 3417 3358 3389 3462 3464
subst 3388 3390 3384 3416 3465
subst 3387 3359 3384 3466 3464
+ 3027 120
+ 3468 3164
+ 3391 288
+ 3470 3392
= 3471 1
+ 3470 1
= 3473 3407
* 17 1259
+ 3475 5
+ 3476 1
+ 3475 8
= 3477 3478
all 3479
spec 23 3027 635
spec 3480 120 3481
spec 3474 3164 3482
subst 3472 3397 3384 3405 3483
+ 3468 3194
+ 3470 1264
= 3486 3473
refl 3485
law 3488
subst 3487 3194 3164 3432 3489
= 3381 3436
= 3380 1
+ 120 3027
spec 3154 3027 3155
= 3380 1448
refl 2961
law 3496
subst 3495 671 3027 3438 3497
subst 3492 3493 3468 3494 3498
refl 3379
law 3500
subst 3491 2961 3468 3499 3501
subst 3382 3485 3469 3490 3502
subst 3382 3469 3384 3484 3503
subst 3382 3384 3359 3467 3504
= 3377 3436
refl 3375
law 3507
subst 3506 670 2961 635 3508
subst 3378 3379 3359 3505 3509
+ 3164 288
+ 3036 3511
= 1 3377
+ 3036 288
+ 3514 3164
* 17 704
+ 3516 594
+ 3517 3392
= 3518 1
+ 288 3164
+ 3036 3520
+ 594 3392
+ 3516 3522
+ 3516 1
= 3523 3524
+ 1 594
= 1453 3526
spec 15 288 635
spec 3527 3164 3528
refl 3521
law 3530
subst 3525 3520 3511 3529 3531
+ 3517 1
+ 3516 1453
= 3533 3534
* 105 1259
+ 3536 5
+ 3537 1
+ 3536 8
= 3538 3539
all 3540
spec 23 3036 635
spec 3541 288 3542
spec 3535 3164 3543
subst 3519 3521 3512 3532 3544
+ 3514 3194
+ 3517 1264
= 3547 3533
refl 3546
law 3549
subst 3548 3194 3164 3432 3550
= 3376 1
+ 288 3036
spec 3527 3036 3528
= 3376 1453
spec 3430 5 3431
refl 670
law 3557
subst 3555 669 3036 3556 3558
subst 3552 3553 3514 3554 3559
subst 3506 670 3514 3560 3508
subst 3378 3546 3515 3551 3561
subst 3378 3515 3512 3545 3562
subst 3513 3375 3512 3563 3508
+ 3511 3036
+ 3392 594
+ 3566 3516
= 3567 1
+ 3164 3514
+ 3392 3524
+ 3392 1
+ 3516 3571
= 3570 3572
* 120 1259
+ 3574 8
+ 3574 1
+ 5 3576
= 3575 3577
all 3578
spec 34 3164 635
spec 3579 3036 3580
spec 3573 288 3581
+ 3164 3553
+ 594 3516
+ 3392 3584
= 3585 3571
refl 3583
law 3587
subst 3586 3553 3514 3554 3588
+ 3566 1
+ 3392 1453
= 3590 3591
+ 3574 5
+ 3593 1
= 3594 3575
all 3595
spec 23 3164 635
spec 3596 288 3597
spec 3592 3036 3598
subst 3568 3583 3569 3589 3599
subst 3568 3569 3512 3582 3600
+ 3511 669
+ 3566 3367
= 3603 3590
refl 3602
law 3605
subst 3604 669 3036 3556 3606
+ 1 3367
= 3373 3608
= 3372 1
= 3372 1453
refl 3370
law 3612
subst 3611 3194 3164 3432 3613
subst 3610 3520 3511 3529 3614
refl 3371
law 3616
subst 3609 3370 3511 3615 3617
subst 3374 3602 3565 3607 3618
subst 3374 3565 3512 3601 3619
subst 3374 3512 3375 3564 3620
subst 3374 3375 3359 3510 3621
= 3368 3608
refl 3364
law 3624
subst 3623 3363 3370 635 3625
subst 3369 3371 3359 3622 3626
+ 3078 594
+ 3036 3628
= 1 3368
+ 3628 3036
* 120 704
+ 3632 668
+ 3633 3516
= 3634 1
+ 3036 594
+ 3078 3636
+ 3632 3524
+ 3632 1
+ 3516 3639
= 3638 3640
* 288 1259
+ 3642 8
+ 3642 1
+ 5 3644
= 3643 3645
all 3646
spec 34 3078 635
spec 3647 3036 3648
spec 3641 594 3649
+ 594 3036
+ 3078 3651
+ 668 3516
+ 3632 3653
= 3654 3639
+ 668 1
+ 1 668
= 3656 3657
spec 15 594 635
spec 3658 3036 3659
refl 3652
law 3661
subst 3655 3651 3636 3660 3662
+ 3633 1
+ 3632 3656
= 3664 3665
+ 3642 5
+ 3667 1
= 3668 3643
all 3669
spec 23 3078 635
spec 3670 594 3671
spec 3666 3036 3672
subst 3635 3652 3637 3663 3673
subst 3635 3637 3629 3650 3674
+ 3628 669
+ 3633 3367
= 3677 3664
refl 3676
law 3679
subst 3678 669 3036 3556 3680
= 3366 1
+ 594 3078
spec 3658 3078 3659
= 3366 3656
spec 3430 105 3431
refl 3363
law 3687
subst 3685 2995 3078 3686 3688
subst 3682 3683 3628 3684 3689
subst 3623 3363 3628 3690 3625
subst 3369 3676 3631 3681 3691
subst 3369 3631 3629 3675 3692
subst 3630 3364 3629 3693 3625
+ 3036 3078
+ 594 3695
+ 3516 3632
+ 668 3697
= 3698 1
+ 3036 3683
+ 668 3632
+ 3516 3701
= 3702 3524
refl 3700
law 3704
subst 3703 3683 3628 3684 3705
+ 668 3524
+ 3516 3656
= 3707 3708
+ 704 8
+ 704 1
+ 5 3711
= 3710 3712
all 3713
spec 34 594 635
spec 3714 3036 3715
spec 3709 3078 3716
subst 3699 3700 3629 3706 3717
= 3350 3656
= 3349 1
* 668 3420
+ 17 120
* 704 3722
= 3723 1
+ 669 2995
+ 3367 3365
= 3726 1
+ 3036 2995
+ 3516 3365
= 3729 3524
refl 3728
law 3731
subst 3730 2995 3078 3686 3732
+ 1 3365
= 3726 3734
refl 3725
law 3736
subst 3735 669 3036 3556 3737
subst 3727 3728 3695 3733 3738
* 704 25
+ 3367 707
= 3740 3741
spec 3449 5 3450
spec 3742 105 3743
subst 3724 3725 3695 3739 3744
= 3349 707
spec 3015 5 3016
refl 3356
law 3748
subst 3746 128 3420 3747 3749
subst 3720 3721 3695 3745 3750
refl 3357
law 3752
subst 3719 3356 3695 3751 3753
subst 3362 3696 3629 3718 3754
subst 3362 3629 3364 3694 3755
subst 3362 3364 3359 3627 3756
mp 3360 3361 3757
intro 3758
mp 3354 3355 3759
intro 3760
mp 3348 635 3761
intro 3762
gen 3763
mp 2964 635 3764
intro 3765
dne 3766
mp 3337 635 3767
intro 3768
gen 3769
mp 2967 635 3770
intro 3771
dne 3772
mp 3329 635 3773
intro 3774
gen 3775
mp 295 635 3776
intro 3777
dne 3778
mp 3322 635 3779
intro 3780
gen 3781
mp 298 635 3782
intro 3783
dne 3784
intro 3785
intro 3786
gen 3787
gen 3788
gen 3789
gen 3790
mp 321 3315 3791
intro 3792
+ 105 139
= 324 3794
imp 3795 82
all 3796
imp 3797 82
= 324 139
imp 3799 82
all 3800
imp 3801 82
= 291 5
imp 3803 82
all 3804
imp 3805 82
+ 120 5
= 291 3807
imp 3808 82
all 3809
imp 3810 82
= 291 120
imp 3812 82
all 3813
imp 3814 82
imp 3811 3815
imp 3806 3816
= 649 5
imp 3818 82
all 3819
imp 3820 82
= 649 18
imp 3822 82
all 3823
imp 3824 82
= 649 17
imp 3826 82
all 3827
imp 3828 82
imp 3825 3829
imp 3821 3830
all 3831
spec 270 105 635
spec 3832 17 3833
spec 3817 141 3834
= 141 141
spec 3800 5 635
refl 141
law 3838
mp 3836 3837 3839
intro 3840
mp 3802 3835 3841
= 249 272
spec 3796 1 635
= 322 1
= 1 3794
refl 272
law 3847
subst 3846 272 273 635 3848
+ 0 322
= 1 3850
= 3850 1
+ 0 1014
spec 3 1014 635
= 3850 2
* 1 120
= 324 3856
spec 59 105 635
spec 3857 1 3858
refl 273
law 3860
subst 3855 249 1014 3859 3861
subst 3852 3853 1014 3854 3862
subst 3851 273 1014 3863 3861
subst 3845 1014 273 3864 3859
subst 3845 273 272 3849 3865
mp 3843 3844 3866
intro 3867
mp 3798 3842 3868
mp 349 635 3869
intro 3870
gen 3871
mp 276 635 3872
intro 3873
dne 3874
mp 253 635 3875
intro 3876
gen 3877
mp 279 635 3878
intro 3879
dne 3880
intro 3881
gen 3882
gen 3883
mp 287 3793 3884
intro 3885
+ 5 17
= 249 3887
imp 3888 82
all 3889
imp 3890 82
= 324 17
imp 3892 82
all 3893
imp 3894 82
= 324 18
imp 3896 82
all 3897
imp 3898 82
= 324 5
imp 3900 82
all 3901
imp 3902 82
imp 3899 3903
imp 3895 3904
= 291 17
imp 3906 82
all 3907
imp 3908 82
= 291 18
imp 3910 82
all 3911
imp 3912 82
imp 3913 3806
imp 3909 3914
all 3915
spec 265 17 635
spec 3916 1 3917
spec 3905 5 3918
mp 261 3919 635
spec 1023 1 1024
subst 3903 8 13 3921 635
mp 3891 3920 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
mp 271 3886 3928
intro 3929
+ 105 17
= 324 3931
imp 3932 82
all 3933
= 291 105
imp 3935 82
all 3936
imp 3937 82
+ 120 105
+ 3939 1
= 3940 120
imp 3941 82
all 3942
imp 3943 82
spec 85 120 635
subst 3821 0 17 2189 3945
intro 3946
= 106 0
imp 3948 82
all 3949
imp 3950 82
spec 247 17 635
+ 105 120
+ 3953 1
+ 0 120
= 3954 3955
imp 3956 82
all 3957
imp 3958 82
+ 3807 1
+ 0 5
= 3960 3961
imp 3962 82
all 3963
imp 3964 82
= 121 0
imp 3966 82
all 3967
imp 3968 82
imp 3965 3969
+ 288 5
+ 3971 1
= 3972 18
imp 3973 82
all 3974
imp 3975 82
= 1448 17
imp 3977 82
all 3978
imp 3979 82
imp 3976 3980
all 3981
spec 159 17 635
spec 3982 0 3983
spec 3970 105 3984
= 3940 3955
imp 3986 82
all 3987
imp 3988 82
= 3954 3939
imp 3990 82
all 3991
imp 3992 82
+ 120 288
+ 3994 1
+ 288 120
= 3995 3996
imp 3997 82
all 3998
imp 3999 82
+ 3996 1
= 4001 5
imp 4002 82
all 4003
imp 4004 82
= 3995 5
imp 4006 82
all 4007
imp 4008 82
imp 4005 4009
imp 4000 4010
+ 0 105
+ 288 594
+ 4013 1
= 4014 17
imp 4015 82
all 4016
imp 4017 82
= 4014 5
imp 4019 82
all 4020
imp 4021 82
imp 101 4022
imp 4018 4023
all 4024
+ 17 105
spec 118 4026 635
spec 4025 3931 4027
spec 4011 4012 4028
= 4026 3931
= 3953 1
imp 4031 4009
spec 103 4026 635
spec 4032 3931 4033
= 1 3939
spec 3015 17 3016
refl 3931
law 4037
subst 4035 3931 4026 4036 4038
mp 4030 4034 4039
mp 3993 4029 4040
= 121 3955
imp 4042 82
all 4043
imp 4044 82
= 4001 288
imp 4046 82
all 4047
imp 4048 82
= 1448 5
imp 4050 82
all 4051
imp 4052 82
imp 4053 4005
imp 4049 4054
+ 594 288
+ 4056 1
= 4057 17
imp 4058 82
all 4059
imp 4060 82
= 4057 5
imp 4062 82
all 4063
imp 4064 82
imp 101 4065
imp 4061 4066
all 4067
spec 118 3931 635
spec 4068 105 4069
spec 4055 4012 4070
mp 3944 4071 635
= 105 4012
= 120 1
imp 4074 4053
spec 103 105 635
spec 4075 4012 4076
= 1 3955
spec 3 105 635
refl 4012
law 4080
subst 4078 4012 105 4079 4081
mp 4073 4077 4082
mp 4045 4072 4083
mp 3989 4041 4084
mp 3959 3985 4085
mp 3951 3952 4086
mp 436 3947 4087
intro 4088
= 1197 120
imp 4090 82
all 4091
imp 4092 82
= 3940 289
imp 4094 82
all 4095
imp 4096 82
= 4001 2992
imp 4098 82
all 4099
imp 4100 82
+ 2992 1
= 4102 5
imp 4103 82
all 4104
imp 4105 82
imp 4106 4005
imp 4101 4107
spec 4068 324 4069
spec 4108 105 4109
= 3931 324
= 3939 1
imp 4112 4005
spec 103 3931 635
spec 4113 324 4114
= 1 289
refl 324
law 4117
subst 4116 324 3931 635 4118
mp 4111 4115 4119
mp 4097 4110 4120
= 946 120
imp 4122 82
all 4123
imp 4124 82
= 1197 945
imp 4126 82
all 4127
imp 4128 82
* 594 105
= 4102 4130
imp 4131 82
all 4132
imp 4133 82
+ 4130 1
= 4135 5
imp 4136 82
all 4137
imp 4138 82
imp 4139 4106
imp 4134 4140
+ 2995 1
= 4142 17
imp 4143 82
all 4144
imp 4145 82
= 4142 5
imp 4147 82
all 4148
imp 4149 82
imp 101 4150
imp 4146 4151
all 4152
spec 118 324 635
spec 4153 322 4154
spec 4141 105 4155
= 1448 288
imp 4157 82
all 4158
imp 4159 82
= 1453 594
imp 4161 82
all 4162
imp 4163 82
= 4102 647
imp 4165 82
all 4166
imp 4167 82
imp 101 4168
imp 4164 4169
= 3656 668
imp 4171 82
all 4172
imp 4173 82
+ 3194 1
= 4175 669
imp 4176 82
all 4177
imp 4178 82
imp 101 4179
imp 4174 4180
all 4181
= 3711 105
imp 4183 82
all 4184
imp 4185 82
+ 3367 1
= 4187 141
imp 4188 82
all 4189
imp 4190 82
imp 101 4191
imp 4186 4192
all 4193
all 4194
spec 150 120 635
spec 4195 120 4196
spec 4182 1 4197
spec 4170 5 4198
spec 90 120 635
mp 4160 4199 4200
mp 197 4201 2049
mp 4129 4156 4202
= 322 105
= 945 1
imp 4205 4139
spec 103 322 635
spec 4206 105 4207
mp 4204 4208 635
mp 4125 4203 4209
mp 4093 4121 4210
mp 3944 4089 4211
mp 3938 635 4212
intro 4213
= 649 120
imp 4215 82
all 4216
imp 4217 82
spec 4216 1 635
= 639 3939
+ 1 647
= 4221 1589
= 647 120
imp 4222 4223
+ 1 3194
= 4225 13
= 3194 5
imp 4226 4227
all 4228
spec 46 291 635
spec 4229 105 4230
spec 4224 120 4231
= 2649 1
+ 945 291
+ 4130 647
= 4235 1
* 288 25
* 594 128
= 4238 1
= 4238 649
refl 4237
law 4241
subst 4240 25 5 635 4242
subst 4239 289 3939 635 4243
= 1 4238
* 594 106
+ 4130 649
= 4246 4247
* 668 8
+ 669 671
= 4249 4250
all 4251
spec 67 288 635
spec 4252 17 4253
spec 4248 1 4254
subst 4245 4237 4234 4255 4242
subst 4236 4237 3939 4244 4256
= 2649 4221
= 1 4130
refl 945
law 4260
subst 4259 945 120 635 4261
refl 639
law 4263
subst 4258 120 945 4262 4264
subst 4233 4234 3939 4257 4265
mp 4220 4232 4266
mp 3935 4219 4267
intro 4268
mp 4218 635 4269
intro 4270
gen 4271
mp 100 635 4272
intro 4273
dne 4274
mp 3938 635 4275
intro 4276
mp 193 4214 4277
intro 4278
dne 4279
mp 3938 635 4280
intro 4281
gen 4282
mp 3934 635 4283
intro 4284
dne 4285
mp 3895 635 4286
intro 4287
gen 4288
mp 252 635 4289
intro 4290
dne 4291
intro 4292
intro 4293
gen 4294
gen 4295
gen 4296
mp 266 3930 4297
intro 4298
spec 207 1 635
spec 206 0 4300
mp 246 4301 635
mp 95 4302 2080
intro 4303
gen 4304
mp 248 4299 4305
intro 4306
mp 226 635 635
intro 4308
intro 4309
mp 228 635 4310
intro 4311
dne 4312
mp 216 635 635
intro 4314
intro 4315
mp 225 4313 4316
intro 4317
dne 4318
mp 216 635 4319
mp 228 635 2700
intro 4321
dne 4322
mp 212 635 4323
imp 220 212
imp 362 4325
= 63 105
imp 4327 82
all 4328
imp 4329 82
all 4326
imp 4331 82
imp 4330 4332
imp 4333 82
imp 4334 82
imp 2717 4335
mp 4334 635 635
intro 4337
intro 4338
mp 4336 635 4339
intro 4340
dne 4341
mp 4331 635 635
intro 4343
intro 4344
mp 4333 4342 4345
intro 4346
dne 4347
spec 4326 1 4348
mp 220 4349 635
mp 212 4350 635
intro 4351
intro 4352
gen 4353
mp 232 4324 4354
intro 4355
mp 235 4320 4356
intro 4357
intro 4358
gen 4359
gen 4360
gen 4361
mp 242 4307 4362
intro 4363
= 162 17
imp 4365 82
all 4366
imp 4367 82
spec 174 5 635
= 508 17
imp 4370 82
all 4371
imp 4372 82
imp 101 1635
imp 4373 4374
= 487 17
imp 4376 82
all 4377
imp 4378 82
imp 101 1403
imp 4379 4380
all 4381
spec 118 6 635
spec 4382 1 4383
spec 4375 5 4384
imp 530 1635
imp 114 4386
spec 203 5 635
spec 4387 1 4388
mp 101 4389 635
mp 180 4390 635
mp 179 4385 4391
mp 197 4392 635
mp 4368 4369 4393
intro 4394
dne 4395
intro 4396
intro 4397
gen 4398
gen 4399
mp 208 4364 4400
intro 4401
mp 185 2544 635
= 487 105
imp 4404 82
all 4405
imp 4406 82
spec 4405 1 635
+ 486 5
= 4409 1
= 1 126
refl 128
law 4412
subst 4411 128 17 635 4413
subst 541 17 128 4414 2188
= 4409 121
+ 386 3455
+ 105 186
+ 120 6
= 1 4419
= 4419 1
+ 105 387
+ 386 5
+ 120 4423
= 4424 1
+ 386 106
+ 386 3807
= 4427 387
spec 3015 1 3016
refl 4426
law 4430
subst 4428 106 3455 4429 4431
+ 120 387
+ 386 121
= 4433 4434
+ 288 8
+ 5 1448
= 4436 4437
all 4438
spec 34 105 635
spec 4439 386 4440
spec 4435 1 4441
subst 4425 4426 4417 4432 4442
= 4419 121
= 6 1
+ 1 386
spec 15 1 635
spec 14 386 4447
+ 5 386
= 1 4449
= 4449 1
+ 1 0
s 4452
s 2929
= 4454 186
add0 1
law 4456
refl 4453
law 4458
subst 4455 4452 1 4457 4459
addS 1 0
law 4461
subst 4451 4453 186 4460 4462
refl 4446
law 4464
subst 4450 4446 186 4463 4465
subst 4445 4446 387 4448 4466
refl 4418
law 4468
subst 4444 186 387 4467 4469
subst 4421 4422 4417 4443 4470
subst 4420 4418 4417 4471 4469
+ 386 105
+ 4473 1
+ 386 120
+ 4475 5
= 4476 1
+ 4475 1
= 4478 4434
+ 4423 1
+ 386 8
= 4480 4481
all 4482
spec 23 386 635
spec 4483 105 4484
spec 4479 1 4485
subst 4477 4426 4417 4432 4486
= 4409 13
= 486 1
+ 105 386
spec 3015 386 3016
+ 120 386
= 1 4492
= 4492 1
s 884
+ 120 0
s 4496
= 4497 186
refl 4495
law 4499
subst 4498 884 105 886 4500
addS 105 0
law 4502
subst 4494 4495 399 4501 4503
refl 4490
law 4505
subst 4493 4490 399 4504 4506
subst 4489 4490 4473 4491 4507
refl 508
law 4509
subst 4488 399 4473 4508 4510
subst 4410 4474 4417 4487 4511
subst 4410 4417 4418 4472 4512
subst 4416 186 5 2218 4513
subst 4410 128 17 4415 4514
mp 4370 4408 4515
intro 4516
mp 4407 635 4517
intro 4518
gen 4519
mp 189 4403 4520
intro 4521
dne 4522
mp 4373 635 4523
intro 4524
= 105 106
= 1 884
+ 17 0
add0 17
law 4529
refl 4528
law 4531
subst 4527 4528 17 4530 4532
subst 4526 0 1 2149 4533
subst 1176 25 5 635 4534
mp 37 635 4535
intro 4536
dne 4537
mp 4373 635 4538
intro 4539
mp 185 4525 4540
intro 4541
dne 4542
mp 4373 635 4543
intro 4544
gen 4545
mp 100 635 4546
intro 4547
dne 4548
intro 4549
intro 4550
gen 4551
gen 4552
mp 204 4402 4553
intro 4554
imp 179 82
= 8 161
imp 4557 82
all 4558
imp 4559 82
imp 4556 4560
all 4561
imp 199 4562
all 4563
imp 95 82
imp 4565 246
all 4566
ind 199
mp 95 635 2080
intro 4569
dne 4570
intro 4571
gen 4572
mp 4567 4568 4573
= 25 399
imp 4575 82
all 4576
imp 4577 82
= 8 486
imp 4579 82
all 4580
imp 4581 82
spec 168 1 635
spec 167 17 4583
= 121 5
imp 4585 82
all 4586
imp 4587 82
imp 4588 82
imp 4589 1479
spec 4590 1 635
imp 4588 1431
spec 168 17 635
spec 4592 1 4593
mp 114 4594 635
subst 1403 186 5 2218 4595
mp 4373 635 4596
intro 4597
mp 2041 4591 4598
mp 2045 4584 4599
subst 4582 186 5 2218 4600
mp 4578 635 4601
intro 4602
gen 4603
mp 189 4403 4604
intro 4605
dne 4606
mp 4560 635 4607
intro 4608
= 8 399
imp 4610 82
all 4611
imp 4612 82
spec 95 6 635
subst 4613 0 1 2149 4614
mp 4560 635 4615
intro 4616
mp 185 4609 4617
intro 4618
dne 4619
intro 4620
gen 4621
intro 4622
gen 4623
mp 4564 4574 4624
mp 200 4555 4625
intro 4626
= 186 0
imp 4628 82
= 6 186
imp 4630 82
all 4631
imp 4632 82
imp 4629 4633
imp 191 4634
all 4635
imp 2127 82
= 0 186
imp 4638 82
all 4639
imp 4640 82
imp 4637 4641
ind 191
mp 2127 635 1097
intro 4644
dne 4645
intro 4646
mp 4642 4643 4647
= 186 186
spec 4631 1 635
refl 186
law 4651
mp 4649 4650 4652
intro 4653
intro 4654
intro 4655
gen 4656
mp 4636 4648 4657
mp 192 4627 4658
intro 4659
mp 179 4385 635
spec 103 1 635
spec 102 5 4662
subst 568 5 1 635 2217
mp 2037 4663 4664
mp 197 4661 4665
mp 4368 4369 4666
intro 4667
intro 4668
gen 4669
gen 4670
mp 183 4660 4671
intro 4672
nz 1
law 4674
+ 5 186
= 4676 2929
+ 1 6
= 4678 4452
= 6 0
imp 4679 4680
+ 1 161
= 4682 13
= 161 5
imp 4683 4684
all 4685
spec 46 186 635
spec 4686 0 4687
spec 4681 5 4688
+ 17 6
= 4690 1
+ 161 5
= 4692 1
= 1 4528
refl 2929
law 4695
subst 4694 2929 5 2931 4696
subst 4693 5 2929 4697 635
+ 386 13
= 1 4692
+ 386 17
+ 4701 5
= 4702 1
+ 386 18
= 4704 387
refl 4481
law 4706
subst 4705 8 13 3921 4707
+ 4701 1
+ 386 25
= 4709 4710
spec 4483 5 4484
spec 4711 1 4712
subst 4703 4481 4699 4708 4713
= 4692 13
spec 1023 386 1024
+ 17 386
= 1 4717
= 4717 1
s 4528
= 4720 186
refl 4454
law 4722
subst 4721 2929 5 2931 4723
addS 5 0
law 4725
subst 4719 4454 6 4724 4726
refl 4449
law 4728
subst 4718 4449 6 4727 4729
subst 2425 4449 4423 4716 4730
refl 7
law 4732
subst 4715 6 4423 4731 4733
subst 4693 4480 4699 4714 4734
subst 4700 7 4699 4735 4733
+ 5 387
+ 17 4423
= 4738 1
+ 17 387
= 4740 4710
+ 105 8
+ 5 106
= 4742 4743
all 4744
spec 34 5 635
spec 4745 386 4746
spec 4741 1 4747
subst 4739 4481 4699 4708 4748
= 4690 25
refl 4676
law 4751
subst 4750 186 387 4467 4752
subst 4691 4737 4699 4749 4753
subst 4691 4699 7 4736 4754
subst 4691 7 2929 4698 4755
mp 4677 4689 4756
mp 4628 4675 4757
mp 82 635 4758
intro 4759
gen 4760
mp 172 635 4761
intro 4762
dne 4763
intro 4764
gen 4765
mp 175 4673 4766
intro 4767
spec 1468 1 635
+ 399 5
= 4770 186
= 1 128
refl 25
law 4773
subst 4772 25 5 635 4774
subst 568 5 25 4775 2217
= 4770 1
+ 386 42
s 25
s 128
= 1 4780
= 4780 1
+ 42 386
+ 3420 386
= 4784 1
+ 1 4701
= 4737 4481
spec 34 1 635
spec 33 386 4788
spec 4787 17 4789
+ 1 4717
+ 5 4490
= 4792 8
spec 3456 386 3457
refl 4791
law 4795
subst 4793 4717 4701 4794 4796
+ 3420 1
= 4798 4743
spec 23 1 635
spec 22 17 4800
spec 4799 386 4801
subst 4785 4791 4786 4797 4802
subst 4785 4786 4778 4790 4803
s 42
= 1 4784
+ 42 0
s 4807
+ 3420 0
s 4809
= 4810 186
add0 42
law 4812
refl 4808
law 4814
subst 4811 4807 42 4813 4815
addS 42 0
law 4817
subst 4785 4808 4805 4816 4818
refl 4783
law 4820
subst 4806 4783 4805 4819 4821
= 4780 186
refl 4779
law 4824
subst 4823 25 42 3458 4825
subst 4782 4805 4783 4822 4826
subst 4782 4783 4778 4804 4827
subst 4781 4779 4778 4828 4825
+ 4473 5
= 4830 1
+ 386 128
= 4832 387
refl 4710
law 4834
subst 4833 25 42 3458 4835
= 4474 4426
spec 4483 17 4484
spec 4837 1 4838
subst 4831 4710 4778 4836 4839
= 4770 13
= 399 1
= 1 4490
= 4490 1
= 4495 186
refl 4720
law 4846
subst 4845 4528 17 4530 4847
addS 17 0
law 4849
subst 4844 4720 161 4848 4850
refl 4717
law 4852
subst 4843 4717 161 4851 4853
subst 4842 4717 4701 4794 4854
refl 162
law 4856
subst 4841 161 4701 4855 4857
subst 4777 4709 4778 4840 4858
subst 4777 4778 4779 4829 4859
subst 4771 25 5 4776 4860
mp 163 4769 4861
intro 4862
mp 1470 635 4863
intro 4864
gen 4865
mp 100 635 4866
intro 4867
dne 4868
intro 4869
gen 4870
gen 4871
mp 169 4768 4872
intro 4873
spec 123 1 635
+ 106 5
= 4876 18
= 3960 106
= 3807 105
imp 4878 4879
+ 288 17
+ 4881 1
= 4882 8
= 4881 5
imp 4883 4884
all 4885
spec 40 106 635
spec 4886 17 4887
spec 4880 5 4888
+ 3807 17
= 4890 1
+ 1 3420
+ 126 5
= 1 4893
= 4893 1
+ 3722 5
= 4896 1
+ 5 3455
spec 4745 1 4746
spec 32 105 4899
+ 17 3807
= 4901 25
refl 4743
law 4903
subst 4902 106 3455 4429 4904
+ 3722 1
+ 17 121
= 4906 4907
= 152 4742
all 4909
spec 23 5 635
spec 4910 105 4911
spec 4908 1 4912
subst 4897 4743 4898 4905 4913
subst 4897 4898 4892 4900 4914
= 4893 13
refl 152
law 4917
subst 4916 128 3420 3747 4918
subst 4895 4798 4892 4915 4919
subst 4894 152 4892 4920 4918
+ 3455 5
+ 5 120
+ 4923 17
= 4924 1
+ 1 128
+ 5 126
= 4927 8
refl 4926
law 4929
subst 4928 128 3420 3747 4930
+ 4923 1
+ 5 121
= 4932 4933
spec 22 105 4800
spec 4934 5 4935
subst 4925 4926 4892 4931 4936
= 4890 42
refl 4876
law 4939
subst 4938 106 3455 4429 4940
subst 4891 4922 4892 4937 4941
subst 4891 4892 152 4921 4942
subst 4891 152 18 635 4943
mp 4877 4889 4944
mp 107 4875 4945
intro 4946
mp 125 635 4947
intro 4948
gen 4949
mp 155 635 4950
intro 4951
dne 4952
intro 4953
gen 4954
gen 4955
gen 4956
mp 160 4874 4957
intro 4958
* 288 105
+ 4960 1
= 4961 139
imp 4962 82
all 4963
imp 4964 82
* 594 120
+ 4966 1
= 4967 4960
imp 4968 82
all 4969
imp 4970 82
+ 3021 324
+ 4960 4972
= 4973 139
spec 4969 4972 635
* 17 120
+ 4976 57
+ 4966 4977
= 4978 1014
+ 594 17
= 1 4980
refl 3971
law 4982
subst 4981 3971 120 635 4983
subst 958 120 3971 4984 1603
* 4980 5
+ 4976 4986
+ 4966 4987
* 4980 1
= 4988 4989
= 1 3807
refl 106
law 4992
subst 4991 106 17 635 4993
subst 541 17 106 4994 2188
= 4988 1
* 105 288
+ 3021 4997
+ 1664 4998
+ 57 4999
* 3971 106
* 4980 3807
= 1 5002
= 5002 1
+ 5 288
* 5005 3455
+ 17 594
* 5007 4923
= 5008 1
+ 57 3021
+ 1664 4997
+ 5010 5011
+ 3167 4976
* 120 594
+ 3162 5014
+ 5013 5015
= 5016 1
+ 3021 5011
+ 57 5018
+ 4976 5015
+ 3167 5020
+ 3167 1
= 5021 5022
+ 3162 1
+ 4976 5024
+ 4976 1
+ 3162 5026
= 5025 5027
+ 4997 8
+ 4997 1
+ 5 5030
= 5029 5031
all 5032
spec 34 3021 635
spec 5033 1664 5034
spec 5028 4997 5035
refl 5019
law 5037
subst 5023 5018 4999 5036 5038
+ 5013 1
+ 3167 5026
= 5040 5041
+ 3169 5
+ 5043 1
+ 3169 8
= 5044 5045
all 5046
spec 23 57 635
spec 5047 3021 5048
spec 5042 5011 5049
subst 5017 5019 5000 5039 5050
* 5 3455
* 288 3455
+ 5052 5053
* 17 4923
* 594 4923
+ 5055 5056
= 5057 1
+ 5010 5053
+ 5013 5056
= 5060 5040
= 5056 1
+ 291 4960
+ 647 4966
= 5064 1
+ 1664 4960
+ 3162 4966
= 5067 5024
= 649 3034
spec 59 288 635
spec 5069 105 5070
refl 5066
law 5072
subst 5068 4960 4997 5071 5073
+ 1 4966
= 5064 5075
spec 5069 1 5070
refl 5063
law 5078
subst 5076 291 1664 5077 5079
subst 5065 5066 5011 5074 5080
* 594 8
+ 647 649
= 5082 5083
spec 4252 1 4253
spec 5084 105 5085
subst 5062 5063 5011 5081 5086
refl 5059
law 5088
subst 5061 5053 5011 5087 5089
+ 1 5056
= 5057 5091
= 5055 1
+ 52 3021
+ 62 4976
+ 1 4976
= 5095 5096
= 63 1010
spec 59 5 635
spec 5098 1 5099
refl 5094
law 5101
subst 5097 52 57 5100 5102
* 105 8
+ 141 249
= 5104 5105
all 5106
spec 67 5 635
spec 5107 1 5108
spec 65 105 5109
subst 5093 5094 5010 5103 5110
refl 5054
law 5112
subst 5092 5052 5010 5111 5113
subst 5058 5059 5012 5090 5114
* 5007 1
+ 63 649
= 5116 5117
* 128 1
+ 249 52
= 5119 5120
all 5121
spec 73 5 635
spec 5122 288 5123
spec 5118 3455 5124
subst 5009 5054 5012 5115 5125
subst 5009 5012 5000 5051 5126
* 5005 106
* 5007 3807
= 5129 5116
refl 5128
law 5131
subst 5130 106 3455 4429 5132
* 1 3807
= 5002 5134
spec 3527 5 3528
refl 5001
law 5137
subst 5135 3971 5005 5136 5138
subst 5004 5128 5006 5133 5139
subst 5004 5006 5000 5127 5140
subst 5003 5001 5000 5141 5138
+ 1664 3021
+ 57 5143
+ 4997 5144
+ 3162 4976
+ 3167 5146
+ 5014 5147
= 5148 1
+ 4997 5143
+ 57 5150
+ 5014 5146
+ 3167 5152
= 5153 5022
= 5152 1
+ 4997 3021
+ 1664 5156
+ 5014 4976
+ 3162 5158
= 5159 5024
+ 5014 1
+ 1 5014
= 5161 5162
spec 15 4997 635
spec 5163 3021 5164
refl 5157
law 5166
subst 5160 5156 4998 5165 5167
+ 5014 5024
+ 3162 5161
= 5169 5170
* 288 668
+ 5172 8
+ 5172 1
+ 5 5174
= 5173 5175
all 5176
spec 34 4997 635
spec 5177 1664 5178
spec 5171 3021 5179
subst 5155 5157 4999 5168 5180
refl 5151
law 5182
subst 5154 5150 4999 5181 5183
+ 5014 5022
+ 3167 5161
= 5185 5186
spec 5177 57 5178
spec 5187 5143 5188
subst 5149 5151 5000 5184 5189
* 3971 1
+ 3021 5191
+ 4997 5192
+ 5014 4987
= 5194 5161
= 4987 1
+ 57 1664
+ 3021 5197
+ 3167 3162
+ 4976 5199
= 5200 1
+ 3021 1664
+ 57 5202
+ 4976 3162
+ 3167 5204
= 5205 5022
= 5026 5096
spec 15 3021 635
spec 5207 1664 5208
refl 5203
law 5210
subst 5206 5202 5143 5209 5211
+ 4976 5022
= 5213 5041
spec 5033 57 5034
spec 5214 1664 5215
subst 5201 5203 5144 5212 5216
= 4987 5026
= 4986 1
* 5005 1
* 5007 5
= 5221 1
+ 52 291
+ 62 647
= 5224 1
+ 57 291
+ 3167 647
= 5227 5022
refl 5226
law 5229
subst 5228 291 1664 5077 5230
= 5224 4221
refl 5223
law 5233
subst 5232 52 57 5100 5234
subst 5225 5226 5197 5231 5235
spec 5118 1 5124
subst 5222 5223 5197 5236 5237
= 4986 57
refl 5191
law 5240
subst 5239 3971 5005 5136 5241
subst 5219 5220 5197 5238 5242
refl 5192
law 5244
subst 5218 5191 5197 5243 5245
subst 5196 5198 5144 5217 5246
refl 5193
law 5248
subst 5195 5192 5144 5247 5249
+ 1 4987
= 4988 5251
+ 4960 5192
refl 5253
law 5254
subst 5252 4960 4997 5071 5255
subst 4996 5193 5145 5250 5256
subst 4996 5145 5000 5190 5257
subst 4996 5000 5001 5142 5258
subst 4990 106 17 4995 5259
subst 4979 3971 120 4985 5260
mp 4974 4975 5261
intro 5262
mp 4971 635 5263
intro 5264
gen 5265
mp 109 635 5266
intro 5267
dne 5268
mp 4965 635 5269
intro 5270
gen 5271
mp 124 635 5272
intro 5273
dne 5274
intro 5275
intro 5276
gen 5277
gen 5278
gen 5279
gen 5280
mp 151 4959 5281
intro 5282
+ 288 105
+ 5284 1
= 5285 126
imp 5286 82
all 5287
imp 5288 82
+ 594 120
+ 5290 1
= 5291 5284
imp 5292 82
all 5293
imp 5294 82
+ 5284 8
= 5296 126
spec 5293 8 635
+ 5290 18
= 5299 3455
+ 4980 1
= 5299 5301
= 5299 1
+ 105 288
+ 5 5304
+ 1 5305
+ 3971 106
+ 4980 3807
= 1 5308
= 5308 1
+ 5005 3455
+ 5007 4923
= 5312 1
+ 1 5304
+ 5 5314
spec 32 5304 4899
+ 288 3455
+ 5 5317
+ 594 4923
+ 17 5319
= 5320 25
= 5319 1
+ 1 5284
+ 5 5290
= 5324 8
spec 3527 105 3528
refl 5323
law 5327
subst 5325 5284 5304 5326 5328
+ 668 8
+ 5 3656
= 5330 5331
all 5332
spec 34 288 635
spec 5333 1 5334
spec 3411 105 5335
subst 5322 5323 5314 5329 5336
refl 5318
law 5338
subst 5321 5317 5314 5337 5339
+ 5007 1
+ 17 1453
= 5341 5342
spec 4910 288 4911
spec 5343 3455 5344
subst 5313 5318 5315 5340 5345
subst 5313 5315 5306 5316 5346
+ 5005 106
+ 5007 3807
= 5349 5341
refl 5348
law 5351
subst 5350 106 3455 4429 5352
+ 1 3807
= 5308 5354
refl 5307
law 5356
subst 5355 3971 5005 5136 5357
subst 5310 5348 5311 5353 5358
subst 5310 5311 5306 5347 5359
subst 5309 5307 5306 5360 5357
+ 5304 13
+ 120 594
+ 5363 3887
= 5364 1
+ 1 5005
+ 105 5366
+ 5 5007
+ 120 5368
= 5369 1
+ 105 5005
+ 1 5371
+ 120 5007
+ 5 5373
= 5374 8
+ 120 25
= 5376 4907
spec 4439 5 4440
spec 5377 288 5378
refl 5372
law 5380
subst 5375 5371 5305 5379 5381
+ 120 8
= 5383 4933
spec 4439 1 4440
spec 5384 5005 5385
subst 5370 5372 5306 5382 5386
+ 288 13
+ 105 5388
+ 594 3887
+ 120 5390
= 5391 121
= 5390 1
+ 1 3971
+ 5 4980
= 5395 8
refl 5394
law 5397
subst 5396 3971 5005 5136 5398
spec 3411 5 5335
subst 5393 5394 5366 5399 5400
refl 5389
law 5402
subst 5392 5388 5366 5401 5403
+ 5363 1
+ 120 1453
= 5405 5406
= 3972 4436
all 5408
spec 23 105 635
spec 5409 288 5410
spec 5407 13 5411
subst 5365 5389 5367 5404 5412
subst 5365 5367 5306 5387 5413
+ 5304 8
+ 5363 18
= 5416 5405
refl 5415
law 5418
subst 5417 8 13 3921 5419
+ 1 18
= 5299 5421
refl 5296
law 5423
subst 5422 5284 5304 5326 5424
subst 5303 5415 5362 5420 5425
subst 5303 5362 5306 5414 5426
subst 5303 5306 5307 5361 5427
subst 5302 106 17 4995 5428
subst 5300 3971 120 4985 5429
mp 5297 5298 5430
intro 5431
mp 5295 635 5432
intro 5433
gen 5434
mp 109 635 5435
intro 5436
dne 5437
mp 5289 635 5438
intro 5439
gen 5440
mp 124 635 5441
intro 5442
dne 5443
intro 5444
intro 5445
gen 5446
gen 5447
gen 5448
gen 5449
mp 138 5283 5450
intro 5451
= 121 17
imp 5453 82
all 5454
imp 5455 82
= 5383 17
spec 1450 8 635
+ 288 18
= 5459 1
= 5459 13
= 1 4881
refl 3807
law 5463
subst 5462 3807 105 635 5464
refl 105
law 5466
subst 795 105 3807 5465 5467
+ 1 4923
+ 4881 5
= 1 5470
= 5470 1
+ 17 288
+ 5473 5
= 5474 1
+ 5 1589
spec 32 120 4899
+ 17 3971
= 5478 25
spec 3154 1 3155
refl 4933
law 5481
subst 5479 121 1589 5480 5482
+ 5473 1
+ 17 1448
= 5484 5485
spec 4910 120 4911
spec 5486 1 5487
subst 5475 4933 5476 5483 5488
subst 5475 5476 5469 5477 5489
= 5470 13
spec 3154 5 3155
refl 3960
law 5493
subst 5491 3807 4923 5492 5494
subst 5472 4932 5469 5490 5495
subst 5471 3960 5469 5496 5494
+ 120 13
+ 288 3887
= 5499 1
+ 5 4881
= 5501 8
refl 5354
law 5503
subst 5502 3807 4923 5492 5504
spec 3412 1 3413
spec 4438 5 5506
subst 5500 5354 5469 5505 5507
= 5459 1448
refl 5383
law 5510
subst 5509 8 13 3921 5511
subst 5460 5498 5469 5508 5512
subst 5460 5469 3960 5497 5513
subst 5461 3807 105 5468 5514
subst 5460 106 17 4995 5515
mp 5457 5458 5516
intro 5517
mp 1452 635 5518
intro 5519
gen 5520
mp 109 635 5521
intro 5522
dne 5523
mp 5456 635 5524
intro 5525
gen 5526
mp 109 635 5527
intro 5528
dne 5529
intro 5530
intro 5531
gen 5532
gen 5533
gen 5534
mp 119 5452 5535
intro 5536
= 2929 1
spec 99 0 635
= 4528 1
subst 5540 5 1 635 2931
mp 5538 5539 5541
intro 5542
intro 5543
gen 5544
gen 5545
mp 104 5537 5546
intro 5547
spec 93 1 635
mp 3 5549 1122
intro 5550
gen 5551
mp 96 5548 5552
intro 5553
= 4452 1
spec 88 0 635
mp 5555 5556 4457
intro 5557
gen 5558
mp 91 5554 5559
intro 5560
* 1 0
= 5562 0
spec 83 0 635
mul0 1
law 5565
mp 5563 5564 5566
intro 5567
gen 5568
mp 86 5561 5569
intro 5570
* 62 186
* 5 186
* 17 5573
= 5572 5574
imp 77 5575
all 5576
* 52 0
* 5 5562
= 5578 5579
ind 77
* 62 0
= 5582 1
= 873 63
= 1 2129
refl 5562
law 5586
subst 5585 5562 0 5566 5587
refl 2129
law 5589
subst 5584 0 5562 5588 5590
= 1 873
mul0 5
law 5593
subst 5592 2129 0 5594 5590
subst 1088 2129 5579 5591 5595
mul0 52
law 5597
subst 5583 0 5579 5596 5598
mp 5580 5581 5599
* 447 6
= 5601 1
+ 75 62
* 447 5
+ 5604 447
= 5605 1
+ 76 62
* 105 62
+ 5608 447
= 5609 1
+ 52 5
* 17 5611
+ 62 17
* 105 5613
= 5614 249
* 17 6
= 1 5616
mulS 5 1
law 5618
refl 5573
law 5620
subst 5617 5573 5611 5619 5621
refl 5612
law 5623
subst 5615 5611 5573 5622 5624
= 1 5614
* 105 422
+ 5608 249
= 5627 5628
* 120 8
+ 322 324
= 5630 5631
all 5632
spec 67 17 635
spec 5633 52 5634
spec 5629 5 5635
subst 5626 5612 5607 5636 5624
subst 5610 5612 5574 5625 5637
+ 1 447
= 5605 5639
refl 5603
law 5641
subst 5640 75 76 635 5642
subst 5606 5607 5574 5638 5643
mulS 62 1
law 5645
subst 5602 5603 5574 5644 5646
intro 5647
gen 5648
mp 5577 5600 5649
gen 5650
gen 5651
mp 80 5571 5652
intro 5653
* 3931 5
= 5655 1
* 1 18
* 5 3931
= 5658 1
+ 1010 57
+ 3021 3167
= 5661 1
+ 63 57
+ 141 3167
= 5664 833
spec 59 1 635
spec 58 5 5666
refl 5663
law 5668
subst 5665 57 52 5667 5669
+ 1 3167
= 5661 5671
spec 58 17 5666
refl 5660
law 5674
subst 5672 1010 63 5673 5675
subst 5662 5663 70 5670 5676
* 5 106
+ 3021 52
= 5678 5679
spec 67 1 635
spec 66 17 5681
spec 5680 5 5682
subst 5659 5660 70 5677 5683
* 3931 1
* 1 3931
= 5685 5686
spec 59 18 635
spec 5687 1 5688
subst 5656 5657 70 5684 5689
gen 5690
gen 5691
gen 5692
mp 74 5654 5693
intro 5694
* 17 4676
* 17 186
+ 62 5697
= 5696 5698
imp 65 5699
all 5700
* 5 4452
+ 52 2129
= 5702 5703
ind 65
* 17 2929
= 5706 1
= 62 1
+ 52 0
+ 62 0
= 5710 422
refl 5709
law 5712
subst 5711 0 2129 5595 5713
= 1 5710
add0 52
law 5716
subst 5715 5709 52 5717 5713
subst 5708 5709 5703 5714 5718
= 5706 63
refl 5702
law 5721
subst 5720 4452 1 4457 5722
subst 5707 52 5703 5719 5723
mp 5704 5705 5724
* 105 4690
= 5726 1
* 17 9
s 18
* 105 5729
= 5730 1
+ 61 17
* 105 18
+ 5733 105
= 5734 1
+ 64 17
+ 447 141
+ 5737 105
= 5738 1
+ 63 17
+ 62 5740
+ 141 105
+ 447 5742
= 5743 448
* 105 6
= 1 5745
mulS 17 1
law 5747
refl 5697
law 5749
subst 5746 5697 5740 5748 5750
refl 5741
law 5752
subst 5744 5740 5697 5751 5753
+ 5737 1
+ 447 833
= 5755 5756
+ 1183 1
+ 513 8
= 5758 5759
all 5760
spec 23 62 635
spec 5761 63 5762
spec 5757 17 5763
subst 5739 5741 5698 5754 5764
= 5734 3455
refl 5732
law 5767
subst 5766 61 64 635 5768
subst 5735 5736 5698 5765 5769
mulS 17 8
law 5771
subst 5731 5732 5698 5770 5772
= 5726 249
addS 5 1
law 5775
refl 5696
law 5777
subst 5774 4676 9 5776 5778
subst 5727 5728 5698 5773 5779
intro 5780
gen 5781
mp 5701 5725 5782
gen 5783
gen 5784
mp 68 5695 5785
intro 5786
* 186 5
= 5573 5788
imp 58 5789
all 5790
= 5562 48
ind 58
= 2129 1
= 1 1125
spec 49 1 635
refl 48
law 5797
subst 5795 48 0 5796 5798
subst 5794 0 48 5799 5566
mp 5792 5793 5800
= 5616 1
= 5613 1
+ 57 5
* 6 17
= 1 5805
spec 55 1 635
spec 54 5 5807
refl 5788
law 5809
subst 5806 5788 5804 5808 5810
= 5613 42
refl 5611
law 5813
subst 5812 52 57 635 5814
subst 5803 5804 5788 5811 5815
subst 5802 5611 5788 5816 5619
intro 5817
gen 5818
mp 5791 5801 5819
gen 5820
mp 60 5787 5821
intro 5822
* 6 186
+ 5573 186
= 5824 5825
imp 54 5826
all 5827
+ 5562 0
= 2356 5829
ind 54
= 2360 1
+ 2129 0
= 1 5833
add0 5562
law 5835
refl 5829
law 5837
subst 5834 5829 5562 5836 5838
subst 1088 5562 5829 5839 5588
subst 5832 0 5829 5840 2364
mp 5830 5831 5841
* 161 6
= 5843 1
+ 1487 161
= 5845 1
+ 53 6
+ 62 5
+ 5848 161
= 5849 1
+ 53 5
s 5851
+ 5848 17
s 5853
= 5854 1
+ 5611 1
s 5856
+ 5613 5
s 5858
= 5859 1
+ 5611 186
+ 5613 6
= 5862 4678
refl 5861
law 5864
subst 5863 5611 5573 5622 5865
= 1 5862
addS 5611 1
law 5868
subst 5867 5861 5857 5869 5865
subst 5860 5861 5825 5866 5870
= 5854 186
+ 5848 1
+ 422 5
= 5873 5874
+ 1113 1
+ 448 5
= 5876 5877
all 5878
spec 29 52 635
spec 5879 1 5880
spec 5875 5 5881
refl 5852
law 5883
subst 5872 5851 5856 5882 5884
subst 5855 5857 5825 5871 5885
addS 53 5
law 5887
subst 5850 5852 5825 5886 5888
= 5845 4682
subst 5890 51 53 635 2495
subst 5846 5847 5825 5889 5891
mulS 6 1
law 5893
subst 5844 2493 5825 5892 5894
intro 5895
gen 5896
mp 5828 5842 5897
gen 5898
mp 56 5823 5899
intro 5900
* 0 186
= 5902 0
imp 49 5903
all 5904
* 0 0
= 5906 0
ind 49
mul0 0
law 5909
mp 5907 5908 5910
* 0 6
= 5912 1
+ 48 0
+ 1125 0
= 5915 1
add0 48
law 5917
subst 5916 48 0 635 5918
mulS 0 1
law 5920
subst 5913 5914 0 5919 5921
intro 5922
gen 5923
mp 5905 5911 5924
mp 50 5901 5925
intro 5926
= 106 25
= 105 17
imp 5928 5929
= 121 8
imp 5931 1202
all 5932
spec 40 17 635
spec 5933 5 5934
spec 5930 1 5935
= 128 1
= 3420 1
spec 14 5 4447
subst 5938 13 8 5939 635
subst 5937 42 8 5940 3458
mp 36 5936 5941
intro 5942
gen 5943
gen 5944
gen 5945
mp 47 5927 5946
intro 5947
+ 17 186
= 5949 4676
imp 5950 37
imp 38 5951
all 5952
= 2929 4452
imp 5954 97
ind 38
subst 5540 4452 1 4457 635
subst 529 2929 1 5957 4697
intro 5958
mp 5955 5956 5959
= 4779 9
inj 25 8
law 5962
+ 105 6
= 5964 1
subst 5965 4676 9 5776 635
= 1 5964
addS 17 1
law 5968
refl 5949
law 5970
subst 5967 5949 4779 5969 5971
subst 4782 5949 9 5966 5972
mp 5961 5963 5973
mp 36 635 5974
intro 5975
intro 5976
gen 5977
mp 5953 5960 5978
gen 5979
gen 5980
mp 41 5948 5981
intro 5982
+ 105 18
= 5984 1
+ 3931 5
= 5986 1
+ 3887 1
+ 4026 1
+ 17 106
= 5989 5990
spec 4910 17 4911
spec 5991 1 5992
= 5986 13
spec 3456 5 3457
refl 19
law 5996
subst 5994 18 3887 5995 5997
subst 5987 5988 31 5993 5998
= 1 5986
+ 3931 1
+ 105 25
= 6001 6002
= 3960 5383
all 6004
spec 23 17 635
spec 6005 5 6006
spec 6003 1 6007
subst 6000 19 20 6008 5997
subst 5985 19 31 5999 6009
gen 6010
gen 6011
gen 6012
mp 35 5983 6013
intro 6014
+ 17 13
+ 128 17
= 1 6017
spec 6005 1 6006
spec 4909 5 6019
refl 26
law 6021
subst 6018 26 6016 6020 6022
= 5984 106
refl 20
law 6025
subst 6024 8 13 3921 6026
subst 5985 6016 26 6023 6027
subst 5987 20 26 6028 6008
gen 6029
gen 6030
gen 6031
mp 30 6015 6032
intro 6033
+ 18 186
+ 17 4676
= 6035 6036
imp 21 6037
all 6038
+ 8 0
+ 5 4452
= 6040 6041
ind 21
+ 18 0
= 6044 1
= 18 25
= 1 2929
refl 4452
law 6048
subst 6047 4452 1 4457 6049
refl 8
law 6051
subst 6046 1 4452 6050 6052
add0 8
law 6054
subst 6045 8 6041 6053 6055
mp 6042 6043 6056
+ 3931 6
= 6058 1
s 19
s 5986
= 6061 1
s 20
s 5984
= 6064 1
+ 17 9
+ 105 5729
= 6067 106
= 1 4690
subst 6069 4676 9 5776 4752
refl 6066
law 6071
subst 6068 9 4676 6070 6072
= 1 6067
addS 17 8
law 6075
subst 6074 6066 6063 6076 6072
subst 6065 6066 6036 6073 6077
= 6061 186
refl 6060
law 6080
subst 6079 19 20 635 6081
subst 6062 6063 6036 6078 6082
addS 18 1
law 6084
subst 6059 6060 6036 6083 6085
intro 6086
gen 6087
mp 6039 6057 6088
gen 6089
gen 6090
mp 24 6034 6091
intro 6092
+ 186 5
= 4676 6094
imp 14 6095
all 6096
= 4452 2
ind 14
= 1 3961
refl 2
law 6101
subst 6100 2 1 1122 6102
subst 5538 1 2 6103 4457
mp 6098 6099 6104
= 5729 1
s 13
+ 6 17
= 1 6108
spec 11 1 635
spec 10 5 6110
refl 6094
law 6112
subst 6109 6094 6107 6111 6113
= 5729 186
refl 9
law 6116
subst 6115 8 13 635 6117
subst 6106 6107 6094 6114 6118
subst 4691 9 6094 6119 5776
intro 6120
gen 6121
mp 6097 6105 6122
gen 6123
mp 16 6093 6124
intro 6125
+ 6 186
s 4676
= 6127 6128
imp 10 6129
all 6130
+ 186 0
= 6132 4453
ind 10
+ 6 0
= 6135 1
subst 4630 1 4452 6050 4652
add0 186
law 6138
subst 6136 186 4453 6137 6139
mp 6133 6134 6140
+ 161 6
= 6142 1
s 7
s 4692
= 6145 1
s 9
s 5729
= 6148 186
refl 6147
law 6150
subst 6149 9 4676 6070 6151
= 6145 186
refl 6144
law 6154
subst 6153 7 9 635 6155
subst 6146 6147 6128 6152 6156
addS 6 1
law 6158
subst 6143 6144 6128 6157 6159
intro 6160
gen 6161
mp 6131 6141 6162
gen 6163
mp 12 6126 6164
intro 6165
+ 0 186
= 6167 186
imp 3 6168
all 6169
+ 0 0
= 6171 0
ind 3
add0 0
law 6174
mp 6172 6173 6175
+ 0 6
= 6177 1
s 2
s 3961
= 6180 186
refl 6179
law 6182
subst 6181 2 1 635 6183
addS 0 1
law 6185
subst 6178 6179 186 6184 6186
intro 6187
gen 6188
mp 6170 6176 6189
mp 4 6166 6190"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = n1))))) → (((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) :=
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
