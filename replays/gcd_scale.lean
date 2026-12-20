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
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
* 14 0
* 38 1
* 14 3
= 39 40
imp 41 5
all 42
imp 43 5
* 14 9
= 39 45
imp 46 5
all 47
imp 48 5
* 0 16
= 15 50
imp 51 5
all 52
imp 53 5
* 0 3
= 15 55
imp 56 5
all 57
imp 58 5
* 0 9
= 15 60
imp 61 5
all 62
imp 63 5
imp 59 64
imp 54 65
all 66
imp 67 5
imp 49 68
imp 69 5
imp 70 5
imp 44 71
imp 72 5
imp 37 73
all 74
all 75
all 76
all 77"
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
= 67 5
imp 233 86
all 234
imp 235 86
* 114 17
* 237 1
= 238 150
imp 239 86
all 240
imp 241 86
imp 236 242
all 243
all 244
all 245
imp 218 86
all 247
imp 248 86
imp 249 193
all 250
= 56 17
imp 252 86
all 253
imp 254 86
imp 255 255
imp 94 256
all 257
imp 258 86
imp 89 259
imp 260 86
imp 261 86
imp 94 262
imp 263 86
all 264
+ 51 1
= 266 5
imp 267 86
all 268
imp 269 86
imp 270 199
all 271
= 266 6
imp 273 86
all 274
imp 275 86
all 276
s 114
= 7 278
imp 279 86
all 280
imp 281 86
* 278 1
+ 283 5
= 284 17
imp 285 86
all 286
imp 287 86
imp 288 86
imp 282 289
imp 290 86
imp 291 86
all 292
imp 293 86
all 294
all 295
= 7 114
imp 297 86
all 298
imp 299 86
+ 66 1
= 301 114
imp 302 86
imp 300 303
imp 304 86
imp 305 86
all 306
imp 307 86
imp 308 86
all 309
imp 310 86
imp 270 311
all 312
all 313
= 17 0
= 1 114
imp 315 316
= 266 114
imp 318 86
all 319
imp 320 86
* 114 1
+ 322 5
= 323 129
imp 324 86
all 325
imp 326 86
imp 327 86
imp 300 328
imp 329 86
imp 321 330
imp 331 86
imp 317 332
imp 333 86
imp 305 334
all 335
all 336
all 337
all 338
= 5 0
= 1 17
imp 340 341
= 266 17
imp 343 86
all 344
imp 345 86
= 7 17
imp 347 86
all 348
imp 349 86
+ 67 5
= 351 114
imp 352 86
all 353
imp 354 86
imp 355 86
imp 350 356
imp 357 86
imp 346 358
imp 359 86
imp 342 360
imp 361 86
imp 362 86
all 363
imp 364 86
all 365
all 366
imp 175 110
all 368
all 369
= 56 114
imp 371 86
all 372
imp 373 86
= 56 129
imp 375 86
all 376
imp 377 86
imp 374 255
imp 378 379
all 380
imp 381 86
imp 255 382
imp 383 86
imp 384 86
imp 374 385
imp 386 86
imp 378 255
imp 374 388
all 389
imp 390 86
imp 374 391
imp 392 86
imp 393 86
imp 255 394
imp 395 86
imp 387 396
all 397
all 398
all 399
= 322 17
imp 401 86
all 402
imp 403 86
= 322 18
imp 405 86
all 406
imp 407 86
= 322 5
imp 409 86
all 410
imp 411 86
imp 408 412
imp 404 413
all 414
all 415
all 416
imp 408 404
imp 412 418
all 419
all 420
all 421
+ 17 150
+ 0 322
= 423 424
imp 425 86
all 426
imp 427 86
imp 428 86
all 429
imp 430 86
imp 431 236
all 432
all 433
v n5
* 435 5
+ 129 436
* 435 1
+ 114 438
= 437 439
imp 440 86
all 441
imp 442 86
imp 443 86
all 444
imp 445 86
+ 114 436
+ 17 438
= 447 448
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
= 437 448
imp 456 86
all 457
imp 458 86
imp 459 86
all 460
imp 461 86
imp 455 462
imp 446 463
all 464
all 465
all 466
all 467
* 129 5
+ 114 469
* 129 1
+ 17 471
= 470 472
imp 473 86
all 474
imp 475 86
imp 476 86
all 477
imp 478 86
+ 17 469
+ 114 471
= 480 481
imp 482 86
all 483
imp 484 86
imp 485 86
all 486
imp 487 86
imp 479 488
all 489
all 490
all 491
= 471 114
imp 493 86
all 494
imp 495 86
imp 479 455
imp 496 497
all 498
all 499
all 500
all 501
imp 236 431
all 503
all 504
= 56 435
imp 506 86
all 507
imp 508 86
imp 509 255
imp 378 510
all 511
imp 512 86
imp 378 513
imp 514 86
imp 515 86
imp 374 516
imp 517 86
imp 374 510
all 519
imp 520 86
imp 378 521
imp 522 86
imp 523 86
imp 255 524
imp 525 86
imp 518 526
imp 446 527
all 528
all 529
all 530
all 531
imp 315 340
= 7 129
imp 534 86
all 535
imp 536 86
+ 237 1
= 538 129
imp 539 86
imp 537 540
imp 541 86
imp 542 86
all 543
imp 544 86
imp 321 545
imp 546 86
imp 533 547
imp 548 86
imp 305 549
all 550
all 551
all 552
all 553
imp 340 193
imp 346 308
imp 556 86
imp 555 557
imp 558 86
imp 559 86
all 560
imp 561 86
all 562
all 563
imp 202 350
all 565
all 566
s 129
+ 568 1
s 435
= 569 570
imp 571 86
all 572
imp 573 86
* 568 5
+ 575 114
= 576 435
* 568 1
+ 578 17
= 579 435
imp 580 206
imp 577 581
imp 574 582
all 583
all 584
all 585
all 586
all 587
all 588
+ 278 1
= 590 435
imp 591 86
all 592
imp 593 86
* 129 114
+ 595 17
= 596 435
imp 597 86
imp 594 598
imp 599 86
= 7 435
imp 601 86
all 602
imp 603 86
+ 469 1
= 605 435
imp 606 86
imp 604 607
imp 608 86
= 114 5
= 17 1
imp 611 86
imp 610 612
imp 613 86
imp 609 614
imp 600 615
all 616
all 617
all 618
all 619
all 620
all 621
imp 334 305
imp 549 623
imp 321 624
all 625
all 626
all 627
all 628
imp 334 302
imp 549 630
all 631
all 632
all 633
all 634
+ 129 322
= 423 636
imp 637 86
all 638
imp 639 86
imp 640 86
all 641
imp 642 86
imp 362 643
all 644
all 645
all 646
= 114 0
= 5 17
imp 648 649
= 266 129
imp 651 86
all 652
imp 653 86
= 171 129
imp 655 86
all 656
imp 657 86
+ 471 17
= 659 114
imp 660 86
all 661
imp 662 86
imp 663 86
imp 658 664
imp 665 86
imp 654 666
imp 667 86
imp 650 668
imp 669 86
imp 509 388
all 671
imp 672 86
imp 374 673
imp 674 86
imp 675 86
imp 378 676
imp 677 86
imp 526 678
imp 670 679
all 680
all 681
all 682
all 683
= 25 114
imp 685 86
all 686
imp 687 86
imp 387 86
all 689
imp 690 86
imp 688 691
all 692
all 693
all 694
all 691
all 696
imp 236 412
imp 404 698
all 699
all 700
all 701
imp 315 86
imp 242 236
imp 703 704
all 705
all 706
all 707
= 322 435
imp 709 86
all 710
imp 711 86
= 322 129
imp 713 86
all 714
imp 715 86
v n6
= 56 717
imp 718 86
all 719
imp 720 86
imp 509 378
imp 721 722
all 723
imp 724 86
imp 716 725
imp 726 86
imp 727 86
imp 712 728
imp 729 86
* 17 435
= 56 731
imp 732 86
all 733
imp 734 86
* 17 129
= 56 736
imp 737 86
all 738
imp 739 86
* 17 114
= 56 741
imp 742 86
all 743
imp 744 86
imp 740 745
imp 735 746
imp 730 747
all 748
all 749
all 750
all 751
all 752
* 5 17
* 754 1
* 5 114
= 755 756
imp 757 86
all 758
imp 759 86
all 747
imp 761 86
imp 760 762
imp 763 86
* 5 129
= 755 765
imp 766 86
all 767
imp 768 86
hyp
= 67 129
imp 771 86
all 772
imp 773 86
* 741 1
= 775 66
imp 776 86
all 777
imp 778 86
imp 412 779
spec 245 1 770
spec 244 5 781
spec 780 114 782
= 67 114
imp 784 86
all 785
imp 786 86
imp 378 374
imp 509 788
all 789
imp 790 86
imp 787 791
imp 792 86
imp 793 86
imp 774 794
mp 774 770 770
intro 796
intro 797
mp 795 770 798
intro 799
dne 800
mp 774 783 801
mp 769 770 802
spec 780 17 782
mp 793 770 770
intro 805
intro 806
mp 795 770 807
intro 808
dne 809
mp 787 770 770
intro 811
intro 812
mp 792 810 813
intro 814
dne 815
mp 787 804 816
mp 760 770 817
= 471 717
imp 819 86
all 820
imp 821 86
= 471 435
imp 823 86
all 824
imp 825 86
v n7
= 56 827
imp 828 86
all 829
imp 830 86
imp 721 509
imp 831 832
all 833
imp 834 86
imp 826 835
imp 836 86
imp 837 86
imp 822 838
imp 839 86
* 114 717
= 56 841
imp 842 86
all 843
imp 844 86
* 114 435
= 56 846
imp 847 86
all 848
imp 849 86
* 114 129
= 56 851
imp 852 86
all 853
imp 854 86
imp 850 855
imp 845 856
imp 840 857
= 438 827
imp 859 86
all 860
imp 861 86
= 438 717
imp 863 86
all 864
imp 865 86
v n8
= 56 867
imp 868 86
all 869
imp 870 86
imp 831 721
imp 871 872
all 873
imp 874 86
imp 866 875
imp 876 86
imp 877 86
imp 862 878
imp 879 86
* 17 827
= 56 881
imp 882 86
all 883
imp 884 86
* 17 717
= 56 886
imp 887 86
all 888
imp 889 86
imp 890 735
imp 885 891
imp 880 892
all 893
= 322 867
imp 895 86
all 896
imp 897 86
= 322 827
imp 899 86
all 900
imp 901 86
v n9
= 56 903
imp 904 86
all 905
imp 906 86
imp 871 378
imp 907 908
all 909
imp 910 86
imp 902 911
imp 912 86
imp 913 86
imp 898 914
imp 915 86
* 17 867
= 56 917
imp 918 86
all 919
imp 920 86
imp 885 745
imp 921 922
imp 916 923
all 924
all 925
= 322 903
imp 927 86
all 928
imp 929 86
v n10
= 56 931
imp 932 86
all 933
imp 934 86
imp 935 722
all 936
imp 937 86
imp 716 938
imp 939 86
imp 940 86
imp 930 941
imp 942 86
* 17 903
= 56 944
imp 945 86
all 946
imp 947 86
imp 948 746
imp 943 949
all 950
all 951
all 952
spec 752 129 770
spec 953 114 954
spec 926 17 955
spec 894 5 956
spec 858 1 957
mp 730 958 770
mp 735 959 770
mp 740 960 770
intro 961
intro 962
gen 963
mp 761 818 964
intro 965
mp 764 803 966
intro 967
intro 968
gen 969
gen 970
gen 971
gen 972
intro 973
imp 340 86
* 129 827
= 56 976
imp 977 86
all 978
imp 979 86
* 129 717
= 56 981
imp 982 86
all 983
imp 984 86
imp 985 255
imp 980 986
all 987
imp 988 86
imp 850 989
imp 990 86
imp 991 86
imp 845 992
imp 993 86
imp 994 86
all 995
* 435 867
= 56 997
imp 998 86
all 999
imp 1000 86
imp 1001 379
all 1002
imp 1003 86
imp 255 1004
imp 1005 86
imp 1006 86
imp 980 1007
imp 1008 86
imp 1009 86
all 1010
imp 1011 86
spec 696 765 770
spec 1012 756 1013
= 67 851
imp 1015 86
all 1016
imp 1017 86
= 322 846
imp 1019 86
all 1020
imp 1021 86
= 322 841
imp 1023 86
all 1024
imp 1025 86
mp 991 770 770
intro 1027
intro 1028
mp 993 770 1029
intro 1030
dne 1031
mp 988 770 770
intro 1033
intro 1034
mp 990 1032 1035
intro 1036
dne 1037
spec 987 17 1038
= 731 731
spec 1024 435 770
refl 731
law 1042
mp 1040 1041 1043
intro 1044
mp 1026 1039 1045
= 736 736
spec 1020 129 770
refl 736
law 1049
mp 1047 1048 1050
intro 1051
mp 1022 1046 1052
* 129 435
= 322 1054
imp 1055 86
all 1056
imp 1057 86
= 67 1054
imp 1059 86
all 1060
imp 1061 86
= 471 5
imp 1063 86
all 1064
imp 1065 86
imp 412 1066
imp 496 1067
= 438 17
imp 1069 86
all 1070
imp 1071 86
= 438 5
imp 1073 86
all 1074
imp 1075 86
imp 236 1076
imp 1072 1077
all 1078
spec 701 17 770
spec 1079 5 1080
spec 1068 851 1081
= 322 981
imp 1083 86
all 1084
imp 1085 86
= 322 976
imp 1087 86
all 1088
imp 1089 86
* 435 827
= 56 1091
imp 1092 86
all 1093
imp 1094 86
imp 1095 374
imp 1001 1096
= 67 981
imp 1098 86
all 1099
imp 1100 86
all 1097
imp 1102 86
imp 1101 1103
= 67 976
imp 1105 86
all 1106
imp 1107 86
imp 1104 86
imp 1109 86
imp 1108 1110
mp 1109 770 770
intro 1112
intro 1113
mp 1111 770 1114
intro 1115
dne 1116
mp 1102 770 770
intro 1118
intro 1119
mp 1104 1117 1120
intro 1121
dne 1122
spec 1097 17 1123
mp 1090 1124 770
mp 1086 1125 770
mp 404 1082 1126
* 435 717
= 56 1128
imp 1129 86
all 1130
imp 1131 86
* 435 17
* 1133 1
= 1134 436
imp 1135 86
all 1136
imp 1137 86
imp 236 1138
* 717 17
* 1140 1
* 717 5
= 1141 1142
imp 1143 86
all 1144
imp 1145 86
imp 236 1146
all 1147
spec 245 114 770
spec 1148 1 1149
spec 1139 129 1150
mp 877 770 770
intro 1152
intro 1153
mp 879 770 1154
intro 1155
dne 1156
mp 874 770 770
intro 1158
intro 1159
mp 876 1157 1160
intro 1161
dne 1162
spec 873 1 1163
* 469 1
= 1165 976
imp 1166 86
all 1167
imp 1168 86
imp 648 86
= 129 0
imp 1171 86
imp 1138 236
imp 1172 1173
= 435 0
imp 1175 86
imp 1146 236
imp 1176 1177
all 1178
spec 707 114 770
spec 1179 1 1180
spec 1174 717 1181
mp 1170 1182 770
= 1 469
refl 322
law 1185
subst 1184 322 5 770 1186
mp 1108 770 770
intro 1188
intro 1189
mp 1111 770 1190
intro 1191
dne 1192
subst 1001 5 322 1187 1193
mp 1169 1183 1194
mp 831 1164 1195
= 1165 981
imp 1197 86
all 1198
imp 1199 86
spec 1174 435 1181
mp 1170 1201 770
mp 1101 770 770
intro 1203
intro 1204
mp 1104 1117 1205
intro 1206
dne 1207
subst 1095 5 322 1187 1208
mp 1200 1202 1209
mp 721 1196 1210
mp 509 1151 1211
subst 1132 322 5 770 1212
mp 1062 1127 1213
mp 1058 770 1214
intro 1215
gen 1216
mp 411 1053 1217
intro 1218
dne 1219
mp 1018 770 1220
intro 1221
gen 1222
mp 996 1014 1223
intro 1224
dne 1225
mp 745 770 1226
intro 1227
= 1 741
* 1 114
= 1230 0
refl 5
law 1232
subst 341 5 0 770 1233
spec 49 17 770
subst 1231 0 5 1234 1235
refl 754
law 1237
subst 1229 754 0 1236 1238
spec 94 1 770
subst 236 0 754 1239 1240
mp 745 770 1241
intro 1242
mp 975 1228 1243
intro 1244
dne 1245
intro 1246
intro 1247
intro 1248
gen 1249
gen 1250
gen 1251
gen 1252
gen 1253
mp 753 974 1254
intro 1255
spec 402 1 770
= 129 195
imp 1258 86
all 1259
spec 200 114 770
mp 1170 1261 770
= 150 17
* 150 195
= 1264 222
* 148 195
* 114 195
= 1266 1267
= 148 114
imp 1268 1269
* 435 114
* 1271 195
= 1272 223
= 1271 5
imp 1273 1274
all 1275
spec 231 150 770
spec 1276 17 1277
spec 1270 1 1278
* 148 1
= 1280 322
* 148 435
= 1282 1
* 595 5
* 435 129
* 1285 17
= 1286 1
* 1 435
= 438 1288
spec 63 129 770
spec 1289 17 1290
subst 1287 148 736 1291 770
* 5 851
= 1 1286
* 851 5
* 1054 17
= 1296 1
* 114 765
* 129 731
= 1299 1
* 756 129
* 736 1
* 17 471
= 1302 1303
* 150 1
* 114 56
= 1305 1306
all 1307
spec 83 5 770
spec 1308 114 1309
spec 1304 129 1310
* 150 129
= 1282 1288
* 1 129
= 471 1314
spec 63 114 770
spec 1315 5 1316
refl 1312
law 1318
subst 1313 150 756 1317 1319
= 1 1282
* 129 67
= 1280 1322
* 436 1
* 435 56
= 1324 1325
all 1326
spec 83 114 770
spec 1327 5 1328
spec 1323 129 1329
subst 1321 1312 1298 1330 1319
subst 1300 1312 1301 1320 1331
subst 1300 1301 1293 1311 1332
* 114 469
* 129 1133
= 1335 471
spec 1289 5 1290
refl 1334
law 1338
subst 1336 469 765 1337 1339
* 1054 1
* 129 438
= 1341 1342
spec 1327 129 1328
spec 1343 5 1344
subst 1297 1334 1298 1340 1345
subst 1297 1298 1293 1333 1346
* 1 17
= 1286 1348
spec 1289 114 1290
refl 1284
law 1351
subst 1349 595 851 1350 1352
subst 1287 1295 1293 1347 1353
subst 1294 1284 1293 1354 1352
subst 1283 1301 1293 1311 1320
subst 1283 1293 1284 1355 1356
subst 1283 1284 736 1292 1357
subst 1281 129 195 770 1358
mp 1265 1279 1359
mp 1263 770 1360
intro 1361
gen 1362
mp 1260 1262 1363
intro 1364
dne 1365
mp 233 1257 1366
intro 1367
mp 404 770 1368
intro 1369
gen 1370
mp 241 770 1371
intro 1372
dne 1373
intro 1374
intro 1375
gen 1376
gen 1377
gen 1378
mp 708 1256 1379
intro 1380
= 471 17
imp 1382 86
all 1383
imp 1384 86
= 438 114
imp 1386 86
all 1387
imp 1388 86
* 129 56
= 1390 17
spec 1387 56 770
* 435 66
= 1393 1
* 1133 5
= 1395 1
= 1395 61
refl 1165
law 1398
subst 1397 469 114 770 1399
subst 1396 322 17 770 1400
= 1 1395
* 435 67
= 1134 1403
* 1142 1
* 717 56
= 1405 1406
all 1407
spec 83 129 770
spec 1408 5 1409
spec 1404 1 1410
subst 1402 1165 1390 1411 1399
subst 1394 1165 17 1401 1412
mp 1391 1392 1413
intro 1414
mp 1389 770 1415
intro 1416
gen 1417
mp 403 770 1418
intro 1419
dne 1420
mp 1385 770 1421
intro 1422
gen 1423
mp 403 770 1424
intro 1425
dne 1426
intro 1427
intro 1428
gen 1429
gen 1430
gen 1431
mp 702 1381 1432
intro 1433
= 25 17
imp 1435 86
all 1436
imp 1437 86
= 115 114
imp 1439 86
all 1440
imp 1441 86
imp 509 379
all 1443
imp 1444 86
imp 255 1445
imp 1446 86
imp 1447 86
imp 378 1448
imp 1449 86
imp 1450 86
all 1451
imp 1452 86
imp 1442 1453
= 25 129
imp 1455 86
all 1456
imp 1457 86
imp 1458 691
all 1459
spec 694 5 770
spec 1460 5 1461
spec 1454 1 1462
spec 99 5 770
mp 1438 1463 1464
gen 1465
gen 1466
mp 697 1434 1467
intro 1468
= 25 278
imp 1470 86
all 1471
imp 1472 86
imp 1473 691
all 1474
all 1475
imp 694 1476
all 1477
= 25 0
imp 1479 86
all 1480
imp 1481 86
imp 1482 691
all 1483
all 1484
ind 694
imp 374 256
all 1487
imp 1488 86
imp 89 1489
imp 1490 86
imp 1491 86
imp 255 1492
imp 1493 86
spec 689 1 770
= 67 17
imp 1496 86
all 1497
imp 1498 86
imp 374 374
imp 255 1500
all 1501
imp 1502 86
imp 1499 1503
imp 1504 86
imp 1505 86
imp 236 1506
imp 1507 86
spec 250 5 770
mp 1482 1509 770
subst 341 5 0 1510 1233
spec 264 1 770
subst 1508 0 5 1511 1512
mp 1494 1495 1513
intro 1514
intro 1515
gen 1516
gen 1517
mp 1485 1486 1518
= 1 5
imp 315 1520
= 323 17
imp 1522 86
all 1523
imp 1524 86
imp 1525 86
imp 300 1526
imp 1527 86
imp 321 1528
imp 1529 86
imp 1521 1530
imp 1531 86
imp 1532 86
all 1533
spec 366 1 770
spec 365 5 1535
imp 678 86
all 1537
imp 1538 86
imp 526 86
all 1540
= 8 129
imp 1542 86
all 1543
imp 1544 86
= 25 435
imp 1546 86
all 1547
imp 1548 86
imp 1549 691
= 25 717
imp 1551 86
all 1552
imp 1553 86
imp 1554 691
all 1555
spec 1556 1 770
spec 1550 17 1557
= 7 568
imp 1559 86
all 1560
imp 1561 86
spec 369 1 770
spec 368 114 1563
= 115 568
imp 1565 86
all 1566
imp 1567 86
= 130 5
imp 1569 86
all 1570
imp 1571 86
imp 1572 188
imp 658 1573
= 590 17
imp 1575 86
all 1576
imp 1577 86
= 590 5
imp 1579 86
all 1580
imp 1581 86
imp 110 1582
imp 1578 1583
all 1584
spec 127 195 770
spec 1585 17 1586
spec 1574 278 1587
mp 1529 770 770
intro 1589
intro 1590
mp 1531 770 1591
intro 1592
dne 1593
= 0 17
imp 1595 86
= 2 114
imp 1597 86
all 1598
imp 1599 86
= 0 1
imp 1601 86
imp 1602 270
imp 104 1603
spec 212 0 770
spec 1604 17 1605
spec 104 17 770
mp 1600 1606 1607
refl 0
law 1609
subst 193 0 17 770 1610
mp 315 770 1611
intro 1612
mp 1596 1608 1613
mp 321 1594 1614
mp 300 770 770
intro 1616
intro 1617
mp 1527 1615 1618
intro 1619
dne 1620
mp 300 1588 1621
mp 1568 1622 770
mp 1562 1564 1623
mp 1545 1558 1624
imp 721 510
all 1626
imp 1627 86
imp 378 1628
imp 1629 86
imp 1630 86
imp 509 1631
imp 1632 86
imp 1633 86
all 1634
imp 1635 86
spec 1634 1 770
= 17 114
imp 1171 1638
= 266 435
imp 1640 86
all 1641
imp 1642 86
+ 438 114
= 1644 129
imp 1645 86
all 1646
imp 1647 86
imp 1648 86
imp 594 1649
imp 1650 86
imp 1643 1651
imp 1652 86
imp 1639 1653
imp 1654 86
imp 721 255
imp 378 1656
all 1657
imp 1658 86
imp 509 1659
imp 1660 86
imp 1661 86
imp 374 1662
imp 1663 86
imp 1664 1633
imp 1655 1665
= 5 129
imp 1175 1667
= 266 717
imp 1669 86
all 1670
imp 1671 86
= 171 717
imp 1673 86
all 1674
imp 1675 86
* 717 1
+ 1677 17
= 1678 435
imp 1679 86
all 1680
imp 1681 86
imp 1682 86
imp 1676 1683
imp 1684 86
imp 1672 1685
imp 1686 86
imp 1668 1687
imp 1688 86
imp 831 255
imp 374 1690
all 1691
imp 1692 86
imp 721 1693
imp 1694 86
imp 1695 86
imp 255 1696
imp 1697 86
imp 831 1656
all 1699
imp 1700 86
imp 509 1701
imp 1702 86
imp 1703 86
imp 721 1704
imp 1705 86
imp 1698 1706
imp 1689 1707
all 1708
= 717 0
imp 1710 649
= 266 827
imp 1712 86
all 1713
imp 1714 86
= 171 827
imp 1716 86
all 1717
imp 1718 86
* 827 1
+ 1720 17
= 1721 114
imp 1722 86
all 1723
imp 1724 86
imp 1725 86
imp 1719 1726
imp 1727 86
imp 1715 1728
imp 1729 86
imp 1711 1730
imp 1731 86
imp 871 255
imp 374 1733
all 1734
imp 1735 86
imp 831 1736
imp 1737 86
imp 1738 86
imp 255 1739
imp 1740 86
imp 871 388
all 1742
imp 1743 86
imp 374 1744
imp 1745 86
imp 1746 86
imp 831 1747
imp 1748 86
imp 1741 1749
imp 1732 1750
all 1751
all 1752
spec 683 114 770
spec 1753 17 1754
spec 1709 5 1755
spec 1666 1 1756
mp 670 1757 770
mp 526 1758 770
mp 678 1637 1759
intro 1760
mp 1636 770 1761
intro 1762
gen 1763
mp 1541 1625 1764
intro 1765
dne 1766
mp 1539 770 1767
intro 1768
gen 1769
mp 1534 1536 1770
intro 1771
dne 1772
mp 691 770 1773
intro 1774
subst 1508 0 5 1234 1512
mp 1494 1495 1776
intro 1777
mp 691 770 1778
intro 1779
mp 975 1775 1780
intro 1781
dne 1782
intro 1783
gen 1784
gen 1785
intro 1786
gen 1787
mp 1478 1519 1788
mp 695 1469 1789
intro 1790
imp 509 1656
all 1792
imp 1793 86
imp 509 1794
imp 1795 86
imp 1796 86
imp 378 1797
imp 1798 86
imp 1799 1633
imp 721 379
all 1801
imp 1802 86
imp 255 1803
imp 1804 86
imp 1805 86
imp 509 1806
imp 1807 86
imp 374 1656
all 1809
imp 1810 86
imp 509 1811
imp 1812 86
imp 1813 86
imp 255 1814
imp 1815 86
imp 1808 1816
all 1817
spec 399 17 770
spec 1818 114 1819
spec 1800 1 1820
+ 129 438
= 447 1822
imp 1823 86
all 1824
imp 1825 86
imp 1826 86
all 1827
imp 1828 86
+ 129 1142
+ 435 1677
= 1830 1831
imp 1832 86
all 1833
imp 1834 86
imp 1835 86
all 1836
imp 1837 86
imp 1664 1799
imp 1838 1839
* 827 5
+ 435 1841
+ 114 1720
= 1842 1843
imp 1844 86
all 1845
imp 1846 86
imp 1847 86
all 1848
imp 1849 86
imp 509 1690
all 1851
imp 1852 86
imp 721 1853
imp 1854 86
imp 1855 86
imp 378 1856
imp 1857 86
imp 1858 1698
imp 1850 1859
all 1860
* 867 5
+ 129 1862
* 867 1
+ 114 1864
= 1863 1865
imp 1866 86
all 1867
imp 1868 86
imp 1869 86
all 1870
imp 1871 86
imp 378 1733
all 1873
imp 1874 86
imp 831 1875
imp 1876 86
imp 1877 86
imp 374 1878
imp 1879 86
imp 1880 1741
imp 1872 1881
all 1882
all 1883
spec 531 114 770
spec 1884 5 1885
spec 1861 17 1886
spec 1840 1 1887
imp 1171 316
+ 438 5
= 1890 129
imp 1891 86
all 1892
imp 1893 86
imp 1894 86
imp 604 1895
imp 1896 86
imp 1643 1897
imp 1898 86
imp 1889 1899
imp 1900 86
+ 17 1142
= 1902 1831
imp 1903 86
all 1904
imp 1905 86
imp 1906 86
all 1907
imp 1908 86
imp 1901 1909
= 1 129
imp 340 1911
= 351 435
imp 1913 86
all 1914
imp 1915 86
imp 1916 86
imp 350 1917
imp 1918 86
imp 346 1919
imp 1920 86
imp 1912 1921
imp 1922 86
+ 717 322
= 423 1924
imp 1925 86
all 1926
imp 1927 86
imp 1928 86
all 1929
imp 1930 86
imp 1923 1931
all 1932
spec 646 17 770
spec 1933 114 1934
spec 1910 5 1935
mp 670 1936 770
mp 1829 1888 1937
mp 526 1938 770
mp 518 1821 1939
intro 1940
intro 1941
gen 1942
gen 1943
gen 1944
gen 1945
mp 684 1791 1946
intro 1947
imp 315 193
+ 150 1
= 1950 129
imp 1951 86
imp 537 1952
imp 1953 86
imp 1954 86
all 1955
imp 1956 86
imp 321 1957
imp 1958 86
imp 1949 1959
imp 1960 86
imp 1961 86
all 1962
= 301 435
imp 1964 86
imp 300 1965
imp 1966 86
imp 1967 86
all 1968
imp 1969 86
imp 346 1970
imp 1971 86
imp 555 1972
imp 1973 86
imp 1974 86
all 1975
imp 1976 86
spec 563 17 770
spec 1977 5 1978
+ 435 471
= 470 1980
imp 1981 86
all 1982
imp 1983 86
imp 1984 86
all 1985
imp 1986 86
spec 1985 1 770
+ 5 67
* 17 0
+ 114 1990
= 1989 1991
spec 638 0 770
= 423 1
+ 150 17
= 1995 1
* 114 0
+ 129 1997
= 1 1998
= 1998 1
+ 114 0
add0 114
law 2002
= 1998 130
mul0 17
law 2005
refl 1991
law 2007
subst 2004 1990 0 2006 2008
subst 2000 2001 114 2003 2009
subst 1999 1991 114 2010 2008
= 5 114
imp 315 2012
= 171 114
imp 2014 86
all 2015
imp 2016 86
+ 322 17
= 2018 129
imp 2019 86
all 2020
imp 2021 86
imp 2022 86
imp 2017 2023
imp 2024 86
imp 321 2025
imp 2026 86
imp 2013 2027
imp 2028 86
imp 648 340
= 149 435
imp 2031 86
imp 604 2032
imp 2033 86
imp 2034 86
all 2035
imp 2036 86
imp 654 2037
imp 2038 86
imp 2030 2039
imp 2040 86
imp 648 1911
+ 471 5
= 2043 435
imp 2044 86
all 2045
imp 2046 86
imp 2047 86
imp 537 2048
imp 2049 86
imp 654 2050
imp 2051 86
imp 2042 2052
imp 2053 86
imp 2054 1951
imp 2041 2055
imp 1171 340
= 7 717
imp 2058 86
all 2059
imp 2060 86
+ 1133 1
= 2062 717
imp 2063 86
imp 2061 2064
imp 2065 86
imp 2066 86
all 2067
imp 2068 86
imp 1643 2069
imp 2070 86
imp 2057 2071
imp 2072 86
= 1 435
imp 1171 2074
= 1890 717
imp 2076 86
all 2077
imp 2078 86
imp 2079 86
imp 604 2080
imp 2081 86
imp 1643 2082
imp 2083 86
imp 2075 2084
imp 2085 86
imp 2086 606
imp 2073 2087
all 2088
= 538 827
imp 2090 86
imp 537 2091
imp 2092 86
imp 2093 86
all 2094
imp 2095 86
imp 321 2096
imp 2097 86
imp 533 2098
imp 2099 86
= 1 717
imp 315 2101
= 323 827
imp 2103 86
all 2104
imp 2105 86
imp 2106 86
imp 300 2107
imp 2108 86
imp 321 2109
imp 2110 86
imp 2102 2111
imp 2112 86
= 301 717
imp 2113 2114
imp 2100 2115
all 2116
all 2117
spec 634 114 770
spec 2118 17 2119
spec 2089 1 2120
spec 2056 5 2121
mp 1961 2122 770
mp 2029 2123 770
subst 1996 114 1991 2011 2124
+ 1348 5
= 1 1995
= 1995 42
= 322 1230
spec 63 17 770
spec 2129 1 2130
refl 351
law 2132
subst 2128 67 1348 2131 2133
subst 2127 351 2126 2134 2133
+ 5 1348
= 25 42
spec 15 5 770
spec 2137 1348 2138
= 423 25
refl 1989
law 2141
subst 2140 67 1348 2131 2142
subst 1994 2136 2126 2139 2143
subst 1994 2126 351 2135 2144
subst 1994 351 1991 2125 2145
mp 1992 1993 2146
intro 2147
mp 640 1988 2148
intro 2149
mp 1987 770 2150
intro 2151
gen 2152
mp 1963 1979 2153
intro 2154
dne 2155
intro 2156
gen 2157
gen 2158
gen 2159
mp 647 1948 2160
intro 2161
imp 648 315
+ 595 1
= 2164 435
imp 2165 86
imp 604 2166
imp 2167 86
imp 2168 86
all 2169
imp 2170 86
imp 654 2171
imp 2172 86
imp 2163 2173
imp 2174 86
imp 2054 542
imp 2175 2176
imp 654 2177
imp 2086 609
imp 2073 2179
imp 1643 2180
all 2181
imp 2114 86
imp 300 2183
imp 2184 86
imp 2113 2185
imp 2100 2186
imp 321 2187
all 2188
all 2189
spec 628 114 770
spec 2190 17 2191
spec 2182 5 2192
spec 2178 1 2193
mp 321 2194 1614
mp 549 2195 770
mp 334 2196 770
mp 302 770 770
intro 2198
intro 2199
mp 304 2197 2200
intro 2201
dne 2202
mp 302 770 2203
intro 2204
+ 237 5
= 2206 1
mp 317 770 770
intro 2208
intro 2209
mp 333 770 2210
intro 2211
dne 2212
mp 315 2213 770
spec 3 1 770
= 2206 13
= 237 1
* 0 5
spec 49 5 770
= 237 1348
refl 66
law 2221
subst 2220 17 0 770 2222
subst 2217 2218 0 2219 2223
refl 301
law 2225
subst 2216 66 0 2224 2226
subst 2207 2 1 2215 2227
subst 2207 1 114 2214 2228
mp 302 770 2229
intro 2230
mp 703 2205 2231
intro 2232
dne 2233
intro 2234
intro 2235
gen 2236
gen 2237
gen 2238
gen 2239
mp 635 2162 2240
intro 2241
mp 546 770 770
intro 2243
intro 2244
mp 548 770 2245
intro 2246
dne 2247
mp 321 2248 770
= 2206 129
imp 2250 86
imp 658 2251
imp 2252 86
= 659 435
imp 2254 86
all 2255
imp 2256 86
imp 2257 86
imp 658 2258
imp 2259 86
imp 594 2255
imp 2261 86
+ 1285 1
= 2263 717
imp 2264 86
imp 2061 2265
imp 2266 86
= 114 1
imp 649 86
imp 2268 2269
= 171 435
imp 2271 86
all 2272
imp 2273 86
+ 595 5
= 2275 435
imp 2276 86
imp 2274 2277
imp 2278 86
= 590 717
imp 2280 86
all 2281
imp 2282 86
+ 1285 17
= 2284 717
imp 2285 86
imp 2283 2286
imp 2287 86
+ 436 1
= 2289 717
imp 2290 86
imp 2061 2291
imp 2292 86
= 129 5
imp 2294 612
imp 2295 86
imp 2293 2296
imp 2288 2297
= 569 827
imp 2299 86
all 2300
imp 2301 86
* 717 435
+ 2303 114
= 2304 827
imp 2305 86
imp 2302 2306
imp 2307 86
= 7 827
imp 2309 86
all 2310
imp 2311 86
+ 1142 1
= 2313 827
imp 2314 86
imp 2312 2315
imp 2316 86
= 435 5
imp 2268 86
imp 2318 2319
imp 2320 86
imp 2317 2321
imp 2308 2322
all 2323
= 590 867
imp 2325 86
all 2326
imp 2327 86
* 827 717
+ 2329 17
= 2330 867
imp 2331 86
imp 2328 2332
imp 2333 86
= 7 867
imp 2335 86
all 2336
imp 2337 86
+ 1841 1
= 2339 867
imp 2340 86
imp 2338 2341
imp 2342 86
= 717 5
imp 2344 612
imp 2345 86
imp 2343 2346
imp 2334 2347
all 2348
all 2349
= 590 903
imp 2351 86
all 2352
imp 2353 86
* 867 114
+ 2355 17
= 2356 903
imp 2357 86
imp 2354 2358
imp 2359 86
= 7 903
imp 2361 86
all 2362
imp 2363 86
+ 1862 1
= 2365 903
imp 2366 86
imp 2364 2367
imp 2368 86
imp 2369 614
imp 2360 2370
all 2371
all 2372
all 2373
= 596 931
imp 2375 86
imp 594 2376
imp 2377 86
= 605 931
imp 2379 86
imp 604 2380
imp 2381 86
imp 2382 614
imp 2378 2383
all 2384
all 2385
all 2386
all 2387
spec 621 435 770
spec 2388 129 2389
spec 2374 114 2390
spec 2350 5 2391
spec 2324 1 2392
spec 2298 17 2393
mp 2279 2394 770
mp 2262 2395 770
mp 649 770 770
intro 2397
intro 2398
mp 2270 2396 2399
intro 2400
dne 2401
subst 2267 5 17 2402 770
intro 2403
mp 594 770 770
mp 2254 2405 770
intro 2406
mp 2262 2404 2407
mp 600 770 2408
intro 2409
gen 2410
mp 2256 770 2411
intro 2412
dne 2413
intro 2414
mp 2257 770 770
intro 2416
intro 2417
mp 2259 770 2418
intro 2419
dne 2420
mp 2257 2415 2421
intro 2422
mp 658 770 770
intro 2424
intro 2425
mp 2259 770 2426
intro 2427
dne 2428
mp 658 2423 2429
intro 2430
imp 648 1667
imp 654 2260
imp 2433 86
imp 2432 2434
mp 2433 770 770
intro 2436
intro 2437
mp 2435 770 2438
intro 2439
dne 2440
mp 654 2441 770
mp 2260 2431 2442
intro 2443
mp 539 770 770
intro 2445
intro 2446
mp 541 770 2447
intro 2448
dne 2449
mp 539 2444 2450
intro 2451
mp 537 770 770
intro 2453
intro 2454
mp 541 770 2455
intro 2456
dne 2457
mp 537 2452 2458
intro 2459
mp 542 2460 770
mp 2253 770 2461
intro 2462
gen 2463
mp 544 2249 2464
intro 2465
dne 2466
intro 2467
intro 2468
intro 2469
gen 2470
gen 2471
gen 2472
gen 2473
mp 629 2242 2474
intro 2475
= 435 195
imp 2477 86
all 2478
spec 271 129 770
= 266 278
imp 2481 86
all 2482
imp 2483 86
= 266 568
imp 2485 86
all 2486
imp 2487 86
= 569 5
imp 2489 86
all 2490
imp 2491 86
imp 2492 270
imp 2488 2493
imp 110 270
imp 346 2495
all 2496
spec 127 51 770
spec 2497 170 2498
spec 2494 129 2499
imp 104 276
spec 177 0 770
spec 2501 17 2502
mp 1600 2503 1607
mp 2484 2500 2504
intro 2405
intro 2506
mp 599 770 2507
intro 2508
dne 2509
mp 594 2505 2510
mp 1643 2480 2511
= 129 17
imp 610 86
imp 2513 2514
imp 2515 86
= 569 6
imp 2517 86
all 2518
imp 2519 86
* 195 129
+ 2521 114
= 2522 717
imp 2523 86
imp 2520 2524
imp 2525 86
* 195 17
+ 2527 5
= 2528 717
imp 2529 86
imp 175 2530
imp 2531 86
= 115 435
imp 2533 86
all 2534
imp 2535 86
+ 435 1
= 2537 114
imp 2538 86
all 2539
imp 2540 86
+ 717 1
= 2542 5
imp 2543 86
all 2544
imp 2545 86
= 8 717
imp 2547 86
all 2548
imp 2549 86
= 435 1
imp 2550 2551
imp 2546 2552
spec 216 129 770
spec 2553 17 2554
= 590 170
imp 2556 86
all 2557
imp 2558 86
* 6 114
+ 2560 17
= 2561 827
+ 55 129
= 2563 827
imp 2564 1545
imp 2562 2565
imp 2559 2566
= 569 278
imp 2568 86
all 2569
imp 2570 86
* 170 5
+ 2572 114
= 2573 867
* 170 1
+ 2575 435
= 2576 867
imp 2577 206
imp 2574 2578
imp 2571 2579
all 2580
+ 570 1
= 2582 568
imp 2583 86
all 2584
imp 2585 86
* 278 5
+ 2587 129
= 2588 903
+ 283 17
= 2590 903
imp 2591 206
imp 2589 2592
imp 2586 2593
all 2594
all 2595
= 576 931
= 579 931
imp 2598 206
imp 2597 2599
imp 574 2600
all 2601
all 2602
all 2603
v n11
= 576 2605
= 579 2605
imp 2607 206
imp 2606 2608
imp 574 2609
all 2610
all 2611
all 2612
all 2613
spec 588 717 770
spec 2614 1 2615
spec 2604 5 2616
spec 2596 114 2617
spec 2581 17 2618
spec 2567 129 2619
mp 175 2620 770
mp 2529 2621 770
mp 2523 2622 770
mp 2541 2555 2623
= 2582 170
imp 2625 86
all 2626
imp 2627 86
* 6 435
+ 2629 129
= 2630 827
+ 55 17
= 2632 827
imp 2633 2550
imp 2631 2634
imp 2628 2635
s 717
+ 2637 1
= 2638 278
imp 2639 86
all 2640
imp 2641 86
+ 2572 435
= 2643 867
+ 2575 114
= 2645 867
imp 2646 206
imp 2644 2647
imp 2642 2648
all 2649
s 827
+ 2651 1
= 2652 568
imp 2653 86
all 2654
imp 2655 86
+ 2587 717
= 2657 903
imp 2658 2592
imp 2656 2659
all 2660
all 2661
spec 2604 114 2616
spec 2662 5 2663
spec 2650 129 2664
spec 2636 17 2665
mp 2520 2666 770
mp 2523 2667 770
mp 2529 2668 770
mp 2536 2624 2669
mp 2513 770 2670
+ 2521 5
= 2522 2672
+ 1 129
= 2674 42
imp 2675 2513
+ 1 435
= 2677 13
imp 2678 2318
all 2679
spec 46 114 770
spec 2680 5 2681
spec 2676 2521 2682
= 2630 1
= 827 1
= 2561 2632
refl 129
law 2687
subst 2074 129 17 2670 2688
refl 2528
law 2690
subst 2686 17 129 2689 2691
= 1 2561
subst 2693 2528 717 770 2691
subst 2685 2528 2672 2692 2694
subst 2684 717 2672 2695 770
mp 2673 2683 2696
mp 610 2671 2697
intro 2698
intro 2699
mp 2529 770 770
intro 2701
intro 2702
mp 2531 770 2703
intro 2704
dne 2705
mp 2529 2700 2706
intro 2707
mp 175 770 770
intro 2709
intro 2710
mp 2531 770 2711
intro 2712
dne 2713
mp 175 2708 2714
intro 2715
+ 1230 17
= 2717 827
imp 2718 86
imp 1582 2719
imp 2720 86
subst 2721 435 195 770 770
mp 2532 2716 2722
intro 2723
mp 2523 770 770
intro 2725
intro 2726
mp 2525 770 2727
intro 2728
dne 2729
mp 2523 2724 2730
intro 2731
mp 2520 770 770
intro 2733
intro 2734
mp 2525 770 2735
intro 2736
dne 2737
mp 2520 2732 2738
intro 2739
= 2582 5
imp 2741 86
all 2742
imp 2743 86
+ 1288 129
= 2745 827
imp 2746 86
imp 2744 2747
imp 2748 86
subst 2749 435 195 770 770
mp 2526 2740 2750
mp 2516 770 2751
intro 2752
gen 2753
mp 2479 2512 2754
intro 2755
dne 2756
intro 2757
intro 2758
gen 2759
gen 2760
gen 2761
gen 2762
gen 2763
gen 2764
mp 622 2476 2765
intro 2766
* 570 17
+ 2768 129
s 2769
+ 2770 1
= 2771 2769
imp 2772 86
all 2773
imp 2774 86
spec 183 576 770
* 570 5
+ 2777 114
+ 2778 1
= 2779 2769
imp 2780 86
all 2781
imp 2782 86
= 2771 2778
imp 2784 86
all 2785
imp 2786 86
* 2637 114
+ 2788 435
s 2789
+ 2790 1
* 2637 17
+ 2792 129
= 2791 2793
imp 2794 86
all 2795
imp 2796 86
+ 2793 1
= 2798 5
imp 2799 86
all 2800
imp 2801 86
= 2791 5
imp 2803 86
all 2804
imp 2805 86
imp 2802 2806
imp 2797 2807
* 2651 129
+ 2809 717
s 2810
+ 2811 1
= 2812 17
imp 2813 86
all 2814
imp 2815 86
= 2812 5
imp 2817 86
all 2818
imp 2819 86
imp 110 2820
imp 2816 2821
all 2822
s 576
spec 127 2824 770
spec 2823 579 2825
spec 2808 576 2826
+ 2768 570
+ 2828 1
= 2829 2778
imp 2830 86
all 2831
imp 2832 86
= 2771 2828
imp 2834 86
all 2835
imp 2836 86
+ 2788 2637
= 2791 2838
imp 2839 86
all 2840
imp 2841 86
+ 2838 1
= 2843 5
imp 2844 86
all 2845
imp 2846 86
imp 2847 2806
imp 2842 2848
+ 575 568
spec 2823 2850 2825
spec 2849 579 2851
+ 2768 568
+ 2853 1
= 2854 2828
imp 2855 86
all 2856
imp 2857 86
= 2771 2853
imp 2859 86
all 2860
imp 2861 86
+ 2788 570
= 2791 2863
imp 2864 86
all 2865
imp 2866 86
+ 2863 1
= 2868 5
imp 2869 86
all 2870
imp 2871 86
imp 2872 2806
imp 2867 2873
+ 575 278
spec 2823 2875 2825
spec 2874 2850 2876
= 2824 2875
= 2770 1
imp 2879 2806
spec 112 2824 770
spec 2880 2875 2881
= 1 2853
addS 575 114
law 2884
refl 2875
law 2886
subst 2883 2875 2824 2885 2887
mp 2878 2882 2888
mp 2862 2877 2889
+ 2768 1
= 2891 2768
imp 2892 86
all 2893
imp 2894 86
+ 2788 1
= 2896 2788
imp 2897 86
all 2898
imp 2899 86
+ 2788 5
= 2868 2901
imp 2902 86
all 2903
imp 2904 86
imp 2744 2905
imp 2900 2906
+ 2809 1
= 2908 2809
imp 2909 86
all 2910
imp 2911 86
+ 2809 17
+ 2913 1
+ 2809 5
= 2914 2915
imp 2916 86
all 2917
imp 2918 86
imp 110 2919
imp 2912 2920
all 2921
s 867
* 2923 435
+ 2924 1
= 2925 114
imp 2926 86
all 2927
imp 2928 86
+ 2924 17
+ 2930 1
= 2931 137
imp 2932 86
all 2933
imp 2934 86
imp 110 2935
imp 2929 2936
all 2937
all 2938
spec 146 575 770
spec 2939 575 2940
spec 2922 278 2941
spec 2907 568 2942
spec 99 575 770
mp 2895 2943 2944
mp 574 2945 770
mp 2858 2890 2946
mp 2837 2852 2947
+ 2777 1
= 2949 2778
imp 2950 86
all 2951
imp 2952 86
= 2829 2777
imp 2954 86
all 2955
imp 2956 86
= 2843 2792
imp 2958 86
all 2959
imp 2960 86
+ 2792 1
= 2962 5
imp 2963 86
all 2964
imp 2965 86
imp 2966 2847
imp 2961 2967
+ 2809 2651
+ 2969 1
= 2970 17
imp 2971 86
all 2972
imp 2973 86
= 2970 5
imp 2975 86
all 2976
imp 2977 86
imp 110 2978
imp 2974 2979
all 2980
spec 127 2850 770
spec 2981 578 2982
spec 2968 579 2983
* 570 170
+ 2985 1
= 2986 2777
imp 2987 86
all 2988
imp 2989 86
= 2829 2985
imp 2991 86
all 2992
imp 2993 86
* 2637 278
= 2843 2995
imp 2996 86
all 2997
imp 2998 86
+ 2995 1
= 3000 5
imp 3001 86
all 3002
imp 3003 86
imp 3004 2847
imp 2999 3005
* 568 6
spec 2981 3007 2982
spec 3006 578 3008
= 2850 3007
= 2828 1
imp 3011 2847
spec 112 2850 770
spec 3012 3007 3013
= 1 2985
mulS 568 5
law 3016
refl 3007
law 3018
subst 3015 3007 2850 3017 3019
mp 3010 3014 3020
mp 2994 3009 3021
= 2582 570
imp 3023 86
all 3024
imp 3025 86
= 2638 2637
imp 3027 86
all 3028
imp 3029 86
* 2637 5
= 3000 3031
imp 3032 86
all 3033
imp 3034 86
imp 1582 3035
imp 3030 3036
= 2652 2651
imp 3038 86
all 3039
imp 3040 86
* 2651 17
+ 3042 1
* 2651 5
= 3043 3044
imp 3045 86
all 3046
imp 3047 86
imp 110 3048
imp 3041 3049
all 3050
+ 2923 1
= 3052 114
imp 3053 86
all 3054
imp 3055 86
* 2923 17
+ 3057 1
= 3058 150
imp 3059 86
all 3060
imp 3061 86
imp 110 3062
imp 3056 3063
all 3064
all 3065
spec 159 568 770
spec 3066 568 3067
spec 3051 6 3068
spec 3037 1 3069
spec 99 568 770
mp 3026 3070 3071
mp 188 3072 770
mp 2990 3022 3073
mp 2957 2984 3074
= 579 579
spec 2951 17 770
refl 579
law 3078
mp 3076 3077 3079
intro 3080
mp 2953 3075 3081
mp 2833 2948 3082
mp 2787 2827 3083
= 579 576
= 2778 1
imp 3086 2802
spec 112 579 770
spec 3087 576 3088
= 1 2769
refl 576
law 3091
subst 3090 576 435 770 3092
subst 3086 435 576 3093 770
mp 3085 3089 3094
mp 2783 3084 3095
mp 2775 2776 3096
intro 3097
imp 206 86
spec 566 1 770
spec 565 5 3100
mp 3099 3101 770
mp 188 3098 3102
intro 3103
dne 3104
intro 3105
intro 3106
intro 3107
gen 3108
gen 3109
gen 3110
gen 3111
gen 3112
gen 3113
mp 589 2767 3114
intro 3115
imp 1520 86
spec 212 1 770
spec 211 5 3118
imp 123 86
= 8 114
imp 3121 86
all 3122
imp 3123 86
imp 3120 3124
spec 208 5 770
spec 3125 1 3126
mp 202 3127 770
mp 206 3119 3128
imp 611 123
spec 112 5 770
spec 3130 1 3131
refl 1
law 3133
subst 1520 1 5 770 3134
mp 106 3132 3135
mp 110 770 3136
intro 3137
mp 3117 3129 3138
intro 3139
gen 3140
gen 3141
mp 567 3116 3142
intro 3143
= 301 129
imp 3145 86
imp 300 3146
imp 3147 86
imp 3148 86
all 3149
imp 3150 86
imp 3151 86
all 3152
imp 3153 86
imp 270 3154
spec 313 5 770
spec 3155 1 3156
spec 1604 1 1605
spec 104 1 770
mp 104 3158 3159
subst 193 0 1 770 1610
mp 193 770 3161
intro 3162
mp 1602 3160 3163
mp 270 3157 3164
imp 1963 86
imp 648 193
imp 609 86
all 3168
imp 3169 86
imp 654 3170
imp 3171 86
imp 3167 3172
imp 3173 86
imp 3174 86
all 3175
imp 3176 86
spec 3175 5 770
imp 542 2175
imp 609 2073
all 3180
imp 2185 2100
all 3182
all 3183
spec 553 114 770
spec 3184 17 3185
spec 3181 5 3186
spec 3179 1 3187
mp 305 3188 770
mp 549 3178 3189
intro 3190
mp 3177 770 3191
intro 3192
gen 3193
mp 307 770 3194
intro 3195
dne 3196
mp 3166 770 3197
intro 3198
gen 3199
mp 310 3165 3200
intro 3201
dne 3202
mp 562 770 3203
intro 3204
= 0 0
imp 193 3206
* 5 0
+ 3208 1
= 3209 17
imp 3210 86
imp 350 3211
imp 3212 86
imp 3213 86
all 3214
imp 3215 86
imp 270 3216
imp 3217 86
imp 3207 3218
imp 3219 86
spec 560 0 770
intro 1610
mp 3207 770 3222
imp 270 1602
spec 191 0 770
spec 3224 1 3225
mp 270 3226 770
subst 1520 1 0 770 3134
mp 1601 3227 3228
intro 3229
dne 3230
intro 3231
mp 3217 3223 3232
intro 3233
mp 3220 3221 3234
intro 3235
mp 562 770 3236
intro 3237
mp 194 3205 3238
intro 3239
dne 3240
gen 3241
gen 3242
mp 564 3144 3243
intro 3244
spec 3224 17 3225
= 266 170
imp 3247 86
all 3248
imp 3249 86
imp 188 270
imp 3250 3251
spec 2497 195 2498
spec 3252 17 3253
spec 2501 1 2502
mp 104 3255 3159
mp 276 3254 3256
mp 304 770 1618
intro 3258
dne 3259
mp 300 3257 3260
mp 321 3246 3261
refl 17
law 3263
subst 316 17 0 770 3264
mp 1595 3262 3265
intro 3266
dne 3267
intro 3268
mp 533 770 3269
spec 543 1 770
mp 305 3271 770
intro 3272
intro 3273
mp 546 3270 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
mp 554 3245 3281
intro 3282
+ 114 66
+ 0 67
= 3284 3285
imp 3286 86
all 3287
imp 3288 86
imp 3289 86
all 3290
imp 3291 86
spec 433 1 770
spec 432 5 3293
+ 129 66
= 3295 3285
imp 3296 86
all 3297
imp 3298 86
imp 3299 86
all 3300
imp 3301 86
+ 129 67
= 3284 3303
imp 3304 86
all 3305
imp 3306 86
imp 3307 86
all 3308
imp 3309 86
+ 129 150
+ 435 322
= 3311 3312
imp 3313 86
all 3314
imp 3315 86
imp 3316 86
all 3317
imp 3318 86
+ 435 150
+ 17 322
= 3320 3321
imp 3322 86
all 3323
imp 3324 86
imp 3325 86
all 3326
imp 3327 86
= 3311 3321
imp 3329 86
all 3330
imp 3331 86
imp 3332 86
all 3333
imp 3334 86
imp 3328 3335
imp 3319 3336
+ 435 469
= 3338 481
imp 3339 86
all 3340
imp 3341 86
imp 3342 86
all 3343
imp 3344 86
= 3338 472
imp 3346 86
all 3347
imp 3348 86
imp 3349 86
all 3350
imp 3351 86
imp 479 3352
imp 3345 3353
all 3354
spec 467 1 770
spec 466 5 3356
spec 3355 17 3357
spec 3337 0 3358
+ 114 67
= 3295 3360
imp 3361 86
all 3362
imp 3363 86
imp 3364 86
all 3365
imp 3366 86
= 423 3312
imp 3368 86
all 3369
imp 3370 86
imp 3371 86
all 3372
imp 3373 86
imp 3328 3374
spec 491 1 770
spec 490 17 3376
spec 3375 5 3377
= 67 435
imp 3379 86
all 3380
imp 3381 86
+ 435 1142
+ 17 1677
= 3383 3384
imp 3385 86
all 3386
imp 3387 86
imp 3388 86
all 3389
imp 3390 86
imp 3391 3328
imp 3382 3392
= 322 717
imp 3394 86
all 3395
imp 3396 86
+ 114 1841
+ 17 1720
= 3398 3399
imp 3400 86
all 3401
imp 3402 86
imp 3403 86
all 3404
imp 3405 86
imp 3406 479
imp 3397 3407
all 3408
spec 501 1 770
spec 500 114 3410
spec 3409 17 3411
spec 3393 5 3412
mp 515 770 770
intro 3414
intro 3415
mp 517 770 3416
intro 3417
dne 3418
mp 378 770 770
intro 3420
intro 3421
mp 514 3419 3422
intro 3423
dne 3424
mp 378 3413 3425
mp 446 3426 770
mp 3367 3378 3427
mp 3310 3359 3428
spec 504 1 770
spec 503 17 3430
mp 374 770 770
intro 3432
intro 3433
mp 517 770 3434
intro 3435
dne 3436
mp 374 3431 3437
mp 3302 3429 3438
mp 3292 3294 3439
mp 255 770 3440
mp 378 770 3425
imp 721 374
imp 509 3443
all 3444
imp 3445 86
imp 3382 3446
imp 3447 86
imp 3448 86
imp 774 3449
mp 3448 770 770
intro 3451
intro 3452
mp 3450 770 3453
intro 3454
dne 3455
mp 3445 770 770
intro 3457
intro 3458
mp 3447 3456 3459
intro 3460
dne 3461
spec 3444 1 3462
+ 435 66
= 3464 3285
imp 3465 86
all 3466
imp 3467 86
imp 3468 86
all 3469
imp 3470 86
spec 432 114 3293
= 3464 3303
imp 3473 86
all 3474
imp 3475 86
imp 3476 86
all 3477
imp 3478 86
+ 717 150
= 3480 3312
imp 3481 86
all 3482
imp 3483 86
imp 3484 86
all 3485
imp 3486 86
= 3480 3321
imp 3488 86
all 3489
imp 3490 86
imp 3491 86
all 3492
imp 3493 86
imp 3328 3494
imp 3487 3495
+ 827 469
= 3497 481
imp 3498 86
all 3499
imp 3500 86
imp 3501 86
all 3502
imp 3503 86
= 3497 472
imp 3505 86
all 3506
imp 3507 86
imp 3508 86
all 3509
imp 3510 86
imp 479 3511
imp 3504 3512
all 3513
spec 466 114 3356
spec 3514 17 3515
spec 3496 0 3516
+ 435 67
= 3295 3518
imp 3519 86
all 3520
imp 3521 86
imp 3522 86
all 3523
imp 3524 86
spec 3375 114 3377
= 67 717
imp 3527 86
all 3528
imp 3529 86
= 1842 3399
imp 3531 86
all 3532
imp 3533 86
imp 3534 86
all 3535
imp 3536 86
imp 3537 3328
imp 3530 3538
+ 114 1862
+ 17 1864
= 3540 3541
imp 3542 86
all 3543
imp 3544 86
imp 3545 86
all 3546
imp 3547 86
imp 3548 479
imp 902 3549
all 3550
spec 500 129 3410
spec 3551 17 3552
spec 3539 114 3553
mp 509 3554 770
+ 129 1677
= 3383 3556
imp 3557 86
all 3558
imp 3559 86
imp 3560 86
all 3561
imp 3562 86
+ 717 1841
= 3564 3399
imp 3565 86
all 3566
imp 3567 86
imp 3568 86
all 3569
imp 3570 86
+ 17 1841
+ 717 1720
= 3572 3573
imp 3574 86
all 3575
imp 3576 86
imp 3577 86
all 3578
imp 3579 86
imp 3571 3580
+ 17 1862
= 3582 1865
imp 3583 86
all 3584
imp 3585 86
imp 3586 86
all 3587
imp 3588 86
imp 3548 3589
all 3590
spec 491 129 770
spec 3591 114 3592
spec 3581 17 3593
mp 3563 3594 770
mp 1838 3555 3595
mp 3525 3526 3596
mp 3479 3517 3597
mp 374 3431 770
mp 3302 3598 3599
mp 3471 3472 3600
mp 378 3463 3601
mp 509 3602 770
intro 3603
intro 3604
gen 3605
mp 520 3442 3606
intro 3607
mp 523 3441 3608
intro 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
gen 3615
mp 532 3283 3616
intro 3617
+ 0 471
= 470 3619
imp 3620 86
all 3621
imp 3622 86
imp 3623 86
all 3624
imp 3625 86
+ 17 1997
= 3627 424
imp 3628 86
all 3629
imp 3630 86
spec 3624 0 770
+ 5 1990
= 3633 3285
spec 3629 1 770
= 3627 1
= 150 1
+ 0 150
= 1 3638
= 3638 1
+ 0 1348
spec 3 1348 770
= 3638 2
refl 3285
law 3644
subst 3643 67 1348 2131 3645
subst 3640 3641 1348 3642 3646
subst 3639 3285 1348 3647 3645
subst 3637 1348 3285 3648 2131
= 1 150
refl 67
law 3651
subst 3650 67 5 770 3652
subst 611 67 3285 3649 3653
+ 5 0
add0 5
law 3656
= 3627 25
refl 3633
law 3659
subst 3658 1990 0 2006 3660
subst 3636 3655 5 3657 3661
subst 3636 5 3285 3654 3662
mp 3634 3635 3663
intro 3664
mp 3631 3632 3665
intro 3666
mp 3626 770 3667
intro 3668
gen 3669
mp 235 770 3670
intro 3671
dne 3672
intro 3673
gen 3674
gen 3675
mp 505 3618 3676
intro 3677
+ 114 1677
= 1830 3679
imp 3680 86
all 3681
imp 3682 86
imp 3683 86
all 3684
imp 3685 86
+ 129 1720
= 1842 3687
imp 3688 86
all 3689
imp 3690 86
imp 3691 86
all 3692
imp 3693 86
+ 717 1862
+ 435 1864
= 3695 3696
imp 3697 86
all 3698
imp 3699 86
imp 3700 86
all 3701
imp 3702 86
* 827 237
+ 435 3704
= 3705 3687
imp 3706 86
all 3707
imp 3708 86
spec 3701 66 770
* 717 66
+ 129 3711
* 717 67
+ 114 3713
= 3712 3714
spec 3707 67 770
= 3705 1
* 1140 5
+ 129 3718
* 827 114
* 3720 17
+ 435 3721
= 3722 1
+ 435 1140
= 3724 1
= 1830 1
+ 114 1141
* 3720 5
+ 129 3728
= 3729 1
* 1 886
+ 3731 114
* 827 150
+ 129 3733
= 1 3734
= 3734 1
+ 114 3731
= 130 2674
spec 15 114 770
spec 3738 3731 3739
= 3734 130
= 3733 1
* 717 1348
* 827 756
= 3744 1
* 1 1140
* 5 3720
= 3747 56
* 1 827
= 1720 3749
spec 63 717 770
spec 3750 17 3751
refl 3746
law 3753
subst 3748 1140 886 3752 3754
* 1 717
* 3756 17
* 5 827
* 3758 1
* 5 1720
= 3759 3760
spec 83 1 770
spec 82 717 3762
spec 3761 17 3763
* 1677 17
* 1841 114
= 3766 1230
spec 3750 1 3751
refl 3765
law 3769
subst 3767 1677 3756 3768 3770
= 1 3766
* 1841 1
* 827 56
= 3773 3774
* 1862 1
* 867 56
= 3776 3777
all 3778
spec 83 717 770
spec 3779 1 3780
spec 3775 17 3781
subst 3772 3765 3743 3782 3770
subst 3745 3765 3757 3771 3783
subst 3745 3757 3746 3764 3784
subst 3745 3746 3731 3755 3785
= 3733 1720
refl 3713
law 3788
subst 3787 67 1348 2131 3789
subst 3742 3743 3731 3786 3790
refl 3714
law 3792
subst 3741 3713 3731 3791 3793
subst 3736 3737 3732 3740 3794
subst 3735 3714 3732 3795 3793
= 3729 130
= 3728 1
* 886 1
* 114 827
* 3800 5
= 3801 1
* 17 3756
* 114 3758
= 3804 1
* 1348 717
* 756 1
* 5 322
= 3807 3808
spec 82 17 3762
spec 3809 717 3810
* 67 717
* 150 827
= 3813 3749
refl 3812
law 3815
subst 3814 67 1348 2131 3816
= 1 3813
= 1165 1390
all 3819
spec 83 17 770
spec 3820 1 3821
spec 1307 717 3822
subst 3818 3812 3803 3823 3816
subst 3805 3812 3806 3817 3824
subst 3805 3806 3731 3811 3825
* 17 1677
* 114 1841
= 3828 322
refl 3827
law 3830
subst 3829 1677 3756 3768 3831
* 3800 1
* 114 1720
= 3833 3834
spec 3820 717 3821
spec 3835 1 3836
subst 3802 3827 3803 3832 3837
subst 3802 3803 3731 3826 3838
= 3728 61
refl 1141
law 3841
subst 3840 1140 886 3752 3842
subst 3798 3799 3731 3839 3843
refl 3727
law 3845
subst 3797 1141 3731 3844 3846
subst 3730 3737 3732 3740 3847
subst 3730 3732 3714 3796 3848
+ 129 61
= 1830 3850
= 1 3720
refl 1140
law 3853
subst 3852 1140 435 770 3854
refl 439
law 3856
subst 3851 435 1140 3855 3857
subst 3726 3727 3714 3849 3858
subst 3725 439 3714 3859 770
+ 435 1348
= 3722 3861
refl 3719
law 3863
subst 3862 1140 435 770 3864
subst 3723 437 3714 3860 3865
* 5 886
+ 3867 129
= 1 3722
+ 129 3867
= 2537 2677
spec 15 129 770
spec 3871 3867 3872
= 3722 2537
= 3721 1
* 886 5
* 3800 17
= 3877 1
* 5 717
* 17 3879
* 114 881
= 3881 1
* 754 717
* 17 322
= 775 3884
spec 1308 17 1309
spec 3885 717 3886
* 66 717
* 237 827
= 3889 3749
spec 2129 5 2130
refl 3888
law 3892
subst 3890 66 754 3891 3893
= 1 3889
* 114 67
= 238 3896
spec 3820 5 3821
spec 3897 717 3898
subst 3895 3888 3880 3899 3893
subst 3882 3888 3883 3894 3900
subst 3882 3883 3867 3887 3901
* 17 1142
* 827 17
* 114 3904
= 3905 322
spec 3750 5 3751
refl 3903
law 3908
subst 3906 1142 3879 3907 3909
spec 3835 5 3836
subst 3878 3903 3880 3910 3911
subst 3878 3880 3867 3902 3912
= 3721 1348
refl 3718
law 3915
subst 3914 1140 886 3752 3916
subst 3875 3876 3867 3913 3917
subst 3874 3718 3867 3918 3864
subst 3723 3870 3868 3873 3919
subst 3869 3719 3868 3920 3864
= 3705 2537
= 3704 1
* 717 754
* 827 741
= 3925 1
* 5 1140
* 17 3720
= 3928 67
refl 3927
law 3930
subst 3929 1140 886 3752 3931
* 3879 17
* 881 1
* 17 1720
= 3934 3935
spec 1308 717 1309
spec 3936 17 3937
* 1142 17
* 3904 114
= 3940 1230
refl 3939
law 3942
subst 3941 1142 3879 3907 3943
= 1 3940
* 3904 1
* 827 67
= 3946 3947
spec 3779 5 3780
spec 3948 17 3949
subst 3945 3939 3924 3950 3943
subst 3926 3939 3933 3944 3951
subst 3926 3933 3927 3938 3952
subst 3926 3927 3867 3932 3953
= 3704 1720
refl 3711
law 3956
subst 3955 66 754 3891 3957
subst 3923 3924 3867 3954 3958
refl 3712
law 3960
subst 3922 3711 3867 3959 3961
subst 3717 3870 3868 3873 3962
subst 3717 3868 3719 3921 3963
subst 3717 3719 3714 3866 3964
mp 3715 3716 3965
intro 3966
mp 3709 3710 3967
intro 3968
mp 3703 770 3969
intro 3970
gen 3971
mp 442 770 3972
intro 3973
dne 3974
mp 3694 770 3975
intro 3976
gen 3977
mp 445 770 3978
intro 3979
dne 3980
mp 3686 770 3981
intro 3982
gen 3983
mp 495 770 3984
intro 3985
dne 3986
intro 3987
intro 3988
gen 3989
gen 3990
gen 3991
gen 3992
mp 502 3678 3993
intro 3994
spec 1836 1 770
= 472 470
spec 1824 5 770
+ 129 1133
= 1 3999
refl 470
law 4001
subst 4000 470 472 770 4002
mp 3997 3998 4003
intro 4004
mp 1826 3996 4005
intro 4006
mp 1838 770 4007
intro 4008
gen 4009
mp 475 770 4010
intro 4011
dne 4012
mp 1829 770 4013
intro 4014
gen 4015
mp 478 770 4016
intro 4017
dne 4018
intro 4019
gen 4020
gen 4021
gen 4022
mp 492 3995 4023
intro 4024
= 3383 3679
imp 4026 86
all 4027
imp 4028 86
imp 4029 86
all 4030
imp 4031 86
= 3564 3687
imp 4033 86
all 4034
imp 4035 86
imp 4036 86
all 4037
imp 4038 86
+ 827 1862
= 4040 3696
imp 4041 86
all 4042
imp 4043 86
imp 4044 86
all 4045
imp 4046 86
* 903 5
+ 867 4048
* 903 1
+ 717 4050
= 4049 4051
imp 4052 86
all 4053
imp 4054 86
imp 4055 86
all 4056
imp 4057 86
* 867 135
+ 827 4059
= 4060 3696
imp 4061 86
all 4062
imp 4063 86
spec 4056 137 770
* 827 137
+ 717 4066
* 827 25
+ 129 4068
= 4067 4069
spec 4062 25 770
= 4060 1
+ 717 3720
+ 4073 1841
* 867 129
+ 827 4075
* 867 17
+ 4076 4077
= 4078 1
+ 435 3904
+ 4080 1841
+ 717 2355
+ 4082 4077
= 4083 1
+ 1842 3904
+ 717 4077
+ 4086 2355
= 4087 1
+ 3687 3904
+ 435 1862
+ 4090 2355
= 4091 1
+ 881 129
+ 3749 4093
* 867 137
+ 435 4095
= 1 4096
= 4096 1
+ 3749 881
+ 129 4099
* 5 867
* 114 867
+ 4101 4102
+ 435 4103
= 4104 1
+ 129 881
+ 3749 4106
+ 435 4102
+ 4101 4108
+ 4101 1
= 4109 4110
spec 3871 881 3872
refl 4107
law 4113
subst 4111 4106 4093 4112 4114
+ 435 4110
+ 4101 2537
= 4116 4117
+ 717 8
+ 5 2542
= 4119 4120
all 4121
spec 34 129 770
spec 4122 3749 4123
spec 4118 881 4124
subst 4105 4107 4094 4115 4125
= 4096 2537
= 4095 1
* 827 42
+ 5 114
* 867 4130
= 4131 1
+ 1720 3904
+ 1862 2355
= 4134 1
+ 3749 3904
+ 4101 2355
= 4137 4110
* 1 867
= 1864 4139
spec 63 827 770
spec 4140 17 4141
refl 4136
law 4143
subst 4138 3904 881 4142 4144
+ 1 2355
= 4134 4146
spec 4140 1 4141
refl 4133
law 4149
subst 4147 1720 3749 4148 4150
subst 4135 4136 4099 4145 4151
* 867 8
+ 1862 1864
= 4153 4154
* 903 8
+ 4048 4050
= 4156 4157
all 4158
spec 71 827 770
spec 4159 1 4160
spec 4155 17 4161
subst 4132 4133 4099 4152 4162
= 4095 1864
+ 1 114
= 115 4165
spec 15 17 770
spec 4166 1 4167
refl 4068
law 4169
subst 4164 25 42 4168 4170
subst 4128 4129 4099 4163 4171
refl 4069
law 4173
subst 4127 4068 4099 4172 4174
subst 4098 4100 4094 4126 4175
subst 4097 4069 4094 4176 4174
+ 3749 129
+ 4178 881
+ 4101 435
+ 4180 4102
= 4181 1
+ 4180 1
= 4183 4117
+ 944 5
+ 4185 1
+ 944 8
= 4186 4187
all 4188
spec 23 3749 770
spec 4189 129 4190
spec 4184 881 4191
subst 4182 4107 4094 4115 4192
+ 4178 3904
+ 4180 2355
= 4195 4183
refl 4194
law 4197
subst 4196 3904 881 4142 4198
= 4091 4146
= 4090 1
+ 129 3749
spec 3871 3749 3872
= 4090 2537
refl 3687
law 4205
subst 4204 1720 3749 4148 4206
subst 4201 4202 4178 4203 4207
refl 4089
law 4209
subst 4200 3687 4178 4208 4210
subst 4092 4194 4179 4199 4211
subst 4092 4179 4094 4193 4212
subst 4092 4094 4069 4177 4213
= 4087 4146
refl 4085
law 4216
subst 4215 1842 3687 770 4217
subst 4088 4089 4069 4214 4218
+ 881 435
+ 3758 4220
= 1 4087
+ 3758 435
+ 4223 881
+ 917 717
+ 4225 4102
= 4226 1
+ 435 881
+ 3758 4228
+ 717 4102
+ 917 4230
+ 917 1
= 4231 4232
+ 1 717
= 2542 4234
spec 15 435 770
spec 4235 881 4236
refl 4229
law 4238
subst 4233 4228 4220 4237 4239
+ 4225 1
+ 917 2542
= 4241 4242
* 114 903
+ 4244 5
+ 4245 1
+ 4244 8
= 4246 4247
all 4248
spec 23 3758 770
spec 4249 435 4250
spec 4243 881 4251
subst 4227 4229 4221 4240 4252
+ 4223 3904
+ 4225 2355
= 4255 4241
refl 4254
law 4257
subst 4256 3904 881 4142 4258
= 4086 1
+ 435 3758
spec 4235 3758 4236
= 4086 2542
spec 4140 5 4141
refl 1842
law 4265
subst 4263 1841 3758 4264 4266
subst 4260 4261 4223 4262 4267
subst 4215 1842 4223 4268 4217
subst 4088 4254 4224 4259 4269
subst 4088 4224 4221 4253 4270
subst 4222 4085 4221 4271 4217
+ 4220 3758
+ 4102 717
+ 4274 917
= 4275 1
+ 881 4223
+ 4102 4232
+ 4102 1
+ 917 4279
= 4278 4280
* 129 903
+ 4282 8
+ 4282 1
+ 5 4284
= 4283 4285
all 4286
spec 34 881 770
spec 4287 3758 4288
spec 4281 435 4289
+ 881 4261
+ 717 917
+ 4102 4292
= 4293 4279
refl 4291
law 4295
subst 4294 4261 4223 4262 4296
+ 4274 1
+ 4102 2542
= 4298 4299
+ 4282 5
+ 4301 1
= 4302 4283
all 4303
spec 23 881 770
spec 4304 435 4305
spec 4300 3758 4306
subst 4276 4291 4277 4297 4307
subst 4276 4277 4221 4290 4308
+ 4220 1841
+ 4274 4077
= 4311 4298
refl 4310
law 4313
subst 4312 1841 3758 4264 4314
+ 1 4077
= 4083 4316
= 4082 1
= 4082 2542
refl 4080
law 4320
subst 4319 3904 881 4142 4321
subst 4318 4228 4220 4237 4322
refl 4081
law 4324
subst 4317 4080 4220 4323 4325
subst 4084 4310 4273 4315 4326
subst 4084 4273 4221 4309 4327
subst 4084 4221 4085 4272 4328
subst 4084 4085 4069 4219 4329
= 4078 4316
refl 4074
law 4332
subst 4331 4073 4080 770 4333
subst 4079 4081 4069 4330 4334
+ 3800 717
+ 3758 4336
= 1 4078
+ 4336 3758
* 129 867
+ 4340 827
+ 4341 917
= 4342 1
+ 3758 717
+ 3800 4344
+ 4340 4232
+ 4340 1
+ 917 4347
= 4346 4348
* 435 903
+ 4350 8
+ 4350 1
+ 5 4352
= 4351 4353
all 4354
spec 34 3800 770
spec 4355 3758 4356
spec 4349 717 4357
+ 717 3758
+ 3800 4359
+ 827 917
+ 4340 4361
= 4362 4347
+ 827 1
+ 1 827
= 4364 4365
spec 15 717 770
spec 4366 3758 4367
refl 4360
law 4369
subst 4363 4359 4344 4368 4370
+ 4341 1
+ 4340 4364
= 4372 4373
+ 4350 5
+ 4375 1
= 4376 4351
all 4377
spec 23 3800 770
spec 4378 717 4379
spec 4374 3758 4380
subst 4343 4360 4345 4371 4381
subst 4343 4345 4337 4358 4382
+ 4336 1841
+ 4341 4077
= 4385 4372
refl 4384
law 4387
subst 4386 1841 3758 4264 4388
= 4076 1
+ 717 3800
spec 4366 3800 4367
= 4076 4364
spec 4140 114 4141
refl 4073
law 4395
subst 4393 3720 3800 4394 4396
subst 4390 4391 4336 4392 4397
subst 4331 4073 4336 4398 4333
subst 4079 4384 4339 4389 4399
subst 4079 4339 4337 4383 4400
subst 4338 4074 4337 4401 4333
+ 3758 3800
+ 717 4403
+ 917 4340
+ 827 4405
= 4406 1
+ 3758 4391
+ 827 4340
+ 917 4409
= 4410 4232
refl 4408
law 4412
subst 4411 4391 4336 4392 4413
+ 827 4232
+ 917 4364
= 4415 4416
+ 867 8
+ 867 1
+ 5 4419
= 4418 4420
all 4421
spec 34 717 770
spec 4422 3758 4423
spec 4417 3800 4424
subst 4407 4408 4337 4414 4425
= 4060 4364
= 4059 1
* 827 4130
+ 17 129
* 867 4430
= 4431 1
+ 1841 3720
+ 4077 4075
= 4434 1
+ 3758 3720
+ 917 4075
= 4437 4232
refl 4436
law 4439
subst 4438 3720 3800 4394 4440
+ 1 4075
= 4434 4442
refl 4433
law 4444
subst 4443 1841 3758 4264 4445
subst 4435 4436 4403 4441 4446
* 867 25
+ 4077 1864
= 4448 4449
spec 4159 5 4160
spec 4450 114 4451
subst 4432 4433 4403 4447 4452
= 4059 1864
spec 3738 5 3739
refl 4066
law 4456
subst 4454 137 4130 4455 4457
subst 4428 4429 4403 4453 4458
refl 4067
law 4460
subst 4427 4066 4403 4459 4461
subst 4072 4404 4337 4426 4462
subst 4072 4337 4074 4402 4463
subst 4072 4074 4069 4335 4464
mp 4070 4071 4465
intro 4466
mp 4064 4065 4467
intro 4468
mp 4058 770 4469
intro 4470
gen 4471
mp 3690 770 4472
intro 4473
dne 4474
mp 4047 770 4475
intro 4476
gen 4477
mp 3693 770 4478
intro 4479
dne 4480
mp 4039 770 4481
intro 4482
gen 4483
mp 442 770 4484
intro 4485
dne 4486
mp 4032 770 4487
intro 4488
gen 4489
mp 445 770 4490
intro 4491
dne 4492
intro 4493
intro 4494
gen 4495
gen 4496
gen 4497
gen 4498
mp 468 4025 4499
intro 4500
+ 114 148
= 471 4502
imp 4503 86
all 4504
imp 4505 86
= 471 148
imp 4507 86
all 4508
imp 4509 86
+ 129 5
= 438 4511
imp 4512 86
all 4513
imp 4514 86
= 438 129
imp 4516 86
all 4517
imp 4518 86
imp 4515 4519
imp 1076 4520
= 1677 5
imp 4522 86
all 4523
imp 4524 86
= 1677 18
imp 4526 86
all 4527
imp 4528 86
= 1677 17
imp 4530 86
all 4531
imp 4532 86
imp 4529 4533
imp 4525 4534
all 4535
spec 421 114 770
spec 4536 17 4537
spec 4521 150 4538
= 150 150
spec 4508 5 770
refl 150
law 4542
mp 4540 4541 4543
intro 4544
mp 4510 4539 4545
= 322 423
spec 4504 1 770
= 469 1
= 1 4502
refl 423
law 4551
subst 4550 423 424 770 4552
+ 0 469
= 1 4554
= 4554 1
+ 0 1230
spec 3 1230 770
= 4554 2
spec 1315 1 1316
refl 424
law 4561
subst 4559 322 1230 4560 4562
subst 4556 4557 1230 4558 4563
subst 4555 424 1230 4564 4562
subst 4549 1230 424 4565 4560
subst 4549 424 423 4553 4566
mp 4547 4548 4567
intro 4568
mp 4506 4546 4569
mp 496 770 4570
intro 4571
gen 4572
mp 427 770 4573
intro 4574
dne 4575
mp 404 770 4576
intro 4577
gen 4578
mp 430 770 4579
intro 4580
dne 4581
intro 4582
gen 4583
gen 4584
mp 434 4501 4585
intro 4586
+ 5 17
= 322 4588
imp 4589 86
all 4590
imp 4591 86
= 471 18
imp 4593 86
all 4594
imp 4595 86
imp 4596 1066
imp 1385 4597
= 438 18
imp 4599 86
all 4600
imp 4601 86
imp 4602 1076
imp 1072 4603
all 4604
spec 416 17 770
spec 4605 1 4606
spec 4598 5 4607
mp 412 4608 770
spec 2137 1 2138
subst 1066 8 13 4610 770
mp 4592 4609 4611
intro 4612
intro 4613
gen 4614
gen 4615
gen 4616
mp 422 4587 4617
intro 4618
+ 114 17
= 471 4620
imp 4621 86
all 4622
+ 129 114
+ 4624 1
= 4625 129
imp 4626 86
all 4627
imp 4628 86
spec 94 129 770
subst 4525 0 17 3265 4630
intro 4631
= 115 0
imp 4633 86
all 4634
imp 4635 86
spec 250 17 770
+ 114 129
+ 4638 1
+ 0 129
= 4639 4640
imp 4641 86
all 4642
imp 4643 86
+ 4511 1
+ 0 5
= 4645 4646
imp 4647 86
all 4648
imp 4649 86
= 130 0
imp 4651 86
all 4652
imp 4653 86
imp 4650 4654
+ 435 5
+ 4656 1
= 4657 18
imp 4658 86
all 4659
imp 4660 86
= 2537 17
imp 4662 86
all 4663
imp 4664 86
imp 4661 4665
all 4666
spec 168 17 770
spec 4667 0 4668
spec 4655 114 4669
= 4625 4640
imp 4671 86
all 4672
imp 4673 86
= 4639 4624
imp 4675 86
all 4676
imp 4677 86
+ 129 435
+ 4679 1
+ 435 129
= 4680 4681
imp 4682 86
all 4683
imp 4684 86
+ 4681 1
= 4686 5
imp 4687 86
all 4688
imp 4689 86
= 4680 5
imp 4691 86
all 4692
imp 4693 86
imp 4690 4694
imp 4685 4695
+ 0 114
+ 435 717
+ 4698 1
= 4699 17
imp 4700 86
all 4701
imp 4702 86
= 4699 5
imp 4704 86
all 4705
imp 4706 86
imp 110 4707
imp 4703 4708
all 4709
+ 17 114
spec 127 4711 770
spec 4710 4620 4712
spec 4696 4697 4713
= 4711 4620
= 4638 1
imp 4716 4694
spec 112 4711 770
spec 4717 4620 4718
= 1 4624
spec 3738 17 3739
refl 4620
law 4722
subst 4720 4620 4711 4721 4723
mp 4715 4719 4724
mp 4678 4714 4725
= 130 4640
imp 4727 86
all 4728
imp 4729 86
= 4686 435
imp 4731 86
all 4732
imp 4733 86
= 2537 5
imp 4735 86
all 4736
imp 4737 86
imp 4738 4690
imp 4734 4739
+ 717 435
+ 4741 1
= 4742 17
imp 4743 86
all 4744
imp 4745 86
= 4742 5
imp 4747 86
all 4748
imp 4749 86
imp 110 4750
imp 4746 4751
all 4752
spec 127 4620 770
spec 4753 114 4754
spec 4740 4697 4755
mp 4629 4756 770
= 114 4697
= 129 1
imp 4759 4738
spec 112 114 770
spec 4760 4697 4761
= 1 4640
spec 3 114 770
refl 4697
law 4765
subst 4763 4697 114 4764 4766
mp 4758 4762 4767
mp 4730 4757 4768
mp 4674 4726 4769
mp 4644 4670 4770
mp 4636 4637 4771
mp 315 4632 4772
intro 4773
= 2289 129
imp 4775 86
all 4776
imp 4777 86
= 4625 436
imp 4779 86
all 4780
imp 4781 86
= 4686 1140
imp 4783 86
all 4784
imp 4785 86
+ 1140 1
= 4787 5
imp 4788 86
all 4789
imp 4790 86
imp 4791 4690
imp 4786 4792
spec 4753 471 4754
spec 4793 114 4794
= 4620 471
= 4624 1
imp 4797 4690
spec 112 4620 770
spec 4798 471 4799
= 1 436
refl 471
law 4802
subst 4801 471 4620 770 4803
mp 4796 4800 4804
mp 4782 4795 4805
= 2062 129
imp 4807 86
all 4808
imp 4809 86
= 2289 1133
imp 4811 86
all 4812
imp 4813 86
* 717 114
= 4787 4815
imp 4816 86
all 4817
imp 4818 86
+ 4815 1
= 4820 5
imp 4821 86
all 4822
imp 4823 86
imp 4824 4791
imp 4819 4825
+ 3720 1
= 4827 17
imp 4828 86
all 4829
imp 4830 86
= 4827 5
imp 4832 86
all 4833
imp 4834 86
imp 110 4835
imp 4831 4836
all 4837
spec 127 471 770
spec 4838 469 4839
spec 4826 114 4840
= 2537 435
imp 4842 86
all 4843
imp 4844 86
= 2542 717
imp 4846 86
all 4847
imp 4848 86
= 4787 1142
imp 4850 86
all 4851
imp 4852 86
imp 110 4853
imp 4849 4854
= 4364 827
imp 4856 86
all 4857
imp 4858 86
+ 3904 1
= 4860 1841
imp 4861 86
all 4862
imp 4863 86
imp 110 4864
imp 4859 4865
all 4866
= 4419 114
imp 4868 86
all 4869
imp 4870 86
+ 4077 1
= 4872 150
imp 4873 86
all 4874
imp 4875 86
imp 110 4876
imp 4871 4877
all 4878
all 4879
spec 159 129 770
spec 4880 129 4881
spec 4867 1 4882
spec 4855 5 4883
spec 99 129 770
mp 4845 4884 4885
mp 206 4886 3128
mp 4814 4841 4887
= 469 114
= 1133 1
imp 4890 4824
spec 112 469 770
spec 4891 114 4892
mp 4889 4893 770
mp 4810 4888 4894
mp 4778 4806 4895
mp 4629 4774 4896
mp 1389 770 4897
intro 4898
= 1677 129
imp 4900 86
all 4901
imp 4902 86
spec 4901 1 770
= 1822 4624
+ 1 1142
= 4906 2674
= 1142 129
imp 4907 4908
+ 1 3904
= 4910 13
= 3904 5
imp 4911 4912
all 4913
spec 46 438 770
spec 4914 114 4915
spec 4909 129 4916
= 3383 1
+ 1133 438
+ 4815 1142
= 4920 1
* 435 25
* 717 137
= 4923 1
= 4923 1677
refl 4922
law 4926
subst 4925 25 5 770 4927
subst 4924 436 4624 770 4928
= 1 4923
* 717 115
+ 4815 1677
= 4931 4932
* 827 8
+ 1841 1720
= 4934 4935
all 4936
spec 71 435 770
spec 4937 17 4938
spec 4933 1 4939
subst 4930 4922 4919 4940 4927
subst 4921 4922 4624 4929 4941
= 3383 4906
= 1 4815
refl 1133
law 4945
subst 4944 1133 129 770 4946
refl 1822
law 4948
subst 4943 129 1133 4947 4949
subst 4918 4919 4624 4942 4950
mp 4905 4917 4951
mp 1386 4904 4952
intro 4953
mp 4903 770 4954
intro 4955
gen 4956
mp 109 770 4957
intro 4958
dne 4959
mp 1389 770 4960
intro 4961
mp 202 4899 4962
intro 4963
dne 4964
mp 1389 770 4965
intro 4966
gen 4967
mp 4623 770 4968
intro 4969
dne 4970
mp 1385 770 4971
intro 4972
gen 4973
mp 403 770 4974
intro 4975
dne 4976
intro 4977
intro 4978
gen 4979
gen 4980
gen 4981
mp 417 4619 4982
intro 4983
mp 384 770 770
intro 4985
intro 4986
mp 386 770 4987
intro 4988
dne 4989
mp 255 770 770
intro 4991
intro 4992
mp 383 4990 4993
intro 4994
dne 4995
mp 255 770 4996
mp 386 770 3434
intro 4998
dne 4999
mp 374 770 5000
mp 790 770 770
intro 5002
intro 5003
mp 792 810 5004
intro 5005
dne 5006
spec 789 1 5007
mp 378 5008 770
mp 374 5009 770
intro 5010
intro 5011
gen 5012
mp 390 5001 5013
intro 5014
mp 393 4997 5015
intro 5016
intro 5017
gen 5018
gen 5019
gen 5020
mp 400 4984 5021
intro 5022
+ 17 51
+ 5024 1
+ 5 51
= 5025 5026
imp 5027 86
all 5028
imp 5029 86
= 4645 18
imp 5031 86
all 5032
imp 5033 86
= 130 17
imp 5035 86
all 5036
imp 5037 86
imp 5034 5038
all 5039
spec 168 5 770
spec 5040 1 5041
spec 166 51 5042
= 171 5026
imp 5044 86
all 5045
imp 5046 86
= 5025 170
imp 5048 86
all 5049
imp 5050 86
+ 114 51
+ 5052 1
= 5053 278
imp 5054 86
all 5055
imp 5056 86
= 5053 5
imp 5058 86
all 5059
imp 5060 86
imp 1582 5061
imp 5057 5062
+ 1 51
+ 129 51
+ 5065 1
= 5066 17
imp 5067 86
all 5068
imp 5069 86
= 5066 5
imp 5071 86
all 5072
imp 5073 86
imp 110 5074
imp 5070 5075
all 5076
spec 127 5026 770
spec 5077 6 5078
spec 5063 5064 5079
= 5026 6
= 5024 1
imp 5082 5061
spec 112 5026 770
spec 5083 6 5084
+ 51 5
= 1 170
= 170 1
spec 2137 51 2138
= 1 5024
s 3655
+ 17 0
s 5092
= 5093 195
refl 5091
law 5095
subst 5094 3655 5 3657 5096
addS 5 0
law 5098
subst 5082 5091 6 5097 5099
refl 5026
law 5101
subst 5090 5026 6 5100 5102
subst 5088 5026 5086 5089 5103
refl 6
law 5105
subst 5087 6 5086 5104 5106
subst 5082 5086 6 5107 5089
mp 5081 5085 5108
mp 5051 5080 5109
= 7 5026
imp 5111 86
all 5112
imp 5113 86
imp 188 1582
imp 2559 5115
= 569 17
imp 5117 86
all 5118
imp 5119 86
imp 110 2492
imp 5120 5121
all 5122
spec 127 6 770
spec 5123 195 5124
spec 5116 5064 5125
mp 175 5126 770
= 195 5064
= 6 1
imp 5129 188
spec 112 195 770
spec 5130 5064 5131
= 1 5026
spec 15 1 770
spec 14 51 5134
refl 5064
law 5136
subst 5133 5064 266 5135 5137
= 5026 1
+ 1 0
s 5140
= 5091 195
add0 1
law 5143
refl 5141
law 5145
subst 5142 5140 1 5144 5146
addS 1 0
law 5148
subst 5139 5141 195 5147 5149
subst 5133 5064 195 5150 5137
subst 5129 5064 266 5135 5151
subst 5129 266 5064 5138 5152
mp 5128 5132 5153
mp 5114 5127 5154
mp 5047 5110 5155
mp 5030 5043 5156
intro 5157
gen 5158
gen 5159
mp 370 5023 5160
intro 5161
imp 334 86
all 5163
imp 5164 86
imp 2054 86
all 5166
imp 5167 86
spec 5166 1 770
imp 542 2054
imp 609 2086
all 5171
imp 2185 2113
all 5173
all 5174
spec 338 114 770
spec 5175 17 5176
spec 5172 5 5177
spec 5170 1 5178
mp 305 5179 770
mp 334 5169 5180
intro 5181
mp 5168 770 5182
intro 5183
gen 5184
mp 307 770 5185
intro 5186
dne 5187
mp 5165 770 5188
intro 5189
gen 5190
mp 310 3165 5191
intro 5192
dne 5193
mp 365 770 5194
intro 5195
= 5 5
imp 193 5197
+ 56 17
= 5199 17
imp 5200 86
all 5201
imp 5202 86
imp 5203 86
imp 188 5204
imp 5205 86
imp 270 5206
imp 5207 86
imp 5198 5208
imp 5209 86
spec 363 5 770
intro 1233
mp 5198 770 5212
mp 5207 5213 3232
intro 5214
mp 5210 5211 5215
intro 5216
mp 365 770 5217
intro 5218
mp 194 5196 5219
intro 5220
dne 5221
gen 5222
gen 5223
mp 367 5162 5224
intro 5225
mp 317 770 3269
mp 300 770 3260
spec 325 5 770
mp 304 770 2200
intro 5230
dne 5231
mp 302 5229 5232
intro 5233
mp 327 5228 5234
intro 5235
intro 5236
mp 331 5227 5237
intro 5238
intro 5239
gen 5240
gen 5241
gen 5242
gen 5243
mp 339 5226 5244
intro 5245
spec 271 1 770
mp 270 5247 770
imp 1957 86
all 5249
imp 5250 86
imp 1970 86
all 5252
imp 5253 86
subst 341 5 195 770 1233
= 7 170
imp 5256 86
all 5257
imp 5258 86
+ 2575 5
= 5260 129
imp 5261 86
all 5262
imp 5263 86
imp 5264 86
imp 5259 5265
imp 5266 86
imp 5267 86
all 5268
spec 295 1 770
spec 294 17 5270
+ 2587 1
= 5272 435
imp 5273 86
imp 1562 5274
imp 5275 86
imp 5276 86
all 5277
imp 5278 86
imp 5279 86
all 5280
imp 5281 86
= 7 570
imp 5283 86
all 5284
imp 5285 86
+ 575 1
= 5287 717
imp 5288 86
imp 5286 5289
imp 5290 86
imp 5291 86
all 5292
imp 5293 86
imp 5294 86
all 5295
imp 5296 86
spec 5295 1 770
= 171 278
imp 5299 86
all 5300
imp 5301 86
imp 5302 5262
imp 5303 86
spec 5277 5 770
mp 5302 770 770
mp 5261 5306 770
intro 5307
mp 5304 5305 5308
intro 5309
mp 5279 5298 5310
intro 5311
mp 5297 770 5312
intro 5313
gen 5314
mp 5263 770 5315
intro 5316
dne 5317
intro 5318
mp 5264 770 770
intro 5320
intro 5321
mp 5266 770 5322
intro 5323
dne 5324
mp 5264 5319 5325
intro 5326
mp 5259 770 770
intro 5328
intro 5329
mp 5266 770 5330
intro 5331
dne 5332
mp 5259 5327 5333
intro 5334
mp 5267 5335 770
mp 5282 770 5336
intro 5337
gen 5338
mp 5269 5271 5339
intro 5340
dne 5341
subst 5254 195 5 5255 5342
mp 5251 770 5343
intro 5344
gen 5345
mp 198 5248 5346
intro 5347
dne 5348
intro 5349
gen 5350
gen 5351
mp 314 5246 5352
intro 5353
= 284 170
imp 5355 86
all 5356
imp 5357 86
imp 5358 86
imp 282 5359
imp 5360 86
imp 5361 86
all 5362
imp 5363 86
imp 294 5364
all 5365
= 5260 0
imp 5367 86
all 5368
imp 5369 86
imp 5370 86
imp 5259 5371
imp 5372 86
imp 5373 86
all 5374
imp 5375 86
ind 294
+ 55 0
= 5378 0
imp 5379 86
all 5380
imp 5381 86
imp 5382 86
imp 276 5383
imp 5384 86
spec 5374 0 770
spec 276 1 770
mp 276 770 5387
* 195 0
+ 5389 0
= 5390 0
spec 5380 0 770
* 6 0
+ 5393 0
= 5394 1
mul0 195
law 5396
add0 5389
law 5398
subst 5395 5389 0 5397 5399
mp 5391 5392 5400
intro 5401
mp 5382 5388 5402
intro 5403
mp 5385 5386 5404
intro 5405
mp 5376 5377 5406
+ 578 5
= 5408 278
imp 5409 86
all 5410
imp 5411 86
imp 5412 86
imp 1562 5413
imp 5414 86
imp 5415 86
all 5416
imp 5417 86
mp 288 770 770
intro 5419
intro 5420
mp 290 770 5421
intro 5422
dne 5423
* 570 1
+ 5425 5
= 5426 568
imp 5427 86
all 5428
imp 5429 86
imp 5430 86
imp 5286 5431
imp 5432 86
imp 5433 86
all 5434
imp 5435 86
= 6 278
imp 5437 86
s 170
+ 5439 1
= 5440 568
imp 5441 86
all 5442
imp 5443 86
+ 578 170
= 5445 278
imp 5446 86
all 5447
imp 5448 86
imp 5449 86
imp 5444 5450
imp 5451 86
spec 5434 6 770
= 171 568
imp 5454 86
all 5455
imp 5456 86
imp 5088 86
s 278
+ 5459 1
= 5460 5
imp 5461 86
all 5462
imp 5463 86
imp 5458 5464
imp 1582 5465
spec 212 6 770
spec 5466 278 5467
mp 5457 5468 770
mp 5438 5469 770
mp 5444 770 5470
+ 283 6
= 5472 170
spec 5447 1 770
+ 575 170
= 5475 1
s 284
+ 575 17
s 5478
= 5479 195
refl 5477
law 5481
subst 5480 284 17 770 5482
addS 283 5
law 5484
subst 5476 5477 170 5483 5485
mp 5473 5474 5486
intro 5487
mp 5449 5471 5488
intro 5489
mp 5452 5453 5490
intro 5491
mp 5436 770 5492
intro 5493
+ 578 0
= 5495 278
imp 5496 86
all 5497
imp 5498 86
imp 5499 86
imp 2488 5500
imp 5501 86
spec 5434 0 770
spec 276 114 770
mp 2488 770 5504
* 278 195
+ 5506 0
= 5507 170
spec 5497 195 770
+ 3007 0
= 5510 1
+ 283 278
= 2850 1
+ 61 1
+ 61 170
= 5514 5515
= 1 568
subst 5087 6 278 770 5106
refl 278
law 5519
subst 5517 278 6 5518 5520
+ 55 6
refl 5522
law 5523
subst 5516 6 278 5521 5524
subst 5513 5472 170 5486 5525
mulS 278 1
law 5527
add0 5506
law 5529
subst 5511 5506 5512 5528 5530
subst 5511 5512 170 5526 5531
mp 5508 5509 5532
intro 5533
mp 5499 5505 5534
intro 5535
mp 5502 5503 5536
intro 5537
mp 5436 770 5538
intro 5539
mp 5438 5494 5540
intro 5541
dne 5542
mp 5436 770 5543
intro 5544
gen 5545
mp 287 5424 5546
intro 5547
dne 5548
intro 5549
mp 282 770 770
intro 5551
intro 5552
mp 290 770 5553
intro 5554
dne 5555
mp 282 5550 5556
mp 5418 770 5557
intro 5558
gen 5559
mp 293 770 5560
intro 5561
dne 5562
intro 5563
gen 5564
mp 5366 5407 5565
gen 5566
mp 296 5354 5567
intro 5568
gen 3256
mp 277 5569 5570
intro 5571
spec 200 1 770
mp 194 5573 3230
intro 5574
gen 5575
mp 272 5572 5576
intro 5577
mp 94 770 1240
spec 89 1 770
mp 89 770 5580
intro 770
intro 5582
gen 5583
mp 258 5581 5584
intro 5585
mp 261 5579 5586
intro 5587
gen 5588
mp 265 5578 5589
intro 5590
spec 216 1 770
spec 215 0 5592
mp 249 5593 770
mp 104 5594 3159
intro 5595
gen 5596
mp 251 5591 5597
intro 5598
* 595 1
= 5600 148
imp 5601 86
all 5602
imp 5603 86
spec 5602 1 770
= 1284 1
* 129 150
= 5607 471
refl 3896
law 5609
subst 5608 67 5 770 5610
* 1 741
= 1 5607
= 5607 1
* 114 1348
* 129 756
= 5616 1
* 1 237
* 5 595
= 5619 56
spec 1315 17 1316
refl 5618
law 5622
subst 5620 237 741 5621 5623
* 1230 17
* 765 1
* 5 471
= 5626 5627
spec 82 114 3762
spec 5628 17 5629
* 322 17
* 469 114
= 5632 1230
refl 5631
law 5634
subst 5633 322 1230 4560 5635
= 1 5632
spec 1327 1 1328
spec 3819 17 5638
subst 5637 5631 5615 5639 5635
subst 5617 5631 5625 5636 5640
subst 5617 5625 5618 5630 5641
subst 5617 5618 5612 5624 5642
subst 5608 67 1348 2131 5610
subst 5614 5615 5612 5643 5644
subst 5613 3896 5612 5645 5610
= 1295 1
* 17 1230
= 1298 1
* 1348 114
spec 3809 114 3810
* 67 114
= 1312 1314
refl 5652
law 5654
subst 5653 67 1348 2131 5655
= 1 1312
spec 1307 114 3822
subst 5657 5652 5648 5658 5655
subst 5649 5652 5650 5656 5659
subst 5649 5650 5612 5651 5660
= 1334 322
refl 3884
law 5663
subst 5662 322 1230 4560 5664
* 851 1
* 114 471
= 5666 5667
spec 3820 114 3821
spec 5668 1 5669
subst 5647 3884 5648 5665 5670
subst 5647 5648 5612 5661 5671
= 1284 61
refl 238
law 5674
subst 5673 237 741 5621 5675
subst 5606 775 5612 5672 5676
subst 5606 5612 3896 5646 5677
subst 5606 3896 150 5611 5678
mp 239 5605 5679
intro 5680
mp 5604 770 5681
intro 5682
gen 5683
mp 235 770 5684
intro 5685
dne 5686
intro 5687
gen 5688
gen 5689
gen 5690
mp 246 5599 5691
intro 5692
imp 119 86
= 223 222
= 115 129
imp 5696 86
all 5697
imp 5698 86
= 222 1267
imp 5700 1638
imp 5699 5701
= 1267 223
imp 5703 610
imp 5038 5704
all 5705
spec 228 5 770
spec 5706 17 5707
spec 5702 1 5708
imp 1572 86
imp 5710 1545
spec 208 17 770
spec 5711 5 5712
mp 5694 5713 770
mp 688 5709 5714
* 114 6
= 1 5716
refl 222
law 5718
subst 5717 222 223 770 5719
mp 5695 5715 5720
subst 341 5 17 5721 1233
mp 37 770 5722
intro 5723
= 1267 222
= 114 17
imp 5725 5726
imp 134 5727
* 129 195
= 5729 223
imp 5730 2294
imp 4665 5731
all 5732
spec 228 17 770
spec 5733 5 5734
spec 5728 1 5735
mp 119 5736 770
mp 224 5737 770
mp 37 770 5738
intro 5739
mp 5694 5724 5740
intro 5741
dne 5742
intro 5743
gen 5744
gen 5745
gen 5746
mp 232 5693 5747
intro 5748
* 1 6
= 5750 0
= 129 130
+ 129 0
= 1 5753
refl 2001
law 5755
subst 5754 2001 114 2003 5756
subst 5752 0 1 3228 5757
subst 4759 115 17 770 5758
intro 5759
= 5514 0
+ 754 1
= 5762 0
imp 5763 193
spec 220 61 770
spec 5764 1 5765
+ 754 5
= 5767 1
* 5 170
= 1 5769
mulS 1 5
law 5771
refl 5750
law 5773
subst 5770 5750 5514 5772 5774
subst 5768 5750 0 770 5775
mp 5761 5766 5776
mp 193 5760 5777
intro 5778
+ 5716 5750
+ 5716 0
= 5780 5781
+ 1 5769
= 5783 5140
= 5769 0
imp 5784 5785
* 17 278
+ 1 5787
= 5788 13
= 5787 5
imp 5789 5790
all 5791
spec 46 5750 770
spec 5792 0 5793
spec 5786 5716 5794
* 129 170
+ 5796 5769
= 5797 1
* 115 6
* 4511 170
= 5800 1
* 17 6
* 114 170
= 5803 1
+ 5796 0
= 1 5805
add0 5716
law 5807
refl 5781
law 5809
subst 5806 5781 5716 5808 5810
= 1 5796
refl 5716
law 5813
subst 5812 5716 5802 770 5814
subst 5804 5716 5781 5811 5815
* 1 170
= 5800 5817
refl 5799
law 5819
subst 5818 115 17 770 5820
subst 5801 5802 5781 5816 5821
+ 756 114
+ 61 5823
+ 1 5824
= 1 5800
* 4165 5086
+ 5 129
+ 51 17
* 5828 5829
= 5830 1
+ 1 61
+ 5832 5823
+ 5 754
+ 5834 1
+ 5 5762
= 5835 5836
spec 23 1 770
spec 22 61 5838
spec 5837 5823 5839
* 1 5086
* 114 5086
+ 5841 5842
* 5 5829
* 129 5829
+ 5844 5845
= 5846 1
+ 5832 5842
+ 5834 5845
= 5849 5835
= 5845 1
+ 114 756
spec 3738 756 3739
* 114 51
+ 5854 150
* 129 51
+ 5856 148
= 5857 1
+ 114 150
+ 129 148
= 5860 130
refl 5859
law 5862
subst 5861 150 756 1317 5863
+ 1 148
= 5857 5865
spec 53 114 770
refl 5855
law 5868
subst 5866 5854 114 5867 5869
subst 5858 5859 5852 5864 5870
* 129 266
+ 5856 471
= 5872 5873
* 435 8
+ 436 438
= 5875 5876
all 5877
spec 71 114 770
spec 5878 51 5879
spec 5874 5 5880
subst 5851 5855 5852 5871 5881
subst 5851 5852 5823 5853 5882
refl 5848
law 5884
subst 5850 5842 5823 5883 5885
+ 1 5845
= 5846 5887
= 5844 1
+ 52 61
* 5 51
+ 5891 754
+ 1 754
= 5892 5893
spec 53 1 770
refl 5890
law 5896
subst 5894 52 1 5895 5897
* 5 266
+ 5891 56
= 5899 5900
spec 71 1 770
spec 70 51 5902
spec 5901 5 5903
subst 5889 5890 5832 5898 5904
refl 5843
law 5906
subst 5888 5841 5832 5905 5907
subst 5847 5848 5833 5886 5908
* 5828 1
+ 56 471
= 5910 5911
spec 77 1 770
spec 76 114 5913
spec 5912 5086 5914
subst 5831 5843 5833 5909 5915
subst 5831 5833 5825 5840 5916
* 4165 6
* 5828 170
= 5919 5910
refl 5918
law 5921
subst 5920 6 5086 5104 5922
spec 3738 1 3739
subst 5818 115 4165 5924 5820
subst 5801 5918 5827 5923 5925
subst 5801 5827 5825 5917 5926
subst 5826 5799 5825 5927 5820
+ 5823 5832
+ 736 129
+ 5930 5834
= 5931 1
+ 61 114
+ 1 5933
+ 756 5934
+ 754 129
+ 5 5936
+ 736 5937
= 5938 1
+ 756 5933
+ 1 5940
+ 736 5936
+ 5 5942
= 5943 8
+ 736 5762
+ 736 1
+ 754 5946
= 5945 5947
+ 846 8
+ 846 1
+ 5 5950
= 5949 5951
all 5952
spec 34 756 770
spec 5953 61 5954
spec 5948 114 5955
refl 5941
law 5957
subst 5944 5940 5824 5956 5958
+ 736 8
+ 5 5946
= 5960 5961
spec 5953 1 5954
spec 5962 5933 5963
subst 5939 5941 5825 5959 5964
+ 114 5832
+ 756 5966
+ 129 5834
+ 736 5968
= 5969 5946
= 5968 1
+ 114 61
+ 1 5972
+ 129 754
+ 5 5974
= 5975 8
spec 3738 61 3739
refl 5973
law 5978
subst 5976 5972 5933 5977 5979
+ 129 8
+ 5 130
= 5981 5982
+ 435 8
+ 5 2537
= 5984 5985
all 5986
spec 34 114 770
spec 5987 1 5988
spec 5983 61 5989
subst 5971 5973 5934 5980 5990
refl 5967
law 5992
subst 5970 5966 5934 5991 5993
+ 5930 1
+ 736 130
= 5995 5996
+ 846 5
+ 5998 1
= 5999 5949
all 6000
spec 23 756 770
spec 6001 114 6002
spec 5997 5832 6003
subst 5932 5967 5935 5994 6004
subst 5932 5935 5825 5965 6005
+ 5823 5750
+ 5930 5769
= 6008 5995
= 5769 1
= 5769 56
subst 6011 6 5086 5104 5774
subst 6010 5841 5832 5905 6012
refl 6007
law 6014
subst 6009 5750 5832 6013 6015
= 5797 5783
= 5796 1
= 5796 471
subst 6019 6 5086 5104 5814
subst 6018 5842 5823 5883 6020
refl 5780
law 6022
subst 6017 5716 5823 6021 6023
subst 5798 6007 5929 6016 6024
subst 5798 5929 5825 6006 6025
subst 5798 5825 5799 5928 6026
subst 5798 5799 5781 5822 6027
mp 5782 5795 6028
mp 5751 5779 6029
mp 5726 770 6030
intro 6031
gen 6032
mp 118 770 6033
intro 6034
dne 6035
intro 6036
intro 6037
gen 6038
gen 6039
gen 6040
mp 229 5749 6041
intro 6042
+ 5 195
= 6044 0
= 195 0
imp 6045 6046
imp 219 6047
all 6048
= 5140 0
imp 6050 3206
ind 219
mp 6051 6052 3222
= 9 0
nz 8
law 6055
s 18
= 6057 1
+ 17 6
= 1 6059
addS 5 1
law 6061
refl 6044
law 6063
subst 6060 6044 9 6062 6064
subst 6058 6044 0 770 6065
mp 6054 6056 6066
intro 6067
dne 6068
intro 6069
intro 6070
gen 6071
mp 6049 6053 6072
gen 6073
mp 221 6043 6074
intro 6075
= 171 17
imp 6077 86
all 6078
imp 6079 86
spec 183 5 770
spec 5123 1 5124
spec 1584 5 6082
imp 612 1582
imp 123 6084
spec 212 5 770
spec 6085 1 6086
mp 110 6087 770
mp 189 6088 770
mp 188 6083 6089
mp 206 6090 770
mp 6080 6081 6091
intro 6092
dne 6093
intro 6094
intro 6095
gen 6096
gen 6097
mp 217 6076 6098
intro 6099
mp 194 5573 770
= 569 114
imp 6102 86
all 6103
imp 6104 86
spec 6103 1 770
+ 568 5
= 6107 1
= 1 135
refl 137
law 6110
subst 6109 137 17 770 6111
subst 316 17 137 6112 3264
= 6107 130
+ 51 4165
+ 114 195
+ 129 6
= 1 6117
= 6117 1
+ 114 266
+ 129 5086
= 6121 1
+ 51 115
+ 51 4511
= 6124 266
refl 6123
law 6126
subst 6125 115 4165 5924 6127
+ 129 266
+ 51 130
= 6129 6130
spec 5987 51 5988
spec 6131 1 6132
subst 6122 6123 6115 6128 6133
= 6117 130
refl 6116
law 6136
subst 6135 195 266 5152 6137
subst 6119 6120 6115 6134 6138
subst 6118 6116 6115 6139 6137
+ 51 114
+ 6141 1
+ 51 129
+ 6143 5
= 6144 1
+ 6143 1
= 6146 6130
+ 5086 1
+ 51 8
= 6148 6149
all 6150
spec 23 51 770
spec 6151 114 6152
spec 6147 1 6153
subst 6145 6123 6115 6128 6154
= 6107 13
= 568 1
spec 3738 51 3739
= 1 5065
= 5065 1
s 2001
s 5753
= 6162 195
refl 6161
law 6164
subst 6163 2001 114 2003 6165
addS 114 0
law 6167
subst 6160 6161 278 6166 6168
refl 5052
law 6170
subst 6159 5052 278 6169 6171
subst 6157 5052 6141 6158 6172
refl 590
law 6174
subst 6156 278 6141 6173 6175
subst 6108 6142 6115 6155 6176
subst 6108 6115 6116 6140 6177
subst 6114 195 5 5255 6178
subst 6108 137 17 6113 6179
mp 1575 6106 6180
intro 6181
mp 6105 770 6182
intro 6183
gen 6184
mp 198 6101 6185
intro 6186
dne 6187
mp 1578 770 6188
intro 6189
= 114 115
= 1 2001
add0 17
law 6193
refl 5092
law 6195
subst 6192 5092 17 6194 6196
subst 6191 0 1 3228 6197
subst 2268 25 5 770 6198
mp 37 770 6199
intro 6200
dne 6201
mp 1578 770 6202
intro 6203
mp 194 6190 6204
intro 6205
dne 6206
mp 1578 770 6207
intro 6208
gen 6209
mp 109 770 6210
intro 6211
dne 6212
intro 6213
intro 6214
gen 6215
gen 6216
mp 213 6100 6217
intro 6218
imp 188 86
= 8 170
imp 6221 86
all 6222
imp 6223 86
imp 6220 6224
all 6225
imp 208 6226
all 6227
imp 104 86
imp 6229 249
all 6230
ind 208
mp 104 770 3159
intro 6233
dne 6234
intro 6235
gen 6236
mp 6231 6232 6237
= 8 568
imp 6239 86
all 6240
imp 6241 86
spec 177 1 770
spec 176 17 6243
spec 5711 1 770
imp 1572 2520
spec 177 17 770
spec 6246 1 6247
mp 123 6248 770
subst 2492 195 5 5255 6249
mp 1578 770 6250
intro 6251
mp 3120 6245 6252
mp 3124 6244 6253
subst 6242 195 5 5255 6254
mp 1473 770 6255
intro 6256
gen 6257
mp 198 6101 6258
intro 6259
dne 6260
mp 6224 770 6261
intro 6262
= 8 278
imp 6264 86
all 6265
imp 6266 86
spec 104 6 770
subst 6267 0 1 3228 6268
mp 6224 770 6269
intro 6270
mp 194 6263 6271
intro 6272
dne 6273
intro 6274
gen 6275
intro 6276
gen 6277
mp 6228 6238 6278
mp 209 6219 6279
intro 6280
imp 6046 86
= 6 195
imp 6283 86
all 6284
imp 6285 86
imp 6282 6286
imp 200 6287
all 6288
imp 3206 86
= 0 195
imp 6291 86
all 6292
imp 6293 86
imp 6290 6294
ind 200
mp 3206 770 1610
intro 6297
dne 6298
intro 6299
mp 6295 6296 6300
= 195 195
spec 6284 1 770
refl 195
law 6304
mp 6302 6303 6305
intro 6306
intro 6307
intro 6308
gen 6309
mp 6289 6301 6310
mp 201 6281 6311
intro 6312
mp 188 6083 770
spec 112 1 770
spec 111 5 6315
subst 341 5 1 770 1233
mp 1520 6316 6317
mp 206 6314 6318
mp 6080 6081 6319
intro 6320
intro 6321
gen 6322
gen 6323
mp 192 6313 6324
intro 6325
nz 1
law 6327
= 6044 3655
+ 1 6
= 6330 5140
= 6 0
imp 6331 6332
+ 1 170
= 6334 13
= 170 5
imp 6335 6336
all 6337
spec 46 195 770
spec 6338 0 6339
spec 6333 5 6340
= 6059 1
+ 170 5
= 6343 1
= 1 5092
refl 3655
law 6346
subst 6345 3655 5 3657 6347
subst 6344 5 3655 6348 770
+ 51 13
= 1 6343
+ 5829 5
= 6352 1
+ 51 18
= 6354 266
refl 6149
law 6356
subst 6355 8 13 4610 6357
+ 5829 1
+ 51 25
= 6359 6360
spec 6151 5 6152
spec 6361 1 6362
subst 6353 6149 6350 6358 6363
= 6343 13
refl 7
law 6366
subst 6365 6 5086 5104 6367
subst 6344 6148 6350 6364 6368
subst 6351 7 6350 6369 6367
+ 5 266
+ 17 5086
= 6372 1
+ 17 266
= 6374 6360
+ 114 8
+ 5 115
= 6376 6377
all 6378
spec 34 5 770
spec 6379 51 6380
spec 6375 1 6381
subst 6373 6149 6350 6358 6382
= 6059 25
subst 6384 195 266 5152 6064
subst 6342 6371 6350 6383 6385
subst 6342 6350 7 6370 6386
subst 6342 7 3655 6349 6387
mp 6329 6341 6388
mp 6046 6328 6389
mp 86 770 6390
intro 6391
gen 6392
mp 181 770 6393
intro 6394
dne 6395
intro 6396
gen 6397
mp 184 6326 6398
intro 6399
spec 2557 1 770
+ 278 5
= 6402 195
= 1 137
refl 25
law 6405
subst 6404 25 5 770 6406
subst 341 5 25 6407 1233
= 6402 1
+ 51 42
s 25
s 137
= 1 6412
= 6412 1
+ 42 51
+ 4130 51
= 6416 1
+ 1 5829
= 6371 6149
spec 34 1 770
spec 33 51 6420
spec 6419 17 6421
+ 1 5024
+ 5 5052
= 6424 8
spec 4166 51 4167
refl 6423
law 6427
subst 6425 5024 5829 6426 6428
+ 4130 1
= 6430 6377
spec 22 17 5838
spec 6431 51 6432
subst 6417 6423 6418 6429 6433
subst 6417 6418 6410 6422 6434
s 42
= 1 6416
+ 42 0
s 6438
+ 4130 0
s 6440
= 6441 195
add0 42
law 6443
refl 6439
law 6445
subst 6442 6438 42 6444 6446
addS 42 0
law 6448
subst 6417 6439 6436 6447 6449
refl 6415
law 6451
subst 6437 6415 6436 6450 6452
= 6412 195
refl 6411
law 6455
subst 6454 25 42 4168 6456
subst 6414 6436 6415 6453 6457
subst 6414 6415 6410 6435 6458
subst 6413 6411 6410 6459 6456
+ 6141 5
= 6461 1
+ 51 137
= 6463 266
refl 6360
law 6465
subst 6464 25 42 4168 6466
= 6142 6123
spec 6151 17 6152
spec 6468 1 6469
subst 6462 6360 6410 6467 6470
= 6402 13
= 278 1
= 1 5052
= 5052 1
= 6161 195
refl 5093
law 6477
subst 6476 5092 17 6194 6478
addS 17 0
law 6480
subst 6475 5093 170 6479 6481
refl 5024
law 6483
subst 6474 5024 170 6482 6484
subst 6473 5024 5829 6426 6485
refl 171
law 6487
subst 6472 170 5829 6486 6488
subst 6409 6359 6410 6471 6489
subst 6409 6410 6411 6460 6490
subst 6403 25 5 6408 6491
mp 172 6401 6492
intro 6493
mp 2559 770 6494
intro 6495
gen 6496
mp 109 770 6497
intro 6498
dne 6499
intro 6500
gen 6501
gen 6502
mp 178 6400 6503
intro 6504
spec 132 1 770
+ 115 5
= 6507 18
= 4645 115
= 4511 114
imp 6509 6510
+ 435 17
+ 6512 1
= 6513 8
= 6512 5
imp 6514 6515
all 6516
spec 40 115 770
spec 6517 17 6518
spec 6511 5 6519
+ 4511 17
= 6521 1
+ 1 4130
+ 135 5
= 1 6524
= 6524 1
+ 4430 5
= 6527 1
+ 5 4165
spec 6379 1 6380
spec 32 114 6530
+ 17 4511
= 6532 25
refl 6377
law 6534
subst 6533 115 4165 5924 6535
+ 4430 1
+ 17 130
= 6537 6538
= 161 6376
all 6540
spec 23 5 770
spec 6541 114 6542
spec 6539 1 6543
subst 6528 6377 6529 6536 6544
subst 6528 6529 6523 6531 6545
= 6524 13
refl 161
law 6548
subst 6547 137 4130 4455 6549
subst 6526 6430 6523 6546 6550
subst 6525 161 6523 6551 6549
+ 4165 5
+ 5828 17
= 6554 1
+ 1 137
+ 5 135
= 6557 8
refl 6556
law 6559
subst 6558 137 4130 4455 6560
+ 5828 1
= 6562 5982
spec 22 114 5838
spec 6563 5 6564
subst 6555 6556 6523 6561 6565
= 6521 42
refl 6507
law 6568
subst 6567 115 4165 5924 6569
subst 6522 6553 6523 6566 6570
subst 6522 6523 161 6552 6571
subst 6522 161 18 770 6572
mp 6508 6520 6573
mp 116 6506 6574
intro 6575
mp 134 770 6576
intro 6577
gen 6578
mp 164 770 6579
intro 6580
dne 6581
intro 6582
gen 6583
gen 6584
gen 6585
mp 169 6505 6586
intro 6587
+ 1271 1
= 6589 148
imp 6590 86
all 6591
imp 6592 86
* 717 129
+ 6594 1
= 6595 1271
imp 6596 86
all 6597
imp 6598 86
+ 756 471
+ 1271 6600
= 6601 148
spec 6597 6600 770
+ 736 61
+ 6594 6604
= 6605 1230
+ 717 17
= 1 6607
refl 4656
law 6609
subst 6608 4656 129 770 6610
subst 2074 129 4656 6611 2688
* 6607 5
+ 736 6613
+ 6594 6614
* 6607 1
= 6615 6616
= 1 4511
refl 115
law 6619
subst 6618 115 17 770 6620
subst 316 17 115 6621 3264
= 6615 1
+ 756 846
+ 1288 6624
+ 61 6625
* 4656 115
* 6607 4511
= 1 6628
= 6628 1
+ 5 435
* 6631 4165
+ 17 717
* 6633 5828
= 6634 1
+ 61 756
+ 1288 846
+ 6636 6637
+ 754 736
+ 3879 981
+ 6639 6640
= 6641 1
+ 756 6637
+ 61 6643
+ 736 6640
+ 754 6645
= 6646 5762
+ 3879 1
+ 736 6648
+ 3879 5946
= 6649 6650
spec 5953 1288 5954
spec 6651 846 6652
refl 6644
law 6654
subst 6647 6643 6625 6653 6655
+ 6639 1
= 6657 5947
+ 741 5
+ 6659 1
+ 741 8
= 6660 6661
all 6662
spec 23 61 770
spec 6663 756 6664
spec 6658 6637 6665
subst 6642 6644 6626 6656 6666
* 5 4165
* 435 4165
+ 6668 6669
* 17 5828
* 717 5828
+ 6671 6672
= 6673 1
+ 6636 6669
+ 6639 6672
= 6676 6657
= 6672 1
+ 438 1271
+ 1142 6594
= 6680 1
+ 1288 1271
+ 3879 6594
= 6683 6648
= 1677 3756
spec 63 435 770
spec 6685 114 6686
refl 6682
law 6688
subst 6684 1271 846 6687 6689
+ 1 6594
= 6680 6691
spec 6685 1 6686
refl 6679
law 6694
subst 6692 438 1288 6693 6695
subst 6681 6682 6637 6690 6696
* 717 8
+ 1142 1677
= 6698 6699
spec 4937 1 4938
spec 6700 114 6701
subst 6678 6679 6637 6697 6702
refl 6675
law 6704
subst 6677 6669 6637 6703 6705
+ 1 6672
= 6673 6707
= 6671 1
+ 56 756
+ 66 736
+ 1 736
= 6711 6712
= 67 1348
spec 63 5 770
spec 6714 1 6715
refl 6710
law 6717
subst 6713 56 61 6716 6718
* 114 8
+ 150 322
= 6720 6721
all 6722
spec 71 5 770
spec 6723 1 6724
spec 69 114 6725
subst 6709 6710 6636 6719 6726
refl 6670
law 6728
subst 6708 6668 6636 6727 6729
subst 6674 6675 6638 6706 6730
* 6633 1
+ 67 1677
= 6732 6733
* 137 1
+ 322 56
= 6735 6736
all 6737
spec 77 5 770
spec 6738 435 6739
spec 6734 4165 6740
subst 6635 6670 6638 6731 6741
subst 6635 6638 6626 6667 6742
* 6631 115
* 6633 4511
= 6745 6732
refl 6744
law 6747
subst 6746 115 4165 5924 6748
* 1 4511
= 6628 6750
spec 4235 5 4236
refl 6627
law 6753
subst 6751 4656 6631 6752 6754
subst 6630 6744 6632 6749 6755
subst 6630 6632 6626 6743 6756
subst 6629 6627 6626 6757 6754
+ 1288 756
+ 61 6759
+ 846 6760
+ 3879 736
+ 754 6762
+ 981 6763
= 6764 1
+ 846 6759
+ 61 6766
+ 981 6762
+ 754 6768
= 6769 5762
= 6768 1
+ 846 756
+ 1288 6772
+ 981 736
+ 3879 6774
= 6775 6648
+ 981 1
+ 1 981
= 6777 6778
spec 15 846 770
spec 6779 756 6780
refl 6773
law 6782
subst 6776 6772 6624 6781 6783
+ 981 6648
+ 3879 6777
= 6785 6786
+ 1091 8
+ 1091 1
+ 5 6789
= 6788 6790
all 6791
spec 34 846 770
spec 6792 1288 6793
spec 6787 756 6794
subst 6771 6773 6625 6784 6795
refl 6767
law 6797
subst 6770 6766 6625 6796 6798
+ 981 5762
+ 754 6777
= 6800 6801
spec 6792 61 6793
spec 6802 6759 6803
subst 6765 6767 6626 6799 6804
* 4656 1
+ 756 6806
+ 846 6807
+ 981 6614
= 6809 6777
= 6614 1
+ 61 1288
+ 756 6812
+ 754 3879
+ 736 6814
= 6815 1
+ 756 1288
+ 61 6817
+ 736 3879
+ 754 6819
= 6820 5762
= 5946 6712
spec 15 756 770
spec 6822 1288 6823
refl 6818
law 6825
subst 6821 6817 6759 6824 6826
spec 5948 1288 5955
subst 6816 6818 6760 6827 6828
= 6614 5946
= 6613 1
* 6631 1
* 6633 5
= 6833 1
+ 56 438
+ 66 1142
= 6836 1
+ 61 438
+ 754 1142
= 6839 5762
refl 6838
law 6841
subst 6840 438 1288 6693 6842
= 6836 4906
refl 6835
law 6845
subst 6844 56 61 6716 6846
subst 6837 6838 6812 6843 6847
spec 6734 1 6740
subst 6834 6835 6812 6848 6849
= 6613 61
refl 6806
law 6852
subst 6851 4656 6631 6752 6853
subst 6831 6832 6812 6850 6854
refl 6807
law 6856
subst 6830 6806 6812 6855 6857
subst 6811 6813 6760 6829 6858
refl 6808
law 6860
subst 6810 6807 6760 6859 6861
+ 1 6614
= 6615 6863
+ 1271 6807
refl 6865
law 6866
subst 6864 1271 846 6687 6867
subst 6623 6808 6761 6862 6868
subst 6623 6761 6626 6805 6869
subst 6623 6626 6627 6758 6870
subst 6617 115 17 6622 6871
subst 6606 4656 129 6612 6872
mp 6602 6603 6873
intro 6874
mp 6599 770 6875
intro 6876
gen 6877
mp 118 770 6878
intro 6879
dne 6880
mp 6593 770 6881
intro 6882
gen 6883
mp 133 770 6884
intro 6885
dne 6886
intro 6887
intro 6888
gen 6889
gen 6890
gen 6891
gen 6892
mp 160 6588 6893
intro 6894
+ 435 114
+ 6896 1
= 6897 135
imp 6898 86
all 6899
imp 6900 86
+ 717 129
+ 6902 1
= 6903 6896
imp 6904 86
all 6905
imp 6906 86
+ 6896 8
= 6908 135
spec 6905 8 770
+ 6902 18
= 6911 4165
+ 6607 1
= 6911 6913
= 6911 1
+ 114 435
+ 5 6916
+ 1 6917
+ 4656 115
+ 6607 4511
= 1 6920
= 6920 1
+ 6631 4165
+ 6633 5828
= 6924 1
+ 1 6916
+ 5 6926
spec 32 6916 6530
+ 435 4165
+ 5 6929
+ 717 5828
+ 17 6931
= 6932 25
= 6931 1
+ 1 6896
+ 5 6902
= 6936 8
spec 4235 114 4236
refl 6935
law 6939
subst 6937 6896 6916 6938 6940
+ 827 8
+ 5 4364
= 6942 6943
all 6944
spec 34 435 770
spec 6945 1 6946
spec 4121 114 6947
subst 6934 6935 6926 6941 6948
refl 6930
law 6950
subst 6933 6929 6926 6949 6951
+ 6633 1
+ 17 2542
= 6953 6954
spec 6541 435 6542
spec 6955 4165 6956
subst 6925 6930 6927 6952 6957
subst 6925 6927 6918 6928 6958
+ 6631 115
+ 6633 4511
= 6961 6953
refl 6960
law 6963
subst 6962 115 4165 5924 6964
+ 1 4511
= 6920 6966
refl 6919
law 6968
subst 6967 4656 6631 6752 6969
subst 6922 6960 6923 6965 6970
subst 6922 6923 6918 6959 6971
subst 6921 6919 6918 6972 6969
+ 6916 13
+ 129 717
+ 6975 4588
= 6976 1
+ 1 6631
+ 114 6978
+ 5 6633
+ 129 6980
= 6981 1
+ 114 6631
+ 1 6983
+ 129 6633
+ 5 6985
= 6986 8
+ 129 25
= 6988 6538
spec 5987 5 5988
spec 6989 435 6990
refl 6984
law 6992
subst 6987 6983 6917 6991 6993
spec 5983 6631 5989
subst 6982 6984 6918 6994 6995
+ 435 13
+ 114 6997
+ 717 4588
+ 129 6999
= 7000 130
= 6999 1
+ 1 4656
+ 5 6607
= 7004 8
refl 7003
law 7006
subst 7005 4656 6631 6752 7007
spec 4121 5 6947
subst 7002 7003 6978 7008 7009
refl 6998
law 7011
subst 7001 6997 6978 7010 7012
+ 6975 1
+ 129 2542
= 7014 7015
= 4657 5984
all 7017
spec 23 114 770
spec 7018 435 7019
spec 7016 13 7020
subst 6977 6998 6979 7013 7021
subst 6977 6979 6918 6996 7022
+ 6916 8
+ 6975 18
= 7025 7014
refl 7024
law 7027
subst 7026 8 13 4610 7028
+ 1 18
= 6911 7030
refl 6908
law 7032
subst 7031 6896 6916 6938 7033
subst 6915 7024 6974 7029 7034
subst 6915 6974 6918 7023 7035
subst 6915 6918 6919 6973 7036
subst 6914 115 17 6622 7037
subst 6912 4656 129 6612 7038
mp 6909 6910 7039
intro 7040
mp 6907 770 7041
intro 7042
gen 7043
mp 118 770 7044
intro 7045
dne 7046
mp 6901 770 7047
intro 7048
gen 7049
mp 133 770 7050
intro 7051
dne 7052
intro 7053
intro 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 147 6895 7059
intro 7060
= 5981 17
spec 2539 8 770
+ 435 18
= 7064 1
= 7064 13
= 1 6512
refl 4511
law 7068
subst 7067 4511 114 770 7069
refl 114
law 7071
subst 1911 114 4511 7070 7072
+ 1 5828
+ 6512 5
= 1 7075
= 7075 1
+ 17 435
+ 7078 5
= 7079 1
+ 5 2674
spec 32 129 6530
+ 17 4656
= 7083 25
spec 3871 1 3872
refl 5982
law 7086
subst 7084 130 2674 7085 7087
+ 7078 1
+ 17 2537
= 7089 7090
spec 6541 129 6542
spec 7091 1 7092
subst 7080 5982 7081 7088 7093
subst 7080 7081 7074 7082 7094
= 7075 13
spec 3871 5 3872
refl 4645
law 7098
subst 7096 4511 5828 7097 7099
subst 7077 6562 7074 7095 7100
subst 7076 4645 7074 7101 7099
+ 129 13
+ 435 4588
= 7104 1
+ 5 6512
= 7106 8
refl 6966
law 7108
subst 7107 4511 5828 7097 7109
spec 4122 1 4123
spec 5986 5 7111
subst 7105 6966 7074 7110 7112
= 7064 2537
refl 5981
law 7115
subst 7114 8 13 4610 7116
subst 7065 7103 7074 7113 7117
subst 7065 7074 4645 7102 7118
subst 7066 4511 114 7073 7119
subst 7065 115 17 6622 7120
mp 7062 7063 7121
intro 7122
mp 2541 770 7123
intro 7124
gen 7125
mp 118 770 7126
intro 7127
dne 7128
mp 5038 770 7129
intro 7130
gen 7131
mp 118 770 7132
intro 7133
dne 7134
intro 7135
intro 7136
gen 7137
gen 7138
gen 7139
mp 128 7061 7140
intro 7141
= 3655 1
spec 108 0 770
= 5092 1
subst 7145 5 1 770 3657
mp 7143 7144 7146
intro 7147
intro 7148
gen 7149
gen 7150
mp 113 7142 7151
intro 7152
spec 102 1 770
mp 3 7154 2215
intro 7155
gen 7156
mp 105 7153 7157
intro 7158
= 5140 1
spec 97 0 770
mp 7160 7161 5144
intro 7162
gen 7163
mp 100 7159 7164
intro 7165
* 1 0
= 7167 0
spec 92 0 770
mul0 1
law 7170
mp 7168 7169 7171
intro 7172
gen 7173
mp 95 7166 7174
intro 7175
spec 87 51 770
mp 53 7177 5895
intro 7178
gen 7179
mp 90 7176 7180
intro 7181
* 66 195
* 17 223
= 7183 7184
imp 81 7185
all 7186
* 56 0
* 5 7167
= 7188 7189
ind 81
* 66 0
= 7192 1
= 1990 67
= 1 3208
refl 7167
law 7196
subst 7195 7167 0 7171 7197
refl 3208
law 7199
subst 7194 0 7167 7198 7200
= 1 1990
mul0 5
law 7203
subst 7202 3208 0 7204 7200
subst 1601 3208 7189 7201 7205
mul0 56
law 7207
subst 7193 0 7189 7206 7208
mp 7190 7191 7209
* 237 6
= 7211 1
+ 79 66
* 237 5
+ 7214 237
= 7215 1
+ 80 66
* 114 66
+ 7218 237
= 7219 1
+ 56 5
* 17 7221
+ 66 17
* 114 7223
= 7224 322
= 1 5802
mulS 5 1
law 7227
refl 223
law 7229
subst 7226 223 7221 7228 7230
refl 7222
law 7232
subst 7225 7221 223 7231 7233
= 1 7224
* 114 301
+ 7218 322
= 7236 7237
* 129 8
+ 469 471
= 7239 7240
all 7241
spec 71 17 770
spec 7242 56 7243
spec 7238 5 7244
subst 7235 7222 7217 7245 7233
subst 7220 7222 7184 7234 7246
+ 1 237
= 7215 7248
refl 7213
law 7250
subst 7249 79 80 770 7251
subst 7216 7217 7184 7247 7252
mulS 66 1
law 7254
subst 7212 7213 7184 7253 7255
intro 7256
gen 7257
mp 7187 7210 7258
gen 7259
gen 7260
mp 84 7182 7261
intro 7262
* 4620 5
= 7264 1
* 1 18
* 5 4620
= 7267 1
+ 1348 61
+ 756 754
= 7270 1
+ 67 61
+ 150 754
= 7273 1950
spec 63 1 770
spec 62 5 7275
refl 7272
law 7277
subst 7274 61 56 7276 7278
= 7270 5893
spec 62 17 7275
refl 7269
law 7282
subst 7280 1348 67 7281 7283
subst 7271 7272 74 7279 7284
* 5 115
+ 756 56
= 7286 7287
spec 70 17 5902
spec 7288 5 7289
subst 7268 7269 74 7285 7290
* 4620 1
* 1 4620
= 7292 7293
spec 63 18 770
spec 7294 1 7295
subst 7265 7266 74 7291 7296
gen 7297
gen 7298
gen 7299
mp 78 7263 7300
intro 7301
* 17 6044
+ 66 222
= 7303 7304
imp 69 7305
all 7306
* 5 5140
+ 56 3208
= 7308 7309
ind 69
* 17 3655
= 7312 1
= 66 1
+ 56 0
+ 66 0
= 7316 301
refl 7315
law 7318
subst 7317 0 3208 7205 7319
= 1 7316
add0 56
law 7322
subst 7321 7315 56 7323 7319
subst 7314 7315 7309 7320 7324
= 7312 67
refl 7308
law 7327
subst 7326 5140 1 5144 7328
subst 7313 56 7309 7325 7329
mp 7310 7311 7330
* 114 6059
= 7332 1
* 17 9
* 114 6057
= 7335 1
+ 65 17
* 114 18
+ 7338 114
= 7339 1
+ 68 17
+ 237 150
+ 7342 114
= 7343 1
+ 67 17
+ 66 7345
+ 150 114
+ 237 7347
= 7348 538
mulS 17 1
law 7350
subst 5717 222 7345 7351 5719
refl 7346
law 7353
subst 7349 7345 222 7352 7354
+ 7342 1
+ 237 1950
= 7356 7357
+ 2275 1
+ 595 8
= 7359 7360
all 7361
spec 23 66 770
spec 7362 67 7363
spec 7358 17 7364
subst 7344 7346 7304 7355 7365
= 7339 4165
refl 7337
law 7368
subst 7367 65 68 770 7369
subst 7340 7341 7304 7366 7370
mulS 17 8
law 7372
subst 7336 7337 7304 7371 7373
= 7332 322
refl 7303
law 7376
subst 7375 6044 9 6062 7377
subst 7333 7334 7304 7374 7378
intro 7379
gen 7380
mp 7307 7331 7381
gen 7382
gen 7383
mp 72 7302 7384
intro 7385
* 195 5
= 223 7387
imp 62 7388
all 7389
= 7167 48
ind 62
= 3208 1
= 1 2218
spec 49 1 770
refl 48
law 7396
subst 7394 48 0 7395 7397
subst 7393 0 48 7398 7171
mp 7391 7392 7399
= 5802 1
= 7223 1
+ 61 5
* 6 17
= 1 7404
spec 59 1 770
spec 58 5 7406
refl 7387
law 7408
subst 7405 7387 7403 7407 7409
= 7223 42
refl 7221
law 7412
subst 7411 56 61 770 7413
subst 7402 7403 7387 7410 7414
subst 7401 7221 7387 7415 7228
intro 7416
gen 7417
mp 7390 7400 7418
gen 7419
mp 64 7386 7420
intro 7421
* 6 195
+ 223 195
= 7423 7424
imp 58 7425
all 7426
+ 7167 0
= 5389 7428
ind 58
= 5393 1
+ 3208 0
= 1 7432
add0 7167
law 7434
refl 7428
law 7436
subst 7433 7428 7167 7435 7437
subst 1601 7167 7428 7438 7198
subst 7431 0 7428 7439 5397
mp 7429 7430 7440
* 170 6
= 7442 1
+ 2572 170
= 7444 1
+ 57 6
+ 66 5
+ 7447 170
= 7448 1
+ 57 5
s 7450
+ 7447 17
s 7452
= 7453 1
+ 7221 1
s 7455
+ 7223 5
s 7457
= 7458 1
+ 7221 195
+ 7223 6
= 7461 6330
refl 7460
law 7463
subst 7462 7221 223 7231 7464
= 1 7461
addS 7221 1
law 7467
subst 7466 7460 7456 7468 7464
subst 7459 7460 7424 7465 7469
= 7453 195
+ 7447 1
+ 301 5
= 7472 7473
+ 2206 1
+ 538 5
= 7475 7476
all 7477
spec 29 56 770
spec 7478 1 7479
spec 7474 5 7480
refl 7451
law 7482
subst 7471 7450 7455 7481 7483
subst 7454 7456 7424 7470 7484
addS 57 5
law 7486
subst 7449 7451 7424 7485 7487
= 7444 6334
subst 7489 55 57 770 5524
subst 7445 7446 7424 7488 7490
mulS 6 1
law 7492
subst 7443 5522 7424 7491 7493
intro 7494
gen 7495
mp 7427 7441 7496
gen 7497
mp 60 7422 7498
intro 7499
= 5891 1
+ 7167 1
+ 3208 5
= 7503 1
= 7503 13
refl 7502
law 7506
subst 7505 7167 0 7171 7507
subst 7504 2 1 2215 7508
mulS 1 0
law 7510
subst 7501 7502 1 7509 7511
gen 7512
mp 54 7500 7513
intro 7514
* 0 195
= 7516 0
imp 49 7517
all 7518
* 0 0
= 7520 0
ind 49
mul0 0
law 7523
mp 7521 7522 7524
* 0 6
= 7526 1
+ 48 0
+ 2218 0
= 7529 1
add0 48
law 7531
subst 7530 48 0 770 7532
mulS 0 1
law 7534
subst 7527 7528 0 7533 7535
intro 7536
gen 7537
mp 7519 7525 7538
mp 50 7515 7539
intro 7540
= 115 25
imp 7542 5726
= 130 8
imp 7544 2294
all 7545
spec 40 17 770
spec 7546 5 7547
spec 7543 1 7548
= 137 1
= 4130 1
spec 14 5 5134
subst 7551 13 8 7552 770
subst 7550 42 8 7553 4168
mp 36 7549 7554
intro 7555
gen 7556
gen 7557
gen 7558
mp 47 7541 7559
intro 7560
+ 17 195
= 7562 6044
imp 7563 37
imp 38 7564
all 7565
= 3655 5140
imp 7567 106
ind 38
subst 7145 5140 1 5144 770
subst 611 3655 1 7570 6348
intro 7571
mp 7568 7569 7572
= 6411 9
inj 25 8
law 7575
+ 114 6
= 7577 1
subst 7578 6044 9 6062 770
= 1 7577
addS 17 1
law 7581
refl 7562
law 7583
subst 7580 7562 6411 7582 7584
subst 6414 7562 9 7579 7585
mp 7574 7576 7586
mp 36 770 7587
intro 7588
intro 7589
gen 7590
mp 7566 7573 7591
gen 7592
gen 7593
mp 41 7561 7594
intro 7595
+ 114 18
= 7597 1
+ 4620 5
= 7599 1
+ 4588 1
+ 4711 1
+ 17 115
= 7602 7603
spec 6541 17 6542
spec 7604 1 7605
= 7599 13
spec 4166 5 4167
refl 19
law 7609
subst 7607 18 4588 7608 7610
subst 7600 7601 31 7606 7611
= 1 7599
+ 4620 1
+ 114 25
= 7614 7615
= 4645 5981
all 7617
spec 23 17 770
spec 7618 5 7619
spec 7616 1 7620
subst 7613 19 20 7621 7610
subst 7598 19 31 7612 7622
gen 7623
gen 7624
gen 7625
mp 35 7596 7626
intro 7627
+ 17 13
+ 137 17
= 1 7630
spec 7618 1 7619
spec 6540 5 7632
refl 26
law 7634
subst 7631 26 7629 7633 7635
= 7597 115
refl 20
law 7638
subst 7637 8 13 4610 7639
subst 7598 7629 26 7636 7640
subst 7600 20 26 7641 7621
gen 7642
gen 7643
gen 7644
mp 30 7628 7645
intro 7646
+ 18 195
+ 17 6044
= 7648 7649
imp 21 7650
all 7651
+ 8 0
+ 5 5140
= 7653 7654
ind 21
+ 18 0
= 7657 1
= 18 25
= 1 3655
refl 5140
law 7661
subst 7660 5140 1 5144 7662
refl 8
law 7664
subst 7659 1 5140 7663 7665
add0 8
law 7667
subst 7658 8 7654 7666 7668
mp 7655 7656 7669
+ 4620 6
= 7671 1
s 19
s 7599
= 7674 1
s 20
s 7597
= 7677 1
+ 17 9
+ 114 6057
= 7680 115
refl 7679
law 7682
subst 7681 9 6044 6065 7683
= 1 7680
addS 17 8
law 7686
subst 7685 7679 7676 7687 7683
subst 7678 7679 7649 7684 7688
= 7674 195
refl 7673
law 7691
subst 7690 19 20 770 7692
subst 7675 7676 7649 7689 7693
addS 18 1
law 7695
subst 7672 7673 7649 7694 7696
intro 7697
gen 7698
mp 7652 7670 7699
gen 7700
gen 7701
mp 24 7647 7702
intro 7703
+ 195 5
= 6044 7705
imp 14 7706
all 7707
= 5140 2
ind 14
= 1 4646
refl 2
law 7712
subst 7711 2 1 2215 7713
subst 7143 1 2 7714 5144
mp 7709 7710 7715
s 13
+ 6 17
= 1 7718
spec 11 1 770
spec 10 5 7720
refl 7705
law 7722
subst 7719 7705 7717 7721 7723
= 6057 195
refl 9
law 7726
subst 7725 8 13 770 7727
subst 6058 7717 7705 7724 7728
subst 6342 9 7705 7729 6062
intro 7730
gen 7731
mp 7708 7716 7732
gen 7733
mp 16 7704 7734
intro 7735
+ 6 195
s 6044
= 7737 7738
imp 10 7739
all 7740
+ 195 0
= 7742 5141
ind 10
+ 6 0
= 7745 1
subst 6283 1 5140 7663 6305
add0 195
law 7748
subst 7746 195 5141 7747 7749
mp 7743 7744 7750
+ 170 6
= 7752 1
s 7
s 6343
= 7755 1
s 9
s 6057
= 7758 195
refl 7757
law 7760
subst 7759 9 6044 6065 7761
= 7755 195
refl 7754
law 7764
subst 7763 7 9 770 7765
subst 7756 7757 7738 7762 7766
addS 6 1
law 7768
subst 7753 7754 7738 7767 7769
intro 7770
gen 7771
mp 7741 7751 7772
gen 7773
mp 12 7736 7774
intro 7775
+ 0 195
= 7777 195
imp 3 7778
all 7779
+ 0 0
= 7781 0
ind 3
add0 0
law 7784
mp 7782 7783 7785
+ 0 6
= 7787 1
s 2
s 4646
= 7790 195
refl 7789
law 7792
subst 7791 2 1 770 7793
addS 0 1
law 7795
subst 7788 7789 195 7794 7796
intro 7797
gen 7798
mp 7780 7786 7799
mp 4 7776 7800"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 3 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((n3 * n2) * n4) = (n3 * n0)) → False)) → False) → (((((∀ n4 : Nat, ((((n3 * n2) * n4) = (n3 * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n3 * n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n1)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = (n3 * n2)) → False)) → False)))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((∃ n4 : Nat, (((n3 * n2) * n4) = (n3 * n0))) ∧ ((∃ n4 : Nat, (((n3 * n2) * n4) = (n3 * n1))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n3 * n0))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n1))) → (∃ n5 : Nat, ((n4 * n5) = (n3 * n2))))))))))))) :=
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
