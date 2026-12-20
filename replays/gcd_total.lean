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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
imp 27 5
all 28
imp 29 5
all 30
all 31"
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
all 671
= 25 17
imp 673 86
all 674
imp 675 86
= 115 114
imp 677 86
all 678
imp 679 86
imp 485 351
all 681
imp 682 86
imp 227 683
imp 684 86
imp 685 86
imp 350 686
imp 687 86
imp 688 86
all 689
imp 690 86
imp 680 691
= 25 129
imp 693 86
all 694
imp 695 86
imp 696 668
all 697
hyp
spec 671 5 699
spec 698 5 700
spec 692 1 701
spec 99 5 699
mp 676 702 703
gen 704
gen 705
intro 706
= 25 250
imp 708 86
all 709
imp 710 86
imp 711 668
all 712
all 713
imp 671 714
all 715
= 25 0
imp 717 86
all 718
imp 719 86
imp 720 668
all 721
all 722
ind 671
imp 346 228
all 725
imp 726 86
imp 89 727
imp 728 86
imp 729 86
imp 227 730
imp 731 86
spec 666 1 699
= 67 17
imp 734 86
all 735
imp 736 86
imp 346 346
imp 227 738
all 739
imp 740 86
imp 737 741
imp 742 86
imp 743 86
imp 407 744
imp 745 86
spec 222 5 699
mp 720 747 699
refl 5
law 749
subst 313 5 0 748 750
spec 236 1 699
subst 746 0 5 751 752
mp 732 733 753
intro 754
intro 755
gen 756
gen 757
mp 723 724 758
imp 312 86
= 1 5
imp 287 761
= 295 17
imp 763 86
all 764
imp 765 86
imp 766 86
imp 272 767
imp 768 86
imp 293 769
imp 770 86
imp 762 771
imp 772 86
imp 773 86
all 774
spec 338 1 699
spec 337 5 776
imp 655 86
all 778
imp 779 86
imp 502 86
all 781
= 8 129
imp 783 86
all 784
imp 785 86
= 25 411
imp 787 86
all 788
imp 789 86
imp 790 668
v n6
= 25 792
imp 793 86
all 794
imp 795 86
imp 796 668
all 797
spec 798 1 699
spec 791 17 799
= 7 545
imp 801 86
all 802
imp 803 86
spec 341 1 699
spec 340 114 805
= 115 545
imp 807 86
all 808
imp 809 86
= 130 5
imp 811 86
all 812
imp 813 86
imp 814 188
imp 635 815
= 567 17
imp 817 86
all 818
imp 819 86
= 567 5
imp 821 86
all 822
imp 823 86
imp 110 824
imp 820 825
all 826
spec 127 195 699
spec 827 17 828
spec 816 250 829
mp 770 699 699
intro 831
intro 832
mp 772 699 833
intro 834
dne 835
= 0 17
imp 837 86
= 2 114
imp 839 86
all 840
imp 841 86
= 0 1
imp 843 86
imp 844 242
imp 104 845
spec 212 0 699
spec 846 17 847
spec 104 17 699
mp 842 848 849
refl 0
law 851
subst 193 0 17 699 852
mp 287 699 853
intro 854
mp 838 850 855
mp 293 836 856
mp 272 699 699
intro 858
intro 859
mp 768 857 860
intro 861
dne 862
mp 272 830 863
mp 810 864 699
mp 804 806 865
mp 786 800 866
= 56 792
imp 868 86
all 869
imp 870 86
imp 871 486
all 872
imp 873 86
imp 350 874
imp 875 86
imp 876 86
imp 485 877
imp 878 86
imp 879 86
all 880
imp 881 86
spec 880 1 699
= 129 0
= 17 114
imp 884 885
= 238 411
imp 887 86
all 888
imp 889 86
+ 414 114
= 891 129
imp 892 86
all 893
imp 894 86
imp 895 86
imp 571 896
imp 897 86
imp 890 898
imp 899 86
imp 886 900
imp 901 86
imp 871 227
imp 350 903
all 904
imp 905 86
imp 485 906
imp 907 86
imp 908 86
imp 346 909
imp 910 86
imp 911 879
imp 902 912
= 411 0
= 5 129
imp 914 915
= 238 792
imp 917 86
all 918
imp 919 86
= 171 792
imp 921 86
all 922
imp 923 86
* 792 1
+ 925 17
= 926 411
imp 927 86
all 928
imp 929 86
imp 930 86
imp 924 931
imp 932 86
imp 920 933
imp 934 86
imp 916 935
imp 936 86
v n7
= 56 938
imp 939 86
all 940
imp 941 86
imp 942 227
imp 346 943
all 944
imp 945 86
imp 871 946
imp 947 86
imp 948 86
imp 227 949
imp 950 86
imp 942 903
all 952
imp 953 86
imp 485 954
imp 955 86
imp 956 86
imp 871 957
imp 958 86
imp 951 959
imp 937 960
all 961
= 792 0
imp 963 626
= 238 938
imp 965 86
all 966
imp 967 86
= 171 938
imp 969 86
all 970
imp 971 86
* 938 1
+ 973 17
= 974 114
imp 975 86
all 976
imp 977 86
imp 978 86
imp 972 979
imp 980 86
imp 968 981
imp 982 86
imp 964 983
imp 984 86
v n8
= 56 986
imp 987 86
all 988
imp 989 86
imp 990 227
imp 346 991
all 992
imp 993 86
imp 942 994
imp 995 86
imp 996 86
imp 227 997
imp 998 86
imp 990 360
all 1000
imp 1001 86
imp 346 1002
imp 1003 86
imp 1004 86
imp 942 1005
imp 1006 86
imp 999 1007
imp 985 1008
all 1009
all 1010
spec 660 114 699
spec 1011 17 1012
spec 962 5 1013
spec 913 1 1014
mp 647 1015 699
mp 502 1016 699
mp 655 883 1017
intro 1018
mp 882 699 1019
intro 1020
gen 1021
mp 782 867 1022
intro 1023
dne 1024
mp 780 699 1025
intro 1026
gen 1027
mp 775 777 1028
intro 1029
dne 1030
mp 668 699 1031
intro 1032
subst 313 5 0 699 750
subst 746 0 5 1034 752
mp 732 733 1035
intro 1036
mp 668 699 1037
intro 1038
mp 760 1033 1039
intro 1040
dne 1041
intro 1042
gen 1043
gen 1044
intro 1045
gen 1046
mp 716 759 1047
mp 672 707 1048
intro 1049
imp 485 903
all 1051
imp 1052 86
imp 485 1053
imp 1054 86
imp 1055 86
imp 350 1056
imp 1057 86
imp 1058 879
imp 871 351
all 1060
imp 1061 86
imp 227 1062
imp 1063 86
imp 1064 86
imp 485 1065
imp 1066 86
imp 346 903
all 1068
imp 1069 86
imp 485 1070
imp 1071 86
imp 1072 86
imp 227 1073
imp 1074 86
imp 1067 1075
all 1076
spec 371 17 699
spec 1077 114 1078
spec 1059 1 1079
+ 129 414
= 423 1081
imp 1082 86
all 1083
imp 1084 86
imp 1085 86
all 1086
imp 1087 86
* 792 5
+ 129 1089
+ 411 925
= 1090 1091
imp 1092 86
all 1093
imp 1094 86
imp 1095 86
all 1096
imp 1097 86
imp 911 1058
imp 1098 1099
* 938 5
+ 411 1101
+ 114 973
= 1102 1103
imp 1104 86
all 1105
imp 1106 86
imp 1107 86
all 1108
imp 1109 86
imp 485 943
all 1111
imp 1112 86
imp 871 1113
imp 1114 86
imp 1115 86
imp 350 1116
imp 1117 86
imp 1118 951
imp 1110 1119
all 1120
* 986 5
+ 129 1122
* 986 1
+ 114 1124
= 1123 1125
imp 1126 86
all 1127
imp 1128 86
imp 1129 86
all 1130
imp 1131 86
imp 350 991
all 1133
imp 1134 86
imp 942 1135
imp 1136 86
imp 1137 86
imp 346 1138
imp 1139 86
imp 1140 999
imp 1132 1141
all 1142
all 1143
spec 507 114 699
spec 1144 5 1145
spec 1121 17 1146
spec 1100 1 1147
imp 884 288
+ 414 5
= 1150 129
imp 1151 86
all 1152
imp 1153 86
imp 1154 86
imp 581 1155
imp 1156 86
imp 890 1157
imp 1158 86
imp 1149 1159
imp 1160 86
+ 17 1089
= 1162 1091
imp 1163 86
all 1164
imp 1165 86
imp 1166 86
all 1167
imp 1168 86
imp 1161 1169
= 1 129
imp 312 1171
= 323 411
imp 1173 86
all 1174
imp 1175 86
imp 1176 86
imp 322 1177
imp 1178 86
imp 318 1179
imp 1180 86
imp 1172 1181
imp 1182 86
+ 792 294
= 395 1184
imp 1185 86
all 1186
imp 1187 86
imp 1188 86
all 1189
imp 1190 86
imp 1183 1191
all 1192
spec 623 17 699
spec 1193 114 1194
spec 1170 5 1195
mp 647 1196 699
mp 1088 1148 1197
mp 502 1198 699
mp 494 1080 1199
intro 1200
intro 1201
gen 1202
gen 1203
gen 1204
gen 1205
mp 661 1050 1206
intro 1207
imp 287 193
+ 150 1
= 1210 129
imp 1211 86
imp 513 1212
imp 1213 86
imp 1214 86
all 1215
imp 1216 86
imp 293 1217
imp 1218 86
imp 1209 1219
imp 1220 86
imp 1221 86
all 1222
= 273 411
imp 1224 86
imp 272 1225
imp 1226 86
imp 1227 86
all 1228
imp 1229 86
imp 318 1230
imp 1231 86
imp 532 1232
imp 1233 86
imp 1234 86
all 1235
imp 1236 86
spec 540 17 699
spec 1237 5 1238
+ 411 447
= 446 1240
imp 1241 86
all 1242
imp 1243 86
imp 1244 86
all 1245
imp 1246 86
spec 1245 1 699
+ 5 67
* 17 0
+ 114 1250
= 1249 1251
spec 615 0 699
= 395 1
+ 150 17
= 1255 1
* 114 0
+ 129 1257
= 1 1258
= 1258 1
+ 114 0
add0 114
law 1262
= 1258 130
mul0 17
law 1265
refl 1251
law 1267
subst 1264 1250 0 1266 1268
subst 1260 1261 114 1263 1269
subst 1259 1251 114 1270 1268
= 5 114
imp 287 1272
= 171 114
imp 1274 86
all 1275
imp 1276 86
+ 294 17
= 1278 129
imp 1279 86
all 1280
imp 1281 86
imp 1282 86
imp 1277 1283
imp 1284 86
imp 293 1285
imp 1286 86
imp 1273 1287
imp 1288 86
imp 625 312
= 149 411
imp 1291 86
imp 581 1292
imp 1293 86
imp 1294 86
all 1295
imp 1296 86
imp 631 1297
imp 1298 86
imp 1290 1299
imp 1300 86
imp 625 1171
+ 447 5
= 1303 411
imp 1304 86
all 1305
imp 1306 86
imp 1307 86
imp 513 1308
imp 1309 86
imp 631 1310
imp 1311 86
imp 1302 1312
imp 1313 86
imp 1314 1211
imp 1301 1315
imp 884 312
= 7 792
imp 1318 86
all 1319
imp 1320 86
* 411 17
+ 1322 1
= 1323 792
imp 1324 86
imp 1321 1325
imp 1326 86
imp 1327 86
all 1328
imp 1329 86
imp 890 1330
imp 1331 86
imp 1317 1332
imp 1333 86
= 1 411
imp 884 1335
= 1150 792
imp 1337 86
all 1338
imp 1339 86
imp 1340 86
imp 581 1341
imp 1342 86
imp 890 1343
imp 1344 86
imp 1336 1345
imp 1346 86
imp 1347 583
imp 1334 1348
all 1349
= 515 938
imp 1351 86
imp 513 1352
imp 1353 86
imp 1354 86
all 1355
imp 1356 86
imp 293 1357
imp 1358 86
imp 509 1359
imp 1360 86
= 1 792
imp 287 1362
= 295 938
imp 1364 86
all 1365
imp 1366 86
imp 1367 86
imp 272 1368
imp 1369 86
imp 293 1370
imp 1371 86
imp 1363 1372
imp 1373 86
= 273 792
imp 1374 1375
imp 1361 1376
all 1377
all 1378
spec 611 114 699
spec 1379 17 1380
spec 1350 1 1381
spec 1316 5 1382
mp 1221 1383 699
mp 1289 1384 699
subst 1256 114 1251 1271 1385
* 1 17
+ 1387 5
= 1 1255
= 1255 42
* 1 114
= 294 1391
spec 63 17 699
spec 1392 1 1393
refl 323
law 1395
subst 1390 67 1387 1394 1396
subst 1389 323 1388 1397 1396
+ 5 1387
= 25 42
spec 15 5 699
spec 1400 1387 1401
= 395 25
refl 1249
law 1404
subst 1403 67 1387 1394 1405
subst 1254 1399 1388 1402 1406
subst 1254 1388 323 1398 1407
subst 1254 323 1251 1386 1408
mp 1252 1253 1409
intro 1410
mp 617 1248 1411
intro 1412
mp 1247 699 1413
intro 1414
gen 1415
mp 1223 1239 1416
intro 1417
dne 1418
intro 1419
gen 1420
gen 1421
gen 1422
mp 624 1208 1423
intro 1424
imp 287 86
imp 625 287
+ 572 1
= 1428 411
imp 1429 86
imp 581 1430
imp 1431 86
imp 1432 86
all 1433
imp 1434 86
imp 631 1435
imp 1436 86
imp 1427 1437
imp 1438 86
imp 1314 519
imp 1439 1440
imp 631 1441
imp 1347 586
imp 1334 1443
imp 890 1444
all 1445
imp 1375 86
imp 272 1447
imp 1448 86
imp 1374 1449
imp 1361 1450
imp 293 1451
all 1452
all 1453
spec 605 114 699
spec 1454 17 1455
spec 1446 5 1456
spec 1442 1 1457
mp 293 1458 856
mp 526 1459 699
mp 306 1460 699
mp 274 699 699
intro 1462
intro 1463
mp 276 1461 1464
intro 1465
dne 1466
mp 274 699 1467
intro 1468
+ 514 5
= 1470 1
mp 289 699 699
intro 1472
intro 1473
mp 305 699 1474
intro 1475
dne 1476
mp 287 1477 699
spec 3 1 699
= 1470 13
= 514 1
* 0 5
spec 49 5 699
= 514 1387
refl 66
law 1485
subst 1484 17 0 699 1486
subst 1481 1482 0 1483 1487
refl 273
law 1489
subst 1480 66 0 1488 1490
subst 1471 2 1 1479 1491
subst 1471 1 114 1478 1492
mp 274 699 1493
intro 1494
mp 1426 1469 1495
intro 1496
dne 1497
intro 1498
intro 1499
gen 1500
gen 1501
gen 1502
gen 1503
mp 612 1425 1504
intro 1505
mp 523 699 699
intro 1507
intro 1508
mp 525 699 1509
intro 1510
dne 1511
mp 293 1512 699
= 1470 129
imp 1514 86
imp 635 1515
imp 1516 86
= 636 411
imp 1518 86
all 1519
imp 1520 86
imp 1521 86
imp 635 1522
imp 1523 86
imp 571 1519
imp 1525 86
* 411 129
+ 1527 1
= 1528 792
imp 1529 86
imp 1321 1530
imp 1531 86
= 114 1
imp 626 86
imp 1533 1534
= 171 411
imp 1536 86
all 1537
imp 1538 86
+ 572 5
= 1540 411
imp 1541 86
imp 1539 1542
imp 1543 86
= 567 792
imp 1545 86
all 1546
imp 1547 86
+ 1527 17
= 1549 792
imp 1550 86
imp 1548 1551
imp 1552 86
+ 412 1
= 1554 792
imp 1555 86
imp 1321 1556
imp 1557 86
= 129 5
imp 1559 589
imp 1560 86
imp 1558 1561
imp 1553 1562
= 546 938
imp 1564 86
all 1565
imp 1566 86
* 792 411
+ 1568 114
= 1569 938
imp 1570 86
imp 1567 1571
imp 1572 86
= 7 938
imp 1574 86
all 1575
imp 1576 86
+ 1089 1
= 1578 938
imp 1579 86
imp 1577 1580
imp 1581 86
= 411 5
imp 1533 86
imp 1583 1584
imp 1585 86
imp 1582 1586
imp 1573 1587
all 1588
= 567 986
imp 1590 86
all 1591
imp 1592 86
* 938 792
+ 1594 17
= 1595 986
imp 1596 86
imp 1593 1597
imp 1598 86
= 7 986
imp 1600 86
all 1601
imp 1602 86
+ 1101 1
= 1604 986
imp 1605 86
imp 1603 1606
imp 1607 86
= 792 5
imp 1609 589
imp 1610 86
imp 1608 1611
imp 1599 1612
all 1613
all 1614
v n9
= 567 1616
imp 1617 86
all 1618
imp 1619 86
* 986 114
+ 1621 17
= 1622 1616
imp 1623 86
imp 1620 1624
imp 1625 86
= 7 1616
imp 1627 86
all 1628
imp 1629 86
+ 1122 1
= 1631 1616
imp 1632 86
imp 1630 1633
imp 1634 86
imp 1635 591
imp 1626 1636
all 1637
all 1638
all 1639
v n10
= 573 1641
imp 1642 86
imp 571 1643
imp 1644 86
= 582 1641
imp 1646 86
imp 581 1647
imp 1648 86
imp 1649 591
imp 1645 1650
all 1651
all 1652
all 1653
all 1654
spec 598 411 699
spec 1655 129 1656
spec 1640 114 1657
spec 1615 5 1658
spec 1589 1 1659
spec 1563 17 1660
mp 1544 1661 699
mp 1526 1662 699
mp 626 699 699
intro 1664
intro 1665
mp 1535 1663 1666
intro 1667
dne 1668
subst 1532 5 17 1669 699
intro 1670
mp 571 699 699
mp 1518 1672 699
intro 1673
mp 1526 1671 1674
mp 577 699 1675
intro 1676
gen 1677
mp 1520 699 1678
intro 1679
dne 1680
intro 1681
mp 1521 699 699
intro 1683
intro 1684
mp 1523 699 1685
intro 1686
dne 1687
mp 1521 1682 1688
intro 1689
mp 635 699 699
intro 1691
intro 1692
mp 1523 699 1693
intro 1694
dne 1695
mp 635 1690 1696
intro 1697
imp 625 915
imp 631 1524
imp 1700 86
imp 1699 1701
mp 1700 699 699
intro 1703
intro 1704
mp 1702 699 1705
intro 1706
dne 1707
mp 631 1708 699
mp 1524 1698 1709
intro 1710
mp 516 699 699
intro 1712
intro 1713
mp 518 699 1714
intro 1715
dne 1716
mp 516 1711 1717
intro 1718
mp 513 699 699
intro 1720
intro 1721
mp 518 699 1722
intro 1723
dne 1724
mp 513 1719 1725
intro 1726
mp 519 1727 699
mp 1517 699 1728
intro 1729
gen 1730
mp 521 1513 1731
intro 1732
dne 1733
intro 1734
intro 1735
intro 1736
gen 1737
gen 1738
gen 1739
gen 1740
mp 606 1506 1741
intro 1742
= 411 195
imp 1744 86
all 1745
spec 243 129 699
= 238 250
imp 1748 86
all 1749
imp 1750 86
= 238 545
imp 1752 86
all 1753
imp 1754 86
= 546 5
imp 1756 86
all 1757
imp 1758 86
imp 1759 242
imp 1755 1760
imp 110 242
imp 318 1762
all 1763
spec 127 51 699
spec 1764 170 1765
spec 1761 129 1766
imp 104 248
spec 177 0 699
spec 1768 17 1769
mp 842 1770 849
mp 1751 1767 1771
intro 1672
intro 1773
mp 576 699 1774
intro 1775
dne 1776
mp 571 1772 1777
mp 890 1747 1778
= 129 17
imp 587 86
imp 1780 1781
imp 1782 86
= 546 6
imp 1784 86
all 1785
imp 1786 86
* 195 129
+ 1788 114
= 1789 792
imp 1790 86
imp 1787 1791
imp 1792 86
* 195 17
+ 1794 5
= 1795 792
imp 1796 86
imp 175 1797
imp 1798 86
= 115 411
imp 1800 86
all 1801
imp 1802 86
+ 411 1
= 1804 114
imp 1805 86
all 1806
imp 1807 86
+ 792 1
= 1809 5
imp 1810 86
all 1811
imp 1812 86
= 8 792
imp 1814 86
all 1815
imp 1816 86
= 411 1
imp 1817 1818
imp 1813 1819
spec 216 129 699
spec 1820 17 1821
= 567 170
imp 1823 86
all 1824
imp 1825 86
* 6 114
+ 1827 17
= 1828 938
+ 55 129
= 1830 938
imp 1831 786
imp 1829 1832
imp 1826 1833
= 546 250
imp 1835 86
all 1836
imp 1837 86
* 170 5
+ 1839 114
= 1840 986
* 170 1
+ 1842 411
= 1843 986
imp 1844 206
imp 1841 1845
imp 1838 1846
all 1847
+ 547 1
= 1849 545
imp 1850 86
all 1851
imp 1852 86
* 250 5
+ 1854 129
= 1855 1616
+ 255 17
= 1857 1616
imp 1858 206
imp 1856 1859
imp 1853 1860
all 1861
all 1862
= 553 1641
= 556 1641
imp 1865 206
imp 1864 1866
imp 551 1867
all 1868
all 1869
all 1870
v n11
= 553 1872
= 556 1872
imp 1874 206
imp 1873 1875
imp 551 1876
all 1877
all 1878
all 1879
all 1880
spec 565 792 699
spec 1881 1 1882
spec 1871 5 1883
spec 1863 114 1884
spec 1848 17 1885
spec 1834 129 1886
mp 175 1887 699
mp 1796 1888 699
mp 1790 1889 699
mp 1808 1822 1890
= 1849 170
imp 1892 86
all 1893
imp 1894 86
* 6 411
+ 1896 129
= 1897 938
+ 55 17
= 1899 938
imp 1900 1817
imp 1898 1901
imp 1895 1902
s 792
+ 1904 1
= 1905 250
imp 1906 86
all 1907
imp 1908 86
+ 1839 411
= 1910 986
+ 1842 114
= 1912 986
imp 1913 206
imp 1911 1914
imp 1909 1915
all 1916
s 938
+ 1918 1
= 1919 545
imp 1920 86
all 1921
imp 1922 86
+ 1854 792
= 1924 1616
imp 1925 1859
imp 1923 1926
all 1927
all 1928
spec 1871 114 1883
spec 1929 5 1930
spec 1917 129 1931
spec 1903 17 1932
mp 1787 1933 699
mp 1790 1934 699
mp 1796 1935 699
mp 1803 1891 1936
mp 1780 699 1937
+ 1788 5
= 1789 1939
+ 1 129
= 1941 42
imp 1942 1780
+ 1 411
= 1944 13
imp 1945 1583
all 1946
spec 46 114 699
spec 1947 5 1948
spec 1943 1788 1949
= 1897 1
= 938 1
= 1828 1899
refl 129
law 1954
subst 1335 129 17 1937 1955
refl 1795
law 1957
subst 1953 17 129 1956 1958
= 1 1828
subst 1960 1795 792 699 1958
subst 1952 1795 1939 1959 1961
subst 1951 792 1939 1962 699
mp 1940 1950 1963
mp 587 1938 1964
intro 1965
intro 1966
mp 1796 699 699
intro 1968
intro 1969
mp 1798 699 1970
intro 1971
dne 1972
mp 1796 1967 1973
intro 1974
mp 175 699 699
intro 1976
intro 1977
mp 1798 699 1978
intro 1979
dne 1980
mp 175 1975 1981
intro 1982
+ 1391 17
= 1984 938
imp 1985 86
imp 824 1986
imp 1987 86
subst 1988 411 195 699 699
mp 1799 1983 1989
intro 1990
mp 1790 699 699
intro 1992
intro 1993
mp 1792 699 1994
intro 1995
dne 1996
mp 1790 1991 1997
intro 1998
mp 1787 699 699
intro 2000
intro 2001
mp 1792 699 2002
intro 2003
dne 2004
mp 1787 1999 2005
intro 2006
= 1849 5
imp 2008 86
all 2009
imp 2010 86
* 1 411
+ 2012 129
= 2013 938
imp 2014 86
imp 2011 2015
imp 2016 86
subst 2017 411 195 699 699
mp 1793 2007 2018
mp 1783 699 2019
intro 2020
gen 2021
mp 1746 1779 2022
intro 2023
dne 2024
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
gen 2030
gen 2031
gen 2032
mp 599 1743 2033
intro 2034
* 547 17
+ 2036 129
s 2037
+ 2038 1
= 2039 2037
imp 2040 86
all 2041
imp 2042 86
spec 183 553 699
* 547 5
+ 2045 114
+ 2046 1
= 2047 2037
imp 2048 86
all 2049
imp 2050 86
= 2039 2046
imp 2052 86
all 2053
imp 2054 86
* 1904 114
+ 2056 411
s 2057
+ 2058 1
* 1904 17
+ 2060 129
= 2059 2061
imp 2062 86
all 2063
imp 2064 86
+ 2061 1
= 2066 5
imp 2067 86
all 2068
imp 2069 86
= 2059 5
imp 2071 86
all 2072
imp 2073 86
imp 2070 2074
imp 2065 2075
* 1918 129
+ 2077 792
s 2078
+ 2079 1
= 2080 17
imp 2081 86
all 2082
imp 2083 86
= 2080 5
imp 2085 86
all 2086
imp 2087 86
imp 110 2088
imp 2084 2089
all 2090
s 553
spec 127 2092 699
spec 2091 556 2093
spec 2076 553 2094
+ 2036 547
+ 2096 1
= 2097 2046
imp 2098 86
all 2099
imp 2100 86
= 2039 2096
imp 2102 86
all 2103
imp 2104 86
+ 2056 1904
= 2059 2106
imp 2107 86
all 2108
imp 2109 86
+ 2106 1
= 2111 5
imp 2112 86
all 2113
imp 2114 86
imp 2115 2074
imp 2110 2116
+ 552 545
spec 2091 2118 2093
spec 2117 556 2119
+ 2036 545
+ 2121 1
= 2122 2096
imp 2123 86
all 2124
imp 2125 86
= 2039 2121
imp 2127 86
all 2128
imp 2129 86
+ 2056 547
= 2059 2131
imp 2132 86
all 2133
imp 2134 86
+ 2131 1
= 2136 5
imp 2137 86
all 2138
imp 2139 86
imp 2140 2074
imp 2135 2141
+ 552 250
spec 2091 2143 2093
spec 2142 2118 2144
= 2092 2143
= 2038 1
imp 2147 2074
spec 112 2092 699
spec 2148 2143 2149
= 1 2121
addS 552 114
law 2152
refl 2143
law 2154
subst 2151 2143 2092 2153 2155
mp 2146 2150 2156
mp 2130 2145 2157
+ 2036 1
= 2159 2036
imp 2160 86
all 2161
imp 2162 86
+ 2056 1
= 2164 2056
imp 2165 86
all 2166
imp 2167 86
+ 2056 5
= 2136 2169
imp 2170 86
all 2171
imp 2172 86
imp 2011 2173
imp 2168 2174
+ 2077 1
= 2176 2077
imp 2177 86
all 2178
imp 2179 86
+ 2077 17
+ 2181 1
+ 2077 5
= 2182 2183
imp 2184 86
all 2185
imp 2186 86
imp 110 2187
imp 2180 2188
all 2189
s 986
* 2191 411
+ 2192 1
= 2193 114
imp 2194 86
all 2195
imp 2196 86
+ 2192 17
+ 2198 1
= 2199 137
imp 2200 86
all 2201
imp 2202 86
imp 110 2203
imp 2197 2204
all 2205
all 2206
spec 146 552 699
spec 2207 552 2208
spec 2190 250 2209
spec 2175 545 2210
spec 99 552 699
mp 2163 2211 2212
mp 551 2213 699
mp 2126 2158 2214
mp 2105 2120 2215
+ 2045 1
= 2217 2046
imp 2218 86
all 2219
imp 2220 86
= 2097 2045
imp 2222 86
all 2223
imp 2224 86
= 2111 2060
imp 2226 86
all 2227
imp 2228 86
+ 2060 1
= 2230 5
imp 2231 86
all 2232
imp 2233 86
imp 2234 2115
imp 2229 2235
+ 2077 1918
+ 2237 1
= 2238 17
imp 2239 86
all 2240
imp 2241 86
= 2238 5
imp 2243 86
all 2244
imp 2245 86
imp 110 2246
imp 2242 2247
all 2248
spec 127 2118 699
spec 2249 555 2250
spec 2236 556 2251
* 547 170
+ 2253 1
= 2254 2045
imp 2255 86
all 2256
imp 2257 86
= 2097 2253
imp 2259 86
all 2260
imp 2261 86
* 1904 250
= 2111 2263
imp 2264 86
all 2265
imp 2266 86
+ 2263 1
= 2268 5
imp 2269 86
all 2270
imp 2271 86
imp 2272 2115
imp 2267 2273
* 545 6
spec 2249 2275 2250
spec 2274 555 2276
= 2118 2275
= 2096 1
imp 2279 2115
spec 112 2118 699
spec 2280 2275 2281
= 1 2253
mulS 545 5
law 2284
refl 2275
law 2286
subst 2283 2275 2118 2285 2287
mp 2278 2282 2288
mp 2262 2277 2289
= 1849 547
imp 2291 86
all 2292
imp 2293 86
= 1905 1904
imp 2295 86
all 2296
imp 2297 86
* 1904 5
= 2268 2299
imp 2300 86
all 2301
imp 2302 86
imp 824 2303
imp 2298 2304
= 1919 1918
imp 2306 86
all 2307
imp 2308 86
* 1918 17
+ 2310 1
* 1918 5
= 2311 2312
imp 2313 86
all 2314
imp 2315 86
imp 110 2316
imp 2309 2317
all 2318
+ 2191 1
= 2320 114
imp 2321 86
all 2322
imp 2323 86
* 2191 17
+ 2325 1
= 2326 150
imp 2327 86
all 2328
imp 2329 86
imp 110 2330
imp 2324 2331
all 2332
all 2333
spec 159 545 699
spec 2334 545 2335
spec 2319 6 2336
spec 2305 1 2337
spec 99 545 699
mp 2294 2338 2339
mp 188 2340 699
mp 2258 2290 2341
mp 2225 2252 2342
= 556 556
spec 2219 17 699
refl 556
law 2346
mp 2344 2345 2347
intro 2348
mp 2221 2343 2349
mp 2101 2216 2350
mp 2055 2095 2351
= 556 553
= 2046 1
imp 2354 2070
spec 112 556 699
spec 2355 553 2356
= 1 2037
refl 553
law 2359
subst 2358 553 411 699 2360
subst 2354 411 553 2361 699
mp 2353 2357 2362
mp 2051 2352 2363
mp 2043 2044 2364
intro 2365
imp 206 86
spec 543 1 699
spec 542 5 2368
mp 2367 2369 699
mp 188 2366 2370
intro 2371
dne 2372
intro 2373
intro 2374
intro 2375
gen 2376
gen 2377
gen 2378
gen 2379
gen 2380
gen 2381
mp 566 2035 2382
intro 2383
imp 761 86
spec 212 1 699
spec 211 5 2386
imp 123 86
= 8 114
imp 2389 86
all 2390
imp 2391 86
imp 2388 2392
spec 208 5 699
spec 2393 1 2394
mp 202 2395 699
mp 206 2387 2396
imp 588 123
spec 112 5 699
spec 2398 1 2399
refl 1
law 2401
subst 761 1 5 699 2402
mp 106 2400 2403
mp 110 699 2404
intro 2405
mp 2385 2397 2406
intro 2407
gen 2408
gen 2409
mp 544 2384 2410
intro 2411
= 273 129
imp 2413 86
imp 272 2414
imp 2415 86
imp 2416 86
all 2417
imp 2418 86
imp 2419 86
all 2420
imp 2421 86
imp 242 2422
spec 285 5 699
spec 2423 1 2424
spec 846 1 847
spec 104 1 699
mp 104 2426 2427
subst 193 0 1 699 852
mp 193 699 2429
intro 2430
mp 844 2428 2431
mp 242 2425 2432
imp 1223 86
imp 625 193
imp 586 86
all 2436
imp 2437 86
imp 631 2438
imp 2439 86
imp 2435 2440
imp 2441 86
imp 2442 86
all 2443
imp 2444 86
spec 2443 5 699
imp 519 1439
imp 586 1334
all 2448
imp 1449 1361
all 2450
all 2451
spec 530 114 699
spec 2452 17 2453
spec 2449 5 2454
spec 2447 1 2455
mp 277 2456 699
mp 526 2446 2457
intro 2458
mp 2445 699 2459
intro 2460
gen 2461
mp 279 699 2462
intro 2463
dne 2464
mp 2434 699 2465
intro 2466
gen 2467
mp 282 2433 2468
intro 2469
dne 2470
mp 539 699 2471
intro 2472
= 0 0
imp 193 2474
* 5 0
+ 2476 1
= 2477 17
imp 2478 86
imp 322 2479
imp 2480 86
imp 2481 86
all 2482
imp 2483 86
imp 242 2484
imp 2485 86
imp 2475 2486
imp 2487 86
spec 537 0 699
intro 852
mp 2475 699 2490
imp 242 844
spec 191 0 699
spec 2492 1 2493
mp 242 2494 699
subst 761 1 0 699 2402
mp 843 2495 2496
intro 2497
dne 2498
intro 2499
mp 2485 2491 2500
intro 2501
mp 2488 2489 2502
intro 2503
mp 539 699 2504
intro 2505
mp 194 2473 2506
intro 2507
dne 2508
gen 2509
gen 2510
mp 541 2412 2511
intro 2512
spec 2492 17 2493
= 238 170
imp 2515 86
all 2516
imp 2517 86
imp 188 242
imp 2518 2519
spec 1764 195 1765
spec 2520 17 2521
spec 1768 1 1769
mp 104 2523 2427
mp 248 2522 2524
mp 276 699 860
intro 2526
dne 2527
mp 272 2525 2528
mp 293 2514 2529
refl 17
law 2531
subst 288 17 0 699 2532
mp 837 2530 2533
intro 2534
dne 2535
intro 2536
mp 509 699 2537
spec 520 1 699
mp 277 2539 699
intro 2540
intro 2541
mp 523 2538 2542
intro 2543
intro 2544
gen 2545
gen 2546
gen 2547
gen 2548
mp 531 2513 2549
intro 2550
+ 114 66
+ 0 67
= 2552 2553
imp 2554 86
all 2555
imp 2556 86
imp 2557 86
all 2558
imp 2559 86
spec 409 1 699
spec 408 5 2561
+ 129 66
= 2563 2553
imp 2564 86
all 2565
imp 2566 86
imp 2567 86
all 2568
imp 2569 86
+ 129 67
= 2552 2571
imp 2572 86
all 2573
imp 2574 86
imp 2575 86
all 2576
imp 2577 86
+ 129 150
+ 411 294
= 2579 2580
imp 2581 86
all 2582
imp 2583 86
imp 2584 86
all 2585
imp 2586 86
+ 411 150
+ 17 294
= 2588 2589
imp 2590 86
all 2591
imp 2592 86
imp 2593 86
all 2594
imp 2595 86
= 2579 2589
imp 2597 86
all 2598
imp 2599 86
imp 2600 86
all 2601
imp 2602 86
imp 2596 2603
imp 2587 2604
+ 411 445
= 2606 457
imp 2607 86
all 2608
imp 2609 86
imp 2610 86
all 2611
imp 2612 86
= 2606 448
imp 2614 86
all 2615
imp 2616 86
imp 2617 86
all 2618
imp 2619 86
imp 455 2620
imp 2613 2621
all 2622
spec 443 1 699
spec 442 5 2624
spec 2623 17 2625
spec 2605 0 2626
+ 114 67
= 2563 2628
imp 2629 86
all 2630
imp 2631 86
imp 2632 86
all 2633
imp 2634 86
= 395 2580
imp 2636 86
all 2637
imp 2638 86
imp 2639 86
all 2640
imp 2641 86
imp 2596 2642
spec 467 1 699
spec 466 17 2644
spec 2643 5 2645
= 67 411
imp 2647 86
all 2648
imp 2649 86
+ 411 1089
+ 17 925
= 2651 2652
imp 2653 86
all 2654
imp 2655 86
imp 2656 86
all 2657
imp 2658 86
imp 2659 2596
imp 2650 2660
= 294 792
imp 2662 86
all 2663
imp 2664 86
+ 114 1101
+ 17 973
= 2666 2667
imp 2668 86
all 2669
imp 2670 86
imp 2671 86
all 2672
imp 2673 86
imp 2674 455
imp 2665 2675
all 2676
spec 477 1 699
spec 476 114 2678
spec 2677 17 2679
spec 2661 5 2680
mp 491 699 699
intro 2682
intro 2683
mp 493 699 2684
intro 2685
dne 2686
mp 350 699 699
intro 2688
intro 2689
mp 490 2687 2690
intro 2691
dne 2692
mp 350 2681 2693
mp 422 2694 699
mp 2635 2646 2695
mp 2578 2627 2696
spec 480 1 699
spec 479 17 2698
mp 346 699 699
intro 2700
intro 2701
mp 493 699 2702
intro 2703
dne 2704
mp 346 2699 2705
mp 2570 2697 2706
mp 2560 2562 2707
mp 227 699 2708
mp 350 699 2693
imp 871 346
imp 485 2711
all 2712
imp 2713 86
imp 2650 2714
= 67 129
imp 2716 86
all 2717
imp 2718 86
imp 2715 86
imp 2720 86
imp 2719 2721
mp 2720 699 699
intro 2723
intro 2724
mp 2722 699 2725
intro 2726
dne 2727
mp 2713 699 699
intro 2729
intro 2730
mp 2715 2728 2731
intro 2732
dne 2733
spec 2712 1 2734
+ 411 66
= 2736 2553
imp 2737 86
all 2738
imp 2739 86
imp 2740 86
all 2741
imp 2742 86
spec 408 114 2561
= 2736 2571
imp 2745 86
all 2746
imp 2747 86
imp 2748 86
all 2749
imp 2750 86
+ 792 150
= 2752 2580
imp 2753 86
all 2754
imp 2755 86
imp 2756 86
all 2757
imp 2758 86
= 2752 2589
imp 2760 86
all 2761
imp 2762 86
imp 2763 86
all 2764
imp 2765 86
imp 2596 2766
imp 2759 2767
+ 938 445
= 2769 457
imp 2770 86
all 2771
imp 2772 86
imp 2773 86
all 2774
imp 2775 86
= 2769 448
imp 2777 86
all 2778
imp 2779 86
imp 2780 86
all 2781
imp 2782 86
imp 455 2783
imp 2776 2784
all 2785
spec 442 114 2624
spec 2786 17 2787
spec 2768 0 2788
+ 411 67
= 2563 2790
imp 2791 86
all 2792
imp 2793 86
imp 2794 86
all 2795
imp 2796 86
spec 2643 114 2645
= 67 792
imp 2799 86
all 2800
imp 2801 86
= 1102 2667
imp 2803 86
all 2804
imp 2805 86
imp 2806 86
all 2807
imp 2808 86
imp 2809 2596
imp 2802 2810
= 294 938
imp 2812 86
all 2813
imp 2814 86
+ 114 1122
+ 17 1124
= 2816 2817
imp 2818 86
all 2819
imp 2820 86
imp 2821 86
all 2822
imp 2823 86
imp 2824 455
imp 2815 2825
all 2826
spec 476 129 2678
spec 2827 17 2828
spec 2811 114 2829
mp 485 2830 699
+ 129 925
= 2651 2832
imp 2833 86
all 2834
imp 2835 86
imp 2836 86
all 2837
imp 2838 86
+ 792 1101
= 2840 2667
imp 2841 86
all 2842
imp 2843 86
imp 2844 86
all 2845
imp 2846 86
+ 17 1101
+ 792 973
= 2848 2849
imp 2850 86
all 2851
imp 2852 86
imp 2853 86
all 2854
imp 2855 86
imp 2847 2856
+ 17 1122
= 2858 1125
imp 2859 86
all 2860
imp 2861 86
imp 2862 86
all 2863
imp 2864 86
imp 2824 2865
all 2866
spec 467 129 699
spec 2867 114 2868
spec 2857 17 2869
mp 2839 2870 699
mp 1098 2831 2871
mp 2797 2798 2872
mp 2751 2789 2873
mp 346 2699 699
mp 2570 2874 2875
mp 2743 2744 2876
mp 350 2735 2877
mp 485 2878 699
intro 2879
intro 2880
gen 2881
mp 496 2710 2882
intro 2883
mp 499 2709 2884
intro 2885
intro 2886
intro 2887
gen 2888
gen 2889
gen 2890
gen 2891
mp 508 2551 2892
intro 2893
+ 0 447
= 446 2895
imp 2896 86
all 2897
imp 2898 86
imp 2899 86
all 2900
imp 2901 86
+ 17 1257
= 2903 396
imp 2904 86
all 2905
imp 2906 86
spec 2900 0 699
+ 5 1250
= 2909 2553
spec 2905 1 699
= 2903 1
= 150 1
+ 0 150
= 1 2914
= 2914 1
+ 0 1387
spec 3 1387 699
= 2914 2
refl 2553
law 2920
subst 2919 67 1387 1394 2921
subst 2916 2917 1387 2918 2922
subst 2915 2553 1387 2923 2921
subst 2913 1387 2553 2924 1394
= 1 150
refl 67
law 2927
subst 2926 67 5 699 2928
subst 588 67 2553 2925 2929
+ 5 0
add0 5
law 2932
= 2903 25
refl 2909
law 2935
subst 2934 1250 0 1266 2936
subst 2912 2931 5 2933 2937
subst 2912 5 2553 2930 2938
mp 2910 2911 2939
intro 2940
mp 2907 2908 2941
intro 2942
mp 2902 699 2943
intro 2944
gen 2945
mp 406 699 2946
intro 2947
dne 2948
intro 2949
gen 2950
gen 2951
mp 481 2894 2952
intro 2953
+ 114 925
= 1090 2955
imp 2956 86
all 2957
imp 2958 86
imp 2959 86
all 2960
imp 2961 86
+ 129 973
= 1102 2963
imp 2964 86
all 2965
imp 2966 86
imp 2967 86
all 2968
imp 2969 86
+ 792 1122
+ 411 1124
= 2971 2972
imp 2973 86
all 2974
imp 2975 86
imp 2976 86
all 2977
imp 2978 86
* 938 514
+ 411 2980
= 2981 2963
imp 2982 86
all 2983
imp 2984 86
spec 2977 66 699
* 792 66
+ 129 2987
* 792 67
+ 114 2989
= 2988 2990
spec 2983 67 699
= 2981 1
* 792 17
* 2994 5
+ 129 2995
* 938 114
* 2997 17
+ 411 2998
= 2999 1
+ 411 2994
= 3001 1
= 1090 1
* 2994 1
+ 114 3004
* 2997 5
+ 129 3006
= 3007 1
* 17 792
* 1 3009
+ 3010 114
* 938 150
+ 129 3012
= 1 3013
= 3013 1
+ 114 3010
= 130 1941
spec 15 114 699
spec 3017 3010 3018
= 3013 130
= 3012 1
* 792 1387
* 5 114
* 938 3023
= 3024 1
* 1 2994
* 5 2997
= 3027 56
* 1 938
= 973 3029
spec 63 792 699
spec 3030 17 3031
refl 3026
law 3033
subst 3028 2994 3009 3032 3034
* 1 792
* 3036 17
* 5 938
* 3038 1
* 5 973
= 3039 3040
spec 83 1 699
spec 82 792 3042
spec 3041 17 3043
* 925 17
* 1101 114
= 3046 1391
spec 3030 1 3031
refl 3045
law 3049
subst 3047 925 3036 3048 3050
= 1 3046
* 1101 1
* 938 56
= 3053 3054
* 1122 1
* 986 56
= 3056 3057
all 3058
spec 83 792 699
spec 3059 1 3060
spec 3055 17 3061
subst 3052 3045 3022 3062 3050
subst 3025 3045 3037 3051 3063
subst 3025 3037 3026 3044 3064
subst 3025 3026 3010 3035 3065
= 3012 973
refl 2989
law 3068
subst 3067 67 1387 1394 3069
subst 3021 3022 3010 3066 3070
refl 2990
law 3072
subst 3020 2989 3010 3071 3073
subst 3015 3016 3011 3019 3074
subst 3014 2990 3011 3075 3073
= 3007 130
= 3006 1
* 3009 1
* 114 938
* 3080 5
= 3081 1
* 17 3036
* 114 3038
= 3084 1
* 1387 792
* 3023 1
* 5 294
= 3087 3088
spec 82 17 3042
spec 3089 792 3090
* 67 792
* 150 938
= 3093 3029
refl 3092
law 3095
subst 3094 67 1387 1394 3096
= 1 3093
* 150 1
* 114 56
= 3099 3100
* 445 1
* 129 56
= 3102 3103
all 3104
spec 83 17 699
spec 3105 1 3106
spec 3101 792 3107
subst 3098 3092 3083 3108 3096
subst 3085 3092 3086 3097 3109
subst 3085 3086 3010 3091 3110
* 17 925
* 114 1101
= 3113 294
refl 3112
law 3115
subst 3114 925 3036 3048 3116
* 3080 1
* 114 973
= 3118 3119
spec 3105 792 3106
spec 3120 1 3121
subst 3082 3112 3083 3117 3122
subst 3082 3083 3010 3111 3123
= 3006 61
refl 3004
law 3126
subst 3125 2994 3009 3032 3127
subst 3078 3079 3010 3124 3128
refl 3005
law 3130
subst 3077 3004 3010 3129 3131
subst 3008 3016 3011 3019 3132
subst 3008 3011 2990 3076 3133
+ 129 61
= 1090 3135
= 1 2997
refl 2994
law 3138
subst 3137 2994 411 699 3139
refl 415
law 3141
subst 3136 411 2994 3140 3142
subst 3003 3005 2990 3134 3143
subst 3002 415 2990 3144 699
+ 411 1387
= 2999 3146
refl 2996
law 3148
subst 3147 2994 411 699 3149
subst 3000 413 2990 3145 3150
* 5 3009
+ 3152 129
= 1 2999
+ 129 3152
= 1804 1944
spec 15 129 699
spec 3156 3152 3157
= 2999 1804
= 2998 1
* 3009 5
* 3080 17
= 3162 1
* 5 792
* 17 3164
* 17 938
* 114 3166
= 3167 1
* 5 17
* 3169 792
* 17 114
* 3171 1
* 17 294
= 3172 3173
all 3101
spec 83 5 699
spec 3175 17 3176
spec 3174 792 3177
* 66 792
* 514 938
= 3180 3029
spec 1392 5 1393
refl 3179
law 3183
subst 3181 66 3169 3182 3184
= 1 3180
* 514 1
* 114 67
= 3187 3188
spec 3105 5 3106
spec 3189 792 3190
subst 3186 3179 3165 3191 3184
subst 3168 3179 3170 3185 3192
subst 3168 3170 3152 3178 3193
* 17 1089
* 938 17
* 114 3196
= 3197 294
spec 3030 5 3031
refl 3195
law 3200
subst 3198 1089 3164 3199 3201
spec 3120 5 3121
subst 3163 3195 3165 3202 3203
subst 3163 3165 3152 3194 3204
= 2998 1387
refl 2995
law 3207
subst 3206 2994 3009 3032 3208
subst 3160 3161 3152 3205 3209
subst 3159 2995 3152 3210 3149
subst 3000 3155 3153 3158 3211
subst 3154 2996 3153 3212 3149
= 2981 1804
= 2980 1
* 792 3169
* 938 3171
= 3217 1
* 5 2994
* 17 2997
= 3220 67
refl 3219
law 3222
subst 3221 2994 3009 3032 3223
* 3164 17
* 3166 1
* 17 973
= 3226 3227
spec 3175 792 3176
spec 3228 17 3229
* 1089 17
* 3196 114
= 3232 1391
refl 3231
law 3234
subst 3233 1089 3164 3199 3235
= 1 3232
* 3196 1
* 938 67
= 3238 3239
spec 3059 5 3060
spec 3240 17 3241
subst 3237 3231 3216 3242 3235
subst 3218 3231 3225 3236 3243
subst 3218 3225 3219 3230 3244
subst 3218 3219 3152 3224 3245
= 2980 973
refl 2987
law 3248
subst 3247 66 3169 3182 3249
subst 3215 3216 3152 3246 3250
refl 2988
law 3252
subst 3214 2987 3152 3251 3253
subst 2993 3155 3153 3158 3254
subst 2993 3153 2996 3213 3255
subst 2993 2996 2990 3151 3256
mp 2991 2992 3257
intro 3258
mp 2985 2986 3259
intro 3260
mp 2979 699 3261
intro 3262
gen 3263
mp 418 699 3264
intro 3265
dne 3266
mp 2970 699 3267
intro 3268
gen 3269
mp 421 699 3270
intro 3271
dne 3272
mp 2962 699 3273
intro 3274
gen 3275
mp 471 699 3276
intro 3277
dne 3278
intro 3279
intro 3280
gen 3281
gen 3282
gen 3283
gen 3284
mp 478 2954 3285
intro 3286
spec 1096 1 699
= 448 446
spec 1083 5 699
+ 129 1322
= 1 3291
refl 446
law 3293
subst 3292 446 448 699 3294
mp 3289 3290 3295
intro 3296
mp 1085 3288 3297
intro 3298
mp 1098 699 3299
intro 3300
gen 3301
mp 451 699 3302
intro 3303
dne 3304
mp 1088 699 3305
intro 3306
gen 3307
mp 454 699 3308
intro 3309
dne 3310
intro 3311
gen 3312
gen 3313
gen 3314
mp 468 3287 3315
intro 3316
= 2651 2955
imp 3318 86
all 3319
imp 3320 86
imp 3321 86
all 3322
imp 3323 86
= 2840 2963
imp 3325 86
all 3326
imp 3327 86
imp 3328 86
all 3329
imp 3330 86
+ 938 1122
= 3332 2972
imp 3333 86
all 3334
imp 3335 86
imp 3336 86
all 3337
imp 3338 86
* 1616 5
+ 986 3340
* 1616 1
+ 792 3342
= 3341 3343
imp 3344 86
all 3345
imp 3346 86
imp 3347 86
all 3348
imp 3349 86
* 986 135
+ 938 3351
= 3352 2972
imp 3353 86
all 3354
imp 3355 86
spec 3348 137 699
* 938 137
+ 792 3358
* 938 25
+ 129 3360
= 3359 3361
spec 3354 25 699
= 3352 1
+ 792 2997
+ 3365 1101
* 986 129
+ 938 3367
* 986 17
+ 3368 3369
= 3370 1
+ 411 3196
+ 3372 1101
+ 792 1621
+ 3374 3369
= 3375 1
+ 1102 3196
+ 792 3369
+ 3378 1621
= 3379 1
+ 2963 3196
+ 411 1122
+ 3382 1621
= 3383 1
+ 3166 129
+ 3029 3385
* 986 137
+ 411 3387
= 1 3388
= 3388 1
+ 3029 3166
+ 129 3391
* 5 986
* 114 986
+ 3393 3394
+ 411 3395
= 3396 1
+ 129 3166
+ 3029 3398
+ 411 3394
+ 3393 3400
+ 3393 1
= 3401 3402
spec 3156 3166 3157
refl 3399
law 3405
subst 3403 3398 3385 3404 3406
+ 411 3402
+ 3393 1804
= 3408 3409
+ 792 8
+ 5 1809
= 3411 3412
all 3413
spec 34 129 699
spec 3414 3029 3415
spec 3410 3166 3416
subst 3397 3399 3386 3407 3417
= 3388 1804
= 3387 1
* 938 42
+ 5 114
* 986 3422
= 3423 1
+ 973 3196
+ 1122 1621
= 3426 1
+ 3029 3196
+ 3393 1621
= 3429 3402
* 1 986
= 1124 3431
spec 63 938 699
spec 3432 17 3433
refl 3428
law 3435
subst 3430 3196 3166 3434 3436
+ 1 1621
= 3426 3438
spec 3432 1 3433
refl 3425
law 3441
subst 3439 973 3029 3440 3442
subst 3427 3428 3391 3437 3443
* 986 8
+ 1122 1124
= 3445 3446
* 1616 8
+ 3340 3342
= 3448 3449
all 3450
spec 71 938 699
spec 3451 1 3452
spec 3447 17 3453
subst 3424 3425 3391 3444 3454
= 3387 1124
+ 1 114
= 115 3457
spec 15 17 699
spec 3458 1 3459
refl 3360
law 3461
subst 3456 25 42 3460 3462
subst 3420 3421 3391 3455 3463
refl 3361
law 3465
subst 3419 3360 3391 3464 3466
subst 3390 3392 3386 3418 3467
subst 3389 3361 3386 3468 3466
+ 3029 129
+ 3470 3166
+ 3393 411
+ 3472 3394
= 3473 1
+ 3472 1
= 3475 3409
* 17 1616
+ 3477 5
+ 3478 1
+ 3477 8
= 3479 3480
all 3481
spec 23 3029 699
spec 3482 129 3483
spec 3476 3166 3484
subst 3474 3399 3386 3407 3485
+ 3470 3196
+ 3472 1621
= 3488 3475
refl 3487
law 3490
subst 3489 3196 3166 3434 3491
= 3383 3438
= 3382 1
+ 129 3029
spec 3156 3029 3157
= 3382 1804
refl 2963
law 3498
subst 3497 973 3029 3440 3499
subst 3494 3495 3470 3496 3500
refl 3381
law 3502
subst 3493 2963 3470 3501 3503
subst 3384 3487 3471 3492 3504
subst 3384 3471 3386 3486 3505
subst 3384 3386 3361 3469 3506
= 3379 3438
refl 3377
law 3509
subst 3508 1102 2963 699 3510
subst 3380 3381 3361 3507 3511
+ 3166 411
+ 3038 3513
= 1 3379
+ 3038 411
+ 3516 3166
* 17 986
+ 3518 792
+ 3519 3394
= 3520 1
+ 411 3166
+ 3038 3522
+ 792 3394
+ 3518 3524
+ 3518 1
= 3525 3526
+ 1 792
= 1809 3528
spec 15 411 699
spec 3529 3166 3530
refl 3523
law 3532
subst 3527 3522 3513 3531 3533
+ 3519 1
+ 3518 1809
= 3535 3536
* 114 1616
+ 3538 5
+ 3539 1
+ 3538 8
= 3540 3541
all 3542
spec 23 3038 699
spec 3543 411 3544
spec 3537 3166 3545
subst 3521 3523 3514 3534 3546
+ 3516 3196
+ 3519 1621
= 3549 3535
refl 3548
law 3551
subst 3550 3196 3166 3434 3552
= 3378 1
+ 411 3038
spec 3529 3038 3530
= 3378 1809
spec 3432 5 3433
refl 1102
law 3559
subst 3557 1101 3038 3558 3560
subst 3554 3555 3516 3556 3561
subst 3508 1102 3516 3562 3510
subst 3380 3548 3517 3553 3563
subst 3380 3517 3514 3547 3564
subst 3515 3377 3514 3565 3510
+ 3513 3038
+ 3394 792
+ 3568 3518
= 3569 1
+ 3166 3516
+ 3394 3526
+ 3394 1
+ 3518 3573
= 3572 3574
* 129 1616
+ 3576 8
+ 3576 1
+ 5 3578
= 3577 3579
all 3580
spec 34 3166 699
spec 3581 3038 3582
spec 3575 411 3583
+ 3166 3555
+ 792 3518
+ 3394 3586
= 3587 3573
refl 3585
law 3589
subst 3588 3555 3516 3556 3590
+ 3568 1
+ 3394 1809
= 3592 3593
+ 3576 5
+ 3595 1
= 3596 3577
all 3597
spec 23 3166 699
spec 3598 411 3599
spec 3594 3038 3600
subst 3570 3585 3571 3591 3601
subst 3570 3571 3514 3584 3602
+ 3513 1101
+ 3568 3369
= 3605 3592
refl 3604
law 3607
subst 3606 1101 3038 3558 3608
+ 1 3369
= 3375 3610
= 3374 1
= 3374 1809
refl 3372
law 3614
subst 3613 3196 3166 3434 3615
subst 3612 3522 3513 3531 3616
refl 3373
law 3618
subst 3611 3372 3513 3617 3619
subst 3376 3604 3567 3609 3620
subst 3376 3567 3514 3603 3621
subst 3376 3514 3377 3566 3622
subst 3376 3377 3361 3512 3623
= 3370 3610
refl 3366
law 3626
subst 3625 3365 3372 699 3627
subst 3371 3373 3361 3624 3628
+ 3080 792
+ 3038 3630
= 1 3370
+ 3630 3038
* 129 986
+ 3634 938
+ 3635 3518
= 3636 1
+ 3038 792
+ 3080 3638
+ 3634 3526
+ 3634 1
+ 3518 3641
= 3640 3642
* 411 1616
+ 3644 8
+ 3644 1
+ 5 3646
= 3645 3647
all 3648
spec 34 3080 699
spec 3649 3038 3650
spec 3643 792 3651
+ 792 3038
+ 3080 3653
+ 938 3518
+ 3634 3655
= 3656 3641
+ 938 1
+ 1 938
= 3658 3659
spec 15 792 699
spec 3660 3038 3661
refl 3654
law 3663
subst 3657 3653 3638 3662 3664
+ 3635 1
+ 3634 3658
= 3666 3667
+ 3644 5
+ 3669 1
= 3670 3645
all 3671
spec 23 3080 699
spec 3672 792 3673
spec 3668 3038 3674
subst 3637 3654 3639 3665 3675
subst 3637 3639 3631 3652 3676
+ 3630 1101
+ 3635 3369
= 3679 3666
refl 3678
law 3681
subst 3680 1101 3038 3558 3682
= 3368 1
+ 792 3080
spec 3660 3080 3661
= 3368 3658
spec 3432 114 3433
refl 3365
law 3689
subst 3687 2997 3080 3688 3690
subst 3684 3685 3630 3686 3691
subst 3625 3365 3630 3692 3627
subst 3371 3678 3633 3683 3693
subst 3371 3633 3631 3677 3694
subst 3632 3366 3631 3695 3627
+ 3038 3080
+ 792 3697
+ 3518 3634
+ 938 3699
= 3700 1
+ 3038 3685
+ 938 3634
+ 3518 3703
= 3704 3526
refl 3702
law 3706
subst 3705 3685 3630 3686 3707
+ 938 3526
+ 3518 3658
= 3709 3710
+ 986 8
+ 986 1
+ 5 3713
= 3712 3714
all 3715
spec 34 792 699
spec 3716 3038 3717
spec 3711 3080 3718
subst 3701 3702 3631 3708 3719
= 3352 3658
= 3351 1
* 938 3422
+ 17 129
* 986 3724
= 3725 1
+ 1101 2997
+ 3369 3367
= 3728 1
+ 3038 2997
+ 3518 3367
= 3731 3526
refl 3730
law 3733
subst 3732 2997 3080 3688 3734
+ 1 3367
= 3728 3736
refl 3727
law 3738
subst 3737 1101 3038 3558 3739
subst 3729 3730 3697 3735 3740
* 986 25
+ 3369 1124
= 3742 3743
spec 3451 5 3452
spec 3744 114 3745
subst 3726 3727 3697 3741 3746
= 3351 1124
spec 3017 5 3018
refl 3358
law 3750
subst 3748 137 3422 3749 3751
subst 3722 3723 3697 3747 3752
refl 3359
law 3754
subst 3721 3358 3697 3753 3755
subst 3364 3698 3631 3720 3756
subst 3364 3631 3366 3696 3757
subst 3364 3366 3361 3629 3758
mp 3362 3363 3759
intro 3760
mp 3356 3357 3761
intro 3762
mp 3350 699 3763
intro 3764
gen 3765
mp 2966 699 3766
intro 3767
dne 3768
mp 3339 699 3769
intro 3770
gen 3771
mp 2969 699 3772
intro 3773
dne 3774
mp 3331 699 3775
intro 3776
gen 3777
mp 418 699 3778
intro 3779
dne 3780
mp 3324 699 3781
intro 3782
gen 3783
mp 421 699 3784
intro 3785
dne 3786
intro 3787
intro 3788
gen 3789
gen 3790
gen 3791
gen 3792
mp 444 3317 3793
intro 3794
+ 114 148
= 447 3796
imp 3797 86
all 3798
imp 3799 86
= 447 148
imp 3801 86
all 3802
imp 3803 86
= 414 5
imp 3805 86
all 3806
imp 3807 86
+ 129 5
= 414 3809
imp 3810 86
all 3811
imp 3812 86
= 414 129
imp 3814 86
all 3815
imp 3816 86
imp 3813 3817
imp 3808 3818
= 925 5
imp 3820 86
all 3821
imp 3822 86
= 925 18
imp 3824 86
all 3825
imp 3826 86
= 925 17
imp 3828 86
all 3829
imp 3830 86
imp 3827 3831
imp 3823 3832
all 3833
spec 393 114 699
spec 3834 17 3835
spec 3819 150 3836
= 150 150
spec 3802 5 699
refl 150
law 3840
mp 3838 3839 3841
intro 3842
mp 3804 3837 3843
= 294 395
spec 3798 1 699
= 445 1
= 1 3796
refl 395
law 3849
subst 3848 395 396 699 3850
+ 0 445
= 1 3852
= 3852 1
+ 0 1391
spec 3 1391 699
= 3852 2
* 1 129
= 447 3858
spec 63 114 699
spec 3859 1 3860
refl 396
law 3862
subst 3857 294 1391 3861 3863
subst 3854 3855 1391 3856 3864
subst 3853 396 1391 3865 3863
subst 3847 1391 396 3866 3861
subst 3847 396 395 3851 3867
mp 3845 3846 3868
intro 3869
mp 3800 3844 3870
mp 472 699 3871
intro 3872
gen 3873
mp 399 699 3874
intro 3875
dne 3876
mp 376 699 3877
intro 3878
gen 3879
mp 402 699 3880
intro 3881
dne 3882
intro 3883
gen 3884
gen 3885
mp 410 3795 3886
intro 3887
+ 5 17
= 294 3889
imp 3890 86
all 3891
imp 3892 86
= 447 17
imp 3894 86
all 3895
imp 3896 86
= 447 18
imp 3898 86
all 3899
imp 3900 86
= 447 5
imp 3902 86
all 3903
imp 3904 86
imp 3901 3905
imp 3897 3906
= 414 17
imp 3908 86
all 3909
imp 3910 86
= 414 18
imp 3912 86
all 3913
imp 3914 86
imp 3915 3808
imp 3911 3916
all 3917
spec 388 17 699
spec 3918 1 3919
spec 3907 5 3920
mp 384 3921 699
spec 1400 1 1401
subst 3905 8 13 3923 699
mp 3893 3922 3924
intro 3925
intro 3926
gen 3927
gen 3928
gen 3929
mp 394 3888 3930
intro 3931
+ 114 17
= 447 3933
imp 3934 86
all 3935
= 414 114
imp 3937 86
all 3938
imp 3939 86
+ 129 114
+ 3941 1
= 3942 129
imp 3943 86
all 3944
imp 3945 86
spec 94 129 699
subst 3823 0 17 2533 3947
intro 3948
= 115 0
imp 3950 86
all 3951
imp 3952 86
spec 222 17 699
+ 114 129
+ 3955 1
+ 0 129
= 3956 3957
imp 3958 86
all 3959
imp 3960 86
+ 3809 1
+ 0 5
= 3962 3963
imp 3964 86
all 3965
imp 3966 86
= 130 0
imp 3968 86
all 3969
imp 3970 86
imp 3967 3971
+ 411 5
+ 3973 1
= 3974 18
imp 3975 86
all 3976
imp 3977 86
= 1804 17
imp 3979 86
all 3980
imp 3981 86
imp 3978 3982
all 3983
spec 168 17 699
spec 3984 0 3985
spec 3972 114 3986
= 3942 3957
imp 3988 86
all 3989
imp 3990 86
= 3956 3941
imp 3992 86
all 3993
imp 3994 86
+ 129 411
+ 3996 1
+ 411 129
= 3997 3998
imp 3999 86
all 4000
imp 4001 86
+ 3998 1
= 4003 5
imp 4004 86
all 4005
imp 4006 86
= 3997 5
imp 4008 86
all 4009
imp 4010 86
imp 4007 4011
imp 4002 4012
+ 0 114
+ 411 792
+ 4015 1
= 4016 17
imp 4017 86
all 4018
imp 4019 86
= 4016 5
imp 4021 86
all 4022
imp 4023 86
imp 110 4024
imp 4020 4025
all 4026
+ 17 114
spec 127 4028 699
spec 4027 3933 4029
spec 4013 4014 4030
= 4028 3933
= 3955 1
imp 4033 4011
spec 112 4028 699
spec 4034 3933 4035
= 1 3941
spec 3017 17 3018
refl 3933
law 4039
subst 4037 3933 4028 4038 4040
mp 4032 4036 4041
mp 3995 4031 4042
= 130 3957
imp 4044 86
all 4045
imp 4046 86
= 4003 411
imp 4048 86
all 4049
imp 4050 86
= 1804 5
imp 4052 86
all 4053
imp 4054 86
imp 4055 4007
imp 4051 4056
+ 792 411
+ 4058 1
= 4059 17
imp 4060 86
all 4061
imp 4062 86
= 4059 5
imp 4064 86
all 4065
imp 4066 86
imp 110 4067
imp 4063 4068
all 4069
spec 127 3933 699
spec 4070 114 4071
spec 4057 4014 4072
mp 3946 4073 699
= 114 4014
= 129 1
imp 4076 4055
spec 112 114 699
spec 4077 4014 4078
= 1 3957
spec 3 114 699
refl 4014
law 4082
subst 4080 4014 114 4081 4083
mp 4075 4079 4084
mp 4047 4074 4085
mp 3991 4043 4086
mp 3961 3987 4087
mp 3953 3954 4088
mp 287 3949 4089
intro 4090
= 1554 129
imp 4092 86
all 4093
imp 4094 86
= 3942 412
imp 4096 86
all 4097
imp 4098 86
= 4003 2994
imp 4100 86
all 4101
imp 4102 86
+ 2994 1
= 4104 5
imp 4105 86
all 4106
imp 4107 86
imp 4108 4007
imp 4103 4109
spec 4070 447 4071
spec 4110 114 4111
= 3933 447
= 3941 1
imp 4114 4007
spec 112 3933 699
spec 4115 447 4116
= 1 412
refl 447
law 4119
subst 4118 447 3933 699 4120
mp 4113 4117 4121
mp 4099 4112 4122
= 1323 129
imp 4124 86
all 4125
imp 4126 86
= 1554 1322
imp 4128 86
all 4129
imp 4130 86
* 792 114
= 4104 4132
imp 4133 86
all 4134
imp 4135 86
+ 4132 1
= 4137 5
imp 4138 86
all 4139
imp 4140 86
imp 4141 4108
imp 4136 4142
+ 2997 1
= 4144 17
imp 4145 86
all 4146
imp 4147 86
= 4144 5
imp 4149 86
all 4150
imp 4151 86
imp 110 4152
imp 4148 4153
all 4154
spec 127 447 699
spec 4155 445 4156
spec 4143 114 4157
= 1804 411
imp 4159 86
all 4160
imp 4161 86
= 1809 792
imp 4163 86
all 4164
imp 4165 86
= 4104 1089
imp 4167 86
all 4168
imp 4169 86
imp 110 4170
imp 4166 4171
= 3658 938
imp 4173 86
all 4174
imp 4175 86
+ 3196 1
= 4177 1101
imp 4178 86
all 4179
imp 4180 86
imp 110 4181
imp 4176 4182
all 4183
= 3713 114
imp 4185 86
all 4186
imp 4187 86
+ 3369 1
= 4189 150
imp 4190 86
all 4191
imp 4192 86
imp 110 4193
imp 4188 4194
all 4195
all 4196
spec 159 129 699
spec 4197 129 4198
spec 4184 1 4199
spec 4172 5 4200
spec 99 129 699
mp 4162 4201 4202
mp 206 4203 2396
mp 4131 4158 4204
= 445 114
= 1322 1
imp 4207 4141
spec 112 445 699
spec 4208 114 4209
mp 4206 4210 699
mp 4127 4205 4211
mp 4095 4123 4212
mp 3946 4091 4213
mp 3940 699 4214
intro 4215
= 925 129
imp 4217 86
all 4218
imp 4219 86
spec 4218 1 699
= 1081 3941
+ 1 1089
= 4223 1941
= 1089 129
imp 4224 4225
+ 1 3196
= 4227 13
= 3196 5
imp 4228 4229
all 4230
spec 46 414 699
spec 4231 114 4232
spec 4226 129 4233
= 2651 1
+ 1322 414
+ 4132 1089
= 4237 1
* 411 25
* 792 137
= 4240 1
= 4240 925
refl 4239
law 4243
subst 4242 25 5 699 4244
subst 4241 412 3941 699 4245
= 1 4240
* 792 115
+ 4132 925
= 4248 4249
* 938 8
+ 1101 973
= 4251 4252
all 4253
spec 71 411 699
spec 4254 17 4255
spec 4250 1 4256
subst 4247 4239 4236 4257 4244
subst 4238 4239 3941 4246 4258
= 2651 4223
= 1 4132
refl 1322
law 4262
subst 4261 1322 129 699 4263
refl 1081
law 4265
subst 4260 129 1322 4264 4266
subst 4235 4236 3941 4259 4267
mp 4222 4234 4268
mp 3937 4221 4269
intro 4270
mp 4220 699 4271
intro 4272
gen 4273
mp 109 699 4274
intro 4275
dne 4276
mp 3940 699 4277
intro 4278
mp 202 4216 4279
intro 4280
dne 4281
mp 3940 699 4282
intro 4283
gen 4284
mp 3936 699 4285
intro 4286
dne 4287
mp 3897 699 4288
intro 4289
gen 4290
mp 375 699 4291
intro 4292
dne 4293
intro 4294
intro 4295
gen 4296
gen 4297
gen 4298
mp 389 3932 4299
intro 4300
mp 356 699 699
intro 4302
intro 4303
mp 358 699 4304
intro 4305
dne 4306
mp 227 699 699
intro 4308
intro 4309
mp 355 4307 4310
intro 4311
dne 4312
mp 227 699 4313
mp 358 699 2702
intro 4315
dne 4316
mp 346 699 4317
imp 350 346
imp 485 4319
= 67 114
imp 4321 86
all 4322
imp 4323 86
all 4320
imp 4325 86
imp 4324 4326
imp 4327 86
imp 4328 86
imp 2719 4329
mp 4328 699 699
intro 4331
intro 4332
mp 4330 699 4333
intro 4334
dne 4335
mp 4325 699 699
intro 4337
intro 4338
mp 4327 4336 4339
intro 4340
dne 4341
spec 4320 1 4342
mp 350 4343 699
mp 346 4344 699
intro 4345
intro 4346
gen 4347
mp 362 4318 4348
intro 4349
mp 365 4314 4350
intro 4351
intro 4352
gen 4353
gen 4354
gen 4355
mp 372 4301 4356
intro 4357
+ 17 51
+ 4359 1
+ 5 51
= 4360 4361
imp 4362 86
all 4363
imp 4364 86
= 3962 18
imp 4366 86
all 4367
imp 4368 86
= 130 17
imp 4370 86
all 4371
imp 4372 86
imp 4369 4373
all 4374
spec 168 5 699
spec 4375 1 4376
spec 166 51 4377
= 171 4361
imp 4379 86
all 4380
imp 4381 86
= 4360 170
imp 4383 86
all 4384
imp 4385 86
+ 114 51
+ 4387 1
= 4388 250
imp 4389 86
all 4390
imp 4391 86
= 4388 5
imp 4393 86
all 4394
imp 4395 86
imp 824 4396
imp 4392 4397
+ 1 51
+ 129 51
+ 4400 1
= 4401 17
imp 4402 86
all 4403
imp 4404 86
= 4401 5
imp 4406 86
all 4407
imp 4408 86
imp 110 4409
imp 4405 4410
all 4411
spec 127 4361 699
spec 4412 6 4413
spec 4398 4399 4414
= 4361 6
= 4359 1
imp 4417 4396
spec 112 4361 699
spec 4418 6 4419
+ 51 5
= 1 170
= 170 1
spec 1400 51 1401
= 1 4359
s 2931
+ 17 0
s 4427
= 4428 195
refl 4426
law 4430
subst 4429 2931 5 2933 4431
addS 5 0
law 4433
subst 4417 4426 6 4432 4434
refl 4361
law 4436
subst 4425 4361 6 4435 4437
subst 4423 4361 4421 4424 4438
refl 6
law 4440
subst 4422 6 4421 4439 4441
subst 4417 4421 6 4442 4424
mp 4416 4420 4443
mp 4386 4415 4444
= 7 4361
imp 4446 86
all 4447
imp 4448 86
imp 188 824
imp 1826 4450
= 546 17
imp 4452 86
all 4453
imp 4454 86
imp 110 1759
imp 4455 4456
all 4457
spec 127 6 699
spec 4458 195 4459
spec 4451 4399 4460
mp 175 4461 699
= 195 4399
= 6 1
imp 4464 188
spec 112 195 699
spec 4465 4399 4466
= 1 4361
spec 15 1 699
spec 14 51 4469
refl 4399
law 4471
subst 4468 4399 238 4470 4472
= 4361 1
+ 1 0
s 4475
= 4426 195
add0 1
law 4478
refl 4476
law 4480
subst 4477 4475 1 4479 4481
addS 1 0
law 4483
subst 4474 4476 195 4482 4484
subst 4468 4399 195 4485 4472
subst 4464 4399 238 4470 4486
subst 4464 238 4399 4473 4487
mp 4463 4467 4488
mp 4449 4462 4489
mp 4382 4445 4490
mp 4365 4378 4491
intro 4492
gen 4493
gen 4494
mp 342 4358 4495
intro 4496
imp 306 86
all 4498
imp 4499 86
imp 1314 86
all 4501
imp 4502 86
spec 4501 1 699
imp 519 1314
imp 586 1347
all 4506
imp 1449 1374
all 4508
all 4509
spec 310 114 699
spec 4510 17 4511
spec 4507 5 4512
spec 4505 1 4513
mp 277 4514 699
mp 306 4504 4515
intro 4516
mp 4503 699 4517
intro 4518
gen 4519
mp 279 699 4520
intro 4521
dne 4522
mp 4500 699 4523
intro 4524
gen 4525
mp 282 2433 4526
intro 4527
dne 4528
mp 337 699 4529
intro 4530
= 5 5
imp 193 4532
+ 56 17
= 4534 17
imp 4535 86
all 4536
imp 4537 86
imp 4538 86
imp 188 4539
imp 4540 86
imp 242 4541
imp 4542 86
imp 4533 4543
imp 4544 86
spec 335 5 699
intro 750
mp 4533 699 4547
mp 4542 4548 2500
intro 4549
mp 4545 4546 4550
intro 4551
mp 337 699 4552
intro 4553
mp 194 4531 4554
intro 4555
dne 4556
gen 4557
gen 4558
mp 339 4497 4559
intro 4560
mp 289 699 2537
mp 272 699 2528
spec 297 5 699
mp 276 699 1464
intro 4565
dne 4566
mp 274 4564 4567
intro 4568
mp 299 4563 4569
intro 4570
intro 4571
mp 303 4562 4572
intro 4573
intro 4574
gen 4575
gen 4576
gen 4577
gen 4578
mp 311 4561 4579
intro 4580
spec 243 1 699
mp 242 4582 699
imp 1217 86
all 4584
imp 4585 86
imp 1230 86
all 4587
imp 4588 86
subst 313 5 195 699 750
= 7 170
imp 4591 86
all 4592
imp 4593 86
+ 1842 5
= 4595 129
imp 4596 86
all 4597
imp 4598 86
imp 4599 86
imp 4594 4600
imp 4601 86
imp 4602 86
all 4603
spec 267 1 699
spec 266 17 4605
+ 1854 1
= 4607 411
imp 4608 86
imp 804 4609
imp 4610 86
imp 4611 86
all 4612
imp 4613 86
imp 4614 86
all 4615
imp 4616 86
= 7 547
imp 4618 86
all 4619
imp 4620 86
+ 552 1
= 4622 792
imp 4623 86
imp 4621 4624
imp 4625 86
imp 4626 86
all 4627
imp 4628 86
imp 4629 86
all 4630
imp 4631 86
spec 4630 1 699
= 171 250
imp 4634 86
all 4635
imp 4636 86
imp 4637 4597
imp 4638 86
spec 4612 5 699
mp 4637 699 699
mp 4596 4641 699
intro 4642
mp 4639 4640 4643
intro 4644
mp 4614 4633 4645
intro 4646
mp 4632 699 4647
intro 4648
gen 4649
mp 4598 699 4650
intro 4651
dne 4652
intro 4653
mp 4599 699 699
intro 4655
intro 4656
mp 4601 699 4657
intro 4658
dne 4659
mp 4599 4654 4660
intro 4661
mp 4594 699 699
intro 4663
intro 4664
mp 4601 699 4665
intro 4666
dne 4667
mp 4594 4662 4668
intro 4669
mp 4602 4670 699
mp 4617 699 4671
intro 4672
gen 4673
mp 4604 4606 4674
intro 4675
dne 4676
subst 4589 195 5 4590 4677
mp 4586 699 4678
intro 4679
gen 4680
mp 198 4583 4681
intro 4682
dne 4683
intro 4684
gen 4685
gen 4686
mp 286 4581 4687
intro 4688
= 256 170
imp 4690 86
all 4691
imp 4692 86
imp 4693 86
imp 254 4694
imp 4695 86
imp 4696 86
all 4697
imp 4698 86
imp 266 4699
all 4700
= 4595 0
imp 4702 86
all 4703
imp 4704 86
imp 4705 86
imp 4594 4706
imp 4707 86
imp 4708 86
all 4709
imp 4710 86
ind 266
+ 55 0
= 4713 0
imp 4714 86
all 4715
imp 4716 86
imp 4717 86
imp 248 4718
imp 4719 86
spec 4709 0 699
spec 248 1 699
mp 248 699 4722
* 195 0
+ 4724 0
= 4725 0
spec 4715 0 699
* 6 0
+ 4728 0
= 4729 1
mul0 195
law 4731
add0 4724
law 4733
subst 4730 4724 0 4732 4734
mp 4726 4727 4735
intro 4736
mp 4717 4723 4737
intro 4738
mp 4720 4721 4739
intro 4740
mp 4711 4712 4741
+ 555 5
= 4743 250
imp 4744 86
all 4745
imp 4746 86
imp 4747 86
imp 804 4748
imp 4749 86
imp 4750 86
all 4751
imp 4752 86
mp 260 699 699
intro 4754
intro 4755
mp 262 699 4756
intro 4757
dne 4758
* 547 1
+ 4760 5
= 4761 545
imp 4762 86
all 4763
imp 4764 86
imp 4765 86
imp 4621 4766
imp 4767 86
imp 4768 86
all 4769
imp 4770 86
= 6 250
imp 4772 86
s 170
+ 4774 1
= 4775 545
imp 4776 86
all 4777
imp 4778 86
+ 555 170
= 4780 250
imp 4781 86
all 4782
imp 4783 86
imp 4784 86
imp 4779 4785
imp 4786 86
spec 4769 6 699
= 171 545
imp 4789 86
all 4790
imp 4791 86
imp 4423 86
s 250
+ 4794 1
= 4795 5
imp 4796 86
all 4797
imp 4798 86
imp 4793 4799
imp 824 4800
spec 212 6 699
spec 4801 250 4802
mp 4792 4803 699
mp 4773 4804 699
mp 4779 699 4805
+ 255 6
= 4807 170
spec 4782 1 699
+ 552 170
= 4810 1
s 256
+ 552 17
s 4813
= 4814 195
refl 4812
law 4816
subst 4815 256 17 699 4817
addS 255 5
law 4819
subst 4811 4812 170 4818 4820
mp 4808 4809 4821
intro 4822
mp 4784 4806 4823
intro 4824
mp 4787 4788 4825
intro 4826
mp 4771 699 4827
intro 4828
+ 555 0
= 4830 250
imp 4831 86
all 4832
imp 4833 86
imp 4834 86
imp 1755 4835
imp 4836 86
spec 4769 0 699
spec 248 114 699
mp 1755 699 4839
* 250 195
+ 4841 0
= 4842 170
spec 4832 195 699
+ 2275 0
= 4845 1
+ 255 250
= 2118 1
+ 61 1
+ 61 170
= 4849 4850
= 1 545
subst 4422 6 250 699 4441
refl 250
law 4854
subst 4852 250 6 4853 4855
+ 55 6
refl 4857
law 4858
subst 4851 6 250 4856 4859
subst 4848 4807 170 4821 4860
mulS 250 1
law 4862
add0 4841
law 4864
subst 4846 4841 4847 4863 4865
subst 4846 4847 170 4861 4866
mp 4843 4844 4867
intro 4868
mp 4834 4840 4869
intro 4870
mp 4837 4838 4871
intro 4872
mp 4771 699 4873
intro 4874
mp 4773 4829 4875
intro 4876
dne 4877
mp 4771 699 4878
intro 4879
gen 4880
mp 259 4759 4881
intro 4882
dne 4883
intro 4884
mp 254 699 699
intro 4886
intro 4887
mp 262 699 4888
intro 4889
dne 4890
mp 254 4885 4891
mp 4753 699 4892
intro 4893
gen 4894
mp 265 699 4895
intro 4896
dne 4897
intro 4898
gen 4899
mp 4701 4742 4900
gen 4901
mp 268 4689 4902
intro 4903
gen 2524
mp 249 4904 4905
intro 4906
spec 200 1 699
mp 194 4908 2498
intro 4909
gen 4910
mp 244 4907 4911
intro 4912
spec 94 1 699
mp 94 699 4914
spec 89 1 699
mp 89 699 4916
intro 699
intro 4918
gen 4919
mp 230 4917 4920
intro 4921
mp 233 4915 4922
intro 4923
gen 4924
mp 237 4913 4925
intro 4926
spec 216 1 699
spec 215 0 4928
mp 221 4929 699
mp 104 4930 2427
intro 4931
gen 4932
mp 223 4927 4933
intro 4934
= 171 17
imp 4936 86
all 4937
imp 4938 86
spec 183 5 699
spec 4458 1 4459
spec 826 5 4941
imp 589 824
imp 123 4943
spec 212 5 699
spec 4944 1 4945
mp 110 4946 699
mp 189 4947 699
mp 188 4942 4948
mp 206 4949 699
mp 4939 4940 4950
intro 4951
dne 4952
intro 4953
intro 4954
gen 4955
gen 4956
mp 217 4935 4957
intro 4958
mp 194 4908 699
= 546 114
imp 4961 86
all 4962
imp 4963 86
spec 4962 1 699
+ 545 5
= 4966 1
= 1 135
refl 137
law 4969
subst 4968 137 17 699 4970
subst 288 17 137 4971 2532
= 4966 130
+ 51 3457
+ 114 195
+ 129 6
= 1 4976
= 4976 1
+ 114 238
+ 129 4421
= 4980 1
+ 51 115
+ 51 3809
= 4983 238
spec 3017 1 3018
refl 4982
law 4986
subst 4984 115 3457 4985 4987
+ 129 238
+ 51 130
= 4989 4990
+ 411 8
+ 5 1804
= 4992 4993
all 4994
spec 34 114 699
spec 4995 51 4996
spec 4991 1 4997
subst 4981 4982 4974 4988 4998
= 4976 130
refl 4975
law 5001
subst 5000 195 238 4487 5002
subst 4978 4979 4974 4999 5003
subst 4977 4975 4974 5004 5002
+ 51 114
+ 5006 1
+ 51 129
+ 5008 5
= 5009 1
+ 5008 1
= 5011 4990
+ 4421 1
+ 51 8
= 5013 5014
all 5015
spec 23 51 699
spec 5016 114 5017
spec 5012 1 5018
subst 5010 4982 4974 4988 5019
= 4966 13
= 545 1
spec 3017 51 3018
= 1 4400
= 4400 1
s 1261
+ 129 0
s 5027
= 5028 195
refl 5026
law 5030
subst 5029 1261 114 1263 5031
addS 114 0
law 5033
subst 5025 5026 250 5032 5034
refl 4387
law 5036
subst 5024 4387 250 5035 5037
subst 5022 4387 5006 5023 5038
refl 567
law 5040
subst 5021 250 5006 5039 5041
subst 4967 5007 4974 5020 5042
subst 4967 4974 4975 5005 5043
subst 4973 195 5 4590 5044
subst 4967 137 17 4972 5045
mp 817 4965 5046
intro 5047
mp 4964 699 5048
intro 5049
gen 5050
mp 198 4960 5051
intro 5052
dne 5053
mp 820 699 5054
intro 5055
= 114 115
= 1 1261
add0 17
law 5059
refl 4427
law 5061
subst 5058 4427 17 5060 5062
subst 5057 0 1 2496 5063
subst 1533 25 5 699 5064
mp 37 699 5065
intro 5066
dne 5067
mp 820 699 5068
intro 5069
mp 194 5056 5070
intro 5071
dne 5072
mp 820 699 5073
intro 5074
gen 5075
mp 109 699 5076
intro 5077
dne 5078
intro 5079
intro 5080
gen 5081
gen 5082
mp 213 4959 5083
intro 5084
imp 188 86
= 8 170
imp 5087 86
all 5088
imp 5089 86
imp 5086 5090
all 5091
imp 208 5092
all 5093
imp 104 86
imp 5095 221
all 5096
ind 208
mp 104 699 2427
intro 5099
dne 5100
intro 5101
gen 5102
mp 5097 5098 5103
= 8 545
imp 5105 86
all 5106
imp 5107 86
spec 177 1 699
spec 176 17 5109
imp 814 86
imp 5111 786
spec 5112 1 699
imp 814 1787
spec 177 17 699
spec 5114 1 5115
mp 123 5116 699
subst 1759 195 5 4590 5117
mp 820 699 5118
intro 5119
mp 2388 5113 5120
mp 2392 5110 5121
subst 5108 195 5 4590 5122
mp 711 699 5123
intro 5124
gen 5125
mp 198 4960 5126
intro 5127
dne 5128
mp 5090 699 5129
intro 5130
= 8 250
imp 5132 86
all 5133
imp 5134 86
spec 104 6 699
subst 5135 0 1 2496 5136
mp 5090 699 5137
intro 5138
mp 194 5131 5139
intro 5140
dne 5141
intro 5142
gen 5143
intro 5144
gen 5145
mp 5094 5104 5146
mp 209 5085 5147
intro 5148
= 195 0
imp 5150 86
= 6 195
imp 5152 86
all 5153
imp 5154 86
imp 5151 5155
imp 200 5156
all 5157
imp 2474 86
= 0 195
imp 5160 86
all 5161
imp 5162 86
imp 5159 5163
ind 200
mp 2474 699 852
intro 5166
dne 5167
intro 5168
mp 5164 5165 5169
= 195 195
spec 5153 1 699
refl 195
law 5173
mp 5171 5172 5174
intro 5175
intro 5176
intro 5177
gen 5178
mp 5158 5170 5179
mp 201 5149 5180
intro 5181
mp 188 4942 699
spec 112 1 699
spec 111 5 5184
subst 313 5 1 699 750
mp 761 5185 5186
mp 206 5183 5187
mp 4939 4940 5188
intro 5189
intro 5190
gen 5191
gen 5192
mp 192 5182 5193
intro 5194
nz 1
law 5196
+ 5 195
= 5198 2931
+ 1 6
= 5200 4475
= 6 0
imp 5201 5202
+ 1 170
= 5204 13
= 170 5
imp 5205 5206
all 5207
spec 46 195 699
spec 5208 0 5209
spec 5203 5 5210
+ 17 6
= 5212 1
+ 170 5
= 5214 1
= 1 4427
refl 2931
law 5217
subst 5216 2931 5 2933 5218
subst 5215 5 2931 5219 699
+ 51 13
= 1 5214
+ 51 17
+ 5223 5
= 5224 1
+ 51 18
= 5226 238
refl 5014
law 5228
subst 5227 8 13 3923 5229
+ 5223 1
+ 51 25
= 5231 5232
spec 5016 5 5017
spec 5233 1 5234
subst 5225 5014 5221 5230 5235
= 5214 13
refl 7
law 5238
subst 5237 6 4421 4439 5239
subst 5215 5013 5221 5236 5240
subst 5222 7 5221 5241 5239
+ 5 238
+ 17 4421
= 5244 1
+ 17 238
= 5246 5232
+ 114 8
+ 5 115
= 5248 5249
all 5250
spec 34 5 699
spec 5251 51 5252
spec 5247 1 5253
subst 5245 5014 5221 5230 5254
= 5212 25
refl 5198
law 5257
subst 5256 195 238 4487 5258
subst 5213 5243 5221 5255 5259
subst 5213 5221 7 5242 5260
subst 5213 7 2931 5220 5261
mp 5199 5211 5262
mp 5150 5197 5263
mp 86 699 5264
intro 5265
gen 5266
mp 181 699 5267
intro 5268
dne 5269
intro 5270
gen 5271
mp 184 5195 5272
intro 5273
spec 1824 1 699
+ 250 5
= 5276 195
= 1 137
refl 25
law 5279
subst 5278 25 5 699 5280
subst 313 5 25 5281 750
= 5276 1
+ 51 42
s 25
s 137
= 1 5286
= 5286 1
+ 42 51
+ 3422 51
= 5290 1
+ 1 5223
= 5243 5014
spec 34 1 699
spec 33 51 5294
spec 5293 17 5295
+ 1 4359
+ 5 4387
= 5298 8
spec 3458 51 3459
refl 5297
law 5301
subst 5299 4359 5223 5300 5302
+ 3422 1
= 5304 5249
spec 23 1 699
spec 22 17 5306
spec 5305 51 5307
subst 5291 5297 5292 5303 5308
subst 5291 5292 5284 5296 5309
s 42
= 1 5290
+ 42 0
s 5313
+ 3422 0
s 5315
= 5316 195
add0 42
law 5318
refl 5314
law 5320
subst 5317 5313 42 5319 5321
addS 42 0
law 5323
subst 5291 5314 5311 5322 5324
refl 5289
law 5326
subst 5312 5289 5311 5325 5327
= 5286 195
refl 5285
law 5330
subst 5329 25 42 3460 5331
subst 5288 5311 5289 5328 5332
subst 5288 5289 5284 5310 5333
subst 5287 5285 5284 5334 5331
+ 5006 5
= 5336 1
+ 51 137
= 5338 238
refl 5232
law 5340
subst 5339 25 42 3460 5341
= 5007 4982
spec 5016 17 5017
spec 5343 1 5344
subst 5337 5232 5284 5342 5345
= 5276 13
= 250 1
= 1 4387
= 4387 1
= 5026 195
refl 4428
law 5352
subst 5351 4427 17 5060 5353
addS 17 0
law 5355
subst 5350 4428 170 5354 5356
refl 4359
law 5358
subst 5349 4359 170 5357 5359
subst 5348 4359 5223 5300 5360
refl 171
law 5362
subst 5347 170 5223 5361 5363
subst 5283 5231 5284 5346 5364
subst 5283 5284 5285 5335 5365
subst 5277 25 5 5282 5366
mp 172 5275 5367
intro 5368
mp 1826 699 5369
intro 5370
gen 5371
mp 109 699 5372
intro 5373
dne 5374
intro 5375
gen 5376
gen 5377
mp 178 5274 5378
intro 5379
spec 132 1 699
+ 115 5
= 5382 18
= 3962 115
= 3809 114
imp 5384 5385
+ 411 17
+ 5387 1
= 5388 8
= 5387 5
imp 5389 5390
all 5391
spec 40 115 699
spec 5392 17 5393
spec 5386 5 5394
+ 3809 17
= 5396 1
+ 1 3422
+ 135 5
= 1 5399
= 5399 1
+ 3724 5
= 5402 1
+ 5 3457
spec 5251 1 5252
spec 32 114 5405
+ 17 3809
= 5407 25
refl 5249
law 5409
subst 5408 115 3457 4985 5410
+ 3724 1
+ 17 130
= 5412 5413
= 161 5248
all 5415
spec 23 5 699
spec 5416 114 5417
spec 5414 1 5418
subst 5403 5249 5404 5411 5419
subst 5403 5404 5398 5406 5420
= 5399 13
refl 161
law 5423
subst 5422 137 3422 3749 5424
subst 5401 5304 5398 5421 5425
subst 5400 161 5398 5426 5424
+ 3457 5
+ 5 129
+ 5429 17
= 5430 1
+ 1 137
+ 5 135
= 5433 8
refl 5432
law 5435
subst 5434 137 3422 3749 5436
+ 5429 1
+ 5 130
= 5438 5439
spec 22 114 5306
spec 5440 5 5441
subst 5431 5432 5398 5437 5442
= 5396 42
refl 5382
law 5445
subst 5444 115 3457 4985 5446
subst 5397 5428 5398 5443 5447
subst 5397 5398 161 5427 5448
subst 5397 161 18 699 5449
mp 5383 5395 5450
mp 116 5381 5451
intro 5452
mp 134 699 5453
intro 5454
gen 5455
mp 164 699 5456
intro 5457
dne 5458
intro 5459
gen 5460
gen 5461
gen 5462
mp 169 5380 5463
intro 5464
* 411 114
+ 5466 1
= 5467 148
imp 5468 86
all 5469
imp 5470 86
* 792 129
+ 5472 1
= 5473 5466
imp 5474 86
all 5475
imp 5476 86
+ 3023 447
+ 5466 5478
= 5479 148
spec 5475 5478 699
* 17 129
+ 5482 61
+ 5472 5483
= 5484 1391
+ 792 17
= 1 5486
refl 3973
law 5488
subst 5487 3973 129 699 5489
subst 1335 129 3973 5490 1955
* 5486 5
+ 5482 5492
+ 5472 5493
* 5486 1
= 5494 5495
= 1 3809
refl 115
law 5498
subst 5497 115 17 699 5499
subst 288 17 115 5500 2532
= 5494 1
* 114 411
+ 3023 5503
+ 2012 5504
+ 61 5505
* 3973 115
* 5486 3809
= 1 5508
= 5508 1
+ 5 411
* 5511 3457
+ 17 792
* 5513 5429
= 5514 1
+ 61 3023
+ 2012 5503
+ 5516 5517
+ 3169 5482
* 129 792
+ 3164 5520
+ 5519 5521
= 5522 1
+ 3023 5517
+ 61 5524
+ 5482 5521
+ 3169 5526
+ 3169 1
= 5527 5528
+ 3164 1
+ 5482 5530
+ 5482 1
+ 3164 5532
= 5531 5533
+ 5503 8
+ 5503 1
+ 5 5536
= 5535 5537
all 5538
spec 34 3023 699
spec 5539 2012 5540
spec 5534 5503 5541
refl 5525
law 5543
subst 5529 5524 5505 5542 5544
+ 5519 1
+ 3169 5532
= 5546 5547
+ 3171 5
+ 5549 1
+ 3171 8
= 5550 5551
all 5552
spec 23 61 699
spec 5553 3023 5554
spec 5548 5517 5555
subst 5523 5525 5506 5545 5556
* 5 3457
* 411 3457
+ 5558 5559
* 17 5429
* 792 5429
+ 5561 5562
= 5563 1
+ 5516 5559
+ 5519 5562
= 5566 5546
= 5562 1
+ 414 5466
+ 1089 5472
= 5570 1
+ 2012 5466
+ 3164 5472
= 5573 5530
= 925 3036
spec 63 411 699
spec 5575 114 5576
refl 5572
law 5578
subst 5574 5466 5503 5577 5579
+ 1 5472
= 5570 5581
spec 5575 1 5576
refl 5569
law 5584
subst 5582 414 2012 5583 5585
subst 5571 5572 5517 5580 5586
* 792 8
+ 1089 925
= 5588 5589
spec 4254 1 4255
spec 5590 114 5591
subst 5568 5569 5517 5587 5592
refl 5565
law 5594
subst 5567 5559 5517 5593 5595
+ 1 5562
= 5563 5597
= 5561 1
+ 56 3023
+ 66 5482
+ 1 5482
= 5601 5602
= 67 1387
spec 63 5 699
spec 5604 1 5605
refl 5600
law 5607
subst 5603 56 61 5606 5608
* 114 8
+ 150 294
= 5610 5611
all 5612
spec 71 5 699
spec 5613 1 5614
spec 69 114 5615
subst 5599 5600 5516 5609 5616
refl 5560
law 5618
subst 5598 5558 5516 5617 5619
subst 5564 5565 5518 5596 5620
* 5513 1
+ 67 925
= 5622 5623
* 137 1
+ 294 56
= 5625 5626
all 5627
spec 77 5 699
spec 5628 411 5629
spec 5624 3457 5630
subst 5515 5560 5518 5621 5631
subst 5515 5518 5506 5557 5632
* 5511 115
* 5513 3809
= 5635 5622
refl 5634
law 5637
subst 5636 115 3457 4985 5638
* 1 3809
= 5508 5640
spec 3529 5 3530
refl 5507
law 5643
subst 5641 3973 5511 5642 5644
subst 5510 5634 5512 5639 5645
subst 5510 5512 5506 5633 5646
subst 5509 5507 5506 5647 5644
+ 2012 3023
+ 61 5649
+ 5503 5650
+ 3164 5482
+ 3169 5652
+ 5520 5653
= 5654 1
+ 5503 5649
+ 61 5656
+ 5520 5652
+ 3169 5658
= 5659 5528
= 5658 1
+ 5503 3023
+ 2012 5662
+ 5520 5482
+ 3164 5664
= 5665 5530
+ 5520 1
+ 1 5520
= 5667 5668
spec 15 5503 699
spec 5669 3023 5670
refl 5663
law 5672
subst 5666 5662 5504 5671 5673
+ 5520 5530
+ 3164 5667
= 5675 5676
* 411 938
+ 5678 8
+ 5678 1
+ 5 5680
= 5679 5681
all 5682
spec 34 5503 699
spec 5683 2012 5684
spec 5677 3023 5685
subst 5661 5663 5505 5674 5686
refl 5657
law 5688
subst 5660 5656 5505 5687 5689
+ 5520 5528
+ 3169 5667
= 5691 5692
spec 5683 61 5684
spec 5693 5649 5694
subst 5655 5657 5506 5690 5695
* 3973 1
+ 3023 5697
+ 5503 5698
+ 5520 5493
= 5700 5667
= 5493 1
+ 61 2012
+ 3023 5703
+ 3169 3164
+ 5482 5705
= 5706 1
+ 3023 2012
+ 61 5708
+ 5482 3164
+ 3169 5710
= 5711 5528
= 5532 5602
spec 15 3023 699
spec 5713 2012 5714
refl 5709
law 5716
subst 5712 5708 5649 5715 5717
+ 5482 5528
= 5719 5547
spec 5539 61 5540
spec 5720 2012 5721
subst 5707 5709 5650 5718 5722
= 5493 5532
= 5492 1
* 5511 1
* 5513 5
= 5727 1
+ 56 414
+ 66 1089
= 5730 1
+ 61 414
+ 3169 1089
= 5733 5528
refl 5732
law 5735
subst 5734 414 2012 5583 5736
= 5730 4223
refl 5729
law 5739
subst 5738 56 61 5606 5740
subst 5731 5732 5703 5737 5741
spec 5624 1 5630
subst 5728 5729 5703 5742 5743
= 5492 61
refl 5697
law 5746
subst 5745 3973 5511 5642 5747
subst 5725 5726 5703 5744 5748
refl 5698
law 5750
subst 5724 5697 5703 5749 5751
subst 5702 5704 5650 5723 5752
refl 5699
law 5754
subst 5701 5698 5650 5753 5755
+ 1 5493
= 5494 5757
+ 5466 5698
refl 5759
law 5760
subst 5758 5466 5503 5577 5761
subst 5502 5699 5651 5756 5762
subst 5502 5651 5506 5696 5763
subst 5502 5506 5507 5648 5764
subst 5496 115 17 5501 5765
subst 5485 3973 129 5491 5766
mp 5480 5481 5767
intro 5768
mp 5477 699 5769
intro 5770
gen 5771
mp 118 699 5772
intro 5773
dne 5774
mp 5471 699 5775
intro 5776
gen 5777
mp 133 699 5778
intro 5779
dne 5780
intro 5781
intro 5782
gen 5783
gen 5784
gen 5785
gen 5786
mp 160 5465 5787
intro 5788
+ 411 114
+ 5790 1
= 5791 135
imp 5792 86
all 5793
imp 5794 86
+ 792 129
+ 5796 1
= 5797 5790
imp 5798 86
all 5799
imp 5800 86
+ 5790 8
= 5802 135
spec 5799 8 699
+ 5796 18
= 5805 3457
+ 5486 1
= 5805 5807
= 5805 1
+ 114 411
+ 5 5810
+ 1 5811
+ 3973 115
+ 5486 3809
= 1 5814
= 5814 1
+ 5511 3457
+ 5513 5429
= 5818 1
+ 1 5810
+ 5 5820
spec 32 5810 5405
+ 411 3457
+ 5 5823
+ 792 5429
+ 17 5825
= 5826 25
= 5825 1
+ 1 5790
+ 5 5796
= 5830 8
spec 3529 114 3530
refl 5829
law 5833
subst 5831 5790 5810 5832 5834
+ 938 8
+ 5 3658
= 5836 5837
all 5838
spec 34 411 699
spec 5839 1 5840
spec 3413 114 5841
subst 5828 5829 5820 5835 5842
refl 5824
law 5844
subst 5827 5823 5820 5843 5845
+ 5513 1
+ 17 1809
= 5847 5848
spec 5416 411 5417
spec 5849 3457 5850
subst 5819 5824 5821 5846 5851
subst 5819 5821 5812 5822 5852
+ 5511 115
+ 5513 3809
= 5855 5847
refl 5854
law 5857
subst 5856 115 3457 4985 5858
+ 1 3809
= 5814 5860
refl 5813
law 5862
subst 5861 3973 5511 5642 5863
subst 5816 5854 5817 5859 5864
subst 5816 5817 5812 5853 5865
subst 5815 5813 5812 5866 5863
+ 5810 13
+ 129 792
+ 5869 3889
= 5870 1
+ 1 5511
+ 114 5872
+ 5 5513
+ 129 5874
= 5875 1
+ 114 5511
+ 1 5877
+ 129 5513
+ 5 5879
= 5880 8
+ 129 25
= 5882 5413
spec 4995 5 4996
spec 5883 411 5884
refl 5878
law 5886
subst 5881 5877 5811 5885 5887
+ 129 8
= 5889 5439
spec 4995 1 4996
spec 5890 5511 5891
subst 5876 5878 5812 5888 5892
+ 411 13
+ 114 5894
+ 792 3889
+ 129 5896
= 5897 130
= 5896 1
+ 1 3973
+ 5 5486
= 5901 8
refl 5900
law 5903
subst 5902 3973 5511 5642 5904
spec 3413 5 5841
subst 5899 5900 5872 5905 5906
refl 5895
law 5908
subst 5898 5894 5872 5907 5909
+ 5869 1
+ 129 1809
= 5911 5912
= 3974 4992
all 5914
spec 23 114 699
spec 5915 411 5916
spec 5913 13 5917
subst 5871 5895 5873 5910 5918
subst 5871 5873 5812 5893 5919
+ 5810 8
+ 5869 18
= 5922 5911
refl 5921
law 5924
subst 5923 8 13 3923 5925
+ 1 18
= 5805 5927
refl 5802
law 5929
subst 5928 5790 5810 5832 5930
subst 5809 5921 5868 5926 5931
subst 5809 5868 5812 5920 5932
subst 5809 5812 5813 5867 5933
subst 5808 115 17 5501 5934
subst 5806 3973 129 5491 5935
mp 5803 5804 5936
intro 5937
mp 5801 699 5938
intro 5939
gen 5940
mp 118 699 5941
intro 5942
dne 5943
mp 5795 699 5944
intro 5945
gen 5946
mp 133 699 5947
intro 5948
dne 5949
intro 5950
intro 5951
gen 5952
gen 5953
gen 5954
gen 5955
mp 147 5789 5956
intro 5957
= 5889 17
spec 1806 8 699
+ 411 18
= 5961 1
= 5961 13
= 1 5387
refl 3809
law 5965
subst 5964 3809 114 699 5966
refl 114
law 5968
subst 1171 114 3809 5967 5969
+ 1 5429
+ 5387 5
= 1 5972
= 5972 1
+ 17 411
+ 5975 5
= 5976 1
+ 5 1941
spec 32 129 5405
+ 17 3973
= 5980 25
spec 3156 1 3157
refl 5439
law 5983
subst 5981 130 1941 5982 5984
+ 5975 1
+ 17 1804
= 5986 5987
spec 5416 129 5417
spec 5988 1 5989
subst 5977 5439 5978 5985 5990
subst 5977 5978 5971 5979 5991
= 5972 13
spec 3156 5 3157
refl 3962
law 5995
subst 5993 3809 5429 5994 5996
subst 5974 5438 5971 5992 5997
subst 5973 3962 5971 5998 5996
+ 129 13
+ 411 3889
= 6001 1
+ 5 5387
= 6003 8
refl 5860
law 6005
subst 6004 3809 5429 5994 6006
spec 3414 1 3415
spec 4994 5 6008
subst 6002 5860 5971 6007 6009
= 5961 1804
refl 5889
law 6012
subst 6011 8 13 3923 6013
subst 5962 6000 5971 6010 6014
subst 5962 5971 3962 5999 6015
subst 5963 3809 114 5970 6016
subst 5962 115 17 5501 6017
mp 5959 5960 6018
intro 6019
mp 1808 699 6020
intro 6021
gen 6022
mp 118 699 6023
intro 6024
dne 6025
mp 4373 699 6026
intro 6027
gen 6028
mp 118 699 6029
intro 6030
dne 6031
intro 6032
intro 6033
gen 6034
gen 6035
gen 6036
mp 128 5958 6037
intro 6038
= 2931 1
spec 108 0 699
= 4427 1
subst 6042 5 1 699 2933
mp 6040 6041 6043
intro 6044
intro 6045
gen 6046
gen 6047
mp 113 6039 6048
intro 6049
spec 102 1 699
mp 3 6051 1479
intro 6052
gen 6053
mp 105 6050 6054
intro 6055
= 4475 1
spec 97 0 699
mp 6057 6058 4479
intro 6059
gen 6060
mp 100 6056 6061
intro 6062
* 1 0
= 6064 0
spec 92 0 699
mul0 1
law 6067
mp 6065 6066 6068
intro 6069
gen 6070
mp 95 6063 6071
intro 6072
spec 87 51 699
spec 53 1 699
mp 53 6074 6075
intro 6076
gen 6077
mp 90 6073 6078
intro 6079
* 66 195
* 5 195
* 17 6082
= 6081 6083
imp 81 6084
all 6085
* 56 0
* 5 6064
= 6087 6088
ind 81
* 66 0
= 6091 1
= 1250 67
= 1 2476
refl 6064
law 6095
subst 6094 6064 0 6068 6096
refl 2476
law 6098
subst 6093 0 6064 6097 6099
= 1 1250
mul0 5
law 6102
subst 6101 2476 0 6103 6099
subst 843 2476 6088 6100 6104
mul0 56
law 6106
subst 6092 0 6088 6105 6107
mp 6089 6090 6108
* 514 6
= 6110 1
+ 79 66
* 514 5
+ 6113 514
= 6114 1
+ 80 66
* 114 66
+ 6117 514
= 6118 1
+ 56 5
* 17 6120
+ 66 17
* 114 6122
= 6123 294
* 17 6
= 1 6125
mulS 5 1
law 6127
refl 6082
law 6129
subst 6126 6082 6120 6128 6130
refl 6121
law 6132
subst 6124 6120 6082 6131 6133
= 1 6123
* 114 273
+ 6117 294
= 6136 6137
* 129 8
+ 445 447
= 6139 6140
all 6141
spec 71 17 699
spec 6142 56 6143
spec 6138 5 6144
subst 6135 6121 6116 6145 6133
subst 6119 6121 6083 6134 6146
+ 1 514
= 6114 6148
refl 6112
law 6150
subst 6149 79 80 699 6151
subst 6115 6116 6083 6147 6152
mulS 66 1
law 6154
subst 6111 6112 6083 6153 6155
intro 6156
gen 6157
mp 6086 6109 6158
gen 6159
gen 6160
mp 84 6080 6161
intro 6162
* 3933 5
= 6164 1
* 1 18
* 5 3933
= 6167 1
+ 1387 61
+ 3023 3169
= 6170 1
+ 67 61
+ 150 3169
= 6173 1210
spec 63 1 699
spec 62 5 6175
refl 6172
law 6177
subst 6174 61 56 6176 6178
+ 1 3169
= 6170 6180
spec 62 17 6175
refl 6169
law 6183
subst 6181 1387 67 6182 6184
subst 6171 6172 74 6179 6185
* 5 115
+ 3023 56
= 6187 6188
spec 71 1 699
spec 70 17 6190
spec 6189 5 6191
subst 6168 6169 74 6186 6192
* 3933 1
* 1 3933
= 6194 6195
spec 63 18 699
spec 6196 1 6197
subst 6165 6166 74 6193 6198
gen 6199
gen 6200
gen 6201
mp 78 6163 6202
intro 6203
* 17 5198
* 17 195
+ 66 6206
= 6205 6207
imp 69 6208
all 6209
* 5 4475
+ 56 2476
= 6211 6212
ind 69
* 17 2931
= 6215 1
= 66 1
+ 56 0
+ 66 0
= 6219 273
refl 6218
law 6221
subst 6220 0 2476 6104 6222
= 1 6219
add0 56
law 6225
subst 6224 6218 56 6226 6222
subst 6217 6218 6212 6223 6227
= 6215 67
refl 6211
law 6230
subst 6229 4475 1 4479 6231
subst 6216 56 6212 6228 6232
mp 6213 6214 6233
* 114 5212
= 6235 1
* 17 9
s 18
* 114 6238
= 6239 1
+ 65 17
* 114 18
+ 6242 114
= 6243 1
+ 68 17
+ 514 150
+ 6246 114
= 6247 1
+ 67 17
+ 66 6249
+ 150 114
+ 514 6251
= 6252 515
* 114 6
= 1 6254
mulS 17 1
law 6256
refl 6206
law 6258
subst 6255 6206 6249 6257 6259
refl 6250
law 6261
subst 6253 6249 6206 6260 6262
+ 6246 1
+ 514 1210
= 6264 6265
+ 1540 1
+ 572 8
= 6267 6268
all 6269
spec 23 66 699
spec 6270 67 6271
spec 6266 17 6272
subst 6248 6250 6207 6263 6273
= 6243 3457
refl 6241
law 6276
subst 6275 65 68 699 6277
subst 6244 6245 6207 6274 6278
mulS 17 8
law 6280
subst 6240 6241 6207 6279 6281
= 6235 294
addS 5 1
law 6284
refl 6205
law 6286
subst 6283 5198 9 6285 6287
subst 6236 6237 6207 6282 6288
intro 6289
gen 6290
mp 6210 6234 6291
gen 6292
gen 6293
mp 72 6204 6294
intro 6295
* 195 5
= 6082 6297
imp 62 6298
all 6299
= 6064 48
ind 62
= 2476 1
= 1 1482
spec 49 1 699
refl 48
law 6306
subst 6304 48 0 6305 6307
subst 6303 0 48 6308 6068
mp 6301 6302 6309
= 6125 1
= 6122 1
+ 61 5
* 6 17
= 1 6314
spec 59 1 699
spec 58 5 6316
refl 6297
law 6318
subst 6315 6297 6313 6317 6319
= 6122 42
refl 6120
law 6322
subst 6321 56 61 699 6323
subst 6312 6313 6297 6320 6324
subst 6311 6120 6297 6325 6128
intro 6326
gen 6327
mp 6300 6310 6328
gen 6329
mp 64 6296 6330
intro 6331
* 6 195
+ 6082 195
= 6333 6334
imp 58 6335
all 6336
+ 6064 0
= 4724 6338
ind 58
= 4728 1
+ 2476 0
= 1 6342
add0 6064
law 6344
refl 6338
law 6346
subst 6343 6338 6064 6345 6347
subst 843 6064 6338 6348 6097
subst 6341 0 6338 6349 4732
mp 6339 6340 6350
* 170 6
= 6352 1
+ 1839 170
= 6354 1
+ 57 6
+ 66 5
+ 6357 170
= 6358 1
+ 57 5
s 6360
+ 6357 17
s 6362
= 6363 1
+ 6120 1
s 6365
+ 6122 5
s 6367
= 6368 1
+ 6120 195
+ 6122 6
= 6371 5200
refl 6370
law 6373
subst 6372 6120 6082 6131 6374
= 1 6371
addS 6120 1
law 6377
subst 6376 6370 6366 6378 6374
subst 6369 6370 6334 6375 6379
= 6363 195
+ 6357 1
+ 273 5
= 6382 6383
+ 1470 1
+ 515 5
= 6385 6386
all 6387
spec 29 56 699
spec 6388 1 6389
spec 6384 5 6390
refl 6361
law 6392
subst 6381 6360 6365 6391 6393
subst 6364 6366 6334 6380 6394
addS 57 5
law 6396
subst 6359 6361 6334 6395 6397
= 6354 5204
subst 6399 55 57 699 4859
subst 6355 6356 6334 6398 6400
mulS 6 1
law 6402
subst 6353 4857 6334 6401 6403
intro 6404
gen 6405
mp 6337 6351 6406
gen 6407
mp 60 6332 6408
intro 6409
* 5 51
= 6411 1
+ 6064 1
+ 2476 5
= 6414 1
= 6414 13
refl 6413
law 6417
subst 6416 6064 0 6068 6418
subst 6415 2 1 1479 6419
mulS 1 0
law 6421
subst 6412 6413 1 6420 6422
gen 6423
mp 54 6410 6424
intro 6425
* 0 195
= 6427 0
imp 49 6428
all 6429
* 0 0
= 6431 0
ind 49
mul0 0
law 6434
mp 6432 6433 6435
* 0 6
= 6437 1
+ 48 0
+ 1482 0
= 6440 1
add0 48
law 6442
subst 6441 48 0 699 6443
mulS 0 1
law 6445
subst 6438 6439 0 6444 6446
intro 6447
gen 6448
mp 6430 6436 6449
mp 50 6426 6450
intro 6451
= 115 25
= 114 17
imp 6453 6454
= 130 8
imp 6456 1559
all 6457
spec 40 17 699
spec 6458 5 6459
spec 6455 1 6460
= 137 1
= 3422 1
spec 14 5 4469
subst 6463 13 8 6464 699
subst 6462 42 8 6465 3460
mp 36 6461 6466
intro 6467
gen 6468
gen 6469
gen 6470
mp 47 6452 6471
intro 6472
+ 17 195
= 6474 5198
imp 6475 37
imp 38 6476
all 6477
= 2931 4475
imp 6479 106
ind 38
subst 6042 4475 1 4479 699
subst 588 2931 1 6482 5219
intro 6483
mp 6480 6481 6484
= 5285 9
inj 25 8
law 6487
+ 114 6
= 6489 1
subst 6490 5198 9 6285 699
= 1 6489
addS 17 1
law 6493
refl 6474
law 6495
subst 6492 6474 5285 6494 6496
subst 5288 6474 9 6491 6497
mp 6486 6488 6498
mp 36 699 6499
intro 6500
intro 6501
gen 6502
mp 6478 6485 6503
gen 6504
gen 6505
mp 41 6473 6506
intro 6507
+ 114 18
= 6509 1
+ 3933 5
= 6511 1
+ 3889 1
+ 4028 1
+ 17 115
= 6514 6515
spec 5416 17 5417
spec 6516 1 6517
= 6511 13
spec 3458 5 3459
refl 19
law 6521
subst 6519 18 3889 6520 6522
subst 6512 6513 31 6518 6523
= 1 6511
+ 3933 1
+ 114 25
= 6526 6527
= 3962 5889
all 6529
spec 23 17 699
spec 6530 5 6531
spec 6528 1 6532
subst 6525 19 20 6533 6522
subst 6510 19 31 6524 6534
gen 6535
gen 6536
gen 6537
mp 35 6508 6538
intro 6539
+ 17 13
+ 137 17
= 1 6542
spec 6530 1 6531
spec 5415 5 6544
refl 26
law 6546
subst 6543 26 6541 6545 6547
= 6509 115
refl 20
law 6550
subst 6549 8 13 3923 6551
subst 6510 6541 26 6548 6552
subst 6512 20 26 6553 6533
gen 6554
gen 6555
gen 6556
mp 30 6540 6557
intro 6558
+ 18 195
+ 17 5198
= 6560 6561
imp 21 6562
all 6563
+ 8 0
+ 5 4475
= 6565 6566
ind 21
+ 18 0
= 6569 1
= 18 25
= 1 2931
refl 4475
law 6573
subst 6572 4475 1 4479 6574
refl 8
law 6576
subst 6571 1 4475 6575 6577
add0 8
law 6579
subst 6570 8 6566 6578 6580
mp 6567 6568 6581
+ 3933 6
= 6583 1
s 19
s 6511
= 6586 1
s 20
s 6509
= 6589 1
+ 17 9
+ 114 6238
= 6592 115
= 1 5212
subst 6594 5198 9 6285 5258
refl 6591
law 6596
subst 6593 9 5198 6595 6597
= 1 6592
addS 17 8
law 6600
subst 6599 6591 6588 6601 6597
subst 6590 6591 6561 6598 6602
= 6586 195
refl 6585
law 6605
subst 6604 19 20 699 6606
subst 6587 6588 6561 6603 6607
addS 18 1
law 6609
subst 6584 6585 6561 6608 6610
intro 6611
gen 6612
mp 6564 6582 6613
gen 6614
gen 6615
mp 24 6559 6616
intro 6617
+ 195 5
= 5198 6619
imp 14 6620
all 6621
= 4475 2
ind 14
= 1 3963
refl 2
law 6626
subst 6625 2 1 1479 6627
subst 6040 1 2 6628 4479
mp 6623 6624 6629
= 6238 1
s 13
+ 6 17
= 1 6633
spec 11 1 699
spec 10 5 6635
refl 6619
law 6637
subst 6634 6619 6632 6636 6638
= 6238 195
refl 9
law 6641
subst 6640 8 13 699 6642
subst 6631 6632 6619 6639 6643
subst 5213 9 6619 6644 6285
intro 6645
gen 6646
mp 6622 6630 6647
gen 6648
mp 16 6618 6649
intro 6650
+ 6 195
s 5198
= 6652 6653
imp 10 6654
all 6655
+ 195 0
= 6657 4476
ind 10
+ 6 0
= 6660 1
subst 5152 1 4475 6575 5174
add0 195
law 6663
subst 6661 195 4476 6662 6664
mp 6658 6659 6665
+ 170 6
= 6667 1
s 7
s 5214
= 6670 1
s 9
s 6238
= 6673 195
refl 6672
law 6675
subst 6674 9 5198 6595 6676
= 6670 195
refl 6669
law 6679
subst 6678 7 9 699 6680
subst 6671 6672 6653 6677 6681
addS 6 1
law 6683
subst 6668 6669 6653 6682 6684
intro 6685
gen 6686
mp 6656 6666 6687
gen 6688
mp 12 6651 6689
intro 6690
+ 0 195
= 6692 195
imp 3 6693
all 6694
+ 0 0
= 6696 0
ind 3
add0 0
law 6699
mp 6697 6698 6700
+ 0 6
= 6702 1
s 2
s 3963
= 6705 195
refl 6704
law 6707
subst 6706 2 1 699 6708
addS 0 1
law 6710
subst 6703 6704 195 6709 6711
intro 6712
gen 6713
mp 6695 6701 6714
mp 4 6691 6715"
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
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 6 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))))) :=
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
