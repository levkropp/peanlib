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
= 15 0
imp 38 5
all 39
imp 40 5
imp 24 41
imp 20 42
all 43
imp 44 5
imp 28 45
imp 46 5
imp 47 5
imp 24 48
imp 49 5
= 14 1
imp 50 51
imp 37 52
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
* 107 1
= 209 5
imp 210 89
all 211
imp 212 89
= 59 107
imp 214 89
all 215
imp 216 89
= 17 1
imp 217 218
imp 213 219
hyp
spec 207 5 221
spec 220 1 222
= 70 107
imp 224 89
all 225
imp 226 89
= 70 122
imp 228 89
all 229
imp 230 89
v n5
= 59 232
imp 233 89
all 234
imp 235 89
= 59 122
imp 237 89
all 238
imp 239 89
imp 240 204
imp 236 241
all 242
imp 243 89
imp 217 244
imp 245 89
imp 246 89
imp 240 247
mp 246 221 221
intro 249
intro 250
mp 248 221 251
intro 252
dne 253
mp 243 221 221
intro 255
intro 256
mp 245 254 257
intro 258
dne 259
spec 242 5 260
imp 240 217
imp 236 262
all 263
imp 264 89
imp 227 265
imp 266 89
imp 267 89
imp 231 268
mp 231 221 221
intro 270
intro 271
mp 269 221 272
intro 273
dne 274
mp 231 261 275
mp 267 221 221
intro 277
intro 278
mp 269 221 279
intro 280
dne 281
mp 227 221 221
intro 283
intro 284
mp 266 282 285
intro 286
dne 287
mp 227 276 288
mp 190 223 289
mp 264 221 221
intro 291
intro 292
mp 266 282 293
intro 294
dne 295
spec 263 1 296
mp 240 221 221
intro 298
intro 299
mp 248 221 300
intro 301
dne 302
mp 240 297 303
mp 217 221 221
intro 305
intro 306
mp 245 254 307
intro 308
dne 309
mp 217 304 310
mp 204 290 311
intro 312
intro 313
gen 314
gen 315
gen 316
gen 317
intro 318
= 5 0
imp 320 89
= 8 107
imp 322 89
all 323
imp 324 89
imp 325 218
imp 116 326
spec 173 5 221
spec 327 1 328
imp 148 116
imp 213 330
spec 193 5 221
spec 331 1 332
mp 190 333 221
mp 148 334 221
mp 103 329 335
spec 193 1 221
spec 192 5 337
mp 204 338 221
mp 321 339 221
mp 170 336 340
mp 99 221 341
intro 342
= 1 5
= 1 17
refl 5
law 346
subst 345 5 0 221 347
subst 99 0 5 348 221
intro 349
= 48 17
imp 351 89
all 352
imp 353 89
spec 199 5 221
subst 217 1 0 221 221
mp 354 355 356
mp 320 350 357
refl 1
law 359
subst 344 1 5 358 360
mp 99 221 361
intro 362
mp 148 343 363
intro 364
dne 365
mp 99 221 366
intro 367
subst 344 1 0 221 360
subst 218 0 1 369 221
intro 370
spec 199 1 221
subst 204 5 0 221 221
mp 198 372 373
mp 147 371 374
mp 99 221 375
intro 376
mp 321 368 377
intro 378
dne 379
intro 380
intro 381
gen 382
gen 383
mp 208 319 384
intro 385
spec 49 1 221
* 0 5
= 1 388
refl 48
law 390
subst 389 48 5 221 391
subst 218 48 0 387 392
mp 320 221 393
intro 394
gen 395
mp 197 221 396
intro 397
dne 398
intro 399
gen 400
mp 200 386 401
intro 402
+ 130 1
= 404 17
imp 405 89
all 406
imp 407 89
= 108 130
imp 409 89
all 410
imp 411 89
= 123 128
imp 413 89
all 414
imp 415 89
= 129 5
imp 417 89
all 418
imp 419 89
= 123 5
imp 421 89
all 422
imp 423 89
imp 420 424
imp 416 425
+ 232 1
= 427 17
imp 428 89
all 429
imp 430 89
= 427 5
imp 432 89
all 433
imp 434 89
imp 103 435
imp 431 436
all 437
spec 120 17 221
spec 438 70 439
spec 426 5 440
* 122 5
= 123 442
imp 443 89
all 444
imp 445 89
imp 179 446
spec 185 17 221
spec 447 1 448
= 0 1
imp 450 89
imp 451 179
imp 97 452
spec 165 0 221
spec 453 1 454
spec 97 1 221
mp 97 455 456
refl 0
law 458
subst 147 0 1 221 459
mp 147 221 460
intro 461
mp 451 457 462
mp 179 449 463
mp 412 441 464
= 130 1
imp 466 420
spec 105 70 221
spec 467 5 468
mp 187 469 221
mp 408 465 470
intro 471
* 17 0
mul0 17
law 474
= 130 209
refl 70
law 477
subst 476 1 0 221 478
subst 466 473 0 475 479
= 1 130
subst 481 70 5 221 478
subst 218 70 0 480 482
mp 320 221 483
intro 484
mp 148 472 485
mp 112 221 486
intro 487
gen 488
mp 189 221 489
intro 490
dne 491
intro 492
intro 493
gen 494
gen 495
mp 194 403 496
intro 497
* 17 51
+ 499 1
= 500 69
imp 501 89
all 502
imp 503 89
= 25 499
imp 505 89
all 506
imp 507 89
* 107 51
= 108 509
imp 510 89
all 511
imp 512 89
+ 509 1
= 514 5
imp 515 89
all 516
imp 517 89
imp 518 116
imp 513 519
= 123 17
imp 521 89
all 522
imp 523 89
imp 103 424
imp 524 525
all 526
* 5 51
spec 120 5 221
spec 527 528 529
spec 520 59 530
= 5 528
imp 218 116
spec 105 5 221
spec 533 528 534
= 1 499
spec 53 5 221
refl 528
law 538
subst 536 528 5 537 539
mp 532 535 540
mp 508 531 541
= 25 17
imp 543 89
all 544
imp 545 89
= 108 107
imp 547 89
all 548
imp 549 89
= 514 130
imp 551 89
all 552
imp 553 89
imp 179 554
imp 550 555
= 123 122
imp 557 89
all 558
imp 559 89
= 129 442
imp 561 89
all 562
imp 563 89
imp 103 564
imp 560 565
all 566
= 427 107
imp 568 89
all 569
imp 570 89
* 232 17
+ 572 1
= 573 130
imp 574 89
all 575
imp 576 89
imp 103 577
imp 571 578
all 579
all 580
spec 139 5 221
spec 581 5 582
spec 567 51 583
spec 556 1 584
spec 92 5 221
mp 546 585 586
mp 179 587 221
mp 504 542 588
intro 589
gen 590
gen 591
mp 186 498 592
intro 593
= 158 17
imp 595 89
all 596
imp 597 89
spec 145 5 221
s 107
+ 600 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 5
imp 606 89
all 607
imp 608 89
imp 103 609
imp 605 610
s 122
+ 612 1
= 613 17
imp 614 89
all 615
imp 616 89
= 613 5
imp 618 89
all 619
imp 620 89
imp 103 621
imp 617 622
all 623
spec 120 6 221
spec 624 1 625
spec 611 5 626
imp 218 89
imp 628 609
imp 116 629
spec 165 5 221
spec 630 1 631
mp 103 632 221
mp 156 633 221
mp 162 627 634
mp 170 635 221
mp 598 599 636
intro 637
dne 638
intro 639
intro 640
gen 641
gen 642
mp 174 594 643
intro 644
spec 154 1 221
mp 148 646 221
= 613 107
imp 648 89
all 649
imp 650 89
spec 649 1 221
+ 612 5
= 653 1
+ 107 5
= 1 107
+ 122 17
= 1 657
refl 655
law 659
subst 658 655 17 221 660
refl 17
law 662
subst 656 17 655 661 663
= 653 123
subst 345 5 149 221 347
+ 1 107
+ 51 667
+ 107 149
+ 122 6
= 1 670
= 670 1
+ 107 175
+ 51 5
+ 122 674
= 675 1
+ 51 108
+ 122 5
+ 51 678
= 679 175
+ 1 122
= 123 681
spec 15 107 221
spec 682 1 683
refl 677
law 685
subst 680 108 667 684 686
+ 122 175
+ 51 123
= 688 689
+ 232 8
+ 5 427
= 691 692
all 693
spec 34 107 221
spec 694 51 695
spec 690 1 696
subst 676 677 668 687 697
= 670 123
= 6 1
+ 1 51
spec 15 1 221
spec 14 51 702
+ 5 51
= 1 704
= 704 1
+ 1 0
s 707
+ 5 0
s 709
= 710 149
add0 1
law 712
refl 708
law 714
subst 711 707 1 713 715
addS 1 0
law 717
subst 706 708 149 716 718
refl 701
law 720
subst 705 701 149 719 721
subst 700 701 175 703 722
refl 669
law 724
subst 699 149 175 723 725
subst 672 673 668 698 726
subst 671 669 668 727 725
+ 51 107
+ 729 1
+ 51 122
+ 731 5
= 732 1
+ 731 1
= 734 689
+ 674 1
+ 51 8
= 736 737
all 738
spec 23 51 221
spec 739 107 740
spec 735 1 741
subst 733 677 668 687 742
= 653 13
= 612 1
+ 107 51
spec 682 51 683
+ 122 51
= 1 748
= 748 1
+ 107 0
s 751
+ 122 0
s 753
= 754 149
add0 107
law 756
refl 752
law 758
subst 755 751 107 757 759
addS 107 0
law 761
subst 750 752 600 760 762
refl 746
law 764
subst 749 746 600 763 765
subst 745 746 729 747 766
refl 601
law 768
subst 744 600 729 767 769
subst 654 730 668 743 770
subst 654 668 669 728 771
subst 665 149 5 666 772
subst 654 655 17 664 773
mp 602 652 774
intro 775
mp 651 221 776
intro 777
gen 778
mp 152 647 779
intro 780
dne 781
mp 605 221 782
intro 783
= 107 1
= 107 108
= 1 751
+ 17 0
add0 17
law 789
refl 788
law 791
subst 787 788 17 790 792
subst 786 0 1 369 793
subst 785 25 5 221 794
mp 37 221 795
intro 796
dne 797
mp 605 221 798
intro 799
mp 148 784 800
intro 801
dne 802
mp 605 221 803
intro 804
gen 805
mp 102 221 806
intro 807
dne 808
intro 809
intro 810
gen 811
gen 812
mp 166 645 813
intro 814
= 149 0
imp 816 89
= 6 149
imp 818 89
all 819
imp 820 89
imp 817 821
imp 154 822
all 823
= 0 0
imp 825 89
= 0 149
imp 827 89
all 828
imp 829 89
imp 826 830
ind 154
mp 825 221 459
intro 833
dne 834
intro 835
mp 831 832 836
= 149 149
spec 819 1 221
refl 149
law 840
mp 838 839 841
intro 842
intro 843
intro 844
gen 845
mp 824 837 846
mp 155 815 847
intro 848
nz 1
law 850
+ 5 149
= 852 709
+ 1 6
= 854 707
= 6 0
imp 855 856
+ 1 157
= 858 13
= 157 5
imp 859 860
all 861
spec 46 149 221
spec 862 0 863
spec 857 5 864
+ 17 6
= 866 1
+ 157 5
= 868 1
= 1 788
add0 5
law 871
refl 709
law 873
subst 870 709 5 872 874
subst 869 5 709 875 221
+ 51 13
= 1 868
+ 51 17
+ 879 5
= 880 1
+ 51 18
= 882 175
= 25 42
spec 15 5 221
spec 884 1 885
refl 737
law 887
subst 883 8 13 886 888
+ 879 1
+ 51 25
= 890 891
spec 739 5 740
spec 892 1 893
subst 881 737 877 889 894
= 868 13
= 157 1
spec 884 51 885
+ 17 51
= 1 899
= 899 1
s 788
= 902 149
refl 710
law 904
subst 903 709 5 872 905
addS 5 0
law 907
subst 901 710 6 906 908
refl 704
law 910
subst 900 704 6 909 911
subst 897 704 674 898 912
refl 7
law 914
subst 896 6 674 913 915
subst 869 736 877 895 916
subst 878 7 877 917 915
+ 5 175
+ 17 674
= 920 1
+ 17 175
= 922 891
+ 107 8
+ 5 108
= 924 925
all 926
spec 34 5 221
spec 927 51 928
spec 923 1 929
subst 921 737 877 889 930
= 866 25
refl 852
law 933
subst 932 149 175 723 934
subst 867 919 877 931 935
subst 867 877 7 918 936
subst 867 7 709 876 937
mp 853 865 938
mp 816 851 939
mp 89 221 940
intro 941
gen 942
mp 143 221 943
intro 944
dne 945
intro 946
gen 947
mp 146 849 948
intro 949
* 232 107
+ 951 1
= 952 128
imp 953 89
all 954
imp 955 89
v n6
* 957 122
+ 958 1
= 959 951
imp 960 89
all 961
imp 962 89
* 5 107
* 122 1
+ 964 965
+ 951 966
= 967 128
spec 961 966 221
* 17 122
+ 970 64
+ 958 971
* 1 107
= 972 973
+ 232 5
= 1 232
+ 957 17
= 1 977
refl 975
law 979
subst 978 975 122 221 980
refl 122
law 982
subst 976 122 975 981 983
* 977 5
+ 970 985
+ 958 986
* 977 1
= 987 988
= 1 678
refl 108
law 991
subst 990 108 17 221 992
subst 656 17 108 993 663
= 987 1
* 1 232
* 107 232
+ 964 997
+ 996 998
+ 64 999
* 975 108
* 977 678
= 1 1002
= 1002 1
+ 5 232
* 1005 667
+ 17 957
+ 5 122
* 1007 1008
= 1009 1
+ 64 964
+ 996 997
+ 1011 1012
* 5 17
+ 1014 970
* 5 957
* 122 957
+ 1016 1017
+ 1015 1018
= 1019 1
+ 964 1012
+ 64 1021
+ 970 1018
+ 1014 1023
+ 1014 1
= 1024 1025
+ 1016 1
+ 970 1027
+ 970 1
+ 1016 1029
= 1028 1030
+ 997 8
+ 997 1
+ 5 1033
= 1032 1034
all 1035
spec 34 964 221
spec 1036 996 1037
spec 1031 997 1038
refl 1022
law 1040
subst 1026 1021 999 1039 1041
+ 1015 1
+ 1014 1029
= 1043 1044
* 17 107
+ 1046 5
+ 1047 1
+ 1046 8
= 1048 1049
all 1050
spec 23 64 221
spec 1051 964 1052
spec 1045 1012 1053
subst 1020 1022 1000 1042 1054
* 5 667
* 232 667
+ 1056 1057
* 17 1008
* 957 1008
+ 1059 1060
= 1061 1
+ 1011 1057
+ 1015 1060
= 1064 1043
= 1060 1
* 232 1
+ 1067 951
* 957 5
+ 1069 958
= 1070 1
+ 996 951
+ 1016 958
= 1073 1027
* 957 1
* 1 957
= 1075 1076
spec 66 232 221
spec 1077 107 1078
refl 1072
law 1080
subst 1074 951 997 1079 1081
+ 1 958
= 1070 1083
spec 1077 1 1078
refl 1068
law 1086
subst 1084 1067 996 1085 1087
subst 1071 1072 1012 1082 1088
* 957 8
+ 1069 1075
= 1090 1091
v n7
* 1093 8
* 1093 5
* 1093 1
+ 1095 1096
= 1094 1097
all 1098
spec 74 232 221
spec 1099 1 1100
spec 1092 107 1101
subst 1066 1068 1012 1089 1102
refl 1063
law 1104
subst 1065 1057 1012 1103 1105
+ 1 1060
= 1061 1107
= 1059 1
+ 59 964
+ 69 970
+ 1 970
= 1111 1112
* 1 17
= 70 1114
spec 66 5 221
spec 1115 1 1116
refl 1110
law 1118
subst 1113 59 64 1117 1119
* 107 8
+ 130 209
= 1121 1122
all 1123
spec 74 5 221
spec 1124 1 1125
spec 72 107 1126
subst 1109 1110 1011 1120 1127
refl 1058
law 1129
subst 1108 1056 1011 1128 1130
subst 1062 1063 1013 1106 1131
* 1007 1
+ 70 1075
= 1133 1134
* 655 1
+ 209 59
= 1136 1137
all 1138
spec 80 5 221
spec 1139 232 1140
spec 1135 667 1141
subst 1010 1058 1013 1132 1142
subst 1010 1013 1000 1055 1143
* 1005 108
* 1007 678
= 1146 1133
refl 1145
law 1148
subst 1147 108 667 684 1149
* 1 678
= 1002 1151
+ 957 1
+ 1 957
= 1153 1154
spec 15 232 221
spec 1155 5 1156
refl 1001
law 1158
subst 1152 975 1005 1157 1159
subst 1004 1145 1006 1150 1160
subst 1004 1006 1000 1144 1161
subst 1003 1001 1000 1162 1159
+ 996 964
+ 64 1164
+ 997 1165
+ 1016 970
+ 1014 1167
+ 1017 1168
= 1169 1
+ 997 1164
+ 64 1171
+ 1017 1167
+ 1014 1173
= 1174 1025
= 1173 1
+ 997 964
+ 996 1177
+ 1017 970
+ 1016 1179
= 1180 1027
+ 1017 1
+ 1 1017
= 1182 1183
spec 15 997 221
spec 1184 964 1185
refl 1178
law 1187
subst 1181 1177 998 1186 1188
+ 1017 1027
+ 1016 1182
= 1190 1191
* 232 1093
+ 1193 8
+ 1193 1
+ 5 1195
= 1194 1196
all 1197
spec 34 997 221
spec 1198 996 1199
spec 1192 964 1200
subst 1176 1178 999 1189 1201
refl 1172
law 1203
subst 1175 1171 999 1202 1204
+ 1017 1025
+ 1014 1182
= 1206 1207
spec 1198 64 1199
spec 1208 1164 1209
subst 1170 1172 1000 1205 1210
* 975 1
+ 964 1212
+ 997 1213
+ 1017 986
= 1215 1182
= 986 1
+ 64 996
+ 964 1218
+ 1014 1016
+ 970 1220
= 1221 1
+ 964 996
+ 64 1223
+ 970 1016
+ 1014 1225
= 1226 1025
= 1029 1112
spec 15 964 221
spec 1228 996 1229
refl 1224
law 1231
subst 1227 1223 1164 1230 1232
+ 970 1025
= 1234 1044
spec 1036 64 1037
spec 1235 996 1236
subst 1222 1224 1165 1233 1237
= 986 1029
= 985 1
* 1005 1
* 1007 5
= 1242 1
+ 59 1067
+ 69 1069
= 1245 1
+ 64 1067
+ 1014 1069
= 1248 1025
refl 1247
law 1250
subst 1249 1067 996 1085 1251
+ 1 1069
= 1245 1253
refl 1244
law 1255
subst 1254 59 64 1117 1256
subst 1246 1247 1218 1252 1257
spec 1135 1 1141
subst 1243 1244 1218 1258 1259
= 985 64
refl 1212
law 1262
subst 1261 975 1005 1157 1263
subst 1240 1241 1218 1260 1264
refl 1213
law 1266
subst 1239 1212 1218 1265 1267
subst 1217 1219 1165 1238 1268
refl 1214
law 1270
subst 1216 1213 1165 1269 1271
+ 1 986
= 987 1273
+ 951 1213
refl 1275
law 1276
subst 1274 951 997 1079 1277
subst 995 1214 1166 1272 1278
subst 995 1166 1000 1211 1279
subst 995 1000 1001 1163 1280
subst 989 108 17 994 1281
subst 974 975 122 984 1282
mp 968 969 1283
intro 1284
mp 963 221 1285
intro 1286
gen 1287
mp 111 221 1288
intro 1289
dne 1290
mp 956 221 1291
intro 1292
gen 1293
mp 126 221 1294
intro 1295
dne 1296
intro 1297
intro 1298
gen 1299
gen 1300
gen 1301
gen 1302
mp 140 950 1303
intro 1304
+ 122 8
= 1306 17
spec 569 8 221
+ 232 18
= 1309 1
= 1309 13
= 1 122
+ 232 17
= 1 1313
refl 678
law 1315
subst 1314 678 107 221 1316
refl 107
law 1318
subst 1312 107 678 1317 1319
+ 1 1008
+ 678 1
+ 1313 5
= 1 1323
= 1323 1
+ 1008 1
+ 17 232
+ 1327 5
= 1328 1
+ 5 681
spec 927 1 928
spec 32 122 1331
+ 5 123
+ 17 975
= 1334 25
+ 1 232
= 427 1336
spec 15 122 221
spec 1337 1 1338
refl 1333
law 1340
subst 1335 123 681 1339 1341
+ 1327 1
+ 17 427
= 1343 1344
+ 655 1
= 1346 924
all 1347
spec 23 5 221
spec 1348 122 1349
spec 1345 1 1350
subst 1329 1333 1330 1342 1351
subst 1329 1330 1321 1332 1352
= 1323 13
spec 1337 5 1338
refl 1322
law 1356
subst 1354 678 1008 1355 1357
subst 1325 1326 1321 1353 1358
subst 1324 1322 1321 1359 1357
+ 122 13
+ 5 17
+ 232 1362
= 1363 1
+ 1 678
+ 5 1313
= 1366 8
refl 1365
law 1368
subst 1367 678 1008 1355 1369
+ 957 8
+ 5 1153
= 1371 1372
all 1373
spec 34 122 221
spec 1374 1 1375
spec 693 5 1376
subst 1364 1365 1321 1370 1377
= 1309 427
refl 1306
law 1380
subst 1379 8 13 886 1381
subst 1310 1361 1321 1378 1382
subst 1310 1321 1322 1360 1383
subst 1311 678 107 1320 1384
subst 1310 108 17 994 1385
mp 1307 1308 1386
intro 1387
mp 571 221 1388
intro 1389
gen 1390
mp 111 221 1391
intro 1392
dne 1393
mp 524 221 1394
intro 1395
gen 1396
mp 111 221 1397
intro 1398
dne 1399
intro 1400
intro 1401
gen 1402
gen 1403
gen 1404
mp 121 1305 1405
intro 1406
= 709 1
spec 101 0 221
= 788 1
subst 1410 5 1 221 872
mp 1408 1409 1411
intro 1412
intro 1413
gen 1414
gen 1415
mp 106 1407 1416
intro 1417
spec 95 1 221
spec 3 1 221
mp 3 1419 1420
intro 1421
gen 1422
mp 98 1418 1423
intro 1424
= 707 1
spec 90 0 221
mp 1426 1427 713
intro 1428
gen 1429
mp 93 1425 1430
intro 1431
* 69 149
* 5 149
* 17 1434
= 1433 1435
imp 84 1436
all 1437
* 59 0
* 1 0
* 5 1440
= 1439 1441
ind 84
* 69 0
= 1444 1
* 5 0
= 473 70
= 1 1446
mul0 1
law 1449
refl 1440
law 1451
subst 1448 1440 0 1450 1452
refl 1446
law 1454
subst 1447 0 1440 1453 1455
= 1 473
mul0 5
law 1458
subst 1457 1446 0 1459 1455
subst 450 1446 1441 1456 1460
mul0 59
law 1462
subst 1445 0 1441 1461 1463
mp 1442 1443 1464
* 107 17
* 1466 6
= 1467 1
+ 82 69
* 1466 5
+ 1470 1466
= 1471 1
+ 83 69
* 107 69
+ 1474 1466
= 1475 1
+ 59 5
* 17 1477
+ 69 17
* 107 1479
= 1480 209
* 17 6
= 1 1482
mulS 5 1
law 1484
refl 1434
law 1486
subst 1483 1434 1477 1485 1487
refl 1478
law 1489
subst 1481 1477 1434 1488 1490
= 1 1480
+ 69 1
* 107 1493
+ 1474 209
= 1494 1495
* 122 8
+ 442 965
= 1497 1498
all 1499
spec 74 17 221
spec 1500 59 1501
spec 1496 5 1502
subst 1492 1478 1473 1503 1490
subst 1476 1478 1435 1491 1504
+ 1 1466
= 1471 1506
refl 1469
law 1508
subst 1507 82 83 221 1509
subst 1472 1473 1435 1505 1510
mulS 69 1
law 1512
subst 1468 1469 1435 1511 1513
intro 1514
gen 1515
mp 1438 1465 1516
gen 1517
gen 1518
mp 87 1432 1519
intro 1520
+ 107 17
* 1522 5
= 1523 1
* 1 18
* 5 1522
= 1526 1
+ 1114 64
+ 964 1014
= 1529 1
+ 70 64
+ 130 1014
= 1532 404
spec 66 1 221
spec 65 5 1534
refl 1531
law 1536
subst 1533 64 59 1535 1537
+ 1 1014
= 1529 1539
spec 65 17 1534
refl 1528
law 1542
subst 1540 1114 70 1541 1543
subst 1530 1531 77 1538 1544
* 5 108
+ 964 59
= 1546 1547
spec 74 1 221
spec 73 17 1549
spec 1548 5 1550
subst 1527 1528 77 1545 1551
* 1522 1
* 1 1522
= 1553 1554
spec 66 18 221
spec 1555 1 1556
subst 1524 1525 77 1552 1557
gen 1558
gen 1559
gen 1560
mp 81 1521 1561
intro 1562
* 17 852
* 17 149
+ 69 1565
= 1564 1566
imp 72 1567
all 1568
* 5 707
+ 59 1446
= 1570 1571
ind 72
* 17 709
= 1574 1
= 69 1
+ 59 0
+ 69 0
= 1578 1493
refl 1577
law 1580
subst 1579 0 1446 1460 1581
= 1 1578
add0 59
law 1584
subst 1583 1577 59 1585 1581
subst 1576 1577 1571 1582 1586
= 1574 70
refl 1570
law 1589
subst 1588 707 1 713 1590
subst 1575 59 1571 1587 1591
mp 1572 1573 1592
* 107 866
= 1594 1
* 17 9
s 18
* 107 1597
= 1598 1
+ 68 17
* 107 18
+ 1601 107
= 1602 1
+ 71 17
+ 1466 130
+ 1605 107
= 1606 1
+ 70 17
+ 69 1608
+ 130 107
+ 1466 1610
+ 1466 1
= 1611 1612
* 107 6
= 1 1614
mulS 17 1
law 1616
refl 1565
law 1618
subst 1615 1565 1608 1617 1619
refl 1609
law 1621
subst 1613 1608 1565 1620 1622
+ 1605 1
+ 1466 404
= 1624 1625
* 122 107
+ 1627 5
+ 1628 1
+ 1627 8
= 1629 1630
all 1631
spec 23 69 221
spec 1632 70 1633
spec 1626 17 1634
subst 1607 1609 1566 1623 1635
= 1602 667
refl 1600
law 1638
subst 1637 68 71 221 1639
subst 1603 1604 1566 1636 1640
mulS 17 8
law 1642
subst 1599 1600 1566 1641 1643
= 1594 209
addS 5 1
law 1646
refl 1564
law 1648
subst 1645 852 9 1647 1649
subst 1595 1596 1566 1644 1650
intro 1651
gen 1652
mp 1569 1593 1653
gen 1654
gen 1655
mp 75 1563 1656
intro 1657
* 149 5
= 1434 1659
imp 65 1660
all 1661
= 1440 48
ind 65
= 1446 1
subst 389 48 0 387 391
subst 1665 0 48 1666 1450
mp 1663 1664 1667
= 1482 1
= 1479 1
+ 64 5
* 6 17
= 1 1672
spec 62 1 221
spec 61 5 1674
refl 1659
law 1676
subst 1673 1659 1671 1675 1677
= 1479 42
refl 1477
law 1680
subst 1679 59 64 221 1681
subst 1670 1671 1659 1678 1682
subst 1669 1477 1659 1683 1485
intro 1684
gen 1685
mp 1662 1668 1686
gen 1687
mp 67 1658 1688
intro 1689
* 6 149
+ 1434 149
= 1691 1692
imp 61 1693
all 1694
* 149 0
+ 1440 0
= 1696 1697
ind 61
* 6 0
= 1700 1
+ 1446 0
= 1 1702
add0 1440
law 1704
refl 1697
law 1706
subst 1703 1697 1440 1705 1707
subst 450 1440 1697 1708 1453
mul0 149
law 1710
subst 1701 0 1697 1709 1711
mp 1698 1699 1712
* 157 6
= 1714 1
+ 58 6
* 157 5
+ 1717 157
= 1718 1
+ 60 6
+ 69 5
+ 1721 157
= 1722 1
+ 60 5
s 1724
+ 1721 17
s 1726
= 1727 1
+ 1477 1
s 1729
+ 1479 5
s 1731
= 1732 1
+ 1477 149
+ 1479 6
= 1735 854
refl 1734
law 1737
subst 1736 1477 1434 1488 1738
= 1 1735
addS 1477 1
law 1741
subst 1740 1734 1730 1742 1738
subst 1733 1734 1692 1739 1743
= 1727 149
+ 1721 1
+ 1493 5
= 1746 1747
+ 1466 5
+ 1749 1
+ 1612 5
= 1750 1751
all 1752
spec 29 59 221
spec 1753 1 1754
spec 1748 5 1755
refl 1725
law 1757
subst 1745 1724 1729 1756 1758
subst 1728 1730 1692 1744 1759
addS 60 5
law 1761
subst 1723 1725 1692 1760 1762
= 1718 858
refl 1716
law 1765
subst 1764 58 60 221 1766
subst 1719 1720 1692 1763 1767
mulS 6 1
law 1769
subst 1715 1716 1692 1768 1770
intro 1771
gen 1772
mp 1695 1713 1773
gen 1774
mp 63 1690 1775
intro 1776
* 51 149
= 1778 149
imp 56 1779
all 1780
* 51 0
= 1782 0
ind 56
mul0 51
law 1785
mp 1783 1784 1786
* 51 6
= 1788 1
+ 55 51
* 51 5
+ 1791 51
= 1792 1
+ 55 0
s 1794
+ 1791 0
s 1796
= 1797 1
s 55
s 1791
= 1800 149
refl 1799
law 1802
subst 1801 55 1 221 1803
= 1797 149
add0 55
law 1806
refl 1795
law 1808
subst 1805 1794 55 1807 1809
subst 1798 1799 149 1804 1810
addS 55 0
law 1812
subst 1793 1795 149 1811 1813
mulS 51 1
law 1815
subst 1789 1790 149 1814 1816
intro 1817
gen 1818
mp 1781 1787 1819
mp 57 1777 1820
intro 1821
= 528 1
+ 1440 1
+ 1446 5
= 1825 1
= 1825 13
refl 1824
law 1828
subst 1827 1440 0 1450 1829
subst 1826 2 1 1420 1830
mulS 1 0
law 1832
subst 1823 1824 1 1831 1833
gen 1834
mp 54 1822 1835
intro 1836
* 0 149
= 1838 0
imp 49 1839
all 1840
* 0 0
= 1842 0
ind 49
mul0 0
law 1845
mp 1843 1844 1846
* 0 6
= 1848 1
+ 48 0
+ 388 0
= 1851 1
add0 48
law 1853
subst 1852 48 0 221 1854
mulS 0 1
law 1856
subst 1849 1850 0 1855 1857
intro 1858
gen 1859
mp 1841 1847 1860
mp 50 1837 1861
intro 1862
= 108 25
= 107 17
imp 1864 1865
= 123 8
= 122 5
imp 1867 1868
all 1869
spec 40 17 221
spec 1870 5 1871
spec 1866 1 1872
= 655 1
+ 5 107
= 1875 1
spec 14 5 702
subst 1876 13 8 1877 221
= 108 667
spec 15 17 221
spec 1879 1 1880
subst 1874 42 8 1878 1881
mp 36 1873 1882
intro 1883
gen 1884
gen 1885
gen 1886
mp 47 1863 1887
intro 1888
+ 17 149
= 1890 852
imp 1891 37
imp 38 1892
all 1893
= 709 707
imp 1895 99
ind 38
subst 1410 707 1 713 221
subst 218 709 1 1898 875
intro 1899
mp 1896 1897 1900
s 25
= 1902 9
inj 25 8
law 1904
s 655
= 1906 1
+ 107 6
= 1908 1
subst 1909 852 9 1647 221
= 1 1908
addS 17 1
law 1912
refl 1890
law 1914
subst 1911 1890 1902 1913 1915
subst 1907 1890 9 1910 1916
mp 1903 1905 1917
mp 36 221 1918
intro 1919
intro 1920
gen 1921
mp 1894 1901 1922
gen 1923
gen 1924
mp 41 1889 1925
intro 1926
+ 107 18
= 1928 1
+ 1522 5
= 1930 1
+ 1362 1
+ 17 107
+ 1933 1
+ 17 108
= 1934 1935
spec 1348 17 1349
spec 1936 1 1937
= 1930 13
spec 1879 5 1880
refl 19
law 1941
subst 1939 18 1362 1940 1942
subst 1931 1932 31 1938 1943
= 1 1930
+ 1522 1
+ 107 25
= 1946 1947
= 1322 1306
all 1949
spec 23 17 221
spec 1950 5 1951
spec 1948 1 1952
subst 1945 19 20 1953 1942
subst 1929 19 31 1944 1954
gen 1955
gen 1956
gen 1957
mp 35 1927 1958
intro 1959
+ 17 13
+ 655 17
= 1 1962
spec 1950 1 1951
spec 1347 5 1964
refl 26
law 1966
subst 1963 26 1961 1965 1967
= 1928 108
refl 20
law 1970
subst 1969 8 13 886 1971
subst 1929 1961 26 1968 1972
subst 1931 20 26 1973 1953
gen 1974
gen 1975
gen 1976
mp 30 1960 1977
intro 1978
+ 18 149
+ 17 852
= 1980 1981
imp 21 1982
all 1983
+ 8 0
+ 5 707
= 1985 1986
ind 21
+ 18 0
= 1989 1
= 18 25
= 1 709
refl 707
law 1993
subst 1992 707 1 713 1994
refl 8
law 1996
subst 1991 1 707 1995 1997
add0 8
law 1999
subst 1990 8 1986 1998 2000
mp 1987 1988 2001
+ 1522 6
= 2003 1
s 19
s 1930
= 2006 1
s 20
s 1928
= 2009 1
+ 17 9
+ 107 1597
= 2012 108
= 1 866
subst 2014 852 9 1647 934
refl 2011
law 2016
subst 2013 9 852 2015 2017
= 1 2012
addS 17 8
law 2020
subst 2019 2011 2008 2021 2017
subst 2010 2011 1981 2018 2022
= 2006 149
refl 2005
law 2025
subst 2024 19 20 221 2026
subst 2007 2008 1981 2023 2027
addS 18 1
law 2029
subst 2004 2005 1981 2028 2030
intro 2031
gen 2032
mp 1984 2002 2033
gen 2034
gen 2035
mp 24 1979 2036
intro 2037
+ 149 5
= 852 2039
imp 14 2040
all 2041
= 707 2
ind 14
+ 0 5
= 1 2045
refl 2
law 2047
subst 2046 2 1 1420 2048
subst 1408 1 2 2049 713
mp 2043 2044 2050
= 1597 1
s 13
+ 6 17
= 1 2054
spec 11 1 221
spec 10 5 2056
refl 2039
law 2058
subst 2055 2039 2053 2057 2059
= 1597 149
refl 9
law 2062
subst 2061 8 13 221 2063
subst 2052 2053 2039 2060 2064
subst 867 9 2039 2065 1647
intro 2066
gen 2067
mp 2042 2051 2068
gen 2069
mp 16 2038 2070
intro 2071
+ 6 149
s 852
= 2073 2074
imp 10 2075
all 2076
+ 149 0
= 2078 708
ind 10
+ 6 0
= 2081 1
subst 818 1 707 1995 841
add0 149
law 2084
subst 2082 149 708 2083 2085
mp 2079 2080 2086
+ 157 6
= 2088 1
s 7
s 868
= 2091 1
s 9
s 1597
= 2094 149
refl 2093
law 2096
subst 2095 9 852 2015 2097
= 2091 149
refl 2090
law 2100
subst 2099 7 9 221 2101
subst 2092 2093 2074 2098 2102
addS 6 1
law 2104
subst 2089 2090 2074 2103 2105
intro 2106
gen 2107
mp 2077 2087 2108
gen 2109
mp 12 2072 2110
intro 2111
+ 0 149
= 2113 149
imp 3 2114
all 2115
+ 0 0
= 2117 0
ind 3
add0 0
law 2120
mp 2118 2119 2121
+ 0 6
= 2123 1
s 2
s 2045
= 2126 149
refl 2125
law 2128
subst 2127 2 1 221 2129
addS 0 1
law 2131
subst 2124 2125 149 2130 2132
intro 2133
gen 2134
mp 2116 2122 2135
mp 4 2112 2136"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n2 = n3))))))) :=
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
