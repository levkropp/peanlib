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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n4
s 22
+ 23 2
v n5
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n9
+ 51 68
* 69 69
+ 70 51
s 71
v n10
* 72 73
s 74
= 43 75
imp 76 8
all 77
imp 78 8
v n11
* 2 75
+ 81 4
= 80 82
imp 83 8
all 84
imp 85 8
imp 86 8
imp 79 87
imp 88 8
+ 12 4
s 90
+ 91 2
s 52
* 93 22
s 94
= 92 95
imp 96 8
all 97
imp 98 8
* 2 95
+ 100 90
= 25 101
imp 102 8
all 103
imp 104 8
imp 105 8
imp 99 106
imp 107 8
imp 108 8
imp 89 109
imp 110 8
imp 111 8
imp 67 112
imp 113 8
imp 114 8
all 115
imp 116 8
imp 117 8
all 118
imp 119 8
imp 48 120
all 121
imp 122 8
imp 41 123
imp 124 8
imp 125 8
imp 21 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
+ 51 22
* 135 135
+ 136 51
s 137
* 138 25
s 139
= 43 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 4
= 44 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
+ 22 51
s 154
+ 155 2
s 26
* 157 4
s 158
= 156 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 154
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
s 44
= 43 173
imp 174 8
all 175
imp 176 8
imp 177 120
all 178
imp 179 8
imp 172 180
imp 181 8
imp 182 8
imp 21 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 153 191
imp 134 192
all 193
all 194
all 195
all 196
all 197
all 198"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 563 5
s 732
= 562 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 127
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 7 512
imp 747 89
all 748
imp 749 89
v n9
+ 112 751
* 752 752
+ 753 112
s 754
v n10
* 755 756
s 757
= 7 758
imp 759 89
all 760
imp 761 89
v n11
* 1 758
+ 764 5
= 763 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 762 770
imp 771 89
s 18
+ 773 1
s 283
* 775 127
s 776
= 774 777
imp 778 89
all 779
imp 780 89
* 1 777
+ 782 18
= 364 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 781 788
imp 789 89
imp 790 89
imp 772 791
imp 792 89
imp 793 89
imp 469 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 750 802
all 803
imp 804 89
imp 746 805
imp 806 89
imp 807 89
imp 731 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
hyp
+ 364 127
s 817
+ 818 1
s 512
s 820
* 821 5
s 822
= 819 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 817
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
s 519
= 7 837
imp 838 89
all 839
imp 840 89
+ 112 756
* 842 842
+ 843 112
s 844
* 845 763
s 846
= 7 847
imp 848 89
all 849
imp 850 89
v n12
* 1 847
+ 853 5
= 852 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 851 859
imp 860 89
imp 861 791
imp 862 89
imp 863 89
imp 469 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 841 872
all 873
imp 874 89
imp 836 875
imp 876 89
imp 877 89
imp 731 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
+ 512 364
s 887
+ 888 1
s 837
* 890 5
s 891
= 889 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 887
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
s 690
= 7 906
imp 907 89
all 908
imp 909 89
+ 112 763
* 911 911
+ 912 112
s 913
* 914 852
s 915
= 7 916
imp 917 89
all 918
imp 919 89
v n13
* 1 916
+ 922 5
= 921 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 920 928
imp 929 89
imp 930 791
imp 931 89
imp 932 89
imp 469 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 910 941
all 942
imp 943 89
imp 905 944
imp 945 89
imp 946 89
imp 731 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
s 751
= 169 956
imp 957 89
all 958
imp 959 89
= 7 381
imp 961 89
all 962
imp 963 89
* 1 381
+ 965 5
= 512 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 325
imp 960 974
all 975
all 976
imp 977 89
imp 905 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
s 906
* 986 5
s 987
= 665 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
s 756
= 169 1002
imp 1003 89
all 1004
imp 1005 89
imp 528 325
imp 1006 1007
all 1008
all 1009
imp 1010 89
imp 1001 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
+ 112 17
= 751 692
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 689 1025
imp 1026 89
imp 1027 325
imp 683 1028
all 1029
all 1030
imp 1031 89
imp 679 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
all 1040
all 1041
spec 715 5 816
spec 1042 1 1043
spec 713 561 1044
spec 1019 1020 1045
+ 519 512
s 1047
+ 1048 1
= 1049 988
imp 1050 89
all 1051
imp 1052 89
+ 993 1047
= 17 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
= 7 956
imp 1062 89
all 1063
imp 1064 89
+ 112 852
* 1066 1066
+ 1067 112
s 1068
* 1069 921
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
v n14
* 1 1071
+ 1077 5
= 1076 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1075 1083
imp 1084 89
imp 1085 791
imp 1086 89
imp 1087 89
imp 469 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1065 1096
all 1097
imp 1098 89
imp 1061 1099
imp 1100 89
imp 1101 89
imp 731 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
+ 690 519
s 1111
+ 1112 1
s 956
* 1114 5
s 1115
= 1113 1116
imp 1117 89
all 1118
imp 1119 89
* 1 1116
+ 1121 1111
= 17 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1120 1127
imp 1128 89
= 7 1002
imp 1130 89
all 1131
imp 1132 89
+ 112 921
* 1134 1134
+ 1135 112
s 1136
* 1137 1076
s 1138
= 7 1139
imp 1140 89
all 1141
imp 1142 89
v n15
* 1 1139
+ 1145 5
= 1144 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1143 1151
imp 1152 89
imp 1153 791
imp 1154 89
imp 1155 89
imp 469 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1133 1164
all 1165
imp 1166 89
imp 1129 1167
imp 1168 89
imp 1169 89
imp 731 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
= 112 724
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 722 1183
imp 1184 89
= 112 1054
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1053 1190
imp 1191 89
= 512 462
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 460 1197
imp 1198 89
= 512 783
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 781 1204
imp 1205 89
imp 1206 89
imp 1085 1207
imp 1208 89
imp 1209 89
imp 1199 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1065 1218
all 1219
imp 1220 89
imp 1192 1221
imp 1222 89
imp 1223 89
imp 1185 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
spec 1176 5 816
spec 1227 1 816
* 51 112
s 1232
= 216 1233
imp 1234 89
all 1235
imp 1236 89
* 1 1233
+ 1238 0
= 127 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
= 216 837
imp 1247 89
all 1248
imp 1249 89
= 216 906
imp 1251 89
all 1252
imp 1253 89
* 51 127
s 1255
= 7 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 5
= 364 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
* 51 17
s 1270
= 7 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 5
= 112 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1269 1284
imp 1254 1285
spec 976 0 816
spec 1286 0 1287
spec 220 512 816
mp 1250 1288 1289
mp 1246 1290 816
mp 731 816 1291
mp 905 816 816
= 1 519
imp 1294 89
= 7 690
imp 1296 89
all 1297
imp 1298 89
* 283 512
s 1300
= 169 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 17
= 519 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
* 775 512
s 1315
= 774 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 18
= 519 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
imp 1329 89
imp 930 1330
imp 1331 89
imp 1332 89
imp 1314 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
= 7 751
imp 1341 89
all 1342
imp 1343 89
* 283 519
s 1345
= 169 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 17
= 690 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
* 775 519
s 1360
= 774 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 18
= 690 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1085 1375
imp 1376 89
imp 1377 89
imp 1359 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1344 1386
spec 1387 1 816
mp 1299 1388 816
* 561 364
s 1390
= 169 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 17
= 512 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
+ 127 852
* 1405 1405
+ 1406 127
s 1407
* 1408 921
s 1409
= 7 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 5
= 1076 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
s 561
* 1424 364
s 1425
= 774 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 18
= 512 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1423 1440
imp 1441 89
imp 1442 89
imp 1404 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
* 563 512
s 1452
= 169 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 17
= 519 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
+ 364 921
* 1467 1467
+ 1468 364
s 1469
* 1470 1076
s 1471
= 7 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 5
= 1144 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
s 563
* 1486 512
s 1487
= 774 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 18
= 519 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 1466 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 665 1391
imp 1514 89
all 1515
imp 1516 89
+ 1396 112
= 512 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
s 135
+ 1526 1
= 1527 1426
imp 1528 89
all 1529
imp 1530 89
+ 1431 135
= 512 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1423 1540
imp 1541 89
imp 1542 89
imp 1525 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
spec 1511 5 816
spec 1546 1 816
= 665 1002
imp 1551 89
all 1552
imp 1553 89
s 763
= 562 1555
imp 1556 89
all 1557
imp 1558 89
* 561 519
s 1560
= 7 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 5
= 690 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
= 7 1391
imp 1575 89
all 1576
imp 1577 89
+ 1396 5
= 512 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 1574 1586
imp 1559 1587
s 852
= 169 1589
imp 1590 89
all 1591
imp 1592 89
* 168 690
s 1594
= 7 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 5
= 751 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 528
imp 1593 1609
all 1610
spec 1611 17 816
spec 1588 5 1612
mp 1554 1613 816
mp 1314 1614 816
mp 469 816 1615
mp 930 816 816
+ 775 1
= 1618 1002
imp 1619 89
all 1620
imp 1621 89
+ 1424 1
= 1623 1555
imp 1624 89
all 1625
imp 1626 89
* 1424 519
s 1628
= 7 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 5
= 690 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
= 7 1426
imp 1643 89
all 1644
imp 1645 89
+ 1431 5
= 512 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1642 1654
imp 1627 1655
spec 1611 168 816
spec 1656 8 1657
= 665 756
imp 1659 89
all 1660
imp 1661 89
= 562 5
imp 1663 89
all 1664
imp 1665 89
= 1623 6
imp 1667 89
all 1668
imp 1669 89
imp 1666 1670
spec 175 168 816
spec 1671 751 1672
mp 1662 1673 816
mp 1622 1658 1674
mp 1329 1675 816
mp 790 1617 1676
intro 1677
mp 932 1616 1678
intro 1679
mp 935 1550 1680
intro 1681
mp 1548 1549 1682
intro 1683
intro 1684
mp 1329 816 816
intro 1686
intro 1687
mp 1331 816 1688
intro 1689
dne 1690
mp 1329 1685 1691
intro 1692
intro 1617
intro 1694
mp 1331 816 1695
intro 1696
dne 1697
mp 930 1693 1698
intro 1699
mp 1332 816 816
intro 1701
intro 1702
mp 1334 816 1703
intro 1704
dne 1705
mp 1332 1700 1706
intro 1707
mp 1314 816 816
intro 1709
intro 1710
mp 1334 816 1711
intro 1712
dne 1713
mp 1314 1708 1714
intro 1715
mp 1335 1716 816
mp 1513 816 1717
intro 1718
gen 1719
mp 1337 816 1720
intro 1721
dne 1722
mp 1451 816 1723
intro 1724
gen 1725
mp 1340 1389 1726
intro 1727
dne 1728
intro 1729
= 8 690
imp 1731 89
all 1732
imp 1733 89
spec 210 1 816
spec 209 519 1735
spec 252 1 816
spec 251 519 1737
mp 910 1738 816
mp 1734 1736 1739
mp 1295 1740 816
mp 1299 1730 1741
mp 941 816 1742
intro 1743
= 169 384
imp 1745 89
all 1746
imp 1747 89
* 1 384
+ 1749 17
= 512 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
* 775 364
s 1758
= 774 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 18
= 512 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1085 1773
imp 1774 89
imp 1775 89
imp 1757 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 1 5
refl 1
law 1786
subst 1785 1 519 816 1787
+ 906 1
* 956 112
s 1790
= 1789 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 690
= 127 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
+ 751 756
* 1805 1805
+ 1806 751
s 1807
* 1808 763
s 1809
= 7 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 5
= 852 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
+ 690 5
s 1824
+ 1825 1
* 1114 112
s 1827
= 1826 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 1824
= 127 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 1841 89
imp 1823 1842
imp 1843 89
imp 1844 89
imp 1804 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 1002 127
s 1851
= 169 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 17
= 364 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
+ 756 763
* 1866 1866
+ 1867 756
s 1868
* 1869 852
s 1870
= 7 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 5
= 921 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
s 1002
* 1885 127
s 1886
= 774 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 18
= 364 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
imp 1884 1901
imp 1902 89
imp 1903 89
imp 1865 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
spec 1910 512 816
+ 837 1
* 906 17
s 1913
= 1912 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 519
= 112 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
+ 820 1
+ 690 751
* 1929 1929
+ 1930 690
s 1931
* 1932 756
s 1933
= 1928 1934
imp 1935 89
all 1936
imp 1937 89
* 1 1934
+ 1939 512
= 763 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
* 986 17
s 1948
= 1049 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 1047
= 112 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 1947 1963
imp 1964 89
imp 1965 89
imp 1927 1966
imp 1967 89
spec 1848 364 816
* 906 127
s 1970
= 1912 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 519
= 364 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
= 1789 906
imp 1985 89
all 1986
imp 1987 89
+ 956 1
= 1989 956
imp 1990 89
all 1991
imp 1992 89
* 956 364
s 1994
= 7 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 5
= 512 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
= 7 1791
imp 2009 89
all 2010
imp 2011 89
+ 1796 5
= 127 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2008 2020
imp 1993 2021
= 364 643
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 641 2027
imp 2028 89
imp 528 2029
imp 1006 2030
all 2031
spec 2032 519 816
spec 2022 512 2033
spec 92 837 816
mp 1988 2034 2035
mp 1984 2036 816
mp 1927 816 2037
mp 1947 816 816
mp 1962 2039 816
intro 2040
mp 1965 2038 2041
intro 2042
mp 1968 1969 2043
intro 2044
mp 1850 1911 2045
intro 2046
subst 1784 519 1 1788 2047
mp 941 816 2048
intro 2049
mp 1295 1744 2050
intro 2051
dne 2052
intro 2053
gen 2054
mp 943 1293 2055
intro 2056
mp 946 1292 2057
intro 2058
mp 949 1231 2059
intro 2060
mp 1229 1230 2061
intro 2062
intro 2063
mp 977 816 816
intro 2065
intro 2066
mp 979 816 2067
intro 2068
dne 2069
mp 977 2064 2070
intro 2071
intro 1293
intro 2073
mp 979 816 2074
intro 2075
dne 2076
mp 905 2072 2077
intro 2078
mp 980 2079 816
mp 1178 816 2080
intro 2081
gen 2082
mp 982 816 2083
intro 2084
dne 2085
mp 1110 816 2086
intro 2087
gen 2088
mp 985 1046 2089
intro 2090
dne 2091
intro 2092
mp 804 816 816
intro 2094
intro 2095
mp 806 816 2096
intro 2097
dne 2098
mp 804 2093 2099
intro 2100
mp 746 816 816
intro 2102
intro 2103
mp 806 816 2104
intro 2105
dne 2106
mp 746 2101 2107
intro 2108
mp 807 816 816
intro 2110
intro 2111
mp 809 816 2112
intro 2113
dne 2114
mp 807 2109 2115
intro 2116
mp 731 816 816
intro 2118
intro 2119
mp 809 816 2120
intro 2121
dne 2122
mp 731 2117 2123
intro 2124
mp 810 2125 816
mp 955 816 2126
intro 2127
gen 2128
mp 812 816 2129
intro 2130
dne 2131
mp 886 816 2132
intro 2133
gen 2134
mp 815 816 2135
intro 2136
dne 2137
intro 2138
intro 2139
gen 2140
gen 2141
gen 2142
gen 2143
gen 2144
gen 2145
intro 2146
imp 363 268
imp 229 2148
all 2149
+ 364 17
+ 2151 1
= 2152 5
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 229 2160
imp 2161 89
imp 2162 89
all 2163
+ 512 112
+ 2165 1
= 2166 5
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 271 2171
imp 2172 89
imp 2173 89
imp 229 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
spec 281 113 816
spec 2179 5 2180
= 169 519
imp 2182 89
all 2183
imp 2184 89
imp 1608 325
imp 2185 2186
all 2187
all 2188
imp 2189 89
imp 746 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 699 650
imp 683 2199
all 2200
all 2201
imp 2202 89
all 2203
+ 364 1
= 2205 5
imp 2206 89
all 2207
imp 2208 89
= 8 364
imp 2210 89
all 2211
imp 2212 89
imp 2213 268
imp 229 2214
all 2215
+ 512 1
= 2217 5
imp 2218 89
all 2219
imp 2220 89
imp 1608 650
imp 2185 2222
all 2223
all 2224
imp 2225 89
all 2226
imp 2227 89
imp 2221 2228
imp 2216 2229
imp 229 2230
+ 519 1
= 2232 5
imp 2233 89
all 2234
imp 2235 89
* 168 751
s 2237
= 7 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 5
= 756 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 650
imp 511 2252
all 2253
all 2254
imp 2255 89
all 2256
imp 2257 89
imp 2236 2258
imp 271 2259
imp 229 2260
all 2261
+ 690 1
= 2263 5
imp 2264 89
all 2265
imp 2266 89
= 763 521
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 518 2272
imp 2273 89
imp 2274 650
imp 511 2275
all 2276
all 2277
imp 2278 89
all 2279
imp 2280 89
imp 2267 2281
imp 271 2282
imp 229 2283
all 2284
all 2285
spec 663 127 816
spec 2286 112 2287
spec 2262 17 2288
spec 2231 1 2289
mp 229 2290 816
mp 2150 2291 816
= 2205 2151
imp 2293 89
all 2294
imp 2295 89
= 2217 2165
imp 2297 89
all 2298
imp 2299 89
imp 2170 2221
imp 2300 2301
= 2232 17
imp 2303 89
all 2304
imp 2305 89
imp 108 2236
imp 2306 2307
all 2308
+ 127 5
spec 125 127 816
spec 2309 2310 2311
spec 2302 1 2312
= 2310 2310
spec 2294 5 816
refl 2310
law 2316
mp 2314 2315 2317
intro 2318
mp 2296 2313 2319
mp 2156 2320 816
mp 2209 2292 2321
+ 563 1
* 820 5
s 2324
= 2323 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 364
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
= 169 690
imp 2339 89
all 2340
imp 2341 89
imp 2251 325
imp 2342 2343
all 2344
all 2345
imp 2346 89
imp 2338 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
* 563 112
s 2356
= 562 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 127
= 5 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
= 127 966
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 964 2375
imp 2376 89
= 112 966
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 964 2382
imp 2383 89
imp 2377 2384
imp 2185 2385
all 2386
all 2387
imp 2388 89
imp 2370 2389
imp 2390 89
imp 2391 89
all 2392
imp 2213 416
imp 229 2394
all 2395
= 8 512
imp 2397 89
all 2398
imp 2399 89
imp 2400 497
imp 229 2401
all 2402
* 820 127
s 2404
= 169 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 17
= 5 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
= 364 521
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 518 2423
imp 2424 89
imp 2425 535
imp 2342 2426
all 2427
all 2428
imp 2429 89
imp 2418 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 264 2435
imp 2403 2436
imp 493 2437
imp 264 368
imp 229 2439
all 2440
= 5 1750
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 1748 2446
imp 2447 89
= 512 692
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 689 2453
imp 2454 89
= 112 692
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 689 2460
imp 2461 89
imp 2455 2462
imp 511 2463
all 2464
all 2465
imp 2466 89
imp 2448 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 363 2472
imp 2441 2473
imp 359 2474
all 2475
spec 551 1 816
spec 550 5 2477
spec 2476 112 2478
spec 2438 17 2479
mp 225 2480 816
mp 2396 2481 816
= 2166 17
imp 2483 89
all 2484
imp 2485 89
= 113 2165
imp 2487 89
all 2488
imp 2489 89
+ 519 127
= 128 2491
imp 2492 89
all 2493
imp 2494 89
+ 2491 1
= 2496 5
imp 2497 89
all 2498
imp 2499 89
imp 2500 635
imp 2495 2501
= 2205 17
imp 2503 89
all 2504
imp 2505 89
imp 108 2209
imp 2506 2507
all 2508
spec 125 17 816
spec 2509 2151 2510
spec 2502 5 2511
+ 17 364
= 2513 2151
spec 2488 364 816
+ 1 112
= 113 2516
spec 15 17 816
spec 2517 364 2518
mp 2514 2515 2519
intro 2520
mp 2490 2512 2521
mp 2486 2522 816
mp 117 2482 2523
* 837 5
s 2525
= 1928 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 512
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
= 169 751
imp 2540 89
all 2541
imp 2542 89
* 168 756
s 2544
= 7 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 5
= 763 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
imp 2558 325
imp 2543 2559
all 2560
all 2561
imp 2562 89
imp 2539 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
spec 2569 1 816
imp 1608 2384
imp 2185 2573
all 2574
all 2575
imp 2576 89
imp 2370 2577
imp 2578 89
spec 2350 17 816
mp 2370 816 816
= 665 690
imp 2582 89
all 2583
imp 2584 89
= 7 1301
imp 2586 89
all 2587
imp 2588 89
+ 1306 5
= 364 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
= 127 2590
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2589 2602
imp 2603 89
imp 2597 2604
imp 2585 2605
= 364 692
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 689 2611
imp 2612 89
imp 2455 2613
imp 2543 2614
all 2615
spec 2616 5 816
spec 2606 1 2617
mp 2185 2618 816
* 283 751
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 756 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 2597
imp 2585 2635
imp 2558 2455
imp 2543 2637
all 2638
spec 2639 5 816
spec 2636 1 2640
mp 2185 2641 816
mp 1608 2642 816
mp 2377 2619 2643
intro 2644
intro 2645
gen 2646
gen 2647
mp 2576 2581 2648
intro 2649
mp 2579 2580 2650
intro 2651
mp 2352 2572 2652
intro 2653
intro 2654
mp 2388 816 816
intro 2656
intro 2657
mp 2390 816 2658
intro 2659
dne 2660
mp 2388 2655 2661
intro 2662
intro 2581
intro 2664
mp 2390 816 2665
intro 2666
dne 2667
mp 2370 2663 2668
intro 2669
mp 2391 2670 816
mp 2571 816 2671
intro 2672
gen 2673
mp 2393 2524 2674
intro 2675
dne 2676
mp 2355 816 2677
intro 2678
gen 2679
mp 2204 2322 2680
intro 2681
dne 2682
intro 2683
mp 2156 816 816
intro 2685
intro 2686
mp 2158 816 2687
intro 2688
dne 2689
mp 2156 2684 2690
intro 2691
mp 2150 816 816
intro 2693
intro 2694
mp 2158 816 2695
intro 2696
dne 2697
mp 2150 2692 2698
intro 2699
mp 2159 816 816
intro 2701
intro 2702
mp 2161 816 2703
intro 2704
dne 2705
mp 2159 2700 2706
intro 2707
mp 229 816 816
intro 2709
intro 2710
mp 2161 816 2711
intro 2712
dne 2713
mp 229 2708 2714
intro 2715
mp 2162 2716 816
mp 2198 816 2717
intro 2718
gen 2719
mp 2164 2181 2720
intro 2721
dne 2722
gen 2723
gen 2724
gen 2725
gen 2726
mp 716 2147 2727
intro 2728
= 169 127
imp 2730 89
all 2731
imp 2732 89
imp 699 2384
imp 2733 2734
all 2735
all 2736
imp 2737 89
all 2738
imp 2739 89
imp 264 2740
all 2741
= 25 17
imp 2743 89
all 2744
imp 2745 89
spec 2741 5 816
spec 92 5 816
mp 2746 2747 2748
intro 2749
= 169 561
imp 2751 89
all 2752
imp 2753 89
imp 2754 2734
all 2755
all 2756
imp 2757 89
all 2758
imp 2759 89
imp 423 2760
imp 2741 2761
all 2762
= 2 17
imp 2764 89
all 2765
imp 2766 89
= 169 0
imp 2768 89
all 2769
imp 2770 89
imp 2771 651
all 2772
all 2773
imp 2774 89
all 2775
imp 2776 89
imp 2767 2777
ind 2741
= 0 318
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 307 2784
imp 2785 89
imp 973 2786
imp 2771 2787
all 2788
all 2789
spec 2775 0 816
= 169 17
imp 2792 89
all 2793
imp 2794 89
spec 181 5 816
= 665 0
imp 2797 89
all 2798
imp 2799 89
= 665 5
imp 2801 89
all 2802
imp 2803 89
imp 97 2804
imp 2800 2805
= 562 17
imp 2807 89
all 2808
imp 2809 89
imp 108 1666
imp 2810 2811
all 2812
spec 125 6 816
spec 2813 0 2814
spec 2806 5 2815
mp 2771 2816 816
spec 97 5 816
mp 2767 2817 2818
mp 2795 2796 2819
intro 2820
dne 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 2790 2791 2826
intro 2827
intro 2828
mp 2778 2779 2829
mp 264 816 816
= 169 563
imp 2832 89
all 2833
imp 2834 89
imp 1608 535
imp 2835 2836
all 2837
all 2838
imp 2839 89
all 2840
imp 2841 89
= 519 2590
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2589 2847
imp 2848 89
imp 2849 89
all 2850
imp 699 89
all 2852
imp 2853 89
= 751 318
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 307 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
all 2864
spec 335 364 816
spec 2865 127 2866
spec 2854 5 2867
= 169 820
imp 2869 89
all 2870
imp 2871 89
imp 2251 2462
imp 2872 2873
all 2874
all 2875
imp 2876 89
all 2877
imp 2878 89
= 5 1397
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 1395 2884
imp 2885 89
imp 2613 2462
imp 683 2887
all 2888
all 2889
imp 2890 89
imp 2886 2891
imp 2892 89
imp 2893 89
all 2894
= 216 364
imp 2896 89
all 2897
imp 2898 89
= 59 512
imp 2900 89
all 2901
imp 2902 89
imp 2213 2903
imp 229 2904
all 2905
= 5 1459
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1457 2911
imp 2912 89
= 512 1601
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 1599 2918
imp 2919 89
= 112 1601
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 1599 2925
imp 2926 89
imp 2920 2927
imp 2185 2928
all 2929
all 2930
imp 2931 89
imp 2913 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2213 2937
imp 2906 2938
imp 2899 2939
= 216 512
imp 2941 89
all 2942
imp 2943 89
= 59 519
imp 2945 89
all 2946
imp 2947 89
imp 264 2948
imp 229 2949
all 2950
= 5 1352
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 1350 2956
imp 2957 89
= 519 2244
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2242 2963
imp 2964 89
= 112 2244
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2242 2970
imp 2971 89
imp 2965 2972
imp 511 2973
all 2974
all 2975
imp 2976 89
imp 2958 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2400 2982
imp 2951 2983
imp 2944 2984
all 2985
= 690 521
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 518 2991
imp 2992 89
imp 2993 535
imp 511 2994
all 2995
all 2996
imp 2997 89
imp 507 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 264 3003
imp 500 3004
imp 493 3005
all 3006
all 3007
spec 551 5 816
spec 3008 112 3009
spec 2986 17 3010
spec 2940 1 3011
mp 359 3012 816
= 8 519
imp 3014 89
all 3015
imp 3016 89
imp 3017 2903
imp 229 3018
spec 3019 1 816
mp 229 3020 816
= 128 512
imp 3022 89
all 3023
imp 3024 89
= 25 364
imp 3026 89
all 3027
imp 3028 89
imp 2209 108
imp 3029 3030
spec 125 1 816
spec 124 112 3032
spec 3031 364 3033
mp 363 3034 816
mp 3025 3035 816
mp 2400 3021 3036
intro 3037
intro 3038
gen 3039
mp 371 3013 3040
= 2232 127
imp 3042 89
all 3043
imp 3044 89
= 25 690
imp 3046 89
all 3047
imp 3048 89
imp 2267 108
imp 3049 3050
spec 124 512 3032
spec 3051 112 3052
imp 1574 1734
= 8 751
imp 3055 89
all 3056
imp 3057 89
imp 1608 3058
all 3059
= 756 318
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 307 3065
imp 3066 89
= 8 756
imp 3068 89
all 3069
imp 3070 89
imp 3067 3071
all 3072
all 3073
spec 556 512 816
spec 3074 364 3075
spec 3060 17 3076
spec 3054 1 3077
mp 2849 3078 816
mp 3017 3053 3079
mp 3045 3080 816
mp 363 3041 3081
= 169 837
imp 3083 89
all 3084
imp 3085 89
imp 2558 2927
imp 3086 3087
all 3088
all 3089
imp 3090 89
all 3091
imp 3092 89
spec 3091 1 816
= 5 364
imp 3095 89
= 665 519
imp 3097 89
all 3098
imp 3099 89
* 283 690
s 3101
= 7 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 5
= 512 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
= 127 3108
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3106 3120
imp 3121 89
imp 3115 3122
imp 3100 3123
= 364 2244
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 2242 3129
imp 3130 89
imp 2965 3131
imp 2342 3132
all 3133
spec 3134 5 816
spec 3124 1 3135
mp 683 3136 816
* 283 756
s 3138
= 7 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 5
= 763 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 3115
imp 3100 3153
* 168 763
s 3155
= 7 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 5
= 852 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 2965
imp 2342 3170
all 3171
spec 3172 5 816
spec 3154 1 3173
mp 683 3174 816
mp 2251 3175 816
mp 2613 3137 3176
intro 3177
= 25 512
imp 3179 89
all 3180
imp 3181 89
= 17 1
imp 3183 89
imp 3184 2804
imp 121 3185
spec 210 5 816
spec 3186 364 3187
= 665 6
imp 3189 89
all 3190
imp 3191 89
imp 3192 121
spec 252 5 816
spec 3193 364 3194
mp 2872 3195 816
mp 3182 3188 3196
mp 3096 3197 816
mp 683 3178 3198
mp 2462 816 3199
intro 3200
* 6 690
s 3202
= 169 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 17
= 127 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
= 1 17
refl 5
law 3218
subst 3217 5 364 816 3219
* 820 751
s 3221
= 7 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 5
= 756 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
* 837 690
s 3236
= 7 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 5
= 127 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
= 562 3222
imp 3251 89
all 3252
imp 3253 89
+ 3227 127
= 756 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
* 837 756
s 3263
= 2323 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 364
= 763 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
= 7 3264
imp 3278 89
all 3279
imp 3280 89
+ 3269 5
= 763 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
= 127 1
imp 3289 3290
imp 3277 3291
* 906 763
s 3293
= 169 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 17
= 852 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
= 7 3294
imp 3308 89
all 3309
imp 3310 89
+ 3299 5
= 852 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3311 3317
imp 3318 89
imp 3319 104
imp 3307 3320
all 3321
* 283 852
s 3323
= 169 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 17
= 921 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
= 7 3324
imp 3338 89
all 3339
imp 3340 89
+ 3329 5
= 921 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 104
imp 3337 3350
all 3351
all 3352
= 1076 462
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 460 3358
imp 3359 89
= 1076 617
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 616 3365
imp 3366 89
imp 3367 104
imp 3360 3368
all 3369
all 3370
all 3371
spec 630 751 816
spec 3372 690 3373
spec 3353 364 3374
spec 3322 112 3375
spec 3292 1 3376
mp 3262 3377 816
mp 3235 3378 816
subst 3250 112 1 3379 816
intro 3380
* 6 756
s 3382
= 169 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 17
= 763 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
= 1 512
refl 364
law 3398
subst 3397 364 5 3220 3399
subst 3396 5 364 3400 816
mp 3235 3381 3401
subst 3216 364 5 3220 3402
mp 2462 816 3403
intro 3404
mp 3096 3201 3405
intro 3406
dne 3407
intro 3408
intro 3409
gen 3410
gen 3411
mp 2876 3094 3412
intro 3413
intro 3414
mp 2890 816 816
intro 3416
intro 3417
mp 2892 816 3418
intro 3419
dne 3420
mp 2890 3415 3421
intro 3422
mp 2886 816 816
intro 3424
intro 3425
mp 2892 816 3426
intro 3427
dne 3428
mp 2886 3423 3429
intro 3430
mp 2893 3431 816
mp 3093 816 3432
intro 3433
gen 3434
mp 2895 3082 3435
intro 3436
dne 3437
mp 2879 816 3438
intro 3439
gen 3440
mp 2851 2868 3441
intro 3442
dne 3443
mp 2842 816 3444
intro 3445
gen 3446
mp 2739 2831 3447
intro 3448
dne 3449
intro 3450
= 25 168
imp 3452 89
all 3453
imp 3454 89
imp 186 108
imp 3455 3456
spec 124 193 3032
spec 3457 17 3458
spec 102 1 816
mp 102 3459 3460
mp 423 3461 816
mp 264 3451 3462
intro 3463
intro 3464
gen 3465
mp 2763 2830 3466
mp 2742 2750 3467
intro 3468
intro 3469
intro 3470
gen 3471
gen 3472
gen 3473
gen 3474
mp 664 2729 3475
intro 3476
+ 470 5
= 3478 364
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 616 3483
imp 3484 89
+ 470 17
= 3486 364
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 460 3491
imp 3492 89
* 1391 1
+ 3494 112
= 3495 512
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 1517 3500
imp 3501 89
+ 3494 5
= 3503 512
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 1578 3508
imp 3509 89
imp 3510 3183
imp 3502 3511
* 1453 1
+ 3513 17
= 3514 519
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 1457 3519
imp 3520 89
= 7 1453
imp 3522 89
all 3523
imp 3524 89
+ 3513 5
= 3526 519
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 104
imp 3521 3534
all 3535
= 587 690
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 586 3541
imp 3542 89
= 289 690
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 287 3548
imp 3549 89
imp 3550 104
imp 3543 3551
all 3552
all 3553
spec 606 127 816
spec 3554 302 3555
spec 3536 5 3556
spec 3512 1 3557
imp 1586 3510
* 514 1
+ 3560 5
= 3561 519
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 518 3566
imp 3567 89
imp 528 3568
all 3569
= 690 318
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 307 3575
imp 3576 89
= 309 690
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 307 3582
imp 3583 89
imp 3577 3584
all 3585
all 3586
spec 611 127 816
spec 3587 112 3588
spec 3570 17 3589
spec 3559 5 3590
mp 469 3591 816
mp 3493 3558 3592
spec 3559 1 3590
mp 624 3594 816
mp 3485 3593 3595
intro 3596
intro 3597
gen 3598
gen 3599
gen 3600
gen 3601
gen 3602
mp 631 3477 3603
intro 3604
mp 307 816 816
intro 3606
intro 3607
mp 324 816 3608
intro 3609
dne 3610
mp 307 816 3611
mp 322 816 816
intro 3613
intro 3614
mp 324 816 3615
intro 3616
dne 3617
spec 3488 1 816
* 428 5
+ 3620 17
= 3621 1
= 1 364
refl 127
law 3624
subst 3623 127 318 816 3625
= 3621 42
= 470 461
spec 66 303 816
spec 3628 1 3629
refl 309
law 3631
subst 3627 308 317 3630 3632
subst 3622 318 127 3626 3633
mp 310 3619 3634
intro 3635
mp 3490 816 3636
intro 3637
gen 3638
mp 321 3618 3639
intro 3640
dne 3641
mp 313 3612 3642
intro 3643
intro 3644
gen 3645
gen 3646
gen 3647
gen 3648
mp 612 3605 3649
intro 3650
imp 573 89
all 3652
= 112 17
+ 568 17
= 569 3655
+ 1 127
= 3657 2516
= 127 112
imp 3658 3659
+ 1 364
= 3661 13
= 364 5
imp 3662 3663
all 3664
spec 46 112 816
spec 3665 17 3666
spec 3660 568 3667
* 563 17
+ 3669 127
= 3670 1
= 512 1
* 563 1
+ 3673 112
+ 3669 112
= 3674 3675
imp 264 3183
imp 121 3677
spec 214 5 816
spec 3678 1 3679
= 665 563
imp 3681 89
all 3682
imp 3683 89
= 562 820
imp 3685 89
all 3686
imp 3687 89
+ 732 112
= 3689 512
+ 3673 127
= 3691 512
imp 3692 204
imp 3690 3693
imp 3688 3694
= 2323 837
imp 3696 89
all 3697
imp 3698 89
+ 2324 127
= 3700 519
* 820 1
+ 3702 364
= 3703 519
imp 3704 204
imp 3701 3705
imp 3699 3706
all 3707
= 1928 906
imp 3709 89
all 3710
imp 3711 89
+ 2525 364
= 3713 690
* 837 1
+ 3715 17
= 3716 690
imp 3717 204
imp 3714 3718
imp 3712 3719
all 3720
all 3721
= 562 956
imp 3723 89
all 3724
imp 3725 89
* 906 5
+ 3727 112
= 3728 751
* 906 1
+ 3730 17
= 3731 751
imp 3732 204
imp 3729 3733
imp 3726 3734
all 3735
all 3736
all 3737
= 569 756
= 572 756
imp 3740 204
imp 3739 3741
imp 567 3742
all 3743
all 3744
all 3745
all 3746
spec 581 364 816
spec 3747 127 3748
spec 3738 17 3749
spec 3722 112 3750
spec 3708 1 3751
spec 3695 5 3752
mp 3684 3753 816
mp 573 3754 816
mp 570 3755 816
mp 108 3680 3756
= 2323 820
imp 3758 89
all 3759
imp 3760 89
= 3670 512
= 3674 512
imp 3763 264
imp 3762 3764
imp 3761 3765
= 1928 837
imp 3767 89
all 3768
imp 3769 89
+ 2324 364
= 3771 519
+ 3702 127
= 3773 519
imp 3774 204
imp 3772 3775
imp 3770 3776
all 3777
= 1912 906
imp 3779 89
all 3780
imp 3781 89
+ 2525 512
= 3783 690
imp 3784 3718
imp 3782 3785
all 3786
all 3787
spec 3738 112 3749
spec 3788 17 3789
spec 3778 5 3790
spec 3766 1 3791
mp 567 3792 816
mp 570 3793 816
mp 573 3794 816
mp 204 3757 3795
subst 3217 5 1 3796 3219
subst 1785 1 5 3797 1787
refl 3655
law 3799
subst 3676 5 1 3798 3800
= 1 3689
refl 572
law 3803
subst 3802 572 364 816 3804
subst 3672 572 3655 3801 3805
subst 3671 364 3655 3806 816
mp 3656 3668 3807
mp 3654 816 3808
intro 3809
gen 3810
mp 3653 816 3811
intro 3812
dne 3813
mp 37 816 3814
intro 3815
gen 3816
mp 590 816 3817
intro 3818
dne 3819
intro 3820
mp 598 816 816
intro 3822
intro 3823
mp 600 816 3824
intro 3825
dne 3826
mp 598 3821 3827
intro 3828
mp 287 816 816
intro 3830
intro 3831
mp 600 816 3832
intro 3833
dne 3834
mp 287 3829 3835
intro 3836
mp 601 3837 816
intro 3838
mp 591 816 816
intro 3840
intro 3841
mp 593 816 3842
intro 3843
dne 3844
mp 591 3839 3845
intro 3846
mp 586 816 816
intro 3848
intro 3849
mp 593 816 3850
intro 3851
dne 3852
mp 586 3847 3853
intro 3854
mp 594 3855 816
intro 3856
intro 3857
gen 3858
gen 3859
gen 3860
gen 3861
mp 607 3651 3862
intro 3863
s 3670
+ 3865 1
= 3866 3670
imp 3867 89
all 3868
imp 3869 89
spec 181 569 816
+ 3689 1
= 3872 3670
imp 3873 89
all 3874
imp 3875 89
= 3866 3689
imp 3877 89
all 3878
imp 3879 89
* 820 112
+ 3881 364
s 3882
+ 3883 1
* 820 17
+ 3885 127
= 3884 3886
imp 3887 89
all 3888
imp 3889 89
+ 3886 1
= 3891 5
imp 3892 89
all 3893
imp 3894 89
= 3884 5
imp 3896 89
all 3897
imp 3898 89
imp 3895 3899
imp 3890 3900
* 837 127
+ 3902 512
s 3903
+ 3904 1
= 3905 17
imp 3906 89
all 3907
imp 3908 89
= 3905 5
imp 3910 89
all 3911
imp 3912 89
imp 108 3913
imp 3909 3914
all 3915
s 569
spec 125 3917 816
spec 3916 572 3918
spec 3901 569 3919
+ 3669 563
+ 3921 1
= 3922 3689
imp 3923 89
all 3924
imp 3925 89
= 3866 3921
imp 3927 89
all 3928
imp 3929 89
+ 3881 820
= 3884 3931
imp 3932 89
all 3933
imp 3934 89
+ 3931 1
= 3936 5
imp 3937 89
all 3938
imp 3939 89
imp 3940 3899
imp 3935 3941
+ 568 561
spec 3916 3943 3918
spec 3942 572 3944
+ 3669 561
+ 3946 1
= 3947 3921
imp 3948 89
all 3949
imp 3950 89
= 3866 3946
imp 3952 89
all 3953
imp 3954 89
+ 3881 563
= 3884 3956
imp 3957 89
all 3958
imp 3959 89
+ 3956 1
= 3961 5
imp 3962 89
all 3963
imp 3964 89
imp 3965 3899
imp 3960 3966
+ 568 283
spec 3916 3968 3918
spec 3967 3943 3969
= 3917 3968
= 3865 1
imp 3972 3899
spec 110 3917 816
spec 3973 3968 3974
= 1 3946
addS 568 112
law 3977
refl 3968
law 3979
subst 3976 3968 3917 3978 3980
mp 3971 3975 3981
mp 3955 3970 3982
+ 3669 1
= 3984 3669
imp 3985 89
all 3986
imp 3987 89
+ 3881 1
= 3989 3881
imp 3990 89
all 3991
imp 3992 89
= 2323 5
imp 3994 89
all 3995
imp 3996 89
+ 3881 5
= 3961 3998
imp 3999 89
all 4000
imp 4001 89
imp 3997 4002
imp 3993 4003
+ 3902 1
= 4005 3902
imp 4006 89
all 4007
imp 4008 89
+ 3902 17
+ 4010 1
+ 3902 5
= 4011 4012
imp 4013 89
all 4014
imp 4015 89
imp 108 4016
imp 4009 4017
all 4018
* 906 364
+ 4020 1
= 4021 112
imp 4022 89
all 4023
imp 4024 89
+ 4020 17
+ 4026 1
= 4027 135
imp 4028 89
all 4029
imp 4030 89
imp 108 4031
imp 4025 4032
all 4033
all 4034
spec 144 568 816
spec 4035 568 4036
spec 4019 283 4037
spec 4004 561 4038
spec 92 568 816
mp 3988 4039 4040
mp 567 4041 816
mp 3951 3983 4042
mp 3930 3945 4043
+ 732 1
= 4045 3689
imp 4046 89
all 4047
imp 4048 89
= 3922 732
imp 4050 89
all 4051
imp 4052 89
= 3936 3885
imp 4054 89
all 4055
imp 4056 89
+ 3885 1
= 4058 5
imp 4059 89
all 4060
imp 4061 89
imp 4062 3940
imp 4057 4063
+ 3902 837
+ 4065 1
= 4066 17
imp 4067 89
all 4068
imp 4069 89
= 4066 5
imp 4071 89
all 4072
imp 4073 89
imp 108 4074
imp 4070 4075
all 4076
spec 125 3943 816
spec 4077 571 4078
spec 4064 572 4079
* 563 168
+ 4081 1
= 4082 732
imp 4083 89
all 4084
imp 4085 89
= 3922 4081
imp 4087 89
all 4088
imp 4089 89
* 820 283
= 3936 4091
imp 4092 89
all 4093
imp 4094 89
+ 4091 1
= 4096 5
imp 4097 89
all 4098
imp 4099 89
imp 4100 3940
imp 4095 4101
* 561 6
spec 4077 4103 4078
spec 4102 571 4104
= 3943 4103
= 3921 1
imp 4107 3940
spec 110 3943 816
spec 4108 4103 4109
= 1 4081
mulS 561 5
law 4112
refl 4103
law 4114
subst 4111 4103 3943 4113 4115
mp 4106 4110 4116
mp 4090 4105 4117
= 2323 563
imp 4119 89
all 4120
imp 4121 89
= 1928 820
imp 4123 89
all 4124
imp 4125 89
= 4096 2324
imp 4127 89
all 4128
imp 4129 89
imp 2804 4130
imp 4126 4131
= 1912 837
imp 4133 89
all 4134
imp 4135 89
* 837 17
+ 4137 1
= 4138 2525
imp 4139 89
all 4140
imp 4141 89
imp 108 4142
imp 4136 4143
all 4144
= 1789 112
imp 4146 89
all 4147
imp 4148 89
+ 1913 1
= 4150 148
imp 4151 89
all 4152
imp 4153 89
imp 108 4154
imp 4149 4155
all 4156
all 4157
spec 157 561 816
spec 4158 561 4159
spec 4145 6 4160
spec 4132 1 4161
spec 92 561 816
mp 4122 4162 4163
mp 186 4164 816
mp 4086 4118 4165
mp 4053 4080 4166
= 572 572
spec 4047 17 816
mp 4168 4169 3804
intro 4170
mp 4049 4167 4171
mp 3926 4044 4172
mp 3880 3920 4173
= 572 569
= 3689 1
imp 4176 3895
spec 110 572 816
spec 4177 569 4178
= 1 3670
refl 569
law 4181
subst 4180 569 364 816 4182
subst 4176 364 569 4183 816
mp 4175 4179 4184
mp 3876 4174 4185
mp 3870 3871 4186
intro 4187
imp 204 89
spec 559 1 816
spec 558 5 4190
mp 4189 4191 816
mp 186 4188 4192
intro 4193
dne 4194
intro 4195
intro 4196
intro 4197
gen 4198
gen 4199
gen 4200
gen 4201
gen 4202
gen 4203
mp 582 3864 4204
intro 4205
imp 1785 89
spec 209 5 1735
imp 272 264
spec 206 5 816
spec 4209 1 4210
mp 200 4211 816
mp 204 4208 4212
imp 3183 121
spec 110 5 816
spec 4214 1 4215
subst 1785 1 5 816 1787
mp 104 4216 4217
mp 108 816 4218
intro 4219
mp 4207 4213 4220
intro 4221
gen 4222
gen 4223
mp 560 4206 4224
intro 4225
+ 5 317
= 4227 127
spec 3027 317 816
* 5 428
+ 17 4230
= 4231 1
= 25 42
spec 15 5 816
spec 4233 317 4234
subst 4232 318 127 3626 4235
mp 4228 4229 4236
intro 4237
mp 3029 816 4238
intro 4239
gen 4240
mp 321 3618 4241
intro 4242
dne 4243
intro 4244
gen 4245
gen 4246
gen 4247
gen 4248
mp 557 4226 4249
intro 4250
= 7 127
imp 4252 89
all 4253
imp 4254 89
* 6 364
s 4256
* 4257 1
* 1391 17
s 4259
= 4258 4260
imp 4261 89
all 4262
imp 4263 89
imp 4255 4264
all 4265
imp 4266 89
all 4267
imp 204 368
imp 229 4269
all 4270
* 6 512
s 4272
* 4273 1
* 1301 17
s 4275
= 4274 4276
imp 4277 89
all 4278
imp 4279 89
imp 423 4280
all 4281
imp 4282 89
all 4283
imp 4284 89
imp 4271 4285
imp 359 4286
spec 442 17 816
spec 4287 5 4288
mp 493 4289 816
mp 500 4290 816
= 5 1518
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 1517 4296
imp 4297 89
imp 699 2462
imp 683 4299
all 4300
all 4301
imp 4302 89
imp 4298 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
s 3620
* 427 364
+ 4310 17
* 4309 4311
+ 364 4312
= 4313 462
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 460 4318
imp 4319 89
* 1453 112
s 4321
* 1452 519
+ 4323 127
* 4322 4324
+ 519 4325
= 4326 521
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 518 4331
imp 4332 89
imp 528 4333
imp 511 4334
all 4335
all 4336
imp 4337 89
imp 4320 4338
imp 4339 89
s 308
* 302 127
+ 4342 5
* 4341 4343
+ 127 4344
spec 4306 4345 816
= 25 427
imp 4347 89
all 4348
imp 4349 89
imp 121 3192
spec 175 5 816
spec 4351 302 4352
= 128 427
imp 4354 89
all 4355
imp 4356 89
= 25 127
imp 4358 89
all 4359
imp 4360 89
= 113 364
imp 4362 89
all 4363
imp 4364 89
imp 2209 121
imp 4365 4366
= 128 17
imp 4368 89
all 4369
imp 4370 89
imp 108 635
imp 4371 4372
all 4373
spec 125 5 816
spec 4374 112 4375
spec 4367 302 4376
mp 4361 4377 816
+ 1255 1
= 4379 427
imp 4380 89
all 4381
imp 4382 89
= 128 1255
imp 4384 89
all 4385
imp 4386 89
* 51 364
= 2205 4388
imp 4389 89
all 4390
imp 4391 89
+ 4388 1
= 4393 5
imp 4394 89
all 4395
imp 4396 89
imp 4397 2209
imp 4392 4398
= 2217 17
imp 4400 89
all 4401
imp 4402 89
imp 108 2221
imp 4403 4404
all 4405
spec 125 112 816
spec 4406 1232 4407
spec 4399 302 4408
= 112 1232
imp 3290 2209
spec 110 112 816
spec 4411 1232 4412
= 1 1255
spec 56 112 816
refl 1232
law 4416
subst 4414 1232 112 4415 4417
mp 4410 4413 4418
mp 4387 4409 4419
= 128 127
imp 4421 89
all 4422
imp 4423 89
= 216 283
imp 4425 89
all 4426
imp 4427 89
= 216 561
imp 4429 89
all 4430
imp 4431 89
= 4393 568
imp 4433 89
all 4434
imp 4435 89
imp 2209 4436
imp 4432 4437
= 216 563
imp 4439 89
all 4440
imp 4441 89
+ 1270 1
= 4443 732
imp 4444 89
all 4445
imp 4446 89
imp 108 4447
imp 4442 4448
all 4449
= 4443 148
imp 4451 89
all 4452
imp 4453 89
imp 108 4454
imp 493 4455
all 4456
all 4457
spec 157 51 816
spec 4458 168 4459
spec 4450 112 4460
spec 4438 112 4461
spec 220 17 816
mp 4428 4462 4463
spec 92 112 816
mp 4424 4464 4465
mp 4383 4420 4466
mp 4357 4378 4467
mp 4350 4353 4468
mp 460 816 4469
* 1 4343
+ 4471 127
* 4472 303
+ 4473 5
= 4345 4474
spec 4315 4472 816
s 470
* 4477 4311
+ 364 4478
* 1 4311
+ 4480 364
* 4481 428
+ 4482 17
= 4479 4483
s 3494
* 1390 512
+ 4486 5
* 4485 4487
+ 512 4488
* 1 4487
+ 4490 512
* 4491 1391
+ 4492 5
= 4489 4493
all 4494
s 3513
* 1452 17
+ 4497 5
* 4496 4498
+ 17 4499
* 1 4498
+ 4501 17
* 4502 1453
+ 4503 5
= 4500 4504
all 4505
all 4506
spec 455 302 816
spec 4507 127 4508
spec 4495 5 4509
spec 4484 1 4510
mp 4475 4476 4511
intro 4512
mp 4317 4470 4513
intro 4514
mp 4320 816 4515
= 3560 4325
imp 4517 89
all 4518
imp 4519 89
* 1346 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
= 1824 1352
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 1350 4530
imp 4531 89
imp 4525 4532
imp 1359 4533
+ 4486 112
* 4260 4535
* 561 690
s 4537
= 169 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 17
= 751 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
* 4538 1
= 4552 5
imp 4553 89
all 4554
imp 4555 89
+ 751 5
= 4557 4544
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4542 4562
imp 4563 89
imp 4556 4564
imp 4551 4565
all 4566
= 169 2621
imp 4568 89
all 4569
imp 4570 89
+ 2626 17
= 756 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
* 2621 1
= 4580 5
imp 4581 89
all 4582
imp 4583 89
+ 756 5
= 4585 4572
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4571 4590
imp 4591 89
imp 4584 4592
imp 4579 4593
all 4594
all 4595
= 763 462
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 460 4601
imp 4602 89
+ 763 5
= 4604 462
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 460 4609
imp 4610 89
imp 474 4611
imp 4603 4612
all 4613
all 4614
all 4615
spec 488 512 816
spec 4616 364 4617
spec 4596 5 4618
spec 4567 1 4619
spec 4534 4536 4620
mp 528 4621 816
= 3560 4322
imp 4623 89
all 4624
imp 4625 89
* 820 519
s 4627
* 4628 127
s 4629
= 4521 4630
imp 4631 89
all 4632
imp 4633 89
* 4630 5
= 4521 4635
imp 4636 89
all 4637
imp 4638 89
imp 4634 4639
= 4552 17
imp 4641 89
all 4642
imp 4643 89
= 4552 69
imp 4645 89
all 4646
imp 4647 89
imp 4644 4648
all 4649
spec 249 4257 816
spec 4650 4260 4651
spec 4640 4535 4652
* 6 519
s 4654
* 4655 1
= 4656 4630
imp 4657 89
all 4658
imp 4659 89
imp 750 4660
spec 4661 5 816
mp 511 4662 816
mp 4626 4653 4663
mp 4520 4622 4664
intro 4665
intro 4666
gen 4667
gen 4668
mp 4337 4516 4669
intro 4670
mp 4340 4346 4671
intro 4672
mp 4308 816 4673
intro 4674
gen 4675
mp 4268 4291 4676
intro 4677
dne 4678
intro 4679
intro 4680
intro 4681
gen 4682
gen 4683
gen 4684
gen 4685
mp 552 4251 4686
intro 4687
mp 460 816 816
intro 4689
intro 4690
mp 468 816 4691
intro 4692
dne 4693
mp 460 816 4694
mp 466 816 816
intro 4696
intro 4697
mp 468 816 4698
intro 4699
dne 4700
+ 512 17
= 4702 1518
imp 4703 89
all 4704
imp 4705 89
= 3494 17
imp 4707 89
all 4708
+ 519 112
+ 1458 127
= 4710 4711
imp 4712 89
all 4713
imp 4714 89
* 8 1391
+ 4716 112
= 4702 4717
spec 4713 8 816
* 18 1453
+ 4720 127
= 2516 4721
* 5 1391
+ 4723 112
refl 512
law 4725
subst 1294 512 4724 816 4726
* 17 1453
+ 4728 127
+ 4729 1
= 4730 4721
= 1 112
* 1453 5
= 1 4733
refl 3494
law 4735
subst 4734 3494 17 816 4736
refl 17
law 4738
subst 4732 17 3494 4737 4739
+ 4729 4733
= 4741 1
* 127 364
* 1 4743
* 1 364
* 5 4743
* 5 364
+ 4747 112
+ 4746 4748
+ 5 4749
+ 4745 4750
+ 4744 4751
+ 1 4752
= 1 4721
= 4721 1
+ 4746 4747
+ 5 4756
+ 4745 4757
+ 4744 4758
+ 1 4759
+ 4760 112
* 364 512
* 5 4762
* 5 512
* 17 4762
* 17 512
+ 4765 4766
+ 17 4767
+ 4764 4768
+ 4763 4769
+ 5 4770
+ 4771 127
= 4772 1
+ 4759 112
+ 1 4774
+ 4770 127
+ 5 4776
= 4777 8
= 4776 1
+ 4758 112
+ 4744 4780
+ 4769 127
+ 4763 4782
+ 4763 1
= 4783 4784
= 4782 1
+ 4757 112
+ 4745 4787
+ 4768 127
+ 4764 4789
+ 4764 1
= 4790 4791
= 4789 1
+ 4756 112
+ 5 4794
+ 4767 127
+ 17 4796
= 4797 25
+ 4767 1
+ 4766 1
+ 4765 4800
= 4799 4801
* 512 519
* 112 4803
+ 4804 5
+ 4805 1
+ 4804 8
= 4806 4807
all 4808
spec 23 4746 816
spec 4809 4747 4810
spec 4802 112 4811
refl 4795
law 4813
subst 4798 4794 4749 4812 4814
+ 4768 1
+ 17 4799
= 4816 4817
+ 112 8
= 159 4819
all 4820
spec 23 5 816
spec 4821 4756 4822
spec 4818 112 4823
subst 4793 4795 4750 4815 4824
refl 4788
law 4826
subst 4792 4787 4750 4825 4827
+ 4769 1
+ 4764 4816
= 4829 4830
* 17 519
+ 4832 5
+ 4833 1
+ 4832 8
= 4834 4835
all 4836
spec 23 4745 816
spec 4837 4757 4838
spec 4831 112 4839
subst 4786 4788 4751 4828 4840
refl 4781
law 4842
subst 4785 4780 4751 4841 4843
+ 4770 1
+ 4763 4829
= 4845 4846
* 17 4803
+ 4848 5
+ 4849 1
+ 4848 8
= 4850 4851
all 4852
spec 23 4744 816
spec 4853 4758 4854
spec 4847 112 4855
subst 4779 4781 4752 4844 4856
refl 4775
law 4858
subst 4778 4774 4752 4857 4859
+ 4771 1
+ 5 4845
= 4861 4862
spec 23 1 816
spec 22 4759 4864
spec 4863 112 4865
subst 4773 4775 4753 4860 4866
= 4721 3657
= 4720 1
+ 4743 364
+ 51 4870
* 13 4871
+ 5 17
+ 4762 512
+ 51 4874
* 4873 4875
= 4876 1
+ 4744 4745
+ 1 4878
+ 4879 4757
+ 4763 4764
+ 5 4881
+ 4882 4768
= 4883 1
+ 4878 4757
+ 1 4885
+ 4881 4768
+ 5 4887
= 4888 8
+ 4881 1
+ 4763 4791
= 4890 4891
spec 4853 4745 4854
spec 4892 4757 4893
refl 4886
law 4895
subst 4889 4885 4759 4894 4896
+ 4882 1
+ 5 4890
= 4898 4899
spec 22 4878 4864
spec 4900 4757 4901
subst 4884 4886 4760 4897 4902
* 1 4871
* 5 4871
+ 4904 4905
* 5 4875
* 17 4875
+ 4907 4908
= 4909 1
+ 4879 4905
+ 4882 4908
= 4912 4898
= 4908 1
* 5 51
* 5 4870
+ 4915 4916
* 17 51
* 17 4874
+ 4918 4919
= 4920 1
+ 5 4916
+ 17 4919
= 4923 25
+ 4762 1
* 17 4925
+ 4765 70
= 4926 4927
* 112 8
+ 148 238
= 4929 4930
all 4931
spec 74 5 816
spec 4932 4743 4933
spec 4928 364 4934
refl 4922
law 4936
subst 4924 4916 4756 4935 4937
+ 1 4919
= 4920 4939
spec 53 5 816
refl 4917
law 4942
subst 4940 4915 5 4941 4943
subst 4921 4922 4757 4938 4944
* 17 216
+ 4918 70
= 4946 4947
spec 4932 51 4933
spec 4948 4870 4949
subst 4914 4917 4757 4945 4950
refl 4911
law 4952
subst 4913 4905 4757 4951 4953
+ 1 4908
= 4909 4955
= 4907 1
* 1 4870
+ 52 4958
* 5 4874
+ 4915 4960
= 4961 1
+ 1 4958
+ 5 4960
= 4964 8
* 5 4925
+ 4763 59
= 4966 4967
spec 74 1 816
spec 73 4743 4969
spec 4968 364 4970
refl 4963
law 4972
subst 4965 4958 4878 4971 4973
+ 1 4960
= 4961 4975
spec 53 1 816
refl 4959
law 4978
subst 4976 52 1 4977 4979
subst 4962 4963 4879 4974 4980
* 5 216
+ 4915 59
= 4982 4983
spec 73 51 4969
spec 4984 4870 4985
subst 4957 4959 4879 4981 4986
refl 4906
law 4988
subst 4956 4904 4879 4987 4989
subst 4910 4911 4880 4954 4990
* 4873 1
+ 59 70
= 4992 4993
spec 80 1 816
spec 79 5 4995
spec 4994 4871 4996
subst 4877 4906 4880 4991 4997
subst 4877 4880 4760 4903 4998
* 13 1391
* 4873 1453
= 5001 4992
= 1453 1
+ 4870 51
+ 4874 51
= 5005 1
+ 51 364
+ 4743 5007
+ 4762 216
+ 51 4925
= 5009 5010
+ 4803 8
+ 4803 1
+ 5 5013
= 5012 5014
all 5015
spec 34 4743 816
spec 5016 51 5017
spec 5011 364 5018
+ 364 51
+ 4743 5020
+ 512 51
+ 4762 5022
= 5023 4925
+ 1 512
= 2217 5025
spec 15 364 816
spec 5026 51 5027
refl 5021
law 5029
subst 5024 5020 5007 5028 5030
+ 4874 1
+ 4762 2217
= 5032 5033
+ 4803 5
+ 5035 1
= 5036 5012
all 5037
spec 23 4743 816
spec 5038 364 5039
spec 5034 51 5040
subst 5006 5021 5008 5031 5041
subst 5006 5008 4871 5019 5042
s 4870
= 1 5005
+ 4870 0
s 5046
+ 4874 0
s 5048
= 5049 193
add0 4870
law 5051
refl 5047
law 5053
subst 5050 5046 4870 5052 5054
addS 4870 0
law 5056
subst 5006 5047 5044 5055 5057
refl 5004
law 5059
subst 5045 5004 5044 5058 5060
= 1453 193
= 1452 1
+ 51 127
* 5064 364
* 5007 512
= 5066 1
+ 364 4743
spec 5026 4743 5027
+ 4388 4743
* 51 512
+ 5071 4762
+ 1 4762
= 5072 5073
spec 56 364 816
refl 5070
law 5076
subst 5074 4388 364 5075 5077
* 5007 1
* 364 1
+ 55 5080
= 5079 5081
+ 51 5
* 5083 1
+ 55 59
= 5084 5085
all 5086
spec 80 51 816
spec 5087 127 5088
spec 5082 364 5089
subst 5067 5070 5068 5078 5090
subst 5067 5068 4870 5069 5091
* 1 512
= 1452 5093
= 563 1
+ 127 51
= 2205 3661
spec 15 127 816
spec 5097 51 5098
= 1 5020
= 5020 1
+ 127 0
s 5102
+ 364 0
s 5104
= 5105 193
add0 127
law 5107
refl 5103
law 5109
subst 5106 5102 127 5108 5110
addS 127 0
law 5112
subst 5101 5103 561 5111 5113
refl 5096
law 5115
subst 5100 5096 561 5114 5116
subst 5095 5096 5064 5099 5117
refl 1390
law 5119
subst 5094 561 5064 5118 5120
subst 5063 5065 4870 5092 5121
refl 1391
law 5123
subst 5062 1390 4870 5122 5124
subst 5003 5044 5004 5061 5125
subst 5003 5004 4871 5043 5126
refl 5000
law 5128
subst 5002 1391 4871 5127 5129
= 4720 1458
spec 4233 1 4234
refl 4716
law 5133
subst 5131 8 13 5132 5134
subst 4869 5000 4872 5130 5135
subst 4869 4872 4760 4999 5136
refl 4717
law 5138
subst 4868 4716 4760 5137 5139
subst 4755 4761 4753 4867 5140
subst 4754 4717 4753 5141 5139
+ 4750 4879
+ 4766 127
+ 4765 5144
+ 17 5145
+ 5146 4882
= 5147 1
+ 4745 4749
+ 4744 5149
+ 1 5150
+ 5 5151
+ 4764 5145
+ 4763 5153
+ 5 5154
+ 17 5155
= 5156 1
+ 5 5150
+ 1 5158
+ 17 5154
+ 5 5160
= 5161 8
= 5160 1
+ 5 5149
+ 4744 5164
+ 17 5153
+ 4763 5166
= 5167 4784
+ 17 4791
+ 4764 25
= 5169 5170
+ 5 113
= 4819 5172
all 5173
spec 34 5 816
spec 5174 4745 5175
spec 5171 4749 5176
refl 5165
law 5178
subst 5168 5164 4751 5177 5179
+ 17 4784
+ 4763 25
= 5181 5182
spec 5174 4744 5175
spec 5183 5149 5184
subst 5163 5165 4752 5180 5185
refl 5159
law 5187
subst 5162 5158 4752 5186 5188
spec 5174 1 5175
spec 32 5150 5190
subst 5157 5159 4753 5189 5191
+ 4749 4879
+ 5 5193
+ 5145 4882
+ 17 5195
= 5196 25
= 5195 1
+ 4745 4748
+ 4744 5199
+ 1 5200
+ 4746 5201
+ 4764 5144
+ 4763 5203
+ 5 5204
+ 4765 5205
= 5206 1
+ 4746 5200
+ 1 5208
+ 4765 5204
+ 5 5210
= 5211 8
= 5210 1
+ 4746 5199
+ 4744 5214
+ 4765 5203
+ 4763 5216
= 5217 4784
+ 4765 4791
+ 4765 1
+ 4764 5220
= 5219 5221
+ 4804 1
+ 5 5223
= 4807 5224
all 5225
spec 34 4746 816
spec 5226 4745 5227
spec 5222 4748 5228
refl 5215
law 5230
subst 5218 5214 5149 5229 5231
+ 4765 4784
+ 4763 5220
= 5233 5234
spec 5226 4744 5227
spec 5235 5199 5236
subst 5213 5215 5150 5232 5237
refl 5209
law 5239
subst 5212 5208 5150 5238 5240
+ 4765 8
+ 5 5220
= 5242 5243
spec 5226 1 5227
spec 5244 5200 5245
subst 5207 5209 5151 5241 5246
+ 4748 4879
+ 4746 5248
+ 5144 4882
+ 4765 5250
= 5251 5220
= 5250 1
+ 4745 112
+ 4744 5254
+ 1 5255
+ 4747 5256
+ 4764 127
+ 4763 5258
+ 5 5259
+ 4766 5260
= 5261 1
+ 4747 5255
+ 1 5263
+ 4766 5259
+ 5 5265
= 5266 8
= 5265 1
+ 4747 5254
+ 4744 5269
+ 4766 5258
+ 4763 5271
= 5272 4784
+ 4766 4791
+ 4764 4800
= 5274 5275
* 112 519
+ 5277 8
+ 5277 1
+ 5 5279
= 5278 5280
all 5281
spec 34 4747 816
spec 5282 4745 5283
spec 5276 112 5284
refl 5270
law 5286
subst 5273 5269 5199 5285 5287
+ 4766 4784
+ 4763 4800
= 5289 5290
spec 5282 4744 5283
spec 5291 5254 5292
subst 5268 5270 5200 5288 5293
refl 5264
law 5295
subst 5267 5263 5200 5294 5296
+ 4766 8
+ 5 4800
= 5298 5299
spec 5282 1 5283
spec 5300 5255 5301
subst 5262 5264 5201 5297 5302
+ 112 4879
+ 4747 5304
+ 127 4882
+ 4766 5306
= 5307 4800
= 5306 1
+ 112 4878
+ 1 5310
+ 127 4881
+ 5 5312
= 5313 8
= 5312 1
+ 112 4745
+ 4744 5316
+ 127 4764
+ 4763 5318
= 5319 4784
= 128 3657
spec 15 112 816
spec 5321 4745 5322
refl 5317
law 5324
subst 5320 5316 5254 5323 5325
+ 127 4784
+ 4763 128
= 5327 5328
+ 364 8
+ 5 2205
= 5330 5331
all 5332
spec 34 112 816
spec 5333 4744 5334
spec 5329 4745 5335
subst 5315 5317 5255 5326 5336
refl 5311
law 5338
subst 5314 5310 5255 5337 5339
+ 127 8
+ 5 128
= 5341 5342
spec 5333 1 5334
spec 5343 4878 5344
subst 5309 5311 5256 5340 5345
refl 5305
law 5347
subst 5308 5304 5256 5346 5348
+ 5144 1
+ 4766 128
= 5350 5351
+ 5277 5
+ 5353 1
= 5354 5278
all 5355
spec 23 4747 816
spec 5356 112 5357
spec 5352 4879 5358
subst 5253 5305 5257 5349 5359
subst 5253 5257 5201 5303 5360
refl 5249
law 5362
subst 5252 5248 5201 5361 5363
+ 5145 1
+ 4765 5350
= 5365 5366
spec 4809 4748 4810
spec 5367 4879 5368
subst 5198 5249 5202 5364 5369
subst 5198 5202 5151 5247 5370
refl 5194
law 5372
subst 5197 5193 5151 5371 5373
+ 5146 1
+ 17 5365
= 5375 5376
spec 4821 4749 4822
spec 5377 4879 5378
subst 5148 5194 5152 5374 5379
subst 5148 5152 4753 5192 5380
+ 4750 3494
+ 5146 4733
= 5383 5375
= 4733 1
* 4871 1
* 4875 5
= 5387 1
* 4870 1
+ 55 5389
* 4874 5
+ 717 5391
= 5392 1
+ 1 5389
+ 5 5391
= 5395 8
= 5391 1
* 4743 1
+ 5398 5080
* 4762 5
* 512 5
+ 5400 5401
= 5402 1
+ 4744 5080
+ 4763 5401
= 5405 4784
* 512 1
= 5407 5093
spec 66 364 816
spec 5408 1 5409
refl 5404
law 5411
subst 5406 5080 4745 5410 5412
+ 1 5401
= 5402 5414
= 5400 1
* 127 4745
* 364 4764
= 5418 1
* 1 127
* 5420 364
* 4747 1
* 5 5080
= 5422 5423
spec 86 1 816
spec 85 127 5425
spec 5424 364 5426
* 127 1
* 5428 364
* 364 5
* 5430 512
= 5431 5093
= 5080 4745
spec 66 127 816
spec 5433 1 5434
refl 5429
law 5436
subst 5432 5428 5420 5435 5437
= 1 5431
* 5430 1
* 364 59
= 5440 5441
* 5401 1
* 512 59
= 5443 5444
all 5445
spec 86 127 816
spec 5446 1 5447
spec 5442 364 5448
subst 5439 5429 5417 5449 5437
subst 5419 5429 5421 5438 5450
subst 5419 5421 4744 5427 5451
* 127 5080
* 364 5401
= 5454 5080
refl 5453
law 5456
subst 5455 5080 4745 5410 5457
* 4762 1
* 364 5407
= 5459 5460
spec 5446 364 5447
spec 5461 1 5462
subst 5416 5453 5417 5458 5463
subst 5416 5417 4744 5452 5464
refl 5399
law 5466
subst 5415 5398 4744 5465 5467
subst 5403 5404 4878 5413 5468
* 4874 1
+ 5459 5407
= 5470 5471
* 5035 1
* 4803 1
+ 5474 59
= 5473 5475
all 5476
spec 80 4743 816
spec 5477 364 5478
spec 5472 1 5479
subst 5397 5399 4878 5469 5480
refl 5394
law 5482
subst 5396 5389 4878 5481 5483
+ 1 5391
= 5392 5485
spec 56 1 816
refl 5390
law 5488
subst 5486 55 1 5487 5489
subst 5393 5394 4879 5484 5490
* 4875 1
+ 55 5470
= 5492 5493
spec 5087 4870 5088
spec 5494 1 5495
subst 5388 5390 4879 5491 5496
= 4733 64
subst 5498 1391 4871 5127 4736
subst 5385 5386 4879 5497 5499
refl 5382
law 5501
subst 5384 3494 4879 5500 5502
+ 1 4733
= 4741 5504
= 4729 1
= 4729 3657
= 4728 1
= 4728 70
refl 4723
law 5510
subst 5509 1391 4871 5127 5511
subst 5508 4905 4757 4951 5512
refl 4724
law 5514
subst 5507 4723 4757 5513 5515
subst 5506 4787 4750 4825 5516
+ 4724 3494
refl 5518
law 5519
subst 5505 4724 4750 5517 5520
subst 4742 5382 5143 5503 5521
subst 4742 5143 4753 5381 5522
subst 4742 4753 4717 5142 5523
subst 4731 3494 17 4740 5524
subst 4722 4724 512 4727 5525
mp 4718 4719 5526
intro 5527
mp 4715 816 5528
intro 5529
gen 5530
mp 4709 816 5531
intro 5532
dne 5533
mp 4706 816 5534
intro 5535
gen 5536
mp 465 4701 5537
intro 5538
dne 5539
mp 479 4695 5540
intro 5541
intro 5542
intro 5543
gen 5544
gen 5545
gen 5546
gen 5547
gen 5548
mp 489 4688 5549
intro 5550
* 127 112
+ 5552 17
* 666 5553
+ 112 5554
= 5555 1
* 5 112
* 1 5557
* 17 112
* 1 5559
* 112 112
* 17 5561
* 1 5562
+ 17 5559
+ 5 5564
+ 5563 5565
+ 5560 5566
+ 5558 5567
+ 64 5568
* 5 5553
+ 5570 112
* 5571 561
+ 5572 17
= 1 5573
= 5573 1
+ 5563 5564
+ 5560 5576
+ 5558 5577
+ 64 5578
+ 5579 5
* 5 17
* 17 127
* 5 5582
* 112 127
* 5 5584
* 127 127
* 112 5586
* 5 5587
+ 112 5584
+ 5588 5589
+ 5585 5590
+ 5583 5591
+ 5581 5592
+ 5593 17
= 5594 1
+ 5578 5
+ 64 5596
+ 5592 17
+ 5581 5598
+ 5581 1
= 5599 5600
= 5598 1
+ 5577 5
+ 5558 5603
+ 5591 17
+ 5583 5605
+ 5583 1
= 5606 5607
= 5605 1
+ 5576 5
+ 5560 5610
+ 5590 17
+ 5585 5612
+ 5585 1
= 5613 5614
= 5612 1
+ 5564 5
+ 5563 5617
+ 5589 17
+ 5588 5619
+ 5588 1
= 5620 5621
= 5619 1
+ 5 5559
+ 17 5624
+ 112 25
+ 17 113
= 5626 5627
all 5343
spec 34 17 816
spec 5629 5 5630
spec 5628 5559 5631
+ 5559 5
+ 17 5633
+ 5584 17
+ 112 5635
= 5636 113
+ 5584 1
+ 1 5584
= 5638 5639
spec 15 5559 816
spec 5640 5 5641
refl 5634
law 5643
subst 5637 5633 5624 5642 5644
+ 5589 1
+ 112 5638
= 5646 5647
+ 2310 1
= 5649 5341
all 5650
spec 23 17 816
spec 5651 5559 5652
spec 5648 5 5653
subst 5623 5634 5625 5645 5654
subst 5623 5625 5565 5632 5655
refl 5618
law 5657
subst 5622 5617 5565 5656 5658
+ 5590 1
+ 5588 5646
= 5660 5661
* 364 364
* 127 5663
* 17 5664
+ 5665 5
+ 5666 1
+ 5665 8
= 5667 5668
all 5669
spec 23 5563 816
spec 5670 5564 5671
spec 5662 5 5672
subst 5616 5618 5566 5659 5673
refl 5611
law 5675
subst 5615 5610 5566 5674 5676
+ 5591 1
+ 5585 5660
= 5678 5679
* 17 4743
+ 5681 5
+ 5682 1
+ 5681 8
= 5683 5684
all 5685
spec 23 5560 816
spec 5686 5576 5687
spec 5680 5 5688
subst 5609 5611 5567 5677 5689
refl 5604
law 5691
subst 5608 5603 5567 5690 5692
+ 5592 1
+ 5583 5678
= 5694 5695
* 112 364
* 17 5697
+ 5698 5
+ 5699 1
+ 5698 8
= 5700 5701
all 5702
spec 23 5558 816
spec 5703 5577 5704
spec 5696 5 5705
subst 5602 5604 5568 5693 5706
refl 5597
law 5708
subst 5601 5596 5568 5707 5709
+ 5593 1
+ 5581 5694
= 5711 5712
+ 5633 1
+ 5559 8
= 5714 5715
all 5716
spec 23 64 816
spec 5717 5578 5718
spec 5713 5 5719
subst 5595 5597 5569 5710 5720
= 5573 42
= 5572 1
+ 5560 17
+ 64 5724
+ 51 112
* 5725 5726
+ 5585 112
+ 5581 5728
* 5729 5064
= 5730 1
+ 64 5558
+ 5732 5577
+ 5581 5583
+ 5734 1
+ 5581 5607
= 5735 5736
spec 5717 5558 5718
spec 5737 5577 5738
* 64 5726
* 5724 5726
+ 5740 5741
* 5581 5064
* 5728 5064
+ 5743 5744
= 5745 1
+ 5732 5741
+ 5734 5744
= 5748 5735
= 5744 1
+ 5560 5563
+ 5751 5564
+ 5585 5588
+ 5753 1
+ 5585 5621
= 5754 5755
spec 5686 5563 5687
spec 5756 5564 5757
* 5560 5726
* 17 5726
+ 5759 5760
* 5585 5064
* 112 5064
+ 5762 5763
= 5764 1
+ 5751 5760
+ 5753 5763
= 5767 5754
= 5763 1
+ 4918 5559
* 112 51
+ 5771 5584
= 5772 5639
spec 53 17 816
refl 5770
law 5775
subst 5773 4918 17 5774 5776
* 112 216
+ 5771 238
= 5778 5779
* 127 8
* 127 5
+ 5782 5428
= 5781 5783
all 5784
spec 74 17 816
spec 5785 51 5786
spec 5780 112 5787
subst 5769 5770 5564 5777 5788
refl 5766
law 5790
subst 5768 5760 5564 5789 5791
+ 1 5763
= 5764 5793
= 5762 1
* 5560 51
* 5560 112
+ 5796 5797
* 5585 51
* 5585 127
+ 5799 5800
= 5801 1
+ 5560 5797
+ 5585 5800
= 5804 5614
= 5800 1
* 5559 112
* 1 5807
* 5584 127
* 5 5809
= 5810 59
* 5584 1
* 112 5428
= 5812 5813
* 5782 1
* 127 59
= 5815 5816
all 5817
spec 86 17 816
spec 5818 112 5819
spec 5814 112 5820
refl 5808
law 5822
subst 5811 5807 5562 5821 5823
* 5585 1
* 5 5812
= 5825 5826
spec 85 5559 5425
spec 5827 112 5828
subst 5806 5808 5563 5824 5829
refl 5803
law 5831
subst 5805 5797 5563 5830 5832
+ 1 5800
= 5801 5834
spec 53 5560 816
refl 5798
law 5837
subst 5835 5796 5560 5836 5838
subst 5802 5803 5751 5833 5839
* 5585 216
+ 5799 5825
= 5841 5842
* 5681 8
* 5681 5
* 5681 1
+ 5845 5846
= 5844 5847
all 5848
spec 74 5560 816
spec 5849 51 5850
spec 5843 112 5851
subst 5795 5798 5751 5840 5852
refl 5761
law 5854
subst 5794 5759 5751 5853 5855
subst 5765 5766 5752 5792 5856
* 5728 1
+ 5825 238
= 5858 5859
* 5682 1
+ 5846 59
= 5861 5862
all 5863
spec 80 5560 816
spec 5864 17 5865
spec 5860 5726 5866
subst 5750 5761 5752 5857 5867
subst 5750 5752 5577 5758 5868
refl 5747
law 5870
subst 5749 5741 5577 5869 5871
+ 1 5744
= 5745 5873
= 5743 1
* 64 51
* 64 112
+ 5876 5877
* 5581 51
* 5581 127
+ 5879 5880
= 5881 1
+ 64 5877
+ 5581 5880
= 5884 5600
* 5581 1
* 5 70
= 5886 5887
spec 85 5 5425
spec 5888 112 5889
refl 5883
law 5891
subst 5885 5877 5558 5890 5892
+ 1 5880
= 5881 5894
spec 53 64 816
refl 5878
law 5897
subst 5895 5876 64 5896 5898
subst 5882 5883 5732 5893 5899
* 5581 216
+ 5879 5886
= 5901 5902
* 5559 8
* 5559 5
* 5559 1
+ 5905 5906
= 5904 5907
all 5908
spec 74 64 816
spec 5909 51 5910
spec 5903 112 5911
subst 5875 5878 5732 5900 5912
refl 5742
law 5914
subst 5874 5740 5732 5913 5915
subst 5746 5747 5733 5872 5916
* 5729 1
+ 5886 5858
= 5918 5919
* 5633 1
+ 5906 59
= 5921 5922
all 5923
spec 80 64 816
spec 5924 5724 5925
spec 5920 5726 5926
subst 5731 5742 5733 5917 5927
subst 5731 5733 5579 5739 5928
* 5725 283
* 5729 561
= 5931 5918
= 561 1
+ 112 51
spec 5321 51 5322
= 1 5096
= 5096 1
+ 112 0
s 5938
= 5103 193
add0 112
law 5941
refl 5939
law 5943
subst 5940 5938 112 5942 5944
addS 112 0
law 5946
subst 5937 5939 283 5945 5947
refl 5934
law 5949
subst 5936 5934 283 5948 5950
subst 5933 5934 5726 5935 5951
refl 5930
law 5953
subst 5932 283 5726 5952 5954
* 1 561
= 5572 5956
= 5571 1
+ 64 5560
+ 5959 17
+ 5581 5585
+ 5961 1
+ 5581 5614
= 5962 5963
spec 5717 5560 5718
spec 5964 17 5965
= 5571 2516
= 5570 1
* 1 5624
* 5 25
+ 5581 59
= 5970 5971
spec 73 5 4969
spec 5972 5559 5973
= 5570 59
= 5553 1
= 5553 42
= 5428 5420
spec 66 112 816
spec 5978 17 5979
refl 445
law 5981
subst 5977 348 5559 5980 5982
subst 5976 5633 5624 5642 5983
refl 448
law 5985
subst 5975 445 5624 5984 5986
subst 5968 5969 5959 5974 5987
refl 449
law 5989
subst 5967 448 5959 5988 5990
subst 5958 5960 5725 5966 5991
refl 450
law 5993
subst 5957 449 5725 5992 5994
subst 5723 5930 5727 5955 5995
subst 5723 5727 5579 5929 5996
refl 451
law 5998
subst 5722 450 5579 5997 5999
subst 5575 5580 5569 5721 6000
subst 5574 451 5569 6001 5999
+ 5563 5624
+ 5560 6003
+ 5558 6004
+ 64 6005
+ 17 6006
+ 17 5584
+ 5588 6008
+ 5585 6009
+ 5583 6010
+ 5581 6011
+ 112 6012
= 6013 1
+ 17 6005
+ 64 6015
+ 112 6011
+ 5581 6017
= 6018 5600
= 6017 1
+ 17 6004
+ 5558 6021
+ 112 6010
+ 5583 6023
= 6024 5607
= 6023 1
+ 17 6003
+ 5560 6027
+ 112 6009
+ 5585 6029
= 6030 5614
= 6029 1
+ 5563 5625
+ 112 6008
+ 5588 6034
= 6035 5621
refl 6033
law 6037
subst 6036 5625 5565 5632 6038
+ 112 5621
+ 5588 113
= 6040 6041
spec 5629 5563 5630
spec 6042 5624 6043
subst 6032 6033 5566 6039 6044
refl 6028
law 6046
subst 6031 6027 5566 6045 6047
+ 112 5614
+ 5585 113
= 6049 6050
spec 5629 5560 5630
spec 6051 6003 6052
subst 6026 6028 5567 6048 6053
refl 6022
law 6055
subst 6025 6021 5567 6054 6056
+ 112 5607
+ 5583 113
= 6058 6059
spec 5629 5558 5630
spec 6060 6004 6061
subst 6020 6022 5568 6057 6062
refl 6016
law 6064
subst 6019 6015 5568 6063 6065
+ 112 5600
+ 5581 113
= 6067 6068
spec 5629 64 5630
spec 6069 6005 6070
subst 6014 6016 5569 6066 6071
= 5555 113
= 5554 1
* 1 112
+ 1 6075
+ 51 6076
* 6077 5624
* 5 127
+ 5 6079
+ 51 6080
* 6081 6008
= 6082 1
+ 5558 5751
+ 64 6084
+ 5624 6085
+ 5583 5753
+ 5581 6087
+ 6008 6088
= 6089 1
+ 5563 5559
+ 5560 6091
+ 5558 6092
+ 64 6093
+ 5 6094
+ 5588 5584
+ 5585 6096
+ 5583 6097
+ 5581 6098
+ 17 6099
= 6100 1
+ 5 6093
+ 64 6102
+ 17 6098
+ 5581 6104
= 6105 5600
= 6104 1
+ 5 6092
+ 5558 6108
+ 17 6097
+ 5583 6110
= 6111 5607
= 6110 1
+ 5 6091
+ 5560 6114
+ 17 6096
+ 5585 6116
= 6117 5614
+ 17 5621
+ 5588 25
= 6119 6120
spec 5174 5563 5175
spec 6121 5559 6122
refl 6115
law 6124
subst 6118 6114 6003 6123 6125
+ 17 5614
+ 5585 25
= 6127 6128
spec 5174 5560 5175
spec 6129 6091 6130
subst 6113 6115 6004 6126 6131
refl 6109
law 6133
subst 6112 6108 6004 6132 6134
+ 17 5607
+ 5583 25
= 6136 6137
spec 5174 5558 5175
spec 6138 6092 6139
subst 6107 6109 6005 6135 6140
refl 6103
law 6142
subst 6106 6102 6005 6141 6143
+ 17 5600
+ 5581 25
= 6145 6146
spec 5174 64 5175
spec 6147 6093 6148
subst 6101 6103 6006 6144 6149
+ 5559 6085
+ 5 6151
+ 5584 6088
+ 17 6153
= 6154 25
= 6153 1
+ 5559 6084
+ 64 6157
+ 5584 6087
+ 5581 6159
= 6160 5600
= 6159 1
+ 5559 5751
+ 5558 6163
+ 5584 5753
+ 5583 6165
= 6166 5607
= 6165 1
+ 5559 5563
+ 5560 6169
+ 5584 5588
+ 5585 6171
= 6172 5614
spec 5640 5563 5641
refl 6170
law 6175
subst 6173 6169 6091 6174 6176
+ 5584 5614
+ 5585 5638
= 6178 6179
+ 4743 8
+ 4743 1
+ 5 6182
= 6181 6183
all 6184
spec 34 5559 816
spec 6185 5560 6186
spec 6180 5563 6187
subst 6168 6170 6092 6177 6188
refl 6164
law 6190
subst 6167 6163 6092 6189 6191
+ 5584 5607
+ 5583 5638
= 6193 6194
spec 6185 5558 6186
spec 6195 5751 6196
subst 6162 6164 6093 6192 6197
refl 6158
law 6199
subst 6161 6157 6093 6198 6200
+ 5584 5600
+ 5581 5638
= 6202 6203
spec 6185 64 6186
spec 6204 6084 6205
subst 6156 6158 6094 6201 6206
refl 6152
law 6208
subst 6155 6151 6094 6207 6209
+ 6008 1
+ 17 5638
= 6211 6212
spec 4821 5559 4822
spec 6213 6085 6214
subst 6090 6152 6095 6210 6215
subst 6090 6095 6006 6150 6216
* 51 5624
* 6076 5624
+ 6218 6219
* 51 6008
* 6080 6008
+ 6221 6222
= 6223 1
+ 5624 6219
+ 6008 6222
= 6226 6211
= 6222 1
+ 5558 5563
+ 5959 6229
+ 5583 5588
+ 5961 6231
= 6232 1
+ 5560 6229
+ 64 6234
+ 5585 6231
+ 5581 6236
= 6237 5600
+ 5585 5607
+ 5583 5614
= 6239 6240
+ 5681 1
+ 5 6242
= 5684 6243
all 6244
spec 34 5560 816
spec 6245 5558 6246
spec 6241 5563 6247
refl 6235
law 6249
subst 6238 6234 6084 6248 6250
spec 5964 6229 5965
subst 6233 6235 6085 6251 6252
* 6075 5624
+ 5969 6254
* 5 6008
* 6079 6008
+ 6256 6257
= 6258 1
+ 5959 6254
+ 5961 6257
= 6261 5962
= 6257 1
* 6075 5
* 6075 5559
+ 6264 6265
* 6079 17
* 6079 5584
+ 6267 6268
= 6269 1
+ 5558 6265
+ 5583 6268
= 6272 5607
= 6268 1
* 112 5559
* 1 6275
* 127 5584
* 5 6277
= 6278 59
= 6277 1
* 348 112
* 5552 127
= 6282 5420
refl 6281
law 6284
subst 6283 348 5559 5980 6285
= 1 6282
* 5552 1
* 127 238
= 6288 6289
all 5442
spec 86 112 816
spec 6291 17 6292
spec 6290 112 6293
subst 6287 6281 6275 6294 6285
subst 6280 6281 5807 6286 6295
subst 6280 5807 5562 5821 6296
refl 6276
law 6298
subst 6279 6275 5562 6297 6299
* 6079 1
* 5 5428
= 6301 6302
spec 85 112 5425
spec 6303 5559 6304
subst 6274 6276 5563 6300 6305
refl 6271
law 6307
subst 6273 6265 5563 6306 6308
+ 1 6268
= 6269 6310
= 6267 1
* 1 148
* 5 146
= 6314 59
spec 5978 5 5979
refl 6313
law 6317
subst 6315 148 5557 6316 6318
spec 6303 5 6304
subst 6312 6313 5558 6319 6320
refl 6266
law 6322
subst 6311 6264 5558 6321 6323
subst 6270 6271 6229 6309 6324
* 6079 25
+ 6267 6301
= 6326 6327
* 17 364
* 6329 8
* 6329 5
* 6329 1
+ 6331 6332
= 6330 6333
all 6334
spec 74 6075 816
spec 6335 5 6336
spec 6328 5559 6337
subst 6263 6266 6229 6325 6338
refl 6260
law 6340
subst 6262 6254 6229 6339 6341
+ 1 6257
= 6258 6343
refl 6255
law 6345
subst 6344 5969 5959 5974 6346
subst 6259 6260 6230 6342 6347
* 6080 1
+ 59 6301
= 6349 6350
spec 79 6075 4995
spec 6351 5624 6352
subst 6228 6255 6230 6348 6353
subst 6228 6230 6085 6253 6354
refl 6225
law 6356
subst 6227 6219 6085 6355 6357
+ 1 6222
= 6223 6359
= 6221 1
* 51 5559
+ 717 6362
* 51 5584
+ 1270 6364
= 6365 1
+ 5 6362
+ 17 6364
= 6368 25
spec 56 5559 816
refl 6367
law 6371
subst 6369 6362 5559 6370 6372
+ 1 6364
= 6365 6374
spec 56 5 816
refl 6363
law 6377
subst 6375 717 5 6376 6378
subst 6366 6367 5624 6373 6379
* 51 25
+ 1270 55
= 6381 6382
* 51 8
+ 717 55
= 6384 6385
all 6386
spec 74 51 816
spec 6387 5 6388
spec 6383 5559 6389
subst 6361 6363 5624 6380 6390
refl 6220
law 6392
subst 6360 6218 5624 6391 6393
subst 6224 6225 6086 6358 6394
* 6081 1
+ 55 6349
= 6396 6397
spec 5087 6076 5088
spec 6398 5624 6399
subst 6083 6220 6086 6395 6400
subst 6083 6086 6006 6217 6401
* 6077 445
* 6081 5553
= 6404 6396
refl 6403
law 6406
subst 6405 445 5624 5984 6407
* 1 5553
= 5554 6409
= 666 1
+ 6076 51
+ 6080 51
= 6413 1
+ 51 6075
+ 1 6415
+ 5 216
+ 51 8
= 6417 6418
spec 34 1 816
spec 33 51 6420
spec 6419 6075 6421
+ 6075 51
+ 1 6423
+ 6079 51
+ 5 6425
= 6426 8
+ 6079 1
+ 1 6079
= 6428 6429
spec 15 6075 816
spec 6430 51 6431
refl 6424
law 6433
subst 6427 6423 6415 6432 6434
+ 6080 1
+ 5 6428
= 6436 6437
spec 22 6075 4864
spec 6438 51 6439
subst 6414 6424 6416 6435 6440
subst 6414 6416 6077 6422 6441
s 6076
= 1 6413
+ 6076 0
s 6445
+ 6080 0
s 6447
= 6448 193
add0 6076
law 6450
refl 6446
law 6452
subst 6449 6445 6076 6451 6453
addS 6076 0
law 6455
subst 6414 6446 6443 6454 6456
refl 6412
law 6458
subst 6444 6412 6443 6457 6459
= 666 193
= 568 1
* 5726 1
* 5064 5
= 6464 1
+ 55 238
+ 717 5782
= 6467 1
+ 1 238
+ 5 5782
= 6470 8
spec 5978 1 5979
refl 6469
law 6473
subst 6471 238 6075 6472 6474
+ 1 5782
= 6467 6476
refl 6466
law 6478
subst 6477 55 1 5487 6479
subst 6468 6469 6076 6475 6480
* 5064 1
+ 55 5428
= 6482 6483
spec 5087 112 5088
spec 6484 1 6485
subst 6465 6466 6076 6481 6486
= 568 64
refl 288
law 6489
subst 6488 283 5726 5952 6490
subst 6462 6463 6076 6487 6491
refl 444
law 6493
subst 6461 288 6076 6492 6494
subst 6411 6443 6412 6460 6495
subst 6411 6412 6077 6442 6496
refl 446
law 6498
subst 6410 444 6077 6497 6499
subst 6074 6403 6078 6408 6500
subst 6074 6078 6006 6402 6501
refl 447
law 6503
subst 6073 446 6006 6502 6504
subst 5556 6007 5569 6072 6505
subst 5556 5569 451 6002 6506
gen 6507
gen 6508
gen 6509
gen 6510
mp 456 5551 6511
intro 6512
imp 423 4264
all 6514
imp 6515 89
all 6516
imp 6517 89
imp 204 6518
all 6519
spec 6519 1 816
spec 92 1 816
mp 92 6521 6522
intro 6523
imp 287 4264
all 6525
imp 6526 89
all 6527
imp 6528 89
imp 379 6529
imp 6519 6530
all 6531
= 7 0
imp 6533 89
all 6534
imp 6535 89
imp 6536 434
all 6537
imp 6538 89
all 6539
imp 6540 89
imp 97 6541
ind 6519
* 6 112
s 6544
* 6545 1
* 303 0
s 6547
= 6546 6548
imp 6549 89
all 6550
imp 6551 89
imp 6536 6552
all 6553
spec 6539 0 816
spec 181 1 816
imp 97 186
imp 2771 6557
= 665 17
imp 6559 89
all 6560
imp 6561 89
imp 108 2804
imp 6562 6563
all 6564
spec 125 193 816
spec 6565 0 6566
spec 6558 1 6567
mp 6536 6568 816
spec 97 1 816
mp 97 6569 6570
mp 180 6556 6571
intro 6572
dne 6573
intro 6574
gen 6575
mp 6554 6555 6576
intro 6577
intro 6578
mp 6542 6543 6579
spec 3457 5 3458
mp 102 6581 3460
mp 379 6582 816
mp 204 816 6583
= 7 561
imp 6585 89
all 6586
imp 6587 89
* 1453 17
s 6589
= 4274 6590
imp 6591 89
all 6592
imp 6593 89
imp 6588 6594
all 6595
imp 6596 89
all 6597
imp 6598 89
* 384 5
= 6600 4485
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
= 169 112
imp 6607 89
all 6608
imp 6609 89
= 113 112
imp 6611 89
all 6612
imp 6613 89
* 514 5
= 6615 4496
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 4255 6622
imp 4424 6623
imp 2906 6624
imp 2899 6625
imp 2400 2948
imp 229 6627
all 6628
* 685 5
s 4521
= 6630 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 379 6638
imp 3029 6639
imp 6629 6640
imp 2944 6641
all 6642
= 216 519
imp 6644 89
all 6645
imp 6646 89
= 59 690
imp 6648 89
all 6649
imp 6650 89
imp 363 6651
imp 229 6652
all 6653
* 1595 5
* 3102 1
s 6656
= 6655 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 379 6664
imp 375 6665
imp 6654 6666
imp 6647 6667
all 6668
all 6669
spec 400 112 816
spec 6670 17 6671
spec 6643 17 6672
spec 6626 5 6673
mp 359 6674 816
mp 371 6675 816
spec 92 17 816
mp 6614 6676 6677
mp 6610 6678 816
= 7 563
imp 6680 89
all 6681
imp 6682 89
* 4628 17
s 6684
= 4656 6685
imp 6686 89
all 6687
imp 6688 89
imp 6683 6689
all 6690
imp 6691 89
all 6692
imp 6693 89
= 7 820
imp 6695 89
all 6696
imp 6697 89
* 3203 1
* 3237 17
s 6700
= 6699 6701
imp 6702 89
all 6703
imp 6704 89
imp 6698 6705
all 6706
imp 6707 89
all 6708
imp 6709 89
* 127 6685
+ 6711 17
* 4628 6712
s 6713
= 4656 6714
imp 6715 89
all 6716
imp 6717 89
imp 6683 6718
all 6719
* 17 4485
+ 6721 1
spec 6708 6722 816
* 1595 1
= 6724 5
imp 6725 89
all 6726
imp 6727 89
s 4733
* 4322 6729
* 112 6729
+ 6731 5
* 1453 6732
s 6733
= 1 6714
* 4628 1
s 6736
* 127 6737
+ 6738 1
* 4628 6739
s 6740
* 4630 6737
= 6741 6742
* 3237 1
s 6744
* 5 6745
+ 6746 1
* 3237 6747
s 6748
* 3237 5
s 6750
* 6751 6745
= 6749 6752
all 6753
spec 411 1453 816
spec 6754 112 6755
spec 6743 5 6756
refl 6734
law 6758
subst 6735 6734 6730 6757 6759
= 1 127
imp 6761 89
* 4630 6685
= 4656 6763
imp 6764 89
all 6765
imp 6766 89
* 3237 364
s 6768
= 6724 6769
imp 6770 89
all 6771
imp 6772 89
* 6769 5
= 6724 6774
imp 6775 89
all 6776
imp 6777 89
imp 6773 6778
= 4580 17
imp 6780 89
all 6781
imp 6782 89
= 4580 69
imp 6784 89
all 6785
imp 6786 89
imp 6783 6787
all 6788
* 193 512
s 6790
spec 249 6791 816
spec 6789 4322 6792
spec 6779 6729 6793
= 7 364
imp 6795 89
all 6796
imp 6797 89
= 6699 6769
imp 6799 89
all 6800
imp 6801 89
imp 750 6802
spec 6803 1 816
spec 209 127 1735
spec 251 127 1737
mp 6683 6806 816
mp 2213 6805 6807
mp 6762 6808 816
mp 6798 6804 6809
mp 4660 6794 6810
mp 6767 816 6811
intro 6812
* 3237 112
s 6814
* 6769 6815
= 6699 6816
imp 6817 89
all 6818
imp 6819 89
subst 1785 1 127 816 1787
* 820 690
s 6822
* 6823 1
= 6824 5
imp 6825 89
all 6826
imp 6827 89
* 6729 4322
= 1 6763
* 4630 1
* 1 4630
= 6831 6832
spec 66 4322 816
spec 6833 6729 6834
refl 6730
law 6836
subst 6830 6730 6829 6835 6837
* 563 519
s 6839
* 6840 1
= 6841 6685
imp 6842 89
all 6843
imp 6844 89
= 6824 6815
imp 6846 89
all 6847
imp 6848 89
* 6815 5
= 6824 6850
imp 6851 89
all 6852
imp 6853 89
imp 6849 6854
* 837 751
s 6856
* 6857 1
= 6858 17
imp 6859 89
all 6860
imp 6861 89
= 6858 69
imp 6863 89
all 6864
imp 6865 89
imp 6862 6866
all 6867
* 561 512
s 6869
spec 249 6870 816
spec 6868 6729 6871
spec 6855 4322 6872
* 6870 17
= 6874 6729
spec 6843 17 816
mp 6875 6876 816
intro 6877
mp 6845 6873 6878
subst 6828 6829 6730 6838 6879
subst 6820 127 1 6821 6880
mp 6767 816 6881
intro 6882
mp 6762 6813 6883
intro 6884
dne 6885
subst 6728 6730 6734 6760 6886
intro 6887
gen 6888
mp 6720 6723 6889
intro 6890
mp 6710 816 6891
intro 6892
gen 6893
mp 6603 816 6894
intro 6895
dne 6896
mp 6694 816 6897
intro 6898
gen 6899
mp 6606 6679 6900
intro 6901
dne 6902
mp 6599 816 6903
intro 6904
gen 6905
mp 6517 6584 6906
intro 6907
dne 6908
intro 6909
intro 6910
gen 6911
mp 6532 6580 6912
mp 6520 6524 6913
intro 6914
intro 6915
gen 6916
gen 6917
mp 443 6513 6918
intro 6919
s 148
* 17 6921
+ 6922 5
* 112 6923
s 6924
= 6925 1
* 17 17
* 5 6927
* 1 6928
* 1 17
+ 6930 5581
+ 6929 6931
+ 51 6932
s 348
* 6934 6921
= 1 6935
= 6935 1
+ 51 5581
+ 51 6930
* 6938 6939
+ 51 5559
+ 51 5557
* 6941 6942
= 6943 1
+ 6929 5581
+ 6939 6945
* 5 5562
+ 6947 5559
+ 6942 6948
= 6949 1
+ 6930 6945
+ 51 6951
+ 5557 6948
+ 51 6953
= 6954 216
+ 6947 1
+ 5557 6956
+ 5557 1
+ 6947 6958
= 6957 6959
+ 5582 8
+ 5582 1
+ 5 6962
= 6961 6963
all 6964
spec 34 6930 816
spec 6965 6929 6966
spec 6960 5581 6967
refl 6952
law 6969
subst 6955 6951 6932 6968 6970
+ 6942 1
+ 51 6958
= 6972 6973
+ 5083 1
= 6975 6418
all 6976
spec 23 51 816
spec 6977 6930 6978
spec 6974 6945 6979
subst 6950 6952 6933 6971 6980
* 51 6939
* 5581 6939
+ 6982 6983
* 51 6942
* 5559 6942
+ 6985 6986
= 6987 1
+ 6939 6983
+ 6942 6986
= 6990 6972
= 6986 1
+ 5581 6929
+ 5559 1
+ 1 5559
= 6994 6995
spec 15 5581 816
spec 6996 6929 6997
* 5581 6930
+ 5879 6999
* 5559 51
* 5559 5557
+ 7001 7002
= 7003 1
+ 5581 6999
+ 5559 7002
= 7006 6994
= 7002 1
* 1 6927
* 5 7009
* 5 5561
* 17 7011
= 7012 1
* 64 6927
spec 5888 6927 5889
* 59 6927
* 69 5561
* 1 5561
= 7017 7018
= 70 6930
spec 66 5 816
spec 7020 1 7021
refl 7016
law 7023
subst 7019 59 64 7022 7024
= 1 7017
* 148 1
* 112 59
= 7027 7028
all 7029
spec 86 5 816
spec 7030 1 7031
spec 84 6927 7032
subst 7026 7016 7010 7033 7024
subst 7013 7016 7014 7025 7034
subst 7013 7014 6929 7015 7035
* 17 6930
* 5 7037
* 112 5557
* 17 7039
= 7040 70
= 7039 1
* 6930 17
* 5557 1
* 5 238
= 7044 7045
spec 85 17 5425
spec 7046 17 7047
* 70 17
* 148 112
= 7050 6075
= 238 6075
spec 66 17 816
spec 7052 1 7053
refl 7049
law 7055
subst 7051 70 6930 7054 7056
= 1 7050
spec 5818 1 5819
spec 7029 17 7059
subst 7058 7049 7037 7060 7056
subst 7042 7049 7043 7057 7061
subst 7042 7043 7009 7048 7062
refl 7038
law 7064
subst 7041 7037 7009 7063 7065
* 17 238
= 5906 7067
spec 7030 17 7031
spec 7068 6930 7069
subst 7008 7038 7010 7066 7070
subst 7008 7010 6929 7036 7071
refl 7005
law 7073
subst 7007 6999 6929 7072 7074
+ 1 7002
= 7003 7076
spec 53 5581 816
refl 7000
law 7079
subst 7077 5879 5581 7078 7080
subst 7004 7005 6993 7075 7081
* 5559 216
+ 7001 5906
= 7083 7084
* 5584 8
* 5584 5
+ 7087 5812
= 7086 7088
all 7089
spec 74 5581 816
spec 7090 51 7091
spec 7085 6930 7092
subst 6992 7000 6993 7082 7093
subst 6992 6993 6945 6998 7094
refl 6989
law 7096
subst 6991 6983 6945 7095 7097
+ 1 6986
= 6987 7099
= 6985 1
* 51 51
* 51 6930
+ 7102 7103
* 51 5557
+ 7102 7105
= 7106 1
+ 51 7103
+ 51 7105
= 7109 216
spec 56 6930 816
refl 7108
law 7112
subst 7110 7103 6930 7111 7113
+ 1 7105
= 7106 7115
spec 56 51 816
refl 7104
law 7118
subst 7116 7102 51 7117 7119
subst 7107 7108 6939 7114 7120
* 51 216
+ 7102 55
= 7122 7123
spec 6387 51 6388
spec 7124 6930 7125
subst 7101 7104 6939 7121 7126
refl 6984
law 7128
subst 7100 6982 6939 7127 7129
subst 6988 6989 6946 7098 7130
* 6941 1
+ 55 5906
= 7132 7133
spec 5087 5581 5088
spec 7134 6939 7135
subst 6944 6984 6946 7131 7136
subst 6944 6946 6933 6981 7137
* 6938 402
* 6941 6921
= 7140 7132
= 6921 1
+ 6930 51
+ 1 5557
= 6958 7144
spec 15 6930 816
spec 7145 51 7146
s 6930
+ 5557 51
= 1 7149
= 7149 1
+ 6930 0
s 7152
+ 5557 0
s 7154
= 7155 193
add0 6930
law 7157
refl 7153
law 7159
subst 7156 7152 6930 7158 7160
addS 6930 0
law 7162
subst 7151 7153 7148 7161 7163
refl 7143
law 7165
subst 7150 7143 7148 7164 7166
= 6921 193
refl 402
law 7169
subst 7168 70 6930 7054 7170
subst 7142 7148 7143 7167 7171
subst 7142 7143 6939 7147 7172
refl 7139
law 7174
subst 7141 402 6939 7173 7175
* 1 6921
= 6935 7177
= 6934 1
+ 5581 51
spec 6996 51 6997
s 5581
+ 5559 51
= 1 7183
= 7183 1
+ 5581 0
s 7186
+ 5559 0
s 7188
= 7189 193
add0 5581
law 7191
refl 7187
law 7193
subst 7190 7186 5581 7192 7194
addS 5581 0
law 7196
subst 7185 7187 7182 7195 7197
refl 7180
law 7199
subst 7184 7180 7182 7198 7200
= 6934 193
spec 7052 5 7053
refl 407
law 7204
subst 7202 69 5581 7203 7205
subst 7179 7182 7180 7201 7206
subst 7179 7180 6938 7181 7207
refl 408
law 7209
subst 7178 407 6938 7208 7210
subst 6937 7139 6940 7176 7211
subst 6937 6940 6933 7138 7212
subst 6936 408 6933 7213 7210
+ 6932 51
+ 5557 5559
+ 6947 7216
+ 7217 51
= 7218 1
+ 51 6931
+ 6929 7220
+ 6947 216
+ 51 6956
= 7222 7223
* 17 5587
+ 7225 8
+ 7225 1
+ 5 7227
= 7226 7228
all 7229
spec 34 6929 816
spec 7230 51 7231
spec 7224 6931 7232
+ 6931 51
+ 6929 7234
+ 7216 51
+ 6947 7236
= 7237 6956
= 7236 1
+ 6930 6938
+ 5557 216
= 7241 6973
spec 6965 51 6966
spec 7242 5581 7243
+ 6930 7180
+ 5557 7183
= 7246 6958
refl 7245
law 7248
subst 7247 7180 6938 7181 7249
+ 7216 1
+ 5557 6994
= 7251 7252
+ 5582 5
+ 7254 1
= 7255 6961
all 7256
spec 23 6930 816
spec 7257 5581 7258
spec 7253 51 7259
subst 7239 7245 7240 7250 7260
subst 7239 7240 7220 7244 7261
refl 7235
law 7263
subst 7238 7234 7220 7262 7264
+ 7217 1
+ 6947 7251
= 7266 7267
+ 7225 5
+ 7269 1
= 7270 7226
all 7271
spec 23 6929 816
spec 7272 6931 7273
spec 7268 51 7274
subst 7219 7235 7221 7265 7275
subst 7219 7221 6933 7233 7276
s 6932
= 1 7218
+ 6932 0
s 7280
+ 7217 0
s 7282
= 7283 193
add0 6932
law 7285
refl 7281
law 7287
subst 7284 7280 6932 7286 7288
addS 6932 0
law 7290
subst 7219 7281 7278 7289 7291
refl 7215
law 7293
subst 7279 7215 7278 7292 7294
= 6925 193
= 6924 1
* 1 5581
+ 7298 5
+ 1 7299
* 17 7300
* 5 5559
+ 7302 17
+ 5 7303
* 112 7304
= 7305 1
* 17 7299
+ 70 7307
* 112 7303
+ 148 7309
= 7310 1
+ 6930 7307
+ 5557 7309
= 7313 6958
= 7309 1
* 17 7298
+ 7316 69
* 112 7302
+ 7318 348
= 7319 1
+ 6929 69
+ 6947 348
= 7322 6956
refl 7321
law 7324
subst 7323 69 5581 7203 7325
+ 1 348
= 7319 7327
= 7318 1
* 17 5581
* 1 7330
* 5 6275
= 7332 59
= 6275 1
* 5581 17
spec 7068 17 7069
* 69 17
= 6281 6075
refl 7337
law 7339
subst 7338 69 5581 7203 7340
= 1 6281
* 348 1
* 112 70
= 7343 7344
spec 5818 5 5819
spec 7345 17 7346
subst 7342 7337 7330 7347 7340
subst 7334 7337 7335 7341 7348
subst 7334 7335 6928 7336 7349
refl 7331
law 7351
subst 7333 7330 6928 7350 7352
* 6930 5581
spec 7046 5581 7047
* 70 5581
* 148 5559
= 7357 5560
refl 7356
law 7359
subst 7358 70 6930 7054 7360
= 1 7357
spec 7029 5581 7059
subst 7362 7356 7316 7363 7360
subst 7329 7356 7354 7361 7364
subst 7329 7354 7331 7355 7365
subst 7329 7331 6929 7353 7366
refl 7317
law 7368
subst 7328 7316 6929 7367 7369
subst 7320 7321 6945 7326 7370
+ 7302 1
* 112 7372
+ 7318 238
= 7373 7374
spec 5785 7298 5786
spec 7375 5 7376
subst 7315 7317 6945 7371 7377
refl 7312
law 7379
subst 7314 7307 6945 7378 7380
+ 1 7309
= 7310 7382
refl 7308
law 7384
subst 7383 70 6930 7054 7385
subst 7311 7312 6951 7381 7386
spec 5785 1 5786
spec 4931 7299 7388
subst 7306 7308 6951 7387 7389
subst 7306 6951 6932 6968 7390
= 6924 238
= 6923 1
+ 7299 1
+ 7303 5
= 7395 1
+ 7298 13
+ 7302 8
+ 5 7372
= 7398 7399
* 17 5584
+ 7401 8
+ 7401 1
+ 5 7403
= 7402 7404
all 7405
spec 34 7298 816
spec 7406 1 7407
spec 7400 5 7408
+ 7298 8
+ 7302 18
= 7411 7372
refl 7410
law 7413
subst 7412 8 13 5132 7414
+ 7303 1
+ 7302 25
= 7416 7417
+ 7401 5
+ 7419 1
= 7420 7402
all 7421
spec 23 7298 816
spec 7422 5 7423
spec 7418 1 7424
subst 7396 7410 7397 7415 7425
subst 7396 7397 7300 7409 7426
= 6923 13
= 6922 1
* 5 6939
* 17 6942
= 7431 1
+ 5 7298
spec 4233 7298 4234
* 5 6930
+ 4915 7435
* 17 5557
+ 4918 7437
= 7438 1
+ 5 7435
+ 17 7437
= 7441 25
= 7437 1
* 64 17
spec 5888 17 5889
* 59 17
* 69 112
= 7447 6075
refl 7446
law 7449
subst 7448 59 64 7022 7450
= 1 7447
spec 84 17 7032
subst 7452 7446 7435 7453 7450
subst 7443 7446 7444 7451 7454
subst 7443 7444 7298 7445 7455
refl 7440
law 7457
subst 7442 7435 7298 7456 7458
+ 1 7437
= 7438 7460
refl 7436
law 7462
subst 7461 4915 5 4941 7463
subst 7439 7440 7433 7459 7464
spec 4948 6930 4949
subst 7432 7436 7433 7465 7466
subst 7432 7433 7299 7434 7467
= 6922 70
refl 403
law 7470
subst 7469 402 6939 7173 7471
subst 7429 7430 7299 7468 7472
refl 404
law 7474
subst 7428 403 7299 7473 7475
subst 7393 7394 7300 7427 7476
refl 405
law 7478
subst 7392 404 7300 7477 7479
subst 7297 7301 6932 7391 7480
refl 406
law 7482
subst 7296 405 6932 7481 7483
subst 6926 7278 7215 7295 7484
subst 6926 7215 6933 7277 7485
subst 6926 6933 408 7214 7486
gen 7487
gen 7488
gen 7489
mp 412 6920 7490
intro 7491
* 1301 5
* 6870 1
s 7494
= 7493 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
= 58 364
imp 7503 89
all 7504
spec 2905 193 816
spec 220 1 816
mp 220 7506 7507
= 113 127
imp 7509 89
all 7510
imp 7511 89
imp 635 186
imp 2733 7513
spec 6565 17 6566
spec 7514 112 7515
+ 193 5
= 7517 17
spec 421 5 816
+ 6 17
= 7520 1
+ 51 13
+ 168 5
= 1 7523
= 7523 1
+ 51 17
+ 7526 5
= 7527 1
+ 51 18
= 7529 216
refl 6418
law 7531
subst 7530 8 13 5132 7532
+ 7526 1
+ 51 25
= 7534 7535
spec 6977 5 6978
spec 7536 1 7537
subst 7528 6418 7522 7533 7538
= 7523 13
= 168 1
+ 5 51
spec 4233 51 4234
+ 17 51
= 1 7544
= 7544 1
+ 5 0
s 7547
+ 17 0
s 7549
= 7550 193
add0 5
law 7552
refl 7548
law 7554
subst 7551 7547 5 7553 7555
addS 5 0
law 7557
subst 7546 7548 6 7556 7558
refl 7542
law 7560
subst 7545 7542 6 7559 7561
subst 7541 7542 5083 7543 7562
refl 7
law 7564
subst 7540 6 5083 7563 7565
subst 7525 6975 7522 7539 7566
subst 7524 7 7522 7567 7565
+ 216 5
spec 6977 1 6978
spec 6976 5 7570
= 7520 42
= 6 1
+ 1 51
spec 15 1 816
spec 14 51 7575
= 1 7542
= 7542 1
+ 1 0
s 7579
= 7548 193
add0 1
law 7582
refl 7580
law 7584
subst 7581 7579 1 7583 7585
addS 1 0
law 7587
subst 7578 7580 193 7586 7588
refl 7574
law 7590
subst 7577 7574 193 7589 7591
subst 7573 7574 216 7576 7592
refl 7517
law 7594
subst 7572 193 216 7593 7595
subst 7521 7569 7522 7571 7596
subst 7521 7522 7 7568 7597
subst 7521 7 17 816 7598
mp 7518 7519 7599
intro 7600
mp 423 7516 7601
mp 7512 7602 816
mp 4255 7508 7603
* 1561 5
s 6841
= 7605 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
* 1301 1
* 1300 1300
* 1300 7615
s 7616
= 7614 7617
imp 7618 89
all 7619
= 216 1300
imp 7621 89
all 7622
imp 7623 89
spec 346 380 816
= 216 568
imp 7626 89
all 7627
imp 7628 89
imp 229 7629
imp 4432 7630
spec 236 168 816
spec 7631 364 7632
mp 4428 7633 4463
mp 2944 7634 816
mp 7624 7625 7635
* 563 690
s 7637
* 7638 5
s 6824
= 7639 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
* 561 17
* 561 1560
* 7648 7649
+ 7650 5
* 1561 7651
= 7652 7606
imp 7653 89
all 7654
imp 7655 89
* 283 5
* 283 1300
* 7657 7658
+ 7659 1
spec 7645 7660 816
* 1301 7660
* 6870 7659
s 7663
= 7662 7664
spec 7654 7659 816
= 7652 1
* 1301 7659
+ 7668 7614
* 1561 7650
+ 7670 7605
= 7671 1
+ 7668 7617
* 1560 1560
* 1560 7674
s 7675
+ 7670 7676
= 7677 1
* 513 7659
s 7679
+ 7668 7680
* 1345 7650
s 7682
+ 7670 7683
= 7684 1
+ 1301 513
* 7686 7659
s 7687
+ 1561 1345
* 7689 7650
s 7690
* 1 7650
s 7692
= 7691 7693
= 1 6840
= 6840 1
+ 283 168
* 7697 512
s 7698
+ 561 283
* 7700 519
s 7701
= 7702 1
+ 1300 513
s 7704
= 1 7689
+ 1561 1
+ 1560 1
s 7708
= 7707 7709
spec 11 1300 816
spec 7710 513 7711
refl 7686
law 7713
subst 7706 7686 7705 7712 7714
= 7702 193
* 7700 1
+ 571 288
= 7717 7718
+ 563 5
* 7720 1
+ 3673 59
= 7721 7722
all 7723
spec 80 283 816
spec 7724 168 7725
spec 7719 512 7726
refl 7699
law 7728
subst 7716 7698 7704 7727 7729
subst 7703 7705 7686 7715 7730
* 1 519
s 7732
= 6840 7733
+ 283 17
s 7735
= 1 7700
addS 283 17
law 7738
refl 7697
law 7740
subst 7737 7697 7736 7739 7741
= 563 193
+ 561 112
= 1 7744
refl 7735
law 7746
subst 7745 7735 127 816 7747
refl 561
law 7749
subst 7743 127 7735 7748 7750
subst 5095 7736 7697 7742 7751
refl 6870
law 7753
subst 7734 561 7697 7752 7754
subst 7696 7699 7686 7731 7755
subst 7695 6870 7686 7756 7754
refl 7688
law 7758
subst 7694 7686 6870 7757 7759
+ 7668 7679
s 7761
+ 7670 7682
s 7763
= 7764 193
= 1 7690
* 7689 1
* 1561 1
* 1345 1
+ 7768 7769
= 7767 7770
+ 7638 5
* 7772 1
* 7638 1
+ 7774 59
= 7773 7775
all 7776
spec 80 1301 816
spec 7777 513 7778
spec 7771 7659 7779
refl 7687
law 7781
subst 7766 7687 7761 7780 7782
refl 7762
law 7784
subst 7765 7761 7687 7783 7785
addS 7668 7679
law 7787
subst 7685 7762 7688 7786 7788
subst 7685 7688 7664 7760 7789
+ 7670 193
= 7677 7791
= 1 7682
= 7682 1
* 168 7657
* 512 7658
* 7795 7796
* 519 7649
* 1 7798
= 7799 7675
* 283 7648
= 1 7801
= 7801 1
* 168 5
* 283 7804
* 283 17
* 561 7806
= 7807 571
refl 7805
law 7809
subst 7808 7804 512 816 7810
+ 7302 5557
+ 5581 7812
+ 5 7813
= 1 7807
= 7807 1
+ 5 5581
* 5726 7817
* 5064 5564
= 7819 1
+ 7817 7812
+ 5564 1
+ 17 6994
= 7822 7823
spec 4821 5581 4822
spec 7824 7812 7825
* 51 7817
* 112 7817
+ 7827 7828
* 51 5564
* 127 5564
+ 7830 7831
= 7832 1
+ 7817 7828
+ 5564 7831
= 7835 7822
= 7831 1
+ 5557 7302
+ 1 5582
= 6962 7839
spec 15 5557 816
spec 7840 7302 7841
* 112 5581
+ 148 7843
* 127 5559
+ 146 7845
= 7846 1
+ 5557 7843
+ 5582 7845
= 7849 6962
= 7845 1
* 5 348
* 17 5552
= 7853 70
refl 7852
law 7855
subst 7854 348 5559 5980 7856
* 5557 17
* 5582 1
* 17 5428
= 7859 7860
spec 7030 112 7031
spec 7861 17 7862
* 148 17
* 146 112
= 7865 6075
refl 7864
law 7867
subst 7866 148 5557 6316 7868
= 1 7865
* 146 1
* 127 70
= 7871 7872
spec 6291 5 6292
spec 7873 17 7874
subst 7870 7864 7843 7875 7868
subst 7851 7864 7858 7869 7876
subst 7851 7858 7852 7863 7877
subst 7851 7852 7302 7857 7878
refl 7848
law 7880
subst 7850 7843 7302 7879 7881
+ 1 7845
= 7846 7883
refl 7844
law 7885
subst 7884 148 5557 6316 7886
subst 7847 7848 7838 7882 7887
* 127 25
+ 146 5428
= 7889 7890
* 364 8
+ 5430 5080
= 7892 7893
all 7894
spec 74 112 816
spec 7895 5 7896
spec 7891 5581 7897
subst 7837 7844 7838 7888 7898
subst 7837 7838 7812 7842 7899
refl 7834
law 7901
subst 7836 7828 7812 7900 7902
+ 1 7831
= 7832 7904
= 7830 1
* 51 5581
+ 717 7907
+ 1270 6362
= 7909 1
+ 5 7907
+ 17 6362
= 7912 25
spec 56 5581 816
refl 7911
law 7915
subst 7913 7907 5581 7914 7916
+ 1 6362
= 7909 7918
refl 7908
law 7920
subst 7919 717 5 6376 7921
subst 7910 7911 7817 7917 7922
spec 6383 5581 6389
subst 7906 7908 7817 7923 7924
refl 7829
law 7926
subst 7905 7827 7817 7925 7927
subst 7833 7834 7821 7903 7928
spec 6484 7817 6485
subst 7820 7829 7821 7929 7930
subst 7820 7821 7814 7826 7931
* 5726 7804
* 5064 7806
= 7934 6482
= 7806 1
* 7526 5
* 5726 17
= 7938 1
+ 717 69
+ 1270 348
= 7941 1
+ 5 69
+ 17 348
= 7944 25
refl 7943
law 7946
subst 7945 69 5581 7203 7947
= 7941 7327
refl 7940
law 7950
subst 7949 717 5 6376 7951
subst 7942 7943 7817 7948 7952
= 6463 6466
spec 5087 17 5088
spec 7954 5 7955
subst 7939 7940 7817 7953 7956
= 7806 6930
= 283 1
spec 2517 51 2518
= 1 5934
= 5934 1
= 5939 193
add0 17
law 7964
refl 7550
law 7966
subst 7963 7549 17 7965 7967
addS 17 0
law 7969
subst 7962 7550 168 7968 7970
refl 7544
law 7972
subst 7961 7544 168 7971 7973
subst 7959 7544 7526 7960 7974
refl 7804
law 7976
subst 7958 168 7526 7975 7977
subst 7936 7937 7817 7957 7978
refl 7933
law 7980
subst 7935 7804 7817 7979 7981
* 1 7806
= 7807 7983
subst 7984 283 5726 5952 7810
subst 7816 7933 7818 7982 7985
subst 7816 7818 7814 7932 7986
subst 7815 7805 7814 7987 7810
+ 5 5557
* 7526 7989
+ 17 5582
* 5726 7991
= 7992 1
+ 5581 7302
+ 7989 7994
+ 5559 7401
+ 7991 7996
= 7997 1
+ 5557 7994
+ 5 7999
+ 5582 7996
+ 17 8001
= 8002 25
= 8001 1
+ 5581 7838
+ 5582 7401
+ 5559 8006
= 8007 6994
refl 8005
law 8009
subst 8008 7838 7812 7842 8010
+ 5582 6994
+ 5559 6962
= 8012 8013
+ 5697 8
+ 5697 1
+ 5 8016
= 8015 8017
all 8018
spec 34 5557 816
spec 8019 5581 8020
spec 8014 7302 8021
subst 8004 8005 7813 8011 8022
refl 8000
law 8024
subst 8003 7999 7813 8023 8025
+ 7991 1
+ 17 6962
= 8027 8028
spec 4821 5557 4822
spec 8029 7994 8030
subst 7998 8000 7814 8026 8031
* 51 7989
* 17 7989
+ 8033 8034
* 51 7991
* 112 7991
+ 8036 8037
= 8038 1
+ 7989 8034
+ 7991 8037
= 8041 8027
= 8037 1
+ 69 7437
* 112 5582
+ 348 8045
= 8046 1
+ 5581 7437
+ 5559 8045
= 8049 6994
= 8045 1
* 5581 112
spec 7068 112 7069
* 348 127
= 8054 5420
refl 7447
law 8056
subst 8055 69 5581 7203 8057
= 1 8054
spec 7345 112 7346
subst 8059 7447 7437 8060 8057
subst 8051 7447 8052 8058 8061
subst 8051 8052 7302 8053 8062
refl 8048
law 8064
subst 8050 7437 7302 8063 8065
+ 1 8045
= 8046 8067
refl 8044
law 8069
subst 8068 69 5581 7203 8070
subst 8047 8048 7994 8066 8071
* 112 25
+ 348 238
= 8073 8074
spec 5785 5 5786
spec 8075 5557 8076
subst 8043 8044 7994 8072 8077
refl 8040
law 8079
subst 8042 8034 7994 8078 8080
+ 1 8037
= 8038 8082
= 8036 1
+ 717 7105
* 51 5582
+ 1270 8086
= 8087 1
+ 5 7105
+ 17 8086
= 8090 25
spec 56 5557 816
refl 8089
law 8093
subst 8091 7105 5557 8092 8094
+ 1 8086
= 8087 8096
refl 8085
law 8098
subst 8097 717 5 6376 8099
subst 8088 8089 7989 8095 8100
spec 6383 5557 6389
subst 8084 8085 7989 8101 8102
refl 8035
law 8104
subst 8083 8033 7989 8103 8105
subst 8039 8040 7995 8081 8106
spec 7954 7989 7955
subst 7993 8035 7995 8107 8108
subst 7993 7995 7814 8032 8109
* 7526 7657
* 5726 7648
= 8112 6463
= 7648 1
* 5726 5
* 5064 17
= 8116 1
+ 717 148
+ 1270 146
= 8119 1
+ 5 148
+ 17 146
= 8122 25
refl 8121
law 8124
subst 8123 148 5557 6316 8125
+ 1 146
= 8119 8127
refl 8118
law 8129
subst 8128 717 5 6376 8130
subst 8120 8121 7989 8126 8131
spec 6484 5 6485
subst 8117 8118 7989 8132 8133
= 7648 6930
refl 7657
law 8136
subst 8135 283 5726 5952 8137
subst 8114 8115 7989 8134 8138
refl 8111
law 8140
subst 8113 7657 7989 8139 8141
* 1 7648
= 7801 8143
refl 7795
law 8145
subst 8144 168 7526 7975 8146
subst 7803 8111 7990 8142 8147
subst 7803 7990 7814 8110 8148
subst 7803 7814 7805 7988 8149
subst 7803 7805 1300 7811 8150
subst 7802 7795 1300 8151 8146
* 1560 1
= 8153 7675
= 1 7798
= 7798 1
* 512 283
* 8157 1300
* 519 561
* 8159 1560
* 1 1560
= 8160 8161
* 519 1
= 8163 7732
spec 66 512 816
spec 8164 283 8165
refl 8158
law 8167
subst 8162 8157 1300 8166 8168
= 1 8160
* 8159 1
* 519 571
= 8171 8172
* 690 5
* 8174 1
* 690 59
= 8175 8176
all 8177
spec 86 512 816
spec 8178 283 8179
spec 8173 1300 8180
subst 8170 8158 7796 8181 8168
subst 8156 8158 7615 8169 8182
refl 7796
law 8184
subst 8155 7796 7615 8183 8185
refl 7616
law 8187
subst 8154 7615 7796 8186 8188
subst 7800 1300 7795 8152 8189
* 7648 1
* 1345 8191
* 7801 8163
= 8192 8193
* 4537 59
* 690 1
* 568 8196
= 8195 8197
all 8198
* 3669 59
* 732 70
= 8200 8201
all 8202
all 8203
spec 354 168 816
spec 8204 512 8205
spec 8199 7657 8206
spec 8194 7658 8207
subst 7794 7797 7616 8190 8208
refl 7679
law 8210
subst 7793 7679 7616 8209 8211
refl 7673
law 8213
subst 7792 7616 7679 8212 8214
subst 7678 7681 7664 7790 8215
+ 7670 1
= 7671 8217
refl 7669
law 8219
subst 8218 7614 7617 816 8220
subst 7672 7673 7664 8216 8221
+ 7650 1
* 1561 8223
+ 7670 7768
= 8224 8225
* 7638 8
+ 7639 7774
= 8227 8228
all 8229
spec 74 1301 816
spec 8230 7659 8231
spec 8226 1 8232
subst 7667 7669 7664 8222 8233
mp 7665 7666 8234
intro 8235
mp 7656 7661 8236
intro 8237
mp 7647 816 8238
intro 8239
gen 8240
mp 7620 7636 8241
intro 8242
dne 8243
mp 7613 816 8244
intro 8245
gen 8246
mp 7505 7604 8247
intro 8248
dne 8249
mp 7502 816 8250
intro 8251
gen 8252
mp 378 816 8253
intro 8254
dne 8255
intro 8256
intro 8257
intro 8258
intro 8259
gen 8260
gen 8261
gen 8262
gen 8263
mp 401 7492 8264
intro 8265
* 5552 69
= 8267 1
* 112 83
* 112 69
* 127 8270
= 8271 1
* 112 5887
* 146 148
= 1 8274
spec 7873 70 7874
refl 350
law 8277
subst 8275 350 8273 8276 8278
= 8271 5428
= 8270 1
* 17 148
= 1 8282
= 8282 1
= 8282 70
refl 5887
law 8286
subst 8285 70 6930 7054 8287
subst 8284 7435 7298 7456 8288
subst 8283 5887 7298 8289 8287
* 17 64
= 7843 1
* 1 69
= 7852 59
refl 8293
law 8295
subst 8294 69 5581 7203 8296
* 6930 5
spec 7046 5 7047
* 70 5
= 7864 6930
refl 8300
law 8302
subst 8301 70 6930 7054 8303
= 1 7864
spec 7029 5 7059
subst 8305 8300 8291 8306 8303
subst 8292 8300 8298 8304 8307
subst 8292 8298 8293 8299 8308
subst 8292 8293 7298 8297 8309
= 8270 238
refl 83
law 8312
subst 8311 59 64 7022 8313
subst 8281 8291 7298 8310 8314
subst 8281 7298 5887 8290 8315
refl 8269
law 8317
subst 8280 83 5887 8316 8318
subst 8272 8273 350 8279 8319
spec 6290 59 6293
subst 8268 8269 350 8320 8321
gen 8322
gen 8323
gen 8324
gen 8325
mp 355 8266 8326
intro 8327
spec 337 1 816
mp 229 8329 816
* 168 1
* 17 6927
s 8332
= 8331 8333
imp 8334 89
all 8335
imp 8336 89
s 59
* 6 8338
= 8339 341
spec 8335 8338 816
s 64
* 193 8342
* 1 1
* 1 8344
s 8345
= 8343 8346
subst 3217 5 193 816 3219
s 6
* 6 5
s 8350
* 8349 8351
= 8352 1
+ 8344 8345
+ 8344 8354
+ 8344 8355
+ 1 8356
+ 1 8357
+ 1 8358
+ 51 8359
+ 51 8360
* 193 193
* 193 8362
s 8363
* 6 6
* 6 8365
s 8366
= 1 8367
= 8367 1
+ 8360 51
+ 339 340
+ 339 8371
+ 339 8372
+ 5 8373
+ 5 8374
+ 5 8375
+ 51 8376
+ 8377 51
= 8378 1
+ 8359 51
+ 51 8380
+ 8376 51
+ 51 8382
= 8383 216
= 8382 1
+ 51 8358
+ 1 8386
spec 6419 8358 6421
+ 8358 51
+ 1 8389
+ 8375 51
+ 5 8391
= 8392 8
= 8391 1
+ 51 8357
+ 1 8395
spec 6419 8357 6421
+ 8357 51
+ 1 8398
+ 8374 51
+ 5 8400
= 8401 8
= 8400 1
+ 51 8356
+ 1 8404
spec 6419 8356 6421
+ 8356 51
+ 1 8407
+ 8373 51
+ 5 8409
= 8410 8
= 8409 1
+ 51 8355
+ 8344 8413
+ 339 216
+ 339 1
+ 51 8416
= 8415 8417
+ 6927 8
+ 6927 1
+ 5 8420
= 8419 8421
all 8422
spec 34 8344 816
spec 8423 51 8424
spec 8418 8355 8425
+ 8355 51
+ 8344 8427
+ 8372 51
+ 339 8429
= 8430 8416
= 8429 1
+ 51 8354
+ 8344 8433
spec 8418 8354 8425
+ 8354 51
+ 8344 8436
+ 8371 51
+ 339 8438
= 8439 8416
= 8438 1
+ 51 8345
+ 8344 8442
spec 8418 8345 8425
+ 8345 51
+ 8344 8445
+ 340 51
+ 339 8447
= 8448 8416
+ 340 1
+ 1 340
= 8450 8451
spec 15 8345 816
spec 8452 51 8453
refl 8446
law 8455
subst 8449 8445 8442 8454 8456
+ 8371 1
+ 339 8450
= 8458 8459
+ 6927 5
+ 8461 1
= 8462 8419
all 8463
spec 23 8344 816
spec 8464 8345 8465
spec 8460 51 8466
subst 8441 8446 8443 8457 8467
subst 8441 8443 8433 8444 8468
refl 8437
law 8470
subst 8440 8436 8433 8469 8471
+ 8372 1
+ 339 8458
= 8473 8474
spec 8464 8354 8465
spec 8475 51 8476
subst 8432 8437 8434 8472 8477
subst 8432 8434 8413 8435 8478
refl 8428
law 8480
subst 8431 8427 8413 8479 8481
+ 8373 1
+ 339 8473
= 8483 8484
spec 8464 8355 8465
spec 8485 51 8486
subst 8412 8428 8414 8482 8487
subst 8412 8414 8404 8426 8488
refl 8408
law 8490
subst 8411 8407 8404 8489 8491
+ 8374 1
+ 5 8483
= 8493 8494
spec 22 8356 4864
spec 8495 51 8496
subst 8403 8408 8405 8492 8497
subst 8403 8405 8395 8406 8498
refl 8399
law 8500
subst 8402 8398 8395 8499 8501
+ 8375 1
+ 5 8493
= 8503 8504
spec 22 8357 4864
spec 8505 51 8506
subst 8394 8399 8396 8502 8507
subst 8394 8396 8386 8397 8508
refl 8390
law 8510
subst 8393 8389 8386 8509 8511
+ 8376 1
+ 5 8503
= 8513 8514
spec 22 8358 4864
spec 8515 51 8516
subst 8385 8390 8387 8512 8517
subst 8385 8387 8360 8388 8518
refl 8381
law 8520
subst 8384 8380 8360 8519 8521
+ 8377 1
+ 51 8513
= 8523 8524
spec 6977 8359 6978
spec 8525 51 8526
subst 8379 8381 8361 8522 8527
s 8360
= 1 8378
+ 8360 0
s 8531
+ 8377 0
s 8533
= 8534 193
add0 8360
law 8536
refl 8532
law 8538
subst 8535 8531 8360 8537 8539
addS 8360 0
law 8541
subst 8379 8532 8529 8540 8542
refl 8370
law 8544
subst 8530 8370 8529 8543 8545
= 8367 193
= 8366 1
+ 1 8344
+ 1 8549
+ 51 8550
* 216 8551
+ 5 339
+ 5 8553
+ 51 8554
* 5083 8555
= 8556 1
+ 1 8355
+ 8551 8558
+ 5 8372
+ 8555 8560
= 8561 1
+ 8550 8558
+ 51 8563
+ 8554 8560
+ 51 8565
= 8566 216
= 8565 1
+ 8549 8558
+ 1 8569
+ 8553 8560
+ 5 8571
= 8572 8
= 8571 1
+ 8344 8558
+ 1 8575
+ 339 8560
+ 5 8577
= 8578 8
+ 339 8
+ 5 8416
= 8580 8581
spec 8423 1 8424
spec 8582 8355 8583
refl 8576
law 8585
subst 8579 8575 8357 8584 8586
+ 8553 1
= 8588 8581
spec 22 8344 4864
spec 8589 8558 8590
subst 8574 8576 8358 8587 8591
refl 8570
law 8593
subst 8573 8569 8358 8592 8594
+ 8554 1
+ 5 8588
= 8596 8597
spec 22 8549 4864
spec 8598 8558 8599
subst 8568 8570 8359 8595 8600
refl 8564
law 8602
subst 8567 8563 8359 8601 8603
+ 8555 1
+ 51 8596
= 8605 8606
spec 6977 8550 6978
spec 8607 8558 8608
subst 8562 8564 8360 8604 8609
* 51 8551
* 1 8551
+ 8611 8612
* 51 8555
* 5 8555
+ 8614 8615
= 8616 1
+ 8551 8612
+ 8555 8615
= 8619 8605
= 8615 1
* 1 8550
+ 52 8622
* 5 8554
+ 4915 8624
= 8625 1
+ 1 8622
+ 5 8624
= 8628 8
= 8624 1
* 1 8549
+ 8344 8631
* 5 8553
+ 339 8633
= 8634 8416
* 5 8
+ 339 59
= 8636 8637
spec 73 1 4969
spec 8638 8344 8639
refl 8632
law 8641
subst 8635 8631 8354 8640 8642
spec 8638 8549 8639
subst 8630 8632 8355 8643 8644
refl 8627
law 8646
subst 8629 8622 8355 8645 8647
+ 1 8624
= 8625 8649
refl 8623
law 8651
subst 8650 52 1 4977 8652
subst 8626 8627 8558 8648 8653
spec 4984 8550 4985
subst 8621 8623 8558 8654 8655
refl 8618
law 8657
subst 8620 8612 8558 8656 8658
+ 1 8615
= 8616 8660
= 8614 1
* 51 8550
+ 7102 8663
* 51 8554
+ 7102 8665
= 8666 1
+ 51 8663
+ 51 8665
= 8669 216
= 8665 1
* 51 8549
+ 55 8672
* 51 8553
+ 717 8674
= 8675 1
+ 1 8672
+ 5 8674
= 8678 8
= 8674 1
* 51 8344
+ 55 8681
* 51 339
+ 717 8683
= 8684 1
+ 1 8681
+ 5 8683
= 8687 8
spec 56 8344 816
refl 8686
law 8690
subst 8688 8681 8344 8689 8691
+ 1 8683
= 8684 8693
refl 8682
law 8695
subst 8694 55 1 5487 8696
subst 8685 8686 8549 8692 8697
spec 6387 1 6388
spec 6386 8344 8699
subst 8680 8682 8549 8698 8700
refl 8677
law 8702
subst 8679 8672 8549 8701 8703
+ 1 8674
= 8675 8705
refl 8673
law 8707
subst 8706 55 1 5487 8708
subst 8676 8677 8550 8704 8709
spec 6386 8549 8699
subst 8671 8673 8550 8710 8711
refl 8668
law 8713
subst 8670 8663 8550 8712 8714
+ 1 8665
= 8666 8716
refl 8664
law 8718
subst 8717 7102 51 7117 8719
subst 8667 8668 8551 8715 8720
spec 7124 8550 7125
subst 8662 8664 8551 8721 8722
refl 8613
law 8724
subst 8661 8611 8551 8723 8725
subst 8617 8618 8559 8659 8726
spec 5087 1 5088
spec 5086 8551 8728
subst 8557 8613 8559 8727 8729
subst 8557 8559 8360 8610 8730
* 216 8362
* 5083 8365
= 8733 5084
= 8365 1
* 216 216
* 5083 5083
= 8737 1
+ 216 8549
spec 6976 8549 7570
* 1 216
+ 7122 8741
* 51 5083
* 5 5083
+ 8743 8744
= 8745 1
+ 216 8741
+ 5083 8744
= 8748 6975
= 8744 1
+ 52 8344
+ 4915 339
+ 1 339
= 8752 8753
refl 8751
law 8755
subst 8754 52 1 4977 8756
spec 4984 1 4985
subst 8750 8751 8549 8757 8758
refl 8747
law 8760
subst 8749 8741 8549 8759 8761
+ 1 8744
= 8745 8763
= 8743 1
+ 7102 717
= 8766 1
+ 51 55
+ 51 717
= 8769 216
refl 8768
law 8771
subst 8770 55 1 5487 8772
+ 1 717
= 8766 8774
refl 7123
law 8776
subst 8775 7102 51 7117 8777
subst 8767 8768 216 8773 8778
spec 7124 1 7125
subst 8765 7123 216 8779 8780
refl 8742
law 8782
subst 8764 7122 216 8781 8783
subst 8746 8747 8739 8762 8784
spec 5086 216 8728
subst 8738 8742 8739 8785 8786
subst 8738 8739 8551 8740 8787
* 216 193
* 5083 6
= 8790 5084
refl 8789
law 8792
subst 8791 193 216 7593 8793
* 1 6
= 8365 8795
refl 8362
law 8797
subst 8796 193 216 7593 8798
subst 8735 8789 8736 8794 8799
subst 8735 8736 8551 8788 8800
refl 8732
law 8802
subst 8734 8362 8551 8801 8803
* 1 8365
= 8366 8805
refl 8363
law 8807
subst 8806 193 216 7593 8808
subst 8548 8732 8552 8804 8809
subst 8548 8552 8360 8731 8810
refl 8364
law 8812
subst 8547 8363 8360 8811 8813
subst 8369 8529 8370 8546 8814
subst 8369 8370 8361 8528 8815
subst 8368 8364 8361 8816 8813
+ 51 216
+ 51 8549
* 8818 8819
+ 51 5083
+ 51 8553
* 8821 8822
= 8823 1
+ 1 8558
+ 51 8825
+ 8819 8826
+ 5 8560
+ 51 8828
+ 8822 8829
= 8830 1
+ 8549 8826
+ 51 8832
+ 8553 8829
+ 51 8834
= 8835 216
= 8834 1
+ 8344 8826
+ 1 8838
+ 339 8829
+ 5 8840
= 8841 8
= 8840 1
+ 8344 8825
+ 51 8844
+ 339 8828
+ 51 8846
= 8847 216
= 8846 1
spec 8582 8558 8583
subst 8849 8576 8358 8587 8850
refl 8845
law 8852
subst 8848 8844 8358 8851 8853
spec 8418 8825 8425
subst 8843 8845 8386 8854 8855
refl 8839
law 8857
subst 8842 8838 8386 8856 8858
spec 8589 8826 8590
subst 8837 8839 8387 8859 8860
subst 8837 8387 8360 8388 8861
refl 8833
law 8863
subst 8836 8832 8360 8862 8864
+ 8822 1
+ 51 8588
= 8866 8867
spec 6977 8549 6978
spec 8868 8826 8869
subst 8831 8833 8361 8865 8870
* 51 8819
* 216 8819
+ 8872 8873
* 51 8822
* 5083 8822
+ 8875 8876
= 8877 1
+ 8819 8873
+ 8822 8876
= 8880 8866
= 8876 1
+ 1 8354
+ 8819 8883
+ 5 8371
+ 8822 8885
= 8886 1
+ 8549 8883
+ 51 8888
+ 8553 8885
+ 51 8890
= 8891 216
= 8890 1
+ 8344 8883
+ 1 8894
+ 339 8885
+ 5 8896
= 8897 8
spec 8582 8354 8583
refl 8895
law 8900
subst 8898 8894 8558 8899 8901
spec 8589 8883 8590
subst 8893 8895 8825 8902 8903
refl 8889
law 8905
subst 8892 8888 8825 8904 8906
spec 8868 8883 8869
subst 8887 8889 8826 8907 8908
* 1 8819
+ 8872 8910
* 5 8822
+ 8875 8912
= 8913 1
+ 8819 8910
+ 8822 8912
= 8916 8866
= 8912 1
+ 52 8631
+ 4915 8633
= 8920 1
+ 1 8631
+ 5 8633
= 8923 8
refl 8922
law 8925
subst 8924 8631 8354 8640 8926
+ 1 8633
= 8920 8928
refl 8919
law 8930
subst 8929 52 1 4977 8931
subst 8921 8922 8883 8927 8932
spec 4984 8549 4985
subst 8918 8919 8883 8933 8934
refl 8915
law 8936
subst 8917 8910 8883 8935 8937
+ 1 8912
= 8913 8939
= 8875 1
+ 7102 8672
+ 7102 8674
= 8943 1
+ 51 8672
+ 51 8674
= 8946 216
refl 8945
law 8948
subst 8947 8672 8549 8701 8949
= 8943 8705
refl 8942
law 8952
subst 8951 7102 51 7117 8953
subst 8944 8945 8819 8950 8954
spec 7124 8549 7125
subst 8941 8942 8819 8955 8956
refl 8911
law 8958
subst 8940 8872 8819 8957 8959
subst 8914 8915 8884 8938 8960
spec 5086 8819 8728
subst 8882 8911 8884 8961 8962
subst 8882 8884 8826 8909 8963
refl 8879
law 8965
subst 8881 8873 8826 8964 8966
+ 1 8876
= 8877 8968
refl 8874
law 8970
subst 8969 8872 8819 8957 8971
subst 8878 8879 8827 8967 8972
* 8821 1
+ 55 5084
= 8974 8975
spec 5087 216 5088
spec 8976 8819 8977
subst 8824 8874 8827 8973 8978
subst 8824 8827 8361 8871 8979
* 193 1
s 8981
* 8818 8982
* 8821 8351
= 8984 8974
= 8351 1
+ 8549 51
+ 8553 51
= 8988 1
+ 51 8344
+ 1 8990
spec 6419 8344 6421
+ 8344 51
+ 1 8993
+ 339 51
+ 5 8995
= 8996 8
= 8416 8753
spec 15 8344 816
spec 8998 51 8999
refl 8994
law 9001
subst 8997 8993 8990 9000 9002
spec 8589 51 8590
subst 8989 8994 8991 9003 9004
subst 8989 8991 8819 8992 9005
s 8549
= 1 8988
+ 8549 0
s 9009
+ 8553 0
s 9011
= 9012 193
add0 8549
law 9014
refl 9010
law 9016
subst 9013 9009 8549 9015 9017
addS 8549 0
law 9019
subst 8989 9010 9007 9018 9020
refl 8987
law 9022
subst 9008 8987 9007 9021 9023
= 8351 193
= 8350 1
* 216 1
* 5083 5
= 9028 1
+ 55 8344
+ 717 339
= 9031 8753
refl 9030
law 9033
subst 9032 55 1 5487 9034
spec 5086 1 8728
subst 9029 9030 8549 9035 9036
= 8350 64
refl 8981
law 9039
subst 9038 193 216 7593 9040
subst 9026 9027 8549 9037 9041
refl 8982
law 9043
subst 9025 8981 8549 9042 9044
subst 8986 9007 8987 9024 9045
subst 8986 8987 8819 9006 9046
refl 8983
law 9048
subst 8985 8982 8819 9047 9049
* 1 8351
= 8352 9051
s 193
= 8349 1
+ 216 51
+ 5083 51
= 9056 1
+ 51 7574
+ 51 7542
= 9059 216
refl 9058
law 9061
subst 9060 7574 216 7576 9062
spec 6976 51 7570
subst 9057 9058 8818 9063 9064
s 216
= 1 9056
+ 216 0
s 9068
+ 5083 0
s 9070
= 9071 193
add0 216
law 9073
refl 9069
law 9075
subst 9072 9068 216 9074 9076
addS 216 0
law 9078
subst 9057 9069 9066 9077 9079
refl 9055
law 9081
subst 9067 9055 9066 9080 9082
= 8349 193
refl 9053
law 9085
subst 9084 193 216 7593 9086
subst 9054 9066 9055 9083 9087
subst 9054 9055 8818 9065 9088
* 9053 8982
refl 9090
law 9091
subst 9052 9053 8818 9089 9092
subst 8353 8983 8820 9050 9093
subst 8353 8820 8361 8980 9094
subst 8353 8361 8364 8817 9095
subst 8347 193 5 8348 9096
mp 8340 8341 9097
intro 9098
mp 8337 816 9099
intro 9100
gen 9101
mp 196 8330 9102
intro 9103
dne 9104
intro 9105
gen 9106
mp 347 8328 9107
intro 9108
spec 198 1 816
= 0 1
imp 9111 89
imp 229 9112
spec 189 0 816
spec 9113 1 9114
mp 229 9115 816
subst 1785 1 0 816 1787
mp 9111 9116 9117
intro 9118
mp 192 9110 9119
intro 9120
gen 9121
mp 338 9109 9122
intro 9123
imp 316 89
all 9125
= 3478 17
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 616 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
* 193 5
spec 300 9137 816
spec 9136 17 9138
imp 624 89
all 9140
imp 9141 89
spec 9140 1 816
imp 3485 624
* 381 1
+ 9145 5
= 9146 512
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 964 9151
imp 9152 89
imp 9153 973
all 9154
= 309 519
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 307 9160
imp 9161 89
= 519 318
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 307 9167
imp 9168 89
imp 9162 9169
all 9170
all 9171
spec 329 112 816
spec 9172 17 9173
spec 9155 5 9174
spec 9144 1 9175
mp 316 9176 816
mp 325 9143 9177
intro 9178
mp 9142 816 9179
intro 9180
gen 9181
mp 9126 9139 9182
intro 9183
dne 9184
gen 9185
gen 9186
gen 9187
mp 336 9124 9188
intro 9189
mp 315 816 3608
intro 9191
dne 9192
mp 307 816 9193
mp 313 816 816
intro 9195
intro 9196
mp 315 816 9197
intro 9198
dne 9199
spec 464 1 816
= 364 1
= 1 3621
subst 9203 309 127 816 3632
subst 9202 309 318 3633 9204
mp 319 9201 9205
intro 9206
mp 466 816 9207
intro 9208
gen 9209
mp 312 9200 9210
intro 9211
dne 9212
mp 322 9194 9213
intro 9214
intro 9215
gen 9216
gen 9217
gen 9218
gen 9219
mp 330 9190 9220
intro 9221
= 289 168
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 287 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 299 9232
all 9233
= 7 168
imp 9235 89
all 9236
imp 9237 89
+ 8331 5
= 9239 0
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9238 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
ind 299
+ 58 0
= 9251 0
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 220 9256
imp 9257 89
spec 9247 0 816
mp 220 816 7507
* 193 0
+ 9261 0
= 9262 0
spec 9253 0 816
* 6 0
+ 9265 0
= 9266 1
mul0 193
law 9268
add0 9261
law 9270
subst 9267 9261 0 9269 9271
mp 9263 9264 9272
intro 9273
mp 9255 9260 9274
intro 9275
mp 9258 9259 9276
intro 9277
mp 9249 9250 9278
+ 571 5
= 9280 283
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 6588 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
mp 293 816 816
intro 9291
intro 9292
mp 295 816 9293
intro 9294
dne 9295
+ 3673 5
= 9297 561
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 6683 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
= 6 283
imp 9308 89
s 168
+ 9310 1
= 9311 561
imp 9312 89
all 9313
imp 9314 89
+ 571 168
= 9316 283
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
spec 9305 6 816
imp 7541 89
= 1618 5
imp 9326 89
all 9327
imp 9328 89
imp 9325 9329
imp 2804 9330
spec 210 6 816
spec 9331 283 9332
mp 2754 9333 816
mp 9309 9334 816
mp 9315 816 9335
+ 288 6
= 9337 168
spec 9318 1 816
+ 568 168
= 9340 1
s 289
s 3655
= 9343 193
refl 9342
law 9345
subst 9344 289 17 816 9346
addS 288 5
law 9348
subst 9341 9342 168 9347 9349
mp 9338 9339 9350
intro 9351
mp 9320 9336 9352
intro 9353
mp 9323 9324 9354
intro 9355
mp 9307 816 9356
intro 9357
+ 571 0
= 9359 283
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 4432 9364
imp 9365 89
spec 9305 0 816
spec 220 112 816
mp 4432 816 9368
* 283 193
+ 9370 0
= 9371 168
spec 9361 193 816
+ 4103 0
= 9374 1
+ 288 283
= 3943 1
+ 64 1
+ 64 168
= 9378 9379
= 1 561
= 1 168
refl 6
law 9383
subst 9382 6 283 816 9384
refl 283
law 9386
subst 9381 283 6 9385 9387
+ 58 6
refl 9389
law 9390
subst 9380 6 283 9388 9391
subst 9377 9337 168 9350 9392
mulS 283 1
law 9394
add0 9370
law 9396
subst 9375 9370 9376 9395 9397
subst 9375 9376 168 9393 9398
mp 9372 9373 9399
intro 9400
mp 9363 9369 9401
intro 9402
mp 9366 9367 9403
intro 9404
mp 9307 816 9405
intro 9406
mp 9309 9358 9407
intro 9408
dne 9409
mp 9307 816 9410
intro 9411
gen 9412
mp 292 9296 9413
intro 9414
dne 9415
intro 9416
mp 295 816 3832
intro 9418
dne 9419
mp 287 9417 9420
mp 9290 816 9421
intro 9422
gen 9423
mp 298 816 9424
intro 9425
dne 9426
intro 9427
gen 9428
mp 9234 9279 9429
gen 9430
mp 301 9222 9431
intro 9432
= 8 283
imp 9434 89
all 9435
imp 9436 89
imp 9437 268
imp 229 9438
all 9439
imp 9440 272
imp 9441 89
imp 9442 89
imp 229 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 280 9448
all 9449
= 8 0
imp 9451 89
all 9452
imp 9453 89
imp 9454 268
imp 229 9455
all 9456
imp 9457 200
imp 9458 89
imp 9459 89
imp 229 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
ind 280
= 59 168
imp 9467 89
all 9468
imp 9469 89
imp 9454 9470
imp 229 9471
all 9472
imp 102 89
imp 9473 9474
imp 9475 89
imp 9476 89
imp 220 9477
imp 9478 89
spec 9463 193 816
= 216 0
imp 9481 89
all 9482
imp 9483 89
spec 181 0 816
imp 108 229
imp 225 9486
all 9487
spec 125 51 816
spec 9488 1 9489
spec 9487 0 9490
mp 229 9491 816
mp 9454 9492 816
mp 9484 9485 9493
intro 9494
dne 9495
intro 9496
intro 9497
gen 9498
mp 9473 816 9499
mp 102 9500 3460
intro 9501
mp 9476 9260 9502
intro 9503
mp 9479 9480 9504
intro 9505
mp 9465 9466 9506
= 8 561
imp 9508 89
all 9509
imp 9510 89
imp 9511 268
imp 229 9512
all 9513
imp 635 89
imp 9514 9515
imp 9516 89
imp 9517 89
imp 229 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
* 5 168
= 216 9524
imp 9525 89
all 9526
imp 9527 89
* 17 283
= 59 9529
imp 9530 89
all 9531
imp 9532 89
imp 9437 9533
imp 229 9534
all 9535
= 113 9524
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9536 9541
imp 9542 89
imp 9543 89
imp 9528 9544
imp 9545 89
spec 9521 8795 816
= 216 168
imp 9548 89
all 9549
imp 9550 89
spec 236 1 816
spec 235 6 9552
mp 229 9553 816
spec 220 5 816
mp 9551 9554 9555
mp 9528 816 9556
imp 9382 89
= 70 112
imp 9559 89
all 9560
imp 9561 89
= 70 148
imp 9563 89
all 9564
imp 9565 89
imp 9562 9566
spec 249 1 816
spec 248 5 9568
spec 9567 168 9569
imp 363 416
imp 229 9571
spec 9572 1 816
mp 229 9573 816
spec 251 17 1737
spec 209 168 1735
mp 9437 9576 816
mp 9558 9577 816
mp 287 9575 9578
mp 264 9574 9579
mp 268 9570 9580
mp 9533 816 9581
intro 9582
= 64 9524
spec 9531 5 816
= 6930 9529
subst 1785 1 168 816 1787
* 1 283
= 288 9588
spec 66 168 816
spec 9589 5 9590
subst 9586 168 1 9587 9591
mp 9584 9585 9592
intro 9593
mp 9533 816 9594
intro 9595
mp 9558 9583 9596
intro 9597
dne 9598
intro 9599
intro 9600
gen 9601
mp 9536 816 9602
= 8 9524
imp 9604 89
all 9605
imp 9606 89
spec 2509 1 2510
spec 4373 8795 9608
mp 121 9609 816
spec 259 1 816
spec 258 6 9611
mp 9551 9612 9555
mp 9607 9610 9613
mp 9540 9603 9614
intro 9615
mp 9543 9557 9616
intro 9617
mp 9546 9547 9618
intro 9619
intro 9620
mp 121 816 816
intro 9622
intro 9623
mp 273 816 9624
intro 9625
dne 9626
mp 121 9621 9627
intro 9628
mp 271 816 816
intro 9630
intro 9631
mp 273 816 9632
intro 9633
dne 9634
mp 271 9629 9635
intro 9636
mp 274 816 816
intro 9638
intro 9639
mp 276 816 9640
intro 9641
dne 9642
mp 274 9637 9643
intro 9644
mp 276 816 2711
intro 9646
dne 9647
mp 229 9645 9648
intro 9649
mp 277 9650 816
mp 9523 816 9651
intro 9652
gen 9653
mp 279 816 9654
intro 9655
dne 9656
intro 9657
gen 9658
mp 9450 9507 9659
gen 9660
mp 282 9433 9661
intro 9662
+ 4918 1
= 9664 69
imp 9665 89
all 9666
imp 9667 89
= 25 4918
imp 9669 89
all 9670
imp 9671 89
= 113 5771
imp 9673 89
all 9674
imp 9675 89
+ 5771 1
= 9677 5
imp 9678 89
all 9679
imp 9680 89
imp 9681 121
imp 9676 9682
spec 4374 4915 4375
spec 9683 59 9684
= 5 4915
spec 4214 4915 4215
= 1 4918
refl 4915
law 9689
subst 9688 4915 5 4941 9690
mp 9686 9687 9691
mp 9672 9685 9692
= 9677 148
imp 9694 89
all 9695
imp 9696 89
imp 229 9697
imp 6614 9698
= 147 5782
imp 9700 89
all 9701
imp 9702 89
imp 108 9703
imp 4424 9704
all 9705
= 2205 112
imp 9707 89
all 9708
imp 9709 89
* 364 17
+ 9711 1
= 9712 148
imp 9713 89
all 9714
imp 9715 89
imp 108 9716
imp 9710 9717
all 9718
all 9719
spec 157 5 816
spec 9720 5 9721
spec 9706 51 9722
spec 9699 1 9723
mp 2746 9724 2748
mp 229 9725 816
mp 9668 9693 9726
intro 9727
gen 9728
gen 9729
mp 260 9663 9730
intro 9731
+ 7544 1
= 9733 7542
imp 9734 89
all 9735
imp 9736 89
= 5649 18
imp 9738 89
all 9739
imp 9740 89
imp 9741 4371
all 9742
spec 166 5 816
spec 9743 1 9744
spec 164 51 9745
= 169 7542
imp 9747 89
all 9748
imp 9749 89
= 9733 168
imp 9751 89
all 9752
imp 9753 89
+ 5934 1
= 9755 283
imp 9756 89
all 9757
imp 9758 89
= 9755 5
imp 9760 89
all 9761
imp 9762 89
imp 2804 9763
imp 9759 9764
+ 5096 1
= 9766 17
imp 9767 89
all 9768
imp 9769 89
= 9766 5
imp 9771 89
all 9772
imp 9773 89
imp 108 9774
imp 9770 9775
all 9776
spec 125 7542 816
spec 9777 6 9778
spec 9765 7574 9779
= 7542 6
imp 7546 9763
spec 110 7542 816
spec 9782 6 9783
subst 9382 6 5083 7563 9384
subst 7546 5083 6 9785 7543
mp 9781 9784 9786
mp 9754 9780 9787
= 7 7542
imp 9789 89
all 9790
imp 9791 89
= 665 168
imp 9793 89
all 9794
imp 9795 89
imp 186 2804
imp 9796 9797
spec 2813 193 2814
spec 9798 7574 9799
mp 173 9800 816
= 193 7574
imp 7573 186
spec 110 193 816
spec 9803 7574 9804
subst 7577 7574 216 7576 7591
subst 7573 216 7574 9806 7593
mp 9802 9805 9807
mp 9792 9801 9808
mp 9750 9788 9809
mp 9737 9746 9810
intro 9811
gen 9812
gen 9813
mp 253 9732 9814
intro 9815
= 5428 348
imp 9817 89
all 9818
imp 9819 89
* 112 64
= 9821 69
spec 9818 64 816
* 127 5581
= 9824 1
* 238 5
* 5782 17
= 9827 6930
refl 9826
law 9829
subst 9828 238 17 816 9830
= 1 9827
spec 6291 1 6292
spec 5817 5 9833
subst 9832 9826 9821 9834 9830
subst 9825 9826 69 9831 9835
mp 9822 9823 9836
intro 9837
mp 9820 816 9838
intro 9839
gen 9840
mp 241 816 9841
intro 9842
dne 9843
intro 9844
gen 9845
gen 9846
gen 9847
mp 250 9816 9848
intro 9849
+ 7102 1
= 9851 69
imp 9852 89
all 9853
imp 9854 89
= 216 7102
imp 9856 89
all 9857
imp 9858 89
= 9851 5
imp 9860 89
all 9861
imp 9862 89
imp 9863 229
imp 9859 9864
spec 9488 7102 9489
spec 9865 59 9866
= 51 7102
= 51 1
imp 9869 229
spec 110 51 816
spec 9870 7102 9871
= 1 7102
refl 7102
law 9874
subst 9873 7102 51 7117 9875
mp 9868 9872 9876
mp 9859 9867 9877
= 9851 148
imp 9879 89
all 9880
imp 9881 89
imp 229 9882
imp 493 9883
= 4443 5782
imp 9885 89
all 9886
imp 9887 89
imp 108 9888
imp 359 9889
all 9890
spec 4458 5 4459
spec 9891 51 9892
spec 9884 1 9893
mp 225 9894 816
mp 229 9895 816
mp 9855 9878 9896
intro 9897
intro 9898
gen 9899
gen 9900
mp 237 9850 9901
intro 9902
imp 97 220
spec 175 0 816
spec 9904 1 9905
mp 97 9906 6570
gen 9907
mp 221 9903 9908
intro 9909
spec 2813 1 2814
spec 6564 5 9911
spec 3186 1 3187
mp 108 9913 816
mp 187 9914 816
mp 186 9912 9915
mp 204 9916 816
mp 2795 2796 9917
intro 9918
dne 9919
intro 9920
intro 9921
gen 9922
gen 9923
mp 215 9910 9924
intro 9925
mp 192 9110 816
= 562 112
imp 9928 89
all 9929
imp 9930 89
spec 9929 1 816
+ 561 5
= 9933 1
= 1 133
refl 135
law 9936
subst 9935 135 17 816 9937
subst 4732 17 135 9938 4739
= 9933 128
+ 51 2516
+ 112 193
+ 127 6
= 1 9943
= 9943 1
+ 112 216
+ 127 5083
= 9947 1
+ 51 113
+ 51 2310
= 9950 216
spec 5321 1 5322
refl 9949
law 9953
subst 9951 113 2516 9952 9954
+ 127 216
+ 51 128
= 9956 9957
spec 5333 51 5334
spec 9958 1 9959
subst 9948 9949 9941 9955 9960
= 9943 128
refl 9942
law 9963
subst 9962 193 216 7593 9964
subst 9945 9946 9941 9961 9965
subst 9944 9942 9941 9966 9964
+ 5726 1
+ 5064 5
= 9969 1
+ 5064 1
= 9971 9957
spec 6977 112 6978
spec 9972 1 9973
subst 9970 9949 9941 9955 9974
= 9933 13
refl 665
law 9977
subst 9976 283 5726 5952 9978
subst 9934 9968 9941 9975 9979
subst 9934 9941 9942 9967 9980
subst 9940 193 5 8348 9981
subst 9934 135 17 9939 9982
mp 6559 9932 9983
intro 9984
mp 9931 816 9985
intro 9986
gen 9987
mp 196 9927 9988
intro 9989
dne 9990
mp 6562 816 9991
intro 9992
= 112 1
= 112 113
= 1 5938
refl 7549
law 9997
subst 9996 7549 17 7965 9998
subst 9995 0 1 9117 9999
subst 9994 25 5 816 10000
mp 37 816 10001
intro 10002
dne 10003
mp 6562 816 10004
intro 10005
mp 192 9993 10006
intro 10007
dne 10008
mp 6562 816 10009
intro 10010
gen 10011
mp 107 816 10012
intro 10013
dne 10014
intro 10015
intro 10016
gen 10017
gen 10018
mp 211 9926 10019
intro 10020
imp 186 89
= 8 168
imp 10023 89
all 10024
imp 10025 89
imp 10022 10026
all 10027
imp 206 10028
all 10029
imp 97 89
imp 10031 9454
all 10032
ind 206
mp 97 816 6570
intro 10035
dne 10036
intro 10037
gen 10038
mp 10033 10034 10039
= 25 283
imp 10041 89
all 10042
imp 10043 89
spec 175 1 816
spec 174 17 10045
imp 9515 363
spec 10047 1 816
= 562 6
imp 10049 89
all 10050
imp 10051 89
imp 635 10052
spec 175 17 816
spec 10053 1 10054
mp 121 10055 816
subst 1666 193 5 8348 10056
mp 6562 816 10057
intro 10058
mp 272 10048 10059
mp 264 10046 10060
subst 9511 193 5 8348 10061
mp 10044 816 10062
intro 10063
gen 10064
mp 196 9927 10065
intro 10066
dne 10067
mp 10026 816 10068
intro 10069
spec 97 6 816
subst 9437 0 1 9117 10071
mp 10026 816 10072
intro 10073
mp 192 10070 10074
intro 10075
dne 10076
intro 10077
gen 10078
intro 10079
gen 10080
mp 10030 10040 10081
mp 207 10021 10082
intro 10083
= 193 0
imp 10085 89
= 6 193
imp 10087 89
all 10088
imp 10089 89
imp 10086 10090
imp 198 10091
all 10092
= 0 0
imp 10094 89
= 0 193
imp 10096 89
all 10097
imp 10098 89
imp 10095 10099
ind 198
refl 0
law 10102
mp 10094 816 10103
intro 10104
dne 10105
intro 10106
mp 10100 10101 10107
= 193 193
spec 10088 1 816
refl 193
law 10111
mp 10109 10110 10112
intro 10113
intro 10114
intro 10115
gen 10116
mp 10093 10108 10117
mp 199 10084 10118
intro 10119
mp 186 9912 816
spec 110 1 816
spec 109 5 10122
subst 3217 5 1 816 3219
mp 1785 10123 10124
mp 204 10121 10125
mp 2795 2796 10126
intro 10127
intro 10128
gen 10129
gen 10130
mp 190 10120 10131
intro 10132
nz 1
law 10134
+ 5 193
= 10136 7547
+ 1 6
= 10138 7579
= 6 0
imp 10139 10140
+ 1 168
= 10142 13
= 168 5
imp 10143 10144
all 10145
spec 46 193 816
spec 10146 0 10147
spec 10141 5 10148
+ 17 6
= 10150 1
= 1 7549
refl 7547
law 10153
subst 10152 7547 5 7553 10154
subst 7525 5 7547 10155 816
+ 17 5083
= 10157 1
+ 17 216
= 10159 7535
spec 5174 51 5175
spec 10160 1 10161
subst 10158 6418 7522 7533 10162
= 10150 25
refl 10136
law 10165
subst 10164 193 216 7593 10166
subst 10151 6417 7522 10163 10167
subst 10151 7522 7 7568 10168
subst 10151 7 7547 10156 10169
mp 10137 10149 10170
mp 10085 10135 10171
mp 89 816 10172
intro 10173
gen 10174
mp 179 816 10175
intro 10176
dne 10177
intro 10178
gen 10179
mp 182 10133 10180
intro 10181
spec 9794 1 816
+ 283 5
= 10184 193
= 1 135
refl 25
law 10187
subst 10186 25 5 816 10188
subst 3217 5 25 10189 3219
= 10184 1
+ 51 42
s 25
= 1 1526
= 1526 1
+ 42 51
+ 5 112
+ 10197 51
= 10198 1
+ 1 7526
spec 6419 17 6421
+ 1 7544
+ 5 5934
= 10203 8
refl 10202
law 10205
subst 10204 7544 7526 7960 10206
+ 10197 1
= 10208 5172
spec 22 17 4864
spec 10209 51 10210
subst 10199 10202 10200 10207 10211
subst 10199 10200 10192 10201 10212
s 42
= 1 10198
+ 42 0
s 10216
+ 10197 0
s 10218
= 10219 193
add0 42
law 10221
refl 10217
law 10223
subst 10220 10216 42 10222 10224
addS 42 0
law 10226
subst 10199 10217 10214 10225 10227
refl 10196
law 10229
subst 10215 10196 10214 10228 10230
= 1526 193
spec 2517 1 2518
refl 10193
law 10234
subst 10232 25 42 10233 10235
subst 10195 10214 10196 10231 10236
subst 10195 10196 10192 10213 10237
subst 10194 10193 10192 10238 10235
+ 5726 5
= 10240 1
+ 51 135
= 10242 216
refl 7535
law 10244
subst 10243 25 42 10233 10245
= 9968 9949
spec 6977 17 6978
spec 10247 1 10248
subst 10241 7535 10192 10246 10249
= 10184 13
refl 169
law 10252
subst 10251 168 7526 7975 10253
subst 10191 7534 10192 10250 10254
subst 10191 10192 10193 10239 10255
subst 10185 25 5 10190 10256
mp 170 10183 10257
intro 10258
mp 9796 816 10259
intro 10260
gen 10261
mp 107 816 10262
intro 10263
dne 10264
intro 10265
gen 10266
gen 10267
mp 176 10182 10268
intro 10269
spec 130 1 816
+ 113 5
= 10272 18
= 5649 113
= 2310 112
imp 10274 10275
= 2152 8
= 2151 5
imp 10277 10278
all 10279
spec 40 113 816
spec 10280 17 10281
spec 10276 5 10282
+ 2310 17
= 10284 1
+ 1 10197
+ 133 5
= 1 10287
= 10287 1
+ 17 127
+ 10290 5
= 10291 1
+ 5 2516
spec 32 112 5190
+ 17 2310
= 10295 25
refl 5172
law 10297
subst 10296 113 2516 9952 10298
+ 10290 1
+ 17 128
= 10300 10301
spec 4821 112 4822
spec 10302 1 10303
subst 10292 5172 10293 10299 10304
subst 10292 10293 10286 10294 10305
= 10287 13
spec 5321 5 5322
refl 159
law 10309
subst 10307 135 10197 10308 10310
subst 10289 10208 10286 10306 10311
subst 10288 159 10286 10312 10310
+ 2516 5
+ 5 127
+ 10315 17
= 10316 1
+ 1 135
+ 5 133
= 10319 8
refl 10318
law 10321
subst 10320 135 10197 10308 10322
+ 10315 1
= 10324 5342
spec 22 112 4864
spec 10325 5 10326
subst 10317 10318 10286 10323 10327
= 10284 42
refl 10272
law 10330
subst 10329 113 2516 9952 10331
subst 10285 10314 10286 10328 10332
subst 10285 10286 159 10313 10333
subst 10285 159 18 816 10334
mp 10273 10283 10335
mp 114 10271 10336
intro 10337
mp 132 816 10338
intro 10339
gen 10340
mp 162 816 10341
intro 10342
dne 10343
intro 10344
gen 10345
gen 10346
gen 10347
mp 167 10270 10348
intro 10349
* 364 112
+ 10351 1
= 10352 146
imp 10353 89
all 10354
imp 10355 89
* 512 127
+ 10357 1
= 10358 10351
imp 10359 89
all 10360
imp 10361 89
+ 5557 5428
+ 10351 10363
= 10364 146
spec 10360 10363 816
+ 5582 64
+ 10357 10367
= 10368 6075
= 1 4702
refl 475
law 10371
subst 10370 475 127 816 10372
subst 3623 127 475 10373 3625
* 4702 5
+ 5582 10375
+ 10357 10376
* 4702 1
= 10377 10378
= 1 2310
refl 113
law 10381
subst 10380 113 17 816 10382
subst 4732 17 113 10383 4739
= 10377 1
+ 5557 5697
+ 4745 10386
+ 64 10387
* 475 113
* 4702 2310
= 1 10390
= 10390 1
+ 5 364
* 10393 2516
+ 17 512
* 10395 10315
= 10396 1
+ 64 5557
+ 4745 5697
+ 10398 10399
+ 5581 5582
* 127 512
+ 4764 10402
+ 10401 10403
= 10404 1
+ 5557 10399
+ 64 10406
+ 5582 10403
+ 5581 10408
= 10409 5600
+ 5582 4791
+ 4764 6962
= 10411 10412
spec 8019 4745 8020
spec 10413 5697 10414
refl 10407
law 10416
subst 10410 10406 10387 10415 10417
+ 10401 1
+ 5581 6962
= 10419 10420
spec 5717 5557 5718
spec 10421 10399 10422
subst 10405 10407 10388 10418 10423
* 5 2516
* 364 2516
+ 10425 10426
* 17 10315
* 512 10315
+ 10428 10429
= 10430 1
+ 10398 10426
+ 10401 10429
= 10433 10419
= 10429 1
+ 5080 10351
+ 5401 10357
= 10437 1
+ 4745 10351
+ 4764 10357
= 10440 4791
spec 5408 112 5409
refl 10439
law 10443
subst 10441 10351 5697 10442 10444
+ 1 10357
= 10437 10446
refl 10436
law 10448
subst 10447 5080 4745 5410 10449
subst 10438 10439 10399 10445 10450
* 512 8
+ 5401 5407
= 10452 10453
* 519 8
* 519 5
+ 10456 8163
= 10455 10457
all 10458
spec 74 364 816
spec 10459 1 10460
spec 10454 112 10461
subst 10435 10436 10399 10451 10462
refl 10432
law 10464
subst 10434 10426 10399 10463 10465
+ 1 10429
= 10430 10467
= 10428 1
+ 59 5557
+ 69 5582
= 10471 7839
refl 10470
law 10473
subst 10472 59 64 7022 10474
spec 4932 1 4933
spec 72 112 10476
subst 10469 10470 10398 10475 10477
refl 10427
law 10479
subst 10468 10425 10398 10478 10480
subst 10431 10432 10400 10466 10481
* 10395 1
+ 70 5407
= 10483 10484
* 135 1
+ 238 59
= 10486 10487
all 10488
spec 80 5 816
spec 10489 364 10490
spec 10485 2516 10491
subst 10397 10427 10400 10482 10492
subst 10397 10400 10388 10424 10493
* 10393 113
* 10395 2310
= 10496 10483
refl 10495
law 10498
subst 10497 113 2516 9952 10499
* 1 2310
= 10390 10501
spec 5026 5 5027
refl 10389
law 10504
subst 10502 475 10393 10503 10505
subst 10392 10495 10394 10500 10506
subst 10392 10394 10388 10494 10507
subst 10391 10389 10388 10508 10505
+ 4745 5557
+ 64 10510
+ 5697 10511
+ 4764 5582
+ 5581 10513
+ 10402 10514
= 10515 1
+ 5697 10510
+ 64 10517
+ 10402 10513
+ 5581 10519
= 10520 5600
= 10519 1
+ 5697 5557
+ 4745 10523
+ 10402 5582
+ 4764 10525
= 10526 4791
+ 10402 1
+ 1 10402
= 10528 10529
spec 15 5697 816
spec 10530 5557 10531
refl 10524
law 10533
subst 10527 10523 10386 10532 10534
+ 10402 4791
+ 4764 10528
= 10536 10537
* 364 519
+ 10539 8
+ 10539 1
+ 5 10541
= 10540 10542
all 10543
spec 34 5697 816
spec 10544 4745 10545
spec 10538 5557 10546
subst 10522 10524 10387 10535 10547
refl 10518
law 10549
subst 10521 10517 10387 10548 10550
+ 10402 5600
+ 5581 10528
= 10552 10553
spec 10544 64 10545
spec 10554 10510 10555
subst 10516 10518 10388 10551 10556
* 475 1
+ 5557 10558
+ 5697 10559
+ 10402 10376
= 10561 10528
= 10376 1
+ 64 4745
+ 5557 10564
+ 5581 4764
+ 5582 10566
= 10567 1
+ 5557 4745
+ 64 10569
+ 5582 4764
+ 5581 10571
= 10572 5600
spec 7840 4745 7841
refl 10570
law 10575
subst 10573 10569 10510 10574 10576
+ 5582 5600
= 10578 10420
spec 8019 64 8020
spec 10579 4745 10580
subst 10568 10570 10511 10577 10581
= 10376 6962
= 10375 1
* 10393 1
* 10395 5
= 10586 1
+ 59 5080
+ 69 5401
= 10589 1
+ 64 5080
+ 5581 5401
= 10592 5600
refl 10591
law 10594
subst 10593 5080 4745 5410 10595
= 10589 5414
refl 10588
law 10598
subst 10597 59 64 7022 10599
subst 10590 10591 10564 10596 10600
spec 10485 1 10491
subst 10587 10588 10564 10601 10602
= 10375 64
refl 10558
law 10605
subst 10604 475 10393 10503 10606
subst 10584 10585 10564 10603 10607
refl 10559
law 10609
subst 10583 10558 10564 10608 10610
subst 10563 10565 10511 10582 10611
refl 10560
law 10613
subst 10562 10559 10511 10612 10614
+ 1 10376
= 10377 10616
+ 10351 10559
refl 10618
law 10619
subst 10617 10351 5697 10442 10620
subst 10385 10560 10512 10615 10621
subst 10385 10512 10388 10557 10622
subst 10385 10388 10389 10509 10623
subst 10379 113 17 10384 10624
subst 10369 475 127 10374 10625
mp 10365 10366 10626
intro 10627
mp 10362 816 10628
intro 10629
gen 10630
mp 116 816 10631
intro 10632
dne 10633
mp 10356 816 10634
intro 10635
gen 10636
mp 131 816 10637
intro 10638
dne 10639
intro 10640
intro 10641
gen 10642
gen 10643
gen 10644
gen 10645
mp 158 10350 10646
intro 10647
+ 364 112
+ 10649 1
= 10650 133
imp 10651 89
all 10652
imp 10653 89
+ 512 127
+ 10655 1
= 10656 10649
imp 10657 89
all 10658
imp 10659 89
+ 10649 8
= 10661 133
spec 10658 8 816
+ 10655 18
= 10664 2516
+ 4702 1
= 10664 10666
= 10664 1
+ 112 364
+ 5 10669
+ 1 10670
+ 475 113
+ 4702 2310
= 1 10673
= 10673 1
+ 10393 2516
+ 10395 10315
= 10677 1
+ 1 10669
+ 5 10679
spec 32 10669 5190
+ 364 2516
+ 5 10682
+ 512 10315
+ 17 10684
= 10685 25
= 10684 1
+ 1 10649
+ 5 10655
= 10689 8
spec 5026 112 5027
refl 10688
law 10692
subst 10690 10649 10669 10691 10693
+ 512 8
+ 5 2217
= 10695 10696
+ 519 8
+ 5 2232
= 10698 10699
all 10700
spec 34 364 816
spec 10701 1 10702
spec 10697 112 10703
subst 10687 10688 10679 10694 10704
refl 10683
law 10706
subst 10686 10682 10679 10705 10707
+ 10395 1
+ 17 2217
= 10709 10710
spec 4821 364 4822
spec 10711 2516 10712
subst 10678 10683 10680 10708 10713
subst 10678 10680 10671 10681 10714
+ 10393 113
+ 10395 2310
= 10717 10709
refl 10716
law 10719
subst 10718 113 2516 9952 10720
+ 1 2310
= 10673 10722
refl 10672
law 10724
subst 10723 475 10393 10503 10725
subst 10675 10716 10676 10721 10726
subst 10675 10676 10671 10715 10727
subst 10674 10672 10671 10728 10725
+ 10669 13
+ 127 512
+ 10731 4873
= 10732 1
+ 1 10393
+ 112 10734
+ 5 10395
+ 127 10736
= 10737 1
+ 112 10393
+ 1 10739
+ 127 10395
+ 5 10741
= 10742 8
+ 127 25
= 10744 10301
spec 5333 5 5334
spec 10745 364 10746
refl 10740
law 10748
subst 10743 10739 10670 10747 10749
spec 5343 10393 5344
subst 10738 10740 10671 10750 10751
+ 364 13
+ 112 10753
+ 512 4873
+ 127 10755
= 10756 128
= 10755 1
+ 1 475
+ 5 4702
= 10760 8
refl 10759
law 10762
subst 10761 475 10393 10503 10763
spec 10697 5 10703
subst 10758 10759 10734 10764 10765
refl 10754
law 10767
subst 10757 10753 10734 10766 10768
+ 10731 1
+ 127 2217
= 10770 10771
+ 475 1
= 10773 5330
all 10774
spec 23 112 816
spec 10775 364 10776
spec 10772 13 10777
subst 10733 10754 10735 10769 10778
subst 10733 10735 10671 10752 10779
+ 10669 8
+ 10731 18
= 10782 10770
refl 10781
law 10784
subst 10783 8 13 5132 10785
+ 1 18
= 10664 10787
refl 10661
law 10789
subst 10788 10649 10669 10691 10790
subst 10668 10781 10730 10786 10791
subst 10668 10730 10671 10780 10792
subst 10668 10671 10672 10729 10793
subst 10667 113 17 10384 10794
subst 10665 475 127 10374 10795
mp 10662 10663 10796
intro 10797
mp 10660 816 10798
intro 10799
gen 10800
mp 116 816 10801
intro 10802
dne 10803
mp 10654 816 10804
intro 10805
gen 10806
mp 131 816 10807
intro 10808
dne 10809
intro 10810
intro 10811
gen 10812
gen 10813
gen 10814
gen 10815
mp 145 10648 10816
intro 10817
= 5341 17
spec 9708 8 816
+ 364 18
= 10821 1
= 10821 13
= 1 2151
subst 10824 2310 112 816 2317
refl 112
law 10826
subst 6761 112 2310 10825 10827
+ 1 10315
+ 2151 5
= 1 10830
= 10830 1
+ 2513 5
= 10833 1
+ 5 3657
spec 32 127 5190
+ 17 475
= 10837 25
spec 5097 1 5098
refl 5342
law 10840
subst 10838 128 3657 10839 10841
+ 2513 1
+ 17 2205
= 10843 10844
spec 4821 127 4822
spec 10845 1 10846
subst 10834 5342 10835 10842 10847
subst 10834 10835 10829 10836 10848
= 10830 13
spec 5097 5 5098
refl 5649
law 10852
subst 10850 2310 10315 10851 10853
subst 10832 10324 10829 10849 10854
subst 10831 5649 10829 10855 10853
+ 127 13
+ 364 4873
= 10858 1
+ 5 2151
= 10860 8
refl 10722
law 10862
subst 10861 2310 10315 10851 10863
all 10697
spec 34 127 816
spec 10865 1 10866
spec 5332 5 10867
subst 10859 10722 10829 10864 10868
= 10821 2205
refl 5341
law 10871
subst 10870 8 13 5132 10872
subst 10822 10857 10829 10869 10873
subst 10822 10829 5649 10856 10874
subst 10823 2310 112 10828 10875
subst 10822 113 17 10384 10876
mp 10819 10820 10877
intro 10878
mp 9710 816 10879
intro 10880
gen 10881
mp 116 816 10882
intro 10883
dne 10884
mp 4371 816 10885
intro 10886
gen 10887
mp 116 816 10888
intro 10889
dne 10890
intro 10891
intro 10892
gen 10893
gen 10894
gen 10895
mp 126 10818 10896
intro 10897
= 7547 1
spec 106 0 816
= 7549 1
subst 10901 5 1 816 7553
mp 10899 10900 10902
intro 10903
intro 10904
gen 10905
gen 10906
mp 111 10898 10907
intro 10908
= 7574 193
spec 100 51 816
= 1 6
subst 10912 193 216 7593 10112
subst 7578 216 193 10913 7576
mp 10910 10911 10914
intro 10915
gen 10916
mp 103 10909 10917
intro 10918
spec 95 1 816
spec 3 1 816
mp 3 10920 10921
intro 10922
gen 10923
mp 98 10919 10924
intro 10925
= 7579 1
spec 90 0 816
mp 10927 10928 7583
intro 10929
gen 10930
mp 93 10926 10931
intro 10932
* 69 193
* 5 193
* 17 10935
= 10934 10936
imp 84 10937
all 10938
* 59 0
* 1 0
* 5 10941
= 10940 10942
ind 84
* 69 0
= 10945 1
* 5 0
* 17 0
= 10948 70
= 1 10947
mul0 1
law 10951
refl 10941
law 10953
subst 10950 10941 0 10952 10954
refl 10947
law 10956
subst 10949 0 10941 10955 10957
= 1 10948
mul0 5
law 10960
subst 10959 10947 0 10961 10957
subst 9111 10947 10942 10958 10962
mul0 59
law 10964
subst 10946 0 10942 10963 10965
mp 10943 10944 10966
* 348 6
= 10968 1
+ 82 69
* 348 5
+ 10971 348
= 10972 1
+ 83 69
+ 8270 348
= 10975 1
+ 59 5
* 17 10977
+ 69 17
* 112 10979
= 10980 238
* 17 6
= 1 10982
mulS 5 1
law 10984
refl 10935
law 10986
subst 10983 10935 10977 10985 10987
refl 10978
law 10989
subst 10981 10977 10935 10988 10990
= 1 10980
+ 69 1
* 112 10993
+ 8270 238
= 10994 10995
spec 5785 59 5786
spec 10996 5 10997
subst 10992 10978 10974 10998 10990
subst 10976 10978 10936 10991 10999
= 10972 7327
refl 10970
law 11002
subst 11001 82 83 816 11003
subst 10973 10974 10936 11000 11004
mulS 69 1
law 11006
subst 10969 10970 10936 11005 11007
intro 11008
gen 11009
mp 10939 10967 11010
gen 11011
gen 11012
mp 87 10933 11013
intro 11014
* 1020 5
= 11016 1
* 1 18
* 5 1020
= 11019 1
+ 6930 64
+ 5557 5581
= 11022 1
+ 70 64
+ 148 5581
+ 148 1
= 11025 11026
spec 66 1 816
spec 65 5 11028
refl 11024
law 11030
subst 11027 64 59 11029 11031
+ 1 5581
= 11022 11033
spec 65 17 11028
refl 11021
law 11036
subst 11034 6930 70 11035 11037
subst 11023 11024 77 11032 11038
* 5 113
+ 5557 59
= 11040 11041
spec 73 17 4969
spec 11042 5 11043
subst 11020 11021 77 11039 11044
* 1020 1
* 1 1020
= 11046 11047
spec 66 18 816
spec 11048 1 11049
subst 11017 11018 77 11045 11050
gen 11051
gen 11052
gen 11053
mp 81 11015 11054
intro 11055
* 17 10136
* 17 193
+ 69 11058
= 11057 11059
imp 72 11060
all 11061
* 5 7579
+ 59 10947
= 11063 11064
ind 72
* 17 7547
= 11067 1
= 69 1
+ 59 0
+ 69 0
= 11071 10993
refl 11070
law 11073
subst 11072 0 10947 10962 11074
= 1 11071
add0 59
law 11077
subst 11076 11070 59 11078 11074
subst 11069 11070 11064 11075 11079
= 11067 70
refl 11063
law 11082
subst 11081 7579 1 7583 11083
subst 11068 59 11064 11080 11084
mp 11065 11066 11085
* 112 10150
= 11087 1
* 17 9
* 112 773
= 11090 1
+ 68 17
* 112 18
+ 11093 112
= 11094 1
+ 71 17
+ 348 148
+ 11097 112
= 11098 1
+ 70 17
+ 69 11100
+ 148 112
+ 348 11102
+ 348 1
= 11103 11104
* 112 6
= 1 11106
mulS 17 1
law 11108
refl 11058
law 11110
subst 11107 11058 11100 11109 11111
refl 11101
law 11113
subst 11105 11100 11058 11112 11114
+ 11097 1
+ 348 11026
= 11116 11117
+ 5552 5
+ 11119 1
+ 5552 8
= 11120 11121
all 11122
spec 23 69 816
spec 11123 70 11124
spec 11118 17 11125
subst 11099 11101 11059 11115 11126
= 11094 2516
refl 11092
law 11129
subst 11128 68 71 816 11130
subst 11095 11096 11059 11127 11131
mulS 17 8
law 11133
subst 11091 11092 11059 11132 11134
= 11087 238
addS 5 1
law 11137
refl 11057
law 11139
subst 11136 10136 9 11138 11140
subst 11088 11089 11059 11135 11141
intro 11142
gen 11143
mp 11062 11086 11144
gen 11145
gen 11146
mp 75 11056 11147
intro 11148
= 10935 9137
imp 65 11150
all 11151
= 10941 48
ind 65
= 10947 1
* 0 5
= 1 11156
spec 49 1 816
refl 48
law 11159
subst 11157 48 0 11158 11160
subst 11155 0 48 11161 10952
mp 11153 11154 11162
= 10982 1
= 10979 1
+ 64 5
* 6 17
= 1 11167
spec 62 1 816
spec 61 5 11169
refl 9137
law 11171
subst 11168 9137 11166 11170 11172
= 10979 42
refl 10977
law 11175
subst 11174 59 64 816 11176
subst 11165 11166 9137 11173 11177
subst 11164 10977 9137 11178 10985
intro 11179
gen 11180
mp 11152 11163 11181
gen 11182
mp 67 11149 11183
intro 11184
* 6 193
+ 10935 193
= 11186 11187
imp 61 11188
all 11189
+ 10941 0
= 9261 11191
ind 61
= 9265 1
+ 10947 0
= 1 11195
add0 10941
law 11197
refl 11191
law 11199
subst 11196 11191 10941 11198 11200
subst 9111 10941 11191 11201 10955
subst 11194 0 11191 11202 9269
mp 11192 11193 11203
* 168 6
= 11205 1
+ 7804 168
= 11207 1
+ 60 6
+ 69 5
+ 11210 168
= 11211 1
+ 60 5
s 11213
+ 11210 17
s 11215
= 11216 1
+ 10977 1
s 11218
+ 10979 5
s 11220
= 11221 1
+ 10977 193
+ 10979 6
= 11224 10138
refl 11223
law 11226
subst 11225 10977 10935 10988 11227
= 1 11224
addS 10977 1
law 11230
subst 11229 11223 11219 11231 11227
subst 11222 11223 11187 11228 11232
= 11216 193
+ 11210 1
+ 10993 5
= 11235 11236
+ 445 1
+ 11104 5
= 11238 11239
all 11240
spec 29 59 816
spec 11241 1 11242
spec 11237 5 11243
refl 11214
law 11245
subst 11234 11213 11218 11244 11246
subst 11217 11219 11187 11233 11247
addS 60 5
law 11249
subst 11212 11214 11187 11248 11250
= 11207 10142
subst 11252 58 60 816 9391
subst 11208 11209 11187 11251 11253
mulS 6 1
law 11255
subst 11206 9389 11187 11254 11256
intro 11257
gen 11258
mp 11190 11204 11259
gen 11260
mp 63 11185 11261
intro 11262
* 51 193
= 11264 193
imp 56 11265
all 11266
* 51 0
= 11268 0
ind 56
mul0 51
law 11271
mp 11269 11270 11272
* 51 6
= 11274 1
+ 55 51
+ 717 51
= 11277 1
+ 55 0
s 11279
+ 717 0
s 11281
= 11282 1
s 55
= 718 193
refl 11284
law 11286
subst 11285 55 1 816 11287
= 11282 193
add0 55
law 11290
refl 11280
law 11292
subst 11289 11279 55 11291 11293
subst 11283 11284 193 11288 11294
addS 55 0
law 11296
subst 11278 11280 193 11295 11297
mulS 51 1
law 11299
subst 11275 11276 193 11298 11300
intro 11301
gen 11302
mp 11267 11273 11303
mp 57 11263 11304
intro 11305
= 4915 1
+ 10941 1
+ 10947 5
= 11309 1
= 11309 13
refl 11308
law 11312
subst 11311 10941 0 10952 11313
subst 11310 2 1 10921 11314
mulS 1 0
law 11316
subst 11307 11308 1 11315 11317
gen 11318
mp 54 11306 11319
intro 11320
* 0 193
= 11322 0
imp 49 11323
all 11324
* 0 0
= 11326 0
ind 49
mul0 0
law 11329
mp 11327 11328 11330
* 0 6
= 11332 1
+ 48 0
+ 11156 0
= 11335 1
add0 48
law 11337
subst 11336 48 0 816 11338
mulS 0 1
law 11340
subst 11333 11334 0 11339 11341
intro 11342
gen 11343
mp 11325 11331 11344
mp 50 11321 11345
intro 11346
= 113 25
imp 11348 3654
= 128 8
= 127 5
imp 11350 11351
all 11352
spec 40 17 816
spec 11353 5 11354
spec 11349 1 11355
= 135 1
= 10197 1
spec 14 5 7575
subst 11358 13 8 11359 816
subst 11357 42 8 11360 10233
mp 36 11356 11361
intro 11362
gen 11363
gen 11364
gen 11365
mp 47 11347 11366
intro 11367
+ 17 193
= 11369 10136
imp 11370 37
imp 38 11371
all 11372
= 7547 7579
imp 11374 104
ind 38
subst 10901 7579 1 7583 816
subst 3183 7547 1 11377 10155
intro 11378
mp 11375 11376 11379
= 10193 9
inj 25 8
law 11382
+ 112 6
= 11384 1
subst 11385 10136 9 11138 816
= 1 11384
addS 17 1
law 11388
refl 11369
law 11390
subst 11387 11369 10193 11389 11391
subst 10195 11369 9 11386 11392
mp 11381 11383 11393
mp 36 816 11394
intro 11395
intro 11396
gen 11397
mp 11373 11380 11398
gen 11399
gen 11400
mp 41 11368 11401
intro 11402
+ 112 18
= 11404 1
+ 1020 5
= 11406 1
+ 4873 1
+ 17 112
+ 11409 1
= 11410 5627
spec 4821 17 4822
spec 11411 1 11412
= 11406 13
spec 2517 5 2518
refl 19
law 11416
subst 11414 18 4873 11415 11417
subst 11407 11408 31 11413 11418
= 1 11406
+ 1020 1
= 11421 5626
spec 5651 5 5652
spec 11422 1 11423
subst 11420 19 20 11424 11417
subst 11405 19 31 11419 11425
gen 11426
gen 11427
gen 11428
mp 35 11403 11429
intro 11430
+ 17 13
+ 135 17
= 1 11433
spec 5651 1 5652
spec 4820 5 11435
refl 26
law 11437
subst 11434 26 11432 11436 11438
= 11404 113
refl 20
law 11441
subst 11440 8 13 5132 11442
subst 11405 11432 26 11439 11443
subst 11407 20 26 11444 11424
gen 11445
gen 11446
gen 11447
mp 30 11431 11448
intro 11449
+ 18 193
+ 17 10136
= 11451 11452
imp 21 11453
all 11454
+ 8 0
+ 5 7579
= 11456 11457
ind 21
+ 18 0
= 11460 1
= 18 25
= 1 7547
refl 7579
law 11464
subst 11463 7579 1 7583 11465
refl 8
law 11467
subst 11462 1 7579 11466 11468
add0 8
law 11470
subst 11461 8 11457 11469 11471
mp 11458 11459 11472
+ 1020 6
= 11474 1
s 19
s 11406
= 11477 1
s 20
s 11404
= 11480 1
+ 17 9
+ 112 773
= 11483 113
= 1 10150
subst 11485 10136 9 11138 10166
refl 11482
law 11487
subst 11484 9 10136 11486 11488
= 1 11483
addS 17 8
law 11491
subst 11490 11482 11479 11492 11488
subst 11481 11482 11452 11489 11493
= 11477 193
refl 11476
law 11496
subst 11495 19 20 816 11497
subst 11478 11479 11452 11494 11498
addS 18 1
law 11500
subst 11475 11476 11452 11499 11501
intro 11502
gen 11503
mp 11455 11473 11504
gen 11505
gen 11506
mp 24 11450 11507
intro 11508
= 10136 7517
imp 14 11510
all 11511
= 7579 2
ind 14
+ 0 5
= 1 11515
refl 2
law 11517
subst 11516 2 1 10921 11518
subst 10899 1 2 11519 7583
mp 11513 11514 11520
= 773 1
s 13
= 1 7520
spec 11 1 816
spec 10 5 11525
subst 11524 7517 11523 11526 7595
= 773 193
refl 9
law 11529
subst 11528 8 13 816 11530
subst 11522 11523 7517 11527 11531
subst 10151 9 7517 11532 11138
intro 11533
gen 11534
mp 11512 11521 11535
gen 11536
mp 16 11509 11537
intro 11538
+ 6 193
s 10136
= 11540 11541
imp 10 11542
all 11543
+ 193 0
= 11545 7580
ind 10
+ 6 0
= 11548 1
subst 10087 1 7579 11466 10112
add0 193
law 11551
subst 11549 193 7580 11550 11552
mp 11546 11547 11553
+ 168 6
= 11555 1
s 7
s 7523
= 11558 1
s 9
s 773
= 11561 193
refl 11560
law 11563
subst 11562 9 10136 11486 11564
= 11558 193
refl 11557
law 11567
subst 11566 7 9 816 11568
subst 11559 11560 11541 11565 11569
addS 6 1
law 11571
subst 11556 11557 11541 11570 11572
intro 11573
gen 11574
mp 11544 11554 11575
gen 11576
mp 12 11539 11577
intro 11578
+ 0 193
= 11580 193
imp 3 11581
all 11582
+ 0 0
= 11584 0
ind 3
add0 0
law 11587
mp 11585 11586 11588
+ 0 6
= 11590 1
s 2
s 11515
= 11593 193
refl 11592
law 11595
subst 11594 2 1 816 11596
addS 0 1
law 11598
subst 11591 11592 193 11597 11599
intro 11600
gen 11601
mp 11583 11589 11602
mp 4 11579 11603"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (((n3 + n2) * (n3 + n2)) + n3)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (((n3 + n2) * (n3 + n2)) + n3)) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n3)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (((n3 + n2) * (n3 + n2)) + n3)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (((n3 + n2) * (n3 + n2)) + n3)) * n1))) + n5)))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n3))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n2) * (n8 + n2)) + n8)) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))))) :=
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
