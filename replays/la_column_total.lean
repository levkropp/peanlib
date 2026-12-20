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
v n3
s 22
+ 23 2
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n8
+ 22 66
* 67 67
+ 68 22
s 69
v n9
* 70 71
s 72
= 43 73
imp 74 8
all 75
imp 76 8
v n10
* 2 73
+ 79 4
= 78 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 77 85
imp 86 8
+ 12 4
s 88
+ 89 2
s 23
* 91 25
s 92
= 90 93
imp 94 8
all 95
imp 96 8
* 2 93
+ 98 88
= 44 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
imp 106 8
imp 87 107
imp 108 8
imp 109 8
imp 65 110
imp 111 8
imp 112 8
all 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 48 118
all 119
imp 120 8
imp 41 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
imp 132 8
all 133
imp 134 8
all 135
all 136
all 137
all 138"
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
* 51 5
s 222
= 216 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 7 0
imp 237 89
all 238
imp 239 89
s 112
* 241 127
s 242
= 169 243
imp 244 89
all 245
imp 246 89
v n5
* 1 243
+ 249 17
= 248 250
imp 251 89
all 252
imp 253 89
imp 254 89
imp 247 255
imp 256 89
v n6
+ 112 258
* 259 259
+ 260 112
s 261
v n7
* 262 263
s 264
= 7 265
imp 266 89
all 267
imp 268 89
v n8
* 1 265
+ 271 5
= 270 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 269 277
imp 278 89
s 18
+ 280 1
s 241
* 282 127
s 283
= 281 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 18
= 248 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
imp 297 89
imp 279 298
imp 299 89
imp 300 89
imp 257 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 240 309
all 310
imp 311 89
imp 236 312
imp 313 89
imp 314 89
imp 236 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 320 89
all 321
imp 322 89
all 323
all 324
all 325
= 7 241
imp 327 89
all 328
imp 329 89
* 241 1
+ 331 5
= 332 17
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
imp 339 89
all 340
imp 341 89
all 342
all 343
* 168 112
s 345
= 7 346
imp 347 89
all 348
imp 349 89
* 346 1
+ 351 5
= 352 127
imp 353 89
all 354
imp 355 89
imp 356 89
imp 350 357
imp 358 89
* 1 346
+ 360 5
= 127 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 350 366
imp 367 89
imp 359 368
all 369
all 370
all 371
all 372
imp 368 89
all 374
imp 375 89
all 376
all 377
all 378
= 216 17
imp 380 89
all 381
imp 382 89
= 216 5
imp 384 89
all 385
imp 386 89
= 216 69
imp 388 89
all 389
imp 390 89
imp 387 391
imp 383 392
all 393
all 394
* 112 1
= 396 17
imp 397 89
all 398
imp 399 89
= 396 69
imp 401 89
all 402
imp 403 89
imp 400 404
all 405
all 406
all 407
imp 173 108
all 409
all 410
= 25 69
imp 412 89
all 413
imp 414 89
imp 387 415
all 416
all 417
= 8 112
imp 419 89
all 420
imp 421 89
= 59 17
imp 423 89
all 424
imp 425 89
imp 422 426
imp 387 427
all 428
imp 121 89
imp 429 430
imp 431 89
imp 432 89
imp 387 433
imp 434 89
imp 435 89
all 436
imp 437 89
all 438
all 439
imp 387 197
all 441
* 5 5
* 5 443
s 444
= 58 445
imp 446 89
all 447
imp 448 89
imp 387 449
all 450
* 112 17
* 452 59
* 148 70
= 453 454
all 455
all 456
all 457
all 458
= 216 127
imp 460 89
all 461
imp 462 89
= 8 127
imp 464 89
all 465
imp 466 89
= 59 248
imp 468 89
all 469
imp 470 89
imp 467 471
imp 387 472
all 473
= 25 112
imp 475 89
all 476
imp 477 89
= 7 17
imp 479 89
all 480
imp 481 89
* 168 248
s 483
* 484 5
* 241 248
s 486
* 487 1
s 488
= 485 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 482 496
imp 478 497
imp 474 498
imp 463 499
all 500
all 501
all 502
all 503
s 70
* 5 505
+ 506 1
* 17 507
s 508
s 69
* 510 505
= 509 511
all 512
all 513
all 514
= 59 112
imp 516 89
all 517
imp 518 89
imp 204 519
imp 387 520
all 521
= 7 112
imp 523 89
all 524
imp 525 89
* 6 127
s 527
* 528 1
* 243 17
s 530
= 529 531
imp 532 89
all 533
imp 534 89
imp 526 535
all 536
imp 537 89
all 538
imp 539 89
imp 522 540
imp 383 541
all 542
all 543
s 331
+ 452 5
* 545 546
+ 17 547
* 1 546
+ 549 17
* 550 241
+ 551 5
= 548 552
all 553
all 554
all 555
all 556
* 243 1
= 558 5
imp 559 89
all 560
imp 561 89
+ 248 5
= 563 250
imp 564 89
all 565
imp 566 89
imp 567 89
imp 247 568
imp 569 89
imp 562 570
imp 257 571
all 572
all 573
all 574
all 575
all 576
= 216 112
imp 578 89
all 579
imp 580 89
= 59 127
imp 582 89
all 583
imp 584 89
imp 422 585
imp 387 586
all 587
= 5 250
imp 589 89
all 590
imp 591 89
imp 592 89
imp 247 593
imp 594 89
= 169 248
imp 596 89
all 597
imp 598 89
* 168 258
s 600
= 7 601
imp 602 89
all 603
imp 604 89
* 1 601
+ 606 5
= 263 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 605 612
imp 613 89
= 112 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 605 619
imp 620 89
imp 614 621
imp 599 622
all 623
all 624
imp 625 89
imp 595 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 422 631
imp 588 632
imp 581 633
all 634
all 635
all 636
all 637
imp 368 467
all 639
all 640
all 641
all 642
imp 200 482
all 644
all 645
s 127
+ 647 1
s 248
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 112
= 655 248
* 647 1
+ 657 17
= 658 248
imp 659 204
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 169 241
imp 669 89
all 670
imp 671 89
+ 331 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 332 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 330 685
imp 686 89
imp 687 104
imp 680 688
all 689
all 690
all 691
all 692
imp 368 359
all 694
all 695
all 696
all 697
= 7 243
imp 699 89
all 700
imp 701 89
+ 249 5
= 248 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 104
imp 257 711
all 712
all 713
all 714
all 715
all 716
= 128 5
imp 718 89
all 719
imp 720 89
* 168 127
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 112 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 599 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 429 744
imp 387 745
all 746
all 747
all 748
all 749
+ 241 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 112
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 169 258
imp 766 89
all 767
imp 768 89
* 168 263
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 270 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 784 368
imp 769 785
all 786
all 787
imp 788 89
imp 765 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
all 797
all 798
all 799
all 800
* 649 5
s 802
= 648 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 127
= 17 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
= 7 258
imp 817 89
all 818
imp 819 89
v n9
+ 112 821
* 822 822
+ 823 112
s 824
v n10
* 825 826
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n11
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 298
imp 843 89
imp 844 89
imp 257 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 820 853
all 854
imp 855 89
imp 816 856
imp 857 89
imp 858 89
imp 236 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
+ 112 127
* 868 868
+ 869 112
s 870
* 871 248
s 872
= 7 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 5
= 258 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
+ 127 112
s 887
+ 888 1
s 649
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
s 258
= 7 906
imp 907 89
all 908
imp 909 89
imp 910 853
all 911
imp 912 89
imp 905 913
imp 914 89
imp 915 89
imp 236 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 886 924
imp 867 925
all 926
all 927
all 928
all 929
all 930
all 931
= 7 248
imp 933 89
all 934
imp 935 89
+ 112 270
* 937 937
+ 938 112
s 939
* 940 821
s 941
= 7 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 5
= 826 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
imp 955 298
imp 956 89
imp 957 89
imp 257 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 936 966
all 967
imp 968 89
imp 765 969
imp 970 89
imp 971 89
imp 236 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
s 647
* 984 5
s 985
= 751 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 112
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
= 7 649
imp 1000 89
all 1001
imp 1002 89
imp 1003 966
all 1004
imp 1005 89
imp 999 1006
imp 1007 89
imp 1008 89
imp 236 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 983 1020
all 1021
= 751 223
imp 1023 89
all 1024
imp 1025 89
+ 228 112
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
+ 112 263
* 1035 1035
+ 1036 112
s 1037
* 1038 270
s 1039
= 7 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 5
= 821 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 298
imp 1054 89
imp 1055 89
imp 257 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 240 1064
all 1065
imp 1066 89
imp 1034 1067
imp 1068 89
imp 1069 89
imp 236 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
ind 983
hyp
spec 1079 0 1083
* 262 270
s 1085
= 7 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 5
= 821 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 298
imp 1100 89
imp 1101 89
imp 257 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 240 1110
all 1111
imp 1112 89
imp 236 1113
imp 1114 89
imp 1115 89
imp 236 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
= 826 272
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 269 1129
imp 1130 89
imp 1131 298
imp 1132 89
imp 1133 89
imp 257 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 240 1142
all 1143
imp 1144 89
imp 236 1145
imp 1146 89
imp 1147 89
imp 236 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
spec 325 17 1083
spec 1157 5 1158
spec 1124 1 1159
mp 323 1084 1160
intro 1161
mp 1081 1082 1162
= 751 892
imp 1164 89
all 1165
imp 1166 89
+ 897 112
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1167 1173
imp 1174 89
imp 1175 913
imp 1176 89
imp 1177 89
imp 236 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 886 89
all 1190
imp 614 89
all 1192
imp 1193 89
+ 5 17
* 1195 1195
+ 1196 5
= 270 361
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 350 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
all 1207
spec 378 127 1083
spec 1208 112 1209
spec 1194 1197 1210
s 906
* 1212 5
s 1213
= 751 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 112
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
s 263
= 7 1228
imp 1229 89
all 1230
imp 1231 89
+ 112 826
* 1233 1233
+ 1234 112
s 1235
* 1236 833
s 1237
= 7 1238
imp 1239 89
all 1240
imp 1241 89
v n12
* 1 1238
+ 1244 5
= 1243 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1242 1250
imp 1251 89
imp 1252 298
imp 1253 89
imp 1254 89
imp 257 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1232 1263
all 1264
imp 1265 89
imp 1227 1266
imp 1267 89
imp 1268 89
imp 236 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
spec 1278 8 1083
+ 649 1
* 906 5
s 1283
= 1282 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 248
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
= 7 263
imp 1298 89
all 1299
imp 1300 89
imp 1301 1263
all 1302
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 236 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
+ 127 248
* 1316 1316
+ 1317 127
s 1318
* 1319 258
s 1320
= 7 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 5
= 263 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
+ 248 112
s 1335
+ 1336 1
= 1337 1214
imp 1338 89
all 1339
imp 1340 89
+ 1219 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 1266
imp 1350 89
imp 1351 89
imp 236 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1334 1360
imp 1315 1361
* 1228 5
s 1363
= 648 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 127
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
= 7 270
imp 1378 89
all 1379
imp 1380 89
+ 112 833
* 1382 1382
+ 1383 112
s 1384
* 1385 1243
s 1386
= 7 1387
imp 1388 89
all 1389
imp 1390 89
v n13
* 1 1387
+ 1393 5
= 1392 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1391 1399
imp 1400 89
imp 1401 298
imp 1402 89
imp 1403 89
imp 257 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1381 1412
all 1413
imp 1414 89
imp 1377 1415
imp 1416 89
imp 1417 89
imp 236 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
+ 248 258
* 1427 1427
+ 1428 248
s 1429
* 1430 263
s 1431
= 7 1432
imp 1433 89
all 1434
imp 1435 89
* 1 1432
+ 1437 5
= 270 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1436 1443
imp 1444 89
s 1228
* 1446 5
s 1447
= 889 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 887
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
s 270
= 7 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 1412
all 1467
imp 1468 89
imp 1461 1469
imp 1470 89
imp 1471 89
imp 236 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1445 1480
imp 1426 1481
all 1482
+ 112 1243
* 1484 1484
+ 1485 112
s 1486
* 1487 1392
s 1488
= 7 1489
imp 1490 89
all 1491
imp 1492 89
v n14
* 1 1489
+ 1495 5
= 1494 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1493 1501
imp 1502 89
imp 1503 298
imp 1504 89
imp 1505 89
imp 257 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 820 1514
all 1515
imp 1516 89
imp 816 1517
imp 1518 89
imp 1519 89
imp 236 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 910 1514
all 1529
imp 1530 89
imp 905 1531
imp 1532 89
imp 1533 89
imp 236 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1053 1542
imp 1528 1543
all 1544
all 1545
* 825 1494
s 1547
= 7 1548
imp 1549 89
all 1550
imp 1551 89
v n15
* 1 1548
+ 1554 5
= 1553 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1552 1560
imp 1561 89
imp 1562 298
imp 1563 89
imp 1564 89
imp 257 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 820 1573
all 1574
imp 1575 89
imp 816 1576
imp 1577 89
imp 1578 89
imp 236 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
* 871 821
s 1588
= 7 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 5
= 826 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 910 1573
all 1603
imp 1604 89
imp 905 1605
imp 1606 89
imp 1607 89
imp 236 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1602 1616
imp 1587 1617
all 1618
all 1619
all 1620
v n16
= 1622 835
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 832 1627
imp 1628 89
imp 1629 298
imp 1630 89
imp 1631 89
imp 257 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 820 1640
all 1641
imp 1642 89
imp 816 1643
imp 1644 89
imp 1645 89
imp 236 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
= 833 879
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 877 1659
imp 1660 89
imp 910 1640
all 1662
imp 1663 89
imp 905 1664
imp 1665 89
imp 1666 89
imp 236 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1661 1675
imp 1654 1676
all 1677
all 1678
all 1679
all 1680
spec 931 248 1083
spec 1681 127 1682
spec 1621 112 1683
spec 1546 17 1684
spec 1483 5 1685
spec 1362 1 1686
mp 867 1687 1083
mp 886 1688 1083
mp 924 1281 1689
intro 1690
mp 1280 1083 1691
intro 1692
gen 1693
mp 1191 1211 1694
intro 1695
dne 1696
mp 1189 1083 1697
intro 1698
gen 1699
mp 982 1083 1700
intro 1701
dne 1702
intro 1703
gen 1704
mp 1022 1163 1705
gen 1706
gen 1707
gen 1708
intro 1709
+ 248 127
s 1711
+ 1712 1
= 1713 1214
imp 1714 89
all 1715
imp 1716 89
+ 1219 1711
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 1266
imp 1726 89
imp 1727 89
imp 236 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
+ 258 248
s 1737
+ 1738 1
= 1739 1448
imp 1740 89
all 1741
imp 1742 89
+ 1453 1737
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 1469
imp 1752 89
imp 1753 89
imp 236 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
s 821
= 169 1763
imp 1764 89
all 1765
imp 1766 89
= 7 484
imp 1768 89
all 1769
imp 1770 89
* 1 484
+ 1772 5
= 258 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 368
imp 1767 1781
all 1782
all 1783
imp 1784 89
imp 1751 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
s 1462
* 1793 5
s 1794
= 751 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 112
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
s 826
= 169 1809
imp 1810 89
all 1811
imp 1812 89
imp 614 368
imp 1813 1814
all 1815
all 1816
imp 1817 89
imp 1808 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
+ 112 17
= 821 777
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 775 1832
imp 1833 89
imp 1834 368
imp 769 1835
all 1836
all 1837
imp 1838 89
imp 765 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
all 1847
all 1848
spec 800 5 1083
spec 1849 1 1850
spec 798 647 1851
spec 1826 1827 1852
+ 263 258
s 1854
+ 1855 1
= 1856 1795
imp 1857 89
all 1858
imp 1859 89
+ 1800 1854
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
= 7 1763
imp 1869 89
all 1870
imp 1871 89
imp 1872 1514
all 1873
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 89
imp 236 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
+ 270 263
s 1887
+ 1888 1
s 1763
* 1890 5
s 1891
= 1889 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 1887
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
= 7 1809
imp 1906 89
all 1907
imp 1908 89
+ 112 1392
* 1910 1910
+ 1911 112
s 1912
* 1913 1494
s 1914
= 7 1915
imp 1916 89
all 1917
imp 1918 89
* 1 1915
+ 1920 5
= 1553 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
imp 1928 298
imp 1929 89
imp 1930 89
imp 257 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1909 1939
all 1940
imp 1941 89
imp 1905 1942
imp 1943 89
imp 1944 89
imp 236 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
= 112 229
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 227 1958
imp 1959 89
= 112 1861
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1860 1965
imp 1966 89
= 258 250
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 247 1972
imp 1973 89
= 258 290
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 288 1979
imp 1980 89
imp 1981 89
imp 1503 1982
imp 1983 89
imp 1984 89
imp 1974 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1872 1993
all 1994
imp 1995 89
imp 1967 1996
imp 1997 89
imp 1998 89
imp 1960 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
spec 1951 5 1083
spec 2002 1 1083
* 51 112
s 2007
= 216 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 0
= 127 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
= 216 1228
imp 2022 89
all 2023
imp 2024 89
= 216 1462
imp 2026 89
all 2027
imp 2028 89
* 51 127
s 2030
= 7 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 5
= 248 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
* 51 17
s 2045
= 7 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 5
= 112 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2044 2059
imp 2029 2060
spec 1783 0 1083
spec 2061 0 2062
spec 220 258 1083
mp 2025 2063 2064
mp 2021 2065 1083
mp 236 1083 2066
mp 1751 1083 1083
= 1 263
imp 2069 89
* 241 258
s 2071
= 169 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 17
= 263 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
* 282 258
s 2086
= 281 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 18
= 263 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 89
imp 1401 2101
imp 2102 89
imp 2103 89
imp 2085 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
= 7 821
imp 2112 89
all 2113
imp 2114 89
* 241 263
s 2116
= 169 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 17
= 270 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
* 282 263
s 2131
= 281 2132
imp 2133 89
all 2134
imp 2135 89
* 1 2132
+ 2137 18
= 270 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2136 2143
imp 2144 89
imp 2145 89
imp 1503 2146
imp 2147 89
imp 2148 89
imp 2130 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2115 2157
spec 2158 1 1083
mp 1381 2159 1083
* 647 248
s 2161
= 169 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 17
= 258 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
+ 127 1243
* 2176 2176
+ 2177 127
s 2178
* 2179 1392
s 2180
= 7 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 5
= 1494 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
* 984 248
s 2195
= 281 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 18
= 258 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2194 2210
imp 2211 89
imp 2212 89
imp 2175 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
* 649 258
s 2222
= 169 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 17
= 263 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
+ 248 1392
* 2237 2237
+ 2238 248
s 2239
* 2240 1494
s 2241
= 7 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 5
= 1553 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
* 890 258
s 2256
= 281 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 18
= 263 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
imp 2270 89
imp 2255 2271
imp 2272 89
imp 2273 89
imp 2236 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
= 751 2162
imp 2283 89
all 2284
imp 2285 89
+ 2167 112
= 258 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
s 135
+ 2295 1
= 2296 2196
imp 2297 89
all 2298
imp 2299 89
+ 2201 135
= 258 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 2194 2309
imp 2310 89
imp 2311 89
imp 2294 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
spec 2280 5 1083
spec 2315 1 1083
= 751 1809
imp 2320 89
all 2321
imp 2322 89
s 833
= 648 2324
imp 2325 89
all 2326
imp 2327 89
* 647 263
s 2329
= 7 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 5
= 270 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
= 7 2162
imp 2344 89
all 2345
imp 2346 89
+ 2167 5
= 258 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2343 2355
imp 2328 2356
s 1243
= 169 2358
imp 2359 89
all 2360
imp 2361 89
* 168 270
s 2363
= 7 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 5
= 821 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 614
imp 2362 2378
all 2379
spec 2380 17 1083
spec 2357 5 2381
mp 2323 2382 1083
mp 2085 2383 1083
mp 257 1083 2384
mp 1401 1083 1083
+ 282 1
= 2387 1809
imp 2388 89
all 2389
imp 2390 89
+ 984 1
= 2392 2324
imp 2393 89
all 2394
imp 2395 89
* 984 263
s 2397
= 7 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 5
= 270 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
= 7 2196
imp 2412 89
all 2413
imp 2414 89
+ 2201 5
= 258 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2411 2423
imp 2396 2424
spec 2380 168 1083
spec 2425 8 2426
= 751 826
imp 2428 89
all 2429
imp 2430 89
= 648 5
imp 2432 89
all 2433
imp 2434 89
= 2392 6
imp 2436 89
all 2437
imp 2438 89
imp 2435 2439
spec 175 168 1083
spec 2440 821 2441
mp 2431 2442 1083
mp 2391 2427 2443
mp 2100 2444 1083
mp 297 2386 2445
intro 2446
mp 1403 2385 2447
intro 2448
mp 1406 2319 2449
intro 2450
mp 2317 2318 2451
intro 2452
intro 2453
mp 2100 1083 1083
intro 2455
intro 2456
mp 2102 1083 2457
intro 2458
dne 2459
mp 2100 2454 2460
intro 2461
intro 2386
intro 2463
mp 2102 1083 2464
intro 2465
dne 2466
mp 1401 2462 2467
intro 2468
mp 2103 1083 1083
intro 2470
intro 2471
mp 2105 1083 2472
intro 2473
dne 2474
mp 2103 2469 2475
intro 2476
mp 2085 1083 1083
intro 2478
intro 2479
mp 2105 1083 2480
intro 2481
dne 2482
mp 2085 2477 2483
intro 2484
mp 2106 2485 1083
mp 2282 1083 2486
intro 2487
gen 2488
mp 2108 1083 2489
intro 2490
dne 2491
mp 2221 1083 2492
intro 2493
gen 2494
mp 2111 2160 2495
intro 2496
dne 2497
intro 2498
= 8 270
imp 2500 89
all 2501
imp 2502 89
spec 210 1 1083
spec 209 263 2504
spec 410 1 1083
spec 409 263 2506
mp 1466 2507 1083
mp 2503 2505 2508
mp 2070 2509 1083
mp 1381 2499 2510
mp 1412 1083 2511
intro 2512
= 169 487
imp 2514 89
all 2515
imp 2516 89
* 1 487
+ 2518 17
= 258 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
* 282 248
s 2527
= 281 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 18
= 258 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
imp 2541 89
imp 1503 2542
imp 2543 89
imp 2544 89
imp 2526 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
= 1 5
refl 1
law 2555
subst 2554 1 263 1083 2556
+ 1462 1
* 1763 112
s 2559
= 2558 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 270
= 127 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
+ 821 826
* 2574 2574
+ 2575 821
s 2576
* 2577 833
s 2578
= 7 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 5
= 1243 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
+ 270 5
s 2593
+ 2594 1
* 1890 112
s 2596
= 2595 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 2593
= 127 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2610 89
imp 2592 2611
imp 2612 89
imp 2613 89
imp 2573 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
* 1809 127
s 2620
= 169 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 17
= 248 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
+ 826 833
* 2635 2635
+ 2636 826
s 2637
* 2638 1243
s 2639
= 7 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 5
= 1392 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
s 1809
* 2654 127
s 2655
= 281 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 18
= 248 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2653 2670
imp 2671 89
imp 2672 89
imp 2634 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
spec 2679 258 1083
+ 1228 1
* 1462 17
s 2682
= 2681 2683
imp 2684 89
all 2685
imp 2686 89
* 1 2683
+ 2688 263
= 112 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2687 2694
imp 2695 89
+ 906 1
+ 270 821
* 2698 2698
+ 2699 270
s 2700
* 2701 826
s 2702
= 2697 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 258
= 833 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
* 1793 17
s 2717
= 1856 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 1854
= 112 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
imp 2731 89
imp 2716 2732
imp 2733 89
imp 2734 89
imp 2696 2735
imp 2736 89
spec 2617 248 1083
* 1462 127
s 2739
= 2681 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 263
= 248 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
= 2558 1462
imp 2754 89
all 2755
imp 2756 89
+ 1763 1
= 2758 1763
imp 2759 89
all 2760
imp 2761 89
* 1763 248
s 2763
= 7 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 5
= 258 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
= 7 2560
imp 2778 89
all 2779
imp 2780 89
+ 2565 5
= 127 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2777 2789
imp 2762 2790
= 248 729
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 727 2796
imp 2797 89
imp 614 2798
imp 1813 2799
all 2800
spec 2801 263 1083
spec 2791 258 2802
spec 92 1228 1083
mp 2757 2803 2804
mp 2753 2805 1083
mp 2696 1083 2806
mp 2716 1083 1083
mp 2731 2808 1083
intro 2809
mp 2734 2807 2810
intro 2811
mp 2737 2738 2812
intro 2813
mp 2619 2680 2814
intro 2815
subst 2553 263 1 2557 2816
mp 1412 1083 2817
intro 2818
mp 2070 2513 2819
intro 2820
dne 2821
intro 2822
gen 2823
mp 1468 2068 2824
intro 2825
mp 1753 2067 2826
intro 2827
mp 1756 2006 2828
intro 2829
mp 2004 2005 2830
intro 2831
intro 2832
mp 1784 1083 1083
intro 2834
intro 2835
mp 1786 1083 2836
intro 2837
dne 2838
mp 1784 2833 2839
intro 2840
intro 2068
intro 2842
mp 1786 1083 2843
intro 2844
dne 2845
mp 1751 2841 2846
intro 2847
mp 1787 2848 1083
mp 1953 1083 2849
intro 2850
gen 2851
mp 1789 1083 2852
intro 2853
dne 2854
mp 1886 1083 2855
intro 2856
gen 2857
mp 1792 1853 2858
intro 2859
dne 2860
intro 2861
mp 855 1083 1083
intro 2863
intro 2864
mp 857 1083 2865
intro 2866
dne 2867
mp 855 2862 2868
intro 2869
mp 816 1083 1083
intro 2871
intro 2872
mp 857 1083 2873
intro 2874
dne 2875
mp 816 2870 2876
intro 2877
mp 858 1083 1083
intro 2879
intro 2880
mp 860 1083 2881
intro 2882
dne 2883
mp 858 2878 2884
intro 2885
mp 236 1083 1083
intro 2887
intro 2888
mp 860 1083 2889
intro 2890
dne 2891
mp 236 2886 2892
intro 2893
mp 861 2894 1083
mp 1762 1083 2895
intro 2896
gen 2897
mp 863 1083 2898
intro 2899
dne 2900
mp 1736 1083 2901
intro 2902
gen 2903
mp 866 1083 2904
intro 2905
dne 2906
intro 2907
intro 2908
gen 2909
gen 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 932 1710 2915
intro 2916
imp 467 426
imp 387 2918
all 2919
+ 248 17
+ 2921 1
= 2922 5
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 387 2930
imp 2931 89
imp 2932 89
all 2933
+ 258 112
+ 2935 1
= 2936 5
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 429 2941
imp 2942 89
imp 2943 89
imp 387 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
spec 439 113 1083
spec 2949 5 2950
= 169 263
imp 2952 89
all 2953
imp 2954 89
imp 2377 368
imp 2955 2956
all 2957
all 2958
imp 2959 89
imp 816 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 784 736
imp 769 2969
all 2970
all 2971
imp 2972 89
all 2973
+ 248 1
= 2975 5
imp 2976 89
all 2977
imp 2978 89
= 8 248
imp 2980 89
all 2981
imp 2982 89
imp 2983 426
imp 387 2984
all 2985
+ 258 1
= 2987 5
imp 2988 89
all 2989
imp 2990 89
imp 2377 736
imp 2955 2992
all 2993
all 2994
imp 2995 89
all 2996
imp 2997 89
imp 2991 2998
imp 2986 2999
imp 387 3000
+ 263 1
= 3002 5
imp 3003 89
all 3004
imp 3005 89
* 168 821
s 3007
= 7 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 5
= 826 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
imp 3021 736
imp 599 3022
all 3023
all 3024
imp 3025 89
all 3026
imp 3027 89
imp 3006 3028
imp 429 3029
imp 387 3030
all 3031
+ 270 1
= 3033 5
imp 3034 89
all 3035
imp 3036 89
= 833 607
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 605 3042
imp 3043 89
imp 3044 736
imp 599 3045
all 3046
all 3047
imp 3048 89
all 3049
imp 3050 89
imp 3037 3051
imp 429 3052
imp 387 3053
all 3054
all 3055
spec 749 127 1083
spec 3056 112 3057
spec 3032 17 3058
spec 3001 1 3059
mp 387 3060 1083
mp 2920 3061 1083
= 2975 2921
imp 3063 89
all 3064
imp 3065 89
= 2987 2935
imp 3067 89
all 3068
imp 3069 89
imp 2940 2991
imp 3070 3071
= 3002 17
imp 3073 89
all 3074
imp 3075 89
imp 108 3006
imp 3076 3077
all 3078
+ 127 5
spec 125 127 1083
spec 3079 3080 3081
spec 3072 1 3082
= 3080 3080
spec 3064 5 1083
refl 3080
law 3086
mp 3084 3085 3087
intro 3088
mp 3066 3083 3089
mp 2926 3090 1083
mp 2979 3062 3091
= 169 270
imp 3093 89
all 3094
imp 3095 89
imp 3021 368
imp 3096 3097
all 3098
all 3099
imp 3100 89
imp 1297 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
* 649 112
s 3110
= 648 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 127
= 5 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
= 127 1773
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 1771 3129
imp 3130 89
= 112 1773
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 1771 3136
imp 3137 89
imp 3131 3138
imp 2955 3139
all 3140
all 3141
imp 3142 89
imp 3124 3143
imp 3144 89
imp 3145 89
all 3146
imp 2983 519
imp 387 3148
all 3149
= 8 258
imp 3151 89
all 3152
imp 3153 89
imp 3154 585
imp 387 3155
all 3156
* 906 127
s 3158
= 169 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 17
= 5 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
= 248 607
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 605 3177
imp 3178 89
imp 3179 621
imp 3096 3180
all 3181
all 3182
imp 3183 89
imp 3172 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 422 3189
imp 3157 3190
imp 581 3191
imp 422 471
imp 387 3193
all 3194
= 5 2519
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 2517 3200
imp 3201 89
= 258 777
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 775 3207
imp 3208 89
= 112 777
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 775 3214
imp 3215 89
imp 3209 3216
imp 599 3217
all 3218
all 3219
imp 3220 89
imp 3202 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 467 3226
imp 3195 3227
imp 463 3228
all 3229
spec 637 1 1083
spec 636 5 3231
spec 3230 112 3232
spec 3192 17 3233
mp 383 3234 1083
mp 3150 3235 1083
= 2936 17
imp 3237 89
all 3238
imp 3239 89
= 113 2935
imp 3241 89
all 3242
imp 3243 89
+ 263 127
= 128 3245
imp 3246 89
all 3247
imp 3248 89
+ 3245 1
= 3250 5
imp 3251 89
all 3252
imp 3253 89
imp 3254 721
imp 3249 3255
= 2975 17
imp 3257 89
all 3258
imp 3259 89
imp 108 2979
imp 3260 3261
all 3262
spec 125 17 1083
spec 3263 2921 3264
spec 3256 5 3265
+ 17 248
= 3267 2921
spec 3242 248 1083
+ 1 112
= 113 3270
spec 15 17 1083
spec 3271 248 3272
mp 3268 3269 3273
intro 3274
mp 3244 3266 3275
mp 3240 3276 1083
mp 117 3236 3277
= 2697 1364
imp 3279 89
all 3280
imp 3281 89
+ 1369 258
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
= 169 821
imp 3291 89
all 3292
imp 3293 89
* 168 826
s 3295
= 7 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 5
= 833 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 3309 368
imp 3294 3310
all 3311
all 3312
imp 3313 89
imp 3290 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
spec 3320 1 1083
imp 2377 3138
imp 2955 3324
all 3325
all 3326
imp 3327 89
imp 3124 3328
imp 3329 89
spec 3104 17 1083
mp 3124 1083 1083
= 751 270
imp 3333 89
all 3334
imp 3335 89
= 7 2072
imp 3337 89
all 3338
imp 3339 89
+ 2077 5
= 248 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
= 127 3341
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3340 3353
imp 3354 89
imp 3348 3355
imp 3336 3356
= 248 777
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 775 3362
imp 3363 89
imp 3209 3364
imp 3294 3365
all 3366
spec 3367 5 1083
spec 3357 1 3368
mp 2955 3369 1083
* 241 821
s 3371
= 7 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 5
= 826 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3385 3348
imp 3336 3386
imp 3309 3209
imp 3294 3388
all 3389
spec 3390 5 1083
spec 3387 1 3391
mp 2955 3392 1083
mp 2377 3393 1083
mp 3131 3370 3394
intro 3395
intro 3396
gen 3397
gen 3398
mp 3327 3332 3399
intro 3400
mp 3330 3331 3401
intro 3402
mp 3106 3323 3403
intro 3404
intro 3405
mp 3142 1083 1083
intro 3407
intro 3408
mp 3144 1083 3409
intro 3410
dne 3411
mp 3142 3406 3412
intro 3413
intro 3332
intro 3415
mp 3144 1083 3416
intro 3417
dne 3418
mp 3124 3414 3419
intro 3420
mp 3145 3421 1083
mp 3322 1083 3422
intro 3423
gen 3424
mp 3147 3278 3425
intro 3426
dne 3427
mp 3109 1083 3428
intro 3429
gen 3430
mp 2974 3092 3431
intro 3432
dne 3433
intro 3434
mp 2926 1083 1083
intro 3436
intro 3437
mp 2928 1083 3438
intro 3439
dne 3440
mp 2926 3435 3441
intro 3442
mp 2920 1083 1083
intro 3444
intro 3445
mp 2928 1083 3446
intro 3447
dne 3448
mp 2920 3443 3449
intro 3450
mp 2929 1083 1083
intro 3452
intro 3453
mp 2931 1083 3454
intro 3455
dne 3456
mp 2929 3451 3457
intro 3458
mp 387 1083 1083
intro 3460
intro 3461
mp 2931 1083 3462
intro 3463
dne 3464
mp 387 3459 3465
intro 3466
mp 2932 3467 1083
mp 2968 1083 3468
intro 3469
gen 3470
mp 2934 2951 3471
intro 3472
dne 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 801 2917 3478
intro 3479
= 169 127
imp 3481 89
all 3482
imp 3483 89
imp 784 3138
imp 3484 3485
all 3486
all 3487
imp 3488 89
all 3489
imp 3490 89
imp 422 3491
all 3492
= 25 17
imp 3494 89
all 3495
imp 3496 89
spec 3492 5 1083
spec 92 5 1083
mp 3497 3498 3499
intro 3500
= 169 647
imp 3502 89
all 3503
imp 3504 89
imp 3505 3485
all 3506
all 3507
imp 3508 89
all 3509
imp 3510 89
imp 526 3511
imp 3492 3512
all 3513
= 2 17
imp 3515 89
all 3516
imp 3517 89
= 169 0
imp 3519 89
all 3520
imp 3521 89
imp 3522 737
all 3523
all 3524
imp 3525 89
all 3526
imp 3527 89
imp 3518 3528
ind 3492
= 0 361
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 350 3535
imp 3536 89
imp 1780 3537
imp 3522 3538
all 3539
all 3540
spec 3526 0 1083
= 169 17
imp 3543 89
all 3544
imp 3545 89
spec 181 5 1083
= 751 0
imp 3548 89
all 3549
imp 3550 89
= 751 5
imp 3552 89
all 3553
imp 3554 89
imp 97 3555
imp 3551 3556
= 648 17
imp 3558 89
all 3559
imp 3560 89
imp 108 2435
imp 3561 3562
all 3563
spec 125 6 1083
spec 3564 0 3565
spec 3557 5 3566
mp 3522 3567 1083
spec 97 5 1083
mp 3518 3568 3569
mp 3546 3547 3570
intro 3571
dne 3572
intro 3573
intro 3574
gen 3575
gen 3576
mp 3541 3542 3577
intro 3578
intro 3579
mp 3529 3530 3580
mp 422 1083 1083
= 169 649
imp 3583 89
all 3584
imp 3585 89
imp 2377 621
imp 3586 3587
all 3588
all 3589
imp 3590 89
all 3591
imp 3592 89
= 263 3341
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3340 3598
imp 3599 89
imp 3600 89
all 3601
imp 784 89
all 3603
imp 3604 89
= 821 361
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 350 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
all 3615
spec 378 248 1083
spec 3616 127 3617
spec 3605 5 3618
= 169 906
imp 3620 89
all 3621
imp 3622 89
imp 3021 3216
imp 3623 3624
all 3625
all 3626
imp 3627 89
all 3628
imp 3629 89
= 5 2168
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 2166 3635
imp 3636 89
imp 3364 3216
imp 769 3638
all 3639
all 3640
imp 3641 89
imp 3637 3642
imp 3643 89
imp 3644 89
all 3645
= 216 248
imp 3647 89
all 3648
imp 3649 89
= 59 258
imp 3651 89
all 3652
imp 3653 89
imp 2983 3654
imp 387 3655
all 3656
= 5 2229
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 2227 3662
imp 3663 89
= 258 2370
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 2368 3669
imp 3670 89
= 112 2370
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 2368 3676
imp 3677 89
imp 3671 3678
imp 2955 3679
all 3680
all 3681
imp 3682 89
imp 3664 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2983 3688
imp 3657 3689
imp 3650 3690
= 216 258
imp 3692 89
all 3693
imp 3694 89
= 59 263
imp 3696 89
all 3697
imp 3698 89
imp 422 3699
imp 387 3700
all 3701
= 5 2123
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 2121 3707
imp 3708 89
= 263 3014
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3012 3714
imp 3715 89
= 112 3014
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3012 3721
imp 3722 89
imp 3716 3723
imp 599 3724
all 3725
all 3726
imp 3727 89
imp 3709 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3154 3733
imp 3702 3734
imp 3695 3735
all 3736
= 270 607
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 605 3742
imp 3743 89
imp 3744 621
imp 599 3745
all 3746
all 3747
imp 3748 89
imp 595 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 422 3754
imp 588 3755
imp 581 3756
all 3757
all 3758
spec 637 5 1083
spec 3759 112 3760
spec 3737 17 3761
spec 3691 1 3762
mp 463 3763 1083
= 8 263
imp 3765 89
all 3766
imp 3767 89
imp 3768 3654
imp 387 3769
spec 3770 1 1083
mp 387 3771 1083
= 128 258
imp 3773 89
all 3774
imp 3775 89
= 25 248
imp 3777 89
all 3778
imp 3779 89
imp 2979 108
imp 3780 3781
spec 125 1 1083
spec 124 112 3783
spec 3782 248 3784
mp 467 3785 1083
mp 3776 3786 1083
mp 3154 3772 3787
intro 3788
intro 3789
gen 3790
mp 474 3764 3791
= 3002 127
imp 3793 89
all 3794
imp 3795 89
= 25 270
imp 3797 89
all 3798
imp 3799 89
imp 3037 108
imp 3800 3801
spec 124 258 3783
spec 3802 112 3803
imp 2343 2503
= 8 821
imp 3806 89
all 3807
imp 3808 89
imp 2377 3809
all 3810
= 826 361
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 350 3816
imp 3817 89
= 8 826
imp 3819 89
all 3820
imp 3821 89
imp 3818 3822
all 3823
all 3824
spec 642 258 1083
spec 3825 248 3826
spec 3811 17 3827
spec 3805 1 3828
mp 3600 3829 1083
mp 3768 3804 3830
mp 3796 3831 1083
mp 467 3792 3832
= 169 1228
imp 3834 89
all 3835
imp 3836 89
imp 3309 3678
imp 3837 3838
all 3839
all 3840
imp 3841 89
all 3842
imp 3843 89
spec 3842 1 1083
= 5 248
imp 3846 89
= 751 263
imp 3848 89
all 3849
imp 3850 89
* 241 270
s 3852
= 7 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 5
= 258 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
= 127 3859
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3857 3871
imp 3872 89
imp 3866 3873
imp 3851 3874
= 248 3014
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3012 3880
imp 3881 89
imp 3716 3882
imp 3096 3883
all 3884
spec 3885 5 1083
spec 3875 1 3886
mp 769 3887 1083
* 241 826
s 3889
= 7 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 5
= 833 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3903 3866
imp 3851 3904
* 168 833
s 3906
= 7 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 5
= 1243 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
imp 3920 3716
imp 3096 3921
all 3922
spec 3923 5 1083
spec 3905 1 3924
mp 769 3925 1083
mp 3021 3926 1083
mp 3364 3888 3927
intro 3928
= 25 258
imp 3930 89
all 3931
imp 3932 89
= 17 1
imp 3934 89
imp 3935 3555
imp 121 3936
spec 210 5 1083
spec 3937 248 3938
= 751 6
imp 3940 89
all 3941
imp 3942 89
imp 3943 121
spec 410 5 1083
spec 3944 248 3945
mp 3623 3946 1083
mp 3933 3939 3947
mp 3847 3948 1083
mp 769 3929 3949
mp 3216 1083 3950
intro 3951
* 6 270
s 3953
= 169 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 17
= 127 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
= 1 17
refl 5
law 3969
subst 3968 5 248 1083 3970
* 906 821
s 3972
= 7 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 5
= 826 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
* 1228 270
s 3987
= 7 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 5
= 127 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
= 648 3973
imp 4002 89
all 4003
imp 4004 89
+ 3978 127
= 826 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
* 1228 826
s 4014
= 1282 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 248
= 833 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
= 7 4015
imp 4029 89
all 4030
imp 4031 89
+ 4020 5
= 833 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
= 127 1
imp 4040 4041
imp 4028 4042
* 1462 833
s 4044
= 169 4045
imp 4046 89
all 4047
imp 4048 89
* 1 4045
+ 4050 17
= 1243 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
= 7 4045
imp 4059 89
all 4060
imp 4061 89
+ 4050 5
= 1243 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 104
imp 4058 4071
all 4072
* 241 1243
s 4074
= 169 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 17
= 1392 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
= 7 4075
imp 4089 89
all 4090
imp 4091 89
+ 4080 5
= 1392 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 104
imp 4088 4101
all 4102
all 4103
= 1494 250
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 247 4109
imp 4110 89
= 1494 703
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 702 4116
imp 4117 89
imp 4118 104
imp 4111 4119
all 4120
all 4121
all 4122
spec 716 821 1083
spec 4123 270 4124
spec 4104 248 4125
spec 4073 112 4126
spec 4043 1 4127
mp 4013 4128 1083
mp 3986 4129 1083
subst 4001 112 1 4130 1083
intro 4131
* 6 826
s 4133
= 169 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 17
= 833 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
= 1 258
refl 248
law 4149
subst 4148 248 5 3971 4150
subst 4147 5 248 4151 1083
mp 3986 4132 4152
subst 3967 248 5 3971 4153
mp 3216 1083 4154
intro 4155
mp 3847 3952 4156
intro 4157
dne 4158
intro 4159
intro 4160
gen 4161
gen 4162
mp 3627 3845 4163
intro 4164
intro 4165
mp 3641 1083 1083
intro 4167
intro 4168
mp 3643 1083 4169
intro 4170
dne 4171
mp 3641 4166 4172
intro 4173
mp 3637 1083 1083
intro 4175
intro 4176
mp 3643 1083 4177
intro 4178
dne 4179
mp 3637 4174 4180
intro 4181
mp 3644 4182 1083
mp 3844 1083 4183
intro 4184
gen 4185
mp 3646 3833 4186
intro 4187
dne 4188
mp 3630 1083 4189
intro 4190
gen 4191
mp 3602 3619 4192
intro 4193
dne 4194
mp 3593 1083 4195
intro 4196
gen 4197
mp 3490 3582 4198
intro 4199
dne 4200
intro 4201
= 25 168
imp 4203 89
all 4204
imp 4205 89
imp 186 108
imp 4206 4207
spec 124 193 3783
spec 4208 17 4209
spec 102 1 1083
mp 102 4210 4211
mp 526 4212 1083
mp 422 4202 4213
intro 4214
intro 4215
gen 4216
mp 3514 3581 4217
mp 3493 3501 4218
intro 4219
intro 4220
intro 4221
gen 4222
gen 4223
gen 4224
gen 4225
mp 750 3480 4226
intro 4227
+ 558 5
= 4229 248
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 702 4234
imp 4235 89
+ 558 17
= 4237 248
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 247 4242
imp 4243 89
* 2162 1
+ 4245 112
= 4246 258
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 2286 4251
imp 4252 89
+ 4245 5
= 4254 258
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 2347 4259
imp 4260 89
imp 4261 3934
imp 4253 4262
* 2223 1
+ 4264 17
= 4265 263
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 2227 4270
imp 4271 89
= 7 2223
imp 4273 89
all 4274
imp 4275 89
+ 4264 5
= 4277 263
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 4284 104
imp 4272 4285
all 4286
= 673 270
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 672 4292
imp 4293 89
= 332 270
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 330 4299
imp 4300 89
imp 4301 104
imp 4294 4302
all 4303
all 4304
spec 692 127 1083
spec 4305 345 4306
spec 4287 5 4307
spec 4263 1 4308
imp 2355 4261
* 601 1
+ 4311 5
= 4312 263
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 605 4317
imp 4318 89
imp 614 4319
all 4320
= 352 270
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 350 4326
imp 4327 89
imp 1204 4328
all 4329
all 4330
spec 697 127 1083
spec 4331 112 4332
spec 4321 17 4333
spec 4310 5 4334
mp 257 4335 1083
mp 4244 4309 4336
spec 4310 1 4334
mp 710 4338 1083
mp 4236 4337 4339
intro 4340
intro 4341
gen 4342
gen 4343
gen 4344
gen 4345
gen 4346
mp 717 4228 4347
intro 4348
mp 350 1083 1083
intro 4350
intro 4351
mp 367 1083 4352
intro 4353
dne 4354
mp 350 1083 4355
mp 365 1083 1083
intro 4357
intro 4358
mp 367 1083 4359
intro 4360
dne 4361
spec 4239 1 1083
* 243 5
+ 4364 17
= 4365 1
= 1 248
refl 127
law 4368
subst 4367 127 361 1083 4369
= 4365 42
= 558 249
spec 66 346 1083
spec 4372 1 4373
refl 352
law 4375
subst 4371 351 360 4374 4376
subst 4366 361 127 4370 4377
mp 353 4363 4378
intro 4379
mp 4241 1083 4380
intro 4381
gen 4382
mp 364 4362 4383
intro 4384
dne 4385
mp 356 4356 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
gen 4392
mp 698 4349 4393
intro 4394
imp 659 89
all 4396
= 112 17
+ 654 17
= 655 4399
+ 1 127
= 4401 3270
= 127 112
imp 4402 4403
+ 1 248
= 4405 13
= 248 5
imp 4406 4407
all 4408
spec 46 112 1083
spec 4409 17 4410
spec 4404 654 4411
* 649 17
+ 4413 127
= 4414 1
= 258 1
* 649 1
+ 4417 112
+ 4413 112
= 4418 4419
imp 422 3934
imp 121 4421
spec 214 5 1083
spec 4422 1 4423
= 751 649
imp 4425 89
all 4426
imp 4427 89
= 648 906
imp 4429 89
all 4430
imp 4431 89
+ 802 112
= 4433 258
+ 4417 127
= 4435 258
imp 4436 204
imp 4434 4437
imp 4432 4438
= 1282 1228
imp 4440 89
all 4441
imp 4442 89
+ 1283 127
= 4444 263
* 906 1
+ 4446 248
= 4447 263
imp 4448 204
imp 4445 4449
imp 4443 4450
all 4451
= 2697 1462
imp 4453 89
all 4454
imp 4455 89
+ 1363 248
= 4457 270
* 1228 1
+ 4459 17
= 4460 270
imp 4461 204
imp 4458 4462
imp 4456 4463
all 4464
all 4465
= 648 1763
imp 4467 89
all 4468
imp 4469 89
* 1462 5
+ 4471 112
= 4472 821
* 1462 1
+ 4474 17
= 4475 821
imp 4476 204
imp 4473 4477
imp 4470 4478
all 4479
all 4480
all 4481
= 655 826
= 658 826
imp 4484 204
imp 4483 4485
imp 653 4486
all 4487
all 4488
all 4489
all 4490
spec 667 248 1083
spec 4491 127 4492
spec 4482 17 4493
spec 4466 112 4494
spec 4452 1 4495
spec 4439 5 4496
mp 4428 4497 1083
mp 659 4498 1083
mp 656 4499 1083
mp 108 4424 4500
= 1282 906
imp 4502 89
all 4503
imp 4504 89
= 4414 258
= 4418 258
imp 4507 422
imp 4506 4508
imp 4505 4509
= 2697 1228
imp 4511 89
all 4512
imp 4513 89
+ 1283 248
= 4515 263
+ 4446 127
= 4517 263
imp 4518 204
imp 4516 4519
imp 4514 4520
all 4521
= 2681 1462
imp 4523 89
all 4524
imp 4525 89
+ 1363 258
= 4527 270
imp 4528 4462
imp 4526 4529
all 4530
all 4531
spec 4482 112 4493
spec 4532 17 4533
spec 4522 5 4534
spec 4510 1 4535
mp 653 4536 1083
mp 656 4537 1083
mp 659 4538 1083
mp 204 4501 4539
subst 3968 5 1 4540 3970
subst 2554 1 5 4541 2556
refl 4399
law 4543
subst 4420 5 1 4542 4544
= 1 4433
refl 658
law 4547
subst 4546 658 248 1083 4548
subst 4416 658 4399 4545 4549
subst 4415 248 4399 4550 1083
mp 4400 4412 4551
mp 4398 1083 4552
intro 4553
gen 4554
mp 4397 1083 4555
intro 4556
dne 4557
mp 37 1083 4558
intro 4559
gen 4560
mp 676 1083 4561
intro 4562
dne 4563
intro 4564
mp 684 1083 1083
intro 4566
intro 4567
mp 686 1083 4568
intro 4569
dne 4570
mp 684 4565 4571
intro 4572
mp 330 1083 1083
intro 4574
intro 4575
mp 686 1083 4576
intro 4577
dne 4578
mp 330 4573 4579
intro 4580
mp 687 4581 1083
intro 4582
mp 677 1083 1083
intro 4584
intro 4585
mp 679 1083 4586
intro 4587
dne 4588
mp 677 4583 4589
intro 4590
mp 672 1083 1083
intro 4592
intro 4593
mp 679 1083 4594
intro 4595
dne 4596
mp 672 4591 4597
intro 4598
mp 680 4599 1083
intro 4600
intro 4601
gen 4602
gen 4603
gen 4604
gen 4605
mp 693 4395 4606
intro 4607
s 4414
+ 4609 1
= 4610 4414
imp 4611 89
all 4612
imp 4613 89
spec 181 655 1083
+ 4433 1
= 4616 4414
imp 4617 89
all 4618
imp 4619 89
= 4610 4433
imp 4621 89
all 4622
imp 4623 89
* 906 112
+ 4625 248
s 4626
+ 4627 1
* 906 17
+ 4629 127
= 4628 4630
imp 4631 89
all 4632
imp 4633 89
+ 4630 1
= 4635 5
imp 4636 89
all 4637
imp 4638 89
= 4628 5
imp 4640 89
all 4641
imp 4642 89
imp 4639 4643
imp 4634 4644
* 1228 127
+ 4646 258
s 4647
+ 4648 1
= 4649 17
imp 4650 89
all 4651
imp 4652 89
= 4649 5
imp 4654 89
all 4655
imp 4656 89
imp 108 4657
imp 4653 4658
all 4659
s 655
spec 125 4661 1083
spec 4660 658 4662
spec 4645 655 4663
+ 4413 649
+ 4665 1
= 4666 4433
imp 4667 89
all 4668
imp 4669 89
= 4610 4665
imp 4671 89
all 4672
imp 4673 89
+ 4625 906
= 4628 4675
imp 4676 89
all 4677
imp 4678 89
+ 4675 1
= 4680 5
imp 4681 89
all 4682
imp 4683 89
imp 4684 4643
imp 4679 4685
+ 654 647
spec 4660 4687 4662
spec 4686 658 4688
+ 4413 647
+ 4690 1
= 4691 4665
imp 4692 89
all 4693
imp 4694 89
= 4610 4690
imp 4696 89
all 4697
imp 4698 89
+ 4625 649
= 4628 4700
imp 4701 89
all 4702
imp 4703 89
+ 4700 1
= 4705 5
imp 4706 89
all 4707
imp 4708 89
imp 4709 4643
imp 4704 4710
+ 654 241
spec 4660 4712 4662
spec 4711 4687 4713
= 4661 4712
= 4609 1
imp 4716 4643
spec 110 4661 1083
spec 4717 4712 4718
= 1 4690
addS 654 112
law 4721
refl 4712
law 4723
subst 4720 4712 4661 4722 4724
mp 4715 4719 4725
mp 4699 4714 4726
+ 4413 1
= 4728 4413
imp 4729 89
all 4730
imp 4731 89
+ 4625 1
= 4733 4625
imp 4734 89
all 4735
imp 4736 89
= 1282 5
imp 4738 89
all 4739
imp 4740 89
+ 4625 5
= 4705 4742
imp 4743 89
all 4744
imp 4745 89
imp 4741 4746
imp 4737 4747
+ 4646 1
= 4749 4646
imp 4750 89
all 4751
imp 4752 89
+ 4646 17
+ 4754 1
+ 4646 5
= 4755 4756
imp 4757 89
all 4758
imp 4759 89
imp 108 4760
imp 4753 4761
all 4762
* 1462 248
+ 4764 1
= 4765 112
imp 4766 89
all 4767
imp 4768 89
+ 4764 17
+ 4770 1
= 4771 135
imp 4772 89
all 4773
imp 4774 89
imp 108 4775
imp 4769 4776
all 4777
all 4778
spec 144 654 1083
spec 4779 654 4780
spec 4763 241 4781
spec 4748 647 4782
spec 92 654 1083
mp 4732 4783 4784
mp 653 4785 1083
mp 4695 4727 4786
mp 4674 4689 4787
+ 802 1
= 4789 4433
imp 4790 89
all 4791
imp 4792 89
= 4666 802
imp 4794 89
all 4795
imp 4796 89
= 4680 4629
imp 4798 89
all 4799
imp 4800 89
+ 4629 1
= 4802 5
imp 4803 89
all 4804
imp 4805 89
imp 4806 4684
imp 4801 4807
+ 4646 1228
+ 4809 1
= 4810 17
imp 4811 89
all 4812
imp 4813 89
= 4810 5
imp 4815 89
all 4816
imp 4817 89
imp 108 4818
imp 4814 4819
all 4820
spec 125 4687 1083
spec 4821 657 4822
spec 4808 658 4823
* 649 168
+ 4825 1
= 4826 802
imp 4827 89
all 4828
imp 4829 89
= 4666 4825
imp 4831 89
all 4832
imp 4833 89
* 906 241
= 4680 4835
imp 4836 89
all 4837
imp 4838 89
+ 4835 1
= 4840 5
imp 4841 89
all 4842
imp 4843 89
imp 4844 4684
imp 4839 4845
* 647 6
spec 4821 4847 4822
spec 4846 657 4848
= 4687 4847
= 4665 1
imp 4851 4684
spec 110 4687 1083
spec 4852 4847 4853
= 1 4825
mulS 647 5
law 4856
refl 4847
law 4858
subst 4855 4847 4687 4857 4859
mp 4850 4854 4860
mp 4834 4849 4861
= 1282 649
imp 4863 89
all 4864
imp 4865 89
= 2697 906
imp 4867 89
all 4868
imp 4869 89
= 4840 1283
imp 4871 89
all 4872
imp 4873 89
imp 3555 4874
imp 4870 4875
= 2681 1228
imp 4877 89
all 4878
imp 4879 89
* 1228 17
+ 4881 1
= 4882 1363
imp 4883 89
all 4884
imp 4885 89
imp 108 4886
imp 4880 4887
all 4888
= 2558 112
imp 4890 89
all 4891
imp 4892 89
+ 2682 1
= 4894 148
imp 4895 89
all 4896
imp 4897 89
imp 108 4898
imp 4893 4899
all 4900
all 4901
spec 157 647 1083
spec 4902 647 4903
spec 4889 6 4904
spec 4876 1 4905
spec 92 647 1083
mp 4866 4906 4907
mp 186 4908 1083
mp 4830 4862 4909
mp 4797 4824 4910
= 658 658
spec 4791 17 1083
mp 4912 4913 4548
intro 4914
mp 4793 4911 4915
mp 4670 4788 4916
mp 4624 4664 4917
= 658 655
= 4433 1
imp 4920 4639
spec 110 658 1083
spec 4921 655 4922
= 1 4414
refl 655
law 4925
subst 4924 655 248 1083 4926
subst 4920 248 655 4927 1083
mp 4919 4923 4928
mp 4620 4918 4929
mp 4614 4615 4930
intro 4931
imp 204 89
spec 645 1 1083
spec 644 5 4934
mp 4933 4935 1083
mp 186 4932 4936
intro 4937
dne 4938
intro 4939
intro 4940
intro 4941
gen 4942
gen 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 668 4608 4948
intro 4949
imp 2554 89
spec 209 5 2504
imp 430 422
spec 206 5 1083
spec 4953 1 4954
mp 200 4955 1083
mp 204 4952 4956
imp 3934 121
spec 110 5 1083
spec 4958 1 4959
subst 2554 1 5 1083 2556
mp 104 4960 4961
mp 108 1083 4962
intro 4963
mp 4951 4957 4964
intro 4965
gen 4966
gen 4967
mp 646 4950 4968
intro 4969
+ 5 360
= 4971 127
spec 3778 360 1083
* 5 243
+ 17 4974
= 4975 1
= 25 42
spec 15 5 1083
spec 4977 360 4978
subst 4976 361 127 4370 4979
mp 4972 4973 4980
intro 4981
mp 3780 1083 4982
intro 4983
gen 4984
mp 364 4362 4985
intro 4986
dne 4987
intro 4988
gen 4989
gen 4990
gen 4991
gen 4992
mp 643 4970 4993
intro 4994
= 7 127
imp 4996 89
all 4997
imp 4998 89
* 6 248
s 5000
* 5001 1
* 2162 17
s 5003
= 5002 5004
imp 5005 89
all 5006
imp 5007 89
imp 4999 5008
all 5009
imp 5010 89
all 5011
imp 204 471
imp 387 5013
all 5014
* 6 258
s 5016
* 5017 1
* 2072 17
s 5019
= 5018 5020
imp 5021 89
all 5022
imp 5023 89
imp 526 5024
all 5025
imp 5026 89
all 5027
imp 5028 89
imp 5015 5029
imp 463 5030
spec 543 17 1083
spec 5031 5 5032
mp 581 5033 1083
mp 588 5034 1083
= 5 2287
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 2286 5040
imp 5041 89
imp 784 3216
imp 769 5043
all 5044
all 5045
imp 5046 89
imp 5042 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
s 4364
* 242 248
+ 5054 17
* 5053 5055
+ 248 5056
= 5057 250
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 247 5062
imp 5063 89
* 2223 112
s 5065
* 2222 263
+ 5067 127
* 5066 5068
+ 263 5069
= 5070 607
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 605 5075
imp 5076 89
imp 614 5077
imp 599 5078
all 5079
all 5080
imp 5081 89
imp 5064 5082
imp 5083 89
s 351
* 345 127
+ 5086 5
* 5085 5087
+ 127 5088
spec 5050 5089 1083
= 25 242
imp 5091 89
all 5092
imp 5093 89
imp 121 3943
spec 175 5 1083
spec 5095 345 5096
= 128 242
imp 5098 89
all 5099
imp 5100 89
= 25 127
imp 5102 89
all 5103
imp 5104 89
= 113 248
imp 5106 89
all 5107
imp 5108 89
imp 2979 121
imp 5109 5110
= 128 17
imp 5112 89
all 5113
imp 5114 89
imp 108 721
imp 5115 5116
all 5117
spec 125 5 1083
spec 5118 112 5119
spec 5111 345 5120
mp 5105 5121 1083
+ 2030 1
= 5123 242
imp 5124 89
all 5125
imp 5126 89
= 128 2030
imp 5128 89
all 5129
imp 5130 89
* 51 248
= 2975 5132
imp 5133 89
all 5134
imp 5135 89
+ 5132 1
= 5137 5
imp 5138 89
all 5139
imp 5140 89
imp 5141 2979
imp 5136 5142
= 2987 17
imp 5144 89
all 5145
imp 5146 89
imp 108 2991
imp 5147 5148
all 5149
spec 125 112 1083
spec 5150 2007 5151
spec 5143 345 5152
= 112 2007
imp 4041 2979
spec 110 112 1083
spec 5155 2007 5156
= 1 2030
spec 56 112 1083
refl 2007
law 5160
subst 5158 2007 112 5159 5161
mp 5154 5157 5162
mp 5131 5153 5163
= 128 127
imp 5165 89
all 5166
imp 5167 89
= 216 241
imp 5169 89
all 5170
imp 5171 89
= 216 647
imp 5173 89
all 5174
imp 5175 89
= 5137 654
imp 5177 89
all 5178
imp 5179 89
imp 2979 5180
imp 5176 5181
= 216 649
imp 5183 89
all 5184
imp 5185 89
+ 2045 1
= 5187 802
imp 5188 89
all 5189
imp 5190 89
imp 108 5191
imp 5186 5192
all 5193
= 5187 148
imp 5195 89
all 5196
imp 5197 89
imp 108 5198
imp 581 5199
all 5200
all 5201
spec 157 51 1083
spec 5202 168 5203
spec 5194 112 5204
spec 5182 112 5205
spec 220 17 1083
mp 5172 5206 5207
spec 92 112 1083
mp 5168 5208 5209
mp 5127 5164 5210
mp 5101 5122 5211
mp 5094 5097 5212
mp 247 1083 5213
* 1 5087
+ 5215 127
* 5216 346
+ 5217 5
= 5089 5218
spec 5059 5216 1083
s 558
* 5221 5055
+ 248 5222
* 1 5055
+ 5224 248
* 5225 243
+ 5226 17
= 5223 5227
s 4245
* 2161 258
+ 5230 5
* 5229 5231
+ 258 5232
* 1 5231
+ 5234 258
* 5235 2162
+ 5236 5
= 5233 5237
all 5238
s 4264
* 2222 17
+ 5241 5
* 5240 5242
+ 17 5243
* 1 5242
+ 5245 17
* 5246 2223
+ 5247 5
= 5244 5248
all 5249
all 5250
spec 556 345 1083
spec 5251 127 5252
spec 5239 5 5253
spec 5228 1 5254
mp 5219 5220 5255
intro 5256
mp 5061 5214 5257
intro 5258
mp 5064 1083 5259
= 4311 5069
imp 5261 89
all 5262
imp 5263 89
* 2117 1
= 5265 5
imp 5266 89
all 5267
imp 5268 89
= 2593 2123
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 2121 5274
imp 5275 89
imp 5269 5276
imp 2130 5277
+ 5230 112
* 5004 5279
* 647 270
s 5281
= 169 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 17
= 821 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
* 5282 1
= 5296 5
imp 5297 89
all 5298
imp 5299 89
+ 821 5
= 5301 5288
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5286 5306
imp 5307 89
imp 5300 5308
imp 5295 5309
all 5310
= 169 3372
imp 5312 89
all 5313
imp 5314 89
+ 3377 17
= 826 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
* 3372 1
= 5324 5
imp 5325 89
all 5326
imp 5327 89
+ 826 5
= 5329 5316
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5315 5334
imp 5335 89
imp 5328 5336
imp 5323 5337
all 5338
all 5339
= 833 250
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 247 5345
imp 5346 89
+ 833 5
= 5348 250
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 247 5353
imp 5354 89
imp 562 5355
imp 5347 5356
all 5357
all 5358
all 5359
spec 576 258 1083
spec 5360 248 5361
spec 5340 5 5362
spec 5311 1 5363
spec 5278 5280 5364
mp 614 5365 1083
= 4311 5066
imp 5367 89
all 5368
imp 5369 89
* 906 263
s 5371
* 5372 127
s 5373
= 5265 5374
imp 5375 89
all 5376
imp 5377 89
* 5374 5
= 5265 5379
imp 5380 89
all 5381
imp 5382 89
imp 5378 5383
= 5296 17
imp 5385 89
all 5386
imp 5387 89
= 5296 69
imp 5389 89
all 5390
imp 5391 89
imp 5388 5392
all 5393
spec 407 5001 1083
spec 5394 5004 5395
spec 5384 5279 5396
* 6 263
s 5398
* 5399 1
= 5400 5374
imp 5401 89
all 5402
imp 5403 89
imp 820 5404
spec 5405 5 1083
mp 599 5406 1083
mp 5370 5397 5407
mp 5264 5366 5408
intro 5409
intro 5410
gen 5411
gen 5412
mp 5081 5260 5413
intro 5414
mp 5084 5090 5415
intro 5416
mp 5052 1083 5417
intro 5418
gen 5419
mp 5012 5035 5420
intro 5421
dne 5422
intro 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 638 4995 5430
intro 5431
mp 247 1083 1083
intro 5433
intro 5434
mp 256 1083 5435
intro 5436
dne 5437
mp 247 1083 5438
mp 254 1083 1083
intro 5440
intro 5441
mp 256 1083 5442
intro 5443
dne 5444
+ 258 17
= 5446 2287
imp 5447 89
all 5448
imp 5449 89
= 4245 17
imp 5451 89
all 5452
+ 263 112
+ 2228 127
= 5454 5455
imp 5456 89
all 5457
imp 5458 89
* 8 2162
+ 5460 112
= 5446 5461
spec 5457 8 1083
* 18 2223
+ 5464 127
= 3270 5465
* 5 2162
+ 5467 112
refl 258
law 5469
subst 2069 258 5468 1083 5470
* 17 2223
+ 5472 127
+ 5473 1
= 5474 5465
= 1 112
* 2223 5
= 1 5477
refl 4245
law 5479
subst 5478 4245 17 1083 5480
refl 17
law 5482
subst 5476 17 4245 5481 5483
+ 5473 5477
= 5485 1
* 127 248
* 1 5487
* 1 248
* 5 5487
* 5 248
+ 5491 112
+ 5490 5492
+ 5 5493
+ 5489 5494
+ 5488 5495
+ 1 5496
= 1 5465
= 5465 1
+ 5490 5491
+ 5 5500
+ 5489 5501
+ 5488 5502
+ 1 5503
+ 5504 112
* 248 258
* 5 5506
* 5 258
* 17 5506
* 17 258
+ 5509 5510
+ 17 5511
+ 5508 5512
+ 5507 5513
+ 5 5514
+ 5515 127
= 5516 1
+ 5503 112
+ 1 5518
+ 5514 127
+ 5 5520
= 5521 8
= 5520 1
+ 5502 112
+ 5488 5524
+ 5513 127
+ 5507 5526
+ 5507 1
= 5527 5528
= 5526 1
+ 5501 112
+ 5489 5531
+ 5512 127
+ 5508 5533
+ 5508 1
= 5534 5535
= 5533 1
+ 5500 112
+ 5 5538
+ 5511 127
+ 17 5540
= 5541 25
+ 5511 1
+ 5510 1
+ 5509 5544
= 5543 5545
* 258 263
* 112 5547
+ 5548 5
+ 5549 1
+ 5548 8
= 5550 5551
all 5552
spec 23 5490 1083
spec 5553 5491 5554
spec 5546 112 5555
refl 5539
law 5557
subst 5542 5538 5493 5556 5558
+ 5512 1
+ 17 5543
= 5560 5561
+ 112 8
= 159 5563
all 5564
spec 23 5 1083
spec 5565 5500 5566
spec 5562 112 5567
subst 5537 5539 5494 5559 5568
refl 5532
law 5570
subst 5536 5531 5494 5569 5571
+ 5513 1
+ 5508 5560
= 5573 5574
* 17 263
+ 5576 5
+ 5577 1
+ 5576 8
= 5578 5579
all 5580
spec 23 5489 1083
spec 5581 5501 5582
spec 5575 112 5583
subst 5530 5532 5495 5572 5584
refl 5525
law 5586
subst 5529 5524 5495 5585 5587
+ 5514 1
+ 5507 5573
= 5589 5590
* 17 5547
+ 5592 5
+ 5593 1
+ 5592 8
= 5594 5595
all 5596
spec 23 5488 1083
spec 5597 5502 5598
spec 5591 112 5599
subst 5523 5525 5496 5588 5600
refl 5519
law 5602
subst 5522 5518 5496 5601 5603
+ 5515 1
+ 5 5589
= 5605 5606
spec 23 1 1083
spec 22 5503 5608
spec 5607 112 5609
subst 5517 5519 5497 5604 5610
= 5465 4401
= 5464 1
+ 5487 248
+ 51 5614
* 13 5615
+ 5506 258
+ 51 5617
* 1195 5618
= 5619 1
+ 5488 5489
+ 1 5621
+ 5622 5501
+ 5507 5508
+ 5 5624
+ 5625 5512
= 5626 1
+ 5621 5501
+ 1 5628
+ 5624 5512
+ 5 5630
= 5631 8
+ 5624 1
+ 5507 5535
= 5633 5634
spec 5597 5489 5598
spec 5635 5501 5636
refl 5629
law 5638
subst 5632 5628 5503 5637 5639
+ 5625 1
+ 5 5633
= 5641 5642
spec 22 5621 5608
spec 5643 5501 5644
subst 5627 5629 5504 5640 5645
* 1 5615
* 5 5615
+ 5647 5648
* 5 5618
* 17 5618
+ 5650 5651
= 5652 1
+ 5622 5648
+ 5625 5651
= 5655 5641
= 5651 1
* 5 51
* 5 5614
+ 5658 5659
* 17 51
* 17 5617
+ 5661 5662
= 5663 1
+ 5 5659
+ 17 5662
= 5666 25
+ 5506 1
* 17 5668
+ 5509 70
= 5669 5670
* 112 8
+ 148 396
= 5672 5673
all 5674
spec 74 5 1083
spec 5675 5487 5676
spec 5671 248 5677
refl 5665
law 5679
subst 5667 5659 5500 5678 5680
+ 1 5662
= 5663 5682
spec 53 5 1083
refl 5660
law 5685
subst 5683 5658 5 5684 5686
subst 5664 5665 5501 5681 5687
* 17 216
+ 5661 70
= 5689 5690
spec 5675 51 5676
spec 5691 5614 5692
subst 5657 5660 5501 5688 5693
refl 5654
law 5695
subst 5656 5648 5501 5694 5696
+ 1 5651
= 5652 5698
= 5650 1
* 1 5614
+ 52 5701
* 5 5617
+ 5658 5703
= 5704 1
+ 1 5701
+ 5 5703
= 5707 8
* 5 5668
+ 5507 59
= 5709 5710
spec 74 1 1083
spec 73 5487 5712
spec 5711 248 5713
refl 5706
law 5715
subst 5708 5701 5621 5714 5716
+ 1 5703
= 5704 5718
spec 53 1 1083
refl 5702
law 5721
subst 5719 52 1 5720 5722
subst 5705 5706 5622 5717 5723
* 5 216
+ 5658 59
= 5725 5726
spec 73 51 5712
spec 5727 5614 5728
subst 5700 5702 5622 5724 5729
refl 5649
law 5731
subst 5699 5647 5622 5730 5732
subst 5653 5654 5623 5697 5733
* 1195 1
+ 59 70
= 5735 5736
spec 80 1 1083
spec 79 5 5738
spec 5737 5615 5739
subst 5620 5649 5623 5734 5740
subst 5620 5623 5504 5646 5741
* 13 2162
* 1195 2223
= 5744 5735
= 2223 1
+ 5614 51
+ 5617 51
= 5748 1
+ 51 248
+ 5487 5750
+ 5506 216
+ 51 5668
= 5752 5753
+ 5547 8
+ 5547 1
+ 5 5756
= 5755 5757
all 5758
spec 34 5487 1083
spec 5759 51 5760
spec 5754 248 5761
+ 248 51
+ 5487 5763
+ 258 51
+ 5506 5765
= 5766 5668
+ 1 258
= 2987 5768
spec 15 248 1083
spec 5769 51 5770
refl 5764
law 5772
subst 5767 5763 5750 5771 5773
+ 5617 1
+ 5506 2987
= 5775 5776
+ 5547 5
+ 5778 1
= 5779 5755
all 5780
spec 23 5487 1083
spec 5781 248 5782
spec 5777 51 5783
subst 5749 5764 5751 5774 5784
subst 5749 5751 5615 5762 5785
s 5614
= 1 5748
+ 5614 0
s 5789
+ 5617 0
s 5791
= 5792 193
add0 5614
law 5794
refl 5790
law 5796
subst 5793 5789 5614 5795 5797
addS 5614 0
law 5799
subst 5749 5790 5787 5798 5800
refl 5747
law 5802
subst 5788 5747 5787 5801 5803
= 2223 193
= 2222 1
+ 51 127
* 5807 248
* 5750 258
= 5809 1
+ 248 5487
spec 5769 5487 5770
+ 5132 5487
* 51 258
+ 5814 5506
+ 1 5506
= 5815 5816
spec 56 248 1083
refl 5813
law 5819
subst 5817 5132 248 5818 5820
* 5750 1
* 248 1
+ 55 5823
= 5822 5824
+ 51 5
* 5826 1
+ 55 59
= 5827 5828
all 5829
spec 80 51 1083
spec 5830 127 5831
spec 5825 248 5832
subst 5810 5813 5811 5821 5833
subst 5810 5811 5614 5812 5834
* 1 258
= 2222 5836
= 649 1
+ 127 51
= 2975 4405
spec 15 127 1083
spec 5840 51 5841
= 1 5763
= 5763 1
+ 127 0
s 5845
+ 248 0
s 5847
= 5848 193
add0 127
law 5850
refl 5846
law 5852
subst 5849 5845 127 5851 5853
addS 127 0
law 5855
subst 5844 5846 647 5854 5856
refl 5839
law 5858
subst 5843 5839 647 5857 5859
subst 5838 5839 5807 5842 5860
refl 2161
law 5862
subst 5837 647 5807 5861 5863
subst 5806 5808 5614 5835 5864
refl 2162
law 5866
subst 5805 2161 5614 5865 5867
subst 5746 5787 5747 5804 5868
subst 5746 5747 5615 5786 5869
refl 5743
law 5871
subst 5745 2162 5615 5870 5872
= 5464 2228
spec 4977 1 4978
refl 5460
law 5876
subst 5874 8 13 5875 5877
subst 5613 5743 5616 5873 5878
subst 5613 5616 5504 5742 5879
refl 5461
law 5881
subst 5612 5460 5504 5880 5882
subst 5499 5505 5497 5611 5883
subst 5498 5461 5497 5884 5882
+ 5494 5622
+ 5510 127
+ 5509 5887
+ 17 5888
+ 5889 5625
= 5890 1
+ 5489 5493
+ 5488 5892
+ 1 5893
+ 5 5894
+ 5508 5888
+ 5507 5896
+ 5 5897
+ 17 5898
= 5899 1
+ 5 5893
+ 1 5901
+ 17 5897
+ 5 5903
= 5904 8
= 5903 1
+ 5 5892
+ 5488 5907
+ 17 5896
+ 5507 5909
= 5910 5528
+ 17 5535
+ 5508 25
= 5912 5913
+ 5 113
= 5563 5915
all 5916
spec 34 5 1083
spec 5917 5489 5918
spec 5914 5493 5919
refl 5908
law 5921
subst 5911 5907 5495 5920 5922
+ 17 5528
+ 5507 25
= 5924 5925
spec 5917 5488 5918
spec 5926 5892 5927
subst 5906 5908 5496 5923 5928
refl 5902
law 5930
subst 5905 5901 5496 5929 5931
spec 5917 1 5918
spec 32 5893 5933
subst 5900 5902 5497 5932 5934
+ 5493 5622
+ 5 5936
+ 5888 5625
+ 17 5938
= 5939 25
= 5938 1
+ 5489 5492
+ 5488 5942
+ 1 5943
+ 5490 5944
+ 5508 5887
+ 5507 5946
+ 5 5947
+ 5509 5948
= 5949 1
+ 5490 5943
+ 1 5951
+ 5509 5947
+ 5 5953
= 5954 8
= 5953 1
+ 5490 5942
+ 5488 5957
+ 5509 5946
+ 5507 5959
= 5960 5528
+ 5509 5535
+ 5509 1
+ 5508 5963
= 5962 5964
+ 5548 1
+ 5 5966
= 5551 5967
all 5968
spec 34 5490 1083
spec 5969 5489 5970
spec 5965 5492 5971
refl 5958
law 5973
subst 5961 5957 5892 5972 5974
+ 5509 5528
+ 5507 5963
= 5976 5977
spec 5969 5488 5970
spec 5978 5942 5979
subst 5956 5958 5893 5975 5980
refl 5952
law 5982
subst 5955 5951 5893 5981 5983
+ 5509 8
+ 5 5963
= 5985 5986
spec 5969 1 5970
spec 5987 5943 5988
subst 5950 5952 5894 5984 5989
+ 5492 5622
+ 5490 5991
+ 5887 5625
+ 5509 5993
= 5994 5963
= 5993 1
+ 5489 112
+ 5488 5997
+ 1 5998
+ 5491 5999
+ 5508 127
+ 5507 6001
+ 5 6002
+ 5510 6003
= 6004 1
+ 5491 5998
+ 1 6006
+ 5510 6002
+ 5 6008
= 6009 8
= 6008 1
+ 5491 5997
+ 5488 6012
+ 5510 6001
+ 5507 6014
= 6015 5528
+ 5510 5535
+ 5508 5544
= 6017 6018
* 112 263
+ 6020 8
+ 6020 1
+ 5 6022
= 6021 6023
all 6024
spec 34 5491 1083
spec 6025 5489 6026
spec 6019 112 6027
refl 6013
law 6029
subst 6016 6012 5942 6028 6030
+ 5510 5528
+ 5507 5544
= 6032 6033
spec 6025 5488 6026
spec 6034 5997 6035
subst 6011 6013 5943 6031 6036
refl 6007
law 6038
subst 6010 6006 5943 6037 6039
+ 5510 8
+ 5 5544
= 6041 6042
spec 6025 1 6026
spec 6043 5998 6044
subst 6005 6007 5944 6040 6045
+ 112 5622
+ 5491 6047
+ 127 5625
+ 5510 6049
= 6050 5544
= 6049 1
+ 112 5621
+ 1 6053
+ 127 5624
+ 5 6055
= 6056 8
= 6055 1
+ 112 5489
+ 5488 6059
+ 127 5508
+ 5507 6061
= 6062 5528
= 128 4401
spec 15 112 1083
spec 6064 5489 6065
refl 6060
law 6067
subst 6063 6059 5997 6066 6068
+ 127 5528
+ 5507 128
= 6070 6071
+ 248 8
+ 5 2975
= 6073 6074
all 6075
spec 34 112 1083
spec 6076 5488 6077
spec 6072 5489 6078
subst 6058 6060 5998 6069 6079
refl 6054
law 6081
subst 6057 6053 5998 6080 6082
+ 127 8
+ 5 128
= 6084 6085
spec 6076 1 6077
spec 6086 5621 6087
subst 6052 6054 5999 6083 6088
refl 6048
law 6090
subst 6051 6047 5999 6089 6091
+ 5887 1
+ 5510 128
= 6093 6094
+ 6020 5
+ 6096 1
= 6097 6021
all 6098
spec 23 5491 1083
spec 6099 112 6100
spec 6095 5622 6101
subst 5996 6048 6000 6092 6102
subst 5996 6000 5944 6046 6103
refl 5992
law 6105
subst 5995 5991 5944 6104 6106
+ 5888 1
+ 5509 6093
= 6108 6109
spec 5553 5492 5554
spec 6110 5622 6111
subst 5941 5992 5945 6107 6112
subst 5941 5945 5894 5990 6113
refl 5937
law 6115
subst 5940 5936 5894 6114 6116
+ 5889 1
+ 17 6108
= 6118 6119
spec 5565 5493 5566
spec 6120 5622 6121
subst 5891 5937 5895 6117 6122
subst 5891 5895 5497 5935 6123
+ 5494 4245
+ 5889 5477
= 6126 6118
= 5477 1
* 5615 1
* 5618 5
= 6130 1
* 5614 1
+ 55 6132
* 5617 5
+ 222 6134
= 6135 1
+ 1 6132
+ 5 6134
= 6138 8
= 6134 1
* 5487 1
+ 6141 5823
* 5506 5
* 258 5
+ 6143 6144
= 6145 1
+ 5488 5823
+ 5507 6144
= 6148 5528
* 258 1
= 6150 5836
spec 66 248 1083
spec 6151 1 6152
refl 6147
law 6154
subst 6149 5823 5489 6153 6155
+ 1 6144
= 6145 6157
= 6143 1
* 127 5489
* 248 5508
= 6161 1
* 1 127
* 6163 248
* 5491 1
* 5 5823
= 6165 6166
spec 86 1 1083
spec 85 127 6168
spec 6167 248 6169
* 127 1
* 6171 248
* 248 5
* 6173 258
= 6174 5836
= 5823 5489
spec 66 127 1083
spec 6176 1 6177
refl 6172
law 6179
subst 6175 6171 6163 6178 6180
= 1 6174
* 6173 1
* 248 59
= 6183 6184
* 6144 1
* 258 59
= 6186 6187
all 6188
spec 86 127 1083
spec 6189 1 6190
spec 6185 248 6191
subst 6182 6172 6160 6192 6180
subst 6162 6172 6164 6181 6193
subst 6162 6164 5488 6170 6194
* 127 5823
* 248 6144
= 6197 5823
refl 6196
law 6199
subst 6198 5823 5489 6153 6200
* 5506 1
* 248 6150
= 6202 6203
spec 6189 248 6190
spec 6204 1 6205
subst 6159 6196 6160 6201 6206
subst 6159 6160 5488 6195 6207
refl 6142
law 6209
subst 6158 6141 5488 6208 6210
subst 6146 6147 5621 6156 6211
* 5617 1
+ 6202 6150
= 6213 6214
* 5778 1
* 5547 1
+ 6217 59
= 6216 6218
all 6219
spec 80 5487 1083
spec 6220 248 6221
spec 6215 1 6222
subst 6140 6142 5621 6212 6223
refl 6137
law 6225
subst 6139 6132 5621 6224 6226
+ 1 6134
= 6135 6228
spec 56 1 1083
refl 6133
law 6231
subst 6229 55 1 6230 6232
subst 6136 6137 5622 6227 6233
* 5618 1
+ 55 6213
= 6235 6236
spec 5830 5614 5831
spec 6237 1 6238
subst 6131 6133 5622 6234 6239
= 5477 64
subst 6241 2162 5615 5870 5480
subst 6128 6129 5622 6240 6242
refl 6125
law 6244
subst 6127 4245 5622 6243 6245
+ 1 5477
= 5485 6247
= 5473 1
= 5473 4401
= 5472 1
= 5472 70
refl 5467
law 6253
subst 6252 2162 5615 5870 6254
subst 6251 5648 5501 5694 6255
refl 5468
law 6257
subst 6250 5467 5501 6256 6258
subst 6249 5531 5494 5569 6259
+ 5468 4245
refl 6261
law 6262
subst 6248 5468 5494 6260 6263
subst 5486 6125 5886 6246 6264
subst 5486 5886 5497 6124 6265
subst 5486 5497 5461 5885 6266
subst 5475 4245 17 5484 6267
subst 5466 5468 258 5471 6268
mp 5462 5463 6269
intro 6270
mp 5459 1083 6271
intro 6272
gen 6273
mp 5453 1083 6274
intro 6275
dne 6276
mp 5450 1083 6277
intro 6278
gen 6279
mp 253 5445 6280
intro 6281
dne 6282
mp 567 5439 6283
intro 6284
intro 6285
intro 6286
gen 6287
gen 6288
gen 6289
gen 6290
gen 6291
mp 577 5432 6292
intro 6293
* 127 112
+ 6295 17
* 752 6296
+ 112 6297
= 6298 1
* 5 112
* 1 6300
* 17 112
* 1 6302
* 112 112
* 17 6304
* 1 6305
+ 17 6302
+ 5 6307
+ 6306 6308
+ 6303 6309
+ 6301 6310
+ 64 6311
* 5 6296
+ 6313 112
* 6314 647
+ 6315 17
= 1 6316
= 6316 1
+ 6306 6307
+ 6303 6319
+ 6301 6320
+ 64 6321
+ 6322 5
* 5 17
* 17 127
* 5 6325
* 112 127
* 5 6327
* 127 127
* 112 6329
* 5 6330
+ 112 6327
+ 6331 6332
+ 6328 6333
+ 6326 6334
+ 6324 6335
+ 6336 17
= 6337 1
+ 6321 5
+ 64 6339
+ 6335 17
+ 6324 6341
+ 6324 1
= 6342 6343
= 6341 1
+ 6320 5
+ 6301 6346
+ 6334 17
+ 6326 6348
+ 6326 1
= 6349 6350
= 6348 1
+ 6319 5
+ 6303 6353
+ 6333 17
+ 6328 6355
+ 6328 1
= 6356 6357
= 6355 1
+ 6307 5
+ 6306 6360
+ 6332 17
+ 6331 6362
+ 6331 1
= 6363 6364
= 6362 1
+ 5 6302
+ 17 6367
+ 112 25
+ 17 113
= 6369 6370
all 6086
spec 34 17 1083
spec 6372 5 6373
spec 6371 6302 6374
+ 6302 5
+ 17 6376
+ 6327 17
+ 112 6378
= 6379 113
+ 6327 1
+ 1 6327
= 6381 6382
spec 15 6302 1083
spec 6383 5 6384
refl 6377
law 6386
subst 6380 6376 6367 6385 6387
+ 6332 1
+ 112 6381
= 6389 6390
+ 3080 1
= 6392 6084
all 6393
spec 23 17 1083
spec 6394 6302 6395
spec 6391 5 6396
subst 6366 6377 6368 6388 6397
subst 6366 6368 6308 6375 6398
refl 6361
law 6400
subst 6365 6360 6308 6399 6401
+ 6333 1
+ 6331 6389
= 6403 6404
* 248 248
* 127 6406
* 17 6407
+ 6408 5
+ 6409 1
+ 6408 8
= 6410 6411
all 6412
spec 23 6306 1083
spec 6413 6307 6414
spec 6405 5 6415
subst 6359 6361 6309 6402 6416
refl 6354
law 6418
subst 6358 6353 6309 6417 6419
+ 6334 1
+ 6328 6403
= 6421 6422
* 17 5487
+ 6424 5
+ 6425 1
+ 6424 8
= 6426 6427
all 6428
spec 23 6303 1083
spec 6429 6319 6430
spec 6423 5 6431
subst 6352 6354 6310 6420 6432
refl 6347
law 6434
subst 6351 6346 6310 6433 6435
+ 6335 1
+ 6326 6421
= 6437 6438
* 112 248
* 17 6440
+ 6441 5
+ 6442 1
+ 6441 8
= 6443 6444
all 6445
spec 23 6301 1083
spec 6446 6320 6447
spec 6439 5 6448
subst 6345 6347 6311 6436 6449
refl 6340
law 6451
subst 6344 6339 6311 6450 6452
+ 6336 1
+ 6324 6437
= 6454 6455
+ 6376 1
+ 6302 8
= 6457 6458
all 6459
spec 23 64 1083
spec 6460 6321 6461
spec 6456 5 6462
subst 6338 6340 6312 6453 6463
= 6316 42
= 6315 1
+ 6303 17
+ 64 6467
+ 51 112
* 6468 6469
+ 6328 112
+ 6324 6471
* 6472 5807
= 6473 1
+ 64 6301
+ 6475 6320
+ 6324 6326
+ 6477 1
+ 6324 6350
= 6478 6479
spec 6460 6301 6461
spec 6480 6320 6481
* 64 6469
* 6467 6469
+ 6483 6484
* 6324 5807
* 6471 5807
+ 6486 6487
= 6488 1
+ 6475 6484
+ 6477 6487
= 6491 6478
= 6487 1
+ 6303 6306
+ 6494 6307
+ 6328 6331
+ 6496 1
+ 6328 6364
= 6497 6498
spec 6429 6306 6430
spec 6499 6307 6500
* 6303 6469
* 17 6469
+ 6502 6503
* 6328 5807
* 112 5807
+ 6505 6506
= 6507 1
+ 6494 6503
+ 6496 6506
= 6510 6497
= 6506 1
+ 5661 6302
* 112 51
+ 6514 6327
= 6515 6382
spec 53 17 1083
refl 6513
law 6518
subst 6516 5661 17 6517 6519
* 112 216
+ 6514 396
= 6521 6522
* 127 8
* 127 5
+ 6525 6171
= 6524 6526
all 6527
spec 74 17 1083
spec 6528 51 6529
spec 6523 112 6530
subst 6512 6513 6307 6520 6531
refl 6509
law 6533
subst 6511 6503 6307 6532 6534
+ 1 6506
= 6507 6536
= 6505 1
* 6303 51
* 6303 112
+ 6539 6540
* 6328 51
* 6328 127
+ 6542 6543
= 6544 1
+ 6303 6540
+ 6328 6543
= 6547 6357
= 6543 1
* 6302 112
* 1 6550
* 6327 127
* 5 6552
= 6553 59
* 6327 1
* 112 6171
= 6555 6556
* 6525 1
* 127 59
= 6558 6559
all 6560
spec 86 17 1083
spec 6561 112 6562
spec 6557 112 6563
refl 6551
law 6565
subst 6554 6550 6305 6564 6566
* 6328 1
* 5 6555
= 6568 6569
spec 85 6302 6168
spec 6570 112 6571
subst 6549 6551 6306 6567 6572
refl 6546
law 6574
subst 6548 6540 6306 6573 6575
+ 1 6543
= 6544 6577
spec 53 6303 1083
refl 6541
law 6580
subst 6578 6539 6303 6579 6581
subst 6545 6546 6494 6576 6582
* 6328 216
+ 6542 6568
= 6584 6585
* 6424 8
* 6424 5
* 6424 1
+ 6588 6589
= 6587 6590
all 6591
spec 74 6303 1083
spec 6592 51 6593
spec 6586 112 6594
subst 6538 6541 6494 6583 6595
refl 6504
law 6597
subst 6537 6502 6494 6596 6598
subst 6508 6509 6495 6535 6599
* 6471 1
+ 6568 396
= 6601 6602
* 6425 1
+ 6589 59
= 6604 6605
all 6606
spec 80 6303 1083
spec 6607 17 6608
spec 6603 6469 6609
subst 6493 6504 6495 6600 6610
subst 6493 6495 6320 6501 6611
refl 6490
law 6613
subst 6492 6484 6320 6612 6614
+ 1 6487
= 6488 6616
= 6486 1
* 64 51
* 64 112
+ 6619 6620
* 6324 51
* 6324 127
+ 6622 6623
= 6624 1
+ 64 6620
+ 6324 6623
= 6627 6343
* 6324 1
* 5 70
= 6629 6630
spec 85 5 6168
spec 6631 112 6632
refl 6626
law 6634
subst 6628 6620 6301 6633 6635
+ 1 6623
= 6624 6637
spec 53 64 1083
refl 6621
law 6640
subst 6638 6619 64 6639 6641
subst 6625 6626 6475 6636 6642
* 6324 216
+ 6622 6629
= 6644 6645
* 6302 8
* 6302 5
* 6302 1
+ 6648 6649
= 6647 6650
all 6651
spec 74 64 1083
spec 6652 51 6653
spec 6646 112 6654
subst 6618 6621 6475 6643 6655
refl 6485
law 6657
subst 6617 6483 6475 6656 6658
subst 6489 6490 6476 6615 6659
* 6472 1
+ 6629 6601
= 6661 6662
* 6376 1
+ 6649 59
= 6664 6665
all 6666
spec 80 64 1083
spec 6667 6467 6668
spec 6663 6469 6669
subst 6474 6485 6476 6660 6670
subst 6474 6476 6322 6482 6671
* 6468 241
* 6472 647
= 6674 6661
= 647 1
+ 112 51
spec 6064 51 6065
= 1 5839
= 5839 1
+ 112 0
s 6681
= 5846 193
add0 112
law 6684
refl 6682
law 6686
subst 6683 6681 112 6685 6687
addS 112 0
law 6689
subst 6680 6682 241 6688 6690
refl 6677
law 6692
subst 6679 6677 241 6691 6693
subst 6676 6677 6469 6678 6694
refl 6673
law 6696
subst 6675 241 6469 6695 6697
* 1 647
= 6315 6699
= 6314 1
+ 64 6303
+ 6702 17
+ 6324 6328
+ 6704 1
+ 6324 6357
= 6705 6706
spec 6460 6303 6461
spec 6707 17 6708
= 6314 3270
= 6313 1
* 1 6367
* 5 25
+ 6324 59
= 6713 6714
spec 73 5 5712
spec 6715 6302 6716
= 6313 59
= 6296 1
= 6296 42
= 6171 6163
spec 66 112 1083
spec 6721 17 6722
refl 546
law 6724
subst 6720 452 6302 6723 6725
subst 6719 6376 6367 6385 6726
refl 549
law 6728
subst 6718 546 6367 6727 6729
subst 6711 6712 6702 6717 6730
refl 550
law 6732
subst 6710 549 6702 6731 6733
subst 6701 6703 6468 6709 6734
refl 551
law 6736
subst 6700 550 6468 6735 6737
subst 6466 6673 6470 6698 6738
subst 6466 6470 6322 6672 6739
refl 552
law 6741
subst 6465 551 6322 6740 6742
subst 6318 6323 6312 6464 6743
subst 6317 552 6312 6744 6742
+ 6306 6367
+ 6303 6746
+ 6301 6747
+ 64 6748
+ 17 6749
+ 17 6327
+ 6331 6751
+ 6328 6752
+ 6326 6753
+ 6324 6754
+ 112 6755
= 6756 1
+ 17 6748
+ 64 6758
+ 112 6754
+ 6324 6760
= 6761 6343
= 6760 1
+ 17 6747
+ 6301 6764
+ 112 6753
+ 6326 6766
= 6767 6350
= 6766 1
+ 17 6746
+ 6303 6770
+ 112 6752
+ 6328 6772
= 6773 6357
= 6772 1
+ 6306 6368
+ 112 6751
+ 6331 6777
= 6778 6364
refl 6776
law 6780
subst 6779 6368 6308 6375 6781
+ 112 6364
+ 6331 113
= 6783 6784
spec 6372 6306 6373
spec 6785 6367 6786
subst 6775 6776 6309 6782 6787
refl 6771
law 6789
subst 6774 6770 6309 6788 6790
+ 112 6357
+ 6328 113
= 6792 6793
spec 6372 6303 6373
spec 6794 6746 6795
subst 6769 6771 6310 6791 6796
refl 6765
law 6798
subst 6768 6764 6310 6797 6799
+ 112 6350
+ 6326 113
= 6801 6802
spec 6372 6301 6373
spec 6803 6747 6804
subst 6763 6765 6311 6800 6805
refl 6759
law 6807
subst 6762 6758 6311 6806 6808
+ 112 6343
+ 6324 113
= 6810 6811
spec 6372 64 6373
spec 6812 6748 6813
subst 6757 6759 6312 6809 6814
= 6298 113
= 6297 1
* 1 112
+ 1 6818
+ 51 6819
* 6820 6367
* 5 127
+ 5 6822
+ 51 6823
* 6824 6751
= 6825 1
+ 6301 6494
+ 64 6827
+ 6367 6828
+ 6326 6496
+ 6324 6830
+ 6751 6831
= 6832 1
+ 6306 6302
+ 6303 6834
+ 6301 6835
+ 64 6836
+ 5 6837
+ 6331 6327
+ 6328 6839
+ 6326 6840
+ 6324 6841
+ 17 6842
= 6843 1
+ 5 6836
+ 64 6845
+ 17 6841
+ 6324 6847
= 6848 6343
= 6847 1
+ 5 6835
+ 6301 6851
+ 17 6840
+ 6326 6853
= 6854 6350
= 6853 1
+ 5 6834
+ 6303 6857
+ 17 6839
+ 6328 6859
= 6860 6357
+ 17 6364
+ 6331 25
= 6862 6863
spec 5917 6306 5918
spec 6864 6302 6865
refl 6858
law 6867
subst 6861 6857 6746 6866 6868
+ 17 6357
+ 6328 25
= 6870 6871
spec 5917 6303 5918
spec 6872 6834 6873
subst 6856 6858 6747 6869 6874
refl 6852
law 6876
subst 6855 6851 6747 6875 6877
+ 17 6350
+ 6326 25
= 6879 6880
spec 5917 6301 5918
spec 6881 6835 6882
subst 6850 6852 6748 6878 6883
refl 6846
law 6885
subst 6849 6845 6748 6884 6886
+ 17 6343
+ 6324 25
= 6888 6889
spec 5917 64 5918
spec 6890 6836 6891
subst 6844 6846 6749 6887 6892
+ 6302 6828
+ 5 6894
+ 6327 6831
+ 17 6896
= 6897 25
= 6896 1
+ 6302 6827
+ 64 6900
+ 6327 6830
+ 6324 6902
= 6903 6343
= 6902 1
+ 6302 6494
+ 6301 6906
+ 6327 6496
+ 6326 6908
= 6909 6350
= 6908 1
+ 6302 6306
+ 6303 6912
+ 6327 6331
+ 6328 6914
= 6915 6357
spec 6383 6306 6384
refl 6913
law 6918
subst 6916 6912 6834 6917 6919
+ 6327 6357
+ 6328 6381
= 6921 6922
+ 5487 8
+ 5487 1
+ 5 6925
= 6924 6926
all 6927
spec 34 6302 1083
spec 6928 6303 6929
spec 6923 6306 6930
subst 6911 6913 6835 6920 6931
refl 6907
law 6933
subst 6910 6906 6835 6932 6934
+ 6327 6350
+ 6326 6381
= 6936 6937
spec 6928 6301 6929
spec 6938 6494 6939
subst 6905 6907 6836 6935 6940
refl 6901
law 6942
subst 6904 6900 6836 6941 6943
+ 6327 6343
+ 6324 6381
= 6945 6946
spec 6928 64 6929
spec 6947 6827 6948
subst 6899 6901 6837 6944 6949
refl 6895
law 6951
subst 6898 6894 6837 6950 6952
+ 6751 1
+ 17 6381
= 6954 6955
spec 5565 6302 5566
spec 6956 6828 6957
subst 6833 6895 6838 6953 6958
subst 6833 6838 6749 6893 6959
* 51 6367
* 6819 6367
+ 6961 6962
* 51 6751
* 6823 6751
+ 6964 6965
= 6966 1
+ 6367 6962
+ 6751 6965
= 6969 6954
= 6965 1
+ 6301 6306
+ 6702 6972
+ 6326 6331
+ 6704 6974
= 6975 1
+ 6303 6972
+ 64 6977
+ 6328 6974
+ 6324 6979
= 6980 6343
+ 6328 6350
+ 6326 6357
= 6982 6983
+ 6424 1
+ 5 6985
= 6427 6986
all 6987
spec 34 6303 1083
spec 6988 6301 6989
spec 6984 6306 6990
refl 6978
law 6992
subst 6981 6977 6827 6991 6993
spec 6707 6972 6708
subst 6976 6978 6828 6994 6995
* 6818 6367
+ 6712 6997
* 5 6751
* 6822 6751
+ 6999 7000
= 7001 1
+ 6702 6997
+ 6704 7000
= 7004 6705
= 7000 1
* 6818 5
* 6818 6302
+ 7007 7008
* 6822 17
* 6822 6327
+ 7010 7011
= 7012 1
+ 6301 7008
+ 6326 7011
= 7015 6350
= 7011 1
* 112 6302
* 1 7018
* 127 6327
* 5 7020
= 7021 59
= 7020 1
* 452 112
* 6295 127
= 7025 6163
refl 7024
law 7027
subst 7026 452 6302 6723 7028
= 1 7025
* 6295 1
* 127 396
= 7031 7032
all 6185
spec 86 112 1083
spec 7034 17 7035
spec 7033 112 7036
subst 7030 7024 7018 7037 7028
subst 7023 7024 6550 7029 7038
subst 7023 6550 6305 6564 7039
refl 7019
law 7041
subst 7022 7018 6305 7040 7042
* 6822 1
* 5 6171
= 7044 7045
spec 85 112 6168
spec 7046 6302 7047
subst 7017 7019 6306 7043 7048
refl 7014
law 7050
subst 7016 7008 6306 7049 7051
+ 1 7011
= 7012 7053
= 7010 1
* 1 148
* 5 146
= 7057 59
spec 6721 5 6722
refl 7056
law 7060
subst 7058 148 6300 7059 7061
spec 7046 5 7047
subst 7055 7056 6301 7062 7063
refl 7009
law 7065
subst 7054 7007 6301 7064 7066
subst 7013 7014 6972 7052 7067
* 6822 25
+ 7010 7044
= 7069 7070
* 17 248
* 7072 8
* 7072 5
* 7072 1
+ 7074 7075
= 7073 7076
all 7077
spec 74 6818 1083
spec 7078 5 7079
spec 7071 6302 7080
subst 7006 7009 6972 7068 7081
refl 7003
law 7083
subst 7005 6997 6972 7082 7084
+ 1 7000
= 7001 7086
refl 6998
law 7088
subst 7087 6712 6702 6717 7089
subst 7002 7003 6973 7085 7090
* 6823 1
+ 59 7044
= 7092 7093
spec 79 6818 5738
spec 7094 6367 7095
subst 6971 6998 6973 7091 7096
subst 6971 6973 6828 6996 7097
refl 6968
law 7099
subst 6970 6962 6828 7098 7100
+ 1 6965
= 6966 7102
= 6964 1
* 51 6302
+ 222 7105
* 51 6327
+ 2045 7107
= 7108 1
+ 5 7105
+ 17 7107
= 7111 25
spec 56 6302 1083
refl 7110
law 7114
subst 7112 7105 6302 7113 7115
+ 1 7107
= 7108 7117
spec 56 5 1083
refl 7106
law 7120
subst 7118 222 5 7119 7121
subst 7109 7110 6367 7116 7122
* 51 25
+ 2045 55
= 7124 7125
* 51 8
+ 222 55
= 7127 7128
all 7129
spec 74 51 1083
spec 7130 5 7131
spec 7126 6302 7132
subst 7104 7106 6367 7123 7133
refl 6963
law 7135
subst 7103 6961 6367 7134 7136
subst 6967 6968 6829 7101 7137
* 6824 1
+ 55 7092
= 7139 7140
spec 5830 6819 5831
spec 7141 6367 7142
subst 6826 6963 6829 7138 7143
subst 6826 6829 6749 6960 7144
* 6820 546
* 6824 6296
= 7147 7139
refl 7146
law 7149
subst 7148 546 6367 6727 7150
* 1 6296
= 6297 7152
= 752 1
+ 6819 51
+ 6823 51
= 7156 1
+ 51 6818
+ 1 7158
+ 5 216
+ 51 8
= 7160 7161
spec 34 1 1083
spec 33 51 7163
spec 7162 6818 7164
+ 6818 51
+ 1 7166
+ 6822 51
+ 5 7168
= 7169 8
+ 6822 1
+ 1 6822
= 7171 7172
spec 15 6818 1083
spec 7173 51 7174
refl 7167
law 7176
subst 7170 7166 7158 7175 7177
+ 6823 1
+ 5 7171
= 7179 7180
spec 22 6818 5608
spec 7181 51 7182
subst 7157 7167 7159 7178 7183
subst 7157 7159 6820 7165 7184
s 6819
= 1 7156
+ 6819 0
s 7188
+ 6823 0
s 7190
= 7191 193
add0 6819
law 7193
refl 7189
law 7195
subst 7192 7188 6819 7194 7196
addS 6819 0
law 7198
subst 7157 7189 7186 7197 7199
refl 7155
law 7201
subst 7187 7155 7186 7200 7202
= 752 193
= 654 1
* 6469 1
* 5807 5
= 7207 1
+ 55 396
+ 222 6525
= 7210 1
+ 1 396
+ 5 6525
= 7213 8
spec 6721 1 6722
refl 7212
law 7216
subst 7214 396 6818 7215 7217
+ 1 6525
= 7210 7219
refl 7209
law 7221
subst 7220 55 1 6230 7222
subst 7211 7212 6819 7218 7223
* 5807 1
+ 55 6171
= 7225 7226
spec 5830 112 5831
spec 7227 1 7228
subst 7208 7209 6819 7224 7229
= 654 64
refl 331
law 7232
subst 7231 241 6469 6695 7233
subst 7205 7206 6819 7230 7234
refl 545
law 7236
subst 7204 331 6819 7235 7237
subst 7154 7186 7155 7203 7238
subst 7154 7155 6820 7185 7239
refl 547
law 7241
subst 7153 545 6820 7240 7242
subst 6817 7146 6821 7151 7243
subst 6817 6821 6749 7145 7244
refl 548
law 7246
subst 6816 547 6749 7245 7247
subst 6299 6750 6312 6815 7248
subst 6299 6312 552 6745 7249
gen 7250
gen 7251
gen 7252
gen 7253
mp 557 6294 7254
intro 7255
imp 526 5008
all 7257
imp 7258 89
all 7259
imp 7260 89
imp 204 7261
all 7262
spec 7262 1 1083
spec 92 1 1083
mp 92 7264 7265
intro 7266
imp 330 5008
all 7268
imp 7269 89
all 7270
imp 7271 89
imp 482 7272
imp 7262 7273
all 7274
imp 240 535
all 7276
imp 7277 89
all 7278
imp 7279 89
imp 97 7280
ind 7262
* 6 112
s 7283
* 7284 1
* 346 0
s 7286
= 7285 7287
imp 7288 89
all 7289
imp 7290 89
imp 240 7291
all 7292
spec 7278 0 1083
spec 181 1 1083
imp 97 186
imp 3522 7296
= 751 17
imp 7298 89
all 7299
imp 7300 89
imp 108 3555
imp 7301 7302
all 7303
spec 125 193 1083
spec 7304 0 7305
spec 7297 1 7306
mp 240 7307 1083
spec 97 1 1083
mp 97 7308 7309
mp 180 7295 7310
intro 7311
dne 7312
intro 7313
gen 7314
mp 7293 7294 7315
intro 7316
intro 7317
mp 7281 7282 7318
spec 4208 5 4209
mp 102 7320 4211
mp 482 7321 1083
mp 204 1083 7322
= 7 647
imp 7324 89
all 7325
imp 7326 89
* 2223 17
s 7328
= 5018 7329
imp 7330 89
all 7331
imp 7332 89
imp 7327 7333
all 7334
imp 7335 89
all 7336
imp 7337 89
* 487 5
= 7339 5229
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
= 169 112
imp 7346 89
all 7347
imp 7348 89
= 113 112
imp 7350 89
all 7351
imp 7352 89
* 601 5
= 7354 5240
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 4999 7361
imp 5168 7362
imp 3657 7363
imp 3650 7364
imp 3154 3699
imp 387 7366
all 7367
* 771 5
s 5265
= 7369 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 482 7377
imp 3780 7378
imp 7368 7379
imp 3695 7380
all 7381
= 216 263
imp 7383 89
all 7384
imp 7385 89
= 59 270
imp 7387 89
all 7388
imp 7389 89
imp 467 7390
imp 387 7391
all 7392
* 2364 5
* 3853 1
s 7395
= 7394 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 482 7403
imp 478 7404
imp 7393 7405
imp 7386 7406
all 7407
all 7408
spec 503 112 1083
spec 7409 17 7410
spec 7382 17 7411
spec 7365 5 7412
mp 463 7413 1083
mp 474 7414 1083
spec 92 17 1083
mp 7353 7415 7416
mp 7349 7417 1083
* 5372 17
s 7419
= 5400 7420
imp 7421 89
all 7422
imp 7423 89
imp 1003 7424
all 7425
imp 7426 89
all 7427
imp 7428 89
* 3954 1
* 3988 17
s 7431
= 7430 7432
imp 7433 89
all 7434
imp 7435 89
imp 910 7436
all 7437
imp 7438 89
all 7439
imp 7440 89
* 127 7420
+ 7442 17
* 5372 7443
s 7444
= 5400 7445
imp 7446 89
all 7447
imp 7448 89
imp 1003 7449
all 7450
* 17 5229
+ 7452 1
spec 7439 7453 1083
* 2364 1
= 7455 5
imp 7456 89
all 7457
imp 7458 89
s 5477
* 5066 7460
* 112 7460
+ 7462 5
* 2223 7463
s 7464
= 1 7445
* 5372 1
s 7467
* 127 7468
+ 7469 1
* 5372 7470
s 7471
* 5374 7468
= 7472 7473
* 3988 1
s 7475
* 5 7476
+ 7477 1
* 3988 7478
s 7479
* 3988 5
s 7481
* 7482 7476
= 7480 7483
all 7484
spec 514 2223 1083
spec 7485 112 7486
spec 7474 5 7487
refl 7465
law 7489
subst 7466 7465 7461 7488 7490
= 1 127
imp 7492 89
* 5374 7420
= 5400 7494
imp 7495 89
all 7496
imp 7497 89
* 3988 248
s 7499
= 7455 7500
imp 7501 89
all 7502
imp 7503 89
* 7500 5
= 7455 7505
imp 7506 89
all 7507
imp 7508 89
imp 7504 7509
= 5324 17
imp 7511 89
all 7512
imp 7513 89
= 5324 69
imp 7515 89
all 7516
imp 7517 89
imp 7514 7518
all 7519
* 193 258
s 7521
spec 407 7522 1083
spec 7520 5066 7523
spec 7510 7460 7524
= 7430 7500
imp 7526 89
all 7527
imp 7528 89
imp 820 7529
spec 7530 1 1083
spec 209 127 2504
spec 409 127 2506
mp 1003 7533 1083
mp 2983 7532 7534
mp 7493 7535 1083
mp 936 7531 7536
mp 5404 7525 7537
mp 7498 1083 7538
intro 7539
* 3988 112
s 7541
* 7500 7542
= 7430 7543
imp 7544 89
all 7545
imp 7546 89
subst 2554 1 127 1083 2556
* 906 270
s 7549
* 7550 1
= 7551 5
imp 7552 89
all 7553
imp 7554 89
* 7460 5066
= 1 7494
* 5374 1
* 1 5374
= 7558 7559
spec 66 5066 1083
spec 7560 7460 7561
refl 7461
law 7563
subst 7557 7461 7556 7562 7564
* 649 263
s 7566
* 7567 1
= 7568 7420
imp 7569 89
all 7570
imp 7571 89
= 7551 7542
imp 7573 89
all 7574
imp 7575 89
* 7542 5
= 7551 7577
imp 7578 89
all 7579
imp 7580 89
imp 7576 7581
* 1228 821
s 7583
* 7584 1
= 7585 17
imp 7586 89
all 7587
imp 7588 89
= 7585 69
imp 7590 89
all 7591
imp 7592 89
imp 7589 7593
all 7594
* 647 258
s 7596
spec 407 7597 1083
spec 7595 7460 7598
spec 7582 5066 7599
* 7597 17
= 7601 7460
spec 7570 17 1083
mp 7602 7603 1083
intro 7604
mp 7572 7600 7605
subst 7555 7556 7461 7565 7606
subst 7547 127 1 7548 7607
mp 7498 1083 7608
intro 7609
mp 7493 7540 7610
intro 7611
dne 7612
subst 7459 7461 7465 7491 7613
intro 7614
gen 7615
mp 7451 7454 7616
intro 7617
mp 7441 1083 7618
intro 7619
gen 7620
mp 7342 1083 7621
intro 7622
dne 7623
mp 7429 1083 7624
intro 7625
gen 7626
mp 7345 7418 7627
intro 7628
dne 7629
mp 7338 1083 7630
intro 7631
gen 7632
mp 7260 7323 7633
intro 7634
dne 7635
intro 7636
intro 7637
gen 7638
mp 7275 7319 7639
mp 7263 7267 7640
intro 7641
intro 7642
gen 7643
gen 7644
mp 544 7256 7645
intro 7646
s 148
* 17 7648
+ 7649 5
* 112 7650
s 7651
= 7652 1
* 17 17
* 5 7654
* 1 7655
* 1 17
+ 7657 6324
+ 7656 7658
+ 51 7659
s 452
* 7661 7648
= 1 7662
= 7662 1
+ 51 6324
+ 51 7657
* 7665 7666
+ 51 6302
+ 51 6300
* 7668 7669
= 7670 1
+ 7656 6324
+ 7666 7672
* 5 6305
+ 7674 6302
+ 7669 7675
= 7676 1
+ 7657 7672
+ 51 7678
+ 6300 7675
+ 51 7680
= 7681 216
+ 7674 1
+ 6300 7683
+ 6300 1
+ 7674 7685
= 7684 7686
+ 6325 8
+ 6325 1
+ 5 7689
= 7688 7690
all 7691
spec 34 7657 1083
spec 7692 7656 7693
spec 7687 6324 7694
refl 7679
law 7696
subst 7682 7678 7659 7695 7697
+ 7669 1
+ 51 7685
= 7699 7700
+ 5826 1
= 7702 7161
all 7703
spec 23 51 1083
spec 7704 7657 7705
spec 7701 7672 7706
subst 7677 7679 7660 7698 7707
* 51 7666
* 6324 7666
+ 7709 7710
* 51 7669
* 6302 7669
+ 7712 7713
= 7714 1
+ 7666 7710
+ 7669 7713
= 7717 7699
= 7713 1
+ 6324 7656
+ 6302 1
+ 1 6302
= 7721 7722
spec 15 6324 1083
spec 7723 7656 7724
* 6324 7657
+ 6622 7726
* 6302 51
* 6302 6300
+ 7728 7729
= 7730 1
+ 6324 7726
+ 6302 7729
= 7733 7721
= 7729 1
* 1 7654
* 5 7736
* 5 6304
* 17 7738
= 7739 1
* 64 7654
spec 6631 7654 6632
* 59 7654
* 69 6304
* 1 6304
= 7744 7745
= 70 7657
spec 66 5 1083
spec 7747 1 7748
refl 7743
law 7750
subst 7746 59 64 7749 7751
= 1 7744
* 148 1
* 112 59
= 7754 7755
all 7756
spec 86 5 1083
spec 7757 1 7758
spec 84 7654 7759
subst 7753 7743 7737 7760 7751
subst 7740 7743 7741 7752 7761
subst 7740 7741 7656 7742 7762
* 17 7657
* 5 7764
* 112 6300
* 17 7766
= 7767 70
= 7766 1
* 7657 17
* 6300 1
* 5 396
= 7771 7772
spec 85 17 6168
spec 7773 17 7774
* 70 17
* 148 112
= 7777 6818
= 396 6818
spec 66 17 1083
spec 7779 1 7780
refl 7776
law 7782
subst 7778 70 7657 7781 7783
= 1 7777
spec 6561 1 6562
spec 7756 17 7786
subst 7785 7776 7764 7787 7783
subst 7769 7776 7770 7784 7788
subst 7769 7770 7736 7775 7789
refl 7765
law 7791
subst 7768 7764 7736 7790 7792
* 17 396
= 6649 7794
spec 7757 17 7758
spec 7795 7657 7796
subst 7735 7765 7737 7793 7797
subst 7735 7737 7656 7763 7798
refl 7732
law 7800
subst 7734 7726 7656 7799 7801
+ 1 7729
= 7730 7803
spec 53 6324 1083
refl 7727
law 7806
subst 7804 6622 6324 7805 7807
subst 7731 7732 7720 7802 7808
* 6302 216
+ 7728 6649
= 7810 7811
* 6327 8
* 6327 5
+ 7814 6555
= 7813 7815
all 7816
spec 74 6324 1083
spec 7817 51 7818
spec 7812 7657 7819
subst 7719 7727 7720 7809 7820
subst 7719 7720 7672 7725 7821
refl 7716
law 7823
subst 7718 7710 7672 7822 7824
+ 1 7713
= 7714 7826
= 7712 1
* 51 51
* 51 7657
+ 7829 7830
* 51 6300
+ 7829 7832
= 7833 1
+ 51 7830
+ 51 7832
= 7836 216
spec 56 7657 1083
refl 7835
law 7839
subst 7837 7830 7657 7838 7840
+ 1 7832
= 7833 7842
spec 56 51 1083
refl 7831
law 7845
subst 7843 7829 51 7844 7846
subst 7834 7835 7666 7841 7847
* 51 216
+ 7829 55
= 7849 7850
spec 7130 51 7131
spec 7851 7657 7852
subst 7828 7831 7666 7848 7853
refl 7711
law 7855
subst 7827 7709 7666 7854 7856
subst 7715 7716 7673 7825 7857
* 7668 1
+ 55 6649
= 7859 7860
spec 5830 6324 5831
spec 7861 7666 7862
subst 7671 7711 7673 7858 7863
subst 7671 7673 7660 7708 7864
* 7665 505
* 7668 7648
= 7867 7859
= 7648 1
+ 7657 51
+ 1 6300
= 7685 7871
spec 15 7657 1083
spec 7872 51 7873
s 7657
+ 6300 51
= 1 7876
= 7876 1
+ 7657 0
s 7879
+ 6300 0
s 7881
= 7882 193
add0 7657
law 7884
refl 7880
law 7886
subst 7883 7879 7657 7885 7887
addS 7657 0
law 7889
subst 7878 7880 7875 7888 7890
refl 7870
law 7892
subst 7877 7870 7875 7891 7893
= 7648 193
refl 505
law 7896
subst 7895 70 7657 7781 7897
subst 7869 7875 7870 7894 7898
subst 7869 7870 7666 7874 7899
refl 7866
law 7901
subst 7868 505 7666 7900 7902
* 1 7648
= 7662 7904
= 7661 1
+ 6324 51
spec 7723 51 7724
s 6324
+ 6302 51
= 1 7910
= 7910 1
+ 6324 0
s 7913
+ 6302 0
s 7915
= 7916 193
add0 6324
law 7918
refl 7914
law 7920
subst 7917 7913 6324 7919 7921
addS 6324 0
law 7923
subst 7912 7914 7909 7922 7924
refl 7907
law 7926
subst 7911 7907 7909 7925 7927
= 7661 193
spec 7779 5 7780
refl 510
law 7931
subst 7929 69 6324 7930 7932
subst 7906 7909 7907 7928 7933
subst 7906 7907 7665 7908 7934
refl 511
law 7936
subst 7905 510 7665 7935 7937
subst 7664 7866 7667 7903 7938
subst 7664 7667 7660 7865 7939
subst 7663 511 7660 7940 7937
+ 7659 51
+ 6300 6302
+ 7674 7943
+ 7944 51
= 7945 1
+ 51 7658
+ 7656 7947
+ 7674 216
+ 51 7683
= 7949 7950
* 17 6330
+ 7952 8
+ 7952 1
+ 5 7954
= 7953 7955
all 7956
spec 34 7656 1083
spec 7957 51 7958
spec 7951 7658 7959
+ 7658 51
+ 7656 7961
+ 7943 51
+ 7674 7963
= 7964 7683
= 7963 1
+ 7657 7665
+ 6300 216
= 7968 7700
spec 7692 51 7693
spec 7969 6324 7970
+ 7657 7907
+ 6300 7910
= 7973 7685
refl 7972
law 7975
subst 7974 7907 7665 7908 7976
+ 7943 1
+ 6300 7721
= 7978 7979
+ 6325 5
+ 7981 1
= 7982 7688
all 7983
spec 23 7657 1083
spec 7984 6324 7985
spec 7980 51 7986
subst 7966 7972 7967 7977 7987
subst 7966 7967 7947 7971 7988
refl 7962
law 7990
subst 7965 7961 7947 7989 7991
+ 7944 1
+ 7674 7978
= 7993 7994
+ 7952 5
+ 7996 1
= 7997 7953
all 7998
spec 23 7656 1083
spec 7999 7658 8000
spec 7995 51 8001
subst 7946 7962 7948 7992 8002
subst 7946 7948 7660 7960 8003
s 7659
= 1 7945
+ 7659 0
s 8007
+ 7944 0
s 8009
= 8010 193
add0 7659
law 8012
refl 8008
law 8014
subst 8011 8007 7659 8013 8015
addS 7659 0
law 8017
subst 7946 8008 8005 8016 8018
refl 7942
law 8020
subst 8006 7942 8005 8019 8021
= 7652 193
= 7651 1
* 1 6324
+ 8025 5
+ 1 8026
* 17 8027
* 5 6302
+ 8029 17
+ 5 8030
* 112 8031
= 8032 1
* 17 8026
+ 70 8034
* 112 8030
+ 148 8036
= 8037 1
+ 7657 8034
+ 6300 8036
= 8040 7685
= 8036 1
* 17 8025
+ 8043 69
* 112 8029
+ 8045 452
= 8046 1
+ 7656 69
+ 7674 452
= 8049 7683
refl 8048
law 8051
subst 8050 69 6324 7930 8052
+ 1 452
= 8046 8054
= 8045 1
* 17 6324
* 1 8057
* 5 7018
= 8059 59
= 7018 1
* 6324 17
spec 7795 17 7796
* 69 17
= 7024 6818
refl 8064
law 8066
subst 8065 69 6324 7930 8067
= 1 7024
* 452 1
* 112 70
= 8070 8071
spec 6561 5 6562
spec 8072 17 8073
subst 8069 8064 8057 8074 8067
subst 8061 8064 8062 8068 8075
subst 8061 8062 7655 8063 8076
refl 8058
law 8078
subst 8060 8057 7655 8077 8079
* 7657 6324
spec 7773 6324 7774
* 70 6324
* 148 6302
= 8084 6303
refl 8083
law 8086
subst 8085 70 7657 7781 8087
= 1 8084
spec 7756 6324 7786
subst 8089 8083 8043 8090 8087
subst 8056 8083 8081 8088 8091
subst 8056 8081 8058 8082 8092
subst 8056 8058 7656 8080 8093
refl 8044
law 8095
subst 8055 8043 7656 8094 8096
subst 8047 8048 7672 8053 8097
+ 8029 1
* 112 8099
+ 8045 396
= 8100 8101
spec 6528 8025 6529
spec 8102 5 8103
subst 8042 8044 7672 8098 8104
refl 8039
law 8106
subst 8041 8034 7672 8105 8107
+ 1 8036
= 8037 8109
refl 8035
law 8111
subst 8110 70 7657 7781 8112
subst 8038 8039 7678 8108 8113
spec 6528 1 6529
spec 5674 8026 8115
subst 8033 8035 7678 8114 8116
subst 8033 7678 7659 7695 8117
= 7651 396
= 7650 1
+ 8026 1
+ 8030 5
= 8122 1
+ 8025 13
+ 8029 8
+ 5 8099
= 8125 8126
* 17 6327
+ 8128 8
+ 8128 1
+ 5 8130
= 8129 8131
all 8132
spec 34 8025 1083
spec 8133 1 8134
spec 8127 5 8135
+ 8025 8
+ 8029 18
= 8138 8099
refl 8137
law 8140
subst 8139 8 13 5875 8141
+ 8030 1
+ 8029 25
= 8143 8144
+ 8128 5
+ 8146 1
= 8147 8129
all 8148
spec 23 8025 1083
spec 8149 5 8150
spec 8145 1 8151
subst 8123 8137 8124 8142 8152
subst 8123 8124 8027 8136 8153
= 7650 13
= 7649 1
* 5 7666
* 17 7669
= 8158 1
+ 5 8025
spec 4977 8025 4978
* 5 7657
+ 5658 8162
* 17 6300
+ 5661 8164
= 8165 1
+ 5 8162
+ 17 8164
= 8168 25
= 8164 1
* 64 17
spec 6631 17 6632
* 59 17
* 69 112
= 8174 6818
refl 8173
law 8176
subst 8175 59 64 7749 8177
= 1 8174
spec 84 17 7759
subst 8179 8173 8162 8180 8177
subst 8170 8173 8171 8178 8181
subst 8170 8171 8025 8172 8182
refl 8167
law 8184
subst 8169 8162 8025 8183 8185
+ 1 8164
= 8165 8187
refl 8163
law 8189
subst 8188 5658 5 5684 8190
subst 8166 8167 8160 8186 8191
spec 5691 7657 5692
subst 8159 8163 8160 8192 8193
subst 8159 8160 8026 8161 8194
= 7649 70
refl 506
law 8197
subst 8196 505 7666 7900 8198
subst 8156 8157 8026 8195 8199
refl 507
law 8201
subst 8155 506 8026 8200 8202
subst 8120 8121 8027 8154 8203
refl 508
law 8205
subst 8119 507 8027 8204 8206
subst 8024 8028 7659 8118 8207
refl 509
law 8209
subst 8023 508 7659 8208 8210
subst 7653 8005 7942 8022 8211
subst 7653 7942 7660 8004 8212
subst 7653 7660 511 7941 8213
gen 8214
gen 8215
gen 8216
mp 515 7647 8217
intro 8218
* 2072 5
* 7597 1
s 8221
= 8220 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
= 58 248
imp 8230 89
all 8231
spec 3656 193 1083
spec 220 1 1083
mp 220 8233 8234
= 113 127
imp 8236 89
all 8237
imp 8238 89
imp 721 186
imp 3484 8240
spec 7304 17 7305
spec 8241 112 8242
+ 193 5
= 8244 17
spec 524 5 1083
+ 6 17
= 8247 1
+ 51 13
+ 168 5
= 1 8250
= 8250 1
+ 51 17
+ 8253 5
= 8254 1
+ 51 18
= 8256 216
refl 7161
law 8258
subst 8257 8 13 5875 8259
+ 8253 1
+ 51 25
= 8261 8262
spec 7704 5 7705
spec 8263 1 8264
subst 8255 7161 8249 8260 8265
= 8250 13
= 168 1
+ 5 51
spec 4977 51 4978
+ 17 51
= 1 8271
= 8271 1
+ 5 0
s 8274
+ 17 0
s 8276
= 8277 193
add0 5
law 8279
refl 8275
law 8281
subst 8278 8274 5 8280 8282
addS 5 0
law 8284
subst 8273 8275 6 8283 8285
refl 8269
law 8287
subst 8272 8269 6 8286 8288
subst 8268 8269 5826 8270 8289
refl 7
law 8291
subst 8267 6 5826 8290 8292
subst 8252 7702 8249 8266 8293
subst 8251 7 8249 8294 8292
+ 216 5
spec 7704 1 7705
spec 7703 5 8297
= 8247 42
= 6 1
+ 1 51
spec 15 1 1083
spec 14 51 8302
= 1 8269
= 8269 1
+ 1 0
s 8306
= 8275 193
add0 1
law 8309
refl 8307
law 8311
subst 8308 8306 1 8310 8312
addS 1 0
law 8314
subst 8305 8307 193 8313 8315
refl 8301
law 8317
subst 8304 8301 193 8316 8318
subst 8300 8301 216 8303 8319
refl 8244
law 8321
subst 8299 193 216 8320 8322
subst 8248 8296 8249 8298 8323
subst 8248 8249 7 8295 8324
subst 8248 7 17 1083 8325
mp 8245 8246 8326
intro 8327
mp 526 8243 8328
mp 8239 8329 1083
mp 4999 8235 8330
* 2330 5
s 7568
= 8332 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
* 2072 1
* 2071 2071
* 2071 8342
s 8343
= 8341 8344
imp 8345 89
all 8346
= 216 2071
imp 8348 89
all 8349
imp 8350 89
spec 450 483 1083
= 216 654
imp 8353 89
all 8354
imp 8355 89
imp 387 8356
imp 5176 8357
spec 394 168 1083
spec 8358 248 8359
mp 5172 8360 5207
mp 3695 8361 1083
mp 8351 8352 8362
* 649 270
s 8364
* 8365 5
s 7551
= 8366 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
* 647 17
* 647 2329
* 8375 8376
+ 8377 5
* 2330 8378
= 8379 8333
imp 8380 89
all 8381
imp 8382 89
* 241 5
* 241 2071
* 8384 8385
+ 8386 1
spec 8372 8387 1083
* 2072 8387
* 7597 8386
s 8390
= 8389 8391
spec 8381 8386 1083
= 8379 1
* 2072 8386
+ 8395 8341
* 2330 8377
+ 8397 8332
= 8398 1
+ 8395 8344
* 2329 2329
* 2329 8401
s 8402
+ 8397 8403
= 8404 1
* 600 8386
s 8406
+ 8395 8407
* 2116 8377
s 8409
+ 8397 8410
= 8411 1
+ 2072 600
* 8413 8386
s 8414
+ 2330 2116
* 8416 8377
s 8417
* 1 8377
s 8419
= 8418 8420
= 1 7567
= 7567 1
+ 241 168
* 8424 258
s 8425
+ 647 241
* 8427 263
s 8428
= 8429 1
+ 2071 600
s 8431
= 1 8416
+ 2330 1
+ 2329 1
s 8435
= 8434 8436
spec 11 2071 1083
spec 8437 600 8438
refl 8413
law 8440
subst 8433 8413 8432 8439 8441
= 8429 193
* 8427 1
+ 657 331
= 8444 8445
+ 649 5
* 8447 1
+ 4417 59
= 8448 8449
all 8450
spec 80 241 1083
spec 8451 168 8452
spec 8446 258 8453
refl 8426
law 8455
subst 8443 8425 8431 8454 8456
subst 8430 8432 8413 8442 8457
* 1 263
s 8459
= 7567 8460
+ 241 17
s 8462
= 1 8427
addS 241 17
law 8465
refl 8424
law 8467
subst 8464 8424 8463 8466 8468
= 649 193
+ 647 112
= 1 8471
refl 8462
law 8473
subst 8472 8462 127 1083 8474
refl 647
law 8476
subst 8470 127 8462 8475 8477
subst 5838 8463 8424 8469 8478
refl 7597
law 8480
subst 8461 647 8424 8479 8481
subst 8423 8426 8413 8458 8482
subst 8422 7597 8413 8483 8481
refl 8415
law 8485
subst 8421 8413 7597 8484 8486
+ 8395 8406
s 8488
+ 8397 8409
s 8490
= 8491 193
= 1 8417
* 8416 1
* 2330 1
* 2116 1
+ 8495 8496
= 8494 8497
+ 8365 5
* 8499 1
* 8365 1
+ 8501 59
= 8500 8502
all 8503
spec 80 2072 1083
spec 8504 600 8505
spec 8498 8386 8506
refl 8414
law 8508
subst 8493 8414 8488 8507 8509
refl 8489
law 8511
subst 8492 8488 8414 8510 8512
addS 8395 8406
law 8514
subst 8412 8489 8415 8513 8515
subst 8412 8415 8391 8487 8516
+ 8397 193
= 8404 8518
= 1 8409
= 8409 1
* 168 8384
* 258 8385
* 8522 8523
* 263 8376
* 1 8525
= 8526 8402
* 241 8375
= 1 8528
= 8528 1
* 168 5
* 241 8531
* 241 17
* 647 8533
= 8534 657
refl 8532
law 8536
subst 8535 8531 258 1083 8537
+ 8029 6300
+ 6324 8539
+ 5 8540
= 1 8534
= 8534 1
+ 5 6324
* 6469 8544
* 5807 6307
= 8546 1
+ 8544 8539
+ 6307 1
+ 17 7721
= 8549 8550
spec 5565 6324 5566
spec 8551 8539 8552
* 51 8544
* 112 8544
+ 8554 8555
* 51 6307
* 127 6307
+ 8557 8558
= 8559 1
+ 8544 8555
+ 6307 8558
= 8562 8549
= 8558 1
+ 6300 8029
+ 1 6325
= 7689 8566
spec 15 6300 1083
spec 8567 8029 8568
* 112 6324
+ 148 8570
* 127 6302
+ 146 8572
= 8573 1
+ 6300 8570
+ 6325 8572
= 8576 7689
= 8572 1
* 5 452
* 17 6295
= 8580 70
refl 8579
law 8582
subst 8581 452 6302 6723 8583
* 6300 17
* 6325 1
* 17 6171
= 8586 8587
spec 7757 112 7758
spec 8588 17 8589
* 148 17
* 146 112
= 8592 6818
refl 8591
law 8594
subst 8593 148 6300 7059 8595
= 1 8592
* 146 1
* 127 70
= 8598 8599
spec 7034 5 7035
spec 8600 17 8601
subst 8597 8591 8570 8602 8595
subst 8578 8591 8585 8596 8603
subst 8578 8585 8579 8590 8604
subst 8578 8579 8029 8584 8605
refl 8575
law 8607
subst 8577 8570 8029 8606 8608
+ 1 8572
= 8573 8610
refl 8571
law 8612
subst 8611 148 6300 7059 8613
subst 8574 8575 8565 8609 8614
* 127 25
+ 146 6171
= 8616 8617
* 248 8
+ 6173 5823
= 8619 8620
all 8621
spec 74 112 1083
spec 8622 5 8623
spec 8618 6324 8624
subst 8564 8571 8565 8615 8625
subst 8564 8565 8539 8569 8626
refl 8561
law 8628
subst 8563 8555 8539 8627 8629
+ 1 8558
= 8559 8631
= 8557 1
* 51 6324
+ 222 8634
+ 2045 7105
= 8636 1
+ 5 8634
+ 17 7105
= 8639 25
spec 56 6324 1083
refl 8638
law 8642
subst 8640 8634 6324 8641 8643
+ 1 7105
= 8636 8645
refl 8635
law 8647
subst 8646 222 5 7119 8648
subst 8637 8638 8544 8644 8649
spec 7126 6324 7132
subst 8633 8635 8544 8650 8651
refl 8556
law 8653
subst 8632 8554 8544 8652 8654
subst 8560 8561 8548 8630 8655
spec 7227 8544 7228
subst 8547 8556 8548 8656 8657
subst 8547 8548 8541 8553 8658
* 6469 8531
* 5807 8533
= 8661 7225
= 8533 1
* 8253 5
* 6469 17
= 8665 1
+ 222 69
+ 2045 452
= 8668 1
+ 5 69
+ 17 452
= 8671 25
refl 8670
law 8673
subst 8672 69 6324 7930 8674
= 8668 8054
refl 8667
law 8677
subst 8676 222 5 7119 8678
subst 8669 8670 8544 8675 8679
= 7206 7209
spec 5830 17 5831
spec 8681 5 8682
subst 8666 8667 8544 8680 8683
= 8533 7657
= 241 1
spec 3271 51 3272
= 1 6677
= 6677 1
= 6682 193
add0 17
law 8691
refl 8277
law 8693
subst 8690 8276 17 8692 8694
addS 17 0
law 8696
subst 8689 8277 168 8695 8697
refl 8271
law 8699
subst 8688 8271 168 8698 8700
subst 8686 8271 8253 8687 8701
refl 8531
law 8703
subst 8685 168 8253 8702 8704
subst 8663 8664 8544 8684 8705
refl 8660
law 8707
subst 8662 8531 8544 8706 8708
* 1 8533
= 8534 8710
subst 8711 241 6469 6695 8537
subst 8543 8660 8545 8709 8712
subst 8543 8545 8541 8659 8713
subst 8542 8532 8541 8714 8537
+ 5 6300
* 8253 8716
+ 17 6325
* 6469 8718
= 8719 1
+ 6324 8029
+ 8716 8721
+ 6302 8128
+ 8718 8723
= 8724 1
+ 6300 8721
+ 5 8726
+ 6325 8723
+ 17 8728
= 8729 25
= 8728 1
+ 6324 8565
+ 6325 8128
+ 6302 8733
= 8734 7721
refl 8732
law 8736
subst 8735 8565 8539 8569 8737
+ 6325 7721
+ 6302 7689
= 8739 8740
+ 6440 8
+ 6440 1
+ 5 8743
= 8742 8744
all 8745
spec 34 6300 1083
spec 8746 6324 8747
spec 8741 8029 8748
subst 8731 8732 8540 8738 8749
refl 8727
law 8751
subst 8730 8726 8540 8750 8752
+ 8718 1
+ 17 7689
= 8754 8755
spec 5565 6300 5566
spec 8756 8721 8757
subst 8725 8727 8541 8753 8758
* 51 8716
* 17 8716
+ 8760 8761
* 51 8718
* 112 8718
+ 8763 8764
= 8765 1
+ 8716 8761
+ 8718 8764
= 8768 8754
= 8764 1
+ 69 8164
* 112 6325
+ 452 8772
= 8773 1
+ 6324 8164
+ 6302 8772
= 8776 7721
= 8772 1
* 6324 112
spec 7795 112 7796
* 452 127
= 8781 6163
refl 8174
law 8783
subst 8782 69 6324 7930 8784
= 1 8781
spec 8072 112 8073
subst 8786 8174 8164 8787 8784
subst 8778 8174 8779 8785 8788
subst 8778 8779 8029 8780 8789
refl 8775
law 8791
subst 8777 8164 8029 8790 8792
+ 1 8772
= 8773 8794
refl 8771
law 8796
subst 8795 69 6324 7930 8797
subst 8774 8775 8721 8793 8798
* 112 25
+ 452 396
= 8800 8801
spec 6528 5 6529
spec 8802 6300 8803
subst 8770 8771 8721 8799 8804
refl 8767
law 8806
subst 8769 8761 8721 8805 8807
+ 1 8764
= 8765 8809
= 8763 1
+ 222 7832
* 51 6325
+ 2045 8813
= 8814 1
+ 5 7832
+ 17 8813
= 8817 25
spec 56 6300 1083
refl 8816
law 8820
subst 8818 7832 6300 8819 8821
+ 1 8813
= 8814 8823
refl 8812
law 8825
subst 8824 222 5 7119 8826
subst 8815 8816 8716 8822 8827
spec 7126 6300 7132
subst 8811 8812 8716 8828 8829
refl 8762
law 8831
subst 8810 8760 8716 8830 8832
subst 8766 8767 8722 8808 8833
spec 8681 8716 8682
subst 8720 8762 8722 8834 8835
subst 8720 8722 8541 8759 8836
* 8253 8384
* 6469 8375
= 8839 7206
= 8375 1
* 6469 5
* 5807 17
= 8843 1
+ 222 148
+ 2045 146
= 8846 1
+ 5 148
+ 17 146
= 8849 25
refl 8848
law 8851
subst 8850 148 6300 7059 8852
+ 1 146
= 8846 8854
refl 8845
law 8856
subst 8855 222 5 7119 8857
subst 8847 8848 8716 8853 8858
spec 7227 5 7228
subst 8844 8845 8716 8859 8860
= 8375 7657
refl 8384
law 8863
subst 8862 241 6469 6695 8864
subst 8841 8842 8716 8861 8865
refl 8838
law 8867
subst 8840 8384 8716 8866 8868
* 1 8375
= 8528 8870
refl 8522
law 8872
subst 8871 168 8253 8702 8873
subst 8530 8838 8717 8869 8874
subst 8530 8717 8541 8837 8875
subst 8530 8541 8532 8715 8876
subst 8530 8532 2071 8538 8877
subst 8529 8522 2071 8878 8873
* 2329 1
= 8880 8402
= 1 8525
= 8525 1
* 258 241
* 8884 2071
* 263 647
* 8886 2329
* 1 2329
= 8887 8888
* 263 1
= 8890 8459
spec 66 258 1083
spec 8891 241 8892
refl 8885
law 8894
subst 8889 8884 2071 8893 8895
= 1 8887
* 8886 1
* 263 657
= 8898 8899
* 270 5
* 8901 1
* 270 59
= 8902 8903
all 8904
spec 86 258 1083
spec 8905 241 8906
spec 8900 2071 8907
subst 8897 8885 8523 8908 8895
subst 8883 8885 8342 8896 8909
refl 8523
law 8911
subst 8882 8523 8342 8910 8912
refl 8343
law 8914
subst 8881 8342 8523 8913 8915
subst 8527 2071 8522 8879 8916
* 8375 1
* 2116 8918
* 8528 8890
= 8919 8920
* 5281 59
* 270 1
* 654 8923
= 8922 8924
all 8925
* 4413 59
* 802 70
= 8927 8928
all 8929
all 8930
spec 458 168 1083
spec 8931 258 8932
spec 8926 8384 8933
spec 8921 8385 8934
subst 8521 8524 8343 8917 8935
refl 8406
law 8937
subst 8520 8406 8343 8936 8938
refl 8400
law 8940
subst 8519 8343 8406 8939 8941
subst 8405 8408 8391 8517 8942
+ 8397 1
= 8398 8944
refl 8396
law 8946
subst 8945 8341 8344 1083 8947
subst 8399 8400 8391 8943 8948
+ 8377 1
* 2330 8950
+ 8397 8495
= 8951 8952
* 8365 8
+ 8366 8501
= 8954 8955
all 8956
spec 74 2072 1083
spec 8957 8386 8958
spec 8953 1 8959
subst 8394 8396 8391 8949 8960
mp 8392 8393 8961
intro 8962
mp 8383 8388 8963
intro 8964
mp 8374 1083 8965
intro 8966
gen 8967
mp 8347 8363 8968
intro 8969
dne 8970
mp 8340 1083 8971
intro 8972
gen 8973
mp 8232 8331 8974
intro 8975
dne 8976
mp 8229 1083 8977
intro 8978
gen 8979
mp 481 1083 8980
intro 8981
dne 8982
intro 8983
intro 8984
intro 8985
intro 8986
gen 8987
gen 8988
gen 8989
gen 8990
mp 504 8219 8991
intro 8992
* 6295 69
= 8994 1
* 112 83
* 112 69
* 127 8997
= 8998 1
* 112 6630
* 146 148
= 1 9001
spec 8600 70 8601
refl 454
law 9004
subst 9002 454 9000 9003 9005
= 8998 6171
= 8997 1
* 17 148
= 1 9009
= 9009 1
= 9009 70
refl 6630
law 9013
subst 9012 70 7657 7781 9014
subst 9011 8162 8025 8183 9015
subst 9010 6630 8025 9016 9014
* 17 64
= 8570 1
* 1 69
= 8579 59
refl 9020
law 9022
subst 9021 69 6324 7930 9023
* 7657 5
spec 7773 5 7774
* 70 5
= 8591 7657
refl 9027
law 9029
subst 9028 70 7657 7781 9030
= 1 8591
spec 7756 5 7786
subst 9032 9027 9018 9033 9030
subst 9019 9027 9025 9031 9034
subst 9019 9025 9020 9026 9035
subst 9019 9020 8025 9024 9036
= 8997 396
refl 83
law 9039
subst 9038 59 64 7749 9040
subst 9008 9018 8025 9037 9041
subst 9008 8025 6630 9017 9042
refl 8996
law 9044
subst 9007 83 6630 9043 9045
subst 8999 9000 454 9006 9046
spec 7033 59 7036
subst 8995 8996 454 9047 9048
gen 9049
gen 9050
gen 9051
gen 9052
mp 459 8993 9053
intro 9054
spec 441 1 1083
mp 387 9056 1083
* 168 1
* 17 7654
s 9059
= 9058 9060
imp 9061 89
all 9062
imp 9063 89
s 59
* 6 9065
= 9066 445
spec 9062 9065 1083
s 64
* 193 9069
* 1 1
* 1 9071
s 9072
= 9070 9073
subst 3968 5 193 1083 3970
s 6
* 6 5
s 9077
* 9076 9078
= 9079 1
+ 9071 9072
+ 9071 9081
+ 9071 9082
+ 1 9083
+ 1 9084
+ 1 9085
+ 51 9086
+ 51 9087
* 193 193
* 193 9089
s 9090
* 6 6
* 6 9092
s 9093
= 1 9094
= 9094 1
+ 9087 51
+ 443 444
+ 443 9098
+ 443 9099
+ 5 9100
+ 5 9101
+ 5 9102
+ 51 9103
+ 9104 51
= 9105 1
+ 9086 51
+ 51 9107
+ 9103 51
+ 51 9109
= 9110 216
= 9109 1
+ 51 9085
+ 1 9113
spec 7162 9085 7164
+ 9085 51
+ 1 9116
+ 9102 51
+ 5 9118
= 9119 8
= 9118 1
+ 51 9084
+ 1 9122
spec 7162 9084 7164
+ 9084 51
+ 1 9125
+ 9101 51
+ 5 9127
= 9128 8
= 9127 1
+ 51 9083
+ 1 9131
spec 7162 9083 7164
+ 9083 51
+ 1 9134
+ 9100 51
+ 5 9136
= 9137 8
= 9136 1
+ 51 9082
+ 9071 9140
+ 443 216
+ 443 1
+ 51 9143
= 9142 9144
+ 7654 8
+ 7654 1
+ 5 9147
= 9146 9148
all 9149
spec 34 9071 1083
spec 9150 51 9151
spec 9145 9082 9152
+ 9082 51
+ 9071 9154
+ 9099 51
+ 443 9156
= 9157 9143
= 9156 1
+ 51 9081
+ 9071 9160
spec 9145 9081 9152
+ 9081 51
+ 9071 9163
+ 9098 51
+ 443 9165
= 9166 9143
= 9165 1
+ 51 9072
+ 9071 9169
spec 9145 9072 9152
+ 9072 51
+ 9071 9172
+ 444 51
+ 443 9174
= 9175 9143
+ 444 1
+ 1 444
= 9177 9178
spec 15 9072 1083
spec 9179 51 9180
refl 9173
law 9182
subst 9176 9172 9169 9181 9183
+ 9098 1
+ 443 9177
= 9185 9186
+ 7654 5
+ 9188 1
= 9189 9146
all 9190
spec 23 9071 1083
spec 9191 9072 9192
spec 9187 51 9193
subst 9168 9173 9170 9184 9194
subst 9168 9170 9160 9171 9195
refl 9164
law 9197
subst 9167 9163 9160 9196 9198
+ 9099 1
+ 443 9185
= 9200 9201
spec 9191 9081 9192
spec 9202 51 9203
subst 9159 9164 9161 9199 9204
subst 9159 9161 9140 9162 9205
refl 9155
law 9207
subst 9158 9154 9140 9206 9208
+ 9100 1
+ 443 9200
= 9210 9211
spec 9191 9082 9192
spec 9212 51 9213
subst 9139 9155 9141 9209 9214
subst 9139 9141 9131 9153 9215
refl 9135
law 9217
subst 9138 9134 9131 9216 9218
+ 9101 1
+ 5 9210
= 9220 9221
spec 22 9083 5608
spec 9222 51 9223
subst 9130 9135 9132 9219 9224
subst 9130 9132 9122 9133 9225
refl 9126
law 9227
subst 9129 9125 9122 9226 9228
+ 9102 1
+ 5 9220
= 9230 9231
spec 22 9084 5608
spec 9232 51 9233
subst 9121 9126 9123 9229 9234
subst 9121 9123 9113 9124 9235
refl 9117
law 9237
subst 9120 9116 9113 9236 9238
+ 9103 1
+ 5 9230
= 9240 9241
spec 22 9085 5608
spec 9242 51 9243
subst 9112 9117 9114 9239 9244
subst 9112 9114 9087 9115 9245
refl 9108
law 9247
subst 9111 9107 9087 9246 9248
+ 9104 1
+ 51 9240
= 9250 9251
spec 7704 9086 7705
spec 9252 51 9253
subst 9106 9108 9088 9249 9254
s 9087
= 1 9105
+ 9087 0
s 9258
+ 9104 0
s 9260
= 9261 193
add0 9087
law 9263
refl 9259
law 9265
subst 9262 9258 9087 9264 9266
addS 9087 0
law 9268
subst 9106 9259 9256 9267 9269
refl 9097
law 9271
subst 9257 9097 9256 9270 9272
= 9094 193
= 9093 1
+ 1 9071
+ 1 9276
+ 51 9277
* 216 9278
+ 5 443
+ 5 9280
+ 51 9281
* 5826 9282
= 9283 1
+ 1 9082
+ 9278 9285
+ 5 9099
+ 9282 9287
= 9288 1
+ 9277 9285
+ 51 9290
+ 9281 9287
+ 51 9292
= 9293 216
= 9292 1
+ 9276 9285
+ 1 9296
+ 9280 9287
+ 5 9298
= 9299 8
= 9298 1
+ 9071 9285
+ 1 9302
+ 443 9287
+ 5 9304
= 9305 8
+ 443 8
+ 5 9143
= 9307 9308
spec 9150 1 9151
spec 9309 9082 9310
refl 9303
law 9312
subst 9306 9302 9084 9311 9313
+ 9280 1
= 9315 9308
spec 22 9071 5608
spec 9316 9285 9317
subst 9301 9303 9085 9314 9318
refl 9297
law 9320
subst 9300 9296 9085 9319 9321
+ 9281 1
+ 5 9315
= 9323 9324
spec 22 9276 5608
spec 9325 9285 9326
subst 9295 9297 9086 9322 9327
refl 9291
law 9329
subst 9294 9290 9086 9328 9330
+ 9282 1
+ 51 9323
= 9332 9333
spec 7704 9277 7705
spec 9334 9285 9335
subst 9289 9291 9087 9331 9336
* 51 9278
* 1 9278
+ 9338 9339
* 51 9282
* 5 9282
+ 9341 9342
= 9343 1
+ 9278 9339
+ 9282 9342
= 9346 9332
= 9342 1
* 1 9277
+ 52 9349
* 5 9281
+ 5658 9351
= 9352 1
+ 1 9349
+ 5 9351
= 9355 8
= 9351 1
* 1 9276
+ 9071 9358
* 5 9280
+ 443 9360
= 9361 9143
* 5 8
+ 443 59
= 9363 9364
spec 73 1 5712
spec 9365 9071 9366
refl 9359
law 9368
subst 9362 9358 9081 9367 9369
spec 9365 9276 9366
subst 9357 9359 9082 9370 9371
refl 9354
law 9373
subst 9356 9349 9082 9372 9374
+ 1 9351
= 9352 9376
refl 9350
law 9378
subst 9377 52 1 5720 9379
subst 9353 9354 9285 9375 9380
spec 5727 9277 5728
subst 9348 9350 9285 9381 9382
refl 9345
law 9384
subst 9347 9339 9285 9383 9385
+ 1 9342
= 9343 9387
= 9341 1
* 51 9277
+ 7829 9390
* 51 9281
+ 7829 9392
= 9393 1
+ 51 9390
+ 51 9392
= 9396 216
= 9392 1
* 51 9276
+ 55 9399
* 51 9280
+ 222 9401
= 9402 1
+ 1 9399
+ 5 9401
= 9405 8
= 9401 1
* 51 9071
+ 55 9408
* 51 443
+ 222 9410
= 9411 1
+ 1 9408
+ 5 9410
= 9414 8
spec 56 9071 1083
refl 9413
law 9417
subst 9415 9408 9071 9416 9418
+ 1 9410
= 9411 9420
refl 9409
law 9422
subst 9421 55 1 6230 9423
subst 9412 9413 9276 9419 9424
spec 7130 1 7131
spec 7129 9071 9426
subst 9407 9409 9276 9425 9427
refl 9404
law 9429
subst 9406 9399 9276 9428 9430
+ 1 9401
= 9402 9432
refl 9400
law 9434
subst 9433 55 1 6230 9435
subst 9403 9404 9277 9431 9436
spec 7129 9276 9426
subst 9398 9400 9277 9437 9438
refl 9395
law 9440
subst 9397 9390 9277 9439 9441
+ 1 9392
= 9393 9443
refl 9391
law 9445
subst 9444 7829 51 7844 9446
subst 9394 9395 9278 9442 9447
spec 7851 9277 7852
subst 9389 9391 9278 9448 9449
refl 9340
law 9451
subst 9388 9338 9278 9450 9452
subst 9344 9345 9286 9386 9453
spec 5830 1 5831
spec 5829 9278 9455
subst 9284 9340 9286 9454 9456
subst 9284 9286 9087 9337 9457
* 216 9089
* 5826 9092
= 9460 5827
= 9092 1
* 216 216
* 5826 5826
= 9464 1
+ 216 9276
spec 7703 9276 8297
* 1 216
+ 7849 9468
* 51 5826
* 5 5826
+ 9470 9471
= 9472 1
+ 216 9468
+ 5826 9471
= 9475 7702
= 9471 1
+ 52 9071
+ 5658 443
+ 1 443
= 9479 9480
refl 9478
law 9482
subst 9481 52 1 5720 9483
spec 5727 1 5728
subst 9477 9478 9276 9484 9485
refl 9474
law 9487
subst 9476 9468 9276 9486 9488
+ 1 9471
= 9472 9490
= 9470 1
+ 7829 222
= 9493 1
+ 51 55
+ 51 222
= 9496 216
refl 9495
law 9498
subst 9497 55 1 6230 9499
+ 1 222
= 9493 9501
refl 7850
law 9503
subst 9502 7829 51 7844 9504
subst 9494 9495 216 9500 9505
spec 7851 1 7852
subst 9492 7850 216 9506 9507
refl 9469
law 9509
subst 9491 7849 216 9508 9510
subst 9473 9474 9466 9489 9511
spec 5829 216 9455
subst 9465 9469 9466 9512 9513
subst 9465 9466 9278 9467 9514
* 216 193
* 5826 6
= 9517 5827
refl 9516
law 9519
subst 9518 193 216 8320 9520
* 1 6
= 9092 9522
refl 9089
law 9524
subst 9523 193 216 8320 9525
subst 9462 9516 9463 9521 9526
subst 9462 9463 9278 9515 9527
refl 9459
law 9529
subst 9461 9089 9278 9528 9530
* 1 9092
= 9093 9532
refl 9090
law 9534
subst 9533 193 216 8320 9535
subst 9275 9459 9279 9531 9536
subst 9275 9279 9087 9458 9537
refl 9091
law 9539
subst 9274 9090 9087 9538 9540
subst 9096 9256 9097 9273 9541
subst 9096 9097 9088 9255 9542
subst 9095 9091 9088 9543 9540
+ 51 216
+ 51 9276
* 9545 9546
+ 51 5826
+ 51 9280
* 9548 9549
= 9550 1
+ 1 9285
+ 51 9552
+ 9546 9553
+ 5 9287
+ 51 9555
+ 9549 9556
= 9557 1
+ 9276 9553
+ 51 9559
+ 9280 9556
+ 51 9561
= 9562 216
= 9561 1
+ 9071 9553
+ 1 9565
+ 443 9556
+ 5 9567
= 9568 8
= 9567 1
+ 9071 9552
+ 51 9571
+ 443 9555
+ 51 9573
= 9574 216
= 9573 1
spec 9309 9285 9310
subst 9576 9303 9085 9314 9577
refl 9572
law 9579
subst 9575 9571 9085 9578 9580
spec 9145 9552 9152
subst 9570 9572 9113 9581 9582
refl 9566
law 9584
subst 9569 9565 9113 9583 9585
spec 9316 9553 9317
subst 9564 9566 9114 9586 9587
subst 9564 9114 9087 9115 9588
refl 9560
law 9590
subst 9563 9559 9087 9589 9591
+ 9549 1
+ 51 9315
= 9593 9594
spec 7704 9276 7705
spec 9595 9553 9596
subst 9558 9560 9088 9592 9597
* 51 9546
* 216 9546
+ 9599 9600
* 51 9549
* 5826 9549
+ 9602 9603
= 9604 1
+ 9546 9600
+ 9549 9603
= 9607 9593
= 9603 1
+ 1 9081
+ 9546 9610
+ 5 9098
+ 9549 9612
= 9613 1
+ 9276 9610
+ 51 9615
+ 9280 9612
+ 51 9617
= 9618 216
= 9617 1
+ 9071 9610
+ 1 9621
+ 443 9612
+ 5 9623
= 9624 8
spec 9309 9081 9310
refl 9622
law 9627
subst 9625 9621 9285 9626 9628
spec 9316 9610 9317
subst 9620 9622 9552 9629 9630
refl 9616
law 9632
subst 9619 9615 9552 9631 9633
spec 9595 9610 9596
subst 9614 9616 9553 9634 9635
* 1 9546
+ 9599 9637
* 5 9549
+ 9602 9639
= 9640 1
+ 9546 9637
+ 9549 9639
= 9643 9593
= 9639 1
+ 52 9358
+ 5658 9360
= 9647 1
+ 1 9358
+ 5 9360
= 9650 8
refl 9649
law 9652
subst 9651 9358 9081 9367 9653
+ 1 9360
= 9647 9655
refl 9646
law 9657
subst 9656 52 1 5720 9658
subst 9648 9649 9610 9654 9659
spec 5727 9276 5728
subst 9645 9646 9610 9660 9661
refl 9642
law 9663
subst 9644 9637 9610 9662 9664
+ 1 9639
= 9640 9666
= 9602 1
+ 7829 9399
+ 7829 9401
= 9670 1
+ 51 9399
+ 51 9401
= 9673 216
refl 9672
law 9675
subst 9674 9399 9276 9428 9676
= 9670 9432
refl 9669
law 9679
subst 9678 7829 51 7844 9680
subst 9671 9672 9546 9677 9681
spec 7851 9276 7852
subst 9668 9669 9546 9682 9683
refl 9638
law 9685
subst 9667 9599 9546 9684 9686
subst 9641 9642 9611 9665 9687
spec 5829 9546 9455
subst 9609 9638 9611 9688 9689
subst 9609 9611 9553 9636 9690
refl 9606
law 9692
subst 9608 9600 9553 9691 9693
+ 1 9603
= 9604 9695
refl 9601
law 9697
subst 9696 9599 9546 9684 9698
subst 9605 9606 9554 9694 9699
* 9548 1
+ 55 5827
= 9701 9702
spec 5830 216 5831
spec 9703 9546 9704
subst 9551 9601 9554 9700 9705
subst 9551 9554 9088 9598 9706
* 193 1
s 9708
* 9545 9709
* 9548 9078
= 9711 9701
= 9078 1
+ 9276 51
+ 9280 51
= 9715 1
+ 51 9071
+ 1 9717
spec 7162 9071 7164
+ 9071 51
+ 1 9720
+ 443 51
+ 5 9722
= 9723 8
= 9143 9480
spec 15 9071 1083
spec 9725 51 9726
refl 9721
law 9728
subst 9724 9720 9717 9727 9729
spec 9316 51 9317
subst 9716 9721 9718 9730 9731
subst 9716 9718 9546 9719 9732
s 9276
= 1 9715
+ 9276 0
s 9736
+ 9280 0
s 9738
= 9739 193
add0 9276
law 9741
refl 9737
law 9743
subst 9740 9736 9276 9742 9744
addS 9276 0
law 9746
subst 9716 9737 9734 9745 9747
refl 9714
law 9749
subst 9735 9714 9734 9748 9750
= 9078 193
= 9077 1
* 216 1
* 5826 5
= 9755 1
+ 55 9071
+ 222 443
= 9758 9480
refl 9757
law 9760
subst 9759 55 1 6230 9761
spec 5829 1 9455
subst 9756 9757 9276 9762 9763
= 9077 64
refl 9708
law 9766
subst 9765 193 216 8320 9767
subst 9753 9754 9276 9764 9768
refl 9709
law 9770
subst 9752 9708 9276 9769 9771
subst 9713 9734 9714 9751 9772
subst 9713 9714 9546 9733 9773
refl 9710
law 9775
subst 9712 9709 9546 9774 9776
* 1 9078
= 9079 9778
s 193
= 9076 1
+ 216 51
+ 5826 51
= 9783 1
+ 51 8301
+ 51 8269
= 9786 216
refl 9785
law 9788
subst 9787 8301 216 8303 9789
spec 7703 51 8297
subst 9784 9785 9545 9790 9791
s 216
= 1 9783
+ 216 0
s 9795
+ 5826 0
s 9797
= 9798 193
add0 216
law 9800
refl 9796
law 9802
subst 9799 9795 216 9801 9803
addS 216 0
law 9805
subst 9784 9796 9793 9804 9806
refl 9782
law 9808
subst 9794 9782 9793 9807 9809
= 9076 193
refl 9780
law 9812
subst 9811 193 216 8320 9813
subst 9781 9793 9782 9810 9814
subst 9781 9782 9545 9792 9815
* 9780 9709
refl 9817
law 9818
subst 9779 9780 9545 9816 9819
subst 9080 9710 9547 9777 9820
subst 9080 9547 9088 9707 9821
subst 9080 9088 9091 9544 9822
subst 9074 193 5 9075 9823
mp 9067 9068 9824
intro 9825
mp 9064 1083 9826
intro 9827
gen 9828
mp 196 9057 9829
intro 9830
dne 9831
intro 9832
gen 9833
mp 451 9055 9834
intro 9835
spec 198 1 1083
= 0 1
imp 9838 89
imp 387 9839
spec 189 0 1083
spec 9840 1 9841
mp 387 9842 1083
subst 2554 1 0 1083 2556
mp 9838 9843 9844
intro 9845
mp 192 9837 9846
intro 9847
gen 9848
mp 442 9836 9849
intro 9850
= 8 241
imp 9852 89
all 9853
imp 9854 89
imp 9855 426
imp 387 9856
all 9857
imp 9858 430
imp 9859 89
imp 9860 89
imp 387 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 438 9866
all 9867
= 8 0
imp 9869 89
all 9870
imp 9871 89
imp 9872 426
imp 387 9873
all 9874
imp 9875 200
imp 9876 89
imp 9877 89
imp 387 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
ind 438
= 59 168
imp 9885 89
all 9886
imp 9887 89
imp 9872 9888
imp 387 9889
all 9890
imp 102 89
imp 9891 9892
imp 9893 89
imp 9894 89
imp 220 9895
imp 9896 89
spec 9881 193 1083
mp 220 1083 8234
= 216 0
imp 9900 89
all 9901
imp 9902 89
spec 181 0 1083
imp 108 387
imp 383 9905
all 9906
spec 125 51 1083
spec 9907 1 9908
spec 9906 0 9909
mp 387 9910 1083
mp 9872 9911 1083
mp 9903 9904 9912
intro 9913
dne 9914
intro 9915
intro 9916
gen 9917
mp 9891 1083 9918
mp 102 9919 4211
intro 9920
mp 9894 9899 9921
intro 9922
mp 9897 9898 9923
intro 9924
mp 9883 9884 9925
= 8 647
imp 9927 89
all 9928
imp 9929 89
imp 9930 426
imp 387 9931
all 9932
imp 721 89
imp 9933 9934
imp 9935 89
imp 9936 89
imp 387 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
* 5 168
= 216 9943
imp 9944 89
all 9945
imp 9946 89
* 17 241
= 59 9948
imp 9949 89
all 9950
imp 9951 89
imp 9855 9952
imp 387 9953
all 9954
= 113 9943
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9955 9960
imp 9961 89
imp 9962 89
imp 9947 9963
imp 9964 89
spec 9940 9522 1083
= 216 168
imp 9967 89
all 9968
imp 9969 89
spec 394 1 1083
spec 393 6 9971
mp 387 9972 1083
spec 220 5 1083
mp 9970 9973 9974
mp 9947 1083 9975
= 1 168
imp 9977 89
= 70 112
imp 9979 89
all 9980
imp 9981 89
= 70 148
imp 9983 89
all 9984
imp 9985 89
imp 9982 9986
spec 407 1 1083
spec 406 5 9988
spec 9987 168 9989
imp 467 519
imp 387 9991
spec 9992 1 1083
mp 387 9993 1083
spec 409 17 2506
spec 209 168 2504
mp 9855 9996 1083
mp 9978 9997 1083
mp 330 9995 9998
mp 422 9994 9999
mp 426 9990 10000
mp 9952 1083 10001
intro 10002
= 64 9943
spec 9950 5 1083
= 7657 9948
subst 2554 1 168 1083 2556
* 1 241
= 331 10008
spec 66 168 1083
spec 10009 5 10010
subst 10006 168 1 10007 10011
mp 10004 10005 10012
intro 10013
mp 9952 1083 10014
intro 10015
mp 9978 10003 10016
intro 10017
dne 10018
intro 10019
intro 10020
gen 10021
mp 9955 1083 10022
= 8 9943
imp 10024 89
all 10025
imp 10026 89
spec 3263 1 3264
spec 5117 9522 10028
mp 121 10029 1083
spec 417 1 1083
spec 416 6 10031
mp 9970 10032 9974
mp 10027 10030 10033
mp 9959 10023 10034
intro 10035
mp 9962 9976 10036
intro 10037
mp 9965 9966 10038
intro 10039
intro 10040
mp 121 1083 1083
intro 10042
intro 10043
mp 431 1083 10044
intro 10045
dne 10046
mp 121 10041 10047
intro 10048
mp 429 1083 1083
intro 10050
intro 10051
mp 431 1083 10052
intro 10053
dne 10054
mp 429 10049 10055
intro 10056
mp 432 1083 1083
intro 10058
intro 10059
mp 434 1083 10060
intro 10061
dne 10062
mp 432 10057 10063
intro 10064
mp 434 1083 3462
intro 10066
dne 10067
mp 387 10065 10068
intro 10069
mp 435 10070 1083
mp 9942 1083 10071
intro 10072
gen 10073
mp 437 1083 10074
intro 10075
dne 10076
intro 10077
gen 10078
mp 9868 9926 10079
gen 10080
mp 440 9851 10081
intro 10082
+ 5661 1
= 10084 69
imp 10085 89
all 10086
imp 10087 89
= 25 5661
imp 10089 89
all 10090
imp 10091 89
= 113 6514
imp 10093 89
all 10094
imp 10095 89
+ 6514 1
= 10097 5
imp 10098 89
all 10099
imp 10100 89
imp 10101 121
imp 10096 10102
spec 5118 5658 5119
spec 10103 59 10104
= 5 5658
spec 4958 5658 4959
= 1 5661
refl 5658
law 10109
subst 10108 5658 5 5684 10110
mp 10106 10107 10111
mp 10092 10105 10112
= 10097 148
imp 10114 89
all 10115
imp 10116 89
imp 387 10117
imp 7353 10118
= 147 6525
imp 10120 89
all 10121
imp 10122 89
imp 108 10123
imp 5168 10124
all 10125
= 2975 112
imp 10127 89
all 10128
imp 10129 89
* 248 17
+ 10131 1
= 10132 148
imp 10133 89
all 10134
imp 10135 89
imp 108 10136
imp 10130 10137
all 10138
all 10139
spec 157 5 1083
spec 10140 5 10141
spec 10126 51 10142
spec 10119 1 10143
mp 3497 10144 3499
mp 387 10145 1083
mp 10088 10113 10146
intro 10147
gen 10148
gen 10149
mp 418 10083 10150
intro 10151
+ 8271 1
= 10153 8269
imp 10154 89
all 10155
imp 10156 89
= 6392 18
imp 10158 89
all 10159
imp 10160 89
imp 10161 5115
all 10162
spec 166 5 1083
spec 10163 1 10164
spec 164 51 10165
= 169 8269
imp 10167 89
all 10168
imp 10169 89
= 10153 168
imp 10171 89
all 10172
imp 10173 89
+ 6677 1
= 10175 241
imp 10176 89
all 10177
imp 10178 89
= 10175 5
imp 10180 89
all 10181
imp 10182 89
imp 3555 10183
imp 10179 10184
+ 5839 1
= 10186 17
imp 10187 89
all 10188
imp 10189 89
= 10186 5
imp 10191 89
all 10192
imp 10193 89
imp 108 10194
imp 10190 10195
all 10196
spec 125 8269 1083
spec 10197 6 10198
spec 10185 8301 10199
= 8269 6
imp 8273 10183
spec 110 8269 1083
spec 10202 6 10203
refl 6
law 10205
subst 9977 6 5826 8290 10206
subst 8273 5826 6 10207 8270
mp 10201 10204 10208
mp 10174 10200 10209
= 7 8269
imp 10211 89
all 10212
imp 10213 89
= 751 168
imp 10215 89
all 10216
imp 10217 89
imp 186 3555
imp 10218 10219
spec 3564 193 3565
spec 10220 8301 10221
mp 173 10222 1083
= 193 8301
imp 8300 186
spec 110 193 1083
spec 10225 8301 10226
subst 8304 8301 216 8303 8318
subst 8300 216 8301 10228 8320
mp 10224 10227 10229
mp 10214 10223 10230
mp 10170 10210 10231
mp 10157 10166 10232
intro 10233
gen 10234
gen 10235
mp 411 10152 10236
intro 10237
= 6171 452
imp 10239 89
all 10240
imp 10241 89
* 112 64
= 10243 69
spec 10240 64 1083
* 127 6324
= 10246 1
* 396 5
* 6525 17
= 10249 7657
refl 10248
law 10251
subst 10250 396 17 1083 10252
= 1 10249
spec 7034 1 7035
spec 6560 5 10255
subst 10254 10248 10243 10256 10252
subst 10247 10248 69 10253 10257
mp 10244 10245 10258
intro 10259
mp 10242 1083 10260
intro 10261
gen 10262
mp 399 1083 10263
intro 10264
dne 10265
intro 10266
gen 10267
gen 10268
gen 10269
mp 408 10238 10270
intro 10271
+ 7829 1
= 10273 69
imp 10274 89
all 10275
imp 10276 89
= 216 7829
imp 10278 89
all 10279
imp 10280 89
= 10273 5
imp 10282 89
all 10283
imp 10284 89
imp 10285 387
imp 10281 10286
spec 9907 7829 9908
spec 10287 59 10288
= 51 7829
= 51 1
imp 10291 387
spec 110 51 1083
spec 10292 7829 10293
= 1 7829
refl 7829
law 10296
subst 10295 7829 51 7844 10297
mp 10290 10294 10298
mp 10281 10289 10299
= 10273 148
imp 10301 89
all 10302
imp 10303 89
imp 387 10304
imp 581 10305
= 5187 6525
imp 10307 89
all 10308
imp 10309 89
imp 108 10310
imp 463 10311
all 10312
spec 5202 5 5203
spec 10313 51 10314
spec 10306 1 10315
mp 383 10316 1083
mp 387 10317 1083
mp 10277 10300 10318
intro 10319
intro 10320
gen 10321
gen 10322
mp 395 10272 10323
intro 10324
imp 359 89
all 10326
= 4229 17
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 702 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
* 193 5
spec 343 10338 1083
spec 10337 17 10339
imp 710 89
all 10341
imp 10342 89
spec 10341 1 1083
imp 4236 710
* 484 1
+ 10346 5
= 10347 258
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 1771 10352
imp 10353 89
imp 10354 1780
all 10355
= 352 263
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 350 10361
imp 10362 89
= 263 361
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 350 10368
imp 10369 89
imp 10363 10370
all 10371
all 10372
spec 372 112 1083
spec 10373 17 10374
spec 10356 5 10375
spec 10345 1 10376
mp 359 10377 1083
mp 368 10344 10378
intro 10379
mp 10343 1083 10380
intro 10381
gen 10382
mp 10327 10340 10383
intro 10384
dne 10385
gen 10386
gen 10387
gen 10388
mp 379 10325 10389
intro 10390
mp 358 1083 4352
intro 10392
dne 10393
mp 350 1083 10394
mp 356 1083 1083
intro 10396
intro 10397
mp 358 1083 10398
intro 10399
dne 10400
spec 252 1 1083
= 248 1
= 1 4365
subst 10404 352 127 1083 4376
subst 10403 352 361 4377 10405
mp 362 10402 10406
intro 10407
mp 254 1083 10408
intro 10409
gen 10410
mp 355 10401 10411
intro 10412
dne 10413
mp 365 10395 10414
intro 10415
intro 10416
gen 10417
gen 10418
gen 10419
gen 10420
mp 373 10391 10421
intro 10422
= 332 168
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 330 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 342 10433
all 10434
= 7 168
imp 10436 89
all 10437
imp 10438 89
+ 9058 5
= 10440 0
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10439 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
ind 342
+ 58 0
= 10452 0
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 220 10457
imp 10458 89
spec 10448 0 1083
* 193 0
+ 10461 0
= 10462 0
spec 10454 0 1083
* 6 0
+ 10465 0
= 10466 1
mul0 193
law 10468
add0 10461
law 10470
subst 10467 10461 0 10469 10471
mp 10463 10464 10472
intro 10473
mp 10456 9899 10474
intro 10475
mp 10459 10460 10476
intro 10477
mp 10450 10451 10478
+ 657 5
= 10480 241
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 7327 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
mp 336 1083 1083
intro 10491
intro 10492
mp 338 1083 10493
intro 10494
dne 10495
+ 4417 5
= 10497 647
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 1003 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
= 6 241
imp 10508 89
s 168
+ 10510 1
= 10511 647
imp 10512 89
all 10513
imp 10514 89
+ 657 168
= 10516 241
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
spec 10505 6 1083
imp 8268 89
= 2387 5
imp 10526 89
all 10527
imp 10528 89
imp 10525 10529
imp 3555 10530
spec 210 6 1083
spec 10531 241 10532
mp 3505 10533 1083
mp 10509 10534 1083
mp 10515 1083 10535
+ 331 6
= 10537 168
spec 10518 1 1083
+ 654 168
= 10540 1
s 332
s 4399
= 10543 193
refl 10542
law 10545
subst 10544 332 17 1083 10546
addS 331 5
law 10548
subst 10541 10542 168 10547 10549
mp 10538 10539 10550
intro 10551
mp 10520 10536 10552
intro 10553
mp 10523 10524 10554
intro 10555
mp 10507 1083 10556
intro 10557
+ 657 0
= 10559 241
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 5176 10564
imp 10565 89
spec 10505 0 1083
spec 220 112 1083
mp 5176 1083 10568
* 241 193
+ 10570 0
= 10571 168
spec 10561 193 1083
+ 4847 0
= 10574 1
+ 331 241
= 4687 1
+ 64 1
+ 64 168
= 10578 10579
= 1 647
subst 9977 6 241 1083 10206
refl 241
law 10583
subst 10581 241 6 10582 10584
+ 58 6
refl 10586
law 10587
subst 10580 6 241 10585 10588
subst 10577 10537 168 10550 10589
mulS 241 1
law 10591
add0 10570
law 10593
subst 10575 10570 10576 10592 10594
subst 10575 10576 168 10590 10595
mp 10572 10573 10596
intro 10597
mp 10563 10569 10598
intro 10599
mp 10566 10567 10600
intro 10601
mp 10507 1083 10602
intro 10603
mp 10509 10558 10604
intro 10605
dne 10606
mp 10507 1083 10607
intro 10608
gen 10609
mp 335 10496 10610
intro 10611
dne 10612
intro 10613
mp 338 1083 4576
intro 10615
dne 10616
mp 330 10614 10617
mp 10490 1083 10618
intro 10619
gen 10620
mp 341 1083 10621
intro 10622
dne 10623
intro 10624
gen 10625
mp 10435 10479 10626
gen 10627
mp 344 10423 10628
intro 10629
= 0 229
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 227 10635
imp 10636 89
= 0 250
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 247 10642
imp 10643 89
+ 112 248
* 10645 10645
+ 10646 112
s 10647
* 10648 258
s 10649
= 7 10650
imp 10651 89
all 10652
imp 10653 89
* 1 10650
+ 10655 5
= 263 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10654 10661
imp 10662 89
= 0 290
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 288 10668
imp 10669 89
imp 10670 89
imp 10663 10671
imp 10672 89
imp 10673 89
imp 10644 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 240 10682
all 10683
imp 10684 89
imp 10637 10685
imp 10686 89
imp 10687 89
imp 10637 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
spec 321 0 1083
* 51 0
s 10695
= 216 10696
imp 10697 89
all 10698
imp 10699 89
* 1 10696
+ 10701 0
= 0 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10700 10707
imp 10708 89
* 241 0
s 10710
= 169 10711
imp 10712 89
all 10713
imp 10714 89
* 1 10711
+ 10716 17
= 0 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10715 10722
imp 10723 89
* 282 0
s 10725
= 281 10726
imp 10727 89
all 10728
imp 10729 89
* 1 10726
+ 10731 18
= 0 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10730 10737
imp 10738 89
imp 10739 89
imp 886 10740
imp 10741 89
imp 10742 89
imp 10724 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 240 10751
all 10752
imp 10753 89
imp 10709 10754
imp 10755 89
imp 10756 89
imp 10709 10757
imp 10758 89
spec 10691 0 1083
spec 220 10695 1083
mp 10700 1083 10761
* 0 10696
+ 10763 0
= 0 10764
spec 10704 0 1083
= 1 10764
= 10764 1
+ 0 0
add0 0
law 10770
= 10764 8306
= 10763 1
* 0 51
spec 49 51 1083
= 10763 48
= 10696 193
mul0 51
law 10778
refl 10696
law 10780
subst 10777 10695 0 10779 10781
refl 10763
law 10783
subst 10776 10696 51 10782 10784
subst 10773 10774 0 10775 10785
refl 10764
law 10787
subst 10772 10763 0 10786 10788
subst 10768 10769 0 10771 10789
subst 10767 10764 0 10790 10788
mp 10765 10766 10791
intro 10792
mp 10706 10762 10793
intro 10794
mp 10709 1083 10795
mp 10753 10796 7315
intro 10797
mp 10756 10796 10798
intro 10799
mp 10759 10760 10800
intro 10801
mp 10693 10694 10802
intro 10803
gen 10804
gen 10805
gen 10806
mp 326 10630 10807
intro 10808
imp 97 220
spec 175 0 1083
spec 10810 1 10811
mp 97 10812 7309
gen 10813
mp 221 10809 10814
intro 10815
spec 3564 1 3565
spec 7303 5 10817
spec 3937 1 3938
mp 108 10819 1083
mp 187 10820 1083
mp 186 10818 10821
mp 204 10822 1083
mp 3546 3547 10823
intro 10824
dne 10825
intro 10826
intro 10827
gen 10828
gen 10829
mp 215 10816 10830
intro 10831
mp 192 9837 1083
= 648 112
imp 10834 89
all 10835
imp 10836 89
spec 10835 1 1083
+ 647 5
= 10839 1
= 1 133
refl 135
law 10842
subst 10841 135 17 1083 10843
subst 5476 17 135 10844 5483
= 10839 128
+ 51 3270
+ 112 193
+ 127 6
= 1 10849
= 10849 1
+ 112 216
+ 127 5826
= 10853 1
+ 51 113
+ 51 3080
= 10856 216
spec 6064 1 6065
refl 10855
law 10859
subst 10857 113 3270 10858 10860
+ 127 216
+ 51 128
= 10862 10863
spec 6076 51 6077
spec 10864 1 10865
subst 10854 10855 10847 10861 10866
= 10849 128
refl 10848
law 10869
subst 10868 193 216 8320 10870
subst 10851 10852 10847 10867 10871
subst 10850 10848 10847 10872 10870
+ 6469 1
+ 5807 5
= 10875 1
+ 5807 1
= 10877 10863
spec 7704 112 7705
spec 10878 1 10879
subst 10876 10855 10847 10861 10880
= 10839 13
refl 751
law 10883
subst 10882 241 6469 6695 10884
subst 10840 10874 10847 10881 10885
subst 10840 10847 10848 10873 10886
subst 10846 193 5 9075 10887
subst 10840 135 17 10845 10888
mp 7298 10838 10889
intro 10890
mp 10837 1083 10891
intro 10892
gen 10893
mp 196 10833 10894
intro 10895
dne 10896
mp 7301 1083 10897
intro 10898
= 112 1
= 112 113
= 1 6681
refl 8276
law 10903
subst 10902 8276 17 8692 10904
subst 10901 0 1 9844 10905
subst 10900 25 5 1083 10906
mp 37 1083 10907
intro 10908
dne 10909
mp 7301 1083 10910
intro 10911
mp 192 10899 10912
intro 10913
dne 10914
mp 7301 1083 10915
intro 10916
gen 10917
mp 107 1083 10918
intro 10919
dne 10920
intro 10921
intro 10922
gen 10923
gen 10924
mp 211 10832 10925
intro 10926
imp 186 89
= 8 168
imp 10929 89
all 10930
imp 10931 89
imp 10928 10932
all 10933
imp 206 10934
all 10935
imp 97 89
imp 10937 9872
all 10938
ind 206
mp 97 1083 7309
intro 10941
dne 10942
intro 10943
gen 10944
mp 10939 10940 10945
= 25 241
imp 10947 89
all 10948
imp 10949 89
spec 175 1 1083
spec 174 17 10951
imp 9934 467
spec 10953 1 1083
= 648 6
imp 10955 89
all 10956
imp 10957 89
imp 721 10958
spec 175 17 1083
spec 10959 1 10960
mp 121 10961 1083
subst 2435 193 5 9075 10962
mp 7301 1083 10963
intro 10964
mp 430 10954 10965
mp 422 10952 10966
subst 9930 193 5 9075 10967
mp 10950 1083 10968
intro 10969
gen 10970
mp 196 10833 10971
intro 10972
dne 10973
mp 10932 1083 10974
intro 10975
spec 97 6 1083
subst 9855 0 1 9844 10977
mp 10932 1083 10978
intro 10979
mp 192 10976 10980
intro 10981
dne 10982
intro 10983
gen 10984
intro 10985
gen 10986
mp 10936 10946 10987
mp 207 10927 10988
intro 10989
= 193 0
imp 10991 89
= 6 193
imp 10993 89
all 10994
imp 10995 89
imp 10992 10996
imp 198 10997
all 10998
= 0 0
imp 11000 89
= 0 193
imp 11002 89
all 11003
imp 11004 89
imp 11001 11005
ind 198
refl 0
law 11008
mp 11000 1083 11009
intro 11010
dne 11011
intro 11012
mp 11006 11007 11013
= 193 193
spec 10994 1 1083
refl 193
law 11017
mp 11015 11016 11018
intro 11019
intro 11020
intro 11021
gen 11022
mp 10999 11014 11023
mp 199 10990 11024
intro 11025
mp 186 10818 1083
spec 110 1 1083
spec 109 5 11028
subst 3968 5 1 1083 3970
mp 2554 11029 11030
mp 204 11027 11031
mp 3546 3547 11032
intro 11033
intro 11034
gen 11035
gen 11036
mp 190 11026 11037
intro 11038
nz 1
law 11040
+ 5 193
= 11042 8274
+ 1 6
= 11044 8306
= 6 0
imp 11045 11046
+ 1 168
= 11048 13
= 168 5
imp 11049 11050
all 11051
spec 46 193 1083
spec 11052 0 11053
spec 11047 5 11054
+ 17 6
= 11056 1
= 1 8276
refl 8274
law 11059
subst 11058 8274 5 8280 11060
subst 8252 5 8274 11061 1083
+ 17 5826
= 11063 1
+ 17 216
= 11065 8262
spec 5917 51 5918
spec 11066 1 11067
subst 11064 7161 8249 8260 11068
= 11056 25
refl 11042
law 11071
subst 11070 193 216 8320 11072
subst 11057 7160 8249 11069 11073
subst 11057 8249 7 8295 11074
subst 11057 7 8274 11062 11075
mp 11043 11055 11076
mp 10991 11041 11077
mp 89 1083 11078
intro 11079
gen 11080
mp 179 1083 11081
intro 11082
dne 11083
intro 11084
gen 11085
mp 182 11039 11086
intro 11087
spec 10216 1 1083
+ 241 5
= 11090 193
= 1 135
refl 25
law 11093
subst 11092 25 5 1083 11094
subst 3968 5 25 11095 3970
= 11090 1
+ 51 42
s 25
= 1 2295
= 2295 1
+ 42 51
+ 5 112
+ 11103 51
= 11104 1
+ 1 8253
spec 7162 17 7164
+ 1 8271
+ 5 6677
= 11109 8
refl 11108
law 11111
subst 11110 8271 8253 8687 11112
+ 11103 1
= 11114 5915
spec 22 17 5608
spec 11115 51 11116
subst 11105 11108 11106 11113 11117
subst 11105 11106 11098 11107 11118
s 42
= 1 11104
+ 42 0
s 11122
+ 11103 0
s 11124
= 11125 193
add0 42
law 11127
refl 11123
law 11129
subst 11126 11122 42 11128 11130
addS 42 0
law 11132
subst 11105 11123 11120 11131 11133
refl 11102
law 11135
subst 11121 11102 11120 11134 11136
= 2295 193
spec 3271 1 3272
refl 11099
law 11140
subst 11138 25 42 11139 11141
subst 11101 11120 11102 11137 11142
subst 11101 11102 11098 11119 11143
subst 11100 11099 11098 11144 11141
+ 6469 5
= 11146 1
+ 51 135
= 11148 216
refl 8262
law 11150
subst 11149 25 42 11139 11151
= 10874 10855
spec 7704 17 7705
spec 11153 1 11154
subst 11147 8262 11098 11152 11155
= 11090 13
refl 169
law 11158
subst 11157 168 8253 8702 11159
subst 11097 8261 11098 11156 11160
subst 11097 11098 11099 11145 11161
subst 11091 25 5 11096 11162
mp 170 11089 11163
intro 11164
mp 10218 1083 11165
intro 11166
gen 11167
mp 107 1083 11168
intro 11169
dne 11170
intro 11171
gen 11172
gen 11173
mp 176 11088 11174
intro 11175
spec 130 1 1083
+ 113 5
= 11178 18
= 6392 113
= 3080 112
imp 11180 11181
= 2922 8
= 2921 5
imp 11183 11184
all 11185
spec 40 113 1083
spec 11186 17 11187
spec 11182 5 11188
+ 3080 17
= 11190 1
+ 1 11103
+ 133 5
= 1 11193
= 11193 1
+ 17 127
+ 11196 5
= 11197 1
+ 5 3270
spec 32 112 5933
+ 17 3080
= 11201 25
refl 5915
law 11203
subst 11202 113 3270 10858 11204
+ 11196 1
+ 17 128
= 11206 11207
spec 5565 112 5566
spec 11208 1 11209
subst 11198 5915 11199 11205 11210
subst 11198 11199 11192 11200 11211
= 11193 13
spec 6064 5 6065
refl 159
law 11215
subst 11213 135 11103 11214 11216
subst 11195 11114 11192 11212 11217
subst 11194 159 11192 11218 11216
+ 3270 5
+ 5 127
+ 11221 17
= 11222 1
+ 1 135
+ 5 133
= 11225 8
refl 11224
law 11227
subst 11226 135 11103 11214 11228
+ 11221 1
= 11230 6085
spec 22 112 5608
spec 11231 5 11232
subst 11223 11224 11192 11229 11233
= 11190 42
refl 11178
law 11236
subst 11235 113 3270 10858 11237
subst 11191 11220 11192 11234 11238
subst 11191 11192 159 11219 11239
subst 11191 159 18 1083 11240
mp 11179 11189 11241
mp 114 11177 11242
intro 11243
mp 132 1083 11244
intro 11245
gen 11246
mp 162 1083 11247
intro 11248
dne 11249
intro 11250
gen 11251
gen 11252
gen 11253
mp 167 11176 11254
intro 11255
* 248 112
+ 11257 1
= 11258 146
imp 11259 89
all 11260
imp 11261 89
* 258 127
+ 11263 1
= 11264 11257
imp 11265 89
all 11266
imp 11267 89
+ 6300 6171
+ 11257 11269
= 11270 146
spec 11266 11269 1083
+ 6325 64
+ 11263 11273
= 11274 6818
= 1 5446
refl 563
law 11277
subst 11276 563 127 1083 11278
subst 4367 127 563 11279 4369
* 5446 5
+ 6325 11281
+ 11263 11282
* 5446 1
= 11283 11284
= 1 3080
refl 113
law 11287
subst 11286 113 17 1083 11288
subst 5476 17 113 11289 5483
= 11283 1
+ 6300 6440
+ 5489 11292
+ 64 11293
* 563 113
* 5446 3080
= 1 11296
= 11296 1
+ 5 248
* 11299 3270
+ 17 258
* 11301 11221
= 11302 1
+ 64 6300
+ 5489 6440
+ 11304 11305
+ 6324 6325
* 127 258
+ 5508 11308
+ 11307 11309
= 11310 1
+ 6300 11305
+ 64 11312
+ 6325 11309
+ 6324 11314
= 11315 6343
+ 6325 5535
+ 5508 7689
= 11317 11318
spec 8746 5489 8747
spec 11319 6440 11320
refl 11313
law 11322
subst 11316 11312 11293 11321 11323
+ 11307 1
+ 6324 7689
= 11325 11326
spec 6460 6300 6461
spec 11327 11305 11328
subst 11311 11313 11294 11324 11329
* 5 3270
* 248 3270
+ 11331 11332
* 17 11221
* 258 11221
+ 11334 11335
= 11336 1
+ 11304 11332
+ 11307 11335
= 11339 11325
= 11335 1
+ 5823 11257
+ 6144 11263
= 11343 1
+ 5489 11257
+ 5508 11263
= 11346 5535
spec 6151 112 6152
refl 11345
law 11349
subst 11347 11257 6440 11348 11350
+ 1 11263
= 11343 11352
refl 11342
law 11354
subst 11353 5823 5489 6153 11355
subst 11344 11345 11305 11351 11356
* 258 8
+ 6144 6150
= 11358 11359
* 263 8
* 263 5
+ 11362 8890
= 11361 11363
all 11364
spec 74 248 1083
spec 11365 1 11366
spec 11360 112 11367
subst 11341 11342 11305 11357 11368
refl 11338
law 11370
subst 11340 11332 11305 11369 11371
+ 1 11335
= 11336 11373
= 11334 1
+ 59 6300
+ 69 6325
= 11377 8566
refl 11376
law 11379
subst 11378 59 64 7749 11380
spec 5675 1 5676
spec 72 112 11382
subst 11375 11376 11304 11381 11383
refl 11333
law 11385
subst 11374 11331 11304 11384 11386
subst 11337 11338 11306 11372 11387
* 11301 1
+ 70 6150
= 11389 11390
* 135 1
+ 396 59
= 11392 11393
all 11394
spec 80 5 1083
spec 11395 248 11396
spec 11391 3270 11397
subst 11303 11333 11306 11388 11398
subst 11303 11306 11294 11330 11399
* 11299 113
* 11301 3080
= 11402 11389
refl 11401
law 11404
subst 11403 113 3270 10858 11405
* 1 3080
= 11296 11407
spec 5769 5 5770
refl 11295
law 11410
subst 11408 563 11299 11409 11411
subst 11298 11401 11300 11406 11412
subst 11298 11300 11294 11400 11413
subst 11297 11295 11294 11414 11411
+ 5489 6300
+ 64 11416
+ 6440 11417
+ 5508 6325
+ 6324 11419
+ 11308 11420
= 11421 1
+ 6440 11416
+ 64 11423
+ 11308 11419
+ 6324 11425
= 11426 6343
= 11425 1
+ 6440 6300
+ 5489 11429
+ 11308 6325
+ 5508 11431
= 11432 5535
+ 11308 1
+ 1 11308
= 11434 11435
spec 15 6440 1083
spec 11436 6300 11437
refl 11430
law 11439
subst 11433 11429 11292 11438 11440
+ 11308 5535
+ 5508 11434
= 11442 11443
* 248 263
+ 11445 8
+ 11445 1
+ 5 11447
= 11446 11448
all 11449
spec 34 6440 1083
spec 11450 5489 11451
spec 11444 6300 11452
subst 11428 11430 11293 11441 11453
refl 11424
law 11455
subst 11427 11423 11293 11454 11456
+ 11308 6343
+ 6324 11434
= 11458 11459
spec 11450 64 11451
spec 11460 11416 11461
subst 11422 11424 11294 11457 11462
* 563 1
+ 6300 11464
+ 6440 11465
+ 11308 11282
= 11467 11434
= 11282 1
+ 64 5489
+ 6300 11470
+ 6324 5508
+ 6325 11472
= 11473 1
+ 6300 5489
+ 64 11475
+ 6325 5508
+ 6324 11477
= 11478 6343
spec 8567 5489 8568
refl 11476
law 11481
subst 11479 11475 11416 11480 11482
+ 6325 6343
= 11484 11326
spec 8746 64 8747
spec 11485 5489 11486
subst 11474 11476 11417 11483 11487
= 11282 7689
= 11281 1
* 11299 1
* 11301 5
= 11492 1
+ 59 5823
+ 69 6144
= 11495 1
+ 64 5823
+ 6324 6144
= 11498 6343
refl 11497
law 11500
subst 11499 5823 5489 6153 11501
= 11495 6157
refl 11494
law 11504
subst 11503 59 64 7749 11505
subst 11496 11497 11470 11502 11506
spec 11391 1 11397
subst 11493 11494 11470 11507 11508
= 11281 64
refl 11464
law 11511
subst 11510 563 11299 11409 11512
subst 11490 11491 11470 11509 11513
refl 11465
law 11515
subst 11489 11464 11470 11514 11516
subst 11469 11471 11417 11488 11517
refl 11466
law 11519
subst 11468 11465 11417 11518 11520
+ 1 11282
= 11283 11522
+ 11257 11465
refl 11524
law 11525
subst 11523 11257 6440 11348 11526
subst 11291 11466 11418 11521 11527
subst 11291 11418 11294 11463 11528
subst 11291 11294 11295 11415 11529
subst 11285 113 17 11290 11530
subst 11275 563 127 11280 11531
mp 11271 11272 11532
intro 11533
mp 11268 1083 11534
intro 11535
gen 11536
mp 116 1083 11537
intro 11538
dne 11539
mp 11262 1083 11540
intro 11541
gen 11542
mp 131 1083 11543
intro 11544
dne 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
gen 11551
mp 158 11256 11552
intro 11553
+ 1335 1
= 11555 133
imp 11556 89
all 11557
imp 11558 89
+ 258 127
+ 11560 1
= 11561 1335
imp 11562 89
all 11563
imp 11564 89
+ 1335 8
= 11566 133
spec 11563 8 1083
+ 11560 18
= 11569 3270
+ 5446 1
= 11569 11571
= 11569 1
+ 5 10645
+ 1 11574
+ 563 113
+ 5446 3080
= 1 11577
= 11577 1
+ 11299 3270
+ 11301 11221
= 11581 1
+ 1 10645
+ 5 11583
spec 32 10645 5933
+ 248 3270
+ 5 11586
+ 258 11221
+ 17 11588
= 11589 25
= 11588 1
+ 1 1335
+ 5 11560
= 11593 8
spec 5769 112 5770
refl 11592
law 11596
subst 11594 1335 10645 11595 11597
+ 258 8
+ 5 2987
= 11599 11600
+ 263 8
+ 5 3002
= 11602 11603
all 11604
spec 34 248 1083
spec 11605 1 11606
spec 11601 112 11607
subst 11591 11592 11583 11598 11608
refl 11587
law 11610
subst 11590 11586 11583 11609 11611
+ 11301 1
+ 17 2987
= 11613 11614
spec 5565 248 5566
spec 11615 3270 11616
subst 11582 11587 11584 11612 11617
subst 11582 11584 11575 11585 11618
+ 11299 113
+ 11301 3080
= 11621 11613
refl 11620
law 11623
subst 11622 113 3270 10858 11624
+ 1 3080
= 11577 11626
refl 11576
law 11628
subst 11627 563 11299 11409 11629
subst 11579 11620 11580 11625 11630
subst 11579 11580 11575 11619 11631
subst 11578 11576 11575 11632 11629
+ 10645 13
+ 127 258
+ 11635 1195
= 11636 1
+ 1 11299
+ 112 11638
+ 5 11301
+ 127 11640
= 11641 1
+ 112 11299
+ 1 11643
+ 127 11301
+ 5 11645
= 11646 8
+ 127 25
= 11648 11207
spec 6076 5 6077
spec 11649 248 11650
refl 11644
law 11652
subst 11647 11643 11574 11651 11653
spec 6086 11299 6087
subst 11642 11644 11575 11654 11655
+ 248 13
+ 112 11657
+ 258 1195
+ 127 11659
= 11660 128
= 11659 1
+ 1 563
+ 5 5446
= 11664 8
refl 11663
law 11666
subst 11665 563 11299 11409 11667
spec 11601 5 11607
subst 11662 11663 11638 11668 11669
refl 11658
law 11671
subst 11661 11657 11638 11670 11672
+ 11635 1
+ 127 2987
= 11674 11675
+ 563 1
= 11677 6073
all 11678
spec 23 112 1083
spec 11679 248 11680
spec 11676 13 11681
subst 11637 11658 11639 11673 11682
subst 11637 11639 11575 11656 11683
+ 10645 8
+ 11635 18
= 11686 11674
refl 11685
law 11688
subst 11687 8 13 5875 11689
+ 1 18
= 11569 11691
refl 11566
law 11693
subst 11692 1335 10645 11595 11694
subst 11573 11685 11634 11690 11695
subst 11573 11634 11575 11684 11696
subst 11573 11575 11576 11633 11697
subst 11572 113 17 11290 11698
subst 11570 563 127 11280 11699
mp 11567 11568 11700
intro 11701
mp 11565 1083 11702
intro 11703
gen 11704
mp 116 1083 11705
intro 11706
dne 11707
mp 11559 1083 11708
intro 11709
gen 11710
mp 131 1083 11711
intro 11712
dne 11713
intro 11714
intro 11715
gen 11716
gen 11717
gen 11718
gen 11719
mp 145 11554 11720
intro 11721
= 6084 17
spec 10128 8 1083
+ 248 18
= 11725 1
= 11725 13
= 1 2921
subst 11728 3080 112 1083 3087
refl 112
law 11730
subst 7492 112 3080 11729 11731
+ 1 11221
+ 2921 5
= 1 11734
= 11734 1
+ 3267 5
= 11737 1
+ 5 4401
spec 32 127 5933
+ 17 563
= 11741 25
spec 5840 1 5841
refl 6085
law 11744
subst 11742 128 4401 11743 11745
+ 3267 1
+ 17 2975
= 11747 11748
spec 5565 127 5566
spec 11749 1 11750
subst 11738 6085 11739 11746 11751
subst 11738 11739 11733 11740 11752
= 11734 13
spec 5840 5 5841
refl 6392
law 11756
subst 11754 3080 11221 11755 11757
subst 11736 11230 11733 11753 11758
subst 11735 6392 11733 11759 11757
+ 127 13
+ 248 1195
= 11762 1
+ 5 2921
= 11764 8
refl 11626
law 11766
subst 11765 3080 11221 11755 11767
all 11601
spec 34 127 1083
spec 11769 1 11770
spec 6075 5 11771
subst 11763 11626 11733 11768 11772
= 11725 2975
refl 6084
law 11775
subst 11774 8 13 5875 11776
subst 11726 11761 11733 11773 11777
subst 11726 11733 6392 11760 11778
subst 11727 3080 112 11732 11779
subst 11726 113 17 11290 11780
mp 11723 11724 11781
intro 11782
mp 10130 1083 11783
intro 11784
gen 11785
mp 116 1083 11786
intro 11787
dne 11788
mp 5115 1083 11789
intro 11790
gen 11791
mp 116 1083 11792
intro 11793
dne 11794
intro 11795
intro 11796
gen 11797
gen 11798
gen 11799
mp 126 11722 11800
intro 11801
= 8274 1
spec 106 0 1083
= 8276 1
subst 11805 5 1 1083 8280
mp 11803 11804 11806
intro 11807
intro 11808
gen 11809
gen 11810
mp 111 11802 11811
intro 11812
= 8301 193
spec 100 51 1083
= 1 6
subst 11816 193 216 8320 11018
subst 8305 216 193 11817 8303
mp 11814 11815 11818
intro 11819
gen 11820
mp 103 11813 11821
intro 11822
spec 95 1 1083
spec 3 1 1083
mp 3 11824 11825
intro 11826
gen 11827
mp 98 11823 11828
intro 11829
= 8306 1
spec 90 0 1083
mp 11831 11832 8310
intro 11833
gen 11834
mp 93 11830 11835
intro 11836
* 69 193
* 5 193
* 17 11839
= 11838 11840
imp 84 11841
all 11842
* 59 0
* 1 0
* 5 11845
= 11844 11846
ind 84
* 69 0
= 11849 1
* 5 0
* 17 0
= 11852 70
= 1 11851
mul0 1
law 11855
refl 11845
law 11857
subst 11854 11845 0 11856 11858
refl 11851
law 11860
subst 11853 0 11845 11859 11861
= 1 11852
mul0 5
law 11864
subst 11863 11851 0 11865 11861
subst 9838 11851 11846 11862 11866
mul0 59
law 11868
subst 11850 0 11846 11867 11869
mp 11847 11848 11870
* 452 6
= 11872 1
+ 82 69
* 452 5
+ 11875 452
= 11876 1
+ 83 69
+ 8997 452
= 11879 1
+ 59 5
* 17 11881
+ 69 17
* 112 11883
= 11884 396
* 17 6
= 1 11886
mulS 5 1
law 11888
refl 11839
law 11890
subst 11887 11839 11881 11889 11891
refl 11882
law 11893
subst 11885 11881 11839 11892 11894
= 1 11884
+ 69 1
* 112 11897
+ 8997 396
= 11898 11899
spec 6528 59 6529
spec 11900 5 11901
subst 11896 11882 11878 11902 11894
subst 11880 11882 11840 11895 11903
= 11876 8054
refl 11874
law 11906
subst 11905 82 83 1083 11907
subst 11877 11878 11840 11904 11908
mulS 69 1
law 11910
subst 11873 11874 11840 11909 11911
intro 11912
gen 11913
mp 11843 11871 11914
gen 11915
gen 11916
mp 87 11837 11917
intro 11918
* 1827 5
= 11920 1
* 1 18
* 5 1827
= 11923 1
+ 7657 64
+ 6300 6324
= 11926 1
+ 70 64
+ 148 6324
+ 148 1
= 11929 11930
spec 66 1 1083
spec 65 5 11932
refl 11928
law 11934
subst 11931 64 59 11933 11935
+ 1 6324
= 11926 11937
spec 65 17 11932
refl 11925
law 11940
subst 11938 7657 70 11939 11941
subst 11927 11928 77 11936 11942
* 5 113
+ 6300 59
= 11944 11945
spec 73 17 5712
spec 11946 5 11947
subst 11924 11925 77 11943 11948
* 1827 1
* 1 1827
= 11950 11951
spec 66 18 1083
spec 11952 1 11953
subst 11921 11922 77 11949 11954
gen 11955
gen 11956
gen 11957
mp 81 11919 11958
intro 11959
* 17 11042
* 17 193
+ 69 11962
= 11961 11963
imp 72 11964
all 11965
* 5 8306
+ 59 11851
= 11967 11968
ind 72
* 17 8274
= 11971 1
= 69 1
+ 59 0
+ 69 0
= 11975 11897
refl 11974
law 11977
subst 11976 0 11851 11866 11978
= 1 11975
add0 59
law 11981
subst 11980 11974 59 11982 11978
subst 11973 11974 11968 11979 11983
= 11971 70
refl 11967
law 11986
subst 11985 8306 1 8310 11987
subst 11972 59 11968 11984 11988
mp 11969 11970 11989
* 112 11056
= 11991 1
* 17 9
* 112 280
= 11994 1
+ 68 17
* 112 18
+ 11997 112
= 11998 1
+ 71 17
+ 452 148
+ 12001 112
= 12002 1
+ 70 17
+ 69 12004
+ 148 112
+ 452 12006
+ 452 1
= 12007 12008
* 112 6
= 1 12010
mulS 17 1
law 12012
refl 11962
law 12014
subst 12011 11962 12004 12013 12015
refl 12005
law 12017
subst 12009 12004 11962 12016 12018
+ 12001 1
+ 452 11930
= 12020 12021
+ 6295 5
+ 12023 1
+ 6295 8
= 12024 12025
all 12026
spec 23 69 1083
spec 12027 70 12028
spec 12022 17 12029
subst 12003 12005 11963 12019 12030
= 11998 3270
refl 11996
law 12033
subst 12032 68 71 1083 12034
subst 11999 12000 11963 12031 12035
mulS 17 8
law 12037
subst 11995 11996 11963 12036 12038
= 11991 396
addS 5 1
law 12041
refl 11961
law 12043
subst 12040 11042 9 12042 12044
subst 11992 11993 11963 12039 12045
intro 12046
gen 12047
mp 11966 11990 12048
gen 12049
gen 12050
mp 75 11960 12051
intro 12052
= 11839 10338
imp 65 12054
all 12055
= 11845 48
ind 65
= 11851 1
* 0 5
= 1 12060
spec 49 1 1083
refl 48
law 12063
subst 12061 48 0 12062 12064
subst 12059 0 48 12065 11856
mp 12057 12058 12066
= 11886 1
= 11883 1
+ 64 5
* 6 17
= 1 12071
spec 62 1 1083
spec 61 5 12073
refl 10338
law 12075
subst 12072 10338 12070 12074 12076
= 11883 42
refl 11881
law 12079
subst 12078 59 64 1083 12080
subst 12069 12070 10338 12077 12081
subst 12068 11881 10338 12082 11889
intro 12083
gen 12084
mp 12056 12067 12085
gen 12086
mp 67 12053 12087
intro 12088
* 6 193
+ 11839 193
= 12090 12091
imp 61 12092
all 12093
+ 11845 0
= 10461 12095
ind 61
= 10465 1
+ 11851 0
= 1 12099
add0 11845
law 12101
refl 12095
law 12103
subst 12100 12095 11845 12102 12104
subst 9838 11845 12095 12105 11859
subst 12098 0 12095 12106 10469
mp 12096 12097 12107
* 168 6
= 12109 1
+ 8531 168
= 12111 1
+ 60 6
+ 69 5
+ 12114 168
= 12115 1
+ 60 5
s 12117
+ 12114 17
s 12119
= 12120 1
+ 11881 1
s 12122
+ 11883 5
s 12124
= 12125 1
+ 11881 193
+ 11883 6
= 12128 11044
refl 12127
law 12130
subst 12129 11881 11839 11892 12131
= 1 12128
addS 11881 1
law 12134
subst 12133 12127 12123 12135 12131
subst 12126 12127 12091 12132 12136
= 12120 193
+ 12114 1
+ 11897 5
= 12139 12140
+ 546 1
+ 12008 5
= 12142 12143
all 12144
spec 29 59 1083
spec 12145 1 12146
spec 12141 5 12147
refl 12118
law 12149
subst 12138 12117 12122 12148 12150
subst 12121 12123 12091 12137 12151
addS 60 5
law 12153
subst 12116 12118 12091 12152 12154
= 12111 11048
subst 12156 58 60 1083 10588
subst 12112 12113 12091 12155 12157
mulS 6 1
law 12159
subst 12110 10586 12091 12158 12160
intro 12161
gen 12162
mp 12094 12108 12163
gen 12164
mp 63 12089 12165
intro 12166
* 51 193
= 12168 193
imp 56 12169
all 12170
= 10695 0
ind 56
mp 12172 12173 10779
* 51 6
= 12175 1
+ 55 51
+ 222 51
= 12178 1
+ 55 0
s 12180
+ 222 0
s 12182
= 12183 1
s 55
= 223 193
refl 12185
law 12187
subst 12186 55 1 1083 12188
= 12183 193
add0 55
law 12191
refl 12181
law 12193
subst 12190 12180 55 12192 12194
subst 12184 12185 193 12189 12195
addS 55 0
law 12197
subst 12179 12181 193 12196 12198
mulS 51 1
law 12200
subst 12176 12177 193 12199 12201
intro 12202
gen 12203
mp 12171 12174 12204
mp 57 12167 12205
intro 12206
= 5658 1
+ 11845 1
+ 11851 5
= 12210 1
= 12210 13
refl 12209
law 12213
subst 12212 11845 0 11856 12214
subst 12211 2 1 11825 12215
mulS 1 0
law 12217
subst 12208 12209 1 12216 12218
gen 12219
mp 54 12207 12220
intro 12221
* 0 193
= 12223 0
imp 49 12224
all 12225
* 0 0
= 12227 0
ind 49
mul0 0
law 12230
mp 12228 12229 12231
* 0 6
= 12233 1
+ 48 0
+ 12060 0
= 12236 1
add0 48
law 12238
subst 12237 48 0 1083 12239
mulS 0 1
law 12241
subst 12234 12235 0 12240 12242
intro 12243
gen 12244
mp 12226 12232 12245
mp 50 12222 12246
intro 12247
= 113 25
imp 12249 4398
= 128 8
= 127 5
imp 12251 12252
all 12253
spec 40 17 1083
spec 12254 5 12255
spec 12250 1 12256
= 135 1
= 11103 1
spec 14 5 8302
subst 12259 13 8 12260 1083
subst 12258 42 8 12261 11139
mp 36 12257 12262
intro 12263
gen 12264
gen 12265
gen 12266
mp 47 12248 12267
intro 12268
+ 17 193
= 12270 11042
imp 12271 37
imp 38 12272
all 12273
= 8274 8306
imp 12275 104
ind 38
subst 11805 8306 1 8310 1083
subst 3934 8274 1 12278 11061
intro 12279
mp 12276 12277 12280
= 11099 9
inj 25 8
law 12283
+ 112 6
= 12285 1
subst 12286 11042 9 12042 1083
= 1 12285
addS 17 1
law 12289
refl 12270
law 12291
subst 12288 12270 11099 12290 12292
subst 11101 12270 9 12287 12293
mp 12282 12284 12294
mp 36 1083 12295
intro 12296
intro 12297
gen 12298
mp 12274 12281 12299
gen 12300
gen 12301
mp 41 12269 12302
intro 12303
+ 112 18
= 12305 1
+ 1827 5
= 12307 1
+ 1195 1
+ 17 112
+ 12310 1
= 12311 6370
spec 5565 17 5566
spec 12312 1 12313
= 12307 13
spec 3271 5 3272
refl 19
law 12317
subst 12315 18 1195 12316 12318
subst 12308 12309 31 12314 12319
= 1 12307
+ 1827 1
= 12322 6369
spec 6394 5 6395
spec 12323 1 12324
subst 12321 19 20 12325 12318
subst 12306 19 31 12320 12326
gen 12327
gen 12328
gen 12329
mp 35 12304 12330
intro 12331
+ 17 13
+ 135 17
= 1 12334
spec 6394 1 6395
spec 5564 5 12336
refl 26
law 12338
subst 12335 26 12333 12337 12339
= 12305 113
refl 20
law 12342
subst 12341 8 13 5875 12343
subst 12306 12333 26 12340 12344
subst 12308 20 26 12345 12325
gen 12346
gen 12347
gen 12348
mp 30 12332 12349
intro 12350
+ 18 193
+ 17 11042
= 12352 12353
imp 21 12354
all 12355
+ 8 0
+ 5 8306
= 12357 12358
ind 21
+ 18 0
= 12361 1
= 18 25
= 1 8274
refl 8306
law 12365
subst 12364 8306 1 8310 12366
refl 8
law 12368
subst 12363 1 8306 12367 12369
add0 8
law 12371
subst 12362 8 12358 12370 12372
mp 12359 12360 12373
+ 1827 6
= 12375 1
s 19
s 12307
= 12378 1
s 20
s 12305
= 12381 1
+ 17 9
+ 112 280
= 12384 113
= 1 11056
subst 12386 11042 9 12042 11072
refl 12383
law 12388
subst 12385 9 11042 12387 12389
= 1 12384
addS 17 8
law 12392
subst 12391 12383 12380 12393 12389
subst 12382 12383 12353 12390 12394
= 12378 193
refl 12377
law 12397
subst 12396 19 20 1083 12398
subst 12379 12380 12353 12395 12399
addS 18 1
law 12401
subst 12376 12377 12353 12400 12402
intro 12403
gen 12404
mp 12356 12374 12405
gen 12406
gen 12407
mp 24 12351 12408
intro 12409
= 11042 8244
imp 14 12411
all 12412
= 8306 2
ind 14
+ 0 5
= 1 12416
refl 2
law 12418
subst 12417 2 1 11825 12419
subst 11803 1 2 12420 8310
mp 12414 12415 12421
= 280 1
s 13
= 1 8247
spec 11 1 1083
spec 10 5 12426
subst 12425 8244 12424 12427 8322
= 280 193
refl 9
law 12430
subst 12429 8 13 1083 12431
subst 12423 12424 8244 12428 12432
subst 11057 9 8244 12433 12042
intro 12434
gen 12435
mp 12413 12422 12436
gen 12437
mp 16 12410 12438
intro 12439
+ 6 193
s 11042
= 12441 12442
imp 10 12443
all 12444
+ 193 0
= 12446 8307
ind 10
+ 6 0
= 12449 1
subst 10993 1 8306 12367 11018
add0 193
law 12452
subst 12450 193 8307 12451 12453
mp 12447 12448 12454
+ 168 6
= 12456 1
s 7
s 8250
= 12459 1
s 9
s 280
= 12462 193
refl 12461
law 12464
subst 12463 9 11042 12387 12465
= 12459 193
refl 12458
law 12468
subst 12467 7 9 1083 12469
subst 12460 12461 12442 12466 12470
addS 6 1
law 12472
subst 12457 12458 12442 12471 12473
intro 12474
gen 12475
mp 12445 12455 12476
gen 12477
mp 12 12440 12478
intro 12479
+ 0 193
= 12481 193
imp 3 12482
all 12483
= 10769 0
ind 3
mp 12485 12486 10771
+ 0 6
= 12488 1
s 2
s 12416
= 12491 193
refl 12490
law 12493
subst 12492 2 1 1083 12494
addS 0 1
law 12496
subst 12489 12490 193 12495 12497
intro 12498
gen 12499
mp 12484 12487 12500
mp 4 12480 12501"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n7 + n2) * (n7 + n2)) + n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((n7 + n2) * (n7 + n2)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n7 + n2) * (n7 + n2)) + n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((n7 + n2) * (n7 + n2)) + n7)) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
