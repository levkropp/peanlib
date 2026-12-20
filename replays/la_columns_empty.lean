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


namespace Replay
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
s 4
+ 22 2
= 23 0
imp 24 8
all 25
imp 26 8
s 12
+ 28 2
v n3
s 30
v n4
* 31 32
s 33
= 29 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
+ 31 2
v n8
s 50
* 51 4
s 52
= 49 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 30
= 12 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
v n9
= 23 67
imp 68 8
all 69
imp 70 8
+ 30 50
* 72 72
+ 73 30
s 74
v n12
* 75 76
s 77
= 23 78
imp 79 8
all 80
imp 81 8
v n13
* 2 78
+ 84 4
= 83 85
imp 86 8
all 87
imp 88 8
imp 89 8
imp 82 90
imp 91 8
+ 12 4
s 93
+ 94 2
s 31
* 96 32
s 97
= 95 98
imp 99 8
all 100
imp 101 8
* 2 98
+ 103 93
= 39 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 102 109
imp 110 8
imp 111 8
imp 92 112
imp 113 8
imp 114 8
imp 48 115
imp 116 8
imp 117 8
all 118
imp 119 8
imp 120 8
all 121
imp 122 8
imp 71 123
all 124
imp 125 8
imp 66 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 112
imp 138 8
imp 139 8
imp 48 140
imp 141 8
imp 142 8
all 143
imp 144 8
imp 145 8
all 146
imp 147 8
imp 27 148
all 149
imp 150 8
imp 21 151
imp 152 8
imp 153 8
imp 21 154
imp 155 8
imp 156 8
all 157
imp 158 8
imp 159 8
all 160
imp 161 8
all 162
all 163
all 164"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
= 2 5
bot
imp 46 47
all 48
imp 49 47
all 50
v n3
+ 52 1
= 53 17
imp 54 47
all 55
imp 56 47
= 25 5
imp 58 47
all 59
imp 60 47
= 53 5
imp 62 47
all 63
imp 64 47
imp 61 65
imp 57 66
all 67
all 68
all 69
s 17
+ 71 1
= 72 6
imp 73 47
all 74
imp 75 47
imp 61 76
all 77
all 78
= 7 5
imp 80 47
all 81
imp 82 47
imp 83 47
all 84
s 0
+ 86 1
= 87 6
imp 88 47
all 89
imp 90 47
all 91
* 86 5
s 93
= 87 94
imp 95 47
all 96
imp 97 47
* 1 94
+ 99 0
= 0 100
imp 101 47
all 102
imp 103 47
imp 104 47
imp 98 105
imp 106 47
= 7 0
imp 108 47
all 109
imp 110 47
s 52
v n4
* 112 113
s 114
= 72 115
imp 116 47
all 117
imp 118 47
* 1 115
+ 120 17
= 0 121
imp 122 47
all 123
imp 124 47
imp 125 47
imp 119 126
imp 127 47
= 17 100
imp 129 47
all 130
imp 131 47
imp 132 47
imp 98 133
imp 134 47
+ 112 1
v n7
s 137
* 138 5
s 139
= 136 140
imp 141 47
all 142
imp 143 47
* 1 140
+ 145 52
= 17 146
imp 147 47
all 148
imp 149 47
imp 150 47
imp 144 151
imp 152 47
v n8
= 7 154
imp 155 47
all 156
imp 157 47
v n5
= 159 121
imp 160 47
all 161
imp 162 47
imp 163 47
imp 119 164
imp 165 47
+ 52 154
* 167 167
+ 168 52
s 169
v n11
* 170 171
s 172
= 7 173
imp 174 47
all 175
imp 176 47
v n12
* 1 173
+ 179 5
= 178 180
imp 181 47
all 182
imp 183 47
imp 184 47
imp 177 185
imp 186 47
s 18
+ 188 1
s 112
* 190 113
s 191
= 189 192
imp 193 47
all 194
imp 195 47
* 1 192
+ 197 18
= 159 198
imp 199 47
all 200
imp 201 47
imp 202 47
imp 196 203
imp 204 47
imp 205 47
imp 187 206
imp 207 47
imp 208 47
imp 166 209
imp 210 47
imp 211 47
all 212
imp 213 47
imp 214 47
all 215
imp 216 47
imp 158 217
all 218
imp 219 47
imp 153 220
imp 221 47
imp 222 47
imp 135 223
imp 224 47
imp 225 47
all 226
imp 227 47
imp 228 47
all 229
imp 230 47
= 0 198
imp 232 47
all 233
imp 234 47
imp 235 47
imp 196 236
imp 237 47
imp 238 47
imp 231 239
imp 240 47
imp 241 47
imp 128 242
imp 243 47
imp 244 47
all 245
imp 246 47
imp 247 47
all 248
imp 249 47
imp 111 250
all 251
imp 252 47
imp 107 253
imp 254 47
imp 255 47
imp 107 256
imp 257 47
imp 258 47
all 259
imp 260 47
s 154
* 262 5
s 263
= 136 264
imp 265 47
all 266
imp 267 47
* 1 264
+ 269 52
= 17 270
imp 271 47
all 272
imp 273 47
imp 274 47
imp 268 275
imp 276 47
v n9
= 7 278
imp 279 47
all 280
imp 281 47
* 170 178
s 283
= 7 284
imp 285 47
all 286
imp 287 47
v n13
* 1 284
+ 290 5
= 289 291
imp 292 47
all 293
imp 294 47
imp 295 47
imp 288 296
imp 297 47
imp 298 206
imp 299 47
imp 300 47
imp 166 301
imp 302 47
imp 303 47
all 304
imp 305 47
imp 306 47
all 307
imp 308 47
imp 282 309
all 310
imp 311 47
imp 277 312
imp 313 47
imp 314 47
imp 135 315
imp 316 47
imp 317 47
all 318
imp 319 47
imp 320 47
all 321
imp 322 47
imp 323 206
imp 324 47
imp 325 47
imp 166 326
imp 327 47
imp 328 47
all 329
imp 330 47
imp 331 47
all 332
imp 333 47
imp 111 334
all 335
imp 336 47
imp 135 337
imp 338 47
imp 339 47
imp 135 340
imp 341 47
imp 342 47
all 343
imp 344 47
imp 345 47
hyp
spec 346 0 347
* 86 0
s 349
= 87 350
imp 351 47
all 352
imp 353 47
* 1 350
+ 355 0
= 0 356
imp 357 47
all 358
imp 359 47
imp 360 47
imp 354 361
imp 362 47
* 112 0
s 364
= 72 365
imp 366 47
all 367
imp 368 47
* 1 365
+ 370 17
= 0 371
imp 372 47
all 373
imp 374 47
imp 375 47
imp 369 376
imp 377 47
v n6
s 379
* 380 5
s 381
= 136 382
imp 383 47
all 384
imp 385 47
* 1 382
+ 387 52
= 17 388
imp 389 47
all 390
imp 391 47
imp 392 47
imp 386 393
imp 394 47
= 7 137
imp 396 47
all 397
imp 398 47
v n10
* 170 400
s 401
= 7 402
imp 403 47
all 404
imp 405 47
* 1 402
+ 407 5
= 171 408
imp 409 47
all 410
imp 411 47
imp 412 47
imp 406 413
imp 414 47
imp 415 206
imp 416 47
imp 417 47
imp 166 418
imp 419 47
imp 420 47
all 421
imp 422 47
imp 423 47
all 424
imp 425 47
imp 399 426
all 427
imp 428 47
imp 395 429
imp 430 47
imp 431 47
imp 135 432
imp 433 47
imp 434 47
all 435
imp 436 47
imp 437 47
all 438
imp 439 47
* 190 0
s 441
= 189 442
imp 443 47
all 444
imp 445 47
* 1 442
+ 447 18
= 0 448
imp 449 47
all 450
imp 451 47
imp 452 47
imp 446 453
imp 454 47
imp 455 47
imp 440 456
imp 457 47
imp 458 47
imp 378 459
imp 460 47
imp 461 47
all 462
imp 463 47
imp 464 47
all 465
imp 466 47
imp 111 467
all 468
imp 469 47
imp 363 470
imp 471 47
imp 472 47
imp 363 473
imp 474 47
spec 259 0 347
spec 91 349 347
mp 354 347 477
* 0 350
+ 479 0
= 0 480
spec 358 0 347
= 1 480
= 480 1
+ 0 0
add0 0
law 486
+ 1 0
= 480 488
= 479 1
* 0 86
spec 44 86 347
= 479 43
s 1
= 350 494
mul0 86
law 496
refl 350
law 498
subst 495 349 0 497 499
refl 479
law 501
subst 493 350 86 500 502
subst 490 491 0 492 503
refl 480
law 505
subst 489 479 0 504 506
subst 484 485 0 487 507
subst 483 480 0 508 506
mp 481 482 509
intro 510
mp 360 478 511
intro 512
mp 363 347 513
spec 84 1 347
= 72 0
imp 516 47
all 517
imp 518 47
= 72 5
imp 520 47
all 521
imp 522 47
imp 50 523
imp 519 524
= 136 17
imp 526 47
all 527
imp 528 47
= 136 5
imp 530 47
all 531
imp 532 47
imp 61 533
imp 529 534
all 535
spec 69 494 347
spec 536 0 537
spec 525 1 538
mp 111 539 347
spec 50 1 347
mp 50 540 541
mp 83 515 542
intro 543
dne 544
intro 545
gen 546
mp 469 514 547
intro 548
mp 472 514 549
intro 550
mp 475 476 551
intro 552
mp 261 348 553
intro 554
gen 555
gen 556
gen 557
intro 558
imp 50 91
spec 78 0 347
spec 560 1 561
mp 50 562 541
gen 563
mp 92 559 564
intro 565
= 494 0
nz 1
law 568
+ 5 494
+ 5 0
= 570 571
+ 1 6
= 573 488
= 6 0
imp 574 575
+ 1 71
= 577 13
= 71 5
imp 578 579
all 580
spec 41 494 347
spec 581 0 582
spec 576 5 583
+ 17 6
= 585 1
+ 71 5
= 587 1
+ 17 0
= 1 589
add0 5
law 591
refl 571
law 593
subst 590 571 5 592 594
subst 588 5 571 595 347
+ 86 13
= 1 587
+ 86 5
+ 599 1
+ 86 17
+ 601 5
= 602 1
+ 86 8
+ 86 18
= 605 87
= 25 37
spec 15 5 347
spec 607 1 608
refl 604
law 610
subst 606 8 13 609 611
+ 601 1
+ 86 25
= 613 614
= 600 604
all 616
spec 23 86 347
spec 617 5 618
spec 615 1 619
subst 603 604 597 612 620
= 587 13
= 71 1
+ 5 86
spec 607 86 608
+ 17 86
= 1 626
= 626 1
s 571
s 589
= 630 494
refl 629
law 632
subst 631 571 5 592 633
addS 5 0
law 635
subst 628 629 6 634 636
refl 624
law 638
subst 627 624 6 637 639
subst 623 624 599 625 640
refl 7
law 642
subst 622 6 599 641 643
subst 588 600 597 621 644
subst 598 7 597 645 643
+ 5 87
+ 17 599
= 648 1
+ 17 87
= 650 614
+ 52 8
+ 5 53
= 652 653
all 654
spec 29 5 347
spec 655 86 656
spec 651 1 657
subst 649 604 597 612 658
= 585 25
= 6 1
+ 1 86
spec 15 1 347
spec 14 86 663
= 1 624
= 624 1
s 488
= 629 494
add0 1
law 669
refl 667
law 671
subst 668 488 1 670 672
addS 1 0
law 674
subst 666 667 494 673 675
refl 662
law 677
subst 665 662 494 676 678
subst 661 662 87 664 679
refl 570
law 681
subst 660 494 87 680 682
subst 586 647 597 659 683
subst 586 597 7 646 684
subst 586 7 571 596 685
mp 572 584 686
mp 567 569 687
mp 47 347 688
intro 689
gen 690
mp 82 347 691
intro 692
dne 693
intro 694
gen 695
mp 85 566 696
intro 697
= 136 71
imp 699 47
all 700
imp 701 47
spec 700 1 347
+ 112 5
= 704 494
= 1 17
+ 52 5
= 1 707
refl 25
law 709
subst 708 25 5 347 710
refl 5
law 712
subst 706 5 25 711 713
= 704 1
+ 86 37
s 25
s 707
= 1 718
= 718 1
+ 37 86
+ 5 52
+ 722 86
= 723 1
+ 1 601
= 647 604
spec 29 1 347
spec 28 86 727
spec 726 17 728
+ 1 626
+ 52 86
+ 5 731
= 732 8
+ 1 52
= 53 734
spec 15 17 347
spec 735 86 736
refl 730
law 738
subst 733 626 601 737 739
+ 722 1
= 741 653
spec 23 1 347
spec 22 17 743
spec 742 86 744
subst 724 730 725 740 745
subst 724 725 716 729 746
s 37
= 1 723
+ 37 0
s 750
+ 722 0
s 752
= 753 494
add0 37
law 755
refl 751
law 757
subst 754 750 37 756 758
addS 37 0
law 760
subst 724 751 748 759 761
refl 721
law 763
subst 749 721 748 762 764
= 718 494
spec 735 1 736
refl 717
law 768
subst 766 25 37 767 769
subst 720 748 721 765 770
subst 720 721 716 747 771
subst 719 717 716 772 769
+ 86 52
+ 774 5
= 775 1
+ 86 707
= 777 87
refl 614
law 779
subst 778 25 37 767 780
+ 774 1
+ 86 53
= 782 783
spec 617 17 618
spec 784 1 785
subst 776 614 716 781 786
= 704 13
= 112 1
= 1 731
= 731 1
+ 52 0
s 792
= 793 494
add0 17
law 795
refl 630
law 797
subst 794 589 17 796 798
addS 17 0
law 800
subst 791 630 71 799 801
refl 626
law 803
subst 790 626 71 802 804
subst 789 626 601 737 805
refl 72
law 807
subst 788 71 601 806 808
subst 715 613 716 787 809
subst 715 716 717 773 810
subst 705 25 5 714 811
mp 73 703 812
intro 813
mp 702 347 814
intro 815
gen 816
mp 60 347 817
intro 818
dne 819
intro 820
gen 821
gen 822
mp 79 698 823
intro 824
+ 113 1
= 826 17
imp 827 47
all 828
imp 829 47
+ 159 1
= 831 52
imp 832 47
all 833
imp 834 47
+ 113 8
= 836 17
spec 833 8 347
+ 159 18
= 839 1
= 1 52
+ 113 5
= 1 842
refl 53
law 844
subst 843 53 17 347 845
refl 17
law 847
subst 841 17 53 846 848
= 839 13
= 1 113
+ 159 17
= 1 852
refl 842
law 854
subst 853 842 52 347 855
refl 52
law 857
subst 851 52 842 856 858
+ 5 113
+ 1 860
+ 842 1
+ 852 5
= 1 863
= 863 1
+ 860 1
+ 17 159
+ 867 5
= 868 1
+ 1 113
+ 5 870
spec 655 1 656
spec 27 113 872
+ 5 826
+ 159 5
+ 17 875
= 876 25
+ 1 159
= 831 878
spec 15 113 347
spec 879 1 880
refl 874
law 882
subst 877 826 870 881 883
+ 867 1
+ 17 831
= 885 886
+ 707 1
= 888 652
all 889
spec 23 5 347
spec 890 113 891
spec 887 1 892
subst 869 874 871 884 893
subst 869 871 861 873 894
= 863 13
spec 879 5 880
refl 862
law 898
subst 896 842 860 897 899
subst 865 866 861 895 900
subst 864 862 861 901 899
+ 113 13
+ 5 17
+ 159 904
= 905 1
+ 1 842
+ 5 852
= 908 8
refl 907
law 910
subst 909 842 860 897 911
+ 159 8
+ 5 831
= 913 914
+ 379 8
+ 379 1
+ 5 917
= 916 918
all 919
spec 29 113 347
spec 920 1 921
spec 915 5 922
subst 906 907 861 912 923
= 839 831
refl 836
law 926
subst 925 8 13 609 927
subst 840 903 861 924 928
subst 840 861 862 902 929
subst 850 842 52 859 930
subst 840 53 17 849 931
mp 837 838 932
intro 933
mp 835 347 934
intro 935
gen 936
mp 56 347 937
intro 938
dne 939
mp 830 347 940
intro 941
gen 942
mp 56 347 943
intro 944
dne 945
intro 946
intro 947
gen 948
gen 949
gen 950
mp 70 825 951
intro 952
spec 48 1 347
spec 3 1 347
mp 3 954 955
intro 956
gen 957
mp 51 953 958
intro 959
* 0 494
= 961 0
imp 44 962
all 963
* 0 0
= 965 0
ind 44
mul0 0
law 968
mp 966 967 969
* 0 6
= 971 1
+ 43 0
* 0 5
+ 974 0
= 975 1
add0 43
law 977
subst 976 43 0 347 978
mulS 0 1
law 980
subst 972 973 0 979 981
intro 982
gen 983
mp 964 970 984
mp 45 960 985
intro 986
= 53 25
= 52 17
imp 988 989
= 826 8
= 113 5
imp 991 992
all 993
spec 35 17 347
spec 994 5 995
spec 990 1 996
= 707 1
= 722 1
spec 14 5 663
subst 999 13 8 1000 347
subst 998 37 8 1001 767
mp 31 997 1002
intro 1003
gen 1004
gen 1005
gen 1006
mp 42 987 1007
intro 1008
+ 17 494
= 1010 570
imp 1011 32
imp 33 1012
all 1013
= 571 488
= 5 1
imp 1015 1016
ind 33
= 17 1
= 589 1
subst 1020 488 1 670 347
subst 1019 571 1 1021 595
intro 1022
mp 1017 1018 1023
= 717 9
inj 25 8
law 1026
+ 52 6
= 1028 1
addS 5 1
law 1030
subst 1029 570 9 1031 347
= 1 1028
addS 17 1
law 1034
refl 1010
law 1036
subst 1033 1010 717 1035 1037
subst 720 1010 9 1032 1038
mp 1025 1027 1039
mp 31 347 1040
intro 1041
intro 1042
gen 1043
mp 1014 1024 1044
gen 1045
gen 1046
mp 36 1009 1047
intro 1048
+ 52 18
= 1050 1
+ 52 17
+ 1052 5
= 1053 1
+ 904 1
+ 17 52
+ 1056 1
+ 17 53
= 1057 1058
spec 890 17 891
spec 1059 1 1060
= 1053 13
spec 735 5 736
refl 19
law 1064
subst 1062 18 904 1063 1065
subst 1054 1055 26 1061 1066
= 1 1053
+ 1052 1
+ 52 25
= 1069 1070
= 862 836
all 1072
spec 23 17 347
spec 1073 5 1074
spec 1071 1 1075
subst 1068 19 20 1076 1065
subst 1051 19 26 1067 1077
gen 1078
gen 1079
gen 1080
mp 30 1049 1081
intro 1082
+ 18 494
+ 17 570
= 1084 1085
imp 21 1086
all 1087
+ 8 0
+ 5 488
= 1089 1090
ind 21
+ 18 0
= 1093 1
= 18 25
= 1 571
refl 488
law 1097
subst 1096 488 1 670 1098
refl 8
law 1100
subst 1095 1 488 1099 1101
add0 8
law 1103
subst 1094 8 1090 1102 1104
mp 1091 1092 1105
+ 1052 6
= 1107 1
s 19
s 1053
= 1110 1
s 20
s 1050
= 1113 1
+ 17 9
+ 52 188
= 1116 53
= 1 585
subst 1118 570 9 1031 682
refl 1115
law 1120
subst 1117 9 570 1119 1121
= 1 1116
addS 17 8
law 1124
subst 1123 1115 1112 1125 1121
subst 1114 1115 1085 1122 1126
= 1110 494
refl 1109
law 1129
subst 1128 19 20 347 1130
subst 1111 1112 1085 1127 1131
addS 18 1
law 1133
subst 1108 1109 1085 1132 1134
intro 1135
gen 1136
mp 1088 1106 1137
gen 1138
gen 1139
mp 24 1083 1140
intro 1141
+ 494 5
= 570 1143
imp 14 1144
all 1145
= 488 2
ind 14
= 571 1
+ 0 5
= 1 1150
refl 2
law 1152
subst 1151 2 1 955 1153
subst 1149 1 2 1154 670
mp 1147 1148 1155
= 188 1
s 13
+ 6 17
= 1 1159
spec 11 1 347
spec 10 5 1161
refl 1143
law 1163
subst 1160 1143 1158 1162 1164
= 188 494
refl 9
law 1167
subst 1166 8 13 347 1168
subst 1157 1158 1143 1165 1169
subst 586 9 1143 1170 1031
intro 1171
gen 1172
mp 1146 1156 1173
gen 1174
mp 16 1142 1175
intro 1176
+ 6 494
s 570
= 1178 1179
imp 10 1180
all 1181
+ 494 0
= 1183 667
ind 10
+ 6 0
= 1186 1
= 6 494
refl 494
law 1189
subst 1188 1 488 1099 1190
add0 494
law 1192
subst 1187 494 667 1191 1193
mp 1184 1185 1194
+ 71 6
= 1196 1
s 7
s 587
= 1199 1
s 9
s 188
= 1202 494
refl 1201
law 1204
subst 1203 9 570 1119 1205
= 1199 494
refl 1198
law 1208
subst 1207 7 9 347 1209
subst 1200 1201 1179 1206 1210
addS 6 1
law 1212
subst 1197 1198 1179 1211 1213
intro 1214
gen 1215
mp 1182 1195 1216
gen 1217
mp 12 1177 1218
intro 1219
+ 0 494
= 1221 494
imp 3 1222
all 1223
= 485 0
ind 3
mp 1225 1226 487
+ 0 6
= 1228 1
s 2
s 1150
= 1231 494
refl 1230
law 1233
subst 1232 2 1 347 1234
addS 0 1
law 1236
subst 1229 1230 494 1235 1237
intro 1238
gen 1239
mp 1224 1227 1240
mp 4 1220 1241"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (((n10 + n5) * (n10 + n5)) + n10)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (((n10 + n5) * (n10 + n5)) + n10)) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (((n10 + n5) * (n10 + n5)) + n10)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (((n10 + n5) * (n10 + n5)) + n10)) * n1))) + n12)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
