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
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n10
s 68
* 69 4
s 70
= 24 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 22
= 12 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
v n11
= 44 85
imp 86 8
all 87
imp 88 8
v n8
+ 22 90
* 91 91
+ 92 22
s 93
v n14
* 94 95
s 96
= 44 97
imp 98 8
all 99
imp 100 8
v n15
* 2 97
+ 103 4
= 102 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 101 109
imp 110 8
+ 12 4
s 112
+ 113 2
s 23
* 115 25
s 116
= 114 117
imp 118 8
all 119
imp 120 8
* 2 117
+ 122 112
= 45 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 111 131
imp 132 8
imp 133 8
imp 67 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 89 142
all 143
imp 144 8
imp 84 145
imp 146 8
imp 147 8
imp 21 148
imp 149 8
imp 150 8
all 151
imp 152 8
imp 153 8
all 154
imp 155 8
imp 156 131
imp 157 8
imp 158 8
imp 67 159
imp 160 8
imp 161 8
all 162
imp 163 8
imp 164 8
all 165
imp 166 8
imp 50 167
all 168
imp 169 8
imp 42 170
imp 171 8
imp 172 8
imp 21 173
imp 174 8
imp 175 8
all 176
imp 177 8
imp 178 8
all 179
imp 180 8
+ 26 2
v n6
s 183
* 184 4
s 185
= 182 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 25
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
v n7
= 44 200
imp 201 8
all 202
imp 203 8
v n12
s 205
* 206 4
s 207
= 24 208
imp 209 8
all 210
imp 211 8
* 2 208
+ 213 22
= 12 214
imp 215 8
all 216
imp 217 8
imp 218 8
imp 212 219
imp 220 8
v n13
= 44 222
imp 223 8
all 224
imp 225 8
v n16
* 94 227
s 228
= 44 229
imp 230 8
all 231
imp 232 8
v n17
* 2 229
+ 235 4
= 234 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 233 241
imp 242 8
imp 243 131
imp 244 8
imp 245 8
imp 67 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 226 254
all 255
imp 256 8
imp 221 257
imp 258 8
imp 259 8
imp 21 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 131
imp 269 8
imp 270 8
imp 67 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 204 279
all 280
imp 281 8
imp 199 282
imp 283 8
imp 284 8
imp 21 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
s 200
* 294 4
s 295
= 24 296
imp 297 8
all 298
imp 299 8
* 2 296
+ 301 22
= 12 302
imp 303 8
all 304
imp 305 8
imp 306 8
imp 300 307
imp 308 8
= 44 90
imp 310 8
all 311
imp 312 8
v n9
+ 22 314
* 315 315
+ 316 22
s 317
* 318 85
s 319
= 44 320
imp 321 8
all 322
imp 323 8
* 2 320
+ 325 4
= 205 326
imp 327 8
all 328
imp 329 8
imp 330 8
imp 324 331
imp 332 8
imp 333 131
imp 334 8
imp 335 8
imp 67 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 313 344
all 345
imp 346 8
imp 309 347
imp 348 8
imp 349 8
imp 21 350
imp 351 8
imp 352 8
all 353
imp 354 8
imp 355 8
all 356
imp 357 8
+ 4 2
= 12 359
imp 360 8
imp 358 361
imp 362 8
imp 363 8
imp 293 364
imp 365 8
imp 366 8
all 367
imp 368 8
imp 369 8
all 370
imp 371 8
imp 181 372
all 373
all 374
all 375
all 376
all 377"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
+ 234 1
s 211
* 346 5
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 112
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 214
imp 362 89
all 363
imp 364 89
v n10
s 366
* 367 5
s 368
= 345 369
imp 370 89
all 371
imp 372 89
* 1 369
+ 374 112
= 17 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
v n11
= 7 383
imp 384 89
all 385
imp 386 89
v n8
+ 112 388
* 389 389
+ 390 112
s 391
v n14
* 392 393
s 394
= 7 395
imp 396 89
all 397
imp 398 89
v n15
* 1 395
+ 401 5
= 400 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 399 407
imp 408 89
s 18
+ 410 1
s 234
* 412 127
s 413
= 411 414
imp 415 89
all 416
imp 417 89
* 1 414
+ 419 18
= 213 420
imp 421 89
all 422
imp 423 89
imp 424 89
imp 418 425
imp 426 89
imp 427 89
imp 409 428
imp 429 89
imp 430 89
imp 309 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
imp 387 439
all 440
imp 441 89
imp 382 442
imp 443 89
imp 444 89
imp 344 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 428
imp 454 89
imp 455 89
imp 309 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 365 464
all 465
imp 466 89
imp 361 467
imp 468 89
imp 469 89
imp 344 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
hyp
v n7
s 479
* 480 5
s 481
= 212 482
imp 483 89
all 484
imp 485 89
* 1 482
+ 487 127
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 486 493
imp 494 89
= 7 388
imp 496 89
all 497
imp 498 89
v n13
s 500
* 501 5
s 502
= 345 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
= 7 393
imp 517 89
all 518
imp 519 89
v n17
* 392 521
s 522
= 7 523
imp 524 89
all 525
imp 526 89
v n18
* 1 523
+ 529 5
= 528 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 527 535
imp 536 89
imp 537 428
imp 538 89
imp 539 89
imp 309 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 520 548
all 549
imp 550 89
imp 516 551
imp 552 89
imp 553 89
imp 344 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
imp 562 428
imp 563 89
imp 564 89
imp 309 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 499 573
all 574
imp 575 89
imp 495 576
imp 577 89
imp 578 89
imp 344 579
imp 580 89
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
s 388
* 588 5
s 589
= 345 590
imp 591 89
all 592
imp 593 89
* 1 590
+ 595 112
= 17 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 594 601
imp 602 89
v n9
= 7 604
imp 605 89
all 606
imp 607 89
+ 112 366
* 609 609
+ 610 112
s 611
v n12
* 612 613
s 614
= 7 615
imp 616 89
all 617
imp 618 89
* 1 615
+ 620 5
= 500 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 619 626
imp 627 89
imp 628 428
imp 629 89
imp 630 89
imp 309 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 608 639
all 640
imp 641 89
imp 603 642
imp 643 89
imp 644 89
imp 344 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
= 112 8
imp 654 89
imp 653 655
imp 656 89
imp 657 89
imp 587 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
= 212 590
imp 667 89
all 668
imp 669 89
+ 595 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 670 676
imp 677 89
s 393
* 679 5
s 680
= 345 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 7 400
imp 695 89
all 696
imp 697 89
* 392 528
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n19
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 428
imp 715 89
imp 716 89
imp 309 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 698 725
all 726
imp 727 89
imp 694 728
imp 729 89
imp 730 89
imp 344 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 428
imp 740 89
imp 741 89
imp 309 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 608 750
all 751
imp 752 89
imp 678 753
imp 754 89
imp 755 89
imp 344 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
s 604
* 765 5
s 766
= 345 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 112
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 7 366
imp 781 89
all 782
imp 783 89
+ 112 383
* 785 785
+ 786 112
s 787
* 788 500
s 789
= 7 790
imp 791 89
all 792
imp 793 89
* 1 790
+ 795 5
= 393 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 794 801
imp 802 89
imp 803 428
imp 804 89
imp 805 89
imp 309 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 784 814
all 815
imp 816 89
imp 780 817
imp 818 89
imp 819 89
imp 344 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
= 127 8
imp 829 89
imp 828 830
imp 831 89
imp 832 89
imp 764 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
v n6
s 842
* 843 112
s 844
= 160 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 17
= 127 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
s 843
* 859 112
s 860
= 411 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 18
= 127 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 828 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
= 212 211
imp 886 89
all 887
imp 888 89
spec 465 112 478
spec 92 234 478
mp 889 890 891
= 212 767
imp 893 89
all 894
imp 895 89
+ 772 127
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 896 902
imp 903 89
s 400
* 905 5
s 906
= 345 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 112
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
v n16
= 7 921
imp 922 89
all 923
imp 924 89
* 392 705
s 926
= 7 927
imp 928 89
all 929
imp 930 89
v n20
* 1 927
+ 933 5
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 931 939
imp 940 89
imp 941 428
imp 942 89
imp 943 89
imp 309 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 925 952
all 953
imp 954 89
imp 920 955
imp 956 89
imp 957 89
imp 344 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 428
imp 967 89
imp 968 89
imp 309 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 784 977
all 978
imp 979 89
imp 904 980
imp 981 89
imp 982 89
imp 344 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
+ 112 613
* 992 992
+ 993 112
s 994
* 995 393
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 5
= 400 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 428
imp 1011 89
imp 1012 89
imp 309 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 387 1021
all 1022
imp 1023 89
imp 382 1024
imp 1025 89
imp 1026 89
imp 344 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
= 213 8
imp 1036 89
imp 1035 1037
imp 1038 89
imp 1039 89
imp 991 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 212 369
imp 1049 89
all 1050
imp 1051 89
+ 374 127
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
s 921
* 1061 5
s 1062
= 345 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
= 7 521
imp 1077 89
all 1078
imp 1079 89
* 392 932
s 1081
= 7 1082
imp 1083 89
all 1084
imp 1085 89
v n21
* 1 1082
+ 1088 5
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1086 1094
imp 1095 89
imp 1096 428
imp 1097 89
imp 1098 89
imp 309 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1080 1107
all 1108
imp 1109 89
imp 1076 1110
imp 1111 89
imp 1112 89
imp 344 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 428
imp 1122 89
imp 1123 89
imp 309 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 387 1132
all 1133
imp 1134 89
imp 1060 1135
imp 1136 89
imp 1137 89
imp 344 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
s 383
* 1147 5
s 1148
= 345 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 112
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
= 7 613
imp 1163 89
all 1164
imp 1165 89
+ 112 500
* 1167 1167
+ 1168 112
s 1169
* 1170 400
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 921 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 428
imp 1186 89
imp 1187 89
imp 309 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1166 1196
all 1197
imp 1198 89
imp 1162 1199
imp 1200 89
imp 1201 89
imp 344 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
= 842 8
imp 1211 89
imp 1210 1212
imp 1213 89
imp 1214 89
imp 1146 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
+ 214 1
= 1224 767
imp 1225 89
all 1226
imp 1227 89
+ 772 213
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 980
imp 1237 89
imp 1238 89
imp 344 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
= 213 25
imp 1248 89
imp 1035 1249
imp 1250 89
imp 1251 89
imp 1247 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
spec 1221 5 478
spec 1255 1 478
= 213 337
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 335 1264
imp 1265 89
= 345 482
imp 1267 89
all 1268
imp 1269 89
+ 487 112
= 213 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
= 388 302
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 300 1283
imp 1284 89
= 388 420
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 418 1290
imp 1291 89
imp 1292 89
imp 562 1293
imp 1294 89
imp 1295 89
imp 1285 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 499 1304
all 1305
imp 1306 89
imp 1278 1307
imp 1308 89
imp 1309 89
imp 1266 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
spec 762 112 478
* 51 112
s 1317
= 329 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 0
= 127 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
= 7 479
imp 1332 89
all 1333
imp 1334 89
* 234 842
s 1336
= 160 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 17
= 479 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
s 613
* 1351 5
s 1352
= 345 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
= 7 500
imp 1367 89
all 1368
imp 1369 89
* 392 921
s 1371
= 7 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 5
= 521 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 428
imp 1386 89
imp 1387 89
imp 309 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1370 1396
all 1397
imp 1398 89
imp 1366 1399
imp 1400 89
imp 1401 89
imp 344 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
* 412 842
s 1411
= 411 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 18
= 479 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1410 1426
imp 1427 89
imp 1428 89
imp 1350 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1335 1437
all 1438
imp 1439 89
imp 858 1440
imp 1441 89
imp 1442 89
imp 1331 1443
imp 1444 89
spec 1313 17 478
mp 1331 478 478
mp 858 478 478
= 7 480
imp 1449 89
all 1450
imp 1451 89
= 7 588
imp 1453 89
all 1454
imp 1455 89
* 234 479
s 1457
= 160 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 17
= 388 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
* 412 479
s 1472
= 411 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 18
= 388 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 89
imp 562 1487
imp 1488 89
imp 1489 89
imp 1471 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1456 1498
spec 1499 1 478
+ 479 1
= 1501 480
imp 1502 89
all 1503
imp 1504 89
= 160 388
imp 1506 89
all 1507
imp 1508 89
+ 388 1
= 1510 5
imp 1511 89
all 1512
imp 1513 89
imp 1514 195
imp 1509 1515
= 345 17
imp 1517 89
all 1518
imp 1519 89
= 345 5
imp 1521 89
all 1522
imp 1523 89
imp 108 1524
imp 1520 1525
all 1526
spec 125 176 478
spec 1527 842 1528
spec 1516 843 1529
mp 1335 1530 478
spec 102 842 478
mp 1505 1531 1532
mp 1452 1500 1533
intro 1534
gen 1535
mp 1439 1448 1536
intro 1537
mp 1442 1447 1538
intro 1539
mp 1445 1446 1540
intro 1541
mp 1315 1316 1542
intro 1543
mp 764 478 1544
mp 828 478 478
= 1224 861
imp 1547 89
all 1548
imp 1549 89
+ 866 213
= 127 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
+ 843 1
s 480
* 1560 127
s 1561
= 1559 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 842
= 213 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
= 7 1562
imp 1576 89
all 1577
imp 1578 89
+ 1567 5
= 213 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
= 213 1
imp 1587 1588
imp 1575 1589
s 588
* 1591 213
s 1592
= 160 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 17
= 842 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
= 7 1593
imp 1607 89
all 1608
imp 1609 89
+ 1598 5
= 842 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1618 104
imp 1606 1619
all 1620
= 7 1337
imp 1622 89
all 1623
imp 1624 89
+ 1342 5
= 479 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1633 104
imp 1350 1634
all 1635
all 1636
= 388 314
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 313 1642
imp 1643 89
imp 1644 104
imp 1285 1645
all 1646
all 1647
all 1648
spec 327 112 478
spec 1649 17 1650
spec 1637 214 1651
spec 1621 127 1652
spec 1590 8 1653
mp 1558 1654 478
mp 874 1655 478
mp 829 1546 1656
intro 1657
mp 832 1545 1658
intro 1659
mp 835 1259 1660
intro 1661
mp 1257 1258 1662
intro 1663
intro 1664
mp 874 478 478
intro 1666
intro 1667
mp 876 478 1668
intro 1669
dne 1670
mp 874 1665 1671
intro 1672
intro 1546
intro 1674
mp 876 478 1675
intro 1676
dne 1677
mp 828 1673 1678
intro 1679
mp 877 478 478
intro 1681
intro 1682
mp 879 478 1683
intro 1684
dne 1685
mp 877 1680 1686
intro 1687
intro 1448
intro 1689
mp 879 478 1690
intro 1691
dne 1692
mp 858 1688 1693
intro 1694
mp 880 1695 478
mp 1223 478 1696
intro 1697
gen 1698
mp 882 478 1699
intro 1700
dne 1701
mp 1048 478 1702
intro 1703
gen 1704
mp 885 892 1705
intro 1706
dne 1707
intro 1708
mp 466 478 478
intro 1710
intro 1711
mp 468 478 1712
intro 1713
dne 1714
mp 466 1709 1715
intro 1716
mp 361 478 478
intro 1718
intro 1719
mp 468 478 1720
intro 1721
dne 1722
mp 361 1717 1723
intro 1724
mp 469 478 478
intro 1726
intro 1727
mp 471 478 1728
intro 1729
dne 1730
mp 469 1725 1731
intro 1732
mp 344 478 478
intro 1734
intro 1735
mp 471 478 1736
intro 1737
dne 1738
mp 344 1733 1739
intro 1740
mp 472 1741 478
mp 841 478 1742
intro 1743
gen 1744
mp 474 478 1745
intro 1746
dne 1747
mp 666 478 1748
intro 1749
gen 1750
mp 477 478 1751
intro 1752
dne 1753
intro 1754
gen 1755
gen 1756
gen 1757
gen 1758
gen 1759
intro 1760
* 296 1
+ 1762 5
= 1763 213
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 313 1768
imp 1769 89
+ 1762 17
= 1771 213
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 300 1776
imp 1777 89
* 211 213
s 1779
= 345 1780
imp 1781 89
all 1782
imp 1783 89
* 1780 1
+ 1785 112
= 1786 842
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
= 7 1780
imp 1794 89
all 1795
imp 1796 89
+ 1785 5
= 1798 842
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
= 17 1
imp 1805 1806
imp 1793 1807
* 214 842
s 1809
= 160 1810
imp 1811 89
all 1812
imp 1813 89
* 1810 1
+ 1815 17
= 1816 479
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
= 7 1810
imp 1824 89
all 1825
imp 1826 89
+ 1815 5
= 1828 479
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
imp 1835 104
imp 1823 1836
all 1837
= 240 388
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 238 1843
imp 1844 89
= 252 388
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 251 1850
imp 1851 89
imp 1852 104
imp 1845 1853
all 1854
all 1855
spec 264 127 478
spec 1856 266 1857
spec 1838 5 1858
spec 1808 1 1859
* 1 1780
+ 1861 5
= 842 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1797 1867
imp 1868 89
imp 1869 1805
* 159 842
s 1871
= 7 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 5
= 479 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
* 1872 1
+ 1886 5
= 1887 479
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1876 1892
imp 1893 89
imp 1885 1894
all 1895
= 388 273
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 271 1901
imp 1902 89
= 282 388
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 271 1908
imp 1909 89
imp 1903 1910
all 1911
all 1912
spec 293 127 478
spec 1913 112 1914
spec 1896 17 1915
spec 1870 5 1916
mp 309 1917 478
mp 1778 1860 1918
spec 1870 1 1916
mp 321 1920 478
mp 1770 1919 1921
intro 1922
intro 1923
gen 1924
gen 1925
gen 1926
gen 1927
gen 1928
mp 328 1761 1929
intro 1930
mp 271 478 478
intro 1932
intro 1933
mp 279 478 1934
intro 1935
dne 1936
mp 271 478 1937
mp 277 478 478
intro 1939
intro 1940
mp 279 478 1941
intro 1942
dne 1943
spec 1773 1 478
* 296 5
+ 1946 17
= 1947 1
= 1 213
refl 127
law 1950
subst 1949 127 273 478 1951
= 1947 42
= 1762 301
spec 66 267 478
spec 1954 1 1955
refl 282
law 1957
subst 1953 281 272 1956 1958
subst 1948 273 127 1952 1959
mp 283 1945 1960
intro 1961
mp 1775 478 1962
intro 1963
gen 1964
mp 276 1944 1965
intro 1966
dne 1967
mp 286 1938 1968
intro 1969
intro 1970
gen 1971
gen 1972
gen 1973
gen 1974
mp 294 1931 1975
intro 1976
imp 224 89
all 1978
= 112 17
+ 219 17
= 220 1981
+ 1 127
+ 1 112
= 1983 1984
= 127 112
imp 1985 1986
+ 1 213
= 1988 13
= 213 5
imp 1989 1990
all 1991
spec 46 112 478
spec 1992 17 1993
spec 1987 219 1994
* 214 17
+ 1996 127
= 1997 1
= 842 1
* 214 1
+ 2000 112
+ 1996 112
= 2001 2002
= 1 5
= 1 17
= 8 112
imp 2006 89
all 2007
imp 2008 89
imp 2009 1806
imp 121 2010
spec 202 5 478
spec 2011 1 2012
= 345 214
imp 2014 89
all 2015
imp 2016 89
= 212 843
imp 2018 89
all 2019
imp 2020 89
* 214 5
+ 2022 112
= 2023 842
+ 2000 127
= 2025 842
imp 2026 187
imp 2024 2027
imp 2021 2028
= 1224 480
imp 2030 89
all 2031
imp 2032 89
* 843 5
+ 2034 127
= 2035 479
* 843 1
+ 2037 213
= 2038 479
imp 2039 187
imp 2036 2040
imp 2033 2041
all 2042
= 1559 588
imp 2044 89
all 2045
imp 2046 89
+ 481 213
= 2048 388
* 480 1
+ 2050 17
= 2051 388
imp 2052 187
imp 2049 2053
imp 2047 2054
all 2055
all 2056
= 212 765
imp 2058 89
all 2059
imp 2060 89
+ 589 112
= 2062 604
* 588 1
+ 2064 17
= 2065 604
imp 2066 187
imp 2063 2067
imp 2061 2068
all 2069
all 2070
all 2071
= 220 366
= 223 366
imp 2074 187
imp 2073 2075
imp 218 2076
all 2077
all 2078
all 2079
all 2080
spec 232 213 478
spec 2081 127 2082
spec 2072 17 2083
spec 2057 112 2084
spec 2043 1 2085
spec 2029 5 2086
mp 2017 2087 478
mp 224 2088 478
mp 221 2089 478
mp 108 2013 2090
= 1224 843
imp 2092 89
all 2093
imp 2094 89
= 1997 842
= 2001 842
imp 2097 2009
imp 2096 2098
imp 2095 2099
= 1559 480
imp 2101 89
all 2102
imp 2103 89
+ 2034 213
= 2105 479
+ 2037 127
= 2107 479
imp 2108 187
imp 2106 2109
imp 2104 2110
all 2111
+ 480 1
= 2113 588
imp 2114 89
all 2115
imp 2116 89
+ 481 842
= 2118 388
imp 2119 2053
imp 2117 2120
all 2121
all 2122
spec 2072 112 2083
spec 2123 17 2124
spec 2112 5 2125
spec 2100 1 2126
mp 218 2127 478
mp 221 2128 478
mp 224 2129 478
mp 187 2091 2130
refl 5
law 2132
subst 2005 5 1 2131 2133
refl 1
law 2135
subst 2004 1 5 2134 2136
refl 1981
law 2138
subst 2003 5 1 2137 2139
= 1 2023
refl 223
law 2142
subst 2141 223 213 478 2143
subst 1999 223 1981 2140 2144
subst 1998 213 1981 2145 478
mp 1982 1995 2146
mp 1980 478 2147
intro 2148
gen 2149
mp 1979 478 2150
intro 2151
dne 2152
mp 37 478 2153
intro 2154
gen 2155
mp 243 478 2156
intro 2157
dne 2158
intro 2159
mp 256 478 478
intro 2161
intro 2162
mp 258 478 2163
intro 2164
dne 2165
mp 256 2160 2166
intro 2167
mp 251 478 478
intro 2169
intro 2170
mp 258 478 2171
intro 2172
dne 2173
mp 251 2168 2174
intro 2175
mp 259 2176 478
intro 2177
mp 244 478 478
intro 2179
intro 2180
mp 246 478 2181
intro 2182
dne 2183
mp 244 2178 2184
intro 2185
mp 238 478 478
intro 2187
intro 2188
mp 246 478 2189
intro 2190
dne 2191
mp 238 2186 2192
intro 2193
mp 247 2194 478
intro 2195
intro 2196
gen 2197
gen 2198
gen 2199
gen 2200
mp 265 1977 2201
intro 2202
s 1997
+ 2204 1
= 2205 1997
imp 2206 89
all 2207
imp 2208 89
spec 172 220 478
+ 2023 1
= 2211 1997
imp 2212 89
all 2213
imp 2214 89
= 2205 2023
imp 2216 89
all 2217
imp 2218 89
+ 844 213
s 2220
+ 2221 1
* 843 17
+ 2223 127
= 2222 2224
imp 2225 89
all 2226
imp 2227 89
+ 2224 1
= 2229 5
imp 2230 89
all 2231
imp 2232 89
= 2222 5
imp 2234 89
all 2235
imp 2236 89
imp 2233 2237
imp 2228 2238
* 480 127
+ 2240 842
s 2241
+ 2242 1
= 2243 17
imp 2244 89
all 2245
imp 2246 89
= 2243 5
imp 2248 89
all 2249
imp 2250 89
imp 108 2251
imp 2247 2252
all 2253
s 220
spec 125 2255 478
spec 2254 223 2256
spec 2239 220 2257
+ 1996 214
+ 2259 1
= 2260 2023
imp 2261 89
all 2262
imp 2263 89
= 2205 2259
imp 2265 89
all 2266
imp 2267 89
+ 844 843
= 2222 2269
imp 2270 89
all 2271
imp 2272 89
+ 2269 1
= 2274 5
imp 2275 89
all 2276
imp 2277 89
imp 2278 2237
imp 2273 2279
+ 219 211
spec 2254 2281 2256
spec 2280 223 2282
+ 1996 211
+ 2284 1
= 2285 2259
imp 2286 89
all 2287
imp 2288 89
= 2205 2284
imp 2290 89
all 2291
imp 2292 89
+ 844 214
= 2222 2294
imp 2295 89
all 2296
imp 2297 89
+ 2294 1
= 2299 5
imp 2300 89
all 2301
imp 2302 89
imp 2303 2237
imp 2298 2304
+ 219 234
spec 2254 2306 2256
spec 2305 2281 2307
= 2255 2306
= 2204 1
imp 2310 2237
spec 110 2255 478
spec 2311 2306 2312
= 1 2284
addS 219 112
law 2315
refl 2306
law 2317
subst 2314 2306 2255 2316 2318
mp 2309 2313 2319
mp 2293 2308 2320
+ 1996 1
= 2322 1996
imp 2323 89
all 2324
imp 2325 89
+ 844 1
= 2327 844
imp 2328 89
all 2329
imp 2330 89
= 1224 5
imp 2332 89
all 2333
imp 2334 89
+ 844 5
= 2299 2336
imp 2337 89
all 2338
imp 2339 89
imp 2335 2340
imp 2331 2341
+ 2240 1
= 2343 2240
imp 2344 89
all 2345
imp 2346 89
+ 2240 17
+ 2348 1
+ 2240 5
= 2349 2350
imp 2351 89
all 2352
imp 2353 89
imp 108 2354
imp 2347 2355
all 2356
* 588 213
+ 2358 1
= 2359 112
imp 2360 89
all 2361
imp 2362 89
+ 2358 17
+ 2364 1
= 2365 135
imp 2366 89
all 2367
imp 2368 89
imp 108 2369
imp 2363 2370
all 2371
all 2372
spec 144 219 478
spec 2373 219 2374
spec 2357 234 2375
spec 2342 211 2376
spec 92 219 478
mp 2326 2377 2378
mp 218 2379 478
mp 2289 2321 2380
mp 2268 2283 2381
+ 2022 1
= 2383 2023
imp 2384 89
all 2385
imp 2386 89
= 2260 2022
imp 2388 89
all 2389
imp 2390 89
= 2274 2223
imp 2392 89
all 2393
imp 2394 89
+ 2223 1
= 2396 5
imp 2397 89
all 2398
imp 2399 89
imp 2400 2278
imp 2395 2401
+ 2240 480
+ 2403 1
= 2404 17
imp 2405 89
all 2406
imp 2407 89
= 2404 5
imp 2409 89
all 2410
imp 2411 89
imp 108 2412
imp 2408 2413
all 2414
spec 125 2281 478
spec 2415 222 2416
spec 2402 223 2417
* 214 159
+ 2419 1
= 2420 2022
imp 2421 89
all 2422
imp 2423 89
= 2260 2419
imp 2425 89
all 2426
imp 2427 89
* 843 234
= 2274 2429
imp 2430 89
all 2431
imp 2432 89
+ 2429 1
= 2434 5
imp 2435 89
all 2436
imp 2437 89
imp 2438 2278
imp 2433 2439
* 211 6
spec 2415 2441 2416
spec 2440 222 2442
= 2281 2441
= 2259 1
imp 2445 2278
spec 110 2281 478
spec 2446 2441 2447
= 1 2419
mulS 211 5
law 2450
refl 2441
law 2452
subst 2449 2441 2281 2451 2453
mp 2444 2448 2454
mp 2428 2443 2455
= 1224 214
imp 2457 89
all 2458
imp 2459 89
= 1559 843
imp 2461 89
all 2462
imp 2463 89
= 2434 2034
imp 2465 89
all 2466
imp 2467 89
imp 1524 2468
imp 2464 2469
= 2113 480
imp 2471 89
all 2472
imp 2473 89
* 480 17
+ 2475 1
= 2476 481
imp 2477 89
all 2478
imp 2479 89
imp 108 2480
imp 2474 2481
all 2482
+ 588 1
= 2484 112
imp 2485 89
all 2486
imp 2487 89
* 588 17
+ 2489 1
= 2490 148
imp 2491 89
all 2492
imp 2493 89
imp 108 2494
imp 2488 2495
all 2496
all 2497
spec 157 211 478
spec 2498 211 2499
spec 2483 6 2500
spec 2470 1 2501
spec 92 211 478
mp 2460 2502 2503
mp 195 2504 478
mp 2424 2456 2505
mp 2391 2418 2506
= 223 223
spec 2385 17 478
mp 2508 2509 2143
intro 2510
mp 2387 2507 2511
mp 2264 2382 2512
mp 2219 2258 2513
= 223 220
= 2023 1
imp 2516 2233
spec 110 223 478
spec 2517 220 2518
= 1 1997
refl 220
law 2521
subst 2520 220 213 478 2522
subst 2516 213 220 2523 478
mp 2515 2519 2524
mp 2215 2514 2525
mp 2209 2210 2526
intro 2527
imp 187 89
spec 209 1 478
spec 208 5 2530
mp 2529 2531 478
mp 195 2528 2532
intro 2533
dne 2534
intro 2535
intro 2536
intro 2537
gen 2538
gen 2539
gen 2540
gen 2541
gen 2542
gen 2543
mp 233 2203 2544
intro 2545
imp 2004 89
spec 198 1 478
spec 197 5 2548
imp 121 89
imp 2550 2009
spec 189 5 478
spec 2551 1 2552
mp 183 2553 478
mp 187 2549 2554
imp 1806 121
spec 110 5 478
spec 2556 1 2557
subst 2004 1 5 478 2136
mp 104 2558 2559
mp 108 478 2560
intro 2561
mp 2547 2555 2562
intro 2563
gen 2564
gen 2565
mp 210 2546 2566
intro 2567
= 160 17
imp 2569 89
all 2570
imp 2571 89
spec 172 5 478
= 212 17
imp 2574 89
all 2575
imp 2576 89
= 212 5
imp 2578 89
all 2579
imp 2580 89
imp 108 2581
imp 2577 2582
all 2583
spec 125 6 478
spec 2584 1 2585
spec 1526 5 2586
imp 1806 89
imp 2588 1524
imp 121 2589
spec 198 5 478
spec 2590 1 2591
mp 108 2592 478
mp 191 2593 478
mp 195 2587 2594
mp 187 2595 478
mp 2572 2573 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
mp 203 2568 2603
intro 2604
spec 181 1 478
mp 175 2606 478
= 212 112
imp 2608 89
all 2609
imp 2610 89
spec 2609 1 478
+ 211 5
= 2613 1
= 1 112
= 1 133
refl 135
law 2617
subst 2616 135 17 478 2618
refl 17
law 2620
subst 2615 17 135 2619 2621
= 2613 128
subst 2005 5 176 478 2133
+ 51 1984
+ 112 176
+ 127 6
= 1 2627
= 2627 1
+ 112 329
+ 51 5
+ 127 2631
= 2632 1
+ 51 113
+ 127 5
+ 51 2635
= 2636 329
= 128 1983
spec 15 112 478
spec 2638 1 2639
refl 2634
law 2641
subst 2637 113 1984 2640 2642
+ 127 329
+ 51 128
= 2644 2645
+ 213 8
+ 213 1
+ 5 2648
= 2647 2649
all 2650
spec 34 112 478
spec 2651 51 2652
spec 2646 1 2653
subst 2633 2634 2625 2643 2654
= 2627 128
= 6 1
+ 1 51
spec 15 1 478
spec 14 51 2659
+ 5 51
= 1 2661
= 2661 1
+ 1 0
s 2664
+ 5 0
s 2666
= 2667 176
add0 1
law 2669
refl 2665
law 2671
subst 2668 2664 1 2670 2672
addS 1 0
law 2674
subst 2663 2665 176 2673 2675
refl 2658
law 2677
subst 2662 2658 176 2676 2678
subst 2657 2658 329 2660 2679
refl 2626
law 2681
subst 2656 176 329 2680 2682
subst 2629 2630 2625 2655 2683
subst 2628 2626 2625 2684 2682
+ 51 112
+ 2686 1
+ 51 127
+ 2688 5
= 2689 1
+ 2688 1
= 2691 2645
+ 2631 1
+ 51 8
= 2693 2694
all 2695
spec 23 51 478
spec 2696 112 2697
spec 2692 1 2698
subst 2690 2634 2625 2643 2699
= 2613 13
= 211 1
+ 112 51
spec 2638 51 2639
+ 127 51
= 1 2705
= 2705 1
+ 112 0
s 2708
+ 127 0
s 2710
= 2711 176
add0 112
law 2713
refl 2709
law 2715
subst 2712 2708 112 2714 2716
addS 112 0
law 2718
subst 2707 2709 234 2717 2719
refl 2703
law 2721
subst 2706 2703 234 2720 2722
subst 2702 2703 2686 2704 2723
refl 345
law 2725
subst 2701 234 2686 2724 2726
subst 2614 2687 2625 2700 2727
subst 2614 2625 2626 2685 2728
subst 2623 176 5 2624 2729
subst 2614 135 17 2622 2730
mp 1517 2612 2731
intro 2732
mp 2611 478 2733
intro 2734
gen 2735
mp 179 2607 2736
intro 2737
dne 2738
mp 1520 478 2739
intro 2740
= 112 1
= 112 113
subst 2004 1 0 478 2136
= 1 2708
+ 17 0
add0 17
law 2747
refl 2746
law 2749
subst 2745 2746 17 2748 2750
subst 2743 0 1 2744 2751
subst 2742 25 5 478 2752
mp 37 478 2753
intro 2754
dne 2755
mp 1520 478 2756
intro 2757
mp 175 2741 2758
intro 2759
dne 2760
mp 1520 478 2761
intro 2762
gen 2763
mp 107 478 2764
intro 2765
dne 2766
intro 2767
intro 2768
gen 2769
gen 2770
mp 199 2605 2771
intro 2772
imp 195 89
= 8 159
imp 2775 89
all 2776
imp 2777 89
imp 2774 2778
all 2779
imp 189 2780
all 2781
imp 97 89
= 8 0
imp 2784 89
all 2785
imp 2786 89
imp 2783 2787
all 2788
ind 189
spec 97 1 478
mp 97 478 2791
intro 2792
dne 2793
intro 2794
gen 2795
mp 2789 2790 2796
= 25 234
imp 2798 89
all 2799
imp 2800 89
= 8 211
imp 2802 89
all 2803
imp 2804 89
spec 166 1 478
spec 165 17 2806
= 128 5
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
= 8 127
imp 2813 89
all 2814
imp 2815 89
imp 2812 2816
spec 2817 1 478
= 212 6
imp 2819 89
all 2820
imp 2821 89
imp 2811 2822
spec 166 17 478
spec 2823 1 2824
mp 121 2825 478
subst 2581 176 5 2624 2826
mp 1520 478 2827
intro 2828
mp 2550 2818 2829
mp 2009 2807 2830
subst 2805 176 5 2624 2831
mp 2801 478 2832
intro 2833
gen 2834
mp 179 2607 2835
intro 2836
dne 2837
mp 2778 478 2838
intro 2839
= 8 234
imp 2841 89
all 2842
imp 2843 89
spec 97 6 478
subst 2844 0 1 2744 2845
mp 2778 478 2846
intro 2847
mp 175 2840 2848
intro 2849
dne 2850
intro 2851
gen 2852
intro 2853
gen 2854
mp 2782 2797 2855
mp 190 2773 2856
intro 2857
= 176 0
imp 2859 89
= 6 176
imp 2861 89
all 2862
imp 2863 89
imp 2860 2864
imp 181 2865
all 2866
= 0 0
imp 2868 89
= 0 176
imp 2870 89
all 2871
imp 2872 89
imp 2869 2873
ind 181
refl 0
law 2876
mp 2868 478 2877
intro 2878
dne 2879
intro 2880
mp 2874 2875 2881
= 176 176
spec 2862 1 478
refl 176
law 2885
mp 2883 2884 2886
intro 2887
intro 2888
intro 2889
gen 2890
mp 2867 2882 2891
mp 182 2858 2892
intro 2893
nz 1
law 2895
+ 5 176
= 2897 2666
+ 1 6
= 2899 2664
= 6 0
imp 2900 2901
+ 1 159
= 2903 13
= 159 5
imp 2904 2905
all 2906
spec 46 176 478
spec 2907 0 2908
spec 2902 5 2909
+ 17 6
= 2911 1
+ 159 5
= 2913 1
= 1 2746
add0 5
law 2916
refl 2666
law 2918
subst 2915 2666 5 2917 2919
subst 2914 5 2666 2920 478
+ 51 13
= 1 2913
+ 51 17
+ 2924 5
= 2925 1
+ 51 18
= 2927 329
= 25 42
spec 15 5 478
spec 2929 1 2930
refl 2694
law 2932
subst 2928 8 13 2931 2933
+ 2924 1
+ 51 25
= 2935 2936
spec 2696 5 2697
spec 2937 1 2938
subst 2926 2694 2922 2934 2939
= 2913 13
= 159 1
spec 2929 51 2930
+ 17 51
= 1 2944
= 2944 1
s 2746
= 2947 176
refl 2667
law 2949
subst 2948 2666 5 2917 2950
addS 5 0
law 2952
subst 2946 2667 6 2951 2953
refl 2661
law 2955
subst 2945 2661 6 2954 2956
subst 2942 2661 2631 2943 2957
refl 7
law 2959
subst 2941 6 2631 2958 2960
subst 2914 2693 2922 2940 2961
subst 2923 7 2922 2962 2960
+ 5 329
+ 17 2631
= 2965 1
+ 17 329
= 2967 2936
+ 112 8
+ 5 113
= 2969 2970
all 2971
spec 34 5 478
spec 2972 51 2973
spec 2968 1 2974
subst 2966 2694 2922 2934 2975
= 2911 25
refl 2897
law 2978
subst 2977 176 329 2680 2979
subst 2912 2964 2922 2976 2980
subst 2912 2922 7 2963 2981
subst 2912 7 2666 2921 2982
mp 2898 2910 2983
mp 2859 2896 2984
mp 89 478 2985
intro 2986
gen 2987
mp 170 478 2988
intro 2989
dne 2990
intro 2991
gen 2992
mp 173 2894 2993
intro 2994
= 345 159
imp 2996 89
all 2997
imp 2998 89
spec 2997 1 478
+ 234 5
= 3001 176
= 1 135
refl 25
law 3004
subst 3003 25 5 478 3005
subst 2005 5 25 3006 2133
= 3001 1
+ 51 42
s 25
s 135
= 1 3011
= 3011 1
+ 42 51
+ 5 112
+ 3015 51
= 3016 1
+ 1 2924
= 2964 2694
spec 34 1 478
spec 33 51 3020
spec 3019 17 3021
+ 1 2944
+ 5 2703
= 3024 8
= 113 1984
spec 15 17 478
spec 3026 51 3027
refl 3023
law 3029
subst 3025 2944 2924 3028 3030
+ 3015 1
= 3032 2970
spec 23 1 478
spec 22 17 3034
spec 3033 51 3035
subst 3017 3023 3018 3031 3036
subst 3017 3018 3009 3022 3037
s 42
= 1 3016
+ 42 0
s 3041
+ 3015 0
s 3043
= 3044 176
add0 42
law 3046
refl 3042
law 3048
subst 3045 3041 42 3047 3049
addS 42 0
law 3051
subst 3017 3042 3039 3050 3052
refl 3014
law 3054
subst 3040 3014 3039 3053 3055
= 3011 176
spec 3026 1 3027
refl 3010
law 3059
subst 3057 25 42 3058 3060
subst 3013 3039 3014 3056 3061
subst 3013 3014 3009 3038 3062
subst 3012 3010 3009 3063 3060
+ 2686 5
= 3065 1
+ 51 135
= 3067 329
refl 2936
law 3069
subst 3068 25 42 3058 3070
= 2687 2634
spec 2696 17 2697
spec 3072 1 3073
subst 3066 2936 3009 3071 3074
= 3001 13
= 234 1
= 1 2703
= 2703 1
= 2709 176
refl 2947
law 3081
subst 3080 2746 17 2748 3082
addS 17 0
law 3084
subst 3079 2947 159 3083 3085
refl 2944
law 3087
subst 3078 2944 159 3086 3088
subst 3077 2944 2924 3028 3089
refl 160
law 3091
subst 3076 159 2924 3090 3092
subst 3008 2935 3009 3075 3093
subst 3008 3009 3010 3064 3094
subst 3002 25 5 3007 3095
mp 161 3000 3096
intro 3097
mp 2999 478 3098
intro 3099
gen 3100
mp 107 478 3101
intro 3102
dne 3103
intro 3104
gen 3105
gen 3106
mp 167 2995 3107
intro 3108
* 213 112
+ 3110 1
= 3111 146
imp 3112 89
all 3113
imp 3114 89
* 842 127
+ 3116 1
= 3117 3110
imp 3118 89
all 3119
imp 3120 89
* 5 112
* 127 1
+ 3122 3123
+ 3110 3124
= 3125 146
spec 3119 3124 478
* 17 127
+ 3128 64
+ 3116 3129
* 1 112
= 3130 3131
+ 213 5
+ 842 17
= 1 3134
refl 3133
law 3136
subst 3135 3133 127 478 3137
subst 1949 127 3133 3138 1951
* 3134 5
+ 3128 3140
+ 3116 3141
* 3134 1
= 3142 3143
= 1 2635
refl 113
law 3146
subst 3145 113 17 478 3147
subst 2615 17 113 3148 2621
= 3142 1
* 1 213
* 112 213
+ 3122 3152
+ 3151 3153
+ 64 3154
* 3133 113
* 3134 2635
= 1 3157
= 3157 1
+ 5 213
* 3160 1984
+ 17 842
+ 5 127
* 3162 3163
= 3164 1
+ 64 3122
+ 3151 3152
+ 3166 3167
* 5 17
+ 3169 3128
* 5 842
* 127 842
+ 3171 3172
+ 3170 3173
= 3174 1
+ 3122 3167
+ 64 3176
+ 3128 3173
+ 3169 3178
+ 3169 1
= 3179 3180
+ 3171 1
+ 3128 3182
+ 3128 1
+ 3171 3184
= 3183 3185
+ 3152 8
+ 3152 1
+ 5 3188
= 3187 3189
all 3190
spec 34 3122 478
spec 3191 3151 3192
spec 3186 3152 3193
refl 3177
law 3195
subst 3181 3176 3154 3194 3196
+ 3170 1
+ 3169 3184
= 3198 3199
* 17 112
+ 3201 5
+ 3202 1
+ 3201 8
= 3203 3204
all 3205
spec 23 64 478
spec 3206 3122 3207
spec 3200 3167 3208
subst 3175 3177 3155 3197 3209
* 5 1984
* 213 1984
+ 3211 3212
* 17 3163
* 842 3163
+ 3214 3215
= 3216 1
+ 3166 3212
+ 3170 3215
= 3219 3198
= 3215 1
* 213 1
+ 3222 3110
* 842 5
+ 3224 3116
= 3225 1
+ 3151 3110
+ 3171 3116
= 3228 3182
* 842 1
* 1 842
= 3230 3231
spec 66 213 478
spec 3232 112 3233
refl 3227
law 3235
subst 3229 3110 3152 3234 3236
+ 1 3116
= 3225 3238
spec 3232 1 3233
refl 3223
law 3241
subst 3239 3222 3151 3240 3242
subst 3226 3227 3167 3237 3243
* 842 8
+ 3224 3230
= 3245 3246
* 479 8
* 479 5
* 479 1
+ 3249 3250
= 3248 3251
all 3252
spec 74 213 478
spec 3253 1 3254
spec 3247 112 3255
subst 3221 3223 3167 3244 3256
refl 3218
law 3258
subst 3220 3212 3167 3257 3259
+ 1 3215
= 3216 3261
= 3214 1
+ 59 3122
+ 69 3128
+ 1 3128
= 3265 3266
* 1 17
= 70 3268
spec 66 5 478
spec 3269 1 3270
refl 3264
law 3272
subst 3267 59 64 3271 3273
* 112 8
* 112 1
+ 148 3276
= 3275 3277
all 3278
spec 74 5 478
spec 3279 1 3280
spec 72 112 3281
subst 3263 3264 3166 3274 3282
refl 3213
law 3284
subst 3262 3211 3166 3283 3285
subst 3217 3218 3168 3260 3286
* 3162 1
+ 70 3230
= 3288 3289
* 135 1
+ 3276 59
= 3291 3292
all 3293
spec 80 5 478
spec 3294 213 3295
spec 3290 1984 3296
subst 3165 3213 3168 3287 3297
subst 3165 3168 3155 3210 3298
* 3160 113
* 3162 2635
= 3301 3288
refl 3300
law 3303
subst 3302 113 1984 2640 3304
* 1 2635
= 3157 3306
+ 842 1
+ 1 842
= 3308 3309
spec 15 213 478
spec 3310 5 3311
refl 3156
law 3313
subst 3307 3133 3160 3312 3314
subst 3159 3300 3161 3305 3315
subst 3159 3161 3155 3299 3316
subst 3158 3156 3155 3317 3314
+ 3151 3122
+ 64 3319
+ 3152 3320
+ 3171 3128
+ 3169 3322
+ 3172 3323
= 3324 1
+ 3152 3319
+ 64 3326
+ 3172 3322
+ 3169 3328
= 3329 3180
= 3328 1
+ 3152 3122
+ 3151 3332
+ 3172 3128
+ 3171 3334
= 3335 3182
+ 3172 1
+ 1 3172
= 3337 3338
spec 15 3152 478
spec 3339 3122 3340
refl 3333
law 3342
subst 3336 3332 3153 3341 3343
+ 3172 3182
+ 3171 3337
= 3345 3346
* 213 479
+ 3348 8
+ 3348 1
+ 5 3350
= 3349 3351
all 3352
spec 34 3152 478
spec 3353 3151 3354
spec 3347 3122 3355
subst 3331 3333 3154 3344 3356
refl 3327
law 3358
subst 3330 3326 3154 3357 3359
+ 3172 3180
+ 3169 3337
= 3361 3362
spec 3353 64 3354
spec 3363 3319 3364
subst 3325 3327 3155 3360 3365
* 3133 1
+ 3122 3367
+ 3152 3368
+ 3172 3141
= 3370 3337
= 3141 1
+ 64 3151
+ 3122 3373
+ 3169 3171
+ 3128 3375
= 3376 1
+ 3122 3151
+ 64 3378
+ 3128 3171
+ 3169 3380
= 3381 3180
= 3184 3266
spec 15 3122 478
spec 3383 3151 3384
refl 3379
law 3386
subst 3382 3378 3319 3385 3387
+ 3128 3180
= 3389 3199
spec 3191 64 3192
spec 3390 3151 3391
subst 3377 3379 3320 3388 3392
= 3141 3184
= 3140 1
* 3160 1
* 3162 5
= 3397 1
+ 59 3222
+ 69 3224
= 3400 1
+ 64 3222
+ 3169 3224
= 3403 3180
refl 3402
law 3405
subst 3404 3222 3151 3240 3406
+ 1 3224
= 3400 3408
refl 3399
law 3410
subst 3409 59 64 3271 3411
subst 3401 3402 3373 3407 3412
spec 3290 1 3296
subst 3398 3399 3373 3413 3414
= 3140 64
refl 3367
law 3417
subst 3416 3133 3160 3312 3418
subst 3395 3396 3373 3415 3419
refl 3368
law 3421
subst 3394 3367 3373 3420 3422
subst 3372 3374 3320 3393 3423
refl 3369
law 3425
subst 3371 3368 3320 3424 3426
+ 1 3141
= 3142 3428
+ 3110 3368
refl 3430
law 3431
subst 3429 3110 3152 3234 3432
subst 3150 3369 3321 3427 3433
subst 3150 3321 3155 3366 3434
subst 3150 3155 3156 3318 3435
subst 3144 113 17 3149 3436
subst 3132 3133 127 3139 3437
mp 3126 3127 3438
intro 3439
mp 3121 478 3440
intro 3441
gen 3442
mp 116 478 3443
intro 3444
dne 3445
mp 3115 478 3446
intro 3447
gen 3448
mp 131 478 3449
intro 3450
dne 3451
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
gen 3457
mp 158 3109 3458
intro 3459
+ 213 112
+ 3461 1
= 3462 133
imp 3463 89
all 3464
imp 3465 89
+ 842 127
+ 3467 1
= 3468 3461
imp 3469 89
all 3470
imp 3471 89
+ 3461 8
= 3473 133
spec 3470 8 478
+ 3467 18
= 3476 1984
+ 3134 1
= 3476 3478
= 3476 1
+ 112 213
+ 5 3481
+ 1 3482
+ 3133 113
+ 3134 2635
= 1 3485
= 3485 1
+ 3160 1984
+ 3162 3163
= 3489 1
+ 1 3481
+ 5 3491
spec 2972 1 2973
spec 32 3481 3493
+ 213 1984
+ 5 3495
+ 842 3163
+ 17 3497
= 3498 25
= 3497 1
+ 1 3461
+ 5 3467
= 3502 8
spec 3310 112 3311
refl 3501
law 3505
subst 3503 3461 3481 3504 3506
+ 842 8
+ 5 3308
= 3508 3509
+ 479 8
+ 5 1501
= 3511 3512
all 3513
spec 34 213 478
spec 3514 1 3515
spec 3510 112 3516
subst 3500 3501 3491 3507 3517
refl 3496
law 3519
subst 3499 3495 3491 3518 3520
+ 3162 1
+ 17 3308
= 3522 3523
+ 135 1
= 3525 2969
all 3526
spec 23 5 478
spec 3527 213 3528
spec 3524 1984 3529
subst 3490 3496 3492 3521 3530
subst 3490 3492 3483 3494 3531
+ 3160 113
+ 3162 2635
= 3534 3522
refl 3533
law 3536
subst 3535 113 1984 2640 3537
+ 1 2635
= 3485 3539
refl 3484
law 3541
subst 3540 3133 3160 3312 3542
subst 3487 3533 3488 3538 3543
subst 3487 3488 3483 3532 3544
subst 3486 3484 3483 3545 3542
+ 3481 13
+ 127 842
+ 5 17
+ 3548 3549
= 3550 1
+ 1 3160
+ 112 3552
+ 5 3162
+ 127 3554
= 3555 1
+ 112 3160
+ 1 3557
+ 127 3162
+ 5 3559
= 3560 8
+ 127 25
+ 17 128
= 3562 3563
spec 2651 5 2652
spec 3564 213 3565
refl 3558
law 3567
subst 3561 3557 3482 3566 3568
+ 127 8
+ 5 128
= 3570 3571
spec 2651 1 2652
spec 3572 3160 3573
subst 3556 3558 3483 3569 3574
+ 213 13
+ 112 3576
+ 842 3549
+ 127 3578
= 3579 128
= 3578 1
+ 1 3133
+ 5 3134
= 3583 8
refl 3582
law 3585
subst 3584 3133 3160 3312 3586
spec 3510 5 3516
subst 3581 3582 3552 3587 3588
refl 3577
law 3590
subst 3580 3576 3552 3589 3591
+ 3548 1
+ 127 3308
= 3593 3594
+ 3133 1
= 3596 2647
all 3597
spec 23 112 478
spec 3598 213 3599
spec 3595 13 3600
subst 3551 3577 3553 3592 3601
subst 3551 3553 3483 3575 3602
+ 3481 8
+ 3548 18
= 3605 3593
refl 3604
law 3607
subst 3606 8 13 2931 3608
+ 1 18
= 3476 3610
refl 3473
law 3612
subst 3611 3461 3481 3504 3613
subst 3480 3604 3547 3609 3614
subst 3480 3547 3483 3603 3615
subst 3480 3483 3484 3546 3616
subst 3479 113 17 3149 3617
subst 3477 3133 127 3139 3618
mp 3474 3475 3619
intro 3620
mp 3472 478 3621
intro 3622
gen 3623
mp 116 478 3624
intro 3625
dne 3626
mp 3466 478 3627
intro 3628
gen 3629
mp 131 478 3630
intro 3631
dne 3632
intro 3633
intro 3634
gen 3635
gen 3636
gen 3637
gen 3638
mp 145 3460 3639
intro 3640
= 128 17
imp 3642 89
all 3643
imp 3644 89
= 2648 112
imp 3646 89
all 3647
imp 3648 89
= 3570 17
spec 3647 8 478
+ 213 18
= 3652 1
= 3652 13
= 1 127
+ 213 17
= 1 3656
refl 2635
law 3658
subst 3657 2635 112 478 3659
refl 112
law 3661
subst 3655 112 2635 3660 3662
+ 1 3163
+ 2635 1
+ 3656 5
= 1 3666
= 3666 1
+ 3163 1
+ 17 213
+ 3670 5
= 3671 1
+ 5 1983
spec 32 127 3493
+ 17 3133
= 3675 25
= 2648 1988
spec 15 127 478
spec 3677 1 3678
refl 3571
law 3680
subst 3676 128 1983 3679 3681
+ 3670 1
+ 17 2648
= 3683 3684
spec 3527 127 3528
spec 3685 1 3686
subst 3672 3571 3673 3682 3687
subst 3672 3673 3664 3674 3688
= 3666 13
spec 3677 5 3678
refl 3665
law 3692
subst 3690 2635 3163 3691 3693
subst 3668 3669 3664 3689 3694
subst 3667 3665 3664 3695 3693
+ 127 13
+ 213 3549
= 3698 1
+ 5 3656
= 3700 8
refl 3539
law 3702
subst 3701 2635 3163 3691 3703
all 3510
spec 34 127 478
spec 3705 1 3706
spec 2650 5 3707
subst 3699 3539 3664 3704 3708
= 3652 2648
refl 3570
law 3711
subst 3710 8 13 2931 3712
subst 3653 3697 3664 3709 3713
subst 3653 3664 3665 3696 3714
subst 3654 2635 112 3663 3715
subst 3653 113 17 3149 3716
mp 3650 3651 3717
intro 3718
mp 3649 478 3719
intro 3720
gen 3721
mp 116 478 3722
intro 3723
dne 3724
mp 3645 478 3725
intro 3726
gen 3727
mp 116 478 3728
intro 3729
dne 3730
intro 3731
intro 3732
gen 3733
gen 3734
gen 3735
mp 126 3641 3736
intro 3737
= 2666 1
spec 106 0 478
= 2746 1
subst 3741 5 1 478 2917
mp 3739 3740 3742
intro 3743
intro 3744
gen 3745
gen 3746
mp 111 3738 3747
intro 3748
= 2658 176
spec 100 51 478
= 1 6
subst 3752 176 329 2680 2886
subst 2663 329 176 3753 2660
mp 3750 3751 3754
intro 3755
gen 3756
mp 103 3749 3757
intro 3758
spec 95 1 478
spec 3 1 478
mp 3 3760 3761
intro 3762
gen 3763
mp 98 3759 3764
intro 3765
= 2664 1
spec 90 0 478
mp 3767 3768 2670
intro 3769
gen 3770
mp 93 3766 3771
intro 3772
* 69 176
* 5 176
* 17 3775
= 3774 3776
imp 84 3777
all 3778
* 59 0
* 1 0
* 5 3781
= 3780 3782
ind 84
* 69 0
= 3785 1
= 0 1
* 5 0
* 17 0
= 3789 70
= 1 3788
mul0 1
law 3792
refl 3781
law 3794
subst 3791 3781 0 3793 3795
refl 3788
law 3797
subst 3790 0 3781 3796 3798
= 1 3789
mul0 5
law 3801
subst 3800 3788 0 3802 3798
subst 3787 3788 3782 3799 3803
mul0 59
law 3805
subst 3786 0 3782 3804 3806
mp 3783 3784 3807
* 112 17
* 3809 6
= 3810 1
+ 82 69
* 3809 5
+ 3813 3809
= 3814 1
+ 83 69
* 112 69
+ 3817 3809
= 3818 1
+ 59 5
* 17 3820
+ 69 17
* 112 3822
= 3823 3276
* 17 6
= 1 3825
mulS 5 1
law 3827
refl 3775
law 3829
subst 3826 3775 3820 3828 3830
refl 3821
law 3832
subst 3824 3820 3775 3831 3833
= 1 3823
+ 69 1
* 112 3836
+ 3817 3276
= 3837 3838
* 127 8
* 127 5
+ 3841 3123
= 3840 3842
all 3843
spec 74 17 478
spec 3844 59 3845
spec 3839 5 3846
subst 3835 3821 3816 3847 3833
subst 3819 3821 3776 3834 3848
+ 1 3809
= 3814 3850
refl 3812
law 3852
subst 3851 82 83 478 3853
subst 3815 3816 3776 3849 3854
mulS 69 1
law 3856
subst 3811 3812 3776 3855 3857
intro 3858
gen 3859
mp 3779 3808 3860
gen 3861
gen 3862
mp 87 3773 3863
intro 3864
+ 112 17
* 3866 5
= 3867 1
* 1 18
* 5 3866
= 3870 1
+ 3268 64
+ 3122 3169
= 3873 1
+ 70 64
+ 148 3169
+ 148 1
= 3876 3877
spec 66 1 478
spec 65 5 3879
refl 3875
law 3881
subst 3878 64 59 3880 3882
+ 1 3169
= 3873 3884
spec 65 17 3879
refl 3872
law 3887
subst 3885 3268 70 3886 3888
subst 3874 3875 77 3883 3889
* 5 113
+ 3122 59
= 3891 3892
spec 74 1 478
spec 73 17 3894
spec 3893 5 3895
subst 3871 3872 77 3890 3896
* 3866 1
* 1 3866
= 3898 3899
spec 66 18 478
spec 3900 1 3901
subst 3868 3869 77 3897 3902
gen 3903
gen 3904
gen 3905
mp 81 3865 3906
intro 3907
* 17 2897
* 17 176
+ 69 3910
= 3909 3911
imp 72 3912
all 3913
* 5 2664
+ 59 3788
= 3915 3916
ind 72
* 17 2666
= 3919 1
= 69 1
+ 59 0
+ 69 0
= 3923 3836
refl 3922
law 3925
subst 3924 0 3788 3803 3926
= 1 3923
add0 59
law 3929
subst 3928 3922 59 3930 3926
subst 3921 3922 3916 3927 3931
= 3919 70
refl 3915
law 3934
subst 3933 2664 1 2670 3935
subst 3920 59 3916 3932 3936
mp 3917 3918 3937
* 112 2911
= 3939 1
* 17 9
* 112 410
= 3942 1
+ 68 17
* 112 18
+ 3945 112
= 3946 1
+ 71 17
+ 3809 148
+ 3949 112
= 3950 1
+ 70 17
+ 69 3952
+ 148 112
+ 3809 3954
+ 3809 1
= 3955 3956
* 112 6
= 1 3958
mulS 17 1
law 3960
refl 3910
law 3962
subst 3959 3910 3952 3961 3963
refl 3953
law 3965
subst 3957 3952 3910 3964 3966
+ 3949 1
+ 3809 3877
= 3968 3969
* 127 112
+ 3971 5
+ 3972 1
+ 3971 8
= 3973 3974
all 3975
spec 23 69 478
spec 3976 70 3977
spec 3970 17 3978
subst 3951 3953 3911 3967 3979
= 3946 1984
refl 3944
law 3982
subst 3981 68 71 478 3983
subst 3947 3948 3911 3980 3984
mulS 17 8
law 3986
subst 3943 3944 3911 3985 3987
= 3939 3276
addS 5 1
law 3990
refl 3909
law 3992
subst 3989 2897 9 3991 3993
subst 3940 3941 3911 3988 3994
intro 3995
gen 3996
mp 3914 3938 3997
gen 3998
gen 3999
mp 75 3908 4000
intro 4001
* 176 5
= 3775 4003
imp 65 4004
all 4005
= 3781 48
ind 65
= 3788 1
* 0 5
= 1 4010
spec 49 1 478
refl 48
law 4013
subst 4011 48 0 4012 4014
subst 4009 0 48 4015 3793
mp 4007 4008 4016
= 3825 1
= 3822 1
+ 64 5
* 6 17
= 1 4021
spec 62 1 478
spec 61 5 4023
refl 4003
law 4025
subst 4022 4003 4020 4024 4026
= 3822 42
refl 3820
law 4029
subst 4028 59 64 478 4030
subst 4019 4020 4003 4027 4031
subst 4018 3820 4003 4032 3828
intro 4033
gen 4034
mp 4006 4017 4035
gen 4036
mp 67 4002 4037
intro 4038
* 6 176
+ 3775 176
= 4040 4041
imp 61 4042
all 4043
* 176 0
+ 3781 0
= 4045 4046
ind 61
* 6 0
= 4049 1
+ 3788 0
= 1 4051
add0 3781
law 4053
refl 4046
law 4055
subst 4052 4046 3781 4054 4056
subst 3787 3781 4046 4057 3796
mul0 176
law 4059
subst 4050 0 4046 4058 4060
mp 4047 4048 4061
* 159 6
= 4063 1
+ 58 6
* 159 5
+ 4066 159
= 4067 1
+ 60 6
+ 69 5
+ 4070 159
= 4071 1
+ 60 5
s 4073
+ 4070 17
s 4075
= 4076 1
+ 3820 1
s 4078
+ 3822 5
s 4080
= 4081 1
+ 3820 176
+ 3822 6
= 4084 2899
refl 4083
law 4086
subst 4085 3820 3775 3831 4087
= 1 4084
addS 3820 1
law 4090
subst 4089 4083 4079 4091 4087
subst 4082 4083 4041 4088 4092
= 4076 176
+ 4070 1
+ 3836 5
= 4095 4096
+ 3809 5
+ 4098 1
+ 3956 5
= 4099 4100
all 4101
spec 29 59 478
spec 4102 1 4103
spec 4097 5 4104
refl 4074
law 4106
subst 4094 4073 4078 4105 4107
subst 4077 4079 4041 4093 4108
addS 60 5
law 4110
subst 4072 4074 4041 4109 4111
= 4067 2903
refl 4065
law 4114
subst 4113 58 60 478 4115
subst 4068 4069 4041 4112 4116
mulS 6 1
law 4118
subst 4064 4065 4041 4117 4119
intro 4120
gen 4121
mp 4044 4062 4122
gen 4123
mp 63 4039 4124
intro 4125
* 51 176
= 4127 176
imp 56 4128
all 4129
* 51 0
= 4131 0
ind 56
mul0 51
law 4134
mp 4132 4133 4135
* 51 6
= 4137 1
+ 55 51
+ 330 51
= 4140 1
+ 55 0
s 4142
+ 330 0
s 4144
= 4145 1
s 55
= 331 176
refl 4147
law 4149
subst 4148 55 1 478 4150
= 4145 176
add0 55
law 4153
refl 4143
law 4155
subst 4152 4142 55 4154 4156
subst 4146 4147 176 4151 4157
addS 55 0
law 4159
subst 4141 4143 176 4158 4160
mulS 51 1
law 4162
subst 4138 4139 176 4161 4163
intro 4164
gen 4165
mp 4130 4136 4166
mp 57 4126 4167
intro 4168
* 5 51
= 4170 1
+ 3781 1
+ 3788 5
= 4173 1
= 4173 13
refl 4172
law 4176
subst 4175 3781 0 3793 4177
subst 4174 2 1 3761 4178
mulS 1 0
law 4180
subst 4171 4172 1 4179 4181
gen 4182
mp 54 4169 4183
intro 4184
* 0 176
= 4186 0
imp 49 4187
all 4188
* 0 0
= 4190 0
ind 49
mul0 0
law 4193
mp 4191 4192 4194
* 0 6
= 4196 1
+ 48 0
+ 4010 0
= 4199 1
add0 48
law 4201
subst 4200 48 0 478 4202
mulS 0 1
law 4204
subst 4197 4198 0 4203 4205
intro 4206
gen 4207
mp 4189 4195 4208
mp 50 4185 4209
intro 4210
= 113 25
imp 4212 1980
= 128 8
= 127 5
imp 4214 4215
all 4216
spec 40 17 478
spec 4217 5 4218
spec 4213 1 4219
= 135 1
= 3015 1
spec 14 5 2659
subst 4222 13 8 4223 478
subst 4221 42 8 4224 3058
mp 36 4220 4225
intro 4226
gen 4227
gen 4228
gen 4229
mp 47 4211 4230
intro 4231
+ 17 176
= 4233 2897
imp 4234 37
imp 38 4235
all 4236
= 2666 2664
imp 4238 104
ind 38
subst 3741 2664 1 2670 478
subst 1806 2666 1 4241 2920
intro 4242
mp 4239 4240 4243
= 3010 9
inj 25 8
law 4246
+ 112 6
= 4248 1
subst 4249 2897 9 3991 478
= 1 4248
addS 17 1
law 4252
refl 4233
law 4254
subst 4251 4233 3010 4253 4255
subst 3013 4233 9 4250 4256
mp 4245 4247 4257
mp 36 478 4258
intro 4259
intro 4260
gen 4261
mp 4237 4244 4262
gen 4263
gen 4264
mp 41 4232 4265
intro 4266
+ 112 18
= 4268 1
+ 3866 5
= 4270 1
+ 3549 1
+ 17 112
+ 4273 1
+ 17 113
= 4274 4275
spec 3527 17 3528
spec 4276 1 4277
= 4270 13
spec 3026 5 3027
refl 19
law 4281
subst 4279 18 3549 4280 4282
subst 4271 4272 31 4278 4283
= 1 4270
+ 3866 1
+ 112 25
= 4286 4287
= 3665 3570
all 4289
spec 23 17 478
spec 4290 5 4291
spec 4288 1 4292
subst 4285 19 20 4293 4282
subst 4269 19 31 4284 4294
gen 4295
gen 4296
gen 4297
mp 35 4267 4298
intro 4299
+ 17 13
+ 135 17
= 1 4302
spec 4290 1 4291
spec 3526 5 4304
refl 26
law 4306
subst 4303 26 4301 4305 4307
= 4268 113
refl 20
law 4310
subst 4309 8 13 2931 4311
subst 4269 4301 26 4308 4312
subst 4271 20 26 4313 4293
gen 4314
gen 4315
gen 4316
mp 30 4300 4317
intro 4318
+ 18 176
+ 17 2897
= 4320 4321
imp 21 4322
all 4323
+ 8 0
+ 5 2664
= 4325 4326
ind 21
+ 18 0
= 4329 1
= 18 25
= 1 2666
refl 2664
law 4333
subst 4332 2664 1 2670 4334
refl 8
law 4336
subst 4331 1 2664 4335 4337
add0 8
law 4339
subst 4330 8 4326 4338 4340
mp 4327 4328 4341
+ 3866 6
= 4343 1
s 19
s 4270
= 4346 1
s 20
s 4268
= 4349 1
+ 17 9
+ 112 410
= 4352 113
= 1 2911
subst 4354 2897 9 3991 2979
refl 4351
law 4356
subst 4353 9 2897 4355 4357
= 1 4352
addS 17 8
law 4360
subst 4359 4351 4348 4361 4357
subst 4350 4351 4321 4358 4362
= 4346 176
refl 4345
law 4365
subst 4364 19 20 478 4366
subst 4347 4348 4321 4363 4367
addS 18 1
law 4369
subst 4344 4345 4321 4368 4370
intro 4371
gen 4372
mp 4324 4342 4373
gen 4374
gen 4375
mp 24 4319 4376
intro 4377
+ 176 5
= 2897 4379
imp 14 4380
all 4381
= 2664 2
ind 14
+ 0 5
= 1 4385
refl 2
law 4387
subst 4386 2 1 3761 4388
subst 3739 1 2 4389 2670
mp 4383 4384 4390
= 410 1
s 13
+ 6 17
= 1 4394
spec 11 1 478
spec 10 5 4396
refl 4379
law 4398
subst 4395 4379 4393 4397 4399
= 410 176
refl 9
law 4402
subst 4401 8 13 478 4403
subst 4392 4393 4379 4400 4404
subst 2912 9 4379 4405 3991
intro 4406
gen 4407
mp 4382 4391 4408
gen 4409
mp 16 4378 4410
intro 4411
+ 6 176
s 2897
= 4413 4414
imp 10 4415
all 4416
+ 176 0
= 4418 2665
ind 10
+ 6 0
= 4421 1
subst 2861 1 2664 4335 2886
add0 176
law 4424
subst 4422 176 2665 4423 4425
mp 4419 4420 4426
+ 159 6
= 4428 1
s 7
s 2913
= 4431 1
s 9
s 410
= 4434 176
refl 4433
law 4436
subst 4435 9 2897 4355 4437
= 4431 176
refl 4430
law 4440
subst 4439 7 9 478 4441
subst 4432 4433 4414 4438 4442
addS 6 1
law 4444
subst 4429 4430 4414 4443 4445
intro 4446
gen 4447
mp 4417 4427 4448
gen 4449
mp 12 4412 4450
intro 4451
+ 0 176
= 4453 176
imp 3 4454
all 4455
+ 0 0
= 4457 0
ind 3
add0 0
law 4460
mp 4458 4459 4461
+ 0 6
= 4463 1
s 2
s 4385
= 4466 176
refl 4465
law 4468
subst 4467 2 1 478 4469
addS 0 1
law 4471
subst 4464 4465 176 4470 4472
intro 4473
gen 4474
mp 4456 4462 4475
mp 4 4452 4476"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) + n16)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n9 + n3) * (n9 + n3)) + n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (((n9 + n3) * (n9 + n3)) + n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) + n16)))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n9 + n3) * (n9 + n3)) + n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (((n9 + n3) * (n9 + n3)) + n9)) * n1))) + n11)))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ (n4 = (n5 + n6)))))))))))) :=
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
