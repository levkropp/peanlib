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
+ 52 2
v n11
s 69
* 70 4
s 71
= 68 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 51
= 12 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
v n12
= 43 86
imp 87 8
all 88
imp 89 8
v n8
+ 51 91
* 92 92
+ 93 51
s 94
v n15
* 95 96
s 97
= 43 98
imp 99 8
all 100
imp 101 8
v n16
* 2 98
+ 104 4
= 103 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 102 110
imp 111 8
+ 12 4
s 113
+ 114 2
s 52
* 116 22
s 117
= 115 118
imp 119 8
all 120
imp 121 8
* 2 118
+ 123 113
= 25 124
imp 125 8
all 126
imp 127 8
imp 128 8
imp 122 129
imp 130 8
imp 131 8
imp 112 132
imp 133 8
imp 134 8
imp 67 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
imp 90 143
all 144
imp 145 8
imp 85 146
imp 147 8
imp 148 8
imp 21 149
imp 150 8
imp 151 8
all 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 132
imp 158 8
imp 159 8
imp 67 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 48 168
all 169
imp 170 8
imp 41 171
imp 172 8
imp 173 8
imp 21 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
s 44
* 183 4
s 184
= 68 185
imp 186 8
all 187
imp 188 8
* 2 185
+ 190 51
= 12 191
imp 192 8
all 193
imp 194 8
imp 195 8
imp 189 196
imp 197 8
v n7
= 43 199
imp 200 8
all 201
imp 202 8
v n10
* 95 204
s 205
= 43 206
imp 207 8
all 208
imp 209 8
* 2 206
+ 211 4
= 69 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 132
imp 220 8
imp 221 8
imp 67 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 203 230
all 231
imp 232 8
imp 198 233
imp 234 8
imp 235 8
imp 21 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
+ 22 51
s 245
+ 246 2
s 26
* 248 4
s 249
= 247 250
imp 251 8
all 252
imp 253 8
* 2 250
+ 255 245
= 12 256
imp 257 8
all 258
imp 259 8
imp 260 8
imp 254 261
imp 262 8
= 43 183
imp 264 8
all 265
imp 266 8
imp 267 168
all 268
imp 269 8
imp 263 270
imp 271 8
imp 272 8
imp 21 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 244 281
imp 182 282
all 283
all 284
all 285
all 286
all 287
all 288"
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
v n11
s 751
* 752 5
s 753
= 665 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 112
= 17 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
v n12
= 7 768
imp 769 89
all 770
imp 771 89
+ 112 690
* 773 773
+ 774 112
s 775
v n15
* 776 777
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n16
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
s 18
+ 794 1
s 283
* 796 127
s 797
= 795 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 18
= 364 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
imp 811 89
imp 793 812
imp 813 89
imp 814 89
imp 469 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 772 823
all 824
imp 825 89
imp 767 826
imp 827 89
imp 828 89
imp 731 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 812
imp 838 89
imp 839 89
imp 469 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 750 848
all 849
imp 850 89
imp 746 851
imp 852 89
imp 853 89
imp 731 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
hyp
+ 364 127
s 863
+ 864 1
s 512
s 866
* 867 5
s 868
= 865 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 863
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
s 519
= 7 883
imp 884 89
all 885
imp 886 89
s 768
* 888 5
s 889
= 665 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
v n13
= 7 904
imp 905 89
all 906
imp 907 89
* 776 784
s 909
= 7 910
imp 911 89
all 912
imp 913 89
v n17
* 1 910
+ 916 5
= 915 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 914 922
imp 923 89
imp 924 812
imp 925 89
imp 926 89
imp 469 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 908 935
all 936
imp 937 89
imp 903 938
imp 939 89
imp 940 89
imp 731 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 812
imp 950 89
imp 951 89
imp 469 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 887 960
all 961
imp 962 89
imp 882 963
imp 964 89
imp 965 89
imp 731 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
+ 512 364
s 975
+ 976 1
s 883
* 978 5
s 979
= 977 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 975
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
s 690
= 7 994
imp 995 89
all 996
imp 997 89
s 904
* 999 5
s 1000
= 665 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
v n14
= 7 1015
imp 1016 89
all 1017
imp 1018 89
* 776 915
s 1020
= 7 1021
imp 1022 89
all 1023
imp 1024 89
v n18
* 1 1021
+ 1027 5
= 1026 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1025 1033
imp 1034 89
imp 1035 812
imp 1036 89
imp 1037 89
imp 469 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1019 1046
all 1047
imp 1048 89
imp 1014 1049
imp 1050 89
imp 1051 89
imp 731 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 812
imp 1061 89
imp 1062 89
imp 469 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 998 1071
all 1072
imp 1073 89
imp 993 1074
imp 1075 89
imp 1076 89
imp 731 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
v n9
s 1086
= 169 1087
imp 1088 89
all 1089
imp 1090 89
= 7 381
imp 1092 89
all 1093
imp 1094 89
* 1 381
+ 1096 5
= 512 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
imp 1104 325
imp 1091 1105
all 1106
all 1107
imp 1108 89
imp 993 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
s 994
* 1117 5
s 1118
= 665 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 112
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
v n10
s 1133
= 169 1134
imp 1135 89
all 1136
imp 1137 89
imp 528 325
imp 1138 1139
all 1140
all 1141
imp 1142 89
imp 1132 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 112 17
= 1086 692
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 689 1157
imp 1158 89
imp 1159 325
imp 683 1160
all 1161
all 1162
imp 1163 89
imp 679 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
all 1172
all 1173
spec 715 5 862
spec 1174 1 1175
spec 713 561 1176
spec 1151 1152 1177
+ 519 512
s 1179
+ 1180 1
= 1181 1119
imp 1182 89
all 1183
imp 1184 89
+ 1124 1179
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
= 7 1087
imp 1194 89
all 1195
imp 1196 89
s 1015
* 1198 5
s 1199
= 665 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 112
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
= 7 777
imp 1214 89
all 1215
imp 1216 89
* 776 1026
s 1218
= 7 1219
imp 1220 89
all 1221
imp 1222 89
v n19
* 1 1219
+ 1225 5
= 1224 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1223 1231
imp 1232 89
imp 1233 812
imp 1234 89
imp 1235 89
imp 469 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1217 1244
all 1245
imp 1246 89
imp 1213 1247
imp 1248 89
imp 1249 89
imp 731 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 812
imp 1259 89
imp 1260 89
imp 469 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1197 1269
all 1270
imp 1271 89
imp 1193 1272
imp 1273 89
imp 1274 89
imp 731 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
+ 690 519
s 1284
+ 1285 1
s 1087
* 1287 5
s 1288
= 1286 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 1284
= 17 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
= 7 1134
imp 1303 89
all 1304
imp 1305 89
s 777
* 1307 5
s 1308
= 665 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 112
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
= 7 784
imp 1323 89
all 1324
imp 1325 89
* 776 1224
s 1327
= 7 1328
imp 1329 89
all 1330
imp 1331 89
v n20
* 1 1328
+ 1334 5
= 1333 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1332 1340
imp 1341 89
imp 1342 812
imp 1343 89
imp 1344 89
imp 469 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1326 1353
all 1354
imp 1355 89
imp 1322 1356
imp 1357 89
imp 1358 89
imp 731 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 812
imp 1368 89
imp 1369 89
imp 469 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1306 1378
all 1379
imp 1380 89
imp 1302 1381
imp 1382 89
imp 1383 89
imp 731 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
= 112 724
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 722 1397
imp 1398 89
= 112 1186
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1185 1404
imp 1405 89
= 512 462
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 460 1411
imp 1412 89
= 512 804
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 802 1418
imp 1419 89
imp 1420 89
imp 1258 1421
imp 1422 89
imp 1423 89
imp 1413 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1197 1432
all 1433
imp 1434 89
imp 1406 1435
imp 1436 89
imp 1437 89
imp 1399 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
spec 1390 5 862
spec 1441 1 862
* 51 112
s 1446
= 216 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 0
= 127 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
= 216 883
imp 1461 89
all 1462
imp 1463 89
= 216 994
imp 1465 89
all 1466
imp 1467 89
* 51 127
s 1469
= 7 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 5
= 364 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
* 51 17
s 1484
= 7 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 5
= 112 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1483 1498
imp 1468 1499
spec 1107 0 862
spec 1500 0 1501
spec 220 512 862
mp 1464 1502 1503
mp 1460 1504 862
mp 731 862 1505
mp 993 862 862
= 1 519
imp 1508 89
= 7 690
imp 1510 89
all 1511
imp 1512 89
* 283 512
s 1514
= 169 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 17
= 519 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
* 796 512
s 1529
= 795 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 18
= 519 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1060 1544
imp 1545 89
imp 1546 89
imp 1528 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
= 7 1086
imp 1555 89
all 1556
imp 1557 89
* 283 519
s 1559
= 169 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 17
= 690 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
* 796 519
s 1574
= 795 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 18
= 690 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 89
imp 1258 1589
imp 1590 89
imp 1591 89
imp 1573 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1558 1600
spec 1601 1 862
mp 1513 1602 862
* 561 364
s 1604
= 169 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 17
= 512 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
+ 112 1086
* 1619 1619
+ 1620 112
s 1621
* 1622 1026
s 1623
= 7 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 5
= 1224 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 812
imp 1638 89
imp 1639 89
imp 469 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1217 1648
all 1649
imp 1650 89
imp 1213 1651
imp 1652 89
imp 1653 89
imp 731 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
s 561
* 1663 364
s 1664
= 795 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 18
= 512 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 1618 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
* 563 512
s 1691
= 169 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 17
= 519 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
+ 112 1133
* 1706 1706
+ 1707 112
s 1708
* 1709 1224
s 1710
= 7 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 5
= 1333 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 812
imp 1725 89
imp 1726 89
imp 469 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1326 1735
all 1736
imp 1737 89
imp 1322 1738
imp 1739 89
imp 1740 89
imp 731 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
s 563
* 1750 512
s 1751
= 795 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 18
= 519 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 89
imp 1749 1766
imp 1767 89
imp 1768 89
imp 1705 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 665 1605
imp 1778 89
all 1779
imp 1780 89
+ 1610 112
= 512 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
s 135
+ 1790 1
= 1791 1665
imp 1792 89
all 1793
imp 1794 89
+ 1670 135
= 512 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1662 1804
imp 1805 89
imp 1806 89
imp 1789 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
spec 1775 5 862
spec 1810 1 862
= 665 1134
imp 1815 89
all 1816
imp 1817 89
= 562 752
imp 1819 89
all 1820
imp 1821 89
* 561 519
s 1823
= 7 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 5
= 690 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
= 7 1605
imp 1838 89
all 1839
imp 1840 89
+ 1610 5
= 512 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1837 1849
imp 1822 1850
= 169 888
imp 1852 89
all 1853
imp 1854 89
* 168 690
s 1856
= 7 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 5
= 1086 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 528
imp 1855 1871
all 1872
spec 1873 17 862
spec 1851 5 1874
mp 1818 1875 862
mp 1528 1876 862
mp 469 862 1877
mp 1060 862 862
+ 796 1
= 1880 1134
imp 1881 89
all 1882
imp 1883 89
+ 1663 1
= 1885 752
imp 1886 89
all 1887
imp 1888 89
* 1663 519
s 1890
= 7 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 5
= 690 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
= 7 1665
imp 1905 89
all 1906
imp 1907 89
+ 1670 5
= 512 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1904 1916
imp 1889 1917
spec 1873 168 862
spec 1918 8 1919
= 665 1133
imp 1921 89
all 1922
imp 1923 89
= 562 5
imp 1925 89
all 1926
imp 1927 89
= 1885 6
imp 1929 89
all 1930
imp 1931 89
imp 1928 1932
spec 175 168 862
spec 1933 1086 1934
mp 1924 1935 862
mp 1884 1920 1936
mp 1543 1937 862
mp 811 1879 1938
intro 1939
mp 1062 1878 1940
intro 1941
mp 1065 1814 1942
intro 1943
mp 1812 1813 1944
intro 1945
intro 1946
mp 1543 862 862
intro 1948
intro 1949
mp 1545 862 1950
intro 1951
dne 1952
mp 1543 1947 1953
intro 1954
intro 1879
intro 1956
mp 1545 862 1957
intro 1958
dne 1959
mp 1060 1955 1960
intro 1961
mp 1546 862 862
intro 1963
intro 1964
mp 1548 862 1965
intro 1966
dne 1967
mp 1546 1962 1968
intro 1969
mp 1528 862 862
intro 1971
intro 1972
mp 1548 862 1973
intro 1974
dne 1975
mp 1528 1970 1976
intro 1977
mp 1549 1978 862
mp 1777 862 1979
intro 1980
gen 1981
mp 1551 862 1982
intro 1983
dne 1984
mp 1690 862 1985
intro 1986
gen 1987
mp 1554 1603 1988
intro 1989
dne 1990
intro 1991
= 8 690
imp 1993 89
all 1994
imp 1995 89
spec 210 1 862
spec 209 519 1997
spec 252 1 862
spec 251 519 1999
mp 998 2000 862
mp 1996 1998 2001
mp 1509 2002 862
mp 1513 1992 2003
mp 1071 862 2004
intro 2005
= 169 384
imp 2007 89
all 2008
imp 2009 89
* 1 384
+ 2011 17
= 512 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
* 796 364
s 2020
= 795 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 18
= 512 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 1258 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
= 1 5
refl 1
law 2048
subst 2047 1 519 862 2049
+ 994 1
* 1087 112
s 2052
= 2051 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 690
= 127 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
+ 112 1015
* 2067 2067
+ 2068 112
s 2069
* 2070 784
s 2071
= 7 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 5
= 915 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 812
imp 2086 89
imp 2087 89
imp 469 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 908 2096
all 2097
imp 2098 89
imp 903 2099
imp 2100 89
imp 2101 89
imp 731 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
+ 690 5
s 2111
+ 2112 1
* 1287 112
s 2114
= 2113 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 2111
= 127 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
imp 2128 89
imp 2110 2129
imp 2130 89
imp 2131 89
imp 2066 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
* 1134 127
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 17
= 364 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
+ 112 777
* 2153 2153
+ 2154 112
s 2155
* 2156 915
s 2157
= 7 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 5
= 1026 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 812
imp 2172 89
imp 2173 89
imp 469 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 1019 2182
all 2183
imp 2184 89
imp 1014 2185
imp 2186 89
imp 2187 89
imp 731 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
s 1134
* 2197 127
s 2198
= 795 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 18
= 364 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2196 2213
imp 2214 89
imp 2215 89
imp 2152 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
spec 2222 512 862
+ 883 1
* 994 17
s 2225
= 2224 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 519
= 112 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
= 2051 754
imp 2240 89
all 2241
imp 2242 89
+ 759 690
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
+ 112 904
* 2252 2252
+ 2253 112
s 2254
* 2255 777
s 2256
= 7 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 5
= 784 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
imp 2270 812
imp 2271 89
imp 2272 89
imp 469 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 772 2281
all 2282
imp 2283 89
imp 2251 2284
imp 2285 89
imp 2286 89
imp 731 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
* 1117 17
s 2296
= 1181 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 1179
= 112 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
imp 2310 89
imp 2295 2311
imp 2312 89
imp 2313 89
imp 2239 2314
imp 2315 89
spec 2135 364 862
* 994 127
s 2318
= 2224 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 519
= 364 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 2051 994
imp 2333 89
all 2334
imp 2335 89
+ 1087 1
= 2337 1087
imp 2338 89
all 2339
imp 2340 89
* 1087 364
s 2342
= 7 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 5
= 512 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
= 7 2053
imp 2357 89
all 2358
imp 2359 89
+ 2058 5
= 127 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2356 2368
imp 2341 2369
= 364 643
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 641 2375
imp 2376 89
imp 528 2377
imp 1138 2378
all 2379
spec 2380 519 862
spec 2370 512 2381
spec 92 883 862
mp 2336 2382 2383
mp 2332 2384 862
mp 2239 862 2385
mp 2295 862 862
mp 2310 2387 862
intro 2388
mp 2313 2386 2389
intro 2390
mp 2316 2317 2391
intro 2392
mp 2137 2223 2393
intro 2394
subst 2046 519 1 2050 2395
mp 1071 862 2396
intro 2397
mp 1509 2006 2398
intro 2399
dne 2400
intro 2401
gen 2402
mp 1073 1507 2403
intro 2404
mp 1076 1506 2405
intro 2406
mp 1079 1445 2407
intro 2408
mp 1443 1444 2409
intro 2410
intro 2411
mp 1108 862 862
intro 2413
intro 2414
mp 1110 862 2415
intro 2416
dne 2417
mp 1108 2412 2418
intro 2419
intro 1507
intro 2421
mp 1110 862 2422
intro 2423
dne 2424
mp 993 2420 2425
intro 2426
mp 1111 2427 862
mp 1392 862 2428
intro 2429
gen 2430
mp 1113 862 2431
intro 2432
dne 2433
mp 1283 862 2434
intro 2435
gen 2436
mp 1116 1178 2437
intro 2438
dne 2439
intro 2440
mp 850 862 862
intro 2442
intro 2443
mp 852 862 2444
intro 2445
dne 2446
mp 850 2441 2447
intro 2448
mp 746 862 862
intro 2450
intro 2451
mp 852 862 2452
intro 2453
dne 2454
mp 746 2449 2455
intro 2456
mp 853 862 862
intro 2458
intro 2459
mp 855 862 2460
intro 2461
dne 2462
mp 853 2457 2463
intro 2464
mp 731 862 862
intro 2466
intro 2467
mp 855 862 2468
intro 2469
dne 2470
mp 731 2465 2471
intro 2472
mp 856 2473 862
mp 1085 862 2474
intro 2475
gen 2476
mp 858 862 2477
intro 2478
dne 2479
mp 974 862 2480
intro 2481
gen 2482
mp 861 862 2483
intro 2484
dne 2485
intro 2486
intro 2487
gen 2488
gen 2489
gen 2490
gen 2491
gen 2492
gen 2493
intro 2494
imp 363 268
imp 229 2496
all 2497
+ 364 17
+ 2499 1
= 2500 5
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
imp 2507 89
imp 229 2508
imp 2509 89
imp 2510 89
all 2511
+ 512 112
+ 2513 1
= 2514 5
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 271 2519
imp 2520 89
imp 2521 89
imp 229 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
spec 281 113 862
spec 2527 5 2528
= 169 519
imp 2530 89
all 2531
imp 2532 89
imp 1870 325
imp 2533 2534
all 2535
all 2536
imp 2537 89
imp 746 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 699 650
imp 683 2547
all 2548
all 2549
imp 2550 89
all 2551
+ 364 1
= 2553 5
imp 2554 89
all 2555
imp 2556 89
= 8 364
imp 2558 89
all 2559
imp 2560 89
imp 2561 268
imp 229 2562
all 2563
+ 512 1
= 2565 5
imp 2566 89
all 2567
imp 2568 89
imp 1870 650
imp 2533 2570
all 2571
all 2572
imp 2573 89
all 2574
imp 2575 89
imp 2569 2576
imp 2564 2577
imp 229 2578
+ 519 1
= 2580 5
imp 2581 89
all 2582
imp 2583 89
* 168 1086
s 2585
= 7 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 5
= 1133 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2599 650
imp 511 2600
all 2601
all 2602
imp 2603 89
all 2604
imp 2605 89
imp 2584 2606
imp 271 2607
imp 229 2608
all 2609
+ 690 1
= 2611 5
imp 2612 89
all 2613
imp 2614 89
= 751 521
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 518 2620
imp 2621 89
imp 2622 650
imp 511 2623
all 2624
all 2625
imp 2626 89
all 2627
imp 2628 89
imp 2615 2629
imp 271 2630
imp 229 2631
all 2632
all 2633
spec 663 127 862
spec 2634 112 2635
spec 2610 17 2636
spec 2579 1 2637
mp 229 2638 862
mp 2498 2639 862
= 2553 2499
imp 2641 89
all 2642
imp 2643 89
= 2565 2513
imp 2645 89
all 2646
imp 2647 89
imp 2518 2569
imp 2648 2649
= 2580 17
imp 2651 89
all 2652
imp 2653 89
imp 108 2584
imp 2654 2655
all 2656
+ 127 5
spec 125 127 862
spec 2657 2658 2659
spec 2650 1 2660
= 2658 2658
spec 2642 5 862
refl 2658
law 2664
mp 2662 2663 2665
intro 2666
mp 2644 2661 2667
mp 2504 2668 862
mp 2557 2640 2669
+ 563 1
* 866 5
s 2672
= 2671 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 364
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
= 169 690
imp 2687 89
all 2688
imp 2689 89
imp 2599 325
imp 2690 2691
all 2692
all 2693
imp 2694 89
imp 2686 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
* 563 112
s 2704
= 562 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 127
= 5 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
= 127 1097
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 1095 2723
imp 2724 89
= 112 1097
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 1095 2730
imp 2731 89
imp 2725 2732
imp 2533 2733
all 2734
all 2735
imp 2736 89
imp 2718 2737
imp 2738 89
imp 2739 89
all 2740
imp 2561 416
imp 229 2742
all 2743
= 8 512
imp 2745 89
all 2746
imp 2747 89
imp 2748 497
imp 229 2749
all 2750
* 866 127
s 2752
= 169 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 17
= 5 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
= 364 521
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 518 2771
imp 2772 89
imp 2773 535
imp 2690 2774
all 2775
all 2776
imp 2777 89
imp 2766 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 264 2783
imp 2751 2784
imp 493 2785
imp 264 368
imp 229 2787
all 2788
= 5 2012
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2010 2794
imp 2795 89
= 512 692
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 689 2801
imp 2802 89
= 112 692
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 689 2808
imp 2809 89
imp 2803 2810
imp 511 2811
all 2812
all 2813
imp 2814 89
imp 2796 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 363 2820
imp 2789 2821
imp 359 2822
all 2823
spec 551 1 862
spec 550 5 2825
spec 2824 112 2826
spec 2786 17 2827
mp 225 2828 862
mp 2744 2829 862
= 2514 17
imp 2831 89
all 2832
imp 2833 89
= 113 2513
imp 2835 89
all 2836
imp 2837 89
+ 519 127
= 128 2839
imp 2840 89
all 2841
imp 2842 89
+ 2839 1
= 2844 5
imp 2845 89
all 2846
imp 2847 89
imp 2848 635
imp 2843 2849
= 2553 17
imp 2851 89
all 2852
imp 2853 89
imp 108 2557
imp 2854 2855
all 2856
spec 125 17 862
spec 2857 2499 2858
spec 2850 5 2859
+ 17 364
= 2861 2499
spec 2836 364 862
+ 1 112
= 113 2864
spec 15 17 862
spec 2865 364 2866
mp 2862 2863 2867
intro 2868
mp 2838 2860 2869
mp 2834 2870 862
mp 117 2830 2871
+ 866 1
* 883 5
s 2874
= 2873 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 512
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
= 169 1086
imp 2889 89
all 2890
imp 2891 89
* 168 1133
s 2893
= 7 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 5
= 751 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 325
imp 2892 2908
all 2909
all 2910
imp 2911 89
imp 2888 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
spec 2918 1 862
imp 1870 2732
imp 2533 2922
all 2923
all 2924
imp 2925 89
imp 2718 2926
imp 2927 89
spec 2698 17 862
mp 2718 862 862
= 665 690
imp 2931 89
all 2932
imp 2933 89
= 7 1515
imp 2935 89
all 2936
imp 2937 89
+ 1520 5
= 364 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
= 127 2939
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2938 2951
imp 2952 89
imp 2946 2953
imp 2934 2954
= 364 692
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 689 2960
imp 2961 89
imp 2803 2962
imp 2892 2963
all 2964
spec 2965 5 862
spec 2955 1 2966
mp 2533 2967 862
* 283 1086
s 2969
= 7 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 5
= 1133 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 2946
imp 2934 2984
imp 2907 2803
imp 2892 2986
all 2987
spec 2988 5 862
spec 2985 1 2989
mp 2533 2990 862
mp 1870 2991 862
mp 2725 2968 2992
intro 2993
intro 2994
gen 2995
gen 2996
mp 2925 2930 2997
intro 2998
mp 2928 2929 2999
intro 3000
mp 2700 2921 3001
intro 3002
intro 3003
mp 2736 862 862
intro 3005
intro 3006
mp 2738 862 3007
intro 3008
dne 3009
mp 2736 3004 3010
intro 3011
intro 2930
intro 3013
mp 2738 862 3014
intro 3015
dne 3016
mp 2718 3012 3017
intro 3018
mp 2739 3019 862
mp 2920 862 3020
intro 3021
gen 3022
mp 2741 2872 3023
intro 3024
dne 3025
mp 2703 862 3026
intro 3027
gen 3028
mp 2552 2670 3029
intro 3030
dne 3031
intro 3032
mp 2504 862 862
intro 3034
intro 3035
mp 2506 862 3036
intro 3037
dne 3038
mp 2504 3033 3039
intro 3040
mp 2498 862 862
intro 3042
intro 3043
mp 2506 862 3044
intro 3045
dne 3046
mp 2498 3041 3047
intro 3048
mp 2507 862 862
intro 3050
intro 3051
mp 2509 862 3052
intro 3053
dne 3054
mp 2507 3049 3055
intro 3056
mp 229 862 862
intro 3058
intro 3059
mp 2509 862 3060
intro 3061
dne 3062
mp 229 3057 3063
intro 3064
mp 2510 3065 862
mp 2546 862 3066
intro 3067
gen 3068
mp 2512 2529 3069
intro 3070
dne 3071
gen 3072
gen 3073
gen 3074
gen 3075
mp 716 2495 3076
intro 3077
= 169 127
imp 3079 89
all 3080
imp 3081 89
imp 699 2732
imp 3082 3083
all 3084
all 3085
imp 3086 89
all 3087
imp 3088 89
imp 264 3089
all 3090
= 25 17
imp 3092 89
all 3093
imp 3094 89
spec 3090 5 862
spec 92 5 862
mp 3095 3096 3097
intro 3098
= 169 561
imp 3100 89
all 3101
imp 3102 89
imp 3103 3083
all 3104
all 3105
imp 3106 89
all 3107
imp 3108 89
imp 423 3109
imp 3090 3110
all 3111
= 2 17
imp 3113 89
all 3114
imp 3115 89
= 169 0
imp 3117 89
all 3118
imp 3119 89
imp 3120 651
all 3121
all 3122
imp 3123 89
all 3124
imp 3125 89
imp 3116 3126
ind 3090
= 0 318
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 307 3133
imp 3134 89
imp 1104 3135
imp 3120 3136
all 3137
all 3138
spec 3124 0 862
= 169 17
imp 3141 89
all 3142
imp 3143 89
spec 181 5 862
= 665 0
imp 3146 89
all 3147
imp 3148 89
= 665 5
imp 3150 89
all 3151
imp 3152 89
imp 97 3153
imp 3149 3154
= 562 17
imp 3156 89
all 3157
imp 3158 89
imp 108 1928
imp 3159 3160
all 3161
spec 125 6 862
spec 3162 0 3163
spec 3155 5 3164
mp 3120 3165 862
spec 97 5 862
mp 3116 3166 3167
mp 3144 3145 3168
intro 3169
dne 3170
intro 3171
intro 3172
gen 3173
gen 3174
mp 3139 3140 3175
intro 3176
intro 3177
mp 3127 3128 3178
mp 264 862 862
= 169 563
imp 3181 89
all 3182
imp 3183 89
imp 1870 535
imp 3184 3185
all 3186
all 3187
imp 3188 89
all 3189
imp 3190 89
= 519 2939
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 2938 3196
imp 3197 89
imp 3198 89
all 3199
imp 699 89
all 3201
imp 3202 89
= 1086 318
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 307 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
all 3213
spec 335 364 862
spec 3214 127 3215
spec 3203 5 3216
= 169 866
imp 3218 89
all 3219
imp 3220 89
imp 2599 2810
imp 3221 3222
all 3223
all 3224
imp 3225 89
all 3226
imp 3227 89
= 5 1611
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1609 3233
imp 3234 89
imp 2962 2810
imp 683 3236
all 3237
all 3238
imp 3239 89
imp 3235 3240
imp 3241 89
imp 3242 89
all 3243
= 216 364
imp 3245 89
all 3246
imp 3247 89
= 59 512
imp 3249 89
all 3250
imp 3251 89
imp 2561 3252
imp 229 3253
all 3254
= 5 1698
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 1696 3260
imp 3261 89
= 512 1863
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 1861 3267
imp 3268 89
= 112 1863
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 1861 3274
imp 3275 89
imp 3269 3276
imp 2533 3277
all 3278
all 3279
imp 3280 89
imp 3262 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2561 3286
imp 3255 3287
imp 3248 3288
= 216 512
imp 3290 89
all 3291
imp 3292 89
= 59 519
imp 3294 89
all 3295
imp 3296 89
imp 264 3297
imp 229 3298
all 3299
= 5 1566
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 1564 3305
imp 3306 89
= 519 2592
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 2590 3312
imp 3313 89
= 112 2592
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 2590 3319
imp 3320 89
imp 3314 3321
imp 511 3322
all 3323
all 3324
imp 3325 89
imp 3307 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 2748 3331
imp 3300 3332
imp 3293 3333
all 3334
= 690 521
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 518 3340
imp 3341 89
imp 3342 535
imp 511 3343
all 3344
all 3345
imp 3346 89
imp 507 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 264 3352
imp 500 3353
imp 493 3354
all 3355
all 3356
spec 551 5 862
spec 3357 112 3358
spec 3335 17 3359
spec 3289 1 3360
mp 359 3361 862
= 8 519
imp 3363 89
all 3364
imp 3365 89
imp 3366 3252
imp 229 3367
spec 3368 1 862
mp 229 3369 862
= 128 512
imp 3371 89
all 3372
imp 3373 89
= 25 364
imp 3375 89
all 3376
imp 3377 89
imp 2557 108
imp 3378 3379
spec 125 1 862
spec 124 112 3381
spec 3380 364 3382
mp 363 3383 862
mp 3374 3384 862
mp 2748 3370 3385
intro 3386
intro 3387
gen 3388
mp 371 3362 3389
= 2580 127
imp 3391 89
all 3392
imp 3393 89
= 25 690
imp 3395 89
all 3396
imp 3397 89
imp 2615 108
imp 3398 3399
spec 124 512 3381
spec 3400 112 3401
imp 1837 1996
= 8 1086
imp 3404 89
all 3405
imp 3406 89
imp 1870 3407
all 3408
= 1133 318
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 307 3414
imp 3415 89
= 8 1133
imp 3417 89
all 3418
imp 3419 89
imp 3416 3420
all 3421
all 3422
spec 556 512 862
spec 3423 364 3424
spec 3409 17 3425
spec 3403 1 3426
mp 3198 3427 862
mp 3366 3402 3428
mp 3394 3429 862
mp 363 3390 3430
= 169 883
imp 3432 89
all 3433
imp 3434 89
imp 2907 3276
imp 3435 3436
all 3437
all 3438
imp 3439 89
all 3440
imp 3441 89
spec 3440 1 862
= 5 364
imp 3444 89
= 665 519
imp 3446 89
all 3447
imp 3448 89
* 283 690
s 3450
= 7 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 5
= 512 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
= 127 3457
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3455 3469
imp 3470 89
imp 3464 3471
imp 3449 3472
= 364 2592
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 2590 3478
imp 3479 89
imp 3314 3480
imp 2690 3481
all 3482
spec 3483 5 862
spec 3473 1 3484
mp 683 3485 862
* 283 1133
s 3487
= 7 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 5
= 751 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 3464
imp 3449 3502
* 168 751
s 3504
= 7 3505
imp 3506 89
all 3507
imp 3508 89
* 1 3505
+ 3510 5
= 768 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 3314
imp 2690 3519
all 3520
spec 3521 5 862
spec 3503 1 3522
mp 683 3523 862
mp 2599 3524 862
mp 2962 3486 3525
intro 3526
= 25 512
imp 3528 89
all 3529
imp 3530 89
= 17 1
imp 3532 89
imp 3533 3153
imp 121 3534
spec 210 5 862
spec 3535 364 3536
= 665 6
imp 3538 89
all 3539
imp 3540 89
imp 3541 121
spec 252 5 862
spec 3542 364 3543
mp 3221 3544 862
mp 3531 3537 3545
mp 3445 3546 862
mp 683 3527 3547
mp 2810 862 3548
intro 3549
* 6 690
s 3551
= 169 3552
imp 3553 89
all 3554
imp 3555 89
* 1 3552
+ 3557 17
= 127 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3556 3563
imp 3564 89
= 1 17
refl 5
law 3567
subst 3566 5 364 862 3568
* 866 1086
s 3570
= 7 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 5
= 1133 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
* 883 690
s 3585
= 7 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 5
= 127 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
= 562 3571
imp 3600 89
all 3601
imp 3602 89
+ 3576 127
= 1133 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
* 883 1133
s 3612
= 2671 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 364
= 751 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
= 7 3613
imp 3627 89
all 3628
imp 3629 89
+ 3618 5
= 751 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
= 127 1
imp 3638 3639
imp 3626 3640
* 994 751
s 3642
= 169 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 17
= 768 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 7 3643
imp 3657 89
all 3658
imp 3659 89
+ 3648 5
= 768 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 104
imp 3656 3669
all 3670
* 283 768
s 3672
= 169 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 17
= 904 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
= 7 3673
imp 3687 89
all 3688
imp 3689 89
+ 3678 5
= 904 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 104
imp 3686 3699
all 3700
all 3701
= 1015 462
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 460 3707
imp 3708 89
= 1015 617
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 616 3714
imp 3715 89
imp 3716 104
imp 3709 3717
all 3718
all 3719
all 3720
spec 630 1086 862
spec 3721 690 3722
spec 3702 364 3723
spec 3671 112 3724
spec 3641 1 3725
mp 3611 3726 862
mp 3584 3727 862
subst 3599 112 1 3728 862
intro 3729
* 6 1133
s 3731
= 169 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 17
= 751 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
= 1 512
refl 364
law 3747
subst 3746 364 5 3569 3748
subst 3745 5 364 3749 862
mp 3584 3730 3750
subst 3565 364 5 3569 3751
mp 2810 862 3752
intro 3753
mp 3445 3550 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
gen 3760
mp 3225 3443 3761
intro 3762
intro 3763
mp 3239 862 862
intro 3765
intro 3766
mp 3241 862 3767
intro 3768
dne 3769
mp 3239 3764 3770
intro 3771
mp 3235 862 862
intro 3773
intro 3774
mp 3241 862 3775
intro 3776
dne 3777
mp 3235 3772 3778
intro 3779
mp 3242 3780 862
mp 3442 862 3781
intro 3782
gen 3783
mp 3244 3431 3784
intro 3785
dne 3786
mp 3228 862 3787
intro 3788
gen 3789
mp 3200 3217 3790
intro 3791
dne 3792
mp 3191 862 3793
intro 3794
gen 3795
mp 3088 3180 3796
intro 3797
dne 3798
intro 3799
= 25 168
imp 3801 89
all 3802
imp 3803 89
imp 186 108
imp 3804 3805
spec 124 193 3381
spec 3806 17 3807
spec 102 1 862
mp 102 3808 3809
mp 423 3810 862
mp 264 3800 3811
intro 3812
intro 3813
gen 3814
mp 3112 3179 3815
mp 3091 3099 3816
intro 3817
intro 3818
intro 3819
gen 3820
gen 3821
gen 3822
gen 3823
mp 664 3078 3824
intro 3825
+ 470 5
= 3827 364
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 616 3832
imp 3833 89
+ 470 17
= 3835 364
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 460 3840
imp 3841 89
* 1605 1
+ 3843 112
= 3844 512
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 1781 3849
imp 3850 89
+ 3843 5
= 3852 512
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 1841 3857
imp 3858 89
imp 3859 3532
imp 3851 3860
* 1692 1
+ 3862 17
= 3863 519
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 1696 3868
imp 3869 89
= 7 1692
imp 3871 89
all 3872
imp 3873 89
+ 3862 5
= 3875 519
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
imp 3882 104
imp 3870 3883
all 3884
= 587 690
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 586 3890
imp 3891 89
= 289 690
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 287 3897
imp 3898 89
imp 3899 104
imp 3892 3900
all 3901
all 3902
spec 606 127 862
spec 3903 302 3904
spec 3885 5 3905
spec 3861 1 3906
imp 1849 3859
* 514 1
+ 3909 5
= 3910 519
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 518 3915
imp 3916 89
imp 528 3917
all 3918
= 690 318
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 307 3924
imp 3925 89
= 309 690
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 307 3931
imp 3932 89
imp 3926 3933
all 3934
all 3935
spec 611 127 862
spec 3936 112 3937
spec 3919 17 3938
spec 3908 5 3939
mp 469 3940 862
mp 3842 3907 3941
spec 3908 1 3939
mp 624 3943 862
mp 3834 3942 3944
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
gen 3951
mp 631 3826 3952
intro 3953
mp 307 862 862
intro 3955
intro 3956
mp 324 862 3957
intro 3958
dne 3959
mp 307 862 3960
mp 322 862 862
intro 3962
intro 3963
mp 324 862 3964
intro 3965
dne 3966
spec 3837 1 862
* 428 5
+ 3969 17
= 3970 1
= 1 364
refl 127
law 3973
subst 3972 127 318 862 3974
= 3970 42
= 470 461
spec 66 303 862
spec 3977 1 3978
refl 309
law 3980
subst 3976 308 317 3979 3981
subst 3971 318 127 3975 3982
mp 310 3968 3983
intro 3984
mp 3839 862 3985
intro 3986
gen 3987
mp 321 3967 3988
intro 3989
dne 3990
mp 313 3961 3991
intro 3992
intro 3993
gen 3994
gen 3995
gen 3996
gen 3997
mp 612 3954 3998
intro 3999
imp 573 89
all 4001
= 112 17
+ 568 17
= 569 4004
+ 1 127
= 4006 2864
= 127 112
imp 4007 4008
+ 1 364
= 4010 13
= 364 5
imp 4011 4012
all 4013
spec 46 112 862
spec 4014 17 4015
spec 4009 568 4016
* 563 17
+ 4018 127
= 4019 1
= 512 1
* 563 1
+ 4022 112
+ 4018 112
= 4023 4024
imp 264 3532
imp 121 4026
spec 214 5 862
spec 4027 1 4028
= 665 563
imp 4030 89
all 4031
imp 4032 89
= 562 866
imp 4034 89
all 4035
imp 4036 89
+ 732 112
= 4038 512
+ 4022 127
= 4040 512
imp 4041 204
imp 4039 4042
imp 4037 4043
= 2671 883
imp 4045 89
all 4046
imp 4047 89
+ 2672 127
= 4049 519
* 866 1
+ 4051 364
= 4052 519
imp 4053 204
imp 4050 4054
imp 4048 4055
all 4056
= 2873 994
imp 4058 89
all 4059
imp 4060 89
+ 2874 364
= 4062 690
* 883 1
+ 4064 17
= 4065 690
imp 4066 204
imp 4063 4067
imp 4061 4068
all 4069
all 4070
= 562 1087
imp 4072 89
all 4073
imp 4074 89
* 994 5
+ 4076 112
= 4077 1086
* 994 1
+ 4079 17
= 4080 1086
imp 4081 204
imp 4078 4082
imp 4075 4083
all 4084
all 4085
all 4086
= 569 1133
= 572 1133
imp 4089 204
imp 4088 4090
imp 567 4091
all 4092
all 4093
all 4094
all 4095
spec 581 364 862
spec 4096 127 4097
spec 4087 17 4098
spec 4071 112 4099
spec 4057 1 4100
spec 4044 5 4101
mp 4033 4102 862
mp 573 4103 862
mp 570 4104 862
mp 108 4029 4105
= 2671 866
imp 4107 89
all 4108
imp 4109 89
= 4019 512
= 4023 512
imp 4112 264
imp 4111 4113
imp 4110 4114
= 2873 883
imp 4116 89
all 4117
imp 4118 89
+ 2672 364
= 4120 519
+ 4051 127
= 4122 519
imp 4123 204
imp 4121 4124
imp 4119 4125
all 4126
= 2224 994
imp 4128 89
all 4129
imp 4130 89
+ 2874 512
= 4132 690
imp 4133 4067
imp 4131 4134
all 4135
all 4136
spec 4087 112 4098
spec 4137 17 4138
spec 4127 5 4139
spec 4115 1 4140
mp 567 4141 862
mp 570 4142 862
mp 573 4143 862
mp 204 4106 4144
subst 3566 5 1 4145 3568
subst 2047 1 5 4146 2049
refl 4004
law 4148
subst 4025 5 1 4147 4149
= 1 4038
refl 572
law 4152
subst 4151 572 364 862 4153
subst 4021 572 4004 4150 4154
subst 4020 364 4004 4155 862
mp 4005 4017 4156
mp 4003 862 4157
intro 4158
gen 4159
mp 4002 862 4160
intro 4161
dne 4162
mp 37 862 4163
intro 4164
gen 4165
mp 590 862 4166
intro 4167
dne 4168
intro 4169
mp 598 862 862
intro 4171
intro 4172
mp 600 862 4173
intro 4174
dne 4175
mp 598 4170 4176
intro 4177
mp 287 862 862
intro 4179
intro 4180
mp 600 862 4181
intro 4182
dne 4183
mp 287 4178 4184
intro 4185
mp 601 4186 862
intro 4187
mp 591 862 862
intro 4189
intro 4190
mp 593 862 4191
intro 4192
dne 4193
mp 591 4188 4194
intro 4195
mp 586 862 862
intro 4197
intro 4198
mp 593 862 4199
intro 4200
dne 4201
mp 586 4196 4202
intro 4203
mp 594 4204 862
intro 4205
intro 4206
gen 4207
gen 4208
gen 4209
gen 4210
mp 607 4000 4211
intro 4212
s 4019
+ 4214 1
= 4215 4019
imp 4216 89
all 4217
imp 4218 89
spec 181 569 862
+ 4038 1
= 4221 4019
imp 4222 89
all 4223
imp 4224 89
= 4215 4038
imp 4226 89
all 4227
imp 4228 89
* 866 112
+ 4230 364
s 4231
+ 4232 1
* 866 17
+ 4234 127
= 4233 4235
imp 4236 89
all 4237
imp 4238 89
+ 4235 1
= 4240 5
imp 4241 89
all 4242
imp 4243 89
= 4233 5
imp 4245 89
all 4246
imp 4247 89
imp 4244 4248
imp 4239 4249
* 883 127
+ 4251 512
s 4252
+ 4253 1
= 4254 17
imp 4255 89
all 4256
imp 4257 89
= 4254 5
imp 4259 89
all 4260
imp 4261 89
imp 108 4262
imp 4258 4263
all 4264
s 569
spec 125 4266 862
spec 4265 572 4267
spec 4250 569 4268
+ 4018 563
+ 4270 1
= 4271 4038
imp 4272 89
all 4273
imp 4274 89
= 4215 4270
imp 4276 89
all 4277
imp 4278 89
+ 4230 866
= 4233 4280
imp 4281 89
all 4282
imp 4283 89
+ 4280 1
= 4285 5
imp 4286 89
all 4287
imp 4288 89
imp 4289 4248
imp 4284 4290
+ 568 561
spec 4265 4292 4267
spec 4291 572 4293
+ 4018 561
+ 4295 1
= 4296 4270
imp 4297 89
all 4298
imp 4299 89
= 4215 4295
imp 4301 89
all 4302
imp 4303 89
+ 4230 563
= 4233 4305
imp 4306 89
all 4307
imp 4308 89
+ 4305 1
= 4310 5
imp 4311 89
all 4312
imp 4313 89
imp 4314 4248
imp 4309 4315
+ 568 283
spec 4265 4317 4267
spec 4316 4292 4318
= 4266 4317
= 4214 1
imp 4321 4248
spec 110 4266 862
spec 4322 4317 4323
= 1 4295
addS 568 112
law 4326
refl 4317
law 4328
subst 4325 4317 4266 4327 4329
mp 4320 4324 4330
mp 4304 4319 4331
+ 4018 1
= 4333 4018
imp 4334 89
all 4335
imp 4336 89
+ 4230 1
= 4338 4230
imp 4339 89
all 4340
imp 4341 89
= 2671 5
imp 4343 89
all 4344
imp 4345 89
+ 4230 5
= 4310 4347
imp 4348 89
all 4349
imp 4350 89
imp 4346 4351
imp 4342 4352
+ 4251 1
= 4354 4251
imp 4355 89
all 4356
imp 4357 89
+ 4251 17
+ 4359 1
+ 4251 5
= 4360 4361
imp 4362 89
all 4363
imp 4364 89
imp 108 4365
imp 4358 4366
all 4367
* 994 364
+ 4369 1
= 4370 112
imp 4371 89
all 4372
imp 4373 89
+ 4369 17
+ 4375 1
= 4376 135
imp 4377 89
all 4378
imp 4379 89
imp 108 4380
imp 4374 4381
all 4382
all 4383
spec 144 568 862
spec 4384 568 4385
spec 4368 283 4386
spec 4353 561 4387
spec 92 568 862
mp 4337 4388 4389
mp 567 4390 862
mp 4300 4332 4391
mp 4279 4294 4392
+ 732 1
= 4394 4038
imp 4395 89
all 4396
imp 4397 89
= 4271 732
imp 4399 89
all 4400
imp 4401 89
= 4285 4234
imp 4403 89
all 4404
imp 4405 89
+ 4234 1
= 4407 5
imp 4408 89
all 4409
imp 4410 89
imp 4411 4289
imp 4406 4412
+ 4251 883
+ 4414 1
= 4415 17
imp 4416 89
all 4417
imp 4418 89
= 4415 5
imp 4420 89
all 4421
imp 4422 89
imp 108 4423
imp 4419 4424
all 4425
spec 125 4292 862
spec 4426 571 4427
spec 4413 572 4428
* 563 168
+ 4430 1
= 4431 732
imp 4432 89
all 4433
imp 4434 89
= 4271 4430
imp 4436 89
all 4437
imp 4438 89
* 866 283
= 4285 4440
imp 4441 89
all 4442
imp 4443 89
+ 4440 1
= 4445 5
imp 4446 89
all 4447
imp 4448 89
imp 4449 4289
imp 4444 4450
* 561 6
spec 4426 4452 4427
spec 4451 571 4453
= 4292 4452
= 4270 1
imp 4456 4289
spec 110 4292 862
spec 4457 4452 4458
= 1 4430
mulS 561 5
law 4461
refl 4452
law 4463
subst 4460 4452 4292 4462 4464
mp 4455 4459 4465
mp 4439 4454 4466
= 2671 563
imp 4468 89
all 4469
imp 4470 89
= 2873 866
imp 4472 89
all 4473
imp 4474 89
= 4445 2672
imp 4476 89
all 4477
imp 4478 89
imp 3153 4479
imp 4475 4480
= 2224 883
imp 4482 89
all 4483
imp 4484 89
* 883 17
+ 4486 1
= 4487 2874
imp 4488 89
all 4489
imp 4490 89
imp 108 4491
imp 4485 4492
all 4493
= 2051 112
imp 4495 89
all 4496
imp 4497 89
+ 2225 1
= 4499 148
imp 4500 89
all 4501
imp 4502 89
imp 108 4503
imp 4498 4504
all 4505
all 4506
spec 157 561 862
spec 4507 561 4508
spec 4494 6 4509
spec 4481 1 4510
spec 92 561 862
mp 4471 4511 4512
mp 186 4513 862
mp 4435 4467 4514
mp 4402 4429 4515
= 572 572
spec 4396 17 862
mp 4517 4518 4153
intro 4519
mp 4398 4516 4520
mp 4275 4393 4521
mp 4229 4269 4522
= 572 569
= 4038 1
imp 4525 4244
spec 110 572 862
spec 4526 569 4527
= 1 4019
refl 569
law 4530
subst 4529 569 364 862 4531
subst 4525 364 569 4532 862
mp 4524 4528 4533
mp 4225 4523 4534
mp 4219 4220 4535
intro 4536
imp 204 89
spec 559 1 862
spec 558 5 4539
mp 4538 4540 862
mp 186 4537 4541
intro 4542
dne 4543
intro 4544
intro 4545
intro 4546
gen 4547
gen 4548
gen 4549
gen 4550
gen 4551
gen 4552
mp 582 4213 4553
intro 4554
imp 2047 89
spec 209 5 1997
imp 272 264
spec 206 5 862
spec 4558 1 4559
mp 200 4560 862
mp 204 4557 4561
imp 3532 121
spec 110 5 862
spec 4563 1 4564
subst 2047 1 5 862 2049
mp 104 4565 4566
mp 108 862 4567
intro 4568
mp 4556 4562 4569
intro 4570
gen 4571
gen 4572
mp 560 4555 4573
intro 4574
+ 5 317
= 4576 127
spec 3376 317 862
* 5 428
+ 17 4579
= 4580 1
= 25 42
spec 15 5 862
spec 4582 317 4583
subst 4581 318 127 3975 4584
mp 4577 4578 4585
intro 4586
mp 3378 862 4587
intro 4588
gen 4589
mp 321 3967 4590
intro 4591
dne 4592
intro 4593
gen 4594
gen 4595
gen 4596
gen 4597
mp 557 4575 4598
intro 4599
= 7 127
imp 4601 89
all 4602
imp 4603 89
* 6 364
s 4605
* 4606 1
* 1605 17
s 4608
= 4607 4609
imp 4610 89
all 4611
imp 4612 89
imp 4604 4613
all 4614
imp 4615 89
all 4616
imp 204 368
imp 229 4618
all 4619
* 6 512
s 4621
* 4622 1
* 1515 17
s 4624
= 4623 4625
imp 4626 89
all 4627
imp 4628 89
imp 423 4629
all 4630
imp 4631 89
all 4632
imp 4633 89
imp 4620 4634
imp 359 4635
spec 442 17 862
spec 4636 5 4637
mp 493 4638 862
mp 500 4639 862
= 5 1782
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 1781 4645
imp 4646 89
imp 699 2810
imp 683 4648
all 4649
all 4650
imp 4651 89
imp 4647 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
s 3969
* 427 364
+ 4659 17
* 4658 4660
+ 364 4661
= 4662 462
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 460 4667
imp 4668 89
* 1692 112
s 4670
* 1691 519
+ 4672 127
* 4671 4673
+ 519 4674
= 4675 521
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 518 4680
imp 4681 89
imp 528 4682
imp 511 4683
all 4684
all 4685
imp 4686 89
imp 4669 4687
imp 4688 89
s 308
* 302 127
+ 4691 5
* 4690 4692
+ 127 4693
spec 4655 4694 862
= 25 427
imp 4696 89
all 4697
imp 4698 89
imp 121 3541
spec 175 5 862
spec 4700 302 4701
= 128 427
imp 4703 89
all 4704
imp 4705 89
= 25 127
imp 4707 89
all 4708
imp 4709 89
= 113 364
imp 4711 89
all 4712
imp 4713 89
imp 2557 121
imp 4714 4715
= 128 17
imp 4717 89
all 4718
imp 4719 89
imp 108 635
imp 4720 4721
all 4722
spec 125 5 862
spec 4723 112 4724
spec 4716 302 4725
mp 4710 4726 862
+ 1469 1
= 4728 427
imp 4729 89
all 4730
imp 4731 89
= 128 1469
imp 4733 89
all 4734
imp 4735 89
* 51 364
= 2553 4737
imp 4738 89
all 4739
imp 4740 89
+ 4737 1
= 4742 5
imp 4743 89
all 4744
imp 4745 89
imp 4746 2557
imp 4741 4747
= 2565 17
imp 4749 89
all 4750
imp 4751 89
imp 108 2569
imp 4752 4753
all 4754
spec 125 112 862
spec 4755 1446 4756
spec 4748 302 4757
= 112 1446
imp 3639 2557
spec 110 112 862
spec 4760 1446 4761
= 1 1469
spec 56 112 862
refl 1446
law 4765
subst 4763 1446 112 4764 4766
mp 4759 4762 4767
mp 4736 4758 4768
= 128 127
imp 4770 89
all 4771
imp 4772 89
= 216 283
imp 4774 89
all 4775
imp 4776 89
= 216 561
imp 4778 89
all 4779
imp 4780 89
= 4742 568
imp 4782 89
all 4783
imp 4784 89
imp 2557 4785
imp 4781 4786
= 216 563
imp 4788 89
all 4789
imp 4790 89
+ 1484 1
= 4792 732
imp 4793 89
all 4794
imp 4795 89
imp 108 4796
imp 4791 4797
all 4798
= 4792 148
imp 4800 89
all 4801
imp 4802 89
imp 108 4803
imp 493 4804
all 4805
all 4806
spec 157 51 862
spec 4807 168 4808
spec 4799 112 4809
spec 4787 112 4810
spec 220 17 862
mp 4777 4811 4812
spec 92 112 862
mp 4773 4813 4814
mp 4732 4769 4815
mp 4706 4727 4816
mp 4699 4702 4817
mp 460 862 4818
* 1 4692
+ 4820 127
* 4821 303
+ 4822 5
= 4694 4823
spec 4664 4821 862
s 470
* 4826 4660
+ 364 4827
* 1 4660
+ 4829 364
* 4830 428
+ 4831 17
= 4828 4832
s 3843
* 1604 512
+ 4835 5
* 4834 4836
+ 512 4837
* 1 4836
+ 4839 512
* 4840 1605
+ 4841 5
= 4838 4842
all 4843
s 3862
* 1691 17
+ 4846 5
* 4845 4847
+ 17 4848
* 1 4847
+ 4850 17
* 4851 1692
+ 4852 5
= 4849 4853
all 4854
all 4855
spec 455 302 862
spec 4856 127 4857
spec 4844 5 4858
spec 4833 1 4859
mp 4824 4825 4860
intro 4861
mp 4666 4819 4862
intro 4863
mp 4669 862 4864
= 3909 4674
imp 4866 89
all 4867
imp 4868 89
* 1560 1
= 4870 5
imp 4871 89
all 4872
imp 4873 89
= 2111 1566
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 1564 4879
imp 4880 89
imp 4874 4881
imp 1573 4882
+ 4835 112
* 4609 4884
* 561 690
s 4886
= 169 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 17
= 1086 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
* 4887 1
= 4901 5
imp 4902 89
all 4903
imp 4904 89
+ 1086 5
= 4906 4893
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4891 4911
imp 4912 89
imp 4905 4913
imp 4900 4914
all 4915
= 169 2970
imp 4917 89
all 4918
imp 4919 89
+ 2975 17
= 1133 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
* 2970 1
= 4929 5
imp 4930 89
all 4931
imp 4932 89
+ 1133 5
= 4934 4921
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4920 4939
imp 4940 89
imp 4933 4941
imp 4928 4942
all 4943
all 4944
= 751 462
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 460 4950
imp 4951 89
+ 751 5
= 4953 462
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 460 4958
imp 4959 89
imp 474 4960
imp 4952 4961
all 4962
all 4963
all 4964
spec 488 512 862
spec 4965 364 4966
spec 4945 5 4967
spec 4916 1 4968
spec 4883 4885 4969
mp 528 4970 862
= 3909 4671
imp 4972 89
all 4973
imp 4974 89
* 866 519
s 4976
* 4977 127
s 4978
= 4870 4979
imp 4980 89
all 4981
imp 4982 89
* 4979 5
= 4870 4984
imp 4985 89
all 4986
imp 4987 89
imp 4983 4988
= 4901 17
imp 4990 89
all 4991
imp 4992 89
= 4901 69
imp 4994 89
all 4995
imp 4996 89
imp 4993 4997
all 4998
spec 249 4606 862
spec 4999 4609 5000
spec 4989 4884 5001
* 6 519
s 5003
* 5004 1
= 5005 4979
imp 5006 89
all 5007
imp 5008 89
imp 750 5009
spec 5010 5 862
mp 511 5011 862
mp 4975 5002 5012
mp 4869 4971 5013
intro 5014
intro 5015
gen 5016
gen 5017
mp 4686 4865 5018
intro 5019
mp 4689 4695 5020
intro 5021
mp 4657 862 5022
intro 5023
gen 5024
mp 4617 4640 5025
intro 5026
dne 5027
intro 5028
intro 5029
intro 5030
gen 5031
gen 5032
gen 5033
gen 5034
mp 552 4600 5035
intro 5036
mp 460 862 862
intro 5038
intro 5039
mp 468 862 5040
intro 5041
dne 5042
mp 460 862 5043
mp 466 862 862
intro 5045
intro 5046
mp 468 862 5047
intro 5048
dne 5049
+ 512 17
= 5051 1782
imp 5052 89
all 5053
imp 5054 89
= 3843 17
imp 5056 89
all 5057
+ 519 112
+ 1697 127
= 5059 5060
imp 5061 89
all 5062
imp 5063 89
* 8 1605
+ 5065 112
= 5051 5066
spec 5062 8 862
* 18 1692
+ 5069 127
= 2864 5070
* 5 1605
+ 5072 112
refl 512
law 5074
subst 1508 512 5073 862 5075
* 17 1692
+ 5077 127
+ 5078 1
= 5079 5070
= 1 112
* 1692 5
= 1 5082
refl 3843
law 5084
subst 5083 3843 17 862 5085
refl 17
law 5087
subst 5081 17 3843 5086 5088
+ 5078 5082
= 5090 1
* 127 364
* 1 5092
* 1 364
* 5 5092
* 5 364
+ 5096 112
+ 5095 5097
+ 5 5098
+ 5094 5099
+ 5093 5100
+ 1 5101
= 1 5070
= 5070 1
+ 5095 5096
+ 5 5105
+ 5094 5106
+ 5093 5107
+ 1 5108
+ 5109 112
* 364 512
* 5 5111
* 5 512
* 17 5111
* 17 512
+ 5114 5115
+ 17 5116
+ 5113 5117
+ 5112 5118
+ 5 5119
+ 5120 127
= 5121 1
+ 5108 112
+ 1 5123
+ 5119 127
+ 5 5125
= 5126 8
= 5125 1
+ 5107 112
+ 5093 5129
+ 5118 127
+ 5112 5131
+ 5112 1
= 5132 5133
= 5131 1
+ 5106 112
+ 5094 5136
+ 5117 127
+ 5113 5138
+ 5113 1
= 5139 5140
= 5138 1
+ 5105 112
+ 5 5143
+ 5116 127
+ 17 5145
= 5146 25
+ 5116 1
+ 5115 1
+ 5114 5149
= 5148 5150
* 512 519
* 112 5152
+ 5153 5
+ 5154 1
+ 5153 8
= 5155 5156
all 5157
spec 23 5095 862
spec 5158 5096 5159
spec 5151 112 5160
refl 5144
law 5162
subst 5147 5143 5098 5161 5163
+ 5117 1
+ 17 5148
= 5165 5166
+ 112 8
= 159 5168
all 5169
spec 23 5 862
spec 5170 5105 5171
spec 5167 112 5172
subst 5142 5144 5099 5164 5173
refl 5137
law 5175
subst 5141 5136 5099 5174 5176
+ 5118 1
+ 5113 5165
= 5178 5179
* 17 519
+ 5181 5
+ 5182 1
+ 5181 8
= 5183 5184
all 5185
spec 23 5094 862
spec 5186 5106 5187
spec 5180 112 5188
subst 5135 5137 5100 5177 5189
refl 5130
law 5191
subst 5134 5129 5100 5190 5192
+ 5119 1
+ 5112 5178
= 5194 5195
* 17 5152
+ 5197 5
+ 5198 1
+ 5197 8
= 5199 5200
all 5201
spec 23 5093 862
spec 5202 5107 5203
spec 5196 112 5204
subst 5128 5130 5101 5193 5205
refl 5124
law 5207
subst 5127 5123 5101 5206 5208
+ 5120 1
+ 5 5194
= 5210 5211
spec 23 1 862
spec 22 5108 5213
spec 5212 112 5214
subst 5122 5124 5102 5209 5215
= 5070 4006
= 5069 1
+ 5092 364
+ 51 5219
* 13 5220
+ 5 17
+ 5111 512
+ 51 5223
* 5222 5224
= 5225 1
+ 5093 5094
+ 1 5227
+ 5228 5106
+ 5112 5113
+ 5 5230
+ 5231 5117
= 5232 1
+ 5227 5106
+ 1 5234
+ 5230 5117
+ 5 5236
= 5237 8
+ 5230 1
+ 5112 5140
= 5239 5240
spec 5202 5094 5203
spec 5241 5106 5242
refl 5235
law 5244
subst 5238 5234 5108 5243 5245
+ 5231 1
+ 5 5239
= 5247 5248
spec 22 5227 5213
spec 5249 5106 5250
subst 5233 5235 5109 5246 5251
* 1 5220
* 5 5220
+ 5253 5254
* 5 5224
* 17 5224
+ 5256 5257
= 5258 1
+ 5228 5254
+ 5231 5257
= 5261 5247
= 5257 1
* 5 51
* 5 5219
+ 5264 5265
* 17 51
* 17 5223
+ 5267 5268
= 5269 1
+ 5 5265
+ 17 5268
= 5272 25
+ 5111 1
* 17 5274
+ 5114 70
= 5275 5276
* 112 8
+ 148 238
= 5278 5279
all 5280
spec 74 5 862
spec 5281 5092 5282
spec 5277 364 5283
refl 5271
law 5285
subst 5273 5265 5105 5284 5286
+ 1 5268
= 5269 5288
spec 53 5 862
refl 5266
law 5291
subst 5289 5264 5 5290 5292
subst 5270 5271 5106 5287 5293
* 17 216
+ 5267 70
= 5295 5296
spec 5281 51 5282
spec 5297 5219 5298
subst 5263 5266 5106 5294 5299
refl 5260
law 5301
subst 5262 5254 5106 5300 5302
+ 1 5257
= 5258 5304
= 5256 1
* 1 5219
+ 52 5307
* 5 5223
+ 5264 5309
= 5310 1
+ 1 5307
+ 5 5309
= 5313 8
* 5 5274
+ 5112 59
= 5315 5316
spec 74 1 862
spec 73 5092 5318
spec 5317 364 5319
refl 5312
law 5321
subst 5314 5307 5227 5320 5322
+ 1 5309
= 5310 5324
spec 53 1 862
refl 5308
law 5327
subst 5325 52 1 5326 5328
subst 5311 5312 5228 5323 5329
* 5 216
+ 5264 59
= 5331 5332
spec 73 51 5318
spec 5333 5219 5334
subst 5306 5308 5228 5330 5335
refl 5255
law 5337
subst 5305 5253 5228 5336 5338
subst 5259 5260 5229 5303 5339
* 5222 1
+ 59 70
= 5341 5342
spec 80 1 862
spec 79 5 5344
spec 5343 5220 5345
subst 5226 5255 5229 5340 5346
subst 5226 5229 5109 5252 5347
* 13 1605
* 5222 1692
= 5350 5341
= 1692 1
+ 5219 51
+ 5223 51
= 5354 1
+ 51 364
+ 5092 5356
+ 5111 216
+ 51 5274
= 5358 5359
+ 5152 8
+ 5152 1
+ 5 5362
= 5361 5363
all 5364
spec 34 5092 862
spec 5365 51 5366
spec 5360 364 5367
+ 364 51
+ 5092 5369
+ 512 51
+ 5111 5371
= 5372 5274
+ 1 512
= 2565 5374
spec 15 364 862
spec 5375 51 5376
refl 5370
law 5378
subst 5373 5369 5356 5377 5379
+ 5223 1
+ 5111 2565
= 5381 5382
+ 5152 5
+ 5384 1
= 5385 5361
all 5386
spec 23 5092 862
spec 5387 364 5388
spec 5383 51 5389
subst 5355 5370 5357 5380 5390
subst 5355 5357 5220 5368 5391
s 5219
= 1 5354
+ 5219 0
s 5395
+ 5223 0
s 5397
= 5398 193
add0 5219
law 5400
refl 5396
law 5402
subst 5399 5395 5219 5401 5403
addS 5219 0
law 5405
subst 5355 5396 5393 5404 5406
refl 5353
law 5408
subst 5394 5353 5393 5407 5409
= 1692 193
= 1691 1
+ 51 127
* 5413 364
* 5356 512
= 5415 1
+ 364 5092
spec 5375 5092 5376
+ 4737 5092
* 51 512
+ 5420 5111
+ 1 5111
= 5421 5422
spec 56 364 862
refl 5419
law 5425
subst 5423 4737 364 5424 5426
* 5356 1
* 364 1
+ 55 5429
= 5428 5430
+ 51 5
* 5432 1
+ 55 59
= 5433 5434
all 5435
spec 80 51 862
spec 5436 127 5437
spec 5431 364 5438
subst 5416 5419 5417 5427 5439
subst 5416 5417 5219 5418 5440
* 1 512
= 1691 5442
= 563 1
+ 127 51
= 2553 4010
spec 15 127 862
spec 5446 51 5447
= 1 5369
= 5369 1
+ 127 0
s 5451
+ 364 0
s 5453
= 5454 193
add0 127
law 5456
refl 5452
law 5458
subst 5455 5451 127 5457 5459
addS 127 0
law 5461
subst 5450 5452 561 5460 5462
refl 5445
law 5464
subst 5449 5445 561 5463 5465
subst 5444 5445 5413 5448 5466
refl 1604
law 5468
subst 5443 561 5413 5467 5469
subst 5412 5414 5219 5441 5470
refl 1605
law 5472
subst 5411 1604 5219 5471 5473
subst 5352 5393 5353 5410 5474
subst 5352 5353 5220 5392 5475
refl 5349
law 5477
subst 5351 1605 5220 5476 5478
= 5069 1697
spec 4582 1 4583
refl 5065
law 5482
subst 5480 8 13 5481 5483
subst 5218 5349 5221 5479 5484
subst 5218 5221 5109 5348 5485
refl 5066
law 5487
subst 5217 5065 5109 5486 5488
subst 5104 5110 5102 5216 5489
subst 5103 5066 5102 5490 5488
+ 5099 5228
+ 5115 127
+ 5114 5493
+ 17 5494
+ 5495 5231
= 5496 1
+ 5094 5098
+ 5093 5498
+ 1 5499
+ 5 5500
+ 5113 5494
+ 5112 5502
+ 5 5503
+ 17 5504
= 5505 1
+ 5 5499
+ 1 5507
+ 17 5503
+ 5 5509
= 5510 8
= 5509 1
+ 5 5498
+ 5093 5513
+ 17 5502
+ 5112 5515
= 5516 5133
+ 17 5140
+ 5113 25
= 5518 5519
+ 5 113
= 5168 5521
all 5522
spec 34 5 862
spec 5523 5094 5524
spec 5520 5098 5525
refl 5514
law 5527
subst 5517 5513 5100 5526 5528
+ 17 5133
+ 5112 25
= 5530 5531
spec 5523 5093 5524
spec 5532 5498 5533
subst 5512 5514 5101 5529 5534
refl 5508
law 5536
subst 5511 5507 5101 5535 5537
spec 5523 1 5524
spec 32 5499 5539
subst 5506 5508 5102 5538 5540
+ 5098 5228
+ 5 5542
+ 5494 5231
+ 17 5544
= 5545 25
= 5544 1
+ 5094 5097
+ 5093 5548
+ 1 5549
+ 5095 5550
+ 5113 5493
+ 5112 5552
+ 5 5553
+ 5114 5554
= 5555 1
+ 5095 5549
+ 1 5557
+ 5114 5553
+ 5 5559
= 5560 8
= 5559 1
+ 5095 5548
+ 5093 5563
+ 5114 5552
+ 5112 5565
= 5566 5133
+ 5114 5140
+ 5114 1
+ 5113 5569
= 5568 5570
+ 5153 1
+ 5 5572
= 5156 5573
all 5574
spec 34 5095 862
spec 5575 5094 5576
spec 5571 5097 5577
refl 5564
law 5579
subst 5567 5563 5498 5578 5580
+ 5114 5133
+ 5112 5569
= 5582 5583
spec 5575 5093 5576
spec 5584 5548 5585
subst 5562 5564 5499 5581 5586
refl 5558
law 5588
subst 5561 5557 5499 5587 5589
+ 5114 8
+ 5 5569
= 5591 5592
spec 5575 1 5576
spec 5593 5549 5594
subst 5556 5558 5500 5590 5595
+ 5097 5228
+ 5095 5597
+ 5493 5231
+ 5114 5599
= 5600 5569
= 5599 1
+ 5094 112
+ 5093 5603
+ 1 5604
+ 5096 5605
+ 5113 127
+ 5112 5607
+ 5 5608
+ 5115 5609
= 5610 1
+ 5096 5604
+ 1 5612
+ 5115 5608
+ 5 5614
= 5615 8
= 5614 1
+ 5096 5603
+ 5093 5618
+ 5115 5607
+ 5112 5620
= 5621 5133
+ 5115 5140
+ 5113 5149
= 5623 5624
* 112 519
+ 5626 8
+ 5626 1
+ 5 5628
= 5627 5629
all 5630
spec 34 5096 862
spec 5631 5094 5632
spec 5625 112 5633
refl 5619
law 5635
subst 5622 5618 5548 5634 5636
+ 5115 5133
+ 5112 5149
= 5638 5639
spec 5631 5093 5632
spec 5640 5603 5641
subst 5617 5619 5549 5637 5642
refl 5613
law 5644
subst 5616 5612 5549 5643 5645
+ 5115 8
+ 5 5149
= 5647 5648
spec 5631 1 5632
spec 5649 5604 5650
subst 5611 5613 5550 5646 5651
+ 112 5228
+ 5096 5653
+ 127 5231
+ 5115 5655
= 5656 5149
= 5655 1
+ 112 5227
+ 1 5659
+ 127 5230
+ 5 5661
= 5662 8
= 5661 1
+ 112 5094
+ 5093 5665
+ 127 5113
+ 5112 5667
= 5668 5133
= 128 4006
spec 15 112 862
spec 5670 5094 5671
refl 5666
law 5673
subst 5669 5665 5603 5672 5674
+ 127 5133
+ 5112 128
= 5676 5677
+ 364 8
+ 5 2553
= 5679 5680
all 5681
spec 34 112 862
spec 5682 5093 5683
spec 5678 5094 5684
subst 5664 5666 5604 5675 5685
refl 5660
law 5687
subst 5663 5659 5604 5686 5688
+ 127 8
+ 5 128
= 5690 5691
spec 5682 1 5683
spec 5692 5227 5693
subst 5658 5660 5605 5689 5694
refl 5654
law 5696
subst 5657 5653 5605 5695 5697
+ 5493 1
+ 5115 128
= 5699 5700
+ 5626 5
+ 5702 1
= 5703 5627
all 5704
spec 23 5096 862
spec 5705 112 5706
spec 5701 5228 5707
subst 5602 5654 5606 5698 5708
subst 5602 5606 5550 5652 5709
refl 5598
law 5711
subst 5601 5597 5550 5710 5712
+ 5494 1
+ 5114 5699
= 5714 5715
spec 5158 5097 5159
spec 5716 5228 5717
subst 5547 5598 5551 5713 5718
subst 5547 5551 5500 5596 5719
refl 5543
law 5721
subst 5546 5542 5500 5720 5722
+ 5495 1
+ 17 5714
= 5724 5725
spec 5170 5098 5171
spec 5726 5228 5727
subst 5497 5543 5501 5723 5728
subst 5497 5501 5102 5541 5729
+ 5099 3843
+ 5495 5082
= 5732 5724
= 5082 1
* 5220 1
* 5224 5
= 5736 1
* 5219 1
+ 55 5738
* 5223 5
+ 717 5740
= 5741 1
+ 1 5738
+ 5 5740
= 5744 8
= 5740 1
* 5092 1
+ 5747 5429
* 5111 5
* 512 5
+ 5749 5750
= 5751 1
+ 5093 5429
+ 5112 5750
= 5754 5133
* 512 1
= 5756 5442
spec 66 364 862
spec 5757 1 5758
refl 5753
law 5760
subst 5755 5429 5094 5759 5761
+ 1 5750
= 5751 5763
= 5749 1
* 127 5094
* 364 5113
= 5767 1
* 1 127
* 5769 364
* 5096 1
* 5 5429
= 5771 5772
spec 86 1 862
spec 85 127 5774
spec 5773 364 5775
* 127 1
* 5777 364
* 364 5
* 5779 512
= 5780 5442
= 5429 5094
spec 66 127 862
spec 5782 1 5783
refl 5778
law 5785
subst 5781 5777 5769 5784 5786
= 1 5780
* 5779 1
* 364 59
= 5789 5790
* 5750 1
* 512 59
= 5792 5793
all 5794
spec 86 127 862
spec 5795 1 5796
spec 5791 364 5797
subst 5788 5778 5766 5798 5786
subst 5768 5778 5770 5787 5799
subst 5768 5770 5093 5776 5800
* 127 5429
* 364 5750
= 5803 5429
refl 5802
law 5805
subst 5804 5429 5094 5759 5806
* 5111 1
* 364 5756
= 5808 5809
spec 5795 364 5796
spec 5810 1 5811
subst 5765 5802 5766 5807 5812
subst 5765 5766 5093 5801 5813
refl 5748
law 5815
subst 5764 5747 5093 5814 5816
subst 5752 5753 5227 5762 5817
* 5223 1
+ 5808 5756
= 5819 5820
* 5384 1
* 5152 1
+ 5823 59
= 5822 5824
all 5825
spec 80 5092 862
spec 5826 364 5827
spec 5821 1 5828
subst 5746 5748 5227 5818 5829
refl 5743
law 5831
subst 5745 5738 5227 5830 5832
+ 1 5740
= 5741 5834
spec 56 1 862
refl 5739
law 5837
subst 5835 55 1 5836 5838
subst 5742 5743 5228 5833 5839
* 5224 1
+ 55 5819
= 5841 5842
spec 5436 5219 5437
spec 5843 1 5844
subst 5737 5739 5228 5840 5845
= 5082 64
subst 5847 1605 5220 5476 5085
subst 5734 5735 5228 5846 5848
refl 5731
law 5850
subst 5733 3843 5228 5849 5851
+ 1 5082
= 5090 5853
= 5078 1
= 5078 4006
= 5077 1
= 5077 70
refl 5072
law 5859
subst 5858 1605 5220 5476 5860
subst 5857 5254 5106 5300 5861
refl 5073
law 5863
subst 5856 5072 5106 5862 5864
subst 5855 5136 5099 5174 5865
+ 5073 3843
refl 5867
law 5868
subst 5854 5073 5099 5866 5869
subst 5091 5731 5492 5852 5870
subst 5091 5492 5102 5730 5871
subst 5091 5102 5066 5491 5872
subst 5080 3843 17 5089 5873
subst 5071 5073 512 5076 5874
mp 5067 5068 5875
intro 5876
mp 5064 862 5877
intro 5878
gen 5879
mp 5058 862 5880
intro 5881
dne 5882
mp 5055 862 5883
intro 5884
gen 5885
mp 465 5050 5886
intro 5887
dne 5888
mp 479 5044 5889
intro 5890
intro 5891
intro 5892
gen 5893
gen 5894
gen 5895
gen 5896
gen 5897
mp 489 5037 5898
intro 5899
* 127 112
+ 5901 17
* 666 5902
+ 112 5903
= 5904 1
* 5 112
* 1 5906
* 17 112
* 1 5908
* 112 112
* 17 5910
* 1 5911
+ 17 5908
+ 5 5913
+ 5912 5914
+ 5909 5915
+ 5907 5916
+ 64 5917
* 5 5902
+ 5919 112
* 5920 561
+ 5921 17
= 1 5922
= 5922 1
+ 5912 5913
+ 5909 5925
+ 5907 5926
+ 64 5927
+ 5928 5
* 5 17
* 17 127
* 5 5931
* 112 127
* 5 5933
* 127 127
* 112 5935
* 5 5936
+ 112 5933
+ 5937 5938
+ 5934 5939
+ 5932 5940
+ 5930 5941
+ 5942 17
= 5943 1
+ 5927 5
+ 64 5945
+ 5941 17
+ 5930 5947
+ 5930 1
= 5948 5949
= 5947 1
+ 5926 5
+ 5907 5952
+ 5940 17
+ 5932 5954
+ 5932 1
= 5955 5956
= 5954 1
+ 5925 5
+ 5909 5959
+ 5939 17
+ 5934 5961
+ 5934 1
= 5962 5963
= 5961 1
+ 5913 5
+ 5912 5966
+ 5938 17
+ 5937 5968
+ 5937 1
= 5969 5970
= 5968 1
+ 5 5908
+ 17 5973
+ 112 25
+ 17 113
= 5975 5976
all 5692
spec 34 17 862
spec 5978 5 5979
spec 5977 5908 5980
+ 5908 5
+ 17 5982
+ 5933 17
+ 112 5984
= 5985 113
+ 5933 1
+ 1 5933
= 5987 5988
spec 15 5908 862
spec 5989 5 5990
refl 5983
law 5992
subst 5986 5982 5973 5991 5993
+ 5938 1
+ 112 5987
= 5995 5996
+ 2658 1
= 5998 5690
all 5999
spec 23 17 862
spec 6000 5908 6001
spec 5997 5 6002
subst 5972 5983 5974 5994 6003
subst 5972 5974 5914 5981 6004
refl 5967
law 6006
subst 5971 5966 5914 6005 6007
+ 5939 1
+ 5937 5995
= 6009 6010
* 364 364
* 127 6012
* 17 6013
+ 6014 5
+ 6015 1
+ 6014 8
= 6016 6017
all 6018
spec 23 5912 862
spec 6019 5913 6020
spec 6011 5 6021
subst 5965 5967 5915 6008 6022
refl 5960
law 6024
subst 5964 5959 5915 6023 6025
+ 5940 1
+ 5934 6009
= 6027 6028
* 17 5092
+ 6030 5
+ 6031 1
+ 6030 8
= 6032 6033
all 6034
spec 23 5909 862
spec 6035 5925 6036
spec 6029 5 6037
subst 5958 5960 5916 6026 6038
refl 5953
law 6040
subst 5957 5952 5916 6039 6041
+ 5941 1
+ 5932 6027
= 6043 6044
* 112 364
* 17 6046
+ 6047 5
+ 6048 1
+ 6047 8
= 6049 6050
all 6051
spec 23 5907 862
spec 6052 5926 6053
spec 6045 5 6054
subst 5951 5953 5917 6042 6055
refl 5946
law 6057
subst 5950 5945 5917 6056 6058
+ 5942 1
+ 5930 6043
= 6060 6061
+ 5982 1
+ 5908 8
= 6063 6064
all 6065
spec 23 64 862
spec 6066 5927 6067
spec 6062 5 6068
subst 5944 5946 5918 6059 6069
= 5922 42
= 5921 1
+ 5909 17
+ 64 6073
+ 51 112
* 6074 6075
+ 5934 112
+ 5930 6077
* 6078 5413
= 6079 1
+ 64 5907
+ 6081 5926
+ 5930 5932
+ 6083 1
+ 5930 5956
= 6084 6085
spec 6066 5907 6067
spec 6086 5926 6087
* 64 6075
* 6073 6075
+ 6089 6090
* 5930 5413
* 6077 5413
+ 6092 6093
= 6094 1
+ 6081 6090
+ 6083 6093
= 6097 6084
= 6093 1
+ 5909 5912
+ 6100 5913
+ 5934 5937
+ 6102 1
+ 5934 5970
= 6103 6104
spec 6035 5912 6036
spec 6105 5913 6106
* 5909 6075
* 17 6075
+ 6108 6109
* 5934 5413
* 112 5413
+ 6111 6112
= 6113 1
+ 6100 6109
+ 6102 6112
= 6116 6103
= 6112 1
+ 5267 5908
* 112 51
+ 6120 5933
= 6121 5988
spec 53 17 862
refl 6119
law 6124
subst 6122 5267 17 6123 6125
* 112 216
+ 6120 238
= 6127 6128
* 127 8
* 127 5
+ 6131 5777
= 6130 6132
all 6133
spec 74 17 862
spec 6134 51 6135
spec 6129 112 6136
subst 6118 6119 5913 6126 6137
refl 6115
law 6139
subst 6117 6109 5913 6138 6140
+ 1 6112
= 6113 6142
= 6111 1
* 5909 51
* 5909 112
+ 6145 6146
* 5934 51
* 5934 127
+ 6148 6149
= 6150 1
+ 5909 6146
+ 5934 6149
= 6153 5963
= 6149 1
* 5908 112
* 1 6156
* 5933 127
* 5 6158
= 6159 59
* 5933 1
* 112 5777
= 6161 6162
* 6131 1
* 127 59
= 6164 6165
all 6166
spec 86 17 862
spec 6167 112 6168
spec 6163 112 6169
refl 6157
law 6171
subst 6160 6156 5911 6170 6172
* 5934 1
* 5 6161
= 6174 6175
spec 85 5908 5774
spec 6176 112 6177
subst 6155 6157 5912 6173 6178
refl 6152
law 6180
subst 6154 6146 5912 6179 6181
+ 1 6149
= 6150 6183
spec 53 5909 862
refl 6147
law 6186
subst 6184 6145 5909 6185 6187
subst 6151 6152 6100 6182 6188
* 5934 216
+ 6148 6174
= 6190 6191
* 6030 8
* 6030 5
* 6030 1
+ 6194 6195
= 6193 6196
all 6197
spec 74 5909 862
spec 6198 51 6199
spec 6192 112 6200
subst 6144 6147 6100 6189 6201
refl 6110
law 6203
subst 6143 6108 6100 6202 6204
subst 6114 6115 6101 6141 6205
* 6077 1
+ 6174 238
= 6207 6208
* 6031 1
+ 6195 59
= 6210 6211
all 6212
spec 80 5909 862
spec 6213 17 6214
spec 6209 6075 6215
subst 6099 6110 6101 6206 6216
subst 6099 6101 5926 6107 6217
refl 6096
law 6219
subst 6098 6090 5926 6218 6220
+ 1 6093
= 6094 6222
= 6092 1
* 64 51
* 64 112
+ 6225 6226
* 5930 51
* 5930 127
+ 6228 6229
= 6230 1
+ 64 6226
+ 5930 6229
= 6233 5949
* 5930 1
* 5 70
= 6235 6236
spec 85 5 5774
spec 6237 112 6238
refl 6232
law 6240
subst 6234 6226 5907 6239 6241
+ 1 6229
= 6230 6243
spec 53 64 862
refl 6227
law 6246
subst 6244 6225 64 6245 6247
subst 6231 6232 6081 6242 6248
* 5930 216
+ 6228 6235
= 6250 6251
* 5908 8
* 5908 5
* 5908 1
+ 6254 6255
= 6253 6256
all 6257
spec 74 64 862
spec 6258 51 6259
spec 6252 112 6260
subst 6224 6227 6081 6249 6261
refl 6091
law 6263
subst 6223 6089 6081 6262 6264
subst 6095 6096 6082 6221 6265
* 6078 1
+ 6235 6207
= 6267 6268
* 5982 1
+ 6255 59
= 6270 6271
all 6272
spec 80 64 862
spec 6273 6073 6274
spec 6269 6075 6275
subst 6080 6091 6082 6266 6276
subst 6080 6082 5928 6088 6277
* 6074 283
* 6078 561
= 6280 6267
= 561 1
+ 112 51
spec 5670 51 5671
= 1 5445
= 5445 1
+ 112 0
s 6287
= 5452 193
add0 112
law 6290
refl 6288
law 6292
subst 6289 6287 112 6291 6293
addS 112 0
law 6295
subst 6286 6288 283 6294 6296
refl 6283
law 6298
subst 6285 6283 283 6297 6299
subst 6282 6283 6075 6284 6300
refl 6279
law 6302
subst 6281 283 6075 6301 6303
* 1 561
= 5921 6305
= 5920 1
+ 64 5909
+ 6308 17
+ 5930 5934
+ 6310 1
+ 5930 5963
= 6311 6312
spec 6066 5909 6067
spec 6313 17 6314
= 5920 2864
= 5919 1
* 1 5973
* 5 25
+ 5930 59
= 6319 6320
spec 73 5 5318
spec 6321 5908 6322
= 5919 59
= 5902 1
= 5902 42
= 5777 5769
spec 66 112 862
spec 6327 17 6328
refl 445
law 6330
subst 6326 348 5908 6329 6331
subst 6325 5982 5973 5991 6332
refl 448
law 6334
subst 6324 445 5973 6333 6335
subst 6317 6318 6308 6323 6336
refl 449
law 6338
subst 6316 448 6308 6337 6339
subst 6307 6309 6074 6315 6340
refl 450
law 6342
subst 6306 449 6074 6341 6343
subst 6072 6279 6076 6304 6344
subst 6072 6076 5928 6278 6345
refl 451
law 6347
subst 6071 450 5928 6346 6348
subst 5924 5929 5918 6070 6349
subst 5923 451 5918 6350 6348
+ 5912 5973
+ 5909 6352
+ 5907 6353
+ 64 6354
+ 17 6355
+ 17 5933
+ 5937 6357
+ 5934 6358
+ 5932 6359
+ 5930 6360
+ 112 6361
= 6362 1
+ 17 6354
+ 64 6364
+ 112 6360
+ 5930 6366
= 6367 5949
= 6366 1
+ 17 6353
+ 5907 6370
+ 112 6359
+ 5932 6372
= 6373 5956
= 6372 1
+ 17 6352
+ 5909 6376
+ 112 6358
+ 5934 6378
= 6379 5963
= 6378 1
+ 5912 5974
+ 112 6357
+ 5937 6383
= 6384 5970
refl 6382
law 6386
subst 6385 5974 5914 5981 6387
+ 112 5970
+ 5937 113
= 6389 6390
spec 5978 5912 5979
spec 6391 5973 6392
subst 6381 6382 5915 6388 6393
refl 6377
law 6395
subst 6380 6376 5915 6394 6396
+ 112 5963
+ 5934 113
= 6398 6399
spec 5978 5909 5979
spec 6400 6352 6401
subst 6375 6377 5916 6397 6402
refl 6371
law 6404
subst 6374 6370 5916 6403 6405
+ 112 5956
+ 5932 113
= 6407 6408
spec 5978 5907 5979
spec 6409 6353 6410
subst 6369 6371 5917 6406 6411
refl 6365
law 6413
subst 6368 6364 5917 6412 6414
+ 112 5949
+ 5930 113
= 6416 6417
spec 5978 64 5979
spec 6418 6354 6419
subst 6363 6365 5918 6415 6420
= 5904 113
= 5903 1
* 1 112
+ 1 6424
+ 51 6425
* 6426 5973
* 5 127
+ 5 6428
+ 51 6429
* 6430 6357
= 6431 1
+ 5907 6100
+ 64 6433
+ 5973 6434
+ 5932 6102
+ 5930 6436
+ 6357 6437
= 6438 1
+ 5912 5908
+ 5909 6440
+ 5907 6441
+ 64 6442
+ 5 6443
+ 5937 5933
+ 5934 6445
+ 5932 6446
+ 5930 6447
+ 17 6448
= 6449 1
+ 5 6442
+ 64 6451
+ 17 6447
+ 5930 6453
= 6454 5949
= 6453 1
+ 5 6441
+ 5907 6457
+ 17 6446
+ 5932 6459
= 6460 5956
= 6459 1
+ 5 6440
+ 5909 6463
+ 17 6445
+ 5934 6465
= 6466 5963
+ 17 5970
+ 5937 25
= 6468 6469
spec 5523 5912 5524
spec 6470 5908 6471
refl 6464
law 6473
subst 6467 6463 6352 6472 6474
+ 17 5963
+ 5934 25
= 6476 6477
spec 5523 5909 5524
spec 6478 6440 6479
subst 6462 6464 6353 6475 6480
refl 6458
law 6482
subst 6461 6457 6353 6481 6483
+ 17 5956
+ 5932 25
= 6485 6486
spec 5523 5907 5524
spec 6487 6441 6488
subst 6456 6458 6354 6484 6489
refl 6452
law 6491
subst 6455 6451 6354 6490 6492
+ 17 5949
+ 5930 25
= 6494 6495
spec 5523 64 5524
spec 6496 6442 6497
subst 6450 6452 6355 6493 6498
+ 5908 6434
+ 5 6500
+ 5933 6437
+ 17 6502
= 6503 25
= 6502 1
+ 5908 6433
+ 64 6506
+ 5933 6436
+ 5930 6508
= 6509 5949
= 6508 1
+ 5908 6100
+ 5907 6512
+ 5933 6102
+ 5932 6514
= 6515 5956
= 6514 1
+ 5908 5912
+ 5909 6518
+ 5933 5937
+ 5934 6520
= 6521 5963
spec 5989 5912 5990
refl 6519
law 6524
subst 6522 6518 6440 6523 6525
+ 5933 5963
+ 5934 5987
= 6527 6528
+ 5092 8
+ 5092 1
+ 5 6531
= 6530 6532
all 6533
spec 34 5908 862
spec 6534 5909 6535
spec 6529 5912 6536
subst 6517 6519 6441 6526 6537
refl 6513
law 6539
subst 6516 6512 6441 6538 6540
+ 5933 5956
+ 5932 5987
= 6542 6543
spec 6534 5907 6535
spec 6544 6100 6545
subst 6511 6513 6442 6541 6546
refl 6507
law 6548
subst 6510 6506 6442 6547 6549
+ 5933 5949
+ 5930 5987
= 6551 6552
spec 6534 64 6535
spec 6553 6433 6554
subst 6505 6507 6443 6550 6555
refl 6501
law 6557
subst 6504 6500 6443 6556 6558
+ 6357 1
+ 17 5987
= 6560 6561
spec 5170 5908 5171
spec 6562 6434 6563
subst 6439 6501 6444 6559 6564
subst 6439 6444 6355 6499 6565
* 51 5973
* 6425 5973
+ 6567 6568
* 51 6357
* 6429 6357
+ 6570 6571
= 6572 1
+ 5973 6568
+ 6357 6571
= 6575 6560
= 6571 1
+ 5907 5912
+ 6308 6578
+ 5932 5937
+ 6310 6580
= 6581 1
+ 5909 6578
+ 64 6583
+ 5934 6580
+ 5930 6585
= 6586 5949
+ 5934 5956
+ 5932 5963
= 6588 6589
+ 6030 1
+ 5 6591
= 6033 6592
all 6593
spec 34 5909 862
spec 6594 5907 6595
spec 6590 5912 6596
refl 6584
law 6598
subst 6587 6583 6433 6597 6599
spec 6313 6578 6314
subst 6582 6584 6434 6600 6601
* 6424 5973
+ 6318 6603
* 5 6357
* 6428 6357
+ 6605 6606
= 6607 1
+ 6308 6603
+ 6310 6606
= 6610 6311
= 6606 1
* 6424 5
* 6424 5908
+ 6613 6614
* 6428 17
* 6428 5933
+ 6616 6617
= 6618 1
+ 5907 6614
+ 5932 6617
= 6621 5956
= 6617 1
* 112 5908
* 1 6624
* 127 5933
* 5 6626
= 6627 59
= 6626 1
* 348 112
* 5901 127
= 6631 5769
refl 6630
law 6633
subst 6632 348 5908 6329 6634
= 1 6631
* 5901 1
* 127 238
= 6637 6638
all 5791
spec 86 112 862
spec 6640 17 6641
spec 6639 112 6642
subst 6636 6630 6624 6643 6634
subst 6629 6630 6156 6635 6644
subst 6629 6156 5911 6170 6645
refl 6625
law 6647
subst 6628 6624 5911 6646 6648
* 6428 1
* 5 5777
= 6650 6651
spec 85 112 5774
spec 6652 5908 6653
subst 6623 6625 5912 6649 6654
refl 6620
law 6656
subst 6622 6614 5912 6655 6657
+ 1 6617
= 6618 6659
= 6616 1
* 1 148
* 5 146
= 6663 59
spec 6327 5 6328
refl 6662
law 6666
subst 6664 148 5906 6665 6667
spec 6652 5 6653
subst 6661 6662 5907 6668 6669
refl 6615
law 6671
subst 6660 6613 5907 6670 6672
subst 6619 6620 6578 6658 6673
* 6428 25
+ 6616 6650
= 6675 6676
* 17 364
* 6678 8
* 6678 5
* 6678 1
+ 6680 6681
= 6679 6682
all 6683
spec 74 6424 862
spec 6684 5 6685
spec 6677 5908 6686
subst 6612 6615 6578 6674 6687
refl 6609
law 6689
subst 6611 6603 6578 6688 6690
+ 1 6606
= 6607 6692
refl 6604
law 6694
subst 6693 6318 6308 6323 6695
subst 6608 6609 6579 6691 6696
* 6429 1
+ 59 6650
= 6698 6699
spec 79 6424 5344
spec 6700 5973 6701
subst 6577 6604 6579 6697 6702
subst 6577 6579 6434 6602 6703
refl 6574
law 6705
subst 6576 6568 6434 6704 6706
+ 1 6571
= 6572 6708
= 6570 1
* 51 5908
+ 717 6711
* 51 5933
+ 1484 6713
= 6714 1
+ 5 6711
+ 17 6713
= 6717 25
spec 56 5908 862
refl 6716
law 6720
subst 6718 6711 5908 6719 6721
+ 1 6713
= 6714 6723
spec 56 5 862
refl 6712
law 6726
subst 6724 717 5 6725 6727
subst 6715 6716 5973 6722 6728
* 51 25
+ 1484 55
= 6730 6731
* 51 8
+ 717 55
= 6733 6734
all 6735
spec 74 51 862
spec 6736 5 6737
spec 6732 5908 6738
subst 6710 6712 5973 6729 6739
refl 6569
law 6741
subst 6709 6567 5973 6740 6742
subst 6573 6574 6435 6707 6743
* 6430 1
+ 55 6698
= 6745 6746
spec 5436 6425 5437
spec 6747 5973 6748
subst 6432 6569 6435 6744 6749
subst 6432 6435 6355 6566 6750
* 6426 445
* 6430 5902
= 6753 6745
refl 6752
law 6755
subst 6754 445 5973 6333 6756
* 1 5902
= 5903 6758
= 666 1
+ 6425 51
+ 6429 51
= 6762 1
+ 51 6424
+ 1 6764
+ 5 216
+ 51 8
= 6766 6767
spec 34 1 862
spec 33 51 6769
spec 6768 6424 6770
+ 6424 51
+ 1 6772
+ 6428 51
+ 5 6774
= 6775 8
+ 6428 1
+ 1 6428
= 6777 6778
spec 15 6424 862
spec 6779 51 6780
refl 6773
law 6782
subst 6776 6772 6764 6781 6783
+ 6429 1
+ 5 6777
= 6785 6786
spec 22 6424 5213
spec 6787 51 6788
subst 6763 6773 6765 6784 6789
subst 6763 6765 6426 6771 6790
s 6425
= 1 6762
+ 6425 0
s 6794
+ 6429 0
s 6796
= 6797 193
add0 6425
law 6799
refl 6795
law 6801
subst 6798 6794 6425 6800 6802
addS 6425 0
law 6804
subst 6763 6795 6792 6803 6805
refl 6761
law 6807
subst 6793 6761 6792 6806 6808
= 666 193
= 568 1
* 6075 1
* 5413 5
= 6813 1
+ 55 238
+ 717 6131
= 6816 1
+ 1 238
+ 5 6131
= 6819 8
spec 6327 1 6328
refl 6818
law 6822
subst 6820 238 6424 6821 6823
+ 1 6131
= 6816 6825
refl 6815
law 6827
subst 6826 55 1 5836 6828
subst 6817 6818 6425 6824 6829
* 5413 1
+ 55 5777
= 6831 6832
spec 5436 112 5437
spec 6833 1 6834
subst 6814 6815 6425 6830 6835
= 568 64
refl 288
law 6838
subst 6837 283 6075 6301 6839
subst 6811 6812 6425 6836 6840
refl 444
law 6842
subst 6810 288 6425 6841 6843
subst 6760 6792 6761 6809 6844
subst 6760 6761 6426 6791 6845
refl 446
law 6847
subst 6759 444 6426 6846 6848
subst 6423 6752 6427 6757 6849
subst 6423 6427 6355 6751 6850
refl 447
law 6852
subst 6422 446 6355 6851 6853
subst 5905 6356 5918 6421 6854
subst 5905 5918 451 6351 6855
gen 6856
gen 6857
gen 6858
gen 6859
mp 456 5900 6860
intro 6861
imp 423 4613
all 6863
imp 6864 89
all 6865
imp 6866 89
imp 204 6867
all 6868
spec 6868 1 862
spec 92 1 862
mp 92 6870 6871
intro 6872
imp 287 4613
all 6874
imp 6875 89
all 6876
imp 6877 89
imp 379 6878
imp 6868 6879
all 6880
= 7 0
imp 6882 89
all 6883
imp 6884 89
imp 6885 434
all 6886
imp 6887 89
all 6888
imp 6889 89
imp 97 6890
ind 6868
* 6 112
s 6893
* 6894 1
* 303 0
s 6896
= 6895 6897
imp 6898 89
all 6899
imp 6900 89
imp 6885 6901
all 6902
spec 6888 0 862
spec 181 1 862
imp 97 186
imp 3120 6906
= 665 17
imp 6908 89
all 6909
imp 6910 89
imp 108 3153
imp 6911 6912
all 6913
spec 125 193 862
spec 6914 0 6915
spec 6907 1 6916
mp 6885 6917 862
spec 97 1 862
mp 97 6918 6919
mp 180 6905 6920
intro 6921
dne 6922
intro 6923
gen 6924
mp 6903 6904 6925
intro 6926
intro 6927
mp 6891 6892 6928
spec 3806 5 3807
mp 102 6930 3809
mp 379 6931 862
mp 204 862 6932
= 7 561
imp 6934 89
all 6935
imp 6936 89
* 1692 17
s 6938
= 4623 6939
imp 6940 89
all 6941
imp 6942 89
imp 6937 6943
all 6944
imp 6945 89
all 6946
imp 6947 89
* 384 5
= 6949 4834
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
= 169 112
imp 6956 89
all 6957
imp 6958 89
= 113 112
imp 6960 89
all 6961
imp 6962 89
* 514 5
= 6964 4845
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 4604 6971
imp 4773 6972
imp 3255 6973
imp 3248 6974
imp 2748 3297
imp 229 6976
all 6977
* 685 5
s 4870
= 6979 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 379 6987
imp 3378 6988
imp 6978 6989
imp 3293 6990
all 6991
= 216 519
imp 6993 89
all 6994
imp 6995 89
= 59 690
imp 6997 89
all 6998
imp 6999 89
imp 363 7000
imp 229 7001
all 7002
* 1857 5
* 3451 1
s 7005
= 7004 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 379 7013
imp 375 7014
imp 7003 7015
imp 6996 7016
all 7017
all 7018
spec 400 112 862
spec 7019 17 7020
spec 6992 17 7021
spec 6975 5 7022
mp 359 7023 862
mp 371 7024 862
spec 92 17 862
mp 6963 7025 7026
mp 6959 7027 862
= 7 563
imp 7029 89
all 7030
imp 7031 89
* 4977 17
s 7033
= 5005 7034
imp 7035 89
all 7036
imp 7037 89
imp 7032 7038
all 7039
imp 7040 89
all 7041
imp 7042 89
= 7 866
imp 7044 89
all 7045
imp 7046 89
* 3552 1
* 3586 17
s 7049
= 7048 7050
imp 7051 89
all 7052
imp 7053 89
imp 7047 7054
all 7055
imp 7056 89
all 7057
imp 7058 89
* 127 7034
+ 7060 17
* 4977 7061
s 7062
= 5005 7063
imp 7064 89
all 7065
imp 7066 89
imp 7032 7067
all 7068
* 17 4834
+ 7070 1
spec 7057 7071 862
* 1857 1
= 7073 5
imp 7074 89
all 7075
imp 7076 89
s 5082
* 4671 7078
* 112 7078
+ 7080 5
* 1692 7081
s 7082
= 1 7063
* 4977 1
s 7085
* 127 7086
+ 7087 1
* 4977 7088
s 7089
* 4979 7086
= 7090 7091
* 3586 1
s 7093
* 5 7094
+ 7095 1
* 3586 7096
s 7097
* 3586 5
s 7099
* 7100 7094
= 7098 7101
all 7102
spec 411 1692 862
spec 7103 112 7104
spec 7092 5 7105
refl 7083
law 7107
subst 7084 7083 7079 7106 7108
= 1 127
imp 7110 89
* 4979 7034
= 5005 7112
imp 7113 89
all 7114
imp 7115 89
* 3586 364
s 7117
= 7073 7118
imp 7119 89
all 7120
imp 7121 89
* 7118 5
= 7073 7123
imp 7124 89
all 7125
imp 7126 89
imp 7122 7127
= 4929 17
imp 7129 89
all 7130
imp 7131 89
= 4929 69
imp 7133 89
all 7134
imp 7135 89
imp 7132 7136
all 7137
* 193 512
s 7139
spec 249 7140 862
spec 7138 4671 7141
spec 7128 7078 7142
= 7 364
imp 7144 89
all 7145
imp 7146 89
= 7048 7118
imp 7148 89
all 7149
imp 7150 89
imp 750 7151
spec 7152 1 862
spec 209 127 1997
spec 251 127 1999
mp 7032 7155 862
mp 2561 7154 7156
mp 7111 7157 862
mp 7147 7153 7158
mp 5009 7143 7159
mp 7116 862 7160
intro 7161
* 3586 112
s 7163
* 7118 7164
= 7048 7165
imp 7166 89
all 7167
imp 7168 89
subst 2047 1 127 862 2049
* 866 690
s 7171
* 7172 1
= 7173 5
imp 7174 89
all 7175
imp 7176 89
* 7078 4671
= 1 7112
* 4979 1
* 1 4979
= 7180 7181
spec 66 4671 862
spec 7182 7078 7183
refl 7079
law 7185
subst 7179 7079 7178 7184 7186
* 563 519
s 7188
* 7189 1
= 7190 7034
imp 7191 89
all 7192
imp 7193 89
= 7173 7164
imp 7195 89
all 7196
imp 7197 89
* 7164 5
= 7173 7199
imp 7200 89
all 7201
imp 7202 89
imp 7198 7203
* 883 1086
s 7205
* 7206 1
= 7207 17
imp 7208 89
all 7209
imp 7210 89
= 7207 69
imp 7212 89
all 7213
imp 7214 89
imp 7211 7215
all 7216
* 561 512
s 7218
spec 249 7219 862
spec 7217 7078 7220
spec 7204 4671 7221
* 7219 17
= 7223 7078
spec 7192 17 862
mp 7224 7225 862
intro 7226
mp 7194 7222 7227
subst 7177 7178 7079 7187 7228
subst 7169 127 1 7170 7229
mp 7116 862 7230
intro 7231
mp 7111 7162 7232
intro 7233
dne 7234
subst 7077 7079 7083 7109 7235
intro 7236
gen 7237
mp 7069 7072 7238
intro 7239
mp 7059 862 7240
intro 7241
gen 7242
mp 6952 862 7243
intro 7244
dne 7245
mp 7043 862 7246
intro 7247
gen 7248
mp 6955 7028 7249
intro 7250
dne 7251
mp 6948 862 7252
intro 7253
gen 7254
mp 6866 6933 7255
intro 7256
dne 7257
intro 7258
intro 7259
gen 7260
mp 6881 6929 7261
mp 6869 6873 7262
intro 7263
intro 7264
gen 7265
gen 7266
mp 443 6862 7267
intro 7268
s 148
* 17 7270
+ 7271 5
* 112 7272
s 7273
= 7274 1
* 17 17
* 5 7276
* 1 7277
* 1 17
+ 7279 5930
+ 7278 7280
+ 51 7281
s 348
* 7283 7270
= 1 7284
= 7284 1
+ 51 5930
+ 51 7279
* 7287 7288
+ 51 5908
+ 51 5906
* 7290 7291
= 7292 1
+ 7278 5930
+ 7288 7294
* 5 5911
+ 7296 5908
+ 7291 7297
= 7298 1
+ 7279 7294
+ 51 7300
+ 5906 7297
+ 51 7302
= 7303 216
+ 7296 1
+ 5906 7305
+ 5906 1
+ 7296 7307
= 7306 7308
+ 5931 8
+ 5931 1
+ 5 7311
= 7310 7312
all 7313
spec 34 7279 862
spec 7314 7278 7315
spec 7309 5930 7316
refl 7301
law 7318
subst 7304 7300 7281 7317 7319
+ 7291 1
+ 51 7307
= 7321 7322
+ 5432 1
= 7324 6767
all 7325
spec 23 51 862
spec 7326 7279 7327
spec 7323 7294 7328
subst 7299 7301 7282 7320 7329
* 51 7288
* 5930 7288
+ 7331 7332
* 51 7291
* 5908 7291
+ 7334 7335
= 7336 1
+ 7288 7332
+ 7291 7335
= 7339 7321
= 7335 1
+ 5930 7278
+ 5908 1
+ 1 5908
= 7343 7344
spec 15 5930 862
spec 7345 7278 7346
* 5930 7279
+ 6228 7348
* 5908 51
* 5908 5906
+ 7350 7351
= 7352 1
+ 5930 7348
+ 5908 7351
= 7355 7343
= 7351 1
* 1 7276
* 5 7358
* 5 5910
* 17 7360
= 7361 1
* 64 7276
spec 6237 7276 6238
* 59 7276
* 69 5910
* 1 5910
= 7366 7367
= 70 7279
spec 66 5 862
spec 7369 1 7370
refl 7365
law 7372
subst 7368 59 64 7371 7373
= 1 7366
* 148 1
* 112 59
= 7376 7377
all 7378
spec 86 5 862
spec 7379 1 7380
spec 84 7276 7381
subst 7375 7365 7359 7382 7373
subst 7362 7365 7363 7374 7383
subst 7362 7363 7278 7364 7384
* 17 7279
* 5 7386
* 112 5906
* 17 7388
= 7389 70
= 7388 1
* 7279 17
* 5906 1
* 5 238
= 7393 7394
spec 85 17 5774
spec 7395 17 7396
* 70 17
* 148 112
= 7399 6424
= 238 6424
spec 66 17 862
spec 7401 1 7402
refl 7398
law 7404
subst 7400 70 7279 7403 7405
= 1 7399
spec 6167 1 6168
spec 7378 17 7408
subst 7407 7398 7386 7409 7405
subst 7391 7398 7392 7406 7410
subst 7391 7392 7358 7397 7411
refl 7387
law 7413
subst 7390 7386 7358 7412 7414
* 17 238
= 6255 7416
spec 7379 17 7380
spec 7417 7279 7418
subst 7357 7387 7359 7415 7419
subst 7357 7359 7278 7385 7420
refl 7354
law 7422
subst 7356 7348 7278 7421 7423
+ 1 7351
= 7352 7425
spec 53 5930 862
refl 7349
law 7428
subst 7426 6228 5930 7427 7429
subst 7353 7354 7342 7424 7430
* 5908 216
+ 7350 6255
= 7432 7433
* 5933 8
* 5933 5
+ 7436 6161
= 7435 7437
all 7438
spec 74 5930 862
spec 7439 51 7440
spec 7434 7279 7441
subst 7341 7349 7342 7431 7442
subst 7341 7342 7294 7347 7443
refl 7338
law 7445
subst 7340 7332 7294 7444 7446
+ 1 7335
= 7336 7448
= 7334 1
* 51 51
* 51 7279
+ 7451 7452
* 51 5906
+ 7451 7454
= 7455 1
+ 51 7452
+ 51 7454
= 7458 216
spec 56 7279 862
refl 7457
law 7461
subst 7459 7452 7279 7460 7462
+ 1 7454
= 7455 7464
spec 56 51 862
refl 7453
law 7467
subst 7465 7451 51 7466 7468
subst 7456 7457 7288 7463 7469
* 51 216
+ 7451 55
= 7471 7472
spec 6736 51 6737
spec 7473 7279 7474
subst 7450 7453 7288 7470 7475
refl 7333
law 7477
subst 7449 7331 7288 7476 7478
subst 7337 7338 7295 7447 7479
* 7290 1
+ 55 6255
= 7481 7482
spec 5436 5930 5437
spec 7483 7288 7484
subst 7293 7333 7295 7480 7485
subst 7293 7295 7282 7330 7486
* 7287 402
* 7290 7270
= 7489 7481
= 7270 1
+ 7279 51
+ 1 5906
= 7307 7493
spec 15 7279 862
spec 7494 51 7495
s 7279
+ 5906 51
= 1 7498
= 7498 1
+ 7279 0
s 7501
+ 5906 0
s 7503
= 7504 193
add0 7279
law 7506
refl 7502
law 7508
subst 7505 7501 7279 7507 7509
addS 7279 0
law 7511
subst 7500 7502 7497 7510 7512
refl 7492
law 7514
subst 7499 7492 7497 7513 7515
= 7270 193
refl 402
law 7518
subst 7517 70 7279 7403 7519
subst 7491 7497 7492 7516 7520
subst 7491 7492 7288 7496 7521
refl 7488
law 7523
subst 7490 402 7288 7522 7524
* 1 7270
= 7284 7526
= 7283 1
+ 5930 51
spec 7345 51 7346
s 5930
+ 5908 51
= 1 7532
= 7532 1
+ 5930 0
s 7535
+ 5908 0
s 7537
= 7538 193
add0 5930
law 7540
refl 7536
law 7542
subst 7539 7535 5930 7541 7543
addS 5930 0
law 7545
subst 7534 7536 7531 7544 7546
refl 7529
law 7548
subst 7533 7529 7531 7547 7549
= 7283 193
spec 7401 5 7402
refl 407
law 7553
subst 7551 69 5930 7552 7554
subst 7528 7531 7529 7550 7555
subst 7528 7529 7287 7530 7556
refl 408
law 7558
subst 7527 407 7287 7557 7559
subst 7286 7488 7289 7525 7560
subst 7286 7289 7282 7487 7561
subst 7285 408 7282 7562 7559
+ 7281 51
+ 5906 5908
+ 7296 7565
+ 7566 51
= 7567 1
+ 51 7280
+ 7278 7569
+ 7296 216
+ 51 7305
= 7571 7572
* 17 5936
+ 7574 8
+ 7574 1
+ 5 7576
= 7575 7577
all 7578
spec 34 7278 862
spec 7579 51 7580
spec 7573 7280 7581
+ 7280 51
+ 7278 7583
+ 7565 51
+ 7296 7585
= 7586 7305
= 7585 1
+ 7279 7287
+ 5906 216
= 7590 7322
spec 7314 51 7315
spec 7591 5930 7592
+ 7279 7529
+ 5906 7532
= 7595 7307
refl 7594
law 7597
subst 7596 7529 7287 7530 7598
+ 7565 1
+ 5906 7343
= 7600 7601
+ 5931 5
+ 7603 1
= 7604 7310
all 7605
spec 23 7279 862
spec 7606 5930 7607
spec 7602 51 7608
subst 7588 7594 7589 7599 7609
subst 7588 7589 7569 7593 7610
refl 7584
law 7612
subst 7587 7583 7569 7611 7613
+ 7566 1
+ 7296 7600
= 7615 7616
+ 7574 5
+ 7618 1
= 7619 7575
all 7620
spec 23 7278 862
spec 7621 7280 7622
spec 7617 51 7623
subst 7568 7584 7570 7614 7624
subst 7568 7570 7282 7582 7625
s 7281
= 1 7567
+ 7281 0
s 7629
+ 7566 0
s 7631
= 7632 193
add0 7281
law 7634
refl 7630
law 7636
subst 7633 7629 7281 7635 7637
addS 7281 0
law 7639
subst 7568 7630 7627 7638 7640
refl 7564
law 7642
subst 7628 7564 7627 7641 7643
= 7274 193
= 7273 1
* 1 5930
+ 7647 5
+ 1 7648
* 17 7649
* 5 5908
+ 7651 17
+ 5 7652
* 112 7653
= 7654 1
* 17 7648
+ 70 7656
* 112 7652
+ 148 7658
= 7659 1
+ 7279 7656
+ 5906 7658
= 7662 7307
= 7658 1
* 17 7647
+ 7665 69
* 112 7651
+ 7667 348
= 7668 1
+ 7278 69
+ 7296 348
= 7671 7305
refl 7670
law 7673
subst 7672 69 5930 7552 7674
+ 1 348
= 7668 7676
= 7667 1
* 17 5930
* 1 7679
* 5 6624
= 7681 59
= 6624 1
* 5930 17
spec 7417 17 7418
* 69 17
= 6630 6424
refl 7686
law 7688
subst 7687 69 5930 7552 7689
= 1 6630
* 348 1
* 112 70
= 7692 7693
spec 6167 5 6168
spec 7694 17 7695
subst 7691 7686 7679 7696 7689
subst 7683 7686 7684 7690 7697
subst 7683 7684 7277 7685 7698
refl 7680
law 7700
subst 7682 7679 7277 7699 7701
* 7279 5930
spec 7395 5930 7396
* 70 5930
* 148 5908
= 7706 5909
refl 7705
law 7708
subst 7707 70 7279 7403 7709
= 1 7706
spec 7378 5930 7408
subst 7711 7705 7665 7712 7709
subst 7678 7705 7703 7710 7713
subst 7678 7703 7680 7704 7714
subst 7678 7680 7278 7702 7715
refl 7666
law 7717
subst 7677 7665 7278 7716 7718
subst 7669 7670 7294 7675 7719
+ 7651 1
* 112 7721
+ 7667 238
= 7722 7723
spec 6134 7647 6135
spec 7724 5 7725
subst 7664 7666 7294 7720 7726
refl 7661
law 7728
subst 7663 7656 7294 7727 7729
+ 1 7658
= 7659 7731
refl 7657
law 7733
subst 7732 70 7279 7403 7734
subst 7660 7661 7300 7730 7735
spec 6134 1 6135
spec 5280 7648 7737
subst 7655 7657 7300 7736 7738
subst 7655 7300 7281 7317 7739
= 7273 238
= 7272 1
+ 7648 1
+ 7652 5
= 7744 1
+ 7647 13
+ 7651 8
+ 5 7721
= 7747 7748
* 17 5933
+ 7750 8
+ 7750 1
+ 5 7752
= 7751 7753
all 7754
spec 34 7647 862
spec 7755 1 7756
spec 7749 5 7757
+ 7647 8
+ 7651 18
= 7760 7721
refl 7759
law 7762
subst 7761 8 13 5481 7763
+ 7652 1
+ 7651 25
= 7765 7766
+ 7750 5
+ 7768 1
= 7769 7751
all 7770
spec 23 7647 862
spec 7771 5 7772
spec 7767 1 7773
subst 7745 7759 7746 7764 7774
subst 7745 7746 7649 7758 7775
= 7272 13
= 7271 1
* 5 7288
* 17 7291
= 7780 1
+ 5 7647
spec 4582 7647 4583
* 5 7279
+ 5264 7784
* 17 5906
+ 5267 7786
= 7787 1
+ 5 7784
+ 17 7786
= 7790 25
= 7786 1
* 64 17
spec 6237 17 6238
* 59 17
* 69 112
= 7796 6424
refl 7795
law 7798
subst 7797 59 64 7371 7799
= 1 7796
spec 84 17 7381
subst 7801 7795 7784 7802 7799
subst 7792 7795 7793 7800 7803
subst 7792 7793 7647 7794 7804
refl 7789
law 7806
subst 7791 7784 7647 7805 7807
+ 1 7786
= 7787 7809
refl 7785
law 7811
subst 7810 5264 5 5290 7812
subst 7788 7789 7782 7808 7813
spec 5297 7279 5298
subst 7781 7785 7782 7814 7815
subst 7781 7782 7648 7783 7816
= 7271 70
refl 403
law 7819
subst 7818 402 7288 7522 7820
subst 7778 7779 7648 7817 7821
refl 404
law 7823
subst 7777 403 7648 7822 7824
subst 7742 7743 7649 7776 7825
refl 405
law 7827
subst 7741 404 7649 7826 7828
subst 7646 7650 7281 7740 7829
refl 406
law 7831
subst 7645 405 7281 7830 7832
subst 7275 7627 7564 7644 7833
subst 7275 7564 7282 7626 7834
subst 7275 7282 408 7563 7835
gen 7836
gen 7837
gen 7838
mp 412 7269 7839
intro 7840
* 1515 5
* 7219 1
s 7843
= 7842 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 58 364
imp 7852 89
all 7853
spec 3254 193 862
spec 220 1 862
mp 220 7855 7856
= 113 127
imp 7858 89
all 7859
imp 7860 89
imp 635 186
imp 3082 7862
spec 6914 17 6915
spec 7863 112 7864
+ 193 5
= 7866 17
spec 421 5 862
+ 6 17
= 7869 1
+ 51 13
+ 168 5
= 1 7872
= 7872 1
+ 51 17
+ 7875 5
= 7876 1
+ 51 18
= 7878 216
refl 6767
law 7880
subst 7879 8 13 5481 7881
+ 7875 1
+ 51 25
= 7883 7884
spec 7326 5 7327
spec 7885 1 7886
subst 7877 6767 7871 7882 7887
= 7872 13
= 168 1
+ 5 51
spec 4582 51 4583
+ 17 51
= 1 7893
= 7893 1
+ 5 0
s 7896
+ 17 0
s 7898
= 7899 193
add0 5
law 7901
refl 7897
law 7903
subst 7900 7896 5 7902 7904
addS 5 0
law 7906
subst 7895 7897 6 7905 7907
refl 7891
law 7909
subst 7894 7891 6 7908 7910
subst 7890 7891 5432 7892 7911
refl 7
law 7913
subst 7889 6 5432 7912 7914
subst 7874 7324 7871 7888 7915
subst 7873 7 7871 7916 7914
+ 216 5
spec 7326 1 7327
spec 7325 5 7919
= 7869 42
= 6 1
+ 1 51
spec 15 1 862
spec 14 51 7924
= 1 7891
= 7891 1
+ 1 0
s 7928
= 7897 193
add0 1
law 7931
refl 7929
law 7933
subst 7930 7928 1 7932 7934
addS 1 0
law 7936
subst 7927 7929 193 7935 7937
refl 7923
law 7939
subst 7926 7923 193 7938 7940
subst 7922 7923 216 7925 7941
refl 7866
law 7943
subst 7921 193 216 7942 7944
subst 7870 7918 7871 7920 7945
subst 7870 7871 7 7917 7946
subst 7870 7 17 862 7947
mp 7867 7868 7948
intro 7949
mp 423 7865 7950
mp 7861 7951 862
mp 4604 7857 7952
* 1824 5
s 7190
= 7954 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
* 1515 1
* 1514 1514
* 1514 7964
s 7965
= 7963 7966
imp 7967 89
all 7968
= 216 1514
imp 7970 89
all 7971
imp 7972 89
spec 346 380 862
= 216 568
imp 7975 89
all 7976
imp 7977 89
imp 229 7978
imp 4781 7979
spec 236 168 862
spec 7980 364 7981
mp 4777 7982 4812
mp 3293 7983 862
mp 7973 7974 7984
* 563 690
s 7986
* 7987 5
s 7173
= 7988 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
* 561 17
* 561 1823
* 7997 7998
+ 7999 5
* 1824 8000
= 8001 7955
imp 8002 89
all 8003
imp 8004 89
* 283 5
* 283 1514
* 8006 8007
+ 8008 1
spec 7994 8009 862
* 1515 8009
* 7219 8008
s 8012
= 8011 8013
spec 8003 8008 862
= 8001 1
* 1515 8008
+ 8017 7963
* 1824 7999
+ 8019 7954
= 8020 1
+ 8017 7966
* 1823 1823
* 1823 8023
s 8024
+ 8019 8025
= 8026 1
* 513 8008
s 8028
+ 8017 8029
* 1559 7999
s 8031
+ 8019 8032
= 8033 1
+ 1515 513
* 8035 8008
s 8036
+ 1824 1559
* 8038 7999
s 8039
* 1 7999
s 8041
= 8040 8042
= 1 7189
= 7189 1
+ 283 168
* 8046 512
s 8047
+ 561 283
* 8049 519
s 8050
= 8051 1
+ 1514 513
s 8053
= 1 8038
+ 1824 1
+ 1823 1
s 8057
= 8056 8058
spec 11 1514 862
spec 8059 513 8060
refl 8035
law 8062
subst 8055 8035 8054 8061 8063
= 8051 193
* 8049 1
+ 571 288
= 8066 8067
+ 563 5
* 8069 1
+ 4022 59
= 8070 8071
all 8072
spec 80 283 862
spec 8073 168 8074
spec 8068 512 8075
refl 8048
law 8077
subst 8065 8047 8053 8076 8078
subst 8052 8054 8035 8064 8079
* 1 519
s 8081
= 7189 8082
+ 283 17
s 8084
= 1 8049
addS 283 17
law 8087
refl 8046
law 8089
subst 8086 8046 8085 8088 8090
= 563 193
+ 561 112
= 1 8093
refl 8084
law 8095
subst 8094 8084 127 862 8096
refl 561
law 8098
subst 8092 127 8084 8097 8099
subst 5444 8085 8046 8091 8100
refl 7219
law 8102
subst 8083 561 8046 8101 8103
subst 8045 8048 8035 8080 8104
subst 8044 7219 8035 8105 8103
refl 8037
law 8107
subst 8043 8035 7219 8106 8108
+ 8017 8028
s 8110
+ 8019 8031
s 8112
= 8113 193
= 1 8039
* 8038 1
* 1824 1
* 1559 1
+ 8117 8118
= 8116 8119
+ 7987 5
* 8121 1
* 7987 1
+ 8123 59
= 8122 8124
all 8125
spec 80 1515 862
spec 8126 513 8127
spec 8120 8008 8128
refl 8036
law 8130
subst 8115 8036 8110 8129 8131
refl 8111
law 8133
subst 8114 8110 8036 8132 8134
addS 8017 8028
law 8136
subst 8034 8111 8037 8135 8137
subst 8034 8037 8013 8109 8138
+ 8019 193
= 8026 8140
= 1 8031
= 8031 1
* 168 8006
* 512 8007
* 8144 8145
* 519 7998
* 1 8147
= 8148 8024
* 283 7997
= 1 8150
= 8150 1
* 168 5
* 283 8153
* 283 17
* 561 8155
= 8156 571
refl 8154
law 8158
subst 8157 8153 512 862 8159
+ 7651 5906
+ 5930 8161
+ 5 8162
= 1 8156
= 8156 1
+ 5 5930
* 6075 8166
* 5413 5913
= 8168 1
+ 8166 8161
+ 5913 1
+ 17 7343
= 8171 8172
spec 5170 5930 5171
spec 8173 8161 8174
* 51 8166
* 112 8166
+ 8176 8177
* 51 5913
* 127 5913
+ 8179 8180
= 8181 1
+ 8166 8177
+ 5913 8180
= 8184 8171
= 8180 1
+ 5906 7651
+ 1 5931
= 7311 8188
spec 15 5906 862
spec 8189 7651 8190
* 112 5930
+ 148 8192
* 127 5908
+ 146 8194
= 8195 1
+ 5906 8192
+ 5931 8194
= 8198 7311
= 8194 1
* 5 348
* 17 5901
= 8202 70
refl 8201
law 8204
subst 8203 348 5908 6329 8205
* 5906 17
* 5931 1
* 17 5777
= 8208 8209
spec 7379 112 7380
spec 8210 17 8211
* 148 17
* 146 112
= 8214 6424
refl 8213
law 8216
subst 8215 148 5906 6665 8217
= 1 8214
* 146 1
* 127 70
= 8220 8221
spec 6640 5 6641
spec 8222 17 8223
subst 8219 8213 8192 8224 8217
subst 8200 8213 8207 8218 8225
subst 8200 8207 8201 8212 8226
subst 8200 8201 7651 8206 8227
refl 8197
law 8229
subst 8199 8192 7651 8228 8230
+ 1 8194
= 8195 8232
refl 8193
law 8234
subst 8233 148 5906 6665 8235
subst 8196 8197 8187 8231 8236
* 127 25
+ 146 5777
= 8238 8239
* 364 8
+ 5779 5429
= 8241 8242
all 8243
spec 74 112 862
spec 8244 5 8245
spec 8240 5930 8246
subst 8186 8193 8187 8237 8247
subst 8186 8187 8161 8191 8248
refl 8183
law 8250
subst 8185 8177 8161 8249 8251
+ 1 8180
= 8181 8253
= 8179 1
* 51 5930
+ 717 8256
+ 1484 6711
= 8258 1
+ 5 8256
+ 17 6711
= 8261 25
spec 56 5930 862
refl 8260
law 8264
subst 8262 8256 5930 8263 8265
+ 1 6711
= 8258 8267
refl 8257
law 8269
subst 8268 717 5 6725 8270
subst 8259 8260 8166 8266 8271
spec 6732 5930 6738
subst 8255 8257 8166 8272 8273
refl 8178
law 8275
subst 8254 8176 8166 8274 8276
subst 8182 8183 8170 8252 8277
spec 6833 8166 6834
subst 8169 8178 8170 8278 8279
subst 8169 8170 8163 8175 8280
* 6075 8153
* 5413 8155
= 8283 6831
= 8155 1
* 7875 5
* 6075 17
= 8287 1
+ 717 69
+ 1484 348
= 8290 1
+ 5 69
+ 17 348
= 8293 25
refl 8292
law 8295
subst 8294 69 5930 7552 8296
= 8290 7676
refl 8289
law 8299
subst 8298 717 5 6725 8300
subst 8291 8292 8166 8297 8301
= 6812 6815
spec 5436 17 5437
spec 8303 5 8304
subst 8288 8289 8166 8302 8305
= 8155 7279
= 283 1
spec 2865 51 2866
= 1 6283
= 6283 1
= 6288 193
add0 17
law 8313
refl 7899
law 8315
subst 8312 7898 17 8314 8316
addS 17 0
law 8318
subst 8311 7899 168 8317 8319
refl 7893
law 8321
subst 8310 7893 168 8320 8322
subst 8308 7893 7875 8309 8323
refl 8153
law 8325
subst 8307 168 7875 8324 8326
subst 8285 8286 8166 8306 8327
refl 8282
law 8329
subst 8284 8153 8166 8328 8330
* 1 8155
= 8156 8332
subst 8333 283 6075 6301 8159
subst 8165 8282 8167 8331 8334
subst 8165 8167 8163 8281 8335
subst 8164 8154 8163 8336 8159
+ 5 5906
* 7875 8338
+ 17 5931
* 6075 8340
= 8341 1
+ 5930 7651
+ 8338 8343
+ 5908 7750
+ 8340 8345
= 8346 1
+ 5906 8343
+ 5 8348
+ 5931 8345
+ 17 8350
= 8351 25
= 8350 1
+ 5930 8187
+ 5931 7750
+ 5908 8355
= 8356 7343
refl 8354
law 8358
subst 8357 8187 8161 8191 8359
+ 5931 7343
+ 5908 7311
= 8361 8362
+ 6046 8
+ 6046 1
+ 5 8365
= 8364 8366
all 8367
spec 34 5906 862
spec 8368 5930 8369
spec 8363 7651 8370
subst 8353 8354 8162 8360 8371
refl 8349
law 8373
subst 8352 8348 8162 8372 8374
+ 8340 1
+ 17 7311
= 8376 8377
spec 5170 5906 5171
spec 8378 8343 8379
subst 8347 8349 8163 8375 8380
* 51 8338
* 17 8338
+ 8382 8383
* 51 8340
* 112 8340
+ 8385 8386
= 8387 1
+ 8338 8383
+ 8340 8386
= 8390 8376
= 8386 1
+ 69 7786
* 112 5931
+ 348 8394
= 8395 1
+ 5930 7786
+ 5908 8394
= 8398 7343
= 8394 1
* 5930 112
spec 7417 112 7418
* 348 127
= 8403 5769
refl 7796
law 8405
subst 8404 69 5930 7552 8406
= 1 8403
spec 7694 112 7695
subst 8408 7796 7786 8409 8406
subst 8400 7796 8401 8407 8410
subst 8400 8401 7651 8402 8411
refl 8397
law 8413
subst 8399 7786 7651 8412 8414
+ 1 8394
= 8395 8416
refl 8393
law 8418
subst 8417 69 5930 7552 8419
subst 8396 8397 8343 8415 8420
* 112 25
+ 348 238
= 8422 8423
spec 6134 5 6135
spec 8424 5906 8425
subst 8392 8393 8343 8421 8426
refl 8389
law 8428
subst 8391 8383 8343 8427 8429
+ 1 8386
= 8387 8431
= 8385 1
+ 717 7454
* 51 5931
+ 1484 8435
= 8436 1
+ 5 7454
+ 17 8435
= 8439 25
spec 56 5906 862
refl 8438
law 8442
subst 8440 7454 5906 8441 8443
+ 1 8435
= 8436 8445
refl 8434
law 8447
subst 8446 717 5 6725 8448
subst 8437 8438 8338 8444 8449
spec 6732 5906 6738
subst 8433 8434 8338 8450 8451
refl 8384
law 8453
subst 8432 8382 8338 8452 8454
subst 8388 8389 8344 8430 8455
spec 8303 8338 8304
subst 8342 8384 8344 8456 8457
subst 8342 8344 8163 8381 8458
* 7875 8006
* 6075 7997
= 8461 6812
= 7997 1
* 6075 5
* 5413 17
= 8465 1
+ 717 148
+ 1484 146
= 8468 1
+ 5 148
+ 17 146
= 8471 25
refl 8470
law 8473
subst 8472 148 5906 6665 8474
+ 1 146
= 8468 8476
refl 8467
law 8478
subst 8477 717 5 6725 8479
subst 8469 8470 8338 8475 8480
spec 6833 5 6834
subst 8466 8467 8338 8481 8482
= 7997 7279
refl 8006
law 8485
subst 8484 283 6075 6301 8486
subst 8463 8464 8338 8483 8487
refl 8460
law 8489
subst 8462 8006 8338 8488 8490
* 1 7997
= 8150 8492
refl 8144
law 8494
subst 8493 168 7875 8324 8495
subst 8152 8460 8339 8491 8496
subst 8152 8339 8163 8459 8497
subst 8152 8163 8154 8337 8498
subst 8152 8154 1514 8160 8499
subst 8151 8144 1514 8500 8495
* 1823 1
= 8502 8024
= 1 8147
= 8147 1
* 512 283
* 8506 1514
* 519 561
* 8508 1823
* 1 1823
= 8509 8510
* 519 1
= 8512 8081
spec 66 512 862
spec 8513 283 8514
refl 8507
law 8516
subst 8511 8506 1514 8515 8517
= 1 8509
* 8508 1
* 519 571
= 8520 8521
* 690 5
* 8523 1
* 690 59
= 8524 8525
all 8526
spec 86 512 862
spec 8527 283 8528
spec 8522 1514 8529
subst 8519 8507 8145 8530 8517
subst 8505 8507 7964 8518 8531
refl 8145
law 8533
subst 8504 8145 7964 8532 8534
refl 7965
law 8536
subst 8503 7964 8145 8535 8537
subst 8149 1514 8144 8501 8538
* 7997 1
* 1559 8540
* 8150 8512
= 8541 8542
* 4886 59
* 690 1
* 568 8545
= 8544 8546
all 8547
* 4018 59
* 732 70
= 8549 8550
all 8551
all 8552
spec 354 168 862
spec 8553 512 8554
spec 8548 8006 8555
spec 8543 8007 8556
subst 8143 8146 7965 8539 8557
refl 8028
law 8559
subst 8142 8028 7965 8558 8560
refl 8022
law 8562
subst 8141 7965 8028 8561 8563
subst 8027 8030 8013 8139 8564
+ 8019 1
= 8020 8566
refl 8018
law 8568
subst 8567 7963 7966 862 8569
subst 8021 8022 8013 8565 8570
+ 7999 1
* 1824 8572
+ 8019 8117
= 8573 8574
* 7987 8
+ 7988 8123
= 8576 8577
all 8578
spec 74 1515 862
spec 8579 8008 8580
spec 8575 1 8581
subst 8016 8018 8013 8571 8582
mp 8014 8015 8583
intro 8584
mp 8005 8010 8585
intro 8586
mp 7996 862 8587
intro 8588
gen 8589
mp 7969 7985 8590
intro 8591
dne 8592
mp 7962 862 8593
intro 8594
gen 8595
mp 7854 7953 8596
intro 8597
dne 8598
mp 7851 862 8599
intro 8600
gen 8601
mp 378 862 8602
intro 8603
dne 8604
intro 8605
intro 8606
intro 8607
intro 8608
gen 8609
gen 8610
gen 8611
gen 8612
mp 401 7841 8613
intro 8614
* 5901 69
= 8616 1
* 112 83
* 112 69
* 127 8619
= 8620 1
* 112 6236
* 146 148
= 1 8623
spec 8222 70 8223
refl 350
law 8626
subst 8624 350 8622 8625 8627
= 8620 5777
= 8619 1
* 17 148
= 1 8631
= 8631 1
= 8631 70
refl 6236
law 8635
subst 8634 70 7279 7403 8636
subst 8633 7784 7647 7805 8637
subst 8632 6236 7647 8638 8636
* 17 64
= 8192 1
* 1 69
= 8201 59
refl 8642
law 8644
subst 8643 69 5930 7552 8645
* 7279 5
spec 7395 5 7396
* 70 5
= 8213 7279
refl 8649
law 8651
subst 8650 70 7279 7403 8652
= 1 8213
spec 7378 5 7408
subst 8654 8649 8640 8655 8652
subst 8641 8649 8647 8653 8656
subst 8641 8647 8642 8648 8657
subst 8641 8642 7647 8646 8658
= 8619 238
refl 83
law 8661
subst 8660 59 64 7371 8662
subst 8630 8640 7647 8659 8663
subst 8630 7647 6236 8639 8664
refl 8618
law 8666
subst 8629 83 6236 8665 8667
subst 8621 8622 350 8628 8668
spec 6639 59 6642
subst 8617 8618 350 8669 8670
gen 8671
gen 8672
gen 8673
gen 8674
mp 355 8615 8675
intro 8676
spec 337 1 862
mp 229 8678 862
* 168 1
* 17 7276
s 8681
= 8680 8682
imp 8683 89
all 8684
imp 8685 89
s 59
* 6 8687
= 8688 341
spec 8684 8687 862
s 64
* 193 8691
* 1 1
* 1 8693
s 8694
= 8692 8695
subst 3566 5 193 862 3568
s 6
* 6 5
s 8699
* 8698 8700
= 8701 1
+ 8693 8694
+ 8693 8703
+ 8693 8704
+ 1 8705
+ 1 8706
+ 1 8707
+ 51 8708
+ 51 8709
* 193 193
* 193 8711
s 8712
* 6 6
* 6 8714
s 8715
= 1 8716
= 8716 1
+ 8709 51
+ 339 340
+ 339 8720
+ 339 8721
+ 5 8722
+ 5 8723
+ 5 8724
+ 51 8725
+ 8726 51
= 8727 1
+ 8708 51
+ 51 8729
+ 8725 51
+ 51 8731
= 8732 216
= 8731 1
+ 51 8707
+ 1 8735
spec 6768 8707 6770
+ 8707 51
+ 1 8738
+ 8724 51
+ 5 8740
= 8741 8
= 8740 1
+ 51 8706
+ 1 8744
spec 6768 8706 6770
+ 8706 51
+ 1 8747
+ 8723 51
+ 5 8749
= 8750 8
= 8749 1
+ 51 8705
+ 1 8753
spec 6768 8705 6770
+ 8705 51
+ 1 8756
+ 8722 51
+ 5 8758
= 8759 8
= 8758 1
+ 51 8704
+ 8693 8762
+ 339 216
+ 339 1
+ 51 8765
= 8764 8766
+ 7276 8
+ 7276 1
+ 5 8769
= 8768 8770
all 8771
spec 34 8693 862
spec 8772 51 8773
spec 8767 8704 8774
+ 8704 51
+ 8693 8776
+ 8721 51
+ 339 8778
= 8779 8765
= 8778 1
+ 51 8703
+ 8693 8782
spec 8767 8703 8774
+ 8703 51
+ 8693 8785
+ 8720 51
+ 339 8787
= 8788 8765
= 8787 1
+ 51 8694
+ 8693 8791
spec 8767 8694 8774
+ 8694 51
+ 8693 8794
+ 340 51
+ 339 8796
= 8797 8765
+ 340 1
+ 1 340
= 8799 8800
spec 15 8694 862
spec 8801 51 8802
refl 8795
law 8804
subst 8798 8794 8791 8803 8805
+ 8720 1
+ 339 8799
= 8807 8808
+ 7276 5
+ 8810 1
= 8811 8768
all 8812
spec 23 8693 862
spec 8813 8694 8814
spec 8809 51 8815
subst 8790 8795 8792 8806 8816
subst 8790 8792 8782 8793 8817
refl 8786
law 8819
subst 8789 8785 8782 8818 8820
+ 8721 1
+ 339 8807
= 8822 8823
spec 8813 8703 8814
spec 8824 51 8825
subst 8781 8786 8783 8821 8826
subst 8781 8783 8762 8784 8827
refl 8777
law 8829
subst 8780 8776 8762 8828 8830
+ 8722 1
+ 339 8822
= 8832 8833
spec 8813 8704 8814
spec 8834 51 8835
subst 8761 8777 8763 8831 8836
subst 8761 8763 8753 8775 8837
refl 8757
law 8839
subst 8760 8756 8753 8838 8840
+ 8723 1
+ 5 8832
= 8842 8843
spec 22 8705 5213
spec 8844 51 8845
subst 8752 8757 8754 8841 8846
subst 8752 8754 8744 8755 8847
refl 8748
law 8849
subst 8751 8747 8744 8848 8850
+ 8724 1
+ 5 8842
= 8852 8853
spec 22 8706 5213
spec 8854 51 8855
subst 8743 8748 8745 8851 8856
subst 8743 8745 8735 8746 8857
refl 8739
law 8859
subst 8742 8738 8735 8858 8860
+ 8725 1
+ 5 8852
= 8862 8863
spec 22 8707 5213
spec 8864 51 8865
subst 8734 8739 8736 8861 8866
subst 8734 8736 8709 8737 8867
refl 8730
law 8869
subst 8733 8729 8709 8868 8870
+ 8726 1
+ 51 8862
= 8872 8873
spec 7326 8708 7327
spec 8874 51 8875
subst 8728 8730 8710 8871 8876
s 8709
= 1 8727
+ 8709 0
s 8880
+ 8726 0
s 8882
= 8883 193
add0 8709
law 8885
refl 8881
law 8887
subst 8884 8880 8709 8886 8888
addS 8709 0
law 8890
subst 8728 8881 8878 8889 8891
refl 8719
law 8893
subst 8879 8719 8878 8892 8894
= 8716 193
= 8715 1
+ 1 8693
+ 1 8898
+ 51 8899
* 216 8900
+ 5 339
+ 5 8902
+ 51 8903
* 5432 8904
= 8905 1
+ 1 8704
+ 8900 8907
+ 5 8721
+ 8904 8909
= 8910 1
+ 8899 8907
+ 51 8912
+ 8903 8909
+ 51 8914
= 8915 216
= 8914 1
+ 8898 8907
+ 1 8918
+ 8902 8909
+ 5 8920
= 8921 8
= 8920 1
+ 8693 8907
+ 1 8924
+ 339 8909
+ 5 8926
= 8927 8
+ 339 8
+ 5 8765
= 8929 8930
spec 8772 1 8773
spec 8931 8704 8932
refl 8925
law 8934
subst 8928 8924 8706 8933 8935
+ 8902 1
= 8937 8930
spec 22 8693 5213
spec 8938 8907 8939
subst 8923 8925 8707 8936 8940
refl 8919
law 8942
subst 8922 8918 8707 8941 8943
+ 8903 1
+ 5 8937
= 8945 8946
spec 22 8898 5213
spec 8947 8907 8948
subst 8917 8919 8708 8944 8949
refl 8913
law 8951
subst 8916 8912 8708 8950 8952
+ 8904 1
+ 51 8945
= 8954 8955
spec 7326 8899 7327
spec 8956 8907 8957
subst 8911 8913 8709 8953 8958
* 51 8900
* 1 8900
+ 8960 8961
* 51 8904
* 5 8904
+ 8963 8964
= 8965 1
+ 8900 8961
+ 8904 8964
= 8968 8954
= 8964 1
* 1 8899
+ 52 8971
* 5 8903
+ 5264 8973
= 8974 1
+ 1 8971
+ 5 8973
= 8977 8
= 8973 1
* 1 8898
+ 8693 8980
* 5 8902
+ 339 8982
= 8983 8765
* 5 8
+ 339 59
= 8985 8986
spec 73 1 5318
spec 8987 8693 8988
refl 8981
law 8990
subst 8984 8980 8703 8989 8991
spec 8987 8898 8988
subst 8979 8981 8704 8992 8993
refl 8976
law 8995
subst 8978 8971 8704 8994 8996
+ 1 8973
= 8974 8998
refl 8972
law 9000
subst 8999 52 1 5326 9001
subst 8975 8976 8907 8997 9002
spec 5333 8899 5334
subst 8970 8972 8907 9003 9004
refl 8967
law 9006
subst 8969 8961 8907 9005 9007
+ 1 8964
= 8965 9009
= 8963 1
* 51 8899
+ 7451 9012
* 51 8903
+ 7451 9014
= 9015 1
+ 51 9012
+ 51 9014
= 9018 216
= 9014 1
* 51 8898
+ 55 9021
* 51 8902
+ 717 9023
= 9024 1
+ 1 9021
+ 5 9023
= 9027 8
= 9023 1
* 51 8693
+ 55 9030
* 51 339
+ 717 9032
= 9033 1
+ 1 9030
+ 5 9032
= 9036 8
spec 56 8693 862
refl 9035
law 9039
subst 9037 9030 8693 9038 9040
+ 1 9032
= 9033 9042
refl 9031
law 9044
subst 9043 55 1 5836 9045
subst 9034 9035 8898 9041 9046
spec 6736 1 6737
spec 6735 8693 9048
subst 9029 9031 8898 9047 9049
refl 9026
law 9051
subst 9028 9021 8898 9050 9052
+ 1 9023
= 9024 9054
refl 9022
law 9056
subst 9055 55 1 5836 9057
subst 9025 9026 8899 9053 9058
spec 6735 8898 9048
subst 9020 9022 8899 9059 9060
refl 9017
law 9062
subst 9019 9012 8899 9061 9063
+ 1 9014
= 9015 9065
refl 9013
law 9067
subst 9066 7451 51 7466 9068
subst 9016 9017 8900 9064 9069
spec 7473 8899 7474
subst 9011 9013 8900 9070 9071
refl 8962
law 9073
subst 9010 8960 8900 9072 9074
subst 8966 8967 8908 9008 9075
spec 5436 1 5437
spec 5435 8900 9077
subst 8906 8962 8908 9076 9078
subst 8906 8908 8709 8959 9079
* 216 8711
* 5432 8714
= 9082 5433
= 8714 1
* 216 216
* 5432 5432
= 9086 1
+ 216 8898
spec 7325 8898 7919
* 1 216
+ 7471 9090
* 51 5432
* 5 5432
+ 9092 9093
= 9094 1
+ 216 9090
+ 5432 9093
= 9097 7324
= 9093 1
+ 52 8693
+ 5264 339
+ 1 339
= 9101 9102
refl 9100
law 9104
subst 9103 52 1 5326 9105
spec 5333 1 5334
subst 9099 9100 8898 9106 9107
refl 9096
law 9109
subst 9098 9090 8898 9108 9110
+ 1 9093
= 9094 9112
= 9092 1
+ 7451 717
= 9115 1
+ 51 55
+ 51 717
= 9118 216
refl 9117
law 9120
subst 9119 55 1 5836 9121
+ 1 717
= 9115 9123
refl 7472
law 9125
subst 9124 7451 51 7466 9126
subst 9116 9117 216 9122 9127
spec 7473 1 7474
subst 9114 7472 216 9128 9129
refl 9091
law 9131
subst 9113 7471 216 9130 9132
subst 9095 9096 9088 9111 9133
spec 5435 216 9077
subst 9087 9091 9088 9134 9135
subst 9087 9088 8900 9089 9136
* 216 193
* 5432 6
= 9139 5433
refl 9138
law 9141
subst 9140 193 216 7942 9142
* 1 6
= 8714 9144
refl 8711
law 9146
subst 9145 193 216 7942 9147
subst 9084 9138 9085 9143 9148
subst 9084 9085 8900 9137 9149
refl 9081
law 9151
subst 9083 8711 8900 9150 9152
* 1 8714
= 8715 9154
refl 8712
law 9156
subst 9155 193 216 7942 9157
subst 8897 9081 8901 9153 9158
subst 8897 8901 8709 9080 9159
refl 8713
law 9161
subst 8896 8712 8709 9160 9162
subst 8718 8878 8719 8895 9163
subst 8718 8719 8710 8877 9164
subst 8717 8713 8710 9165 9162
+ 51 216
+ 51 8898
* 9167 9168
+ 51 5432
+ 51 8902
* 9170 9171
= 9172 1
+ 1 8907
+ 51 9174
+ 9168 9175
+ 5 8909
+ 51 9177
+ 9171 9178
= 9179 1
+ 8898 9175
+ 51 9181
+ 8902 9178
+ 51 9183
= 9184 216
= 9183 1
+ 8693 9175
+ 1 9187
+ 339 9178
+ 5 9189
= 9190 8
= 9189 1
+ 8693 9174
+ 51 9193
+ 339 9177
+ 51 9195
= 9196 216
= 9195 1
spec 8931 8907 8932
subst 9198 8925 8707 8936 9199
refl 9194
law 9201
subst 9197 9193 8707 9200 9202
spec 8767 9174 8774
subst 9192 9194 8735 9203 9204
refl 9188
law 9206
subst 9191 9187 8735 9205 9207
spec 8938 9175 8939
subst 9186 9188 8736 9208 9209
subst 9186 8736 8709 8737 9210
refl 9182
law 9212
subst 9185 9181 8709 9211 9213
+ 9171 1
+ 51 8937
= 9215 9216
spec 7326 8898 7327
spec 9217 9175 9218
subst 9180 9182 8710 9214 9219
* 51 9168
* 216 9168
+ 9221 9222
* 51 9171
* 5432 9171
+ 9224 9225
= 9226 1
+ 9168 9222
+ 9171 9225
= 9229 9215
= 9225 1
+ 1 8703
+ 9168 9232
+ 5 8720
+ 9171 9234
= 9235 1
+ 8898 9232
+ 51 9237
+ 8902 9234
+ 51 9239
= 9240 216
= 9239 1
+ 8693 9232
+ 1 9243
+ 339 9234
+ 5 9245
= 9246 8
spec 8931 8703 8932
refl 9244
law 9249
subst 9247 9243 8907 9248 9250
spec 8938 9232 8939
subst 9242 9244 9174 9251 9252
refl 9238
law 9254
subst 9241 9237 9174 9253 9255
spec 9217 9232 9218
subst 9236 9238 9175 9256 9257
* 1 9168
+ 9221 9259
* 5 9171
+ 9224 9261
= 9262 1
+ 9168 9259
+ 9171 9261
= 9265 9215
= 9261 1
+ 52 8980
+ 5264 8982
= 9269 1
+ 1 8980
+ 5 8982
= 9272 8
refl 9271
law 9274
subst 9273 8980 8703 8989 9275
+ 1 8982
= 9269 9277
refl 9268
law 9279
subst 9278 52 1 5326 9280
subst 9270 9271 9232 9276 9281
spec 5333 8898 5334
subst 9267 9268 9232 9282 9283
refl 9264
law 9285
subst 9266 9259 9232 9284 9286
+ 1 9261
= 9262 9288
= 9224 1
+ 7451 9021
+ 7451 9023
= 9292 1
+ 51 9021
+ 51 9023
= 9295 216
refl 9294
law 9297
subst 9296 9021 8898 9050 9298
= 9292 9054
refl 9291
law 9301
subst 9300 7451 51 7466 9302
subst 9293 9294 9168 9299 9303
spec 7473 8898 7474
subst 9290 9291 9168 9304 9305
refl 9260
law 9307
subst 9289 9221 9168 9306 9308
subst 9263 9264 9233 9287 9309
spec 5435 9168 9077
subst 9231 9260 9233 9310 9311
subst 9231 9233 9175 9258 9312
refl 9228
law 9314
subst 9230 9222 9175 9313 9315
+ 1 9225
= 9226 9317
refl 9223
law 9319
subst 9318 9221 9168 9306 9320
subst 9227 9228 9176 9316 9321
* 9170 1
+ 55 5433
= 9323 9324
spec 5436 216 5437
spec 9325 9168 9326
subst 9173 9223 9176 9322 9327
subst 9173 9176 8710 9220 9328
* 193 1
s 9330
* 9167 9331
* 9170 8700
= 9333 9323
= 8700 1
+ 8898 51
+ 8902 51
= 9337 1
+ 51 8693
+ 1 9339
spec 6768 8693 6770
+ 8693 51
+ 1 9342
+ 339 51
+ 5 9344
= 9345 8
= 8765 9102
spec 15 8693 862
spec 9347 51 9348
refl 9343
law 9350
subst 9346 9342 9339 9349 9351
spec 8938 51 8939
subst 9338 9343 9340 9352 9353
subst 9338 9340 9168 9341 9354
s 8898
= 1 9337
+ 8898 0
s 9358
+ 8902 0
s 9360
= 9361 193
add0 8898
law 9363
refl 9359
law 9365
subst 9362 9358 8898 9364 9366
addS 8898 0
law 9368
subst 9338 9359 9356 9367 9369
refl 9336
law 9371
subst 9357 9336 9356 9370 9372
= 8700 193
= 8699 1
* 216 1
* 5432 5
= 9377 1
+ 55 8693
+ 717 339
= 9380 9102
refl 9379
law 9382
subst 9381 55 1 5836 9383
spec 5435 1 9077
subst 9378 9379 8898 9384 9385
= 8699 64
refl 9330
law 9388
subst 9387 193 216 7942 9389
subst 9375 9376 8898 9386 9390
refl 9331
law 9392
subst 9374 9330 8898 9391 9393
subst 9335 9356 9336 9373 9394
subst 9335 9336 9168 9355 9395
refl 9332
law 9397
subst 9334 9331 9168 9396 9398
* 1 8700
= 8701 9400
s 193
= 8698 1
+ 216 51
+ 5432 51
= 9405 1
+ 51 7923
+ 51 7891
= 9408 216
refl 9407
law 9410
subst 9409 7923 216 7925 9411
spec 7325 51 7919
subst 9406 9407 9167 9412 9413
s 216
= 1 9405
+ 216 0
s 9417
+ 5432 0
s 9419
= 9420 193
add0 216
law 9422
refl 9418
law 9424
subst 9421 9417 216 9423 9425
addS 216 0
law 9427
subst 9406 9418 9415 9426 9428
refl 9404
law 9430
subst 9416 9404 9415 9429 9431
= 8698 193
refl 9402
law 9434
subst 9433 193 216 7942 9435
subst 9403 9415 9404 9432 9436
subst 9403 9404 9167 9414 9437
* 9402 9331
refl 9439
law 9440
subst 9401 9402 9167 9438 9441
subst 8702 9332 9169 9399 9442
subst 8702 9169 8710 9329 9443
subst 8702 8710 8713 9166 9444
subst 8696 193 5 8697 9445
mp 8689 8690 9446
intro 9447
mp 8686 862 9448
intro 9449
gen 9450
mp 196 8679 9451
intro 9452
dne 9453
intro 9454
gen 9455
mp 347 8677 9456
intro 9457
spec 198 1 862
= 0 1
imp 9460 89
imp 229 9461
spec 189 0 862
spec 9462 1 9463
mp 229 9464 862
subst 2047 1 0 862 2049
mp 9460 9465 9466
intro 9467
mp 192 9459 9468
intro 9469
gen 9470
mp 338 9458 9471
intro 9472
imp 316 89
all 9474
= 3827 17
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 616 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
* 193 5
spec 300 9486 862
spec 9485 17 9487
imp 624 89
all 9489
imp 9490 89
spec 9489 1 862
imp 3834 624
* 381 1
+ 9494 5
= 9495 512
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 1095 9500
imp 9501 89
imp 9502 1104
all 9503
= 309 519
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 307 9509
imp 9510 89
= 519 318
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 307 9516
imp 9517 89
imp 9511 9518
all 9519
all 9520
spec 329 112 862
spec 9521 17 9522
spec 9504 5 9523
spec 9493 1 9524
mp 316 9525 862
mp 325 9492 9526
intro 9527
mp 9491 862 9528
intro 9529
gen 9530
mp 9475 9488 9531
intro 9532
dne 9533
gen 9534
gen 9535
gen 9536
mp 336 9473 9537
intro 9538
mp 315 862 3957
intro 9540
dne 9541
mp 307 862 9542
mp 313 862 862
intro 9544
intro 9545
mp 315 862 9546
intro 9547
dne 9548
spec 464 1 862
= 364 1
= 1 3970
subst 9552 309 127 862 3981
subst 9551 309 318 3982 9553
mp 319 9550 9554
intro 9555
mp 466 862 9556
intro 9557
gen 9558
mp 312 9549 9559
intro 9560
dne 9561
mp 322 9543 9562
intro 9563
intro 9564
gen 9565
gen 9566
gen 9567
gen 9568
mp 330 9539 9569
intro 9570
= 289 168
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 287 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 299 9581
all 9582
= 7 168
imp 9584 89
all 9585
imp 9586 89
+ 8680 5
= 9588 0
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
ind 299
+ 58 0
= 9600 0
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 220 9605
imp 9606 89
spec 9596 0 862
mp 220 862 7856
* 193 0
+ 9610 0
= 9611 0
spec 9602 0 862
* 6 0
+ 9614 0
= 9615 1
mul0 193
law 9617
add0 9610
law 9619
subst 9616 9610 0 9618 9620
mp 9612 9613 9621
intro 9622
mp 9604 9609 9623
intro 9624
mp 9607 9608 9625
intro 9626
mp 9598 9599 9627
+ 571 5
= 9629 283
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 6937 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
mp 293 862 862
intro 9640
intro 9641
mp 295 862 9642
intro 9643
dne 9644
+ 4022 5
= 9646 561
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 7032 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
= 6 283
imp 9657 89
s 168
+ 9659 1
= 9660 561
imp 9661 89
all 9662
imp 9663 89
+ 571 168
= 9665 283
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
spec 9654 6 862
imp 7890 89
= 1880 5
imp 9675 89
all 9676
imp 9677 89
imp 9674 9678
imp 3153 9679
spec 210 6 862
spec 9680 283 9681
mp 3103 9682 862
mp 9658 9683 862
mp 9664 862 9684
+ 288 6
= 9686 168
spec 9667 1 862
+ 568 168
= 9689 1
s 289
s 4004
= 9692 193
refl 9691
law 9694
subst 9693 289 17 862 9695
addS 288 5
law 9697
subst 9690 9691 168 9696 9698
mp 9687 9688 9699
intro 9700
mp 9669 9685 9701
intro 9702
mp 9672 9673 9703
intro 9704
mp 9656 862 9705
intro 9706
+ 571 0
= 9708 283
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 4781 9713
imp 9714 89
spec 9654 0 862
spec 220 112 862
mp 4781 862 9717
* 283 193
+ 9719 0
= 9720 168
spec 9710 193 862
+ 4452 0
= 9723 1
+ 288 283
= 4292 1
+ 64 1
+ 64 168
= 9727 9728
= 1 561
= 1 168
refl 6
law 9732
subst 9731 6 283 862 9733
refl 283
law 9735
subst 9730 283 6 9734 9736
+ 58 6
refl 9738
law 9739
subst 9729 6 283 9737 9740
subst 9726 9686 168 9699 9741
mulS 283 1
law 9743
add0 9719
law 9745
subst 9724 9719 9725 9744 9746
subst 9724 9725 168 9742 9747
mp 9721 9722 9748
intro 9749
mp 9712 9718 9750
intro 9751
mp 9715 9716 9752
intro 9753
mp 9656 862 9754
intro 9755
mp 9658 9707 9756
intro 9757
dne 9758
mp 9656 862 9759
intro 9760
gen 9761
mp 292 9645 9762
intro 9763
dne 9764
intro 9765
mp 295 862 4181
intro 9767
dne 9768
mp 287 9766 9769
mp 9639 862 9770
intro 9771
gen 9772
mp 298 862 9773
intro 9774
dne 9775
intro 9776
gen 9777
mp 9583 9628 9778
gen 9779
mp 301 9571 9780
intro 9781
= 8 283
imp 9783 89
all 9784
imp 9785 89
imp 9786 268
imp 229 9787
all 9788
imp 9789 272
imp 9790 89
imp 9791 89
imp 229 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 280 9797
all 9798
= 8 0
imp 9800 89
all 9801
imp 9802 89
imp 9803 268
imp 229 9804
all 9805
imp 9806 200
imp 9807 89
imp 9808 89
imp 229 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
ind 280
= 59 168
imp 9816 89
all 9817
imp 9818 89
imp 9803 9819
imp 229 9820
all 9821
imp 102 89
imp 9822 9823
imp 9824 89
imp 9825 89
imp 220 9826
imp 9827 89
spec 9812 193 862
= 216 0
imp 9830 89
all 9831
imp 9832 89
spec 181 0 862
imp 108 229
imp 225 9835
all 9836
spec 125 51 862
spec 9837 1 9838
spec 9836 0 9839
mp 229 9840 862
mp 9803 9841 862
mp 9833 9834 9842
intro 9843
dne 9844
intro 9845
intro 9846
gen 9847
mp 9822 862 9848
mp 102 9849 3809
intro 9850
mp 9825 9609 9851
intro 9852
mp 9828 9829 9853
intro 9854
mp 9814 9815 9855
= 8 561
imp 9857 89
all 9858
imp 9859 89
imp 9860 268
imp 229 9861
all 9862
imp 635 89
imp 9863 9864
imp 9865 89
imp 9866 89
imp 229 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
* 5 168
= 216 9873
imp 9874 89
all 9875
imp 9876 89
* 17 283
= 59 9878
imp 9879 89
all 9880
imp 9881 89
imp 9786 9882
imp 229 9883
all 9884
= 113 9873
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9885 9890
imp 9891 89
imp 9892 89
imp 9877 9893
imp 9894 89
spec 9870 9144 862
= 216 168
imp 9897 89
all 9898
imp 9899 89
spec 236 1 862
spec 235 6 9901
mp 229 9902 862
spec 220 5 862
mp 9900 9903 9904
mp 9877 862 9905
imp 9731 89
= 70 112
imp 9908 89
all 9909
imp 9910 89
= 70 148
imp 9912 89
all 9913
imp 9914 89
imp 9911 9915
spec 249 1 862
spec 248 5 9917
spec 9916 168 9918
imp 363 416
imp 229 9920
spec 9921 1 862
mp 229 9922 862
spec 251 17 1999
spec 209 168 1997
mp 9786 9925 862
mp 9907 9926 862
mp 287 9924 9927
mp 264 9923 9928
mp 268 9919 9929
mp 9882 862 9930
intro 9931
= 64 9873
spec 9880 5 862
= 7279 9878
subst 2047 1 168 862 2049
* 1 283
= 288 9937
spec 66 168 862
spec 9938 5 9939
subst 9935 168 1 9936 9940
mp 9933 9934 9941
intro 9942
mp 9882 862 9943
intro 9944
mp 9907 9932 9945
intro 9946
dne 9947
intro 9948
intro 9949
gen 9950
mp 9885 862 9951
= 8 9873
imp 9953 89
all 9954
imp 9955 89
spec 2857 1 2858
spec 4722 9144 9957
mp 121 9958 862
spec 259 1 862
spec 258 6 9960
mp 9900 9961 9904
mp 9956 9959 9962
mp 9889 9952 9963
intro 9964
mp 9892 9906 9965
intro 9966
mp 9895 9896 9967
intro 9968
intro 9969
mp 121 862 862
intro 9971
intro 9972
mp 273 862 9973
intro 9974
dne 9975
mp 121 9970 9976
intro 9977
mp 271 862 862
intro 9979
intro 9980
mp 273 862 9981
intro 9982
dne 9983
mp 271 9978 9984
intro 9985
mp 274 862 862
intro 9987
intro 9988
mp 276 862 9989
intro 9990
dne 9991
mp 274 9986 9992
intro 9993
mp 276 862 3060
intro 9995
dne 9996
mp 229 9994 9997
intro 9998
mp 277 9999 862
mp 9872 862 10000
intro 10001
gen 10002
mp 279 862 10003
intro 10004
dne 10005
intro 10006
gen 10007
mp 9799 9856 10008
gen 10009
mp 282 9782 10010
intro 10011
+ 5267 1
= 10013 69
imp 10014 89
all 10015
imp 10016 89
= 25 5267
imp 10018 89
all 10019
imp 10020 89
= 113 6120
imp 10022 89
all 10023
imp 10024 89
+ 6120 1
= 10026 5
imp 10027 89
all 10028
imp 10029 89
imp 10030 121
imp 10025 10031
spec 4723 5264 4724
spec 10032 59 10033
= 5 5264
spec 4563 5264 4564
= 1 5267
refl 5264
law 10038
subst 10037 5264 5 5290 10039
mp 10035 10036 10040
mp 10021 10034 10041
= 10026 148
imp 10043 89
all 10044
imp 10045 89
imp 229 10046
imp 6963 10047
= 147 6131
imp 10049 89
all 10050
imp 10051 89
imp 108 10052
imp 4773 10053
all 10054
= 2553 112
imp 10056 89
all 10057
imp 10058 89
* 364 17
+ 10060 1
= 10061 148
imp 10062 89
all 10063
imp 10064 89
imp 108 10065
imp 10059 10066
all 10067
all 10068
spec 157 5 862
spec 10069 5 10070
spec 10055 51 10071
spec 10048 1 10072
mp 3095 10073 3097
mp 229 10074 862
mp 10017 10042 10075
intro 10076
gen 10077
gen 10078
mp 260 10012 10079
intro 10080
+ 7893 1
= 10082 7891
imp 10083 89
all 10084
imp 10085 89
= 5998 18
imp 10087 89
all 10088
imp 10089 89
imp 10090 4720
all 10091
spec 166 5 862
spec 10092 1 10093
spec 164 51 10094
= 169 7891
imp 10096 89
all 10097
imp 10098 89
= 10082 168
imp 10100 89
all 10101
imp 10102 89
+ 6283 1
= 10104 283
imp 10105 89
all 10106
imp 10107 89
= 10104 5
imp 10109 89
all 10110
imp 10111 89
imp 3153 10112
imp 10108 10113
+ 5445 1
= 10115 17
imp 10116 89
all 10117
imp 10118 89
= 10115 5
imp 10120 89
all 10121
imp 10122 89
imp 108 10123
imp 10119 10124
all 10125
spec 125 7891 862
spec 10126 6 10127
spec 10114 7923 10128
= 7891 6
imp 7895 10112
spec 110 7891 862
spec 10131 6 10132
subst 9731 6 5432 7912 9733
subst 7895 5432 6 10134 7892
mp 10130 10133 10135
mp 10103 10129 10136
= 7 7891
imp 10138 89
all 10139
imp 10140 89
= 665 168
imp 10142 89
all 10143
imp 10144 89
imp 186 3153
imp 10145 10146
spec 3162 193 3163
spec 10147 7923 10148
mp 173 10149 862
= 193 7923
imp 7922 186
spec 110 193 862
spec 10152 7923 10153
subst 7926 7923 216 7925 7940
subst 7922 216 7923 10155 7942
mp 10151 10154 10156
mp 10141 10150 10157
mp 10099 10137 10158
mp 10086 10095 10159
intro 10160
gen 10161
gen 10162
mp 253 10081 10163
intro 10164
= 5777 348
imp 10166 89
all 10167
imp 10168 89
* 112 64
= 10170 69
spec 10167 64 862
* 127 5930
= 10173 1
* 238 5
* 6131 17
= 10176 7279
refl 10175
law 10178
subst 10177 238 17 862 10179
= 1 10176
spec 6640 1 6641
spec 6166 5 10182
subst 10181 10175 10170 10183 10179
subst 10174 10175 69 10180 10184
mp 10171 10172 10185
intro 10186
mp 10169 862 10187
intro 10188
gen 10189
mp 241 862 10190
intro 10191
dne 10192
intro 10193
gen 10194
gen 10195
gen 10196
mp 250 10165 10197
intro 10198
+ 7451 1
= 10200 69
imp 10201 89
all 10202
imp 10203 89
= 216 7451
imp 10205 89
all 10206
imp 10207 89
= 10200 5
imp 10209 89
all 10210
imp 10211 89
imp 10212 229
imp 10208 10213
spec 9837 7451 9838
spec 10214 59 10215
= 51 7451
= 51 1
imp 10218 229
spec 110 51 862
spec 10219 7451 10220
= 1 7451
refl 7451
law 10223
subst 10222 7451 51 7466 10224
mp 10217 10221 10225
mp 10208 10216 10226
= 10200 148
imp 10228 89
all 10229
imp 10230 89
imp 229 10231
imp 493 10232
= 4792 6131
imp 10234 89
all 10235
imp 10236 89
imp 108 10237
imp 359 10238
all 10239
spec 4807 5 4808
spec 10240 51 10241
spec 10233 1 10242
mp 225 10243 862
mp 229 10244 862
mp 10204 10227 10245
intro 10246
intro 10247
gen 10248
gen 10249
mp 237 10199 10250
intro 10251
imp 97 220
spec 175 0 862
spec 10253 1 10254
mp 97 10255 6919
gen 10256
mp 221 10252 10257
intro 10258
spec 3162 1 3163
spec 6913 5 10260
spec 3535 1 3536
mp 108 10262 862
mp 187 10263 862
mp 186 10261 10264
mp 204 10265 862
mp 3144 3145 10266
intro 10267
dne 10268
intro 10269
intro 10270
gen 10271
gen 10272
mp 215 10259 10273
intro 10274
mp 192 9459 862
= 562 112
imp 10277 89
all 10278
imp 10279 89
spec 10278 1 862
+ 561 5
= 10282 1
= 1 133
refl 135
law 10285
subst 10284 135 17 862 10286
subst 5081 17 135 10287 5088
= 10282 128
+ 51 2864
+ 112 193
+ 127 6
= 1 10292
= 10292 1
+ 112 216
+ 127 5432
= 10296 1
+ 51 113
+ 51 2658
= 10299 216
spec 5670 1 5671
refl 10298
law 10302
subst 10300 113 2864 10301 10303
+ 127 216
+ 51 128
= 10305 10306
spec 5682 51 5683
spec 10307 1 10308
subst 10297 10298 10290 10304 10309
= 10292 128
refl 10291
law 10312
subst 10311 193 216 7942 10313
subst 10294 10295 10290 10310 10314
subst 10293 10291 10290 10315 10313
+ 6075 1
+ 5413 5
= 10318 1
+ 5413 1
= 10320 10306
spec 7326 112 7327
spec 10321 1 10322
subst 10319 10298 10290 10304 10323
= 10282 13
refl 665
law 10326
subst 10325 283 6075 6301 10327
subst 10283 10317 10290 10324 10328
subst 10283 10290 10291 10316 10329
subst 10289 193 5 8697 10330
subst 10283 135 17 10288 10331
mp 6908 10281 10332
intro 10333
mp 10280 862 10334
intro 10335
gen 10336
mp 196 10276 10337
intro 10338
dne 10339
mp 6911 862 10340
intro 10341
= 112 1
= 112 113
= 1 6287
refl 7898
law 10346
subst 10345 7898 17 8314 10347
subst 10344 0 1 9466 10348
subst 10343 25 5 862 10349
mp 37 862 10350
intro 10351
dne 10352
mp 6911 862 10353
intro 10354
mp 192 10342 10355
intro 10356
dne 10357
mp 6911 862 10358
intro 10359
gen 10360
mp 107 862 10361
intro 10362
dne 10363
intro 10364
intro 10365
gen 10366
gen 10367
mp 211 10275 10368
intro 10369
imp 186 89
= 8 168
imp 10372 89
all 10373
imp 10374 89
imp 10371 10375
all 10376
imp 206 10377
all 10378
imp 97 89
imp 10380 9803
all 10381
ind 206
mp 97 862 6919
intro 10384
dne 10385
intro 10386
gen 10387
mp 10382 10383 10388
= 25 283
imp 10390 89
all 10391
imp 10392 89
spec 175 1 862
spec 174 17 10394
imp 9864 363
spec 10396 1 862
= 562 6
imp 10398 89
all 10399
imp 10400 89
imp 635 10401
spec 175 17 862
spec 10402 1 10403
mp 121 10404 862
subst 1928 193 5 8697 10405
mp 6911 862 10406
intro 10407
mp 272 10397 10408
mp 264 10395 10409
subst 9860 193 5 8697 10410
mp 10393 862 10411
intro 10412
gen 10413
mp 196 10276 10414
intro 10415
dne 10416
mp 10375 862 10417
intro 10418
spec 97 6 862
subst 9786 0 1 9466 10420
mp 10375 862 10421
intro 10422
mp 192 10419 10423
intro 10424
dne 10425
intro 10426
gen 10427
intro 10428
gen 10429
mp 10379 10389 10430
mp 207 10370 10431
intro 10432
= 193 0
imp 10434 89
= 6 193
imp 10436 89
all 10437
imp 10438 89
imp 10435 10439
imp 198 10440
all 10441
= 0 0
imp 10443 89
= 0 193
imp 10445 89
all 10446
imp 10447 89
imp 10444 10448
ind 198
refl 0
law 10451
mp 10443 862 10452
intro 10453
dne 10454
intro 10455
mp 10449 10450 10456
= 193 193
spec 10437 1 862
refl 193
law 10460
mp 10458 10459 10461
intro 10462
intro 10463
intro 10464
gen 10465
mp 10442 10457 10466
mp 199 10433 10467
intro 10468
mp 186 10261 862
spec 110 1 862
spec 109 5 10471
subst 3566 5 1 862 3568
mp 2047 10472 10473
mp 204 10470 10474
mp 3144 3145 10475
intro 10476
intro 10477
gen 10478
gen 10479
mp 190 10469 10480
intro 10481
nz 1
law 10483
+ 5 193
= 10485 7896
+ 1 6
= 10487 7928
= 6 0
imp 10488 10489
+ 1 168
= 10491 13
= 168 5
imp 10492 10493
all 10494
spec 46 193 862
spec 10495 0 10496
spec 10490 5 10497
+ 17 6
= 10499 1
= 1 7898
refl 7896
law 10502
subst 10501 7896 5 7902 10503
subst 7874 5 7896 10504 862
+ 17 5432
= 10506 1
+ 17 216
= 10508 7884
spec 5523 51 5524
spec 10509 1 10510
subst 10507 6767 7871 7882 10511
= 10499 25
refl 10485
law 10514
subst 10513 193 216 7942 10515
subst 10500 6766 7871 10512 10516
subst 10500 7871 7 7917 10517
subst 10500 7 7896 10505 10518
mp 10486 10498 10519
mp 10434 10484 10520
mp 89 862 10521
intro 10522
gen 10523
mp 179 862 10524
intro 10525
dne 10526
intro 10527
gen 10528
mp 182 10482 10529
intro 10530
spec 10143 1 862
+ 283 5
= 10533 193
= 1 135
refl 25
law 10536
subst 10535 25 5 862 10537
subst 3566 5 25 10538 3568
= 10533 1
+ 51 42
s 25
= 1 1790
= 1790 1
+ 42 51
+ 5 112
+ 10546 51
= 10547 1
+ 1 7875
spec 6768 17 6770
+ 1 7893
+ 5 6283
= 10552 8
refl 10551
law 10554
subst 10553 7893 7875 8309 10555
+ 10546 1
= 10557 5521
spec 22 17 5213
spec 10558 51 10559
subst 10548 10551 10549 10556 10560
subst 10548 10549 10541 10550 10561
s 42
= 1 10547
+ 42 0
s 10565
+ 10546 0
s 10567
= 10568 193
add0 42
law 10570
refl 10566
law 10572
subst 10569 10565 42 10571 10573
addS 42 0
law 10575
subst 10548 10566 10563 10574 10576
refl 10545
law 10578
subst 10564 10545 10563 10577 10579
= 1790 193
spec 2865 1 2866
refl 10542
law 10583
subst 10581 25 42 10582 10584
subst 10544 10563 10545 10580 10585
subst 10544 10545 10541 10562 10586
subst 10543 10542 10541 10587 10584
+ 6075 5
= 10589 1
+ 51 135
= 10591 216
refl 7884
law 10593
subst 10592 25 42 10582 10594
= 10317 10298
spec 7326 17 7327
spec 10596 1 10597
subst 10590 7884 10541 10595 10598
= 10533 13
refl 169
law 10601
subst 10600 168 7875 8324 10602
subst 10540 7883 10541 10599 10603
subst 10540 10541 10542 10588 10604
subst 10534 25 5 10539 10605
mp 170 10532 10606
intro 10607
mp 10145 862 10608
intro 10609
gen 10610
mp 107 862 10611
intro 10612
dne 10613
intro 10614
gen 10615
gen 10616
mp 176 10531 10617
intro 10618
spec 130 1 862
+ 113 5
= 10621 18
= 5998 113
= 2658 112
imp 10623 10624
= 2500 8
= 2499 5
imp 10626 10627
all 10628
spec 40 113 862
spec 10629 17 10630
spec 10625 5 10631
+ 2658 17
= 10633 1
+ 1 10546
+ 133 5
= 1 10636
= 10636 1
+ 17 127
+ 10639 5
= 10640 1
+ 5 2864
spec 32 112 5539
+ 17 2658
= 10644 25
refl 5521
law 10646
subst 10645 113 2864 10301 10647
+ 10639 1
+ 17 128
= 10649 10650
spec 5170 112 5171
spec 10651 1 10652
subst 10641 5521 10642 10648 10653
subst 10641 10642 10635 10643 10654
= 10636 13
spec 5670 5 5671
refl 159
law 10658
subst 10656 135 10546 10657 10659
subst 10638 10557 10635 10655 10660
subst 10637 159 10635 10661 10659
+ 2864 5
+ 5 127
+ 10664 17
= 10665 1
+ 1 135
+ 5 133
= 10668 8
refl 10667
law 10670
subst 10669 135 10546 10657 10671
+ 10664 1
= 10673 5691
spec 22 112 5213
spec 10674 5 10675
subst 10666 10667 10635 10672 10676
= 10633 42
refl 10621
law 10679
subst 10678 113 2864 10301 10680
subst 10634 10663 10635 10677 10681
subst 10634 10635 159 10662 10682
subst 10634 159 18 862 10683
mp 10622 10632 10684
mp 114 10620 10685
intro 10686
mp 132 862 10687
intro 10688
gen 10689
mp 162 862 10690
intro 10691
dne 10692
intro 10693
gen 10694
gen 10695
gen 10696
mp 167 10619 10697
intro 10698
* 364 112
+ 10700 1
= 10701 146
imp 10702 89
all 10703
imp 10704 89
* 512 127
+ 10706 1
= 10707 10700
imp 10708 89
all 10709
imp 10710 89
+ 5906 5777
+ 10700 10712
= 10713 146
spec 10709 10712 862
+ 5931 64
+ 10706 10716
= 10717 6424
= 1 5051
refl 475
law 10720
subst 10719 475 127 862 10721
subst 3972 127 475 10722 3974
* 5051 5
+ 5931 10724
+ 10706 10725
* 5051 1
= 10726 10727
= 1 2658
refl 113
law 10730
subst 10729 113 17 862 10731
subst 5081 17 113 10732 5088
= 10726 1
+ 5906 6046
+ 5094 10735
+ 64 10736
* 475 113
* 5051 2658
= 1 10739
= 10739 1
+ 5 364
* 10742 2864
+ 17 512
* 10744 10664
= 10745 1
+ 64 5906
+ 5094 6046
+ 10747 10748
+ 5930 5931
* 127 512
+ 5113 10751
+ 10750 10752
= 10753 1
+ 5906 10748
+ 64 10755
+ 5931 10752
+ 5930 10757
= 10758 5949
+ 5931 5140
+ 5113 7311
= 10760 10761
spec 8368 5094 8369
spec 10762 6046 10763
refl 10756
law 10765
subst 10759 10755 10736 10764 10766
+ 10750 1
+ 5930 7311
= 10768 10769
spec 6066 5906 6067
spec 10770 10748 10771
subst 10754 10756 10737 10767 10772
* 5 2864
* 364 2864
+ 10774 10775
* 17 10664
* 512 10664
+ 10777 10778
= 10779 1
+ 10747 10775
+ 10750 10778
= 10782 10768
= 10778 1
+ 5429 10700
+ 5750 10706
= 10786 1
+ 5094 10700
+ 5113 10706
= 10789 5140
spec 5757 112 5758
refl 10788
law 10792
subst 10790 10700 6046 10791 10793
+ 1 10706
= 10786 10795
refl 10785
law 10797
subst 10796 5429 5094 5759 10798
subst 10787 10788 10748 10794 10799
* 512 8
+ 5750 5756
= 10801 10802
* 519 8
* 519 5
+ 10805 8512
= 10804 10806
all 10807
spec 74 364 862
spec 10808 1 10809
spec 10803 112 10810
subst 10784 10785 10748 10800 10811
refl 10781
law 10813
subst 10783 10775 10748 10812 10814
+ 1 10778
= 10779 10816
= 10777 1
+ 59 5906
+ 69 5931
= 10820 8188
refl 10819
law 10822
subst 10821 59 64 7371 10823
spec 5281 1 5282
spec 72 112 10825
subst 10818 10819 10747 10824 10826
refl 10776
law 10828
subst 10817 10774 10747 10827 10829
subst 10780 10781 10749 10815 10830
* 10744 1
+ 70 5756
= 10832 10833
* 135 1
+ 238 59
= 10835 10836
all 10837
spec 80 5 862
spec 10838 364 10839
spec 10834 2864 10840
subst 10746 10776 10749 10831 10841
subst 10746 10749 10737 10773 10842
* 10742 113
* 10744 2658
= 10845 10832
refl 10844
law 10847
subst 10846 113 2864 10301 10848
* 1 2658
= 10739 10850
spec 5375 5 5376
refl 10738
law 10853
subst 10851 475 10742 10852 10854
subst 10741 10844 10743 10849 10855
subst 10741 10743 10737 10843 10856
subst 10740 10738 10737 10857 10854
+ 5094 5906
+ 64 10859
+ 6046 10860
+ 5113 5931
+ 5930 10862
+ 10751 10863
= 10864 1
+ 6046 10859
+ 64 10866
+ 10751 10862
+ 5930 10868
= 10869 5949
= 10868 1
+ 6046 5906
+ 5094 10872
+ 10751 5931
+ 5113 10874
= 10875 5140
+ 10751 1
+ 1 10751
= 10877 10878
spec 15 6046 862
spec 10879 5906 10880
refl 10873
law 10882
subst 10876 10872 10735 10881 10883
+ 10751 5140
+ 5113 10877
= 10885 10886
* 364 519
+ 10888 8
+ 10888 1
+ 5 10890
= 10889 10891
all 10892
spec 34 6046 862
spec 10893 5094 10894
spec 10887 5906 10895
subst 10871 10873 10736 10884 10896
refl 10867
law 10898
subst 10870 10866 10736 10897 10899
+ 10751 5949
+ 5930 10877
= 10901 10902
spec 10893 64 10894
spec 10903 10859 10904
subst 10865 10867 10737 10900 10905
* 475 1
+ 5906 10907
+ 6046 10908
+ 10751 10725
= 10910 10877
= 10725 1
+ 64 5094
+ 5906 10913
+ 5930 5113
+ 5931 10915
= 10916 1
+ 5906 5094
+ 64 10918
+ 5931 5113
+ 5930 10920
= 10921 5949
spec 8189 5094 8190
refl 10919
law 10924
subst 10922 10918 10859 10923 10925
+ 5931 5949
= 10927 10769
spec 8368 64 8369
spec 10928 5094 10929
subst 10917 10919 10860 10926 10930
= 10725 7311
= 10724 1
* 10742 1
* 10744 5
= 10935 1
+ 59 5429
+ 69 5750
= 10938 1
+ 64 5429
+ 5930 5750
= 10941 5949
refl 10940
law 10943
subst 10942 5429 5094 5759 10944
= 10938 5763
refl 10937
law 10947
subst 10946 59 64 7371 10948
subst 10939 10940 10913 10945 10949
spec 10834 1 10840
subst 10936 10937 10913 10950 10951
= 10724 64
refl 10907
law 10954
subst 10953 475 10742 10852 10955
subst 10933 10934 10913 10952 10956
refl 10908
law 10958
subst 10932 10907 10913 10957 10959
subst 10912 10914 10860 10931 10960
refl 10909
law 10962
subst 10911 10908 10860 10961 10963
+ 1 10725
= 10726 10965
+ 10700 10908
refl 10967
law 10968
subst 10966 10700 6046 10791 10969
subst 10734 10909 10861 10964 10970
subst 10734 10861 10737 10906 10971
subst 10734 10737 10738 10858 10972
subst 10728 113 17 10733 10973
subst 10718 475 127 10723 10974
mp 10714 10715 10975
intro 10976
mp 10711 862 10977
intro 10978
gen 10979
mp 116 862 10980
intro 10981
dne 10982
mp 10705 862 10983
intro 10984
gen 10985
mp 131 862 10986
intro 10987
dne 10988
intro 10989
intro 10990
gen 10991
gen 10992
gen 10993
gen 10994
mp 158 10699 10995
intro 10996
+ 364 112
+ 10998 1
= 10999 133
imp 11000 89
all 11001
imp 11002 89
+ 512 127
+ 11004 1
= 11005 10998
imp 11006 89
all 11007
imp 11008 89
+ 10998 8
= 11010 133
spec 11007 8 862
+ 11004 18
= 11013 2864
+ 5051 1
= 11013 11015
= 11013 1
+ 112 364
+ 5 11018
+ 1 11019
+ 475 113
+ 5051 2658
= 1 11022
= 11022 1
+ 10742 2864
+ 10744 10664
= 11026 1
+ 1 11018
+ 5 11028
spec 32 11018 5539
+ 364 2864
+ 5 11031
+ 512 10664
+ 17 11033
= 11034 25
= 11033 1
+ 1 10998
+ 5 11004
= 11038 8
spec 5375 112 5376
refl 11037
law 11041
subst 11039 10998 11018 11040 11042
+ 512 8
+ 5 2565
= 11044 11045
+ 519 8
+ 5 2580
= 11047 11048
all 11049
spec 34 364 862
spec 11050 1 11051
spec 11046 112 11052
subst 11036 11037 11028 11043 11053
refl 11032
law 11055
subst 11035 11031 11028 11054 11056
+ 10744 1
+ 17 2565
= 11058 11059
spec 5170 364 5171
spec 11060 2864 11061
subst 11027 11032 11029 11057 11062
subst 11027 11029 11020 11030 11063
+ 10742 113
+ 10744 2658
= 11066 11058
refl 11065
law 11068
subst 11067 113 2864 10301 11069
+ 1 2658
= 11022 11071
refl 11021
law 11073
subst 11072 475 10742 10852 11074
subst 11024 11065 11025 11070 11075
subst 11024 11025 11020 11064 11076
subst 11023 11021 11020 11077 11074
+ 11018 13
+ 127 512
+ 11080 5222
= 11081 1
+ 1 10742
+ 112 11083
+ 5 10744
+ 127 11085
= 11086 1
+ 112 10742
+ 1 11088
+ 127 10744
+ 5 11090
= 11091 8
+ 127 25
= 11093 10650
spec 5682 5 5683
spec 11094 364 11095
refl 11089
law 11097
subst 11092 11088 11019 11096 11098
spec 5692 10742 5693
subst 11087 11089 11020 11099 11100
+ 364 13
+ 112 11102
+ 512 5222
+ 127 11104
= 11105 128
= 11104 1
+ 1 475
+ 5 5051
= 11109 8
refl 11108
law 11111
subst 11110 475 10742 10852 11112
spec 11046 5 11052
subst 11107 11108 11083 11113 11114
refl 11103
law 11116
subst 11106 11102 11083 11115 11117
+ 11080 1
+ 127 2565
= 11119 11120
+ 475 1
= 11122 5679
all 11123
spec 23 112 862
spec 11124 364 11125
spec 11121 13 11126
subst 11082 11103 11084 11118 11127
subst 11082 11084 11020 11101 11128
+ 11018 8
+ 11080 18
= 11131 11119
refl 11130
law 11133
subst 11132 8 13 5481 11134
+ 1 18
= 11013 11136
refl 11010
law 11138
subst 11137 10998 11018 11040 11139
subst 11017 11130 11079 11135 11140
subst 11017 11079 11020 11129 11141
subst 11017 11020 11021 11078 11142
subst 11016 113 17 10733 11143
subst 11014 475 127 10723 11144
mp 11011 11012 11145
intro 11146
mp 11009 862 11147
intro 11148
gen 11149
mp 116 862 11150
intro 11151
dne 11152
mp 11003 862 11153
intro 11154
gen 11155
mp 131 862 11156
intro 11157
dne 11158
intro 11159
intro 11160
gen 11161
gen 11162
gen 11163
gen 11164
mp 145 10997 11165
intro 11166
= 5690 17
spec 10057 8 862
+ 364 18
= 11170 1
= 11170 13
= 1 2499
subst 11173 2658 112 862 2665
refl 112
law 11175
subst 7110 112 2658 11174 11176
+ 1 10664
+ 2499 5
= 1 11179
= 11179 1
+ 2861 5
= 11182 1
+ 5 4006
spec 32 127 5539
+ 17 475
= 11186 25
spec 5446 1 5447
refl 5691
law 11189
subst 11187 128 4006 11188 11190
+ 2861 1
+ 17 2553
= 11192 11193
spec 5170 127 5171
spec 11194 1 11195
subst 11183 5691 11184 11191 11196
subst 11183 11184 11178 11185 11197
= 11179 13
spec 5446 5 5447
refl 5998
law 11201
subst 11199 2658 10664 11200 11202
subst 11181 10673 11178 11198 11203
subst 11180 5998 11178 11204 11202
+ 127 13
+ 364 5222
= 11207 1
+ 5 2499
= 11209 8
refl 11071
law 11211
subst 11210 2658 10664 11200 11212
all 11046
spec 34 127 862
spec 11214 1 11215
spec 5681 5 11216
subst 11208 11071 11178 11213 11217
= 11170 2553
refl 5690
law 11220
subst 11219 8 13 5481 11221
subst 11171 11206 11178 11218 11222
subst 11171 11178 5998 11205 11223
subst 11172 2658 112 11177 11224
subst 11171 113 17 10733 11225
mp 11168 11169 11226
intro 11227
mp 10059 862 11228
intro 11229
gen 11230
mp 116 862 11231
intro 11232
dne 11233
mp 4720 862 11234
intro 11235
gen 11236
mp 116 862 11237
intro 11238
dne 11239
intro 11240
intro 11241
gen 11242
gen 11243
gen 11244
mp 126 11167 11245
intro 11246
= 7896 1
spec 106 0 862
= 7898 1
subst 11250 5 1 862 7902
mp 11248 11249 11251
intro 11252
intro 11253
gen 11254
gen 11255
mp 111 11247 11256
intro 11257
= 7923 193
spec 100 51 862
= 1 6
subst 11261 193 216 7942 10461
subst 7927 216 193 11262 7925
mp 11259 11260 11263
intro 11264
gen 11265
mp 103 11258 11266
intro 11267
spec 95 1 862
spec 3 1 862
mp 3 11269 11270
intro 11271
gen 11272
mp 98 11268 11273
intro 11274
= 7928 1
spec 90 0 862
mp 11276 11277 7932
intro 11278
gen 11279
mp 93 11275 11280
intro 11281
* 69 193
* 5 193
* 17 11284
= 11283 11285
imp 84 11286
all 11287
* 59 0
* 1 0
* 5 11290
= 11289 11291
ind 84
* 69 0
= 11294 1
* 5 0
* 17 0
= 11297 70
= 1 11296
mul0 1
law 11300
refl 11290
law 11302
subst 11299 11290 0 11301 11303
refl 11296
law 11305
subst 11298 0 11290 11304 11306
= 1 11297
mul0 5
law 11309
subst 11308 11296 0 11310 11306
subst 9460 11296 11291 11307 11311
mul0 59
law 11313
subst 11295 0 11291 11312 11314
mp 11292 11293 11315
* 348 6
= 11317 1
+ 82 69
* 348 5
+ 11320 348
= 11321 1
+ 83 69
+ 8619 348
= 11324 1
+ 59 5
* 17 11326
+ 69 17
* 112 11328
= 11329 238
* 17 6
= 1 11331
mulS 5 1
law 11333
refl 11284
law 11335
subst 11332 11284 11326 11334 11336
refl 11327
law 11338
subst 11330 11326 11284 11337 11339
= 1 11329
+ 69 1
* 112 11342
+ 8619 238
= 11343 11344
spec 6134 59 6135
spec 11345 5 11346
subst 11341 11327 11323 11347 11339
subst 11325 11327 11285 11340 11348
= 11321 7676
refl 11319
law 11351
subst 11350 82 83 862 11352
subst 11322 11323 11285 11349 11353
mulS 69 1
law 11355
subst 11318 11319 11285 11354 11356
intro 11357
gen 11358
mp 11288 11316 11359
gen 11360
gen 11361
mp 87 11282 11362
intro 11363
* 1152 5
= 11365 1
* 1 18
* 5 1152
= 11368 1
+ 7279 64
+ 5906 5930
= 11371 1
+ 70 64
+ 148 5930
+ 148 1
= 11374 11375
spec 66 1 862
spec 65 5 11377
refl 11373
law 11379
subst 11376 64 59 11378 11380
+ 1 5930
= 11371 11382
spec 65 17 11377
refl 11370
law 11385
subst 11383 7279 70 11384 11386
subst 11372 11373 77 11381 11387
* 5 113
+ 5906 59
= 11389 11390
spec 73 17 5318
spec 11391 5 11392
subst 11369 11370 77 11388 11393
* 1152 1
* 1 1152
= 11395 11396
spec 66 18 862
spec 11397 1 11398
subst 11366 11367 77 11394 11399
gen 11400
gen 11401
gen 11402
mp 81 11364 11403
intro 11404
* 17 10485
* 17 193
+ 69 11407
= 11406 11408
imp 72 11409
all 11410
* 5 7928
+ 59 11296
= 11412 11413
ind 72
* 17 7896
= 11416 1
= 69 1
+ 59 0
+ 69 0
= 11420 11342
refl 11419
law 11422
subst 11421 0 11296 11311 11423
= 1 11420
add0 59
law 11426
subst 11425 11419 59 11427 11423
subst 11418 11419 11413 11424 11428
= 11416 70
refl 11412
law 11431
subst 11430 7928 1 7932 11432
subst 11417 59 11413 11429 11433
mp 11414 11415 11434
* 112 10499
= 11436 1
* 17 9
* 112 794
= 11439 1
+ 68 17
* 112 18
+ 11442 112
= 11443 1
+ 71 17
+ 348 148
+ 11446 112
= 11447 1
+ 70 17
+ 69 11449
+ 148 112
+ 348 11451
+ 348 1
= 11452 11453
* 112 6
= 1 11455
mulS 17 1
law 11457
refl 11407
law 11459
subst 11456 11407 11449 11458 11460
refl 11450
law 11462
subst 11454 11449 11407 11461 11463
+ 11446 1
+ 348 11375
= 11465 11466
+ 5901 5
+ 11468 1
+ 5901 8
= 11469 11470
all 11471
spec 23 69 862
spec 11472 70 11473
spec 11467 17 11474
subst 11448 11450 11408 11464 11475
= 11443 2864
refl 11441
law 11478
subst 11477 68 71 862 11479
subst 11444 11445 11408 11476 11480
mulS 17 8
law 11482
subst 11440 11441 11408 11481 11483
= 11436 238
addS 5 1
law 11486
refl 11406
law 11488
subst 11485 10485 9 11487 11489
subst 11437 11438 11408 11484 11490
intro 11491
gen 11492
mp 11411 11435 11493
gen 11494
gen 11495
mp 75 11405 11496
intro 11497
= 11284 9486
imp 65 11499
all 11500
= 11290 48
ind 65
= 11296 1
* 0 5
= 1 11505
spec 49 1 862
refl 48
law 11508
subst 11506 48 0 11507 11509
subst 11504 0 48 11510 11301
mp 11502 11503 11511
= 11331 1
= 11328 1
+ 64 5
* 6 17
= 1 11516
spec 62 1 862
spec 61 5 11518
refl 9486
law 11520
subst 11517 9486 11515 11519 11521
= 11328 42
refl 11326
law 11524
subst 11523 59 64 862 11525
subst 11514 11515 9486 11522 11526
subst 11513 11326 9486 11527 11334
intro 11528
gen 11529
mp 11501 11512 11530
gen 11531
mp 67 11498 11532
intro 11533
* 6 193
+ 11284 193
= 11535 11536
imp 61 11537
all 11538
+ 11290 0
= 9610 11540
ind 61
= 9614 1
+ 11296 0
= 1 11544
add0 11290
law 11546
refl 11540
law 11548
subst 11545 11540 11290 11547 11549
subst 9460 11290 11540 11550 11304
subst 11543 0 11540 11551 9618
mp 11541 11542 11552
* 168 6
= 11554 1
+ 8153 168
= 11556 1
+ 60 6
+ 69 5
+ 11559 168
= 11560 1
+ 60 5
s 11562
+ 11559 17
s 11564
= 11565 1
+ 11326 1
s 11567
+ 11328 5
s 11569
= 11570 1
+ 11326 193
+ 11328 6
= 11573 10487
refl 11572
law 11575
subst 11574 11326 11284 11337 11576
= 1 11573
addS 11326 1
law 11579
subst 11578 11572 11568 11580 11576
subst 11571 11572 11536 11577 11581
= 11565 193
+ 11559 1
+ 11342 5
= 11584 11585
+ 445 1
+ 11453 5
= 11587 11588
all 11589
spec 29 59 862
spec 11590 1 11591
spec 11586 5 11592
refl 11563
law 11594
subst 11583 11562 11567 11593 11595
subst 11566 11568 11536 11582 11596
addS 60 5
law 11598
subst 11561 11563 11536 11597 11599
= 11556 10491
subst 11601 58 60 862 9740
subst 11557 11558 11536 11600 11602
mulS 6 1
law 11604
subst 11555 9738 11536 11603 11605
intro 11606
gen 11607
mp 11539 11553 11608
gen 11609
mp 63 11534 11610
intro 11611
* 51 193
= 11613 193
imp 56 11614
all 11615
* 51 0
= 11617 0
ind 56
mul0 51
law 11620
mp 11618 11619 11621
* 51 6
= 11623 1
+ 55 51
+ 717 51
= 11626 1
+ 55 0
s 11628
+ 717 0
s 11630
= 11631 1
s 55
= 718 193
refl 11633
law 11635
subst 11634 55 1 862 11636
= 11631 193
add0 55
law 11639
refl 11629
law 11641
subst 11638 11628 55 11640 11642
subst 11632 11633 193 11637 11643
addS 55 0
law 11645
subst 11627 11629 193 11644 11646
mulS 51 1
law 11648
subst 11624 11625 193 11647 11649
intro 11650
gen 11651
mp 11616 11622 11652
mp 57 11612 11653
intro 11654
= 5264 1
+ 11290 1
+ 11296 5
= 11658 1
= 11658 13
refl 11657
law 11661
subst 11660 11290 0 11301 11662
subst 11659 2 1 11270 11663
mulS 1 0
law 11665
subst 11656 11657 1 11664 11666
gen 11667
mp 54 11655 11668
intro 11669
* 0 193
= 11671 0
imp 49 11672
all 11673
* 0 0
= 11675 0
ind 49
mul0 0
law 11678
mp 11676 11677 11679
* 0 6
= 11681 1
+ 48 0
+ 11505 0
= 11684 1
add0 48
law 11686
subst 11685 48 0 862 11687
mulS 0 1
law 11689
subst 11682 11683 0 11688 11690
intro 11691
gen 11692
mp 11674 11680 11693
mp 50 11670 11694
intro 11695
= 113 25
imp 11697 4003
= 128 8
= 127 5
imp 11699 11700
all 11701
spec 40 17 862
spec 11702 5 11703
spec 11698 1 11704
= 135 1
= 10546 1
spec 14 5 7924
subst 11707 13 8 11708 862
subst 11706 42 8 11709 10582
mp 36 11705 11710
intro 11711
gen 11712
gen 11713
gen 11714
mp 47 11696 11715
intro 11716
+ 17 193
= 11718 10485
imp 11719 37
imp 38 11720
all 11721
= 7896 7928
imp 11723 104
ind 38
subst 11250 7928 1 7932 862
subst 3532 7896 1 11726 10504
intro 11727
mp 11724 11725 11728
= 10542 9
inj 25 8
law 11731
+ 112 6
= 11733 1
subst 11734 10485 9 11487 862
= 1 11733
addS 17 1
law 11737
refl 11718
law 11739
subst 11736 11718 10542 11738 11740
subst 10544 11718 9 11735 11741
mp 11730 11732 11742
mp 36 862 11743
intro 11744
intro 11745
gen 11746
mp 11722 11729 11747
gen 11748
gen 11749
mp 41 11717 11750
intro 11751
+ 112 18
= 11753 1
+ 1152 5
= 11755 1
+ 5222 1
+ 17 112
+ 11758 1
= 11759 5976
spec 5170 17 5171
spec 11760 1 11761
= 11755 13
spec 2865 5 2866
refl 19
law 11765
subst 11763 18 5222 11764 11766
subst 11756 11757 31 11762 11767
= 1 11755
+ 1152 1
= 11770 5975
spec 6000 5 6001
spec 11771 1 11772
subst 11769 19 20 11773 11766
subst 11754 19 31 11768 11774
gen 11775
gen 11776
gen 11777
mp 35 11752 11778
intro 11779
+ 17 13
+ 135 17
= 1 11782
spec 6000 1 6001
spec 5169 5 11784
refl 26
law 11786
subst 11783 26 11781 11785 11787
= 11753 113
refl 20
law 11790
subst 11789 8 13 5481 11791
subst 11754 11781 26 11788 11792
subst 11756 20 26 11793 11773
gen 11794
gen 11795
gen 11796
mp 30 11780 11797
intro 11798
+ 18 193
+ 17 10485
= 11800 11801
imp 21 11802
all 11803
+ 8 0
+ 5 7928
= 11805 11806
ind 21
+ 18 0
= 11809 1
= 18 25
= 1 7896
refl 7928
law 11813
subst 11812 7928 1 7932 11814
refl 8
law 11816
subst 11811 1 7928 11815 11817
add0 8
law 11819
subst 11810 8 11806 11818 11820
mp 11807 11808 11821
+ 1152 6
= 11823 1
s 19
s 11755
= 11826 1
s 20
s 11753
= 11829 1
+ 17 9
+ 112 794
= 11832 113
= 1 10499
subst 11834 10485 9 11487 10515
refl 11831
law 11836
subst 11833 9 10485 11835 11837
= 1 11832
addS 17 8
law 11840
subst 11839 11831 11828 11841 11837
subst 11830 11831 11801 11838 11842
= 11826 193
refl 11825
law 11845
subst 11844 19 20 862 11846
subst 11827 11828 11801 11843 11847
addS 18 1
law 11849
subst 11824 11825 11801 11848 11850
intro 11851
gen 11852
mp 11804 11822 11853
gen 11854
gen 11855
mp 24 11799 11856
intro 11857
= 10485 7866
imp 14 11859
all 11860
= 7928 2
ind 14
+ 0 5
= 1 11864
refl 2
law 11866
subst 11865 2 1 11270 11867
subst 11248 1 2 11868 7932
mp 11862 11863 11869
= 794 1
s 13
= 1 7869
spec 11 1 862
spec 10 5 11874
subst 11873 7866 11872 11875 7944
= 794 193
refl 9
law 11878
subst 11877 8 13 862 11879
subst 11871 11872 7866 11876 11880
subst 10500 9 7866 11881 11487
intro 11882
gen 11883
mp 11861 11870 11884
gen 11885
mp 16 11858 11886
intro 11887
+ 6 193
s 10485
= 11889 11890
imp 10 11891
all 11892
+ 193 0
= 11894 7929
ind 10
+ 6 0
= 11897 1
subst 10436 1 7928 11815 10461
add0 193
law 11900
subst 11898 193 7929 11899 11901
mp 11895 11896 11902
+ 168 6
= 11904 1
s 7
s 7872
= 11907 1
s 9
s 794
= 11910 193
refl 11909
law 11912
subst 11911 9 10485 11835 11913
= 11907 193
refl 11906
law 11916
subst 11915 7 9 862 11917
subst 11908 11909 11890 11914 11918
addS 6 1
law 11920
subst 11905 11906 11890 11919 11921
intro 11922
gen 11923
mp 11893 11903 11924
gen 11925
mp 12 11888 11926
intro 11927
+ 0 193
= 11929 193
imp 3 11930
all 11931
+ 0 0
= 11933 0
ind 3
add0 0
law 11936
mp 11934 11935 11937
+ 0 6
= 11939 1
s 2
s 11864
= 11942 193
refl 11941
law 11944
subst 11943 2 1 862 11945
addS 0 1
law 11947
subst 11940 11941 193 11946 11948
intro 11949
gen 11950
mp 11932 11938 11951
mp 4 11928 11952"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n3) * (n8 + n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n3) * (n8 + n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n3)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n8 + n3) * (n8 + n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((n8 + n3) * (n8 + n3)) + n8)) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n3))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))))) :=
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
