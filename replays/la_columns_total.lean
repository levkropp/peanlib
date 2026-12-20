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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n8
+ 22 88
* 89 89
+ 90 22
s 91
v n14
* 92 93
s 94
= 43 95
imp 96 8
all 97
imp 98 8
v n15
* 2 95
+ 101 4
= 100 102
imp 103 8
all 104
imp 105 8
imp 106 8
imp 99 107
imp 108 8
+ 12 4
s 110
+ 111 2
s 23
* 113 25
s 114
= 112 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 110
= 44 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 109 129
imp 130 8
imp 131 8
imp 65 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 87 140
all 141
imp 142 8
imp 82 143
imp 144 8
imp 145 8
imp 21 146
imp 147 8
imp 148 8
all 149
imp 150 8
imp 151 8
all 152
imp 153 8
imp 154 129
imp 155 8
imp 156 8
imp 65 157
imp 158 8
imp 159 8
all 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 48 165
all 166
imp 167 8
imp 41 168
imp 169 8
imp 170 8
imp 21 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
all 182
all 183
all 184
all 185"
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
+ 241 1
v n8
s 259
* 260 5
s 261
= 258 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 112
= 17 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
v n9
= 7 276
imp 277 89
all 278
imp 279 89
+ 112 259
* 281 281
+ 282 112
s 283
v n12
* 284 285
s 286
= 7 287
imp 288 89
all 289
imp 290 89
v n13
* 1 287
+ 293 5
= 292 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 291 299
imp 300 89
s 18
+ 302 1
s 241
* 304 127
s 305
= 303 306
imp 307 89
all 308
imp 309 89
* 1 306
+ 311 18
= 248 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
imp 319 89
imp 301 320
imp 321 89
imp 322 89
imp 257 323
imp 324 89
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
imp 280 331
all 332
imp 333 89
imp 275 334
imp 335 89
imp 336 89
imp 236 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 345 320
imp 346 89
imp 347 89
imp 257 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 240 356
all 357
imp 358 89
imp 236 359
imp 360 89
imp 361 89
imp 236 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
all 372
v n6
+ 112 374
* 375 375
+ 376 112
s 377
v n7
* 378 379
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 259 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
imp 394 320
imp 395 89
imp 396 89
imp 257 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 240 405
all 406
imp 407 89
imp 236 408
imp 409 89
imp 410 89
imp 236 411
imp 412 89
imp 413 89
all 414
imp 415 89
imp 416 89
all 417
imp 418 89
all 419
all 420
all 421
= 7 241
imp 423 89
all 424
imp 425 89
* 241 1
+ 427 5
= 428 17
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
all 436
imp 437 89
all 438
all 439
* 168 112
s 441
= 7 442
imp 443 89
all 444
imp 445 89
* 442 1
+ 447 5
= 448 127
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
* 1 442
+ 456 5
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 446 462
imp 463 89
imp 455 464
all 465
all 466
all 467
all 468
imp 464 89
all 470
imp 471 89
all 472
all 473
all 474
= 216 17
imp 476 89
all 477
imp 478 89
= 216 5
imp 480 89
all 481
imp 482 89
= 216 69
imp 484 89
all 485
imp 486 89
imp 483 487
imp 479 488
all 489
all 490
* 112 1
= 492 17
imp 493 89
all 494
imp 495 89
= 492 69
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
all 502
all 503
imp 173 108
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 483 511
all 512
all 513
= 8 112
imp 515 89
all 516
imp 517 89
= 59 17
imp 519 89
all 520
imp 521 89
imp 518 522
imp 483 523
all 524
imp 121 89
imp 525 526
imp 527 89
imp 528 89
imp 483 529
imp 530 89
imp 531 89
all 532
imp 533 89
all 534
all 535
imp 483 197
all 537
* 5 5
* 5 539
s 540
= 58 541
imp 542 89
all 543
imp 544 89
imp 483 545
all 546
* 112 17
* 548 59
* 148 70
= 549 550
all 551
all 552
all 553
all 554
= 216 127
imp 556 89
all 557
imp 558 89
= 8 127
imp 560 89
all 561
imp 562 89
= 59 248
imp 564 89
all 565
imp 566 89
imp 563 567
imp 483 568
all 569
= 25 112
imp 571 89
all 572
imp 573 89
= 7 17
imp 575 89
all 576
imp 577 89
* 168 248
s 579
* 580 5
* 241 248
s 582
* 583 1
s 584
= 581 585
imp 586 89
all 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 578 592
imp 574 593
imp 570 594
imp 559 595
all 596
all 597
all 598
all 599
s 70
* 5 601
+ 602 1
* 17 603
s 604
s 69
* 606 601
= 605 607
all 608
all 609
all 610
= 59 112
imp 612 89
all 613
imp 614 89
imp 204 615
imp 483 616
all 617
= 7 112
imp 619 89
all 620
imp 621 89
* 6 127
s 623
* 624 1
* 243 17
s 626
= 625 627
imp 628 89
all 629
imp 630 89
imp 622 631
all 632
imp 633 89
all 634
imp 635 89
imp 618 636
imp 479 637
all 638
all 639
s 427
+ 548 5
* 641 642
+ 17 643
* 1 642
+ 645 17
* 646 241
+ 647 5
= 644 648
all 649
all 650
all 651
all 652
* 243 1
= 654 5
imp 655 89
all 656
imp 657 89
+ 248 5
= 659 250
imp 660 89
all 661
imp 662 89
imp 663 89
imp 247 664
imp 665 89
imp 658 666
imp 257 667
all 668
all 669
all 670
all 671
all 672
= 216 112
imp 674 89
all 675
imp 676 89
= 59 127
imp 678 89
all 679
imp 680 89
imp 518 681
imp 483 682
all 683
= 5 250
imp 685 89
all 686
imp 687 89
imp 688 89
imp 247 689
imp 690 89
= 169 248
imp 692 89
all 693
imp 694 89
* 168 374
s 696
= 7 697
imp 698 89
all 699
imp 700 89
* 1 697
+ 702 5
= 379 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 701 708
imp 709 89
= 112 703
imp 711 89
all 712
imp 713 89
imp 714 89
imp 701 715
imp 716 89
imp 710 717
imp 695 718
all 719
all 720
imp 721 89
imp 691 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 518 727
imp 684 728
imp 677 729
all 730
all 731
all 732
all 733
imp 464 563
all 735
all 736
all 737
all 738
imp 200 578
all 740
all 741
s 127
+ 743 1
s 248
= 744 745
imp 746 89
all 747
imp 748 89
* 743 5
+ 750 112
= 751 248
* 743 1
+ 753 17
= 754 248
imp 755 204
imp 752 756
imp 749 757
all 758
all 759
all 760
all 761
all 762
all 763
= 169 241
imp 765 89
all 766
imp 767 89
+ 427 17
= 769 127
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
= 428 127
imp 777 89
all 778
imp 779 89
imp 780 89
imp 426 781
imp 782 89
imp 783 104
imp 776 784
all 785
all 786
all 787
all 788
imp 464 455
all 790
all 791
all 792
all 793
= 7 243
imp 795 89
all 796
imp 797 89
+ 249 5
= 248 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 806 104
imp 257 807
all 808
all 809
all 810
all 811
all 812
= 128 5
imp 814 89
all 815
imp 816 89
* 168 127
s 818
= 7 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 5
= 112 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 710 832
imp 695 833
all 834
all 835
imp 836 89
all 837
imp 838 89
imp 817 839
imp 525 840
imp 483 841
all 842
all 843
all 844
all 845
s 750
= 258 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 112
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 169 374
imp 861 89
all 862
imp 863 89
* 168 379
s 865
= 7 866
imp 867 89
all 868
imp 869 89
* 1 866
+ 871 5
= 259 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
imp 879 464
imp 864 880
all 881
all 882
imp 883 89
imp 860 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
all 892
all 893
all 894
all 895
* 745 5
s 897
= 744 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 127
= 17 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
= 7 374
imp 912 89
all 913
imp 914 89
+ 112 276
* 916 916
+ 917 112
s 918
v n10
* 919 920
s 921
= 7 922
imp 923 89
all 924
imp 925 89
v n11
* 1 922
+ 928 5
= 927 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 926 934
imp 935 89
imp 936 320
imp 937 89
imp 938 89
imp 257 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 915 947
all 948
imp 949 89
imp 911 950
imp 951 89
imp 952 89
imp 236 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
+ 112 127
* 962 962
+ 963 112
s 964
* 965 248
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 374 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
+ 127 112
s 981
+ 982 1
s 745
* 984 5
s 985
= 983 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 981
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
s 374
= 7 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 947
all 1005
imp 1006 89
imp 999 1007
imp 1008 89
imp 1009 89
imp 236 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 980 1018
imp 961 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
= 7 248
imp 1027 89
all 1028
imp 1029 89
* 284 276
s 1031
= 7 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 5
= 920 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 320
imp 1046 89
imp 1047 89
imp 257 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1030 1056
all 1057
imp 1058 89
imp 860 1059
imp 1060 89
imp 1061 89
imp 236 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
all 1073
all 1074
all 1075
all 1076
s 927
* 1078 5
s 1079
= 258 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
= 7 285
imp 1094 89
all 1095
imp 1096 89
v n15
* 284 1098
s 1099
= 7 1100
imp 1101 89
all 1102
imp 1103 89
v n16
* 1 1100
+ 1106 5
= 1105 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1104 1112
imp 1113 89
imp 1114 320
imp 1115 89
imp 1116 89
imp 257 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1097 1125
all 1126
imp 1127 89
imp 1093 1128
imp 1129 89
imp 1130 89
imp 236 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 320
imp 1140 89
imp 1141 89
imp 257 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 915 1150
all 1151
imp 1152 89
imp 911 1153
imp 1154 89
imp 1155 89
imp 236 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
* 1000 5
s 1165
= 258 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 112
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
= 7 379
imp 1180 89
all 1181
imp 1182 89
* 284 920
s 1184
= 7 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 5
= 927 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 320
imp 1199 89
imp 1200 89
imp 257 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1183 1209
all 1210
imp 1211 89
imp 1179 1212
imp 1213 89
imp 1214 89
imp 236 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1004 1150
all 1224
imp 1225 89
imp 999 1226
imp 1227 89
imp 1228 89
imp 236 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1223 1237
imp 1164 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
s 920
* 1246 5
s 1247
= 258 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 112
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
= 7 927
imp 1262 89
all 1263
imp 1264 89
v n14
* 284 1266
s 1267
= 7 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 5
= 1098 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
imp 1281 320
imp 1282 89
imp 1283 89
imp 257 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1265 1292
all 1293
imp 1294 89
imp 1261 1295
imp 1296 89
imp 1297 89
imp 236 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 320
imp 1307 89
imp 1308 89
imp 257 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1030 1317
all 1318
imp 1319 89
imp 860 1320
imp 1321 89
imp 1322 89
imp 236 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
s 743
* 1335 5
s 1336
= 258 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 112
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
= 7 745
imp 1351 89
all 1352
imp 1353 89
imp 1354 1317
all 1355
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 236 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1334 1371
all 1372
= 258 223
imp 1374 89
all 1375
imp 1376 89
+ 228 112
= 17 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1377 1383
imp 1384 89
s 276
* 1386 5
s 1387
= 258 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
= 7 920
imp 1402 89
all 1403
imp 1404 89
* 284 292
s 1406
= 7 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 5
= 1266 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
imp 1420 320
imp 1421 89
imp 1422 89
imp 257 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1405 1431
all 1432
imp 1433 89
imp 1401 1434
imp 1435 89
imp 1436 89
imp 236 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 320
imp 1446 89
imp 1447 89
imp 257 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 240 1456
all 1457
imp 1458 89
imp 1385 1459
imp 1460 89
imp 1461 89
imp 236 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
ind 1334
hyp
spec 1471 0 1475
imp 280 1431
all 1477
imp 1478 89
imp 275 1479
imp 1480 89
imp 1481 89
imp 236 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 320
imp 1491 89
imp 1492 89
imp 257 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 240 1501
all 1502
imp 1503 89
imp 236 1504
imp 1505 89
imp 1506 89
imp 236 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
= 1098 294
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 291 1520
imp 1521 89
imp 1522 320
imp 1523 89
imp 1524 89
imp 257 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 280 1533
all 1534
imp 1535 89
imp 275 1536
imp 1537 89
imp 1538 89
imp 236 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 320
imp 1548 89
imp 1549 89
imp 257 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 240 1558
all 1559
imp 1560 89
imp 236 1561
imp 1562 89
imp 1563 89
imp 236 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
all 1572
spec 372 17 1475
spec 1573 5 1574
spec 1515 1 1575
mp 370 1476 1576
intro 1577
mp 1473 1474 1578
= 258 986
imp 1580 89
all 1581
imp 1582 89
+ 991 112
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 1226
imp 1592 89
imp 1593 89
imp 236 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1223 89
all 1606
* 919 927
s 1608
= 7 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 5
= 285 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 320
imp 1623 89
imp 1624 89
imp 257 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1030 1633
all 1634
imp 1635 89
imp 860 1636
imp 1637 89
imp 1638 89
imp 236 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1030 331
all 1651
imp 1652 89
imp 860 1653
imp 1654 89
imp 1655 89
imp 236 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
all 1667
= 1266 1038
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1036 1673
imp 1674 89
imp 1675 320
imp 1676 89
imp 1677 89
imp 257 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1030 1686
all 1687
imp 1688 89
imp 860 1689
imp 1690 89
imp 1691 89
imp 236 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
all 1703
all 1704
spec 1076 127 1475
spec 1705 112 1706
spec 1668 5 1707
spec 1650 17 1708
s 1000
* 1710 5
s 1711
= 258 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 112
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
s 379
= 7 1726
imp 1727 89
all 1728
imp 1729 89
s 285
* 1731 5
s 1732
= 258 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 112
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
= 7 292
imp 1747 89
all 1748
imp 1749 89
* 284 1105
s 1751
= 7 1752
imp 1753 89
all 1754
imp 1755 89
v n17
* 1 1752
+ 1758 5
= 1757 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1756 1764
imp 1765 89
imp 1766 320
imp 1767 89
imp 1768 89
imp 257 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1750 1777
all 1778
imp 1779 89
imp 1746 1780
imp 1781 89
imp 1782 89
imp 236 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 320
imp 1792 89
imp 1793 89
imp 257 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1730 1802
all 1803
imp 1804 89
imp 1725 1805
imp 1806 89
imp 1807 89
imp 236 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
spec 1817 8 1475
+ 745 1
= 1821 1166
imp 1822 89
all 1823
imp 1824 89
+ 1171 248
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1183 1802
all 1834
imp 1835 89
imp 1833 1836
imp 1837 89
imp 1838 89
imp 236 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
* 1726 5
s 1848
= 258 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 112
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
= 7 259
imp 1863 89
all 1864
imp 1865 89
imp 1866 1633
all 1867
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 236 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
+ 248 112
s 1881
+ 1882 1
= 1883 1712
imp 1884 89
all 1885
imp 1886 89
+ 1717 1881
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 1805
imp 1896 89
imp 1897 89
imp 236 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1880 1906
imp 1847 1907
= 744 1849
imp 1909 89
all 1910
imp 1911 89
+ 1854 127
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
s 292
* 1921 5
s 1922
= 258 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 112
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
= 7 1266
imp 1937 89
all 1938
imp 1939 89
* 284 1757
s 1941
= 7 1942
imp 1943 89
all 1944
imp 1945 89
v n18
* 1 1942
+ 1948 5
= 1947 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1946 1954
imp 1955 89
imp 1956 320
imp 1957 89
imp 1958 89
imp 257 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1940 1967
all 1968
imp 1969 89
imp 1936 1970
imp 1971 89
imp 1972 89
imp 236 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 320
imp 1982 89
imp 1983 89
imp 257 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1866 1992
all 1993
imp 1994 89
imp 1920 1995
imp 1996 89
imp 1997 89
imp 236 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
+ 112 920
* 2007 2007
+ 2008 112
s 2009
* 2010 285
s 2011
= 7 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 5
= 292 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
imp 2025 320
imp 2026 89
imp 2027 89
imp 257 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 280 2036
all 2037
imp 2038 89
imp 275 2039
imp 2040 89
imp 2041 89
imp 236 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
s 1726
* 2051 5
s 2052
= 983 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 981
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
= 7 260
imp 2067 89
all 2068
imp 2069 89
imp 2070 1992
all 2071
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 236 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2050 2084
imp 2006 2085
all 2086
s 1266
* 2088 5
s 2089
= 258 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 112
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
= 7 1098
imp 2104 89
all 2105
imp 2106 89
* 284 1947
s 2108
= 7 2109
imp 2110 89
all 2111
imp 2112 89
v n19
* 1 2109
+ 2115 5
= 2114 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2113 2121
imp 2122 89
imp 2123 320
imp 2124 89
imp 2125 89
imp 257 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2107 2134
all 2135
imp 2136 89
imp 2103 2137
imp 2138 89
imp 2139 89
imp 236 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 320
imp 2149 89
imp 2150 89
imp 257 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 915 2159
all 2160
imp 2161 89
imp 911 2162
imp 2163 89
imp 2164 89
imp 236 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 1004 2159
all 2174
imp 2175 89
imp 999 2176
imp 2177 89
imp 2178 89
imp 236 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1445 2187
imp 2173 2188
all 2189
all 2190
* 284 2114
s 2192
= 7 2193
imp 2194 89
all 2195
imp 2196 89
v n20
* 1 2193
+ 2199 5
= 2198 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2197 2205
imp 2206 89
imp 2207 320
imp 2208 89
imp 2209 89
imp 257 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1097 2218
all 2219
imp 2220 89
imp 1093 2221
imp 2222 89
imp 2223 89
imp 236 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 320
imp 2233 89
imp 2234 89
imp 257 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 915 2243
all 2244
imp 2245 89
imp 911 2246
imp 2247 89
imp 2248 89
imp 236 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 1183 1292
all 2258
imp 2259 89
imp 1179 2260
imp 2261 89
imp 2262 89
imp 236 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 1004 2243
all 2272
imp 2273 89
imp 999 2274
imp 2275 89
imp 2276 89
imp 236 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2271 2285
imp 2257 2286
all 2287
all 2288
all 2289
v n21
= 2291 1107
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 1104 2296
imp 2297 89
imp 2298 320
imp 2299 89
imp 2300 89
imp 257 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 1097 2309
all 2310
imp 2311 89
imp 1093 2312
imp 2313 89
imp 2314 89
imp 236 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 320
imp 2324 89
imp 2325 89
imp 257 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 915 2334
all 2335
imp 2336 89
imp 911 2337
imp 2338 89
imp 2339 89
imp 236 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 1105 1191
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 1189 2353
imp 2354 89
imp 2355 320
imp 2356 89
imp 2357 89
imp 257 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 1183 2366
all 2367
imp 2368 89
imp 1179 2369
imp 2370 89
imp 2371 89
imp 236 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1004 2334
all 2381
imp 2382 89
imp 999 2383
imp 2384 89
imp 2385 89
imp 236 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2380 2394
imp 2348 2395
all 2396
all 2397
all 2398
all 2399
spec 1244 248 1475
spec 2400 127 2401
spec 2290 112 2402
spec 2191 17 2403
spec 2087 5 2404
spec 1908 1 2405
mp 1164 2406 1475
mp 1223 2407 1475
mp 1237 1820 2408
intro 2409
mp 1819 1475 2410
intro 2411
gen 2412
mp 1607 1709 2413
intro 2414
dne 2415
mp 1605 1475 2416
intro 2417
gen 2418
mp 1333 1475 2419
intro 2420
dne 2421
intro 2422
gen 2423
mp 1373 1579 2424
gen 2425
gen 2426
gen 2427
intro 2428
+ 248 127
s 2430
+ 2431 1
= 2432 1712
imp 2433 89
all 2434
imp 2435 89
+ 1717 2430
= 17 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2436 2442
imp 2443 89
imp 2444 1805
imp 2445 89
imp 2446 89
imp 236 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 374 248
s 2456
+ 2457 1
= 2458 2053
imp 2459 89
all 2460
imp 2461 89
+ 2058 2456
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 2073
imp 2471 89
imp 2472 89
imp 236 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
= 169 1386
imp 2482 89
all 2483
imp 2484 89
= 7 580
imp 2486 89
all 2487
imp 2488 89
* 1 580
+ 2490 5
= 374 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 464
imp 2485 2499
all 2500
all 2501
imp 2502 89
imp 2470 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
s 260
* 2511 5
s 2512
= 258 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 112
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
= 169 1246
imp 2527 89
all 2528
imp 2529 89
imp 710 464
imp 2530 2531
all 2532
all 2533
imp 2534 89
imp 2526 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
+ 112 17
= 276 872
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 870 2549
imp 2550 89
imp 2551 464
imp 864 2552
all 2553
all 2554
imp 2555 89
imp 860 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
all 2564
all 2565
spec 895 5 1475
spec 2566 1 2567
spec 893 743 2568
spec 2543 2544 2569
+ 379 374
s 2571
+ 2572 1
= 2573 2513
imp 2574 89
all 2575
imp 2576 89
+ 2518 2571
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
= 7 1386
imp 2586 89
all 2587
imp 2588 89
imp 2589 2159
all 2590
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 236 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
+ 259 379
s 2604
+ 2605 1
s 1386
* 2607 5
s 2608
= 2606 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 2604
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
= 7 1246
imp 2623 89
all 2624
imp 2625 89
s 1098
* 2627 5
s 2628
= 258 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 112
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
= 7 1105
imp 2643 89
all 2644
imp 2645 89
imp 2646 2218
all 2647
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2651 89
imp 236 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 320
imp 2661 89
imp 2662 89
imp 257 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2626 2671
all 2672
imp 2673 89
imp 2622 2674
imp 2675 89
imp 2676 89
imp 236 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
= 112 229
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 227 2690
imp 2691 89
= 112 2578
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2577 2697
imp 2698 89
= 374 250
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 247 2704
imp 2705 89
= 374 312
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 310 2711
imp 2712 89
imp 2713 89
imp 2148 2714
imp 2715 89
imp 2716 89
imp 2706 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2589 2725
all 2726
imp 2727 89
imp 2699 2728
imp 2729 89
imp 2730 89
imp 2692 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
spec 2683 5 1475
spec 2734 1 1475
* 51 112
s 2739
= 216 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 0
= 127 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
= 216 1726
imp 2754 89
all 2755
imp 2756 89
= 216 260
imp 2758 89
all 2759
imp 2760 89
* 51 127
s 2762
= 7 2763
imp 2764 89
all 2765
imp 2766 89
* 1 2763
+ 2768 5
= 248 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
* 51 17
s 2777
= 7 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 5
= 112 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2776 2791
imp 2761 2792
spec 2501 0 1475
spec 2793 0 2794
spec 220 374 1475
mp 2757 2795 2796
mp 2753 2797 1475
mp 236 1475 2798
mp 2470 1475 1475
= 1 379
imp 2801 89
* 241 374
s 2803
= 169 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 379 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
* 304 374
s 2818
= 303 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 18
= 379 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 1981 2833
imp 2834 89
imp 2835 89
imp 2817 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
* 241 379
s 2844
= 169 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 259 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
* 304 379
s 2859
= 303 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 18
= 259 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2148 2874
imp 2875 89
imp 2876 89
imp 2858 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 280 2885
spec 2886 1 1475
mp 1866 2887 1475
* 743 248
s 2889
= 169 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 17
= 374 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
* 919 1947
s 2904
= 7 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 5
= 2114 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 320
imp 2919 89
imp 2920 89
imp 257 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2107 2929
all 2930
imp 2931 89
imp 2103 2932
imp 2933 89
imp 2934 89
imp 236 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
* 1335 248
s 2944
= 303 2945
imp 2946 89
all 2947
imp 2948 89
* 1 2945
+ 2950 18
= 374 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2949 2956
imp 2957 89
imp 2958 89
imp 2943 2959
imp 2960 89
imp 2961 89
imp 2903 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
* 745 374
s 2971
= 169 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 17
= 379 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
* 2010 2114
s 2986
= 7 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 5
= 2198 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 320
imp 3001 89
imp 3002 89
imp 257 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2646 3011
all 3012
imp 3013 89
imp 2642 3014
imp 3015 89
imp 3016 89
imp 236 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
* 984 374
s 3026
= 303 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 18
= 379 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 3025 3041
imp 3042 89
imp 3043 89
imp 2985 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
= 258 2890
imp 3053 89
all 3054
imp 3055 89
+ 2895 112
= 374 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
s 135
+ 3065 1
= 3066 2945
imp 3067 89
all 3068
imp 3069 89
+ 2950 135
= 374 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 2943 3079
imp 3080 89
imp 3081 89
imp 3064 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
spec 3050 5 1475
spec 3085 1 1475
= 258 1246
imp 3090 89
all 3091
imp 3092 89
= 744 1078
imp 3094 89
all 3095
imp 3096 89
* 743 379
s 3098
= 7 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 5
= 259 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
= 7 2890
imp 3113 89
all 3114
imp 3115 89
+ 2895 5
= 374 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3112 3124
imp 3097 3125
= 169 1731
imp 3127 89
all 3128
imp 3129 89
* 168 259
s 3131
= 7 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 5
= 276 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 710
imp 3130 3146
all 3147
spec 3148 17 1475
spec 3126 5 3149
mp 3093 3150 1475
mp 2817 3151 1475
mp 257 1475 3152
mp 1981 1475 1475
+ 304 1
= 3155 1246
imp 3156 89
all 3157
imp 3158 89
+ 1335 1
= 3160 1078
imp 3161 89
all 3162
imp 3163 89
* 1335 379
s 3165
= 7 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 5
= 259 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
= 7 2945
imp 3180 89
all 3181
imp 3182 89
+ 2950 5
= 374 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 3179 3191
imp 3164 3192
spec 3148 168 1475
spec 3193 8 3194
= 258 920
imp 3196 89
all 3197
imp 3198 89
= 744 5
imp 3200 89
all 3201
imp 3202 89
= 3160 6
imp 3204 89
all 3205
imp 3206 89
imp 3203 3207
spec 175 168 1475
spec 3208 276 3209
mp 3199 3210 1475
mp 3159 3195 3211
mp 2832 3212 1475
mp 319 3154 3213
intro 3214
mp 1983 3153 3215
intro 3216
mp 1986 3089 3217
intro 3218
mp 3087 3088 3219
intro 3220
intro 3221
mp 2832 1475 1475
intro 3223
intro 3224
mp 2834 1475 3225
intro 3226
dne 3227
mp 2832 3222 3228
intro 3229
intro 3154
intro 3231
mp 2834 1475 3232
intro 3233
dne 3234
mp 1981 3230 3235
intro 3236
mp 2835 1475 1475
intro 3238
intro 3239
mp 2837 1475 3240
intro 3241
dne 3242
mp 2835 3237 3243
intro 3244
mp 2817 1475 1475
intro 3246
intro 3247
mp 2837 1475 3248
intro 3249
dne 3250
mp 2817 3245 3251
intro 3252
mp 2838 3253 1475
mp 3052 1475 3254
intro 3255
gen 3256
mp 2840 1475 3257
intro 3258
dne 3259
mp 2970 1475 3260
intro 3261
gen 3262
mp 2843 2888 3263
intro 3264
dne 3265
intro 3266
= 8 259
imp 3268 89
all 3269
imp 3270 89
spec 210 1 1475
spec 209 379 3272
spec 506 1 1475
spec 505 379 3274
mp 2070 3275 1475
mp 3271 3273 3276
mp 2802 3277 1475
mp 1866 3267 3278
mp 1992 1475 3279
intro 3280
= 169 583
imp 3282 89
all 3283
imp 3284 89
* 1 583
+ 3286 17
= 374 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
* 304 248
s 3295
= 303 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 18
= 374 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 3309 89
imp 2148 3310
imp 3311 89
imp 3312 89
imp 3294 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
= 1 5
refl 1
law 3323
subst 3322 1 379 1475 3324
+ 260 1
* 1386 112
s 3327
= 3326 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 259
= 127 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
+ 112 1266
* 3342 3342
+ 3343 112
s 3344
* 3345 1105
s 3346
= 7 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 5
= 1757 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 320
imp 3361 89
imp 3362 89
imp 257 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 1750 3371
all 3372
imp 3373 89
imp 1746 3374
imp 3375 89
imp 3376 89
imp 236 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 259 5
s 3386
+ 3387 1
* 2607 112
s 3389
= 3388 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 3386
= 127 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3385 3404
imp 3405 89
imp 3406 89
imp 3341 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
* 1246 127
s 3413
= 169 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 17
= 248 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
+ 112 1098
* 3428 3428
+ 3429 112
s 3430
* 3431 1757
s 3432
= 7 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 5
= 1947 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 320
imp 3447 89
imp 3448 89
imp 257 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 1940 3457
all 3458
imp 3459 89
imp 1936 3460
imp 3461 89
imp 3462 89
imp 236 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
s 1246
* 3472 127
s 3473
= 303 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 18
= 248 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
imp 3487 89
imp 3471 3488
imp 3489 89
imp 3490 89
imp 3427 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
spec 3497 374 1475
+ 1726 1
* 260 17
s 3500
= 3499 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 379
= 112 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
= 3326 1080
imp 3515 89
all 3516
imp 3517 89
+ 1085 259
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
+ 112 292
* 3527 3527
+ 3528 112
s 3529
* 3530 1098
s 3531
= 7 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 5
= 1105 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 320
imp 3546 89
imp 3547 89
imp 257 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 1097 3556
all 3557
imp 3558 89
imp 3526 3559
imp 3560 89
imp 3561 89
imp 236 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
* 2511 17
s 3571
= 2573 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 2571
= 112 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
imp 3570 3586
imp 3587 89
imp 3588 89
imp 3514 3589
imp 3590 89
spec 3410 248 1475
* 260 127
s 3593
= 3499 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 379
= 248 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
= 3326 260
imp 3608 89
all 3609
imp 3610 89
+ 1386 1
= 3612 1386
imp 3613 89
all 3614
imp 3615 89
* 1386 248
s 3617
= 7 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 5
= 374 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
= 7 3328
imp 3632 89
all 3633
imp 3634 89
+ 3333 5
= 127 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3631 3643
imp 3616 3644
= 248 825
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 823 3650
imp 3651 89
imp 710 3652
imp 2530 3653
all 3654
spec 3655 379 1475
spec 3645 374 3656
spec 92 1726 1475
mp 3611 3657 3658
mp 3607 3659 1475
mp 3514 1475 3660
mp 3570 1475 1475
mp 3585 3662 1475
intro 3663
mp 3588 3661 3664
intro 3665
mp 3591 3592 3666
intro 3667
mp 3412 3498 3668
intro 3669
subst 3321 379 1 3325 3670
mp 1992 1475 3671
intro 3672
mp 2802 3281 3673
intro 3674
dne 3675
intro 3676
gen 3677
mp 2072 2800 3678
intro 3679
mp 2472 2799 3680
intro 3681
mp 2475 2738 3682
intro 3683
mp 2736 2737 3684
intro 3685
intro 3686
mp 2502 1475 1475
intro 3688
intro 3689
mp 2504 1475 3690
intro 3691
dne 3692
mp 2502 3687 3693
intro 3694
intro 2800
intro 3696
mp 2504 1475 3697
intro 3698
dne 3699
mp 2470 3695 3700
intro 3701
mp 2505 3702 1475
mp 2685 1475 3703
intro 3704
gen 3705
mp 2507 1475 3706
intro 3707
dne 3708
mp 2603 1475 3709
intro 3710
gen 3711
mp 2510 2570 3712
intro 3713
dne 3714
intro 3715
mp 1152 1475 1475
intro 3717
intro 3718
mp 1154 1475 3719
intro 3720
dne 3721
mp 1152 3716 3722
intro 3723
mp 911 1475 1475
intro 3725
intro 3726
mp 1154 1475 3727
intro 3728
dne 3729
mp 911 3724 3730
intro 3731
mp 1155 1475 1475
intro 3733
intro 3734
mp 1157 1475 3735
intro 3736
dne 3737
mp 1155 3732 3738
intro 3739
mp 236 1475 1475
intro 3741
intro 3742
mp 1157 1475 3743
intro 3744
dne 3745
mp 236 3740 3746
intro 3747
mp 1158 3748 1475
mp 2481 1475 3749
intro 3750
gen 3751
mp 1160 1475 3752
intro 3753
dne 3754
mp 2455 1475 3755
intro 3756
gen 3757
mp 1163 1475 3758
intro 3759
dne 3760
intro 3761
intro 3762
gen 3763
gen 3764
gen 3765
gen 3766
gen 3767
gen 3768
mp 1245 2429 3769
intro 3770
imp 1354 1056
all 3772
imp 3773 89
imp 1350 3774
imp 3775 89
imp 3776 89
imp 236 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 1073 3788
all 3789
+ 112 379
* 3791 3791
+ 3792 112
s 3793
* 3794 259
s 3795
= 7 3796
imp 3797 89
all 3798
imp 3799 89
* 1 3796
+ 3801 5
= 276 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3800 3807
imp 3808 89
imp 3809 320
imp 3810 89
imp 3811 89
imp 257 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 240 3820
all 3821
imp 3822 89
imp 1385 3823
imp 3824 89
imp 3825 89
imp 236 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
ind 1073
spec 3835 0 1475
* 378 259
s 3840
= 7 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 5
= 276 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 320
imp 3855 89
imp 3856 89
imp 257 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 240 3865
all 3866
imp 3867 89
imp 236 3868
imp 3869 89
imp 3870 89
imp 236 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 920 387
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 385 3884
imp 3885 89
imp 3886 320
imp 3887 89
imp 3888 89
imp 257 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 240 3897
all 3898
imp 3899 89
imp 236 3900
imp 3901 89
imp 3902 89
imp 236 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
all 3911
spec 421 17 1475
spec 3912 5 3913
spec 3879 1 3914
mp 419 3839 3915
intro 3916
mp 3837 3838 3917
imp 1591 1007
imp 3919 89
imp 3920 89
imp 236 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 980 89
all 3933
imp 710 89
all 3935
imp 3936 89
+ 5 17
* 3938 3938
+ 3939 5
= 259 457
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 446 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
all 3950
spec 474 127 1475
spec 3951 112 3952
spec 3937 3940 3953
* 2010 927
s 3955
= 7 3956
imp 3957 89
all 3958
imp 3959 89
* 1 3956
+ 3961 5
= 285 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3960 3967
imp 3968 89
imp 3969 320
imp 3970 89
imp 3971 89
imp 257 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 1730 3980
all 3981
imp 3982 89
imp 1725 3983
imp 3984 89
imp 3985 89
imp 236 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
spec 3995 8 1475
imp 1183 3980
all 3999
imp 4000 89
imp 1833 4001
imp 4002 89
imp 4003 89
imp 236 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
+ 127 248
* 4013 4013
+ 4014 127
s 4015
* 4016 374
s 4017
= 7 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 5
= 379 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
imp 1895 3983
imp 4032 89
imp 4033 89
imp 236 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4031 4042
imp 4012 4043
+ 112 927
* 4045 4045
+ 4046 112
s 4047
* 4048 285
s 4049
= 7 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 5
= 292 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 320
imp 4064 89
imp 4065 89
imp 257 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 1866 4074
all 4075
imp 4076 89
imp 1920 4077
imp 4078 89
imp 4079 89
imp 236 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
+ 248 374
* 4089 4089
+ 4090 248
s 4091
* 4092 379
s 4093
= 7 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 5
= 259 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 2070 4074
all 4108
imp 4109 89
imp 2066 4110
imp 4111 89
imp 4112 89
imp 236 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4107 4121
imp 4088 4122
all 4123
+ 112 285
* 4125 4125
+ 4126 112
s 4127
* 4128 292
s 4129
= 7 4130
imp 4131 89
all 4132
imp 4133 89
* 1 4130
+ 4135 5
= 1266 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4134 4141
imp 4142 89
imp 4143 320
imp 4144 89
imp 4145 89
imp 257 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 915 4154
all 4155
imp 4156 89
imp 911 4157
imp 4158 89
imp 4159 89
imp 236 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 1004 4154
all 4169
imp 4170 89
imp 999 4171
imp 4172 89
imp 4173 89
imp 236 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 3809 4182
imp 4168 4183
all 4184
all 4185
* 919 1266
s 4187
= 7 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 5
= 1098 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4201 320
imp 4202 89
imp 4203 89
imp 257 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 915 4212
all 4213
imp 4214 89
imp 911 4215
imp 4216 89
imp 4217 89
imp 236 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
* 965 276
s 4227
= 7 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 5
= 920 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
imp 1004 4212
all 4242
imp 4243 89
imp 999 4244
imp 4245 89
imp 4246 89
imp 236 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4241 4255
imp 4226 4256
all 4257
all 4258
all 4259
= 1105 929
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 926 4265
imp 4266 89
imp 4267 320
imp 4268 89
imp 4269 89
imp 257 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 915 4278
all 4279
imp 4280 89
imp 911 4281
imp 4282 89
imp 4283 89
imp 236 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
= 927 973
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 971 4297
imp 4298 89
imp 1004 4278
all 4300
imp 4301 89
imp 999 4302
imp 4303 89
imp 4304 89
imp 236 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4299 4313
imp 4292 4314
all 4315
all 4316
all 4317
all 4318
spec 1025 248 1475
spec 4319 127 4320
spec 4260 112 4321
spec 4186 17 4322
spec 4124 5 4323
spec 4044 1 4324
mp 961 4325 1475
mp 980 4326 1475
mp 1018 3998 4327
intro 4328
mp 3997 1475 4329
intro 4330
gen 4331
mp 3934 3954 4332
intro 4333
dne 4334
mp 3932 1475 4335
intro 4336
gen 4337
mp 1072 1475 4338
intro 4339
dne 4340
intro 4341
gen 4342
mp 3790 3918 4343
gen 4344
gen 4345
gen 4346
mp 1077 3771 4347
intro 4348
imp 2444 3983
imp 4350 89
imp 4351 89
imp 236 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2470 4110
imp 4361 89
imp 4362 89
imp 236 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 2589 4154
all 4372
imp 4373 89
imp 2585 4374
imp 4375 89
imp 4376 89
imp 236 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
* 3530 1266
s 4386
= 7 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 5
= 1098 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 320
imp 4401 89
imp 4402 89
imp 257 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 2626 4411
all 4412
imp 4413 89
imp 2622 4414
imp 4415 89
imp 4416 89
imp 236 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4143 2714
imp 4426 89
imp 4427 89
imp 2706 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 2589 4436
all 4437
imp 4438 89
imp 2699 4439
imp 4440 89
imp 4441 89
imp 2692 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
spec 4423 5 1475
spec 4445 1 1475
imp 4063 2833
imp 4450 89
imp 4451 89
imp 2817 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4143 2874
imp 4460 89
imp 4461 89
imp 2858 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 280 4470
spec 4471 1 1475
mp 1866 4472 1475
+ 127 285
* 4474 4474
+ 4475 127
s 4476
* 4477 292
s 4478
= 7 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 5
= 1266 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 2959
imp 4493 89
imp 4494 89
imp 2903 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
+ 248 292
* 4504 4504
+ 4505 248
s 4506
* 4507 1266
s 4508
= 7 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 5
= 1098 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
imp 4522 3041
imp 4523 89
imp 4524 89
imp 2985 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4492 3079
imp 4534 89
imp 4535 89
imp 3064 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
spec 4531 5 1475
spec 4539 1 1475
mp 4063 1475 1475
mp 319 4544 3213
intro 4545
mp 4065 3153 4546
intro 4547
mp 4068 4543 4548
intro 4549
mp 4541 4542 4550
intro 4551
intro 4552
mp 4450 1475 3225
intro 4554
dne 4555
mp 2832 4553 4556
intro 4557
intro 4544
intro 4559
mp 4450 1475 4560
intro 4561
dne 4562
mp 4063 4558 4563
intro 4564
mp 4451 1475 1475
intro 4566
intro 4567
mp 4453 1475 4568
intro 4569
dne 4570
mp 4451 4565 4571
intro 4572
mp 4453 1475 3248
intro 4574
dne 4575
mp 2817 4573 4576
intro 4577
mp 4454 4578 1475
mp 4533 1475 4579
intro 4580
gen 4581
mp 4456 1475 4582
intro 4583
dne 4584
mp 4503 1475 4585
intro 4586
gen 4587
mp 4459 4473 4588
intro 4589
dne 4590
intro 4591
mp 1866 4592 3278
mp 4074 1475 4593
intro 4594
imp 4143 3310
imp 4596 89
imp 4597 89
imp 3294 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
+ 276 920
* 4607 4607
+ 4608 276
s 4609
* 4610 927
s 4611
= 7 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 5
= 285 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 3404
imp 4626 89
imp 4627 89
imp 3341 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
+ 920 927
* 4634 4634
+ 4635 920
s 4636
* 4637 285
s 4638
= 7 4639
imp 4640 89
all 4641
imp 4642 89
* 1 4639
+ 4644 5
= 292 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
imp 4652 3488
imp 4653 89
imp 4654 89
imp 3427 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
spec 4661 374 1475
+ 1000 1
+ 259 276
* 4664 4664
+ 4665 259
s 4666
* 4667 920
s 4668
= 4663 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 374
= 927 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 3586
imp 4683 89
imp 4684 89
imp 3514 4685
imp 4686 89
spec 4631 248 1475
mp 4682 1475 1475
mp 3585 4689 1475
intro 4690
mp 4684 3661 4691
intro 4692
mp 4687 4688 4693
intro 4694
mp 4633 4662 4695
intro 4696
subst 4606 379 1 3325 4697
mp 4074 1475 4698
intro 4699
mp 2802 4595 4700
intro 4701
dne 4702
intro 4703
gen 4704
mp 4109 2800 4705
intro 4706
mp 4362 2799 4707
intro 4708
mp 4365 4449 4709
intro 4710
mp 4447 4448 4711
intro 4712
intro 4713
mp 2502 4714 3693
intro 4715
mp 2470 4716 3700
intro 4717
mp 2505 4718 1475
mp 4425 1475 4719
intro 4720
gen 4721
mp 2507 1475 4722
intro 4723
dne 4724
mp 4385 1475 4725
intro 4726
gen 4727
mp 2510 2570 4728
intro 4729
dne 4730
intro 4731
mp 949 1475 1475
intro 4733
intro 4734
mp 951 1475 4735
intro 4736
dne 4737
mp 949 4732 4738
intro 4739
mp 951 1475 3727
intro 4741
dne 4742
mp 911 4740 4743
intro 4744
mp 952 1475 1475
intro 4746
intro 4747
mp 954 1475 4748
intro 4749
dne 4750
mp 952 4745 4751
intro 4752
mp 954 1475 3743
intro 4754
dne 4755
mp 236 4753 4756
intro 4757
mp 955 4758 1475
mp 4371 1475 4759
intro 4760
gen 4761
mp 957 1475 4762
intro 4763
dne 4764
mp 4360 1475 4765
intro 4766
gen 4767
mp 960 1475 4768
intro 4769
dne 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
gen 4776
gen 4777
gen 4778
mp 1026 4349 4779
intro 4780
imp 563 522
imp 483 4782
all 4783
+ 248 17
+ 4785 1
= 4786 5
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
imp 4793 89
imp 483 4794
imp 4795 89
imp 4796 89
all 4797
+ 374 112
+ 4799 1
= 4800 5
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 525 4805
imp 4806 89
imp 4807 89
imp 483 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
spec 535 113 1475
spec 4813 5 4814
= 169 379
imp 4816 89
all 4817
imp 4818 89
imp 3145 464
imp 4819 4820
all 4821
all 4822
imp 4823 89
imp 911 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 879 832
imp 864 4833
all 4834
all 4835
imp 4836 89
all 4837
+ 248 1
= 4839 5
imp 4840 89
all 4841
imp 4842 89
= 8 248
imp 4844 89
all 4845
imp 4846 89
imp 4847 522
imp 483 4848
all 4849
+ 374 1
= 4851 5
imp 4852 89
all 4853
imp 4854 89
imp 3145 832
imp 4819 4856
all 4857
all 4858
imp 4859 89
all 4860
imp 4861 89
imp 4855 4862
imp 4850 4863
imp 483 4864
+ 379 1
= 4866 5
imp 4867 89
all 4868
imp 4869 89
* 168 276
s 4871
= 7 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 5
= 920 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
imp 4885 832
imp 695 4886
all 4887
all 4888
imp 4889 89
all 4890
imp 4891 89
imp 4870 4892
imp 525 4893
imp 483 4894
all 4895
+ 259 1
= 4897 5
imp 4898 89
all 4899
imp 4900 89
= 927 703
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 701 4906
imp 4907 89
imp 4908 832
imp 695 4909
all 4910
all 4911
imp 4912 89
all 4913
imp 4914 89
imp 4901 4915
imp 525 4916
imp 483 4917
all 4918
all 4919
spec 845 127 1475
spec 4920 112 4921
spec 4896 17 4922
spec 4865 1 4923
mp 483 4924 1475
mp 4784 4925 1475
= 4839 4785
imp 4927 89
all 4928
imp 4929 89
= 4851 4799
imp 4931 89
all 4932
imp 4933 89
imp 4804 4855
imp 4934 4935
= 4866 17
imp 4937 89
all 4938
imp 4939 89
imp 108 4870
imp 4940 4941
all 4942
+ 127 5
spec 125 127 1475
spec 4943 4944 4945
spec 4936 1 4946
= 4944 4944
spec 4928 5 1475
refl 4944
law 4950
mp 4948 4949 4951
intro 4952
mp 4930 4947 4953
mp 4790 4954 1475
mp 4843 4926 4955
= 169 259
imp 4957 89
all 4958
imp 4959 89
imp 4885 464
imp 4960 4961
all 4962
all 4963
imp 4964 89
imp 1833 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
* 745 112
s 4974
= 744 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 127
= 5 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
= 127 2491
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 2489 4993
imp 4994 89
= 112 2491
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 2489 5000
imp 5001 89
imp 4995 5002
imp 4819 5003
all 5004
all 5005
imp 5006 89
imp 4988 5007
imp 5008 89
imp 5009 89
all 5010
imp 4847 615
imp 483 5012
all 5013
= 8 374
imp 5015 89
all 5016
imp 5017 89
imp 5018 681
imp 483 5019
all 5020
* 1000 127
s 5022
= 169 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 17
= 5 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
= 248 703
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 701 5041
imp 5042 89
imp 5043 717
imp 4960 5044
all 5045
all 5046
imp 5047 89
imp 5036 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 518 5053
imp 5021 5054
imp 677 5055
imp 518 567
imp 483 5057
all 5058
= 5 3287
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 3285 5064
imp 5065 89
= 374 872
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 870 5071
imp 5072 89
= 112 872
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 870 5078
imp 5079 89
imp 5073 5080
imp 695 5081
all 5082
all 5083
imp 5084 89
imp 5066 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 563 5090
imp 5059 5091
imp 559 5092
all 5093
spec 733 1 1475
spec 732 5 5095
spec 5094 112 5096
spec 5056 17 5097
mp 479 5098 1475
mp 5014 5099 1475
= 4800 17
imp 5101 89
all 5102
imp 5103 89
= 113 4799
imp 5105 89
all 5106
imp 5107 89
+ 379 127
= 128 5109
imp 5110 89
all 5111
imp 5112 89
+ 5109 1
= 5114 5
imp 5115 89
all 5116
imp 5117 89
imp 5118 817
imp 5113 5119
= 4839 17
imp 5121 89
all 5122
imp 5123 89
imp 108 4843
imp 5124 5125
all 5126
spec 125 17 1475
spec 5127 4785 5128
spec 5120 5 5129
+ 17 248
= 5131 4785
spec 5106 248 1475
+ 1 112
= 113 5134
spec 15 17 1475
spec 5135 248 5136
mp 5132 5133 5137
intro 5138
mp 5108 5130 5139
mp 5104 5140 1475
mp 117 5100 5141
= 4663 1849
imp 5143 89
all 5144
imp 5145 89
+ 1854 374
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
= 169 276
imp 5155 89
all 5156
imp 5157 89
* 168 920
s 5159
= 7 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 5
= 927 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 5173 464
imp 5158 5174
all 5175
all 5176
imp 5177 89
imp 5154 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
spec 5184 1 1475
imp 3145 5002
imp 4819 5188
all 5189
all 5190
imp 5191 89
imp 4988 5192
imp 5193 89
spec 4968 17 1475
mp 4988 1475 1475
= 258 259
imp 5197 89
all 5198
imp 5199 89
= 7 2804
imp 5201 89
all 5202
imp 5203 89
+ 2809 5
= 248 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5204 5210
imp 5211 89
= 127 5205
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5204 5217
imp 5218 89
imp 5212 5219
imp 5200 5220
= 248 872
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 870 5226
imp 5227 89
imp 5073 5228
imp 5158 5229
all 5230
spec 5231 5 1475
spec 5221 1 5232
mp 4819 5233 1475
* 241 276
s 5235
= 7 5236
imp 5237 89
all 5238
imp 5239 89
* 1 5236
+ 5241 5
= 920 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5240 5247
imp 5248 89
imp 5249 5212
imp 5200 5250
imp 5173 5073
imp 5158 5252
all 5253
spec 5254 5 1475
spec 5251 1 5255
mp 4819 5256 1475
mp 3145 5257 1475
mp 4995 5234 5258
intro 5259
intro 5260
gen 5261
gen 5262
mp 5191 5196 5263
intro 5264
mp 5194 5195 5265
intro 5266
mp 4970 5187 5267
intro 5268
intro 5269
mp 5006 1475 1475
intro 5271
intro 5272
mp 5008 1475 5273
intro 5274
dne 5275
mp 5006 5270 5276
intro 5277
intro 5196
intro 5279
mp 5008 1475 5280
intro 5281
dne 5282
mp 4988 5278 5283
intro 5284
mp 5009 5285 1475
mp 5186 1475 5286
intro 5287
gen 5288
mp 5011 5142 5289
intro 5290
dne 5291
mp 4973 1475 5292
intro 5293
gen 5294
mp 4838 4956 5295
intro 5296
dne 5297
intro 5298
mp 4790 1475 1475
intro 5300
intro 5301
mp 4792 1475 5302
intro 5303
dne 5304
mp 4790 5299 5305
intro 5306
mp 4784 1475 1475
intro 5308
intro 5309
mp 4792 1475 5310
intro 5311
dne 5312
mp 4784 5307 5313
intro 5314
mp 4793 1475 1475
intro 5316
intro 5317
mp 4795 1475 5318
intro 5319
dne 5320
mp 4793 5315 5321
intro 5322
mp 483 1475 1475
intro 5324
intro 5325
mp 4795 1475 5326
intro 5327
dne 5328
mp 483 5323 5329
intro 5330
mp 4796 5331 1475
mp 4832 1475 5332
intro 5333
gen 5334
mp 4798 4815 5335
intro 5336
dne 5337
gen 5338
gen 5339
gen 5340
gen 5341
mp 896 4781 5342
intro 5343
= 169 127
imp 5345 89
all 5346
imp 5347 89
imp 879 5002
imp 5348 5349
all 5350
all 5351
imp 5352 89
all 5353
imp 5354 89
imp 518 5355
all 5356
= 25 17
imp 5358 89
all 5359
imp 5360 89
spec 5356 5 1475
spec 92 5 1475
mp 5361 5362 5363
intro 5364
= 169 743
imp 5366 89
all 5367
imp 5368 89
imp 5369 5349
all 5370
all 5371
imp 5372 89
all 5373
imp 5374 89
imp 622 5375
imp 5356 5376
all 5377
= 2 17
imp 5379 89
all 5380
imp 5381 89
= 169 0
imp 5383 89
all 5384
imp 5385 89
imp 5386 833
all 5387
all 5388
imp 5389 89
all 5390
imp 5391 89
imp 5382 5392
ind 5356
= 0 457
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 446 5399
imp 5400 89
imp 2498 5401
imp 5386 5402
all 5403
all 5404
spec 5390 0 1475
= 169 17
imp 5407 89
all 5408
imp 5409 89
spec 181 5 1475
= 258 0
imp 5412 89
all 5413
imp 5414 89
= 258 5
imp 5416 89
all 5417
imp 5418 89
imp 97 5419
imp 5415 5420
= 744 17
imp 5422 89
all 5423
imp 5424 89
imp 108 3203
imp 5425 5426
all 5427
spec 125 6 1475
spec 5428 0 5429
spec 5421 5 5430
mp 5386 5431 1475
spec 97 5 1475
mp 5382 5432 5433
mp 5410 5411 5434
intro 5435
dne 5436
intro 5437
intro 5438
gen 5439
gen 5440
mp 5405 5406 5441
intro 5442
intro 5443
mp 5393 5394 5444
mp 518 1475 1475
= 169 745
imp 5447 89
all 5448
imp 5449 89
imp 3145 717
imp 5450 5451
all 5452
all 5453
imp 5454 89
all 5455
imp 5456 89
= 379 5205
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5204 5462
imp 5463 89
imp 5464 89
all 5465
imp 879 89
all 5467
imp 5468 89
= 276 457
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 446 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
all 5479
spec 474 248 1475
spec 5480 127 5481
spec 5469 5 5482
= 169 1000
imp 5484 89
all 5485
imp 5486 89
imp 4885 5080
imp 5487 5488
all 5489
all 5490
imp 5491 89
all 5492
imp 5493 89
= 5 2896
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 2894 5499
imp 5500 89
imp 5228 5080
imp 864 5502
all 5503
all 5504
imp 5505 89
imp 5501 5506
imp 5507 89
imp 5508 89
all 5509
= 216 248
imp 5511 89
all 5512
imp 5513 89
= 59 374
imp 5515 89
all 5516
imp 5517 89
imp 4847 5518
imp 483 5519
all 5520
= 5 2978
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 2976 5526
imp 5527 89
= 374 3138
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 3136 5533
imp 5534 89
= 112 3138
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 3136 5540
imp 5541 89
imp 5535 5542
imp 4819 5543
all 5544
all 5545
imp 5546 89
imp 5528 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 4847 5552
imp 5521 5553
imp 5514 5554
= 216 374
imp 5556 89
all 5557
imp 5558 89
= 59 379
imp 5560 89
all 5561
imp 5562 89
imp 518 5563
imp 483 5564
all 5565
= 5 2851
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 2849 5571
imp 5572 89
= 379 4878
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 4876 5578
imp 5579 89
= 112 4878
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 4876 5585
imp 5586 89
imp 5580 5587
imp 695 5588
all 5589
all 5590
imp 5591 89
imp 5573 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5018 5597
imp 5566 5598
imp 5559 5599
all 5600
= 259 703
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 701 5606
imp 5607 89
imp 5608 717
imp 695 5609
all 5610
all 5611
imp 5612 89
imp 691 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 518 5618
imp 684 5619
imp 677 5620
all 5621
all 5622
spec 733 5 1475
spec 5623 112 5624
spec 5601 17 5625
spec 5555 1 5626
mp 559 5627 1475
= 8 379
imp 5629 89
all 5630
imp 5631 89
imp 5632 5518
imp 483 5633
spec 5634 1 1475
mp 483 5635 1475
= 128 374
imp 5637 89
all 5638
imp 5639 89
= 25 248
imp 5641 89
all 5642
imp 5643 89
imp 4843 108
imp 5644 5645
spec 125 1 1475
spec 124 112 5647
spec 5646 248 5648
mp 563 5649 1475
mp 5640 5650 1475
mp 5018 5636 5651
intro 5652
intro 5653
gen 5654
mp 570 5628 5655
= 4866 127
imp 5657 89
all 5658
imp 5659 89
= 25 259
imp 5661 89
all 5662
imp 5663 89
imp 4901 108
imp 5664 5665
spec 124 374 5647
spec 5666 112 5667
imp 3112 3271
= 8 276
imp 5670 89
all 5671
imp 5672 89
imp 3145 5673
all 5674
= 920 457
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 446 5680
imp 5681 89
= 8 920
imp 5683 89
all 5684
imp 5685 89
imp 5682 5686
all 5687
all 5688
spec 738 374 1475
spec 5689 248 5690
spec 5675 17 5691
spec 5669 1 5692
mp 5464 5693 1475
mp 5632 5668 5694
mp 5660 5695 1475
mp 563 5656 5696
= 169 1726
imp 5698 89
all 5699
imp 5700 89
imp 5173 5542
imp 5701 5702
all 5703
all 5704
imp 5705 89
all 5706
imp 5707 89
spec 5706 1 1475
= 5 248
imp 5710 89
= 258 379
imp 5712 89
all 5713
imp 5714 89
* 241 259
s 5716
= 7 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 5
= 374 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
= 127 5723
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5721 5735
imp 5736 89
imp 5730 5737
imp 5715 5738
= 248 4878
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 4876 5744
imp 5745 89
imp 5580 5746
imp 4960 5747
all 5748
spec 5749 5 1475
spec 5739 1 5750
mp 864 5751 1475
* 241 920
s 5753
= 7 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 5
= 927 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 5730
imp 5715 5768
* 168 927
s 5770
= 7 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 5
= 285 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5784 5580
imp 4960 5785
all 5786
spec 5787 5 1475
spec 5769 1 5788
mp 864 5789 1475
mp 4885 5790 1475
mp 5228 5752 5791
intro 5792
= 25 374
imp 5794 89
all 5795
imp 5796 89
= 17 1
imp 5798 89
imp 5799 5419
imp 121 5800
spec 210 5 1475
spec 5801 248 5802
= 258 6
imp 5804 89
all 5805
imp 5806 89
imp 5807 121
spec 506 5 1475
spec 5808 248 5809
mp 5487 5810 1475
mp 5797 5803 5811
mp 5711 5812 1475
mp 864 5793 5813
mp 5080 1475 5814
intro 5815
* 6 259
s 5817
= 169 5818
imp 5819 89
all 5820
imp 5821 89
* 1 5818
+ 5823 17
= 127 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5822 5829
imp 5830 89
= 1 17
refl 5
law 5833
subst 5832 5 248 1475 5834
* 1000 276
s 5836
= 7 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 5
= 920 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
* 1726 259
s 5851
= 7 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 5
= 127 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
= 744 5837
imp 5866 89
all 5867
imp 5868 89
+ 5842 127
= 920 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5869 5875
imp 5876 89
* 1726 920
s 5878
= 1821 5879
imp 5880 89
all 5881
imp 5882 89
* 1 5879
+ 5884 248
= 927 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5883 5890
imp 5891 89
= 7 5879
imp 5893 89
all 5894
imp 5895 89
+ 5884 5
= 927 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5896 5902
imp 5903 89
= 127 1
imp 5904 5905
imp 5892 5906
* 260 927
s 5908
= 169 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 17
= 285 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
= 7 5909
imp 5923 89
all 5924
imp 5925 89
+ 5914 5
= 285 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 104
imp 5922 5935
all 5936
* 241 285
s 5938
= 169 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 17
= 292 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
= 7 5939
imp 5953 89
all 5954
imp 5955 89
+ 5944 5
= 292 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5956 5962
imp 5963 89
imp 5964 104
imp 5952 5965
all 5966
all 5967
= 1266 250
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 247 5973
imp 5974 89
= 1266 799
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 798 5980
imp 5981 89
imp 5982 104
imp 5975 5983
all 5984
all 5985
all 5986
spec 812 276 1475
spec 5987 259 5988
spec 5968 248 5989
spec 5937 112 5990
spec 5907 1 5991
mp 5877 5992 1475
mp 5850 5993 1475
subst 5865 112 1 5994 1475
intro 5995
* 6 920
s 5997
= 169 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 17
= 927 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
= 1 374
refl 248
law 6013
subst 6012 248 5 5835 6014
subst 6011 5 248 6015 1475
mp 5850 5996 6016
subst 5831 248 5 5835 6017
mp 5080 1475 6018
intro 6019
mp 5711 5816 6020
intro 6021
dne 6022
intro 6023
intro 6024
gen 6025
gen 6026
mp 5491 5709 6027
intro 6028
intro 6029
mp 5505 1475 1475
intro 6031
intro 6032
mp 5507 1475 6033
intro 6034
dne 6035
mp 5505 6030 6036
intro 6037
mp 5501 1475 1475
intro 6039
intro 6040
mp 5507 1475 6041
intro 6042
dne 6043
mp 5501 6038 6044
intro 6045
mp 5508 6046 1475
mp 5708 1475 6047
intro 6048
gen 6049
mp 5510 5697 6050
intro 6051
dne 6052
mp 5494 1475 6053
intro 6054
gen 6055
mp 5466 5483 6056
intro 6057
dne 6058
mp 5457 1475 6059
intro 6060
gen 6061
mp 5354 5446 6062
intro 6063
dne 6064
intro 6065
= 25 168
imp 6067 89
all 6068
imp 6069 89
imp 186 108
imp 6070 6071
spec 124 193 5647
spec 6072 17 6073
spec 102 1 1475
mp 102 6074 6075
mp 622 6076 1475
mp 518 6066 6077
intro 6078
intro 6079
gen 6080
mp 5378 5445 6081
mp 5357 5365 6082
intro 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
gen 6089
mp 846 5344 6090
intro 6091
+ 654 5
= 6093 248
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 798 6098
imp 6099 89
+ 654 17
= 6101 248
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 247 6106
imp 6107 89
* 2890 1
+ 6109 112
= 6110 374
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 3056 6115
imp 6116 89
+ 6109 5
= 6118 374
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 3116 6123
imp 6124 89
imp 6125 5798
imp 6117 6126
* 2972 1
+ 6128 17
= 6129 379
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 2976 6134
imp 6135 89
= 7 2972
imp 6137 89
all 6138
imp 6139 89
+ 6128 5
= 6141 379
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 104
imp 6136 6149
all 6150
= 769 259
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 768 6156
imp 6157 89
= 428 259
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 426 6163
imp 6164 89
imp 6165 104
imp 6158 6166
all 6167
all 6168
spec 788 127 1475
spec 6169 441 6170
spec 6151 5 6171
spec 6127 1 6172
imp 3124 6125
* 697 1
+ 6175 5
= 6176 379
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 701 6181
imp 6182 89
imp 710 6183
all 6184
= 448 259
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 446 6190
imp 6191 89
imp 3947 6192
all 6193
all 6194
spec 793 127 1475
spec 6195 112 6196
spec 6185 17 6197
spec 6174 5 6198
mp 257 6199 1475
mp 6108 6173 6200
spec 6174 1 6198
mp 806 6202 1475
mp 6100 6201 6203
intro 6204
intro 6205
gen 6206
gen 6207
gen 6208
gen 6209
gen 6210
mp 813 6092 6211
intro 6212
mp 446 1475 1475
intro 6214
intro 6215
mp 463 1475 6216
intro 6217
dne 6218
mp 446 1475 6219
mp 461 1475 1475
intro 6221
intro 6222
mp 463 1475 6223
intro 6224
dne 6225
spec 6103 1 1475
* 243 5
+ 6228 17
= 6229 1
= 1 248
refl 127
law 6232
subst 6231 127 457 1475 6233
= 6229 42
= 654 249
spec 66 442 1475
spec 6236 1 6237
refl 448
law 6239
subst 6235 447 456 6238 6240
subst 6230 457 127 6234 6241
mp 449 6227 6242
intro 6243
mp 6105 1475 6244
intro 6245
gen 6246
mp 460 6226 6247
intro 6248
dne 6249
mp 452 6220 6250
intro 6251
intro 6252
gen 6253
gen 6254
gen 6255
gen 6256
mp 794 6213 6257
intro 6258
imp 755 89
all 6260
= 112 17
+ 750 17
= 751 6263
+ 1 127
= 6265 5134
= 127 112
imp 6266 6267
+ 1 248
= 6269 13
= 248 5
imp 6270 6271
all 6272
spec 46 112 1475
spec 6273 17 6274
spec 6268 750 6275
* 745 17
+ 6277 127
= 6278 1
= 374 1
* 745 1
+ 6281 112
+ 6277 112
= 6282 6283
imp 518 5798
imp 121 6285
spec 214 5 1475
spec 6286 1 6287
= 258 745
imp 6289 89
all 6290
imp 6291 89
= 744 1000
imp 6293 89
all 6294
imp 6295 89
+ 897 112
= 6297 374
+ 6281 127
= 6299 374
imp 6300 204
imp 6298 6301
imp 6296 6302
= 1821 1726
imp 6304 89
all 6305
imp 6306 89
+ 1165 127
= 6308 379
* 1000 1
+ 6310 248
= 6311 379
imp 6312 204
imp 6309 6313
imp 6307 6314
all 6315
= 4663 260
imp 6317 89
all 6318
imp 6319 89
+ 1848 248
= 6321 259
* 1726 1
+ 6323 17
= 6324 259
imp 6325 204
imp 6322 6326
imp 6320 6327
all 6328
all 6329
= 744 1386
imp 6331 89
all 6332
imp 6333 89
+ 261 112
= 6335 276
* 260 1
+ 6337 17
= 6338 276
imp 6339 204
imp 6336 6340
imp 6334 6341
all 6342
all 6343
all 6344
= 751 920
= 754 920
imp 6347 204
imp 6346 6348
imp 749 6349
all 6350
all 6351
all 6352
all 6353
spec 763 248 1475
spec 6354 127 6355
spec 6345 17 6356
spec 6330 112 6357
spec 6316 1 6358
spec 6303 5 6359
mp 6292 6360 1475
mp 755 6361 1475
mp 752 6362 1475
mp 108 6288 6363
= 1821 1000
imp 6365 89
all 6366
imp 6367 89
= 6278 374
= 6282 374
imp 6370 518
imp 6369 6371
imp 6368 6372
= 4663 1726
imp 6374 89
all 6375
imp 6376 89
+ 1165 248
= 6378 379
+ 6310 127
= 6380 379
imp 6381 204
imp 6379 6382
imp 6377 6383
all 6384
= 3499 260
imp 6386 89
all 6387
imp 6388 89
+ 1848 374
= 6390 259
imp 6391 6326
imp 6389 6392
all 6393
all 6394
spec 6345 112 6356
spec 6395 17 6396
spec 6385 5 6397
spec 6373 1 6398
mp 749 6399 1475
mp 752 6400 1475
mp 755 6401 1475
mp 204 6364 6402
subst 5832 5 1 6403 5834
subst 3322 1 5 6404 3324
refl 6263
law 6406
subst 6284 5 1 6405 6407
= 1 6297
refl 754
law 6410
subst 6409 754 248 1475 6411
subst 6280 754 6263 6408 6412
subst 6279 248 6263 6413 1475
mp 6264 6276 6414
mp 6262 1475 6415
intro 6416
gen 6417
mp 6261 1475 6418
intro 6419
dne 6420
mp 37 1475 6421
intro 6422
gen 6423
mp 772 1475 6424
intro 6425
dne 6426
intro 6427
mp 780 1475 1475
intro 6429
intro 6430
mp 782 1475 6431
intro 6432
dne 6433
mp 780 6428 6434
intro 6435
mp 426 1475 1475
intro 6437
intro 6438
mp 782 1475 6439
intro 6440
dne 6441
mp 426 6436 6442
intro 6443
mp 783 6444 1475
intro 6445
mp 773 1475 1475
intro 6447
intro 6448
mp 775 1475 6449
intro 6450
dne 6451
mp 773 6446 6452
intro 6453
mp 768 1475 1475
intro 6455
intro 6456
mp 775 1475 6457
intro 6458
dne 6459
mp 768 6454 6460
intro 6461
mp 776 6462 1475
intro 6463
intro 6464
gen 6465
gen 6466
gen 6467
gen 6468
mp 789 6259 6469
intro 6470
s 6278
+ 6472 1
= 6473 6278
imp 6474 89
all 6475
imp 6476 89
spec 181 751 1475
+ 6297 1
= 6479 6278
imp 6480 89
all 6481
imp 6482 89
= 6473 6297
imp 6484 89
all 6485
imp 6486 89
* 1000 112
+ 6488 248
s 6489
+ 6490 1
* 1000 17
+ 6492 127
= 6491 6493
imp 6494 89
all 6495
imp 6496 89
+ 6493 1
= 6498 5
imp 6499 89
all 6500
imp 6501 89
= 6491 5
imp 6503 89
all 6504
imp 6505 89
imp 6502 6506
imp 6497 6507
* 1726 127
+ 6509 374
s 6510
+ 6511 1
= 6512 17
imp 6513 89
all 6514
imp 6515 89
= 6512 5
imp 6517 89
all 6518
imp 6519 89
imp 108 6520
imp 6516 6521
all 6522
s 751
spec 125 6524 1475
spec 6523 754 6525
spec 6508 751 6526
+ 6277 745
+ 6528 1
= 6529 6297
imp 6530 89
all 6531
imp 6532 89
= 6473 6528
imp 6534 89
all 6535
imp 6536 89
+ 6488 1000
= 6491 6538
imp 6539 89
all 6540
imp 6541 89
+ 6538 1
= 6543 5
imp 6544 89
all 6545
imp 6546 89
imp 6547 6506
imp 6542 6548
+ 750 743
spec 6523 6550 6525
spec 6549 754 6551
+ 6277 743
+ 6553 1
= 6554 6528
imp 6555 89
all 6556
imp 6557 89
= 6473 6553
imp 6559 89
all 6560
imp 6561 89
+ 6488 745
= 6491 6563
imp 6564 89
all 6565
imp 6566 89
+ 6563 1
= 6568 5
imp 6569 89
all 6570
imp 6571 89
imp 6572 6506
imp 6567 6573
+ 750 241
spec 6523 6575 6525
spec 6574 6550 6576
= 6524 6575
= 6472 1
imp 6579 6506
spec 110 6524 1475
spec 6580 6575 6581
= 1 6553
addS 750 112
law 6584
refl 6575
law 6586
subst 6583 6575 6524 6585 6587
mp 6578 6582 6588
mp 6562 6577 6589
+ 6277 1
= 6591 6277
imp 6592 89
all 6593
imp 6594 89
+ 6488 1
= 6596 6488
imp 6597 89
all 6598
imp 6599 89
= 1821 5
imp 6601 89
all 6602
imp 6603 89
+ 6488 5
= 6568 6605
imp 6606 89
all 6607
imp 6608 89
imp 6604 6609
imp 6600 6610
+ 6509 1
= 6612 6509
imp 6613 89
all 6614
imp 6615 89
+ 6509 17
+ 6617 1
+ 6509 5
= 6618 6619
imp 6620 89
all 6621
imp 6622 89
imp 108 6623
imp 6616 6624
all 6625
* 260 248
+ 6627 1
= 6628 112
imp 6629 89
all 6630
imp 6631 89
+ 6627 17
+ 6633 1
= 6634 135
imp 6635 89
all 6636
imp 6637 89
imp 108 6638
imp 6632 6639
all 6640
all 6641
spec 144 750 1475
spec 6642 750 6643
spec 6626 241 6644
spec 6611 743 6645
spec 92 750 1475
mp 6595 6646 6647
mp 749 6648 1475
mp 6558 6590 6649
mp 6537 6552 6650
+ 897 1
= 6652 6297
imp 6653 89
all 6654
imp 6655 89
= 6529 897
imp 6657 89
all 6658
imp 6659 89
= 6543 6492
imp 6661 89
all 6662
imp 6663 89
+ 6492 1
= 6665 5
imp 6666 89
all 6667
imp 6668 89
imp 6669 6547
imp 6664 6670
+ 6509 1726
+ 6672 1
= 6673 17
imp 6674 89
all 6675
imp 6676 89
= 6673 5
imp 6678 89
all 6679
imp 6680 89
imp 108 6681
imp 6677 6682
all 6683
spec 125 6550 1475
spec 6684 753 6685
spec 6671 754 6686
* 745 168
+ 6688 1
= 6689 897
imp 6690 89
all 6691
imp 6692 89
= 6529 6688
imp 6694 89
all 6695
imp 6696 89
* 1000 241
= 6543 6698
imp 6699 89
all 6700
imp 6701 89
+ 6698 1
= 6703 5
imp 6704 89
all 6705
imp 6706 89
imp 6707 6547
imp 6702 6708
* 743 6
spec 6684 6710 6685
spec 6709 753 6711
= 6550 6710
= 6528 1
imp 6714 6547
spec 110 6550 1475
spec 6715 6710 6716
= 1 6688
mulS 743 5
law 6719
refl 6710
law 6721
subst 6718 6710 6550 6720 6722
mp 6713 6717 6723
mp 6697 6712 6724
= 1821 745
imp 6726 89
all 6727
imp 6728 89
= 4663 1000
imp 6730 89
all 6731
imp 6732 89
= 6703 1165
imp 6734 89
all 6735
imp 6736 89
imp 5419 6737
imp 6733 6738
= 3499 1726
imp 6740 89
all 6741
imp 6742 89
* 1726 17
+ 6744 1
= 6745 1848
imp 6746 89
all 6747
imp 6748 89
imp 108 6749
imp 6743 6750
all 6751
= 3326 112
imp 6753 89
all 6754
imp 6755 89
+ 3500 1
= 6757 148
imp 6758 89
all 6759
imp 6760 89
imp 108 6761
imp 6756 6762
all 6763
all 6764
spec 157 743 1475
spec 6765 743 6766
spec 6752 6 6767
spec 6739 1 6768
spec 92 743 1475
mp 6729 6769 6770
mp 186 6771 1475
mp 6693 6725 6772
mp 6660 6687 6773
= 754 754
spec 6654 17 1475
mp 6775 6776 6411
intro 6777
mp 6656 6774 6778
mp 6533 6651 6779
mp 6487 6527 6780
= 754 751
= 6297 1
imp 6783 6502
spec 110 754 1475
spec 6784 751 6785
= 1 6278
refl 751
law 6788
subst 6787 751 248 1475 6789
subst 6783 248 751 6790 1475
mp 6782 6786 6791
mp 6483 6781 6792
mp 6477 6478 6793
intro 6794
imp 204 89
spec 741 1 1475
spec 740 5 6797
mp 6796 6798 1475
mp 186 6795 6799
intro 6800
dne 6801
intro 6802
intro 6803
intro 6804
gen 6805
gen 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 764 6471 6811
intro 6812
imp 3322 89
spec 209 5 3272
imp 526 518
spec 206 5 1475
spec 6816 1 6817
mp 200 6818 1475
mp 204 6815 6819
imp 5798 121
spec 110 5 1475
spec 6821 1 6822
subst 3322 1 5 1475 3324
mp 104 6823 6824
mp 108 1475 6825
intro 6826
mp 6814 6820 6827
intro 6828
gen 6829
gen 6830
mp 742 6813 6831
intro 6832
+ 5 456
= 6834 127
spec 5642 456 1475
* 5 243
+ 17 6837
= 6838 1
= 25 42
spec 15 5 1475
spec 6840 456 6841
subst 6839 457 127 6234 6842
mp 6835 6836 6843
intro 6844
mp 5644 1475 6845
intro 6846
gen 6847
mp 460 6226 6848
intro 6849
dne 6850
intro 6851
gen 6852
gen 6853
gen 6854
gen 6855
mp 739 6833 6856
intro 6857
= 7 127
imp 6859 89
all 6860
imp 6861 89
* 6 248
s 6863
* 6864 1
* 2890 17
s 6866
= 6865 6867
imp 6868 89
all 6869
imp 6870 89
imp 6862 6871
all 6872
imp 6873 89
all 6874
imp 204 567
imp 483 6876
all 6877
* 6 374
s 6879
* 6880 1
* 2804 17
s 6882
= 6881 6883
imp 6884 89
all 6885
imp 6886 89
imp 622 6887
all 6888
imp 6889 89
all 6890
imp 6891 89
imp 6878 6892
imp 559 6893
spec 639 17 1475
spec 6894 5 6895
mp 677 6896 1475
mp 684 6897 1475
= 5 3057
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 3056 6903
imp 6904 89
imp 879 5080
imp 864 6906
all 6907
all 6908
imp 6909 89
imp 6905 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
s 6228
* 242 248
+ 6917 17
* 6916 6918
+ 248 6919
= 6920 250
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 247 6925
imp 6926 89
* 2972 112
s 6928
* 2971 379
+ 6930 127
* 6929 6931
+ 379 6932
= 6933 703
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 701 6938
imp 6939 89
imp 710 6940
imp 695 6941
all 6942
all 6943
imp 6944 89
imp 6927 6945
imp 6946 89
s 447
* 441 127
+ 6949 5
* 6948 6950
+ 127 6951
spec 6913 6952 1475
= 25 242
imp 6954 89
all 6955
imp 6956 89
imp 121 5807
spec 175 5 1475
spec 6958 441 6959
= 128 242
imp 6961 89
all 6962
imp 6963 89
= 25 127
imp 6965 89
all 6966
imp 6967 89
= 113 248
imp 6969 89
all 6970
imp 6971 89
imp 4843 121
imp 6972 6973
= 128 17
imp 6975 89
all 6976
imp 6977 89
imp 108 817
imp 6978 6979
all 6980
spec 125 5 1475
spec 6981 112 6982
spec 6974 441 6983
mp 6968 6984 1475
+ 2762 1
= 6986 242
imp 6987 89
all 6988
imp 6989 89
= 128 2762
imp 6991 89
all 6992
imp 6993 89
* 51 248
= 4839 6995
imp 6996 89
all 6997
imp 6998 89
+ 6995 1
= 7000 5
imp 7001 89
all 7002
imp 7003 89
imp 7004 4843
imp 6999 7005
= 4851 17
imp 7007 89
all 7008
imp 7009 89
imp 108 4855
imp 7010 7011
all 7012
spec 125 112 1475
spec 7013 2739 7014
spec 7006 441 7015
= 112 2739
imp 5905 4843
spec 110 112 1475
spec 7018 2739 7019
= 1 2762
spec 56 112 1475
refl 2739
law 7023
subst 7021 2739 112 7022 7024
mp 7017 7020 7025
mp 6994 7016 7026
= 128 127
imp 7028 89
all 7029
imp 7030 89
= 216 241
imp 7032 89
all 7033
imp 7034 89
= 216 743
imp 7036 89
all 7037
imp 7038 89
= 7000 750
imp 7040 89
all 7041
imp 7042 89
imp 4843 7043
imp 7039 7044
= 216 745
imp 7046 89
all 7047
imp 7048 89
+ 2777 1
= 7050 897
imp 7051 89
all 7052
imp 7053 89
imp 108 7054
imp 7049 7055
all 7056
= 7050 148
imp 7058 89
all 7059
imp 7060 89
imp 108 7061
imp 677 7062
all 7063
all 7064
spec 157 51 1475
spec 7065 168 7066
spec 7057 112 7067
spec 7045 112 7068
spec 220 17 1475
mp 7035 7069 7070
spec 92 112 1475
mp 7031 7071 7072
mp 6990 7027 7073
mp 6964 6985 7074
mp 6957 6960 7075
mp 247 1475 7076
* 1 6950
+ 7078 127
* 7079 442
+ 7080 5
= 6952 7081
spec 6922 7079 1475
s 654
* 7084 6918
+ 248 7085
* 1 6918
+ 7087 248
* 7088 243
+ 7089 17
= 7086 7090
s 6109
* 2889 374
+ 7093 5
* 7092 7094
+ 374 7095
* 1 7094
+ 7097 374
* 7098 2890
+ 7099 5
= 7096 7100
all 7101
s 6128
* 2971 17
+ 7104 5
* 7103 7105
+ 17 7106
* 1 7105
+ 7108 17
* 7109 2972
+ 7110 5
= 7107 7111
all 7112
all 7113
spec 652 441 1475
spec 7114 127 7115
spec 7102 5 7116
spec 7091 1 7117
mp 7082 7083 7118
intro 7119
mp 6924 7077 7120
intro 7121
mp 6927 1475 7122
= 6175 6932
imp 7124 89
all 7125
imp 7126 89
* 2845 1
= 7128 5
imp 7129 89
all 7130
imp 7131 89
= 3386 2851
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 2849 7137
imp 7138 89
imp 7132 7139
imp 2858 7140
+ 7093 112
* 6867 7142
* 743 259
s 7144
= 169 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 17
= 276 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
* 7145 1
= 7159 5
imp 7160 89
all 7161
imp 7162 89
+ 276 5
= 7164 7151
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7149 7169
imp 7170 89
imp 7163 7171
imp 7158 7172
all 7173
= 169 5236
imp 7175 89
all 7176
imp 7177 89
+ 5241 17
= 920 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
* 5236 1
= 7187 5
imp 7188 89
all 7189
imp 7190 89
+ 920 5
= 7192 7179
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7178 7197
imp 7198 89
imp 7191 7199
imp 7186 7200
all 7201
all 7202
= 927 250
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 247 7208
imp 7209 89
+ 927 5
= 7211 250
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 247 7216
imp 7217 89
imp 658 7218
imp 7210 7219
all 7220
all 7221
all 7222
spec 672 374 1475
spec 7223 248 7224
spec 7203 5 7225
spec 7174 1 7226
spec 7141 7143 7227
mp 710 7228 1475
= 6175 6929
imp 7230 89
all 7231
imp 7232 89
* 1000 379
s 7234
* 7235 127
s 7236
= 7128 7237
imp 7238 89
all 7239
imp 7240 89
* 7237 5
= 7128 7242
imp 7243 89
all 7244
imp 7245 89
imp 7241 7246
= 7159 17
imp 7248 89
all 7249
imp 7250 89
= 7159 69
imp 7252 89
all 7253
imp 7254 89
imp 7251 7255
all 7256
spec 503 6864 1475
spec 7257 6867 7258
spec 7247 7142 7259
* 6 379
s 7261
* 7262 1
= 7263 7237
imp 7264 89
all 7265
imp 7266 89
imp 915 7267
spec 7268 5 1475
mp 695 7269 1475
mp 7233 7260 7270
mp 7127 7229 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 6944 7123 7276
intro 7277
mp 6947 6953 7278
intro 7279
mp 6915 1475 7280
intro 7281
gen 7282
mp 6875 6898 7283
intro 7284
dne 7285
intro 7286
intro 7287
intro 7288
gen 7289
gen 7290
gen 7291
gen 7292
mp 734 6858 7293
intro 7294
mp 247 1475 1475
intro 7296
intro 7297
mp 256 1475 7298
intro 7299
dne 7300
mp 247 1475 7301
mp 254 1475 1475
intro 7303
intro 7304
mp 256 1475 7305
intro 7306
dne 7307
+ 374 17
= 7309 3057
imp 7310 89
all 7311
imp 7312 89
= 6109 17
imp 7314 89
all 7315
+ 379 112
+ 2977 127
= 7317 7318
imp 7319 89
all 7320
imp 7321 89
* 8 2890
+ 7323 112
= 7309 7324
spec 7320 8 1475
* 18 2972
+ 7327 127
= 5134 7328
* 5 2890
+ 7330 112
refl 374
law 7332
subst 2801 374 7331 1475 7333
* 17 2972
+ 7335 127
+ 7336 1
= 7337 7328
= 1 112
* 2972 5
= 1 7340
refl 6109
law 7342
subst 7341 6109 17 1475 7343
refl 17
law 7345
subst 7339 17 6109 7344 7346
+ 7336 7340
= 7348 1
* 127 248
* 1 7350
* 1 248
* 5 7350
* 5 248
+ 7354 112
+ 7353 7355
+ 5 7356
+ 7352 7357
+ 7351 7358
+ 1 7359
= 1 7328
= 7328 1
+ 7353 7354
+ 5 7363
+ 7352 7364
+ 7351 7365
+ 1 7366
+ 7367 112
* 248 374
* 5 7369
* 5 374
* 17 7369
* 17 374
+ 7372 7373
+ 17 7374
+ 7371 7375
+ 7370 7376
+ 5 7377
+ 7378 127
= 7379 1
+ 7366 112
+ 1 7381
+ 7377 127
+ 5 7383
= 7384 8
= 7383 1
+ 7365 112
+ 7351 7387
+ 7376 127
+ 7370 7389
+ 7370 1
= 7390 7391
= 7389 1
+ 7364 112
+ 7352 7394
+ 7375 127
+ 7371 7396
+ 7371 1
= 7397 7398
= 7396 1
+ 7363 112
+ 5 7401
+ 7374 127
+ 17 7403
= 7404 25
+ 7374 1
+ 7373 1
+ 7372 7407
= 7406 7408
* 374 379
* 112 7410
+ 7411 5
+ 7412 1
+ 7411 8
= 7413 7414
all 7415
spec 23 7353 1475
spec 7416 7354 7417
spec 7409 112 7418
refl 7402
law 7420
subst 7405 7401 7356 7419 7421
+ 7375 1
+ 17 7406
= 7423 7424
+ 112 8
= 159 7426
all 7427
spec 23 5 1475
spec 7428 7363 7429
spec 7425 112 7430
subst 7400 7402 7357 7422 7431
refl 7395
law 7433
subst 7399 7394 7357 7432 7434
+ 7376 1
+ 7371 7423
= 7436 7437
* 17 379
+ 7439 5
+ 7440 1
+ 7439 8
= 7441 7442
all 7443
spec 23 7352 1475
spec 7444 7364 7445
spec 7438 112 7446
subst 7393 7395 7358 7435 7447
refl 7388
law 7449
subst 7392 7387 7358 7448 7450
+ 7377 1
+ 7370 7436
= 7452 7453
* 17 7410
+ 7455 5
+ 7456 1
+ 7455 8
= 7457 7458
all 7459
spec 23 7351 1475
spec 7460 7365 7461
spec 7454 112 7462
subst 7386 7388 7359 7451 7463
refl 7382
law 7465
subst 7385 7381 7359 7464 7466
+ 7378 1
+ 5 7452
= 7468 7469
spec 23 1 1475
spec 22 7366 7471
spec 7470 112 7472
subst 7380 7382 7360 7467 7473
= 7328 6265
= 7327 1
+ 7350 248
+ 51 7477
* 13 7478
+ 7369 374
+ 51 7480
* 3938 7481
= 7482 1
+ 7351 7352
+ 1 7484
+ 7485 7364
+ 7370 7371
+ 5 7487
+ 7488 7375
= 7489 1
+ 7484 7364
+ 1 7491
+ 7487 7375
+ 5 7493
= 7494 8
+ 7487 1
+ 7370 7398
= 7496 7497
spec 7460 7352 7461
spec 7498 7364 7499
refl 7492
law 7501
subst 7495 7491 7366 7500 7502
+ 7488 1
+ 5 7496
= 7504 7505
spec 22 7484 7471
spec 7506 7364 7507
subst 7490 7492 7367 7503 7508
* 1 7478
* 5 7478
+ 7510 7511
* 5 7481
* 17 7481
+ 7513 7514
= 7515 1
+ 7485 7511
+ 7488 7514
= 7518 7504
= 7514 1
* 5 51
* 5 7477
+ 7521 7522
* 17 51
* 17 7480
+ 7524 7525
= 7526 1
+ 5 7522
+ 17 7525
= 7529 25
+ 7369 1
* 17 7531
+ 7372 70
= 7532 7533
* 112 8
+ 148 492
= 7535 7536
all 7537
spec 74 5 1475
spec 7538 7350 7539
spec 7534 248 7540
refl 7528
law 7542
subst 7530 7522 7363 7541 7543
+ 1 7525
= 7526 7545
spec 53 5 1475
refl 7523
law 7548
subst 7546 7521 5 7547 7549
subst 7527 7528 7364 7544 7550
* 17 216
+ 7524 70
= 7552 7553
spec 7538 51 7539
spec 7554 7477 7555
subst 7520 7523 7364 7551 7556
refl 7517
law 7558
subst 7519 7511 7364 7557 7559
+ 1 7514
= 7515 7561
= 7513 1
* 1 7477
+ 52 7564
* 5 7480
+ 7521 7566
= 7567 1
+ 1 7564
+ 5 7566
= 7570 8
* 5 7531
+ 7370 59
= 7572 7573
spec 74 1 1475
spec 73 7350 7575
spec 7574 248 7576
refl 7569
law 7578
subst 7571 7564 7484 7577 7579
+ 1 7566
= 7567 7581
spec 53 1 1475
refl 7565
law 7584
subst 7582 52 1 7583 7585
subst 7568 7569 7485 7580 7586
* 5 216
+ 7521 59
= 7588 7589
spec 73 51 7575
spec 7590 7477 7591
subst 7563 7565 7485 7587 7592
refl 7512
law 7594
subst 7562 7510 7485 7593 7595
subst 7516 7517 7486 7560 7596
* 3938 1
+ 59 70
= 7598 7599
spec 80 1 1475
spec 79 5 7601
spec 7600 7478 7602
subst 7483 7512 7486 7597 7603
subst 7483 7486 7367 7509 7604
* 13 2890
* 3938 2972
= 7607 7598
= 2972 1
+ 7477 51
+ 7480 51
= 7611 1
+ 51 248
+ 7350 7613
+ 7369 216
+ 51 7531
= 7615 7616
+ 7410 8
+ 7410 1
+ 5 7619
= 7618 7620
all 7621
spec 34 7350 1475
spec 7622 51 7623
spec 7617 248 7624
+ 248 51
+ 7350 7626
+ 374 51
+ 7369 7628
= 7629 7531
+ 1 374
= 4851 7631
spec 15 248 1475
spec 7632 51 7633
refl 7627
law 7635
subst 7630 7626 7613 7634 7636
+ 7480 1
+ 7369 4851
= 7638 7639
+ 7410 5
+ 7641 1
= 7642 7618
all 7643
spec 23 7350 1475
spec 7644 248 7645
spec 7640 51 7646
subst 7612 7627 7614 7637 7647
subst 7612 7614 7478 7625 7648
s 7477
= 1 7611
+ 7477 0
s 7652
+ 7480 0
s 7654
= 7655 193
add0 7477
law 7657
refl 7653
law 7659
subst 7656 7652 7477 7658 7660
addS 7477 0
law 7662
subst 7612 7653 7650 7661 7663
refl 7610
law 7665
subst 7651 7610 7650 7664 7666
= 2972 193
= 2971 1
+ 51 127
* 7670 248
* 7613 374
= 7672 1
+ 248 7350
spec 7632 7350 7633
+ 6995 7350
* 51 374
+ 7677 7369
+ 1 7369
= 7678 7679
spec 56 248 1475
refl 7676
law 7682
subst 7680 6995 248 7681 7683
* 7613 1
* 248 1
+ 55 7686
= 7685 7687
+ 51 5
* 7689 1
+ 55 59
= 7690 7691
all 7692
spec 80 51 1475
spec 7693 127 7694
spec 7688 248 7695
subst 7673 7676 7674 7684 7696
subst 7673 7674 7477 7675 7697
* 1 374
= 2971 7699
= 745 1
+ 127 51
= 4839 6269
spec 15 127 1475
spec 7703 51 7704
= 1 7626
= 7626 1
+ 127 0
s 7708
+ 248 0
s 7710
= 7711 193
add0 127
law 7713
refl 7709
law 7715
subst 7712 7708 127 7714 7716
addS 127 0
law 7718
subst 7707 7709 743 7717 7719
refl 7702
law 7721
subst 7706 7702 743 7720 7722
subst 7701 7702 7670 7705 7723
refl 2889
law 7725
subst 7700 743 7670 7724 7726
subst 7669 7671 7477 7698 7727
refl 2890
law 7729
subst 7668 2889 7477 7728 7730
subst 7609 7650 7610 7667 7731
subst 7609 7610 7478 7649 7732
refl 7606
law 7734
subst 7608 2890 7478 7733 7735
= 7327 2977
spec 6840 1 6841
refl 7323
law 7739
subst 7737 8 13 7738 7740
subst 7476 7606 7479 7736 7741
subst 7476 7479 7367 7605 7742
refl 7324
law 7744
subst 7475 7323 7367 7743 7745
subst 7362 7368 7360 7474 7746
subst 7361 7324 7360 7747 7745
+ 7357 7485
+ 7373 127
+ 7372 7750
+ 17 7751
+ 7752 7488
= 7753 1
+ 7352 7356
+ 7351 7755
+ 1 7756
+ 5 7757
+ 7371 7751
+ 7370 7759
+ 5 7760
+ 17 7761
= 7762 1
+ 5 7756
+ 1 7764
+ 17 7760
+ 5 7766
= 7767 8
= 7766 1
+ 5 7755
+ 7351 7770
+ 17 7759
+ 7370 7772
= 7773 7391
+ 17 7398
+ 7371 25
= 7775 7776
+ 5 113
= 7426 7778
all 7779
spec 34 5 1475
spec 7780 7352 7781
spec 7777 7356 7782
refl 7771
law 7784
subst 7774 7770 7358 7783 7785
+ 17 7391
+ 7370 25
= 7787 7788
spec 7780 7351 7781
spec 7789 7755 7790
subst 7769 7771 7359 7786 7791
refl 7765
law 7793
subst 7768 7764 7359 7792 7794
spec 7780 1 7781
spec 32 7756 7796
subst 7763 7765 7360 7795 7797
+ 7356 7485
+ 5 7799
+ 7751 7488
+ 17 7801
= 7802 25
= 7801 1
+ 7352 7355
+ 7351 7805
+ 1 7806
+ 7353 7807
+ 7371 7750
+ 7370 7809
+ 5 7810
+ 7372 7811
= 7812 1
+ 7353 7806
+ 1 7814
+ 7372 7810
+ 5 7816
= 7817 8
= 7816 1
+ 7353 7805
+ 7351 7820
+ 7372 7809
+ 7370 7822
= 7823 7391
+ 7372 7398
+ 7372 1
+ 7371 7826
= 7825 7827
+ 7411 1
+ 5 7829
= 7414 7830
all 7831
spec 34 7353 1475
spec 7832 7352 7833
spec 7828 7355 7834
refl 7821
law 7836
subst 7824 7820 7755 7835 7837
+ 7372 7391
+ 7370 7826
= 7839 7840
spec 7832 7351 7833
spec 7841 7805 7842
subst 7819 7821 7756 7838 7843
refl 7815
law 7845
subst 7818 7814 7756 7844 7846
+ 7372 8
+ 5 7826
= 7848 7849
spec 7832 1 7833
spec 7850 7806 7851
subst 7813 7815 7757 7847 7852
+ 7355 7485
+ 7353 7854
+ 7750 7488
+ 7372 7856
= 7857 7826
= 7856 1
+ 7352 112
+ 7351 7860
+ 1 7861
+ 7354 7862
+ 7371 127
+ 7370 7864
+ 5 7865
+ 7373 7866
= 7867 1
+ 7354 7861
+ 1 7869
+ 7373 7865
+ 5 7871
= 7872 8
= 7871 1
+ 7354 7860
+ 7351 7875
+ 7373 7864
+ 7370 7877
= 7878 7391
+ 7373 7398
+ 7371 7407
= 7880 7881
* 112 379
+ 7883 8
+ 7883 1
+ 5 7885
= 7884 7886
all 7887
spec 34 7354 1475
spec 7888 7352 7889
spec 7882 112 7890
refl 7876
law 7892
subst 7879 7875 7805 7891 7893
+ 7373 7391
+ 7370 7407
= 7895 7896
spec 7888 7351 7889
spec 7897 7860 7898
subst 7874 7876 7806 7894 7899
refl 7870
law 7901
subst 7873 7869 7806 7900 7902
+ 7373 8
+ 5 7407
= 7904 7905
spec 7888 1 7889
spec 7906 7861 7907
subst 7868 7870 7807 7903 7908
+ 112 7485
+ 7354 7910
+ 127 7488
+ 7373 7912
= 7913 7407
= 7912 1
+ 112 7484
+ 1 7916
+ 127 7487
+ 5 7918
= 7919 8
= 7918 1
+ 112 7352
+ 7351 7922
+ 127 7371
+ 7370 7924
= 7925 7391
= 128 6265
spec 15 112 1475
spec 7927 7352 7928
refl 7923
law 7930
subst 7926 7922 7860 7929 7931
+ 127 7391
+ 7370 128
= 7933 7934
+ 248 8
+ 5 4839
= 7936 7937
all 7938
spec 34 112 1475
spec 7939 7351 7940
spec 7935 7352 7941
subst 7921 7923 7861 7932 7942
refl 7917
law 7944
subst 7920 7916 7861 7943 7945
+ 127 8
+ 5 128
= 7947 7948
spec 7939 1 7940
spec 7949 7484 7950
subst 7915 7917 7862 7946 7951
refl 7911
law 7953
subst 7914 7910 7862 7952 7954
+ 7750 1
+ 7373 128
= 7956 7957
+ 7883 5
+ 7959 1
= 7960 7884
all 7961
spec 23 7354 1475
spec 7962 112 7963
spec 7958 7485 7964
subst 7859 7911 7863 7955 7965
subst 7859 7863 7807 7909 7966
refl 7855
law 7968
subst 7858 7854 7807 7967 7969
+ 7751 1
+ 7372 7956
= 7971 7972
spec 7416 7355 7417
spec 7973 7485 7974
subst 7804 7855 7808 7970 7975
subst 7804 7808 7757 7853 7976
refl 7800
law 7978
subst 7803 7799 7757 7977 7979
+ 7752 1
+ 17 7971
= 7981 7982
spec 7428 7356 7429
spec 7983 7485 7984
subst 7754 7800 7758 7980 7985
subst 7754 7758 7360 7798 7986
+ 7357 6109
+ 7752 7340
= 7989 7981
= 7340 1
* 7478 1
* 7481 5
= 7993 1
* 7477 1
+ 55 7995
* 7480 5
+ 222 7997
= 7998 1
+ 1 7995
+ 5 7997
= 8001 8
= 7997 1
* 7350 1
+ 8004 7686
* 7369 5
* 374 5
+ 8006 8007
= 8008 1
+ 7351 7686
+ 7370 8007
= 8011 7391
* 374 1
= 8013 7699
spec 66 248 1475
spec 8014 1 8015
refl 8010
law 8017
subst 8012 7686 7352 8016 8018
+ 1 8007
= 8008 8020
= 8006 1
* 127 7352
* 248 7371
= 8024 1
* 1 127
* 8026 248
* 7354 1
* 5 7686
= 8028 8029
spec 86 1 1475
spec 85 127 8031
spec 8030 248 8032
* 127 1
* 8034 248
* 248 5
* 8036 374
= 8037 7699
= 7686 7352
spec 66 127 1475
spec 8039 1 8040
refl 8035
law 8042
subst 8038 8034 8026 8041 8043
= 1 8037
* 8036 1
* 248 59
= 8046 8047
* 8007 1
* 374 59
= 8049 8050
all 8051
spec 86 127 1475
spec 8052 1 8053
spec 8048 248 8054
subst 8045 8035 8023 8055 8043
subst 8025 8035 8027 8044 8056
subst 8025 8027 7351 8033 8057
* 127 7686
* 248 8007
= 8060 7686
refl 8059
law 8062
subst 8061 7686 7352 8016 8063
* 7369 1
* 248 8013
= 8065 8066
spec 8052 248 8053
spec 8067 1 8068
subst 8022 8059 8023 8064 8069
subst 8022 8023 7351 8058 8070
refl 8005
law 8072
subst 8021 8004 7351 8071 8073
subst 8009 8010 7484 8019 8074
* 7480 1
+ 8065 8013
= 8076 8077
* 7641 1
* 7410 1
+ 8080 59
= 8079 8081
all 8082
spec 80 7350 1475
spec 8083 248 8084
spec 8078 1 8085
subst 8003 8005 7484 8075 8086
refl 8000
law 8088
subst 8002 7995 7484 8087 8089
+ 1 7997
= 7998 8091
spec 56 1 1475
refl 7996
law 8094
subst 8092 55 1 8093 8095
subst 7999 8000 7485 8090 8096
* 7481 1
+ 55 8076
= 8098 8099
spec 7693 7477 7694
spec 8100 1 8101
subst 7994 7996 7485 8097 8102
= 7340 64
subst 8104 2890 7478 7733 7343
subst 7991 7992 7485 8103 8105
refl 7988
law 8107
subst 7990 6109 7485 8106 8108
+ 1 7340
= 7348 8110
= 7336 1
= 7336 6265
= 7335 1
= 7335 70
refl 7330
law 8116
subst 8115 2890 7478 7733 8117
subst 8114 7511 7364 7557 8118
refl 7331
law 8120
subst 8113 7330 7364 8119 8121
subst 8112 7394 7357 7432 8122
+ 7331 6109
refl 8124
law 8125
subst 8111 7331 7357 8123 8126
subst 7349 7988 7749 8109 8127
subst 7349 7749 7360 7987 8128
subst 7349 7360 7324 7748 8129
subst 7338 6109 17 7347 8130
subst 7329 7331 374 7334 8131
mp 7325 7326 8132
intro 8133
mp 7322 1475 8134
intro 8135
gen 8136
mp 7316 1475 8137
intro 8138
dne 8139
mp 7313 1475 8140
intro 8141
gen 8142
mp 253 7308 8143
intro 8144
dne 8145
mp 663 7302 8146
intro 8147
intro 8148
intro 8149
gen 8150
gen 8151
gen 8152
gen 8153
gen 8154
mp 673 7295 8155
intro 8156
* 127 112
+ 8158 17
* 847 8159
+ 112 8160
= 8161 1
* 5 112
* 1 8163
* 17 112
* 1 8165
* 112 112
* 17 8167
* 1 8168
+ 17 8165
+ 5 8170
+ 8169 8171
+ 8166 8172
+ 8164 8173
+ 64 8174
* 5 8159
+ 8176 112
* 8177 743
+ 8178 17
= 1 8179
= 8179 1
+ 8169 8170
+ 8166 8182
+ 8164 8183
+ 64 8184
+ 8185 5
* 5 17
* 17 127
* 5 8188
* 112 127
* 5 8190
* 127 127
* 112 8192
* 5 8193
+ 112 8190
+ 8194 8195
+ 8191 8196
+ 8189 8197
+ 8187 8198
+ 8199 17
= 8200 1
+ 8184 5
+ 64 8202
+ 8198 17
+ 8187 8204
+ 8187 1
= 8205 8206
= 8204 1
+ 8183 5
+ 8164 8209
+ 8197 17
+ 8189 8211
+ 8189 1
= 8212 8213
= 8211 1
+ 8182 5
+ 8166 8216
+ 8196 17
+ 8191 8218
+ 8191 1
= 8219 8220
= 8218 1
+ 8170 5
+ 8169 8223
+ 8195 17
+ 8194 8225
+ 8194 1
= 8226 8227
= 8225 1
+ 5 8165
+ 17 8230
+ 112 25
+ 17 113
= 8232 8233
all 7949
spec 34 17 1475
spec 8235 5 8236
spec 8234 8165 8237
+ 8165 5
+ 17 8239
+ 8190 17
+ 112 8241
= 8242 113
+ 8190 1
+ 1 8190
= 8244 8245
spec 15 8165 1475
spec 8246 5 8247
refl 8240
law 8249
subst 8243 8239 8230 8248 8250
+ 8195 1
+ 112 8244
= 8252 8253
+ 4944 1
= 8255 7947
all 8256
spec 23 17 1475
spec 8257 8165 8258
spec 8254 5 8259
subst 8229 8240 8231 8251 8260
subst 8229 8231 8171 8238 8261
refl 8224
law 8263
subst 8228 8223 8171 8262 8264
+ 8196 1
+ 8194 8252
= 8266 8267
* 248 248
* 127 8269
* 17 8270
+ 8271 5
+ 8272 1
+ 8271 8
= 8273 8274
all 8275
spec 23 8169 1475
spec 8276 8170 8277
spec 8268 5 8278
subst 8222 8224 8172 8265 8279
refl 8217
law 8281
subst 8221 8216 8172 8280 8282
+ 8197 1
+ 8191 8266
= 8284 8285
* 17 7350
+ 8287 5
+ 8288 1
+ 8287 8
= 8289 8290
all 8291
spec 23 8166 1475
spec 8292 8182 8293
spec 8286 5 8294
subst 8215 8217 8173 8283 8295
refl 8210
law 8297
subst 8214 8209 8173 8296 8298
+ 8198 1
+ 8189 8284
= 8300 8301
* 112 248
* 17 8303
+ 8304 5
+ 8305 1
+ 8304 8
= 8306 8307
all 8308
spec 23 8164 1475
spec 8309 8183 8310
spec 8302 5 8311
subst 8208 8210 8174 8299 8312
refl 8203
law 8314
subst 8207 8202 8174 8313 8315
+ 8199 1
+ 8187 8300
= 8317 8318
+ 8239 1
+ 8165 8
= 8320 8321
all 8322
spec 23 64 1475
spec 8323 8184 8324
spec 8319 5 8325
subst 8201 8203 8175 8316 8326
= 8179 42
= 8178 1
+ 8166 17
+ 64 8330
+ 51 112
* 8331 8332
+ 8191 112
+ 8187 8334
* 8335 7670
= 8336 1
+ 64 8164
+ 8338 8183
+ 8187 8189
+ 8340 1
+ 8187 8213
= 8341 8342
spec 8323 8164 8324
spec 8343 8183 8344
* 64 8332
* 8330 8332
+ 8346 8347
* 8187 7670
* 8334 7670
+ 8349 8350
= 8351 1
+ 8338 8347
+ 8340 8350
= 8354 8341
= 8350 1
+ 8166 8169
+ 8357 8170
+ 8191 8194
+ 8359 1
+ 8191 8227
= 8360 8361
spec 8292 8169 8293
spec 8362 8170 8363
* 8166 8332
* 17 8332
+ 8365 8366
* 8191 7670
* 112 7670
+ 8368 8369
= 8370 1
+ 8357 8366
+ 8359 8369
= 8373 8360
= 8369 1
+ 7524 8165
* 112 51
+ 8377 8190
= 8378 8245
spec 53 17 1475
refl 8376
law 8381
subst 8379 7524 17 8380 8382
* 112 216
+ 8377 492
= 8384 8385
* 127 8
* 127 5
+ 8388 8034
= 8387 8389
all 8390
spec 74 17 1475
spec 8391 51 8392
spec 8386 112 8393
subst 8375 8376 8170 8383 8394
refl 8372
law 8396
subst 8374 8366 8170 8395 8397
+ 1 8369
= 8370 8399
= 8368 1
* 8166 51
* 8166 112
+ 8402 8403
* 8191 51
* 8191 127
+ 8405 8406
= 8407 1
+ 8166 8403
+ 8191 8406
= 8410 8220
= 8406 1
* 8165 112
* 1 8413
* 8190 127
* 5 8415
= 8416 59
* 8190 1
* 112 8034
= 8418 8419
* 8388 1
* 127 59
= 8421 8422
all 8423
spec 86 17 1475
spec 8424 112 8425
spec 8420 112 8426
refl 8414
law 8428
subst 8417 8413 8168 8427 8429
* 8191 1
* 5 8418
= 8431 8432
spec 85 8165 8031
spec 8433 112 8434
subst 8412 8414 8169 8430 8435
refl 8409
law 8437
subst 8411 8403 8169 8436 8438
+ 1 8406
= 8407 8440
spec 53 8166 1475
refl 8404
law 8443
subst 8441 8402 8166 8442 8444
subst 8408 8409 8357 8439 8445
* 8191 216
+ 8405 8431
= 8447 8448
* 8287 8
* 8287 5
* 8287 1
+ 8451 8452
= 8450 8453
all 8454
spec 74 8166 1475
spec 8455 51 8456
spec 8449 112 8457
subst 8401 8404 8357 8446 8458
refl 8367
law 8460
subst 8400 8365 8357 8459 8461
subst 8371 8372 8358 8398 8462
* 8334 1
+ 8431 492
= 8464 8465
* 8288 1
+ 8452 59
= 8467 8468
all 8469
spec 80 8166 1475
spec 8470 17 8471
spec 8466 8332 8472
subst 8356 8367 8358 8463 8473
subst 8356 8358 8183 8364 8474
refl 8353
law 8476
subst 8355 8347 8183 8475 8477
+ 1 8350
= 8351 8479
= 8349 1
* 64 51
* 64 112
+ 8482 8483
* 8187 51
* 8187 127
+ 8485 8486
= 8487 1
+ 64 8483
+ 8187 8486
= 8490 8206
* 8187 1
* 5 70
= 8492 8493
spec 85 5 8031
spec 8494 112 8495
refl 8489
law 8497
subst 8491 8483 8164 8496 8498
+ 1 8486
= 8487 8500
spec 53 64 1475
refl 8484
law 8503
subst 8501 8482 64 8502 8504
subst 8488 8489 8338 8499 8505
* 8187 216
+ 8485 8492
= 8507 8508
* 8165 8
* 8165 5
* 8165 1
+ 8511 8512
= 8510 8513
all 8514
spec 74 64 1475
spec 8515 51 8516
spec 8509 112 8517
subst 8481 8484 8338 8506 8518
refl 8348
law 8520
subst 8480 8346 8338 8519 8521
subst 8352 8353 8339 8478 8522
* 8335 1
+ 8492 8464
= 8524 8525
* 8239 1
+ 8512 59
= 8527 8528
all 8529
spec 80 64 1475
spec 8530 8330 8531
spec 8526 8332 8532
subst 8337 8348 8339 8523 8533
subst 8337 8339 8185 8345 8534
* 8331 241
* 8335 743
= 8537 8524
= 743 1
+ 112 51
spec 7927 51 7928
= 1 7702
= 7702 1
+ 112 0
s 8544
= 7709 193
add0 112
law 8547
refl 8545
law 8549
subst 8546 8544 112 8548 8550
addS 112 0
law 8552
subst 8543 8545 241 8551 8553
refl 8540
law 8555
subst 8542 8540 241 8554 8556
subst 8539 8540 8332 8541 8557
refl 8536
law 8559
subst 8538 241 8332 8558 8560
* 1 743
= 8178 8562
= 8177 1
+ 64 8166
+ 8565 17
+ 8187 8191
+ 8567 1
+ 8187 8220
= 8568 8569
spec 8323 8166 8324
spec 8570 17 8571
= 8177 5134
= 8176 1
* 1 8230
* 5 25
+ 8187 59
= 8576 8577
spec 73 5 7575
spec 8578 8165 8579
= 8176 59
= 8159 1
= 8159 42
= 8034 8026
spec 66 112 1475
spec 8584 17 8585
refl 642
law 8587
subst 8583 548 8165 8586 8588
subst 8582 8239 8230 8248 8589
refl 645
law 8591
subst 8581 642 8230 8590 8592
subst 8574 8575 8565 8580 8593
refl 646
law 8595
subst 8573 645 8565 8594 8596
subst 8564 8566 8331 8572 8597
refl 647
law 8599
subst 8563 646 8331 8598 8600
subst 8329 8536 8333 8561 8601
subst 8329 8333 8185 8535 8602
refl 648
law 8604
subst 8328 647 8185 8603 8605
subst 8181 8186 8175 8327 8606
subst 8180 648 8175 8607 8605
+ 8169 8230
+ 8166 8609
+ 8164 8610
+ 64 8611
+ 17 8612
+ 17 8190
+ 8194 8614
+ 8191 8615
+ 8189 8616
+ 8187 8617
+ 112 8618
= 8619 1
+ 17 8611
+ 64 8621
+ 112 8617
+ 8187 8623
= 8624 8206
= 8623 1
+ 17 8610
+ 8164 8627
+ 112 8616
+ 8189 8629
= 8630 8213
= 8629 1
+ 17 8609
+ 8166 8633
+ 112 8615
+ 8191 8635
= 8636 8220
= 8635 1
+ 8169 8231
+ 112 8614
+ 8194 8640
= 8641 8227
refl 8639
law 8643
subst 8642 8231 8171 8238 8644
+ 112 8227
+ 8194 113
= 8646 8647
spec 8235 8169 8236
spec 8648 8230 8649
subst 8638 8639 8172 8645 8650
refl 8634
law 8652
subst 8637 8633 8172 8651 8653
+ 112 8220
+ 8191 113
= 8655 8656
spec 8235 8166 8236
spec 8657 8609 8658
subst 8632 8634 8173 8654 8659
refl 8628
law 8661
subst 8631 8627 8173 8660 8662
+ 112 8213
+ 8189 113
= 8664 8665
spec 8235 8164 8236
spec 8666 8610 8667
subst 8626 8628 8174 8663 8668
refl 8622
law 8670
subst 8625 8621 8174 8669 8671
+ 112 8206
+ 8187 113
= 8673 8674
spec 8235 64 8236
spec 8675 8611 8676
subst 8620 8622 8175 8672 8677
= 8161 113
= 8160 1
* 1 112
+ 1 8681
+ 51 8682
* 8683 8230
* 5 127
+ 5 8685
+ 51 8686
* 8687 8614
= 8688 1
+ 8164 8357
+ 64 8690
+ 8230 8691
+ 8189 8359
+ 8187 8693
+ 8614 8694
= 8695 1
+ 8169 8165
+ 8166 8697
+ 8164 8698
+ 64 8699
+ 5 8700
+ 8194 8190
+ 8191 8702
+ 8189 8703
+ 8187 8704
+ 17 8705
= 8706 1
+ 5 8699
+ 64 8708
+ 17 8704
+ 8187 8710
= 8711 8206
= 8710 1
+ 5 8698
+ 8164 8714
+ 17 8703
+ 8189 8716
= 8717 8213
= 8716 1
+ 5 8697
+ 8166 8720
+ 17 8702
+ 8191 8722
= 8723 8220
+ 17 8227
+ 8194 25
= 8725 8726
spec 7780 8169 7781
spec 8727 8165 8728
refl 8721
law 8730
subst 8724 8720 8609 8729 8731
+ 17 8220
+ 8191 25
= 8733 8734
spec 7780 8166 7781
spec 8735 8697 8736
subst 8719 8721 8610 8732 8737
refl 8715
law 8739
subst 8718 8714 8610 8738 8740
+ 17 8213
+ 8189 25
= 8742 8743
spec 7780 8164 7781
spec 8744 8698 8745
subst 8713 8715 8611 8741 8746
refl 8709
law 8748
subst 8712 8708 8611 8747 8749
+ 17 8206
+ 8187 25
= 8751 8752
spec 7780 64 7781
spec 8753 8699 8754
subst 8707 8709 8612 8750 8755
+ 8165 8691
+ 5 8757
+ 8190 8694
+ 17 8759
= 8760 25
= 8759 1
+ 8165 8690
+ 64 8763
+ 8190 8693
+ 8187 8765
= 8766 8206
= 8765 1
+ 8165 8357
+ 8164 8769
+ 8190 8359
+ 8189 8771
= 8772 8213
= 8771 1
+ 8165 8169
+ 8166 8775
+ 8190 8194
+ 8191 8777
= 8778 8220
spec 8246 8169 8247
refl 8776
law 8781
subst 8779 8775 8697 8780 8782
+ 8190 8220
+ 8191 8244
= 8784 8785
+ 7350 8
+ 7350 1
+ 5 8788
= 8787 8789
all 8790
spec 34 8165 1475
spec 8791 8166 8792
spec 8786 8169 8793
subst 8774 8776 8698 8783 8794
refl 8770
law 8796
subst 8773 8769 8698 8795 8797
+ 8190 8213
+ 8189 8244
= 8799 8800
spec 8791 8164 8792
spec 8801 8357 8802
subst 8768 8770 8699 8798 8803
refl 8764
law 8805
subst 8767 8763 8699 8804 8806
+ 8190 8206
+ 8187 8244
= 8808 8809
spec 8791 64 8792
spec 8810 8690 8811
subst 8762 8764 8700 8807 8812
refl 8758
law 8814
subst 8761 8757 8700 8813 8815
+ 8614 1
+ 17 8244
= 8817 8818
spec 7428 8165 7429
spec 8819 8691 8820
subst 8696 8758 8701 8816 8821
subst 8696 8701 8612 8756 8822
* 51 8230
* 8682 8230
+ 8824 8825
* 51 8614
* 8686 8614
+ 8827 8828
= 8829 1
+ 8230 8825
+ 8614 8828
= 8832 8817
= 8828 1
+ 8164 8169
+ 8565 8835
+ 8189 8194
+ 8567 8837
= 8838 1
+ 8166 8835
+ 64 8840
+ 8191 8837
+ 8187 8842
= 8843 8206
+ 8191 8213
+ 8189 8220
= 8845 8846
+ 8287 1
+ 5 8848
= 8290 8849
all 8850
spec 34 8166 1475
spec 8851 8164 8852
spec 8847 8169 8853
refl 8841
law 8855
subst 8844 8840 8690 8854 8856
spec 8570 8835 8571
subst 8839 8841 8691 8857 8858
* 8681 8230
+ 8575 8860
* 5 8614
* 8685 8614
+ 8862 8863
= 8864 1
+ 8565 8860
+ 8567 8863
= 8867 8568
= 8863 1
* 8681 5
* 8681 8165
+ 8870 8871
* 8685 17
* 8685 8190
+ 8873 8874
= 8875 1
+ 8164 8871
+ 8189 8874
= 8878 8213
= 8874 1
* 112 8165
* 1 8881
* 127 8190
* 5 8883
= 8884 59
= 8883 1
* 548 112
* 8158 127
= 8888 8026
refl 8887
law 8890
subst 8889 548 8165 8586 8891
= 1 8888
* 8158 1
* 127 492
= 8894 8895
all 8048
spec 86 112 1475
spec 8897 17 8898
spec 8896 112 8899
subst 8893 8887 8881 8900 8891
subst 8886 8887 8413 8892 8901
subst 8886 8413 8168 8427 8902
refl 8882
law 8904
subst 8885 8881 8168 8903 8905
* 8685 1
* 5 8034
= 8907 8908
spec 85 112 8031
spec 8909 8165 8910
subst 8880 8882 8169 8906 8911
refl 8877
law 8913
subst 8879 8871 8169 8912 8914
+ 1 8874
= 8875 8916
= 8873 1
* 1 148
* 5 146
= 8920 59
spec 8584 5 8585
refl 8919
law 8923
subst 8921 148 8163 8922 8924
spec 8909 5 8910
subst 8918 8919 8164 8925 8926
refl 8872
law 8928
subst 8917 8870 8164 8927 8929
subst 8876 8877 8835 8915 8930
* 8685 25
+ 8873 8907
= 8932 8933
* 17 248
* 8935 8
* 8935 5
* 8935 1
+ 8937 8938
= 8936 8939
all 8940
spec 74 8681 1475
spec 8941 5 8942
spec 8934 8165 8943
subst 8869 8872 8835 8931 8944
refl 8866
law 8946
subst 8868 8860 8835 8945 8947
+ 1 8863
= 8864 8949
refl 8861
law 8951
subst 8950 8575 8565 8580 8952
subst 8865 8866 8836 8948 8953
* 8686 1
+ 59 8907
= 8955 8956
spec 79 8681 7601
spec 8957 8230 8958
subst 8834 8861 8836 8954 8959
subst 8834 8836 8691 8859 8960
refl 8831
law 8962
subst 8833 8825 8691 8961 8963
+ 1 8828
= 8829 8965
= 8827 1
* 51 8165
+ 222 8968
* 51 8190
+ 2777 8970
= 8971 1
+ 5 8968
+ 17 8970
= 8974 25
spec 56 8165 1475
refl 8973
law 8977
subst 8975 8968 8165 8976 8978
+ 1 8970
= 8971 8980
spec 56 5 1475
refl 8969
law 8983
subst 8981 222 5 8982 8984
subst 8972 8973 8230 8979 8985
* 51 25
+ 2777 55
= 8987 8988
* 51 8
+ 222 55
= 8990 8991
all 8992
spec 74 51 1475
spec 8993 5 8994
spec 8989 8165 8995
subst 8967 8969 8230 8986 8996
refl 8826
law 8998
subst 8966 8824 8230 8997 8999
subst 8830 8831 8692 8964 9000
* 8687 1
+ 55 8955
= 9002 9003
spec 7693 8682 7694
spec 9004 8230 9005
subst 8689 8826 8692 9001 9006
subst 8689 8692 8612 8823 9007
* 8683 642
* 8687 8159
= 9010 9002
refl 9009
law 9012
subst 9011 642 8230 8590 9013
* 1 8159
= 8160 9015
= 847 1
+ 8682 51
+ 8686 51
= 9019 1
+ 51 8681
+ 1 9021
+ 5 216
+ 51 8
= 9023 9024
spec 34 1 1475
spec 33 51 9026
spec 9025 8681 9027
+ 8681 51
+ 1 9029
+ 8685 51
+ 5 9031
= 9032 8
+ 8685 1
+ 1 8685
= 9034 9035
spec 15 8681 1475
spec 9036 51 9037
refl 9030
law 9039
subst 9033 9029 9021 9038 9040
+ 8686 1
+ 5 9034
= 9042 9043
spec 22 8681 7471
spec 9044 51 9045
subst 9020 9030 9022 9041 9046
subst 9020 9022 8683 9028 9047
s 8682
= 1 9019
+ 8682 0
s 9051
+ 8686 0
s 9053
= 9054 193
add0 8682
law 9056
refl 9052
law 9058
subst 9055 9051 8682 9057 9059
addS 8682 0
law 9061
subst 9020 9052 9049 9060 9062
refl 9018
law 9064
subst 9050 9018 9049 9063 9065
= 847 193
= 750 1
* 8332 1
* 7670 5
= 9070 1
+ 55 492
+ 222 8388
= 9073 1
+ 1 492
+ 5 8388
= 9076 8
spec 8584 1 8585
refl 9075
law 9079
subst 9077 492 8681 9078 9080
+ 1 8388
= 9073 9082
refl 9072
law 9084
subst 9083 55 1 8093 9085
subst 9074 9075 8682 9081 9086
* 7670 1
+ 55 8034
= 9088 9089
spec 7693 112 7694
spec 9090 1 9091
subst 9071 9072 8682 9087 9092
= 750 64
refl 427
law 9095
subst 9094 241 8332 8558 9096
subst 9068 9069 8682 9093 9097
refl 641
law 9099
subst 9067 427 8682 9098 9100
subst 9017 9049 9018 9066 9101
subst 9017 9018 8683 9048 9102
refl 643
law 9104
subst 9016 641 8683 9103 9105
subst 8680 9009 8684 9014 9106
subst 8680 8684 8612 9008 9107
refl 644
law 9109
subst 8679 643 8612 9108 9110
subst 8162 8613 8175 8678 9111
subst 8162 8175 648 8608 9112
gen 9113
gen 9114
gen 9115
gen 9116
mp 653 8157 9117
intro 9118
imp 622 6871
all 9120
imp 9121 89
all 9122
imp 9123 89
imp 204 9124
all 9125
spec 9125 1 1475
spec 92 1 1475
mp 92 9127 9128
intro 9129
imp 426 6871
all 9131
imp 9132 89
all 9133
imp 9134 89
imp 578 9135
imp 9125 9136
all 9137
imp 240 631
all 9139
imp 9140 89
all 9141
imp 9142 89
imp 97 9143
ind 9125
* 6 112
s 9146
* 9147 1
* 442 0
s 9149
= 9148 9150
imp 9151 89
all 9152
imp 9153 89
imp 240 9154
all 9155
spec 9141 0 1475
spec 181 1 1475
imp 97 186
imp 5386 9159
= 258 17
imp 9161 89
all 9162
imp 9163 89
imp 108 5419
imp 9164 9165
all 9166
spec 125 193 1475
spec 9167 0 9168
spec 9160 1 9169
mp 240 9170 1475
spec 97 1 1475
mp 97 9171 9172
mp 180 9158 9173
intro 9174
dne 9175
intro 9176
gen 9177
mp 9156 9157 9178
intro 9179
intro 9180
mp 9144 9145 9181
spec 6072 5 6073
mp 102 9183 6075
mp 578 9184 1475
mp 204 1475 9185
= 7 743
imp 9187 89
all 9188
imp 9189 89
* 2972 17
s 9191
= 6881 9192
imp 9193 89
all 9194
imp 9195 89
imp 9190 9196
all 9197
imp 9198 89
all 9199
imp 9200 89
* 583 5
= 9202 7092
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
= 169 112
imp 9209 89
all 9210
imp 9211 89
= 113 112
imp 9213 89
all 9214
imp 9215 89
* 697 5
= 9217 7103
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 6862 9224
imp 7031 9225
imp 5521 9226
imp 5514 9227
imp 5018 5563
imp 483 9229
all 9230
* 866 5
s 7128
= 9232 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 578 9240
imp 5644 9241
imp 9231 9242
imp 5559 9243
all 9244
= 216 379
imp 9246 89
all 9247
imp 9248 89
= 59 259
imp 9250 89
all 9251
imp 9252 89
imp 563 9253
imp 483 9254
all 9255
* 3132 5
* 5717 1
s 9258
= 9257 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 578 9266
imp 574 9267
imp 9256 9268
imp 9249 9269
all 9270
all 9271
spec 599 112 1475
spec 9272 17 9273
spec 9245 17 9274
spec 9228 5 9275
mp 559 9276 1475
mp 570 9277 1475
spec 92 17 1475
mp 9216 9278 9279
mp 9212 9280 1475
* 7235 17
s 9282
= 7263 9283
imp 9284 89
all 9285
imp 9286 89
imp 1354 9287
all 9288
imp 9289 89
all 9290
imp 9291 89
* 5818 1
* 5852 17
s 9294
= 9293 9295
imp 9296 89
all 9297
imp 9298 89
imp 1004 9299
all 9300
imp 9301 89
all 9302
imp 9303 89
* 127 9283
+ 9305 17
* 7235 9306
s 9307
= 7263 9308
imp 9309 89
all 9310
imp 9311 89
imp 1354 9312
all 9313
* 17 7092
+ 9315 1
spec 9302 9316 1475
* 3132 1
= 9318 5
imp 9319 89
all 9320
imp 9321 89
s 7340
* 6929 9323
* 112 9323
+ 9325 5
* 2972 9326
s 9327
= 1 9308
* 7235 1
s 9330
* 127 9331
+ 9332 1
* 7235 9333
s 9334
* 7237 9331
= 9335 9336
* 5852 1
s 9338
* 5 9339
+ 9340 1
* 5852 9341
s 9342
* 5852 5
s 9344
* 9345 9339
= 9343 9346
all 9347
spec 610 2972 1475
spec 9348 112 9349
spec 9337 5 9350
refl 9328
law 9352
subst 9329 9328 9324 9351 9353
= 1 127
imp 9355 89
* 7237 9283
= 7263 9357
imp 9358 89
all 9359
imp 9360 89
* 5852 248
s 9362
= 9318 9363
imp 9364 89
all 9365
imp 9366 89
* 9363 5
= 9318 9368
imp 9369 89
all 9370
imp 9371 89
imp 9367 9372
= 7187 17
imp 9374 89
all 9375
imp 9376 89
= 7187 69
imp 9378 89
all 9379
imp 9380 89
imp 9377 9381
all 9382
* 193 374
s 9384
spec 503 9385 1475
spec 9383 6929 9386
spec 9373 9323 9387
= 9293 9363
imp 9389 89
all 9390
imp 9391 89
imp 915 9392
spec 9393 1 1475
spec 209 127 3272
spec 505 127 3274
mp 1354 9396 1475
mp 4847 9395 9397
mp 9356 9398 1475
mp 1030 9394 9399
mp 7267 9388 9400
mp 9361 1475 9401
intro 9402
* 5852 112
s 9404
* 9363 9405
= 9293 9406
imp 9407 89
all 9408
imp 9409 89
subst 3322 1 127 1475 3324
* 1000 259
s 9412
* 9413 1
= 9414 5
imp 9415 89
all 9416
imp 9417 89
* 9323 6929
= 1 9357
* 7237 1
* 1 7237
= 9421 9422
spec 66 6929 1475
spec 9423 9323 9424
refl 9324
law 9426
subst 9420 9324 9419 9425 9427
* 745 379
s 9429
* 9430 1
= 9431 9283
imp 9432 89
all 9433
imp 9434 89
= 9414 9405
imp 9436 89
all 9437
imp 9438 89
* 9405 5
= 9414 9440
imp 9441 89
all 9442
imp 9443 89
imp 9439 9444
* 1726 276
s 9446
* 9447 1
= 9448 17
imp 9449 89
all 9450
imp 9451 89
= 9448 69
imp 9453 89
all 9454
imp 9455 89
imp 9452 9456
all 9457
* 743 374
s 9459
spec 503 9460 1475
spec 9458 9323 9461
spec 9445 6929 9462
* 9460 17
= 9464 9323
spec 9433 17 1475
mp 9465 9466 1475
intro 9467
mp 9435 9463 9468
subst 9418 9419 9324 9428 9469
subst 9410 127 1 9411 9470
mp 9361 1475 9471
intro 9472
mp 9356 9403 9473
intro 9474
dne 9475
subst 9322 9324 9328 9354 9476
intro 9477
gen 9478
mp 9314 9317 9479
intro 9480
mp 9304 1475 9481
intro 9482
gen 9483
mp 9205 1475 9484
intro 9485
dne 9486
mp 9292 1475 9487
intro 9488
gen 9489
mp 9208 9281 9490
intro 9491
dne 9492
mp 9201 1475 9493
intro 9494
gen 9495
mp 9123 9186 9496
intro 9497
dne 9498
intro 9499
intro 9500
gen 9501
mp 9138 9182 9502
mp 9126 9130 9503
intro 9504
intro 9505
gen 9506
gen 9507
mp 640 9119 9508
intro 9509
s 148
* 17 9511
+ 9512 5
* 112 9513
s 9514
= 9515 1
* 17 17
* 5 9517
* 1 9518
* 1 17
+ 9520 8187
+ 9519 9521
+ 51 9522
s 548
* 9524 9511
= 1 9525
= 9525 1
+ 51 8187
+ 51 9520
* 9528 9529
+ 51 8165
+ 51 8163
* 9531 9532
= 9533 1
+ 9519 8187
+ 9529 9535
* 5 8168
+ 9537 8165
+ 9532 9538
= 9539 1
+ 9520 9535
+ 51 9541
+ 8163 9538
+ 51 9543
= 9544 216
+ 9537 1
+ 8163 9546
+ 8163 1
+ 9537 9548
= 9547 9549
+ 8188 8
+ 8188 1
+ 5 9552
= 9551 9553
all 9554
spec 34 9520 1475
spec 9555 9519 9556
spec 9550 8187 9557
refl 9542
law 9559
subst 9545 9541 9522 9558 9560
+ 9532 1
+ 51 9548
= 9562 9563
+ 7689 1
= 9565 9024
all 9566
spec 23 51 1475
spec 9567 9520 9568
spec 9564 9535 9569
subst 9540 9542 9523 9561 9570
* 51 9529
* 8187 9529
+ 9572 9573
* 51 9532
* 8165 9532
+ 9575 9576
= 9577 1
+ 9529 9573
+ 9532 9576
= 9580 9562
= 9576 1
+ 8187 9519
+ 8165 1
+ 1 8165
= 9584 9585
spec 15 8187 1475
spec 9586 9519 9587
* 8187 9520
+ 8485 9589
* 8165 51
* 8165 8163
+ 9591 9592
= 9593 1
+ 8187 9589
+ 8165 9592
= 9596 9584
= 9592 1
* 1 9517
* 5 9599
* 5 8167
* 17 9601
= 9602 1
* 64 9517
spec 8494 9517 8495
* 59 9517
* 69 8167
* 1 8167
= 9607 9608
= 70 9520
spec 66 5 1475
spec 9610 1 9611
refl 9606
law 9613
subst 9609 59 64 9612 9614
= 1 9607
* 148 1
* 112 59
= 9617 9618
all 9619
spec 86 5 1475
spec 9620 1 9621
spec 84 9517 9622
subst 9616 9606 9600 9623 9614
subst 9603 9606 9604 9615 9624
subst 9603 9604 9519 9605 9625
* 17 9520
* 5 9627
* 112 8163
* 17 9629
= 9630 70
= 9629 1
* 9520 17
* 8163 1
* 5 492
= 9634 9635
spec 85 17 8031
spec 9636 17 9637
* 70 17
* 148 112
= 9640 8681
= 492 8681
spec 66 17 1475
spec 9642 1 9643
refl 9639
law 9645
subst 9641 70 9520 9644 9646
= 1 9640
spec 8424 1 8425
spec 9619 17 9649
subst 9648 9639 9627 9650 9646
subst 9632 9639 9633 9647 9651
subst 9632 9633 9599 9638 9652
refl 9628
law 9654
subst 9631 9627 9599 9653 9655
* 17 492
= 8512 9657
spec 9620 17 9621
spec 9658 9520 9659
subst 9598 9628 9600 9656 9660
subst 9598 9600 9519 9626 9661
refl 9595
law 9663
subst 9597 9589 9519 9662 9664
+ 1 9592
= 9593 9666
spec 53 8187 1475
refl 9590
law 9669
subst 9667 8485 8187 9668 9670
subst 9594 9595 9583 9665 9671
* 8165 216
+ 9591 8512
= 9673 9674
* 8190 8
* 8190 5
+ 9677 8418
= 9676 9678
all 9679
spec 74 8187 1475
spec 9680 51 9681
spec 9675 9520 9682
subst 9582 9590 9583 9672 9683
subst 9582 9583 9535 9588 9684
refl 9579
law 9686
subst 9581 9573 9535 9685 9687
+ 1 9576
= 9577 9689
= 9575 1
* 51 51
* 51 9520
+ 9692 9693
* 51 8163
+ 9692 9695
= 9696 1
+ 51 9693
+ 51 9695
= 9699 216
spec 56 9520 1475
refl 9698
law 9702
subst 9700 9693 9520 9701 9703
+ 1 9695
= 9696 9705
spec 56 51 1475
refl 9694
law 9708
subst 9706 9692 51 9707 9709
subst 9697 9698 9529 9704 9710
* 51 216
+ 9692 55
= 9712 9713
spec 8993 51 8994
spec 9714 9520 9715
subst 9691 9694 9529 9711 9716
refl 9574
law 9718
subst 9690 9572 9529 9717 9719
subst 9578 9579 9536 9688 9720
* 9531 1
+ 55 8512
= 9722 9723
spec 7693 8187 7694
spec 9724 9529 9725
subst 9534 9574 9536 9721 9726
subst 9534 9536 9523 9571 9727
* 9528 601
* 9531 9511
= 9730 9722
= 9511 1
+ 9520 51
+ 1 8163
= 9548 9734
spec 15 9520 1475
spec 9735 51 9736
s 9520
+ 8163 51
= 1 9739
= 9739 1
+ 9520 0
s 9742
+ 8163 0
s 9744
= 9745 193
add0 9520
law 9747
refl 9743
law 9749
subst 9746 9742 9520 9748 9750
addS 9520 0
law 9752
subst 9741 9743 9738 9751 9753
refl 9733
law 9755
subst 9740 9733 9738 9754 9756
= 9511 193
refl 601
law 9759
subst 9758 70 9520 9644 9760
subst 9732 9738 9733 9757 9761
subst 9732 9733 9529 9737 9762
refl 9729
law 9764
subst 9731 601 9529 9763 9765
* 1 9511
= 9525 9767
= 9524 1
+ 8187 51
spec 9586 51 9587
s 8187
+ 8165 51
= 1 9773
= 9773 1
+ 8187 0
s 9776
+ 8165 0
s 9778
= 9779 193
add0 8187
law 9781
refl 9777
law 9783
subst 9780 9776 8187 9782 9784
addS 8187 0
law 9786
subst 9775 9777 9772 9785 9787
refl 9770
law 9789
subst 9774 9770 9772 9788 9790
= 9524 193
spec 9642 5 9643
refl 606
law 9794
subst 9792 69 8187 9793 9795
subst 9769 9772 9770 9791 9796
subst 9769 9770 9528 9771 9797
refl 607
law 9799
subst 9768 606 9528 9798 9800
subst 9527 9729 9530 9766 9801
subst 9527 9530 9523 9728 9802
subst 9526 607 9523 9803 9800
+ 9522 51
+ 8163 8165
+ 9537 9806
+ 9807 51
= 9808 1
+ 51 9521
+ 9519 9810
+ 9537 216
+ 51 9546
= 9812 9813
* 17 8193
+ 9815 8
+ 9815 1
+ 5 9817
= 9816 9818
all 9819
spec 34 9519 1475
spec 9820 51 9821
spec 9814 9521 9822
+ 9521 51
+ 9519 9824
+ 9806 51
+ 9537 9826
= 9827 9546
= 9826 1
+ 9520 9528
+ 8163 216
= 9831 9563
spec 9555 51 9556
spec 9832 8187 9833
+ 9520 9770
+ 8163 9773
= 9836 9548
refl 9835
law 9838
subst 9837 9770 9528 9771 9839
+ 9806 1
+ 8163 9584
= 9841 9842
+ 8188 5
+ 9844 1
= 9845 9551
all 9846
spec 23 9520 1475
spec 9847 8187 9848
spec 9843 51 9849
subst 9829 9835 9830 9840 9850
subst 9829 9830 9810 9834 9851
refl 9825
law 9853
subst 9828 9824 9810 9852 9854
+ 9807 1
+ 9537 9841
= 9856 9857
+ 9815 5
+ 9859 1
= 9860 9816
all 9861
spec 23 9519 1475
spec 9862 9521 9863
spec 9858 51 9864
subst 9809 9825 9811 9855 9865
subst 9809 9811 9523 9823 9866
s 9522
= 1 9808
+ 9522 0
s 9870
+ 9807 0
s 9872
= 9873 193
add0 9522
law 9875
refl 9871
law 9877
subst 9874 9870 9522 9876 9878
addS 9522 0
law 9880
subst 9809 9871 9868 9879 9881
refl 9805
law 9883
subst 9869 9805 9868 9882 9884
= 9515 193
= 9514 1
* 1 8187
+ 9888 5
+ 1 9889
* 17 9890
* 5 8165
+ 9892 17
+ 5 9893
* 112 9894
= 9895 1
* 17 9889
+ 70 9897
* 112 9893
+ 148 9899
= 9900 1
+ 9520 9897
+ 8163 9899
= 9903 9548
= 9899 1
* 17 9888
+ 9906 69
* 112 9892
+ 9908 548
= 9909 1
+ 9519 69
+ 9537 548
= 9912 9546
refl 9911
law 9914
subst 9913 69 8187 9793 9915
+ 1 548
= 9909 9917
= 9908 1
* 17 8187
* 1 9920
* 5 8881
= 9922 59
= 8881 1
* 8187 17
spec 9658 17 9659
* 69 17
= 8887 8681
refl 9927
law 9929
subst 9928 69 8187 9793 9930
= 1 8887
* 548 1
* 112 70
= 9933 9934
spec 8424 5 8425
spec 9935 17 9936
subst 9932 9927 9920 9937 9930
subst 9924 9927 9925 9931 9938
subst 9924 9925 9518 9926 9939
refl 9921
law 9941
subst 9923 9920 9518 9940 9942
* 9520 8187
spec 9636 8187 9637
* 70 8187
* 148 8165
= 9947 8166
refl 9946
law 9949
subst 9948 70 9520 9644 9950
= 1 9947
spec 9619 8187 9649
subst 9952 9946 9906 9953 9950
subst 9919 9946 9944 9951 9954
subst 9919 9944 9921 9945 9955
subst 9919 9921 9519 9943 9956
refl 9907
law 9958
subst 9918 9906 9519 9957 9959
subst 9910 9911 9535 9916 9960
+ 9892 1
* 112 9962
+ 9908 492
= 9963 9964
spec 8391 9888 8392
spec 9965 5 9966
subst 9905 9907 9535 9961 9967
refl 9902
law 9969
subst 9904 9897 9535 9968 9970
+ 1 9899
= 9900 9972
refl 9898
law 9974
subst 9973 70 9520 9644 9975
subst 9901 9902 9541 9971 9976
spec 8391 1 8392
spec 7537 9889 9978
subst 9896 9898 9541 9977 9979
subst 9896 9541 9522 9558 9980
= 9514 492
= 9513 1
+ 9889 1
+ 9893 5
= 9985 1
+ 9888 13
+ 9892 8
+ 5 9962
= 9988 9989
* 17 8190
+ 9991 8
+ 9991 1
+ 5 9993
= 9992 9994
all 9995
spec 34 9888 1475
spec 9996 1 9997
spec 9990 5 9998
+ 9888 8
+ 9892 18
= 10001 9962
refl 10000
law 10003
subst 10002 8 13 7738 10004
+ 9893 1
+ 9892 25
= 10006 10007
+ 9991 5
+ 10009 1
= 10010 9992
all 10011
spec 23 9888 1475
spec 10012 5 10013
spec 10008 1 10014
subst 9986 10000 9987 10005 10015
subst 9986 9987 9890 9999 10016
= 9513 13
= 9512 1
* 5 9529
* 17 9532
= 10021 1
+ 5 9888
spec 6840 9888 6841
* 5 9520
+ 7521 10025
* 17 8163
+ 7524 10027
= 10028 1
+ 5 10025
+ 17 10027
= 10031 25
= 10027 1
* 64 17
spec 8494 17 8495
* 59 17
* 69 112
= 10037 8681
refl 10036
law 10039
subst 10038 59 64 9612 10040
= 1 10037
spec 84 17 9622
subst 10042 10036 10025 10043 10040
subst 10033 10036 10034 10041 10044
subst 10033 10034 9888 10035 10045
refl 10030
law 10047
subst 10032 10025 9888 10046 10048
+ 1 10027
= 10028 10050
refl 10026
law 10052
subst 10051 7521 5 7547 10053
subst 10029 10030 10023 10049 10054
spec 7554 9520 7555
subst 10022 10026 10023 10055 10056
subst 10022 10023 9889 10024 10057
= 9512 70
refl 602
law 10060
subst 10059 601 9529 9763 10061
subst 10019 10020 9889 10058 10062
refl 603
law 10064
subst 10018 602 9889 10063 10065
subst 9983 9984 9890 10017 10066
refl 604
law 10068
subst 9982 603 9890 10067 10069
subst 9887 9891 9522 9981 10070
refl 605
law 10072
subst 9886 604 9522 10071 10073
subst 9516 9868 9805 9885 10074
subst 9516 9805 9523 9867 10075
subst 9516 9523 607 9804 10076
gen 10077
gen 10078
gen 10079
mp 611 9510 10080
intro 10081
* 2804 5
* 9460 1
s 10084
= 10083 10085
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
= 58 248
imp 10093 89
all 10094
spec 5520 193 1475
spec 220 1 1475
mp 220 10096 10097
= 113 127
imp 10099 89
all 10100
imp 10101 89
imp 817 186
imp 5348 10103
spec 9167 17 9168
spec 10104 112 10105
+ 193 5
= 10107 17
spec 620 5 1475
+ 6 17
= 10110 1
+ 51 13
+ 168 5
= 1 10113
= 10113 1
+ 51 17
+ 10116 5
= 10117 1
+ 51 18
= 10119 216
refl 9024
law 10121
subst 10120 8 13 7738 10122
+ 10116 1
+ 51 25
= 10124 10125
spec 9567 5 9568
spec 10126 1 10127
subst 10118 9024 10112 10123 10128
= 10113 13
= 168 1
+ 5 51
spec 6840 51 6841
+ 17 51
= 1 10134
= 10134 1
+ 5 0
s 10137
+ 17 0
s 10139
= 10140 193
add0 5
law 10142
refl 10138
law 10144
subst 10141 10137 5 10143 10145
addS 5 0
law 10147
subst 10136 10138 6 10146 10148
refl 10132
law 10150
subst 10135 10132 6 10149 10151
subst 10131 10132 7689 10133 10152
refl 7
law 10154
subst 10130 6 7689 10153 10155
subst 10115 9565 10112 10129 10156
subst 10114 7 10112 10157 10155
+ 216 5
spec 9567 1 9568
spec 9566 5 10160
= 10110 42
= 6 1
+ 1 51
spec 15 1 1475
spec 14 51 10165
= 1 10132
= 10132 1
+ 1 0
s 10169
= 10138 193
add0 1
law 10172
refl 10170
law 10174
subst 10171 10169 1 10173 10175
addS 1 0
law 10177
subst 10168 10170 193 10176 10178
refl 10164
law 10180
subst 10167 10164 193 10179 10181
subst 10163 10164 216 10166 10182
refl 10107
law 10184
subst 10162 193 216 10183 10185
subst 10111 10159 10112 10161 10186
subst 10111 10112 7 10158 10187
subst 10111 7 17 1475 10188
mp 10108 10109 10189
intro 10190
mp 622 10106 10191
mp 10102 10192 1475
mp 6862 10098 10193
* 3099 5
s 9431
= 10195 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
* 2804 1
* 2803 2803
* 2803 10205
s 10206
= 10204 10207
imp 10208 89
all 10209
= 216 2803
imp 10211 89
all 10212
imp 10213 89
spec 546 579 1475
= 216 750
imp 10216 89
all 10217
imp 10218 89
imp 483 10219
imp 7039 10220
spec 490 168 1475
spec 10221 248 10222
mp 7035 10223 7070
mp 5559 10224 1475
mp 10214 10215 10225
* 745 259
s 10227
* 10228 5
s 9414
= 10229 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
* 743 17
* 743 3098
* 10238 10239
+ 10240 5
* 3099 10241
= 10242 10196
imp 10243 89
all 10244
imp 10245 89
* 241 5
* 241 2803
* 10247 10248
+ 10249 1
spec 10235 10250 1475
* 2804 10250
* 9460 10249
s 10253
= 10252 10254
spec 10244 10249 1475
= 10242 1
* 2804 10249
+ 10258 10204
* 3099 10240
+ 10260 10195
= 10261 1
+ 10258 10207
* 3098 3098
* 3098 10264
s 10265
+ 10260 10266
= 10267 1
* 696 10249
s 10269
+ 10258 10270
* 2844 10240
s 10272
+ 10260 10273
= 10274 1
+ 2804 696
* 10276 10249
s 10277
+ 3099 2844
* 10279 10240
s 10280
* 1 10240
s 10282
= 10281 10283
= 1 9430
= 9430 1
+ 241 168
* 10287 374
s 10288
+ 743 241
* 10290 379
s 10291
= 10292 1
+ 2803 696
s 10294
= 1 10279
+ 3099 1
+ 3098 1
s 10298
= 10297 10299
spec 11 2803 1475
spec 10300 696 10301
refl 10276
law 10303
subst 10296 10276 10295 10302 10304
= 10292 193
* 10290 1
+ 753 427
= 10307 10308
+ 745 5
* 10310 1
+ 6281 59
= 10311 10312
all 10313
spec 80 241 1475
spec 10314 168 10315
spec 10309 374 10316
refl 10289
law 10318
subst 10306 10288 10294 10317 10319
subst 10293 10295 10276 10305 10320
* 1 379
s 10322
= 9430 10323
+ 241 17
s 10325
= 1 10290
addS 241 17
law 10328
refl 10287
law 10330
subst 10327 10287 10326 10329 10331
= 745 193
+ 743 112
= 1 10334
refl 10325
law 10336
subst 10335 10325 127 1475 10337
refl 743
law 10339
subst 10333 127 10325 10338 10340
subst 7701 10326 10287 10332 10341
refl 9460
law 10343
subst 10324 743 10287 10342 10344
subst 10286 10289 10276 10321 10345
subst 10285 9460 10276 10346 10344
refl 10278
law 10348
subst 10284 10276 9460 10347 10349
+ 10258 10269
s 10351
+ 10260 10272
s 10353
= 10354 193
= 1 10280
* 10279 1
* 3099 1
* 2844 1
+ 10358 10359
= 10357 10360
+ 10228 5
* 10362 1
* 10228 1
+ 10364 59
= 10363 10365
all 10366
spec 80 2804 1475
spec 10367 696 10368
spec 10361 10249 10369
refl 10277
law 10371
subst 10356 10277 10351 10370 10372
refl 10352
law 10374
subst 10355 10351 10277 10373 10375
addS 10258 10269
law 10377
subst 10275 10352 10278 10376 10378
subst 10275 10278 10254 10350 10379
+ 10260 193
= 10267 10381
= 1 10272
= 10272 1
* 168 10247
* 374 10248
* 10385 10386
* 379 10239
* 1 10388
= 10389 10265
* 241 10238
= 1 10391
= 10391 1
* 168 5
* 241 10394
* 241 17
* 743 10396
= 10397 753
refl 10395
law 10399
subst 10398 10394 374 1475 10400
+ 9892 8163
+ 8187 10402
+ 5 10403
= 1 10397
= 10397 1
+ 5 8187
* 8332 10407
* 7670 8170
= 10409 1
+ 10407 10402
+ 8170 1
+ 17 9584
= 10412 10413
spec 7428 8187 7429
spec 10414 10402 10415
* 51 10407
* 112 10407
+ 10417 10418
* 51 8170
* 127 8170
+ 10420 10421
= 10422 1
+ 10407 10418
+ 8170 10421
= 10425 10412
= 10421 1
+ 8163 9892
+ 1 8188
= 9552 10429
spec 15 8163 1475
spec 10430 9892 10431
* 112 8187
+ 148 10433
* 127 8165
+ 146 10435
= 10436 1
+ 8163 10433
+ 8188 10435
= 10439 9552
= 10435 1
* 5 548
* 17 8158
= 10443 70
refl 10442
law 10445
subst 10444 548 8165 8586 10446
* 8163 17
* 8188 1
* 17 8034
= 10449 10450
spec 9620 112 9621
spec 10451 17 10452
* 148 17
* 146 112
= 10455 8681
refl 10454
law 10457
subst 10456 148 8163 8922 10458
= 1 10455
* 146 1
* 127 70
= 10461 10462
spec 8897 5 8898
spec 10463 17 10464
subst 10460 10454 10433 10465 10458
subst 10441 10454 10448 10459 10466
subst 10441 10448 10442 10453 10467
subst 10441 10442 9892 10447 10468
refl 10438
law 10470
subst 10440 10433 9892 10469 10471
+ 1 10435
= 10436 10473
refl 10434
law 10475
subst 10474 148 8163 8922 10476
subst 10437 10438 10428 10472 10477
* 127 25
+ 146 8034
= 10479 10480
* 248 8
+ 8036 7686
= 10482 10483
all 10484
spec 74 112 1475
spec 10485 5 10486
spec 10481 8187 10487
subst 10427 10434 10428 10478 10488
subst 10427 10428 10402 10432 10489
refl 10424
law 10491
subst 10426 10418 10402 10490 10492
+ 1 10421
= 10422 10494
= 10420 1
* 51 8187
+ 222 10497
+ 2777 8968
= 10499 1
+ 5 10497
+ 17 8968
= 10502 25
spec 56 8187 1475
refl 10501
law 10505
subst 10503 10497 8187 10504 10506
+ 1 8968
= 10499 10508
refl 10498
law 10510
subst 10509 222 5 8982 10511
subst 10500 10501 10407 10507 10512
spec 8989 8187 8995
subst 10496 10498 10407 10513 10514
refl 10419
law 10516
subst 10495 10417 10407 10515 10517
subst 10423 10424 10411 10493 10518
spec 9090 10407 9091
subst 10410 10419 10411 10519 10520
subst 10410 10411 10404 10416 10521
* 8332 10394
* 7670 10396
= 10524 9088
= 10396 1
* 10116 5
* 8332 17
= 10528 1
+ 222 69
+ 2777 548
= 10531 1
+ 5 69
+ 17 548
= 10534 25
refl 10533
law 10536
subst 10535 69 8187 9793 10537
= 10531 9917
refl 10530
law 10540
subst 10539 222 5 8982 10541
subst 10532 10533 10407 10538 10542
= 9069 9072
spec 7693 17 7694
spec 10544 5 10545
subst 10529 10530 10407 10543 10546
= 10396 9520
= 241 1
spec 5135 51 5136
= 1 8540
= 8540 1
= 8545 193
add0 17
law 10554
refl 10140
law 10556
subst 10553 10139 17 10555 10557
addS 17 0
law 10559
subst 10552 10140 168 10558 10560
refl 10134
law 10562
subst 10551 10134 168 10561 10563
subst 10549 10134 10116 10550 10564
refl 10394
law 10566
subst 10548 168 10116 10565 10567
subst 10526 10527 10407 10547 10568
refl 10523
law 10570
subst 10525 10394 10407 10569 10571
* 1 10396
= 10397 10573
subst 10574 241 8332 8558 10400
subst 10406 10523 10408 10572 10575
subst 10406 10408 10404 10522 10576
subst 10405 10395 10404 10577 10400
+ 5 8163
* 10116 10579
+ 17 8188
* 8332 10581
= 10582 1
+ 8187 9892
+ 10579 10584
+ 8165 9991
+ 10581 10586
= 10587 1
+ 8163 10584
+ 5 10589
+ 8188 10586
+ 17 10591
= 10592 25
= 10591 1
+ 8187 10428
+ 8188 9991
+ 8165 10596
= 10597 9584
refl 10595
law 10599
subst 10598 10428 10402 10432 10600
+ 8188 9584
+ 8165 9552
= 10602 10603
+ 8303 8
+ 8303 1
+ 5 10606
= 10605 10607
all 10608
spec 34 8163 1475
spec 10609 8187 10610
spec 10604 9892 10611
subst 10594 10595 10403 10601 10612
refl 10590
law 10614
subst 10593 10589 10403 10613 10615
+ 10581 1
+ 17 9552
= 10617 10618
spec 7428 8163 7429
spec 10619 10584 10620
subst 10588 10590 10404 10616 10621
* 51 10579
* 17 10579
+ 10623 10624
* 51 10581
* 112 10581
+ 10626 10627
= 10628 1
+ 10579 10624
+ 10581 10627
= 10631 10617
= 10627 1
+ 69 10027
* 112 8188
+ 548 10635
= 10636 1
+ 8187 10027
+ 8165 10635
= 10639 9584
= 10635 1
* 8187 112
spec 9658 112 9659
* 548 127
= 10644 8026
refl 10037
law 10646
subst 10645 69 8187 9793 10647
= 1 10644
spec 9935 112 9936
subst 10649 10037 10027 10650 10647
subst 10641 10037 10642 10648 10651
subst 10641 10642 9892 10643 10652
refl 10638
law 10654
subst 10640 10027 9892 10653 10655
+ 1 10635
= 10636 10657
refl 10634
law 10659
subst 10658 69 8187 9793 10660
subst 10637 10638 10584 10656 10661
* 112 25
+ 548 492
= 10663 10664
spec 8391 5 8392
spec 10665 8163 10666
subst 10633 10634 10584 10662 10667
refl 10630
law 10669
subst 10632 10624 10584 10668 10670
+ 1 10627
= 10628 10672
= 10626 1
+ 222 9695
* 51 8188
+ 2777 10676
= 10677 1
+ 5 9695
+ 17 10676
= 10680 25
spec 56 8163 1475
refl 10679
law 10683
subst 10681 9695 8163 10682 10684
+ 1 10676
= 10677 10686
refl 10675
law 10688
subst 10687 222 5 8982 10689
subst 10678 10679 10579 10685 10690
spec 8989 8163 8995
subst 10674 10675 10579 10691 10692
refl 10625
law 10694
subst 10673 10623 10579 10693 10695
subst 10629 10630 10585 10671 10696
spec 10544 10579 10545
subst 10583 10625 10585 10697 10698
subst 10583 10585 10404 10622 10699
* 10116 10247
* 8332 10238
= 10702 9069
= 10238 1
* 8332 5
* 7670 17
= 10706 1
+ 222 148
+ 2777 146
= 10709 1
+ 5 148
+ 17 146
= 10712 25
refl 10711
law 10714
subst 10713 148 8163 8922 10715
+ 1 146
= 10709 10717
refl 10708
law 10719
subst 10718 222 5 8982 10720
subst 10710 10711 10579 10716 10721
spec 9090 5 9091
subst 10707 10708 10579 10722 10723
= 10238 9520
refl 10247
law 10726
subst 10725 241 8332 8558 10727
subst 10704 10705 10579 10724 10728
refl 10701
law 10730
subst 10703 10247 10579 10729 10731
* 1 10238
= 10391 10733
refl 10385
law 10735
subst 10734 168 10116 10565 10736
subst 10393 10701 10580 10732 10737
subst 10393 10580 10404 10700 10738
subst 10393 10404 10395 10578 10739
subst 10393 10395 2803 10401 10740
subst 10392 10385 2803 10741 10736
* 3098 1
= 10743 10265
= 1 10388
= 10388 1
* 374 241
* 10747 2803
* 379 743
* 10749 3098
* 1 3098
= 10750 10751
* 379 1
= 10753 10322
spec 66 374 1475
spec 10754 241 10755
refl 10748
law 10757
subst 10752 10747 2803 10756 10758
= 1 10750
* 10749 1
* 379 753
= 10761 10762
* 259 5
* 10764 1
* 259 59
= 10765 10766
all 10767
spec 86 374 1475
spec 10768 241 10769
spec 10763 2803 10770
subst 10760 10748 10386 10771 10758
subst 10746 10748 10205 10759 10772
refl 10386
law 10774
subst 10745 10386 10205 10773 10775
refl 10206
law 10777
subst 10744 10205 10386 10776 10778
subst 10390 2803 10385 10742 10779
* 10238 1
* 2844 10781
* 10391 10753
= 10782 10783
* 7144 59
* 259 1
* 750 10786
= 10785 10787
all 10788
* 6277 59
* 897 70
= 10790 10791
all 10792
all 10793
spec 554 168 1475
spec 10794 374 10795
spec 10789 10247 10796
spec 10784 10248 10797
subst 10384 10387 10206 10780 10798
refl 10269
law 10800
subst 10383 10269 10206 10799 10801
refl 10263
law 10803
subst 10382 10206 10269 10802 10804
subst 10268 10271 10254 10380 10805
+ 10260 1
= 10261 10807
refl 10259
law 10809
subst 10808 10204 10207 1475 10810
subst 10262 10263 10254 10806 10811
+ 10240 1
* 3099 10813
+ 10260 10358
= 10814 10815
* 10228 8
+ 10229 10364
= 10817 10818
all 10819
spec 74 2804 1475
spec 10820 10249 10821
spec 10816 1 10822
subst 10257 10259 10254 10812 10823
mp 10255 10256 10824
intro 10825
mp 10246 10251 10826
intro 10827
mp 10237 1475 10828
intro 10829
gen 10830
mp 10210 10226 10831
intro 10832
dne 10833
mp 10203 1475 10834
intro 10835
gen 10836
mp 10095 10194 10837
intro 10838
dne 10839
mp 10092 1475 10840
intro 10841
gen 10842
mp 577 1475 10843
intro 10844
dne 10845
intro 10846
intro 10847
intro 10848
intro 10849
gen 10850
gen 10851
gen 10852
gen 10853
mp 600 10082 10854
intro 10855
* 8158 69
= 10857 1
* 112 83
* 112 69
* 127 10860
= 10861 1
* 112 8493
* 146 148
= 1 10864
spec 10463 70 10464
refl 550
law 10867
subst 10865 550 10863 10866 10868
= 10861 8034
= 10860 1
* 17 148
= 1 10872
= 10872 1
= 10872 70
refl 8493
law 10876
subst 10875 70 9520 9644 10877
subst 10874 10025 9888 10046 10878
subst 10873 8493 9888 10879 10877
* 17 64
= 10433 1
* 1 69
= 10442 59
refl 10883
law 10885
subst 10884 69 8187 9793 10886
* 9520 5
spec 9636 5 9637
* 70 5
= 10454 9520
refl 10890
law 10892
subst 10891 70 9520 9644 10893
= 1 10454
spec 9619 5 9649
subst 10895 10890 10881 10896 10893
subst 10882 10890 10888 10894 10897
subst 10882 10888 10883 10889 10898
subst 10882 10883 9888 10887 10899
= 10860 492
refl 83
law 10902
subst 10901 59 64 9612 10903
subst 10871 10881 9888 10900 10904
subst 10871 9888 8493 10880 10905
refl 10859
law 10907
subst 10870 83 8493 10906 10908
subst 10862 10863 550 10869 10909
spec 8896 59 8899
subst 10858 10859 550 10910 10911
gen 10912
gen 10913
gen 10914
gen 10915
mp 555 10856 10916
intro 10917
spec 537 1 1475
mp 483 10919 1475
* 168 1
* 17 9517
s 10922
= 10921 10923
imp 10924 89
all 10925
imp 10926 89
s 59
* 6 10928
= 10929 541
spec 10925 10928 1475
s 64
* 193 10932
* 1 1
* 1 10934
s 10935
= 10933 10936
subst 5832 5 193 1475 5834
s 6
* 6 5
s 10940
* 10939 10941
= 10942 1
+ 10934 10935
+ 10934 10944
+ 10934 10945
+ 1 10946
+ 1 10947
+ 1 10948
+ 51 10949
+ 51 10950
* 193 193
* 193 10952
s 10953
* 6 6
* 6 10955
s 10956
= 1 10957
= 10957 1
+ 10950 51
+ 539 540
+ 539 10961
+ 539 10962
+ 5 10963
+ 5 10964
+ 5 10965
+ 51 10966
+ 10967 51
= 10968 1
+ 10949 51
+ 51 10970
+ 10966 51
+ 51 10972
= 10973 216
= 10972 1
+ 51 10948
+ 1 10976
spec 9025 10948 9027
+ 10948 51
+ 1 10979
+ 10965 51
+ 5 10981
= 10982 8
= 10981 1
+ 51 10947
+ 1 10985
spec 9025 10947 9027
+ 10947 51
+ 1 10988
+ 10964 51
+ 5 10990
= 10991 8
= 10990 1
+ 51 10946
+ 1 10994
spec 9025 10946 9027
+ 10946 51
+ 1 10997
+ 10963 51
+ 5 10999
= 11000 8
= 10999 1
+ 51 10945
+ 10934 11003
+ 539 216
+ 539 1
+ 51 11006
= 11005 11007
+ 9517 8
+ 9517 1
+ 5 11010
= 11009 11011
all 11012
spec 34 10934 1475
spec 11013 51 11014
spec 11008 10945 11015
+ 10945 51
+ 10934 11017
+ 10962 51
+ 539 11019
= 11020 11006
= 11019 1
+ 51 10944
+ 10934 11023
spec 11008 10944 11015
+ 10944 51
+ 10934 11026
+ 10961 51
+ 539 11028
= 11029 11006
= 11028 1
+ 51 10935
+ 10934 11032
spec 11008 10935 11015
+ 10935 51
+ 10934 11035
+ 540 51
+ 539 11037
= 11038 11006
+ 540 1
+ 1 540
= 11040 11041
spec 15 10935 1475
spec 11042 51 11043
refl 11036
law 11045
subst 11039 11035 11032 11044 11046
+ 10961 1
+ 539 11040
= 11048 11049
+ 9517 5
+ 11051 1
= 11052 11009
all 11053
spec 23 10934 1475
spec 11054 10935 11055
spec 11050 51 11056
subst 11031 11036 11033 11047 11057
subst 11031 11033 11023 11034 11058
refl 11027
law 11060
subst 11030 11026 11023 11059 11061
+ 10962 1
+ 539 11048
= 11063 11064
spec 11054 10944 11055
spec 11065 51 11066
subst 11022 11027 11024 11062 11067
subst 11022 11024 11003 11025 11068
refl 11018
law 11070
subst 11021 11017 11003 11069 11071
+ 10963 1
+ 539 11063
= 11073 11074
spec 11054 10945 11055
spec 11075 51 11076
subst 11002 11018 11004 11072 11077
subst 11002 11004 10994 11016 11078
refl 10998
law 11080
subst 11001 10997 10994 11079 11081
+ 10964 1
+ 5 11073
= 11083 11084
spec 22 10946 7471
spec 11085 51 11086
subst 10993 10998 10995 11082 11087
subst 10993 10995 10985 10996 11088
refl 10989
law 11090
subst 10992 10988 10985 11089 11091
+ 10965 1
+ 5 11083
= 11093 11094
spec 22 10947 7471
spec 11095 51 11096
subst 10984 10989 10986 11092 11097
subst 10984 10986 10976 10987 11098
refl 10980
law 11100
subst 10983 10979 10976 11099 11101
+ 10966 1
+ 5 11093
= 11103 11104
spec 22 10948 7471
spec 11105 51 11106
subst 10975 10980 10977 11102 11107
subst 10975 10977 10950 10978 11108
refl 10971
law 11110
subst 10974 10970 10950 11109 11111
+ 10967 1
+ 51 11103
= 11113 11114
spec 9567 10949 9568
spec 11115 51 11116
subst 10969 10971 10951 11112 11117
s 10950
= 1 10968
+ 10950 0
s 11121
+ 10967 0
s 11123
= 11124 193
add0 10950
law 11126
refl 11122
law 11128
subst 11125 11121 10950 11127 11129
addS 10950 0
law 11131
subst 10969 11122 11119 11130 11132
refl 10960
law 11134
subst 11120 10960 11119 11133 11135
= 10957 193
= 10956 1
+ 1 10934
+ 1 11139
+ 51 11140
* 216 11141
+ 5 539
+ 5 11143
+ 51 11144
* 7689 11145
= 11146 1
+ 1 10945
+ 11141 11148
+ 5 10962
+ 11145 11150
= 11151 1
+ 11140 11148
+ 51 11153
+ 11144 11150
+ 51 11155
= 11156 216
= 11155 1
+ 11139 11148
+ 1 11159
+ 11143 11150
+ 5 11161
= 11162 8
= 11161 1
+ 10934 11148
+ 1 11165
+ 539 11150
+ 5 11167
= 11168 8
+ 539 8
+ 5 11006
= 11170 11171
spec 11013 1 11014
spec 11172 10945 11173
refl 11166
law 11175
subst 11169 11165 10947 11174 11176
+ 11143 1
= 11178 11171
spec 22 10934 7471
spec 11179 11148 11180
subst 11164 11166 10948 11177 11181
refl 11160
law 11183
subst 11163 11159 10948 11182 11184
+ 11144 1
+ 5 11178
= 11186 11187
spec 22 11139 7471
spec 11188 11148 11189
subst 11158 11160 10949 11185 11190
refl 11154
law 11192
subst 11157 11153 10949 11191 11193
+ 11145 1
+ 51 11186
= 11195 11196
spec 9567 11140 9568
spec 11197 11148 11198
subst 11152 11154 10950 11194 11199
* 51 11141
* 1 11141
+ 11201 11202
* 51 11145
* 5 11145
+ 11204 11205
= 11206 1
+ 11141 11202
+ 11145 11205
= 11209 11195
= 11205 1
* 1 11140
+ 52 11212
* 5 11144
+ 7521 11214
= 11215 1
+ 1 11212
+ 5 11214
= 11218 8
= 11214 1
* 1 11139
+ 10934 11221
* 5 11143
+ 539 11223
= 11224 11006
* 5 8
+ 539 59
= 11226 11227
spec 73 1 7575
spec 11228 10934 11229
refl 11222
law 11231
subst 11225 11221 10944 11230 11232
spec 11228 11139 11229
subst 11220 11222 10945 11233 11234
refl 11217
law 11236
subst 11219 11212 10945 11235 11237
+ 1 11214
= 11215 11239
refl 11213
law 11241
subst 11240 52 1 7583 11242
subst 11216 11217 11148 11238 11243
spec 7590 11140 7591
subst 11211 11213 11148 11244 11245
refl 11208
law 11247
subst 11210 11202 11148 11246 11248
+ 1 11205
= 11206 11250
= 11204 1
* 51 11140
+ 9692 11253
* 51 11144
+ 9692 11255
= 11256 1
+ 51 11253
+ 51 11255
= 11259 216
= 11255 1
* 51 11139
+ 55 11262
* 51 11143
+ 222 11264
= 11265 1
+ 1 11262
+ 5 11264
= 11268 8
= 11264 1
* 51 10934
+ 55 11271
* 51 539
+ 222 11273
= 11274 1
+ 1 11271
+ 5 11273
= 11277 8
spec 56 10934 1475
refl 11276
law 11280
subst 11278 11271 10934 11279 11281
+ 1 11273
= 11274 11283
refl 11272
law 11285
subst 11284 55 1 8093 11286
subst 11275 11276 11139 11282 11287
spec 8993 1 8994
spec 8992 10934 11289
subst 11270 11272 11139 11288 11290
refl 11267
law 11292
subst 11269 11262 11139 11291 11293
+ 1 11264
= 11265 11295
refl 11263
law 11297
subst 11296 55 1 8093 11298
subst 11266 11267 11140 11294 11299
spec 8992 11139 11289
subst 11261 11263 11140 11300 11301
refl 11258
law 11303
subst 11260 11253 11140 11302 11304
+ 1 11255
= 11256 11306
refl 11254
law 11308
subst 11307 9692 51 9707 11309
subst 11257 11258 11141 11305 11310
spec 9714 11140 9715
subst 11252 11254 11141 11311 11312
refl 11203
law 11314
subst 11251 11201 11141 11313 11315
subst 11207 11208 11149 11249 11316
spec 7693 1 7694
spec 7692 11141 11318
subst 11147 11203 11149 11317 11319
subst 11147 11149 10950 11200 11320
* 216 10952
* 7689 10955
= 11323 7690
= 10955 1
* 216 216
* 7689 7689
= 11327 1
+ 216 11139
spec 9566 11139 10160
* 1 216
+ 9712 11331
* 51 7689
* 5 7689
+ 11333 11334
= 11335 1
+ 216 11331
+ 7689 11334
= 11338 9565
= 11334 1
+ 52 10934
+ 7521 539
+ 1 539
= 11342 11343
refl 11341
law 11345
subst 11344 52 1 7583 11346
spec 7590 1 7591
subst 11340 11341 11139 11347 11348
refl 11337
law 11350
subst 11339 11331 11139 11349 11351
+ 1 11334
= 11335 11353
= 11333 1
+ 9692 222
= 11356 1
+ 51 55
+ 51 222
= 11359 216
refl 11358
law 11361
subst 11360 55 1 8093 11362
+ 1 222
= 11356 11364
refl 9713
law 11366
subst 11365 9692 51 9707 11367
subst 11357 11358 216 11363 11368
spec 9714 1 9715
subst 11355 9713 216 11369 11370
refl 11332
law 11372
subst 11354 9712 216 11371 11373
subst 11336 11337 11329 11352 11374
spec 7692 216 11318
subst 11328 11332 11329 11375 11376
subst 11328 11329 11141 11330 11377
* 216 193
* 7689 6
= 11380 7690
refl 11379
law 11382
subst 11381 193 216 10183 11383
* 1 6
= 10955 11385
refl 10952
law 11387
subst 11386 193 216 10183 11388
subst 11325 11379 11326 11384 11389
subst 11325 11326 11141 11378 11390
refl 11322
law 11392
subst 11324 10952 11141 11391 11393
* 1 10955
= 10956 11395
refl 10953
law 11397
subst 11396 193 216 10183 11398
subst 11138 11322 11142 11394 11399
subst 11138 11142 10950 11321 11400
refl 10954
law 11402
subst 11137 10953 10950 11401 11403
subst 10959 11119 10960 11136 11404
subst 10959 10960 10951 11118 11405
subst 10958 10954 10951 11406 11403
+ 51 216
+ 51 11139
* 11408 11409
+ 51 7689
+ 51 11143
* 11411 11412
= 11413 1
+ 1 11148
+ 51 11415
+ 11409 11416
+ 5 11150
+ 51 11418
+ 11412 11419
= 11420 1
+ 11139 11416
+ 51 11422
+ 11143 11419
+ 51 11424
= 11425 216
= 11424 1
+ 10934 11416
+ 1 11428
+ 539 11419
+ 5 11430
= 11431 8
= 11430 1
+ 10934 11415
+ 51 11434
+ 539 11418
+ 51 11436
= 11437 216
= 11436 1
spec 11172 11148 11173
subst 11439 11166 10948 11177 11440
refl 11435
law 11442
subst 11438 11434 10948 11441 11443
spec 11008 11415 11015
subst 11433 11435 10976 11444 11445
refl 11429
law 11447
subst 11432 11428 10976 11446 11448
spec 11179 11416 11180
subst 11427 11429 10977 11449 11450
subst 11427 10977 10950 10978 11451
refl 11423
law 11453
subst 11426 11422 10950 11452 11454
+ 11412 1
+ 51 11178
= 11456 11457
spec 9567 11139 9568
spec 11458 11416 11459
subst 11421 11423 10951 11455 11460
* 51 11409
* 216 11409
+ 11462 11463
* 51 11412
* 7689 11412
+ 11465 11466
= 11467 1
+ 11409 11463
+ 11412 11466
= 11470 11456
= 11466 1
+ 1 10944
+ 11409 11473
+ 5 10961
+ 11412 11475
= 11476 1
+ 11139 11473
+ 51 11478
+ 11143 11475
+ 51 11480
= 11481 216
= 11480 1
+ 10934 11473
+ 1 11484
+ 539 11475
+ 5 11486
= 11487 8
spec 11172 10944 11173
refl 11485
law 11490
subst 11488 11484 11148 11489 11491
spec 11179 11473 11180
subst 11483 11485 11415 11492 11493
refl 11479
law 11495
subst 11482 11478 11415 11494 11496
spec 11458 11473 11459
subst 11477 11479 11416 11497 11498
* 1 11409
+ 11462 11500
* 5 11412
+ 11465 11502
= 11503 1
+ 11409 11500
+ 11412 11502
= 11506 11456
= 11502 1
+ 52 11221
+ 7521 11223
= 11510 1
+ 1 11221
+ 5 11223
= 11513 8
refl 11512
law 11515
subst 11514 11221 10944 11230 11516
+ 1 11223
= 11510 11518
refl 11509
law 11520
subst 11519 52 1 7583 11521
subst 11511 11512 11473 11517 11522
spec 7590 11139 7591
subst 11508 11509 11473 11523 11524
refl 11505
law 11526
subst 11507 11500 11473 11525 11527
+ 1 11502
= 11503 11529
= 11465 1
+ 9692 11262
+ 9692 11264
= 11533 1
+ 51 11262
+ 51 11264
= 11536 216
refl 11535
law 11538
subst 11537 11262 11139 11291 11539
= 11533 11295
refl 11532
law 11542
subst 11541 9692 51 9707 11543
subst 11534 11535 11409 11540 11544
spec 9714 11139 9715
subst 11531 11532 11409 11545 11546
refl 11501
law 11548
subst 11530 11462 11409 11547 11549
subst 11504 11505 11474 11528 11550
spec 7692 11409 11318
subst 11472 11501 11474 11551 11552
subst 11472 11474 11416 11499 11553
refl 11469
law 11555
subst 11471 11463 11416 11554 11556
+ 1 11466
= 11467 11558
refl 11464
law 11560
subst 11559 11462 11409 11547 11561
subst 11468 11469 11417 11557 11562
* 11411 1
+ 55 7690
= 11564 11565
spec 7693 216 7694
spec 11566 11409 11567
subst 11414 11464 11417 11563 11568
subst 11414 11417 10951 11461 11569
* 193 1
s 11571
* 11408 11572
* 11411 10941
= 11574 11564
= 10941 1
+ 11139 51
+ 11143 51
= 11578 1
+ 51 10934
+ 1 11580
spec 9025 10934 9027
+ 10934 51
+ 1 11583
+ 539 51
+ 5 11585
= 11586 8
= 11006 11343
spec 15 10934 1475
spec 11588 51 11589
refl 11584
law 11591
subst 11587 11583 11580 11590 11592
spec 11179 51 11180
subst 11579 11584 11581 11593 11594
subst 11579 11581 11409 11582 11595
s 11139
= 1 11578
+ 11139 0
s 11599
+ 11143 0
s 11601
= 11602 193
add0 11139
law 11604
refl 11600
law 11606
subst 11603 11599 11139 11605 11607
addS 11139 0
law 11609
subst 11579 11600 11597 11608 11610
refl 11577
law 11612
subst 11598 11577 11597 11611 11613
= 10941 193
= 10940 1
* 216 1
* 7689 5
= 11618 1
+ 55 10934
+ 222 539
= 11621 11343
refl 11620
law 11623
subst 11622 55 1 8093 11624
spec 7692 1 11318
subst 11619 11620 11139 11625 11626
= 10940 64
refl 11571
law 11629
subst 11628 193 216 10183 11630
subst 11616 11617 11139 11627 11631
refl 11572
law 11633
subst 11615 11571 11139 11632 11634
subst 11576 11597 11577 11614 11635
subst 11576 11577 11409 11596 11636
refl 11573
law 11638
subst 11575 11572 11409 11637 11639
* 1 10941
= 10942 11641
s 193
= 10939 1
+ 216 51
+ 7689 51
= 11646 1
+ 51 10164
+ 51 10132
= 11649 216
refl 11648
law 11651
subst 11650 10164 216 10166 11652
spec 9566 51 10160
subst 11647 11648 11408 11653 11654
s 216
= 1 11646
+ 216 0
s 11658
+ 7689 0
s 11660
= 11661 193
add0 216
law 11663
refl 11659
law 11665
subst 11662 11658 216 11664 11666
addS 216 0
law 11668
subst 11647 11659 11656 11667 11669
refl 11645
law 11671
subst 11657 11645 11656 11670 11672
= 10939 193
refl 11643
law 11675
subst 11674 193 216 10183 11676
subst 11644 11656 11645 11673 11677
subst 11644 11645 11408 11655 11678
* 11643 11572
refl 11680
law 11681
subst 11642 11643 11408 11679 11682
subst 10943 11573 11410 11640 11683
subst 10943 11410 10951 11570 11684
subst 10943 10951 10954 11407 11685
subst 10937 193 5 10938 11686
mp 10930 10931 11687
intro 11688
mp 10927 1475 11689
intro 11690
gen 11691
mp 196 10920 11692
intro 11693
dne 11694
intro 11695
gen 11696
mp 547 10918 11697
intro 11698
spec 198 1 1475
= 0 1
imp 11701 89
imp 483 11702
spec 189 0 1475
spec 11703 1 11704
mp 483 11705 1475
subst 3322 1 0 1475 3324
mp 11701 11706 11707
intro 11708
mp 192 11700 11709
intro 11710
gen 11711
mp 538 11699 11712
intro 11713
= 8 241
imp 11715 89
all 11716
imp 11717 89
imp 11718 522
imp 483 11719
all 11720
imp 11721 526
imp 11722 89
imp 11723 89
imp 483 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 534 11729
all 11730
= 8 0
imp 11732 89
all 11733
imp 11734 89
imp 11735 522
imp 483 11736
all 11737
imp 11738 200
imp 11739 89
imp 11740 89
imp 483 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
ind 534
= 59 168
imp 11748 89
all 11749
imp 11750 89
imp 11735 11751
imp 483 11752
all 11753
imp 102 89
imp 11754 11755
imp 11756 89
imp 11757 89
imp 220 11758
imp 11759 89
spec 11744 193 1475
mp 220 1475 10097
= 216 0
imp 11763 89
all 11764
imp 11765 89
spec 181 0 1475
imp 108 483
imp 479 11768
all 11769
spec 125 51 1475
spec 11770 1 11771
spec 11769 0 11772
mp 483 11773 1475
mp 11735 11774 1475
mp 11766 11767 11775
intro 11776
dne 11777
intro 11778
intro 11779
gen 11780
mp 11754 1475 11781
mp 102 11782 6075
intro 11783
mp 11757 11762 11784
intro 11785
mp 11760 11761 11786
intro 11787
mp 11746 11747 11788
= 8 743
imp 11790 89
all 11791
imp 11792 89
imp 11793 522
imp 483 11794
all 11795
imp 817 89
imp 11796 11797
imp 11798 89
imp 11799 89
imp 483 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
* 5 168
= 216 11806
imp 11807 89
all 11808
imp 11809 89
* 17 241
= 59 11811
imp 11812 89
all 11813
imp 11814 89
imp 11718 11815
imp 483 11816
all 11817
= 113 11806
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11818 11823
imp 11824 89
imp 11825 89
imp 11810 11826
imp 11827 89
spec 11803 11385 1475
= 216 168
imp 11830 89
all 11831
imp 11832 89
spec 490 1 1475
spec 489 6 11834
mp 483 11835 1475
spec 220 5 1475
mp 11833 11836 11837
mp 11810 1475 11838
= 1 168
imp 11840 89
= 70 112
imp 11842 89
all 11843
imp 11844 89
= 70 148
imp 11846 89
all 11847
imp 11848 89
imp 11845 11849
spec 503 1 1475
spec 502 5 11851
spec 11850 168 11852
imp 563 615
imp 483 11854
spec 11855 1 1475
mp 483 11856 1475
spec 505 17 3274
spec 209 168 3272
mp 11718 11859 1475
mp 11841 11860 1475
mp 426 11858 11861
mp 518 11857 11862
mp 522 11853 11863
mp 11815 1475 11864
intro 11865
= 64 11806
spec 11813 5 1475
= 9520 11811
subst 3322 1 168 1475 3324
* 1 241
= 427 11871
spec 66 168 1475
spec 11872 5 11873
subst 11869 168 1 11870 11874
mp 11867 11868 11875
intro 11876
mp 11815 1475 11877
intro 11878
mp 11841 11866 11879
intro 11880
dne 11881
intro 11882
intro 11883
gen 11884
mp 11818 1475 11885
= 8 11806
imp 11887 89
all 11888
imp 11889 89
spec 5127 1 5128
spec 6980 11385 11891
mp 121 11892 1475
spec 513 1 1475
spec 512 6 11894
mp 11833 11895 11837
mp 11890 11893 11896
mp 11822 11886 11897
intro 11898
mp 11825 11839 11899
intro 11900
mp 11828 11829 11901
intro 11902
intro 11903
mp 121 1475 1475
intro 11905
intro 11906
mp 527 1475 11907
intro 11908
dne 11909
mp 121 11904 11910
intro 11911
mp 525 1475 1475
intro 11913
intro 11914
mp 527 1475 11915
intro 11916
dne 11917
mp 525 11912 11918
intro 11919
mp 528 1475 1475
intro 11921
intro 11922
mp 530 1475 11923
intro 11924
dne 11925
mp 528 11920 11926
intro 11927
mp 530 1475 5326
intro 11929
dne 11930
mp 483 11928 11931
intro 11932
mp 531 11933 1475
mp 11805 1475 11934
intro 11935
gen 11936
mp 533 1475 11937
intro 11938
dne 11939
intro 11940
gen 11941
mp 11731 11789 11942
gen 11943
mp 536 11714 11944
intro 11945
+ 7524 1
= 11947 69
imp 11948 89
all 11949
imp 11950 89
= 25 7524
imp 11952 89
all 11953
imp 11954 89
= 113 8377
imp 11956 89
all 11957
imp 11958 89
+ 8377 1
= 11960 5
imp 11961 89
all 11962
imp 11963 89
imp 11964 121
imp 11959 11965
spec 6981 7521 6982
spec 11966 59 11967
= 5 7521
spec 6821 7521 6822
= 1 7524
refl 7521
law 11972
subst 11971 7521 5 7547 11973
mp 11969 11970 11974
mp 11955 11968 11975
= 11960 148
imp 11977 89
all 11978
imp 11979 89
imp 483 11980
imp 9216 11981
= 147 8388
imp 11983 89
all 11984
imp 11985 89
imp 108 11986
imp 7031 11987
all 11988
= 4839 112
imp 11990 89
all 11991
imp 11992 89
* 248 17
+ 11994 1
= 11995 148
imp 11996 89
all 11997
imp 11998 89
imp 108 11999
imp 11993 12000
all 12001
all 12002
spec 157 5 1475
spec 12003 5 12004
spec 11989 51 12005
spec 11982 1 12006
mp 5361 12007 5363
mp 483 12008 1475
mp 11951 11976 12009
intro 12010
gen 12011
gen 12012
mp 514 11946 12013
intro 12014
+ 10134 1
= 12016 10132
imp 12017 89
all 12018
imp 12019 89
= 8255 18
imp 12021 89
all 12022
imp 12023 89
imp 12024 6978
all 12025
spec 166 5 1475
spec 12026 1 12027
spec 164 51 12028
= 169 10132
imp 12030 89
all 12031
imp 12032 89
= 12016 168
imp 12034 89
all 12035
imp 12036 89
+ 8540 1
= 12038 241
imp 12039 89
all 12040
imp 12041 89
= 12038 5
imp 12043 89
all 12044
imp 12045 89
imp 5419 12046
imp 12042 12047
+ 7702 1
= 12049 17
imp 12050 89
all 12051
imp 12052 89
= 12049 5
imp 12054 89
all 12055
imp 12056 89
imp 108 12057
imp 12053 12058
all 12059
spec 125 10132 1475
spec 12060 6 12061
spec 12048 10164 12062
= 10132 6
imp 10136 12046
spec 110 10132 1475
spec 12065 6 12066
refl 6
law 12068
subst 11840 6 7689 10153 12069
subst 10136 7689 6 12070 10133
mp 12064 12067 12071
mp 12037 12063 12072
= 7 10132
imp 12074 89
all 12075
imp 12076 89
= 258 168
imp 12078 89
all 12079
imp 12080 89
imp 186 5419
imp 12081 12082
spec 5428 193 5429
spec 12083 10164 12084
mp 173 12085 1475
= 193 10164
imp 10163 186
spec 110 193 1475
spec 12088 10164 12089
subst 10167 10164 216 10166 10181
subst 10163 216 10164 12091 10183
mp 12087 12090 12092
mp 12077 12086 12093
mp 12033 12073 12094
mp 12020 12029 12095
intro 12096
gen 12097
gen 12098
mp 507 12015 12099
intro 12100
= 8034 548
imp 12102 89
all 12103
imp 12104 89
* 112 64
= 12106 69
spec 12103 64 1475
* 127 8187
= 12109 1
* 492 5
* 8388 17
= 12112 9520
refl 12111
law 12114
subst 12113 492 17 1475 12115
= 1 12112
spec 8897 1 8898
spec 8423 5 12118
subst 12117 12111 12106 12119 12115
subst 12110 12111 69 12116 12120
mp 12107 12108 12121
intro 12122
mp 12105 1475 12123
intro 12124
gen 12125
mp 495 1475 12126
intro 12127
dne 12128
intro 12129
gen 12130
gen 12131
gen 12132
mp 504 12101 12133
intro 12134
+ 9692 1
= 12136 69
imp 12137 89
all 12138
imp 12139 89
= 216 9692
imp 12141 89
all 12142
imp 12143 89
= 12136 5
imp 12145 89
all 12146
imp 12147 89
imp 12148 483
imp 12144 12149
spec 11770 9692 11771
spec 12150 59 12151
= 51 9692
= 51 1
imp 12154 483
spec 110 51 1475
spec 12155 9692 12156
= 1 9692
refl 9692
law 12159
subst 12158 9692 51 9707 12160
mp 12153 12157 12161
mp 12144 12152 12162
= 12136 148
imp 12164 89
all 12165
imp 12166 89
imp 483 12167
imp 677 12168
= 7050 8388
imp 12170 89
all 12171
imp 12172 89
imp 108 12173
imp 559 12174
all 12175
spec 7065 5 7066
spec 12176 51 12177
spec 12169 1 12178
mp 479 12179 1475
mp 483 12180 1475
mp 12140 12163 12181
intro 12182
intro 12183
gen 12184
gen 12185
mp 491 12135 12186
intro 12187
imp 455 89
all 12189
= 6093 17
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 798 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
* 193 5
spec 439 12201 1475
spec 12200 17 12202
imp 806 89
all 12204
imp 12205 89
spec 12204 1 1475
imp 6100 806
* 580 1
+ 12209 5
= 12210 374
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 2489 12215
imp 12216 89
imp 12217 2498
all 12218
= 448 379
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 446 12224
imp 12225 89
= 379 457
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 446 12231
imp 12232 89
imp 12226 12233
all 12234
all 12235
spec 468 112 1475
spec 12236 17 12237
spec 12219 5 12238
spec 12208 1 12239
mp 455 12240 1475
mp 464 12207 12241
intro 12242
mp 12206 1475 12243
intro 12244
gen 12245
mp 12190 12203 12246
intro 12247
dne 12248
gen 12249
gen 12250
gen 12251
mp 475 12188 12252
intro 12253
mp 454 1475 6216
intro 12255
dne 12256
mp 446 1475 12257
mp 452 1475 1475
intro 12259
intro 12260
mp 454 1475 12261
intro 12262
dne 12263
spec 252 1 1475
= 248 1
= 1 6229
subst 12267 448 127 1475 6240
subst 12266 448 457 6241 12268
mp 458 12265 12269
intro 12270
mp 254 1475 12271
intro 12272
gen 12273
mp 451 12264 12274
intro 12275
dne 12276
mp 461 12258 12277
intro 12278
intro 12279
gen 12280
gen 12281
gen 12282
gen 12283
mp 469 12254 12284
intro 12285
= 428 168
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 426 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 438 12296
all 12297
= 7 168
imp 12299 89
all 12300
imp 12301 89
+ 10921 5
= 12303 0
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
ind 438
+ 58 0
= 12315 0
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 220 12320
imp 12321 89
spec 12311 0 1475
* 193 0
+ 12324 0
= 12325 0
spec 12317 0 1475
* 6 0
+ 12328 0
= 12329 1
mul0 193
law 12331
add0 12324
law 12333
subst 12330 12324 0 12332 12334
mp 12326 12327 12335
intro 12336
mp 12319 11762 12337
intro 12338
mp 12322 12323 12339
intro 12340
mp 12313 12314 12341
+ 753 5
= 12343 241
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 9190 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
mp 432 1475 1475
intro 12354
intro 12355
mp 434 1475 12356
intro 12357
dne 12358
+ 6281 5
= 12360 743
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 1354 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
= 6 241
imp 12371 89
s 168
+ 12373 1
= 12374 743
imp 12375 89
all 12376
imp 12377 89
+ 753 168
= 12379 241
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12378 12384
imp 12385 89
spec 12368 6 1475
imp 10131 89
= 3155 5
imp 12389 89
all 12390
imp 12391 89
imp 12388 12392
imp 5419 12393
spec 210 6 1475
spec 12394 241 12395
mp 5369 12396 1475
mp 12372 12397 1475
mp 12378 1475 12398
+ 427 6
= 12400 168
spec 12381 1 1475
+ 750 168
= 12403 1
s 428
s 6263
= 12406 193
refl 12405
law 12408
subst 12407 428 17 1475 12409
addS 427 5
law 12411
subst 12404 12405 168 12410 12412
mp 12401 12402 12413
intro 12414
mp 12383 12399 12415
intro 12416
mp 12386 12387 12417
intro 12418
mp 12370 1475 12419
intro 12420
+ 753 0
= 12422 241
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 7039 12427
imp 12428 89
spec 12368 0 1475
spec 220 112 1475
mp 7039 1475 12431
* 241 193
+ 12433 0
= 12434 168
spec 12424 193 1475
+ 6710 0
= 12437 1
+ 427 241
= 6550 1
+ 64 1
+ 64 168
= 12441 12442
= 1 743
subst 11840 6 241 1475 12069
refl 241
law 12446
subst 12444 241 6 12445 12447
+ 58 6
refl 12449
law 12450
subst 12443 6 241 12448 12451
subst 12440 12400 168 12413 12452
mulS 241 1
law 12454
add0 12433
law 12456
subst 12438 12433 12439 12455 12457
subst 12438 12439 168 12453 12458
mp 12435 12436 12459
intro 12460
mp 12426 12432 12461
intro 12462
mp 12429 12430 12463
intro 12464
mp 12370 1475 12465
intro 12466
mp 12372 12421 12467
intro 12468
dne 12469
mp 12370 1475 12470
intro 12471
gen 12472
mp 431 12359 12473
intro 12474
dne 12475
intro 12476
mp 434 1475 6439
intro 12478
dne 12479
mp 426 12477 12480
mp 12353 1475 12481
intro 12482
gen 12483
mp 437 1475 12484
intro 12485
dne 12486
intro 12487
gen 12488
mp 12298 12342 12489
gen 12490
mp 440 12286 12491
intro 12492
= 0 229
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 227 12498
imp 12499 89
= 0 250
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 247 12505
imp 12506 89
+ 112 248
* 12508 12508
+ 12509 112
s 12510
* 12511 374
s 12512
= 7 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 5
= 379 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
= 0 312
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 310 12531
imp 12532 89
imp 12533 89
imp 12526 12534
imp 12535 89
imp 12536 89
imp 12507 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 240 12545
all 12546
imp 12547 89
imp 12500 12548
imp 12549 89
imp 12550 89
imp 12500 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
spec 417 0 1475
* 51 0
s 12558
= 216 12559
imp 12560 89
all 12561
imp 12562 89
* 1 12559
+ 12564 0
= 0 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12563 12570
imp 12571 89
* 241 0
s 12573
= 169 12574
imp 12575 89
all 12576
imp 12577 89
* 1 12574
+ 12579 17
= 0 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12578 12585
imp 12586 89
* 304 0
s 12588
= 303 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 18
= 0 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
imp 12602 89
imp 980 12603
imp 12604 89
imp 12605 89
imp 12587 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 240 12614
all 12615
imp 12616 89
imp 12572 12617
imp 12618 89
imp 12619 89
imp 12572 12620
imp 12621 89
spec 12554 0 1475
spec 220 12558 1475
mp 12563 1475 12624
* 0 12559
+ 12626 0
= 0 12627
spec 12567 0 1475
= 1 12627
= 12627 1
+ 0 0
add0 0
law 12633
= 12627 10169
= 12626 1
* 0 51
spec 49 51 1475
= 12626 48
= 12559 193
mul0 51
law 12641
refl 12559
law 12643
subst 12640 12558 0 12642 12644
refl 12626
law 12646
subst 12639 12559 51 12645 12647
subst 12636 12637 0 12638 12648
refl 12627
law 12650
subst 12635 12626 0 12649 12651
subst 12631 12632 0 12634 12652
subst 12630 12627 0 12653 12651
mp 12628 12629 12654
intro 12655
mp 12569 12625 12656
intro 12657
mp 12572 1475 12658
mp 12616 12659 9178
intro 12660
mp 12619 12659 12661
intro 12662
mp 12622 12623 12663
intro 12664
mp 12556 12557 12665
intro 12666
gen 12667
gen 12668
gen 12669
mp 422 12493 12670
intro 12671
* 284 927
s 12673
= 7 12674
imp 12675 89
all 12676
imp 12677 89
* 1 12674
+ 12679 5
= 285 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12678 12685
imp 12686 89
imp 12687 320
imp 12688 89
imp 12689 89
imp 257 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 1866 12698
all 12699
imp 12700 89
imp 1862 12701
imp 12702 89
imp 12703 89
imp 236 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 12534
imp 12713 89
imp 12714 89
imp 12507 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 240 12723
all 12724
imp 12725 89
imp 12500 12726
imp 12727 89
imp 12728 89
imp 12500 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
spec 368 0 1475
imp 1223 12603
imp 12736 89
imp 12737 89
imp 12587 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 240 12746
all 12747
imp 12748 89
imp 12572 12749
imp 12750 89
imp 12751 89
imp 12572 12752
imp 12753 89
spec 12732 0 1475
mp 12748 12659 9178
intro 12756
mp 12751 12659 12757
intro 12758
mp 12754 12755 12759
intro 12760
mp 12734 12735 12761
intro 12762
gen 12763
gen 12764
gen 12765
mp 373 12672 12766
intro 12767
imp 97 220
spec 175 0 1475
spec 12769 1 12770
mp 97 12771 9172
gen 12772
mp 221 12768 12773
intro 12774
spec 5428 1 5429
spec 9166 5 12776
spec 5801 1 5802
mp 108 12778 1475
mp 187 12779 1475
mp 186 12777 12780
mp 204 12781 1475
mp 5410 5411 12782
intro 12783
dne 12784
intro 12785
intro 12786
gen 12787
gen 12788
mp 215 12775 12789
intro 12790
mp 192 11700 1475
= 744 112
imp 12793 89
all 12794
imp 12795 89
spec 12794 1 1475
+ 743 5
= 12798 1
= 1 133
refl 135
law 12801
subst 12800 135 17 1475 12802
subst 7339 17 135 12803 7346
= 12798 128
+ 51 5134
+ 112 193
+ 127 6
= 1 12808
= 12808 1
+ 112 216
+ 127 7689
= 12812 1
+ 51 113
+ 51 4944
= 12815 216
spec 7927 1 7928
refl 12814
law 12818
subst 12816 113 5134 12817 12819
+ 127 216
+ 51 128
= 12821 12822
spec 7939 51 7940
spec 12823 1 12824
subst 12813 12814 12806 12820 12825
= 12808 128
refl 12807
law 12828
subst 12827 193 216 10183 12829
subst 12810 12811 12806 12826 12830
subst 12809 12807 12806 12831 12829
+ 8332 1
+ 7670 5
= 12834 1
+ 7670 1
= 12836 12822
spec 9567 112 9568
spec 12837 1 12838
subst 12835 12814 12806 12820 12839
= 12798 13
refl 258
law 12842
subst 12841 241 8332 8558 12843
subst 12799 12833 12806 12840 12844
subst 12799 12806 12807 12832 12845
subst 12805 193 5 10938 12846
subst 12799 135 17 12804 12847
mp 9161 12797 12848
intro 12849
mp 12796 1475 12850
intro 12851
gen 12852
mp 196 12792 12853
intro 12854
dne 12855
mp 9164 1475 12856
intro 12857
= 112 1
= 112 113
= 1 8544
refl 10139
law 12862
subst 12861 10139 17 10555 12863
subst 12860 0 1 11707 12864
subst 12859 25 5 1475 12865
mp 37 1475 12866
intro 12867
dne 12868
mp 9164 1475 12869
intro 12870
mp 192 12858 12871
intro 12872
dne 12873
mp 9164 1475 12874
intro 12875
gen 12876
mp 107 1475 12877
intro 12878
dne 12879
intro 12880
intro 12881
gen 12882
gen 12883
mp 211 12791 12884
intro 12885
imp 186 89
= 8 168
imp 12888 89
all 12889
imp 12890 89
imp 12887 12891
all 12892
imp 206 12893
all 12894
imp 97 89
imp 12896 11735
all 12897
ind 206
mp 97 1475 9172
intro 12900
dne 12901
intro 12902
gen 12903
mp 12898 12899 12904
= 25 241
imp 12906 89
all 12907
imp 12908 89
spec 175 1 1475
spec 174 17 12910
imp 11797 563
spec 12912 1 1475
= 744 6
imp 12914 89
all 12915
imp 12916 89
imp 817 12917
spec 175 17 1475
spec 12918 1 12919
mp 121 12920 1475
subst 3203 193 5 10938 12921
mp 9164 1475 12922
intro 12923
mp 526 12913 12924
mp 518 12911 12925
subst 11793 193 5 10938 12926
mp 12909 1475 12927
intro 12928
gen 12929
mp 196 12792 12930
intro 12931
dne 12932
mp 12891 1475 12933
intro 12934
spec 97 6 1475
subst 11718 0 1 11707 12936
mp 12891 1475 12937
intro 12938
mp 192 12935 12939
intro 12940
dne 12941
intro 12942
gen 12943
intro 12944
gen 12945
mp 12895 12905 12946
mp 207 12886 12947
intro 12948
= 193 0
imp 12950 89
= 6 193
imp 12952 89
all 12953
imp 12954 89
imp 12951 12955
imp 198 12956
all 12957
= 0 0
imp 12959 89
= 0 193
imp 12961 89
all 12962
imp 12963 89
imp 12960 12964
ind 198
refl 0
law 12967
mp 12959 1475 12968
intro 12969
dne 12970
intro 12971
mp 12965 12966 12972
= 193 193
spec 12953 1 1475
refl 193
law 12976
mp 12974 12975 12977
intro 12978
intro 12979
intro 12980
gen 12981
mp 12958 12973 12982
mp 199 12949 12983
intro 12984
mp 186 12777 1475
spec 110 1 1475
spec 109 5 12987
subst 5832 5 1 1475 5834
mp 3322 12988 12989
mp 204 12986 12990
mp 5410 5411 12991
intro 12992
intro 12993
gen 12994
gen 12995
mp 190 12985 12996
intro 12997
nz 1
law 12999
+ 5 193
= 13001 10137
+ 1 6
= 13003 10169
= 6 0
imp 13004 13005
+ 1 168
= 13007 13
= 168 5
imp 13008 13009
all 13010
spec 46 193 1475
spec 13011 0 13012
spec 13006 5 13013
+ 17 6
= 13015 1
= 1 10139
refl 10137
law 13018
subst 13017 10137 5 10143 13019
subst 10115 5 10137 13020 1475
+ 17 7689
= 13022 1
+ 17 216
= 13024 10125
spec 7780 51 7781
spec 13025 1 13026
subst 13023 9024 10112 10123 13027
= 13015 25
refl 13001
law 13030
subst 13029 193 216 10183 13031
subst 13016 9023 10112 13028 13032
subst 13016 10112 7 10158 13033
subst 13016 7 10137 13021 13034
mp 13002 13014 13035
mp 12950 13000 13036
mp 89 1475 13037
intro 13038
gen 13039
mp 179 1475 13040
intro 13041
dne 13042
intro 13043
gen 13044
mp 182 12998 13045
intro 13046
spec 12079 1 1475
+ 241 5
= 13049 193
= 1 135
refl 25
law 13052
subst 13051 25 5 1475 13053
subst 5832 5 25 13054 5834
= 13049 1
+ 51 42
s 25
= 1 3065
= 3065 1
+ 42 51
+ 5 112
+ 13062 51
= 13063 1
+ 1 10116
spec 9025 17 9027
+ 1 10134
+ 5 8540
= 13068 8
refl 13067
law 13070
subst 13069 10134 10116 10550 13071
+ 13062 1
= 13073 7778
spec 22 17 7471
spec 13074 51 13075
subst 13064 13067 13065 13072 13076
subst 13064 13065 13057 13066 13077
s 42
= 1 13063
+ 42 0
s 13081
+ 13062 0
s 13083
= 13084 193
add0 42
law 13086
refl 13082
law 13088
subst 13085 13081 42 13087 13089
addS 42 0
law 13091
subst 13064 13082 13079 13090 13092
refl 13061
law 13094
subst 13080 13061 13079 13093 13095
= 3065 193
spec 5135 1 5136
refl 13058
law 13099
subst 13097 25 42 13098 13100
subst 13060 13079 13061 13096 13101
subst 13060 13061 13057 13078 13102
subst 13059 13058 13057 13103 13100
+ 8332 5
= 13105 1
+ 51 135
= 13107 216
refl 10125
law 13109
subst 13108 25 42 13098 13110
= 12833 12814
spec 9567 17 9568
spec 13112 1 13113
subst 13106 10125 13057 13111 13114
= 13049 13
refl 169
law 13117
subst 13116 168 10116 10565 13118
subst 13056 10124 13057 13115 13119
subst 13056 13057 13058 13104 13120
subst 13050 25 5 13055 13121
mp 170 13048 13122
intro 13123
mp 12081 1475 13124
intro 13125
gen 13126
mp 107 1475 13127
intro 13128
dne 13129
intro 13130
gen 13131
gen 13132
mp 176 13047 13133
intro 13134
spec 130 1 1475
+ 113 5
= 13137 18
= 8255 113
= 4944 112
imp 13139 13140
= 4786 8
= 4785 5
imp 13142 13143
all 13144
spec 40 113 1475
spec 13145 17 13146
spec 13141 5 13147
+ 4944 17
= 13149 1
+ 1 13062
+ 133 5
= 1 13152
= 13152 1
+ 17 127
+ 13155 5
= 13156 1
+ 5 5134
spec 32 112 7796
+ 17 4944
= 13160 25
refl 7778
law 13162
subst 13161 113 5134 12817 13163
+ 13155 1
+ 17 128
= 13165 13166
spec 7428 112 7429
spec 13167 1 13168
subst 13157 7778 13158 13164 13169
subst 13157 13158 13151 13159 13170
= 13152 13
spec 7927 5 7928
refl 159
law 13174
subst 13172 135 13062 13173 13175
subst 13154 13073 13151 13171 13176
subst 13153 159 13151 13177 13175
+ 5134 5
+ 5 127
+ 13180 17
= 13181 1
+ 1 135
+ 5 133
= 13184 8
refl 13183
law 13186
subst 13185 135 13062 13173 13187
+ 13180 1
= 13189 7948
spec 22 112 7471
spec 13190 5 13191
subst 13182 13183 13151 13188 13192
= 13149 42
refl 13137
law 13195
subst 13194 113 5134 12817 13196
subst 13150 13179 13151 13193 13197
subst 13150 13151 159 13178 13198
subst 13150 159 18 1475 13199
mp 13138 13148 13200
mp 114 13136 13201
intro 13202
mp 132 1475 13203
intro 13204
gen 13205
mp 162 1475 13206
intro 13207
dne 13208
intro 13209
gen 13210
gen 13211
gen 13212
mp 167 13135 13213
intro 13214
* 248 112
+ 13216 1
= 13217 146
imp 13218 89
all 13219
imp 13220 89
* 374 127
+ 13222 1
= 13223 13216
imp 13224 89
all 13225
imp 13226 89
+ 8163 8034
+ 13216 13228
= 13229 146
spec 13225 13228 1475
+ 8188 64
+ 13222 13232
= 13233 8681
= 1 7309
refl 659
law 13236
subst 13235 659 127 1475 13237
subst 6231 127 659 13238 6233
* 7309 5
+ 8188 13240
+ 13222 13241
* 7309 1
= 13242 13243
= 1 4944
refl 113
law 13246
subst 13245 113 17 1475 13247
subst 7339 17 113 13248 7346
= 13242 1
+ 8163 8303
+ 7352 13251
+ 64 13252
* 659 113
* 7309 4944
= 1 13255
= 13255 1
+ 5 248
* 13258 5134
+ 17 374
* 13260 13180
= 13261 1
+ 64 8163
+ 7352 8303
+ 13263 13264
+ 8187 8188
* 127 374
+ 7371 13267
+ 13266 13268
= 13269 1
+ 8163 13264
+ 64 13271
+ 8188 13268
+ 8187 13273
= 13274 8206
+ 8188 7398
+ 7371 9552
= 13276 13277
spec 10609 7352 10610
spec 13278 8303 13279
refl 13272
law 13281
subst 13275 13271 13252 13280 13282
+ 13266 1
+ 8187 9552
= 13284 13285
spec 8323 8163 8324
spec 13286 13264 13287
subst 13270 13272 13253 13283 13288
* 5 5134
* 248 5134
+ 13290 13291
* 17 13180
* 374 13180
+ 13293 13294
= 13295 1
+ 13263 13291
+ 13266 13294
= 13298 13284
= 13294 1
+ 7686 13216
+ 8007 13222
= 13302 1
+ 7352 13216
+ 7371 13222
= 13305 7398
spec 8014 112 8015
refl 13304
law 13308
subst 13306 13216 8303 13307 13309
+ 1 13222
= 13302 13311
refl 13301
law 13313
subst 13312 7686 7352 8016 13314
subst 13303 13304 13264 13310 13315
* 374 8
+ 8007 8013
= 13317 13318
* 379 8
* 379 5
+ 13321 10753
= 13320 13322
all 13323
spec 74 248 1475
spec 13324 1 13325
spec 13319 112 13326
subst 13300 13301 13264 13316 13327
refl 13297
law 13329
subst 13299 13291 13264 13328 13330
+ 1 13294
= 13295 13332
= 13293 1
+ 59 8163
+ 69 8188
= 13336 10429
refl 13335
law 13338
subst 13337 59 64 9612 13339
spec 7538 1 7539
spec 72 112 13341
subst 13334 13335 13263 13340 13342
refl 13292
law 13344
subst 13333 13290 13263 13343 13345
subst 13296 13297 13265 13331 13346
* 13260 1
+ 70 8013
= 13348 13349
* 135 1
+ 492 59
= 13351 13352
all 13353
spec 80 5 1475
spec 13354 248 13355
spec 13350 5134 13356
subst 13262 13292 13265 13347 13357
subst 13262 13265 13253 13289 13358
* 13258 113
* 13260 4944
= 13361 13348
refl 13360
law 13363
subst 13362 113 5134 12817 13364
* 1 4944
= 13255 13366
spec 7632 5 7633
refl 13254
law 13369
subst 13367 659 13258 13368 13370
subst 13257 13360 13259 13365 13371
subst 13257 13259 13253 13359 13372
subst 13256 13254 13253 13373 13370
+ 7352 8163
+ 64 13375
+ 8303 13376
+ 7371 8188
+ 8187 13378
+ 13267 13379
= 13380 1
+ 8303 13375
+ 64 13382
+ 13267 13378
+ 8187 13384
= 13385 8206
= 13384 1
+ 8303 8163
+ 7352 13388
+ 13267 8188
+ 7371 13390
= 13391 7398
+ 13267 1
+ 1 13267
= 13393 13394
spec 15 8303 1475
spec 13395 8163 13396
refl 13389
law 13398
subst 13392 13388 13251 13397 13399
+ 13267 7398
+ 7371 13393
= 13401 13402
* 248 379
+ 13404 8
+ 13404 1
+ 5 13406
= 13405 13407
all 13408
spec 34 8303 1475
spec 13409 7352 13410
spec 13403 8163 13411
subst 13387 13389 13252 13400 13412
refl 13383
law 13414
subst 13386 13382 13252 13413 13415
+ 13267 8206
+ 8187 13393
= 13417 13418
spec 13409 64 13410
spec 13419 13375 13420
subst 13381 13383 13253 13416 13421
* 659 1
+ 8163 13423
+ 8303 13424
+ 13267 13241
= 13426 13393
= 13241 1
+ 64 7352
+ 8163 13429
+ 8187 7371
+ 8188 13431
= 13432 1
+ 8163 7352
+ 64 13434
+ 8188 7371
+ 8187 13436
= 13437 8206
spec 10430 7352 10431
refl 13435
law 13440
subst 13438 13434 13375 13439 13441
+ 8188 8206
= 13443 13285
spec 10609 64 10610
spec 13444 7352 13445
subst 13433 13435 13376 13442 13446
= 13241 9552
= 13240 1
* 13258 1
* 13260 5
= 13451 1
+ 59 7686
+ 69 8007
= 13454 1
+ 64 7686
+ 8187 8007
= 13457 8206
refl 13456
law 13459
subst 13458 7686 7352 8016 13460
= 13454 8020
refl 13453
law 13463
subst 13462 59 64 9612 13464
subst 13455 13456 13429 13461 13465
spec 13350 1 13356
subst 13452 13453 13429 13466 13467
= 13240 64
refl 13423
law 13470
subst 13469 659 13258 13368 13471
subst 13449 13450 13429 13468 13472
refl 13424
law 13474
subst 13448 13423 13429 13473 13475
subst 13428 13430 13376 13447 13476
refl 13425
law 13478
subst 13427 13424 13376 13477 13479
+ 1 13241
= 13242 13481
+ 13216 13424
refl 13483
law 13484
subst 13482 13216 8303 13307 13485
subst 13250 13425 13377 13480 13486
subst 13250 13377 13253 13422 13487
subst 13250 13253 13254 13374 13488
subst 13244 113 17 13249 13489
subst 13234 659 127 13239 13490
mp 13230 13231 13491
intro 13492
mp 13227 1475 13493
intro 13494
gen 13495
mp 116 1475 13496
intro 13497
dne 13498
mp 13221 1475 13499
intro 13500
gen 13501
mp 131 1475 13502
intro 13503
dne 13504
intro 13505
intro 13506
gen 13507
gen 13508
gen 13509
gen 13510
mp 158 13215 13511
intro 13512
+ 1881 1
= 13514 133
imp 13515 89
all 13516
imp 13517 89
+ 374 127
+ 13519 1
= 13520 1881
imp 13521 89
all 13522
imp 13523 89
+ 1881 8
= 13525 133
spec 13522 8 1475
+ 13519 18
= 13528 5134
+ 7309 1
= 13528 13530
= 13528 1
+ 5 12508
+ 1 13533
+ 659 113
+ 7309 4944
= 1 13536
= 13536 1
+ 13258 5134
+ 13260 13180
= 13540 1
+ 1 12508
+ 5 13542
spec 32 12508 7796
+ 248 5134
+ 5 13545
+ 374 13180
+ 17 13547
= 13548 25
= 13547 1
+ 1 1881
+ 5 13519
= 13552 8
spec 7632 112 7633
refl 13551
law 13555
subst 13553 1881 12508 13554 13556
+ 374 8
+ 5 4851
= 13558 13559
+ 379 8
+ 5 4866
= 13561 13562
all 13563
spec 34 248 1475
spec 13564 1 13565
spec 13560 112 13566
subst 13550 13551 13542 13557 13567
refl 13546
law 13569
subst 13549 13545 13542 13568 13570
+ 13260 1
+ 17 4851
= 13572 13573
spec 7428 248 7429
spec 13574 5134 13575
subst 13541 13546 13543 13571 13576
subst 13541 13543 13534 13544 13577
+ 13258 113
+ 13260 4944
= 13580 13572
refl 13579
law 13582
subst 13581 113 5134 12817 13583
+ 1 4944
= 13536 13585
refl 13535
law 13587
subst 13586 659 13258 13368 13588
subst 13538 13579 13539 13584 13589
subst 13538 13539 13534 13578 13590
subst 13537 13535 13534 13591 13588
+ 12508 13
+ 127 374
+ 13594 3938
= 13595 1
+ 1 13258
+ 112 13597
+ 5 13260
+ 127 13599
= 13600 1
+ 112 13258
+ 1 13602
+ 127 13260
+ 5 13604
= 13605 8
+ 127 25
= 13607 13166
spec 7939 5 7940
spec 13608 248 13609
refl 13603
law 13611
subst 13606 13602 13533 13610 13612
spec 7949 13258 7950
subst 13601 13603 13534 13613 13614
+ 248 13
+ 112 13616
+ 374 3938
+ 127 13618
= 13619 128
= 13618 1
+ 1 659
+ 5 7309
= 13623 8
refl 13622
law 13625
subst 13624 659 13258 13368 13626
spec 13560 5 13566
subst 13621 13622 13597 13627 13628
refl 13617
law 13630
subst 13620 13616 13597 13629 13631
+ 13594 1
+ 127 4851
= 13633 13634
+ 659 1
= 13636 7936
all 13637
spec 23 112 1475
spec 13638 248 13639
spec 13635 13 13640
subst 13596 13617 13598 13632 13641
subst 13596 13598 13534 13615 13642
+ 12508 8
+ 13594 18
= 13645 13633
refl 13644
law 13647
subst 13646 8 13 7738 13648
+ 1 18
= 13528 13650
refl 13525
law 13652
subst 13651 1881 12508 13554 13653
subst 13532 13644 13593 13649 13654
subst 13532 13593 13534 13643 13655
subst 13532 13534 13535 13592 13656
subst 13531 113 17 13249 13657
subst 13529 659 127 13239 13658
mp 13526 13527 13659
intro 13660
mp 13524 1475 13661
intro 13662
gen 13663
mp 116 1475 13664
intro 13665
dne 13666
mp 13518 1475 13667
intro 13668
gen 13669
mp 131 1475 13670
intro 13671
dne 13672
intro 13673
intro 13674
gen 13675
gen 13676
gen 13677
gen 13678
mp 145 13513 13679
intro 13680
= 7947 17
spec 11991 8 1475
+ 248 18
= 13684 1
= 13684 13
= 1 4785
subst 13687 4944 112 1475 4951
refl 112
law 13689
subst 9355 112 4944 13688 13690
+ 1 13180
+ 4785 5
= 1 13693
= 13693 1
+ 5131 5
= 13696 1
+ 5 6265
spec 32 127 7796
+ 17 659
= 13700 25
spec 7703 1 7704
refl 7948
law 13703
subst 13701 128 6265 13702 13704
+ 5131 1
+ 17 4839
= 13706 13707
spec 7428 127 7429
spec 13708 1 13709
subst 13697 7948 13698 13705 13710
subst 13697 13698 13692 13699 13711
= 13693 13
spec 7703 5 7704
refl 8255
law 13715
subst 13713 4944 13180 13714 13716
subst 13695 13189 13692 13712 13717
subst 13694 8255 13692 13718 13716
+ 127 13
+ 248 3938
= 13721 1
+ 5 4785
= 13723 8
refl 13585
law 13725
subst 13724 4944 13180 13714 13726
all 13560
spec 34 127 1475
spec 13728 1 13729
spec 7938 5 13730
subst 13722 13585 13692 13727 13731
= 13684 4839
refl 7947
law 13734
subst 13733 8 13 7738 13735
subst 13685 13720 13692 13732 13736
subst 13685 13692 8255 13719 13737
subst 13686 4944 112 13691 13738
subst 13685 113 17 13249 13739
mp 13682 13683 13740
intro 13741
mp 11993 1475 13742
intro 13743
gen 13744
mp 116 1475 13745
intro 13746
dne 13747
mp 6978 1475 13748
intro 13749
gen 13750
mp 116 1475 13751
intro 13752
dne 13753
intro 13754
intro 13755
gen 13756
gen 13757
gen 13758
mp 126 13681 13759
intro 13760
= 10137 1
spec 106 0 1475
= 10139 1
subst 13764 5 1 1475 10143
mp 13762 13763 13765
intro 13766
intro 13767
gen 13768
gen 13769
mp 111 13761 13770
intro 13771
= 10164 193
spec 100 51 1475
= 1 6
subst 13775 193 216 10183 12977
subst 10168 216 193 13776 10166
mp 13773 13774 13777
intro 13778
gen 13779
mp 103 13772 13780
intro 13781
spec 95 1 1475
spec 3 1 1475
mp 3 13783 13784
intro 13785
gen 13786
mp 98 13782 13787
intro 13788
= 10169 1
spec 90 0 1475
mp 13790 13791 10173
intro 13792
gen 13793
mp 93 13789 13794
intro 13795
* 69 193
* 5 193
* 17 13798
= 13797 13799
imp 84 13800
all 13801
* 59 0
* 1 0
* 5 13804
= 13803 13805
ind 84
* 69 0
= 13808 1
* 5 0
* 17 0
= 13811 70
= 1 13810
mul0 1
law 13814
refl 13804
law 13816
subst 13813 13804 0 13815 13817
refl 13810
law 13819
subst 13812 0 13804 13818 13820
= 1 13811
mul0 5
law 13823
subst 13822 13810 0 13824 13820
subst 11701 13810 13805 13821 13825
mul0 59
law 13827
subst 13809 0 13805 13826 13828
mp 13806 13807 13829
* 548 6
= 13831 1
+ 82 69
* 548 5
+ 13834 548
= 13835 1
+ 83 69
+ 10860 548
= 13838 1
+ 59 5
* 17 13840
+ 69 17
* 112 13842
= 13843 492
* 17 6
= 1 13845
mulS 5 1
law 13847
refl 13798
law 13849
subst 13846 13798 13840 13848 13850
refl 13841
law 13852
subst 13844 13840 13798 13851 13853
= 1 13843
+ 69 1
* 112 13856
+ 10860 492
= 13857 13858
spec 8391 59 8392
spec 13859 5 13860
subst 13855 13841 13837 13861 13853
subst 13839 13841 13799 13854 13862
= 13835 9917
refl 13833
law 13865
subst 13864 82 83 1475 13866
subst 13836 13837 13799 13863 13867
mulS 69 1
law 13869
subst 13832 13833 13799 13868 13870
intro 13871
gen 13872
mp 13802 13830 13873
gen 13874
gen 13875
mp 87 13796 13876
intro 13877
* 2544 5
= 13879 1
* 1 18
* 5 2544
= 13882 1
+ 9520 64
+ 8163 8187
= 13885 1
+ 70 64
+ 148 8187
+ 148 1
= 13888 13889
spec 66 1 1475
spec 65 5 13891
refl 13887
law 13893
subst 13890 64 59 13892 13894
+ 1 8187
= 13885 13896
spec 65 17 13891
refl 13884
law 13899
subst 13897 9520 70 13898 13900
subst 13886 13887 77 13895 13901
* 5 113
+ 8163 59
= 13903 13904
spec 73 17 7575
spec 13905 5 13906
subst 13883 13884 77 13902 13907
* 2544 1
* 1 2544
= 13909 13910
spec 66 18 1475
spec 13911 1 13912
subst 13880 13881 77 13908 13913
gen 13914
gen 13915
gen 13916
mp 81 13878 13917
intro 13918
* 17 13001
* 17 193
+ 69 13921
= 13920 13922
imp 72 13923
all 13924
* 5 10169
+ 59 13810
= 13926 13927
ind 72
* 17 10137
= 13930 1
= 69 1
+ 59 0
+ 69 0
= 13934 13856
refl 13933
law 13936
subst 13935 0 13810 13825 13937
= 1 13934
add0 59
law 13940
subst 13939 13933 59 13941 13937
subst 13932 13933 13927 13938 13942
= 13930 70
refl 13926
law 13945
subst 13944 10169 1 10173 13946
subst 13931 59 13927 13943 13947
mp 13928 13929 13948
* 112 13015
= 13950 1
* 17 9
* 112 302
= 13953 1
+ 68 17
* 112 18
+ 13956 112
= 13957 1
+ 71 17
+ 548 148
+ 13960 112
= 13961 1
+ 70 17
+ 69 13963
+ 148 112
+ 548 13965
+ 548 1
= 13966 13967
* 112 6
= 1 13969
mulS 17 1
law 13971
refl 13921
law 13973
subst 13970 13921 13963 13972 13974
refl 13964
law 13976
subst 13968 13963 13921 13975 13977
+ 13960 1
+ 548 13889
= 13979 13980
+ 8158 5
+ 13982 1
+ 8158 8
= 13983 13984
all 13985
spec 23 69 1475
spec 13986 70 13987
spec 13981 17 13988
subst 13962 13964 13922 13978 13989
= 13957 5134
refl 13955
law 13992
subst 13991 68 71 1475 13993
subst 13958 13959 13922 13990 13994
mulS 17 8
law 13996
subst 13954 13955 13922 13995 13997
= 13950 492
addS 5 1
law 14000
refl 13920
law 14002
subst 13999 13001 9 14001 14003
subst 13951 13952 13922 13998 14004
intro 14005
gen 14006
mp 13925 13949 14007
gen 14008
gen 14009
mp 75 13919 14010
intro 14011
= 13798 12201
imp 65 14013
all 14014
= 13804 48
ind 65
= 13810 1
* 0 5
= 1 14019
spec 49 1 1475
refl 48
law 14022
subst 14020 48 0 14021 14023
subst 14018 0 48 14024 13815
mp 14016 14017 14025
= 13845 1
= 13842 1
+ 64 5
* 6 17
= 1 14030
spec 62 1 1475
spec 61 5 14032
refl 12201
law 14034
subst 14031 12201 14029 14033 14035
= 13842 42
refl 13840
law 14038
subst 14037 59 64 1475 14039
subst 14028 14029 12201 14036 14040
subst 14027 13840 12201 14041 13848
intro 14042
gen 14043
mp 14015 14026 14044
gen 14045
mp 67 14012 14046
intro 14047
* 6 193
+ 13798 193
= 14049 14050
imp 61 14051
all 14052
+ 13804 0
= 12324 14054
ind 61
= 12328 1
+ 13810 0
= 1 14058
add0 13804
law 14060
refl 14054
law 14062
subst 14059 14054 13804 14061 14063
subst 11701 13804 14054 14064 13818
subst 14057 0 14054 14065 12332
mp 14055 14056 14066
* 168 6
= 14068 1
+ 10394 168
= 14070 1
+ 60 6
+ 69 5
+ 14073 168
= 14074 1
+ 60 5
s 14076
+ 14073 17
s 14078
= 14079 1
+ 13840 1
s 14081
+ 13842 5
s 14083
= 14084 1
+ 13840 193
+ 13842 6
= 14087 13003
refl 14086
law 14089
subst 14088 13840 13798 13851 14090
= 1 14087
addS 13840 1
law 14093
subst 14092 14086 14082 14094 14090
subst 14085 14086 14050 14091 14095
= 14079 193
+ 14073 1
+ 13856 5
= 14098 14099
+ 642 1
+ 13967 5
= 14101 14102
all 14103
spec 29 59 1475
spec 14104 1 14105
spec 14100 5 14106
refl 14077
law 14108
subst 14097 14076 14081 14107 14109
subst 14080 14082 14050 14096 14110
addS 60 5
law 14112
subst 14075 14077 14050 14111 14113
= 14070 13007
subst 14115 58 60 1475 12451
subst 14071 14072 14050 14114 14116
mulS 6 1
law 14118
subst 14069 12449 14050 14117 14119
intro 14120
gen 14121
mp 14053 14067 14122
gen 14123
mp 63 14048 14124
intro 14125
* 51 193
= 14127 193
imp 56 14128
all 14129
= 12558 0
ind 56
mp 14131 14132 12642
* 51 6
= 14134 1
+ 55 51
+ 222 51
= 14137 1
+ 55 0
s 14139
+ 222 0
s 14141
= 14142 1
s 55
= 223 193
refl 14144
law 14146
subst 14145 55 1 1475 14147
= 14142 193
add0 55
law 14150
refl 14140
law 14152
subst 14149 14139 55 14151 14153
subst 14143 14144 193 14148 14154
addS 55 0
law 14156
subst 14138 14140 193 14155 14157
mulS 51 1
law 14159
subst 14135 14136 193 14158 14160
intro 14161
gen 14162
mp 14130 14133 14163
mp 57 14126 14164
intro 14165
= 7521 1
+ 13804 1
+ 13810 5
= 14169 1
= 14169 13
refl 14168
law 14172
subst 14171 13804 0 13815 14173
subst 14170 2 1 13784 14174
mulS 1 0
law 14176
subst 14167 14168 1 14175 14177
gen 14178
mp 54 14166 14179
intro 14180
* 0 193
= 14182 0
imp 49 14183
all 14184
* 0 0
= 14186 0
ind 49
mul0 0
law 14189
mp 14187 14188 14190
* 0 6
= 14192 1
+ 48 0
+ 14019 0
= 14195 1
add0 48
law 14197
subst 14196 48 0 1475 14198
mulS 0 1
law 14200
subst 14193 14194 0 14199 14201
intro 14202
gen 14203
mp 14185 14191 14204
mp 50 14181 14205
intro 14206
= 113 25
imp 14208 6262
= 128 8
= 127 5
imp 14210 14211
all 14212
spec 40 17 1475
spec 14213 5 14214
spec 14209 1 14215
= 135 1
= 13062 1
spec 14 5 10165
subst 14218 13 8 14219 1475
subst 14217 42 8 14220 13098
mp 36 14216 14221
intro 14222
gen 14223
gen 14224
gen 14225
mp 47 14207 14226
intro 14227
+ 17 193
= 14229 13001
imp 14230 37
imp 38 14231
all 14232
= 10137 10169
imp 14234 104
ind 38
subst 13764 10169 1 10173 1475
subst 5798 10137 1 14237 13020
intro 14238
mp 14235 14236 14239
= 13058 9
inj 25 8
law 14242
+ 112 6
= 14244 1
subst 14245 13001 9 14001 1475
= 1 14244
addS 17 1
law 14248
refl 14229
law 14250
subst 14247 14229 13058 14249 14251
subst 13060 14229 9 14246 14252
mp 14241 14243 14253
mp 36 1475 14254
intro 14255
intro 14256
gen 14257
mp 14233 14240 14258
gen 14259
gen 14260
mp 41 14228 14261
intro 14262
+ 112 18
= 14264 1
+ 2544 5
= 14266 1
+ 3938 1
+ 17 112
+ 14269 1
= 14270 8233
spec 7428 17 7429
spec 14271 1 14272
= 14266 13
spec 5135 5 5136
refl 19
law 14276
subst 14274 18 3938 14275 14277
subst 14267 14268 31 14273 14278
= 1 14266
+ 2544 1
= 14281 8232
spec 8257 5 8258
spec 14282 1 14283
subst 14280 19 20 14284 14277
subst 14265 19 31 14279 14285
gen 14286
gen 14287
gen 14288
mp 35 14263 14289
intro 14290
+ 17 13
+ 135 17
= 1 14293
spec 8257 1 8258
spec 7427 5 14295
refl 26
law 14297
subst 14294 26 14292 14296 14298
= 14264 113
refl 20
law 14301
subst 14300 8 13 7738 14302
subst 14265 14292 26 14299 14303
subst 14267 20 26 14304 14284
gen 14305
gen 14306
gen 14307
mp 30 14291 14308
intro 14309
+ 18 193
+ 17 13001
= 14311 14312
imp 21 14313
all 14314
+ 8 0
+ 5 10169
= 14316 14317
ind 21
+ 18 0
= 14320 1
= 18 25
= 1 10137
refl 10169
law 14324
subst 14323 10169 1 10173 14325
refl 8
law 14327
subst 14322 1 10169 14326 14328
add0 8
law 14330
subst 14321 8 14317 14329 14331
mp 14318 14319 14332
+ 2544 6
= 14334 1
s 19
s 14266
= 14337 1
s 20
s 14264
= 14340 1
+ 17 9
+ 112 302
= 14343 113
= 1 13015
subst 14345 13001 9 14001 13031
refl 14342
law 14347
subst 14344 9 13001 14346 14348
= 1 14343
addS 17 8
law 14351
subst 14350 14342 14339 14352 14348
subst 14341 14342 14312 14349 14353
= 14337 193
refl 14336
law 14356
subst 14355 19 20 1475 14357
subst 14338 14339 14312 14354 14358
addS 18 1
law 14360
subst 14335 14336 14312 14359 14361
intro 14362
gen 14363
mp 14315 14333 14364
gen 14365
gen 14366
mp 24 14310 14367
intro 14368
= 13001 10107
imp 14 14370
all 14371
= 10169 2
ind 14
+ 0 5
= 1 14375
refl 2
law 14377
subst 14376 2 1 13784 14378
subst 13762 1 2 14379 10173
mp 14373 14374 14380
= 302 1
s 13
= 1 10110
spec 11 1 1475
spec 10 5 14385
subst 14384 10107 14383 14386 10185
= 302 193
refl 9
law 14389
subst 14388 8 13 1475 14390
subst 14382 14383 10107 14387 14391
subst 13016 9 10107 14392 14001
intro 14393
gen 14394
mp 14372 14381 14395
gen 14396
mp 16 14369 14397
intro 14398
+ 6 193
s 13001
= 14400 14401
imp 10 14402
all 14403
+ 193 0
= 14405 10170
ind 10
+ 6 0
= 14408 1
subst 12952 1 10169 14326 12977
add0 193
law 14411
subst 14409 193 10170 14410 14412
mp 14406 14407 14413
+ 168 6
= 14415 1
s 7
s 10113
= 14418 1
s 9
s 302
= 14421 193
refl 14420
law 14423
subst 14422 9 13001 14346 14424
= 14418 193
refl 14417
law 14427
subst 14426 7 9 1475 14428
subst 14419 14420 14401 14425 14429
addS 6 1
law 14431
subst 14416 14417 14401 14430 14432
intro 14433
gen 14434
mp 14404 14414 14435
gen 14436
mp 12 14399 14437
intro 14438
+ 0 193
= 14440 193
imp 3 14441
all 14442
= 12632 0
ind 3
mp 14444 14445 12634
+ 0 6
= 14447 1
s 2
s 14375
= 14450 193
refl 14449
law 14452
subst 14451 2 1 1475 14453
addS 0 1
law 14455
subst 14448 14449 193 14454 14456
intro 14457
gen 14458
mp 14443 14446 14459
mp 4 14439 14460"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
