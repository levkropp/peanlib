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
= 68 28
imp 183 8
all 184
imp 185 8
+ 33 51
= 12 187
imp 188 8
all 189
imp 190 8
imp 191 8
imp 186 192
imp 193 8
imp 194 171
imp 195 8
imp 196 8
imp 21 197
imp 198 8
imp 199 8
all 200
imp 201 8
imp 202 8
all 203
imp 204 8
= 4 2
imp 205 206
imp 182 207
all 208
all 209
all 210
all 211
all 212
all 213"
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
= 345 331
imp 346 89
all 347
imp 348 89
+ 336 112
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
= 7 0
imp 358 89
all 359
imp 360 89
v n9
s 362
* 363 5
s 364
= 345 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 112
= 17 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
v n10
= 7 379
imp 380 89
all 381
imp 382 89
v n8
+ 112 384
* 385 385
+ 386 112
s 387
v n13
* 388 389
s 390
= 7 391
imp 392 89
all 393
imp 394 89
v n14
* 1 391
+ 397 5
= 396 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 395 403
imp 404 89
s 18
+ 406 1
s 234
* 408 127
s 409
= 407 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 18
= 213 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
imp 405 424
imp 425 89
imp 426 89
imp 309 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 383 435
all 436
imp 437 89
imp 378 438
imp 439 89
imp 440 89
imp 344 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 424
imp 450 89
imp 451 89
imp 309 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 361 460
all 461
imp 462 89
imp 357 463
imp 464 89
imp 465 89
imp 344 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 174
all 475
all 476
all 477
all 478
s 211
* 480 5
s 481
= 345 482
imp 483 89
all 484
imp 485 89
* 1 482
+ 487 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 486 493
imp 494 89
= 7 214
imp 496 89
all 497
imp 498 89
s 379
* 500 5
s 501
= 345 502
imp 503 89
all 504
imp 505 89
* 1 502
+ 507 112
= 17 508
imp 509 89
all 510
imp 511 89
imp 512 89
imp 506 513
imp 514 89
v n11
= 7 516
imp 517 89
all 518
imp 519 89
* 388 396
s 521
= 7 522
imp 523 89
all 524
imp 525 89
v n15
* 1 522
+ 528 5
= 527 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 526 534
imp 535 89
imp 536 424
imp 537 89
imp 538 89
imp 309 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 520 547
all 548
imp 549 89
imp 515 550
imp 551 89
imp 552 89
imp 344 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 424
imp 562 89
imp 563 89
imp 309 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 499 572
all 573
imp 574 89
imp 495 575
imp 576 89
imp 577 89
imp 344 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
v n6
s 587
* 588 5
s 589
= 212 590
imp 591 89
all 592
imp 593 89
* 1 590
+ 595 127
= 17 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 594 601
imp 602 89
v n7
= 7 604
imp 605 89
all 606
imp 607 89
v n12
s 609
* 610 5
s 611
= 345 612
imp 613 89
all 614
imp 615 89
* 1 612
+ 617 112
= 17 618
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
= 7 389
imp 626 89
all 627
imp 628 89
v n16
* 388 630
s 631
= 7 632
imp 633 89
all 634
imp 635 89
v n17
* 1 632
+ 638 5
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 636 644
imp 645 89
imp 646 424
imp 647 89
imp 648 89
imp 309 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 629 657
all 658
imp 659 89
imp 625 660
imp 661 89
imp 662 89
imp 344 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 424
imp 672 89
imp 673 89
imp 309 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 608 682
all 683
imp 684 89
imp 603 685
imp 686 89
imp 687 89
imp 344 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
s 604
* 697 5
s 698
= 345 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 112
= 17 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
= 7 384
imp 713 89
all 714
imp 715 89
+ 112 362
* 717 717
+ 718 112
s 719
* 720 516
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 609 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 735 424
imp 736 89
imp 737 89
imp 309 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 716 746
all 747
imp 748 89
imp 712 749
imp 750 89
imp 751 89
imp 344 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
= 17 8
imp 761 89
imp 760 762
imp 763 89
imp 764 89
imp 696 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 586 773
all 774
all 775
all 776
all 777
all 778
+ 112 604
* 780 780
+ 781 112
s 782
* 783 384
s 784
= 7 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 5
= 362 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 424
imp 799 89
imp 800 89
imp 309 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 361 809
all 810
imp 811 89
imp 357 812
imp 813 89
imp 814 89
imp 344 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 174
all 824
all 825
all 826
all 827
* 388 362
s 829
= 7 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 5
= 379 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 424
imp 844 89
imp 845 89
imp 309 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 499 854
all 855
imp 856 89
imp 495 857
imp 858 89
imp 859 89
imp 344 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
+ 112 379
* 869 869
+ 870 112
s 871
* 872 516
s 873
= 7 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 5
= 609 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 424
imp 888 89
imp 889 89
imp 309 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 608 898
all 899
imp 900 89
imp 603 901
imp 902 89
imp 903 89
imp 344 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
+ 127 213
* 913 913
+ 914 127
s 915
* 916 587
s 917
= 7 918
imp 919 89
all 920
imp 921 89
* 1 918
+ 923 5
= 604 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 922 929
imp 930 89
imp 931 762
imp 932 89
imp 933 89
imp 912 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 868 942
all 943
all 944
all 945
all 946
all 947
* 214 5
s 949
= 212 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
= 7 587
imp 964 89
all 965
imp 966 89
* 720 379
s 968
= 7 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 5
= 516 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
imp 982 424
imp 983 89
imp 984 89
imp 309 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 967 993
all 994
imp 995 89
imp 963 996
imp 997 89
imp 998 89
imp 344 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 345 950
imp 1008 89
all 1009
imp 1010 89
+ 955 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1011 1017
imp 1018 89
imp 1019 996
imp 1020 89
imp 1021 89
imp 344 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 104
imp 1007 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
s 516
* 1039 5
s 1040
= 345 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 112
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
= 7 609
imp 1055 89
all 1056
imp 1057 89
* 388 527
s 1059
= 7 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 5
= 630 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 424
imp 1074 89
imp 1075 89
imp 309 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1058 1084
all 1085
imp 1086 89
imp 1054 1087
imp 1088 89
imp 1089 89
imp 344 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 424
imp 1099 89
imp 1100 89
imp 309 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 967 1109
all 1110
imp 1111 89
imp 963 1112
imp 1113 89
imp 1114 89
imp 344 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1019 1112
imp 1124 89
imp 1125 89
imp 344 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 104
imp 1123 1135
all 1136
all 1137
s 214
* 1139 5
s 1140
= 212 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 127
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
= 7 588
imp 1155 89
all 1156
imp 1157 89
imp 1158 1109
all 1159
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 344 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
= 345 1141
imp 1173 89
all 1174
imp 1175 89
+ 1146 112
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 1161
imp 1185 89
imp 1186 89
imp 344 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 104
imp 1172 1196
all 1197
all 1198
imp 1138 1199
all 1200
= 212 331
imp 1202 89
all 1203
imp 1204 89
+ 336 127
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 361 572
all 1214
imp 1215 89
imp 1213 1216
imp 1217 89
imp 1218 89
imp 344 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 357 1216
imp 1228 89
imp 1229 89
imp 344 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 104
imp 1227 1239
all 1240
all 1241
ind 1138
= 17 1
= 1 5
imp 361 1109
all 1246
imp 1247 89
imp 357 1248
imp 1249 89
imp 1250 89
imp 344 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 174
imp 383 657
all 1261
imp 1262 89
imp 378 1263
imp 1264 89
imp 1265 89
imp 344 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 424
imp 1275 89
imp 1276 89
imp 309 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 361 1285
all 1286
imp 1287 89
imp 357 1288
imp 1289 89
imp 1290 89
imp 344 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 174
all 1300
v n18
= 1302 398
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 395 1307
imp 1308 89
imp 1309 424
imp 1310 89
imp 1311 89
imp 309 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 383 1320
all 1321
imp 1322 89
imp 378 1323
imp 1324 89
imp 1325 89
imp 344 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 424
imp 1335 89
imp 1336 89
imp 309 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 361 1345
all 1346
imp 1347 89
imp 357 1348
imp 1349 89
imp 1350 89
imp 344 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 174
all 1360
all 1361
hyp
spec 478 127 1363
spec 1362 112 1364
spec 1301 17 1365
spec 1260 1 1366
mp 1238 1367 1363
refl 1
law 1369
subst 1245 1 0 1368 1370
spec 1260 5 1366
mp 1227 1372 1363
subst 1244 0 1 1371 1373
intro 1374
intro 1375
gen 1376
gen 1377
mp 1242 1243 1378
= 212 699
imp 1380 89
all 1381
imp 1382 89
+ 704 127
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
s 389
* 1392 5
s 1393
= 345 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 112
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
= 7 396
imp 1408 89
all 1409
imp 1410 89
* 388 637
s 1412
= 7 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 5
= 1302 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 424
imp 1427 89
imp 1428 89
imp 309 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1411 1437
all 1438
imp 1439 89
imp 1407 1440
imp 1441 89
imp 1442 89
imp 344 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 424
imp 1452 89
imp 1453 89
imp 309 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 716 1462
all 1463
imp 1464 89
imp 1391 1465
imp 1466 89
imp 1467 89
imp 344 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
s 384
* 1477 5
s 1478
= 345 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 112
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
= 7 362
imp 1493 89
all 1494
imp 1495 89
* 872 609
s 1497
= 7 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 5
= 389 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
imp 1511 424
imp 1512 89
imp 1513 89
imp 309 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1496 1522
all 1523
imp 1524 89
imp 1492 1525
imp 1526 89
imp 1527 89
imp 344 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
= 112 8
imp 1537 89
imp 1536 1538
imp 1539 89
imp 1540 89
imp 1476 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
s 588
* 1549 5
s 1550
= 345 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 112
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
= 7 697
imp 1565 89
all 1566
imp 1567 89
imp 1568 682
all 1569
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 344 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
= 212 1479
imp 1583 89
all 1584
imp 1585 89
+ 1484 127
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
s 396
* 1595 5
s 1596
= 345 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 112
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
= 7 527
imp 1611 89
all 1612
imp 1613 89
* 388 1302
s 1615
= 7 1616
imp 1617 89
all 1618
imp 1619 89
v n19
* 1 1616
+ 1622 5
= 1621 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1620 1628
imp 1629 89
imp 1630 424
imp 1631 89
imp 1632 89
imp 309 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1614 1641
all 1642
imp 1643 89
imp 1610 1644
imp 1645 89
imp 1646 89
imp 344 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 424
imp 1656 89
imp 1657 89
imp 309 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1496 1666
all 1667
imp 1668 89
imp 1594 1669
imp 1670 89
imp 1671 89
imp 344 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
+ 112 516
* 1681 1681
+ 1682 112
s 1683
* 1684 389
s 1685
= 7 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 5
= 396 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
imp 1699 424
imp 1700 89
imp 1701 89
imp 309 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 383 1710
all 1711
imp 1712 89
imp 378 1713
imp 1714 89
imp 1715 89
imp 344 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 762
imp 1725 89
imp 1726 89
imp 1680 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1582 1735
imp 499 1462
all 1737
imp 1738 89
imp 495 1739
imp 1740 89
imp 1741 89
imp 344 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
s 527
* 1751 5
s 1752
= 345 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 112
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
= 7 630
imp 1767 89
all 1768
imp 1769 89
* 388 1621
s 1771
= 7 1772
imp 1773 89
all 1774
imp 1775 89
v n20
* 1 1772
+ 1778 5
= 1777 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1776 1784
imp 1785 89
imp 1786 424
imp 1787 89
imp 1788 89
imp 309 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1770 1797
all 1798
imp 1799 89
imp 1766 1800
imp 1801 89
imp 1802 89
imp 344 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 424
imp 1812 89
imp 1813 89
imp 309 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 608 1822
all 1823
imp 1824 89
imp 603 1825
imp 1826 89
imp 1827 89
imp 344 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
* 720 396
s 1837
= 7 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 5
= 527 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
imp 1851 424
imp 1852 89
imp 1853 89
imp 309 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 520 1862
all 1863
imp 1864 89
imp 515 1865
imp 1866 89
imp 1867 89
imp 344 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 762
imp 1877 89
imp 1878 89
imp 1836 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1750 1887
all 1888
imp 520 1641
all 1890
imp 1891 89
imp 515 1892
imp 1893 89
imp 1894 89
imp 344 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 424
imp 1904 89
imp 1905 89
imp 309 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 499 1914
all 1915
imp 1916 89
imp 495 1917
imp 1918 89
imp 1919 89
imp 344 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
* 388 1777
s 1929
= 7 1930
imp 1931 89
all 1932
imp 1933 89
v n21
* 1 1930
+ 1936 5
= 1935 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1934 1942
imp 1943 89
imp 1944 424
imp 1945 89
imp 1946 89
imp 309 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 629 1955
all 1956
imp 1957 89
imp 625 1958
imp 1959 89
imp 1960 89
imp 344 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 424
imp 1970 89
imp 1971 89
imp 309 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 608 1980
all 1981
imp 1982 89
imp 603 1983
imp 1984 89
imp 1985 89
imp 344 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
* 720 527
s 1995
= 7 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 5
= 630 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 424
imp 2010 89
imp 2011 89
imp 309 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 716 2020
all 2021
imp 2022 89
imp 712 2023
imp 2024 89
imp 2025 89
imp 344 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 762
imp 2035 89
imp 2036 89
imp 1994 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 1928 2045
all 2046
all 2047
= 1777 529
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 526 2053
imp 2054 89
imp 2055 424
imp 2056 89
imp 2057 89
imp 309 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 520 2066
all 2067
imp 2068 89
imp 515 2069
imp 2070 89
imp 2071 89
imp 344 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 424
imp 2081 89
imp 2082 89
imp 309 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 499 2091
all 2092
imp 2093 89
imp 495 2094
imp 2095 89
imp 2096 89
imp 344 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
v n22
= 2106 639
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 636 2111
imp 2112 89
imp 2113 424
imp 2114 89
imp 2115 89
imp 309 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 629 2124
all 2125
imp 2126 89
imp 625 2127
imp 2128 89
imp 2129 89
imp 344 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 424
imp 2139 89
imp 2140 89
imp 309 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 608 2149
all 2150
imp 2151 89
imp 603 2152
imp 2153 89
imp 2154 89
imp 344 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
= 637 728
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 726 2168
imp 2169 89
imp 2170 424
imp 2171 89
imp 2172 89
imp 309 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 716 2181
all 2182
imp 2183 89
imp 712 2184
imp 2185 89
imp 2186 89
imp 344 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 762
imp 2196 89
imp 2197 89
imp 2163 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2105 2206
all 2207
all 2208
all 2209
spec 778 213 1363
spec 2210 127 2211
spec 2048 112 2212
spec 1889 17 2213
spec 1736 5 2214
mp 1172 2215 1363
= 112 17
= 212 365
imp 2218 89
all 2219
imp 2220 89
+ 370 127
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 383 1822
all 2230
imp 2231 89
imp 2229 2232
imp 2233 89
imp 2234 89
imp 344 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
+ 112 609
* 2244 2244
+ 2245 112
s 2246
* 2247 396
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 527 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 424
imp 2263 89
imp 2264 89
imp 309 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 520 2273
all 2274
imp 2275 89
imp 515 2276
imp 2277 89
imp 2278 89
imp 344 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 127 8
imp 2288 89
imp 2287 2289
imp 2290 89
imp 2291 89
imp 2243 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
+ 214 1
s 697
* 2301 5
s 2302
= 2300 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 213
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
= 7 1477
imp 2317 89
all 2318
imp 2319 89
imp 2320 1462
all 2321
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 89
imp 344 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
s 1477
* 2335 5
s 2336
= 345 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 112
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
= 7 363
imp 2351 89
all 2352
imp 2353 89
imp 2354 1666
all 2355
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2359 89
imp 344 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 212 502
imp 2369 89
all 2370
imp 2371 89
+ 507 127
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
s 630
* 2381 5
s 2382
= 345 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 112
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
= 7 637
imp 2397 89
all 2398
imp 2399 89
imp 2400 1955
all 2401
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 344 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 424
imp 2415 89
imp 2416 89
imp 309 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 520 2425
all 2426
imp 2427 89
imp 2380 2428
imp 2429 89
imp 2430 89
imp 344 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
+ 112 389
* 2440 2440
+ 2441 112
s 2442
* 2443 527
s 2444
= 7 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 5
= 630 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
imp 2458 424
imp 2459 89
imp 2460 89
imp 309 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 1058 2469
all 2470
imp 2471 89
imp 1054 2472
imp 2473 89
imp 2474 89
imp 344 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 762
imp 2484 89
imp 2485 89
imp 2439 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2368 2494
imp 499 1822
all 2496
imp 2497 89
imp 495 2498
imp 2499 89
imp 2500 89
imp 344 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
s 637
* 2510 5
s 2511
= 345 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 112
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
= 7 1302
imp 2526 89
all 2527
imp 2528 89
* 388 1935
s 2530
= 7 2531
imp 2532 89
all 2533
imp 2534 89
* 1 2531
+ 2536 5
= 2106 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 424
imp 2545 89
imp 2546 89
imp 309 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2529 2555
all 2556
imp 2557 89
imp 2525 2558
imp 2559 89
imp 2560 89
imp 344 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 424
imp 2570 89
imp 2571 89
imp 309 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 608 2580
all 2581
imp 2582 89
imp 603 2583
imp 2584 89
imp 2585 89
imp 344 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
* 720 630
s 2595
= 7 2596
imp 2597 89
all 2598
imp 2599 89
* 1 2596
+ 2601 5
= 637 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
imp 2609 424
imp 2610 89
imp 2611 89
imp 309 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 629 2620
all 2621
imp 2622 89
imp 625 2623
imp 2624 89
imp 2625 89
imp 344 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 762
imp 2635 89
imp 2636 89
imp 2594 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2509 2645
all 2646
imp 520 1955
all 2648
imp 2649 89
imp 515 2650
imp 2651 89
imp 2652 89
imp 344 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 424
imp 2662 89
imp 2663 89
imp 309 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 499 2672
all 2673
imp 2674 89
imp 495 2675
imp 2676 89
imp 2677 89
imp 344 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
* 388 2106
s 2687
= 7 2688
imp 2689 89
all 2690
imp 2691 89
v n23
* 1 2688
+ 2694 5
= 2693 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2692 2700
imp 2701 89
imp 2702 424
imp 2703 89
imp 2704 89
imp 309 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 629 2713
all 2714
imp 2715 89
imp 625 2716
imp 2717 89
imp 2718 89
imp 344 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 424
imp 2728 89
imp 2729 89
imp 309 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 608 2738
all 2739
imp 2740 89
imp 603 2741
imp 2742 89
imp 2743 89
imp 344 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
* 720 637
s 2753
= 7 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 5
= 1302 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 424
imp 2768 89
imp 2769 89
imp 309 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 716 2778
all 2779
imp 2780 89
imp 712 2781
imp 2782 89
imp 2783 89
imp 344 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 762
imp 2793 89
imp 2794 89
imp 2752 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2686 2803
all 2804
all 2805
= 2106 529
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 526 2811
imp 2812 89
imp 2813 424
imp 2814 89
imp 2815 89
imp 309 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 520 2824
all 2825
imp 2826 89
imp 515 2827
imp 2828 89
imp 2829 89
imp 344 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 424
imp 2839 89
imp 2840 89
imp 309 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 499 2849
all 2850
imp 2851 89
imp 495 2852
imp 2853 89
imp 2854 89
imp 344 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
v n24
= 2864 639
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 636 2869
imp 2870 89
imp 2871 424
imp 2872 89
imp 2873 89
imp 309 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 629 2882
all 2883
imp 2884 89
imp 625 2885
imp 2886 89
imp 2887 89
imp 344 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 424
imp 2897 89
imp 2898 89
imp 309 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 608 2907
all 2908
imp 2909 89
imp 603 2910
imp 2911 89
imp 2912 89
imp 344 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
= 1621 728
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 726 2926
imp 2927 89
imp 2928 424
imp 2929 89
imp 2930 89
imp 309 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 716 2939
all 2940
imp 2941 89
imp 712 2942
imp 2943 89
imp 2944 89
imp 344 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 762
imp 2954 89
imp 2955 89
imp 2921 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2863 2964
all 2965
all 2966
all 2967
spec 778 604 1363
spec 2968 587 2969
spec 2806 213 2970
spec 2647 127 2971
spec 2495 17 2972
mp 2334 2973 1363
= 127 112
= 213 127
= 587 1
+ 112 17
+ 127 112
= 2979 1
= 1 213
refl 127
law 2982
subst 2981 127 8 1363 2983
+ 1 112
= 2985 18
= 1 127
+ 588 1
= 2988 365
imp 2989 89
all 2990
imp 2991 89
+ 370 587
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 3000 2232
imp 3001 89
imp 3002 89
imp 344 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
+ 697 1
= 3012 502
imp 3013 89
all 3014
imp 3015 89
+ 507 604
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 3024 2428
imp 3025 89
imp 3026 89
imp 344 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 515 2428
imp 3036 89
imp 3037 89
imp 344 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 127 1
imp 3046 3047
imp 3035 3048
= 212 1041
imp 3050 89
all 3051
imp 3052 89
+ 1046 127
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 1058 2580
all 3062
imp 3063 89
imp 3061 3064
imp 3065 89
imp 3066 89
imp 344 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 1054 3064
imp 3076 89
imp 3077 89
imp 344 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 104
imp 3075 3087
all 3088
spec 3089 112 1363
spec 3049 5 3090
mp 3011 3091 1363
mp 2243 3092 1363
refl 112
law 3094
subst 2987 112 5 3093 3095
= 25 18
= 1 112
= 2300 502
imp 3099 89
all 3100
imp 3101 89
+ 507 213
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 2276
imp 3111 89
imp 3112 89
imp 344 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 2988 1041
imp 3122 89
all 3123
imp 3124 89
+ 1046 587
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 2472
imp 3134 89
imp 3135 89
imp 344 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 112 1
imp 2483 3145
imp 3144 3146
= 212 612
imp 3148 89
all 3149
imp 3150 89
+ 617 127
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
+ 112 396
* 3160 3160
+ 3161 112
s 3162
* 3163 630
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 637 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 424
imp 3179 89
imp 3180 89
imp 309 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 629 3189
all 3190
imp 3191 89
imp 3159 3192
imp 3193 89
imp 3194 89
imp 344 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 625 3192
imp 3204 89
imp 3205 89
imp 344 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 104
imp 3203 3215
all 3216
+ 112 527
* 3218 3218
+ 3219 112
s 3220
* 3221 637
s 3222
= 7 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 5
= 1302 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 424
imp 3237 89
imp 3238 89
imp 309 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 967 3247
all 3248
imp 3249 89
imp 963 3250
imp 3251 89
imp 3252 89
imp 344 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 1019 3250
imp 3262 89
imp 3263 89
imp 344 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 104
imp 3261 3273
all 3274
all 3275
* 720 1302
s 3277
= 7 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 5
= 1621 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 424
imp 3292 89
imp 3293 89
imp 309 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 967 3302
all 3303
imp 3304 89
imp 963 3305
imp 3306 89
imp 3307 89
imp 344 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 1019 3305
imp 3317 89
imp 3318 89
imp 344 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 104
imp 3316 3328
all 3329
all 3330
all 3331
= 1777 975
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 973 3337
imp 3338 89
imp 3339 424
imp 3340 89
imp 3341 89
imp 309 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 967 3350
all 3351
imp 3352 89
imp 963 3353
imp 3354 89
imp 3355 89
imp 344 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 1019 3353
imp 3365 89
imp 3366 89
imp 344 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 104
imp 3364 3376
all 3377
all 3378
all 3379
all 3380
spec 1037 362 1363
spec 3381 384 3382
spec 3332 587 3383
spec 3276 604 3384
spec 3217 17 3385
spec 3147 1 3386
mp 3121 3387 1363
mp 2287 3388 1363
refl 17
law 3390
subst 3098 17 1 3389 3391
refl 8
law 3393
subst 3097 1 17 3392 3394
subst 2986 5 112 3096 3395
subst 2980 8 127 2984 3396
subst 2977 2978 127 3397 1363
intro 3398
mp 2288 1363 1363
intro 3400
intro 3401
mp 2290 1363 3402
intro 3403
dne 3404
mp 2288 3399 3405
intro 3406
mp 2287 1363 1363
intro 3408
intro 3409
mp 2290 1363 3410
intro 3411
dne 3412
mp 2287 3407 3413
intro 3414
mp 2291 1363 1363
intro 3416
intro 3417
mp 2293 1363 3418
intro 3419
dne 3420
mp 2291 3415 3421
intro 3422
mp 2243 1363 1363
intro 3424
intro 3425
mp 2293 1363 3426
intro 3427
dne 3428
mp 2243 3423 3429
intro 3430
mp 2294 3431 1363
mp 2976 1363 3432
intro 3433
gen 3434
mp 2296 1363 3435
intro 3436
dne 3437
mp 2975 1363 3438
intro 3439
gen 3440
mp 2299 2974 3441
intro 3442
dne 3443
intro 3444
mp 1537 1363 1363
intro 3446
intro 3447
mp 1539 1363 3448
intro 3449
dne 3450
mp 1537 3445 3451
intro 3452
mp 1536 1363 1363
intro 3454
intro 3455
mp 1539 1363 3456
intro 3457
dne 3458
mp 1536 3453 3459
intro 3460
mp 1540 1363 1363
intro 3462
intro 3463
mp 1542 1363 3464
intro 3465
dne 3466
mp 1540 3461 3467
intro 3468
mp 1476 1363 1363
intro 3470
intro 3471
mp 1542 1363 3472
intro 3473
dne 3474
mp 1476 3469 3475
intro 3476
mp 1543 3477 1363
mp 2217 1363 3478
intro 3479
gen 3480
mp 1545 1363 3481
intro 3482
dne 3483
mp 37 1363 3484
intro 3485
gen 3486
mp 1548 2216 3487
intro 3488
dne 3489
intro 3490
intro 3491
gen 3492
gen 3493
intro 3494
gen 3495
mp 1201 1379 3496
gen 3497
gen 3498
gen 3499
intro 3500
imp 1158 993
all 3502
imp 3503 89
imp 1154 3504
imp 3505 89
imp 3506 89
imp 344 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 1184 3504
imp 3516 89
imp 3517 89
imp 344 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 104
imp 3515 3527
all 3528
all 3529
imp 1034 3530
all 3531
imp 361 854
all 3533
imp 3534 89
imp 1213 3535
imp 3536 89
imp 3537 89
imp 344 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 357 3535
imp 3547 89
imp 3548 89
imp 344 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 104
imp 3546 3558
all 3559
all 3560
ind 1034
imp 361 993
all 3563
imp 3564 89
imp 357 3565
imp 3566 89
imp 3567 89
imp 344 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 174
* 783 516
s 3578
= 7 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 5
= 609 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
imp 3592 424
imp 3593 89
imp 3594 89
imp 309 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 361 3603
all 3604
imp 3605 89
imp 357 3606
imp 3607 89
imp 3608 89
imp 344 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 174
all 3618
= 389 791
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 789 3624
imp 3625 89
imp 3626 424
imp 3627 89
imp 3628 89
imp 309 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 361 3637
all 3638
imp 3639 89
imp 357 3640
imp 3641 89
imp 3642 89
imp 344 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 174
all 3652
all 3653
spec 827 127 1363
spec 3654 112 3655
spec 3619 17 3656
spec 3577 1 3657
mp 3557 3658 1363
subst 1245 1 0 3659 1370
spec 3577 5 3657
mp 3546 3661 1363
subst 1244 0 1 3660 3662
intro 3663
intro 3664
gen 3665
gen 3666
mp 3561 3562 3667
* 1684 609
s 3669
= 7 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 5
= 389 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 424
imp 3684 89
imp 3685 89
imp 309 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 716 3694
all 3695
imp 3696 89
imp 1391 3697
imp 3698 89
imp 3699 89
imp 344 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
+ 213 587
* 3709 3709
+ 3710 213
s 3711
* 3712 604
s 3713
= 7 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 5
= 384 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
imp 3727 1538
imp 3728 89
imp 3729 89
imp 3708 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 1568 898
all 3738
imp 3739 89
imp 1564 3740
imp 3741 89
imp 3742 89
imp 344 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
* 2247 389
s 3752
= 7 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 5
= 396 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
imp 3766 424
imp 3767 89
imp 3768 89
imp 309 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 1496 3777
all 3778
imp 3779 89
imp 1594 3780
imp 3781 89
imp 3782 89
imp 344 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
+ 587 604
* 3792 3792
+ 3793 587
s 3794
* 3795 384
s 3796
= 7 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 5
= 362 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
imp 3810 762
imp 3811 89
imp 3812 89
imp 3791 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3751 3821
imp 499 3694
all 3823
imp 3824 89
imp 495 3825
imp 3826 89
imp 3827 89
imp 344 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
* 2443 396
s 3837
= 7 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 5
= 527 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
imp 3851 424
imp 3852 89
imp 3853 89
imp 309 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 608 3862
all 3863
imp 3864 89
imp 603 3865
imp 3866 89
imp 3867 89
imp 344 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
+ 127 384
* 3877 3877
+ 3878 127
s 3879
* 3880 362
s 3881
= 7 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 5
= 379 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
imp 3895 762
imp 3896 89
imp 3897 89
imp 3876 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3836 3906
all 3907
imp 499 435
all 3909
imp 3910 89
imp 495 3911
imp 3912 89
imp 3913 89
imp 344 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
* 872 527
s 3923
= 7 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 5
= 630 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
imp 3937 424
imp 3938 89
imp 3939 89
imp 309 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 608 3948
all 3949
imp 3950 89
imp 603 3951
imp 3952 89
imp 3953 89
imp 344 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
* 916 379
s 3963
= 7 3964
imp 3965 89
all 3966
imp 3967 89
* 1 3964
+ 3969 5
= 516 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3968 3975
imp 3976 89
imp 3977 762
imp 3978 89
imp 3979 89
imp 3962 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3922 3988
all 3989
all 3990
= 527 836
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 834 3996
imp 3997 89
imp 3998 424
imp 3999 89
imp 4000 89
imp 309 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 499 4009
all 4010
imp 4011 89
imp 495 4012
imp 4013 89
imp 4014 89
imp 344 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 637 880
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 878 4028
imp 4029 89
imp 4030 424
imp 4031 89
imp 4032 89
imp 309 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 608 4041
all 4042
imp 4043 89
imp 603 4044
imp 4045 89
imp 4046 89
imp 344 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
= 609 924
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 922 4060
imp 4061 89
imp 4062 762
imp 4063 89
imp 4064 89
imp 4055 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4023 4073
all 4074
all 4075
all 4076
spec 947 213 1363
spec 4077 127 4078
spec 3991 112 4079
spec 3908 17 4080
spec 3822 5 4081
mp 3515 4082 1363
imp 383 3862
all 4084
imp 4085 89
imp 2229 4086
imp 4087 89
imp 4088 89
imp 344 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
+ 604 384
* 4098 4098
+ 4099 604
s 4100
* 4101 362
s 4102
= 7 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 5
= 379 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 2289
imp 4117 89
imp 4118 89
imp 4097 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 2320 3694
all 4127
imp 4128 89
imp 2316 4129
imp 4130 89
imp 4131 89
imp 344 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2354 3777
all 4141
imp 4142 89
imp 2350 4143
imp 4144 89
imp 4145 89
imp 344 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
* 3163 527
s 4155
= 7 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 5
= 630 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 424
imp 4170 89
imp 4171 89
imp 309 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 520 4180
all 4181
imp 4182 89
imp 2380 4183
imp 4184 89
imp 4185 89
imp 344 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
+ 384 362
* 4195 4195
+ 4196 384
s 4197
* 4198 379
s 4199
= 7 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 5
= 516 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 762
imp 4214 89
imp 4215 89
imp 4194 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4154 4224
imp 499 3862
all 4226
imp 4227 89
imp 495 4228
imp 4229 89
imp 4230 89
imp 344 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
* 3221 630
s 4240
= 7 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 5
= 637 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 424
imp 4255 89
imp 4256 89
imp 309 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 608 4265
all 4266
imp 4267 89
imp 603 4268
imp 4269 89
imp 4270 89
imp 344 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
+ 127 379
* 4280 4280
+ 4281 127
s 4282
* 4283 516
s 4284
= 7 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 5
= 609 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
imp 4298 762
imp 4299 89
imp 4300 89
imp 4279 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4239 4309
all 4310
imp 499 1084
all 4312
imp 4313 89
imp 495 4314
imp 4315 89
imp 4316 89
imp 344 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
* 872 637
s 4326
= 7 4327
imp 4328 89
all 4329
imp 4330 89
* 1 4327
+ 4332 5
= 1302 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4331 4338
imp 4339 89
imp 4340 424
imp 4341 89
imp 4342 89
imp 309 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 608 4351
all 4352
imp 4353 89
imp 603 4354
imp 4355 89
imp 4356 89
imp 344 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
* 916 609
s 4366
= 7 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 5
= 389 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 762
imp 4381 89
imp 4382 89
imp 4365 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4325 4391
all 4392
all 4393
= 637 836
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 834 4399
imp 4400 89
imp 4401 424
imp 4402 89
imp 4403 89
imp 309 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 499 4412
all 4413
imp 4414 89
imp 495 4415
imp 4416 89
imp 4417 89
imp 344 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
= 1621 880
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 878 4431
imp 4432 89
imp 4433 424
imp 4434 89
imp 4435 89
imp 309 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 608 4444
all 4445
imp 4446 89
imp 603 4447
imp 4448 89
imp 4449 89
imp 344 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
= 396 924
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 922 4463
imp 4464 89
imp 4465 762
imp 4466 89
imp 4467 89
imp 4458 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4426 4476
all 4477
all 4478
all 4479
spec 947 604 1363
spec 4480 587 4481
spec 4394 213 4482
spec 4311 127 4483
spec 4225 17 4484
mp 4140 4485 1363
imp 3000 4086
imp 4487 89
imp 4488 89
imp 344 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 3024 4183
imp 4498 89
imp 4499 89
imp 344 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 515 4183
imp 4509 89
imp 4510 89
imp 344 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 3047
imp 4508 4520
imp 1058 4265
all 4522
imp 4523 89
imp 3061 4524
imp 4525 89
imp 4526 89
imp 344 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 1054 4524
imp 4536 89
imp 4537 89
imp 344 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 104
imp 4535 4547
all 4548
spec 4549 112 1363
spec 4521 5 4550
mp 4497 4551 1363
mp 4097 4552 1363
subst 2987 112 5 4553 3095
= 345 4103
imp 4555 89
all 4556
imp 4557 89
+ 4108 112
= 379 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
= 212 4200
imp 4567 89
all 4568
imp 4569 89
+ 4205 127
= 516 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4213 3145
imp 4578 4579
+ 362 379
* 4581 4581
+ 4582 362
s 4583
* 4584 516
s 4585
= 160 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 17
= 609 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
= 7 4586
imp 4600 89
all 4601
imp 4602 89
+ 4591 5
= 609 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 104
imp 4599 4612
all 4613
* 234 609
s 4615
= 160 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 17
= 389 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
= 7 4616
imp 4630 89
all 4631
imp 4632 89
+ 4621 5
= 389 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 104
imp 4629 4642
all 4643
all 4644
= 396 302
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 300 4650
imp 4651 89
= 396 314
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 313 4657
imp 4658 89
imp 4659 104
imp 4652 4660
all 4661
all 4662
all 4663
spec 327 362 1363
spec 4664 384 4665
spec 4645 3794 4666
spec 4614 17 4667
spec 4580 1 4668
mp 4566 4669 1363
mp 4116 4670 1363
subst 3098 17 1 4671 3391
subst 3097 1 17 4672 3394
subst 2986 5 112 4554 4673
subst 2980 8 127 2984 4674
subst 2977 2978 127 4675 1363
intro 4676
mp 4117 1363 3402
intro 4678
dne 4679
mp 2288 4677 4680
intro 4681
mp 4116 1363 1363
intro 4683
intro 4684
mp 4117 1363 4685
intro 4686
dne 4687
mp 4116 4682 4688
intro 4689
mp 4118 1363 1363
intro 4691
intro 4692
mp 4120 1363 4693
intro 4694
dne 4695
mp 4118 4690 4696
intro 4697
mp 4097 1363 1363
intro 4699
intro 4700
mp 4120 1363 4701
intro 4702
dne 4703
mp 4097 4698 4704
intro 4705
mp 4121 4706 1363
mp 2976 1363 4707
intro 4708
gen 4709
mp 4123 1363 4710
intro 4711
dne 4712
mp 2975 1363 4713
intro 4714
gen 4715
mp 4126 4486 4716
intro 4717
dne 4718
intro 4719
mp 3728 1363 3448
intro 4721
dne 4722
mp 1537 4720 4723
intro 4724
mp 3727 1363 1363
intro 4726
intro 4727
mp 3728 1363 4728
intro 4729
dne 4730
mp 3727 4725 4731
intro 4732
mp 3729 1363 1363
intro 4734
intro 4735
mp 3731 1363 4736
intro 4737
dne 4738
mp 3729 4733 4739
intro 4740
mp 3708 1363 1363
intro 4742
intro 4743
mp 3731 1363 4744
intro 4745
dne 4746
mp 3708 4741 4747
intro 4748
mp 3732 4749 1363
mp 2217 1363 4750
intro 4751
gen 4752
mp 3734 1363 4753
intro 4754
dne 4755
mp 37 1363 4756
intro 4757
gen 4758
mp 3737 4083 4759
intro 4760
dne 4761
intro 4762
intro 4763
gen 4764
gen 4765
intro 4766
gen 4767
mp 3532 3668 4768
gen 4769
gen 4770
gen 4771
mp 1038 3501 4772
intro 4773
imp 3737 89
imp 3810 2289
imp 4776 89
imp 4777 89
imp 3791 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
* 588 112
s 4787
= 160 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 17
= 127 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
* 1549 112
s 4802
= 407 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 18
= 127 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 89
imp 3810 4817
imp 4818 89
imp 4819 89
imp 4801 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
= 212 211
imp 4828 89
all 4829
imp 4830 89
spec 855 112 1363
spec 92 234 1363
mp 4831 4832 4833
= 213 8
imp 4835 89
imp 4116 4836
imp 4837 89
imp 4838 89
imp 4097 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
= 587 8
imp 4848 89
imp 4213 4849
imp 4850 89
imp 4851 89
imp 4194 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 2300 365
imp 4861 89
all 4862
imp 4863 89
+ 370 213
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 4872 4086
imp 4873 89
imp 4874 89
imp 344 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 213 25
imp 4884 89
imp 4116 4885
imp 4886 89
imp 4887 89
imp 4883 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
spec 4858 5 1363
spec 4891 1 1363
= 213 337
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 335 4900
imp 4901 89
= 213 705
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 703 4907
imp 4908 89
= 384 302
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 300 4914
imp 4915 89
= 384 416
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 414 4921
imp 4922 89
imp 4923 89
imp 3683 4924
imp 4925 89
imp 4926 89
imp 4916 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 716 4935
all 4936
imp 4937 89
imp 4909 4938
imp 4939 89
imp 4940 89
imp 4902 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
spec 3789 112 1363
* 51 112
s 4948
= 329 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 0
= 127 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
* 234 587
s 4963
= 160 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 17
= 604 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
* 408 587
s 4978
= 407 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 18
= 604 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 89
imp 887 4993
imp 4994 89
imp 4995 89
imp 4977 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 608 5004
all 5005
imp 5006 89
imp 4801 5007
imp 5008 89
imp 5009 89
imp 4962 5010
imp 5011 89
spec 4944 17 1363
mp 4962 1363 1363
mp 4801 1363 1363
* 234 604
s 5016
= 160 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 17
= 384 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
* 408 604
s 5031
= 407 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 18
= 384 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
imp 5045 89
imp 3683 5046
imp 5047 89
imp 5048 89
imp 5030 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 2320 5057
spec 5058 1 1363
+ 604 1
= 5060 697
imp 5061 89
all 5062
imp 5063 89
= 160 384
imp 5065 89
all 5066
imp 5067 89
+ 384 1
= 5069 5
imp 5070 89
all 5071
imp 5072 89
imp 5073 195
imp 5068 5074
= 345 17
imp 5076 89
all 5077
imp 5078 89
= 345 5
imp 5080 89
all 5081
imp 5082 89
imp 108 5083
imp 5079 5084
all 5085
spec 125 176 1363
spec 5086 587 5087
spec 5075 588 5088
mp 608 5089 1363
spec 102 587 1363
mp 5064 5090 5091
mp 1568 5059 5092
intro 5093
gen 5094
mp 5006 5015 5095
intro 5096
mp 5009 5014 5097
intro 5098
mp 5012 5013 5099
intro 5100
mp 4946 4947 5101
intro 5102
mp 3791 1363 5103
mp 3810 1363 1363
= 2300 4803
imp 5106 89
all 5107
imp 5108 89
+ 4808 213
= 127 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
* 2301 127
s 5118
= 2988 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 587
= 213 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
= 7 5119
imp 5133 89
all 5134
imp 5135 89
+ 5124 5
= 213 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
= 213 1
imp 5144 5145
imp 5132 5146
* 2335 213
s 5148
= 160 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 17
= 587 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
= 7 5149
imp 5163 89
all 5164
imp 5165 89
+ 5154 5
= 587 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5166 5172
imp 5173 89
imp 5174 104
imp 5162 5175
all 5176
= 7 4964
imp 5178 89
all 5179
imp 5180 89
+ 4969 5
= 604 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 104
imp 4977 5190
all 5191
all 5192
= 384 314
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 313 5198
imp 5199 89
imp 5200 104
imp 4916 5201
all 5202
all 5203
all 5204
spec 327 112 1363
spec 5205 17 5206
spec 5193 214 5207
spec 5177 127 5208
spec 5147 8 5209
mp 5117 5210 1363
mp 4816 5211 1363
mp 2288 5105 5212
intro 5213
mp 4777 5104 5214
intro 5215
mp 4780 4895 5216
intro 5217
mp 4893 4894 5218
intro 5219
intro 5220
mp 4816 1363 1363
intro 5222
intro 5223
mp 4818 1363 5224
intro 5225
dne 5226
mp 4816 5221 5227
intro 5228
intro 5105
intro 5230
mp 4818 1363 5231
intro 5232
dne 5233
mp 3810 5229 5234
intro 5235
mp 4819 1363 1363
intro 5237
intro 5238
mp 4821 1363 5239
intro 5240
dne 5241
mp 4819 5236 5242
intro 5243
intro 5015
intro 5245
mp 4821 1363 5246
intro 5247
dne 5248
mp 4801 5244 5249
intro 5250
mp 4822 5251 1363
mp 4860 1363 5252
intro 5253
gen 5254
mp 4824 1363 5255
intro 5256
dne 5257
mp 4847 1363 5258
intro 5259
gen 5260
mp 4827 4834 5261
intro 5262
dne 5263
intro 5264
mp 856 1363 1363
intro 5266
intro 5267
mp 858 1363 5268
intro 5269
dne 5270
mp 856 5265 5271
intro 5272
mp 495 1363 1363
intro 5274
intro 5275
mp 858 1363 5276
intro 5277
dne 5278
mp 495 5273 5279
intro 5280
mp 859 1363 1363
intro 5282
intro 5283
mp 861 1363 5284
intro 5285
dne 5286
mp 859 5281 5287
intro 5288
mp 344 1363 1363
intro 5290
intro 5291
mp 861 1363 5292
intro 5293
dne 5294
mp 344 5289 5295
intro 5296
mp 862 5297 1363
mp 4786 1363 5298
intro 5299
gen 5300
mp 864 1363 5301
intro 5302
dne 5303
mp 4775 1363 5304
intro 5305
gen 5306
mp 867 1363 5307
intro 5308
dne 5309
intro 5310
gen 5311
gen 5312
gen 5313
gen 5314
gen 5315
mp 948 4774 5316
intro 5317
= 5 0
= 17 0
* 51 17
s 5321
= 212 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 127
= 112 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
= 7 5322
imp 5336 89
all 5337
imp 5338 89
+ 5327 5
= 112 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 3145
imp 5335 5348
= 160 4949
imp 5350 89
all 5351
imp 5352 89
+ 4954 17
= 127 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
= 7 4949
imp 5362 89
all 5363
imp 5364 89
+ 4954 5
= 127 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
imp 5373 104
imp 5361 5374
all 5375
= 587 302
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 300 5381
imp 5382 89
= 587 314
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 313 5388
imp 5389 89
imp 5390 104
imp 5383 5391
all 5392
all 5393
all 5394
spec 327 5 1363
spec 5395 1 5396
spec 325 0 5397
spec 5376 17 5398
spec 5349 0 5399
mp 357 5400 1363
mp 344 5401 1363
intro 5402
mp 811 1363 1363
intro 5404
intro 5405
mp 813 1363 5406
intro 5407
dne 5408
mp 811 5403 5409
intro 5410
mp 357 1363 1363
intro 5412
intro 5413
mp 813 1363 5414
intro 5415
dne 5416
mp 357 5411 5417
intro 5418
mp 814 1363 1363
intro 5420
intro 5421
mp 816 1363 5422
intro 5423
dne 5424
mp 814 5419 5425
intro 5426
mp 816 1363 5292
intro 5428
dne 5429
mp 344 5427 5430
intro 5431
mp 817 5432 1363
mp 5320 1363 5433
intro 5434
gen 5435
mp 819 1363 5436
intro 5437
dne 5438
mp 5319 1363 5439
intro 5440
gen 5441
mp 822 1363 5442
intro 5443
dne 5444
intro 5445
gen 5446
gen 5447
gen 5448
gen 5449
mp 828 5318 5450
intro 5451
imp 1548 89
imp 1724 2289
imp 5454 89
imp 5455 89
imp 1680 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 1724 4817
imp 5465 89
imp 5466 89
imp 4801 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
spec 573 112 1363
mp 4831 5475 4833
imp 2287 4836
imp 5477 89
imp 5478 89
imp 2243 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 2483 4849
imp 5488 89
imp 5489 89
imp 2439 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 4872 2232
imp 5499 89
imp 5500 89
imp 344 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 2287 4885
imp 5510 89
imp 5511 89
imp 5509 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
spec 5496 5 1363
spec 5515 1 1363
imp 1451 4924
imp 5520 89
imp 5521 89
imp 4916 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 716 5530
all 5531
imp 5532 89
imp 4909 5533
imp 5534 89
imp 5535 89
imp 4902 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
spec 1678 112 1363
imp 671 4993
imp 5543 89
imp 5544 89
imp 4977 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 608 5553
all 5554
imp 5555 89
imp 4801 5556
imp 5557 89
imp 5558 89
imp 4962 5559
imp 5560 89
spec 5539 17 1363
imp 1451 5046
imp 5563 89
imp 5564 89
imp 5030 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 2320 5573
spec 5574 1 1363
mp 1568 5575 5092
intro 5576
gen 5577
mp 5555 5015 5578
intro 5579
mp 5558 5014 5580
intro 5581
mp 5561 5562 5582
intro 5583
mp 5541 5542 5584
intro 5585
mp 1680 1363 5586
mp 1724 1363 1363
mp 2288 5588 5212
intro 5589
mp 5455 5587 5590
intro 5591
mp 5458 5519 5592
intro 5593
mp 5517 5518 5594
intro 5595
intro 5596
mp 5465 1363 5224
intro 5598
dne 5599
mp 4816 5597 5600
intro 5601
intro 5588
intro 5603
mp 5465 1363 5604
intro 5605
dne 5606
mp 1724 5602 5607
intro 5608
mp 5466 1363 1363
intro 5610
intro 5611
mp 5468 1363 5612
intro 5613
dne 5614
mp 5466 5609 5615
intro 5616
mp 5468 1363 5246
intro 5618
dne 5619
mp 4801 5617 5620
intro 5621
mp 5469 5622 1363
mp 5498 1363 5623
intro 5624
gen 5625
mp 5471 1363 5626
intro 5627
dne 5628
mp 5487 1363 5629
intro 5630
gen 5631
mp 5474 5476 5632
intro 5633
dne 5634
intro 5635
mp 574 1363 1363
intro 5637
intro 5638
mp 576 1363 5639
intro 5640
dne 5641
mp 574 5636 5642
intro 5643
mp 576 1363 5276
intro 5645
dne 5646
mp 495 5644 5647
intro 5648
mp 577 1363 1363
intro 5650
intro 5651
mp 579 1363 5652
intro 5653
dne 5654
mp 577 5649 5655
intro 5656
mp 579 1363 5292
intro 5658
dne 5659
mp 344 5657 5660
intro 5661
mp 580 5662 1363
mp 5464 1363 5663
intro 5664
gen 5665
mp 582 1363 5666
intro 5667
dne 5668
mp 5453 1363 5669
intro 5670
gen 5671
mp 585 1363 5672
intro 5673
dne 5674
intro 5675
gen 5676
gen 5677
gen 5678
gen 5679
gen 5680
mp 779 5452 5681
intro 5682
mp 462 1363 1363
intro 5684
intro 5685
mp 464 1363 5686
intro 5687
dne 5688
mp 462 5403 5689
intro 5690
mp 464 1363 5414
intro 5692
dne 5693
mp 357 5691 5694
intro 5695
mp 465 1363 1363
intro 5697
intro 5698
mp 467 1363 5699
intro 5700
dne 5701
mp 465 5696 5702
intro 5703
mp 467 1363 5292
intro 5705
dne 5706
mp 344 5704 5707
intro 5708
mp 468 5709 1363
mp 5320 1363 5710
intro 5711
gen 5712
mp 470 1363 5713
intro 5714
dne 5715
mp 5319 1363 5716
intro 5717
gen 5718
mp 473 1363 5719
intro 5720
dne 5721
intro 5722
gen 5723
gen 5724
gen 5725
gen 5726
mp 479 5683 5727
intro 5728
* 296 1
+ 5730 5
= 5731 213
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 313 5736
imp 5737 89
+ 5730 17
= 5739 213
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 300 5744
imp 5745 89
* 211 213
s 5747
= 345 5748
imp 5749 89
all 5750
imp 5751 89
* 5748 1
+ 5753 112
= 5754 587
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
= 7 5748
imp 5762 89
all 5763
imp 5764 89
+ 5753 5
= 5766 587
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 1244
imp 5761 5774
* 214 587
s 5776
= 160 5777
imp 5778 89
all 5779
imp 5780 89
* 5777 1
+ 5782 17
= 5783 604
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
= 7 5777
imp 5791 89
all 5792
imp 5793 89
+ 5782 5
= 5795 604
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 104
imp 5790 5803
all 5804
= 240 384
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 238 5810
imp 5811 89
= 252 384
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 251 5817
imp 5818 89
imp 5819 104
imp 5812 5820
all 5821
all 5822
spec 264 127 1363
spec 5823 266 5824
spec 5805 5 5825
spec 5775 1 5826
* 1 5748
+ 5828 5
= 587 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5765 5834
imp 5835 89
imp 5836 5773
* 159 587
s 5838
= 7 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 5
= 604 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
* 5839 1
+ 5853 5
= 5854 604
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5843 5859
imp 5860 89
imp 5852 5861
all 5862
= 384 273
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 271 5868
imp 5869 89
= 282 384
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 271 5875
imp 5876 89
imp 5870 5877
all 5878
all 5879
spec 293 127 1363
spec 5880 112 5881
spec 5863 17 5882
spec 5837 5 5883
mp 309 5884 1363
mp 5746 5827 5885
spec 5837 1 5883
mp 321 5887 1363
mp 5738 5886 5888
intro 5889
intro 5890
gen 5891
gen 5892
gen 5893
gen 5894
gen 5895
mp 328 5729 5896
intro 5897
mp 271 1363 1363
intro 5899
intro 5900
mp 279 1363 5901
intro 5902
dne 5903
mp 271 1363 5904
mp 277 1363 1363
intro 5906
intro 5907
mp 279 1363 5908
intro 5909
dne 5910
spec 5741 1 1363
* 296 5
+ 5913 17
= 5914 1
subst 2981 127 273 1363 2983
= 5914 42
= 5730 301
spec 66 267 1363
spec 5918 1 5919
refl 282
law 5921
subst 5917 281 272 5920 5922
subst 5915 273 127 5916 5923
mp 283 5912 5924
intro 5925
mp 5743 1363 5926
intro 5927
gen 5928
mp 276 5911 5929
intro 5930
dne 5931
mp 286 5905 5932
intro 5933
intro 5934
gen 5935
gen 5936
gen 5937
gen 5938
mp 294 5898 5939
intro 5940
imp 224 89
all 5942
+ 219 17
= 220 5944
+ 1 127
= 5946 2985
imp 5947 2975
+ 1 213
= 5949 13
= 213 5
imp 5950 5951
all 5952
spec 46 112 1363
spec 5953 17 5954
spec 5948 219 5955
* 214 17
+ 5957 127
= 5958 1
* 214 1
+ 5960 112
+ 5957 112
= 5961 5962
= 1 17
= 8 112
imp 5965 89
all 5966
imp 5967 89
imp 5968 1244
imp 121 5969
spec 202 5 1363
spec 5970 1 5971
= 345 214
imp 5973 89
all 5974
imp 5975 89
= 212 588
imp 5977 89
all 5978
imp 5979 89
+ 949 112
= 5981 587
+ 5960 127
= 5983 587
imp 5984 187
imp 5982 5985
imp 5980 5986
= 2300 697
imp 5988 89
all 5989
imp 5990 89
+ 589 127
= 5992 604
* 588 1
+ 5994 213
= 5995 604
imp 5996 187
imp 5993 5997
imp 5991 5998
all 5999
= 2988 1477
imp 6001 89
all 6002
imp 6003 89
+ 698 213
= 6005 384
* 697 1
+ 6007 17
= 6008 384
imp 6009 187
imp 6006 6010
imp 6004 6011
all 6012
all 6013
= 212 363
imp 6015 89
all 6016
imp 6017 89
+ 1478 112
= 6019 362
* 1477 1
+ 6021 17
= 6022 362
imp 6023 187
imp 6020 6024
imp 6018 6025
all 6026
all 6027
all 6028
= 220 379
= 223 379
imp 6031 187
imp 6030 6032
imp 218 6033
all 6034
all 6035
all 6036
all 6037
spec 232 213 1363
spec 6038 127 6039
spec 6029 17 6040
spec 6014 112 6041
spec 6000 1 6042
spec 5987 5 6043
mp 5976 6044 1363
mp 224 6045 1363
mp 221 6046 1363
mp 108 5972 6047
= 2300 588
imp 6049 89
all 6050
imp 6051 89
= 5958 587
= 5961 587
imp 6054 5968
imp 6053 6055
imp 6052 6056
= 2988 697
imp 6058 89
all 6059
imp 6060 89
+ 589 213
= 6062 604
+ 5994 127
= 6064 604
imp 6065 187
imp 6063 6066
imp 6061 6067
all 6068
= 3012 1477
imp 6070 89
all 6071
imp 6072 89
+ 698 587
= 6074 384
imp 6075 6010
imp 6073 6076
all 6077
all 6078
spec 6029 112 6040
spec 6079 17 6080
spec 6069 5 6081
spec 6057 1 6082
mp 218 6083 1363
mp 221 6084 1363
mp 224 6085 1363
mp 187 6048 6086
refl 5
law 6088
subst 5964 5 1 6087 6089
subst 1245 1 5 6090 1370
refl 5944
law 6092
subst 5963 5 1 6091 6093
= 1 5981
refl 223
law 6096
subst 6095 223 213 1363 6097
subst 2977 223 5944 6094 6098
subst 5959 213 5944 6099 1363
mp 5945 5956 6100
mp 2217 1363 6101
intro 6102
gen 6103
mp 5943 1363 6104
intro 6105
dne 6106
mp 37 1363 6107
intro 6108
gen 6109
mp 243 1363 6110
intro 6111
dne 6112
intro 6113
mp 256 1363 1363
intro 6115
intro 6116
mp 258 1363 6117
intro 6118
dne 6119
mp 256 6114 6120
intro 6121
mp 251 1363 1363
intro 6123
intro 6124
mp 258 1363 6125
intro 6126
dne 6127
mp 251 6122 6128
intro 6129
mp 259 6130 1363
intro 6131
mp 244 1363 1363
intro 6133
intro 6134
mp 246 1363 6135
intro 6136
dne 6137
mp 244 6132 6138
intro 6139
mp 238 1363 1363
intro 6141
intro 6142
mp 246 1363 6143
intro 6144
dne 6145
mp 238 6140 6146
intro 6147
mp 247 6148 1363
intro 6149
intro 6150
gen 6151
gen 6152
gen 6153
gen 6154
mp 265 5941 6155
intro 6156
s 5958
+ 6158 1
= 6159 5958
imp 6160 89
all 6161
imp 6162 89
spec 172 220 1363
+ 5981 1
= 6165 5958
imp 6166 89
all 6167
imp 6168 89
= 6159 5981
imp 6170 89
all 6171
imp 6172 89
+ 4787 213
s 6174
+ 6175 1
* 588 17
+ 6177 127
= 6176 6178
imp 6179 89
all 6180
imp 6181 89
+ 6178 1
= 6183 5
imp 6184 89
all 6185
imp 6186 89
= 6176 5
imp 6188 89
all 6189
imp 6190 89
imp 6187 6191
imp 6182 6192
* 697 127
+ 6194 587
s 6195
+ 6196 1
= 6197 17
imp 6198 89
all 6199
imp 6200 89
= 6197 5
imp 6202 89
all 6203
imp 6204 89
imp 108 6205
imp 6201 6206
all 6207
s 220
spec 125 6209 1363
spec 6208 223 6210
spec 6193 220 6211
+ 5957 214
+ 6213 1
= 6214 5981
imp 6215 89
all 6216
imp 6217 89
= 6159 6213
imp 6219 89
all 6220
imp 6221 89
+ 4787 588
= 6176 6223
imp 6224 89
all 6225
imp 6226 89
+ 6223 1
= 6228 5
imp 6229 89
all 6230
imp 6231 89
imp 6232 6191
imp 6227 6233
+ 219 211
spec 6208 6235 6210
spec 6234 223 6236
+ 5957 211
+ 6238 1
= 6239 6213
imp 6240 89
all 6241
imp 6242 89
= 6159 6238
imp 6244 89
all 6245
imp 6246 89
+ 4787 214
= 6176 6248
imp 6249 89
all 6250
imp 6251 89
+ 6248 1
= 6253 5
imp 6254 89
all 6255
imp 6256 89
imp 6257 6191
imp 6252 6258
+ 219 234
spec 6208 6260 6210
spec 6259 6235 6261
= 6209 6260
= 6158 1
imp 6264 6191
spec 110 6209 1363
spec 6265 6260 6266
= 1 6238
addS 219 112
law 6269
refl 6260
law 6271
subst 6268 6260 6209 6270 6272
mp 6263 6267 6273
mp 6247 6262 6274
+ 5957 1
= 6276 5957
imp 6277 89
all 6278
imp 6279 89
+ 4787 1
= 6281 4787
imp 6282 89
all 6283
imp 6284 89
= 2300 5
imp 6286 89
all 6287
imp 6288 89
+ 4787 5
= 6253 6290
imp 6291 89
all 6292
imp 6293 89
imp 6289 6294
imp 6285 6295
+ 6194 1
= 6297 6194
imp 6298 89
all 6299
imp 6300 89
+ 6194 17
+ 6302 1
+ 6194 5
= 6303 6304
imp 6305 89
all 6306
imp 6307 89
imp 108 6308
imp 6301 6309
all 6310
* 1477 213
+ 6312 1
= 6313 112
imp 6314 89
all 6315
imp 6316 89
+ 6312 17
+ 6318 1
= 6319 135
imp 6320 89
all 6321
imp 6322 89
imp 108 6323
imp 6317 6324
all 6325
all 6326
spec 144 219 1363
spec 6327 219 6328
spec 6311 234 6329
spec 6296 211 6330
spec 92 219 1363
mp 6280 6331 6332
mp 218 6333 1363
mp 6243 6275 6334
mp 6222 6237 6335
+ 949 1
= 6337 5981
imp 6338 89
all 6339
imp 6340 89
= 6214 949
imp 6342 89
all 6343
imp 6344 89
= 6228 6177
imp 6346 89
all 6347
imp 6348 89
+ 6177 1
= 6350 5
imp 6351 89
all 6352
imp 6353 89
imp 6354 6232
imp 6349 6355
+ 6194 697
+ 6357 1
= 6358 17
imp 6359 89
all 6360
imp 6361 89
= 6358 5
imp 6363 89
all 6364
imp 6365 89
imp 108 6366
imp 6362 6367
all 6368
spec 125 6235 1363
spec 6369 222 6370
spec 6356 223 6371
* 214 159
+ 6373 1
= 6374 949
imp 6375 89
all 6376
imp 6377 89
= 6214 6373
imp 6379 89
all 6380
imp 6381 89
* 588 234
= 6228 6383
imp 6384 89
all 6385
imp 6386 89
+ 6383 1
= 6388 5
imp 6389 89
all 6390
imp 6391 89
imp 6392 6232
imp 6387 6393
* 211 6
spec 6369 6395 6370
spec 6394 222 6396
= 6235 6395
= 6213 1
imp 6399 6232
spec 110 6235 1363
spec 6400 6395 6401
= 1 6373
mulS 211 5
law 6404
refl 6395
law 6406
subst 6403 6395 6235 6405 6407
mp 6398 6402 6408
mp 6382 6397 6409
= 2300 214
imp 6411 89
all 6412
imp 6413 89
= 2988 588
imp 6415 89
all 6416
imp 6417 89
= 6388 589
imp 6419 89
all 6420
imp 6421 89
imp 5083 6422
imp 6418 6423
= 3012 697
imp 6425 89
all 6426
imp 6427 89
* 697 17
+ 6429 1
= 6430 698
imp 6431 89
all 6432
imp 6433 89
imp 108 6434
imp 6428 6435
all 6436
+ 1477 1
= 6438 112
imp 6439 89
all 6440
imp 6441 89
* 1477 17
+ 6443 1
= 6444 148
imp 6445 89
all 6446
imp 6447 89
imp 108 6448
imp 6442 6449
all 6450
all 6451
spec 157 211 1363
spec 6452 211 6453
spec 6437 6 6454
spec 6424 1 6455
spec 92 211 1363
mp 6414 6456 6457
mp 195 6458 1363
mp 6378 6410 6459
mp 6345 6372 6460
= 223 223
spec 6339 17 1363
mp 6462 6463 6097
intro 6464
mp 6341 6461 6465
mp 6218 6336 6466
mp 6173 6212 6467
= 223 220
= 5981 1
imp 6470 6187
spec 110 223 1363
spec 6471 220 6472
= 1 5958
refl 220
law 6475
subst 6474 220 213 1363 6476
subst 6470 213 220 6477 1363
mp 6469 6473 6478
mp 6169 6468 6479
mp 6163 6164 6480
intro 6481
imp 187 89
spec 209 1 1363
spec 208 5 6484
mp 6483 6485 1363
mp 195 6482 6486
intro 6487
dne 6488
intro 6489
intro 6490
intro 6491
gen 6492
gen 6493
gen 6494
gen 6495
gen 6496
gen 6497
mp 233 6157 6498
intro 6499
imp 1245 89
spec 198 1 1363
spec 197 5 6502
imp 121 89
imp 6504 5968
spec 189 5 1363
spec 6505 1 6506
mp 183 6507 1363
mp 187 6503 6508
imp 1244 121
spec 110 5 1363
spec 6510 1 6511
subst 1245 1 5 1363 1370
mp 104 6512 6513
mp 108 1363 6514
intro 6515
mp 6501 6509 6516
intro 6517
gen 6518
gen 6519
mp 210 6500 6520
intro 6521
= 160 17
imp 6523 89
all 6524
imp 6525 89
spec 172 5 1363
= 212 17
imp 6528 89
all 6529
imp 6530 89
= 212 5
imp 6532 89
all 6533
imp 6534 89
imp 108 6535
imp 6531 6536
all 6537
spec 125 6 1363
spec 6538 1 6539
spec 5085 5 6540
imp 1244 89
imp 6542 5083
imp 121 6543
spec 198 5 1363
spec 6544 1 6545
mp 108 6546 1363
mp 191 6547 1363
mp 195 6541 6548
mp 187 6549 1363
mp 6526 6527 6550
intro 6551
dne 6552
intro 6553
intro 6554
gen 6555
gen 6556
mp 203 6522 6557
intro 6558
spec 181 1 1363
mp 175 6560 1363
= 212 112
imp 6562 89
all 6563
imp 6564 89
spec 6563 1 1363
+ 211 5
= 6567 1
= 1 133
refl 135
law 6570
subst 6569 135 17 1363 6571
subst 3098 17 135 6572 3391
= 6567 128
subst 5964 5 176 1363 6089
+ 51 2985
+ 112 176
+ 127 6
= 1 6578
= 6578 1
+ 112 329
+ 51 5
+ 127 6582
= 6583 1
+ 51 113
+ 127 5
+ 51 6586
= 6587 329
= 128 5946
spec 15 112 1363
spec 6589 1 6590
refl 6585
law 6592
subst 6588 113 2985 6591 6593
+ 127 329
+ 51 128
= 6595 6596
+ 213 8
+ 213 1
+ 5 6599
= 6598 6600
all 6601
spec 34 112 1363
spec 6602 51 6603
spec 6597 1 6604
subst 6584 6585 6576 6594 6605
= 6578 128
= 6 1
+ 1 51
spec 15 1 1363
spec 14 51 6610
+ 5 51
= 1 6612
= 6612 1
+ 1 0
s 6615
+ 5 0
s 6617
= 6618 176
add0 1
law 6620
refl 6616
law 6622
subst 6619 6615 1 6621 6623
addS 1 0
law 6625
subst 6614 6616 176 6624 6626
refl 6609
law 6628
subst 6613 6609 176 6627 6629
subst 6608 6609 329 6611 6630
refl 6577
law 6632
subst 6607 176 329 6631 6633
subst 6580 6581 6576 6606 6634
subst 6579 6577 6576 6635 6633
+ 51 112
+ 6637 1
+ 51 127
+ 6639 5
= 6640 1
+ 6639 1
= 6642 6596
+ 6582 1
+ 51 8
= 6644 6645
all 6646
spec 23 51 1363
spec 6647 112 6648
spec 6643 1 6649
subst 6641 6585 6576 6594 6650
= 6567 13
= 211 1
+ 112 51
spec 6589 51 6590
+ 127 51
= 1 6656
= 6656 1
+ 112 0
s 6659
+ 127 0
s 6661
= 6662 176
add0 112
law 6664
refl 6660
law 6666
subst 6663 6659 112 6665 6667
addS 112 0
law 6669
subst 6658 6660 234 6668 6670
refl 6654
law 6672
subst 6657 6654 234 6671 6673
subst 6653 6654 6637 6655 6674
refl 345
law 6676
subst 6652 234 6637 6675 6677
subst 6568 6638 6576 6651 6678
subst 6568 6576 6577 6636 6679
subst 6574 176 5 6575 6680
subst 6568 135 17 6573 6681
mp 5076 6566 6682
intro 6683
mp 6565 1363 6684
intro 6685
gen 6686
mp 179 6561 6687
intro 6688
dne 6689
mp 5079 1363 6690
intro 6691
= 112 113
subst 1245 1 0 1363 1370
= 1 6659
+ 17 0
add0 17
law 6697
refl 6696
law 6699
subst 6695 6696 17 6698 6700
subst 6693 0 1 6694 6701
subst 3145 25 5 1363 6702
mp 37 1363 6703
intro 6704
dne 6705
mp 5079 1363 6706
intro 6707
mp 175 6692 6708
intro 6709
dne 6710
mp 5079 1363 6711
intro 6712
gen 6713
mp 107 1363 6714
intro 6715
dne 6716
intro 6717
intro 6718
gen 6719
gen 6720
mp 199 6559 6721
intro 6722
imp 195 89
= 8 159
imp 6725 89
all 6726
imp 6727 89
imp 6724 6728
all 6729
imp 189 6730
all 6731
imp 97 89
= 8 0
imp 6734 89
all 6735
imp 6736 89
imp 6733 6737
all 6738
ind 189
spec 97 1 1363
mp 97 1363 6741
intro 6742
dne 6743
intro 6744
gen 6745
mp 6739 6740 6746
= 25 234
imp 6748 89
all 6749
imp 6750 89
= 8 211
imp 6752 89
all 6753
imp 6754 89
spec 166 1 1363
spec 165 17 6756
= 128 5
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
= 8 127
imp 6763 89
all 6764
imp 6765 89
imp 6762 6766
spec 6767 1 1363
= 212 6
imp 6769 89
all 6770
imp 6771 89
imp 6761 6772
spec 166 17 1363
spec 6773 1 6774
mp 121 6775 1363
subst 6535 176 5 6575 6776
mp 5079 1363 6777
intro 6778
mp 6504 6768 6779
mp 5968 6757 6780
subst 6755 176 5 6575 6781
mp 6751 1363 6782
intro 6783
gen 6784
mp 179 6561 6785
intro 6786
dne 6787
mp 6728 1363 6788
intro 6789
= 8 234
imp 6791 89
all 6792
imp 6793 89
spec 97 6 1363
subst 6794 0 1 6694 6795
mp 6728 1363 6796
intro 6797
mp 175 6790 6798
intro 6799
dne 6800
intro 6801
gen 6802
intro 6803
gen 6804
mp 6732 6747 6805
mp 190 6723 6806
intro 6807
= 176 0
imp 6809 89
= 6 176
imp 6811 89
all 6812
imp 6813 89
imp 6810 6814
imp 181 6815
all 6816
= 0 0
imp 6818 89
= 0 176
imp 6820 89
all 6821
imp 6822 89
imp 6819 6823
ind 181
refl 0
law 6826
mp 6818 1363 6827
intro 6828
dne 6829
intro 6830
mp 6824 6825 6831
= 176 176
spec 6812 1 1363
refl 176
law 6835
mp 6833 6834 6836
intro 6837
intro 6838
intro 6839
gen 6840
mp 6817 6832 6841
mp 182 6808 6842
intro 6843
nz 1
law 6845
+ 5 176
= 6847 6617
+ 1 6
= 6849 6615
= 6 0
imp 6850 6851
+ 1 159
= 6853 13
= 159 5
imp 6854 6855
all 6856
spec 46 176 1363
spec 6857 0 6858
spec 6852 5 6859
+ 17 6
= 6861 1
+ 159 5
= 6863 1
= 1 6696
add0 5
law 6866
refl 6617
law 6868
subst 6865 6617 5 6867 6869
subst 6864 5 6617 6870 1363
+ 51 13
= 1 6863
+ 51 17
+ 6874 5
= 6875 1
+ 51 18
= 6877 329
= 25 42
spec 15 5 1363
spec 6879 1 6880
refl 6645
law 6882
subst 6878 8 13 6881 6883
+ 6874 1
+ 51 25
= 6885 6886
spec 6647 5 6648
spec 6887 1 6888
subst 6876 6645 6872 6884 6889
= 6863 13
= 159 1
spec 6879 51 6880
+ 17 51
= 1 6894
= 6894 1
s 6696
= 6897 176
refl 6618
law 6899
subst 6898 6617 5 6867 6900
addS 5 0
law 6902
subst 6896 6618 6 6901 6903
refl 6612
law 6905
subst 6895 6612 6 6904 6906
subst 6892 6612 6582 6893 6907
refl 7
law 6909
subst 6891 6 6582 6908 6910
subst 6864 6644 6872 6890 6911
subst 6873 7 6872 6912 6910
+ 5 329
+ 17 6582
= 6915 1
+ 17 329
= 6917 6886
+ 112 8
+ 5 113
= 6919 6920
all 6921
spec 34 5 1363
spec 6922 51 6923
spec 6918 1 6924
subst 6916 6645 6872 6884 6925
= 6861 25
refl 6847
law 6928
subst 6927 176 329 6631 6929
subst 6862 6914 6872 6926 6930
subst 6862 6872 7 6913 6931
subst 6862 7 6617 6871 6932
mp 6848 6860 6933
mp 6809 6846 6934
mp 89 1363 6935
intro 6936
gen 6937
mp 170 1363 6938
intro 6939
dne 6940
intro 6941
gen 6942
mp 173 6844 6943
intro 6944
= 345 159
imp 6946 89
all 6947
imp 6948 89
spec 6947 1 1363
+ 234 5
= 6951 176
= 1 135
refl 25
law 6954
subst 6953 25 5 1363 6955
subst 5964 5 25 6956 6089
= 6951 1
+ 51 42
s 25
s 135
= 1 6961
= 6961 1
+ 42 51
+ 5 112
+ 6965 51
= 6966 1
+ 1 6874
= 6914 6645
spec 34 1 1363
spec 33 51 6970
spec 6969 17 6971
+ 1 6894
+ 5 6654
= 6974 8
= 113 2985
spec 15 17 1363
spec 6976 51 6977
refl 6973
law 6979
subst 6975 6894 6874 6978 6980
+ 6965 1
= 6982 6920
spec 23 1 1363
spec 22 17 6984
spec 6983 51 6985
subst 6967 6973 6968 6981 6986
subst 6967 6968 6959 6972 6987
s 42
= 1 6966
+ 42 0
s 6991
+ 6965 0
s 6993
= 6994 176
add0 42
law 6996
refl 6992
law 6998
subst 6995 6991 42 6997 6999
addS 42 0
law 7001
subst 6967 6992 6989 7000 7002
refl 6964
law 7004
subst 6990 6964 6989 7003 7005
= 6961 176
spec 6976 1 6977
refl 6960
law 7009
subst 7007 25 42 7008 7010
subst 6963 6989 6964 7006 7011
subst 6963 6964 6959 6988 7012
subst 6962 6960 6959 7013 7010
+ 6637 5
= 7015 1
+ 51 135
= 7017 329
refl 6886
law 7019
subst 7018 25 42 7008 7020
= 6638 6585
spec 6647 17 6648
spec 7022 1 7023
subst 7016 6886 6959 7021 7024
= 6951 13
= 234 1
= 1 6654
= 6654 1
= 6660 176
refl 6897
law 7031
subst 7030 6696 17 6698 7032
addS 17 0
law 7034
subst 7029 6897 159 7033 7035
refl 6894
law 7037
subst 7028 6894 159 7036 7038
subst 7027 6894 6874 6978 7039
refl 160
law 7041
subst 7026 159 6874 7040 7042
subst 6958 6885 6959 7025 7043
subst 6958 6959 6960 7014 7044
subst 6952 25 5 6957 7045
mp 161 6950 7046
intro 7047
mp 6949 1363 7048
intro 7049
gen 7050
mp 107 1363 7051
intro 7052
dne 7053
intro 7054
gen 7055
gen 7056
mp 167 6945 7057
intro 7058
* 213 112
+ 7060 1
= 7061 146
imp 7062 89
all 7063
imp 7064 89
* 587 127
+ 7066 1
= 7067 7060
imp 7068 89
all 7069
imp 7070 89
* 5 112
* 127 1
+ 7072 7073
+ 7060 7074
= 7075 146
spec 7069 7074 1363
* 17 127
+ 7078 64
+ 7066 7079
* 1 112
= 7080 7081
+ 213 5
+ 587 17
= 1 7084
refl 7083
law 7086
subst 7085 7083 127 1363 7087
subst 2981 127 7083 7088 2983
* 7084 5
+ 7078 7090
+ 7066 7091
* 7084 1
= 7092 7093
= 1 6586
refl 113
law 7096
subst 7095 113 17 1363 7097
subst 3098 17 113 7098 3391
= 7092 1
* 1 213
* 112 213
+ 7072 7102
+ 7101 7103
+ 64 7104
* 7083 113
* 7084 6586
= 1 7107
= 7107 1
+ 5 213
* 7110 2985
+ 17 587
+ 5 127
* 7112 7113
= 7114 1
+ 64 7072
+ 7101 7102
+ 7116 7117
* 5 17
+ 7119 7078
* 5 587
* 127 587
+ 7121 7122
+ 7120 7123
= 7124 1
+ 7072 7117
+ 64 7126
+ 7078 7123
+ 7119 7128
+ 7119 1
= 7129 7130
+ 7121 1
+ 7078 7132
+ 7078 1
+ 7121 7134
= 7133 7135
+ 7102 8
+ 7102 1
+ 5 7138
= 7137 7139
all 7140
spec 34 7072 1363
spec 7141 7101 7142
spec 7136 7102 7143
refl 7127
law 7145
subst 7131 7126 7104 7144 7146
+ 7120 1
+ 7119 7134
= 7148 7149
* 17 112
+ 7151 5
+ 7152 1
+ 7151 8
= 7153 7154
all 7155
spec 23 64 1363
spec 7156 7072 7157
spec 7150 7117 7158
subst 7125 7127 7105 7147 7159
* 5 2985
* 213 2985
+ 7161 7162
* 17 7113
* 587 7113
+ 7164 7165
= 7166 1
+ 7116 7162
+ 7120 7165
= 7169 7148
= 7165 1
* 213 1
+ 7172 7060
* 587 5
+ 7174 7066
= 7175 1
+ 7101 7060
+ 7121 7066
= 7178 7132
* 587 1
* 1 587
= 7180 7181
spec 66 213 1363
spec 7182 112 7183
refl 7177
law 7185
subst 7179 7060 7102 7184 7186
+ 1 7066
= 7175 7188
spec 7182 1 7183
refl 7173
law 7191
subst 7189 7172 7101 7190 7192
subst 7176 7177 7117 7187 7193
* 587 8
+ 7174 7180
= 7195 7196
* 604 8
* 604 5
* 604 1
+ 7199 7200
= 7198 7201
all 7202
spec 74 213 1363
spec 7203 1 7204
spec 7197 112 7205
subst 7171 7173 7117 7194 7206
refl 7168
law 7208
subst 7170 7162 7117 7207 7209
+ 1 7165
= 7166 7211
= 7164 1
+ 59 7072
+ 69 7078
+ 1 7078
= 7215 7216
* 1 17
= 70 7218
spec 66 5 1363
spec 7219 1 7220
refl 7214
law 7222
subst 7217 59 64 7221 7223
* 112 8
* 112 1
+ 148 7226
= 7225 7227
all 7228
spec 74 5 1363
spec 7229 1 7230
spec 72 112 7231
subst 7213 7214 7116 7224 7232
refl 7163
law 7234
subst 7212 7161 7116 7233 7235
subst 7167 7168 7118 7210 7236
* 7112 1
+ 70 7180
= 7238 7239
* 135 1
+ 7226 59
= 7241 7242
all 7243
spec 80 5 1363
spec 7244 213 7245
spec 7240 2985 7246
subst 7115 7163 7118 7237 7247
subst 7115 7118 7105 7160 7248
* 7110 113
* 7112 6586
= 7251 7238
refl 7250
law 7253
subst 7252 113 2985 6591 7254
* 1 6586
= 7107 7256
+ 587 1
+ 1 587
= 7258 7259
spec 15 213 1363
spec 7260 5 7261
refl 7106
law 7263
subst 7257 7083 7110 7262 7264
subst 7109 7250 7111 7255 7265
subst 7109 7111 7105 7249 7266
subst 7108 7106 7105 7267 7264
+ 7101 7072
+ 64 7269
+ 7102 7270
+ 7121 7078
+ 7119 7272
+ 7122 7273
= 7274 1
+ 7102 7269
+ 64 7276
+ 7122 7272
+ 7119 7278
= 7279 7130
= 7278 1
+ 7102 7072
+ 7101 7282
+ 7122 7078
+ 7121 7284
= 7285 7132
+ 7122 1
+ 1 7122
= 7287 7288
spec 15 7102 1363
spec 7289 7072 7290
refl 7283
law 7292
subst 7286 7282 7103 7291 7293
+ 7122 7132
+ 7121 7287
= 7295 7296
* 213 604
+ 7298 8
+ 7298 1
+ 5 7300
= 7299 7301
all 7302
spec 34 7102 1363
spec 7303 7101 7304
spec 7297 7072 7305
subst 7281 7283 7104 7294 7306
refl 7277
law 7308
subst 7280 7276 7104 7307 7309
+ 7122 7130
+ 7119 7287
= 7311 7312
spec 7303 64 7304
spec 7313 7269 7314
subst 7275 7277 7105 7310 7315
* 7083 1
+ 7072 7317
+ 7102 7318
+ 7122 7091
= 7320 7287
= 7091 1
+ 64 7101
+ 7072 7323
+ 7119 7121
+ 7078 7325
= 7326 1
+ 7072 7101
+ 64 7328
+ 7078 7121
+ 7119 7330
= 7331 7130
= 7134 7216
spec 15 7072 1363
spec 7333 7101 7334
refl 7329
law 7336
subst 7332 7328 7269 7335 7337
+ 7078 7130
= 7339 7149
spec 7141 64 7142
spec 7340 7101 7341
subst 7327 7329 7270 7338 7342
= 7091 7134
= 7090 1
* 7110 1
* 7112 5
= 7347 1
+ 59 7172
+ 69 7174
= 7350 1
+ 64 7172
+ 7119 7174
= 7353 7130
refl 7352
law 7355
subst 7354 7172 7101 7190 7356
+ 1 7174
= 7350 7358
refl 7349
law 7360
subst 7359 59 64 7221 7361
subst 7351 7352 7323 7357 7362
spec 7240 1 7246
subst 7348 7349 7323 7363 7364
= 7090 64
refl 7317
law 7367
subst 7366 7083 7110 7262 7368
subst 7345 7346 7323 7365 7369
refl 7318
law 7371
subst 7344 7317 7323 7370 7372
subst 7322 7324 7270 7343 7373
refl 7319
law 7375
subst 7321 7318 7270 7374 7376
+ 1 7091
= 7092 7378
+ 7060 7318
refl 7380
law 7381
subst 7379 7060 7102 7184 7382
subst 7100 7319 7271 7377 7383
subst 7100 7271 7105 7316 7384
subst 7100 7105 7106 7268 7385
subst 7094 113 17 7099 7386
subst 7082 7083 127 7089 7387
mp 7076 7077 7388
intro 7389
mp 7071 1363 7390
intro 7391
gen 7392
mp 116 1363 7393
intro 7394
dne 7395
mp 7065 1363 7396
intro 7397
gen 7398
mp 131 1363 7399
intro 7400
dne 7401
intro 7402
intro 7403
gen 7404
gen 7405
gen 7406
gen 7407
mp 158 7059 7408
intro 7409
+ 213 112
+ 7411 1
= 7412 133
imp 7413 89
all 7414
imp 7415 89
+ 587 127
+ 7417 1
= 7418 7411
imp 7419 89
all 7420
imp 7421 89
+ 7411 8
= 7423 133
spec 7420 8 1363
+ 7417 18
= 7426 2985
+ 7084 1
= 7426 7428
= 7426 1
+ 112 213
+ 5 7431
+ 1 7432
+ 7083 113
+ 7084 6586
= 1 7435
= 7435 1
+ 7110 2985
+ 7112 7113
= 7439 1
+ 1 7431
+ 5 7441
spec 6922 1 6923
spec 32 7431 7443
+ 213 2985
+ 5 7445
+ 587 7113
+ 17 7447
= 7448 25
= 7447 1
+ 1 7411
+ 5 7417
= 7452 8
spec 7260 112 7261
refl 7451
law 7455
subst 7453 7411 7431 7454 7456
+ 587 8
+ 5 7258
= 7458 7459
+ 604 8
+ 5 5060
= 7461 7462
all 7463
spec 34 213 1363
spec 7464 1 7465
spec 7460 112 7466
subst 7450 7451 7441 7457 7467
refl 7446
law 7469
subst 7449 7445 7441 7468 7470
+ 7112 1
+ 17 7258
= 7472 7473
+ 135 1
= 7475 6919
all 7476
spec 23 5 1363
spec 7477 213 7478
spec 7474 2985 7479
subst 7440 7446 7442 7471 7480
subst 7440 7442 7433 7444 7481
+ 7110 113
+ 7112 6586
= 7484 7472
refl 7483
law 7486
subst 7485 113 2985 6591 7487
+ 1 6586
= 7435 7489
refl 7434
law 7491
subst 7490 7083 7110 7262 7492
subst 7437 7483 7438 7488 7493
subst 7437 7438 7433 7482 7494
subst 7436 7434 7433 7495 7492
+ 7431 13
+ 127 587
+ 5 17
+ 7498 7499
= 7500 1
+ 1 7110
+ 112 7502
+ 5 7112
+ 127 7504
= 7505 1
+ 112 7110
+ 1 7507
+ 127 7112
+ 5 7509
= 7510 8
+ 127 25
+ 17 128
= 7512 7513
spec 6602 5 6603
spec 7514 213 7515
refl 7508
law 7517
subst 7511 7507 7432 7516 7518
+ 127 8
+ 5 128
= 7520 7521
spec 6602 1 6603
spec 7522 7110 7523
subst 7506 7508 7433 7519 7524
+ 213 13
+ 112 7526
+ 587 7499
+ 127 7528
= 7529 128
= 7528 1
+ 1 7083
+ 5 7084
= 7533 8
refl 7532
law 7535
subst 7534 7083 7110 7262 7536
spec 7460 5 7466
subst 7531 7532 7502 7537 7538
refl 7527
law 7540
subst 7530 7526 7502 7539 7541
+ 7498 1
+ 127 7258
= 7543 7544
+ 7083 1
= 7546 6598
all 7547
spec 23 112 1363
spec 7548 213 7549
spec 7545 13 7550
subst 7501 7527 7503 7542 7551
subst 7501 7503 7433 7525 7552
+ 7431 8
+ 7498 18
= 7555 7543
refl 7554
law 7557
subst 7556 8 13 6881 7558
+ 1 18
= 7426 7560
refl 7423
law 7562
subst 7561 7411 7431 7454 7563
subst 7430 7554 7497 7559 7564
subst 7430 7497 7433 7553 7565
subst 7430 7433 7434 7496 7566
subst 7429 113 17 7099 7567
subst 7427 7083 127 7089 7568
mp 7424 7425 7569
intro 7570
mp 7422 1363 7571
intro 7572
gen 7573
mp 116 1363 7574
intro 7575
dne 7576
mp 7416 1363 7577
intro 7578
gen 7579
mp 131 1363 7580
intro 7581
dne 7582
intro 7583
intro 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 145 7410 7589
intro 7590
= 128 17
imp 7592 89
all 7593
imp 7594 89
= 6599 112
imp 7596 89
all 7597
imp 7598 89
= 7520 17
spec 7597 8 1363
+ 213 18
= 7602 1
= 7602 13
+ 213 17
= 1 7605
refl 6586
law 7607
subst 7606 6586 112 1363 7608
subst 2987 112 6586 7609 3095
+ 1 7113
+ 6586 1
+ 7605 5
= 1 7613
= 7613 1
+ 7113 1
+ 17 213
+ 7617 5
= 7618 1
+ 5 5946
spec 32 127 7443
+ 17 7083
= 7622 25
= 6599 5949
spec 15 127 1363
spec 7624 1 7625
refl 7521
law 7627
subst 7623 128 5946 7626 7628
+ 7617 1
+ 17 6599
= 7630 7631
spec 7477 127 7478
spec 7632 1 7633
subst 7619 7521 7620 7629 7634
subst 7619 7620 7611 7621 7635
= 7613 13
spec 7624 5 7625
refl 7612
law 7639
subst 7637 6586 7113 7638 7640
subst 7615 7616 7611 7636 7641
subst 7614 7612 7611 7642 7640
+ 127 13
+ 213 7499
= 7645 1
+ 5 7605
= 7647 8
refl 7489
law 7649
subst 7648 6586 7113 7638 7650
all 7460
spec 34 127 1363
spec 7652 1 7653
spec 6601 5 7654
subst 7646 7489 7611 7651 7655
= 7602 6599
refl 7520
law 7658
subst 7657 8 13 6881 7659
subst 7603 7644 7611 7656 7660
subst 7603 7611 7612 7643 7661
subst 7604 6586 112 7610 7662
subst 7603 113 17 7099 7663
mp 7600 7601 7664
intro 7665
mp 7599 1363 7666
intro 7667
gen 7668
mp 116 1363 7669
intro 7670
dne 7671
mp 7595 1363 7672
intro 7673
gen 7674
mp 116 1363 7675
intro 7676
dne 7677
intro 7678
intro 7679
gen 7680
gen 7681
gen 7682
mp 126 7591 7683
intro 7684
= 6617 1
spec 106 0 1363
= 6696 1
subst 7688 5 1 1363 6867
mp 7686 7687 7689
intro 7690
intro 7691
gen 7692
gen 7693
mp 111 7685 7694
intro 7695
= 6609 176
spec 100 51 1363
= 1 6
subst 7699 176 329 6631 6836
subst 6614 329 176 7700 6611
mp 7697 7698 7701
intro 7702
gen 7703
mp 103 7696 7704
intro 7705
spec 95 1 1363
spec 3 1 1363
mp 3 7707 7708
intro 7709
gen 7710
mp 98 7706 7711
intro 7712
= 6615 1
spec 90 0 1363
mp 7714 7715 6621
intro 7716
gen 7717
mp 93 7713 7718
intro 7719
* 69 176
* 5 176
* 17 7722
= 7721 7723
imp 84 7724
all 7725
* 59 0
* 1 0
* 5 7728
= 7727 7729
ind 84
* 69 0
= 7732 1
= 0 1
* 5 0
* 17 0
= 7736 70
= 1 7735
mul0 1
law 7739
refl 7728
law 7741
subst 7738 7728 0 7740 7742
refl 7735
law 7744
subst 7737 0 7728 7743 7745
= 1 7736
mul0 5
law 7748
subst 7747 7735 0 7749 7745
subst 7734 7735 7729 7746 7750
mul0 59
law 7752
subst 7733 0 7729 7751 7753
mp 7730 7731 7754
* 112 17
* 7756 6
= 7757 1
+ 82 69
* 7756 5
+ 7760 7756
= 7761 1
+ 83 69
* 112 69
+ 7764 7756
= 7765 1
+ 59 5
* 17 7767
+ 69 17
* 112 7769
= 7770 7226
* 17 6
= 1 7772
mulS 5 1
law 7774
refl 7722
law 7776
subst 7773 7722 7767 7775 7777
refl 7768
law 7779
subst 7771 7767 7722 7778 7780
= 1 7770
+ 69 1
* 112 7783
+ 7764 7226
= 7784 7785
* 127 8
* 127 5
+ 7788 7073
= 7787 7789
all 7790
spec 74 17 1363
spec 7791 59 7792
spec 7786 5 7793
subst 7782 7768 7763 7794 7780
subst 7766 7768 7723 7781 7795
+ 1 7756
= 7761 7797
refl 7759
law 7799
subst 7798 82 83 1363 7800
subst 7762 7763 7723 7796 7801
mulS 69 1
law 7803
subst 7758 7759 7723 7802 7804
intro 7805
gen 7806
mp 7726 7755 7807
gen 7808
gen 7809
mp 87 7720 7810
intro 7811
* 2978 5
= 7813 1
* 1 18
* 5 2978
= 7816 1
+ 7218 64
+ 7072 7119
= 7819 1
+ 70 64
+ 148 7119
+ 148 1
= 7822 7823
spec 66 1 1363
spec 65 5 7825
refl 7821
law 7827
subst 7824 64 59 7826 7828
+ 1 7119
= 7819 7830
spec 65 17 7825
refl 7818
law 7833
subst 7831 7218 70 7832 7834
subst 7820 7821 77 7829 7835
* 5 113
+ 7072 59
= 7837 7838
spec 74 1 1363
spec 73 17 7840
spec 7839 5 7841
subst 7817 7818 77 7836 7842
* 2978 1
* 1 2978
= 7844 7845
spec 66 18 1363
spec 7846 1 7847
subst 7814 7815 77 7843 7848
gen 7849
gen 7850
gen 7851
mp 81 7812 7852
intro 7853
* 17 6847
* 17 176
+ 69 7856
= 7855 7857
imp 72 7858
all 7859
* 5 6615
+ 59 7735
= 7861 7862
ind 72
* 17 6617
= 7865 1
= 69 1
+ 59 0
+ 69 0
= 7869 7783
refl 7868
law 7871
subst 7870 0 7735 7750 7872
= 1 7869
add0 59
law 7875
subst 7874 7868 59 7876 7872
subst 7867 7868 7862 7873 7877
= 7865 70
refl 7861
law 7880
subst 7879 6615 1 6621 7881
subst 7866 59 7862 7878 7882
mp 7863 7864 7883
* 112 6861
= 7885 1
* 17 9
* 112 406
= 7888 1
+ 68 17
* 112 18
+ 7891 112
= 7892 1
+ 71 17
+ 7756 148
+ 7895 112
= 7896 1
+ 70 17
+ 69 7898
+ 148 112
+ 7756 7900
+ 7756 1
= 7901 7902
* 112 6
= 1 7904
mulS 17 1
law 7906
refl 7856
law 7908
subst 7905 7856 7898 7907 7909
refl 7899
law 7911
subst 7903 7898 7856 7910 7912
+ 7895 1
+ 7756 7823
= 7914 7915
* 127 112
+ 7917 5
+ 7918 1
+ 7917 8
= 7919 7920
all 7921
spec 23 69 1363
spec 7922 70 7923
spec 7916 17 7924
subst 7897 7899 7857 7913 7925
= 7892 2985
refl 7890
law 7928
subst 7927 68 71 1363 7929
subst 7893 7894 7857 7926 7930
mulS 17 8
law 7932
subst 7889 7890 7857 7931 7933
= 7885 7226
addS 5 1
law 7936
refl 7855
law 7938
subst 7935 6847 9 7937 7939
subst 7886 7887 7857 7934 7940
intro 7941
gen 7942
mp 7860 7884 7943
gen 7944
gen 7945
mp 75 7854 7946
intro 7947
* 176 5
= 7722 7949
imp 65 7950
all 7951
= 7728 48
ind 65
= 7735 1
* 0 5
= 1 7956
spec 49 1 1363
refl 48
law 7959
subst 7957 48 0 7958 7960
subst 7955 0 48 7961 7740
mp 7953 7954 7962
= 7772 1
= 7769 1
+ 64 5
* 6 17
= 1 7967
spec 62 1 1363
spec 61 5 7969
refl 7949
law 7971
subst 7968 7949 7966 7970 7972
= 7769 42
refl 7767
law 7975
subst 7974 59 64 1363 7976
subst 7965 7966 7949 7973 7977
subst 7964 7767 7949 7978 7775
intro 7979
gen 7980
mp 7952 7963 7981
gen 7982
mp 67 7948 7983
intro 7984
* 6 176
+ 7722 176
= 7986 7987
imp 61 7988
all 7989
* 176 0
+ 7728 0
= 7991 7992
ind 61
* 6 0
= 7995 1
+ 7735 0
= 1 7997
add0 7728
law 7999
refl 7992
law 8001
subst 7998 7992 7728 8000 8002
subst 7734 7728 7992 8003 7743
mul0 176
law 8005
subst 7996 0 7992 8004 8006
mp 7993 7994 8007
* 159 6
= 8009 1
+ 58 6
* 159 5
+ 8012 159
= 8013 1
+ 60 6
+ 69 5
+ 8016 159
= 8017 1
+ 60 5
s 8019
+ 8016 17
s 8021
= 8022 1
+ 7767 1
s 8024
+ 7769 5
s 8026
= 8027 1
+ 7767 176
+ 7769 6
= 8030 6849
refl 8029
law 8032
subst 8031 7767 7722 7778 8033
= 1 8030
addS 7767 1
law 8036
subst 8035 8029 8025 8037 8033
subst 8028 8029 7987 8034 8038
= 8022 176
+ 8016 1
+ 7783 5
= 8041 8042
+ 7756 5
+ 8044 1
+ 7902 5
= 8045 8046
all 8047
spec 29 59 1363
spec 8048 1 8049
spec 8043 5 8050
refl 8020
law 8052
subst 8040 8019 8024 8051 8053
subst 8023 8025 7987 8039 8054
addS 60 5
law 8056
subst 8018 8020 7987 8055 8057
= 8013 6853
refl 8011
law 8060
subst 8059 58 60 1363 8061
subst 8014 8015 7987 8058 8062
mulS 6 1
law 8064
subst 8010 8011 7987 8063 8065
intro 8066
gen 8067
mp 7990 8008 8068
gen 8069
mp 63 7985 8070
intro 8071
* 51 176
= 8073 176
imp 56 8074
all 8075
* 51 0
= 8077 0
ind 56
mul0 51
law 8080
mp 8078 8079 8081
* 51 6
= 8083 1
+ 55 51
+ 330 51
= 8086 1
+ 55 0
s 8088
+ 330 0
s 8090
= 8091 1
s 55
= 331 176
refl 8093
law 8095
subst 8094 55 1 1363 8096
= 8091 176
add0 55
law 8099
refl 8089
law 8101
subst 8098 8088 55 8100 8102
subst 8092 8093 176 8097 8103
addS 55 0
law 8105
subst 8087 8089 176 8104 8106
mulS 51 1
law 8108
subst 8084 8085 176 8107 8109
intro 8110
gen 8111
mp 8076 8082 8112
mp 57 8072 8113
intro 8114
* 5 51
= 8116 1
+ 7728 1
+ 7735 5
= 8119 1
= 8119 13
refl 8118
law 8122
subst 8121 7728 0 7740 8123
subst 8120 2 1 7708 8124
mulS 1 0
law 8126
subst 8117 8118 1 8125 8127
gen 8128
mp 54 8115 8129
intro 8130
* 0 176
= 8132 0
imp 49 8133
all 8134
* 0 0
= 8136 0
ind 49
mul0 0
law 8139
mp 8137 8138 8140
* 0 6
= 8142 1
+ 48 0
+ 7956 0
= 8145 1
add0 48
law 8147
subst 8146 48 0 1363 8148
mulS 0 1
law 8150
subst 8143 8144 0 8149 8151
intro 8152
gen 8153
mp 8135 8141 8154
mp 50 8131 8155
intro 8156
= 113 25
imp 8158 2217
= 128 8
= 127 5
imp 8160 8161
all 8162
spec 40 17 1363
spec 8163 5 8164
spec 8159 1 8165
= 135 1
= 6965 1
spec 14 5 6610
subst 8168 13 8 8169 1363
subst 8167 42 8 8170 7008
mp 36 8166 8171
intro 8172
gen 8173
gen 8174
gen 8175
mp 47 8157 8176
intro 8177
+ 17 176
= 8179 6847
imp 8180 37
imp 38 8181
all 8182
= 6617 6615
imp 8184 104
ind 38
subst 7688 6615 1 6621 1363
subst 1244 6617 1 8187 6870
intro 8188
mp 8185 8186 8189
= 6960 9
inj 25 8
law 8192
+ 112 6
= 8194 1
subst 8195 6847 9 7937 1363
= 1 8194
addS 17 1
law 8198
refl 8179
law 8200
subst 8197 8179 6960 8199 8201
subst 6963 8179 9 8196 8202
mp 8191 8193 8203
mp 36 1363 8204
intro 8205
intro 8206
gen 8207
mp 8183 8190 8208
gen 8209
gen 8210
mp 41 8178 8211
intro 8212
+ 112 18
= 8214 1
+ 2978 5
= 8216 1
+ 7499 1
+ 17 112
+ 8219 1
+ 17 113
= 8220 8221
spec 7477 17 7478
spec 8222 1 8223
= 8216 13
spec 6976 5 6977
refl 19
law 8227
subst 8225 18 7499 8226 8228
subst 8217 8218 31 8224 8229
= 1 8216
+ 2978 1
+ 112 25
= 8232 8233
= 7612 7520
all 8235
spec 23 17 1363
spec 8236 5 8237
spec 8234 1 8238
subst 8231 19 20 8239 8228
subst 8215 19 31 8230 8240
gen 8241
gen 8242
gen 8243
mp 35 8213 8244
intro 8245
+ 17 13
+ 135 17
= 1 8248
spec 8236 1 8237
spec 7476 5 8250
refl 26
law 8252
subst 8249 26 8247 8251 8253
= 8214 113
refl 20
law 8256
subst 8255 8 13 6881 8257
subst 8215 8247 26 8254 8258
subst 8217 20 26 8259 8239
gen 8260
gen 8261
gen 8262
mp 30 8246 8263
intro 8264
+ 18 176
+ 17 6847
= 8266 8267
imp 21 8268
all 8269
+ 8 0
+ 5 6615
= 8271 8272
ind 21
+ 18 0
= 8275 1
= 18 25
= 1 6617
refl 6615
law 8279
subst 8278 6615 1 6621 8280
subst 8277 1 6615 8281 3394
add0 8
law 8283
subst 8276 8 8272 8282 8284
mp 8273 8274 8285
+ 2978 6
= 8287 1
s 19
s 8216
= 8290 1
s 20
s 8214
= 8293 1
+ 17 9
+ 112 406
= 8296 113
= 1 6861
subst 8298 6847 9 7937 6929
refl 8295
law 8300
subst 8297 9 6847 8299 8301
= 1 8296
addS 17 8
law 8304
subst 8303 8295 8292 8305 8301
subst 8294 8295 8267 8302 8306
= 8290 176
refl 8289
law 8309
subst 8308 19 20 1363 8310
subst 8291 8292 8267 8307 8311
addS 18 1
law 8313
subst 8288 8289 8267 8312 8314
intro 8315
gen 8316
mp 8270 8286 8317
gen 8318
gen 8319
mp 24 8265 8320
intro 8321
+ 176 5
= 6847 8323
imp 14 8324
all 8325
= 6615 2
ind 14
+ 0 5
= 1 8329
refl 2
law 8331
subst 8330 2 1 7708 8332
subst 7686 1 2 8333 6621
mp 8327 8328 8334
= 406 1
s 13
+ 6 17
= 1 8338
spec 11 1 1363
spec 10 5 8340
refl 8323
law 8342
subst 8339 8323 8337 8341 8343
= 406 176
refl 9
law 8346
subst 8345 8 13 1363 8347
subst 8336 8337 8323 8344 8348
subst 6862 9 8323 8349 7937
intro 8350
gen 8351
mp 8326 8335 8352
gen 8353
mp 16 8322 8354
intro 8355
+ 6 176
s 6847
= 8357 8358
imp 10 8359
all 8360
+ 176 0
= 8362 6616
ind 10
+ 6 0
= 8365 1
subst 6811 1 6615 8281 6836
add0 176
law 8368
subst 8366 176 6616 8367 8369
mp 8363 8364 8370
+ 159 6
= 8372 1
s 7
s 6863
= 8375 1
s 9
s 406
= 8378 176
refl 8377
law 8380
subst 8379 9 6847 8299 8381
= 8375 176
refl 8374
law 8384
subst 8383 7 9 1363 8385
subst 8376 8377 8358 8382 8386
addS 6 1
law 8388
subst 8373 8374 8358 8387 8389
intro 8390
gen 8391
mp 8361 8371 8392
gen 8393
mp 12 8356 8394
intro 8395
+ 0 176
= 8397 176
imp 3 8398
all 8399
+ 0 0
= 8401 0
ind 3
add0 0
law 8404
mp 8402 8403 8405
+ 0 6
= 8407 1
s 2
s 8329
= 8410 176
refl 8409
law 8412
subst 8411 2 1 1363 8413
addS 0 1
law 8415
subst 8408 8409 176 8414 8416
intro 8417
gen 8418
mp 8400 8406 8419
mp 4 8396 8420"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n4 = n5))))))))) :=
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
