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
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
v n9
s 62
* 63 4
s 64
= 24 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 22
= 12 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
v n10
= 38 79
imp 80 8
all 81
imp 82 8
v n8
+ 22 84
* 85 85
+ 86 22
s 87
v n13
* 88 89
s 90
= 38 91
imp 92 8
all 93
imp 94 8
v n14
* 2 91
+ 97 4
= 96 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 95 103
imp 104 8
+ 12 4
s 106
+ 107 2
s 23
* 109 45
s 110
= 108 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 106
= 52 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
imp 124 8
imp 105 125
imp 126 8
imp 127 8
imp 61 128
imp 129 8
imp 130 8
all 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 83 136
all 137
imp 138 8
imp 78 139
imp 140 8
imp 141 8
imp 21 142
imp 143 8
imp 144 8
all 145
imp 146 8
imp 147 8
all 148
imp 149 8
imp 150 125
imp 151 8
imp 152 8
imp 61 153
imp 154 8
imp 155 8
all 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 42 161
all 162
imp 163 8
imp 36 164
imp 165 8
imp 166 8
imp 21 167
imp 168 8
imp 169 8
all 170
imp 171 8
imp 172 8
all 173
imp 174 8
= 2 0
imp 175 176
all 177
all 178
all 179
all 180"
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
+ 122 17
+ 128 1
+ 107 5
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
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
+ 229 1
= 340 326
imp 341 89
all 342
imp 343 89
+ 331 107
= 17 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
= 7 0
imp 353 89
all 354
imp 355 89
v n9
s 357
* 358 5
s 359
= 340 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 107
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
v n10
= 7 374
imp 375 89
all 376
imp 377 89
v n8
+ 107 379
* 380 380
+ 381 107
s 382
v n13
* 383 384
s 385
= 7 386
imp 387 89
all 388
imp 389 89
v n14
* 1 386
+ 392 5
= 391 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 390 398
imp 399 89
s 18
+ 401 1
s 229
* 403 122
s 404
= 402 405
imp 406 89
all 407
imp 408 89
* 1 405
+ 410 18
= 208 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 409 416
imp 417 89
imp 418 89
imp 400 419
imp 420 89
imp 421 89
imp 304 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 378 430
all 431
imp 432 89
imp 373 433
imp 434 89
imp 435 89
imp 339 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 419
imp 445 89
imp 446 89
imp 304 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 356 455
all 456
imp 457 89
imp 352 458
imp 459 89
imp 460 89
imp 339 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
hyp
= 5 0
= 17 0
* 51 17
s 472
= 207 473
imp 474 89
all 475
imp 476 89
* 1 473
+ 478 122
= 107 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 477 484
imp 485 89
= 7 473
imp 487 89
all 488
imp 489 89
+ 478 5
= 107 491
imp 492 89
all 493
imp 494 89
imp 495 89
imp 490 496
imp 497 89
= 107 1
imp 498 499
imp 486 500
* 51 107
s 502
= 155 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 17
= 122 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
= 7 503
imp 517 89
all 518
imp 519 89
+ 508 5
= 122 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 528 99
imp 516 529
all 530
v n6
= 532 297
imp 533 89
all 534
imp 535 89
imp 536 89
imp 295 537
imp 538 89
= 532 309
imp 540 89
all 541
imp 542 89
imp 543 89
imp 308 544
imp 545 89
imp 546 99
imp 539 547
all 548
all 549
all 550
spec 322 5 469
spec 551 1 552
spec 320 0 553
spec 531 17 554
spec 501 0 555
mp 352 556 469
mp 339 557 469
intro 558
mp 457 469 469
intro 560
intro 561
mp 459 469 562
intro 563
dne 564
mp 457 559 565
intro 566
mp 352 469 469
intro 568
intro 569
mp 459 469 570
intro 571
dne 572
mp 352 567 573
intro 574
mp 460 469 469
intro 576
intro 577
mp 462 469 578
intro 579
dne 580
mp 460 575 581
intro 582
mp 339 469 469
intro 584
intro 585
mp 462 469 586
intro 587
dne 588
mp 339 583 589
intro 590
mp 463 591 469
mp 471 469 592
intro 593
gen 594
mp 465 469 595
intro 596
dne 597
mp 470 469 598
intro 599
gen 600
mp 468 469 601
intro 602
dne 603
intro 604
gen 605
gen 606
gen 607
gen 608
intro 609
* 291 1
+ 611 5
= 612 208
imp 613 89
all 614
imp 615 89
imp 616 89
imp 308 617
imp 618 89
+ 611 17
= 620 208
imp 621 89
all 622
imp 623 89
imp 624 89
imp 295 625
imp 626 89
* 206 208
s 628
= 340 629
imp 630 89
all 631
imp 632 89
* 629 1
+ 634 107
= 635 532
imp 636 89
all 637
imp 638 89
imp 639 89
imp 633 640
imp 641 89
= 7 629
imp 643 89
all 644
imp 645 89
+ 634 5
= 647 532
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
= 17 1
imp 654 655
imp 642 656
* 209 532
s 658
= 155 659
imp 660 89
all 661
imp 662 89
* 659 1
+ 664 17
v n7
= 665 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 663 671
imp 672 89
= 7 659
imp 674 89
all 675
imp 676 89
+ 664 5
= 678 666
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 99
imp 673 686
all 687
= 235 379
imp 689 89
all 690
imp 691 89
imp 692 89
imp 233 693
imp 694 89
= 247 379
imp 696 89
all 697
imp 698 89
imp 699 89
imp 246 700
imp 701 89
imp 702 99
imp 695 703
all 704
all 705
spec 259 122 469
spec 706 261 707
spec 688 5 708
spec 657 1 709
* 1 629
+ 711 5
= 532 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 646 717
imp 718 89
imp 719 654
* 154 532
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 666 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
* 722 1
+ 736 5
= 737 666
imp 738 89
all 739
imp 740 89
imp 741 89
imp 726 742
imp 743 89
imp 735 744
all 745
= 379 268
imp 747 89
all 748
imp 749 89
imp 750 89
imp 266 751
imp 752 89
= 277 379
imp 754 89
all 755
imp 756 89
imp 757 89
imp 266 758
imp 759 89
imp 753 760
all 761
all 762
spec 288 122 469
spec 763 107 764
spec 746 17 765
spec 720 5 766
mp 304 767 469
mp 627 710 768
spec 720 1 766
mp 316 770 469
mp 619 769 771
intro 772
intro 773
gen 774
gen 775
gen 776
gen 777
gen 778
mp 323 610 779
intro 780
mp 266 469 469
intro 782
intro 783
mp 274 469 784
intro 785
dne 786
mp 266 469 787
mp 272 469 469
intro 789
intro 790
mp 274 469 791
intro 792
dne 793
spec 622 1 469
* 291 5
+ 796 17
= 797 1
= 1 208
refl 122
law 800
subst 799 122 268 469 801
= 797 42
= 611 296
spec 66 262 469
spec 804 1 805
refl 277
law 807
subst 803 276 267 806 808
subst 798 268 122 802 809
mp 278 795 810
intro 811
mp 624 469 812
intro 813
gen 814
mp 271 794 815
intro 816
dne 817
mp 281 788 818
intro 819
intro 820
gen 821
gen 822
gen 823
gen 824
mp 289 781 825
intro 826
imp 219 89
all 828
= 107 17
+ 214 17
= 215 831
+ 1 122
+ 1 107
= 833 834
= 122 107
imp 835 836
+ 1 208
= 838 13
= 208 5
imp 839 840
all 841
spec 46 107 469
spec 842 17 843
spec 837 214 844
* 209 17
+ 846 122
= 847 1
= 532 1
* 209 1
+ 850 107
+ 846 107
= 851 852
= 1 5
= 1 17
= 8 107
imp 856 89
all 857
imp 858 89
imp 859 655
imp 116 860
spec 197 5 469
spec 861 1 862
= 340 209
imp 864 89
all 865
imp 866 89
s 532
= 207 868
imp 869 89
all 870
imp 871 89
* 209 5
+ 873 107
= 874 532
+ 850 122
= 876 532
imp 877 182
imp 875 878
imp 872 879
+ 209 1
s 666
= 881 882
imp 883 89
all 884
imp 885 89
* 868 5
+ 887 122
= 888 666
* 868 1
+ 890 208
= 891 666
imp 892 182
imp 889 893
imp 886 894
all 895
+ 868 1
s 379
= 897 898
imp 899 89
all 900
imp 901 89
* 882 5
+ 903 208
= 904 379
* 882 1
+ 906 17
= 907 379
imp 908 182
imp 905 909
imp 902 910
all 911
all 912
= 207 358
imp 914 89
all 915
imp 916 89
* 898 5
+ 918 107
= 919 357
* 898 1
+ 921 17
= 922 357
imp 923 182
imp 920 924
imp 917 925
all 926
all 927
all 928
= 215 374
= 218 374
imp 931 182
imp 930 932
imp 213 933
all 934
all 935
all 936
all 937
spec 227 208 469
spec 938 122 939
spec 929 17 940
spec 913 107 941
spec 896 1 942
spec 880 5 943
mp 867 944 469
mp 219 945 469
mp 216 946 469
mp 103 863 947
= 881 868
imp 949 89
all 950
imp 951 89
= 847 532
= 851 532
imp 954 859
imp 953 955
imp 952 956
= 897 882
imp 958 89
all 959
imp 960 89
+ 887 208
= 962 666
+ 890 122
= 964 666
imp 965 182
imp 963 966
imp 961 967
all 968
+ 882 1
= 970 898
imp 971 89
all 972
imp 973 89
+ 903 532
= 975 379
imp 976 909
imp 974 977
all 978
all 979
spec 929 107 940
spec 980 17 981
spec 969 5 982
spec 957 1 983
mp 213 984 469
mp 216 985 469
mp 219 986 469
mp 182 948 987
refl 5
law 989
subst 855 5 1 988 990
refl 1
law 992
subst 854 1 5 991 993
refl 831
law 995
subst 853 5 1 994 996
= 1 874
refl 218
law 999
subst 998 218 208 469 1000
subst 849 218 831 997 1001
subst 848 208 831 1002 469
mp 832 845 1003
mp 830 469 1004
intro 1005
gen 1006
mp 829 469 1007
intro 1008
dne 1009
mp 37 469 1010
intro 1011
gen 1012
mp 238 469 1013
intro 1014
dne 1015
intro 1016
mp 251 469 469
intro 1018
intro 1019
mp 253 469 1020
intro 1021
dne 1022
mp 251 1017 1023
intro 1024
mp 246 469 469
intro 1026
intro 1027
mp 253 469 1028
intro 1029
dne 1030
mp 246 1025 1031
intro 1032
mp 254 1033 469
intro 1034
mp 239 469 469
intro 1036
intro 1037
mp 241 469 1038
intro 1039
dne 1040
mp 239 1035 1041
intro 1042
mp 233 469 469
intro 1044
intro 1045
mp 241 469 1046
intro 1047
dne 1048
mp 233 1043 1049
intro 1050
mp 242 1051 469
intro 1052
intro 1053
gen 1054
gen 1055
gen 1056
gen 1057
mp 260 827 1058
intro 1059
s 847
+ 1061 1
= 1062 847
imp 1063 89
all 1064
imp 1065 89
spec 167 215 469
+ 874 1
= 1068 847
imp 1069 89
all 1070
imp 1071 89
= 1062 874
imp 1073 89
all 1074
imp 1075 89
* 868 107
+ 1077 208
s 1078
+ 1079 1
* 868 17
+ 1081 122
= 1080 1082
imp 1083 89
all 1084
imp 1085 89
+ 1082 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
= 1080 5
imp 1092 89
all 1093
imp 1094 89
imp 1091 1095
imp 1086 1096
* 882 122
+ 1098 532
s 1099
+ 1100 1
= 1101 17
imp 1102 89
all 1103
imp 1104 89
= 1101 5
imp 1106 89
all 1107
imp 1108 89
imp 103 1109
imp 1105 1110
all 1111
s 215
spec 120 1113 469
spec 1112 218 1114
spec 1097 215 1115
+ 846 209
+ 1117 1
= 1118 874
imp 1119 89
all 1120
imp 1121 89
= 1062 1117
imp 1123 89
all 1124
imp 1125 89
+ 1077 868
= 1080 1127
imp 1128 89
all 1129
imp 1130 89
+ 1127 1
= 1132 5
imp 1133 89
all 1134
imp 1135 89
imp 1136 1095
imp 1131 1137
+ 214 206
spec 1112 1139 1114
spec 1138 218 1140
+ 846 206
+ 1142 1
= 1143 1117
imp 1144 89
all 1145
imp 1146 89
= 1062 1142
imp 1148 89
all 1149
imp 1150 89
+ 1077 209
= 1080 1152
imp 1153 89
all 1154
imp 1155 89
+ 1152 1
= 1157 5
imp 1158 89
all 1159
imp 1160 89
imp 1161 1095
imp 1156 1162
+ 214 229
spec 1112 1164 1114
spec 1163 1139 1165
= 1113 1164
= 1061 1
imp 1168 1095
spec 105 1113 469
spec 1169 1164 1170
= 1 1142
addS 214 107
law 1173
refl 1164
law 1175
subst 1172 1164 1113 1174 1176
mp 1167 1171 1177
mp 1151 1166 1178
+ 846 1
= 1180 846
imp 1181 89
all 1182
imp 1183 89
+ 1077 1
= 1185 1077
imp 1186 89
all 1187
imp 1188 89
= 881 5
imp 1190 89
all 1191
imp 1192 89
+ 1077 5
= 1157 1194
imp 1195 89
all 1196
imp 1197 89
imp 1193 1198
imp 1189 1199
+ 1098 1
= 1201 1098
imp 1202 89
all 1203
imp 1204 89
+ 1098 17
+ 1206 1
+ 1098 5
= 1207 1208
imp 1209 89
all 1210
imp 1211 89
imp 103 1212
imp 1205 1213
all 1214
* 898 208
+ 1216 1
= 1217 107
imp 1218 89
all 1219
imp 1220 89
+ 1216 17
+ 1222 1
= 1223 130
imp 1224 89
all 1225
imp 1226 89
imp 103 1227
imp 1221 1228
all 1229
all 1230
spec 139 214 469
spec 1231 214 1232
spec 1215 229 1233
spec 1200 206 1234
spec 92 214 469
mp 1184 1235 1236
mp 213 1237 469
mp 1147 1179 1238
mp 1126 1141 1239
+ 873 1
= 1241 874
imp 1242 89
all 1243
imp 1244 89
= 1118 873
imp 1246 89
all 1247
imp 1248 89
= 1132 1081
imp 1250 89
all 1251
imp 1252 89
+ 1081 1
= 1254 5
imp 1255 89
all 1256
imp 1257 89
imp 1258 1136
imp 1253 1259
+ 1098 882
+ 1261 1
= 1262 17
imp 1263 89
all 1264
imp 1265 89
= 1262 5
imp 1267 89
all 1268
imp 1269 89
imp 103 1270
imp 1266 1271
all 1272
spec 120 1139 469
spec 1273 217 1274
spec 1260 218 1275
* 209 154
+ 1277 1
= 1278 873
imp 1279 89
all 1280
imp 1281 89
= 1118 1277
imp 1283 89
all 1284
imp 1285 89
* 868 229
= 1132 1287
imp 1288 89
all 1289
imp 1290 89
+ 1287 1
= 1292 5
imp 1293 89
all 1294
imp 1295 89
imp 1296 1136
imp 1291 1297
* 206 6
spec 1273 1299 1274
spec 1298 217 1300
= 1139 1299
= 1117 1
imp 1303 1136
spec 105 1139 469
spec 1304 1299 1305
= 1 1277
mulS 206 5
law 1308
refl 1299
law 1310
subst 1307 1299 1139 1309 1311
mp 1302 1306 1312
mp 1286 1301 1313
= 881 209
imp 1315 89
all 1316
imp 1317 89
= 897 868
imp 1319 89
all 1320
imp 1321 89
= 340 5
imp 1323 89
all 1324
imp 1325 89
= 1292 887
imp 1327 89
all 1328
imp 1329 89
imp 1326 1330
imp 1322 1331
= 970 882
imp 1333 89
all 1334
imp 1335 89
* 882 17
+ 1337 1
= 1338 903
imp 1339 89
all 1340
imp 1341 89
imp 103 1342
imp 1336 1343
all 1344
+ 898 1
= 1346 107
imp 1347 89
all 1348
imp 1349 89
* 898 17
+ 1351 1
= 1352 143
imp 1353 89
all 1354
imp 1355 89
imp 103 1356
imp 1350 1357
all 1358
all 1359
spec 152 206 469
spec 1360 206 1361
spec 1345 6 1362
spec 1332 1 1363
spec 92 206 469
mp 1318 1364 1365
mp 190 1366 469
mp 1282 1314 1367
mp 1249 1276 1368
= 218 218
spec 1243 17 469
mp 1370 1371 1000
intro 1372
mp 1245 1369 1373
mp 1122 1240 1374
mp 1076 1116 1375
= 218 215
= 874 1
imp 1378 1091
spec 105 218 469
spec 1379 215 1380
= 1 847
refl 215
law 1383
subst 1382 215 208 469 1384
subst 1378 208 215 1385 469
mp 1377 1381 1386
mp 1072 1376 1387
mp 1066 1067 1388
intro 1389
imp 182 89
spec 204 1 469
spec 203 5 1392
mp 1391 1393 469
mp 190 1390 1394
intro 1395
dne 1396
intro 1397
intro 1398
intro 1399
gen 1400
gen 1401
gen 1402
gen 1403
gen 1404
gen 1405
mp 228 1060 1406
intro 1407
imp 854 89
spec 193 1 469
spec 192 5 1410
imp 116 89
imp 1412 859
spec 184 5 469
spec 1413 1 1414
mp 178 1415 469
mp 182 1411 1416
imp 655 116
spec 105 5 469
spec 1418 1 1419
subst 854 1 5 469 993
mp 99 1420 1421
mp 103 469 1422
intro 1423
mp 1409 1417 1424
intro 1425
gen 1426
gen 1427
mp 205 1408 1428
intro 1429
= 155 17
imp 1431 89
all 1432
imp 1433 89
spec 167 5 469
= 340 17
imp 1436 89
all 1437
imp 1438 89
imp 103 1326
imp 1439 1440
= 207 17
imp 1442 89
all 1443
imp 1444 89
= 207 5
imp 1446 89
all 1447
imp 1448 89
imp 103 1449
imp 1445 1450
all 1451
spec 120 6 469
spec 1452 1 1453
spec 1441 5 1454
imp 655 89
imp 1456 1326
imp 116 1457
spec 193 5 469
spec 1458 1 1459
mp 103 1460 469
mp 186 1461 469
mp 190 1455 1462
mp 182 1463 469
mp 1434 1435 1464
intro 1465
dne 1466
intro 1467
intro 1468
gen 1469
gen 1470
mp 198 1430 1471
intro 1472
spec 176 1 469
mp 170 1474 469
= 207 107
imp 1476 89
all 1477
imp 1478 89
spec 1477 1 469
+ 206 5
= 1481 1
= 1 107
= 1 128
refl 130
law 1485
subst 1484 130 17 469 1486
refl 17
law 1488
subst 1483 17 130 1487 1489
= 1481 123
subst 855 5 171 469 990
+ 51 834
+ 107 171
+ 122 6
= 1 1495
= 1495 1
+ 107 324
+ 51 5
+ 122 1499
= 1500 1
+ 51 108
+ 122 5
+ 51 1503
= 1504 324
= 123 833
spec 15 107 469
spec 1506 1 1507
refl 1502
law 1509
subst 1505 108 834 1508 1510
+ 122 324
+ 51 123
= 1512 1513
+ 208 8
+ 208 1
+ 5 1516
= 1515 1517
all 1518
spec 34 107 469
spec 1519 51 1520
spec 1514 1 1521
subst 1501 1502 1493 1511 1522
= 1495 123
= 6 1
+ 1 51
spec 15 1 469
spec 14 51 1527
+ 5 51
= 1 1529
= 1529 1
+ 1 0
s 1532
+ 5 0
s 1534
= 1535 171
add0 1
law 1537
refl 1533
law 1539
subst 1536 1532 1 1538 1540
addS 1 0
law 1542
subst 1531 1533 171 1541 1543
refl 1526
law 1545
subst 1530 1526 171 1544 1546
subst 1525 1526 324 1528 1547
refl 1494
law 1549
subst 1524 171 324 1548 1550
subst 1497 1498 1493 1523 1551
subst 1496 1494 1493 1552 1550
+ 51 107
+ 1554 1
+ 51 122
+ 1556 5
= 1557 1
+ 1556 1
= 1559 1513
+ 1499 1
+ 51 8
= 1561 1562
all 1563
spec 23 51 469
spec 1564 107 1565
spec 1560 1 1566
subst 1558 1502 1493 1511 1567
= 1481 13
= 206 1
+ 107 51
spec 1506 51 1507
+ 122 51
= 1 1573
= 1573 1
+ 107 0
s 1576
+ 122 0
s 1578
= 1579 171
add0 107
law 1581
refl 1577
law 1583
subst 1580 1576 107 1582 1584
addS 107 0
law 1586
subst 1575 1577 229 1585 1587
refl 1571
law 1589
subst 1574 1571 229 1588 1590
subst 1570 1571 1554 1572 1591
refl 340
law 1593
subst 1569 229 1554 1592 1594
subst 1482 1555 1493 1568 1595
subst 1482 1493 1494 1553 1596
subst 1491 171 5 1492 1597
subst 1482 130 17 1490 1598
mp 1436 1480 1599
intro 1600
mp 1479 469 1601
intro 1602
gen 1603
mp 174 1475 1604
intro 1605
dne 1606
mp 1439 469 1607
intro 1608
= 107 108
subst 854 1 0 469 993
= 1 1576
+ 17 0
add0 17
law 1614
refl 1613
law 1616
subst 1612 1613 17 1615 1617
subst 1610 0 1 1611 1618
subst 499 25 5 469 1619
mp 37 469 1620
intro 1621
dne 1622
mp 1439 469 1623
intro 1624
mp 170 1609 1625
intro 1626
dne 1627
mp 1439 469 1628
intro 1629
gen 1630
mp 102 469 1631
intro 1632
dne 1633
intro 1634
intro 1635
gen 1636
gen 1637
mp 194 1473 1638
intro 1639
imp 190 89
= 8 154
imp 1642 89
all 1643
imp 1644 89
imp 1641 1645
all 1646
imp 184 1647
all 1648
imp 97 89
= 8 0
imp 1651 89
all 1652
imp 1653 89
imp 1650 1654
all 1655
ind 184
spec 97 1 469
mp 97 469 1658
intro 1659
dne 1660
intro 1661
gen 1662
mp 1656 1657 1663
= 25 229
imp 1665 89
all 1666
imp 1667 89
= 8 206
imp 1669 89
all 1670
imp 1671 89
spec 161 1 469
spec 160 17 1673
= 123 5
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
= 8 122
imp 1680 89
all 1681
imp 1682 89
imp 1679 1683
spec 1684 1 469
= 207 6
imp 1686 89
all 1687
imp 1688 89
imp 1678 1689
spec 161 17 469
spec 1690 1 1691
mp 116 1692 469
subst 1449 171 5 1492 1693
mp 1439 469 1694
intro 1695
mp 1412 1685 1696
mp 859 1674 1697
subst 1672 171 5 1492 1698
mp 1668 469 1699
intro 1700
gen 1701
mp 174 1475 1702
intro 1703
dne 1704
mp 1645 469 1705
intro 1706
= 8 229
imp 1708 89
all 1709
imp 1710 89
spec 97 6 469
subst 1711 0 1 1611 1712
mp 1645 469 1713
intro 1714
mp 170 1707 1715
intro 1716
dne 1717
intro 1718
gen 1719
intro 1720
gen 1721
mp 1649 1664 1722
mp 185 1640 1723
intro 1724
= 171 0
imp 1726 89
= 6 171
imp 1728 89
all 1729
imp 1730 89
imp 1727 1731
imp 176 1732
all 1733
= 0 0
imp 1735 89
= 0 171
imp 1737 89
all 1738
imp 1739 89
imp 1736 1740
ind 176
refl 0
law 1743
mp 1735 469 1744
intro 1745
dne 1746
intro 1747
mp 1741 1742 1748
= 171 171
spec 1729 1 469
refl 171
law 1752
mp 1750 1751 1753
intro 1754
intro 1755
intro 1756
gen 1757
mp 1734 1749 1758
mp 177 1725 1759
intro 1760
nz 1
law 1762
+ 5 171
= 1764 1534
+ 1 6
= 1766 1532
= 6 0
imp 1767 1768
+ 1 154
= 1770 13
= 154 5
imp 1771 1772
all 1773
spec 46 171 469
spec 1774 0 1775
spec 1769 5 1776
+ 17 6
= 1778 1
+ 154 5
= 1780 1
= 1 1613
add0 5
law 1783
refl 1534
law 1785
subst 1782 1534 5 1784 1786
subst 1781 5 1534 1787 469
+ 51 13
= 1 1780
+ 51 17
+ 1791 5
= 1792 1
+ 51 18
= 1794 324
= 25 42
spec 15 5 469
spec 1796 1 1797
refl 1562
law 1799
subst 1795 8 13 1798 1800
+ 1791 1
+ 51 25
= 1802 1803
spec 1564 5 1565
spec 1804 1 1805
subst 1793 1562 1789 1801 1806
= 1780 13
= 154 1
spec 1796 51 1797
+ 17 51
= 1 1811
= 1811 1
s 1613
= 1814 171
refl 1535
law 1816
subst 1815 1534 5 1784 1817
addS 5 0
law 1819
subst 1813 1535 6 1818 1820
refl 1529
law 1822
subst 1812 1529 6 1821 1823
subst 1809 1529 1499 1810 1824
refl 7
law 1826
subst 1808 6 1499 1825 1827
subst 1781 1561 1789 1807 1828
subst 1790 7 1789 1829 1827
+ 5 324
+ 17 1499
= 1832 1
+ 17 324
= 1834 1803
+ 107 8
+ 5 108
= 1836 1837
all 1838
spec 34 5 469
spec 1839 51 1840
spec 1835 1 1841
subst 1833 1562 1789 1801 1842
= 1778 25
refl 1764
law 1845
subst 1844 171 324 1548 1846
subst 1779 1831 1789 1843 1847
subst 1779 1789 7 1830 1848
subst 1779 7 1534 1788 1849
mp 1765 1777 1850
mp 1726 1763 1851
mp 89 469 1852
intro 1853
gen 1854
mp 165 469 1855
intro 1856
dne 1857
intro 1858
gen 1859
mp 168 1761 1860
intro 1861
= 340 154
imp 1863 89
all 1864
imp 1865 89
spec 1864 1 469
+ 229 5
= 1868 171
= 1 130
refl 25
law 1871
subst 1870 25 5 469 1872
subst 855 5 25 1873 990
= 1868 1
+ 51 42
s 25
s 130
= 1 1878
= 1878 1
+ 42 51
+ 5 107
+ 1882 51
= 1883 1
+ 1 1791
= 1831 1562
spec 34 1 469
spec 33 51 1887
spec 1886 17 1888
+ 1 1811
+ 5 1571
= 1891 8
= 108 834
spec 15 17 469
spec 1893 51 1894
refl 1890
law 1896
subst 1892 1811 1791 1895 1897
+ 1882 1
= 1899 1837
spec 23 1 469
spec 22 17 1901
spec 1900 51 1902
subst 1884 1890 1885 1898 1903
subst 1884 1885 1876 1889 1904
s 42
= 1 1883
+ 42 0
s 1908
+ 1882 0
s 1910
= 1911 171
add0 42
law 1913
refl 1909
law 1915
subst 1912 1908 42 1914 1916
addS 42 0
law 1918
subst 1884 1909 1906 1917 1919
refl 1881
law 1921
subst 1907 1881 1906 1920 1922
= 1878 171
spec 1893 1 1894
refl 1877
law 1926
subst 1924 25 42 1925 1927
subst 1880 1906 1881 1923 1928
subst 1880 1881 1876 1905 1929
subst 1879 1877 1876 1930 1927
+ 1554 5
= 1932 1
+ 51 130
= 1934 324
refl 1803
law 1936
subst 1935 25 42 1925 1937
= 1555 1502
spec 1564 17 1565
spec 1939 1 1940
subst 1933 1803 1876 1938 1941
= 1868 13
= 229 1
= 1 1571
= 1571 1
= 1577 171
refl 1814
law 1948
subst 1947 1613 17 1615 1949
addS 17 0
law 1951
subst 1946 1814 154 1950 1952
refl 1811
law 1954
subst 1945 1811 154 1953 1955
subst 1944 1811 1791 1895 1956
refl 155
law 1958
subst 1943 154 1791 1957 1959
subst 1875 1802 1876 1942 1960
subst 1875 1876 1877 1931 1961
subst 1869 25 5 1874 1962
mp 156 1867 1963
intro 1964
mp 1866 469 1965
intro 1966
gen 1967
mp 102 469 1968
intro 1969
dne 1970
intro 1971
gen 1972
gen 1973
mp 162 1862 1974
intro 1975
* 208 107
+ 1977 1
= 1978 141
imp 1979 89
all 1980
imp 1981 89
* 532 122
+ 1983 1
= 1984 1977
imp 1985 89
all 1986
imp 1987 89
* 5 107
* 122 1
+ 1989 1990
+ 1977 1991
= 1992 141
spec 1986 1991 469
* 17 122
+ 1995 64
+ 1983 1996
* 1 107
= 1997 1998
+ 208 5
+ 532 17
= 1 2001
refl 2000
law 2003
subst 2002 2000 122 469 2004
subst 799 122 2000 2005 801
* 2001 5
+ 1995 2007
+ 1983 2008
* 2001 1
= 2009 2010
= 1 1503
refl 108
law 2013
subst 2012 108 17 469 2014
subst 1483 17 108 2015 1489
= 2009 1
* 1 208
* 107 208
+ 1989 2019
+ 2018 2020
+ 64 2021
* 2000 108
* 2001 1503
= 1 2024
= 2024 1
+ 5 208
* 2027 834
+ 17 532
+ 5 122
* 2029 2030
= 2031 1
+ 64 1989
+ 2018 2019
+ 2033 2034
* 5 17
+ 2036 1995
* 5 532
* 122 532
+ 2038 2039
+ 2037 2040
= 2041 1
+ 1989 2034
+ 64 2043
+ 1995 2040
+ 2036 2045
+ 2036 1
= 2046 2047
+ 2038 1
+ 1995 2049
+ 1995 1
+ 2038 2051
= 2050 2052
+ 2019 8
+ 2019 1
+ 5 2055
= 2054 2056
all 2057
spec 34 1989 469
spec 2058 2018 2059
spec 2053 2019 2060
refl 2044
law 2062
subst 2048 2043 2021 2061 2063
+ 2037 1
+ 2036 2051
= 2065 2066
* 17 107
+ 2068 5
+ 2069 1
+ 2068 8
= 2070 2071
all 2072
spec 23 64 469
spec 2073 1989 2074
spec 2067 2034 2075
subst 2042 2044 2022 2064 2076
* 5 834
* 208 834
+ 2078 2079
* 17 2030
* 532 2030
+ 2081 2082
= 2083 1
+ 2033 2079
+ 2037 2082
= 2086 2065
= 2082 1
* 208 1
+ 2089 1977
* 532 5
+ 2091 1983
= 2092 1
+ 2018 1977
+ 2038 1983
= 2095 2049
* 532 1
* 1 532
= 2097 2098
spec 66 208 469
spec 2099 107 2100
refl 2094
law 2102
subst 2096 1977 2019 2101 2103
+ 1 1983
= 2092 2105
spec 2099 1 2100
refl 2090
law 2108
subst 2106 2089 2018 2107 2109
subst 2093 2094 2034 2104 2110
* 532 8
+ 2091 2097
= 2112 2113
* 666 8
* 666 5
* 666 1
+ 2116 2117
= 2115 2118
all 2119
spec 74 208 469
spec 2120 1 2121
spec 2114 107 2122
subst 2088 2090 2034 2111 2123
refl 2085
law 2125
subst 2087 2079 2034 2124 2126
+ 1 2082
= 2083 2128
= 2081 1
+ 59 1989
+ 69 1995
+ 1 1995
= 2132 2133
* 1 17
= 70 2135
spec 66 5 469
spec 2136 1 2137
refl 2131
law 2139
subst 2134 59 64 2138 2140
* 107 8
* 107 1
+ 143 2143
= 2142 2144
all 2145
spec 74 5 469
spec 2146 1 2147
spec 72 107 2148
subst 2130 2131 2033 2141 2149
refl 2080
law 2151
subst 2129 2078 2033 2150 2152
subst 2084 2085 2035 2127 2153
* 2029 1
+ 70 2097
= 2155 2156
* 130 1
+ 2143 59
= 2158 2159
all 2160
spec 80 5 469
spec 2161 208 2162
spec 2157 834 2163
subst 2032 2080 2035 2154 2164
subst 2032 2035 2022 2077 2165
* 2027 108
* 2029 1503
= 2168 2155
refl 2167
law 2170
subst 2169 108 834 1508 2171
* 1 1503
= 2024 2173
+ 532 1
+ 1 532
= 2175 2176
spec 15 208 469
spec 2177 5 2178
refl 2023
law 2180
subst 2174 2000 2027 2179 2181
subst 2026 2167 2028 2172 2182
subst 2026 2028 2022 2166 2183
subst 2025 2023 2022 2184 2181
+ 2018 1989
+ 64 2186
+ 2019 2187
+ 2038 1995
+ 2036 2189
+ 2039 2190
= 2191 1
+ 2019 2186
+ 64 2193
+ 2039 2189
+ 2036 2195
= 2196 2047
= 2195 1
+ 2019 1989
+ 2018 2199
+ 2039 1995
+ 2038 2201
= 2202 2049
+ 2039 1
+ 1 2039
= 2204 2205
spec 15 2019 469
spec 2206 1989 2207
refl 2200
law 2209
subst 2203 2199 2020 2208 2210
+ 2039 2049
+ 2038 2204
= 2212 2213
* 208 666
+ 2215 8
+ 2215 1
+ 5 2217
= 2216 2218
all 2219
spec 34 2019 469
spec 2220 2018 2221
spec 2214 1989 2222
subst 2198 2200 2021 2211 2223
refl 2194
law 2225
subst 2197 2193 2021 2224 2226
+ 2039 2047
+ 2036 2204
= 2228 2229
spec 2220 64 2221
spec 2230 2186 2231
subst 2192 2194 2022 2227 2232
* 2000 1
+ 1989 2234
+ 2019 2235
+ 2039 2008
= 2237 2204
= 2008 1
+ 64 2018
+ 1989 2240
+ 2036 2038
+ 1995 2242
= 2243 1
+ 1989 2018
+ 64 2245
+ 1995 2038
+ 2036 2247
= 2248 2047
= 2051 2133
spec 15 1989 469
spec 2250 2018 2251
refl 2246
law 2253
subst 2249 2245 2186 2252 2254
+ 1995 2047
= 2256 2066
spec 2058 64 2059
spec 2257 2018 2258
subst 2244 2246 2187 2255 2259
= 2008 2051
= 2007 1
* 2027 1
* 2029 5
= 2264 1
+ 59 2089
+ 69 2091
= 2267 1
+ 64 2089
+ 2036 2091
= 2270 2047
refl 2269
law 2272
subst 2271 2089 2018 2107 2273
+ 1 2091
= 2267 2275
refl 2266
law 2277
subst 2276 59 64 2138 2278
subst 2268 2269 2240 2274 2279
spec 2157 1 2163
subst 2265 2266 2240 2280 2281
= 2007 64
refl 2234
law 2284
subst 2283 2000 2027 2179 2285
subst 2262 2263 2240 2282 2286
refl 2235
law 2288
subst 2261 2234 2240 2287 2289
subst 2239 2241 2187 2260 2290
refl 2236
law 2292
subst 2238 2235 2187 2291 2293
+ 1 2008
= 2009 2295
+ 1977 2235
refl 2297
law 2298
subst 2296 1977 2019 2101 2299
subst 2017 2236 2188 2294 2300
subst 2017 2188 2022 2233 2301
subst 2017 2022 2023 2185 2302
subst 2011 108 17 2016 2303
subst 1999 2000 122 2006 2304
mp 1993 1994 2305
intro 2306
mp 1988 469 2307
intro 2308
gen 2309
mp 111 469 2310
intro 2311
dne 2312
mp 1982 469 2313
intro 2314
gen 2315
mp 126 469 2316
intro 2317
dne 2318
intro 2319
intro 2320
gen 2321
gen 2322
gen 2323
gen 2324
mp 153 1976 2325
intro 2326
+ 208 107
+ 2328 1
= 2329 128
imp 2330 89
all 2331
imp 2332 89
+ 532 122
+ 2334 1
= 2335 2328
imp 2336 89
all 2337
imp 2338 89
+ 2328 8
= 2340 128
spec 2337 8 469
+ 2334 18
= 2343 834
+ 2001 1
= 2343 2345
= 2343 1
+ 107 208
+ 5 2348
+ 1 2349
+ 2000 108
+ 2001 1503
= 1 2352
= 2352 1
+ 2027 834
+ 2029 2030
= 2356 1
+ 1 2348
+ 5 2358
spec 1839 1 1840
spec 32 2348 2360
+ 208 834
+ 5 2362
+ 532 2030
+ 17 2364
= 2365 25
= 2364 1
+ 1 2328
+ 5 2334
= 2369 8
spec 2177 107 2178
refl 2368
law 2372
subst 2370 2328 2348 2371 2373
+ 532 8
+ 5 2175
= 2375 2376
+ 666 8
+ 666 1
+ 5 2379
= 2378 2380
all 2381
spec 34 208 469
spec 2382 1 2383
spec 2377 107 2384
subst 2367 2368 2358 2374 2385
refl 2363
law 2387
subst 2366 2362 2358 2386 2388
+ 2029 1
+ 17 2175
= 2390 2391
+ 130 1
= 2393 1836
all 2394
spec 23 5 469
spec 2395 208 2396
spec 2392 834 2397
subst 2357 2363 2359 2389 2398
subst 2357 2359 2350 2361 2399
+ 2027 108
+ 2029 1503
= 2402 2390
refl 2401
law 2404
subst 2403 108 834 1508 2405
+ 1 1503
= 2352 2407
refl 2351
law 2409
subst 2408 2000 2027 2179 2410
subst 2354 2401 2355 2406 2411
subst 2354 2355 2350 2400 2412
subst 2353 2351 2350 2413 2410
+ 2348 13
+ 122 532
+ 5 17
+ 2416 2417
= 2418 1
+ 1 2027
+ 107 2420
+ 5 2029
+ 122 2422
= 2423 1
+ 107 2027
+ 1 2425
+ 122 2029
+ 5 2427
= 2428 8
+ 122 25
+ 17 123
= 2430 2431
spec 1519 5 1520
spec 2432 208 2433
refl 2426
law 2435
subst 2429 2425 2349 2434 2436
+ 122 8
+ 5 123
= 2438 2439
spec 1519 1 1520
spec 2440 2027 2441
subst 2424 2426 2350 2437 2442
+ 208 13
+ 107 2444
+ 532 2417
+ 122 2446
= 2447 123
= 2446 1
+ 1 2000
+ 5 2001
= 2451 8
refl 2450
law 2453
subst 2452 2000 2027 2179 2454
spec 2377 5 2384
subst 2449 2450 2420 2455 2456
refl 2445
law 2458
subst 2448 2444 2420 2457 2459
+ 2416 1
+ 122 2175
= 2461 2462
+ 2000 1
= 2464 1515
all 2465
spec 23 107 469
spec 2466 208 2467
spec 2463 13 2468
subst 2419 2445 2421 2460 2469
subst 2419 2421 2350 2443 2470
+ 2348 8
+ 2416 18
= 2473 2461
refl 2472
law 2475
subst 2474 8 13 1798 2476
+ 1 18
= 2343 2478
refl 2340
law 2480
subst 2479 2328 2348 2371 2481
subst 2347 2472 2415 2477 2482
subst 2347 2415 2350 2471 2483
subst 2347 2350 2351 2414 2484
subst 2346 108 17 2016 2485
subst 2344 2000 122 2006 2486
mp 2341 2342 2487
intro 2488
mp 2339 469 2489
intro 2490
gen 2491
mp 111 469 2492
intro 2493
dne 2494
mp 2333 469 2495
intro 2496
gen 2497
mp 126 469 2498
intro 2499
dne 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 140 2327 2507
intro 2508
= 123 17
imp 2510 89
all 2511
imp 2512 89
= 1516 107
imp 2514 89
all 2515
imp 2516 89
= 2438 17
spec 2515 8 469
+ 208 18
= 2520 1
= 2520 13
= 1 122
+ 208 17
= 1 2524
refl 1503
law 2526
subst 2525 1503 107 469 2527
refl 107
law 2529
subst 2523 107 1503 2528 2530
+ 1 2030
+ 1503 1
+ 2524 5
= 1 2534
= 2534 1
+ 2030 1
+ 17 208
+ 2538 5
= 2539 1
+ 5 833
spec 32 122 2360
+ 17 2000
= 2543 25
= 1516 838
spec 15 122 469
spec 2545 1 2546
refl 2439
law 2548
subst 2544 123 833 2547 2549
+ 2538 1
+ 17 1516
= 2551 2552
spec 2395 122 2396
spec 2553 1 2554
subst 2540 2439 2541 2550 2555
subst 2540 2541 2532 2542 2556
= 2534 13
spec 2545 5 2546
refl 2533
law 2560
subst 2558 1503 2030 2559 2561
subst 2536 2537 2532 2557 2562
subst 2535 2533 2532 2563 2561
+ 122 13
+ 208 2417
= 2566 1
+ 5 2524
= 2568 8
refl 2407
law 2570
subst 2569 1503 2030 2559 2571
all 2377
spec 34 122 469
spec 2573 1 2574
spec 1518 5 2575
subst 2567 2407 2532 2572 2576
= 2520 1516
refl 2438
law 2579
subst 2578 8 13 1798 2580
subst 2521 2565 2532 2577 2581
subst 2521 2532 2533 2564 2582
subst 2522 1503 107 2531 2583
subst 2521 108 17 2016 2584
mp 2518 2519 2585
intro 2586
mp 2517 469 2587
intro 2588
gen 2589
mp 111 469 2590
intro 2591
dne 2592
mp 2513 469 2593
intro 2594
gen 2595
mp 111 469 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
gen 2603
mp 121 2509 2604
intro 2605
= 1534 1
spec 101 0 469
= 1613 1
subst 2609 5 1 469 1784
mp 2607 2608 2610
intro 2611
intro 2612
gen 2613
gen 2614
mp 106 2606 2615
intro 2616
spec 95 1 469
spec 3 1 469
mp 3 2618 2619
intro 2620
gen 2621
mp 98 2617 2622
intro 2623
= 1532 1
spec 90 0 469
mp 2625 2626 1538
intro 2627
gen 2628
mp 93 2624 2629
intro 2630
* 69 171
* 5 171
* 17 2633
= 2632 2634
imp 84 2635
all 2636
* 59 0
* 1 0
* 5 2639
= 2638 2640
ind 84
* 69 0
= 2643 1
= 0 1
* 5 0
* 17 0
= 2647 70
= 1 2646
mul0 1
law 2650
refl 2639
law 2652
subst 2649 2639 0 2651 2653
refl 2646
law 2655
subst 2648 0 2639 2654 2656
= 1 2647
mul0 5
law 2659
subst 2658 2646 0 2660 2656
subst 2645 2646 2640 2657 2661
mul0 59
law 2663
subst 2644 0 2640 2662 2664
mp 2641 2642 2665
* 107 17
* 2667 6
= 2668 1
+ 82 69
* 2667 5
+ 2671 2667
= 2672 1
+ 83 69
* 107 69
+ 2675 2667
= 2676 1
+ 59 5
* 17 2678
+ 69 17
* 107 2680
= 2681 2143
* 17 6
= 1 2683
mulS 5 1
law 2685
refl 2633
law 2687
subst 2684 2633 2678 2686 2688
refl 2679
law 2690
subst 2682 2678 2633 2689 2691
= 1 2681
+ 69 1
* 107 2694
+ 2675 2143
= 2695 2696
* 122 8
* 122 5
+ 2699 1990
= 2698 2700
all 2701
spec 74 17 469
spec 2702 59 2703
spec 2697 5 2704
subst 2693 2679 2674 2705 2691
subst 2677 2679 2634 2692 2706
+ 1 2667
= 2672 2708
refl 2670
law 2710
subst 2709 82 83 469 2711
subst 2673 2674 2634 2707 2712
mulS 69 1
law 2714
subst 2669 2670 2634 2713 2715
intro 2716
gen 2717
mp 2637 2666 2718
gen 2719
gen 2720
mp 87 2631 2721
intro 2722
+ 107 17
* 2724 5
= 2725 1
* 1 18
* 5 2724
= 2728 1
+ 2135 64
+ 1989 2036
= 2731 1
+ 70 64
+ 143 2036
+ 143 1
= 2734 2735
spec 66 1 469
spec 65 5 2737
refl 2733
law 2739
subst 2736 64 59 2738 2740
+ 1 2036
= 2731 2742
spec 65 17 2737
refl 2730
law 2745
subst 2743 2135 70 2744 2746
subst 2732 2733 77 2741 2747
* 5 108
+ 1989 59
= 2749 2750
spec 74 1 469
spec 73 17 2752
spec 2751 5 2753
subst 2729 2730 77 2748 2754
* 2724 1
* 1 2724
= 2756 2757
spec 66 18 469
spec 2758 1 2759
subst 2726 2727 77 2755 2760
gen 2761
gen 2762
gen 2763
mp 81 2723 2764
intro 2765
* 17 1764
* 17 171
+ 69 2768
= 2767 2769
imp 72 2770
all 2771
* 5 1532
+ 59 2646
= 2773 2774
ind 72
* 17 1534
= 2777 1
= 69 1
+ 59 0
+ 69 0
= 2781 2694
refl 2780
law 2783
subst 2782 0 2646 2661 2784
= 1 2781
add0 59
law 2787
subst 2786 2780 59 2788 2784
subst 2779 2780 2774 2785 2789
= 2777 70
refl 2773
law 2792
subst 2791 1532 1 1538 2793
subst 2778 59 2774 2790 2794
mp 2775 2776 2795
* 107 1778
= 2797 1
* 17 9
* 107 401
= 2800 1
+ 68 17
* 107 18
+ 2803 107
= 2804 1
+ 71 17
+ 2667 143
+ 2807 107
= 2808 1
+ 70 17
+ 69 2810
+ 143 107
+ 2667 2812
+ 2667 1
= 2813 2814
* 107 6
= 1 2816
mulS 17 1
law 2818
refl 2768
law 2820
subst 2817 2768 2810 2819 2821
refl 2811
law 2823
subst 2815 2810 2768 2822 2824
+ 2807 1
+ 2667 2735
= 2826 2827
* 122 107
+ 2829 5
+ 2830 1
+ 2829 8
= 2831 2832
all 2833
spec 23 69 469
spec 2834 70 2835
spec 2828 17 2836
subst 2809 2811 2769 2825 2837
= 2804 834
refl 2802
law 2840
subst 2839 68 71 469 2841
subst 2805 2806 2769 2838 2842
mulS 17 8
law 2844
subst 2801 2802 2769 2843 2845
= 2797 2143
addS 5 1
law 2848
refl 2767
law 2850
subst 2847 1764 9 2849 2851
subst 2798 2799 2769 2846 2852
intro 2853
gen 2854
mp 2772 2796 2855
gen 2856
gen 2857
mp 75 2766 2858
intro 2859
* 171 5
= 2633 2861
imp 65 2862
all 2863
= 2639 48
ind 65
= 2646 1
* 0 5
= 1 2868
spec 49 1 469
refl 48
law 2871
subst 2869 48 0 2870 2872
subst 2867 0 48 2873 2651
mp 2865 2866 2874
= 2683 1
= 2680 1
+ 64 5
* 6 17
= 1 2879
spec 62 1 469
spec 61 5 2881
refl 2861
law 2883
subst 2880 2861 2878 2882 2884
= 2680 42
refl 2678
law 2887
subst 2886 59 64 469 2888
subst 2877 2878 2861 2885 2889
subst 2876 2678 2861 2890 2686
intro 2891
gen 2892
mp 2864 2875 2893
gen 2894
mp 67 2860 2895
intro 2896
* 6 171
+ 2633 171
= 2898 2899
imp 61 2900
all 2901
* 171 0
+ 2639 0
= 2903 2904
ind 61
* 6 0
= 2907 1
+ 2646 0
= 1 2909
add0 2639
law 2911
refl 2904
law 2913
subst 2910 2904 2639 2912 2914
subst 2645 2639 2904 2915 2654
mul0 171
law 2917
subst 2908 0 2904 2916 2918
mp 2905 2906 2919
* 154 6
= 2921 1
+ 58 6
* 154 5
+ 2924 154
= 2925 1
+ 60 6
+ 69 5
+ 2928 154
= 2929 1
+ 60 5
s 2931
+ 2928 17
s 2933
= 2934 1
+ 2678 1
s 2936
+ 2680 5
s 2938
= 2939 1
+ 2678 171
+ 2680 6
= 2942 1766
refl 2941
law 2944
subst 2943 2678 2633 2689 2945
= 1 2942
addS 2678 1
law 2948
subst 2947 2941 2937 2949 2945
subst 2940 2941 2899 2946 2950
= 2934 171
+ 2928 1
+ 2694 5
= 2953 2954
+ 2667 5
+ 2956 1
+ 2814 5
= 2957 2958
all 2959
spec 29 59 469
spec 2960 1 2961
spec 2955 5 2962
refl 2932
law 2964
subst 2952 2931 2936 2963 2965
subst 2935 2937 2899 2951 2966
addS 60 5
law 2968
subst 2930 2932 2899 2967 2969
= 2925 1770
refl 2923
law 2972
subst 2971 58 60 469 2973
subst 2926 2927 2899 2970 2974
mulS 6 1
law 2976
subst 2922 2923 2899 2975 2977
intro 2978
gen 2979
mp 2902 2920 2980
gen 2981
mp 63 2897 2982
intro 2983
* 51 171
= 2985 171
imp 56 2986
all 2987
* 51 0
= 2989 0
ind 56
mul0 51
law 2992
mp 2990 2991 2993
* 51 6
= 2995 1
+ 55 51
+ 325 51
= 2998 1
+ 55 0
s 3000
+ 325 0
s 3002
= 3003 1
s 55
= 326 171
refl 3005
law 3007
subst 3006 55 1 469 3008
= 3003 171
add0 55
law 3011
refl 3001
law 3013
subst 3010 3000 55 3012 3014
subst 3004 3005 171 3009 3015
addS 55 0
law 3017
subst 2999 3001 171 3016 3018
mulS 51 1
law 3020
subst 2996 2997 171 3019 3021
intro 3022
gen 3023
mp 2988 2994 3024
mp 57 2984 3025
intro 3026
* 5 51
= 3028 1
+ 2639 1
+ 2646 5
= 3031 1
= 3031 13
refl 3030
law 3034
subst 3033 2639 0 2651 3035
subst 3032 2 1 2619 3036
mulS 1 0
law 3038
subst 3029 3030 1 3037 3039
gen 3040
mp 54 3027 3041
intro 3042
* 0 171
= 3044 0
imp 49 3045
all 3046
* 0 0
= 3048 0
ind 49
mul0 0
law 3051
mp 3049 3050 3052
* 0 6
= 3054 1
+ 48 0
+ 2868 0
= 3057 1
add0 48
law 3059
subst 3058 48 0 469 3060
mulS 0 1
law 3062
subst 3055 3056 0 3061 3063
intro 3064
gen 3065
mp 3047 3053 3066
mp 50 3043 3067
intro 3068
= 108 25
imp 3070 830
= 123 8
= 122 5
imp 3072 3073
all 3074
spec 40 17 469
spec 3075 5 3076
spec 3071 1 3077
= 130 1
= 1882 1
spec 14 5 1527
subst 3080 13 8 3081 469
subst 3079 42 8 3082 1925
mp 36 3078 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 47 3069 3088
intro 3089
+ 17 171
= 3091 1764
imp 3092 37
imp 38 3093
all 3094
= 1534 1532
imp 3096 99
ind 38
subst 2609 1532 1 1538 469
subst 655 1534 1 3099 1787
intro 3100
mp 3097 3098 3101
= 1877 9
inj 25 8
law 3104
+ 107 6
= 3106 1
subst 3107 1764 9 2849 469
= 1 3106
addS 17 1
law 3110
refl 3091
law 3112
subst 3109 3091 1877 3111 3113
subst 1880 3091 9 3108 3114
mp 3103 3105 3115
mp 36 469 3116
intro 3117
intro 3118
gen 3119
mp 3095 3102 3120
gen 3121
gen 3122
mp 41 3090 3123
intro 3124
+ 107 18
= 3126 1
+ 2724 5
= 3128 1
+ 2417 1
+ 17 107
+ 3131 1
+ 17 108
= 3132 3133
spec 2395 17 2396
spec 3134 1 3135
= 3128 13
spec 1893 5 1894
refl 19
law 3139
subst 3137 18 2417 3138 3140
subst 3129 3130 31 3136 3141
= 1 3128
+ 2724 1
+ 107 25
= 3144 3145
= 2533 2438
all 3147
spec 23 17 469
spec 3148 5 3149
spec 3146 1 3150
subst 3143 19 20 3151 3140
subst 3127 19 31 3142 3152
gen 3153
gen 3154
gen 3155
mp 35 3125 3156
intro 3157
+ 17 13
+ 130 17
= 1 3160
spec 3148 1 3149
spec 2394 5 3162
refl 26
law 3164
subst 3161 26 3159 3163 3165
= 3126 108
refl 20
law 3168
subst 3167 8 13 1798 3169
subst 3127 3159 26 3166 3170
subst 3129 20 26 3171 3151
gen 3172
gen 3173
gen 3174
mp 30 3158 3175
intro 3176
+ 18 171
+ 17 1764
= 3178 3179
imp 21 3180
all 3181
+ 8 0
+ 5 1532
= 3183 3184
ind 21
+ 18 0
= 3187 1
= 18 25
= 1 1534
refl 1532
law 3191
subst 3190 1532 1 1538 3192
refl 8
law 3194
subst 3189 1 1532 3193 3195
add0 8
law 3197
subst 3188 8 3184 3196 3198
mp 3185 3186 3199
+ 2724 6
= 3201 1
s 19
s 3128
= 3204 1
s 20
s 3126
= 3207 1
+ 17 9
+ 107 401
= 3210 108
= 1 1778
subst 3212 1764 9 2849 1846
refl 3209
law 3214
subst 3211 9 1764 3213 3215
= 1 3210
addS 17 8
law 3218
subst 3217 3209 3206 3219 3215
subst 3208 3209 3179 3216 3220
= 3204 171
refl 3203
law 3223
subst 3222 19 20 469 3224
subst 3205 3206 3179 3221 3225
addS 18 1
law 3227
subst 3202 3203 3179 3226 3228
intro 3229
gen 3230
mp 3182 3200 3231
gen 3232
gen 3233
mp 24 3177 3234
intro 3235
+ 171 5
= 1764 3237
imp 14 3238
all 3239
= 1532 2
ind 14
+ 0 5
= 1 3243
refl 2
law 3245
subst 3244 2 1 2619 3246
subst 2607 1 2 3247 1538
mp 3241 3242 3248
= 401 1
s 13
+ 6 17
= 1 3252
spec 11 1 469
spec 10 5 3254
refl 3237
law 3256
subst 3253 3237 3251 3255 3257
= 401 171
refl 9
law 3260
subst 3259 8 13 469 3261
subst 3250 3251 3237 3258 3262
subst 1779 9 3237 3263 2849
intro 3264
gen 3265
mp 3240 3249 3266
gen 3267
mp 16 3236 3268
intro 3269
+ 6 171
s 1764
= 3271 3272
imp 10 3273
all 3274
+ 171 0
= 3276 1533
ind 10
+ 6 0
= 3279 1
subst 1728 1 1532 3193 1753
add0 171
law 3282
subst 3280 171 1533 3281 3283
mp 3277 3278 3284
+ 154 6
= 3286 1
s 7
s 1780
= 3289 1
s 9
s 401
= 3292 171
refl 3291
law 3294
subst 3293 9 1764 3213 3295
= 3289 171
refl 3288
law 3298
subst 3297 7 9 469 3299
subst 3290 3291 3272 3296 3300
addS 6 1
law 3302
subst 3287 3288 3272 3301 3303
intro 3304
gen 3305
mp 3275 3285 3306
gen 3307
mp 12 3270 3308
intro 3309
+ 0 171
= 3311 171
imp 3 3312
all 3313
+ 0 0
= 3315 0
ind 3
add0 0
law 3318
mp 3316 3317 3319
+ 0 6
= 3321 1
s 2
s 3243
= 3324 171
refl 3323
law 3326
subst 3325 2 1 469 3327
addS 0 1
law 3329
subst 3322 3323 171 3328 3330
intro 3331
gen 3332
mp 3314 3320 3333
mp 4 3310 3334"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) + n13)))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) :=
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
