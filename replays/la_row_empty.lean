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
v n6
+ 49 30
* 50 50
+ 51 49
s 52
v n7
* 53 54
s 55
= 23 56
imp 57 8
all 58
imp 59 8
v n8
* 2 56
+ 62 4
= 61 63
imp 64 8
all 65
imp 66 8
imp 67 8
imp 60 68
imp 69 8
+ 12 4
s 71
+ 72 2
s 31
* 74 32
s 75
= 73 76
imp 77 8
all 78
imp 79 8
* 2 76
+ 81 71
= 39 82
imp 83 8
all 84
imp 85 8
imp 86 8
imp 80 87
imp 88 8
imp 89 8
imp 70 90
imp 91 8
imp 92 8
imp 48 93
imp 94 8
imp 95 8
all 96
imp 97 8
imp 98 8
all 99
imp 100 8
imp 27 101
all 102
imp 103 8
imp 21 104
imp 105 8
imp 106 8
imp 21 107
imp 108 8
imp 109 8
all 110
imp 111 8
imp 112 8
all 113
imp 114 8
all 115
all 116
all 117"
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
v n5
+ 129 52
* 130 130
+ 131 129
s 132
v n6
* 133 134
s 135
= 7 136
imp 137 47
all 138
imp 139 47
v n7
* 1 136
+ 142 5
= 141 143
imp 144 47
all 145
imp 146 47
imp 147 47
imp 140 148
imp 149 47
s 18
+ 151 1
s 112
* 153 113
s 154
= 152 155
imp 156 47
all 157
imp 158 47
* 1 155
+ 160 18
= 0 161
imp 162 47
all 163
imp 164 47
imp 165 47
imp 159 166
imp 167 47
imp 168 47
imp 150 169
imp 170 47
imp 171 47
imp 128 172
imp 173 47
imp 174 47
all 175
imp 176 47
imp 177 47
all 178
imp 179 47
imp 111 180
all 181
imp 182 47
imp 107 183
imp 184 47
imp 185 47
imp 107 186
imp 187 47
imp 188 47
all 189
imp 190 47
= 17 100
imp 192 47
all 193
imp 194 47
imp 195 47
imp 98 196
imp 197 47
= 129 121
imp 199 47
all 200
imp 201 47
imp 202 47
imp 119 203
imp 204 47
+ 134 52
* 206 206
+ 207 134
s 208
* 209 141
s 210
= 7 211
imp 212 47
all 213
imp 214 47
v n8
* 1 211
+ 217 5
= 216 218
imp 219 47
all 220
imp 221 47
imp 222 47
imp 215 223
imp 224 47
= 129 161
imp 226 47
all 227
imp 228 47
imp 229 47
imp 159 230
imp 231 47
imp 232 47
imp 225 233
imp 234 47
imp 235 47
imp 205 236
imp 237 47
imp 238 47
all 239
imp 240 47
imp 241 47
all 242
imp 243 47
imp 111 244
all 245
imp 246 47
imp 198 247
imp 248 47
imp 249 47
imp 198 250
imp 251 47
imp 252 47
all 253
imp 254 47
imp 255 47
hyp
spec 256 0 257
* 86 0
s 259
= 87 260
imp 261 47
all 262
imp 263 47
* 1 260
+ 265 0
= 0 266
imp 267 47
all 268
imp 269 47
imp 270 47
imp 264 271
imp 272 47
* 112 0
s 274
= 72 275
imp 276 47
all 277
imp 278 47
* 1 275
+ 280 17
= 0 281
imp 282 47
all 283
imp 284 47
imp 285 47
imp 279 286
imp 287 47
+ 113 52
* 289 289
+ 290 113
s 291
* 292 129
s 293
= 7 294
imp 295 47
all 296
imp 297 47
* 1 294
+ 299 5
= 134 300
imp 301 47
all 302
imp 303 47
imp 304 47
imp 298 305
imp 306 47
* 153 0
s 308
= 152 309
imp 310 47
all 311
imp 312 47
* 1 309
+ 314 18
= 0 315
imp 316 47
all 317
imp 318 47
imp 319 47
imp 313 320
imp 321 47
imp 322 47
imp 307 323
imp 324 47
imp 325 47
imp 288 326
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
imp 273 337
imp 338 47
imp 339 47
imp 273 340
imp 341 47
spec 189 0 257
spec 91 259 257
mp 264 257 344
* 0 260
+ 346 0
= 0 347
spec 268 0 257
= 1 347
= 347 1
+ 0 0
add0 0
law 353
+ 1 0
= 347 355
= 346 1
* 0 86
spec 44 86 257
= 346 43
s 1
= 260 361
mul0 86
law 363
refl 260
law 365
subst 362 259 0 364 366
refl 346
law 368
subst 360 260 86 367 369
subst 357 358 0 359 370
refl 347
law 372
subst 356 346 0 371 373
subst 351 352 0 354 374
subst 350 347 0 375 373
mp 348 349 376
intro 377
mp 270 345 378
intro 379
mp 273 257 380
spec 84 1 257
= 72 0
imp 383 47
all 384
imp 385 47
= 72 5
imp 387 47
all 388
imp 389 47
imp 50 390
imp 386 391
+ 112 1
= 393 17
imp 394 47
all 395
imp 396 47
= 393 5
imp 398 47
all 399
imp 400 47
imp 61 401
imp 397 402
all 403
spec 69 361 257
spec 404 0 405
spec 392 1 406
mp 111 407 257
spec 50 1 257
mp 50 408 409
mp 83 382 410
intro 411
dne 412
intro 413
gen 414
mp 336 381 415
intro 416
mp 339 381 417
intro 418
mp 342 343 419
intro 420
mp 191 258 421
intro 422
gen 423
gen 424
gen 425
intro 426
imp 50 91
spec 78 0 257
spec 428 1 429
mp 50 430 409
gen 431
mp 92 427 432
intro 433
= 361 0
nz 1
law 436
+ 5 361
+ 5 0
= 438 439
+ 1 6
= 441 355
= 6 0
imp 442 443
+ 1 71
= 445 13
= 71 5
imp 446 447
all 448
spec 41 361 257
spec 449 0 450
spec 444 5 451
+ 17 6
= 453 1
+ 71 5
= 455 1
+ 17 0
= 1 457
add0 5
law 459
refl 439
law 461
subst 458 439 5 460 462
subst 456 5 439 463 257
+ 86 13
= 1 455
+ 86 5
+ 467 1
+ 86 17
+ 469 5
= 470 1
+ 86 8
+ 86 18
= 473 87
= 25 37
spec 15 5 257
spec 475 1 476
refl 472
law 478
subst 474 8 13 477 479
+ 469 1
+ 86 25
= 481 482
= 468 472
all 484
spec 23 86 257
spec 485 5 486
spec 483 1 487
subst 471 472 465 480 488
= 455 13
= 71 1
+ 5 86
spec 475 86 476
+ 17 86
= 1 494
= 494 1
s 439
s 457
= 498 361
refl 497
law 500
subst 499 439 5 460 501
addS 5 0
law 503
subst 496 497 6 502 504
refl 492
law 506
subst 495 492 6 505 507
subst 491 492 467 493 508
refl 7
law 510
subst 490 6 467 509 511
subst 456 468 465 489 512
subst 466 7 465 513 511
+ 5 87
+ 17 467
= 516 1
+ 17 87
= 518 482
+ 52 8
+ 5 53
= 520 521
all 522
spec 29 5 257
spec 523 86 524
spec 519 1 525
subst 517 472 465 480 526
= 453 25
= 6 1
+ 1 86
spec 15 1 257
spec 14 86 531
= 1 492
= 492 1
s 355
= 497 361
add0 1
law 537
refl 535
law 539
subst 536 355 1 538 540
addS 1 0
law 542
subst 534 535 361 541 543
refl 530
law 545
subst 533 530 361 544 546
subst 529 530 87 532 547
refl 438
law 549
subst 528 361 87 548 550
subst 454 515 465 527 551
subst 454 465 7 514 552
subst 454 7 439 464 553
mp 440 452 554
mp 435 437 555
mp 47 257 556
intro 557
gen 558
mp 82 257 559
intro 560
dne 561
intro 562
gen 563
mp 85 434 564
intro 565
= 393 71
imp 567 47
all 568
imp 569 47
spec 568 1 257
+ 112 5
= 572 361
= 1 17
+ 52 5
= 1 575
refl 25
law 577
subst 576 25 5 257 578
refl 5
law 580
subst 574 5 25 579 581
= 572 1
+ 86 37
s 25
s 575
= 1 586
= 586 1
+ 37 86
+ 5 52
+ 590 86
= 591 1
+ 1 469
= 515 472
spec 29 1 257
spec 28 86 595
spec 594 17 596
+ 1 494
+ 52 86
+ 5 599
= 600 8
+ 1 52
= 53 602
spec 15 17 257
spec 603 86 604
refl 598
law 606
subst 601 494 469 605 607
+ 590 1
= 609 521
spec 23 1 257
spec 22 17 611
spec 610 86 612
subst 592 598 593 608 613
subst 592 593 584 597 614
s 37
= 1 591
+ 37 0
s 618
+ 590 0
s 620
= 621 361
add0 37
law 623
refl 619
law 625
subst 622 618 37 624 626
addS 37 0
law 628
subst 592 619 616 627 629
refl 589
law 631
subst 617 589 616 630 632
= 586 361
spec 603 1 604
refl 585
law 636
subst 634 25 37 635 637
subst 588 616 589 633 638
subst 588 589 584 615 639
subst 587 585 584 640 637
+ 86 52
+ 642 5
= 643 1
+ 86 575
= 645 87
refl 482
law 647
subst 646 25 37 635 648
+ 642 1
+ 86 53
= 650 651
spec 485 17 486
spec 652 1 653
subst 644 482 584 649 654
= 572 13
= 112 1
= 1 599
= 599 1
+ 52 0
s 660
= 661 361
add0 17
law 663
refl 498
law 665
subst 662 457 17 664 666
addS 17 0
law 668
subst 659 498 71 667 669
refl 494
law 671
subst 658 494 71 670 672
subst 657 494 469 605 673
refl 72
law 675
subst 656 71 469 674 676
subst 583 481 584 655 677
subst 583 584 585 641 678
subst 573 25 5 582 679
mp 73 571 680
intro 681
mp 570 257 682
intro 683
gen 684
mp 60 257 685
intro 686
dne 687
intro 688
gen 689
gen 690
mp 79 566 691
intro 692
+ 113 1
= 694 17
imp 695 47
all 696
imp 697 47
+ 129 1
= 699 52
imp 700 47
all 701
imp 702 47
+ 113 8
= 704 17
spec 701 8 257
+ 129 18
= 707 1
= 1 52
+ 113 5
= 1 710
refl 53
law 712
subst 711 53 17 257 713
refl 17
law 715
subst 709 17 53 714 716
= 707 13
= 1 113
+ 129 17
= 1 720
refl 710
law 722
subst 721 710 52 257 723
refl 52
law 725
subst 719 52 710 724 726
+ 5 113
+ 1 728
+ 710 1
+ 720 5
= 1 731
= 731 1
+ 728 1
+ 17 129
+ 735 5
= 736 1
+ 1 113
+ 5 738
spec 523 1 524
spec 27 113 740
+ 5 694
+ 129 5
+ 17 743
= 744 25
+ 1 129
= 699 746
spec 15 113 257
spec 747 1 748
refl 742
law 750
subst 745 694 738 749 751
+ 735 1
+ 17 699
= 753 754
+ 575 1
= 756 520
all 757
spec 23 5 257
spec 758 113 759
spec 755 1 760
subst 737 742 739 752 761
subst 737 739 729 741 762
= 731 13
spec 747 5 748
refl 730
law 766
subst 764 710 728 765 767
subst 733 734 729 763 768
subst 732 730 729 769 767
+ 113 13
+ 5 17
+ 129 772
= 773 1
+ 1 710
+ 5 720
= 776 8
refl 775
law 778
subst 777 710 728 765 779
+ 129 8
+ 5 699
= 781 782
+ 134 8
+ 134 1
+ 5 785
= 784 786
all 787
spec 29 113 257
spec 788 1 789
spec 783 5 790
subst 774 775 729 780 791
= 707 699
refl 704
law 794
subst 793 8 13 477 795
subst 708 771 729 792 796
subst 708 729 730 770 797
subst 718 710 52 727 798
subst 708 53 17 717 799
mp 705 706 800
intro 801
mp 703 257 802
intro 803
gen 804
mp 56 257 805
intro 806
dne 807
mp 698 257 808
intro 809
gen 810
mp 56 257 811
intro 812
dne 813
intro 814
intro 815
gen 816
gen 817
gen 818
mp 70 693 819
intro 820
spec 48 1 257
spec 3 1 257
mp 3 822 823
intro 824
gen 825
mp 51 821 826
intro 827
* 0 361
= 829 0
imp 44 830
all 831
* 0 0
= 833 0
ind 44
mul0 0
law 836
mp 834 835 837
* 0 6
= 839 1
+ 43 0
* 0 5
+ 842 0
= 843 1
add0 43
law 845
subst 844 43 0 257 846
mulS 0 1
law 848
subst 840 841 0 847 849
intro 850
gen 851
mp 832 838 852
mp 45 828 853
intro 854
= 53 25
= 52 17
imp 856 857
= 694 8
= 113 5
imp 859 860
all 861
spec 35 17 257
spec 862 5 863
spec 858 1 864
= 575 1
= 590 1
spec 14 5 531
subst 867 13 8 868 257
subst 866 37 8 869 635
mp 31 865 870
intro 871
gen 872
gen 873
gen 874
mp 42 855 875
intro 876
+ 17 361
= 878 438
imp 879 32
imp 33 880
all 881
= 439 355
= 5 1
imp 883 884
ind 33
= 17 1
= 457 1
subst 888 355 1 538 257
subst 887 439 1 889 463
intro 890
mp 885 886 891
= 585 9
inj 25 8
law 894
+ 52 6
= 896 1
addS 5 1
law 898
subst 897 438 9 899 257
= 1 896
addS 17 1
law 902
refl 878
law 904
subst 901 878 585 903 905
subst 588 878 9 900 906
mp 893 895 907
mp 31 257 908
intro 909
intro 910
gen 911
mp 882 892 912
gen 913
gen 914
mp 36 877 915
intro 916
+ 52 18
= 918 1
+ 52 17
+ 920 5
= 921 1
+ 772 1
+ 17 52
+ 924 1
+ 17 53
= 925 926
spec 758 17 759
spec 927 1 928
= 921 13
spec 603 5 604
refl 19
law 932
subst 930 18 772 931 933
subst 922 923 26 929 934
= 1 921
+ 920 1
+ 52 25
= 937 938
= 730 704
all 940
spec 23 17 257
spec 941 5 942
spec 939 1 943
subst 936 19 20 944 933
subst 919 19 26 935 945
gen 946
gen 947
gen 948
mp 30 917 949
intro 950
+ 18 361
+ 17 438
= 952 953
imp 21 954
all 955
+ 8 0
+ 5 355
= 957 958
ind 21
+ 18 0
= 961 1
= 18 25
= 1 439
refl 355
law 965
subst 964 355 1 538 966
refl 8
law 968
subst 963 1 355 967 969
add0 8
law 971
subst 962 8 958 970 972
mp 959 960 973
+ 920 6
= 975 1
s 19
s 921
= 978 1
s 20
s 918
= 981 1
+ 17 9
+ 52 151
= 984 53
= 1 453
subst 986 438 9 899 550
refl 983
law 988
subst 985 9 438 987 989
= 1 984
addS 17 8
law 992
subst 991 983 980 993 989
subst 982 983 953 990 994
= 978 361
refl 977
law 997
subst 996 19 20 257 998
subst 979 980 953 995 999
addS 18 1
law 1001
subst 976 977 953 1000 1002
intro 1003
gen 1004
mp 956 974 1005
gen 1006
gen 1007
mp 24 951 1008
intro 1009
+ 361 5
= 438 1011
imp 14 1012
all 1013
= 355 2
ind 14
= 439 1
+ 0 5
= 1 1018
refl 2
law 1020
subst 1019 2 1 823 1021
subst 1017 1 2 1022 538
mp 1015 1016 1023
= 151 1
s 13
+ 6 17
= 1 1027
spec 11 1 257
spec 10 5 1029
refl 1011
law 1031
subst 1028 1011 1026 1030 1032
= 151 361
refl 9
law 1035
subst 1034 8 13 257 1036
subst 1025 1026 1011 1033 1037
subst 454 9 1011 1038 899
intro 1039
gen 1040
mp 1014 1024 1041
gen 1042
mp 16 1010 1043
intro 1044
+ 6 361
s 438
= 1046 1047
imp 10 1048
all 1049
+ 361 0
= 1051 535
ind 10
+ 6 0
= 1054 1
= 6 361
refl 361
law 1057
subst 1056 1 355 967 1058
add0 361
law 1060
subst 1055 361 535 1059 1061
mp 1052 1053 1062
+ 71 6
= 1064 1
s 7
s 455
= 1067 1
s 9
s 151
= 1070 361
refl 1069
law 1072
subst 1071 9 438 987 1073
= 1067 361
refl 1066
law 1076
subst 1075 7 9 257 1077
subst 1068 1069 1047 1074 1078
addS 6 1
law 1080
subst 1065 1066 1047 1079 1081
intro 1082
gen 1083
mp 1050 1063 1084
gen 1085
mp 12 1045 1086
intro 1087
+ 0 361
= 1089 361
imp 3 1090
all 1091
= 352 0
ind 3
mp 1093 1094 354
+ 0 6
= 1096 1
s 2
s 1018
= 1099 361
refl 1098
law 1101
subst 1100 2 1 257 1102
addS 0 1
law 1104
subst 1097 1098 361 1103 1105
intro 1106
gen 1107
mp 1092 1095 1108
mp 4 1088 1109"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (((n2 + n5) * (n2 + n5)) + n2)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (((n2 + n5) * (n2 + n5)) + n2)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (((n2 + n5) * (n2 + n5)) + n2)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (((n2 + n5) * (n2 + n5)) + n2)) * n1))) + n7)))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
