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
v n8
+ 68 22
* 69 69
+ 70 68
s 71
v n9
* 72 73
s 74
= 44 75
imp 76 8
all 77
imp 78 8
v n10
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
s 23
* 93 25
s 94
= 92 95
imp 96 8
all 97
imp 98 8
* 2 95
+ 100 90
= 45 101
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
imp 50 120
all 121
imp 122 8
imp 42 123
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
+ 26 2
v n6
s 136
* 137 4
s 138
= 135 139
imp 140 8
all 141
imp 142 8
* 2 139
+ 144 25
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
v n7
= 44 153
imp 154 8
all 155
imp 156 8
+ 80 22
* 158 158
+ 159 80
s 160
v n11
* 161 162
s 163
= 44 164
imp 165 8
all 166
imp 167 8
v n12
* 2 164
+ 170 4
= 169 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 168 176
imp 177 8
imp 178 109
imp 179 8
imp 180 8
imp 67 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
imp 157 189
all 190
imp 191 8
imp 152 192
imp 193 8
imp 194 8
imp 21 195
imp 196 8
imp 197 8
all 198
imp 199 8
imp 200 8
all 201
imp 202 8
+ 45 25
* 204 204
+ 205 45
s 206
* 207 136
s 208
= 44 209
imp 210 8
all 211
imp 212 8
* 2 209
+ 214 4
= 153 215
imp 216 8
all 217
imp 218 8
imp 219 8
imp 213 220
imp 221 8
+ 4 2
= 12 223
imp 224 8
imp 222 225
imp 226 8
imp 227 8
imp 203 228
imp 229 8
imp 230 8
all 231
imp 232 8
imp 233 8
all 234
imp 235 8
imp 134 236
all 237
all 238
all 239
all 240
all 241"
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
v n8
+ 366 112
* 367 367
+ 368 366
s 369
v n9
* 370 371
s 372
= 7 373
imp 374 89
all 375
imp 376 89
v n10
* 1 373
+ 379 5
= 378 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 377 385
imp 386 89
s 18
+ 388 1
s 234
* 390 127
s 391
= 389 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 18
= 213 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 387 406
imp 407 89
imp 408 89
imp 309 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 365 417
all 418
imp 419 89
imp 361 420
imp 421 89
imp 422 89
imp 344 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
hyp
v n7
s 432
* 433 5
s 434
= 212 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 127
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
= 7 366
imp 449 89
all 450
imp 451 89
v n11
+ 453 112
* 454 454
+ 455 453
s 456
v n12
* 457 458
s 459
= 7 460
imp 461 89
all 462
imp 463 89
v n13
* 1 460
+ 466 5
= 465 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 464 472
imp 473 89
imp 474 406
imp 475 89
imp 476 89
imp 309 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 452 485
all 486
imp 487 89
imp 448 488
imp 489 89
imp 490 89
imp 344 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n6
+ 500 213
* 501 501
+ 502 500
s 503
* 504 432
s 505
= 7 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 5
= 366 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
= 112 8
imp 520 89
imp 519 521
imp 522 89
imp 523 89
imp 499 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
s 366
* 533 5
s 534
= 212 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 127
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
= 7 371
imp 549 89
all 550
imp 551 89
+ 458 112
* 553 553
+ 554 458
s 555
* 556 465
s 557
= 7 558
imp 559 89
all 560
imp 561 89
v n14
* 1 558
+ 564 5
= 563 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 562 570
imp 571 89
imp 572 406
imp 573 89
imp 574 89
imp 309 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 552 583
all 584
imp 585 89
imp 548 586
imp 587 89
imp 588 89
imp 344 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
+ 432 500
* 598 598
+ 599 432
s 600
* 601 366
s 602
= 7 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 5
= 371 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
= 127 8
imp 617 89
imp 616 618
imp 619 89
imp 620 89
imp 597 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
s 500
* 630 112
s 631
= 160 632
imp 633 89
all 634
imp 635 89
* 1 632
+ 637 17
= 127 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 636 643
imp 644 89
s 630
* 646 112
s 647
= 389 648
imp 649 89
all 650
imp 651 89
* 1 648
+ 653 18
= 127 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 652 659
imp 660 89
imp 661 89
imp 616 662
imp 663 89
imp 664 89
imp 645 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 670 89
all 671
= 212 211
imp 673 89
all 674
imp 675 89
spec 418 112 431
spec 92 234 431
mp 676 677 678
s 371
* 680 5
s 681
= 212 682
imp 683 89
all 684
imp 685 89
* 1 682
+ 687 127
= 17 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 686 693
imp 694 89
= 7 378
imp 696 89
all 697
imp 698 89
+ 465 112
* 700 700
+ 701 465
s 702
* 703 563
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n15
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 406
imp 720 89
imp 721 89
imp 309 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 699 730
all 731
imp 732 89
imp 695 733
imp 734 89
imp 735 89
imp 344 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
+ 366 432
* 745 745
+ 746 366
s 747
* 748 371
s 749
= 7 750
imp 751 89
all 752
imp 753 89
* 1 750
+ 755 5
= 378 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 754 761
imp 762 89
= 213 8
imp 764 89
imp 763 765
imp 766 89
imp 767 89
imp 744 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
s 378
* 777 5
s 778
= 212 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 127
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
= 7 453
imp 793 89
all 794
imp 795 89
+ 563 112
* 797 797
+ 798 563
s 799
* 800 710
s 801
= 7 802
imp 803 89
all 804
imp 805 89
v n16
* 1 802
+ 808 5
= 807 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 806 814
imp 815 89
imp 816 406
imp 817 89
imp 818 89
imp 309 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 796 827
all 828
imp 829 89
imp 792 830
imp 831 89
imp 832 89
imp 344 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
+ 371 366
* 842 842
+ 843 371
s 844
* 845 378
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 453 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 500 8
imp 861 89
imp 860 862
imp 863 89
imp 864 89
imp 841 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
+ 214 1
= 874 682
imp 875 89
all 876
imp 877 89
+ 687 213
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 886 733
imp 887 89
imp 888 89
imp 344 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
= 213 25
imp 898 89
imp 763 899
imp 900 89
imp 901 89
imp 897 902
imp 903 89
imp 904 89
all 905
imp 906 89
spec 871 5 431
spec 905 1 431
= 213 337
imp 910 89
all 911
imp 912 89
imp 913 89
imp 335 914
imp 915 89
= 345 435
imp 917 89
all 918
imp 919 89
+ 440 112
= 213 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
= 366 302
imp 929 89
all 930
imp 931 89
imp 932 89
imp 300 933
imp 934 89
= 366 398
imp 936 89
all 937
imp 938 89
imp 939 89
imp 396 940
imp 941 89
imp 942 89
imp 474 943
imp 944 89
imp 945 89
imp 935 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 452 954
all 955
imp 956 89
imp 928 957
imp 958 89
imp 959 89
imp 916 960
imp 961 89
imp 962 89
all 963
imp 964 89
spec 595 112 431
* 51 112
s 967
= 329 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 0
= 127 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
= 7 432
imp 982 89
all 983
imp 984 89
* 234 500
s 986
= 160 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 17
= 432 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
+ 378 112
* 1001 1001
+ 1002 378
s 1003
* 1004 453
s 1005
= 7 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 5
= 458 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
* 390 500
s 1020
= 389 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 18
= 432 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 89
imp 1019 1035
imp 1036 89
imp 1037 89
imp 1000 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 985 1046
all 1047
imp 1048 89
imp 645 1049
imp 1050 89
imp 1051 89
imp 981 1052
imp 1053 89
spec 963 17 431
mp 981 431 431
mp 645 431 431
= 7 433
imp 1058 89
all 1059
imp 1060 89
= 7 533
imp 1062 89
all 1063
imp 1064 89
* 234 432
s 1066
= 160 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 17
= 366 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
* 390 432
s 1081
= 389 1082
imp 1083 89
all 1084
imp 1085 89
* 1 1082
+ 1087 18
= 366 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1086 1093
imp 1094 89
imp 1095 89
imp 474 1096
imp 1097 89
imp 1098 89
imp 1080 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1065 1107
spec 1108 1 431
+ 432 1
= 1110 433
imp 1111 89
all 1112
imp 1113 89
= 160 366
imp 1115 89
all 1116
imp 1117 89
+ 366 1
= 1119 5
imp 1120 89
all 1121
imp 1122 89
imp 1123 195
imp 1118 1124
= 345 17
imp 1126 89
all 1127
imp 1128 89
= 345 5
imp 1130 89
all 1131
imp 1132 89
imp 108 1133
imp 1129 1134
all 1135
spec 125 176 431
spec 1136 500 1137
spec 1125 630 1138
mp 985 1139 431
spec 102 500 431
mp 1114 1140 1141
mp 1061 1109 1142
intro 1143
gen 1144
mp 1048 1057 1145
intro 1146
mp 1051 1056 1147
intro 1148
mp 1054 1055 1149
intro 1150
mp 965 966 1151
intro 1152
mp 597 431 1153
mp 616 431 431
= 874 648
imp 1156 89
all 1157
imp 1158 89
+ 653 213
= 127 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
+ 630 1
s 433
* 1169 127
s 1170
= 1168 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 500
= 213 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
= 7 1171
imp 1185 89
all 1186
imp 1187 89
+ 1176 5
= 213 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1188 1194
imp 1195 89
= 213 1
imp 1196 1197
imp 1184 1198
s 533
* 1200 213
s 1201
= 160 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 17
= 500 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
= 7 1202
imp 1216 89
all 1217
imp 1218 89
+ 1207 5
= 500 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1219 1225
imp 1226 89
imp 1227 104
imp 1215 1228
all 1229
= 7 987
imp 1231 89
all 1232
imp 1233 89
+ 992 5
= 432 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 1242 104
imp 1000 1243
all 1244
all 1245
= 366 314
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 313 1251
imp 1252 89
imp 1253 104
imp 935 1254
all 1255
all 1256
all 1257
spec 327 112 431
spec 1258 17 1259
spec 1246 214 1260
spec 1230 127 1261
spec 1199 8 1262
mp 1167 1263 431
mp 661 1264 431
mp 617 1155 1265
intro 1266
mp 620 1154 1267
intro 1268
mp 623 909 1269
intro 1270
mp 907 908 1271
intro 1272
intro 1273
mp 661 431 431
intro 1275
intro 1276
mp 663 431 1277
intro 1278
dne 1279
mp 661 1274 1280
intro 1281
intro 1155
intro 1283
mp 663 431 1284
intro 1285
dne 1286
mp 616 1282 1287
intro 1288
mp 664 431 431
intro 1290
intro 1291
mp 666 431 1292
intro 1293
dne 1294
mp 664 1289 1295
intro 1296
intro 1057
intro 1298
mp 666 431 1299
intro 1300
dne 1301
mp 645 1297 1302
intro 1303
mp 667 1304 431
mp 873 431 1305
intro 1306
gen 1307
mp 669 431 1308
intro 1309
dne 1310
mp 776 431 1311
intro 1312
gen 1313
mp 672 679 1314
intro 1315
dne 1316
intro 1317
mp 419 431 431
intro 1319
intro 1320
mp 421 431 1321
intro 1322
dne 1323
mp 419 1318 1324
intro 1325
mp 361 431 431
intro 1327
intro 1328
mp 421 431 1329
intro 1330
dne 1331
mp 361 1326 1332
intro 1333
mp 422 431 431
intro 1335
intro 1336
mp 424 431 1337
intro 1338
dne 1339
mp 422 1334 1340
intro 1341
mp 344 431 431
intro 1343
intro 1344
mp 424 431 1345
intro 1346
dne 1347
mp 344 1342 1348
intro 1349
mp 425 1350 431
mp 629 431 1351
intro 1352
gen 1353
mp 427 431 1354
intro 1355
dne 1356
mp 532 431 1357
intro 1358
gen 1359
mp 430 431 1360
intro 1361
dne 1362
intro 1363
gen 1364
gen 1365
gen 1366
gen 1367
gen 1368
intro 1369
* 296 1
+ 1371 5
= 1372 213
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 313 1377
imp 1378 89
+ 1371 17
= 1380 213
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 300 1385
imp 1386 89
* 211 213
s 1388
= 345 1389
imp 1390 89
all 1391
imp 1392 89
* 1389 1
+ 1394 112
= 1395 500
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
= 7 1389
imp 1403 89
all 1404
imp 1405 89
+ 1394 5
= 1407 500
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
= 17 1
imp 1414 1415
imp 1402 1416
* 214 500
s 1418
= 160 1419
imp 1420 89
all 1421
imp 1422 89
* 1419 1
+ 1424 17
= 1425 432
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
= 7 1419
imp 1433 89
all 1434
imp 1435 89
+ 1424 5
= 1437 432
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 104
imp 1432 1445
all 1446
= 240 366
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 238 1452
imp 1453 89
= 252 366
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 251 1459
imp 1460 89
imp 1461 104
imp 1454 1462
all 1463
all 1464
spec 264 127 431
spec 1465 266 1466
spec 1447 5 1467
spec 1417 1 1468
* 1 1389
+ 1470 5
= 500 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1406 1476
imp 1477 89
imp 1478 1414
* 159 500
s 1480
= 7 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 5
= 432 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
* 1481 1
+ 1495 5
= 1496 432
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1494 1503
all 1504
= 366 273
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 271 1510
imp 1511 89
= 282 366
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 271 1517
imp 1518 89
imp 1512 1519
all 1520
all 1521
spec 293 127 431
spec 1522 112 1523
spec 1505 17 1524
spec 1479 5 1525
mp 309 1526 431
mp 1387 1469 1527
spec 1479 1 1525
mp 321 1529 431
mp 1379 1528 1530
intro 1531
intro 1532
gen 1533
gen 1534
gen 1535
gen 1536
gen 1537
mp 328 1370 1538
intro 1539
mp 271 431 431
intro 1541
intro 1542
mp 279 431 1543
intro 1544
dne 1545
mp 271 431 1546
mp 277 431 431
intro 1548
intro 1549
mp 279 431 1550
intro 1551
dne 1552
spec 1382 1 431
* 296 5
+ 1555 17
= 1556 1
= 1 213
refl 127
law 1559
subst 1558 127 273 431 1560
= 1556 42
= 1371 301
spec 66 267 431
spec 1563 1 1564
refl 282
law 1566
subst 1562 281 272 1565 1567
subst 1557 273 127 1561 1568
mp 283 1554 1569
intro 1570
mp 1384 431 1571
intro 1572
gen 1573
mp 276 1553 1574
intro 1575
dne 1576
mp 286 1547 1577
intro 1578
intro 1579
gen 1580
gen 1581
gen 1582
gen 1583
mp 294 1540 1584
intro 1585
imp 224 89
all 1587
= 112 17
+ 219 17
= 220 1590
+ 1 127
+ 1 112
= 1592 1593
= 127 112
imp 1594 1595
+ 1 213
= 1597 13
= 213 5
imp 1598 1599
all 1600
spec 46 112 431
spec 1601 17 1602
spec 1596 219 1603
* 214 17
+ 1605 127
= 1606 1
= 500 1
* 214 1
+ 1609 112
+ 1605 112
= 1610 1611
= 1 5
= 1 17
= 8 112
imp 1615 89
all 1616
imp 1617 89
imp 1618 1415
imp 121 1619
spec 202 5 431
spec 1620 1 1621
= 345 214
imp 1623 89
all 1624
imp 1625 89
= 212 630
imp 1627 89
all 1628
imp 1629 89
* 214 5
+ 1631 112
= 1632 500
+ 1609 127
= 1634 500
imp 1635 187
imp 1633 1636
imp 1630 1637
= 874 433
imp 1639 89
all 1640
imp 1641 89
* 630 5
+ 1643 127
= 1644 432
* 630 1
+ 1646 213
= 1647 432
imp 1648 187
imp 1645 1649
imp 1642 1650
all 1651
= 1168 533
imp 1653 89
all 1654
imp 1655 89
+ 434 213
= 1657 366
* 433 1
+ 1659 17
= 1660 366
imp 1661 187
imp 1658 1662
imp 1656 1663
all 1664
all 1665
= 212 680
imp 1667 89
all 1668
imp 1669 89
+ 534 112
= 1671 371
* 533 1
+ 1673 17
= 1674 371
imp 1675 187
imp 1672 1676
imp 1670 1677
all 1678
all 1679
all 1680
= 220 378
= 223 378
imp 1683 187
imp 1682 1684
imp 218 1685
all 1686
all 1687
all 1688
all 1689
spec 232 213 431
spec 1690 127 1691
spec 1681 17 1692
spec 1666 112 1693
spec 1652 1 1694
spec 1638 5 1695
mp 1626 1696 431
mp 224 1697 431
mp 221 1698 431
mp 108 1622 1699
= 874 630
imp 1701 89
all 1702
imp 1703 89
= 1606 500
= 1610 500
imp 1706 1618
imp 1705 1707
imp 1704 1708
= 1168 433
imp 1710 89
all 1711
imp 1712 89
+ 1643 213
= 1714 432
+ 1646 127
= 1716 432
imp 1717 187
imp 1715 1718
imp 1713 1719
all 1720
+ 433 1
= 1722 533
imp 1723 89
all 1724
imp 1725 89
+ 434 500
= 1727 366
imp 1728 1662
imp 1726 1729
all 1730
all 1731
spec 1681 112 1692
spec 1732 17 1733
spec 1721 5 1734
spec 1709 1 1735
mp 218 1736 431
mp 221 1737 431
mp 224 1738 431
mp 187 1700 1739
refl 5
law 1741
subst 1614 5 1 1740 1742
refl 1
law 1744
subst 1613 1 5 1743 1745
refl 1590
law 1747
subst 1612 5 1 1746 1748
= 1 1632
refl 223
law 1751
subst 1750 223 213 431 1752
subst 1608 223 1590 1749 1753
subst 1607 213 1590 1754 431
mp 1591 1604 1755
mp 1589 431 1756
intro 1757
gen 1758
mp 1588 431 1759
intro 1760
dne 1761
mp 37 431 1762
intro 1763
gen 1764
mp 243 431 1765
intro 1766
dne 1767
intro 1768
mp 256 431 431
intro 1770
intro 1771
mp 258 431 1772
intro 1773
dne 1774
mp 256 1769 1775
intro 1776
mp 251 431 431
intro 1778
intro 1779
mp 258 431 1780
intro 1781
dne 1782
mp 251 1777 1783
intro 1784
mp 259 1785 431
intro 1786
mp 244 431 431
intro 1788
intro 1789
mp 246 431 1790
intro 1791
dne 1792
mp 244 1787 1793
intro 1794
mp 238 431 431
intro 1796
intro 1797
mp 246 431 1798
intro 1799
dne 1800
mp 238 1795 1801
intro 1802
mp 247 1803 431
intro 1804
intro 1805
gen 1806
gen 1807
gen 1808
gen 1809
mp 265 1586 1810
intro 1811
s 1606
+ 1813 1
= 1814 1606
imp 1815 89
all 1816
imp 1817 89
spec 172 220 431
+ 1632 1
= 1820 1606
imp 1821 89
all 1822
imp 1823 89
= 1814 1632
imp 1825 89
all 1826
imp 1827 89
+ 631 213
s 1829
+ 1830 1
* 630 17
+ 1832 127
= 1831 1833
imp 1834 89
all 1835
imp 1836 89
+ 1833 1
= 1838 5
imp 1839 89
all 1840
imp 1841 89
= 1831 5
imp 1843 89
all 1844
imp 1845 89
imp 1842 1846
imp 1837 1847
* 433 127
+ 1849 500
s 1850
+ 1851 1
= 1852 17
imp 1853 89
all 1854
imp 1855 89
= 1852 5
imp 1857 89
all 1858
imp 1859 89
imp 108 1860
imp 1856 1861
all 1862
s 220
spec 125 1864 431
spec 1863 223 1865
spec 1848 220 1866
+ 1605 214
+ 1868 1
= 1869 1632
imp 1870 89
all 1871
imp 1872 89
= 1814 1868
imp 1874 89
all 1875
imp 1876 89
+ 631 630
= 1831 1878
imp 1879 89
all 1880
imp 1881 89
+ 1878 1
= 1883 5
imp 1884 89
all 1885
imp 1886 89
imp 1887 1846
imp 1882 1888
+ 219 211
spec 1863 1890 1865
spec 1889 223 1891
+ 1605 211
+ 1893 1
= 1894 1868
imp 1895 89
all 1896
imp 1897 89
= 1814 1893
imp 1899 89
all 1900
imp 1901 89
+ 631 214
= 1831 1903
imp 1904 89
all 1905
imp 1906 89
+ 1903 1
= 1908 5
imp 1909 89
all 1910
imp 1911 89
imp 1912 1846
imp 1907 1913
+ 219 234
spec 1863 1915 1865
spec 1914 1890 1916
= 1864 1915
= 1813 1
imp 1919 1846
spec 110 1864 431
spec 1920 1915 1921
= 1 1893
addS 219 112
law 1924
refl 1915
law 1926
subst 1923 1915 1864 1925 1927
mp 1918 1922 1928
mp 1902 1917 1929
+ 1605 1
= 1931 1605
imp 1932 89
all 1933
imp 1934 89
+ 631 1
= 1936 631
imp 1937 89
all 1938
imp 1939 89
= 874 5
imp 1941 89
all 1942
imp 1943 89
+ 631 5
= 1908 1945
imp 1946 89
all 1947
imp 1948 89
imp 1944 1949
imp 1940 1950
+ 1849 1
= 1952 1849
imp 1953 89
all 1954
imp 1955 89
+ 1849 17
+ 1957 1
+ 1849 5
= 1958 1959
imp 1960 89
all 1961
imp 1962 89
imp 108 1963
imp 1956 1964
all 1965
* 533 213
+ 1967 1
= 1968 112
imp 1969 89
all 1970
imp 1971 89
+ 1967 17
+ 1973 1
= 1974 135
imp 1975 89
all 1976
imp 1977 89
imp 108 1978
imp 1972 1979
all 1980
all 1981
spec 144 219 431
spec 1982 219 1983
spec 1966 234 1984
spec 1951 211 1985
spec 92 219 431
mp 1935 1986 1987
mp 218 1988 431
mp 1898 1930 1989
mp 1877 1892 1990
+ 1631 1
= 1992 1632
imp 1993 89
all 1994
imp 1995 89
= 1869 1631
imp 1997 89
all 1998
imp 1999 89
= 1883 1832
imp 2001 89
all 2002
imp 2003 89
+ 1832 1
= 2005 5
imp 2006 89
all 2007
imp 2008 89
imp 2009 1887
imp 2004 2010
+ 1849 433
+ 2012 1
= 2013 17
imp 2014 89
all 2015
imp 2016 89
= 2013 5
imp 2018 89
all 2019
imp 2020 89
imp 108 2021
imp 2017 2022
all 2023
spec 125 1890 431
spec 2024 222 2025
spec 2011 223 2026
* 214 159
+ 2028 1
= 2029 1631
imp 2030 89
all 2031
imp 2032 89
= 1869 2028
imp 2034 89
all 2035
imp 2036 89
* 630 234
= 1883 2038
imp 2039 89
all 2040
imp 2041 89
+ 2038 1
= 2043 5
imp 2044 89
all 2045
imp 2046 89
imp 2047 1887
imp 2042 2048
* 211 6
spec 2024 2050 2025
spec 2049 222 2051
= 1890 2050
= 1868 1
imp 2054 1887
spec 110 1890 431
spec 2055 2050 2056
= 1 2028
mulS 211 5
law 2059
refl 2050
law 2061
subst 2058 2050 1890 2060 2062
mp 2053 2057 2063
mp 2037 2052 2064
= 874 214
imp 2066 89
all 2067
imp 2068 89
= 1168 630
imp 2070 89
all 2071
imp 2072 89
= 2043 1643
imp 2074 89
all 2075
imp 2076 89
imp 1133 2077
imp 2073 2078
= 1722 433
imp 2080 89
all 2081
imp 2082 89
* 433 17
+ 2084 1
= 2085 434
imp 2086 89
all 2087
imp 2088 89
imp 108 2089
imp 2083 2090
all 2091
+ 533 1
= 2093 112
imp 2094 89
all 2095
imp 2096 89
* 533 17
+ 2098 1
= 2099 148
imp 2100 89
all 2101
imp 2102 89
imp 108 2103
imp 2097 2104
all 2105
all 2106
spec 157 211 431
spec 2107 211 2108
spec 2092 6 2109
spec 2079 1 2110
spec 92 211 431
mp 2069 2111 2112
mp 195 2113 431
mp 2033 2065 2114
mp 2000 2027 2115
= 223 223
spec 1994 17 431
mp 2117 2118 1752
intro 2119
mp 1996 2116 2120
mp 1873 1991 2121
mp 1828 1867 2122
= 223 220
= 1632 1
imp 2125 1842
spec 110 223 431
spec 2126 220 2127
= 1 1606
refl 220
law 2130
subst 2129 220 213 431 2131
subst 2125 213 220 2132 431
mp 2124 2128 2133
mp 1824 2123 2134
mp 1818 1819 2135
intro 2136
imp 187 89
spec 209 1 431
spec 208 5 2139
mp 2138 2140 431
mp 195 2137 2141
intro 2142
dne 2143
intro 2144
intro 2145
intro 2146
gen 2147
gen 2148
gen 2149
gen 2150
gen 2151
gen 2152
mp 233 1812 2153
intro 2154
imp 1613 89
spec 198 1 431
spec 197 5 2157
imp 121 89
imp 2159 1618
spec 189 5 431
spec 2160 1 2161
mp 183 2162 431
mp 187 2158 2163
imp 1415 121
spec 110 5 431
spec 2165 1 2166
subst 1613 1 5 431 1745
mp 104 2167 2168
mp 108 431 2169
intro 2170
mp 2156 2164 2171
intro 2172
gen 2173
gen 2174
mp 210 2155 2175
intro 2176
= 160 17
imp 2178 89
all 2179
imp 2180 89
spec 172 5 431
= 212 17
imp 2183 89
all 2184
imp 2185 89
= 212 5
imp 2187 89
all 2188
imp 2189 89
imp 108 2190
imp 2186 2191
all 2192
spec 125 6 431
spec 2193 1 2194
spec 1135 5 2195
imp 1415 89
imp 2197 1133
imp 121 2198
spec 198 5 431
spec 2199 1 2200
mp 108 2201 431
mp 191 2202 431
mp 195 2196 2203
mp 187 2204 431
mp 2181 2182 2205
intro 2206
dne 2207
intro 2208
intro 2209
gen 2210
gen 2211
mp 203 2177 2212
intro 2213
spec 181 1 431
mp 175 2215 431
= 212 112
imp 2217 89
all 2218
imp 2219 89
spec 2218 1 431
+ 211 5
= 2222 1
= 1 112
= 1 133
refl 135
law 2226
subst 2225 135 17 431 2227
refl 17
law 2229
subst 2224 17 135 2228 2230
= 2222 128
subst 1614 5 176 431 1742
+ 51 1593
+ 112 176
+ 127 6
= 1 2236
= 2236 1
+ 112 329
+ 51 5
+ 127 2240
= 2241 1
+ 51 113
+ 127 5
+ 51 2244
= 2245 329
= 128 1592
spec 15 112 431
spec 2247 1 2248
refl 2243
law 2250
subst 2246 113 1593 2249 2251
+ 127 329
+ 51 128
= 2253 2254
+ 213 8
+ 213 1
+ 5 2257
= 2256 2258
all 2259
spec 34 112 431
spec 2260 51 2261
spec 2255 1 2262
subst 2242 2243 2234 2252 2263
= 2236 128
= 6 1
+ 1 51
spec 15 1 431
spec 14 51 2268
+ 5 51
= 1 2270
= 2270 1
+ 1 0
s 2273
+ 5 0
s 2275
= 2276 176
add0 1
law 2278
refl 2274
law 2280
subst 2277 2273 1 2279 2281
addS 1 0
law 2283
subst 2272 2274 176 2282 2284
refl 2267
law 2286
subst 2271 2267 176 2285 2287
subst 2266 2267 329 2269 2288
refl 2235
law 2290
subst 2265 176 329 2289 2291
subst 2238 2239 2234 2264 2292
subst 2237 2235 2234 2293 2291
+ 51 112
+ 2295 1
+ 51 127
+ 2297 5
= 2298 1
+ 2297 1
= 2300 2254
+ 2240 1
+ 51 8
= 2302 2303
all 2304
spec 23 51 431
spec 2305 112 2306
spec 2301 1 2307
subst 2299 2243 2234 2252 2308
= 2222 13
= 211 1
+ 112 51
spec 2247 51 2248
+ 127 51
= 1 2314
= 2314 1
+ 112 0
s 2317
+ 127 0
s 2319
= 2320 176
add0 112
law 2322
refl 2318
law 2324
subst 2321 2317 112 2323 2325
addS 112 0
law 2327
subst 2316 2318 234 2326 2328
refl 2312
law 2330
subst 2315 2312 234 2329 2331
subst 2311 2312 2295 2313 2332
refl 345
law 2334
subst 2310 234 2295 2333 2335
subst 2223 2296 2234 2309 2336
subst 2223 2234 2235 2294 2337
subst 2232 176 5 2233 2338
subst 2223 135 17 2231 2339
mp 1126 2221 2340
intro 2341
mp 2220 431 2342
intro 2343
gen 2344
mp 179 2216 2345
intro 2346
dne 2347
mp 1129 431 2348
intro 2349
= 112 1
= 112 113
subst 1613 1 0 431 1745
= 1 2317
+ 17 0
add0 17
law 2356
refl 2355
law 2358
subst 2354 2355 17 2357 2359
subst 2352 0 1 2353 2360
subst 2351 25 5 431 2361
mp 37 431 2362
intro 2363
dne 2364
mp 1129 431 2365
intro 2366
mp 175 2350 2367
intro 2368
dne 2369
mp 1129 431 2370
intro 2371
gen 2372
mp 107 431 2373
intro 2374
dne 2375
intro 2376
intro 2377
gen 2378
gen 2379
mp 199 2214 2380
intro 2381
imp 195 89
= 8 159
imp 2384 89
all 2385
imp 2386 89
imp 2383 2387
all 2388
imp 189 2389
all 2390
imp 97 89
= 8 0
imp 2393 89
all 2394
imp 2395 89
imp 2392 2396
all 2397
ind 189
spec 97 1 431
mp 97 431 2400
intro 2401
dne 2402
intro 2403
gen 2404
mp 2398 2399 2405
= 25 234
imp 2407 89
all 2408
imp 2409 89
= 8 211
imp 2411 89
all 2412
imp 2413 89
spec 166 1 431
spec 165 17 2415
= 128 5
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
= 8 127
imp 2422 89
all 2423
imp 2424 89
imp 2421 2425
spec 2426 1 431
= 212 6
imp 2428 89
all 2429
imp 2430 89
imp 2420 2431
spec 166 17 431
spec 2432 1 2433
mp 121 2434 431
subst 2190 176 5 2233 2435
mp 1129 431 2436
intro 2437
mp 2159 2427 2438
mp 1618 2416 2439
subst 2414 176 5 2233 2440
mp 2410 431 2441
intro 2442
gen 2443
mp 179 2216 2444
intro 2445
dne 2446
mp 2387 431 2447
intro 2448
= 8 234
imp 2450 89
all 2451
imp 2452 89
spec 97 6 431
subst 2453 0 1 2353 2454
mp 2387 431 2455
intro 2456
mp 175 2449 2457
intro 2458
dne 2459
intro 2460
gen 2461
intro 2462
gen 2463
mp 2391 2406 2464
mp 190 2382 2465
intro 2466
= 176 0
imp 2468 89
= 6 176
imp 2470 89
all 2471
imp 2472 89
imp 2469 2473
imp 181 2474
all 2475
= 0 0
imp 2477 89
= 0 176
imp 2479 89
all 2480
imp 2481 89
imp 2478 2482
ind 181
refl 0
law 2485
mp 2477 431 2486
intro 2487
dne 2488
intro 2489
mp 2483 2484 2490
= 176 176
spec 2471 1 431
refl 176
law 2494
mp 2492 2493 2495
intro 2496
intro 2497
intro 2498
gen 2499
mp 2476 2491 2500
mp 182 2467 2501
intro 2502
nz 1
law 2504
+ 5 176
= 2506 2275
+ 1 6
= 2508 2273
= 6 0
imp 2509 2510
+ 1 159
= 2512 13
= 159 5
imp 2513 2514
all 2515
spec 46 176 431
spec 2516 0 2517
spec 2511 5 2518
+ 17 6
= 2520 1
+ 159 5
= 2522 1
= 1 2355
add0 5
law 2525
refl 2275
law 2527
subst 2524 2275 5 2526 2528
subst 2523 5 2275 2529 431
+ 51 13
= 1 2522
+ 51 17
+ 2533 5
= 2534 1
+ 51 18
= 2536 329
= 25 42
spec 15 5 431
spec 2538 1 2539
refl 2303
law 2541
subst 2537 8 13 2540 2542
+ 2533 1
+ 51 25
= 2544 2545
spec 2305 5 2306
spec 2546 1 2547
subst 2535 2303 2531 2543 2548
= 2522 13
= 159 1
spec 2538 51 2539
+ 17 51
= 1 2553
= 2553 1
s 2355
= 2556 176
refl 2276
law 2558
subst 2557 2275 5 2526 2559
addS 5 0
law 2561
subst 2555 2276 6 2560 2562
refl 2270
law 2564
subst 2554 2270 6 2563 2565
subst 2551 2270 2240 2552 2566
refl 7
law 2568
subst 2550 6 2240 2567 2569
subst 2523 2302 2531 2549 2570
subst 2532 7 2531 2571 2569
+ 5 329
+ 17 2240
= 2574 1
+ 17 329
= 2576 2545
+ 112 8
+ 5 113
= 2578 2579
all 2580
spec 34 5 431
spec 2581 51 2582
spec 2577 1 2583
subst 2575 2303 2531 2543 2584
= 2520 25
refl 2506
law 2587
subst 2586 176 329 2289 2588
subst 2521 2573 2531 2585 2589
subst 2521 2531 7 2572 2590
subst 2521 7 2275 2530 2591
mp 2507 2519 2592
mp 2468 2505 2593
mp 89 431 2594
intro 2595
gen 2596
mp 170 431 2597
intro 2598
dne 2599
intro 2600
gen 2601
mp 173 2503 2602
intro 2603
= 345 159
imp 2605 89
all 2606
imp 2607 89
spec 2606 1 431
+ 234 5
= 2610 176
= 1 135
refl 25
law 2613
subst 2612 25 5 431 2614
subst 1614 5 25 2615 1742
= 2610 1
+ 51 42
s 25
s 135
= 1 2620
= 2620 1
+ 42 51
+ 5 112
+ 2624 51
= 2625 1
+ 1 2533
= 2573 2303
spec 34 1 431
spec 33 51 2629
spec 2628 17 2630
+ 1 2553
+ 5 2312
= 2633 8
= 113 1593
spec 15 17 431
spec 2635 51 2636
refl 2632
law 2638
subst 2634 2553 2533 2637 2639
+ 2624 1
= 2641 2579
spec 23 1 431
spec 22 17 2643
spec 2642 51 2644
subst 2626 2632 2627 2640 2645
subst 2626 2627 2618 2631 2646
s 42
= 1 2625
+ 42 0
s 2650
+ 2624 0
s 2652
= 2653 176
add0 42
law 2655
refl 2651
law 2657
subst 2654 2650 42 2656 2658
addS 42 0
law 2660
subst 2626 2651 2648 2659 2661
refl 2623
law 2663
subst 2649 2623 2648 2662 2664
= 2620 176
spec 2635 1 2636
refl 2619
law 2668
subst 2666 25 42 2667 2669
subst 2622 2648 2623 2665 2670
subst 2622 2623 2618 2647 2671
subst 2621 2619 2618 2672 2669
+ 2295 5
= 2674 1
+ 51 135
= 2676 329
refl 2545
law 2678
subst 2677 25 42 2667 2679
= 2296 2243
spec 2305 17 2306
spec 2681 1 2682
subst 2675 2545 2618 2680 2683
= 2610 13
= 234 1
= 1 2312
= 2312 1
= 2318 176
refl 2556
law 2690
subst 2689 2355 17 2357 2691
addS 17 0
law 2693
subst 2688 2556 159 2692 2694
refl 2553
law 2696
subst 2687 2553 159 2695 2697
subst 2686 2553 2533 2637 2698
refl 160
law 2700
subst 2685 159 2533 2699 2701
subst 2617 2544 2618 2684 2702
subst 2617 2618 2619 2673 2703
subst 2611 25 5 2616 2704
mp 161 2609 2705
intro 2706
mp 2608 431 2707
intro 2708
gen 2709
mp 107 431 2710
intro 2711
dne 2712
intro 2713
gen 2714
gen 2715
mp 167 2604 2716
intro 2717
* 213 112
+ 2719 1
= 2720 146
imp 2721 89
all 2722
imp 2723 89
* 500 127
+ 2725 1
= 2726 2719
imp 2727 89
all 2728
imp 2729 89
* 5 112
* 127 1
+ 2731 2732
+ 2719 2733
= 2734 146
spec 2728 2733 431
* 17 127
+ 2737 64
+ 2725 2738
* 1 112
= 2739 2740
+ 213 5
+ 500 17
= 1 2743
refl 2742
law 2745
subst 2744 2742 127 431 2746
subst 1558 127 2742 2747 1560
* 2743 5
+ 2737 2749
+ 2725 2750
* 2743 1
= 2751 2752
= 1 2244
refl 113
law 2755
subst 2754 113 17 431 2756
subst 2224 17 113 2757 2230
= 2751 1
* 1 213
* 112 213
+ 2731 2761
+ 2760 2762
+ 64 2763
* 2742 113
* 2743 2244
= 1 2766
= 2766 1
+ 5 213
* 2769 1593
+ 17 500
+ 5 127
* 2771 2772
= 2773 1
+ 64 2731
+ 2760 2761
+ 2775 2776
* 5 17
+ 2778 2737
* 5 500
* 127 500
+ 2780 2781
+ 2779 2782
= 2783 1
+ 2731 2776
+ 64 2785
+ 2737 2782
+ 2778 2787
+ 2778 1
= 2788 2789
+ 2780 1
+ 2737 2791
+ 2737 1
+ 2780 2793
= 2792 2794
+ 2761 8
+ 2761 1
+ 5 2797
= 2796 2798
all 2799
spec 34 2731 431
spec 2800 2760 2801
spec 2795 2761 2802
refl 2786
law 2804
subst 2790 2785 2763 2803 2805
+ 2779 1
+ 2778 2793
= 2807 2808
* 17 112
+ 2810 5
+ 2811 1
+ 2810 8
= 2812 2813
all 2814
spec 23 64 431
spec 2815 2731 2816
spec 2809 2776 2817
subst 2784 2786 2764 2806 2818
* 5 1593
* 213 1593
+ 2820 2821
* 17 2772
* 500 2772
+ 2823 2824
= 2825 1
+ 2775 2821
+ 2779 2824
= 2828 2807
= 2824 1
* 213 1
+ 2831 2719
* 500 5
+ 2833 2725
= 2834 1
+ 2760 2719
+ 2780 2725
= 2837 2791
* 500 1
* 1 500
= 2839 2840
spec 66 213 431
spec 2841 112 2842
refl 2836
law 2844
subst 2838 2719 2761 2843 2845
+ 1 2725
= 2834 2847
spec 2841 1 2842
refl 2832
law 2850
subst 2848 2831 2760 2849 2851
subst 2835 2836 2776 2846 2852
* 500 8
+ 2833 2839
= 2854 2855
* 432 8
* 432 5
* 432 1
+ 2858 2859
= 2857 2860
all 2861
spec 74 213 431
spec 2862 1 2863
spec 2856 112 2864
subst 2830 2832 2776 2853 2865
refl 2827
law 2867
subst 2829 2821 2776 2866 2868
+ 1 2824
= 2825 2870
= 2823 1
+ 59 2731
+ 69 2737
+ 1 2737
= 2874 2875
* 1 17
= 70 2877
spec 66 5 431
spec 2878 1 2879
refl 2873
law 2881
subst 2876 59 64 2880 2882
* 112 8
* 112 1
+ 148 2885
= 2884 2886
all 2887
spec 74 5 431
spec 2888 1 2889
spec 72 112 2890
subst 2872 2873 2775 2883 2891
refl 2822
law 2893
subst 2871 2820 2775 2892 2894
subst 2826 2827 2777 2869 2895
* 2771 1
+ 70 2839
= 2897 2898
* 135 1
+ 2885 59
= 2900 2901
all 2902
spec 80 5 431
spec 2903 213 2904
spec 2899 1593 2905
subst 2774 2822 2777 2896 2906
subst 2774 2777 2764 2819 2907
* 2769 113
* 2771 2244
= 2910 2897
refl 2909
law 2912
subst 2911 113 1593 2249 2913
* 1 2244
= 2766 2915
+ 500 1
+ 1 500
= 2917 2918
spec 15 213 431
spec 2919 5 2920
refl 2765
law 2922
subst 2916 2742 2769 2921 2923
subst 2768 2909 2770 2914 2924
subst 2768 2770 2764 2908 2925
subst 2767 2765 2764 2926 2923
+ 2760 2731
+ 64 2928
+ 2761 2929
+ 2780 2737
+ 2778 2931
+ 2781 2932
= 2933 1
+ 2761 2928
+ 64 2935
+ 2781 2931
+ 2778 2937
= 2938 2789
= 2937 1
+ 2761 2731
+ 2760 2941
+ 2781 2737
+ 2780 2943
= 2944 2791
+ 2781 1
+ 1 2781
= 2946 2947
spec 15 2761 431
spec 2948 2731 2949
refl 2942
law 2951
subst 2945 2941 2762 2950 2952
+ 2781 2791
+ 2780 2946
= 2954 2955
* 213 432
+ 2957 8
+ 2957 1
+ 5 2959
= 2958 2960
all 2961
spec 34 2761 431
spec 2962 2760 2963
spec 2956 2731 2964
subst 2940 2942 2763 2953 2965
refl 2936
law 2967
subst 2939 2935 2763 2966 2968
+ 2781 2789
+ 2778 2946
= 2970 2971
spec 2962 64 2963
spec 2972 2928 2973
subst 2934 2936 2764 2969 2974
* 2742 1
+ 2731 2976
+ 2761 2977
+ 2781 2750
= 2979 2946
= 2750 1
+ 64 2760
+ 2731 2982
+ 2778 2780
+ 2737 2984
= 2985 1
+ 2731 2760
+ 64 2987
+ 2737 2780
+ 2778 2989
= 2990 2789
= 2793 2875
spec 15 2731 431
spec 2992 2760 2993
refl 2988
law 2995
subst 2991 2987 2928 2994 2996
+ 2737 2789
= 2998 2808
spec 2800 64 2801
spec 2999 2760 3000
subst 2986 2988 2929 2997 3001
= 2750 2793
= 2749 1
* 2769 1
* 2771 5
= 3006 1
+ 59 2831
+ 69 2833
= 3009 1
+ 64 2831
+ 2778 2833
= 3012 2789
refl 3011
law 3014
subst 3013 2831 2760 2849 3015
+ 1 2833
= 3009 3017
refl 3008
law 3019
subst 3018 59 64 2880 3020
subst 3010 3011 2982 3016 3021
spec 2899 1 2905
subst 3007 3008 2982 3022 3023
= 2749 64
refl 2976
law 3026
subst 3025 2742 2769 2921 3027
subst 3004 3005 2982 3024 3028
refl 2977
law 3030
subst 3003 2976 2982 3029 3031
subst 2981 2983 2929 3002 3032
refl 2978
law 3034
subst 2980 2977 2929 3033 3035
+ 1 2750
= 2751 3037
+ 2719 2977
refl 3039
law 3040
subst 3038 2719 2761 2843 3041
subst 2759 2978 2930 3036 3042
subst 2759 2930 2764 2975 3043
subst 2759 2764 2765 2927 3044
subst 2753 113 17 2758 3045
subst 2741 2742 127 2748 3046
mp 2735 2736 3047
intro 3048
mp 2730 431 3049
intro 3050
gen 3051
mp 116 431 3052
intro 3053
dne 3054
mp 2724 431 3055
intro 3056
gen 3057
mp 131 431 3058
intro 3059
dne 3060
intro 3061
intro 3062
gen 3063
gen 3064
gen 3065
gen 3066
mp 158 2718 3067
intro 3068
+ 213 112
+ 3070 1
= 3071 133
imp 3072 89
all 3073
imp 3074 89
+ 500 127
+ 3076 1
= 3077 3070
imp 3078 89
all 3079
imp 3080 89
+ 3070 8
= 3082 133
spec 3079 8 431
+ 3076 18
= 3085 1593
+ 2743 1
= 3085 3087
= 3085 1
+ 112 213
+ 5 3090
+ 1 3091
+ 2742 113
+ 2743 2244
= 1 3094
= 3094 1
+ 2769 1593
+ 2771 2772
= 3098 1
+ 1 3090
+ 5 3100
spec 2581 1 2582
spec 32 3090 3102
+ 213 1593
+ 5 3104
+ 500 2772
+ 17 3106
= 3107 25
= 3106 1
+ 1 3070
+ 5 3076
= 3111 8
spec 2919 112 2920
refl 3110
law 3114
subst 3112 3070 3090 3113 3115
+ 500 8
+ 5 2917
= 3117 3118
+ 432 8
+ 5 1110
= 3120 3121
all 3122
spec 34 213 431
spec 3123 1 3124
spec 3119 112 3125
subst 3109 3110 3100 3116 3126
refl 3105
law 3128
subst 3108 3104 3100 3127 3129
+ 2771 1
+ 17 2917
= 3131 3132
+ 135 1
= 3134 2578
all 3135
spec 23 5 431
spec 3136 213 3137
spec 3133 1593 3138
subst 3099 3105 3101 3130 3139
subst 3099 3101 3092 3103 3140
+ 2769 113
+ 2771 2244
= 3143 3131
refl 3142
law 3145
subst 3144 113 1593 2249 3146
+ 1 2244
= 3094 3148
refl 3093
law 3150
subst 3149 2742 2769 2921 3151
subst 3096 3142 3097 3147 3152
subst 3096 3097 3092 3141 3153
subst 3095 3093 3092 3154 3151
+ 3090 13
+ 127 500
+ 5 17
+ 3157 3158
= 3159 1
+ 1 2769
+ 112 3161
+ 5 2771
+ 127 3163
= 3164 1
+ 112 2769
+ 1 3166
+ 127 2771
+ 5 3168
= 3169 8
+ 127 25
+ 17 128
= 3171 3172
spec 2260 5 2261
spec 3173 213 3174
refl 3167
law 3176
subst 3170 3166 3091 3175 3177
+ 127 8
+ 5 128
= 3179 3180
spec 2260 1 2261
spec 3181 2769 3182
subst 3165 3167 3092 3178 3183
+ 213 13
+ 112 3185
+ 500 3158
+ 127 3187
= 3188 128
= 3187 1
+ 1 2742
+ 5 2743
= 3192 8
refl 3191
law 3194
subst 3193 2742 2769 2921 3195
spec 3119 5 3125
subst 3190 3191 3161 3196 3197
refl 3186
law 3199
subst 3189 3185 3161 3198 3200
+ 3157 1
+ 127 2917
= 3202 3203
+ 2742 1
= 3205 2256
all 3206
spec 23 112 431
spec 3207 213 3208
spec 3204 13 3209
subst 3160 3186 3162 3201 3210
subst 3160 3162 3092 3184 3211
+ 3090 8
+ 3157 18
= 3214 3202
refl 3213
law 3216
subst 3215 8 13 2540 3217
+ 1 18
= 3085 3219
refl 3082
law 3221
subst 3220 3070 3090 3113 3222
subst 3089 3213 3156 3218 3223
subst 3089 3156 3092 3212 3224
subst 3089 3092 3093 3155 3225
subst 3088 113 17 2758 3226
subst 3086 2742 127 2748 3227
mp 3083 3084 3228
intro 3229
mp 3081 431 3230
intro 3231
gen 3232
mp 116 431 3233
intro 3234
dne 3235
mp 3075 431 3236
intro 3237
gen 3238
mp 131 431 3239
intro 3240
dne 3241
intro 3242
intro 3243
gen 3244
gen 3245
gen 3246
gen 3247
mp 145 3069 3248
intro 3249
= 128 17
imp 3251 89
all 3252
imp 3253 89
= 2257 112
imp 3255 89
all 3256
imp 3257 89
= 3179 17
spec 3256 8 431
+ 213 18
= 3261 1
= 3261 13
= 1 127
+ 213 17
= 1 3265
refl 2244
law 3267
subst 3266 2244 112 431 3268
refl 112
law 3270
subst 3264 112 2244 3269 3271
+ 1 2772
+ 2244 1
+ 3265 5
= 1 3275
= 3275 1
+ 2772 1
+ 17 213
+ 3279 5
= 3280 1
+ 5 1592
spec 32 127 3102
+ 17 2742
= 3284 25
= 2257 1597
spec 15 127 431
spec 3286 1 3287
refl 3180
law 3289
subst 3285 128 1592 3288 3290
+ 3279 1
+ 17 2257
= 3292 3293
spec 3136 127 3137
spec 3294 1 3295
subst 3281 3180 3282 3291 3296
subst 3281 3282 3273 3283 3297
= 3275 13
spec 3286 5 3287
refl 3274
law 3301
subst 3299 2244 2772 3300 3302
subst 3277 3278 3273 3298 3303
subst 3276 3274 3273 3304 3302
+ 127 13
+ 213 3158
= 3307 1
+ 5 3265
= 3309 8
refl 3148
law 3311
subst 3310 2244 2772 3300 3312
all 3119
spec 34 127 431
spec 3314 1 3315
spec 2259 5 3316
subst 3308 3148 3273 3313 3317
= 3261 2257
refl 3179
law 3320
subst 3319 8 13 2540 3321
subst 3262 3306 3273 3318 3322
subst 3262 3273 3274 3305 3323
subst 3263 2244 112 3272 3324
subst 3262 113 17 2758 3325
mp 3259 3260 3326
intro 3327
mp 3258 431 3328
intro 3329
gen 3330
mp 116 431 3331
intro 3332
dne 3333
mp 3254 431 3334
intro 3335
gen 3336
mp 116 431 3337
intro 3338
dne 3339
intro 3340
intro 3341
gen 3342
gen 3343
gen 3344
mp 126 3250 3345
intro 3346
= 2275 1
spec 106 0 431
= 2355 1
subst 3350 5 1 431 2526
mp 3348 3349 3351
intro 3352
intro 3353
gen 3354
gen 3355
mp 111 3347 3356
intro 3357
= 2267 176
spec 100 51 431
= 1 6
subst 3361 176 329 2289 2495
subst 2272 329 176 3362 2269
mp 3359 3360 3363
intro 3364
gen 3365
mp 103 3358 3366
intro 3367
spec 95 1 431
spec 3 1 431
mp 3 3369 3370
intro 3371
gen 3372
mp 98 3368 3373
intro 3374
= 2273 1
spec 90 0 431
mp 3376 3377 2279
intro 3378
gen 3379
mp 93 3375 3380
intro 3381
* 69 176
* 5 176
* 17 3384
= 3383 3385
imp 84 3386
all 3387
* 59 0
* 1 0
* 5 3390
= 3389 3391
ind 84
* 69 0
= 3394 1
= 0 1
* 5 0
* 17 0
= 3398 70
= 1 3397
mul0 1
law 3401
refl 3390
law 3403
subst 3400 3390 0 3402 3404
refl 3397
law 3406
subst 3399 0 3390 3405 3407
= 1 3398
mul0 5
law 3410
subst 3409 3397 0 3411 3407
subst 3396 3397 3391 3408 3412
mul0 59
law 3414
subst 3395 0 3391 3413 3415
mp 3392 3393 3416
* 112 17
* 3418 6
= 3419 1
+ 82 69
* 3418 5
+ 3422 3418
= 3423 1
+ 83 69
* 112 69
+ 3426 3418
= 3427 1
+ 59 5
* 17 3429
+ 69 17
* 112 3431
= 3432 2885
* 17 6
= 1 3434
mulS 5 1
law 3436
refl 3384
law 3438
subst 3435 3384 3429 3437 3439
refl 3430
law 3441
subst 3433 3429 3384 3440 3442
= 1 3432
+ 69 1
* 112 3445
+ 3426 2885
= 3446 3447
* 127 8
* 127 5
+ 3450 2732
= 3449 3451
all 3452
spec 74 17 431
spec 3453 59 3454
spec 3448 5 3455
subst 3444 3430 3425 3456 3442
subst 3428 3430 3385 3443 3457
+ 1 3418
= 3423 3459
refl 3421
law 3461
subst 3460 82 83 431 3462
subst 3424 3425 3385 3458 3463
mulS 69 1
law 3465
subst 3420 3421 3385 3464 3466
intro 3467
gen 3468
mp 3388 3417 3469
gen 3470
gen 3471
mp 87 3382 3472
intro 3473
+ 112 17
* 3475 5
= 3476 1
* 1 18
* 5 3475
= 3479 1
+ 2877 64
+ 2731 2778
= 3482 1
+ 70 64
+ 148 2778
+ 148 1
= 3485 3486
spec 66 1 431
spec 65 5 3488
refl 3484
law 3490
subst 3487 64 59 3489 3491
+ 1 2778
= 3482 3493
spec 65 17 3488
refl 3481
law 3496
subst 3494 2877 70 3495 3497
subst 3483 3484 77 3492 3498
* 5 113
+ 2731 59
= 3500 3501
spec 74 1 431
spec 73 17 3503
spec 3502 5 3504
subst 3480 3481 77 3499 3505
* 3475 1
* 1 3475
= 3507 3508
spec 66 18 431
spec 3509 1 3510
subst 3477 3478 77 3506 3511
gen 3512
gen 3513
gen 3514
mp 81 3474 3515
intro 3516
* 17 2506
* 17 176
+ 69 3519
= 3518 3520
imp 72 3521
all 3522
* 5 2273
+ 59 3397
= 3524 3525
ind 72
* 17 2275
= 3528 1
= 69 1
+ 59 0
+ 69 0
= 3532 3445
refl 3531
law 3534
subst 3533 0 3397 3412 3535
= 1 3532
add0 59
law 3538
subst 3537 3531 59 3539 3535
subst 3530 3531 3525 3536 3540
= 3528 70
refl 3524
law 3543
subst 3542 2273 1 2279 3544
subst 3529 59 3525 3541 3545
mp 3526 3527 3546
* 112 2520
= 3548 1
* 17 9
* 112 388
= 3551 1
+ 68 17
* 112 18
+ 3554 112
= 3555 1
+ 71 17
+ 3418 148
+ 3558 112
= 3559 1
+ 70 17
+ 69 3561
+ 148 112
+ 3418 3563
+ 3418 1
= 3564 3565
* 112 6
= 1 3567
mulS 17 1
law 3569
refl 3519
law 3571
subst 3568 3519 3561 3570 3572
refl 3562
law 3574
subst 3566 3561 3519 3573 3575
+ 3558 1
+ 3418 3486
= 3577 3578
* 127 112
+ 3580 5
+ 3581 1
+ 3580 8
= 3582 3583
all 3584
spec 23 69 431
spec 3585 70 3586
spec 3579 17 3587
subst 3560 3562 3520 3576 3588
= 3555 1593
refl 3553
law 3591
subst 3590 68 71 431 3592
subst 3556 3557 3520 3589 3593
mulS 17 8
law 3595
subst 3552 3553 3520 3594 3596
= 3548 2885
addS 5 1
law 3599
refl 3518
law 3601
subst 3598 2506 9 3600 3602
subst 3549 3550 3520 3597 3603
intro 3604
gen 3605
mp 3523 3547 3606
gen 3607
gen 3608
mp 75 3517 3609
intro 3610
* 176 5
= 3384 3612
imp 65 3613
all 3614
= 3390 48
ind 65
= 3397 1
* 0 5
= 1 3619
spec 49 1 431
refl 48
law 3622
subst 3620 48 0 3621 3623
subst 3618 0 48 3624 3402
mp 3616 3617 3625
= 3434 1
= 3431 1
+ 64 5
* 6 17
= 1 3630
spec 62 1 431
spec 61 5 3632
refl 3612
law 3634
subst 3631 3612 3629 3633 3635
= 3431 42
refl 3429
law 3638
subst 3637 59 64 431 3639
subst 3628 3629 3612 3636 3640
subst 3627 3429 3612 3641 3437
intro 3642
gen 3643
mp 3615 3626 3644
gen 3645
mp 67 3611 3646
intro 3647
* 6 176
+ 3384 176
= 3649 3650
imp 61 3651
all 3652
* 176 0
+ 3390 0
= 3654 3655
ind 61
* 6 0
= 3658 1
+ 3397 0
= 1 3660
add0 3390
law 3662
refl 3655
law 3664
subst 3661 3655 3390 3663 3665
subst 3396 3390 3655 3666 3405
mul0 176
law 3668
subst 3659 0 3655 3667 3669
mp 3656 3657 3670
* 159 6
= 3672 1
+ 58 6
* 159 5
+ 3675 159
= 3676 1
+ 60 6
+ 69 5
+ 3679 159
= 3680 1
+ 60 5
s 3682
+ 3679 17
s 3684
= 3685 1
+ 3429 1
s 3687
+ 3431 5
s 3689
= 3690 1
+ 3429 176
+ 3431 6
= 3693 2508
refl 3692
law 3695
subst 3694 3429 3384 3440 3696
= 1 3693
addS 3429 1
law 3699
subst 3698 3692 3688 3700 3696
subst 3691 3692 3650 3697 3701
= 3685 176
+ 3679 1
+ 3445 5
= 3704 3705
+ 3418 5
+ 3707 1
+ 3565 5
= 3708 3709
all 3710
spec 29 59 431
spec 3711 1 3712
spec 3706 5 3713
refl 3683
law 3715
subst 3703 3682 3687 3714 3716
subst 3686 3688 3650 3702 3717
addS 60 5
law 3719
subst 3681 3683 3650 3718 3720
= 3676 2512
refl 3674
law 3723
subst 3722 58 60 431 3724
subst 3677 3678 3650 3721 3725
mulS 6 1
law 3727
subst 3673 3674 3650 3726 3728
intro 3729
gen 3730
mp 3653 3671 3731
gen 3732
mp 63 3648 3733
intro 3734
* 51 176
= 3736 176
imp 56 3737
all 3738
* 51 0
= 3740 0
ind 56
mul0 51
law 3743
mp 3741 3742 3744
* 51 6
= 3746 1
+ 55 51
+ 330 51
= 3749 1
+ 55 0
s 3751
+ 330 0
s 3753
= 3754 1
s 55
= 331 176
refl 3756
law 3758
subst 3757 55 1 431 3759
= 3754 176
add0 55
law 3762
refl 3752
law 3764
subst 3761 3751 55 3763 3765
subst 3755 3756 176 3760 3766
addS 55 0
law 3768
subst 3750 3752 176 3767 3769
mulS 51 1
law 3771
subst 3747 3748 176 3770 3772
intro 3773
gen 3774
mp 3739 3745 3775
mp 57 3735 3776
intro 3777
* 5 51
= 3779 1
+ 3390 1
+ 3397 5
= 3782 1
= 3782 13
refl 3781
law 3785
subst 3784 3390 0 3402 3786
subst 3783 2 1 3370 3787
mulS 1 0
law 3789
subst 3780 3781 1 3788 3790
gen 3791
mp 54 3778 3792
intro 3793
* 0 176
= 3795 0
imp 49 3796
all 3797
* 0 0
= 3799 0
ind 49
mul0 0
law 3802
mp 3800 3801 3803
* 0 6
= 3805 1
+ 48 0
+ 3619 0
= 3808 1
add0 48
law 3810
subst 3809 48 0 431 3811
mulS 0 1
law 3813
subst 3806 3807 0 3812 3814
intro 3815
gen 3816
mp 3798 3804 3817
mp 50 3794 3818
intro 3819
= 113 25
imp 3821 1589
= 128 8
= 127 5
imp 3823 3824
all 3825
spec 40 17 431
spec 3826 5 3827
spec 3822 1 3828
= 135 1
= 2624 1
spec 14 5 2268
subst 3831 13 8 3832 431
subst 3830 42 8 3833 2667
mp 36 3829 3834
intro 3835
gen 3836
gen 3837
gen 3838
mp 47 3820 3839
intro 3840
+ 17 176
= 3842 2506
imp 3843 37
imp 38 3844
all 3845
= 2275 2273
imp 3847 104
ind 38
subst 3350 2273 1 2279 431
subst 1415 2275 1 3850 2529
intro 3851
mp 3848 3849 3852
= 2619 9
inj 25 8
law 3855
+ 112 6
= 3857 1
subst 3858 2506 9 3600 431
= 1 3857
addS 17 1
law 3861
refl 3842
law 3863
subst 3860 3842 2619 3862 3864
subst 2622 3842 9 3859 3865
mp 3854 3856 3866
mp 36 431 3867
intro 3868
intro 3869
gen 3870
mp 3846 3853 3871
gen 3872
gen 3873
mp 41 3841 3874
intro 3875
+ 112 18
= 3877 1
+ 3475 5
= 3879 1
+ 3158 1
+ 17 112
+ 3882 1
+ 17 113
= 3883 3884
spec 3136 17 3137
spec 3885 1 3886
= 3879 13
spec 2635 5 2636
refl 19
law 3890
subst 3888 18 3158 3889 3891
subst 3880 3881 31 3887 3892
= 1 3879
+ 3475 1
+ 112 25
= 3895 3896
= 3274 3179
all 3898
spec 23 17 431
spec 3899 5 3900
spec 3897 1 3901
subst 3894 19 20 3902 3891
subst 3878 19 31 3893 3903
gen 3904
gen 3905
gen 3906
mp 35 3876 3907
intro 3908
+ 17 13
+ 135 17
= 1 3911
spec 3899 1 3900
spec 3135 5 3913
refl 26
law 3915
subst 3912 26 3910 3914 3916
= 3877 113
refl 20
law 3919
subst 3918 8 13 2540 3920
subst 3878 3910 26 3917 3921
subst 3880 20 26 3922 3902
gen 3923
gen 3924
gen 3925
mp 30 3909 3926
intro 3927
+ 18 176
+ 17 2506
= 3929 3930
imp 21 3931
all 3932
+ 8 0
+ 5 2273
= 3934 3935
ind 21
+ 18 0
= 3938 1
= 18 25
= 1 2275
refl 2273
law 3942
subst 3941 2273 1 2279 3943
refl 8
law 3945
subst 3940 1 2273 3944 3946
add0 8
law 3948
subst 3939 8 3935 3947 3949
mp 3936 3937 3950
+ 3475 6
= 3952 1
s 19
s 3879
= 3955 1
s 20
s 3877
= 3958 1
+ 17 9
+ 112 388
= 3961 113
= 1 2520
subst 3963 2506 9 3600 2588
refl 3960
law 3965
subst 3962 9 2506 3964 3966
= 1 3961
addS 17 8
law 3969
subst 3968 3960 3957 3970 3966
subst 3959 3960 3930 3967 3971
= 3955 176
refl 3954
law 3974
subst 3973 19 20 431 3975
subst 3956 3957 3930 3972 3976
addS 18 1
law 3978
subst 3953 3954 3930 3977 3979
intro 3980
gen 3981
mp 3933 3951 3982
gen 3983
gen 3984
mp 24 3928 3985
intro 3986
+ 176 5
= 2506 3988
imp 14 3989
all 3990
= 2273 2
ind 14
+ 0 5
= 1 3994
refl 2
law 3996
subst 3995 2 1 3370 3997
subst 3348 1 2 3998 2279
mp 3992 3993 3999
= 388 1
s 13
+ 6 17
= 1 4003
spec 11 1 431
spec 10 5 4005
refl 3988
law 4007
subst 4004 3988 4002 4006 4008
= 388 176
refl 9
law 4011
subst 4010 8 13 431 4012
subst 4001 4002 3988 4009 4013
subst 2521 9 3988 4014 3600
intro 4015
gen 4016
mp 3991 4000 4017
gen 4018
mp 16 3987 4019
intro 4020
+ 6 176
s 2506
= 4022 4023
imp 10 4024
all 4025
+ 176 0
= 4027 2274
ind 10
+ 6 0
= 4030 1
subst 2470 1 2273 3944 2495
add0 176
law 4033
subst 4031 176 2274 4032 4034
mp 4028 4029 4035
+ 159 6
= 4037 1
s 7
s 2522
= 4040 1
s 9
s 388
= 4043 176
refl 4042
law 4045
subst 4044 9 2506 3964 4046
= 4040 176
refl 4039
law 4049
subst 4048 7 9 431 4050
subst 4041 4042 4023 4047 4051
addS 6 1
law 4053
subst 4038 4039 4023 4052 4054
intro 4055
gen 4056
mp 4026 4036 4057
gen 4058
mp 12 4021 4059
intro 4060
+ 0 176
= 4062 176
imp 3 4063
all 4064
+ 0 0
= 4066 0
ind 3
add0 0
law 4069
mp 4067 4068 4070
+ 0 6
= 4072 1
s 2
s 3994
= 4075 176
refl 4074
law 4077
subst 4076 2 1 431 4078
addS 0 1
law 4080
subst 4073 4074 176 4079 4081
intro 4082
gen 4083
mp 4065 4071 4084
mp 4 4061 4085"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) * n1))) + n6)) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) + n11)))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) * n1))) + n6)))) ∧ (n4 = (n5 + n6)))))))))))) :=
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
