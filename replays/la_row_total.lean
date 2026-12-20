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
+ 66 22
* 67 67
+ 68 66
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
+ 258 112
* 259 259
+ 260 258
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
+ 821 112
* 822 822
+ 823 821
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
+ 127 112
* 868 868
+ 869 127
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
s 868
+ 887 1
s 649
* 889 5
s 890
= 888 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 868
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
s 258
= 7 905
imp 906 89
all 907
imp 908 89
imp 909 853
all 910
imp 911 89
imp 904 912
imp 913 89
imp 914 89
imp 236 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 886 923
imp 867 924
all 925
all 926
all 927
all 928
all 929
all 930
= 7 248
imp 932 89
all 933
imp 934 89
+ 270 112
* 936 936
+ 937 270
s 938
* 939 821
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 826 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 298
imp 955 89
imp 956 89
imp 257 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 935 965
all 966
imp 967 89
imp 765 968
imp 969 89
imp 970 89
imp 236 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
s 647
* 983 5
s 984
= 751 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 112
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
= 7 649
imp 999 89
all 1000
imp 1001 89
imp 1002 965
all 1003
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 89
imp 236 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 982 1019
all 1020
= 751 223
imp 1022 89
all 1023
imp 1024 89
+ 228 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
+ 263 112
* 1034 1034
+ 1035 263
s 1036
* 1037 270
s 1038
= 7 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 5
= 821 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
imp 1052 298
imp 1053 89
imp 1054 89
imp 257 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 240 1063
all 1064
imp 1065 89
imp 1033 1066
imp 1067 89
imp 1068 89
imp 236 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
ind 982
hyp
spec 1078 0 1082
* 262 270
s 1084
= 7 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 5
= 821 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 298
imp 1099 89
imp 1100 89
imp 257 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 240 1109
all 1110
imp 1111 89
imp 236 1112
imp 1113 89
imp 1114 89
imp 236 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
= 826 272
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 269 1128
imp 1129 89
imp 1130 298
imp 1131 89
imp 1132 89
imp 257 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 240 1141
all 1142
imp 1143 89
imp 236 1144
imp 1145 89
imp 1146 89
imp 236 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
all 1155
spec 325 17 1082
spec 1156 5 1157
spec 1123 1 1158
mp 323 1083 1159
intro 1160
mp 1080 1081 1161
= 751 891
imp 1163 89
all 1164
imp 1165 89
+ 896 112
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 1174 912
imp 1175 89
imp 1176 89
imp 236 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 886 89
all 1189
imp 614 89
all 1191
imp 1192 89
* 18 18
+ 1194 17
= 270 361
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 350 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
all 1205
spec 378 127 1082
spec 1206 112 1207
spec 1193 1195 1208
s 905
* 1210 5
s 1211
= 751 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 112
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
s 263
= 7 1226
imp 1227 89
all 1228
imp 1229 89
+ 826 112
* 1231 1231
+ 1232 826
s 1233
* 1234 833
s 1235
= 7 1236
imp 1237 89
all 1238
imp 1239 89
v n12
* 1 1236
+ 1242 5
= 1241 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1240 1248
imp 1249 89
imp 1250 298
imp 1251 89
imp 1252 89
imp 257 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1230 1261
all 1262
imp 1263 89
imp 1225 1264
imp 1265 89
imp 1266 89
imp 236 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
spec 1276 8 1082
+ 649 1
* 905 5
s 1281
= 1280 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 248
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
= 7 263
imp 1296 89
all 1297
imp 1298 89
imp 1299 1261
all 1300
imp 1301 89
imp 1295 1302
imp 1303 89
imp 1304 89
imp 236 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
+ 248 127
* 1314 1314
+ 1315 248
s 1316
* 1317 258
s 1318
= 7 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 5
= 263 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
+ 248 112
s 1333
+ 1334 1
= 1335 1212
imp 1336 89
all 1337
imp 1338 89
+ 1217 1333
= 17 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 1264
imp 1348 89
imp 1349 89
imp 236 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1332 1358
imp 1313 1359
* 1226 5
s 1361
= 648 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
= 7 270
imp 1376 89
all 1377
imp 1378 89
+ 833 112
* 1380 1380
+ 1381 833
s 1382
* 1383 1241
s 1384
= 7 1385
imp 1386 89
all 1387
imp 1388 89
v n13
* 1 1385
+ 1391 5
= 1390 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1389 1397
imp 1398 89
imp 1399 298
imp 1400 89
imp 1401 89
imp 257 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1379 1410
all 1411
imp 1412 89
imp 1375 1413
imp 1414 89
imp 1415 89
imp 236 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
+ 258 248
* 1425 1425
+ 1426 258
s 1427
* 1428 263
s 1429
= 7 1430
imp 1431 89
all 1432
imp 1433 89
* 1 1430
+ 1435 5
= 270 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1434 1441
imp 1442 89
s 1226
* 1444 5
s 1445
= 888 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 868
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
s 270
= 7 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 1410
all 1465
imp 1466 89
imp 1459 1467
imp 1468 89
imp 1469 89
imp 236 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1443 1478
imp 1424 1479
all 1480
+ 1241 112
* 1482 1482
+ 1483 1241
s 1484
* 1485 1390
s 1486
= 7 1487
imp 1488 89
all 1489
imp 1490 89
v n14
* 1 1487
+ 1493 5
= 1492 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1491 1499
imp 1500 89
imp 1501 298
imp 1502 89
imp 1503 89
imp 257 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 820 1512
all 1513
imp 1514 89
imp 816 1515
imp 1516 89
imp 1517 89
imp 236 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 909 1512
all 1527
imp 1528 89
imp 904 1529
imp 1530 89
imp 1531 89
imp 236 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1052 1540
imp 1526 1541
all 1542
all 1543
* 825 1492
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
v n15
* 1 1546
+ 1552 5
= 1551 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1550 1558
imp 1559 89
imp 1560 298
imp 1561 89
imp 1562 89
imp 257 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 820 1571
all 1572
imp 1573 89
imp 816 1574
imp 1575 89
imp 1576 89
imp 236 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
* 871 821
s 1586
= 7 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 5
= 826 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
imp 909 1571
all 1601
imp 1602 89
imp 904 1603
imp 1604 89
imp 1605 89
imp 236 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1600 1614
imp 1585 1615
all 1616
all 1617
all 1618
v n16
= 1620 835
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 832 1625
imp 1626 89
imp 1627 298
imp 1628 89
imp 1629 89
imp 257 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 820 1638
all 1639
imp 1640 89
imp 816 1641
imp 1642 89
imp 1643 89
imp 236 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 833 879
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 877 1657
imp 1658 89
imp 909 1638
all 1660
imp 1661 89
imp 904 1662
imp 1663 89
imp 1664 89
imp 236 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1659 1673
imp 1652 1674
all 1675
all 1676
all 1677
all 1678
spec 930 248 1082
spec 1679 127 1680
spec 1619 112 1681
spec 1544 17 1682
spec 1481 5 1683
spec 1360 1 1684
mp 867 1685 1082
mp 886 1686 1082
mp 923 1279 1687
intro 1688
mp 1278 1082 1689
intro 1690
gen 1691
mp 1190 1209 1692
intro 1693
dne 1694
mp 1188 1082 1695
intro 1696
gen 1697
mp 981 1082 1698
intro 1699
dne 1700
intro 1701
gen 1702
mp 1021 1162 1703
gen 1704
gen 1705
gen 1706
intro 1707
s 1314
+ 1709 1
= 1710 1212
imp 1711 89
all 1712
imp 1713 89
+ 1217 1314
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 1264
imp 1723 89
imp 1724 89
imp 236 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
s 1425
+ 1734 1
= 1735 1446
imp 1736 89
all 1737
imp 1738 89
+ 1451 1425
= 17 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 1747 1467
imp 1748 89
imp 1749 89
imp 236 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
s 821
= 169 1759
imp 1760 89
all 1761
imp 1762 89
= 7 484
imp 1764 89
all 1765
imp 1766 89
* 1 484
+ 1768 5
= 258 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
imp 1776 368
imp 1763 1777
all 1778
all 1779
imp 1780 89
imp 1747 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
s 1460
* 1789 5
s 1790
= 751 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 112
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
s 826
= 169 1805
imp 1806 89
all 1807
imp 1808 89
imp 614 368
imp 1809 1810
all 1811
all 1812
imp 1813 89
imp 1804 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
+ 112 17
= 821 777
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 775 1828
imp 1829 89
imp 1830 368
imp 769 1831
all 1832
all 1833
imp 1834 89
imp 765 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
all 1843
all 1844
spec 800 5 1082
spec 1845 1 1846
spec 798 647 1847
spec 1822 1823 1848
+ 263 258
s 1850
+ 1851 1
= 1852 1791
imp 1853 89
all 1854
imp 1855 89
+ 1796 1850
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
= 7 1759
imp 1865 89
all 1866
imp 1867 89
imp 1868 1512
all 1869
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 236 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
+ 270 263
s 1883
+ 1884 1
s 1759
* 1886 5
s 1887
= 1885 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1883
= 17 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
= 7 1805
imp 1902 89
all 1903
imp 1904 89
+ 1390 112
* 1906 1906
+ 1907 1390
s 1908
* 1909 1492
s 1910
= 7 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 5
= 1551 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1924 298
imp 1925 89
imp 1926 89
imp 257 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1905 1935
all 1936
imp 1937 89
imp 1901 1938
imp 1939 89
imp 1940 89
imp 236 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
= 112 229
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 227 1954
imp 1955 89
= 112 1857
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1856 1961
imp 1962 89
= 258 250
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 247 1968
imp 1969 89
= 258 290
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 288 1975
imp 1976 89
imp 1977 89
imp 1501 1978
imp 1979 89
imp 1980 89
imp 1970 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1868 1989
all 1990
imp 1991 89
imp 1963 1992
imp 1993 89
imp 1994 89
imp 1956 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
spec 1947 5 1082
spec 1998 1 1082
* 51 112
s 2003
= 216 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 0
= 127 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
= 216 1226
imp 2018 89
all 2019
imp 2020 89
= 216 1460
imp 2022 89
all 2023
imp 2024 89
* 51 127
s 2026
= 7 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 5
= 248 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
* 51 17
s 2041
= 7 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 5
= 112 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 2040 2055
imp 2025 2056
spec 1779 0 1082
spec 2057 0 2058
spec 220 258 1082
mp 2021 2059 2060
mp 2017 2061 1082
mp 236 1082 2062
mp 1747 1082 1082
= 1 263
imp 2065 89
* 241 258
s 2067
= 169 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 17
= 263 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
* 282 258
s 2082
= 281 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 18
= 263 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
imp 1399 2097
imp 2098 89
imp 2099 89
imp 2081 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
= 7 821
imp 2108 89
all 2109
imp 2110 89
* 241 263
s 2112
= 169 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 17
= 270 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
* 282 263
s 2127
= 281 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 18
= 270 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 1501 2142
imp 2143 89
imp 2144 89
imp 2126 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2111 2153
spec 2154 1 1082
mp 1379 2155 1082
* 647 248
s 2157
= 169 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 17
= 258 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
+ 1241 127
* 2172 2172
+ 2173 1241
s 2174
* 2175 1390
s 2176
= 7 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 5
= 1492 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
* 983 248
s 2191
= 281 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 18
= 258 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2190 2206
imp 2207 89
imp 2208 89
imp 2171 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
* 649 258
s 2218
= 169 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 17
= 263 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
+ 1390 248
* 2233 2233
+ 2234 1390
s 2235
* 2236 1492
s 2237
= 7 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 5
= 1551 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
* 889 258
s 2252
= 281 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 18
= 263 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
imp 2266 89
imp 2251 2267
imp 2268 89
imp 2269 89
imp 2232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 751 2158
imp 2279 89
all 2280
imp 2281 89
+ 2163 112
= 258 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
s 135
+ 2291 1
= 2292 2192
imp 2293 89
all 2294
imp 2295 89
+ 2197 135
= 258 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 2190 2305
imp 2306 89
imp 2307 89
imp 2290 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
spec 2276 5 1082
spec 2311 1 1082
= 751 1805
imp 2316 89
all 2317
imp 2318 89
s 833
= 648 2320
imp 2321 89
all 2322
imp 2323 89
* 647 263
s 2325
= 7 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 5
= 270 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
= 7 2158
imp 2340 89
all 2341
imp 2342 89
+ 2163 5
= 258 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2343 2349
imp 2350 89
imp 2339 2351
imp 2324 2352
s 1241
= 169 2354
imp 2355 89
all 2356
imp 2357 89
* 168 270
s 2359
= 7 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 5
= 821 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 614
imp 2358 2374
all 2375
spec 2376 17 1082
spec 2353 5 2377
mp 2319 2378 1082
mp 2081 2379 1082
mp 257 1082 2380
mp 1399 1082 1082
+ 282 1
= 2383 1805
imp 2384 89
all 2385
imp 2386 89
+ 983 1
= 2388 2320
imp 2389 89
all 2390
imp 2391 89
* 983 263
s 2393
= 7 2394
imp 2395 89
all 2396
imp 2397 89
* 1 2394
+ 2399 5
= 270 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
= 7 2192
imp 2408 89
all 2409
imp 2410 89
+ 2197 5
= 258 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2407 2419
imp 2392 2420
spec 2376 168 1082
spec 2421 8 2422
= 751 826
imp 2424 89
all 2425
imp 2426 89
= 648 5
imp 2428 89
all 2429
imp 2430 89
= 2388 6
imp 2432 89
all 2433
imp 2434 89
imp 2431 2435
spec 175 168 1082
spec 2436 821 2437
mp 2427 2438 1082
mp 2387 2423 2439
mp 2096 2440 1082
mp 297 2382 2441
intro 2442
mp 1401 2381 2443
intro 2444
mp 1404 2315 2445
intro 2446
mp 2313 2314 2447
intro 2448
intro 2449
mp 2096 1082 1082
intro 2451
intro 2452
mp 2098 1082 2453
intro 2454
dne 2455
mp 2096 2450 2456
intro 2457
intro 2382
intro 2459
mp 2098 1082 2460
intro 2461
dne 2462
mp 1399 2458 2463
intro 2464
mp 2099 1082 1082
intro 2466
intro 2467
mp 2101 1082 2468
intro 2469
dne 2470
mp 2099 2465 2471
intro 2472
mp 2081 1082 1082
intro 2474
intro 2475
mp 2101 1082 2476
intro 2477
dne 2478
mp 2081 2473 2479
intro 2480
mp 2102 2481 1082
mp 2278 1082 2482
intro 2483
gen 2484
mp 2104 1082 2485
intro 2486
dne 2487
mp 2217 1082 2488
intro 2489
gen 2490
mp 2107 2156 2491
intro 2492
dne 2493
intro 2494
= 8 270
imp 2496 89
all 2497
imp 2498 89
spec 210 1 1082
spec 209 263 2500
spec 410 1 1082
spec 409 263 2502
mp 1464 2503 1082
mp 2499 2501 2504
mp 2066 2505 1082
mp 1379 2495 2506
mp 1410 1082 2507
intro 2508
= 169 487
imp 2510 89
all 2511
imp 2512 89
* 1 487
+ 2514 17
= 258 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
* 282 248
s 2523
= 281 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 18
= 258 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2537 89
imp 1501 2538
imp 2539 89
imp 2540 89
imp 2522 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
= 1 5
refl 1
law 2551
subst 2550 1 263 1082 2552
+ 1460 1
* 1759 112
s 2555
= 2554 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 270
= 127 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
+ 826 821
* 2570 2570
+ 2571 826
s 2572
* 2573 833
s 2574
= 7 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 5
= 1241 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
+ 270 5
s 2589
+ 2590 1
* 1886 112
s 2592
= 2591 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 2589
= 127 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2588 2607
imp 2608 89
imp 2609 89
imp 2569 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
* 1805 127
s 2616
= 169 2617
imp 2618 89
all 2619
imp 2620 89
* 1 2617
+ 2622 17
= 248 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2621 2628
imp 2629 89
+ 833 826
* 2631 2631
+ 2632 833
s 2633
* 2634 1241
s 2635
= 7 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 5
= 1390 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
s 1805
* 2650 127
s 2651
= 281 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 18
= 248 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2649 2666
imp 2667 89
imp 2668 89
imp 2630 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
spec 2675 258 1082
+ 1226 1
* 1460 17
s 2678
= 2677 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 263
= 112 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
+ 905 1
+ 821 270
* 2694 2694
+ 2695 821
s 2696
* 2697 826
s 2698
= 2693 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 258
= 833 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
* 1789 17
s 2713
= 1852 2714
imp 2715 89
all 2716
imp 2717 89
* 1 2714
+ 2719 1850
= 112 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 89
imp 2712 2728
imp 2729 89
imp 2730 89
imp 2692 2731
imp 2732 89
spec 2613 248 1082
* 1460 127
s 2735
= 2677 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 263
= 248 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
= 2554 1460
imp 2750 89
all 2751
imp 2752 89
+ 1759 1
= 2754 1759
imp 2755 89
all 2756
imp 2757 89
* 1759 248
s 2759
= 7 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 5
= 258 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
= 7 2556
imp 2774 89
all 2775
imp 2776 89
+ 2561 5
= 127 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2773 2785
imp 2758 2786
= 248 729
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 727 2792
imp 2793 89
imp 614 2794
imp 1809 2795
all 2796
spec 2797 263 1082
spec 2787 258 2798
spec 92 1226 1082
mp 2753 2799 2800
mp 2749 2801 1082
mp 2692 1082 2802
mp 2712 1082 1082
mp 2727 2804 1082
intro 2805
mp 2730 2803 2806
intro 2807
mp 2733 2734 2808
intro 2809
mp 2615 2676 2810
intro 2811
subst 2549 263 1 2553 2812
mp 1410 1082 2813
intro 2814
mp 2066 2509 2815
intro 2816
dne 2817
intro 2818
gen 2819
mp 1466 2064 2820
intro 2821
mp 1749 2063 2822
intro 2823
mp 1752 2002 2824
intro 2825
mp 2000 2001 2826
intro 2827
intro 2828
mp 1780 1082 1082
intro 2830
intro 2831
mp 1782 1082 2832
intro 2833
dne 2834
mp 1780 2829 2835
intro 2836
intro 2064
intro 2838
mp 1782 1082 2839
intro 2840
dne 2841
mp 1747 2837 2842
intro 2843
mp 1783 2844 1082
mp 1949 1082 2845
intro 2846
gen 2847
mp 1785 1082 2848
intro 2849
dne 2850
mp 1882 1082 2851
intro 2852
gen 2853
mp 1788 1849 2854
intro 2855
dne 2856
intro 2857
mp 855 1082 1082
intro 2859
intro 2860
mp 857 1082 2861
intro 2862
dne 2863
mp 855 2858 2864
intro 2865
mp 816 1082 1082
intro 2867
intro 2868
mp 857 1082 2869
intro 2870
dne 2871
mp 816 2866 2872
intro 2873
mp 858 1082 1082
intro 2875
intro 2876
mp 860 1082 2877
intro 2878
dne 2879
mp 858 2874 2880
intro 2881
mp 236 1082 1082
intro 2883
intro 2884
mp 860 1082 2885
intro 2886
dne 2887
mp 236 2882 2888
intro 2889
mp 861 2890 1082
mp 1758 1082 2891
intro 2892
gen 2893
mp 863 1082 2894
intro 2895
dne 2896
mp 1733 1082 2897
intro 2898
gen 2899
mp 866 1082 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 931 1708 2911
intro 2912
imp 467 426
imp 387 2914
all 2915
+ 248 17
+ 2917 1
= 2918 5
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 89
imp 387 2926
imp 2927 89
imp 2928 89
all 2929
+ 259 1
= 2931 5
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 429 2936
imp 2937 89
imp 2938 89
imp 387 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
spec 439 113 1082
spec 2944 5 2945
= 169 263
imp 2947 89
all 2948
imp 2949 89
imp 2373 368
imp 2950 2951
all 2952
all 2953
imp 2954 89
imp 816 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 784 736
imp 769 2964
all 2965
all 2966
imp 2967 89
all 2968
+ 248 1
= 2970 5
imp 2971 89
all 2972
imp 2973 89
= 8 248
imp 2975 89
all 2976
imp 2977 89
imp 2978 426
imp 387 2979
all 2980
+ 258 1
= 2982 5
imp 2983 89
all 2984
imp 2985 89
imp 2373 736
imp 2950 2987
all 2988
all 2989
imp 2990 89
all 2991
imp 2992 89
imp 2986 2993
imp 2981 2994
imp 387 2995
+ 263 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
* 168 821
s 3002
= 7 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 5
= 826 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
imp 3016 736
imp 599 3017
all 3018
all 3019
imp 3020 89
all 3021
imp 3022 89
imp 3001 3023
imp 429 3024
imp 387 3025
all 3026
+ 270 1
= 3028 5
imp 3029 89
all 3030
imp 3031 89
= 833 607
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 605 3037
imp 3038 89
imp 3039 736
imp 599 3040
all 3041
all 3042
imp 3043 89
all 3044
imp 3045 89
imp 3032 3046
imp 429 3047
imp 387 3048
all 3049
all 3050
spec 749 127 1082
spec 3051 112 3052
spec 3027 17 3053
spec 2996 1 3054
mp 387 3055 1082
mp 2916 3056 1082
= 2970 2917
imp 3058 89
all 3059
imp 3060 89
= 2982 259
imp 3062 89
all 3063
imp 3064 89
imp 2935 2986
imp 3065 3066
= 2997 17
imp 3068 89
all 3069
imp 3070 89
imp 108 3001
imp 3071 3072
all 3073
+ 127 5
spec 125 127 1082
spec 3074 3075 3076
spec 3067 1 3077
= 3075 3075
spec 3059 5 1082
refl 3075
law 3081
mp 3079 3080 3082
intro 3083
mp 3061 3078 3084
mp 2922 3085 1082
mp 2974 3057 3086
= 169 270
imp 3088 89
all 3089
imp 3090 89
imp 3016 368
imp 3091 3092
all 3093
all 3094
imp 3095 89
imp 1295 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
* 649 112
s 3105
= 648 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 127
= 5 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
= 127 1769
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 1767 3124
imp 3125 89
= 112 1769
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 1767 3131
imp 3132 89
imp 3126 3133
imp 2950 3134
all 3135
all 3136
imp 3137 89
imp 3119 3138
imp 3139 89
imp 3140 89
all 3141
imp 2978 519
imp 387 3143
all 3144
= 8 258
imp 3146 89
all 3147
imp 3148 89
imp 3149 585
imp 387 3150
all 3151
* 905 127
s 3153
= 169 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 17
= 5 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 248 607
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 605 3172
imp 3173 89
imp 3174 621
imp 3091 3175
all 3176
all 3177
imp 3178 89
imp 3167 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 422 3184
imp 3152 3185
imp 581 3186
imp 422 471
imp 387 3188
all 3189
= 5 2515
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 2513 3195
imp 3196 89
= 258 777
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 775 3202
imp 3203 89
= 112 777
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 775 3209
imp 3210 89
imp 3204 3211
imp 599 3212
all 3213
all 3214
imp 3215 89
imp 3197 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 467 3221
imp 3190 3222
imp 463 3223
all 3224
spec 637 1 1082
spec 636 5 3226
spec 3225 112 3227
spec 3187 17 3228
mp 383 3229 1082
mp 3145 3230 1082
= 2931 17
imp 3232 89
all 3233
imp 3234 89
= 113 259
imp 3236 89
all 3237
imp 3238 89
+ 263 127
= 128 3240
imp 3241 89
all 3242
imp 3243 89
+ 3240 1
= 3245 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 721
imp 3244 3250
= 2970 17
imp 3252 89
all 3253
imp 3254 89
imp 108 2974
imp 3255 3256
all 3257
spec 125 17 1082
spec 3258 2917 3259
spec 3251 5 3260
+ 17 248
= 3262 2917
spec 3237 248 1082
+ 1 112
= 113 3265
spec 15 17 1082
spec 3266 248 3267
mp 3263 3264 3268
intro 3269
mp 3239 3261 3270
mp 3235 3271 1082
mp 117 3231 3272
= 2693 1362
imp 3274 89
all 3275
imp 3276 89
+ 1367 258
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
= 169 821
imp 3286 89
all 3287
imp 3288 89
* 168 826
s 3290
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 5
= 833 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 368
imp 3289 3305
all 3306
all 3307
imp 3308 89
imp 3285 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
spec 3315 1 1082
imp 2373 3133
imp 2950 3319
all 3320
all 3321
imp 3322 89
imp 3119 3323
imp 3324 89
spec 3099 17 1082
mp 3119 1082 1082
= 751 270
imp 3328 89
all 3329
imp 3330 89
= 7 2068
imp 3332 89
all 3333
imp 3334 89
+ 2073 5
= 248 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
= 127 3336
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3335 3348
imp 3349 89
imp 3343 3350
imp 3331 3351
= 248 777
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 775 3357
imp 3358 89
imp 3204 3359
imp 3289 3360
all 3361
spec 3362 5 1082
spec 3352 1 3363
mp 2950 3364 1082
* 241 821
s 3366
= 7 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 5
= 826 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
imp 3380 3343
imp 3331 3381
imp 3304 3204
imp 3289 3383
all 3384
spec 3385 5 1082
spec 3382 1 3386
mp 2950 3387 1082
mp 2373 3388 1082
mp 3126 3365 3389
intro 3390
intro 3391
gen 3392
gen 3393
mp 3322 3327 3394
intro 3395
mp 3325 3326 3396
intro 3397
mp 3101 3318 3398
intro 3399
intro 3400
mp 3137 1082 1082
intro 3402
intro 3403
mp 3139 1082 3404
intro 3405
dne 3406
mp 3137 3401 3407
intro 3408
intro 3327
intro 3410
mp 3139 1082 3411
intro 3412
dne 3413
mp 3119 3409 3414
intro 3415
mp 3140 3416 1082
mp 3317 1082 3417
intro 3418
gen 3419
mp 3142 3273 3420
intro 3421
dne 3422
mp 3104 1082 3423
intro 3424
gen 3425
mp 2969 3087 3426
intro 3427
dne 3428
intro 3429
mp 2922 1082 1082
intro 3431
intro 3432
mp 2924 1082 3433
intro 3434
dne 3435
mp 2922 3430 3436
intro 3437
mp 2916 1082 1082
intro 3439
intro 3440
mp 2924 1082 3441
intro 3442
dne 3443
mp 2916 3438 3444
intro 3445
mp 2925 1082 1082
intro 3447
intro 3448
mp 2927 1082 3449
intro 3450
dne 3451
mp 2925 3446 3452
intro 3453
mp 387 1082 1082
intro 3455
intro 3456
mp 2927 1082 3457
intro 3458
dne 3459
mp 387 3454 3460
intro 3461
mp 2928 3462 1082
mp 2963 1082 3463
intro 3464
gen 3465
mp 2930 2946 3466
intro 3467
dne 3468
gen 3469
gen 3470
gen 3471
gen 3472
mp 801 2913 3473
intro 3474
= 169 127
imp 3476 89
all 3477
imp 3478 89
imp 784 3133
imp 3479 3480
all 3481
all 3482
imp 3483 89
all 3484
imp 3485 89
imp 422 3486
all 3487
= 25 17
imp 3489 89
all 3490
imp 3491 89
spec 3487 5 1082
spec 92 5 1082
mp 3492 3493 3494
intro 3495
= 169 647
imp 3497 89
all 3498
imp 3499 89
imp 3500 3480
all 3501
all 3502
imp 3503 89
all 3504
imp 3505 89
imp 526 3506
imp 3487 3507
all 3508
= 2 17
imp 3510 89
all 3511
imp 3512 89
= 169 0
imp 3514 89
all 3515
imp 3516 89
imp 3517 737
all 3518
all 3519
imp 3520 89
all 3521
imp 3522 89
imp 3513 3523
ind 3487
= 0 361
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 350 3530
imp 3531 89
imp 1776 3532
imp 3517 3533
all 3534
all 3535
spec 3521 0 1082
= 169 17
imp 3538 89
all 3539
imp 3540 89
spec 181 5 1082
= 751 0
imp 3543 89
all 3544
imp 3545 89
= 751 5
imp 3547 89
all 3548
imp 3549 89
imp 97 3550
imp 3546 3551
= 648 17
imp 3553 89
all 3554
imp 3555 89
imp 108 2431
imp 3556 3557
all 3558
spec 125 6 1082
spec 3559 0 3560
spec 3552 5 3561
mp 3517 3562 1082
spec 97 5 1082
mp 3513 3563 3564
mp 3541 3542 3565
intro 3566
dne 3567
intro 3568
intro 3569
gen 3570
gen 3571
mp 3536 3537 3572
intro 3573
intro 3574
mp 3524 3525 3575
mp 422 1082 1082
= 169 649
imp 3578 89
all 3579
imp 3580 89
imp 2373 621
imp 3581 3582
all 3583
all 3584
imp 3585 89
all 3586
imp 3587 89
= 263 3336
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3335 3593
imp 3594 89
imp 3595 89
all 3596
imp 784 89
all 3598
imp 3599 89
= 821 361
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 350 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
all 3610
spec 378 248 1082
spec 3611 127 3612
spec 3600 5 3613
= 169 905
imp 3615 89
all 3616
imp 3617 89
imp 3016 3211
imp 3618 3619
all 3620
all 3621
imp 3622 89
all 3623
imp 3624 89
= 5 2164
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 2162 3630
imp 3631 89
imp 3359 3211
imp 769 3633
all 3634
all 3635
imp 3636 89
imp 3632 3637
imp 3638 89
imp 3639 89
all 3640
= 216 248
imp 3642 89
all 3643
imp 3644 89
= 59 258
imp 3646 89
all 3647
imp 3648 89
imp 2978 3649
imp 387 3650
all 3651
= 5 2225
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 2223 3657
imp 3658 89
= 258 2366
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 2364 3664
imp 3665 89
= 112 2366
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 2364 3671
imp 3672 89
imp 3666 3673
imp 2950 3674
all 3675
all 3676
imp 3677 89
imp 3659 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 2978 3683
imp 3652 3684
imp 3645 3685
= 216 258
imp 3687 89
all 3688
imp 3689 89
= 59 263
imp 3691 89
all 3692
imp 3693 89
imp 422 3694
imp 387 3695
all 3696
= 5 2119
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 2117 3702
imp 3703 89
= 263 3009
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3007 3709
imp 3710 89
= 112 3009
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3007 3716
imp 3717 89
imp 3711 3718
imp 599 3719
all 3720
all 3721
imp 3722 89
imp 3704 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3149 3728
imp 3697 3729
imp 3690 3730
all 3731
= 270 607
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 605 3737
imp 3738 89
imp 3739 621
imp 599 3740
all 3741
all 3742
imp 3743 89
imp 595 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 422 3749
imp 588 3750
imp 581 3751
all 3752
all 3753
spec 637 5 1082
spec 3754 112 3755
spec 3732 17 3756
spec 3686 1 3757
mp 463 3758 1082
= 8 263
imp 3760 89
all 3761
imp 3762 89
imp 3763 3649
imp 387 3764
spec 3765 1 1082
mp 387 3766 1082
= 128 258
imp 3768 89
all 3769
imp 3770 89
= 25 248
imp 3772 89
all 3773
imp 3774 89
imp 2974 108
imp 3775 3776
spec 125 1 1082
spec 124 112 3778
spec 3777 248 3779
mp 467 3780 1082
mp 3771 3781 1082
mp 3149 3767 3782
intro 3783
intro 3784
gen 3785
mp 474 3759 3786
= 2997 127
imp 3788 89
all 3789
imp 3790 89
= 25 270
imp 3792 89
all 3793
imp 3794 89
imp 3032 108
imp 3795 3796
spec 124 258 3778
spec 3797 112 3798
imp 2339 2499
= 8 821
imp 3801 89
all 3802
imp 3803 89
imp 2373 3804
all 3805
= 826 361
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 350 3811
imp 3812 89
= 8 826
imp 3814 89
all 3815
imp 3816 89
imp 3813 3817
all 3818
all 3819
spec 642 258 1082
spec 3820 248 3821
spec 3806 17 3822
spec 3800 1 3823
mp 3595 3824 1082
mp 3763 3799 3825
mp 3791 3826 1082
mp 467 3787 3827
= 169 1226
imp 3829 89
all 3830
imp 3831 89
imp 3304 3673
imp 3832 3833
all 3834
all 3835
imp 3836 89
all 3837
imp 3838 89
spec 3837 1 1082
= 5 248
imp 3841 89
= 751 263
imp 3843 89
all 3844
imp 3845 89
* 241 270
s 3847
= 7 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 5
= 258 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
= 127 3854
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3852 3866
imp 3867 89
imp 3861 3868
imp 3846 3869
= 248 3009
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3007 3875
imp 3876 89
imp 3711 3877
imp 3091 3878
all 3879
spec 3880 5 1082
spec 3870 1 3881
mp 769 3882 1082
* 241 826
s 3884
= 7 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 5
= 833 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 3861
imp 3846 3899
* 168 833
s 3901
= 7 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 5
= 1241 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 3711
imp 3091 3916
all 3917
spec 3918 5 1082
spec 3900 1 3919
mp 769 3920 1082
mp 3016 3921 1082
mp 3359 3883 3922
intro 3923
= 25 258
imp 3925 89
all 3926
imp 3927 89
= 17 1
imp 3929 89
imp 3930 3550
imp 121 3931
spec 210 5 1082
spec 3932 248 3933
= 751 6
imp 3935 89
all 3936
imp 3937 89
imp 3938 121
spec 410 5 1082
spec 3939 248 3940
mp 3618 3941 1082
mp 3928 3934 3942
mp 3842 3943 1082
mp 769 3924 3944
mp 3211 1082 3945
intro 3946
* 6 270
s 3948
= 169 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 17
= 127 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
= 1 17
refl 5
law 3964
subst 3963 5 248 1082 3965
* 905 821
s 3967
= 7 3968
imp 3969 89
all 3970
imp 3971 89
* 1 3968
+ 3973 5
= 826 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3972 3979
imp 3980 89
* 1226 270
s 3982
= 7 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 5
= 127 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
= 648 3968
imp 3997 89
all 3998
imp 3999 89
+ 3973 127
= 826 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
* 1226 826
s 4009
= 1280 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 248
= 833 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
= 7 4010
imp 4024 89
all 4025
imp 4026 89
+ 4015 5
= 833 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
= 127 1
imp 4035 4036
imp 4023 4037
* 1460 833
s 4039
= 169 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 17
= 1241 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
= 7 4040
imp 4054 89
all 4055
imp 4056 89
+ 4045 5
= 1241 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4057 4063
imp 4064 89
imp 4065 104
imp 4053 4066
all 4067
* 241 1241
s 4069
= 169 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 17
= 1390 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
= 7 4070
imp 4084 89
all 4085
imp 4086 89
+ 4075 5
= 1390 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4087 4093
imp 4094 89
imp 4095 104
imp 4083 4096
all 4097
all 4098
= 1492 250
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 247 4104
imp 4105 89
= 1492 703
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 702 4111
imp 4112 89
imp 4113 104
imp 4106 4114
all 4115
all 4116
all 4117
spec 716 821 1082
spec 4118 270 4119
spec 4099 248 4120
spec 4068 112 4121
spec 4038 1 4122
mp 4008 4123 1082
mp 3981 4124 1082
subst 3996 112 1 4125 1082
intro 4126
* 6 826
s 4128
= 169 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 17
= 833 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
= 1 258
refl 248
law 4144
subst 4143 248 5 3966 4145
subst 4142 5 248 4146 1082
mp 3981 4127 4147
subst 3962 248 5 3966 4148
mp 3211 1082 4149
intro 4150
mp 3842 3947 4151
intro 4152
dne 4153
intro 4154
intro 4155
gen 4156
gen 4157
mp 3622 3840 4158
intro 4159
intro 4160
mp 3636 1082 1082
intro 4162
intro 4163
mp 3638 1082 4164
intro 4165
dne 4166
mp 3636 4161 4167
intro 4168
mp 3632 1082 1082
intro 4170
intro 4171
mp 3638 1082 4172
intro 4173
dne 4174
mp 3632 4169 4175
intro 4176
mp 3639 4177 1082
mp 3839 1082 4178
intro 4179
gen 4180
mp 3641 3828 4181
intro 4182
dne 4183
mp 3625 1082 4184
intro 4185
gen 4186
mp 3597 3614 4187
intro 4188
dne 4189
mp 3588 1082 4190
intro 4191
gen 4192
mp 3485 3577 4193
intro 4194
dne 4195
intro 4196
= 25 168
imp 4198 89
all 4199
imp 4200 89
imp 186 108
imp 4201 4202
spec 124 193 3778
spec 4203 17 4204
spec 102 1 1082
mp 102 4205 4206
mp 526 4207 1082
mp 422 4197 4208
intro 4209
intro 4210
gen 4211
mp 3509 3576 4212
mp 3488 3496 4213
intro 4214
intro 4215
intro 4216
gen 4217
gen 4218
gen 4219
gen 4220
mp 750 3475 4221
intro 4222
+ 558 5
= 4224 248
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 702 4229
imp 4230 89
+ 558 17
= 4232 248
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 247 4237
imp 4238 89
* 2158 1
+ 4240 112
= 4241 258
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 2282 4246
imp 4247 89
+ 4240 5
= 4249 258
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 2343 4254
imp 4255 89
imp 4256 3929
imp 4248 4257
* 2219 1
+ 4259 17
= 4260 263
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 2223 4265
imp 4266 89
= 7 2219
imp 4268 89
all 4269
imp 4270 89
+ 4259 5
= 4272 263
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
imp 4279 104
imp 4267 4280
all 4281
= 673 270
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 672 4287
imp 4288 89
= 332 270
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 330 4294
imp 4295 89
imp 4296 104
imp 4289 4297
all 4298
all 4299
spec 692 127 1082
spec 4300 345 4301
spec 4282 5 4302
spec 4258 1 4303
imp 2351 4256
* 601 1
+ 4306 5
= 4307 263
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 605 4312
imp 4313 89
imp 614 4314
all 4315
= 352 270
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 350 4321
imp 4322 89
imp 1202 4323
all 4324
all 4325
spec 697 127 1082
spec 4326 112 4327
spec 4316 17 4328
spec 4305 5 4329
mp 257 4330 1082
mp 4239 4304 4331
spec 4305 1 4329
mp 710 4333 1082
mp 4231 4332 4334
intro 4335
intro 4336
gen 4337
gen 4338
gen 4339
gen 4340
gen 4341
mp 717 4223 4342
intro 4343
mp 350 1082 1082
intro 4345
intro 4346
mp 367 1082 4347
intro 4348
dne 4349
mp 350 1082 4350
mp 365 1082 1082
intro 4352
intro 4353
mp 367 1082 4354
intro 4355
dne 4356
spec 4234 1 1082
* 243 5
+ 4359 17
= 4360 1
= 1 248
refl 127
law 4363
subst 4362 127 361 1082 4364
= 4360 42
= 558 249
spec 66 346 1082
spec 4367 1 4368
refl 352
law 4370
subst 4366 351 360 4369 4371
subst 4361 361 127 4365 4372
mp 353 4358 4373
intro 4374
mp 4236 1082 4375
intro 4376
gen 4377
mp 364 4357 4378
intro 4379
dne 4380
mp 356 4351 4381
intro 4382
intro 4383
gen 4384
gen 4385
gen 4386
gen 4387
mp 698 4344 4388
intro 4389
imp 659 89
all 4391
= 112 17
+ 654 17
= 655 4394
+ 1 127
= 4396 3265
= 127 112
imp 4397 4398
+ 1 248
= 4400 13
= 248 5
imp 4401 4402
all 4403
spec 46 112 1082
spec 4404 17 4405
spec 4399 654 4406
* 649 17
+ 4408 127
= 4409 1
= 258 1
* 649 1
+ 4412 112
+ 4408 112
= 4413 4414
imp 422 3929
imp 121 4416
spec 214 5 1082
spec 4417 1 4418
= 751 649
imp 4420 89
all 4421
imp 4422 89
= 648 905
imp 4424 89
all 4425
imp 4426 89
+ 802 112
= 4428 258
+ 4412 127
= 4430 258
imp 4431 204
imp 4429 4432
imp 4427 4433
= 1280 1226
imp 4435 89
all 4436
imp 4437 89
+ 1281 127
= 4439 263
* 905 1
+ 4441 248
= 4442 263
imp 4443 204
imp 4440 4444
imp 4438 4445
all 4446
= 2693 1460
imp 4448 89
all 4449
imp 4450 89
+ 1361 248
= 4452 270
* 1226 1
+ 4454 17
= 4455 270
imp 4456 204
imp 4453 4457
imp 4451 4458
all 4459
all 4460
= 648 1759
imp 4462 89
all 4463
imp 4464 89
* 1460 5
+ 4466 112
= 4467 821
* 1460 1
+ 4469 17
= 4470 821
imp 4471 204
imp 4468 4472
imp 4465 4473
all 4474
all 4475
all 4476
= 655 826
= 658 826
imp 4479 204
imp 4478 4480
imp 653 4481
all 4482
all 4483
all 4484
all 4485
spec 667 248 1082
spec 4486 127 4487
spec 4477 17 4488
spec 4461 112 4489
spec 4447 1 4490
spec 4434 5 4491
mp 4423 4492 1082
mp 659 4493 1082
mp 656 4494 1082
mp 108 4419 4495
= 1280 905
imp 4497 89
all 4498
imp 4499 89
= 4409 258
= 4413 258
imp 4502 422
imp 4501 4503
imp 4500 4504
= 2693 1226
imp 4506 89
all 4507
imp 4508 89
+ 1281 248
= 4510 263
+ 4441 127
= 4512 263
imp 4513 204
imp 4511 4514
imp 4509 4515
all 4516
= 2677 1460
imp 4518 89
all 4519
imp 4520 89
+ 1361 258
= 4522 270
imp 4523 4457
imp 4521 4524
all 4525
all 4526
spec 4477 112 4488
spec 4527 17 4528
spec 4517 5 4529
spec 4505 1 4530
mp 653 4531 1082
mp 656 4532 1082
mp 659 4533 1082
mp 204 4496 4534
subst 3963 5 1 4535 3965
subst 2550 1 5 4536 2552
refl 4394
law 4538
subst 4415 5 1 4537 4539
= 1 4428
refl 658
law 4542
subst 4541 658 248 1082 4543
subst 4411 658 4394 4540 4544
subst 4410 248 4394 4545 1082
mp 4395 4407 4546
mp 4393 1082 4547
intro 4548
gen 4549
mp 4392 1082 4550
intro 4551
dne 4552
mp 37 1082 4553
intro 4554
gen 4555
mp 676 1082 4556
intro 4557
dne 4558
intro 4559
mp 684 1082 1082
intro 4561
intro 4562
mp 686 1082 4563
intro 4564
dne 4565
mp 684 4560 4566
intro 4567
mp 330 1082 1082
intro 4569
intro 4570
mp 686 1082 4571
intro 4572
dne 4573
mp 330 4568 4574
intro 4575
mp 687 4576 1082
intro 4577
mp 677 1082 1082
intro 4579
intro 4580
mp 679 1082 4581
intro 4582
dne 4583
mp 677 4578 4584
intro 4585
mp 672 1082 1082
intro 4587
intro 4588
mp 679 1082 4589
intro 4590
dne 4591
mp 672 4586 4592
intro 4593
mp 680 4594 1082
intro 4595
intro 4596
gen 4597
gen 4598
gen 4599
gen 4600
mp 693 4390 4601
intro 4602
s 4409
+ 4604 1
= 4605 4409
imp 4606 89
all 4607
imp 4608 89
spec 181 655 1082
+ 4428 1
= 4611 4409
imp 4612 89
all 4613
imp 4614 89
= 4605 4428
imp 4616 89
all 4617
imp 4618 89
* 905 112
+ 4620 248
s 4621
+ 4622 1
* 905 17
+ 4624 127
= 4623 4625
imp 4626 89
all 4627
imp 4628 89
+ 4625 1
= 4630 5
imp 4631 89
all 4632
imp 4633 89
= 4623 5
imp 4635 89
all 4636
imp 4637 89
imp 4634 4638
imp 4629 4639
* 1226 127
+ 4641 258
s 4642
+ 4643 1
= 4644 17
imp 4645 89
all 4646
imp 4647 89
= 4644 5
imp 4649 89
all 4650
imp 4651 89
imp 108 4652
imp 4648 4653
all 4654
s 655
spec 125 4656 1082
spec 4655 658 4657
spec 4640 655 4658
+ 4408 649
+ 4660 1
= 4661 4428
imp 4662 89
all 4663
imp 4664 89
= 4605 4660
imp 4666 89
all 4667
imp 4668 89
+ 4620 905
= 4623 4670
imp 4671 89
all 4672
imp 4673 89
+ 4670 1
= 4675 5
imp 4676 89
all 4677
imp 4678 89
imp 4679 4638
imp 4674 4680
+ 654 647
spec 4655 4682 4657
spec 4681 658 4683
+ 4408 647
+ 4685 1
= 4686 4660
imp 4687 89
all 4688
imp 4689 89
= 4605 4685
imp 4691 89
all 4692
imp 4693 89
+ 4620 649
= 4623 4695
imp 4696 89
all 4697
imp 4698 89
+ 4695 1
= 4700 5
imp 4701 89
all 4702
imp 4703 89
imp 4704 4638
imp 4699 4705
+ 654 241
spec 4655 4707 4657
spec 4706 4682 4708
= 4656 4707
= 4604 1
imp 4711 4638
spec 110 4656 1082
spec 4712 4707 4713
= 1 4685
addS 654 112
law 4716
refl 4707
law 4718
subst 4715 4707 4656 4717 4719
mp 4710 4714 4720
mp 4694 4709 4721
+ 4408 1
= 4723 4408
imp 4724 89
all 4725
imp 4726 89
+ 4620 1
= 4728 4620
imp 4729 89
all 4730
imp 4731 89
= 1280 5
imp 4733 89
all 4734
imp 4735 89
+ 4620 5
= 4700 4737
imp 4738 89
all 4739
imp 4740 89
imp 4736 4741
imp 4732 4742
+ 4641 1
= 4744 4641
imp 4745 89
all 4746
imp 4747 89
+ 4641 17
+ 4749 1
+ 4641 5
= 4750 4751
imp 4752 89
all 4753
imp 4754 89
imp 108 4755
imp 4748 4756
all 4757
* 1460 248
+ 4759 1
= 4760 112
imp 4761 89
all 4762
imp 4763 89
+ 4759 17
+ 4765 1
= 4766 135
imp 4767 89
all 4768
imp 4769 89
imp 108 4770
imp 4764 4771
all 4772
all 4773
spec 144 654 1082
spec 4774 654 4775
spec 4758 241 4776
spec 4743 647 4777
spec 92 654 1082
mp 4727 4778 4779
mp 653 4780 1082
mp 4690 4722 4781
mp 4669 4684 4782
+ 802 1
= 4784 4428
imp 4785 89
all 4786
imp 4787 89
= 4661 802
imp 4789 89
all 4790
imp 4791 89
= 4675 4624
imp 4793 89
all 4794
imp 4795 89
+ 4624 1
= 4797 5
imp 4798 89
all 4799
imp 4800 89
imp 4801 4679
imp 4796 4802
+ 4641 1226
+ 4804 1
= 4805 17
imp 4806 89
all 4807
imp 4808 89
= 4805 5
imp 4810 89
all 4811
imp 4812 89
imp 108 4813
imp 4809 4814
all 4815
spec 125 4682 1082
spec 4816 657 4817
spec 4803 658 4818
* 649 168
+ 4820 1
= 4821 802
imp 4822 89
all 4823
imp 4824 89
= 4661 4820
imp 4826 89
all 4827
imp 4828 89
* 905 241
= 4675 4830
imp 4831 89
all 4832
imp 4833 89
+ 4830 1
= 4835 5
imp 4836 89
all 4837
imp 4838 89
imp 4839 4679
imp 4834 4840
* 647 6
spec 4816 4842 4817
spec 4841 657 4843
= 4682 4842
= 4660 1
imp 4846 4679
spec 110 4682 1082
spec 4847 4842 4848
= 1 4820
mulS 647 5
law 4851
refl 4842
law 4853
subst 4850 4842 4682 4852 4854
mp 4845 4849 4855
mp 4829 4844 4856
= 1280 649
imp 4858 89
all 4859
imp 4860 89
= 2693 905
imp 4862 89
all 4863
imp 4864 89
= 4835 1281
imp 4866 89
all 4867
imp 4868 89
imp 3550 4869
imp 4865 4870
= 2677 1226
imp 4872 89
all 4873
imp 4874 89
* 1226 17
+ 4876 1
= 4877 1361
imp 4878 89
all 4879
imp 4880 89
imp 108 4881
imp 4875 4882
all 4883
= 2554 112
imp 4885 89
all 4886
imp 4887 89
+ 2678 1
= 4889 148
imp 4890 89
all 4891
imp 4892 89
imp 108 4893
imp 4888 4894
all 4895
all 4896
spec 157 647 1082
spec 4897 647 4898
spec 4884 6 4899
spec 4871 1 4900
spec 92 647 1082
mp 4861 4901 4902
mp 186 4903 1082
mp 4825 4857 4904
mp 4792 4819 4905
= 658 658
spec 4786 17 1082
mp 4907 4908 4543
intro 4909
mp 4788 4906 4910
mp 4665 4783 4911
mp 4619 4659 4912
= 658 655
= 4428 1
imp 4915 4634
spec 110 658 1082
spec 4916 655 4917
= 1 4409
refl 655
law 4920
subst 4919 655 248 1082 4921
subst 4915 248 655 4922 1082
mp 4914 4918 4923
mp 4615 4913 4924
mp 4609 4610 4925
intro 4926
imp 204 89
spec 645 1 1082
spec 644 5 4929
mp 4928 4930 1082
mp 186 4927 4931
intro 4932
dne 4933
intro 4934
intro 4935
intro 4936
gen 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
mp 668 4603 4943
intro 4944
imp 2550 89
spec 209 5 2500
imp 430 422
spec 206 5 1082
spec 4948 1 4949
mp 200 4950 1082
mp 204 4947 4951
imp 3929 121
spec 110 5 1082
spec 4953 1 4954
subst 2550 1 5 1082 2552
mp 104 4955 4956
mp 108 1082 4957
intro 4958
mp 4946 4952 4959
intro 4960
gen 4961
gen 4962
mp 646 4945 4963
intro 4964
+ 5 360
= 4966 127
spec 3773 360 1082
* 5 243
+ 17 4969
= 4970 1
= 25 42
spec 15 5 1082
spec 4972 360 4973
subst 4971 361 127 4365 4974
mp 4967 4968 4975
intro 4976
mp 3775 1082 4977
intro 4978
gen 4979
mp 364 4357 4980
intro 4981
dne 4982
intro 4983
gen 4984
gen 4985
gen 4986
gen 4987
mp 643 4965 4988
intro 4989
= 7 127
imp 4991 89
all 4992
imp 4993 89
* 6 248
s 4995
* 4996 1
* 2158 17
s 4998
= 4997 4999
imp 5000 89
all 5001
imp 5002 89
imp 4994 5003
all 5004
imp 5005 89
all 5006
imp 204 471
imp 387 5008
all 5009
* 6 258
s 5011
* 5012 1
* 2068 17
s 5014
= 5013 5015
imp 5016 89
all 5017
imp 5018 89
imp 526 5019
all 5020
imp 5021 89
all 5022
imp 5023 89
imp 5010 5024
imp 463 5025
spec 543 17 1082
spec 5026 5 5027
mp 581 5028 1082
mp 588 5029 1082
= 5 2283
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 2282 5035
imp 5036 89
imp 784 3211
imp 769 5038
all 5039
all 5040
imp 5041 89
imp 5037 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
s 4359
* 242 248
+ 5049 17
* 5048 5050
+ 248 5051
= 5052 250
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 247 5057
imp 5058 89
* 2219 112
s 5060
* 2218 263
+ 5062 127
* 5061 5063
+ 263 5064
= 5065 607
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 605 5070
imp 5071 89
imp 614 5072
imp 599 5073
all 5074
all 5075
imp 5076 89
imp 5059 5077
imp 5078 89
s 351
* 345 127
+ 5081 5
* 5080 5082
+ 127 5083
spec 5045 5084 1082
= 25 242
imp 5086 89
all 5087
imp 5088 89
imp 121 3938
spec 175 5 1082
spec 5090 345 5091
= 128 242
imp 5093 89
all 5094
imp 5095 89
= 25 127
imp 5097 89
all 5098
imp 5099 89
= 113 248
imp 5101 89
all 5102
imp 5103 89
imp 2974 121
imp 5104 5105
= 128 17
imp 5107 89
all 5108
imp 5109 89
imp 108 721
imp 5110 5111
all 5112
spec 125 5 1082
spec 5113 112 5114
spec 5106 345 5115
mp 5100 5116 1082
+ 2026 1
= 5118 242
imp 5119 89
all 5120
imp 5121 89
= 128 2026
imp 5123 89
all 5124
imp 5125 89
* 51 248
= 2970 5127
imp 5128 89
all 5129
imp 5130 89
+ 5127 1
= 5132 5
imp 5133 89
all 5134
imp 5135 89
imp 5136 2974
imp 5131 5137
= 2982 17
imp 5139 89
all 5140
imp 5141 89
imp 108 2986
imp 5142 5143
all 5144
spec 125 112 1082
spec 5145 2003 5146
spec 5138 345 5147
= 112 2003
imp 4036 2974
spec 110 112 1082
spec 5150 2003 5151
= 1 2026
spec 56 112 1082
refl 2003
law 5155
subst 5153 2003 112 5154 5156
mp 5149 5152 5157
mp 5126 5148 5158
= 128 127
imp 5160 89
all 5161
imp 5162 89
= 216 241
imp 5164 89
all 5165
imp 5166 89
= 216 647
imp 5168 89
all 5169
imp 5170 89
= 5132 654
imp 5172 89
all 5173
imp 5174 89
imp 2974 5175
imp 5171 5176
= 216 649
imp 5178 89
all 5179
imp 5180 89
+ 2041 1
= 5182 802
imp 5183 89
all 5184
imp 5185 89
imp 108 5186
imp 5181 5187
all 5188
= 5182 148
imp 5190 89
all 5191
imp 5192 89
imp 108 5193
imp 581 5194
all 5195
all 5196
spec 157 51 1082
spec 5197 168 5198
spec 5189 112 5199
spec 5177 112 5200
spec 220 17 1082
mp 5167 5201 5202
spec 92 112 1082
mp 5163 5203 5204
mp 5122 5159 5205
mp 5096 5117 5206
mp 5089 5092 5207
mp 247 1082 5208
* 1 5082
+ 5210 127
* 5211 346
+ 5212 5
= 5084 5213
spec 5054 5211 1082
s 558
* 5216 5050
+ 248 5217
* 1 5050
+ 5219 248
* 5220 243
+ 5221 17
= 5218 5222
s 4240
* 2157 258
+ 5225 5
* 5224 5226
+ 258 5227
* 1 5226
+ 5229 258
* 5230 2158
+ 5231 5
= 5228 5232
all 5233
s 4259
* 2218 17
+ 5236 5
* 5235 5237
+ 17 5238
* 1 5237
+ 5240 17
* 5241 2219
+ 5242 5
= 5239 5243
all 5244
all 5245
spec 556 345 1082
spec 5246 127 5247
spec 5234 5 5248
spec 5223 1 5249
mp 5214 5215 5250
intro 5251
mp 5056 5209 5252
intro 5253
mp 5059 1082 5254
= 4306 5064
imp 5256 89
all 5257
imp 5258 89
* 2113 1
= 5260 5
imp 5261 89
all 5262
imp 5263 89
= 2589 2119
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 2117 5269
imp 5270 89
imp 5264 5271
imp 2126 5272
+ 5225 112
* 4999 5274
* 647 270
s 5276
= 169 5277
imp 5278 89
all 5279
imp 5280 89
* 1 5277
+ 5282 17
= 821 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
* 5277 1
= 5291 5
imp 5292 89
all 5293
imp 5294 89
+ 821 5
= 5296 5283
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5281 5301
imp 5302 89
imp 5295 5303
imp 5290 5304
all 5305
= 169 3367
imp 5307 89
all 5308
imp 5309 89
+ 3372 17
= 826 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
* 3367 1
= 5319 5
imp 5320 89
all 5321
imp 5322 89
+ 826 5
= 5324 5311
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5310 5329
imp 5330 89
imp 5323 5331
imp 5318 5332
all 5333
all 5334
= 833 250
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 247 5340
imp 5341 89
+ 833 5
= 5343 250
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 247 5348
imp 5349 89
imp 562 5350
imp 5342 5351
all 5352
all 5353
all 5354
spec 576 258 1082
spec 5355 248 5356
spec 5335 5 5357
spec 5306 1 5358
spec 5273 5275 5359
mp 614 5360 1082
= 4306 5061
imp 5362 89
all 5363
imp 5364 89
* 905 263
s 5366
* 5367 127
s 5368
= 5260 5369
imp 5370 89
all 5371
imp 5372 89
* 5369 5
= 5260 5374
imp 5375 89
all 5376
imp 5377 89
imp 5373 5378
= 5291 17
imp 5380 89
all 5381
imp 5382 89
= 5291 69
imp 5384 89
all 5385
imp 5386 89
imp 5383 5387
all 5388
spec 407 4996 1082
spec 5389 4999 5390
spec 5379 5274 5391
* 6 263
s 5393
* 5394 1
= 5395 5369
imp 5396 89
all 5397
imp 5398 89
imp 820 5399
spec 5400 5 1082
mp 599 5401 1082
mp 5365 5392 5402
mp 5259 5361 5403
intro 5404
intro 5405
gen 5406
gen 5407
mp 5076 5255 5408
intro 5409
mp 5079 5085 5410
intro 5411
mp 5047 1082 5412
intro 5413
gen 5414
mp 5007 5030 5415
intro 5416
dne 5417
intro 5418
intro 5419
intro 5420
gen 5421
gen 5422
gen 5423
gen 5424
mp 638 4990 5425
intro 5426
mp 247 1082 1082
intro 5428
intro 5429
mp 256 1082 5430
intro 5431
dne 5432
mp 247 1082 5433
mp 254 1082 1082
intro 5435
intro 5436
mp 256 1082 5437
intro 5438
dne 5439
+ 258 17
= 5441 2283
imp 5442 89
all 5443
imp 5444 89
= 4240 17
imp 5446 89
all 5447
+ 2224 127
= 1034 5449
imp 5450 89
all 5451
imp 5452 89
* 8 2158
+ 5454 112
= 5441 5455
spec 5451 8 1082
* 18 2219
+ 5458 127
= 3265 5459
* 5 2158
+ 5461 112
refl 258
law 5463
subst 2065 258 5462 1082 5464
* 17 2219
+ 5466 127
+ 5467 1
= 5468 5459
= 1 112
* 2219 5
= 1 5471
refl 4240
law 5473
subst 5472 4240 17 1082 5474
refl 17
law 5476
subst 5470 17 4240 5475 5477
+ 5467 5471
= 5479 1
* 127 248
* 1 5481
* 1 248
* 5 5481
* 5 248
+ 5485 112
+ 5484 5486
+ 5 5487
+ 5483 5488
+ 5482 5489
+ 1 5490
= 1 5459
= 5459 1
+ 5484 5485
+ 5 5494
+ 5483 5495
+ 5482 5496
+ 1 5497
+ 5498 112
* 248 258
* 5 5500
* 5 258
* 17 5500
* 17 258
+ 5503 5504
+ 17 5505
+ 5502 5506
+ 5501 5507
+ 5 5508
+ 5509 127
= 5510 1
+ 5497 112
+ 1 5512
+ 5508 127
+ 5 5514
= 5515 8
= 5514 1
+ 5496 112
+ 5482 5518
+ 5507 127
+ 5501 5520
+ 5501 1
= 5521 5522
= 5520 1
+ 5495 112
+ 5483 5525
+ 5506 127
+ 5502 5527
+ 5502 1
= 5528 5529
= 5527 1
+ 5494 112
+ 5 5532
+ 5505 127
+ 17 5534
= 5535 25
+ 5505 1
+ 5504 1
+ 5503 5538
= 5537 5539
* 258 263
* 112 5541
+ 5542 5
+ 5543 1
+ 5542 8
= 5544 5545
all 5546
spec 23 5484 1082
spec 5547 5485 5548
spec 5540 112 5549
refl 5533
law 5551
subst 5536 5532 5487 5550 5552
+ 5506 1
+ 17 5537
= 5554 5555
+ 112 8
= 159 5557
all 5558
spec 23 5 1082
spec 5559 5494 5560
spec 5556 112 5561
subst 5531 5533 5488 5553 5562
refl 5526
law 5564
subst 5530 5525 5488 5563 5565
+ 5507 1
+ 5502 5554
= 5567 5568
* 17 263
+ 5570 5
+ 5571 1
+ 5570 8
= 5572 5573
all 5574
spec 23 5483 1082
spec 5575 5495 5576
spec 5569 112 5577
subst 5524 5526 5489 5566 5578
refl 5519
law 5580
subst 5523 5518 5489 5579 5581
+ 5508 1
+ 5501 5567
= 5583 5584
* 17 5541
+ 5586 5
+ 5587 1
+ 5586 8
= 5588 5589
all 5590
spec 23 5482 1082
spec 5591 5496 5592
spec 5585 112 5593
subst 5517 5519 5490 5582 5594
refl 5513
law 5596
subst 5516 5512 5490 5595 5597
+ 5509 1
+ 5 5583
= 5599 5600
spec 23 1 1082
spec 22 5497 5602
spec 5601 112 5603
subst 5511 5513 5491 5598 5604
= 5459 4396
= 5458 1
+ 5481 248
+ 51 5608
* 13 5609
+ 5 17
+ 5500 258
+ 51 5612
* 5611 5613
= 5614 1
+ 5482 5483
+ 1 5616
+ 5617 5495
+ 5501 5502
+ 5 5619
+ 5620 5506
= 5621 1
+ 5616 5495
+ 1 5623
+ 5619 5506
+ 5 5625
= 5626 8
+ 5619 1
+ 5501 5529
= 5628 5629
spec 5591 5483 5592
spec 5630 5495 5631
refl 5624
law 5633
subst 5627 5623 5497 5632 5634
+ 5620 1
+ 5 5628
= 5636 5637
spec 22 5616 5602
spec 5638 5495 5639
subst 5622 5624 5498 5635 5640
* 1 5609
* 5 5609
+ 5642 5643
* 5 5613
* 17 5613
+ 5645 5646
= 5647 1
+ 5617 5643
+ 5620 5646
= 5650 5636
= 5646 1
* 5 51
* 5 5608
+ 5653 5654
* 17 51
* 17 5612
+ 5656 5657
= 5658 1
+ 5 5654
+ 17 5657
= 5661 25
+ 5500 1
* 17 5663
+ 5503 70
= 5664 5665
* 112 8
+ 148 396
= 5667 5668
all 5669
spec 74 5 1082
spec 5670 5481 5671
spec 5666 248 5672
refl 5660
law 5674
subst 5662 5654 5494 5673 5675
+ 1 5657
= 5658 5677
spec 53 5 1082
refl 5655
law 5680
subst 5678 5653 5 5679 5681
subst 5659 5660 5495 5676 5682
* 17 216
+ 5656 70
= 5684 5685
spec 5670 51 5671
spec 5686 5608 5687
subst 5652 5655 5495 5683 5688
refl 5649
law 5690
subst 5651 5643 5495 5689 5691
+ 1 5646
= 5647 5693
= 5645 1
* 1 5608
+ 52 5696
* 5 5612
+ 5653 5698
= 5699 1
+ 1 5696
+ 5 5698
= 5702 8
* 5 5663
+ 5501 59
= 5704 5705
spec 74 1 1082
spec 73 5481 5707
spec 5706 248 5708
refl 5701
law 5710
subst 5703 5696 5616 5709 5711
+ 1 5698
= 5699 5713
spec 53 1 1082
refl 5697
law 5716
subst 5714 52 1 5715 5717
subst 5700 5701 5617 5712 5718
* 5 216
+ 5653 59
= 5720 5721
spec 73 51 5707
spec 5722 5608 5723
subst 5695 5697 5617 5719 5724
refl 5644
law 5726
subst 5694 5642 5617 5725 5727
subst 5648 5649 5618 5692 5728
* 5611 1
+ 59 70
= 5730 5731
spec 80 1 1082
spec 79 5 5733
spec 5732 5609 5734
subst 5615 5644 5618 5729 5735
subst 5615 5618 5498 5641 5736
* 13 2158
* 5611 2219
= 5739 5730
= 2219 1
+ 5608 51
+ 5612 51
= 5743 1
+ 51 248
+ 5481 5745
+ 5500 216
+ 51 5663
= 5747 5748
+ 5541 8
+ 5541 1
+ 5 5751
= 5750 5752
all 5753
spec 34 5481 1082
spec 5754 51 5755
spec 5749 248 5756
+ 248 51
+ 5481 5758
+ 258 51
+ 5500 5760
= 5761 5663
+ 1 258
= 2982 5763
spec 15 248 1082
spec 5764 51 5765
refl 5759
law 5767
subst 5762 5758 5745 5766 5768
+ 5612 1
+ 5500 2982
= 5770 5771
+ 5541 5
+ 5773 1
= 5774 5750
all 5775
spec 23 5481 1082
spec 5776 248 5777
spec 5772 51 5778
subst 5744 5759 5746 5769 5779
subst 5744 5746 5609 5757 5780
s 5608
= 1 5743
+ 5608 0
s 5784
+ 5612 0
s 5786
= 5787 193
add0 5608
law 5789
refl 5785
law 5791
subst 5788 5784 5608 5790 5792
addS 5608 0
law 5794
subst 5744 5785 5782 5793 5795
refl 5742
law 5797
subst 5783 5742 5782 5796 5798
= 2219 193
= 2218 1
+ 51 127
* 5802 248
* 5745 258
= 5804 1
+ 248 5481
spec 5764 5481 5765
+ 5127 5481
* 51 258
+ 5809 5500
+ 1 5500
= 5810 5811
spec 56 248 1082
refl 5808
law 5814
subst 5812 5127 248 5813 5815
* 5745 1
* 248 1
+ 55 5818
= 5817 5819
+ 51 5
* 5821 1
+ 55 59
= 5822 5823
all 5824
spec 80 51 1082
spec 5825 127 5826
spec 5820 248 5827
subst 5805 5808 5806 5816 5828
subst 5805 5806 5608 5807 5829
* 1 258
= 2218 5831
= 649 1
+ 127 51
= 2970 4400
spec 15 127 1082
spec 5835 51 5836
= 1 5758
= 5758 1
+ 127 0
s 5840
+ 248 0
s 5842
= 5843 193
add0 127
law 5845
refl 5841
law 5847
subst 5844 5840 127 5846 5848
addS 127 0
law 5850
subst 5839 5841 647 5849 5851
refl 5834
law 5853
subst 5838 5834 647 5852 5854
subst 5833 5834 5802 5837 5855
refl 2157
law 5857
subst 5832 647 5802 5856 5858
subst 5801 5803 5608 5830 5859
refl 2158
law 5861
subst 5800 2157 5608 5860 5862
subst 5741 5782 5742 5799 5863
subst 5741 5742 5609 5781 5864
refl 5738
law 5866
subst 5740 2158 5609 5865 5867
= 5458 2224
spec 4972 1 4973
refl 5454
law 5871
subst 5869 8 13 5870 5872
subst 5607 5738 5610 5868 5873
subst 5607 5610 5498 5737 5874
refl 5455
law 5876
subst 5606 5454 5498 5875 5877
subst 5493 5499 5491 5605 5878
subst 5492 5455 5491 5879 5877
+ 5488 5617
+ 5504 127
+ 5503 5882
+ 17 5883
+ 5884 5620
= 5885 1
+ 5483 5487
+ 5482 5887
+ 1 5888
+ 5 5889
+ 5502 5883
+ 5501 5891
+ 5 5892
+ 17 5893
= 5894 1
+ 5 5888
+ 1 5896
+ 17 5892
+ 5 5898
= 5899 8
= 5898 1
+ 5 5887
+ 5482 5902
+ 17 5891
+ 5501 5904
= 5905 5522
+ 17 5529
+ 5502 25
= 5907 5908
+ 5 113
= 5557 5910
all 5911
spec 34 5 1082
spec 5912 5483 5913
spec 5909 5487 5914
refl 5903
law 5916
subst 5906 5902 5489 5915 5917
+ 17 5522
+ 5501 25
= 5919 5920
spec 5912 5482 5913
spec 5921 5887 5922
subst 5901 5903 5490 5918 5923
refl 5897
law 5925
subst 5900 5896 5490 5924 5926
spec 5912 1 5913
spec 32 5888 5928
subst 5895 5897 5491 5927 5929
+ 5487 5617
+ 5 5931
+ 5883 5620
+ 17 5933
= 5934 25
= 5933 1
+ 5483 5486
+ 5482 5937
+ 1 5938
+ 5484 5939
+ 5502 5882
+ 5501 5941
+ 5 5942
+ 5503 5943
= 5944 1
+ 5484 5938
+ 1 5946
+ 5503 5942
+ 5 5948
= 5949 8
= 5948 1
+ 5484 5937
+ 5482 5952
+ 5503 5941
+ 5501 5954
= 5955 5522
+ 5503 5529
+ 5503 1
+ 5502 5958
= 5957 5959
+ 5542 1
+ 5 5961
= 5545 5962
all 5963
spec 34 5484 1082
spec 5964 5483 5965
spec 5960 5486 5966
refl 5953
law 5968
subst 5956 5952 5887 5967 5969
+ 5503 5522
+ 5501 5958
= 5971 5972
spec 5964 5482 5965
spec 5973 5937 5974
subst 5951 5953 5888 5970 5975
refl 5947
law 5977
subst 5950 5946 5888 5976 5978
+ 5503 8
+ 5 5958
= 5980 5981
spec 5964 1 5965
spec 5982 5938 5983
subst 5945 5947 5889 5979 5984
+ 5486 5617
+ 5484 5986
+ 5882 5620
+ 5503 5988
= 5989 5958
= 5988 1
+ 5483 112
+ 5482 5992
+ 1 5993
+ 5485 5994
+ 5502 127
+ 5501 5996
+ 5 5997
+ 5504 5998
= 5999 1
+ 5485 5993
+ 1 6001
+ 5504 5997
+ 5 6003
= 6004 8
= 6003 1
+ 5485 5992
+ 5482 6007
+ 5504 5996
+ 5501 6009
= 6010 5522
+ 5504 5529
+ 5502 5538
= 6012 6013
* 112 263
+ 6015 8
+ 6015 1
+ 5 6017
= 6016 6018
all 6019
spec 34 5485 1082
spec 6020 5483 6021
spec 6014 112 6022
refl 6008
law 6024
subst 6011 6007 5937 6023 6025
+ 5504 5522
+ 5501 5538
= 6027 6028
spec 6020 5482 6021
spec 6029 5992 6030
subst 6006 6008 5938 6026 6031
refl 6002
law 6033
subst 6005 6001 5938 6032 6034
+ 5504 8
+ 5 5538
= 6036 6037
spec 6020 1 6021
spec 6038 5993 6039
subst 6000 6002 5939 6035 6040
+ 112 5617
+ 5485 6042
+ 127 5620
+ 5504 6044
= 6045 5538
= 6044 1
+ 112 5616
+ 1 6048
+ 127 5619
+ 5 6050
= 6051 8
= 6050 1
+ 112 5483
+ 5482 6054
+ 127 5502
+ 5501 6056
= 6057 5522
= 128 4396
spec 15 112 1082
spec 6059 5483 6060
refl 6055
law 6062
subst 6058 6054 5992 6061 6063
+ 127 5522
+ 5501 128
= 6065 6066
+ 248 8
+ 5 2970
= 6068 6069
all 6070
spec 34 112 1082
spec 6071 5482 6072
spec 6067 5483 6073
subst 6053 6055 5993 6064 6074
refl 6049
law 6076
subst 6052 6048 5993 6075 6077
+ 127 8
+ 5 128
= 6079 6080
spec 6071 1 6072
spec 6081 5616 6082
subst 6047 6049 5994 6078 6083
refl 6043
law 6085
subst 6046 6042 5994 6084 6086
+ 5882 1
+ 5504 128
= 6088 6089
+ 6015 5
+ 6091 1
= 6092 6016
all 6093
spec 23 5485 1082
spec 6094 112 6095
spec 6090 5617 6096
subst 5991 6043 5995 6087 6097
subst 5991 5995 5939 6041 6098
refl 5987
law 6100
subst 5990 5986 5939 6099 6101
+ 5883 1
+ 5503 6088
= 6103 6104
spec 5547 5486 5548
spec 6105 5617 6106
subst 5936 5987 5940 6102 6107
subst 5936 5940 5889 5985 6108
refl 5932
law 6110
subst 5935 5931 5889 6109 6111
+ 5884 1
+ 17 6103
= 6113 6114
spec 5559 5487 5560
spec 6115 5617 6116
subst 5886 5932 5890 6112 6117
subst 5886 5890 5491 5930 6118
+ 5488 4240
+ 5884 5471
= 6121 6113
= 5471 1
* 5609 1
* 5613 5
= 6125 1
* 5608 1
+ 55 6127
* 5612 5
+ 222 6129
= 6130 1
+ 1 6127
+ 5 6129
= 6133 8
= 6129 1
* 5481 1
+ 6136 5818
* 5500 5
* 258 5
+ 6138 6139
= 6140 1
+ 5482 5818
+ 5501 6139
= 6143 5522
* 258 1
= 6145 5831
spec 66 248 1082
spec 6146 1 6147
refl 6142
law 6149
subst 6144 5818 5483 6148 6150
+ 1 6139
= 6140 6152
= 6138 1
* 127 5483
* 248 5502
= 6156 1
* 1 127
* 6158 248
* 5485 1
* 5 5818
= 6160 6161
spec 86 1 1082
spec 85 127 6163
spec 6162 248 6164
* 127 1
* 6166 248
* 248 5
* 6168 258
= 6169 5831
= 5818 5483
spec 66 127 1082
spec 6171 1 6172
refl 6167
law 6174
subst 6170 6166 6158 6173 6175
= 1 6169
* 6168 1
* 248 59
= 6178 6179
* 6139 1
* 258 59
= 6181 6182
all 6183
spec 86 127 1082
spec 6184 1 6185
spec 6180 248 6186
subst 6177 6167 6155 6187 6175
subst 6157 6167 6159 6176 6188
subst 6157 6159 5482 6165 6189
* 127 5818
* 248 6139
= 6192 5818
refl 6191
law 6194
subst 6193 5818 5483 6148 6195
* 5500 1
* 248 6145
= 6197 6198
spec 6184 248 6185
spec 6199 1 6200
subst 6154 6191 6155 6196 6201
subst 6154 6155 5482 6190 6202
refl 6137
law 6204
subst 6153 6136 5482 6203 6205
subst 6141 6142 5616 6151 6206
* 5612 1
+ 6197 6145
= 6208 6209
* 5773 1
* 5541 1
+ 6212 59
= 6211 6213
all 6214
spec 80 5481 1082
spec 6215 248 6216
spec 6210 1 6217
subst 6135 6137 5616 6207 6218
refl 6132
law 6220
subst 6134 6127 5616 6219 6221
+ 1 6129
= 6130 6223
spec 56 1 1082
refl 6128
law 6226
subst 6224 55 1 6225 6227
subst 6131 6132 5617 6222 6228
* 5613 1
+ 55 6208
= 6230 6231
spec 5825 5608 5826
spec 6232 1 6233
subst 6126 6128 5617 6229 6234
= 5471 64
subst 6236 2158 5609 5865 5474
subst 6123 6124 5617 6235 6237
refl 6120
law 6239
subst 6122 4240 5617 6238 6240
+ 1 5471
= 5479 6242
= 5467 1
= 5467 4396
= 5466 1
= 5466 70
refl 5461
law 6248
subst 6247 2158 5609 5865 6249
subst 6246 5643 5495 5689 6250
refl 5462
law 6252
subst 6245 5461 5495 6251 6253
subst 6244 5525 5488 5563 6254
+ 5462 4240
refl 6256
law 6257
subst 6243 5462 5488 6255 6258
subst 5480 6120 5881 6241 6259
subst 5480 5881 5491 6119 6260
subst 5480 5491 5455 5880 6261
subst 5469 4240 17 5478 6262
subst 5460 5462 258 5465 6263
mp 5456 5457 6264
intro 6265
mp 5453 1082 6266
intro 6267
gen 6268
mp 5448 1082 6269
intro 6270
dne 6271
mp 5445 1082 6272
intro 6273
gen 6274
mp 253 5440 6275
intro 6276
dne 6277
mp 567 5434 6278
intro 6279
intro 6280
intro 6281
gen 6282
gen 6283
gen 6284
gen 6285
gen 6286
mp 577 5427 6287
intro 6288
* 127 112
+ 6290 17
* 752 6291
+ 112 6292
= 6293 1
* 5 112
* 1 6295
* 17 112
* 1 6297
* 112 112
* 17 6299
* 1 6300
+ 17 6297
+ 5 6302
+ 6301 6303
+ 6298 6304
+ 6296 6305
+ 64 6306
* 5 6291
+ 6308 112
* 6309 647
+ 6310 17
= 1 6311
= 6311 1
+ 6301 6302
+ 6298 6314
+ 6296 6315
+ 64 6316
+ 6317 5
* 5 17
* 17 127
* 5 6320
* 112 127
* 5 6322
* 127 127
* 112 6324
* 5 6325
+ 112 6322
+ 6326 6327
+ 6323 6328
+ 6321 6329
+ 6319 6330
+ 6331 17
= 6332 1
+ 6316 5
+ 64 6334
+ 6330 17
+ 6319 6336
+ 6319 1
= 6337 6338
= 6336 1
+ 6315 5
+ 6296 6341
+ 6329 17
+ 6321 6343
+ 6321 1
= 6344 6345
= 6343 1
+ 6314 5
+ 6298 6348
+ 6328 17
+ 6323 6350
+ 6323 1
= 6351 6352
= 6350 1
+ 6302 5
+ 6301 6355
+ 6327 17
+ 6326 6357
+ 6326 1
= 6358 6359
= 6357 1
+ 5 6297
+ 17 6362
+ 112 25
+ 17 113
= 6364 6365
all 6081
spec 34 17 1082
spec 6367 5 6368
spec 6366 6297 6369
+ 6297 5
+ 17 6371
+ 6322 17
+ 112 6373
= 6374 113
+ 6322 1
+ 1 6322
= 6376 6377
spec 15 6297 1082
spec 6378 5 6379
refl 6372
law 6381
subst 6375 6371 6362 6380 6382
+ 6327 1
+ 112 6376
= 6384 6385
+ 3075 1
= 6387 6079
all 6388
spec 23 17 1082
spec 6389 6297 6390
spec 6386 5 6391
subst 6361 6372 6363 6383 6392
subst 6361 6363 6303 6370 6393
refl 6356
law 6395
subst 6360 6355 6303 6394 6396
+ 6328 1
+ 6326 6384
= 6398 6399
* 248 248
* 127 6401
* 17 6402
+ 6403 5
+ 6404 1
+ 6403 8
= 6405 6406
all 6407
spec 23 6301 1082
spec 6408 6302 6409
spec 6400 5 6410
subst 6354 6356 6304 6397 6411
refl 6349
law 6413
subst 6353 6348 6304 6412 6414
+ 6329 1
+ 6323 6398
= 6416 6417
* 17 5481
+ 6419 5
+ 6420 1
+ 6419 8
= 6421 6422
all 6423
spec 23 6298 1082
spec 6424 6314 6425
spec 6418 5 6426
subst 6347 6349 6305 6415 6427
refl 6342
law 6429
subst 6346 6341 6305 6428 6430
+ 6330 1
+ 6321 6416
= 6432 6433
* 112 248
* 17 6435
+ 6436 5
+ 6437 1
+ 6436 8
= 6438 6439
all 6440
spec 23 6296 1082
spec 6441 6315 6442
spec 6434 5 6443
subst 6340 6342 6306 6431 6444
refl 6335
law 6446
subst 6339 6334 6306 6445 6447
+ 6331 1
+ 6319 6432
= 6449 6450
+ 6371 1
+ 6297 8
= 6452 6453
all 6454
spec 23 64 1082
spec 6455 6316 6456
spec 6451 5 6457
subst 6333 6335 6307 6448 6458
= 6311 42
= 6310 1
+ 6298 17
+ 64 6462
+ 51 112
* 6463 6464
+ 6323 112
+ 6319 6466
* 6467 5802
= 6468 1
+ 64 6296
+ 6470 6315
+ 6319 6321
+ 6472 1
+ 6319 6345
= 6473 6474
spec 6455 6296 6456
spec 6475 6315 6476
* 64 6464
* 6462 6464
+ 6478 6479
* 6319 5802
* 6466 5802
+ 6481 6482
= 6483 1
+ 6470 6479
+ 6472 6482
= 6486 6473
= 6482 1
+ 6298 6301
+ 6489 6302
+ 6323 6326
+ 6491 1
+ 6323 6359
= 6492 6493
spec 6424 6301 6425
spec 6494 6302 6495
* 6298 6464
* 17 6464
+ 6497 6498
* 6323 5802
* 112 5802
+ 6500 6501
= 6502 1
+ 6489 6498
+ 6491 6501
= 6505 6492
= 6501 1
+ 5656 6297
* 112 51
+ 6509 6322
= 6510 6377
spec 53 17 1082
refl 6508
law 6513
subst 6511 5656 17 6512 6514
* 112 216
+ 6509 396
= 6516 6517
* 127 8
* 127 5
+ 6520 6166
= 6519 6521
all 6522
spec 74 17 1082
spec 6523 51 6524
spec 6518 112 6525
subst 6507 6508 6302 6515 6526
refl 6504
law 6528
subst 6506 6498 6302 6527 6529
+ 1 6501
= 6502 6531
= 6500 1
* 6298 51
* 6298 112
+ 6534 6535
* 6323 51
* 6323 127
+ 6537 6538
= 6539 1
+ 6298 6535
+ 6323 6538
= 6542 6352
= 6538 1
* 6297 112
* 1 6545
* 6322 127
* 5 6547
= 6548 59
* 6322 1
* 112 6166
= 6550 6551
* 6520 1
* 127 59
= 6553 6554
all 6555
spec 86 17 1082
spec 6556 112 6557
spec 6552 112 6558
refl 6546
law 6560
subst 6549 6545 6300 6559 6561
* 6323 1
* 5 6550
= 6563 6564
spec 85 6297 6163
spec 6565 112 6566
subst 6544 6546 6301 6562 6567
refl 6541
law 6569
subst 6543 6535 6301 6568 6570
+ 1 6538
= 6539 6572
spec 53 6298 1082
refl 6536
law 6575
subst 6573 6534 6298 6574 6576
subst 6540 6541 6489 6571 6577
* 6323 216
+ 6537 6563
= 6579 6580
* 6419 8
* 6419 5
* 6419 1
+ 6583 6584
= 6582 6585
all 6586
spec 74 6298 1082
spec 6587 51 6588
spec 6581 112 6589
subst 6533 6536 6489 6578 6590
refl 6499
law 6592
subst 6532 6497 6489 6591 6593
subst 6503 6504 6490 6530 6594
* 6466 1
+ 6563 396
= 6596 6597
* 6420 1
+ 6584 59
= 6599 6600
all 6601
spec 80 6298 1082
spec 6602 17 6603
spec 6598 6464 6604
subst 6488 6499 6490 6595 6605
subst 6488 6490 6315 6496 6606
refl 6485
law 6608
subst 6487 6479 6315 6607 6609
+ 1 6482
= 6483 6611
= 6481 1
* 64 51
* 64 112
+ 6614 6615
* 6319 51
* 6319 127
+ 6617 6618
= 6619 1
+ 64 6615
+ 6319 6618
= 6622 6338
* 6319 1
* 5 70
= 6624 6625
spec 85 5 6163
spec 6626 112 6627
refl 6621
law 6629
subst 6623 6615 6296 6628 6630
+ 1 6618
= 6619 6632
spec 53 64 1082
refl 6616
law 6635
subst 6633 6614 64 6634 6636
subst 6620 6621 6470 6631 6637
* 6319 216
+ 6617 6624
= 6639 6640
* 6297 8
* 6297 5
* 6297 1
+ 6643 6644
= 6642 6645
all 6646
spec 74 64 1082
spec 6647 51 6648
spec 6641 112 6649
subst 6613 6616 6470 6638 6650
refl 6480
law 6652
subst 6612 6478 6470 6651 6653
subst 6484 6485 6471 6610 6654
* 6467 1
+ 6624 6596
= 6656 6657
* 6371 1
+ 6644 59
= 6659 6660
all 6661
spec 80 64 1082
spec 6662 6462 6663
spec 6658 6464 6664
subst 6469 6480 6471 6655 6665
subst 6469 6471 6317 6477 6666
* 6463 241
* 6467 647
= 6669 6656
= 647 1
+ 112 51
spec 6059 51 6060
= 1 5834
= 5834 1
+ 112 0
s 6676
= 5841 193
add0 112
law 6679
refl 6677
law 6681
subst 6678 6676 112 6680 6682
addS 112 0
law 6684
subst 6675 6677 241 6683 6685
refl 6672
law 6687
subst 6674 6672 241 6686 6688
subst 6671 6672 6464 6673 6689
refl 6668
law 6691
subst 6670 241 6464 6690 6692
* 1 647
= 6310 6694
= 6309 1
+ 64 6298
+ 6697 17
+ 6319 6323
+ 6699 1
+ 6319 6352
= 6700 6701
spec 6455 6298 6456
spec 6702 17 6703
= 6309 3265
= 6308 1
* 1 6362
* 5 25
+ 6319 59
= 6708 6709
spec 73 5 5707
spec 6710 6297 6711
= 6308 59
= 6291 1
= 6291 42
= 6166 6158
spec 66 112 1082
spec 6716 17 6717
refl 546
law 6719
subst 6715 452 6297 6718 6720
subst 6714 6371 6362 6380 6721
refl 549
law 6723
subst 6713 546 6362 6722 6724
subst 6706 6707 6697 6712 6725
refl 550
law 6727
subst 6705 549 6697 6726 6728
subst 6696 6698 6463 6704 6729
refl 551
law 6731
subst 6695 550 6463 6730 6732
subst 6461 6668 6465 6693 6733
subst 6461 6465 6317 6667 6734
refl 552
law 6736
subst 6460 551 6317 6735 6737
subst 6313 6318 6307 6459 6738
subst 6312 552 6307 6739 6737
+ 6301 6362
+ 6298 6741
+ 6296 6742
+ 64 6743
+ 17 6744
+ 17 6322
+ 6326 6746
+ 6323 6747
+ 6321 6748
+ 6319 6749
+ 112 6750
= 6751 1
+ 17 6743
+ 64 6753
+ 112 6749
+ 6319 6755
= 6756 6338
= 6755 1
+ 17 6742
+ 6296 6759
+ 112 6748
+ 6321 6761
= 6762 6345
= 6761 1
+ 17 6741
+ 6298 6765
+ 112 6747
+ 6323 6767
= 6768 6352
= 6767 1
+ 6301 6363
+ 112 6746
+ 6326 6772
= 6773 6359
refl 6771
law 6775
subst 6774 6363 6303 6370 6776
+ 112 6359
+ 6326 113
= 6778 6779
spec 6367 6301 6368
spec 6780 6362 6781
subst 6770 6771 6304 6777 6782
refl 6766
law 6784
subst 6769 6765 6304 6783 6785
+ 112 6352
+ 6323 113
= 6787 6788
spec 6367 6298 6368
spec 6789 6741 6790
subst 6764 6766 6305 6786 6791
refl 6760
law 6793
subst 6763 6759 6305 6792 6794
+ 112 6345
+ 6321 113
= 6796 6797
spec 6367 6296 6368
spec 6798 6742 6799
subst 6758 6760 6306 6795 6800
refl 6754
law 6802
subst 6757 6753 6306 6801 6803
+ 112 6338
+ 6319 113
= 6805 6806
spec 6367 64 6368
spec 6807 6743 6808
subst 6752 6754 6307 6804 6809
= 6293 113
= 6292 1
* 1 112
+ 1 6813
+ 51 6814
* 6815 6362
* 5 127
+ 5 6817
+ 51 6818
* 6819 6746
= 6820 1
+ 6296 6489
+ 64 6822
+ 6362 6823
+ 6321 6491
+ 6319 6825
+ 6746 6826
= 6827 1
+ 6301 6297
+ 6298 6829
+ 6296 6830
+ 64 6831
+ 5 6832
+ 6326 6322
+ 6323 6834
+ 6321 6835
+ 6319 6836
+ 17 6837
= 6838 1
+ 5 6831
+ 64 6840
+ 17 6836
+ 6319 6842
= 6843 6338
= 6842 1
+ 5 6830
+ 6296 6846
+ 17 6835
+ 6321 6848
= 6849 6345
= 6848 1
+ 5 6829
+ 6298 6852
+ 17 6834
+ 6323 6854
= 6855 6352
+ 17 6359
+ 6326 25
= 6857 6858
spec 5912 6301 5913
spec 6859 6297 6860
refl 6853
law 6862
subst 6856 6852 6741 6861 6863
+ 17 6352
+ 6323 25
= 6865 6866
spec 5912 6298 5913
spec 6867 6829 6868
subst 6851 6853 6742 6864 6869
refl 6847
law 6871
subst 6850 6846 6742 6870 6872
+ 17 6345
+ 6321 25
= 6874 6875
spec 5912 6296 5913
spec 6876 6830 6877
subst 6845 6847 6743 6873 6878
refl 6841
law 6880
subst 6844 6840 6743 6879 6881
+ 17 6338
+ 6319 25
= 6883 6884
spec 5912 64 5913
spec 6885 6831 6886
subst 6839 6841 6744 6882 6887
+ 6297 6823
+ 5 6889
+ 6322 6826
+ 17 6891
= 6892 25
= 6891 1
+ 6297 6822
+ 64 6895
+ 6322 6825
+ 6319 6897
= 6898 6338
= 6897 1
+ 6297 6489
+ 6296 6901
+ 6322 6491
+ 6321 6903
= 6904 6345
= 6903 1
+ 6297 6301
+ 6298 6907
+ 6322 6326
+ 6323 6909
= 6910 6352
spec 6378 6301 6379
refl 6908
law 6913
subst 6911 6907 6829 6912 6914
+ 6322 6352
+ 6323 6376
= 6916 6917
+ 5481 8
+ 5481 1
+ 5 6920
= 6919 6921
all 6922
spec 34 6297 1082
spec 6923 6298 6924
spec 6918 6301 6925
subst 6906 6908 6830 6915 6926
refl 6902
law 6928
subst 6905 6901 6830 6927 6929
+ 6322 6345
+ 6321 6376
= 6931 6932
spec 6923 6296 6924
spec 6933 6489 6934
subst 6900 6902 6831 6930 6935
refl 6896
law 6937
subst 6899 6895 6831 6936 6938
+ 6322 6338
+ 6319 6376
= 6940 6941
spec 6923 64 6924
spec 6942 6822 6943
subst 6894 6896 6832 6939 6944
refl 6890
law 6946
subst 6893 6889 6832 6945 6947
+ 6746 1
+ 17 6376
= 6949 6950
spec 5559 6297 5560
spec 6951 6823 6952
subst 6828 6890 6833 6948 6953
subst 6828 6833 6744 6888 6954
* 51 6362
* 6814 6362
+ 6956 6957
* 51 6746
* 6818 6746
+ 6959 6960
= 6961 1
+ 6362 6957
+ 6746 6960
= 6964 6949
= 6960 1
+ 6296 6301
+ 6697 6967
+ 6321 6326
+ 6699 6969
= 6970 1
+ 6298 6967
+ 64 6972
+ 6323 6969
+ 6319 6974
= 6975 6338
+ 6323 6345
+ 6321 6352
= 6977 6978
+ 6419 1
+ 5 6980
= 6422 6981
all 6982
spec 34 6298 1082
spec 6983 6296 6984
spec 6979 6301 6985
refl 6973
law 6987
subst 6976 6972 6822 6986 6988
spec 6702 6967 6703
subst 6971 6973 6823 6989 6990
* 6813 6362
+ 6707 6992
* 5 6746
* 6817 6746
+ 6994 6995
= 6996 1
+ 6697 6992
+ 6699 6995
= 6999 6700
= 6995 1
* 6813 5
* 6813 6297
+ 7002 7003
* 6817 17
* 6817 6322
+ 7005 7006
= 7007 1
+ 6296 7003
+ 6321 7006
= 7010 6345
= 7006 1
* 112 6297
* 1 7013
* 127 6322
* 5 7015
= 7016 59
= 7015 1
* 452 112
* 6290 127
= 7020 6158
refl 7019
law 7022
subst 7021 452 6297 6718 7023
= 1 7020
* 6290 1
* 127 396
= 7026 7027
all 6180
spec 86 112 1082
spec 7029 17 7030
spec 7028 112 7031
subst 7025 7019 7013 7032 7023
subst 7018 7019 6545 7024 7033
subst 7018 6545 6300 6559 7034
refl 7014
law 7036
subst 7017 7013 6300 7035 7037
* 6817 1
* 5 6166
= 7039 7040
spec 85 112 6163
spec 7041 6297 7042
subst 7012 7014 6301 7038 7043
refl 7009
law 7045
subst 7011 7003 6301 7044 7046
+ 1 7006
= 7007 7048
= 7005 1
* 1 148
* 5 146
= 7052 59
spec 6716 5 6717
refl 7051
law 7055
subst 7053 148 6295 7054 7056
spec 7041 5 7042
subst 7050 7051 6296 7057 7058
refl 7004
law 7060
subst 7049 7002 6296 7059 7061
subst 7008 7009 6967 7047 7062
* 6817 25
+ 7005 7039
= 7064 7065
* 17 248
* 7067 8
* 7067 5
* 7067 1
+ 7069 7070
= 7068 7071
all 7072
spec 74 6813 1082
spec 7073 5 7074
spec 7066 6297 7075
subst 7001 7004 6967 7063 7076
refl 6998
law 7078
subst 7000 6992 6967 7077 7079
+ 1 6995
= 6996 7081
refl 6993
law 7083
subst 7082 6707 6697 6712 7084
subst 6997 6998 6968 7080 7085
* 6818 1
+ 59 7039
= 7087 7088
spec 79 6813 5733
spec 7089 6362 7090
subst 6966 6993 6968 7086 7091
subst 6966 6968 6823 6991 7092
refl 6963
law 7094
subst 6965 6957 6823 7093 7095
+ 1 6960
= 6961 7097
= 6959 1
* 51 6297
+ 222 7100
* 51 6322
+ 2041 7102
= 7103 1
+ 5 7100
+ 17 7102
= 7106 25
spec 56 6297 1082
refl 7105
law 7109
subst 7107 7100 6297 7108 7110
+ 1 7102
= 7103 7112
spec 56 5 1082
refl 7101
law 7115
subst 7113 222 5 7114 7116
subst 7104 7105 6362 7111 7117
* 51 25
+ 2041 55
= 7119 7120
* 51 8
+ 222 55
= 7122 7123
all 7124
spec 74 51 1082
spec 7125 5 7126
spec 7121 6297 7127
subst 7099 7101 6362 7118 7128
refl 6958
law 7130
subst 7098 6956 6362 7129 7131
subst 6962 6963 6824 7096 7132
* 6819 1
+ 55 7087
= 7134 7135
spec 5825 6814 5826
spec 7136 6362 7137
subst 6821 6958 6824 7133 7138
subst 6821 6824 6744 6955 7139
* 6815 546
* 6819 6291
= 7142 7134
refl 7141
law 7144
subst 7143 546 6362 6722 7145
* 1 6291
= 6292 7147
= 752 1
+ 6814 51
+ 6818 51
= 7151 1
+ 51 6813
+ 1 7153
+ 5 216
+ 51 8
= 7155 7156
spec 34 1 1082
spec 33 51 7158
spec 7157 6813 7159
+ 6813 51
+ 1 7161
+ 6817 51
+ 5 7163
= 7164 8
+ 6817 1
+ 1 6817
= 7166 7167
spec 15 6813 1082
spec 7168 51 7169
refl 7162
law 7171
subst 7165 7161 7153 7170 7172
+ 6818 1
+ 5 7166
= 7174 7175
spec 22 6813 5602
spec 7176 51 7177
subst 7152 7162 7154 7173 7178
subst 7152 7154 6815 7160 7179
s 6814
= 1 7151
+ 6814 0
s 7183
+ 6818 0
s 7185
= 7186 193
add0 6814
law 7188
refl 7184
law 7190
subst 7187 7183 6814 7189 7191
addS 6814 0
law 7193
subst 7152 7184 7181 7192 7194
refl 7150
law 7196
subst 7182 7150 7181 7195 7197
= 752 193
= 654 1
* 6464 1
* 5802 5
= 7202 1
+ 55 396
+ 222 6520
= 7205 1
+ 1 396
+ 5 6520
= 7208 8
spec 6716 1 6717
refl 7207
law 7211
subst 7209 396 6813 7210 7212
+ 1 6520
= 7205 7214
refl 7204
law 7216
subst 7215 55 1 6225 7217
subst 7206 7207 6814 7213 7218
* 5802 1
+ 55 6166
= 7220 7221
spec 5825 112 5826
spec 7222 1 7223
subst 7203 7204 6814 7219 7224
= 654 64
refl 331
law 7227
subst 7226 241 6464 6690 7228
subst 7200 7201 6814 7225 7229
refl 545
law 7231
subst 7199 331 6814 7230 7232
subst 7149 7181 7150 7198 7233
subst 7149 7150 6815 7180 7234
refl 547
law 7236
subst 7148 545 6815 7235 7237
subst 6812 7141 6816 7146 7238
subst 6812 6816 6744 7140 7239
refl 548
law 7241
subst 6811 547 6744 7240 7242
subst 6294 6745 6307 6810 7243
subst 6294 6307 552 6740 7244
gen 7245
gen 7246
gen 7247
gen 7248
mp 557 6289 7249
intro 7250
imp 526 5003
all 7252
imp 7253 89
all 7254
imp 7255 89
imp 204 7256
all 7257
spec 7257 1 1082
spec 92 1 1082
mp 92 7259 7260
intro 7261
imp 330 5003
all 7263
imp 7264 89
all 7265
imp 7266 89
imp 482 7267
imp 7257 7268
all 7269
imp 240 535
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 97 7275
ind 7257
* 6 112
s 7278
* 7279 1
* 346 0
s 7281
= 7280 7282
imp 7283 89
all 7284
imp 7285 89
imp 240 7286
all 7287
spec 7273 0 1082
spec 181 1 1082
imp 97 186
imp 3517 7291
= 751 17
imp 7293 89
all 7294
imp 7295 89
imp 108 3550
imp 7296 7297
all 7298
spec 125 193 1082
spec 7299 0 7300
spec 7292 1 7301
mp 240 7302 1082
spec 97 1 1082
mp 97 7303 7304
mp 180 7290 7305
intro 7306
dne 7307
intro 7308
gen 7309
mp 7288 7289 7310
intro 7311
intro 7312
mp 7276 7277 7313
spec 4203 5 4204
mp 102 7315 4206
mp 482 7316 1082
mp 204 1082 7317
= 7 647
imp 7319 89
all 7320
imp 7321 89
* 2219 17
s 7323
= 5013 7324
imp 7325 89
all 7326
imp 7327 89
imp 7322 7328
all 7329
imp 7330 89
all 7331
imp 7332 89
* 487 5
= 7334 5224
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
= 169 112
imp 7341 89
all 7342
imp 7343 89
= 113 112
imp 7345 89
all 7346
imp 7347 89
* 601 5
= 7349 5235
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 4994 7356
imp 5163 7357
imp 3652 7358
imp 3645 7359
imp 3149 3694
imp 387 7361
all 7362
* 771 5
s 5260
= 7364 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 482 7372
imp 3775 7373
imp 7363 7374
imp 3690 7375
all 7376
= 216 263
imp 7378 89
all 7379
imp 7380 89
= 59 270
imp 7382 89
all 7383
imp 7384 89
imp 467 7385
imp 387 7386
all 7387
* 2360 5
* 3848 1
s 7390
= 7389 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 482 7398
imp 478 7399
imp 7388 7400
imp 7381 7401
all 7402
all 7403
spec 503 112 1082
spec 7404 17 7405
spec 7377 17 7406
spec 7360 5 7407
mp 463 7408 1082
mp 474 7409 1082
spec 92 17 1082
mp 7348 7410 7411
mp 7344 7412 1082
* 5367 17
s 7414
= 5395 7415
imp 7416 89
all 7417
imp 7418 89
imp 1002 7419
all 7420
imp 7421 89
all 7422
imp 7423 89
* 3949 1
* 3983 17
s 7426
= 7425 7427
imp 7428 89
all 7429
imp 7430 89
imp 909 7431
all 7432
imp 7433 89
all 7434
imp 7435 89
* 127 7415
+ 7437 17
* 5367 7438
s 7439
= 5395 7440
imp 7441 89
all 7442
imp 7443 89
imp 1002 7444
all 7445
* 17 5224
+ 7447 1
spec 7434 7448 1082
* 2360 1
= 7450 5
imp 7451 89
all 7452
imp 7453 89
s 5471
* 5061 7455
* 112 7455
+ 7457 5
* 2219 7458
s 7459
= 1 7440
* 5367 1
s 7462
* 127 7463
+ 7464 1
* 5367 7465
s 7466
* 5369 7463
= 7467 7468
* 3983 1
s 7470
* 5 7471
+ 7472 1
* 3983 7473
s 7474
* 3983 5
s 7476
* 7477 7471
= 7475 7478
all 7479
spec 514 2219 1082
spec 7480 112 7481
spec 7469 5 7482
refl 7460
law 7484
subst 7461 7460 7456 7483 7485
= 1 127
imp 7487 89
* 5369 7415
= 5395 7489
imp 7490 89
all 7491
imp 7492 89
* 3983 248
s 7494
= 7450 7495
imp 7496 89
all 7497
imp 7498 89
* 7495 5
= 7450 7500
imp 7501 89
all 7502
imp 7503 89
imp 7499 7504
= 5319 17
imp 7506 89
all 7507
imp 7508 89
= 5319 69
imp 7510 89
all 7511
imp 7512 89
imp 7509 7513
all 7514
* 193 258
s 7516
spec 407 7517 1082
spec 7515 5061 7518
spec 7505 7455 7519
= 7425 7495
imp 7521 89
all 7522
imp 7523 89
imp 820 7524
spec 7525 1 1082
spec 209 127 2500
spec 409 127 2502
mp 1002 7528 1082
mp 2978 7527 7529
mp 7488 7530 1082
mp 935 7526 7531
mp 5399 7520 7532
mp 7493 1082 7533
intro 7534
* 3983 112
s 7536
* 7495 7537
= 7425 7538
imp 7539 89
all 7540
imp 7541 89
subst 2550 1 127 1082 2552
* 905 270
s 7544
* 7545 1
= 7546 5
imp 7547 89
all 7548
imp 7549 89
* 7455 5061
= 1 7489
* 5369 1
* 1 5369
= 7553 7554
spec 66 5061 1082
spec 7555 7455 7556
refl 7456
law 7558
subst 7552 7456 7551 7557 7559
* 649 263
s 7561
* 7562 1
= 7563 7415
imp 7564 89
all 7565
imp 7566 89
= 7546 7537
imp 7568 89
all 7569
imp 7570 89
* 7537 5
= 7546 7572
imp 7573 89
all 7574
imp 7575 89
imp 7571 7576
* 1226 821
s 7578
* 7579 1
= 7580 17
imp 7581 89
all 7582
imp 7583 89
= 7580 69
imp 7585 89
all 7586
imp 7587 89
imp 7584 7588
all 7589
* 647 258
s 7591
spec 407 7592 1082
spec 7590 7455 7593
spec 7577 5061 7594
* 7592 17
= 7596 7455
spec 7565 17 1082
mp 7597 7598 1082
intro 7599
mp 7567 7595 7600
subst 7550 7551 7456 7560 7601
subst 7542 127 1 7543 7602
mp 7493 1082 7603
intro 7604
mp 7488 7535 7605
intro 7606
dne 7607
subst 7454 7456 7460 7486 7608
intro 7609
gen 7610
mp 7446 7449 7611
intro 7612
mp 7436 1082 7613
intro 7614
gen 7615
mp 7337 1082 7616
intro 7617
dne 7618
mp 7424 1082 7619
intro 7620
gen 7621
mp 7340 7413 7622
intro 7623
dne 7624
mp 7333 1082 7625
intro 7626
gen 7627
mp 7255 7318 7628
intro 7629
dne 7630
intro 7631
intro 7632
gen 7633
mp 7270 7314 7634
mp 7258 7262 7635
intro 7636
intro 7637
gen 7638
gen 7639
mp 544 7251 7640
intro 7641
s 148
* 17 7643
+ 7644 5
* 112 7645
s 7646
= 7647 1
* 17 17
* 5 7649
* 1 7650
* 1 17
+ 7652 6319
+ 7651 7653
+ 51 7654
s 452
* 7656 7643
= 1 7657
= 7657 1
+ 51 6319
+ 51 7652
* 7660 7661
+ 51 6297
+ 51 6295
* 7663 7664
= 7665 1
+ 7651 6319
+ 7661 7667
* 5 6300
+ 7669 6297
+ 7664 7670
= 7671 1
+ 7652 7667
+ 51 7673
+ 6295 7670
+ 51 7675
= 7676 216
+ 7669 1
+ 6295 7678
+ 6295 1
+ 7669 7680
= 7679 7681
+ 6320 8
+ 6320 1
+ 5 7684
= 7683 7685
all 7686
spec 34 7652 1082
spec 7687 7651 7688
spec 7682 6319 7689
refl 7674
law 7691
subst 7677 7673 7654 7690 7692
+ 7664 1
+ 51 7680
= 7694 7695
+ 5821 1
= 7697 7156
all 7698
spec 23 51 1082
spec 7699 7652 7700
spec 7696 7667 7701
subst 7672 7674 7655 7693 7702
* 51 7661
* 6319 7661
+ 7704 7705
* 51 7664
* 6297 7664
+ 7707 7708
= 7709 1
+ 7661 7705
+ 7664 7708
= 7712 7694
= 7708 1
+ 6319 7651
+ 6297 1
+ 1 6297
= 7716 7717
spec 15 6319 1082
spec 7718 7651 7719
* 6319 7652
+ 6617 7721
* 6297 51
* 6297 6295
+ 7723 7724
= 7725 1
+ 6319 7721
+ 6297 7724
= 7728 7716
= 7724 1
* 1 7649
* 5 7731
* 5 6299
* 17 7733
= 7734 1
* 64 7649
spec 6626 7649 6627
* 59 7649
* 69 6299
* 1 6299
= 7739 7740
= 70 7652
spec 66 5 1082
spec 7742 1 7743
refl 7738
law 7745
subst 7741 59 64 7744 7746
= 1 7739
* 148 1
* 112 59
= 7749 7750
all 7751
spec 86 5 1082
spec 7752 1 7753
spec 84 7649 7754
subst 7748 7738 7732 7755 7746
subst 7735 7738 7736 7747 7756
subst 7735 7736 7651 7737 7757
* 17 7652
* 5 7759
* 112 6295
* 17 7761
= 7762 70
= 7761 1
* 7652 17
* 6295 1
* 5 396
= 7766 7767
spec 85 17 6163
spec 7768 17 7769
* 70 17
* 148 112
= 7772 6813
= 396 6813
spec 66 17 1082
spec 7774 1 7775
refl 7771
law 7777
subst 7773 70 7652 7776 7778
= 1 7772
spec 6556 1 6557
spec 7751 17 7781
subst 7780 7771 7759 7782 7778
subst 7764 7771 7765 7779 7783
subst 7764 7765 7731 7770 7784
refl 7760
law 7786
subst 7763 7759 7731 7785 7787
* 17 396
= 6644 7789
spec 7752 17 7753
spec 7790 7652 7791
subst 7730 7760 7732 7788 7792
subst 7730 7732 7651 7758 7793
refl 7727
law 7795
subst 7729 7721 7651 7794 7796
+ 1 7724
= 7725 7798
spec 53 6319 1082
refl 7722
law 7801
subst 7799 6617 6319 7800 7802
subst 7726 7727 7715 7797 7803
* 6297 216
+ 7723 6644
= 7805 7806
* 6322 8
* 6322 5
+ 7809 6550
= 7808 7810
all 7811
spec 74 6319 1082
spec 7812 51 7813
spec 7807 7652 7814
subst 7714 7722 7715 7804 7815
subst 7714 7715 7667 7720 7816
refl 7711
law 7818
subst 7713 7705 7667 7817 7819
+ 1 7708
= 7709 7821
= 7707 1
* 51 51
* 51 7652
+ 7824 7825
* 51 6295
+ 7824 7827
= 7828 1
+ 51 7825
+ 51 7827
= 7831 216
spec 56 7652 1082
refl 7830
law 7834
subst 7832 7825 7652 7833 7835
+ 1 7827
= 7828 7837
spec 56 51 1082
refl 7826
law 7840
subst 7838 7824 51 7839 7841
subst 7829 7830 7661 7836 7842
* 51 216
+ 7824 55
= 7844 7845
spec 7125 51 7126
spec 7846 7652 7847
subst 7823 7826 7661 7843 7848
refl 7706
law 7850
subst 7822 7704 7661 7849 7851
subst 7710 7711 7668 7820 7852
* 7663 1
+ 55 6644
= 7854 7855
spec 5825 6319 5826
spec 7856 7661 7857
subst 7666 7706 7668 7853 7858
subst 7666 7668 7655 7703 7859
* 7660 505
* 7663 7643
= 7862 7854
= 7643 1
+ 7652 51
+ 1 6295
= 7680 7866
spec 15 7652 1082
spec 7867 51 7868
s 7652
+ 6295 51
= 1 7871
= 7871 1
+ 7652 0
s 7874
+ 6295 0
s 7876
= 7877 193
add0 7652
law 7879
refl 7875
law 7881
subst 7878 7874 7652 7880 7882
addS 7652 0
law 7884
subst 7873 7875 7870 7883 7885
refl 7865
law 7887
subst 7872 7865 7870 7886 7888
= 7643 193
refl 505
law 7891
subst 7890 70 7652 7776 7892
subst 7864 7870 7865 7889 7893
subst 7864 7865 7661 7869 7894
refl 7861
law 7896
subst 7863 505 7661 7895 7897
* 1 7643
= 7657 7899
= 7656 1
+ 6319 51
spec 7718 51 7719
s 6319
+ 6297 51
= 1 7905
= 7905 1
+ 6319 0
s 7908
+ 6297 0
s 7910
= 7911 193
add0 6319
law 7913
refl 7909
law 7915
subst 7912 7908 6319 7914 7916
addS 6319 0
law 7918
subst 7907 7909 7904 7917 7919
refl 7902
law 7921
subst 7906 7902 7904 7920 7922
= 7656 193
spec 7774 5 7775
refl 510
law 7926
subst 7924 69 6319 7925 7927
subst 7901 7904 7902 7923 7928
subst 7901 7902 7660 7903 7929
refl 511
law 7931
subst 7900 510 7660 7930 7932
subst 7659 7861 7662 7898 7933
subst 7659 7662 7655 7860 7934
subst 7658 511 7655 7935 7932
+ 7654 51
+ 6295 6297
+ 7669 7938
+ 7939 51
= 7940 1
+ 51 7653
+ 7651 7942
+ 7669 216
+ 51 7678
= 7944 7945
* 17 6325
+ 7947 8
+ 7947 1
+ 5 7949
= 7948 7950
all 7951
spec 34 7651 1082
spec 7952 51 7953
spec 7946 7653 7954
+ 7653 51
+ 7651 7956
+ 7938 51
+ 7669 7958
= 7959 7678
= 7958 1
+ 7652 7660
+ 6295 216
= 7963 7695
spec 7687 51 7688
spec 7964 6319 7965
+ 7652 7902
+ 6295 7905
= 7968 7680
refl 7967
law 7970
subst 7969 7902 7660 7903 7971
+ 7938 1
+ 6295 7716
= 7973 7974
+ 6320 5
+ 7976 1
= 7977 7683
all 7978
spec 23 7652 1082
spec 7979 6319 7980
spec 7975 51 7981
subst 7961 7967 7962 7972 7982
subst 7961 7962 7942 7966 7983
refl 7957
law 7985
subst 7960 7956 7942 7984 7986
+ 7939 1
+ 7669 7973
= 7988 7989
+ 7947 5
+ 7991 1
= 7992 7948
all 7993
spec 23 7651 1082
spec 7994 7653 7995
spec 7990 51 7996
subst 7941 7957 7943 7987 7997
subst 7941 7943 7655 7955 7998
s 7654
= 1 7940
+ 7654 0
s 8002
+ 7939 0
s 8004
= 8005 193
add0 7654
law 8007
refl 8003
law 8009
subst 8006 8002 7654 8008 8010
addS 7654 0
law 8012
subst 7941 8003 8000 8011 8013
refl 7937
law 8015
subst 8001 7937 8000 8014 8016
= 7647 193
= 7646 1
* 1 6319
+ 8020 5
+ 1 8021
* 17 8022
* 5 6297
+ 8024 17
+ 5 8025
* 112 8026
= 8027 1
* 17 8021
+ 70 8029
* 112 8025
+ 148 8031
= 8032 1
+ 7652 8029
+ 6295 8031
= 8035 7680
= 8031 1
* 17 8020
+ 8038 69
* 112 8024
+ 8040 452
= 8041 1
+ 7651 69
+ 7669 452
= 8044 7678
refl 8043
law 8046
subst 8045 69 6319 7925 8047
+ 1 452
= 8041 8049
= 8040 1
* 17 6319
* 1 8052
* 5 7013
= 8054 59
= 7013 1
* 6319 17
spec 7790 17 7791
* 69 17
= 7019 6813
refl 8059
law 8061
subst 8060 69 6319 7925 8062
= 1 7019
* 452 1
* 112 70
= 8065 8066
spec 6556 5 6557
spec 8067 17 8068
subst 8064 8059 8052 8069 8062
subst 8056 8059 8057 8063 8070
subst 8056 8057 7650 8058 8071
refl 8053
law 8073
subst 8055 8052 7650 8072 8074
* 7652 6319
spec 7768 6319 7769
* 70 6319
* 148 6297
= 8079 6298
refl 8078
law 8081
subst 8080 70 7652 7776 8082
= 1 8079
spec 7751 6319 7781
subst 8084 8078 8038 8085 8082
subst 8051 8078 8076 8083 8086
subst 8051 8076 8053 8077 8087
subst 8051 8053 7651 8075 8088
refl 8039
law 8090
subst 8050 8038 7651 8089 8091
subst 8042 8043 7667 8048 8092
+ 8024 1
* 112 8094
+ 8040 396
= 8095 8096
spec 6523 8020 6524
spec 8097 5 8098
subst 8037 8039 7667 8093 8099
refl 8034
law 8101
subst 8036 8029 7667 8100 8102
+ 1 8031
= 8032 8104
refl 8030
law 8106
subst 8105 70 7652 7776 8107
subst 8033 8034 7673 8103 8108
spec 6523 1 6524
spec 5669 8021 8110
subst 8028 8030 7673 8109 8111
subst 8028 7673 7654 7690 8112
= 7646 396
= 7645 1
+ 8021 1
+ 8025 5
= 8117 1
+ 8020 13
+ 8024 8
+ 5 8094
= 8120 8121
* 17 6322
+ 8123 8
+ 8123 1
+ 5 8125
= 8124 8126
all 8127
spec 34 8020 1082
spec 8128 1 8129
spec 8122 5 8130
+ 8020 8
+ 8024 18
= 8133 8094
refl 8132
law 8135
subst 8134 8 13 5870 8136
+ 8025 1
+ 8024 25
= 8138 8139
+ 8123 5
+ 8141 1
= 8142 8124
all 8143
spec 23 8020 1082
spec 8144 5 8145
spec 8140 1 8146
subst 8118 8132 8119 8137 8147
subst 8118 8119 8022 8131 8148
= 7645 13
= 7644 1
* 5 7661
* 17 7664
= 8153 1
+ 5 8020
spec 4972 8020 4973
* 5 7652
+ 5653 8157
* 17 6295
+ 5656 8159
= 8160 1
+ 5 8157
+ 17 8159
= 8163 25
= 8159 1
* 64 17
spec 6626 17 6627
* 59 17
* 69 112
= 8169 6813
refl 8168
law 8171
subst 8170 59 64 7744 8172
= 1 8169
spec 84 17 7754
subst 8174 8168 8157 8175 8172
subst 8165 8168 8166 8173 8176
subst 8165 8166 8020 8167 8177
refl 8162
law 8179
subst 8164 8157 8020 8178 8180
+ 1 8159
= 8160 8182
refl 8158
law 8184
subst 8183 5653 5 5679 8185
subst 8161 8162 8155 8181 8186
spec 5686 7652 5687
subst 8154 8158 8155 8187 8188
subst 8154 8155 8021 8156 8189
= 7644 70
refl 506
law 8192
subst 8191 505 7661 7895 8193
subst 8151 8152 8021 8190 8194
refl 507
law 8196
subst 8150 506 8021 8195 8197
subst 8115 8116 8022 8149 8198
refl 508
law 8200
subst 8114 507 8022 8199 8201
subst 8019 8023 7654 8113 8202
refl 509
law 8204
subst 8018 508 7654 8203 8205
subst 7648 8000 7937 8017 8206
subst 7648 7937 7655 7999 8207
subst 7648 7655 511 7936 8208
gen 8209
gen 8210
gen 8211
mp 515 7642 8212
intro 8213
* 2068 5
* 7592 1
s 8216
= 8215 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 58 248
imp 8225 89
all 8226
spec 3651 193 1082
spec 220 1 1082
mp 220 8228 8229
= 113 127
imp 8231 89
all 8232
imp 8233 89
imp 721 186
imp 3479 8235
spec 7299 17 7300
spec 8236 112 8237
+ 193 5
= 8239 17
spec 524 5 1082
+ 6 17
= 8242 1
+ 51 13
+ 168 5
= 1 8245
= 8245 1
+ 51 17
+ 8248 5
= 8249 1
+ 51 18
= 8251 216
refl 7156
law 8253
subst 8252 8 13 5870 8254
+ 8248 1
+ 51 25
= 8256 8257
spec 7699 5 7700
spec 8258 1 8259
subst 8250 7156 8244 8255 8260
= 8245 13
= 168 1
+ 5 51
spec 4972 51 4973
+ 17 51
= 1 8266
= 8266 1
+ 5 0
s 8269
+ 17 0
s 8271
= 8272 193
add0 5
law 8274
refl 8270
law 8276
subst 8273 8269 5 8275 8277
addS 5 0
law 8279
subst 8268 8270 6 8278 8280
refl 8264
law 8282
subst 8267 8264 6 8281 8283
subst 8263 8264 5821 8265 8284
refl 7
law 8286
subst 8262 6 5821 8285 8287
subst 8247 7697 8244 8261 8288
subst 8246 7 8244 8289 8287
+ 216 5
spec 7699 1 7700
spec 7698 5 8292
= 8242 42
= 6 1
+ 1 51
spec 15 1 1082
spec 14 51 8297
= 1 8264
= 8264 1
+ 1 0
s 8301
= 8270 193
add0 1
law 8304
refl 8302
law 8306
subst 8303 8301 1 8305 8307
addS 1 0
law 8309
subst 8300 8302 193 8308 8310
refl 8296
law 8312
subst 8299 8296 193 8311 8313
subst 8295 8296 216 8298 8314
refl 8239
law 8316
subst 8294 193 216 8315 8317
subst 8243 8291 8244 8293 8318
subst 8243 8244 7 8290 8319
subst 8243 7 17 1082 8320
mp 8240 8241 8321
intro 8322
mp 526 8238 8323
mp 8234 8324 1082
mp 4994 8230 8325
* 2326 5
s 7563
= 8327 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
* 2068 1
* 2067 2067
* 2067 8337
s 8338
= 8336 8339
imp 8340 89
all 8341
= 216 2067
imp 8343 89
all 8344
imp 8345 89
spec 450 483 1082
= 216 654
imp 8348 89
all 8349
imp 8350 89
imp 387 8351
imp 5171 8352
spec 394 168 1082
spec 8353 248 8354
mp 5167 8355 5202
mp 3690 8356 1082
mp 8346 8347 8357
* 649 270
s 8359
* 8360 5
s 7546
= 8361 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
* 647 17
* 647 2325
* 8370 8371
+ 8372 5
* 2326 8373
= 8374 8328
imp 8375 89
all 8376
imp 8377 89
* 241 5
* 241 2067
* 8379 8380
+ 8381 1
spec 8367 8382 1082
* 2068 8382
* 7592 8381
s 8385
= 8384 8386
spec 8376 8381 1082
= 8374 1
* 2068 8381
+ 8390 8336
* 2326 8372
+ 8392 8327
= 8393 1
+ 8390 8339
* 2325 2325
* 2325 8396
s 8397
+ 8392 8398
= 8399 1
* 600 8381
s 8401
+ 8390 8402
* 2112 8372
s 8404
+ 8392 8405
= 8406 1
+ 2068 600
* 8408 8381
s 8409
+ 2326 2112
* 8411 8372
s 8412
* 1 8372
s 8414
= 8413 8415
= 1 7562
= 7562 1
+ 241 168
* 8419 258
s 8420
+ 647 241
* 8422 263
s 8423
= 8424 1
+ 2067 600
s 8426
= 1 8411
+ 2326 1
+ 2325 1
s 8430
= 8429 8431
spec 11 2067 1082
spec 8432 600 8433
refl 8408
law 8435
subst 8428 8408 8427 8434 8436
= 8424 193
* 8422 1
+ 657 331
= 8439 8440
+ 649 5
* 8442 1
+ 4412 59
= 8443 8444
all 8445
spec 80 241 1082
spec 8446 168 8447
spec 8441 258 8448
refl 8421
law 8450
subst 8438 8420 8426 8449 8451
subst 8425 8427 8408 8437 8452
* 1 263
s 8454
= 7562 8455
+ 241 17
s 8457
= 1 8422
addS 241 17
law 8460
refl 8419
law 8462
subst 8459 8419 8458 8461 8463
= 649 193
+ 647 112
= 1 8466
refl 8457
law 8468
subst 8467 8457 127 1082 8469
refl 647
law 8471
subst 8465 127 8457 8470 8472
subst 5833 8458 8419 8464 8473
refl 7592
law 8475
subst 8456 647 8419 8474 8476
subst 8418 8421 8408 8453 8477
subst 8417 7592 8408 8478 8476
refl 8410
law 8480
subst 8416 8408 7592 8479 8481
+ 8390 8401
s 8483
+ 8392 8404
s 8485
= 8486 193
= 1 8412
* 8411 1
* 2326 1
* 2112 1
+ 8490 8491
= 8489 8492
+ 8360 5
* 8494 1
* 8360 1
+ 8496 59
= 8495 8497
all 8498
spec 80 2068 1082
spec 8499 600 8500
spec 8493 8381 8501
refl 8409
law 8503
subst 8488 8409 8483 8502 8504
refl 8484
law 8506
subst 8487 8483 8409 8505 8507
addS 8390 8401
law 8509
subst 8407 8484 8410 8508 8510
subst 8407 8410 8386 8482 8511
+ 8392 193
= 8399 8513
= 1 8404
= 8404 1
* 168 8379
* 258 8380
* 8517 8518
* 263 8371
* 1 8520
= 8521 8397
* 241 8370
= 1 8523
= 8523 1
* 168 5
* 241 8526
* 241 17
* 647 8528
= 8529 657
refl 8527
law 8531
subst 8530 8526 258 1082 8532
+ 8024 6295
+ 6319 8534
+ 5 8535
= 1 8529
= 8529 1
+ 5 6319
* 6464 8539
* 5802 6302
= 8541 1
+ 8539 8534
+ 6302 1
+ 17 7716
= 8544 8545
spec 5559 6319 5560
spec 8546 8534 8547
* 51 8539
* 112 8539
+ 8549 8550
* 51 6302
* 127 6302
+ 8552 8553
= 8554 1
+ 8539 8550
+ 6302 8553
= 8557 8544
= 8553 1
+ 6295 8024
+ 1 6320
= 7684 8561
spec 15 6295 1082
spec 8562 8024 8563
* 112 6319
+ 148 8565
* 127 6297
+ 146 8567
= 8568 1
+ 6295 8565
+ 6320 8567
= 8571 7684
= 8567 1
* 5 452
* 17 6290
= 8575 70
refl 8574
law 8577
subst 8576 452 6297 6718 8578
* 6295 17
* 6320 1
* 17 6166
= 8581 8582
spec 7752 112 7753
spec 8583 17 8584
* 148 17
* 146 112
= 8587 6813
refl 8586
law 8589
subst 8588 148 6295 7054 8590
= 1 8587
* 146 1
* 127 70
= 8593 8594
spec 7029 5 7030
spec 8595 17 8596
subst 8592 8586 8565 8597 8590
subst 8573 8586 8580 8591 8598
subst 8573 8580 8574 8585 8599
subst 8573 8574 8024 8579 8600
refl 8570
law 8602
subst 8572 8565 8024 8601 8603
+ 1 8567
= 8568 8605
refl 8566
law 8607
subst 8606 148 6295 7054 8608
subst 8569 8570 8560 8604 8609
* 127 25
+ 146 6166
= 8611 8612
* 248 8
+ 6168 5818
= 8614 8615
all 8616
spec 74 112 1082
spec 8617 5 8618
spec 8613 6319 8619
subst 8559 8566 8560 8610 8620
subst 8559 8560 8534 8564 8621
refl 8556
law 8623
subst 8558 8550 8534 8622 8624
+ 1 8553
= 8554 8626
= 8552 1
* 51 6319
+ 222 8629
+ 2041 7100
= 8631 1
+ 5 8629
+ 17 7100
= 8634 25
spec 56 6319 1082
refl 8633
law 8637
subst 8635 8629 6319 8636 8638
+ 1 7100
= 8631 8640
refl 8630
law 8642
subst 8641 222 5 7114 8643
subst 8632 8633 8539 8639 8644
spec 7121 6319 7127
subst 8628 8630 8539 8645 8646
refl 8551
law 8648
subst 8627 8549 8539 8647 8649
subst 8555 8556 8543 8625 8650
spec 7222 8539 7223
subst 8542 8551 8543 8651 8652
subst 8542 8543 8536 8548 8653
* 6464 8526
* 5802 8528
= 8656 7220
= 8528 1
* 8248 5
* 6464 17
= 8660 1
+ 222 69
+ 2041 452
= 8663 1
+ 5 69
+ 17 452
= 8666 25
refl 8665
law 8668
subst 8667 69 6319 7925 8669
= 8663 8049
refl 8662
law 8672
subst 8671 222 5 7114 8673
subst 8664 8665 8539 8670 8674
= 7201 7204
spec 5825 17 5826
spec 8676 5 8677
subst 8661 8662 8539 8675 8678
= 8528 7652
= 241 1
spec 3266 51 3267
= 1 6672
= 6672 1
= 6677 193
add0 17
law 8686
refl 8272
law 8688
subst 8685 8271 17 8687 8689
addS 17 0
law 8691
subst 8684 8272 168 8690 8692
refl 8266
law 8694
subst 8683 8266 168 8693 8695
subst 8681 8266 8248 8682 8696
refl 8526
law 8698
subst 8680 168 8248 8697 8699
subst 8658 8659 8539 8679 8700
refl 8655
law 8702
subst 8657 8526 8539 8701 8703
* 1 8528
= 8529 8705
subst 8706 241 6464 6690 8532
subst 8538 8655 8540 8704 8707
subst 8538 8540 8536 8654 8708
subst 8537 8527 8536 8709 8532
+ 5 6295
* 8248 8711
+ 17 6320
* 6464 8713
= 8714 1
+ 6319 8024
+ 8711 8716
+ 6297 8123
+ 8713 8718
= 8719 1
+ 6295 8716
+ 5 8721
+ 6320 8718
+ 17 8723
= 8724 25
= 8723 1
+ 6319 8560
+ 6320 8123
+ 6297 8728
= 8729 7716
refl 8727
law 8731
subst 8730 8560 8534 8564 8732
+ 6320 7716
+ 6297 7684
= 8734 8735
+ 6435 8
+ 6435 1
+ 5 8738
= 8737 8739
all 8740
spec 34 6295 1082
spec 8741 6319 8742
spec 8736 8024 8743
subst 8726 8727 8535 8733 8744
refl 8722
law 8746
subst 8725 8721 8535 8745 8747
+ 8713 1
+ 17 7684
= 8749 8750
spec 5559 6295 5560
spec 8751 8716 8752
subst 8720 8722 8536 8748 8753
* 51 8711
* 17 8711
+ 8755 8756
* 51 8713
* 112 8713
+ 8758 8759
= 8760 1
+ 8711 8756
+ 8713 8759
= 8763 8749
= 8759 1
+ 69 8159
* 112 6320
+ 452 8767
= 8768 1
+ 6319 8159
+ 6297 8767
= 8771 7716
= 8767 1
* 6319 112
spec 7790 112 7791
* 452 127
= 8776 6158
refl 8169
law 8778
subst 8777 69 6319 7925 8779
= 1 8776
spec 8067 112 8068
subst 8781 8169 8159 8782 8779
subst 8773 8169 8774 8780 8783
subst 8773 8774 8024 8775 8784
refl 8770
law 8786
subst 8772 8159 8024 8785 8787
+ 1 8767
= 8768 8789
refl 8766
law 8791
subst 8790 69 6319 7925 8792
subst 8769 8770 8716 8788 8793
* 112 25
+ 452 396
= 8795 8796
spec 6523 5 6524
spec 8797 6295 8798
subst 8765 8766 8716 8794 8799
refl 8762
law 8801
subst 8764 8756 8716 8800 8802
+ 1 8759
= 8760 8804
= 8758 1
+ 222 7827
* 51 6320
+ 2041 8808
= 8809 1
+ 5 7827
+ 17 8808
= 8812 25
spec 56 6295 1082
refl 8811
law 8815
subst 8813 7827 6295 8814 8816
+ 1 8808
= 8809 8818
refl 8807
law 8820
subst 8819 222 5 7114 8821
subst 8810 8811 8711 8817 8822
spec 7121 6295 7127
subst 8806 8807 8711 8823 8824
refl 8757
law 8826
subst 8805 8755 8711 8825 8827
subst 8761 8762 8717 8803 8828
spec 8676 8711 8677
subst 8715 8757 8717 8829 8830
subst 8715 8717 8536 8754 8831
* 8248 8379
* 6464 8370
= 8834 7201
= 8370 1
* 6464 5
* 5802 17
= 8838 1
+ 222 148
+ 2041 146
= 8841 1
+ 5 148
+ 17 146
= 8844 25
refl 8843
law 8846
subst 8845 148 6295 7054 8847
+ 1 146
= 8841 8849
refl 8840
law 8851
subst 8850 222 5 7114 8852
subst 8842 8843 8711 8848 8853
spec 7222 5 7223
subst 8839 8840 8711 8854 8855
= 8370 7652
refl 8379
law 8858
subst 8857 241 6464 6690 8859
subst 8836 8837 8711 8856 8860
refl 8833
law 8862
subst 8835 8379 8711 8861 8863
* 1 8370
= 8523 8865
refl 8517
law 8867
subst 8866 168 8248 8697 8868
subst 8525 8833 8712 8864 8869
subst 8525 8712 8536 8832 8870
subst 8525 8536 8527 8710 8871
subst 8525 8527 2067 8533 8872
subst 8524 8517 2067 8873 8868
* 2325 1
= 8875 8397
= 1 8520
= 8520 1
* 258 241
* 8879 2067
* 263 647
* 8881 2325
* 1 2325
= 8882 8883
* 263 1
= 8885 8454
spec 66 258 1082
spec 8886 241 8887
refl 8880
law 8889
subst 8884 8879 2067 8888 8890
= 1 8882
* 8881 1
* 263 657
= 8893 8894
* 270 5
* 8896 1
* 270 59
= 8897 8898
all 8899
spec 86 258 1082
spec 8900 241 8901
spec 8895 2067 8902
subst 8892 8880 8518 8903 8890
subst 8878 8880 8337 8891 8904
refl 8518
law 8906
subst 8877 8518 8337 8905 8907
refl 8338
law 8909
subst 8876 8337 8518 8908 8910
subst 8522 2067 8517 8874 8911
* 8370 1
* 2112 8913
* 8523 8885
= 8914 8915
* 5276 59
* 270 1
* 654 8918
= 8917 8919
all 8920
* 4408 59
* 802 70
= 8922 8923
all 8924
all 8925
spec 458 168 1082
spec 8926 258 8927
spec 8921 8379 8928
spec 8916 8380 8929
subst 8516 8519 8338 8912 8930
refl 8401
law 8932
subst 8515 8401 8338 8931 8933
refl 8395
law 8935
subst 8514 8338 8401 8934 8936
subst 8400 8403 8386 8512 8937
+ 8392 1
= 8393 8939
refl 8391
law 8941
subst 8940 8336 8339 1082 8942
subst 8394 8395 8386 8938 8943
+ 8372 1
* 2326 8945
+ 8392 8490
= 8946 8947
* 8360 8
+ 8361 8496
= 8949 8950
all 8951
spec 74 2068 1082
spec 8952 8381 8953
spec 8948 1 8954
subst 8389 8391 8386 8944 8955
mp 8387 8388 8956
intro 8957
mp 8378 8383 8958
intro 8959
mp 8369 1082 8960
intro 8961
gen 8962
mp 8342 8358 8963
intro 8964
dne 8965
mp 8335 1082 8966
intro 8967
gen 8968
mp 8227 8326 8969
intro 8970
dne 8971
mp 8224 1082 8972
intro 8973
gen 8974
mp 481 1082 8975
intro 8976
dne 8977
intro 8978
intro 8979
intro 8980
intro 8981
gen 8982
gen 8983
gen 8984
gen 8985
mp 504 8214 8986
intro 8987
* 6290 69
= 8989 1
* 112 83
* 112 69
* 127 8992
= 8993 1
* 112 6625
* 146 148
= 1 8996
spec 8595 70 8596
refl 454
law 8999
subst 8997 454 8995 8998 9000
= 8993 6166
= 8992 1
* 17 148
= 1 9004
= 9004 1
= 9004 70
refl 6625
law 9008
subst 9007 70 7652 7776 9009
subst 9006 8157 8020 8178 9010
subst 9005 6625 8020 9011 9009
* 17 64
= 8565 1
* 1 69
= 8574 59
refl 9015
law 9017
subst 9016 69 6319 7925 9018
* 7652 5
spec 7768 5 7769
* 70 5
= 8586 7652
refl 9022
law 9024
subst 9023 70 7652 7776 9025
= 1 8586
spec 7751 5 7781
subst 9027 9022 9013 9028 9025
subst 9014 9022 9020 9026 9029
subst 9014 9020 9015 9021 9030
subst 9014 9015 8020 9019 9031
= 8992 396
refl 83
law 9034
subst 9033 59 64 7744 9035
subst 9003 9013 8020 9032 9036
subst 9003 8020 6625 9012 9037
refl 8991
law 9039
subst 9002 83 6625 9038 9040
subst 8994 8995 454 9001 9041
spec 7028 59 7031
subst 8990 8991 454 9042 9043
gen 9044
gen 9045
gen 9046
gen 9047
mp 459 8988 9048
intro 9049
spec 441 1 1082
mp 387 9051 1082
* 168 1
* 17 7649
s 9054
= 9053 9055
imp 9056 89
all 9057
imp 9058 89
s 59
* 6 9060
= 9061 445
spec 9057 9060 1082
s 64
* 193 9064
* 1 1
* 1 9066
s 9067
= 9065 9068
subst 3963 5 193 1082 3965
s 6
* 6 5
s 9072
* 9071 9073
= 9074 1
+ 9066 9067
+ 9066 9076
+ 9066 9077
+ 1 9078
+ 1 9079
+ 1 9080
+ 51 9081
+ 51 9082
* 193 193
* 193 9084
s 9085
* 6 6
* 6 9087
s 9088
= 1 9089
= 9089 1
+ 9082 51
+ 443 444
+ 443 9093
+ 443 9094
+ 5 9095
+ 5 9096
+ 5 9097
+ 51 9098
+ 9099 51
= 9100 1
+ 9081 51
+ 51 9102
+ 9098 51
+ 51 9104
= 9105 216
= 9104 1
+ 51 9080
+ 1 9108
spec 7157 9080 7159
+ 9080 51
+ 1 9111
+ 9097 51
+ 5 9113
= 9114 8
= 9113 1
+ 51 9079
+ 1 9117
spec 7157 9079 7159
+ 9079 51
+ 1 9120
+ 9096 51
+ 5 9122
= 9123 8
= 9122 1
+ 51 9078
+ 1 9126
spec 7157 9078 7159
+ 9078 51
+ 1 9129
+ 9095 51
+ 5 9131
= 9132 8
= 9131 1
+ 51 9077
+ 9066 9135
+ 443 216
+ 443 1
+ 51 9138
= 9137 9139
+ 7649 8
+ 7649 1
+ 5 9142
= 9141 9143
all 9144
spec 34 9066 1082
spec 9145 51 9146
spec 9140 9077 9147
+ 9077 51
+ 9066 9149
+ 9094 51
+ 443 9151
= 9152 9138
= 9151 1
+ 51 9076
+ 9066 9155
spec 9140 9076 9147
+ 9076 51
+ 9066 9158
+ 9093 51
+ 443 9160
= 9161 9138
= 9160 1
+ 51 9067
+ 9066 9164
spec 9140 9067 9147
+ 9067 51
+ 9066 9167
+ 444 51
+ 443 9169
= 9170 9138
+ 444 1
+ 1 444
= 9172 9173
spec 15 9067 1082
spec 9174 51 9175
refl 9168
law 9177
subst 9171 9167 9164 9176 9178
+ 9093 1
+ 443 9172
= 9180 9181
+ 7649 5
+ 9183 1
= 9184 9141
all 9185
spec 23 9066 1082
spec 9186 9067 9187
spec 9182 51 9188
subst 9163 9168 9165 9179 9189
subst 9163 9165 9155 9166 9190
refl 9159
law 9192
subst 9162 9158 9155 9191 9193
+ 9094 1
+ 443 9180
= 9195 9196
spec 9186 9076 9187
spec 9197 51 9198
subst 9154 9159 9156 9194 9199
subst 9154 9156 9135 9157 9200
refl 9150
law 9202
subst 9153 9149 9135 9201 9203
+ 9095 1
+ 443 9195
= 9205 9206
spec 9186 9077 9187
spec 9207 51 9208
subst 9134 9150 9136 9204 9209
subst 9134 9136 9126 9148 9210
refl 9130
law 9212
subst 9133 9129 9126 9211 9213
+ 9096 1
+ 5 9205
= 9215 9216
spec 22 9078 5602
spec 9217 51 9218
subst 9125 9130 9127 9214 9219
subst 9125 9127 9117 9128 9220
refl 9121
law 9222
subst 9124 9120 9117 9221 9223
+ 9097 1
+ 5 9215
= 9225 9226
spec 22 9079 5602
spec 9227 51 9228
subst 9116 9121 9118 9224 9229
subst 9116 9118 9108 9119 9230
refl 9112
law 9232
subst 9115 9111 9108 9231 9233
+ 9098 1
+ 5 9225
= 9235 9236
spec 22 9080 5602
spec 9237 51 9238
subst 9107 9112 9109 9234 9239
subst 9107 9109 9082 9110 9240
refl 9103
law 9242
subst 9106 9102 9082 9241 9243
+ 9099 1
+ 51 9235
= 9245 9246
spec 7699 9081 7700
spec 9247 51 9248
subst 9101 9103 9083 9244 9249
s 9082
= 1 9100
+ 9082 0
s 9253
+ 9099 0
s 9255
= 9256 193
add0 9082
law 9258
refl 9254
law 9260
subst 9257 9253 9082 9259 9261
addS 9082 0
law 9263
subst 9101 9254 9251 9262 9264
refl 9092
law 9266
subst 9252 9092 9251 9265 9267
= 9089 193
= 9088 1
+ 1 9066
+ 1 9271
+ 51 9272
* 216 9273
+ 5 443
+ 5 9275
+ 51 9276
* 5821 9277
= 9278 1
+ 1 9077
+ 9273 9280
+ 5 9094
+ 9277 9282
= 9283 1
+ 9272 9280
+ 51 9285
+ 9276 9282
+ 51 9287
= 9288 216
= 9287 1
+ 9271 9280
+ 1 9291
+ 9275 9282
+ 5 9293
= 9294 8
= 9293 1
+ 9066 9280
+ 1 9297
+ 443 9282
+ 5 9299
= 9300 8
+ 443 8
+ 5 9138
= 9302 9303
spec 9145 1 9146
spec 9304 9077 9305
refl 9298
law 9307
subst 9301 9297 9079 9306 9308
+ 9275 1
= 9310 9303
spec 22 9066 5602
spec 9311 9280 9312
subst 9296 9298 9080 9309 9313
refl 9292
law 9315
subst 9295 9291 9080 9314 9316
+ 9276 1
+ 5 9310
= 9318 9319
spec 22 9271 5602
spec 9320 9280 9321
subst 9290 9292 9081 9317 9322
refl 9286
law 9324
subst 9289 9285 9081 9323 9325
+ 9277 1
+ 51 9318
= 9327 9328
spec 7699 9272 7700
spec 9329 9280 9330
subst 9284 9286 9082 9326 9331
* 51 9273
* 1 9273
+ 9333 9334
* 51 9277
* 5 9277
+ 9336 9337
= 9338 1
+ 9273 9334
+ 9277 9337
= 9341 9327
= 9337 1
* 1 9272
+ 52 9344
* 5 9276
+ 5653 9346
= 9347 1
+ 1 9344
+ 5 9346
= 9350 8
= 9346 1
* 1 9271
+ 9066 9353
* 5 9275
+ 443 9355
= 9356 9138
* 5 8
+ 443 59
= 9358 9359
spec 73 1 5707
spec 9360 9066 9361
refl 9354
law 9363
subst 9357 9353 9076 9362 9364
spec 9360 9271 9361
subst 9352 9354 9077 9365 9366
refl 9349
law 9368
subst 9351 9344 9077 9367 9369
+ 1 9346
= 9347 9371
refl 9345
law 9373
subst 9372 52 1 5715 9374
subst 9348 9349 9280 9370 9375
spec 5722 9272 5723
subst 9343 9345 9280 9376 9377
refl 9340
law 9379
subst 9342 9334 9280 9378 9380
+ 1 9337
= 9338 9382
= 9336 1
* 51 9272
+ 7824 9385
* 51 9276
+ 7824 9387
= 9388 1
+ 51 9385
+ 51 9387
= 9391 216
= 9387 1
* 51 9271
+ 55 9394
* 51 9275
+ 222 9396
= 9397 1
+ 1 9394
+ 5 9396
= 9400 8
= 9396 1
* 51 9066
+ 55 9403
* 51 443
+ 222 9405
= 9406 1
+ 1 9403
+ 5 9405
= 9409 8
spec 56 9066 1082
refl 9408
law 9412
subst 9410 9403 9066 9411 9413
+ 1 9405
= 9406 9415
refl 9404
law 9417
subst 9416 55 1 6225 9418
subst 9407 9408 9271 9414 9419
spec 7125 1 7126
spec 7124 9066 9421
subst 9402 9404 9271 9420 9422
refl 9399
law 9424
subst 9401 9394 9271 9423 9425
+ 1 9396
= 9397 9427
refl 9395
law 9429
subst 9428 55 1 6225 9430
subst 9398 9399 9272 9426 9431
spec 7124 9271 9421
subst 9393 9395 9272 9432 9433
refl 9390
law 9435
subst 9392 9385 9272 9434 9436
+ 1 9387
= 9388 9438
refl 9386
law 9440
subst 9439 7824 51 7839 9441
subst 9389 9390 9273 9437 9442
spec 7846 9272 7847
subst 9384 9386 9273 9443 9444
refl 9335
law 9446
subst 9383 9333 9273 9445 9447
subst 9339 9340 9281 9381 9448
spec 5825 1 5826
spec 5824 9273 9450
subst 9279 9335 9281 9449 9451
subst 9279 9281 9082 9332 9452
* 216 9084
* 5821 9087
= 9455 5822
= 9087 1
* 216 216
* 5821 5821
= 9459 1
+ 216 9271
spec 7698 9271 8292
* 1 216
+ 7844 9463
* 51 5821
* 5 5821
+ 9465 9466
= 9467 1
+ 216 9463
+ 5821 9466
= 9470 7697
= 9466 1
+ 52 9066
+ 5653 443
+ 1 443
= 9474 9475
refl 9473
law 9477
subst 9476 52 1 5715 9478
spec 5722 1 5723
subst 9472 9473 9271 9479 9480
refl 9469
law 9482
subst 9471 9463 9271 9481 9483
+ 1 9466
= 9467 9485
= 9465 1
+ 7824 222
= 9488 1
+ 51 55
+ 51 222
= 9491 216
refl 9490
law 9493
subst 9492 55 1 6225 9494
+ 1 222
= 9488 9496
refl 7845
law 9498
subst 9497 7824 51 7839 9499
subst 9489 9490 216 9495 9500
spec 7846 1 7847
subst 9487 7845 216 9501 9502
refl 9464
law 9504
subst 9486 7844 216 9503 9505
subst 9468 9469 9461 9484 9506
spec 5824 216 9450
subst 9460 9464 9461 9507 9508
subst 9460 9461 9273 9462 9509
* 216 193
* 5821 6
= 9512 5822
refl 9511
law 9514
subst 9513 193 216 8315 9515
* 1 6
= 9087 9517
refl 9084
law 9519
subst 9518 193 216 8315 9520
subst 9457 9511 9458 9516 9521
subst 9457 9458 9273 9510 9522
refl 9454
law 9524
subst 9456 9084 9273 9523 9525
* 1 9087
= 9088 9527
refl 9085
law 9529
subst 9528 193 216 8315 9530
subst 9270 9454 9274 9526 9531
subst 9270 9274 9082 9453 9532
refl 9086
law 9534
subst 9269 9085 9082 9533 9535
subst 9091 9251 9092 9268 9536
subst 9091 9092 9083 9250 9537
subst 9090 9086 9083 9538 9535
+ 51 216
+ 51 9271
* 9540 9541
+ 51 5821
+ 51 9275
* 9543 9544
= 9545 1
+ 1 9280
+ 51 9547
+ 9541 9548
+ 5 9282
+ 51 9550
+ 9544 9551
= 9552 1
+ 9271 9548
+ 51 9554
+ 9275 9551
+ 51 9556
= 9557 216
= 9556 1
+ 9066 9548
+ 1 9560
+ 443 9551
+ 5 9562
= 9563 8
= 9562 1
+ 9066 9547
+ 51 9566
+ 443 9550
+ 51 9568
= 9569 216
= 9568 1
spec 9304 9280 9305
subst 9571 9298 9080 9309 9572
refl 9567
law 9574
subst 9570 9566 9080 9573 9575
spec 9140 9547 9147
subst 9565 9567 9108 9576 9577
refl 9561
law 9579
subst 9564 9560 9108 9578 9580
spec 9311 9548 9312
subst 9559 9561 9109 9581 9582
subst 9559 9109 9082 9110 9583
refl 9555
law 9585
subst 9558 9554 9082 9584 9586
+ 9544 1
+ 51 9310
= 9588 9589
spec 7699 9271 7700
spec 9590 9548 9591
subst 9553 9555 9083 9587 9592
* 51 9541
* 216 9541
+ 9594 9595
* 51 9544
* 5821 9544
+ 9597 9598
= 9599 1
+ 9541 9595
+ 9544 9598
= 9602 9588
= 9598 1
+ 1 9076
+ 9541 9605
+ 5 9093
+ 9544 9607
= 9608 1
+ 9271 9605
+ 51 9610
+ 9275 9607
+ 51 9612
= 9613 216
= 9612 1
+ 9066 9605
+ 1 9616
+ 443 9607
+ 5 9618
= 9619 8
spec 9304 9076 9305
refl 9617
law 9622
subst 9620 9616 9280 9621 9623
spec 9311 9605 9312
subst 9615 9617 9547 9624 9625
refl 9611
law 9627
subst 9614 9610 9547 9626 9628
spec 9590 9605 9591
subst 9609 9611 9548 9629 9630
* 1 9541
+ 9594 9632
* 5 9544
+ 9597 9634
= 9635 1
+ 9541 9632
+ 9544 9634
= 9638 9588
= 9634 1
+ 52 9353
+ 5653 9355
= 9642 1
+ 1 9353
+ 5 9355
= 9645 8
refl 9644
law 9647
subst 9646 9353 9076 9362 9648
+ 1 9355
= 9642 9650
refl 9641
law 9652
subst 9651 52 1 5715 9653
subst 9643 9644 9605 9649 9654
spec 5722 9271 5723
subst 9640 9641 9605 9655 9656
refl 9637
law 9658
subst 9639 9632 9605 9657 9659
+ 1 9634
= 9635 9661
= 9597 1
+ 7824 9394
+ 7824 9396
= 9665 1
+ 51 9394
+ 51 9396
= 9668 216
refl 9667
law 9670
subst 9669 9394 9271 9423 9671
= 9665 9427
refl 9664
law 9674
subst 9673 7824 51 7839 9675
subst 9666 9667 9541 9672 9676
spec 7846 9271 7847
subst 9663 9664 9541 9677 9678
refl 9633
law 9680
subst 9662 9594 9541 9679 9681
subst 9636 9637 9606 9660 9682
spec 5824 9541 9450
subst 9604 9633 9606 9683 9684
subst 9604 9606 9548 9631 9685
refl 9601
law 9687
subst 9603 9595 9548 9686 9688
+ 1 9598
= 9599 9690
refl 9596
law 9692
subst 9691 9594 9541 9679 9693
subst 9600 9601 9549 9689 9694
* 9543 1
+ 55 5822
= 9696 9697
spec 5825 216 5826
spec 9698 9541 9699
subst 9546 9596 9549 9695 9700
subst 9546 9549 9083 9593 9701
* 193 1
s 9703
* 9540 9704
* 9543 9073
= 9706 9696
= 9073 1
+ 9271 51
+ 9275 51
= 9710 1
+ 51 9066
+ 1 9712
spec 7157 9066 7159
+ 9066 51
+ 1 9715
+ 443 51
+ 5 9717
= 9718 8
= 9138 9475
spec 15 9066 1082
spec 9720 51 9721
refl 9716
law 9723
subst 9719 9715 9712 9722 9724
spec 9311 51 9312
subst 9711 9716 9713 9725 9726
subst 9711 9713 9541 9714 9727
s 9271
= 1 9710
+ 9271 0
s 9731
+ 9275 0
s 9733
= 9734 193
add0 9271
law 9736
refl 9732
law 9738
subst 9735 9731 9271 9737 9739
addS 9271 0
law 9741
subst 9711 9732 9729 9740 9742
refl 9709
law 9744
subst 9730 9709 9729 9743 9745
= 9073 193
= 9072 1
* 216 1
* 5821 5
= 9750 1
+ 55 9066
+ 222 443
= 9753 9475
refl 9752
law 9755
subst 9754 55 1 6225 9756
spec 5824 1 9450
subst 9751 9752 9271 9757 9758
= 9072 64
refl 9703
law 9761
subst 9760 193 216 8315 9762
subst 9748 9749 9271 9759 9763
refl 9704
law 9765
subst 9747 9703 9271 9764 9766
subst 9708 9729 9709 9746 9767
subst 9708 9709 9541 9728 9768
refl 9705
law 9770
subst 9707 9704 9541 9769 9771
* 1 9073
= 9074 9773
s 193
= 9071 1
+ 216 51
+ 5821 51
= 9778 1
+ 51 8296
+ 51 8264
= 9781 216
refl 9780
law 9783
subst 9782 8296 216 8298 9784
spec 7698 51 8292
subst 9779 9780 9540 9785 9786
s 216
= 1 9778
+ 216 0
s 9790
+ 5821 0
s 9792
= 9793 193
add0 216
law 9795
refl 9791
law 9797
subst 9794 9790 216 9796 9798
addS 216 0
law 9800
subst 9779 9791 9788 9799 9801
refl 9777
law 9803
subst 9789 9777 9788 9802 9804
= 9071 193
refl 9775
law 9807
subst 9806 193 216 8315 9808
subst 9776 9788 9777 9805 9809
subst 9776 9777 9540 9787 9810
* 9775 9704
refl 9812
law 9813
subst 9774 9775 9540 9811 9814
subst 9075 9705 9542 9772 9815
subst 9075 9542 9083 9702 9816
subst 9075 9083 9086 9539 9817
subst 9069 193 5 9070 9818
mp 9062 9063 9819
intro 9820
mp 9059 1082 9821
intro 9822
gen 9823
mp 196 9052 9824
intro 9825
dne 9826
intro 9827
gen 9828
mp 451 9050 9829
intro 9830
spec 198 1 1082
= 0 1
imp 9833 89
imp 387 9834
spec 189 0 1082
spec 9835 1 9836
mp 387 9837 1082
subst 2550 1 0 1082 2552
mp 9833 9838 9839
intro 9840
mp 192 9832 9841
intro 9842
gen 9843
mp 442 9831 9844
intro 9845
= 8 241
imp 9847 89
all 9848
imp 9849 89
imp 9850 426
imp 387 9851
all 9852
imp 9853 430
imp 9854 89
imp 9855 89
imp 387 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 438 9861
all 9862
= 8 0
imp 9864 89
all 9865
imp 9866 89
imp 9867 426
imp 387 9868
all 9869
imp 9870 200
imp 9871 89
imp 9872 89
imp 387 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
ind 438
= 59 168
imp 9880 89
all 9881
imp 9882 89
imp 9867 9883
imp 387 9884
all 9885
imp 102 89
imp 9886 9887
imp 9888 89
imp 9889 89
imp 220 9890
imp 9891 89
spec 9876 193 1082
mp 220 1082 8229
= 216 0
imp 9895 89
all 9896
imp 9897 89
spec 181 0 1082
imp 108 387
imp 383 9900
all 9901
spec 125 51 1082
spec 9902 1 9903
spec 9901 0 9904
mp 387 9905 1082
mp 9867 9906 1082
mp 9898 9899 9907
intro 9908
dne 9909
intro 9910
intro 9911
gen 9912
mp 9886 1082 9913
mp 102 9914 4206
intro 9915
mp 9889 9894 9916
intro 9917
mp 9892 9893 9918
intro 9919
mp 9878 9879 9920
= 8 647
imp 9922 89
all 9923
imp 9924 89
imp 9925 426
imp 387 9926
all 9927
imp 721 89
imp 9928 9929
imp 9930 89
imp 9931 89
imp 387 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
* 5 168
= 216 9938
imp 9939 89
all 9940
imp 9941 89
* 17 241
= 59 9943
imp 9944 89
all 9945
imp 9946 89
imp 9850 9947
imp 387 9948
all 9949
= 113 9938
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 9950 9955
imp 9956 89
imp 9957 89
imp 9942 9958
imp 9959 89
spec 9935 9517 1082
= 216 168
imp 9962 89
all 9963
imp 9964 89
spec 394 1 1082
spec 393 6 9966
mp 387 9967 1082
spec 220 5 1082
mp 9965 9968 9969
mp 9942 1082 9970
= 1 168
imp 9972 89
= 70 112
imp 9974 89
all 9975
imp 9976 89
= 70 148
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
spec 407 1 1082
spec 406 5 9983
spec 9982 168 9984
imp 467 519
imp 387 9986
spec 9987 1 1082
mp 387 9988 1082
spec 409 17 2502
spec 209 168 2500
mp 9850 9991 1082
mp 9973 9992 1082
mp 330 9990 9993
mp 422 9989 9994
mp 426 9985 9995
mp 9947 1082 9996
intro 9997
= 64 9938
spec 9945 5 1082
= 7652 9943
subst 2550 1 168 1082 2552
* 1 241
= 331 10003
spec 66 168 1082
spec 10004 5 10005
subst 10001 168 1 10002 10006
mp 9999 10000 10007
intro 10008
mp 9947 1082 10009
intro 10010
mp 9973 9998 10011
intro 10012
dne 10013
intro 10014
intro 10015
gen 10016
mp 9950 1082 10017
= 8 9938
imp 10019 89
all 10020
imp 10021 89
spec 3258 1 3259
spec 5112 9517 10023
mp 121 10024 1082
spec 417 1 1082
spec 416 6 10026
mp 9965 10027 9969
mp 10022 10025 10028
mp 9954 10018 10029
intro 10030
mp 9957 9971 10031
intro 10032
mp 9960 9961 10033
intro 10034
intro 10035
mp 121 1082 1082
intro 10037
intro 10038
mp 431 1082 10039
intro 10040
dne 10041
mp 121 10036 10042
intro 10043
mp 429 1082 1082
intro 10045
intro 10046
mp 431 1082 10047
intro 10048
dne 10049
mp 429 10044 10050
intro 10051
mp 432 1082 1082
intro 10053
intro 10054
mp 434 1082 10055
intro 10056
dne 10057
mp 432 10052 10058
intro 10059
mp 434 1082 3457
intro 10061
dne 10062
mp 387 10060 10063
intro 10064
mp 435 10065 1082
mp 9937 1082 10066
intro 10067
gen 10068
mp 437 1082 10069
intro 10070
dne 10071
intro 10072
gen 10073
mp 9863 9921 10074
gen 10075
mp 440 9846 10076
intro 10077
+ 5656 1
= 10079 69
imp 10080 89
all 10081
imp 10082 89
= 25 5656
imp 10084 89
all 10085
imp 10086 89
= 113 6509
imp 10088 89
all 10089
imp 10090 89
+ 6509 1
= 10092 5
imp 10093 89
all 10094
imp 10095 89
imp 10096 121
imp 10091 10097
spec 5113 5653 5114
spec 10098 59 10099
= 5 5653
spec 4953 5653 4954
= 1 5656
refl 5653
law 10104
subst 10103 5653 5 5679 10105
mp 10101 10102 10106
mp 10087 10100 10107
= 10092 148
imp 10109 89
all 10110
imp 10111 89
imp 387 10112
imp 7348 10113
= 147 6520
imp 10115 89
all 10116
imp 10117 89
imp 108 10118
imp 5163 10119
all 10120
= 2970 112
imp 10122 89
all 10123
imp 10124 89
* 248 17
+ 10126 1
= 10127 148
imp 10128 89
all 10129
imp 10130 89
imp 108 10131
imp 10125 10132
all 10133
all 10134
spec 157 5 1082
spec 10135 5 10136
spec 10121 51 10137
spec 10114 1 10138
mp 3492 10139 3494
mp 387 10140 1082
mp 10083 10108 10141
intro 10142
gen 10143
gen 10144
mp 418 10078 10145
intro 10146
+ 8266 1
= 10148 8264
imp 10149 89
all 10150
imp 10151 89
= 6387 18
imp 10153 89
all 10154
imp 10155 89
imp 10156 5110
all 10157
spec 166 5 1082
spec 10158 1 10159
spec 164 51 10160
= 169 8264
imp 10162 89
all 10163
imp 10164 89
= 10148 168
imp 10166 89
all 10167
imp 10168 89
+ 6672 1
= 10170 241
imp 10171 89
all 10172
imp 10173 89
= 10170 5
imp 10175 89
all 10176
imp 10177 89
imp 3550 10178
imp 10174 10179
+ 5834 1
= 10181 17
imp 10182 89
all 10183
imp 10184 89
= 10181 5
imp 10186 89
all 10187
imp 10188 89
imp 108 10189
imp 10185 10190
all 10191
spec 125 8264 1082
spec 10192 6 10193
spec 10180 8296 10194
= 8264 6
imp 8268 10178
spec 110 8264 1082
spec 10197 6 10198
refl 6
law 10200
subst 9972 6 5821 8285 10201
subst 8268 5821 6 10202 8265
mp 10196 10199 10203
mp 10169 10195 10204
= 7 8264
imp 10206 89
all 10207
imp 10208 89
= 751 168
imp 10210 89
all 10211
imp 10212 89
imp 186 3550
imp 10213 10214
spec 3559 193 3560
spec 10215 8296 10216
mp 173 10217 1082
= 193 8296
imp 8295 186
spec 110 193 1082
spec 10220 8296 10221
subst 8299 8296 216 8298 8313
subst 8295 216 8296 10223 8315
mp 10219 10222 10224
mp 10209 10218 10225
mp 10165 10205 10226
mp 10152 10161 10227
intro 10228
gen 10229
gen 10230
mp 411 10147 10231
intro 10232
= 6166 452
imp 10234 89
all 10235
imp 10236 89
* 112 64
= 10238 69
spec 10235 64 1082
* 127 6319
= 10241 1
* 396 5
* 6520 17
= 10244 7652
refl 10243
law 10246
subst 10245 396 17 1082 10247
= 1 10244
spec 7029 1 7030
spec 6555 5 10250
subst 10249 10243 10238 10251 10247
subst 10242 10243 69 10248 10252
mp 10239 10240 10253
intro 10254
mp 10237 1082 10255
intro 10256
gen 10257
mp 399 1082 10258
intro 10259
dne 10260
intro 10261
gen 10262
gen 10263
gen 10264
mp 408 10233 10265
intro 10266
+ 7824 1
= 10268 69
imp 10269 89
all 10270
imp 10271 89
= 216 7824
imp 10273 89
all 10274
imp 10275 89
= 10268 5
imp 10277 89
all 10278
imp 10279 89
imp 10280 387
imp 10276 10281
spec 9902 7824 9903
spec 10282 59 10283
= 51 7824
= 51 1
imp 10286 387
spec 110 51 1082
spec 10287 7824 10288
= 1 7824
refl 7824
law 10291
subst 10290 7824 51 7839 10292
mp 10285 10289 10293
mp 10276 10284 10294
= 10268 148
imp 10296 89
all 10297
imp 10298 89
imp 387 10299
imp 581 10300
= 5182 6520
imp 10302 89
all 10303
imp 10304 89
imp 108 10305
imp 463 10306
all 10307
spec 5197 5 5198
spec 10308 51 10309
spec 10301 1 10310
mp 383 10311 1082
mp 387 10312 1082
mp 10272 10295 10313
intro 10314
intro 10315
gen 10316
gen 10317
mp 395 10267 10318
intro 10319
imp 359 89
all 10321
= 4224 17
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 702 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
* 193 5
spec 343 10333 1082
spec 10332 17 10334
imp 710 89
all 10336
imp 10337 89
spec 10336 1 1082
imp 4231 710
* 484 1
+ 10341 5
= 10342 258
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 1767 10347
imp 10348 89
imp 10349 1776
all 10350
= 352 263
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 350 10356
imp 10357 89
= 263 361
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 350 10363
imp 10364 89
imp 10358 10365
all 10366
all 10367
spec 372 112 1082
spec 10368 17 10369
spec 10351 5 10370
spec 10340 1 10371
mp 359 10372 1082
mp 368 10339 10373
intro 10374
mp 10338 1082 10375
intro 10376
gen 10377
mp 10322 10335 10378
intro 10379
dne 10380
gen 10381
gen 10382
gen 10383
mp 379 10320 10384
intro 10385
mp 358 1082 4347
intro 10387
dne 10388
mp 350 1082 10389
mp 356 1082 1082
intro 10391
intro 10392
mp 358 1082 10393
intro 10394
dne 10395
spec 252 1 1082
= 248 1
= 1 4360
subst 10399 352 127 1082 4371
subst 10398 352 361 4372 10400
mp 362 10397 10401
intro 10402
mp 254 1082 10403
intro 10404
gen 10405
mp 355 10396 10406
intro 10407
dne 10408
mp 365 10390 10409
intro 10410
intro 10411
gen 10412
gen 10413
gen 10414
gen 10415
mp 373 10386 10416
intro 10417
= 332 168
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 330 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 342 10428
all 10429
= 7 168
imp 10431 89
all 10432
imp 10433 89
+ 9053 5
= 10435 0
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10434 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
ind 342
+ 58 0
= 10447 0
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 220 10452
imp 10453 89
spec 10443 0 1082
* 193 0
+ 10456 0
= 10457 0
spec 10449 0 1082
* 6 0
+ 10460 0
= 10461 1
mul0 193
law 10463
add0 10456
law 10465
subst 10462 10456 0 10464 10466
mp 10458 10459 10467
intro 10468
mp 10451 9894 10469
intro 10470
mp 10454 10455 10471
intro 10472
mp 10445 10446 10473
+ 657 5
= 10475 241
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 7322 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
mp 336 1082 1082
intro 10486
intro 10487
mp 338 1082 10488
intro 10489
dne 10490
+ 4412 5
= 10492 647
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 1002 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
= 6 241
imp 10503 89
s 168
+ 10505 1
= 10506 647
imp 10507 89
all 10508
imp 10509 89
+ 657 168
= 10511 241
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10510 10516
imp 10517 89
spec 10500 6 1082
imp 8263 89
= 2383 5
imp 10521 89
all 10522
imp 10523 89
imp 10520 10524
imp 3550 10525
spec 210 6 1082
spec 10526 241 10527
mp 3500 10528 1082
mp 10504 10529 1082
mp 10510 1082 10530
+ 331 6
= 10532 168
spec 10513 1 1082
+ 654 168
= 10535 1
s 332
s 4394
= 10538 193
refl 10537
law 10540
subst 10539 332 17 1082 10541
addS 331 5
law 10543
subst 10536 10537 168 10542 10544
mp 10533 10534 10545
intro 10546
mp 10515 10531 10547
intro 10548
mp 10518 10519 10549
intro 10550
mp 10502 1082 10551
intro 10552
+ 657 0
= 10554 241
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 5171 10559
imp 10560 89
spec 10500 0 1082
spec 220 112 1082
mp 5171 1082 10563
* 241 193
+ 10565 0
= 10566 168
spec 10556 193 1082
+ 4842 0
= 10569 1
+ 331 241
= 4682 1
+ 64 1
+ 64 168
= 10573 10574
= 1 647
subst 9972 6 241 1082 10201
refl 241
law 10578
subst 10576 241 6 10577 10579
+ 58 6
refl 10581
law 10582
subst 10575 6 241 10580 10583
subst 10572 10532 168 10545 10584
mulS 241 1
law 10586
add0 10565
law 10588
subst 10570 10565 10571 10587 10589
subst 10570 10571 168 10585 10590
mp 10567 10568 10591
intro 10592
mp 10558 10564 10593
intro 10594
mp 10561 10562 10595
intro 10596
mp 10502 1082 10597
intro 10598
mp 10504 10553 10599
intro 10600
dne 10601
mp 10502 1082 10602
intro 10603
gen 10604
mp 335 10491 10605
intro 10606
dne 10607
intro 10608
mp 338 1082 4571
intro 10610
dne 10611
mp 330 10609 10612
mp 10485 1082 10613
intro 10614
gen 10615
mp 341 1082 10616
intro 10617
dne 10618
intro 10619
gen 10620
mp 10430 10474 10621
gen 10622
mp 344 10418 10623
intro 10624
= 0 229
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 227 10630
imp 10631 89
= 0 250
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 247 10637
imp 10638 89
* 1333 1333
+ 10640 248
s 10641
* 10642 258
s 10643
= 7 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 5
= 263 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
= 0 290
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 288 10662
imp 10663 89
imp 10664 89
imp 10657 10665
imp 10666 89
imp 10667 89
imp 10639 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 240 10676
all 10677
imp 10678 89
imp 10632 10679
imp 10680 89
imp 10681 89
imp 10632 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
spec 321 0 1082
* 51 0
s 10689
= 216 10690
imp 10691 89
all 10692
imp 10693 89
* 1 10690
+ 10695 0
= 0 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10694 10701
imp 10702 89
* 241 0
s 10704
= 169 10705
imp 10706 89
all 10707
imp 10708 89
* 1 10705
+ 10710 17
= 0 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10709 10716
imp 10717 89
* 282 0
s 10719
= 281 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 18
= 0 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
imp 10733 89
imp 886 10734
imp 10735 89
imp 10736 89
imp 10718 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 240 10745
all 10746
imp 10747 89
imp 10703 10748
imp 10749 89
imp 10750 89
imp 10703 10751
imp 10752 89
spec 10685 0 1082
spec 220 10689 1082
mp 10694 1082 10755
* 0 10690
+ 10757 0
= 0 10758
spec 10698 0 1082
= 1 10758
= 10758 1
+ 0 0
add0 0
law 10764
= 10758 8301
= 10757 1
* 0 51
spec 49 51 1082
= 10757 48
= 10690 193
mul0 51
law 10772
refl 10690
law 10774
subst 10771 10689 0 10773 10775
refl 10757
law 10777
subst 10770 10690 51 10776 10778
subst 10767 10768 0 10769 10779
refl 10758
law 10781
subst 10766 10757 0 10780 10782
subst 10762 10763 0 10765 10783
subst 10761 10758 0 10784 10782
mp 10759 10760 10785
intro 10786
mp 10700 10756 10787
intro 10788
mp 10703 1082 10789
mp 10747 10790 7310
intro 10791
mp 10750 10790 10792
intro 10793
mp 10753 10754 10794
intro 10795
mp 10687 10688 10796
intro 10797
gen 10798
gen 10799
gen 10800
mp 326 10625 10801
intro 10802
imp 97 220
spec 175 0 1082
spec 10804 1 10805
mp 97 10806 7304
gen 10807
mp 221 10803 10808
intro 10809
spec 3559 1 3560
spec 7298 5 10811
spec 3932 1 3933
mp 108 10813 1082
mp 187 10814 1082
mp 186 10812 10815
mp 204 10816 1082
mp 3541 3542 10817
intro 10818
dne 10819
intro 10820
intro 10821
gen 10822
gen 10823
mp 215 10810 10824
intro 10825
mp 192 9832 1082
= 648 112
imp 10828 89
all 10829
imp 10830 89
spec 10829 1 1082
+ 647 5
= 10833 1
= 1 133
refl 135
law 10836
subst 10835 135 17 1082 10837
subst 5470 17 135 10838 5477
= 10833 128
+ 51 3265
+ 112 193
+ 127 6
= 1 10843
= 10843 1
+ 112 216
+ 127 5821
= 10847 1
+ 51 113
+ 51 3075
= 10850 216
spec 6059 1 6060
refl 10849
law 10853
subst 10851 113 3265 10852 10854
+ 127 216
+ 51 128
= 10856 10857
spec 6071 51 6072
spec 10858 1 10859
subst 10848 10849 10841 10855 10860
= 10843 128
refl 10842
law 10863
subst 10862 193 216 8315 10864
subst 10845 10846 10841 10861 10865
subst 10844 10842 10841 10866 10864
+ 6464 1
+ 5802 5
= 10869 1
+ 5802 1
= 10871 10857
spec 7699 112 7700
spec 10872 1 10873
subst 10870 10849 10841 10855 10874
= 10833 13
refl 751
law 10877
subst 10876 241 6464 6690 10878
subst 10834 10868 10841 10875 10879
subst 10834 10841 10842 10867 10880
subst 10840 193 5 9070 10881
subst 10834 135 17 10839 10882
mp 7293 10832 10883
intro 10884
mp 10831 1082 10885
intro 10886
gen 10887
mp 196 10827 10888
intro 10889
dne 10890
mp 7296 1082 10891
intro 10892
= 112 1
= 112 113
= 1 6676
refl 8271
law 10897
subst 10896 8271 17 8687 10898
subst 10895 0 1 9839 10899
subst 10894 25 5 1082 10900
mp 37 1082 10901
intro 10902
dne 10903
mp 7296 1082 10904
intro 10905
mp 192 10893 10906
intro 10907
dne 10908
mp 7296 1082 10909
intro 10910
gen 10911
mp 107 1082 10912
intro 10913
dne 10914
intro 10915
intro 10916
gen 10917
gen 10918
mp 211 10826 10919
intro 10920
imp 186 89
= 8 168
imp 10923 89
all 10924
imp 10925 89
imp 10922 10926
all 10927
imp 206 10928
all 10929
imp 97 89
imp 10931 9867
all 10932
ind 206
mp 97 1082 7304
intro 10935
dne 10936
intro 10937
gen 10938
mp 10933 10934 10939
= 25 241
imp 10941 89
all 10942
imp 10943 89
spec 175 1 1082
spec 174 17 10945
imp 9929 467
spec 10947 1 1082
= 648 6
imp 10949 89
all 10950
imp 10951 89
imp 721 10952
spec 175 17 1082
spec 10953 1 10954
mp 121 10955 1082
subst 2431 193 5 9070 10956
mp 7296 1082 10957
intro 10958
mp 430 10948 10959
mp 422 10946 10960
subst 9925 193 5 9070 10961
mp 10944 1082 10962
intro 10963
gen 10964
mp 196 10827 10965
intro 10966
dne 10967
mp 10926 1082 10968
intro 10969
spec 97 6 1082
subst 9850 0 1 9839 10971
mp 10926 1082 10972
intro 10973
mp 192 10970 10974
intro 10975
dne 10976
intro 10977
gen 10978
intro 10979
gen 10980
mp 10930 10940 10981
mp 207 10921 10982
intro 10983
= 193 0
imp 10985 89
= 6 193
imp 10987 89
all 10988
imp 10989 89
imp 10986 10990
imp 198 10991
all 10992
= 0 0
imp 10994 89
= 0 193
imp 10996 89
all 10997
imp 10998 89
imp 10995 10999
ind 198
refl 0
law 11002
mp 10994 1082 11003
intro 11004
dne 11005
intro 11006
mp 11000 11001 11007
= 193 193
spec 10988 1 1082
refl 193
law 11011
mp 11009 11010 11012
intro 11013
intro 11014
intro 11015
gen 11016
mp 10993 11008 11017
mp 199 10984 11018
intro 11019
mp 186 10812 1082
spec 110 1 1082
spec 109 5 11022
subst 3963 5 1 1082 3965
mp 2550 11023 11024
mp 204 11021 11025
mp 3541 3542 11026
intro 11027
intro 11028
gen 11029
gen 11030
mp 190 11020 11031
intro 11032
nz 1
law 11034
+ 5 193
= 11036 8269
+ 1 6
= 11038 8301
= 6 0
imp 11039 11040
+ 1 168
= 11042 13
= 168 5
imp 11043 11044
all 11045
spec 46 193 1082
spec 11046 0 11047
spec 11041 5 11048
+ 17 6
= 11050 1
= 1 8271
refl 8269
law 11053
subst 11052 8269 5 8275 11054
subst 8247 5 8269 11055 1082
+ 17 5821
= 11057 1
+ 17 216
= 11059 8257
spec 5912 51 5913
spec 11060 1 11061
subst 11058 7156 8244 8255 11062
= 11050 25
refl 11036
law 11065
subst 11064 193 216 8315 11066
subst 11051 7155 8244 11063 11067
subst 11051 8244 7 8290 11068
subst 11051 7 8269 11056 11069
mp 11037 11049 11070
mp 10985 11035 11071
mp 89 1082 11072
intro 11073
gen 11074
mp 179 1082 11075
intro 11076
dne 11077
intro 11078
gen 11079
mp 182 11033 11080
intro 11081
spec 10211 1 1082
+ 241 5
= 11084 193
= 1 135
refl 25
law 11087
subst 11086 25 5 1082 11088
subst 3963 5 25 11089 3965
= 11084 1
+ 51 42
s 25
= 1 2291
= 2291 1
+ 42 51
+ 5 112
+ 11097 51
= 11098 1
+ 1 8248
spec 7157 17 7159
+ 1 8266
+ 5 6672
= 11103 8
refl 11102
law 11105
subst 11104 8266 8248 8682 11106
+ 11097 1
= 11108 5910
spec 22 17 5602
spec 11109 51 11110
subst 11099 11102 11100 11107 11111
subst 11099 11100 11092 11101 11112
s 42
= 1 11098
+ 42 0
s 11116
+ 11097 0
s 11118
= 11119 193
add0 42
law 11121
refl 11117
law 11123
subst 11120 11116 42 11122 11124
addS 42 0
law 11126
subst 11099 11117 11114 11125 11127
refl 11096
law 11129
subst 11115 11096 11114 11128 11130
= 2291 193
spec 3266 1 3267
refl 11093
law 11134
subst 11132 25 42 11133 11135
subst 11095 11114 11096 11131 11136
subst 11095 11096 11092 11113 11137
subst 11094 11093 11092 11138 11135
+ 6464 5
= 11140 1
+ 51 135
= 11142 216
refl 8257
law 11144
subst 11143 25 42 11133 11145
= 10868 10849
spec 7699 17 7700
spec 11147 1 11148
subst 11141 8257 11092 11146 11149
= 11084 13
refl 169
law 11152
subst 11151 168 8248 8697 11153
subst 11091 8256 11092 11150 11154
subst 11091 11092 11093 11139 11155
subst 11085 25 5 11090 11156
mp 170 11083 11157
intro 11158
mp 10213 1082 11159
intro 11160
gen 11161
mp 107 1082 11162
intro 11163
dne 11164
intro 11165
gen 11166
gen 11167
mp 176 11082 11168
intro 11169
spec 130 1 1082
+ 113 5
= 11172 18
= 6387 113
= 3075 112
imp 11174 11175
= 2918 8
= 2917 5
imp 11177 11178
all 11179
spec 40 113 1082
spec 11180 17 11181
spec 11176 5 11182
+ 3075 17
= 11184 1
+ 1 11097
+ 133 5
= 1 11187
= 11187 1
+ 17 127
+ 11190 5
= 11191 1
+ 5 3265
spec 32 112 5928
+ 17 3075
= 11195 25
refl 5910
law 11197
subst 11196 113 3265 10852 11198
+ 11190 1
+ 17 128
= 11200 11201
spec 5559 112 5560
spec 11202 1 11203
subst 11192 5910 11193 11199 11204
subst 11192 11193 11186 11194 11205
= 11187 13
spec 6059 5 6060
refl 159
law 11209
subst 11207 135 11097 11208 11210
subst 11189 11108 11186 11206 11211
subst 11188 159 11186 11212 11210
+ 3265 5
+ 5 127
+ 11215 17
= 11216 1
+ 1 135
+ 5 133
= 11219 8
refl 11218
law 11221
subst 11220 135 11097 11208 11222
+ 11215 1
= 11224 6080
spec 22 112 5602
spec 11225 5 11226
subst 11217 11218 11186 11223 11227
= 11184 42
refl 11172
law 11230
subst 11229 113 3265 10852 11231
subst 11185 11214 11186 11228 11232
subst 11185 11186 159 11213 11233
subst 11185 159 18 1082 11234
mp 11173 11183 11235
mp 114 11171 11236
intro 11237
mp 132 1082 11238
intro 11239
gen 11240
mp 162 1082 11241
intro 11242
dne 11243
intro 11244
gen 11245
gen 11246
gen 11247
mp 167 11170 11248
intro 11249
* 248 112
+ 11251 1
= 11252 146
imp 11253 89
all 11254
imp 11255 89
* 258 127
+ 11257 1
= 11258 11251
imp 11259 89
all 11260
imp 11261 89
+ 6295 6166
+ 11251 11263
= 11264 146
spec 11260 11263 1082
+ 6320 64
+ 11257 11267
= 11268 6813
= 1 5441
refl 563
law 11271
subst 11270 563 127 1082 11272
subst 4362 127 563 11273 4364
* 5441 5
+ 6320 11275
+ 11257 11276
* 5441 1
= 11277 11278
= 1 3075
refl 113
law 11281
subst 11280 113 17 1082 11282
subst 5470 17 113 11283 5477
= 11277 1
+ 6295 6435
+ 5483 11286
+ 64 11287
* 563 113
* 5441 3075
= 1 11290
= 11290 1
+ 5 248
* 11293 3265
+ 17 258
* 11295 11215
= 11296 1
+ 64 6295
+ 5483 6435
+ 11298 11299
+ 6319 6320
* 127 258
+ 5502 11302
+ 11301 11303
= 11304 1
+ 6295 11299
+ 64 11306
+ 6320 11303
+ 6319 11308
= 11309 6338
+ 6320 5529
+ 5502 7684
= 11311 11312
spec 8741 5483 8742
spec 11313 6435 11314
refl 11307
law 11316
subst 11310 11306 11287 11315 11317
+ 11301 1
+ 6319 7684
= 11319 11320
spec 6455 6295 6456
spec 11321 11299 11322
subst 11305 11307 11288 11318 11323
* 5 3265
* 248 3265
+ 11325 11326
* 17 11215
* 258 11215
+ 11328 11329
= 11330 1
+ 11298 11326
+ 11301 11329
= 11333 11319
= 11329 1
+ 5818 11251
+ 6139 11257
= 11337 1
+ 5483 11251
+ 5502 11257
= 11340 5529
spec 6146 112 6147
refl 11339
law 11343
subst 11341 11251 6435 11342 11344
+ 1 11257
= 11337 11346
refl 11336
law 11348
subst 11347 5818 5483 6148 11349
subst 11338 11339 11299 11345 11350
* 258 8
+ 6139 6145
= 11352 11353
* 263 8
* 263 5
+ 11356 8885
= 11355 11357
all 11358
spec 74 248 1082
spec 11359 1 11360
spec 11354 112 11361
subst 11335 11336 11299 11351 11362
refl 11332
law 11364
subst 11334 11326 11299 11363 11365
+ 1 11329
= 11330 11367
= 11328 1
+ 59 6295
+ 69 6320
= 11371 8561
refl 11370
law 11373
subst 11372 59 64 7744 11374
spec 5670 1 5671
spec 72 112 11376
subst 11369 11370 11298 11375 11377
refl 11327
law 11379
subst 11368 11325 11298 11378 11380
subst 11331 11332 11300 11366 11381
* 11295 1
+ 70 6145
= 11383 11384
* 135 1
+ 396 59
= 11386 11387
all 11388
spec 80 5 1082
spec 11389 248 11390
spec 11385 3265 11391
subst 11297 11327 11300 11382 11392
subst 11297 11300 11288 11324 11393
* 11293 113
* 11295 3075
= 11396 11383
refl 11395
law 11398
subst 11397 113 3265 10852 11399
* 1 3075
= 11290 11401
spec 5764 5 5765
refl 11289
law 11404
subst 11402 563 11293 11403 11405
subst 11292 11395 11294 11400 11406
subst 11292 11294 11288 11394 11407
subst 11291 11289 11288 11408 11405
+ 5483 6295
+ 64 11410
+ 6435 11411
+ 5502 6320
+ 6319 11413
+ 11302 11414
= 11415 1
+ 6435 11410
+ 64 11417
+ 11302 11413
+ 6319 11419
= 11420 6338
= 11419 1
+ 6435 6295
+ 5483 11423
+ 11302 6320
+ 5502 11425
= 11426 5529
+ 11302 1
+ 1 11302
= 11428 11429
spec 15 6435 1082
spec 11430 6295 11431
refl 11424
law 11433
subst 11427 11423 11286 11432 11434
+ 11302 5529
+ 5502 11428
= 11436 11437
* 248 263
+ 11439 8
+ 11439 1
+ 5 11441
= 11440 11442
all 11443
spec 34 6435 1082
spec 11444 5483 11445
spec 11438 6295 11446
subst 11422 11424 11287 11435 11447
refl 11418
law 11449
subst 11421 11417 11287 11448 11450
+ 11302 6338
+ 6319 11428
= 11452 11453
spec 11444 64 11445
spec 11454 11410 11455
subst 11416 11418 11288 11451 11456
* 563 1
+ 6295 11458
+ 6435 11459
+ 11302 11276
= 11461 11428
= 11276 1
+ 64 5483
+ 6295 11464
+ 6319 5502
+ 6320 11466
= 11467 1
+ 6295 5483
+ 64 11469
+ 6320 5502
+ 6319 11471
= 11472 6338
spec 8562 5483 8563
refl 11470
law 11475
subst 11473 11469 11410 11474 11476
+ 6320 6338
= 11478 11320
spec 8741 64 8742
spec 11479 5483 11480
subst 11468 11470 11411 11477 11481
= 11276 7684
= 11275 1
* 11293 1
* 11295 5
= 11486 1
+ 59 5818
+ 69 6139
= 11489 1
+ 64 5818
+ 6319 6139
= 11492 6338
refl 11491
law 11494
subst 11493 5818 5483 6148 11495
= 11489 6152
refl 11488
law 11498
subst 11497 59 64 7744 11499
subst 11490 11491 11464 11496 11500
spec 11385 1 11391
subst 11487 11488 11464 11501 11502
= 11275 64
refl 11458
law 11505
subst 11504 563 11293 11403 11506
subst 11484 11485 11464 11503 11507
refl 11459
law 11509
subst 11483 11458 11464 11508 11510
subst 11463 11465 11411 11482 11511
refl 11460
law 11513
subst 11462 11459 11411 11512 11514
+ 1 11276
= 11277 11516
+ 11251 11459
refl 11518
law 11519
subst 11517 11251 6435 11342 11520
subst 11285 11460 11412 11515 11521
subst 11285 11412 11288 11457 11522
subst 11285 11288 11289 11409 11523
subst 11279 113 17 11284 11524
subst 11269 563 127 11274 11525
mp 11265 11266 11526
intro 11527
mp 11262 1082 11528
intro 11529
gen 11530
mp 116 1082 11531
intro 11532
dne 11533
mp 11256 1082 11534
intro 11535
gen 11536
mp 131 1082 11537
intro 11538
dne 11539
intro 11540
intro 11541
gen 11542
gen 11543
gen 11544
gen 11545
mp 158 11250 11546
intro 11547
+ 1333 1
= 11549 133
imp 11550 89
all 11551
imp 11552 89
+ 258 127
+ 11554 1
= 11555 1333
imp 11556 89
all 11557
imp 11558 89
+ 1333 8
= 11560 133
spec 11557 8 1082
+ 11554 18
= 11563 3265
+ 5441 1
= 11563 11565
= 11563 1
+ 112 248
+ 5 11568
+ 1 11569
+ 563 113
+ 5441 3075
= 1 11572
= 11572 1
+ 11293 3265
+ 11295 11215
= 11576 1
+ 1 11568
+ 5 11578
spec 32 11568 5928
+ 248 3265
+ 5 11581
+ 258 11215
+ 17 11583
= 11584 25
= 11583 1
+ 1 1333
+ 5 11554
= 11588 8
spec 5764 112 5765
refl 11587
law 11591
subst 11589 1333 11568 11590 11592
+ 258 8
+ 5 2982
= 11594 11595
+ 263 8
+ 5 2997
= 11597 11598
all 11599
spec 34 248 1082
spec 11600 1 11601
spec 11596 112 11602
subst 11586 11587 11578 11593 11603
refl 11582
law 11605
subst 11585 11581 11578 11604 11606
+ 11295 1
+ 17 2982
= 11608 11609
spec 5559 248 5560
spec 11610 3265 11611
subst 11577 11582 11579 11607 11612
subst 11577 11579 11570 11580 11613
+ 11293 113
+ 11295 3075
= 11616 11608
refl 11615
law 11618
subst 11617 113 3265 10852 11619
+ 1 3075
= 11572 11621
refl 11571
law 11623
subst 11622 563 11293 11403 11624
subst 11574 11615 11575 11620 11625
subst 11574 11575 11570 11614 11626
subst 11573 11571 11570 11627 11624
+ 11568 13
+ 127 258
+ 11630 5611
= 11631 1
+ 1 11293
+ 112 11633
+ 5 11295
+ 127 11635
= 11636 1
+ 112 11293
+ 1 11638
+ 127 11295
+ 5 11640
= 11641 8
+ 127 25
= 11643 11201
spec 6071 5 6072
spec 11644 248 11645
refl 11639
law 11647
subst 11642 11638 11569 11646 11648
spec 6081 11293 6082
subst 11637 11639 11570 11649 11650
+ 248 13
+ 112 11652
+ 258 5611
+ 127 11654
= 11655 128
= 11654 1
+ 1 563
+ 5 5441
= 11659 8
refl 11658
law 11661
subst 11660 563 11293 11403 11662
spec 11596 5 11602
subst 11657 11658 11633 11663 11664
refl 11653
law 11666
subst 11656 11652 11633 11665 11667
+ 11630 1
+ 127 2982
= 11669 11670
+ 563 1
= 11672 6068
all 11673
spec 23 112 1082
spec 11674 248 11675
spec 11671 13 11676
subst 11632 11653 11634 11668 11677
subst 11632 11634 11570 11651 11678
+ 11568 8
+ 11630 18
= 11681 11669
refl 11680
law 11683
subst 11682 8 13 5870 11684
+ 1 18
= 11563 11686
refl 11560
law 11688
subst 11687 1333 11568 11590 11689
subst 11567 11680 11629 11685 11690
subst 11567 11629 11570 11679 11691
subst 11567 11570 11571 11628 11692
subst 11566 113 17 11284 11693
subst 11564 563 127 11274 11694
mp 11561 11562 11695
intro 11696
mp 11559 1082 11697
intro 11698
gen 11699
mp 116 1082 11700
intro 11701
dne 11702
mp 11553 1082 11703
intro 11704
gen 11705
mp 131 1082 11706
intro 11707
dne 11708
intro 11709
intro 11710
gen 11711
gen 11712
gen 11713
gen 11714
mp 145 11548 11715
intro 11716
= 6079 17
spec 10123 8 1082
+ 248 18
= 11720 1
= 11720 13
= 1 2917
subst 11723 3075 112 1082 3082
refl 112
law 11725
subst 7487 112 3075 11724 11726
+ 1 11215
+ 2917 5
= 1 11729
= 11729 1
+ 3262 5
= 11732 1
+ 5 4396
spec 32 127 5928
+ 17 563
= 11736 25
spec 5835 1 5836
refl 6080
law 11739
subst 11737 128 4396 11738 11740
+ 3262 1
+ 17 2970
= 11742 11743
spec 5559 127 5560
spec 11744 1 11745
subst 11733 6080 11734 11741 11746
subst 11733 11734 11728 11735 11747
= 11729 13
spec 5835 5 5836
refl 6387
law 11751
subst 11749 3075 11215 11750 11752
subst 11731 11224 11728 11748 11753
subst 11730 6387 11728 11754 11752
+ 127 13
+ 248 5611
= 11757 1
+ 5 2917
= 11759 8
refl 11621
law 11761
subst 11760 3075 11215 11750 11762
all 11596
spec 34 127 1082
spec 11764 1 11765
spec 6070 5 11766
subst 11758 11621 11728 11763 11767
= 11720 2970
refl 6079
law 11770
subst 11769 8 13 5870 11771
subst 11721 11756 11728 11768 11772
subst 11721 11728 6387 11755 11773
subst 11722 3075 112 11727 11774
subst 11721 113 17 11284 11775
mp 11718 11719 11776
intro 11777
mp 10125 1082 11778
intro 11779
gen 11780
mp 116 1082 11781
intro 11782
dne 11783
mp 5110 1082 11784
intro 11785
gen 11786
mp 116 1082 11787
intro 11788
dne 11789
intro 11790
intro 11791
gen 11792
gen 11793
gen 11794
mp 126 11717 11795
intro 11796
= 8269 1
spec 106 0 1082
= 8271 1
subst 11800 5 1 1082 8275
mp 11798 11799 11801
intro 11802
intro 11803
gen 11804
gen 11805
mp 111 11797 11806
intro 11807
= 8296 193
spec 100 51 1082
= 1 6
subst 11811 193 216 8315 11012
subst 8300 216 193 11812 8298
mp 11809 11810 11813
intro 11814
gen 11815
mp 103 11808 11816
intro 11817
spec 95 1 1082
spec 3 1 1082
mp 3 11819 11820
intro 11821
gen 11822
mp 98 11818 11823
intro 11824
= 8301 1
spec 90 0 1082
mp 11826 11827 8305
intro 11828
gen 11829
mp 93 11825 11830
intro 11831
* 69 193
* 5 193
* 17 11834
= 11833 11835
imp 84 11836
all 11837
* 59 0
* 1 0
* 5 11840
= 11839 11841
ind 84
* 69 0
= 11844 1
* 5 0
* 17 0
= 11847 70
= 1 11846
mul0 1
law 11850
refl 11840
law 11852
subst 11849 11840 0 11851 11853
refl 11846
law 11855
subst 11848 0 11840 11854 11856
= 1 11847
mul0 5
law 11859
subst 11858 11846 0 11860 11856
subst 9833 11846 11841 11857 11861
mul0 59
law 11863
subst 11845 0 11841 11862 11864
mp 11842 11843 11865
* 452 6
= 11867 1
+ 82 69
* 452 5
+ 11870 452
= 11871 1
+ 83 69
+ 8992 452
= 11874 1
+ 59 5
* 17 11876
+ 69 17
* 112 11878
= 11879 396
* 17 6
= 1 11881
mulS 5 1
law 11883
refl 11834
law 11885
subst 11882 11834 11876 11884 11886
refl 11877
law 11888
subst 11880 11876 11834 11887 11889
= 1 11879
+ 69 1
* 112 11892
+ 8992 396
= 11893 11894
spec 6523 59 6524
spec 11895 5 11896
subst 11891 11877 11873 11897 11889
subst 11875 11877 11835 11890 11898
= 11871 8049
refl 11869
law 11901
subst 11900 82 83 1082 11902
subst 11872 11873 11835 11899 11903
mulS 69 1
law 11905
subst 11868 11869 11835 11904 11906
intro 11907
gen 11908
mp 11838 11866 11909
gen 11910
gen 11911
mp 87 11832 11912
intro 11913
* 1823 5
= 11915 1
* 1 18
* 5 1823
= 11918 1
+ 7652 64
+ 6295 6319
= 11921 1
+ 70 64
+ 148 6319
+ 148 1
= 11924 11925
spec 66 1 1082
spec 65 5 11927
refl 11923
law 11929
subst 11926 64 59 11928 11930
+ 1 6319
= 11921 11932
spec 65 17 11927
refl 11920
law 11935
subst 11933 7652 70 11934 11936
subst 11922 11923 77 11931 11937
* 5 113
+ 6295 59
= 11939 11940
spec 73 17 5707
spec 11941 5 11942
subst 11919 11920 77 11938 11943
* 1823 1
* 1 1823
= 11945 11946
spec 66 18 1082
spec 11947 1 11948
subst 11916 11917 77 11944 11949
gen 11950
gen 11951
gen 11952
mp 81 11914 11953
intro 11954
* 17 11036
* 17 193
+ 69 11957
= 11956 11958
imp 72 11959
all 11960
* 5 8301
+ 59 11846
= 11962 11963
ind 72
* 17 8269
= 11966 1
= 69 1
+ 59 0
+ 69 0
= 11970 11892
refl 11969
law 11972
subst 11971 0 11846 11861 11973
= 1 11970
add0 59
law 11976
subst 11975 11969 59 11977 11973
subst 11968 11969 11963 11974 11978
= 11966 70
refl 11962
law 11981
subst 11980 8301 1 8305 11982
subst 11967 59 11963 11979 11983
mp 11964 11965 11984
* 112 11050
= 11986 1
* 17 9
* 112 280
= 11989 1
+ 68 17
* 112 18
+ 11992 112
= 11993 1
+ 71 17
+ 452 148
+ 11996 112
= 11997 1
+ 70 17
+ 69 11999
+ 148 112
+ 452 12001
+ 452 1
= 12002 12003
* 112 6
= 1 12005
mulS 17 1
law 12007
refl 11957
law 12009
subst 12006 11957 11999 12008 12010
refl 12000
law 12012
subst 12004 11999 11957 12011 12013
+ 11996 1
+ 452 11925
= 12015 12016
+ 6290 5
+ 12018 1
+ 6290 8
= 12019 12020
all 12021
spec 23 69 1082
spec 12022 70 12023
spec 12017 17 12024
subst 11998 12000 11958 12014 12025
= 11993 3265
refl 11991
law 12028
subst 12027 68 71 1082 12029
subst 11994 11995 11958 12026 12030
mulS 17 8
law 12032
subst 11990 11991 11958 12031 12033
= 11986 396
addS 5 1
law 12036
refl 11956
law 12038
subst 12035 11036 9 12037 12039
subst 11987 11988 11958 12034 12040
intro 12041
gen 12042
mp 11961 11985 12043
gen 12044
gen 12045
mp 75 11955 12046
intro 12047
= 11834 10333
imp 65 12049
all 12050
= 11840 48
ind 65
= 11846 1
* 0 5
= 1 12055
spec 49 1 1082
refl 48
law 12058
subst 12056 48 0 12057 12059
subst 12054 0 48 12060 11851
mp 12052 12053 12061
= 11881 1
= 11878 1
+ 64 5
* 6 17
= 1 12066
spec 62 1 1082
spec 61 5 12068
refl 10333
law 12070
subst 12067 10333 12065 12069 12071
= 11878 42
refl 11876
law 12074
subst 12073 59 64 1082 12075
subst 12064 12065 10333 12072 12076
subst 12063 11876 10333 12077 11884
intro 12078
gen 12079
mp 12051 12062 12080
gen 12081
mp 67 12048 12082
intro 12083
* 6 193
+ 11834 193
= 12085 12086
imp 61 12087
all 12088
+ 11840 0
= 10456 12090
ind 61
= 10460 1
+ 11846 0
= 1 12094
add0 11840
law 12096
refl 12090
law 12098
subst 12095 12090 11840 12097 12099
subst 9833 11840 12090 12100 11854
subst 12093 0 12090 12101 10464
mp 12091 12092 12102
* 168 6
= 12104 1
+ 8526 168
= 12106 1
+ 60 6
+ 69 5
+ 12109 168
= 12110 1
+ 60 5
s 12112
+ 12109 17
s 12114
= 12115 1
+ 11876 1
s 12117
+ 11878 5
s 12119
= 12120 1
+ 11876 193
+ 11878 6
= 12123 11038
refl 12122
law 12125
subst 12124 11876 11834 11887 12126
= 1 12123
addS 11876 1
law 12129
subst 12128 12122 12118 12130 12126
subst 12121 12122 12086 12127 12131
= 12115 193
+ 12109 1
+ 11892 5
= 12134 12135
+ 546 1
+ 12003 5
= 12137 12138
all 12139
spec 29 59 1082
spec 12140 1 12141
spec 12136 5 12142
refl 12113
law 12144
subst 12133 12112 12117 12143 12145
subst 12116 12118 12086 12132 12146
addS 60 5
law 12148
subst 12111 12113 12086 12147 12149
= 12106 11042
subst 12151 58 60 1082 10583
subst 12107 12108 12086 12150 12152
mulS 6 1
law 12154
subst 12105 10581 12086 12153 12155
intro 12156
gen 12157
mp 12089 12103 12158
gen 12159
mp 63 12084 12160
intro 12161
* 51 193
= 12163 193
imp 56 12164
all 12165
= 10689 0
ind 56
mp 12167 12168 10773
* 51 6
= 12170 1
+ 55 51
+ 222 51
= 12173 1
+ 55 0
s 12175
+ 222 0
s 12177
= 12178 1
s 55
= 223 193
refl 12180
law 12182
subst 12181 55 1 1082 12183
= 12178 193
add0 55
law 12186
refl 12176
law 12188
subst 12185 12175 55 12187 12189
subst 12179 12180 193 12184 12190
addS 55 0
law 12192
subst 12174 12176 193 12191 12193
mulS 51 1
law 12195
subst 12171 12172 193 12194 12196
intro 12197
gen 12198
mp 12166 12169 12199
mp 57 12162 12200
intro 12201
= 5653 1
+ 11840 1
+ 11846 5
= 12205 1
= 12205 13
refl 12204
law 12208
subst 12207 11840 0 11851 12209
subst 12206 2 1 11820 12210
mulS 1 0
law 12212
subst 12203 12204 1 12211 12213
gen 12214
mp 54 12202 12215
intro 12216
* 0 193
= 12218 0
imp 49 12219
all 12220
* 0 0
= 12222 0
ind 49
mul0 0
law 12225
mp 12223 12224 12226
* 0 6
= 12228 1
+ 48 0
+ 12055 0
= 12231 1
add0 48
law 12233
subst 12232 48 0 1082 12234
mulS 0 1
law 12236
subst 12229 12230 0 12235 12237
intro 12238
gen 12239
mp 12221 12227 12240
mp 50 12217 12241
intro 12242
= 113 25
imp 12244 4393
= 128 8
= 127 5
imp 12246 12247
all 12248
spec 40 17 1082
spec 12249 5 12250
spec 12245 1 12251
= 135 1
= 11097 1
spec 14 5 8297
subst 12254 13 8 12255 1082
subst 12253 42 8 12256 11133
mp 36 12252 12257
intro 12258
gen 12259
gen 12260
gen 12261
mp 47 12243 12262
intro 12263
+ 17 193
= 12265 11036
imp 12266 37
imp 38 12267
all 12268
= 8269 8301
imp 12270 104
ind 38
subst 11800 8301 1 8305 1082
subst 3929 8269 1 12273 11055
intro 12274
mp 12271 12272 12275
= 11093 9
inj 25 8
law 12278
+ 112 6
= 12280 1
subst 12281 11036 9 12037 1082
= 1 12280
addS 17 1
law 12284
refl 12265
law 12286
subst 12283 12265 11093 12285 12287
subst 11095 12265 9 12282 12288
mp 12277 12279 12289
mp 36 1082 12290
intro 12291
intro 12292
gen 12293
mp 12269 12276 12294
gen 12295
gen 12296
mp 41 12264 12297
intro 12298
+ 112 18
= 12300 1
+ 1823 5
= 12302 1
+ 5611 1
+ 17 112
+ 12305 1
= 12306 6365
spec 5559 17 5560
spec 12307 1 12308
= 12302 13
spec 3266 5 3267
refl 19
law 12312
subst 12310 18 5611 12311 12313
subst 12303 12304 31 12309 12314
= 1 12302
+ 1823 1
= 12317 6364
spec 6389 5 6390
spec 12318 1 12319
subst 12316 19 20 12320 12313
subst 12301 19 31 12315 12321
gen 12322
gen 12323
gen 12324
mp 35 12299 12325
intro 12326
+ 17 13
+ 135 17
= 1 12329
spec 6389 1 6390
spec 5558 5 12331
refl 26
law 12333
subst 12330 26 12328 12332 12334
= 12300 113
refl 20
law 12337
subst 12336 8 13 5870 12338
subst 12301 12328 26 12335 12339
subst 12303 20 26 12340 12320
gen 12341
gen 12342
gen 12343
mp 30 12327 12344
intro 12345
+ 18 193
+ 17 11036
= 12347 12348
imp 21 12349
all 12350
+ 8 0
+ 5 8301
= 12352 12353
ind 21
+ 18 0
= 12356 1
= 18 25
= 1 8269
refl 8301
law 12360
subst 12359 8301 1 8305 12361
refl 8
law 12363
subst 12358 1 8301 12362 12364
add0 8
law 12366
subst 12357 8 12353 12365 12367
mp 12354 12355 12368
+ 1823 6
= 12370 1
s 19
s 12302
= 12373 1
s 20
s 12300
= 12376 1
+ 17 9
+ 112 280
= 12379 113
= 1 11050
subst 12381 11036 9 12037 11066
refl 12378
law 12383
subst 12380 9 11036 12382 12384
= 1 12379
addS 17 8
law 12387
subst 12386 12378 12375 12388 12384
subst 12377 12378 12348 12385 12389
= 12373 193
refl 12372
law 12392
subst 12391 19 20 1082 12393
subst 12374 12375 12348 12390 12394
addS 18 1
law 12396
subst 12371 12372 12348 12395 12397
intro 12398
gen 12399
mp 12351 12369 12400
gen 12401
gen 12402
mp 24 12346 12403
intro 12404
= 11036 8239
imp 14 12406
all 12407
= 8301 2
ind 14
+ 0 5
= 1 12411
refl 2
law 12413
subst 12412 2 1 11820 12414
subst 11798 1 2 12415 8305
mp 12409 12410 12416
= 280 1
s 13
= 1 8242
spec 11 1 1082
spec 10 5 12421
subst 12420 8239 12419 12422 8317
= 280 193
refl 9
law 12425
subst 12424 8 13 1082 12426
subst 12418 12419 8239 12423 12427
subst 11051 9 8239 12428 12037
intro 12429
gen 12430
mp 12408 12417 12431
gen 12432
mp 16 12405 12433
intro 12434
+ 6 193
s 11036
= 12436 12437
imp 10 12438
all 12439
+ 193 0
= 12441 8302
ind 10
+ 6 0
= 12444 1
subst 10987 1 8301 12362 11012
add0 193
law 12447
subst 12445 193 8302 12446 12448
mp 12442 12443 12449
+ 168 6
= 12451 1
s 7
s 8245
= 12454 1
s 9
s 280
= 12457 193
refl 12456
law 12459
subst 12458 9 11036 12382 12460
= 12454 193
refl 12453
law 12463
subst 12462 7 9 1082 12464
subst 12455 12456 12437 12461 12465
addS 6 1
law 12467
subst 12452 12453 12437 12466 12468
intro 12469
gen 12470
mp 12440 12450 12471
gen 12472
mp 12 12435 12473
intro 12474
+ 0 193
= 12476 193
imp 3 12477
all 12478
= 10763 0
ind 3
mp 12480 12481 10765
+ 0 6
= 12483 1
s 2
s 12411
= 12486 193
refl 12485
law 12488
subst 12487 2 1 1082 12489
addS 0 1
law 12491
subst 12484 12485 193 12490 12492
intro 12493
gen 12494
mp 12479 12482 12495
mp 4 12475 12496"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((n2 + n7) * (n2 + n7)) + n2)) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
