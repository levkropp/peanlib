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
v n9
+ 68 51
* 69 69
+ 70 68
s 71
v n10
* 72 73
s 74
= 43 75
imp 76 8
all 77
imp 78 8
v n11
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
s 52
* 93 22
s 94
= 92 95
imp 96 8
all 97
imp 98 8
* 2 95
+ 100 90
= 25 101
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
imp 48 120
all 121
imp 122 8
imp 41 123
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
+ 52 2
= 135 28
imp 136 8
all 137
imp 138 8
+ 33 51
= 12 140
imp 141 8
all 142
imp 143 8
imp 144 8
imp 139 145
imp 146 8
imp 147 123
imp 148 8
imp 149 8
imp 21 150
imp 151 8
imp 152 8
all 153
imp 154 8
imp 155 8
all 156
imp 157 8
= 4 2
imp 158 159
imp 134 160
all 161
all 162
all 163
all 164
all 165
all 166"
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
v n7
+ 362 112
* 363 363
+ 364 362
s 365
v n8
* 366 367
s 368
= 7 369
imp 370 89
all 371
imp 372 89
v n9
* 1 369
+ 375 5
= 374 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 373 381
imp 382 89
s 18
+ 384 1
s 234
* 386 127
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 18
= 213 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
imp 383 402
imp 403 89
imp 404 89
imp 309 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 361 413
all 414
imp 415 89
imp 357 416
imp 417 89
imp 418 89
imp 344 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 174
all 428
all 429
all 430
all 431
s 211
* 433 5
s 434
= 345 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 112
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
= 7 214
imp 449 89
all 450
imp 451 89
+ 367 112
* 453 453
+ 454 367
s 455
* 456 374
s 457
= 7 458
imp 459 89
all 460
imp 461 89
v n10
* 1 458
+ 464 5
= 463 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 462 470
imp 471 89
imp 472 402
imp 473 89
imp 474 89
imp 309 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 452 483
all 484
imp 485 89
imp 448 486
imp 487 89
imp 488 89
imp 344 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
v n6
s 498
* 499 5
s 500
= 212 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 127
= 17 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
= 7 362
imp 515 89
all 516
imp 517 89
+ 463 112
* 519 519
+ 520 463
s 521
v n11
* 522 523
s 524
= 7 525
imp 526 89
all 527
imp 528 89
v n12
* 1 525
+ 531 5
= 530 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 529 537
imp 538 89
imp 539 402
imp 540 89
imp 541 89
imp 309 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 518 550
all 551
imp 552 89
imp 514 553
imp 554 89
imp 555 89
imp 344 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
+ 213 127
* 565 565
+ 566 213
s 567
* 568 498
s 569
= 7 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 5
= 362 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
= 17 8
imp 584 89
imp 583 585
imp 586 89
imp 587 89
imp 564 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 497 596
all 597
all 598
all 599
all 600
all 601
* 214 5
s 603
= 212 604
imp 605 89
all 606
imp 607 89
* 1 604
+ 609 127
= 17 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 608 615
imp 616 89
= 7 498
imp 618 89
all 619
imp 620 89
+ 374 112
* 622 622
+ 623 374
s 624
* 625 463
s 626
= 7 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 5
= 523 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
imp 640 402
imp 641 89
imp 642 89
imp 309 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 621 651
all 652
imp 653 89
imp 617 654
imp 655 89
imp 656 89
imp 344 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 662 89
all 663
imp 664 89
= 345 604
imp 666 89
all 667
imp 668 89
+ 609 112
= 17 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 669 675
imp 676 89
imp 677 654
imp 678 89
imp 679 89
imp 344 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 104
imp 665 689
all 690
all 691
s 214
* 693 5
s 694
= 212 695
imp 696 89
all 697
imp 698 89
* 1 695
+ 700 127
= 17 701
imp 702 89
all 703
imp 704 89
imp 705 89
imp 699 706
imp 707 89
= 7 499
imp 709 89
all 710
imp 711 89
imp 712 651
all 713
imp 714 89
imp 708 715
imp 716 89
imp 717 89
imp 344 718
imp 719 89
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
= 345 695
imp 727 89
all 728
imp 729 89
+ 700 112
= 17 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 738 715
imp 739 89
imp 740 89
imp 344 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 749 104
imp 726 750
all 751
all 752
imp 692 753
all 754
= 212 331
imp 756 89
all 757
imp 758 89
+ 336 127
= 17 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 759 765
imp 766 89
imp 361 483
all 768
imp 769 89
imp 767 770
imp 771 89
imp 772 89
imp 344 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 357 770
imp 782 89
imp 783 89
imp 344 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 104
imp 781 793
all 794
all 795
ind 692
= 17 1
= 1 5
imp 361 651
all 800
imp 801 89
imp 357 802
imp 803 89
imp 804 89
imp 344 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 174
* 366 523
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 530 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 829 402
imp 830 89
imp 831 89
imp 309 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 361 840
all 841
imp 842 89
imp 357 843
imp 844 89
imp 845 89
imp 344 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 174
all 855
v n13
= 857 376
imp 858 89
all 859
imp 860 89
imp 861 89
imp 373 862
imp 863 89
imp 864 402
imp 865 89
imp 866 89
imp 309 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 361 875
all 876
imp 877 89
imp 357 878
imp 879 89
imp 880 89
imp 344 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 174
all 890
all 891
hyp
spec 431 127 893
spec 892 112 894
spec 856 17 895
spec 814 1 896
mp 792 897 893
refl 1
law 899
subst 799 1 0 898 900
spec 814 5 896
mp 781 902 893
subst 798 0 1 901 903
intro 904
intro 905
gen 906
gen 907
mp 796 797 908
s 362
* 910 5
s 911
= 212 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 127
= 17 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
= 7 367
imp 926 89
all 927
imp 928 89
+ 523 112
* 930 930
+ 931 523
s 932
* 933 530
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 857 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 402
imp 949 89
imp 950 89
imp 309 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 929 959
all 960
imp 961 89
imp 925 962
imp 963 89
imp 964 89
imp 344 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
+ 498 213
* 974 974
+ 975 498
s 976
* 977 362
s 978
= 7 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 5
= 367 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
= 112 8
imp 993 89
imp 992 994
imp 995 89
imp 996 89
imp 973 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
s 499
* 1005 5
s 1006
= 345 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 112
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
= 7 910
imp 1021 89
all 1022
imp 1023 89
imp 1024 550
all 1025
imp 1026 89
imp 1020 1027
imp 1028 89
imp 1029 89
imp 344 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
s 367
* 1039 5
s 1040
= 212 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 127
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
= 7 374
imp 1055 89
all 1056
imp 1057 89
+ 530 112
* 1059 1059
+ 1060 530
s 1061
* 1062 857
s 1063
= 7 1064
imp 1065 89
all 1066
imp 1067 89
v n14
* 1 1064
+ 1070 5
= 1069 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1068 1076
imp 1077 89
imp 1078 402
imp 1079 89
imp 1080 89
imp 309 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1058 1089
all 1090
imp 1091 89
imp 1054 1092
imp 1093 89
imp 1094 89
imp 344 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
+ 362 498
* 1104 1104
+ 1105 362
s 1106
* 1107 367
s 1108
= 7 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 5
= 374 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 585
imp 1123 89
imp 1124 89
imp 1103 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1038 1133
imp 452 959
all 1135
imp 1136 89
imp 448 1137
imp 1138 89
imp 1139 89
imp 344 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
+ 857 112
* 1149 1149
+ 1150 857
s 1151
* 1152 1069
s 1153
= 7 1154
imp 1155 89
all 1156
imp 1157 89
v n15
* 1 1154
+ 1160 5
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1158 1166
imp 1167 89
imp 1168 402
imp 1169 89
imp 1170 89
imp 309 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 518 1179
all 1180
imp 1181 89
imp 514 1182
imp 1183 89
imp 1184 89
imp 344 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
+ 367 127
* 1194 1194
+ 1195 367
s 1196
* 1197 374
s 1198
= 7 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 5
= 463 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 585
imp 1213 89
imp 1214 89
imp 1193 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1148 1223
all 1224
* 456 857
s 1226
= 7 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 5
= 1069 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 402
imp 1241 89
imp 1242 89
imp 309 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 452 1251
all 1252
imp 1253 89
imp 448 1254
imp 1255 89
imp 1256 89
imp 344 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
* 522 1159
s 1266
= 7 1267
imp 1268 89
all 1269
imp 1270 89
v n16
* 1 1267
+ 1273 5
= 1272 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1271 1279
imp 1280 89
imp 1281 402
imp 1282 89
imp 1283 89
imp 309 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 518 1292
all 1293
imp 1294 89
imp 514 1295
imp 1296 89
imp 1297 89
imp 344 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
* 568 463
s 1307
= 7 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 5
= 523 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 585
imp 1322 89
imp 1323 89
imp 1306 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1265 1332
all 1333
all 1334
= 1159 465
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 462 1340
imp 1341 89
imp 1342 402
imp 1343 89
imp 1344 89
imp 309 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 452 1353
all 1354
imp 1355 89
imp 448 1356
imp 1357 89
imp 1358 89
imp 344 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
v n17
= 1368 532
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 529 1373
imp 1374 89
imp 1375 402
imp 1376 89
imp 1377 89
imp 309 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 518 1386
all 1387
imp 1388 89
imp 514 1389
imp 1390 89
imp 1391 89
imp 344 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
= 530 576
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 574 1405
imp 1406 89
imp 1407 585
imp 1408 89
imp 1409 89
imp 1400 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1367 1418
all 1419
all 1420
all 1421
spec 601 213 893
spec 1422 127 1423
spec 1335 112 1424
spec 1225 17 1425
spec 1134 5 1426
mp 726 1427 893
= 112 17
s 374
* 1430 5
s 1431
= 212 1432
imp 1433 89
all 1434
imp 1435 89
* 1 1432
+ 1437 127
= 17 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1436 1443
imp 1444 89
= 7 463
imp 1446 89
all 1447
imp 1448 89
imp 1449 1179
all 1450
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 89
imp 344 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
+ 367 362
* 1464 1464
+ 1465 367
s 1466
* 1467 374
s 1468
= 7 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 5
= 463 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
= 127 8
imp 1483 89
imp 1482 1484
imp 1485 89
imp 1486 89
imp 1463 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
+ 214 1
s 910
* 1496 5
s 1497
= 1495 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 213
= 17 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
= 7 1039
imp 1512 89
all 1513
imp 1514 89
imp 1515 959
all 1516
imp 1517 89
imp 1511 1518
imp 1519 89
imp 1520 89
imp 344 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
s 1039
* 1530 5
s 1531
= 345 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 112
= 17 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
= 7 1430
imp 1546 89
all 1547
imp 1548 89
imp 1549 1089
all 1550
imp 1551 89
imp 1545 1552
imp 1553 89
imp 1554 89
imp 344 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
s 463
* 1564 5
s 1565
= 212 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 127
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
= 7 523
imp 1580 89
all 1581
imp 1582 89
+ 1069 112
* 1584 1584
+ 1585 1069
s 1586
* 1587 1159
s 1588
= 7 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 5
= 1272 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 402
imp 1603 89
imp 1604 89
imp 309 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1583 1613
all 1614
imp 1615 89
imp 1579 1616
imp 1617 89
imp 1618 89
imp 344 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
+ 374 367
* 1628 1628
+ 1629 374
s 1630
* 1631 463
s 1632
= 7 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 5
= 523 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 585
imp 1647 89
imp 1648 89
imp 1627 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1563 1657
imp 452 1179
all 1659
imp 1660 89
imp 448 1661
imp 1662 89
imp 1663 89
imp 344 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
+ 1159 112
* 1673 1673
+ 1674 1159
s 1675
* 1676 1272
s 1677
= 7 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 5
= 1368 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 402
imp 1692 89
imp 1693 89
imp 309 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 518 1702
all 1703
imp 1704 89
imp 514 1705
imp 1706 89
imp 1707 89
imp 344 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
+ 463 127
* 1717 1717
+ 1718 463
s 1719
* 1720 523
s 1721
= 7 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 5
= 530 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 585
imp 1736 89
imp 1737 89
imp 1716 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1672 1746
all 1747
* 456 1159
s 1749
= 7 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 5
= 1272 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
imp 1763 402
imp 1764 89
imp 1765 89
imp 309 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 452 1774
all 1775
imp 1776 89
imp 448 1777
imp 1778 89
imp 1779 89
imp 344 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
* 522 1368
s 1789
= 7 1790
imp 1791 89
all 1792
imp 1793 89
v n18
* 1 1790
+ 1796 5
= 1795 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1794 1802
imp 1803 89
imp 1804 402
imp 1805 89
imp 1806 89
imp 309 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 518 1815
all 1816
imp 1817 89
imp 514 1818
imp 1819 89
imp 1820 89
imp 344 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
* 568 530
s 1830
= 7 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 5
= 857 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 585
imp 1845 89
imp 1846 89
imp 1829 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1788 1855
all 1856
all 1857
= 1368 465
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 462 1863
imp 1864 89
imp 1865 402
imp 1866 89
imp 1867 89
imp 309 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 452 1876
all 1877
imp 1878 89
imp 448 1879
imp 1880 89
imp 1881 89
imp 344 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
v n19
= 1891 532
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 529 1896
imp 1897 89
imp 1898 402
imp 1899 89
imp 1900 89
imp 309 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 518 1909
all 1910
imp 1911 89
imp 514 1912
imp 1913 89
imp 1914 89
imp 344 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 1069 576
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 574 1928
imp 1929 89
imp 1930 585
imp 1931 89
imp 1932 89
imp 1923 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1890 1941
all 1942
all 1943
all 1944
spec 601 362 893
spec 1945 498 1946
spec 1858 213 1947
spec 1748 127 1948
spec 1658 17 1949
mp 1529 1950 893
= 127 112
= 213 127
= 498 1
+ 112 17
+ 127 112
= 1956 1
= 1 213
refl 127
law 1959
subst 1958 127 8 893 1960
+ 1 112
= 1962 18
= 1 127
+ 499 1
= 1965 1432
imp 1966 89
all 1967
imp 1968 89
+ 1437 498
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 1452
imp 1978 89
imp 1979 89
imp 344 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
+ 910 1
= 1989 1566
imp 1990 89
all 1991
imp 1992 89
+ 1571 362
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 2001 1616
imp 2002 89
imp 2003 89
imp 344 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 345 1566
imp 2013 89
all 2014
imp 2015 89
+ 1571 112
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2024 1616
imp 2025 89
imp 2026 89
imp 344 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
= 127 1
imp 2035 2036
imp 2012 2037
s 523
* 2039 5
s 2040
= 212 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
= 7 530
imp 2055 89
all 2056
imp 2057 89
imp 2058 1702
all 2059
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 344 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 345 2041
imp 2073 89
all 2074
imp 2075 89
+ 2046 112
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 2061
imp 2085 89
imp 2086 89
imp 344 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 104
imp 2072 2096
all 2097
spec 2098 112 893
spec 2038 5 2099
mp 1988 2100 893
mp 1463 2101 893
refl 112
law 2103
subst 1964 112 5 2102 2104
= 25 18
= 1 112
= 345 1469
imp 2108 89
all 2109
imp 2110 89
+ 1474 112
= 463 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
= 212 1633
imp 2120 89
all 2121
imp 2122 89
+ 1638 127
= 523 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
= 112 1
imp 1646 2132
imp 2131 2133
+ 463 374
* 2135 2135
+ 2136 463
s 2137
* 2138 523
s 2139
= 160 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 530 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
= 7 2140
imp 2154 89
all 2155
imp 2156 89
+ 2145 5
= 530 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 104
imp 2153 2166
all 2167
* 234 530
s 2169
= 160 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 17
= 857 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
= 7 2170
imp 2184 89
all 2185
imp 2186 89
+ 2175 5
= 857 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 104
imp 2183 2196
all 2197
all 2198
= 1069 302
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 300 2204
imp 2205 89
= 1069 314
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 313 2211
imp 2212 89
imp 2213 104
imp 2206 2214
all 2215
all 2216
all 2217
spec 327 374 893
spec 2218 367 2219
spec 2199 1106 2220
spec 2168 17 2221
spec 2134 1 2222
mp 2119 2223 893
mp 1482 2224 893
refl 17
law 2226
subst 2107 17 1 2225 2227
refl 8
law 2229
subst 2106 1 17 2228 2230
subst 1963 5 112 2105 2231
subst 1957 8 127 1961 2232
subst 1954 1955 127 2233 893
intro 2234
mp 1483 893 893
intro 2236
intro 2237
mp 1485 893 2238
intro 2239
dne 2240
mp 1483 2235 2241
intro 2242
mp 1482 893 893
intro 2244
intro 2245
mp 1485 893 2246
intro 2247
dne 2248
mp 1482 2243 2249
intro 2250
mp 1486 893 893
intro 2252
intro 2253
mp 1488 893 2254
intro 2255
dne 2256
mp 1486 2251 2257
intro 2258
mp 1463 893 893
intro 2260
intro 2261
mp 1488 893 2262
intro 2263
dne 2264
mp 1463 2259 2265
intro 2266
mp 1489 2267 893
mp 1953 893 2268
intro 2269
gen 2270
mp 1491 893 2271
intro 2272
dne 2273
mp 1952 893 2274
intro 2275
gen 2276
mp 1494 1951 2277
intro 2278
dne 2279
intro 2280
mp 993 893 893
intro 2282
intro 2283
mp 995 893 2284
intro 2285
dne 2286
mp 993 2281 2287
intro 2288
mp 992 893 893
intro 2290
intro 2291
mp 995 893 2292
intro 2293
dne 2294
mp 992 2289 2295
intro 2296
mp 996 893 893
intro 2298
intro 2299
mp 998 893 2300
intro 2301
dne 2302
mp 996 2297 2303
intro 2304
mp 973 893 893
intro 2306
intro 2307
mp 998 893 2308
intro 2309
dne 2310
mp 973 2305 2311
intro 2312
mp 999 2313 893
mp 1429 893 2314
intro 2315
gen 2316
mp 1001 893 2317
intro 2318
dne 2319
mp 37 893 2320
intro 2321
gen 2322
mp 1004 1428 2323
intro 2324
dne 2325
intro 2326
intro 2327
gen 2328
gen 2329
intro 2330
gen 2331
mp 755 909 2332
gen 2333
gen 2334
gen 2335
intro 2336
imp 1004 89
imp 1122 1484
imp 2339 89
imp 2340 89
imp 1103 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
* 499 112
s 2350
= 160 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 17
= 127 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
* 1005 112
s 2365
= 385 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 18
= 127 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 2379 89
imp 1122 2380
imp 2381 89
imp 2382 89
imp 2364 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
= 212 211
imp 2391 89
all 2392
imp 2393 89
spec 484 112 893
spec 92 234 893
mp 2394 2395 2396
= 213 8
imp 2398 89
imp 1482 2399
imp 2400 89
imp 2401 89
imp 1463 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
= 498 8
imp 2411 89
imp 1646 2412
imp 2413 89
imp 2414 89
imp 1627 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 1495 1432
imp 2424 89
all 2425
imp 2426 89
+ 1437 213
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 1452
imp 2436 89
imp 2437 89
imp 344 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 213 25
imp 2447 89
imp 1482 2448
imp 2449 89
imp 2450 89
imp 2446 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
spec 2421 5 893
spec 2454 1 893
= 213 337
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 335 2463
imp 2464 89
= 345 912
imp 2466 89
all 2467
imp 2468 89
+ 917 112
= 213 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
= 367 302
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 300 2482
imp 2483 89
= 367 394
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 392 2489
imp 2490 89
imp 2491 89
imp 948 2492
imp 2493 89
imp 2494 89
imp 2484 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 929 2503
all 2504
imp 2505 89
imp 2477 2506
imp 2507 89
imp 2508 89
imp 2465 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
spec 1101 112 893
* 51 112
s 2516
= 329 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 0
= 127 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
* 234 498
s 2531
= 160 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 17
= 362 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
* 386 498
s 2546
= 385 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 18
= 362 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 539 2561
imp 2562 89
imp 2563 89
imp 2545 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 518 2572
all 2573
imp 2574 89
imp 2364 2575
imp 2576 89
imp 2577 89
imp 2530 2578
imp 2579 89
spec 2512 17 893
mp 2530 893 893
mp 2364 893 893
* 234 362
s 2584
= 160 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 17
= 367 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
* 386 362
s 2599
= 385 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 18
= 367 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
imp 948 2614
imp 2615 89
imp 2616 89
imp 2598 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 1515 2625
spec 2626 1 893
+ 362 1
= 2628 910
imp 2629 89
all 2630
imp 2631 89
= 160 367
imp 2633 89
all 2634
imp 2635 89
+ 367 1
= 2637 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 195
imp 2636 2642
= 345 17
imp 2644 89
all 2645
imp 2646 89
= 345 5
imp 2648 89
all 2649
imp 2650 89
imp 108 2651
imp 2647 2652
all 2653
spec 125 176 893
spec 2654 498 2655
spec 2643 499 2656
mp 518 2657 893
spec 102 498 893
mp 2632 2658 2659
mp 1024 2627 2660
intro 2661
gen 2662
mp 2574 2583 2663
intro 2664
mp 2577 2582 2665
intro 2666
mp 2580 2581 2667
intro 2668
mp 2514 2515 2669
intro 2670
mp 1103 893 2671
mp 1122 893 893
= 1495 2366
imp 2674 89
all 2675
imp 2676 89
+ 2371 213
= 127 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
* 1496 127
s 2686
= 1965 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 498
= 213 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
= 7 2687
imp 2701 89
all 2702
imp 2703 89
+ 2692 5
= 213 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
= 213 1
imp 2712 2713
imp 2700 2714
* 1530 213
s 2716
= 160 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 17
= 498 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
= 7 2717
imp 2731 89
all 2732
imp 2733 89
+ 2722 5
= 498 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 104
imp 2730 2743
all 2744
= 7 2532
imp 2746 89
all 2747
imp 2748 89
+ 2537 5
= 362 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 104
imp 2545 2758
all 2759
all 2760
= 367 314
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 313 2766
imp 2767 89
imp 2768 104
imp 2484 2769
all 2770
all 2771
all 2772
spec 327 112 893
spec 2773 17 2774
spec 2761 214 2775
spec 2745 127 2776
spec 2715 8 2777
mp 2685 2778 893
mp 2379 2779 893
mp 1483 2673 2780
intro 2781
mp 2340 2672 2782
intro 2783
mp 2343 2458 2784
intro 2785
mp 2456 2457 2786
intro 2787
intro 2788
mp 2379 893 893
intro 2790
intro 2791
mp 2381 893 2792
intro 2793
dne 2794
mp 2379 2789 2795
intro 2796
intro 2673
intro 2798
mp 2381 893 2799
intro 2800
dne 2801
mp 1122 2797 2802
intro 2803
mp 2382 893 893
intro 2805
intro 2806
mp 2384 893 2807
intro 2808
dne 2809
mp 2382 2804 2810
intro 2811
intro 2583
intro 2813
mp 2384 893 2814
intro 2815
dne 2816
mp 2364 2812 2817
intro 2818
mp 2385 2819 893
mp 2423 893 2820
intro 2821
gen 2822
mp 2387 893 2823
intro 2824
dne 2825
mp 2410 893 2826
intro 2827
gen 2828
mp 2390 2397 2829
intro 2830
dne 2831
intro 2832
mp 485 893 893
intro 2834
intro 2835
mp 487 893 2836
intro 2837
dne 2838
mp 485 2833 2839
intro 2840
mp 448 893 893
intro 2842
intro 2843
mp 487 893 2844
intro 2845
dne 2846
mp 448 2841 2847
intro 2848
mp 488 893 893
intro 2850
intro 2851
mp 490 893 2852
intro 2853
dne 2854
mp 488 2849 2855
intro 2856
mp 344 893 893
intro 2858
intro 2859
mp 490 893 2860
intro 2861
dne 2862
mp 344 2857 2863
intro 2864
mp 491 2865 893
mp 2349 893 2866
intro 2867
gen 2868
mp 493 893 2869
intro 2870
dne 2871
mp 2338 893 2872
intro 2873
gen 2874
mp 496 893 2875
intro 2876
dne 2877
intro 2878
gen 2879
gen 2880
gen 2881
gen 2882
gen 2883
mp 602 2337 2884
intro 2885
= 5 0
= 17 0
* 51 17
s 2889
= 212 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 127
= 112 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
= 7 2890
imp 2904 89
all 2905
imp 2906 89
+ 2895 5
= 112 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 2915 2132
imp 2903 2916
= 160 2517
imp 2918 89
all 2919
imp 2920 89
+ 2522 17
= 127 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
= 7 2517
imp 2930 89
all 2931
imp 2932 89
+ 2522 5
= 127 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 104
imp 2929 2942
all 2943
= 498 302
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 300 2949
imp 2950 89
= 498 314
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 313 2956
imp 2957 89
imp 2958 104
imp 2951 2959
all 2960
all 2961
all 2962
spec 327 5 893
spec 2963 1 2964
spec 325 0 2965
spec 2944 17 2966
spec 2917 0 2967
mp 357 2968 893
mp 344 2969 893
intro 2970
mp 415 893 893
intro 2972
intro 2973
mp 417 893 2974
intro 2975
dne 2976
mp 415 2971 2977
intro 2978
mp 357 893 893
intro 2980
intro 2981
mp 417 893 2982
intro 2983
dne 2984
mp 357 2979 2985
intro 2986
mp 418 893 893
intro 2988
intro 2989
mp 420 893 2990
intro 2991
dne 2992
mp 418 2987 2993
intro 2994
mp 420 893 2860
intro 2996
dne 2997
mp 344 2995 2998
intro 2999
mp 421 3000 893
mp 2888 893 3001
intro 3002
gen 3003
mp 423 893 3004
intro 3005
dne 3006
mp 2887 893 3007
intro 3008
gen 3009
mp 426 893 3010
intro 3011
dne 3012
intro 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 432 2886 3018
intro 3019
* 296 1
+ 3021 5
= 3022 213
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 313 3027
imp 3028 89
+ 3021 17
= 3030 213
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 300 3035
imp 3036 89
* 211 213
s 3038
= 345 3039
imp 3040 89
all 3041
imp 3042 89
* 3039 1
+ 3044 112
= 3045 498
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
= 7 3039
imp 3053 89
all 3054
imp 3055 89
+ 3044 5
= 3057 498
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 798
imp 3052 3065
* 214 498
s 3067
= 160 3068
imp 3069 89
all 3070
imp 3071 89
* 3068 1
+ 3073 17
= 3074 362
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
= 7 3068
imp 3082 89
all 3083
imp 3084 89
+ 3073 5
= 3086 362
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 104
imp 3081 3094
all 3095
= 240 367
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 238 3101
imp 3102 89
= 252 367
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 251 3108
imp 3109 89
imp 3110 104
imp 3103 3111
all 3112
all 3113
spec 264 127 893
spec 3114 266 3115
spec 3096 5 3116
spec 3066 1 3117
* 1 3039
+ 3119 5
= 498 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3056 3125
imp 3126 89
imp 3127 3064
* 159 498
s 3129
= 7 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 5
= 362 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
* 3130 1
+ 3144 5
= 3145 362
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3134 3150
imp 3151 89
imp 3143 3152
all 3153
= 367 273
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 271 3159
imp 3160 89
= 282 367
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 271 3166
imp 3167 89
imp 3161 3168
all 3169
all 3170
spec 293 127 893
spec 3171 112 3172
spec 3154 17 3173
spec 3128 5 3174
mp 309 3175 893
mp 3037 3118 3176
spec 3128 1 3174
mp 321 3178 893
mp 3029 3177 3179
intro 3180
intro 3181
gen 3182
gen 3183
gen 3184
gen 3185
gen 3186
mp 328 3020 3187
intro 3188
mp 271 893 893
intro 3190
intro 3191
mp 279 893 3192
intro 3193
dne 3194
mp 271 893 3195
mp 277 893 893
intro 3197
intro 3198
mp 279 893 3199
intro 3200
dne 3201
spec 3032 1 893
* 296 5
+ 3204 17
= 3205 1
subst 1958 127 273 893 1960
= 3205 42
= 3021 301
spec 66 267 893
spec 3209 1 3210
refl 282
law 3212
subst 3208 281 272 3211 3213
subst 3206 273 127 3207 3214
mp 283 3203 3215
intro 3216
mp 3034 893 3217
intro 3218
gen 3219
mp 276 3202 3220
intro 3221
dne 3222
mp 286 3196 3223
intro 3224
intro 3225
gen 3226
gen 3227
gen 3228
gen 3229
mp 294 3189 3230
intro 3231
imp 224 89
all 3233
+ 219 17
= 220 3235
+ 1 127
= 3237 1962
imp 3238 1952
+ 1 213
= 3240 13
= 213 5
imp 3241 3242
all 3243
spec 46 112 893
spec 3244 17 3245
spec 3239 219 3246
* 214 17
+ 3248 127
= 3249 1
* 214 1
+ 3251 112
+ 3248 112
= 3252 3253
= 1 17
= 8 112
imp 3256 89
all 3257
imp 3258 89
imp 3259 798
imp 121 3260
spec 202 5 893
spec 3261 1 3262
= 345 214
imp 3264 89
all 3265
imp 3266 89
= 212 499
imp 3268 89
all 3269
imp 3270 89
+ 603 112
= 3272 498
+ 3251 127
= 3274 498
imp 3275 187
imp 3273 3276
imp 3271 3277
= 1495 910
imp 3279 89
all 3280
imp 3281 89
+ 500 127
= 3283 362
* 499 1
+ 3285 213
= 3286 362
imp 3287 187
imp 3284 3288
imp 3282 3289
all 3290
= 1965 1039
imp 3292 89
all 3293
imp 3294 89
+ 911 213
= 3296 367
* 910 1
+ 3298 17
= 3299 367
imp 3300 187
imp 3297 3301
imp 3295 3302
all 3303
all 3304
= 212 1430
imp 3306 89
all 3307
imp 3308 89
+ 1040 112
= 3310 374
* 1039 1
+ 3312 17
= 3313 374
imp 3314 187
imp 3311 3315
imp 3309 3316
all 3317
all 3318
all 3319
= 220 463
= 223 463
imp 3322 187
imp 3321 3323
imp 218 3324
all 3325
all 3326
all 3327
all 3328
spec 232 213 893
spec 3329 127 3330
spec 3320 17 3331
spec 3305 112 3332
spec 3291 1 3333
spec 3278 5 3334
mp 3267 3335 893
mp 224 3336 893
mp 221 3337 893
mp 108 3263 3338
= 1495 499
imp 3340 89
all 3341
imp 3342 89
= 3249 498
= 3252 498
imp 3345 3259
imp 3344 3346
imp 3343 3347
= 1965 910
imp 3349 89
all 3350
imp 3351 89
+ 500 213
= 3353 362
+ 3285 127
= 3355 362
imp 3356 187
imp 3354 3357
imp 3352 3358
all 3359
= 1989 1039
imp 3361 89
all 3362
imp 3363 89
+ 911 498
= 3365 367
imp 3366 3301
imp 3364 3367
all 3368
all 3369
spec 3320 112 3331
spec 3370 17 3371
spec 3360 5 3372
spec 3348 1 3373
mp 218 3374 893
mp 221 3375 893
mp 224 3376 893
mp 187 3339 3377
refl 5
law 3379
subst 3255 5 1 3378 3380
subst 799 1 5 3381 900
refl 3235
law 3383
subst 3254 5 1 3382 3384
= 1 3272
refl 223
law 3387
subst 3386 223 213 893 3388
subst 1954 223 3235 3385 3389
subst 3250 213 3235 3390 893
mp 3236 3247 3391
mp 1429 893 3392
intro 3393
gen 3394
mp 3234 893 3395
intro 3396
dne 3397
mp 37 893 3398
intro 3399
gen 3400
mp 243 893 3401
intro 3402
dne 3403
intro 3404
mp 256 893 893
intro 3406
intro 3407
mp 258 893 3408
intro 3409
dne 3410
mp 256 3405 3411
intro 3412
mp 251 893 893
intro 3414
intro 3415
mp 258 893 3416
intro 3417
dne 3418
mp 251 3413 3419
intro 3420
mp 259 3421 893
intro 3422
mp 244 893 893
intro 3424
intro 3425
mp 246 893 3426
intro 3427
dne 3428
mp 244 3423 3429
intro 3430
mp 238 893 893
intro 3432
intro 3433
mp 246 893 3434
intro 3435
dne 3436
mp 238 3431 3437
intro 3438
mp 247 3439 893
intro 3440
intro 3441
gen 3442
gen 3443
gen 3444
gen 3445
mp 265 3232 3446
intro 3447
s 3249
+ 3449 1
= 3450 3249
imp 3451 89
all 3452
imp 3453 89
spec 172 220 893
+ 3272 1
= 3456 3249
imp 3457 89
all 3458
imp 3459 89
= 3450 3272
imp 3461 89
all 3462
imp 3463 89
+ 2350 213
s 3465
+ 3466 1
* 499 17
+ 3468 127
= 3467 3469
imp 3470 89
all 3471
imp 3472 89
+ 3469 1
= 3474 5
imp 3475 89
all 3476
imp 3477 89
= 3467 5
imp 3479 89
all 3480
imp 3481 89
imp 3478 3482
imp 3473 3483
* 910 127
+ 3485 498
s 3486
+ 3487 1
= 3488 17
imp 3489 89
all 3490
imp 3491 89
= 3488 5
imp 3493 89
all 3494
imp 3495 89
imp 108 3496
imp 3492 3497
all 3498
s 220
spec 125 3500 893
spec 3499 223 3501
spec 3484 220 3502
+ 3248 214
+ 3504 1
= 3505 3272
imp 3506 89
all 3507
imp 3508 89
= 3450 3504
imp 3510 89
all 3511
imp 3512 89
+ 2350 499
= 3467 3514
imp 3515 89
all 3516
imp 3517 89
+ 3514 1
= 3519 5
imp 3520 89
all 3521
imp 3522 89
imp 3523 3482
imp 3518 3524
+ 219 211
spec 3499 3526 3501
spec 3525 223 3527
+ 3248 211
+ 3529 1
= 3530 3504
imp 3531 89
all 3532
imp 3533 89
= 3450 3529
imp 3535 89
all 3536
imp 3537 89
+ 2350 214
= 3467 3539
imp 3540 89
all 3541
imp 3542 89
+ 3539 1
= 3544 5
imp 3545 89
all 3546
imp 3547 89
imp 3548 3482
imp 3543 3549
+ 219 234
spec 3499 3551 3501
spec 3550 3526 3552
= 3500 3551
= 3449 1
imp 3555 3482
spec 110 3500 893
spec 3556 3551 3557
= 1 3529
addS 219 112
law 3560
refl 3551
law 3562
subst 3559 3551 3500 3561 3563
mp 3554 3558 3564
mp 3538 3553 3565
+ 3248 1
= 3567 3248
imp 3568 89
all 3569
imp 3570 89
+ 2350 1
= 3572 2350
imp 3573 89
all 3574
imp 3575 89
= 1495 5
imp 3577 89
all 3578
imp 3579 89
+ 2350 5
= 3544 3581
imp 3582 89
all 3583
imp 3584 89
imp 3580 3585
imp 3576 3586
+ 3485 1
= 3588 3485
imp 3589 89
all 3590
imp 3591 89
+ 3485 17
+ 3593 1
+ 3485 5
= 3594 3595
imp 3596 89
all 3597
imp 3598 89
imp 108 3599
imp 3592 3600
all 3601
* 1039 213
+ 3603 1
= 3604 112
imp 3605 89
all 3606
imp 3607 89
+ 3603 17
+ 3609 1
= 3610 135
imp 3611 89
all 3612
imp 3613 89
imp 108 3614
imp 3608 3615
all 3616
all 3617
spec 144 219 893
spec 3618 219 3619
spec 3602 234 3620
spec 3587 211 3621
spec 92 219 893
mp 3571 3622 3623
mp 218 3624 893
mp 3534 3566 3625
mp 3513 3528 3626
+ 603 1
= 3628 3272
imp 3629 89
all 3630
imp 3631 89
= 3505 603
imp 3633 89
all 3634
imp 3635 89
= 3519 3468
imp 3637 89
all 3638
imp 3639 89
+ 3468 1
= 3641 5
imp 3642 89
all 3643
imp 3644 89
imp 3645 3523
imp 3640 3646
+ 3485 910
+ 3648 1
= 3649 17
imp 3650 89
all 3651
imp 3652 89
= 3649 5
imp 3654 89
all 3655
imp 3656 89
imp 108 3657
imp 3653 3658
all 3659
spec 125 3526 893
spec 3660 222 3661
spec 3647 223 3662
* 214 159
+ 3664 1
= 3665 603
imp 3666 89
all 3667
imp 3668 89
= 3505 3664
imp 3670 89
all 3671
imp 3672 89
* 499 234
= 3519 3674
imp 3675 89
all 3676
imp 3677 89
+ 3674 1
= 3679 5
imp 3680 89
all 3681
imp 3682 89
imp 3683 3523
imp 3678 3684
* 211 6
spec 3660 3686 3661
spec 3685 222 3687
= 3526 3686
= 3504 1
imp 3690 3523
spec 110 3526 893
spec 3691 3686 3692
= 1 3664
mulS 211 5
law 3695
refl 3686
law 3697
subst 3694 3686 3526 3696 3698
mp 3689 3693 3699
mp 3673 3688 3700
= 1495 214
imp 3702 89
all 3703
imp 3704 89
= 1965 499
imp 3706 89
all 3707
imp 3708 89
= 3679 500
imp 3710 89
all 3711
imp 3712 89
imp 2651 3713
imp 3709 3714
= 1989 910
imp 3716 89
all 3717
imp 3718 89
* 910 17
+ 3720 1
= 3721 911
imp 3722 89
all 3723
imp 3724 89
imp 108 3725
imp 3719 3726
all 3727
+ 1039 1
= 3729 112
imp 3730 89
all 3731
imp 3732 89
* 1039 17
+ 3734 1
= 3735 148
imp 3736 89
all 3737
imp 3738 89
imp 108 3739
imp 3733 3740
all 3741
all 3742
spec 157 211 893
spec 3743 211 3744
spec 3728 6 3745
spec 3715 1 3746
spec 92 211 893
mp 3705 3747 3748
mp 195 3749 893
mp 3669 3701 3750
mp 3636 3663 3751
= 223 223
spec 3630 17 893
mp 3753 3754 3388
intro 3755
mp 3632 3752 3756
mp 3509 3627 3757
mp 3464 3503 3758
= 223 220
= 3272 1
imp 3761 3478
spec 110 223 893
spec 3762 220 3763
= 1 3249
refl 220
law 3766
subst 3765 220 213 893 3767
subst 3761 213 220 3768 893
mp 3760 3764 3769
mp 3460 3759 3770
mp 3454 3455 3771
intro 3772
imp 187 89
spec 209 1 893
spec 208 5 3775
mp 3774 3776 893
mp 195 3773 3777
intro 3778
dne 3779
intro 3780
intro 3781
intro 3782
gen 3783
gen 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 233 3448 3789
intro 3790
imp 799 89
spec 198 1 893
spec 197 5 3793
imp 121 89
imp 3795 3259
spec 189 5 893
spec 3796 1 3797
mp 183 3798 893
mp 187 3794 3799
imp 798 121
spec 110 5 893
spec 3801 1 3802
subst 799 1 5 893 900
mp 104 3803 3804
mp 108 893 3805
intro 3806
mp 3792 3800 3807
intro 3808
gen 3809
gen 3810
mp 210 3791 3811
intro 3812
= 160 17
imp 3814 89
all 3815
imp 3816 89
spec 172 5 893
= 212 17
imp 3819 89
all 3820
imp 3821 89
= 212 5
imp 3823 89
all 3824
imp 3825 89
imp 108 3826
imp 3822 3827
all 3828
spec 125 6 893
spec 3829 1 3830
spec 2653 5 3831
imp 798 89
imp 3833 2651
imp 121 3834
spec 198 5 893
spec 3835 1 3836
mp 108 3837 893
mp 191 3838 893
mp 195 3832 3839
mp 187 3840 893
mp 3817 3818 3841
intro 3842
dne 3843
intro 3844
intro 3845
gen 3846
gen 3847
mp 203 3813 3848
intro 3849
spec 181 1 893
mp 175 3851 893
= 212 112
imp 3853 89
all 3854
imp 3855 89
spec 3854 1 893
+ 211 5
= 3858 1
= 1 133
refl 135
law 3861
subst 3860 135 17 893 3862
subst 2107 17 135 3863 2227
= 3858 128
subst 3255 5 176 893 3380
+ 51 1962
+ 112 176
+ 127 6
= 1 3869
= 3869 1
+ 112 329
+ 51 5
+ 127 3873
= 3874 1
+ 51 113
+ 127 5
+ 51 3877
= 3878 329
= 128 3237
spec 15 112 893
spec 3880 1 3881
refl 3876
law 3883
subst 3879 113 1962 3882 3884
+ 127 329
+ 51 128
= 3886 3887
+ 213 8
+ 213 1
+ 5 3890
= 3889 3891
all 3892
spec 34 112 893
spec 3893 51 3894
spec 3888 1 3895
subst 3875 3876 3867 3885 3896
= 3869 128
= 6 1
+ 1 51
spec 15 1 893
spec 14 51 3901
+ 5 51
= 1 3903
= 3903 1
+ 1 0
s 3906
+ 5 0
s 3908
= 3909 176
add0 1
law 3911
refl 3907
law 3913
subst 3910 3906 1 3912 3914
addS 1 0
law 3916
subst 3905 3907 176 3915 3917
refl 3900
law 3919
subst 3904 3900 176 3918 3920
subst 3899 3900 329 3902 3921
refl 3868
law 3923
subst 3898 176 329 3922 3924
subst 3871 3872 3867 3897 3925
subst 3870 3868 3867 3926 3924
+ 51 112
+ 3928 1
+ 51 127
+ 3930 5
= 3931 1
+ 3930 1
= 3933 3887
+ 3873 1
+ 51 8
= 3935 3936
all 3937
spec 23 51 893
spec 3938 112 3939
spec 3934 1 3940
subst 3932 3876 3867 3885 3941
= 3858 13
= 211 1
+ 112 51
spec 3880 51 3881
+ 127 51
= 1 3947
= 3947 1
+ 112 0
s 3950
+ 127 0
s 3952
= 3953 176
add0 112
law 3955
refl 3951
law 3957
subst 3954 3950 112 3956 3958
addS 112 0
law 3960
subst 3949 3951 234 3959 3961
refl 3945
law 3963
subst 3948 3945 234 3962 3964
subst 3944 3945 3928 3946 3965
refl 345
law 3967
subst 3943 234 3928 3966 3968
subst 3859 3929 3867 3942 3969
subst 3859 3867 3868 3927 3970
subst 3865 176 5 3866 3971
subst 3859 135 17 3864 3972
mp 2644 3857 3973
intro 3974
mp 3856 893 3975
intro 3976
gen 3977
mp 179 3852 3978
intro 3979
dne 3980
mp 2647 893 3981
intro 3982
= 112 113
subst 799 1 0 893 900
= 1 3950
+ 17 0
add0 17
law 3988
refl 3987
law 3990
subst 3986 3987 17 3989 3991
subst 3984 0 1 3985 3992
subst 2132 25 5 893 3993
mp 37 893 3994
intro 3995
dne 3996
mp 2647 893 3997
intro 3998
mp 175 3983 3999
intro 4000
dne 4001
mp 2647 893 4002
intro 4003
gen 4004
mp 107 893 4005
intro 4006
dne 4007
intro 4008
intro 4009
gen 4010
gen 4011
mp 199 3850 4012
intro 4013
imp 195 89
= 8 159
imp 4016 89
all 4017
imp 4018 89
imp 4015 4019
all 4020
imp 189 4021
all 4022
imp 97 89
= 8 0
imp 4025 89
all 4026
imp 4027 89
imp 4024 4028
all 4029
ind 189
spec 97 1 893
mp 97 893 4032
intro 4033
dne 4034
intro 4035
gen 4036
mp 4030 4031 4037
= 25 234
imp 4039 89
all 4040
imp 4041 89
= 8 211
imp 4043 89
all 4044
imp 4045 89
spec 166 1 893
spec 165 17 4047
= 128 5
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
= 8 127
imp 4054 89
all 4055
imp 4056 89
imp 4053 4057
spec 4058 1 893
= 212 6
imp 4060 89
all 4061
imp 4062 89
imp 4052 4063
spec 166 17 893
spec 4064 1 4065
mp 121 4066 893
subst 3826 176 5 3866 4067
mp 2647 893 4068
intro 4069
mp 3795 4059 4070
mp 3259 4048 4071
subst 4046 176 5 3866 4072
mp 4042 893 4073
intro 4074
gen 4075
mp 179 3852 4076
intro 4077
dne 4078
mp 4019 893 4079
intro 4080
= 8 234
imp 4082 89
all 4083
imp 4084 89
spec 97 6 893
subst 4085 0 1 3985 4086
mp 4019 893 4087
intro 4088
mp 175 4081 4089
intro 4090
dne 4091
intro 4092
gen 4093
intro 4094
gen 4095
mp 4023 4038 4096
mp 190 4014 4097
intro 4098
= 176 0
imp 4100 89
= 6 176
imp 4102 89
all 4103
imp 4104 89
imp 4101 4105
imp 181 4106
all 4107
= 0 0
imp 4109 89
= 0 176
imp 4111 89
all 4112
imp 4113 89
imp 4110 4114
ind 181
refl 0
law 4117
mp 4109 893 4118
intro 4119
dne 4120
intro 4121
mp 4115 4116 4122
= 176 176
spec 4103 1 893
refl 176
law 4126
mp 4124 4125 4127
intro 4128
intro 4129
intro 4130
gen 4131
mp 4108 4123 4132
mp 182 4099 4133
intro 4134
nz 1
law 4136
+ 5 176
= 4138 3908
+ 1 6
= 4140 3906
= 6 0
imp 4141 4142
+ 1 159
= 4144 13
= 159 5
imp 4145 4146
all 4147
spec 46 176 893
spec 4148 0 4149
spec 4143 5 4150
+ 17 6
= 4152 1
+ 159 5
= 4154 1
= 1 3987
add0 5
law 4157
refl 3908
law 4159
subst 4156 3908 5 4158 4160
subst 4155 5 3908 4161 893
+ 51 13
= 1 4154
+ 51 17
+ 4165 5
= 4166 1
+ 51 18
= 4168 329
= 25 42
spec 15 5 893
spec 4170 1 4171
refl 3936
law 4173
subst 4169 8 13 4172 4174
+ 4165 1
+ 51 25
= 4176 4177
spec 3938 5 3939
spec 4178 1 4179
subst 4167 3936 4163 4175 4180
= 4154 13
= 159 1
spec 4170 51 4171
+ 17 51
= 1 4185
= 4185 1
s 3987
= 4188 176
refl 3909
law 4190
subst 4189 3908 5 4158 4191
addS 5 0
law 4193
subst 4187 3909 6 4192 4194
refl 3903
law 4196
subst 4186 3903 6 4195 4197
subst 4183 3903 3873 4184 4198
refl 7
law 4200
subst 4182 6 3873 4199 4201
subst 4155 3935 4163 4181 4202
subst 4164 7 4163 4203 4201
+ 5 329
+ 17 3873
= 4206 1
+ 17 329
= 4208 4177
+ 112 8
+ 5 113
= 4210 4211
all 4212
spec 34 5 893
spec 4213 51 4214
spec 4209 1 4215
subst 4207 3936 4163 4175 4216
= 4152 25
refl 4138
law 4219
subst 4218 176 329 3922 4220
subst 4153 4205 4163 4217 4221
subst 4153 4163 7 4204 4222
subst 4153 7 3908 4162 4223
mp 4139 4151 4224
mp 4100 4137 4225
mp 89 893 4226
intro 4227
gen 4228
mp 170 893 4229
intro 4230
dne 4231
intro 4232
gen 4233
mp 173 4135 4234
intro 4235
= 345 159
imp 4237 89
all 4238
imp 4239 89
spec 4238 1 893
+ 234 5
= 4242 176
= 1 135
refl 25
law 4245
subst 4244 25 5 893 4246
subst 3255 5 25 4247 3380
= 4242 1
+ 51 42
s 25
s 135
= 1 4252
= 4252 1
+ 42 51
+ 5 112
+ 4256 51
= 4257 1
+ 1 4165
= 4205 3936
spec 34 1 893
spec 33 51 4261
spec 4260 17 4262
+ 1 4185
+ 5 3945
= 4265 8
= 113 1962
spec 15 17 893
spec 4267 51 4268
refl 4264
law 4270
subst 4266 4185 4165 4269 4271
+ 4256 1
= 4273 4211
spec 23 1 893
spec 22 17 4275
spec 4274 51 4276
subst 4258 4264 4259 4272 4277
subst 4258 4259 4250 4263 4278
s 42
= 1 4257
+ 42 0
s 4282
+ 4256 0
s 4284
= 4285 176
add0 42
law 4287
refl 4283
law 4289
subst 4286 4282 42 4288 4290
addS 42 0
law 4292
subst 4258 4283 4280 4291 4293
refl 4255
law 4295
subst 4281 4255 4280 4294 4296
= 4252 176
spec 4267 1 4268
refl 4251
law 4300
subst 4298 25 42 4299 4301
subst 4254 4280 4255 4297 4302
subst 4254 4255 4250 4279 4303
subst 4253 4251 4250 4304 4301
+ 3928 5
= 4306 1
+ 51 135
= 4308 329
refl 4177
law 4310
subst 4309 25 42 4299 4311
= 3929 3876
spec 3938 17 3939
spec 4313 1 4314
subst 4307 4177 4250 4312 4315
= 4242 13
= 234 1
= 1 3945
= 3945 1
= 3951 176
refl 4188
law 4322
subst 4321 3987 17 3989 4323
addS 17 0
law 4325
subst 4320 4188 159 4324 4326
refl 4185
law 4328
subst 4319 4185 159 4327 4329
subst 4318 4185 4165 4269 4330
refl 160
law 4332
subst 4317 159 4165 4331 4333
subst 4249 4176 4250 4316 4334
subst 4249 4250 4251 4305 4335
subst 4243 25 5 4248 4336
mp 161 4241 4337
intro 4338
mp 4240 893 4339
intro 4340
gen 4341
mp 107 893 4342
intro 4343
dne 4344
intro 4345
gen 4346
gen 4347
mp 167 4236 4348
intro 4349
* 213 112
+ 4351 1
= 4352 146
imp 4353 89
all 4354
imp 4355 89
* 498 127
+ 4357 1
= 4358 4351
imp 4359 89
all 4360
imp 4361 89
* 5 112
* 127 1
+ 4363 4364
+ 4351 4365
= 4366 146
spec 4360 4365 893
* 17 127
+ 4369 64
+ 4357 4370
* 1 112
= 4371 4372
+ 213 5
+ 498 17
= 1 4375
refl 4374
law 4377
subst 4376 4374 127 893 4378
subst 1958 127 4374 4379 1960
* 4375 5
+ 4369 4381
+ 4357 4382
* 4375 1
= 4383 4384
= 1 3877
refl 113
law 4387
subst 4386 113 17 893 4388
subst 2107 17 113 4389 2227
= 4383 1
* 1 213
* 112 213
+ 4363 4393
+ 4392 4394
+ 64 4395
* 4374 113
* 4375 3877
= 1 4398
= 4398 1
+ 5 213
* 4401 1962
+ 17 498
+ 5 127
* 4403 4404
= 4405 1
+ 64 4363
+ 4392 4393
+ 4407 4408
* 5 17
+ 4410 4369
* 5 498
* 127 498
+ 4412 4413
+ 4411 4414
= 4415 1
+ 4363 4408
+ 64 4417
+ 4369 4414
+ 4410 4419
+ 4410 1
= 4420 4421
+ 4412 1
+ 4369 4423
+ 4369 1
+ 4412 4425
= 4424 4426
+ 4393 8
+ 4393 1
+ 5 4429
= 4428 4430
all 4431
spec 34 4363 893
spec 4432 4392 4433
spec 4427 4393 4434
refl 4418
law 4436
subst 4422 4417 4395 4435 4437
+ 4411 1
+ 4410 4425
= 4439 4440
* 17 112
+ 4442 5
+ 4443 1
+ 4442 8
= 4444 4445
all 4446
spec 23 64 893
spec 4447 4363 4448
spec 4441 4408 4449
subst 4416 4418 4396 4438 4450
* 5 1962
* 213 1962
+ 4452 4453
* 17 4404
* 498 4404
+ 4455 4456
= 4457 1
+ 4407 4453
+ 4411 4456
= 4460 4439
= 4456 1
* 213 1
+ 4463 4351
* 498 5
+ 4465 4357
= 4466 1
+ 4392 4351
+ 4412 4357
= 4469 4423
* 498 1
* 1 498
= 4471 4472
spec 66 213 893
spec 4473 112 4474
refl 4468
law 4476
subst 4470 4351 4393 4475 4477
+ 1 4357
= 4466 4479
spec 4473 1 4474
refl 4464
law 4482
subst 4480 4463 4392 4481 4483
subst 4467 4468 4408 4478 4484
* 498 8
+ 4465 4471
= 4486 4487
* 362 8
* 362 5
* 362 1
+ 4490 4491
= 4489 4492
all 4493
spec 74 213 893
spec 4494 1 4495
spec 4488 112 4496
subst 4462 4464 4408 4485 4497
refl 4459
law 4499
subst 4461 4453 4408 4498 4500
+ 1 4456
= 4457 4502
= 4455 1
+ 59 4363
+ 69 4369
+ 1 4369
= 4506 4507
* 1 17
= 70 4509
spec 66 5 893
spec 4510 1 4511
refl 4505
law 4513
subst 4508 59 64 4512 4514
* 112 8
* 112 1
+ 148 4517
= 4516 4518
all 4519
spec 74 5 893
spec 4520 1 4521
spec 72 112 4522
subst 4504 4505 4407 4515 4523
refl 4454
law 4525
subst 4503 4452 4407 4524 4526
subst 4458 4459 4409 4501 4527
* 4403 1
+ 70 4471
= 4529 4530
* 135 1
+ 4517 59
= 4532 4533
all 4534
spec 80 5 893
spec 4535 213 4536
spec 4531 1962 4537
subst 4406 4454 4409 4528 4538
subst 4406 4409 4396 4451 4539
* 4401 113
* 4403 3877
= 4542 4529
refl 4541
law 4544
subst 4543 113 1962 3882 4545
* 1 3877
= 4398 4547
+ 498 1
+ 1 498
= 4549 4550
spec 15 213 893
spec 4551 5 4552
refl 4397
law 4554
subst 4548 4374 4401 4553 4555
subst 4400 4541 4402 4546 4556
subst 4400 4402 4396 4540 4557
subst 4399 4397 4396 4558 4555
+ 4392 4363
+ 64 4560
+ 4393 4561
+ 4412 4369
+ 4410 4563
+ 4413 4564
= 4565 1
+ 4393 4560
+ 64 4567
+ 4413 4563
+ 4410 4569
= 4570 4421
= 4569 1
+ 4393 4363
+ 4392 4573
+ 4413 4369
+ 4412 4575
= 4576 4423
+ 4413 1
+ 1 4413
= 4578 4579
spec 15 4393 893
spec 4580 4363 4581
refl 4574
law 4583
subst 4577 4573 4394 4582 4584
+ 4413 4423
+ 4412 4578
= 4586 4587
* 213 362
+ 4589 8
+ 4589 1
+ 5 4591
= 4590 4592
all 4593
spec 34 4393 893
spec 4594 4392 4595
spec 4588 4363 4596
subst 4572 4574 4395 4585 4597
refl 4568
law 4599
subst 4571 4567 4395 4598 4600
+ 4413 4421
+ 4410 4578
= 4602 4603
spec 4594 64 4595
spec 4604 4560 4605
subst 4566 4568 4396 4601 4606
* 4374 1
+ 4363 4608
+ 4393 4609
+ 4413 4382
= 4611 4578
= 4382 1
+ 64 4392
+ 4363 4614
+ 4410 4412
+ 4369 4616
= 4617 1
+ 4363 4392
+ 64 4619
+ 4369 4412
+ 4410 4621
= 4622 4421
= 4425 4507
spec 15 4363 893
spec 4624 4392 4625
refl 4620
law 4627
subst 4623 4619 4560 4626 4628
+ 4369 4421
= 4630 4440
spec 4432 64 4433
spec 4631 4392 4632
subst 4618 4620 4561 4629 4633
= 4382 4425
= 4381 1
* 4401 1
* 4403 5
= 4638 1
+ 59 4463
+ 69 4465
= 4641 1
+ 64 4463
+ 4410 4465
= 4644 4421
refl 4643
law 4646
subst 4645 4463 4392 4481 4647
+ 1 4465
= 4641 4649
refl 4640
law 4651
subst 4650 59 64 4512 4652
subst 4642 4643 4614 4648 4653
spec 4531 1 4537
subst 4639 4640 4614 4654 4655
= 4381 64
refl 4608
law 4658
subst 4657 4374 4401 4553 4659
subst 4636 4637 4614 4656 4660
refl 4609
law 4662
subst 4635 4608 4614 4661 4663
subst 4613 4615 4561 4634 4664
refl 4610
law 4666
subst 4612 4609 4561 4665 4667
+ 1 4382
= 4383 4669
+ 4351 4609
refl 4671
law 4672
subst 4670 4351 4393 4475 4673
subst 4391 4610 4562 4668 4674
subst 4391 4562 4396 4607 4675
subst 4391 4396 4397 4559 4676
subst 4385 113 17 4390 4677
subst 4373 4374 127 4380 4678
mp 4367 4368 4679
intro 4680
mp 4362 893 4681
intro 4682
gen 4683
mp 116 893 4684
intro 4685
dne 4686
mp 4356 893 4687
intro 4688
gen 4689
mp 131 893 4690
intro 4691
dne 4692
intro 4693
intro 4694
gen 4695
gen 4696
gen 4697
gen 4698
mp 158 4350 4699
intro 4700
+ 213 112
+ 4702 1
= 4703 133
imp 4704 89
all 4705
imp 4706 89
+ 498 127
+ 4708 1
= 4709 4702
imp 4710 89
all 4711
imp 4712 89
+ 4702 8
= 4714 133
spec 4711 8 893
+ 4708 18
= 4717 1962
+ 4375 1
= 4717 4719
= 4717 1
+ 112 213
+ 5 4722
+ 1 4723
+ 4374 113
+ 4375 3877
= 1 4726
= 4726 1
+ 4401 1962
+ 4403 4404
= 4730 1
+ 1 4722
+ 5 4732
spec 4213 1 4214
spec 32 4722 4734
+ 213 1962
+ 5 4736
+ 498 4404
+ 17 4738
= 4739 25
= 4738 1
+ 1 4702
+ 5 4708
= 4743 8
spec 4551 112 4552
refl 4742
law 4746
subst 4744 4702 4722 4745 4747
+ 498 8
+ 5 4549
= 4749 4750
+ 362 8
+ 5 2628
= 4752 4753
all 4754
spec 34 213 893
spec 4755 1 4756
spec 4751 112 4757
subst 4741 4742 4732 4748 4758
refl 4737
law 4760
subst 4740 4736 4732 4759 4761
+ 4403 1
+ 17 4549
= 4763 4764
+ 135 1
= 4766 4210
all 4767
spec 23 5 893
spec 4768 213 4769
spec 4765 1962 4770
subst 4731 4737 4733 4762 4771
subst 4731 4733 4724 4735 4772
+ 4401 113
+ 4403 3877
= 4775 4763
refl 4774
law 4777
subst 4776 113 1962 3882 4778
+ 1 3877
= 4726 4780
refl 4725
law 4782
subst 4781 4374 4401 4553 4783
subst 4728 4774 4729 4779 4784
subst 4728 4729 4724 4773 4785
subst 4727 4725 4724 4786 4783
+ 4722 13
+ 127 498
+ 5 17
+ 4789 4790
= 4791 1
+ 1 4401
+ 112 4793
+ 5 4403
+ 127 4795
= 4796 1
+ 112 4401
+ 1 4798
+ 127 4403
+ 5 4800
= 4801 8
+ 127 25
+ 17 128
= 4803 4804
spec 3893 5 3894
spec 4805 213 4806
refl 4799
law 4808
subst 4802 4798 4723 4807 4809
+ 127 8
+ 5 128
= 4811 4812
spec 3893 1 3894
spec 4813 4401 4814
subst 4797 4799 4724 4810 4815
+ 213 13
+ 112 4817
+ 498 4790
+ 127 4819
= 4820 128
= 4819 1
+ 1 4374
+ 5 4375
= 4824 8
refl 4823
law 4826
subst 4825 4374 4401 4553 4827
spec 4751 5 4757
subst 4822 4823 4793 4828 4829
refl 4818
law 4831
subst 4821 4817 4793 4830 4832
+ 4789 1
+ 127 4549
= 4834 4835
+ 4374 1
= 4837 3889
all 4838
spec 23 112 893
spec 4839 213 4840
spec 4836 13 4841
subst 4792 4818 4794 4833 4842
subst 4792 4794 4724 4816 4843
+ 4722 8
+ 4789 18
= 4846 4834
refl 4845
law 4848
subst 4847 8 13 4172 4849
+ 1 18
= 4717 4851
refl 4714
law 4853
subst 4852 4702 4722 4745 4854
subst 4721 4845 4788 4850 4855
subst 4721 4788 4724 4844 4856
subst 4721 4724 4725 4787 4857
subst 4720 113 17 4390 4858
subst 4718 4374 127 4380 4859
mp 4715 4716 4860
intro 4861
mp 4713 893 4862
intro 4863
gen 4864
mp 116 893 4865
intro 4866
dne 4867
mp 4707 893 4868
intro 4869
gen 4870
mp 131 893 4871
intro 4872
dne 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 145 4701 4880
intro 4881
= 128 17
imp 4883 89
all 4884
imp 4885 89
= 3890 112
imp 4887 89
all 4888
imp 4889 89
= 4811 17
spec 4888 8 893
+ 213 18
= 4893 1
= 4893 13
+ 213 17
= 1 4896
refl 3877
law 4898
subst 4897 3877 112 893 4899
subst 1964 112 3877 4900 2104
+ 1 4404
+ 3877 1
+ 4896 5
= 1 4904
= 4904 1
+ 4404 1
+ 17 213
+ 4908 5
= 4909 1
+ 5 3237
spec 32 127 4734
+ 17 4374
= 4913 25
= 3890 3240
spec 15 127 893
spec 4915 1 4916
refl 4812
law 4918
subst 4914 128 3237 4917 4919
+ 4908 1
+ 17 3890
= 4921 4922
spec 4768 127 4769
spec 4923 1 4924
subst 4910 4812 4911 4920 4925
subst 4910 4911 4902 4912 4926
= 4904 13
spec 4915 5 4916
refl 4903
law 4930
subst 4928 3877 4404 4929 4931
subst 4906 4907 4902 4927 4932
subst 4905 4903 4902 4933 4931
+ 127 13
+ 213 4790
= 4936 1
+ 5 4896
= 4938 8
refl 4780
law 4940
subst 4939 3877 4404 4929 4941
all 4751
spec 34 127 893
spec 4943 1 4944
spec 3892 5 4945
subst 4937 4780 4902 4942 4946
= 4893 3890
refl 4811
law 4949
subst 4948 8 13 4172 4950
subst 4894 4935 4902 4947 4951
subst 4894 4902 4903 4934 4952
subst 4895 3877 112 4901 4953
subst 4894 113 17 4390 4954
mp 4891 4892 4955
intro 4956
mp 4890 893 4957
intro 4958
gen 4959
mp 116 893 4960
intro 4961
dne 4962
mp 4886 893 4963
intro 4964
gen 4965
mp 116 893 4966
intro 4967
dne 4968
intro 4969
intro 4970
gen 4971
gen 4972
gen 4973
mp 126 4882 4974
intro 4975
= 3908 1
spec 106 0 893
= 3987 1
subst 4979 5 1 893 4158
mp 4977 4978 4980
intro 4981
intro 4982
gen 4983
gen 4984
mp 111 4976 4985
intro 4986
= 3900 176
spec 100 51 893
= 1 6
subst 4990 176 329 3922 4127
subst 3905 329 176 4991 3902
mp 4988 4989 4992
intro 4993
gen 4994
mp 103 4987 4995
intro 4996
spec 95 1 893
spec 3 1 893
mp 3 4998 4999
intro 5000
gen 5001
mp 98 4997 5002
intro 5003
= 3906 1
spec 90 0 893
mp 5005 5006 3912
intro 5007
gen 5008
mp 93 5004 5009
intro 5010
* 69 176
* 5 176
* 17 5013
= 5012 5014
imp 84 5015
all 5016
* 59 0
* 1 0
* 5 5019
= 5018 5020
ind 84
* 69 0
= 5023 1
= 0 1
* 5 0
* 17 0
= 5027 70
= 1 5026
mul0 1
law 5030
refl 5019
law 5032
subst 5029 5019 0 5031 5033
refl 5026
law 5035
subst 5028 0 5019 5034 5036
= 1 5027
mul0 5
law 5039
subst 5038 5026 0 5040 5036
subst 5025 5026 5020 5037 5041
mul0 59
law 5043
subst 5024 0 5020 5042 5044
mp 5021 5022 5045
* 112 17
* 5047 6
= 5048 1
+ 82 69
* 5047 5
+ 5051 5047
= 5052 1
+ 83 69
* 112 69
+ 5055 5047
= 5056 1
+ 59 5
* 17 5058
+ 69 17
* 112 5060
= 5061 4517
* 17 6
= 1 5063
mulS 5 1
law 5065
refl 5013
law 5067
subst 5064 5013 5058 5066 5068
refl 5059
law 5070
subst 5062 5058 5013 5069 5071
= 1 5061
+ 69 1
* 112 5074
+ 5055 4517
= 5075 5076
* 127 8
* 127 5
+ 5079 4364
= 5078 5080
all 5081
spec 74 17 893
spec 5082 59 5083
spec 5077 5 5084
subst 5073 5059 5054 5085 5071
subst 5057 5059 5014 5072 5086
+ 1 5047
= 5052 5088
refl 5050
law 5090
subst 5089 82 83 893 5091
subst 5053 5054 5014 5087 5092
mulS 69 1
law 5094
subst 5049 5050 5014 5093 5095
intro 5096
gen 5097
mp 5017 5046 5098
gen 5099
gen 5100
mp 87 5011 5101
intro 5102
* 1955 5
= 5104 1
* 1 18
* 5 1955
= 5107 1
+ 4509 64
+ 4363 4410
= 5110 1
+ 70 64
+ 148 4410
+ 148 1
= 5113 5114
spec 66 1 893
spec 65 5 5116
refl 5112
law 5118
subst 5115 64 59 5117 5119
+ 1 4410
= 5110 5121
spec 65 17 5116
refl 5109
law 5124
subst 5122 4509 70 5123 5125
subst 5111 5112 77 5120 5126
* 5 113
+ 4363 59
= 5128 5129
spec 74 1 893
spec 73 17 5131
spec 5130 5 5132
subst 5108 5109 77 5127 5133
* 1955 1
* 1 1955
= 5135 5136
spec 66 18 893
spec 5137 1 5138
subst 5105 5106 77 5134 5139
gen 5140
gen 5141
gen 5142
mp 81 5103 5143
intro 5144
* 17 4138
* 17 176
+ 69 5147
= 5146 5148
imp 72 5149
all 5150
* 5 3906
+ 59 5026
= 5152 5153
ind 72
* 17 3908
= 5156 1
= 69 1
+ 59 0
+ 69 0
= 5160 5074
refl 5159
law 5162
subst 5161 0 5026 5041 5163
= 1 5160
add0 59
law 5166
subst 5165 5159 59 5167 5163
subst 5158 5159 5153 5164 5168
= 5156 70
refl 5152
law 5171
subst 5170 3906 1 3912 5172
subst 5157 59 5153 5169 5173
mp 5154 5155 5174
* 112 4152
= 5176 1
* 17 9
* 112 384
= 5179 1
+ 68 17
* 112 18
+ 5182 112
= 5183 1
+ 71 17
+ 5047 148
+ 5186 112
= 5187 1
+ 70 17
+ 69 5189
+ 148 112
+ 5047 5191
+ 5047 1
= 5192 5193
* 112 6
= 1 5195
mulS 17 1
law 5197
refl 5147
law 5199
subst 5196 5147 5189 5198 5200
refl 5190
law 5202
subst 5194 5189 5147 5201 5203
+ 5186 1
+ 5047 5114
= 5205 5206
* 127 112
+ 5208 5
+ 5209 1
+ 5208 8
= 5210 5211
all 5212
spec 23 69 893
spec 5213 70 5214
spec 5207 17 5215
subst 5188 5190 5148 5204 5216
= 5183 1962
refl 5181
law 5219
subst 5218 68 71 893 5220
subst 5184 5185 5148 5217 5221
mulS 17 8
law 5223
subst 5180 5181 5148 5222 5224
= 5176 4517
addS 5 1
law 5227
refl 5146
law 5229
subst 5226 4138 9 5228 5230
subst 5177 5178 5148 5225 5231
intro 5232
gen 5233
mp 5151 5175 5234
gen 5235
gen 5236
mp 75 5145 5237
intro 5238
* 176 5
= 5013 5240
imp 65 5241
all 5242
= 5019 48
ind 65
= 5026 1
* 0 5
= 1 5247
spec 49 1 893
refl 48
law 5250
subst 5248 48 0 5249 5251
subst 5246 0 48 5252 5031
mp 5244 5245 5253
= 5063 1
= 5060 1
+ 64 5
* 6 17
= 1 5258
spec 62 1 893
spec 61 5 5260
refl 5240
law 5262
subst 5259 5240 5257 5261 5263
= 5060 42
refl 5058
law 5266
subst 5265 59 64 893 5267
subst 5256 5257 5240 5264 5268
subst 5255 5058 5240 5269 5066
intro 5270
gen 5271
mp 5243 5254 5272
gen 5273
mp 67 5239 5274
intro 5275
* 6 176
+ 5013 176
= 5277 5278
imp 61 5279
all 5280
* 176 0
+ 5019 0
= 5282 5283
ind 61
* 6 0
= 5286 1
+ 5026 0
= 1 5288
add0 5019
law 5290
refl 5283
law 5292
subst 5289 5283 5019 5291 5293
subst 5025 5019 5283 5294 5034
mul0 176
law 5296
subst 5287 0 5283 5295 5297
mp 5284 5285 5298
* 159 6
= 5300 1
+ 58 6
* 159 5
+ 5303 159
= 5304 1
+ 60 6
+ 69 5
+ 5307 159
= 5308 1
+ 60 5
s 5310
+ 5307 17
s 5312
= 5313 1
+ 5058 1
s 5315
+ 5060 5
s 5317
= 5318 1
+ 5058 176
+ 5060 6
= 5321 4140
refl 5320
law 5323
subst 5322 5058 5013 5069 5324
= 1 5321
addS 5058 1
law 5327
subst 5326 5320 5316 5328 5324
subst 5319 5320 5278 5325 5329
= 5313 176
+ 5307 1
+ 5074 5
= 5332 5333
+ 5047 5
+ 5335 1
+ 5193 5
= 5336 5337
all 5338
spec 29 59 893
spec 5339 1 5340
spec 5334 5 5341
refl 5311
law 5343
subst 5331 5310 5315 5342 5344
subst 5314 5316 5278 5330 5345
addS 60 5
law 5347
subst 5309 5311 5278 5346 5348
= 5304 4144
refl 5302
law 5351
subst 5350 58 60 893 5352
subst 5305 5306 5278 5349 5353
mulS 6 1
law 5355
subst 5301 5302 5278 5354 5356
intro 5357
gen 5358
mp 5281 5299 5359
gen 5360
mp 63 5276 5361
intro 5362
* 51 176
= 5364 176
imp 56 5365
all 5366
* 51 0
= 5368 0
ind 56
mul0 51
law 5371
mp 5369 5370 5372
* 51 6
= 5374 1
+ 55 51
+ 330 51
= 5377 1
+ 55 0
s 5379
+ 330 0
s 5381
= 5382 1
s 55
= 331 176
refl 5384
law 5386
subst 5385 55 1 893 5387
= 5382 176
add0 55
law 5390
refl 5380
law 5392
subst 5389 5379 55 5391 5393
subst 5383 5384 176 5388 5394
addS 55 0
law 5396
subst 5378 5380 176 5395 5397
mulS 51 1
law 5399
subst 5375 5376 176 5398 5400
intro 5401
gen 5402
mp 5367 5373 5403
mp 57 5363 5404
intro 5405
* 5 51
= 5407 1
+ 5019 1
+ 5026 5
= 5410 1
= 5410 13
refl 5409
law 5413
subst 5412 5019 0 5031 5414
subst 5411 2 1 4999 5415
mulS 1 0
law 5417
subst 5408 5409 1 5416 5418
gen 5419
mp 54 5406 5420
intro 5421
* 0 176
= 5423 0
imp 49 5424
all 5425
* 0 0
= 5427 0
ind 49
mul0 0
law 5430
mp 5428 5429 5431
* 0 6
= 5433 1
+ 48 0
+ 5247 0
= 5436 1
add0 48
law 5438
subst 5437 48 0 893 5439
mulS 0 1
law 5441
subst 5434 5435 0 5440 5442
intro 5443
gen 5444
mp 5426 5432 5445
mp 50 5422 5446
intro 5447
= 113 25
imp 5449 1429
= 128 8
= 127 5
imp 5451 5452
all 5453
spec 40 17 893
spec 5454 5 5455
spec 5450 1 5456
= 135 1
= 4256 1
spec 14 5 3901
subst 5459 13 8 5460 893
subst 5458 42 8 5461 4299
mp 36 5457 5462
intro 5463
gen 5464
gen 5465
gen 5466
mp 47 5448 5467
intro 5468
+ 17 176
= 5470 4138
imp 5471 37
imp 38 5472
all 5473
= 3908 3906
imp 5475 104
ind 38
subst 4979 3906 1 3912 893
subst 798 3908 1 5478 4161
intro 5479
mp 5476 5477 5480
= 4251 9
inj 25 8
law 5483
+ 112 6
= 5485 1
subst 5486 4138 9 5228 893
= 1 5485
addS 17 1
law 5489
refl 5470
law 5491
subst 5488 5470 4251 5490 5492
subst 4254 5470 9 5487 5493
mp 5482 5484 5494
mp 36 893 5495
intro 5496
intro 5497
gen 5498
mp 5474 5481 5499
gen 5500
gen 5501
mp 41 5469 5502
intro 5503
+ 112 18
= 5505 1
+ 1955 5
= 5507 1
+ 4790 1
+ 17 112
+ 5510 1
+ 17 113
= 5511 5512
spec 4768 17 4769
spec 5513 1 5514
= 5507 13
spec 4267 5 4268
refl 19
law 5518
subst 5516 18 4790 5517 5519
subst 5508 5509 31 5515 5520
= 1 5507
+ 1955 1
+ 112 25
= 5523 5524
= 4903 4811
all 5526
spec 23 17 893
spec 5527 5 5528
spec 5525 1 5529
subst 5522 19 20 5530 5519
subst 5506 19 31 5521 5531
gen 5532
gen 5533
gen 5534
mp 35 5504 5535
intro 5536
+ 17 13
+ 135 17
= 1 5539
spec 5527 1 5528
spec 4767 5 5541
refl 26
law 5543
subst 5540 26 5538 5542 5544
= 5505 113
refl 20
law 5547
subst 5546 8 13 4172 5548
subst 5506 5538 26 5545 5549
subst 5508 20 26 5550 5530
gen 5551
gen 5552
gen 5553
mp 30 5537 5554
intro 5555
+ 18 176
+ 17 4138
= 5557 5558
imp 21 5559
all 5560
+ 8 0
+ 5 3906
= 5562 5563
ind 21
+ 18 0
= 5566 1
= 18 25
= 1 3908
refl 3906
law 5570
subst 5569 3906 1 3912 5571
subst 5568 1 3906 5572 2230
add0 8
law 5574
subst 5567 8 5563 5573 5575
mp 5564 5565 5576
+ 1955 6
= 5578 1
s 19
s 5507
= 5581 1
s 20
s 5505
= 5584 1
+ 17 9
+ 112 384
= 5587 113
= 1 4152
subst 5589 4138 9 5228 4220
refl 5586
law 5591
subst 5588 9 4138 5590 5592
= 1 5587
addS 17 8
law 5595
subst 5594 5586 5583 5596 5592
subst 5585 5586 5558 5593 5597
= 5581 176
refl 5580
law 5600
subst 5599 19 20 893 5601
subst 5582 5583 5558 5598 5602
addS 18 1
law 5604
subst 5579 5580 5558 5603 5605
intro 5606
gen 5607
mp 5561 5577 5608
gen 5609
gen 5610
mp 24 5556 5611
intro 5612
+ 176 5
= 4138 5614
imp 14 5615
all 5616
= 3906 2
ind 14
+ 0 5
= 1 5620
refl 2
law 5622
subst 5621 2 1 4999 5623
subst 4977 1 2 5624 3912
mp 5618 5619 5625
= 384 1
s 13
+ 6 17
= 1 5629
spec 11 1 893
spec 10 5 5631
refl 5614
law 5633
subst 5630 5614 5628 5632 5634
= 384 176
refl 9
law 5637
subst 5636 8 13 893 5638
subst 5627 5628 5614 5635 5639
subst 4153 9 5614 5640 5228
intro 5641
gen 5642
mp 5617 5626 5643
gen 5644
mp 16 5613 5645
intro 5646
+ 6 176
s 4138
= 5648 5649
imp 10 5650
all 5651
+ 176 0
= 5653 3907
ind 10
+ 6 0
= 5656 1
subst 4102 1 3906 5572 4127
add0 176
law 5659
subst 5657 176 3907 5658 5660
mp 5654 5655 5661
+ 159 6
= 5663 1
s 7
s 4154
= 5666 1
s 9
s 384
= 5669 176
refl 5668
law 5671
subst 5670 9 4138 5590 5672
= 5666 176
refl 5665
law 5675
subst 5674 7 9 893 5676
subst 5667 5668 5649 5673 5677
addS 6 1
law 5679
subst 5664 5665 5649 5678 5680
intro 5681
gen 5682
mp 5652 5662 5683
gen 5684
mp 12 5647 5685
intro 5686
+ 0 176
= 5688 176
imp 3 5689
all 5690
+ 0 0
= 5692 0
ind 3
add0 0
law 5695
mp 5693 5694 5696
+ 0 6
= 5698 1
s 2
s 5620
= 5701 176
refl 5700
law 5703
subst 5702 2 1 893 5704
addS 0 1
law 5706
subst 5699 5700 176 5705 5707
intro 5708
gen 5709
mp 5691 5697 5710
mp 4 5687 5711"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((n2 + n8) * (n2 + n8)) + n2)) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n4 = n5))))))))) :=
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
