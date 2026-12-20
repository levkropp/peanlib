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
v n7
+ 62 22
* 63 63
+ 64 62
s 65
v n8
* 66 67
s 68
= 38 69
imp 70 8
all 71
imp 72 8
v n9
* 2 69
+ 75 4
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 23
* 87 45
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 52 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 102 8
imp 83 103
imp 104 8
imp 105 8
imp 61 106
imp 107 8
imp 108 8
all 109
imp 110 8
imp 111 8
all 112
imp 113 8
imp 42 114
all 115
imp 116 8
imp 36 117
imp 118 8
imp 119 8
imp 21 120
imp 121 8
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
= 2 0
imp 128 129
all 130
all 131
all 132
all 133"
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
v n7
+ 357 107
* 358 358
+ 359 357
s 360
v n8
* 361 362
s 363
= 7 364
imp 365 89
all 366
imp 367 89
v n9
* 1 364
+ 370 5
= 369 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 368 376
imp 377 89
s 18
+ 379 1
s 229
* 381 122
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 18
= 208 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
imp 378 397
imp 398 89
imp 399 89
imp 304 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 356 408
all 409
imp 410 89
imp 352 411
imp 412 89
imp 413 89
imp 339 414
imp 415 89
imp 416 89
all 417
imp 418 89
imp 419 89
all 420
hyp
= 5 0
= 17 0
* 51 17
s 425
= 207 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 122
= 107 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
= 7 426
imp 440 89
all 441
imp 442 89
+ 431 5
= 107 444
imp 445 89
all 446
imp 447 89
imp 448 89
imp 443 449
imp 450 89
= 107 1
imp 451 452
imp 439 453
* 51 107
s 455
= 155 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 17
= 122 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
= 7 456
imp 470 89
all 471
imp 472 89
+ 461 5
= 122 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 473 479
imp 480 89
imp 481 99
imp 469 482
all 483
v n6
= 485 297
imp 486 89
all 487
imp 488 89
imp 489 89
imp 295 490
imp 491 89
= 485 309
imp 493 89
all 494
imp 495 89
imp 496 89
imp 308 497
imp 498 89
imp 499 99
imp 492 500
all 501
all 502
all 503
spec 322 5 422
spec 504 1 505
spec 320 0 506
spec 484 17 507
spec 454 0 508
mp 352 509 422
mp 339 510 422
intro 511
mp 410 422 422
intro 513
intro 514
mp 412 422 515
intro 516
dne 517
mp 410 512 518
intro 519
mp 352 422 422
intro 521
intro 522
mp 412 422 523
intro 524
dne 525
mp 352 520 526
intro 527
mp 413 422 422
intro 529
intro 530
mp 415 422 531
intro 532
dne 533
mp 413 528 534
intro 535
mp 339 422 422
intro 537
intro 538
mp 415 422 539
intro 540
dne 541
mp 339 536 542
intro 543
mp 416 544 422
mp 424 422 545
intro 546
gen 547
mp 418 422 548
intro 549
dne 550
mp 423 422 551
intro 552
gen 553
mp 421 422 554
intro 555
dne 556
intro 557
gen 558
gen 559
gen 560
gen 561
intro 562
* 291 1
+ 564 5
= 565 208
imp 566 89
all 567
imp 568 89
imp 569 89
imp 308 570
imp 571 89
+ 564 17
= 573 208
imp 574 89
all 575
imp 576 89
imp 577 89
imp 295 578
imp 579 89
* 206 208
s 581
= 340 582
imp 583 89
all 584
imp 585 89
* 582 1
+ 587 107
= 588 485
imp 589 89
all 590
imp 591 89
imp 592 89
imp 586 593
imp 594 89
= 7 582
imp 596 89
all 597
imp 598 89
+ 587 5
= 600 485
imp 601 89
all 602
imp 603 89
imp 604 89
imp 599 605
imp 606 89
= 17 1
imp 607 608
imp 595 609
* 209 485
s 611
= 155 612
imp 613 89
all 614
imp 615 89
* 612 1
+ 617 17
= 618 357
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
= 7 612
imp 626 89
all 627
imp 628 89
+ 617 5
= 630 357
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 99
imp 625 638
all 639
= 235 362
imp 641 89
all 642
imp 643 89
imp 644 89
imp 233 645
imp 646 89
= 247 362
imp 648 89
all 649
imp 650 89
imp 651 89
imp 246 652
imp 653 89
imp 654 99
imp 647 655
all 656
all 657
spec 259 122 422
spec 658 261 659
spec 640 5 660
spec 610 1 661
* 1 582
+ 663 5
= 485 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 599 669
imp 670 89
imp 671 607
* 154 485
s 673
= 7 674
imp 675 89
all 676
imp 677 89
* 1 674
+ 679 5
= 357 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 678 685
imp 686 89
* 674 1
+ 688 5
= 689 357
imp 690 89
all 691
imp 692 89
imp 693 89
imp 678 694
imp 695 89
imp 687 696
all 697
= 362 268
imp 699 89
all 700
imp 701 89
imp 702 89
imp 266 703
imp 704 89
= 277 362
imp 706 89
all 707
imp 708 89
imp 709 89
imp 266 710
imp 711 89
imp 705 712
all 713
all 714
spec 288 122 422
spec 715 107 716
spec 698 17 717
spec 672 5 718
mp 304 719 422
mp 580 662 720
spec 672 1 718
mp 316 722 422
mp 572 721 723
intro 724
intro 725
gen 726
gen 727
gen 728
gen 729
gen 730
mp 323 563 731
intro 732
mp 266 422 422
intro 734
intro 735
mp 274 422 736
intro 737
dne 738
mp 266 422 739
mp 272 422 422
intro 741
intro 742
mp 274 422 743
intro 744
dne 745
spec 575 1 422
* 291 5
+ 748 17
= 749 1
= 1 208
refl 122
law 752
subst 751 122 268 422 753
= 749 42
= 564 296
spec 66 262 422
spec 756 1 757
refl 277
law 759
subst 755 276 267 758 760
subst 750 268 122 754 761
mp 278 747 762
intro 763
mp 577 422 764
intro 765
gen 766
mp 271 746 767
intro 768
dne 769
mp 281 740 770
intro 771
intro 772
gen 773
gen 774
gen 775
gen 776
mp 289 733 777
intro 778
imp 219 89
all 780
= 107 17
+ 214 17
= 215 783
+ 1 122
+ 1 107
= 785 786
= 122 107
imp 787 788
+ 1 208
= 790 13
= 208 5
imp 791 792
all 793
spec 46 107 422
spec 794 17 795
spec 789 214 796
* 209 17
+ 798 122
= 799 1
= 485 1
* 209 1
+ 802 107
+ 798 107
= 803 804
= 1 5
= 1 17
= 8 107
imp 808 89
all 809
imp 810 89
imp 811 608
imp 116 812
spec 197 5 422
spec 813 1 814
= 340 209
imp 816 89
all 817
imp 818 89
s 485
= 207 820
imp 821 89
all 822
imp 823 89
* 209 5
+ 825 107
= 826 485
+ 802 122
= 828 485
imp 829 182
imp 827 830
imp 824 831
+ 209 1
s 357
= 833 834
imp 835 89
all 836
imp 837 89
* 820 5
+ 839 122
= 840 357
* 820 1
+ 842 208
= 843 357
imp 844 182
imp 841 845
imp 838 846
all 847
+ 820 1
s 362
= 849 850
imp 851 89
all 852
imp 853 89
* 834 5
+ 855 208
= 856 362
* 834 1
+ 858 17
= 859 362
imp 860 182
imp 857 861
imp 854 862
all 863
all 864
s 369
= 207 866
imp 867 89
all 868
imp 869 89
* 850 5
+ 871 107
= 872 369
* 850 1
+ 874 17
= 875 369
imp 876 182
imp 873 877
imp 870 878
all 879
all 880
all 881
v n10
= 215 883
= 218 883
imp 885 182
imp 884 886
imp 213 887
all 888
all 889
all 890
all 891
spec 227 208 422
spec 892 122 893
spec 882 17 894
spec 865 107 895
spec 848 1 896
spec 832 5 897
mp 819 898 422
mp 219 899 422
mp 216 900 422
mp 103 815 901
= 833 820
imp 903 89
all 904
imp 905 89
= 799 485
= 803 485
imp 908 811
imp 907 909
imp 906 910
= 849 834
imp 912 89
all 913
imp 914 89
+ 839 208
= 916 357
+ 842 122
= 918 357
imp 919 182
imp 917 920
imp 915 921
all 922
+ 834 1
= 924 850
imp 925 89
all 926
imp 927 89
+ 855 485
= 929 362
imp 930 861
imp 928 931
all 932
all 933
spec 882 107 894
spec 934 17 935
spec 923 5 936
spec 911 1 937
mp 213 938 422
mp 216 939 422
mp 219 940 422
mp 182 902 941
refl 5
law 943
subst 807 5 1 942 944
refl 1
law 946
subst 806 1 5 945 947
refl 783
law 949
subst 805 5 1 948 950
= 1 826
refl 218
law 953
subst 952 218 208 422 954
subst 801 218 783 951 955
subst 800 208 783 956 422
mp 784 797 957
mp 782 422 958
intro 959
gen 960
mp 781 422 961
intro 962
dne 963
mp 37 422 964
intro 965
gen 966
mp 238 422 967
intro 968
dne 969
intro 970
mp 251 422 422
intro 972
intro 973
mp 253 422 974
intro 975
dne 976
mp 251 971 977
intro 978
mp 246 422 422
intro 980
intro 981
mp 253 422 982
intro 983
dne 984
mp 246 979 985
intro 986
mp 254 987 422
intro 988
mp 239 422 422
intro 990
intro 991
mp 241 422 992
intro 993
dne 994
mp 239 989 995
intro 996
mp 233 422 422
intro 998
intro 999
mp 241 422 1000
intro 1001
dne 1002
mp 233 997 1003
intro 1004
mp 242 1005 422
intro 1006
intro 1007
gen 1008
gen 1009
gen 1010
gen 1011
mp 260 779 1012
intro 1013
s 799
+ 1015 1
= 1016 799
imp 1017 89
all 1018
imp 1019 89
spec 167 215 422
+ 826 1
= 1022 799
imp 1023 89
all 1024
imp 1025 89
= 1016 826
imp 1027 89
all 1028
imp 1029 89
* 820 107
+ 1031 208
s 1032
+ 1033 1
* 820 17
+ 1035 122
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
+ 1036 1
= 1041 5
imp 1042 89
all 1043
imp 1044 89
= 1034 5
imp 1046 89
all 1047
imp 1048 89
imp 1045 1049
imp 1040 1050
* 834 122
+ 1052 485
s 1053
+ 1054 1
= 1055 17
imp 1056 89
all 1057
imp 1058 89
= 1055 5
imp 1060 89
all 1061
imp 1062 89
imp 103 1063
imp 1059 1064
all 1065
s 215
spec 120 1067 422
spec 1066 218 1068
spec 1051 215 1069
+ 798 209
+ 1071 1
= 1072 826
imp 1073 89
all 1074
imp 1075 89
= 1016 1071
imp 1077 89
all 1078
imp 1079 89
+ 1031 820
= 1034 1081
imp 1082 89
all 1083
imp 1084 89
+ 1081 1
= 1086 5
imp 1087 89
all 1088
imp 1089 89
imp 1090 1049
imp 1085 1091
+ 214 206
spec 1066 1093 1068
spec 1092 218 1094
+ 798 206
+ 1096 1
= 1097 1071
imp 1098 89
all 1099
imp 1100 89
= 1016 1096
imp 1102 89
all 1103
imp 1104 89
+ 1031 209
= 1034 1106
imp 1107 89
all 1108
imp 1109 89
+ 1106 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 1049
imp 1110 1116
+ 214 229
spec 1066 1118 1068
spec 1117 1093 1119
= 1067 1118
= 1015 1
imp 1122 1049
spec 105 1067 422
spec 1123 1118 1124
= 1 1096
addS 214 107
law 1127
refl 1118
law 1129
subst 1126 1118 1067 1128 1130
mp 1121 1125 1131
mp 1105 1120 1132
+ 798 1
= 1134 798
imp 1135 89
all 1136
imp 1137 89
+ 1031 1
= 1139 1031
imp 1140 89
all 1141
imp 1142 89
= 833 5
imp 1144 89
all 1145
imp 1146 89
+ 1031 5
= 1111 1148
imp 1149 89
all 1150
imp 1151 89
imp 1147 1152
imp 1143 1153
+ 1052 1
= 1155 1052
imp 1156 89
all 1157
imp 1158 89
+ 1052 17
+ 1160 1
+ 1052 5
= 1161 1162
imp 1163 89
all 1164
imp 1165 89
imp 103 1166
imp 1159 1167
all 1168
* 850 208
+ 1170 1
= 1171 107
imp 1172 89
all 1173
imp 1174 89
+ 1170 17
+ 1176 1
= 1177 130
imp 1178 89
all 1179
imp 1180 89
imp 103 1181
imp 1175 1182
all 1183
all 1184
spec 139 214 422
spec 1185 214 1186
spec 1169 229 1187
spec 1154 206 1188
spec 92 214 422
mp 1138 1189 1190
mp 213 1191 422
mp 1101 1133 1192
mp 1080 1095 1193
+ 825 1
= 1195 826
imp 1196 89
all 1197
imp 1198 89
= 1072 825
imp 1200 89
all 1201
imp 1202 89
= 1086 1035
imp 1204 89
all 1205
imp 1206 89
+ 1035 1
= 1208 5
imp 1209 89
all 1210
imp 1211 89
imp 1212 1090
imp 1207 1213
+ 1052 834
+ 1215 1
= 1216 17
imp 1217 89
all 1218
imp 1219 89
= 1216 5
imp 1221 89
all 1222
imp 1223 89
imp 103 1224
imp 1220 1225
all 1226
spec 120 1093 422
spec 1227 217 1228
spec 1214 218 1229
* 209 154
+ 1231 1
= 1232 825
imp 1233 89
all 1234
imp 1235 89
= 1072 1231
imp 1237 89
all 1238
imp 1239 89
* 820 229
= 1086 1241
imp 1242 89
all 1243
imp 1244 89
+ 1241 1
= 1246 5
imp 1247 89
all 1248
imp 1249 89
imp 1250 1090
imp 1245 1251
* 206 6
spec 1227 1253 1228
spec 1252 217 1254
= 1093 1253
= 1071 1
imp 1257 1090
spec 105 1093 422
spec 1258 1253 1259
= 1 1231
mulS 206 5
law 1262
refl 1253
law 1264
subst 1261 1253 1093 1263 1265
mp 1256 1260 1266
mp 1240 1255 1267
= 833 209
imp 1269 89
all 1270
imp 1271 89
= 849 820
imp 1273 89
all 1274
imp 1275 89
= 340 5
imp 1277 89
all 1278
imp 1279 89
= 1246 839
imp 1281 89
all 1282
imp 1283 89
imp 1280 1284
imp 1276 1285
= 924 834
imp 1287 89
all 1288
imp 1289 89
* 834 17
+ 1291 1
= 1292 855
imp 1293 89
all 1294
imp 1295 89
imp 103 1296
imp 1290 1297
all 1298
+ 850 1
= 1300 107
imp 1301 89
all 1302
imp 1303 89
* 850 17
+ 1305 1
= 1306 143
imp 1307 89
all 1308
imp 1309 89
imp 103 1310
imp 1304 1311
all 1312
all 1313
spec 152 206 422
spec 1314 206 1315
spec 1299 6 1316
spec 1286 1 1317
spec 92 206 422
mp 1272 1318 1319
mp 190 1320 422
mp 1236 1268 1321
mp 1203 1230 1322
= 218 218
spec 1197 17 422
mp 1324 1325 954
intro 1326
mp 1199 1323 1327
mp 1076 1194 1328
mp 1030 1070 1329
= 218 215
= 826 1
imp 1332 1045
spec 105 218 422
spec 1333 215 1334
= 1 799
refl 215
law 1337
subst 1336 215 208 422 1338
subst 1332 208 215 1339 422
mp 1331 1335 1340
mp 1026 1330 1341
mp 1020 1021 1342
intro 1343
imp 182 89
spec 204 1 422
spec 203 5 1346
mp 1345 1347 422
mp 190 1344 1348
intro 1349
dne 1350
intro 1351
intro 1352
intro 1353
gen 1354
gen 1355
gen 1356
gen 1357
gen 1358
gen 1359
mp 228 1014 1360
intro 1361
imp 806 89
spec 193 1 422
spec 192 5 1364
imp 116 89
imp 1366 811
spec 184 5 422
spec 1367 1 1368
mp 178 1369 422
mp 182 1365 1370
imp 608 116
spec 105 5 422
spec 1372 1 1373
subst 806 1 5 422 947
mp 99 1374 1375
mp 103 422 1376
intro 1377
mp 1363 1371 1378
intro 1379
gen 1380
gen 1381
mp 205 1362 1382
intro 1383
= 155 17
imp 1385 89
all 1386
imp 1387 89
spec 167 5 422
= 340 17
imp 1390 89
all 1391
imp 1392 89
imp 103 1280
imp 1393 1394
= 207 17
imp 1396 89
all 1397
imp 1398 89
= 207 5
imp 1400 89
all 1401
imp 1402 89
imp 103 1403
imp 1399 1404
all 1405
spec 120 6 422
spec 1406 1 1407
spec 1395 5 1408
imp 608 89
imp 1410 1280
imp 116 1411
spec 193 5 422
spec 1412 1 1413
mp 103 1414 422
mp 186 1415 422
mp 190 1409 1416
mp 182 1417 422
mp 1388 1389 1418
intro 1419
dne 1420
intro 1421
intro 1422
gen 1423
gen 1424
mp 198 1384 1425
intro 1426
spec 176 1 422
mp 170 1428 422
= 207 107
imp 1430 89
all 1431
imp 1432 89
spec 1431 1 422
+ 206 5
= 1435 1
= 1 107
= 1 128
refl 130
law 1439
subst 1438 130 17 422 1440
refl 17
law 1442
subst 1437 17 130 1441 1443
= 1435 123
subst 807 5 171 422 944
+ 51 786
+ 107 171
+ 122 6
= 1 1449
= 1449 1
+ 107 324
+ 51 5
+ 122 1453
= 1454 1
+ 51 108
+ 122 5
+ 51 1457
= 1458 324
= 123 785
spec 15 107 422
spec 1460 1 1461
refl 1456
law 1463
subst 1459 108 786 1462 1464
+ 122 324
+ 51 123
= 1466 1467
+ 208 8
+ 208 1
+ 5 1470
= 1469 1471
all 1472
spec 34 107 422
spec 1473 51 1474
spec 1468 1 1475
subst 1455 1456 1447 1465 1476
= 1449 123
= 6 1
+ 1 51
spec 15 1 422
spec 14 51 1481
+ 5 51
= 1 1483
= 1483 1
+ 1 0
s 1486
+ 5 0
s 1488
= 1489 171
add0 1
law 1491
refl 1487
law 1493
subst 1490 1486 1 1492 1494
addS 1 0
law 1496
subst 1485 1487 171 1495 1497
refl 1480
law 1499
subst 1484 1480 171 1498 1500
subst 1479 1480 324 1482 1501
refl 1448
law 1503
subst 1478 171 324 1502 1504
subst 1451 1452 1447 1477 1505
subst 1450 1448 1447 1506 1504
+ 51 107
+ 1508 1
+ 51 122
+ 1510 5
= 1511 1
+ 1510 1
= 1513 1467
+ 1453 1
+ 51 8
= 1515 1516
all 1517
spec 23 51 422
spec 1518 107 1519
spec 1514 1 1520
subst 1512 1456 1447 1465 1521
= 1435 13
= 206 1
+ 107 51
spec 1460 51 1461
+ 122 51
= 1 1527
= 1527 1
+ 107 0
s 1530
+ 122 0
s 1532
= 1533 171
add0 107
law 1535
refl 1531
law 1537
subst 1534 1530 107 1536 1538
addS 107 0
law 1540
subst 1529 1531 229 1539 1541
refl 1525
law 1543
subst 1528 1525 229 1542 1544
subst 1524 1525 1508 1526 1545
refl 340
law 1547
subst 1523 229 1508 1546 1548
subst 1436 1509 1447 1522 1549
subst 1436 1447 1448 1507 1550
subst 1445 171 5 1446 1551
subst 1436 130 17 1444 1552
mp 1390 1434 1553
intro 1554
mp 1433 422 1555
intro 1556
gen 1557
mp 174 1429 1558
intro 1559
dne 1560
mp 1393 422 1561
intro 1562
= 107 108
subst 806 1 0 422 947
= 1 1530
+ 17 0
add0 17
law 1568
refl 1567
law 1570
subst 1566 1567 17 1569 1571
subst 1564 0 1 1565 1572
subst 452 25 5 422 1573
mp 37 422 1574
intro 1575
dne 1576
mp 1393 422 1577
intro 1578
mp 170 1563 1579
intro 1580
dne 1581
mp 1393 422 1582
intro 1583
gen 1584
mp 102 422 1585
intro 1586
dne 1587
intro 1588
intro 1589
gen 1590
gen 1591
mp 194 1427 1592
intro 1593
imp 190 89
= 8 154
imp 1596 89
all 1597
imp 1598 89
imp 1595 1599
all 1600
imp 184 1601
all 1602
imp 97 89
= 8 0
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
all 1609
ind 184
spec 97 1 422
mp 97 422 1612
intro 1613
dne 1614
intro 1615
gen 1616
mp 1610 1611 1617
= 25 229
imp 1619 89
all 1620
imp 1621 89
= 8 206
imp 1623 89
all 1624
imp 1625 89
spec 161 1 422
spec 160 17 1627
= 123 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
= 8 122
imp 1634 89
all 1635
imp 1636 89
imp 1633 1637
spec 1638 1 422
= 207 6
imp 1640 89
all 1641
imp 1642 89
imp 1632 1643
spec 161 17 422
spec 1644 1 1645
mp 116 1646 422
subst 1403 171 5 1446 1647
mp 1393 422 1648
intro 1649
mp 1366 1639 1650
mp 811 1628 1651
subst 1626 171 5 1446 1652
mp 1622 422 1653
intro 1654
gen 1655
mp 174 1429 1656
intro 1657
dne 1658
mp 1599 422 1659
intro 1660
= 8 229
imp 1662 89
all 1663
imp 1664 89
spec 97 6 422
subst 1665 0 1 1565 1666
mp 1599 422 1667
intro 1668
mp 170 1661 1669
intro 1670
dne 1671
intro 1672
gen 1673
intro 1674
gen 1675
mp 1603 1618 1676
mp 185 1594 1677
intro 1678
= 171 0
imp 1680 89
= 6 171
imp 1682 89
all 1683
imp 1684 89
imp 1681 1685
imp 176 1686
all 1687
= 0 0
imp 1689 89
= 0 171
imp 1691 89
all 1692
imp 1693 89
imp 1690 1694
ind 176
refl 0
law 1697
mp 1689 422 1698
intro 1699
dne 1700
intro 1701
mp 1695 1696 1702
= 171 171
spec 1683 1 422
refl 171
law 1706
mp 1704 1705 1707
intro 1708
intro 1709
intro 1710
gen 1711
mp 1688 1703 1712
mp 177 1679 1713
intro 1714
nz 1
law 1716
+ 5 171
= 1718 1488
+ 1 6
= 1720 1486
= 6 0
imp 1721 1722
+ 1 154
= 1724 13
= 154 5
imp 1725 1726
all 1727
spec 46 171 422
spec 1728 0 1729
spec 1723 5 1730
+ 17 6
= 1732 1
+ 154 5
= 1734 1
= 1 1567
add0 5
law 1737
refl 1488
law 1739
subst 1736 1488 5 1738 1740
subst 1735 5 1488 1741 422
+ 51 13
= 1 1734
+ 51 17
+ 1745 5
= 1746 1
+ 51 18
= 1748 324
= 25 42
spec 15 5 422
spec 1750 1 1751
refl 1516
law 1753
subst 1749 8 13 1752 1754
+ 1745 1
+ 51 25
= 1756 1757
spec 1518 5 1519
spec 1758 1 1759
subst 1747 1516 1743 1755 1760
= 1734 13
= 154 1
spec 1750 51 1751
+ 17 51
= 1 1765
= 1765 1
s 1567
= 1768 171
refl 1489
law 1770
subst 1769 1488 5 1738 1771
addS 5 0
law 1773
subst 1767 1489 6 1772 1774
refl 1483
law 1776
subst 1766 1483 6 1775 1777
subst 1763 1483 1453 1764 1778
refl 7
law 1780
subst 1762 6 1453 1779 1781
subst 1735 1515 1743 1761 1782
subst 1744 7 1743 1783 1781
+ 5 324
+ 17 1453
= 1786 1
+ 17 324
= 1788 1757
+ 107 8
+ 5 108
= 1790 1791
all 1792
spec 34 5 422
spec 1793 51 1794
spec 1789 1 1795
subst 1787 1516 1743 1755 1796
= 1732 25
refl 1718
law 1799
subst 1798 171 324 1502 1800
subst 1733 1785 1743 1797 1801
subst 1733 1743 7 1784 1802
subst 1733 7 1488 1742 1803
mp 1719 1731 1804
mp 1680 1717 1805
mp 89 422 1806
intro 1807
gen 1808
mp 165 422 1809
intro 1810
dne 1811
intro 1812
gen 1813
mp 168 1715 1814
intro 1815
= 340 154
imp 1817 89
all 1818
imp 1819 89
spec 1818 1 422
+ 229 5
= 1822 171
= 1 130
refl 25
law 1825
subst 1824 25 5 422 1826
subst 807 5 25 1827 944
= 1822 1
+ 51 42
s 25
s 130
= 1 1832
= 1832 1
+ 42 51
+ 5 107
+ 1836 51
= 1837 1
+ 1 1745
= 1785 1516
spec 34 1 422
spec 33 51 1841
spec 1840 17 1842
+ 1 1765
+ 5 1525
= 1845 8
= 108 786
spec 15 17 422
spec 1847 51 1848
refl 1844
law 1850
subst 1846 1765 1745 1849 1851
+ 1836 1
= 1853 1791
spec 23 1 422
spec 22 17 1855
spec 1854 51 1856
subst 1838 1844 1839 1852 1857
subst 1838 1839 1830 1843 1858
s 42
= 1 1837
+ 42 0
s 1862
+ 1836 0
s 1864
= 1865 171
add0 42
law 1867
refl 1863
law 1869
subst 1866 1862 42 1868 1870
addS 42 0
law 1872
subst 1838 1863 1860 1871 1873
refl 1835
law 1875
subst 1861 1835 1860 1874 1876
= 1832 171
spec 1847 1 1848
refl 1831
law 1880
subst 1878 25 42 1879 1881
subst 1834 1860 1835 1877 1882
subst 1834 1835 1830 1859 1883
subst 1833 1831 1830 1884 1881
+ 1508 5
= 1886 1
+ 51 130
= 1888 324
refl 1757
law 1890
subst 1889 25 42 1879 1891
= 1509 1456
spec 1518 17 1519
spec 1893 1 1894
subst 1887 1757 1830 1892 1895
= 1822 13
= 229 1
= 1 1525
= 1525 1
= 1531 171
refl 1768
law 1902
subst 1901 1567 17 1569 1903
addS 17 0
law 1905
subst 1900 1768 154 1904 1906
refl 1765
law 1908
subst 1899 1765 154 1907 1909
subst 1898 1765 1745 1849 1910
refl 155
law 1912
subst 1897 154 1745 1911 1913
subst 1829 1756 1830 1896 1914
subst 1829 1830 1831 1885 1915
subst 1823 25 5 1828 1916
mp 156 1821 1917
intro 1918
mp 1820 422 1919
intro 1920
gen 1921
mp 102 422 1922
intro 1923
dne 1924
intro 1925
gen 1926
gen 1927
mp 162 1816 1928
intro 1929
* 208 107
+ 1931 1
= 1932 141
imp 1933 89
all 1934
imp 1935 89
* 485 122
+ 1937 1
= 1938 1931
imp 1939 89
all 1940
imp 1941 89
* 5 107
* 122 1
+ 1943 1944
+ 1931 1945
= 1946 141
spec 1940 1945 422
* 17 122
+ 1949 64
+ 1937 1950
* 1 107
= 1951 1952
+ 208 5
+ 485 17
= 1 1955
refl 1954
law 1957
subst 1956 1954 122 422 1958
subst 751 122 1954 1959 753
* 1955 5
+ 1949 1961
+ 1937 1962
* 1955 1
= 1963 1964
= 1 1457
refl 108
law 1967
subst 1966 108 17 422 1968
subst 1437 17 108 1969 1443
= 1963 1
* 1 208
* 107 208
+ 1943 1973
+ 1972 1974
+ 64 1975
* 1954 108
* 1955 1457
= 1 1978
= 1978 1
+ 5 208
* 1981 786
+ 17 485
+ 5 122
* 1983 1984
= 1985 1
+ 64 1943
+ 1972 1973
+ 1987 1988
* 5 17
+ 1990 1949
* 5 485
* 122 485
+ 1992 1993
+ 1991 1994
= 1995 1
+ 1943 1988
+ 64 1997
+ 1949 1994
+ 1990 1999
+ 1990 1
= 2000 2001
+ 1992 1
+ 1949 2003
+ 1949 1
+ 1992 2005
= 2004 2006
+ 1973 8
+ 1973 1
+ 5 2009
= 2008 2010
all 2011
spec 34 1943 422
spec 2012 1972 2013
spec 2007 1973 2014
refl 1998
law 2016
subst 2002 1997 1975 2015 2017
+ 1991 1
+ 1990 2005
= 2019 2020
* 17 107
+ 2022 5
+ 2023 1
+ 2022 8
= 2024 2025
all 2026
spec 23 64 422
spec 2027 1943 2028
spec 2021 1988 2029
subst 1996 1998 1976 2018 2030
* 5 786
* 208 786
+ 2032 2033
* 17 1984
* 485 1984
+ 2035 2036
= 2037 1
+ 1987 2033
+ 1991 2036
= 2040 2019
= 2036 1
* 208 1
+ 2043 1931
* 485 5
+ 2045 1937
= 2046 1
+ 1972 1931
+ 1992 1937
= 2049 2003
* 485 1
* 1 485
= 2051 2052
spec 66 208 422
spec 2053 107 2054
refl 2048
law 2056
subst 2050 1931 1973 2055 2057
+ 1 1937
= 2046 2059
spec 2053 1 2054
refl 2044
law 2062
subst 2060 2043 1972 2061 2063
subst 2047 2048 1988 2058 2064
* 485 8
+ 2045 2051
= 2066 2067
* 357 8
* 357 5
* 357 1
+ 2070 2071
= 2069 2072
all 2073
spec 74 208 422
spec 2074 1 2075
spec 2068 107 2076
subst 2042 2044 1988 2065 2077
refl 2039
law 2079
subst 2041 2033 1988 2078 2080
+ 1 2036
= 2037 2082
= 2035 1
+ 59 1943
+ 69 1949
+ 1 1949
= 2086 2087
* 1 17
= 70 2089
spec 66 5 422
spec 2090 1 2091
refl 2085
law 2093
subst 2088 59 64 2092 2094
* 107 8
* 107 1
+ 143 2097
= 2096 2098
all 2099
spec 74 5 422
spec 2100 1 2101
spec 72 107 2102
subst 2084 2085 1987 2095 2103
refl 2034
law 2105
subst 2083 2032 1987 2104 2106
subst 2038 2039 1989 2081 2107
* 1983 1
+ 70 2051
= 2109 2110
* 130 1
+ 2097 59
= 2112 2113
all 2114
spec 80 5 422
spec 2115 208 2116
spec 2111 786 2117
subst 1986 2034 1989 2108 2118
subst 1986 1989 1976 2031 2119
* 1981 108
* 1983 1457
= 2122 2109
refl 2121
law 2124
subst 2123 108 786 1462 2125
* 1 1457
= 1978 2127
+ 485 1
+ 1 485
= 2129 2130
spec 15 208 422
spec 2131 5 2132
refl 1977
law 2134
subst 2128 1954 1981 2133 2135
subst 1980 2121 1982 2126 2136
subst 1980 1982 1976 2120 2137
subst 1979 1977 1976 2138 2135
+ 1972 1943
+ 64 2140
+ 1973 2141
+ 1992 1949
+ 1990 2143
+ 1993 2144
= 2145 1
+ 1973 2140
+ 64 2147
+ 1993 2143
+ 1990 2149
= 2150 2001
= 2149 1
+ 1973 1943
+ 1972 2153
+ 1993 1949
+ 1992 2155
= 2156 2003
+ 1993 1
+ 1 1993
= 2158 2159
spec 15 1973 422
spec 2160 1943 2161
refl 2154
law 2163
subst 2157 2153 1974 2162 2164
+ 1993 2003
+ 1992 2158
= 2166 2167
* 208 357
+ 2169 8
+ 2169 1
+ 5 2171
= 2170 2172
all 2173
spec 34 1973 422
spec 2174 1972 2175
spec 2168 1943 2176
subst 2152 2154 1975 2165 2177
refl 2148
law 2179
subst 2151 2147 1975 2178 2180
+ 1993 2001
+ 1990 2158
= 2182 2183
spec 2174 64 2175
spec 2184 2140 2185
subst 2146 2148 1976 2181 2186
* 1954 1
+ 1943 2188
+ 1973 2189
+ 1993 1962
= 2191 2158
= 1962 1
+ 64 1972
+ 1943 2194
+ 1990 1992
+ 1949 2196
= 2197 1
+ 1943 1972
+ 64 2199
+ 1949 1992
+ 1990 2201
= 2202 2001
= 2005 2087
spec 15 1943 422
spec 2204 1972 2205
refl 2200
law 2207
subst 2203 2199 2140 2206 2208
+ 1949 2001
= 2210 2020
spec 2012 64 2013
spec 2211 1972 2212
subst 2198 2200 2141 2209 2213
= 1962 2005
= 1961 1
* 1981 1
* 1983 5
= 2218 1
+ 59 2043
+ 69 2045
= 2221 1
+ 64 2043
+ 1990 2045
= 2224 2001
refl 2223
law 2226
subst 2225 2043 1972 2061 2227
+ 1 2045
= 2221 2229
refl 2220
law 2231
subst 2230 59 64 2092 2232
subst 2222 2223 2194 2228 2233
spec 2111 1 2117
subst 2219 2220 2194 2234 2235
= 1961 64
refl 2188
law 2238
subst 2237 1954 1981 2133 2239
subst 2216 2217 2194 2236 2240
refl 2189
law 2242
subst 2215 2188 2194 2241 2243
subst 2193 2195 2141 2214 2244
refl 2190
law 2246
subst 2192 2189 2141 2245 2247
+ 1 1962
= 1963 2249
+ 1931 2189
refl 2251
law 2252
subst 2250 1931 1973 2055 2253
subst 1971 2190 2142 2248 2254
subst 1971 2142 1976 2187 2255
subst 1971 1976 1977 2139 2256
subst 1965 108 17 1970 2257
subst 1953 1954 122 1960 2258
mp 1947 1948 2259
intro 2260
mp 1942 422 2261
intro 2262
gen 2263
mp 111 422 2264
intro 2265
dne 2266
mp 1936 422 2267
intro 2268
gen 2269
mp 126 422 2270
intro 2271
dne 2272
intro 2273
intro 2274
gen 2275
gen 2276
gen 2277
gen 2278
mp 153 1930 2279
intro 2280
+ 208 107
+ 2282 1
= 2283 128
imp 2284 89
all 2285
imp 2286 89
+ 485 122
+ 2288 1
= 2289 2282
imp 2290 89
all 2291
imp 2292 89
+ 2282 8
= 2294 128
spec 2291 8 422
+ 2288 18
= 2297 786
+ 1955 1
= 2297 2299
= 2297 1
+ 107 208
+ 5 2302
+ 1 2303
+ 1954 108
+ 1955 1457
= 1 2306
= 2306 1
+ 1981 786
+ 1983 1984
= 2310 1
+ 1 2302
+ 5 2312
spec 1793 1 1794
spec 32 2302 2314
+ 208 786
+ 5 2316
+ 485 1984
+ 17 2318
= 2319 25
= 2318 1
+ 1 2282
+ 5 2288
= 2323 8
spec 2131 107 2132
refl 2322
law 2326
subst 2324 2282 2302 2325 2327
+ 485 8
+ 5 2129
= 2329 2330
+ 357 8
+ 357 1
+ 5 2333
= 2332 2334
all 2335
spec 34 208 422
spec 2336 1 2337
spec 2331 107 2338
subst 2321 2322 2312 2328 2339
refl 2317
law 2341
subst 2320 2316 2312 2340 2342
+ 1983 1
+ 17 2129
= 2344 2345
+ 130 1
= 2347 1790
all 2348
spec 23 5 422
spec 2349 208 2350
spec 2346 786 2351
subst 2311 2317 2313 2343 2352
subst 2311 2313 2304 2315 2353
+ 1981 108
+ 1983 1457
= 2356 2344
refl 2355
law 2358
subst 2357 108 786 1462 2359
+ 1 1457
= 2306 2361
refl 2305
law 2363
subst 2362 1954 1981 2133 2364
subst 2308 2355 2309 2360 2365
subst 2308 2309 2304 2354 2366
subst 2307 2305 2304 2367 2364
+ 2302 13
+ 122 485
+ 5 17
+ 2370 2371
= 2372 1
+ 1 1981
+ 107 2374
+ 5 1983
+ 122 2376
= 2377 1
+ 107 1981
+ 1 2379
+ 122 1983
+ 5 2381
= 2382 8
+ 122 25
+ 17 123
= 2384 2385
spec 1473 5 1474
spec 2386 208 2387
refl 2380
law 2389
subst 2383 2379 2303 2388 2390
+ 122 8
+ 5 123
= 2392 2393
spec 1473 1 1474
spec 2394 1981 2395
subst 2378 2380 2304 2391 2396
+ 208 13
+ 107 2398
+ 485 2371
+ 122 2400
= 2401 123
= 2400 1
+ 1 1954
+ 5 1955
= 2405 8
refl 2404
law 2407
subst 2406 1954 1981 2133 2408
spec 2331 5 2338
subst 2403 2404 2374 2409 2410
refl 2399
law 2412
subst 2402 2398 2374 2411 2413
+ 2370 1
+ 122 2129
= 2415 2416
+ 1954 1
= 2418 1469
all 2419
spec 23 107 422
spec 2420 208 2421
spec 2417 13 2422
subst 2373 2399 2375 2414 2423
subst 2373 2375 2304 2397 2424
+ 2302 8
+ 2370 18
= 2427 2415
refl 2426
law 2429
subst 2428 8 13 1752 2430
+ 1 18
= 2297 2432
refl 2294
law 2434
subst 2433 2282 2302 2325 2435
subst 2301 2426 2369 2431 2436
subst 2301 2369 2304 2425 2437
subst 2301 2304 2305 2368 2438
subst 2300 108 17 1970 2439
subst 2298 1954 122 1960 2440
mp 2295 2296 2441
intro 2442
mp 2293 422 2443
intro 2444
gen 2445
mp 111 422 2446
intro 2447
dne 2448
mp 2287 422 2449
intro 2450
gen 2451
mp 126 422 2452
intro 2453
dne 2454
intro 2455
intro 2456
gen 2457
gen 2458
gen 2459
gen 2460
mp 140 2281 2461
intro 2462
= 123 17
imp 2464 89
all 2465
imp 2466 89
= 1470 107
imp 2468 89
all 2469
imp 2470 89
= 2392 17
spec 2469 8 422
+ 208 18
= 2474 1
= 2474 13
= 1 122
+ 208 17
= 1 2478
refl 1457
law 2480
subst 2479 1457 107 422 2481
refl 107
law 2483
subst 2477 107 1457 2482 2484
+ 1 1984
+ 1457 1
+ 2478 5
= 1 2488
= 2488 1
+ 1984 1
+ 17 208
+ 2492 5
= 2493 1
+ 5 785
spec 32 122 2314
+ 17 1954
= 2497 25
= 1470 790
spec 15 122 422
spec 2499 1 2500
refl 2393
law 2502
subst 2498 123 785 2501 2503
+ 2492 1
+ 17 1470
= 2505 2506
spec 2349 122 2350
spec 2507 1 2508
subst 2494 2393 2495 2504 2509
subst 2494 2495 2486 2496 2510
= 2488 13
spec 2499 5 2500
refl 2487
law 2514
subst 2512 1457 1984 2513 2515
subst 2490 2491 2486 2511 2516
subst 2489 2487 2486 2517 2515
+ 122 13
+ 208 2371
= 2520 1
+ 5 2478
= 2522 8
refl 2361
law 2524
subst 2523 1457 1984 2513 2525
all 2331
spec 34 122 422
spec 2527 1 2528
spec 1472 5 2529
subst 2521 2361 2486 2526 2530
= 2474 1470
refl 2392
law 2533
subst 2532 8 13 1752 2534
subst 2475 2519 2486 2531 2535
subst 2475 2486 2487 2518 2536
subst 2476 1457 107 2485 2537
subst 2475 108 17 1970 2538
mp 2472 2473 2539
intro 2540
mp 2471 422 2541
intro 2542
gen 2543
mp 111 422 2544
intro 2545
dne 2546
mp 2467 422 2547
intro 2548
gen 2549
mp 111 422 2550
intro 2551
dne 2552
intro 2553
intro 2554
gen 2555
gen 2556
gen 2557
mp 121 2463 2558
intro 2559
= 1488 1
spec 101 0 422
= 1567 1
subst 2563 5 1 422 1738
mp 2561 2562 2564
intro 2565
intro 2566
gen 2567
gen 2568
mp 106 2560 2569
intro 2570
spec 95 1 422
spec 3 1 422
mp 3 2572 2573
intro 2574
gen 2575
mp 98 2571 2576
intro 2577
= 1486 1
spec 90 0 422
mp 2579 2580 1492
intro 2581
gen 2582
mp 93 2578 2583
intro 2584
* 69 171
* 5 171
* 17 2587
= 2586 2588
imp 84 2589
all 2590
* 59 0
* 1 0
* 5 2593
= 2592 2594
ind 84
* 69 0
= 2597 1
= 0 1
* 5 0
* 17 0
= 2601 70
= 1 2600
mul0 1
law 2604
refl 2593
law 2606
subst 2603 2593 0 2605 2607
refl 2600
law 2609
subst 2602 0 2593 2608 2610
= 1 2601
mul0 5
law 2613
subst 2612 2600 0 2614 2610
subst 2599 2600 2594 2611 2615
mul0 59
law 2617
subst 2598 0 2594 2616 2618
mp 2595 2596 2619
* 107 17
* 2621 6
= 2622 1
+ 82 69
* 2621 5
+ 2625 2621
= 2626 1
+ 83 69
* 107 69
+ 2629 2621
= 2630 1
+ 59 5
* 17 2632
+ 69 17
* 107 2634
= 2635 2097
* 17 6
= 1 2637
mulS 5 1
law 2639
refl 2587
law 2641
subst 2638 2587 2632 2640 2642
refl 2633
law 2644
subst 2636 2632 2587 2643 2645
= 1 2635
+ 69 1
* 107 2648
+ 2629 2097
= 2649 2650
* 122 8
* 122 5
+ 2653 1944
= 2652 2654
all 2655
spec 74 17 422
spec 2656 59 2657
spec 2651 5 2658
subst 2647 2633 2628 2659 2645
subst 2631 2633 2588 2646 2660
+ 1 2621
= 2626 2662
refl 2624
law 2664
subst 2663 82 83 422 2665
subst 2627 2628 2588 2661 2666
mulS 69 1
law 2668
subst 2623 2624 2588 2667 2669
intro 2670
gen 2671
mp 2591 2620 2672
gen 2673
gen 2674
mp 87 2585 2675
intro 2676
+ 107 17
* 2678 5
= 2679 1
* 1 18
* 5 2678
= 2682 1
+ 2089 64
+ 1943 1990
= 2685 1
+ 70 64
+ 143 1990
+ 143 1
= 2688 2689
spec 66 1 422
spec 65 5 2691
refl 2687
law 2693
subst 2690 64 59 2692 2694
+ 1 1990
= 2685 2696
spec 65 17 2691
refl 2684
law 2699
subst 2697 2089 70 2698 2700
subst 2686 2687 77 2695 2701
* 5 108
+ 1943 59
= 2703 2704
spec 74 1 422
spec 73 17 2706
spec 2705 5 2707
subst 2683 2684 77 2702 2708
* 2678 1
* 1 2678
= 2710 2711
spec 66 18 422
spec 2712 1 2713
subst 2680 2681 77 2709 2714
gen 2715
gen 2716
gen 2717
mp 81 2677 2718
intro 2719
* 17 1718
* 17 171
+ 69 2722
= 2721 2723
imp 72 2724
all 2725
* 5 1486
+ 59 2600
= 2727 2728
ind 72
* 17 1488
= 2731 1
= 69 1
+ 59 0
+ 69 0
= 2735 2648
refl 2734
law 2737
subst 2736 0 2600 2615 2738
= 1 2735
add0 59
law 2741
subst 2740 2734 59 2742 2738
subst 2733 2734 2728 2739 2743
= 2731 70
refl 2727
law 2746
subst 2745 1486 1 1492 2747
subst 2732 59 2728 2744 2748
mp 2729 2730 2749
* 107 1732
= 2751 1
* 17 9
* 107 379
= 2754 1
+ 68 17
* 107 18
+ 2757 107
= 2758 1
+ 71 17
+ 2621 143
+ 2761 107
= 2762 1
+ 70 17
+ 69 2764
+ 143 107
+ 2621 2766
+ 2621 1
= 2767 2768
* 107 6
= 1 2770
mulS 17 1
law 2772
refl 2722
law 2774
subst 2771 2722 2764 2773 2775
refl 2765
law 2777
subst 2769 2764 2722 2776 2778
+ 2761 1
+ 2621 2689
= 2780 2781
* 122 107
+ 2783 5
+ 2784 1
+ 2783 8
= 2785 2786
all 2787
spec 23 69 422
spec 2788 70 2789
spec 2782 17 2790
subst 2763 2765 2723 2779 2791
= 2758 786
refl 2756
law 2794
subst 2793 68 71 422 2795
subst 2759 2760 2723 2792 2796
mulS 17 8
law 2798
subst 2755 2756 2723 2797 2799
= 2751 2097
addS 5 1
law 2802
refl 2721
law 2804
subst 2801 1718 9 2803 2805
subst 2752 2753 2723 2800 2806
intro 2807
gen 2808
mp 2726 2750 2809
gen 2810
gen 2811
mp 75 2720 2812
intro 2813
* 171 5
= 2587 2815
imp 65 2816
all 2817
= 2593 48
ind 65
= 2600 1
* 0 5
= 1 2822
spec 49 1 422
refl 48
law 2825
subst 2823 48 0 2824 2826
subst 2821 0 48 2827 2605
mp 2819 2820 2828
= 2637 1
= 2634 1
+ 64 5
* 6 17
= 1 2833
spec 62 1 422
spec 61 5 2835
refl 2815
law 2837
subst 2834 2815 2832 2836 2838
= 2634 42
refl 2632
law 2841
subst 2840 59 64 422 2842
subst 2831 2832 2815 2839 2843
subst 2830 2632 2815 2844 2640
intro 2845
gen 2846
mp 2818 2829 2847
gen 2848
mp 67 2814 2849
intro 2850
* 6 171
+ 2587 171
= 2852 2853
imp 61 2854
all 2855
* 171 0
+ 2593 0
= 2857 2858
ind 61
* 6 0
= 2861 1
+ 2600 0
= 1 2863
add0 2593
law 2865
refl 2858
law 2867
subst 2864 2858 2593 2866 2868
subst 2599 2593 2858 2869 2608
mul0 171
law 2871
subst 2862 0 2858 2870 2872
mp 2859 2860 2873
* 154 6
= 2875 1
+ 58 6
* 154 5
+ 2878 154
= 2879 1
+ 60 6
+ 69 5
+ 2882 154
= 2883 1
+ 60 5
s 2885
+ 2882 17
s 2887
= 2888 1
+ 2632 1
s 2890
+ 2634 5
s 2892
= 2893 1
+ 2632 171
+ 2634 6
= 2896 1720
refl 2895
law 2898
subst 2897 2632 2587 2643 2899
= 1 2896
addS 2632 1
law 2902
subst 2901 2895 2891 2903 2899
subst 2894 2895 2853 2900 2904
= 2888 171
+ 2882 1
+ 2648 5
= 2907 2908
+ 2621 5
+ 2910 1
+ 2768 5
= 2911 2912
all 2913
spec 29 59 422
spec 2914 1 2915
spec 2909 5 2916
refl 2886
law 2918
subst 2906 2885 2890 2917 2919
subst 2889 2891 2853 2905 2920
addS 60 5
law 2922
subst 2884 2886 2853 2921 2923
= 2879 1724
refl 2877
law 2926
subst 2925 58 60 422 2927
subst 2880 2881 2853 2924 2928
mulS 6 1
law 2930
subst 2876 2877 2853 2929 2931
intro 2932
gen 2933
mp 2856 2874 2934
gen 2935
mp 63 2851 2936
intro 2937
* 51 171
= 2939 171
imp 56 2940
all 2941
* 51 0
= 2943 0
ind 56
mul0 51
law 2946
mp 2944 2945 2947
* 51 6
= 2949 1
+ 55 51
+ 325 51
= 2952 1
+ 55 0
s 2954
+ 325 0
s 2956
= 2957 1
s 55
= 326 171
refl 2959
law 2961
subst 2960 55 1 422 2962
= 2957 171
add0 55
law 2965
refl 2955
law 2967
subst 2964 2954 55 2966 2968
subst 2958 2959 171 2963 2969
addS 55 0
law 2971
subst 2953 2955 171 2970 2972
mulS 51 1
law 2974
subst 2950 2951 171 2973 2975
intro 2976
gen 2977
mp 2942 2948 2978
mp 57 2938 2979
intro 2980
* 5 51
= 2982 1
+ 2593 1
+ 2600 5
= 2985 1
= 2985 13
refl 2984
law 2988
subst 2987 2593 0 2605 2989
subst 2986 2 1 2573 2990
mulS 1 0
law 2992
subst 2983 2984 1 2991 2993
gen 2994
mp 54 2981 2995
intro 2996
* 0 171
= 2998 0
imp 49 2999
all 3000
* 0 0
= 3002 0
ind 49
mul0 0
law 3005
mp 3003 3004 3006
* 0 6
= 3008 1
+ 48 0
+ 2822 0
= 3011 1
add0 48
law 3013
subst 3012 48 0 422 3014
mulS 0 1
law 3016
subst 3009 3010 0 3015 3017
intro 3018
gen 3019
mp 3001 3007 3020
mp 50 2997 3021
intro 3022
= 108 25
imp 3024 782
= 123 8
= 122 5
imp 3026 3027
all 3028
spec 40 17 422
spec 3029 5 3030
spec 3025 1 3031
= 130 1
= 1836 1
spec 14 5 1481
subst 3034 13 8 3035 422
subst 3033 42 8 3036 1879
mp 36 3032 3037
intro 3038
gen 3039
gen 3040
gen 3041
mp 47 3023 3042
intro 3043
+ 17 171
= 3045 1718
imp 3046 37
imp 38 3047
all 3048
= 1488 1486
imp 3050 99
ind 38
subst 2563 1486 1 1492 422
subst 608 1488 1 3053 1741
intro 3054
mp 3051 3052 3055
= 1831 9
inj 25 8
law 3058
+ 107 6
= 3060 1
subst 3061 1718 9 2803 422
= 1 3060
addS 17 1
law 3064
refl 3045
law 3066
subst 3063 3045 1831 3065 3067
subst 1834 3045 9 3062 3068
mp 3057 3059 3069
mp 36 422 3070
intro 3071
intro 3072
gen 3073
mp 3049 3056 3074
gen 3075
gen 3076
mp 41 3044 3077
intro 3078
+ 107 18
= 3080 1
+ 2678 5
= 3082 1
+ 2371 1
+ 17 107
+ 3085 1
+ 17 108
= 3086 3087
spec 2349 17 2350
spec 3088 1 3089
= 3082 13
spec 1847 5 1848
refl 19
law 3093
subst 3091 18 2371 3092 3094
subst 3083 3084 31 3090 3095
= 1 3082
+ 2678 1
+ 107 25
= 3098 3099
= 2487 2392
all 3101
spec 23 17 422
spec 3102 5 3103
spec 3100 1 3104
subst 3097 19 20 3105 3094
subst 3081 19 31 3096 3106
gen 3107
gen 3108
gen 3109
mp 35 3079 3110
intro 3111
+ 17 13
+ 130 17
= 1 3114
spec 3102 1 3103
spec 2348 5 3116
refl 26
law 3118
subst 3115 26 3113 3117 3119
= 3080 108
refl 20
law 3122
subst 3121 8 13 1752 3123
subst 3081 3113 26 3120 3124
subst 3083 20 26 3125 3105
gen 3126
gen 3127
gen 3128
mp 30 3112 3129
intro 3130
+ 18 171
+ 17 1718
= 3132 3133
imp 21 3134
all 3135
+ 8 0
+ 5 1486
= 3137 3138
ind 21
+ 18 0
= 3141 1
= 18 25
= 1 1488
refl 1486
law 3145
subst 3144 1486 1 1492 3146
refl 8
law 3148
subst 3143 1 1486 3147 3149
add0 8
law 3151
subst 3142 8 3138 3150 3152
mp 3139 3140 3153
+ 2678 6
= 3155 1
s 19
s 3082
= 3158 1
s 20
s 3080
= 3161 1
+ 17 9
+ 107 379
= 3164 108
= 1 1732
subst 3166 1718 9 2803 1800
refl 3163
law 3168
subst 3165 9 1718 3167 3169
= 1 3164
addS 17 8
law 3172
subst 3171 3163 3160 3173 3169
subst 3162 3163 3133 3170 3174
= 3158 171
refl 3157
law 3177
subst 3176 19 20 422 3178
subst 3159 3160 3133 3175 3179
addS 18 1
law 3181
subst 3156 3157 3133 3180 3182
intro 3183
gen 3184
mp 3136 3154 3185
gen 3186
gen 3187
mp 24 3131 3188
intro 3189
+ 171 5
= 1718 3191
imp 14 3192
all 3193
= 1486 2
ind 14
+ 0 5
= 1 3197
refl 2
law 3199
subst 3198 2 1 2573 3200
subst 2561 1 2 3201 1492
mp 3195 3196 3202
= 379 1
s 13
+ 6 17
= 1 3206
spec 11 1 422
spec 10 5 3208
refl 3191
law 3210
subst 3207 3191 3205 3209 3211
= 379 171
refl 9
law 3214
subst 3213 8 13 422 3215
subst 3204 3205 3191 3212 3216
subst 1733 9 3191 3217 2803
intro 3218
gen 3219
mp 3194 3203 3220
gen 3221
mp 16 3190 3222
intro 3223
+ 6 171
s 1718
= 3225 3226
imp 10 3227
all 3228
+ 171 0
= 3230 1487
ind 10
+ 6 0
= 3233 1
subst 1682 1 1486 3147 1707
add0 171
law 3236
subst 3234 171 1487 3235 3237
mp 3231 3232 3238
+ 154 6
= 3240 1
s 7
s 1734
= 3243 1
s 9
s 379
= 3246 171
refl 3245
law 3248
subst 3247 9 1718 3167 3249
= 3243 171
refl 3242
law 3252
subst 3251 7 9 422 3253
subst 3244 3245 3226 3250 3254
addS 6 1
law 3256
subst 3241 3242 3226 3255 3257
intro 3258
gen 3259
mp 3229 3239 3260
gen 3261
mp 12 3224 3262
intro 3263
+ 0 171
= 3265 171
imp 3 3266
all 3267
+ 0 0
= 3269 0
ind 3
add0 0
law 3272
mp 3270 3271 3273
+ 0 6
= 3275 1
s 2
s 3197
= 3278 171
refl 3277
law 3280
subst 3279 2 1 422 3281
addS 0 1
law 3283
subst 3276 3277 171 3282 3284
intro 3285
gen 3286
mp 3268 3274 3287
mp 4 3264 3288"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((n2 + n6) * (n2 + n6)) + n2)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((n2 + n6) * (n2 + n6)) + n2)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((n2 + n6) * (n2 + n6)) + n2)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((n2 + n6) * (n2 + n6)) + n2)) * n1))) + n8)))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) :=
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
