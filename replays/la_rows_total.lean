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
+ 88 22
* 89 89
+ 90 88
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
+ 259 112
* 281 281
+ 282 259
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
+ 374 112
* 375 375
+ 376 374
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
+ 276 112
* 916 916
+ 917 276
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
+ 127 112
* 962 962
+ 963 127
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
s 962
+ 981 1
s 745
* 983 5
s 984
= 982 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 962
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
s 374
= 7 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 947
all 1004
imp 1005 89
imp 998 1006
imp 1007 89
imp 1008 89
imp 236 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 980 1017
imp 961 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
= 7 248
imp 1026 89
all 1027
imp 1028 89
* 284 276
s 1030
= 7 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 5
= 920 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 320
imp 1045 89
imp 1046 89
imp 257 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1029 1055
all 1056
imp 1057 89
imp 860 1058
imp 1059 89
imp 1060 89
imp 236 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
all 1072
all 1073
all 1074
all 1075
s 927
* 1077 5
s 1078
= 258 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 112
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
= 7 285
imp 1093 89
all 1094
imp 1095 89
v n15
* 284 1097
s 1098
= 7 1099
imp 1100 89
all 1101
imp 1102 89
v n16
* 1 1099
+ 1105 5
= 1104 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1103 1111
imp 1112 89
imp 1113 320
imp 1114 89
imp 1115 89
imp 257 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1096 1124
all 1125
imp 1126 89
imp 1092 1127
imp 1128 89
imp 1129 89
imp 236 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 320
imp 1139 89
imp 1140 89
imp 257 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 915 1149
all 1150
imp 1151 89
imp 911 1152
imp 1153 89
imp 1154 89
imp 236 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
* 999 5
s 1164
= 258 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 112
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
= 7 379
imp 1179 89
all 1180
imp 1181 89
* 284 920
s 1183
= 7 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 5
= 927 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 320
imp 1198 89
imp 1199 89
imp 257 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1182 1208
all 1209
imp 1210 89
imp 1178 1211
imp 1212 89
imp 1213 89
imp 236 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1003 1149
all 1223
imp 1224 89
imp 998 1225
imp 1226 89
imp 1227 89
imp 236 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1222 1236
imp 1163 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
s 920
* 1245 5
s 1246
= 258 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 112
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
= 7 927
imp 1261 89
all 1262
imp 1263 89
v n14
* 284 1265
s 1266
= 7 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 5
= 1097 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 320
imp 1281 89
imp 1282 89
imp 257 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1264 1291
all 1292
imp 1293 89
imp 1260 1294
imp 1295 89
imp 1296 89
imp 236 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 320
imp 1306 89
imp 1307 89
imp 257 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1029 1316
all 1317
imp 1318 89
imp 860 1319
imp 1320 89
imp 1321 89
imp 236 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
s 743
* 1334 5
s 1335
= 258 1336
imp 1337 89
all 1338
imp 1339 89
* 1 1336
+ 1341 112
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
= 7 745
imp 1350 89
all 1351
imp 1352 89
imp 1353 1316
all 1354
imp 1355 89
imp 1349 1356
imp 1357 89
imp 1358 89
imp 236 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1333 1370
all 1371
= 258 223
imp 1373 89
all 1374
imp 1375 89
+ 228 112
= 17 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
s 276
* 1385 5
s 1386
= 258 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
= 7 920
imp 1401 89
all 1402
imp 1403 89
* 284 292
s 1405
= 7 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 5
= 1265 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 320
imp 1420 89
imp 1421 89
imp 257 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1404 1430
all 1431
imp 1432 89
imp 1400 1433
imp 1434 89
imp 1435 89
imp 236 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 320
imp 1445 89
imp 1446 89
imp 257 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 240 1455
all 1456
imp 1457 89
imp 1384 1458
imp 1459 89
imp 1460 89
imp 236 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
ind 1333
hyp
spec 1470 0 1474
imp 280 1430
all 1476
imp 1477 89
imp 275 1478
imp 1479 89
imp 1480 89
imp 236 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 320
imp 1490 89
imp 1491 89
imp 257 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 240 1500
all 1501
imp 1502 89
imp 236 1503
imp 1504 89
imp 1505 89
imp 236 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 1097 294
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 291 1519
imp 1520 89
imp 1521 320
imp 1522 89
imp 1523 89
imp 257 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 280 1532
all 1533
imp 1534 89
imp 275 1535
imp 1536 89
imp 1537 89
imp 236 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 320
imp 1547 89
imp 1548 89
imp 257 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 240 1557
all 1558
imp 1559 89
imp 236 1560
imp 1561 89
imp 1562 89
imp 236 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
all 1571
spec 372 17 1474
spec 1572 5 1573
spec 1514 1 1574
mp 370 1475 1575
intro 1576
mp 1472 1473 1577
= 258 985
imp 1579 89
all 1580
imp 1581 89
+ 990 112
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 1590 1225
imp 1591 89
imp 1592 89
imp 236 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1222 89
all 1605
* 919 927
s 1607
= 7 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 5
= 285 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 320
imp 1622 89
imp 1623 89
imp 257 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1029 1632
all 1633
imp 1634 89
imp 860 1635
imp 1636 89
imp 1637 89
imp 236 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1029 331
all 1650
imp 1651 89
imp 860 1652
imp 1653 89
imp 1654 89
imp 236 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
all 1666
= 1265 1037
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1035 1672
imp 1673 89
imp 1674 320
imp 1675 89
imp 1676 89
imp 257 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1029 1685
all 1686
imp 1687 89
imp 860 1688
imp 1689 89
imp 1690 89
imp 236 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
all 1702
all 1703
spec 1075 127 1474
spec 1704 112 1705
spec 1667 5 1706
spec 1649 17 1707
s 999
* 1709 5
s 1710
= 258 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 112
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
s 379
= 7 1725
imp 1726 89
all 1727
imp 1728 89
s 285
* 1730 5
s 1731
= 258 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 112
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
= 7 292
imp 1746 89
all 1747
imp 1748 89
* 284 1104
s 1750
= 7 1751
imp 1752 89
all 1753
imp 1754 89
v n17
* 1 1751
+ 1757 5
= 1756 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1755 1763
imp 1764 89
imp 1765 320
imp 1766 89
imp 1767 89
imp 257 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1749 1776
all 1777
imp 1778 89
imp 1745 1779
imp 1780 89
imp 1781 89
imp 236 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 320
imp 1791 89
imp 1792 89
imp 257 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1729 1801
all 1802
imp 1803 89
imp 1724 1804
imp 1805 89
imp 1806 89
imp 236 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
spec 1816 8 1474
+ 745 1
= 1820 1165
imp 1821 89
all 1822
imp 1823 89
+ 1170 248
= 17 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1824 1830
imp 1831 89
imp 1182 1801
all 1833
imp 1834 89
imp 1832 1835
imp 1836 89
imp 1837 89
imp 236 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
* 1725 5
s 1847
= 258 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 112
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
= 7 259
imp 1862 89
all 1863
imp 1864 89
imp 1865 1632
all 1866
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 236 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
+ 248 112
s 1880
+ 1881 1
= 1882 1711
imp 1883 89
all 1884
imp 1885 89
+ 1716 1880
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 1804
imp 1895 89
imp 1896 89
imp 236 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1879 1905
imp 1846 1906
= 744 1848
imp 1908 89
all 1909
imp 1910 89
+ 1853 127
= 17 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
s 292
* 1920 5
s 1921
= 258 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 112
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 7 1265
imp 1936 89
all 1937
imp 1938 89
* 284 1756
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
v n18
* 1 1941
+ 1947 5
= 1946 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1945 1953
imp 1954 89
imp 1955 320
imp 1956 89
imp 1957 89
imp 257 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1939 1966
all 1967
imp 1968 89
imp 1935 1969
imp 1970 89
imp 1971 89
imp 236 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 320
imp 1981 89
imp 1982 89
imp 257 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1865 1991
all 1992
imp 1993 89
imp 1919 1994
imp 1995 89
imp 1996 89
imp 236 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
+ 920 112
* 2006 2006
+ 2007 920
s 2008
* 2009 285
s 2010
= 7 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 5
= 292 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
imp 2024 320
imp 2025 89
imp 2026 89
imp 257 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 280 2035
all 2036
imp 2037 89
imp 275 2038
imp 2039 89
imp 2040 89
imp 236 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
s 1725
* 2050 5
s 2051
= 982 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 962
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
= 7 260
imp 2066 89
all 2067
imp 2068 89
imp 2069 1991
all 2070
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 89
imp 236 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2049 2083
imp 2005 2084
all 2085
s 1265
* 2087 5
s 2088
= 258 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 112
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
= 7 1097
imp 2103 89
all 2104
imp 2105 89
* 284 1946
s 2107
= 7 2108
imp 2109 89
all 2110
imp 2111 89
v n19
* 1 2108
+ 2114 5
= 2113 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2112 2120
imp 2121 89
imp 2122 320
imp 2123 89
imp 2124 89
imp 257 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2106 2133
all 2134
imp 2135 89
imp 2102 2136
imp 2137 89
imp 2138 89
imp 236 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 320
imp 2148 89
imp 2149 89
imp 257 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 915 2158
all 2159
imp 2160 89
imp 911 2161
imp 2162 89
imp 2163 89
imp 236 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 1003 2158
all 2173
imp 2174 89
imp 998 2175
imp 2176 89
imp 2177 89
imp 236 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 1444 2186
imp 2172 2187
all 2188
all 2189
* 284 2113
s 2191
= 7 2192
imp 2193 89
all 2194
imp 2195 89
v n20
* 1 2192
+ 2198 5
= 2197 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2196 2204
imp 2205 89
imp 2206 320
imp 2207 89
imp 2208 89
imp 257 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 1096 2217
all 2218
imp 2219 89
imp 1092 2220
imp 2221 89
imp 2222 89
imp 236 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 320
imp 2232 89
imp 2233 89
imp 257 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 915 2242
all 2243
imp 2244 89
imp 911 2245
imp 2246 89
imp 2247 89
imp 236 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 1182 1291
all 2257
imp 2258 89
imp 1178 2259
imp 2260 89
imp 2261 89
imp 236 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 1003 2242
all 2271
imp 2272 89
imp 998 2273
imp 2274 89
imp 2275 89
imp 236 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2270 2284
imp 2256 2285
all 2286
all 2287
all 2288
v n21
= 2290 1106
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 1103 2295
imp 2296 89
imp 2297 320
imp 2298 89
imp 2299 89
imp 257 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 1096 2308
all 2309
imp 2310 89
imp 1092 2311
imp 2312 89
imp 2313 89
imp 236 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 320
imp 2323 89
imp 2324 89
imp 257 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 915 2333
all 2334
imp 2335 89
imp 911 2336
imp 2337 89
imp 2338 89
imp 236 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 1104 1190
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 1188 2352
imp 2353 89
imp 2354 320
imp 2355 89
imp 2356 89
imp 257 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 1182 2365
all 2366
imp 2367 89
imp 1178 2368
imp 2369 89
imp 2370 89
imp 236 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1003 2333
all 2380
imp 2381 89
imp 998 2382
imp 2383 89
imp 2384 89
imp 236 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2379 2393
imp 2347 2394
all 2395
all 2396
all 2397
all 2398
spec 1243 248 1474
spec 2399 127 2400
spec 2289 112 2401
spec 2190 17 2402
spec 2086 5 2403
spec 1907 1 2404
mp 1163 2405 1474
mp 1222 2406 1474
mp 1236 1819 2407
intro 2408
mp 1818 1474 2409
intro 2410
gen 2411
mp 1606 1708 2412
intro 2413
dne 2414
mp 1604 1474 2415
intro 2416
gen 2417
mp 1332 1474 2418
intro 2419
dne 2420
intro 2421
gen 2422
mp 1372 1578 2423
gen 2424
gen 2425
gen 2426
intro 2427
+ 248 127
s 2429
+ 2430 1
= 2431 1711
imp 2432 89
all 2433
imp 2434 89
+ 1716 2429
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 1804
imp 2444 89
imp 2445 89
imp 236 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
+ 374 248
s 2455
+ 2456 1
= 2457 2052
imp 2458 89
all 2459
imp 2460 89
+ 2057 2455
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
imp 2469 2072
imp 2470 89
imp 2471 89
imp 236 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
= 169 1385
imp 2481 89
all 2482
imp 2483 89
= 7 580
imp 2485 89
all 2486
imp 2487 89
* 1 580
+ 2489 5
= 374 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 464
imp 2484 2498
all 2499
all 2500
imp 2501 89
imp 2469 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
s 260
* 2510 5
s 2511
= 258 2512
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
= 169 1245
imp 2526 89
all 2527
imp 2528 89
imp 710 464
imp 2529 2530
all 2531
all 2532
imp 2533 89
imp 2525 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
+ 112 17
= 276 872
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 870 2548
imp 2549 89
imp 2550 464
imp 864 2551
all 2552
all 2553
imp 2554 89
imp 860 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
all 2563
all 2564
spec 895 5 1474
spec 2565 1 2566
spec 893 743 2567
spec 2542 2543 2568
+ 379 374
s 2570
+ 2571 1
= 2572 2512
imp 2573 89
all 2574
imp 2575 89
+ 2517 2570
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
= 7 1385
imp 2585 89
all 2586
imp 2587 89
imp 2588 2158
all 2589
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 236 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
+ 259 379
s 2603
+ 2604 1
s 1385
* 2606 5
s 2607
= 2605 2608
imp 2609 89
all 2610
imp 2611 89
* 1 2608
+ 2613 2603
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2612 2619
imp 2620 89
= 7 1245
imp 2622 89
all 2623
imp 2624 89
s 1097
* 2626 5
s 2627
= 258 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 112
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
= 7 1104
imp 2642 89
all 2643
imp 2644 89
imp 2645 2217
all 2646
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 89
imp 236 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 320
imp 2660 89
imp 2661 89
imp 257 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2625 2670
all 2671
imp 2672 89
imp 2621 2673
imp 2674 89
imp 2675 89
imp 236 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 112 229
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 227 2689
imp 2690 89
= 112 2577
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2576 2696
imp 2697 89
= 374 250
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 247 2703
imp 2704 89
= 374 312
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 310 2710
imp 2711 89
imp 2712 89
imp 2147 2713
imp 2714 89
imp 2715 89
imp 2705 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2588 2724
all 2725
imp 2726 89
imp 2698 2727
imp 2728 89
imp 2729 89
imp 2691 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
spec 2682 5 1474
spec 2733 1 1474
* 51 112
s 2738
= 216 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 0
= 127 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
= 216 1725
imp 2753 89
all 2754
imp 2755 89
= 216 260
imp 2757 89
all 2758
imp 2759 89
* 51 127
s 2761
= 7 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 5
= 248 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
* 51 17
s 2776
= 7 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 5
= 112 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2775 2790
imp 2760 2791
spec 2500 0 1474
spec 2792 0 2793
spec 220 374 1474
mp 2756 2794 2795
mp 2752 2796 1474
mp 236 1474 2797
mp 2469 1474 1474
= 1 379
imp 2800 89
* 241 374
s 2802
= 169 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 17
= 379 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
* 304 374
s 2817
= 303 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 18
= 379 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 1980 2832
imp 2833 89
imp 2834 89
imp 2816 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
* 241 379
s 2843
= 169 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 17
= 259 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
* 304 379
s 2858
= 303 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 18
= 259 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2147 2873
imp 2874 89
imp 2875 89
imp 2857 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 280 2884
spec 2885 1 1474
mp 1865 2886 1474
* 743 248
s 2888
= 169 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 17
= 374 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
* 919 1946
s 2903
= 7 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 5
= 2113 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 320
imp 2918 89
imp 2919 89
imp 257 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2106 2928
all 2929
imp 2930 89
imp 2102 2931
imp 2932 89
imp 2933 89
imp 236 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
* 1334 248
s 2943
= 303 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 18
= 374 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
imp 2957 89
imp 2942 2958
imp 2959 89
imp 2960 89
imp 2902 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 745 374
s 2970
= 169 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 17
= 379 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
* 2009 2113
s 2985
= 7 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 5
= 2197 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 320
imp 3000 89
imp 3001 89
imp 257 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2645 3010
all 3011
imp 3012 89
imp 2641 3013
imp 3014 89
imp 3015 89
imp 236 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
* 983 374
s 3025
= 303 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 18
= 379 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
imp 3039 89
imp 3024 3040
imp 3041 89
imp 3042 89
imp 2984 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 258 2889
imp 3052 89
all 3053
imp 3054 89
+ 2894 112
= 374 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3055 3061
imp 3062 89
s 135
+ 3064 1
= 3065 2944
imp 3066 89
all 3067
imp 3068 89
+ 2949 135
= 374 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3076 89
imp 3077 89
imp 2942 3078
imp 3079 89
imp 3080 89
imp 3063 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
spec 3049 5 1474
spec 3084 1 1474
= 258 1245
imp 3089 89
all 3090
imp 3091 89
= 744 1077
imp 3093 89
all 3094
imp 3095 89
* 743 379
s 3097
= 7 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 5
= 259 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
= 7 2889
imp 3112 89
all 3113
imp 3114 89
+ 2894 5
= 374 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3111 3123
imp 3096 3124
= 169 1730
imp 3126 89
all 3127
imp 3128 89
* 168 259
s 3130
= 7 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 5
= 276 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 710
imp 3129 3145
all 3146
spec 3147 17 1474
spec 3125 5 3148
mp 3092 3149 1474
mp 2816 3150 1474
mp 257 1474 3151
mp 1980 1474 1474
+ 304 1
= 3154 1245
imp 3155 89
all 3156
imp 3157 89
+ 1334 1
= 3159 1077
imp 3160 89
all 3161
imp 3162 89
* 1334 379
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 259 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
= 7 2944
imp 3179 89
all 3180
imp 3181 89
+ 2949 5
= 374 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3178 3190
imp 3163 3191
spec 3147 168 1474
spec 3192 8 3193
= 258 920
imp 3195 89
all 3196
imp 3197 89
= 744 5
imp 3199 89
all 3200
imp 3201 89
= 3159 6
imp 3203 89
all 3204
imp 3205 89
imp 3202 3206
spec 175 168 1474
spec 3207 276 3208
mp 3198 3209 1474
mp 3158 3194 3210
mp 2831 3211 1474
mp 319 3153 3212
intro 3213
mp 1982 3152 3214
intro 3215
mp 1985 3088 3216
intro 3217
mp 3086 3087 3218
intro 3219
intro 3220
mp 2831 1474 1474
intro 3222
intro 3223
mp 2833 1474 3224
intro 3225
dne 3226
mp 2831 3221 3227
intro 3228
intro 3153
intro 3230
mp 2833 1474 3231
intro 3232
dne 3233
mp 1980 3229 3234
intro 3235
mp 2834 1474 1474
intro 3237
intro 3238
mp 2836 1474 3239
intro 3240
dne 3241
mp 2834 3236 3242
intro 3243
mp 2816 1474 1474
intro 3245
intro 3246
mp 2836 1474 3247
intro 3248
dne 3249
mp 2816 3244 3250
intro 3251
mp 2837 3252 1474
mp 3051 1474 3253
intro 3254
gen 3255
mp 2839 1474 3256
intro 3257
dne 3258
mp 2969 1474 3259
intro 3260
gen 3261
mp 2842 2887 3262
intro 3263
dne 3264
intro 3265
= 8 259
imp 3267 89
all 3268
imp 3269 89
spec 210 1 1474
spec 209 379 3271
spec 506 1 1474
spec 505 379 3273
mp 2069 3274 1474
mp 3270 3272 3275
mp 2801 3276 1474
mp 1865 3266 3277
mp 1991 1474 3278
intro 3279
= 169 583
imp 3281 89
all 3282
imp 3283 89
* 1 583
+ 3285 17
= 374 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
* 304 248
s 3294
= 303 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 18
= 374 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 2147 3309
imp 3310 89
imp 3311 89
imp 3293 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 1 5
refl 1
law 3322
subst 3321 1 379 1474 3323
+ 260 1
* 1385 112
s 3326
= 3325 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 259
= 127 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
+ 1265 112
* 3341 3341
+ 3342 1265
s 3343
* 3344 1104
s 3345
= 7 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 5
= 1756 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 320
imp 3360 89
imp 3361 89
imp 257 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 1749 3370
all 3371
imp 3372 89
imp 1745 3373
imp 3374 89
imp 3375 89
imp 236 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
+ 259 5
s 3385
+ 3386 1
* 2606 112
s 3388
= 3387 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 3385
= 127 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 3402 89
imp 3384 3403
imp 3404 89
imp 3405 89
imp 3340 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
* 1245 127
s 3412
= 169 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 17
= 248 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
+ 1097 112
* 3427 3427
+ 3428 1097
s 3429
* 3430 1756
s 3431
= 7 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 5
= 1946 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 320
imp 3446 89
imp 3447 89
imp 257 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 1939 3456
all 3457
imp 3458 89
imp 1935 3459
imp 3460 89
imp 3461 89
imp 236 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
s 1245
* 3471 127
s 3472
= 303 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 18
= 248 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
imp 3486 89
imp 3470 3487
imp 3488 89
imp 3489 89
imp 3426 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
spec 3496 374 1474
+ 1725 1
* 260 17
s 3499
= 3498 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 379
= 112 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
= 3325 1079
imp 3514 89
all 3515
imp 3516 89
+ 1084 259
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
+ 292 112
* 3526 3526
+ 3527 292
s 3528
* 3529 1097
s 3530
= 7 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 5
= 1104 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 320
imp 3545 89
imp 3546 89
imp 257 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1096 3555
all 3556
imp 3557 89
imp 3525 3558
imp 3559 89
imp 3560 89
imp 236 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
* 2510 17
s 3570
= 2572 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 2570
= 112 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 89
imp 3569 3585
imp 3586 89
imp 3587 89
imp 3513 3588
imp 3589 89
spec 3409 248 1474
* 260 127
s 3592
= 3498 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 379
= 248 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
= 3325 260
imp 3607 89
all 3608
imp 3609 89
+ 1385 1
= 3611 1385
imp 3612 89
all 3613
imp 3614 89
* 1385 248
s 3616
= 7 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 5
= 374 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
= 7 3327
imp 3631 89
all 3632
imp 3633 89
+ 3332 5
= 127 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3630 3642
imp 3615 3643
= 248 825
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 823 3649
imp 3650 89
imp 710 3651
imp 2529 3652
all 3653
spec 3654 379 1474
spec 3644 374 3655
spec 92 1725 1474
mp 3610 3656 3657
mp 3606 3658 1474
mp 3513 1474 3659
mp 3569 1474 1474
mp 3584 3661 1474
intro 3662
mp 3587 3660 3663
intro 3664
mp 3590 3591 3665
intro 3666
mp 3411 3497 3667
intro 3668
subst 3320 379 1 3324 3669
mp 1991 1474 3670
intro 3671
mp 2801 3280 3672
intro 3673
dne 3674
intro 3675
gen 3676
mp 2071 2799 3677
intro 3678
mp 2471 2798 3679
intro 3680
mp 2474 2737 3681
intro 3682
mp 2735 2736 3683
intro 3684
intro 3685
mp 2501 1474 1474
intro 3687
intro 3688
mp 2503 1474 3689
intro 3690
dne 3691
mp 2501 3686 3692
intro 3693
intro 2799
intro 3695
mp 2503 1474 3696
intro 3697
dne 3698
mp 2469 3694 3699
intro 3700
mp 2504 3701 1474
mp 2684 1474 3702
intro 3703
gen 3704
mp 2506 1474 3705
intro 3706
dne 3707
mp 2602 1474 3708
intro 3709
gen 3710
mp 2509 2569 3711
intro 3712
dne 3713
intro 3714
mp 1151 1474 1474
intro 3716
intro 3717
mp 1153 1474 3718
intro 3719
dne 3720
mp 1151 3715 3721
intro 3722
mp 911 1474 1474
intro 3724
intro 3725
mp 1153 1474 3726
intro 3727
dne 3728
mp 911 3723 3729
intro 3730
mp 1154 1474 1474
intro 3732
intro 3733
mp 1156 1474 3734
intro 3735
dne 3736
mp 1154 3731 3737
intro 3738
mp 236 1474 1474
intro 3740
intro 3741
mp 1156 1474 3742
intro 3743
dne 3744
mp 236 3739 3745
intro 3746
mp 1157 3747 1474
mp 2480 1474 3748
intro 3749
gen 3750
mp 1159 1474 3751
intro 3752
dne 3753
mp 2454 1474 3754
intro 3755
gen 3756
mp 1162 1474 3757
intro 3758
dne 3759
intro 3760
intro 3761
gen 3762
gen 3763
gen 3764
gen 3765
gen 3766
gen 3767
mp 1244 2428 3768
intro 3769
imp 1353 1055
all 3771
imp 3772 89
imp 1349 3773
imp 3774 89
imp 3775 89
imp 236 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 1072 3787
all 3788
+ 379 112
* 3790 3790
+ 3791 379
s 3792
* 3793 259
s 3794
= 7 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 5
= 276 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 320
imp 3809 89
imp 3810 89
imp 257 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 240 3819
all 3820
imp 3821 89
imp 1384 3822
imp 3823 89
imp 3824 89
imp 236 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
ind 1072
spec 3834 0 1474
* 378 259
s 3839
= 7 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 5
= 276 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
imp 3853 320
imp 3854 89
imp 3855 89
imp 257 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 240 3864
all 3865
imp 3866 89
imp 236 3867
imp 3868 89
imp 3869 89
imp 236 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
= 920 387
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 385 3883
imp 3884 89
imp 3885 320
imp 3886 89
imp 3887 89
imp 257 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 240 3896
all 3897
imp 3898 89
imp 236 3899
imp 3900 89
imp 3901 89
imp 236 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
all 3910
spec 421 17 1474
spec 3911 5 3912
spec 3878 1 3913
mp 419 3838 3914
intro 3915
mp 3836 3837 3916
imp 1590 1006
imp 3918 89
imp 3919 89
imp 236 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 980 89
all 3932
imp 710 89
all 3934
imp 3935 89
* 18 18
+ 3937 17
= 259 457
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 446 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
all 3948
spec 474 127 1474
spec 3949 112 3950
spec 3936 3938 3951
* 2009 927
s 3953
= 7 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 5
= 285 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
imp 3967 320
imp 3968 89
imp 3969 89
imp 257 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 1729 3978
all 3979
imp 3980 89
imp 1724 3981
imp 3982 89
imp 3983 89
imp 236 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
spec 3993 8 1474
imp 1182 3978
all 3997
imp 3998 89
imp 1832 3999
imp 4000 89
imp 4001 89
imp 236 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
* 2429 2429
+ 4011 248
s 4012
* 4013 374
s 4014
= 7 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 5
= 379 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 1894 3981
imp 4029 89
imp 4030 89
imp 236 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4028 4039
imp 4010 4040
+ 927 112
* 4042 4042
+ 4043 927
s 4044
* 4045 285
s 4046
= 7 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 5
= 292 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 4060 320
imp 4061 89
imp 4062 89
imp 257 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 1865 4071
all 4072
imp 4073 89
imp 1919 4074
imp 4075 89
imp 4076 89
imp 236 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
* 2455 2455
+ 4086 374
s 4087
* 4088 379
s 4089
= 7 4090
imp 4091 89
all 4092
imp 4093 89
* 1 4090
+ 4095 5
= 259 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4094 4101
imp 4102 89
imp 2069 4071
all 4104
imp 4105 89
imp 2065 4106
imp 4107 89
imp 4108 89
imp 236 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4103 4117
imp 4085 4118
all 4119
+ 285 112
* 4121 4121
+ 4122 285
s 4123
* 4124 292
s 4125
= 7 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 5
= 1265 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 320
imp 4140 89
imp 4141 89
imp 257 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 915 4150
all 4151
imp 4152 89
imp 911 4153
imp 4154 89
imp 4155 89
imp 236 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 1003 4150
all 4165
imp 4166 89
imp 998 4167
imp 4168 89
imp 4169 89
imp 236 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 3808 4178
imp 4164 4179
all 4180
all 4181
* 919 1265
s 4183
= 7 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 5
= 1097 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 320
imp 4198 89
imp 4199 89
imp 257 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 915 4208
all 4209
imp 4210 89
imp 911 4211
imp 4212 89
imp 4213 89
imp 236 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
* 965 276
s 4223
= 7 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 5
= 920 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
imp 1003 4208
all 4238
imp 4239 89
imp 998 4240
imp 4241 89
imp 4242 89
imp 236 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4237 4251
imp 4222 4252
all 4253
all 4254
all 4255
= 1104 929
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 926 4261
imp 4262 89
imp 4263 320
imp 4264 89
imp 4265 89
imp 257 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 915 4274
all 4275
imp 4276 89
imp 911 4277
imp 4278 89
imp 4279 89
imp 236 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
= 927 973
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 971 4293
imp 4294 89
imp 1003 4274
all 4296
imp 4297 89
imp 998 4298
imp 4299 89
imp 4300 89
imp 236 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4295 4309
imp 4288 4310
all 4311
all 4312
all 4313
all 4314
spec 1024 248 1474
spec 4315 127 4316
spec 4256 112 4317
spec 4182 17 4318
spec 4120 5 4319
spec 4041 1 4320
mp 961 4321 1474
mp 980 4322 1474
mp 1017 3996 4323
intro 4324
mp 3995 1474 4325
intro 4326
gen 4327
mp 3933 3952 4328
intro 4329
dne 4330
mp 3931 1474 4331
intro 4332
gen 4333
mp 1071 1474 4334
intro 4335
dne 4336
intro 4337
gen 4338
mp 3789 3917 4339
gen 4340
gen 4341
gen 4342
mp 1076 3770 4343
intro 4344
imp 2443 3981
imp 4346 89
imp 4347 89
imp 236 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 2469 4106
imp 4357 89
imp 4358 89
imp 236 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 2588 4150
all 4368
imp 4369 89
imp 2584 4370
imp 4371 89
imp 4372 89
imp 236 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
* 3529 1265
s 4382
= 7 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 5
= 1097 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 320
imp 4397 89
imp 4398 89
imp 257 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 2625 4407
all 4408
imp 4409 89
imp 2621 4410
imp 4411 89
imp 4412 89
imp 236 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4139 2713
imp 4422 89
imp 4423 89
imp 2705 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 2588 4432
all 4433
imp 4434 89
imp 2698 4435
imp 4436 89
imp 4437 89
imp 2691 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 4419 5 1474
spec 4441 1 1474
imp 4060 2832
imp 4446 89
imp 4447 89
imp 2816 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4139 2873
imp 4456 89
imp 4457 89
imp 2857 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 280 4466
spec 4467 1 1474
mp 1865 4468 1474
+ 285 127
* 4470 4470
+ 4471 285
s 4472
* 4473 292
s 4474
= 7 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 5
= 1265 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
imp 4488 2958
imp 4489 89
imp 4490 89
imp 2902 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
+ 292 248
* 4500 4500
+ 4501 292
s 4502
* 4503 1265
s 4504
= 7 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 5
= 1097 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 3040
imp 4519 89
imp 4520 89
imp 2984 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4488 3078
imp 4530 89
imp 4531 89
imp 3063 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
spec 4527 5 1474
spec 4535 1 1474
mp 4060 1474 1474
mp 319 4540 3212
intro 4541
mp 4062 3152 4542
intro 4543
mp 4065 4539 4544
intro 4545
mp 4537 4538 4546
intro 4547
intro 4548
mp 4446 1474 3224
intro 4550
dne 4551
mp 2831 4549 4552
intro 4553
intro 4540
intro 4555
mp 4446 1474 4556
intro 4557
dne 4558
mp 4060 4554 4559
intro 4560
mp 4447 1474 1474
intro 4562
intro 4563
mp 4449 1474 4564
intro 4565
dne 4566
mp 4447 4561 4567
intro 4568
mp 4449 1474 3247
intro 4570
dne 4571
mp 2816 4569 4572
intro 4573
mp 4450 4574 1474
mp 4529 1474 4575
intro 4576
gen 4577
mp 4452 1474 4578
intro 4579
dne 4580
mp 4499 1474 4581
intro 4582
gen 4583
mp 4455 4469 4584
intro 4585
dne 4586
intro 4587
mp 1865 4588 3277
mp 4071 1474 4589
intro 4590
imp 4139 3309
imp 4592 89
imp 4593 89
imp 3293 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
+ 920 276
* 4603 4603
+ 4604 920
s 4605
* 4606 927
s 4607
= 7 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 5
= 285 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 3403
imp 4622 89
imp 4623 89
imp 3340 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
+ 927 920
* 4630 4630
+ 4631 927
s 4632
* 4633 285
s 4634
= 7 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 5
= 292 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 3487
imp 4649 89
imp 4650 89
imp 3426 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
spec 4657 374 1474
+ 999 1
+ 276 259
* 4660 4660
+ 4661 276
s 4662
* 4663 920
s 4664
= 4659 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 374
= 927 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 3585
imp 4679 89
imp 4680 89
imp 3513 4681
imp 4682 89
spec 4627 248 1474
mp 4678 1474 1474
mp 3584 4685 1474
intro 4686
mp 4680 3660 4687
intro 4688
mp 4683 4684 4689
intro 4690
mp 4629 4658 4691
intro 4692
subst 4602 379 1 3324 4693
mp 4071 1474 4694
intro 4695
mp 2801 4591 4696
intro 4697
dne 4698
intro 4699
gen 4700
mp 4105 2799 4701
intro 4702
mp 4358 2798 4703
intro 4704
mp 4361 4445 4705
intro 4706
mp 4443 4444 4707
intro 4708
intro 4709
mp 2501 4710 3692
intro 4711
mp 2469 4712 3699
intro 4713
mp 2504 4714 1474
mp 4421 1474 4715
intro 4716
gen 4717
mp 2506 1474 4718
intro 4719
dne 4720
mp 4381 1474 4721
intro 4722
gen 4723
mp 2509 2569 4724
intro 4725
dne 4726
intro 4727
mp 949 1474 1474
intro 4729
intro 4730
mp 951 1474 4731
intro 4732
dne 4733
mp 949 4728 4734
intro 4735
mp 951 1474 3726
intro 4737
dne 4738
mp 911 4736 4739
intro 4740
mp 952 1474 1474
intro 4742
intro 4743
mp 954 1474 4744
intro 4745
dne 4746
mp 952 4741 4747
intro 4748
mp 954 1474 3742
intro 4750
dne 4751
mp 236 4749 4752
intro 4753
mp 955 4754 1474
mp 4367 1474 4755
intro 4756
gen 4757
mp 957 1474 4758
intro 4759
dne 4760
mp 4356 1474 4761
intro 4762
gen 4763
mp 960 1474 4764
intro 4765
dne 4766
intro 4767
intro 4768
gen 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
mp 1025 4345 4775
intro 4776
imp 563 522
imp 483 4778
all 4779
+ 248 17
+ 4781 1
= 4782 5
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4780 4787
imp 4788 89
imp 4789 89
imp 483 4790
imp 4791 89
imp 4792 89
all 4793
+ 375 1
= 4795 5
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 525 4800
imp 4801 89
imp 4802 89
imp 483 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
spec 535 113 1474
spec 4808 5 4809
= 169 379
imp 4811 89
all 4812
imp 4813 89
imp 3144 464
imp 4814 4815
all 4816
all 4817
imp 4818 89
imp 911 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 879 832
imp 864 4828
all 4829
all 4830
imp 4831 89
all 4832
+ 248 1
= 4834 5
imp 4835 89
all 4836
imp 4837 89
= 8 248
imp 4839 89
all 4840
imp 4841 89
imp 4842 522
imp 483 4843
all 4844
+ 374 1
= 4846 5
imp 4847 89
all 4848
imp 4849 89
imp 3144 832
imp 4814 4851
all 4852
all 4853
imp 4854 89
all 4855
imp 4856 89
imp 4850 4857
imp 4845 4858
imp 483 4859
+ 379 1
= 4861 5
imp 4862 89
all 4863
imp 4864 89
* 168 276
s 4866
= 7 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 5
= 920 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
imp 4880 832
imp 695 4881
all 4882
all 4883
imp 4884 89
all 4885
imp 4886 89
imp 4865 4887
imp 525 4888
imp 483 4889
all 4890
+ 259 1
= 4892 5
imp 4893 89
all 4894
imp 4895 89
= 927 703
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 701 4901
imp 4902 89
imp 4903 832
imp 695 4904
all 4905
all 4906
imp 4907 89
all 4908
imp 4909 89
imp 4896 4910
imp 525 4911
imp 483 4912
all 4913
all 4914
spec 845 127 1474
spec 4915 112 4916
spec 4891 17 4917
spec 4860 1 4918
mp 483 4919 1474
mp 4780 4920 1474
= 4834 4781
imp 4922 89
all 4923
imp 4924 89
= 4846 375
imp 4926 89
all 4927
imp 4928 89
imp 4799 4850
imp 4929 4930
= 4861 17
imp 4932 89
all 4933
imp 4934 89
imp 108 4865
imp 4935 4936
all 4937
+ 127 5
spec 125 127 1474
spec 4938 4939 4940
spec 4931 1 4941
= 4939 4939
spec 4923 5 1474
refl 4939
law 4945
mp 4943 4944 4946
intro 4947
mp 4925 4942 4948
mp 4786 4949 1474
mp 4838 4921 4950
= 169 259
imp 4952 89
all 4953
imp 4954 89
imp 4880 464
imp 4955 4956
all 4957
all 4958
imp 4959 89
imp 1832 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
* 745 112
s 4969
= 744 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 127
= 5 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
= 127 2490
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 2488 4988
imp 4989 89
= 112 2490
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 2488 4995
imp 4996 89
imp 4990 4997
imp 4814 4998
all 4999
all 5000
imp 5001 89
imp 4983 5002
imp 5003 89
imp 5004 89
all 5005
imp 4842 615
imp 483 5007
all 5008
= 8 374
imp 5010 89
all 5011
imp 5012 89
imp 5013 681
imp 483 5014
all 5015
* 999 127
s 5017
= 169 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 17
= 5 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
= 248 703
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 701 5036
imp 5037 89
imp 5038 717
imp 4955 5039
all 5040
all 5041
imp 5042 89
imp 5031 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 518 5048
imp 5016 5049
imp 677 5050
imp 518 567
imp 483 5052
all 5053
= 5 3286
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 3284 5059
imp 5060 89
= 374 872
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 870 5066
imp 5067 89
= 112 872
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 870 5073
imp 5074 89
imp 5068 5075
imp 695 5076
all 5077
all 5078
imp 5079 89
imp 5061 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 563 5085
imp 5054 5086
imp 559 5087
all 5088
spec 733 1 1474
spec 732 5 5090
spec 5089 112 5091
spec 5051 17 5092
mp 479 5093 1474
mp 5009 5094 1474
= 4795 17
imp 5096 89
all 5097
imp 5098 89
= 113 375
imp 5100 89
all 5101
imp 5102 89
+ 379 127
= 128 5104
imp 5105 89
all 5106
imp 5107 89
+ 5104 1
= 5109 5
imp 5110 89
all 5111
imp 5112 89
imp 5113 817
imp 5108 5114
= 4834 17
imp 5116 89
all 5117
imp 5118 89
imp 108 4838
imp 5119 5120
all 5121
spec 125 17 1474
spec 5122 4781 5123
spec 5115 5 5124
+ 17 248
= 5126 4781
spec 5101 248 1474
+ 1 112
= 113 5129
spec 15 17 1474
spec 5130 248 5131
mp 5127 5128 5132
intro 5133
mp 5103 5125 5134
mp 5099 5135 1474
mp 117 5095 5136
= 4659 1848
imp 5138 89
all 5139
imp 5140 89
+ 1853 374
= 17 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5141 5147
imp 5148 89
= 169 276
imp 5150 89
all 5151
imp 5152 89
* 168 920
s 5154
= 7 5155
imp 5156 89
all 5157
imp 5158 89
* 1 5155
+ 5160 5
= 927 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5159 5166
imp 5167 89
imp 5168 464
imp 5153 5169
all 5170
all 5171
imp 5172 89
imp 5149 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
spec 5179 1 1474
imp 3144 4997
imp 4814 5183
all 5184
all 5185
imp 5186 89
imp 4983 5187
imp 5188 89
spec 4963 17 1474
mp 4983 1474 1474
= 258 259
imp 5192 89
all 5193
imp 5194 89
= 7 2803
imp 5196 89
all 5197
imp 5198 89
+ 2808 5
= 248 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
= 127 5200
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5199 5212
imp 5213 89
imp 5207 5214
imp 5195 5215
= 248 872
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 870 5221
imp 5222 89
imp 5068 5223
imp 5153 5224
all 5225
spec 5226 5 1474
spec 5216 1 5227
mp 4814 5228 1474
* 241 276
s 5230
= 7 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 5
= 920 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
imp 5244 5207
imp 5195 5245
imp 5168 5068
imp 5153 5247
all 5248
spec 5249 5 1474
spec 5246 1 5250
mp 4814 5251 1474
mp 3144 5252 1474
mp 4990 5229 5253
intro 5254
intro 5255
gen 5256
gen 5257
mp 5186 5191 5258
intro 5259
mp 5189 5190 5260
intro 5261
mp 4965 5182 5262
intro 5263
intro 5264
mp 5001 1474 1474
intro 5266
intro 5267
mp 5003 1474 5268
intro 5269
dne 5270
mp 5001 5265 5271
intro 5272
intro 5191
intro 5274
mp 5003 1474 5275
intro 5276
dne 5277
mp 4983 5273 5278
intro 5279
mp 5004 5280 1474
mp 5181 1474 5281
intro 5282
gen 5283
mp 5006 5137 5284
intro 5285
dne 5286
mp 4968 1474 5287
intro 5288
gen 5289
mp 4833 4951 5290
intro 5291
dne 5292
intro 5293
mp 4786 1474 1474
intro 5295
intro 5296
mp 4788 1474 5297
intro 5298
dne 5299
mp 4786 5294 5300
intro 5301
mp 4780 1474 1474
intro 5303
intro 5304
mp 4788 1474 5305
intro 5306
dne 5307
mp 4780 5302 5308
intro 5309
mp 4789 1474 1474
intro 5311
intro 5312
mp 4791 1474 5313
intro 5314
dne 5315
mp 4789 5310 5316
intro 5317
mp 483 1474 1474
intro 5319
intro 5320
mp 4791 1474 5321
intro 5322
dne 5323
mp 483 5318 5324
intro 5325
mp 4792 5326 1474
mp 4827 1474 5327
intro 5328
gen 5329
mp 4794 4810 5330
intro 5331
dne 5332
gen 5333
gen 5334
gen 5335
gen 5336
mp 896 4777 5337
intro 5338
= 169 127
imp 5340 89
all 5341
imp 5342 89
imp 879 4997
imp 5343 5344
all 5345
all 5346
imp 5347 89
all 5348
imp 5349 89
imp 518 5350
all 5351
= 25 17
imp 5353 89
all 5354
imp 5355 89
spec 5351 5 1474
spec 92 5 1474
mp 5356 5357 5358
intro 5359
= 169 743
imp 5361 89
all 5362
imp 5363 89
imp 5364 5344
all 5365
all 5366
imp 5367 89
all 5368
imp 5369 89
imp 622 5370
imp 5351 5371
all 5372
= 2 17
imp 5374 89
all 5375
imp 5376 89
= 169 0
imp 5378 89
all 5379
imp 5380 89
imp 5381 833
all 5382
all 5383
imp 5384 89
all 5385
imp 5386 89
imp 5377 5387
ind 5351
= 0 457
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 446 5394
imp 5395 89
imp 2497 5396
imp 5381 5397
all 5398
all 5399
spec 5385 0 1474
= 169 17
imp 5402 89
all 5403
imp 5404 89
spec 181 5 1474
= 258 0
imp 5407 89
all 5408
imp 5409 89
= 258 5
imp 5411 89
all 5412
imp 5413 89
imp 97 5414
imp 5410 5415
= 744 17
imp 5417 89
all 5418
imp 5419 89
imp 108 3202
imp 5420 5421
all 5422
spec 125 6 1474
spec 5423 0 5424
spec 5416 5 5425
mp 5381 5426 1474
spec 97 5 1474
mp 5377 5427 5428
mp 5405 5406 5429
intro 5430
dne 5431
intro 5432
intro 5433
gen 5434
gen 5435
mp 5400 5401 5436
intro 5437
intro 5438
mp 5388 5389 5439
mp 518 1474 1474
= 169 745
imp 5442 89
all 5443
imp 5444 89
imp 3144 717
imp 5445 5446
all 5447
all 5448
imp 5449 89
all 5450
imp 5451 89
= 379 5200
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5199 5457
imp 5458 89
imp 5459 89
all 5460
imp 879 89
all 5462
imp 5463 89
= 276 457
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 446 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
all 5474
spec 474 248 1474
spec 5475 127 5476
spec 5464 5 5477
= 169 999
imp 5479 89
all 5480
imp 5481 89
imp 4880 5075
imp 5482 5483
all 5484
all 5485
imp 5486 89
all 5487
imp 5488 89
= 5 2895
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 2893 5494
imp 5495 89
imp 5223 5075
imp 864 5497
all 5498
all 5499
imp 5500 89
imp 5496 5501
imp 5502 89
imp 5503 89
all 5504
= 216 248
imp 5506 89
all 5507
imp 5508 89
= 59 374
imp 5510 89
all 5511
imp 5512 89
imp 4842 5513
imp 483 5514
all 5515
= 5 2977
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 2975 5521
imp 5522 89
= 374 3137
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 3135 5528
imp 5529 89
= 112 3137
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 3135 5535
imp 5536 89
imp 5530 5537
imp 4814 5538
all 5539
all 5540
imp 5541 89
imp 5523 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 4842 5547
imp 5516 5548
imp 5509 5549
= 216 374
imp 5551 89
all 5552
imp 5553 89
= 59 379
imp 5555 89
all 5556
imp 5557 89
imp 518 5558
imp 483 5559
all 5560
= 5 2850
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 2848 5566
imp 5567 89
= 379 4873
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 4871 5573
imp 5574 89
= 112 4873
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 4871 5580
imp 5581 89
imp 5575 5582
imp 695 5583
all 5584
all 5585
imp 5586 89
imp 5568 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5013 5592
imp 5561 5593
imp 5554 5594
all 5595
= 259 703
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 701 5601
imp 5602 89
imp 5603 717
imp 695 5604
all 5605
all 5606
imp 5607 89
imp 691 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 518 5613
imp 684 5614
imp 677 5615
all 5616
all 5617
spec 733 5 1474
spec 5618 112 5619
spec 5596 17 5620
spec 5550 1 5621
mp 559 5622 1474
= 8 379
imp 5624 89
all 5625
imp 5626 89
imp 5627 5513
imp 483 5628
spec 5629 1 1474
mp 483 5630 1474
= 128 374
imp 5632 89
all 5633
imp 5634 89
= 25 248
imp 5636 89
all 5637
imp 5638 89
imp 4838 108
imp 5639 5640
spec 125 1 1474
spec 124 112 5642
spec 5641 248 5643
mp 563 5644 1474
mp 5635 5645 1474
mp 5013 5631 5646
intro 5647
intro 5648
gen 5649
mp 570 5623 5650
= 4861 127
imp 5652 89
all 5653
imp 5654 89
= 25 259
imp 5656 89
all 5657
imp 5658 89
imp 4896 108
imp 5659 5660
spec 124 374 5642
spec 5661 112 5662
imp 3111 3270
= 8 276
imp 5665 89
all 5666
imp 5667 89
imp 3144 5668
all 5669
= 920 457
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 446 5675
imp 5676 89
= 8 920
imp 5678 89
all 5679
imp 5680 89
imp 5677 5681
all 5682
all 5683
spec 738 374 1474
spec 5684 248 5685
spec 5670 17 5686
spec 5664 1 5687
mp 5459 5688 1474
mp 5627 5663 5689
mp 5655 5690 1474
mp 563 5651 5691
= 169 1725
imp 5693 89
all 5694
imp 5695 89
imp 5168 5537
imp 5696 5697
all 5698
all 5699
imp 5700 89
all 5701
imp 5702 89
spec 5701 1 1474
= 5 248
imp 5705 89
= 258 379
imp 5707 89
all 5708
imp 5709 89
* 241 259
s 5711
= 7 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 5
= 374 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 127 5718
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5716 5730
imp 5731 89
imp 5725 5732
imp 5710 5733
= 248 4873
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 4871 5739
imp 5740 89
imp 5575 5741
imp 4955 5742
all 5743
spec 5744 5 1474
spec 5734 1 5745
mp 864 5746 1474
* 241 920
s 5748
= 7 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 5
= 927 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
imp 5762 5725
imp 5710 5763
* 168 927
s 5765
= 7 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 5
= 285 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 5779 5575
imp 4955 5780
all 5781
spec 5782 5 1474
spec 5764 1 5783
mp 864 5784 1474
mp 4880 5785 1474
mp 5223 5747 5786
intro 5787
= 25 374
imp 5789 89
all 5790
imp 5791 89
= 17 1
imp 5793 89
imp 5794 5414
imp 121 5795
spec 210 5 1474
spec 5796 248 5797
= 258 6
imp 5799 89
all 5800
imp 5801 89
imp 5802 121
spec 506 5 1474
spec 5803 248 5804
mp 5482 5805 1474
mp 5792 5798 5806
mp 5706 5807 1474
mp 864 5788 5808
mp 5075 1474 5809
intro 5810
* 6 259
s 5812
= 169 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 17
= 127 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
= 1 17
refl 5
law 5828
subst 5827 5 248 1474 5829
* 999 276
s 5831
= 7 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 5
= 920 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
* 1725 259
s 5846
= 7 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 5
= 127 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
= 744 5832
imp 5861 89
all 5862
imp 5863 89
+ 5837 127
= 920 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
* 1725 920
s 5873
= 1820 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 248
= 927 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
= 7 5874
imp 5888 89
all 5889
imp 5890 89
+ 5879 5
= 927 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
= 127 1
imp 5899 5900
imp 5887 5901
* 260 927
s 5903
= 169 5904
imp 5905 89
all 5906
imp 5907 89
* 1 5904
+ 5909 17
= 285 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5908 5915
imp 5916 89
= 7 5904
imp 5918 89
all 5919
imp 5920 89
+ 5909 5
= 285 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
imp 5929 104
imp 5917 5930
all 5931
* 241 285
s 5933
= 169 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 17
= 292 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
= 7 5934
imp 5948 89
all 5949
imp 5950 89
+ 5939 5
= 292 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 104
imp 5947 5960
all 5961
all 5962
= 1265 250
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 247 5968
imp 5969 89
= 1265 799
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 798 5975
imp 5976 89
imp 5977 104
imp 5970 5978
all 5979
all 5980
all 5981
spec 812 276 1474
spec 5982 259 5983
spec 5963 248 5984
spec 5932 112 5985
spec 5902 1 5986
mp 5872 5987 1474
mp 5845 5988 1474
subst 5860 112 1 5989 1474
intro 5990
* 6 920
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 927 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 1 374
refl 248
law 6008
subst 6007 248 5 5830 6009
subst 6006 5 248 6010 1474
mp 5845 5991 6011
subst 5826 248 5 5830 6012
mp 5075 1474 6013
intro 6014
mp 5706 5811 6015
intro 6016
dne 6017
intro 6018
intro 6019
gen 6020
gen 6021
mp 5486 5704 6022
intro 6023
intro 6024
mp 5500 1474 1474
intro 6026
intro 6027
mp 5502 1474 6028
intro 6029
dne 6030
mp 5500 6025 6031
intro 6032
mp 5496 1474 1474
intro 6034
intro 6035
mp 5502 1474 6036
intro 6037
dne 6038
mp 5496 6033 6039
intro 6040
mp 5503 6041 1474
mp 5703 1474 6042
intro 6043
gen 6044
mp 5505 5692 6045
intro 6046
dne 6047
mp 5489 1474 6048
intro 6049
gen 6050
mp 5461 5478 6051
intro 6052
dne 6053
mp 5452 1474 6054
intro 6055
gen 6056
mp 5349 5441 6057
intro 6058
dne 6059
intro 6060
= 25 168
imp 6062 89
all 6063
imp 6064 89
imp 186 108
imp 6065 6066
spec 124 193 5642
spec 6067 17 6068
spec 102 1 1474
mp 102 6069 6070
mp 622 6071 1474
mp 518 6061 6072
intro 6073
intro 6074
gen 6075
mp 5373 5440 6076
mp 5352 5360 6077
intro 6078
intro 6079
intro 6080
gen 6081
gen 6082
gen 6083
gen 6084
mp 846 5339 6085
intro 6086
+ 654 5
= 6088 248
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 798 6093
imp 6094 89
+ 654 17
= 6096 248
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 247 6101
imp 6102 89
* 2889 1
+ 6104 112
= 6105 374
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 3055 6110
imp 6111 89
+ 6104 5
= 6113 374
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 3115 6118
imp 6119 89
imp 6120 5793
imp 6112 6121
* 2971 1
+ 6123 17
= 6124 379
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 2975 6129
imp 6130 89
= 7 2971
imp 6132 89
all 6133
imp 6134 89
+ 6123 5
= 6136 379
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 104
imp 6131 6144
all 6145
= 769 259
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 768 6151
imp 6152 89
= 428 259
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 426 6158
imp 6159 89
imp 6160 104
imp 6153 6161
all 6162
all 6163
spec 788 127 1474
spec 6164 441 6165
spec 6146 5 6166
spec 6122 1 6167
imp 3123 6120
* 697 1
+ 6170 5
= 6171 379
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 701 6176
imp 6177 89
imp 710 6178
all 6179
= 448 259
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 446 6185
imp 6186 89
imp 3945 6187
all 6188
all 6189
spec 793 127 1474
spec 6190 112 6191
spec 6180 17 6192
spec 6169 5 6193
mp 257 6194 1474
mp 6103 6168 6195
spec 6169 1 6193
mp 806 6197 1474
mp 6095 6196 6198
intro 6199
intro 6200
gen 6201
gen 6202
gen 6203
gen 6204
gen 6205
mp 813 6087 6206
intro 6207
mp 446 1474 1474
intro 6209
intro 6210
mp 463 1474 6211
intro 6212
dne 6213
mp 446 1474 6214
mp 461 1474 1474
intro 6216
intro 6217
mp 463 1474 6218
intro 6219
dne 6220
spec 6098 1 1474
* 243 5
+ 6223 17
= 6224 1
= 1 248
refl 127
law 6227
subst 6226 127 457 1474 6228
= 6224 42
= 654 249
spec 66 442 1474
spec 6231 1 6232
refl 448
law 6234
subst 6230 447 456 6233 6235
subst 6225 457 127 6229 6236
mp 449 6222 6237
intro 6238
mp 6100 1474 6239
intro 6240
gen 6241
mp 460 6221 6242
intro 6243
dne 6244
mp 452 6215 6245
intro 6246
intro 6247
gen 6248
gen 6249
gen 6250
gen 6251
mp 794 6208 6252
intro 6253
imp 755 89
all 6255
= 112 17
+ 750 17
= 751 6258
+ 1 127
= 6260 5129
= 127 112
imp 6261 6262
+ 1 248
= 6264 13
= 248 5
imp 6265 6266
all 6267
spec 46 112 1474
spec 6268 17 6269
spec 6263 750 6270
* 745 17
+ 6272 127
= 6273 1
= 374 1
* 745 1
+ 6276 112
+ 6272 112
= 6277 6278
imp 518 5793
imp 121 6280
spec 214 5 1474
spec 6281 1 6282
= 258 745
imp 6284 89
all 6285
imp 6286 89
= 744 999
imp 6288 89
all 6289
imp 6290 89
+ 897 112
= 6292 374
+ 6276 127
= 6294 374
imp 6295 204
imp 6293 6296
imp 6291 6297
= 1820 1725
imp 6299 89
all 6300
imp 6301 89
+ 1164 127
= 6303 379
* 999 1
+ 6305 248
= 6306 379
imp 6307 204
imp 6304 6308
imp 6302 6309
all 6310
= 4659 260
imp 6312 89
all 6313
imp 6314 89
+ 1847 248
= 6316 259
* 1725 1
+ 6318 17
= 6319 259
imp 6320 204
imp 6317 6321
imp 6315 6322
all 6323
all 6324
= 744 1385
imp 6326 89
all 6327
imp 6328 89
+ 261 112
= 6330 276
* 260 1
+ 6332 17
= 6333 276
imp 6334 204
imp 6331 6335
imp 6329 6336
all 6337
all 6338
all 6339
= 751 920
= 754 920
imp 6342 204
imp 6341 6343
imp 749 6344
all 6345
all 6346
all 6347
all 6348
spec 763 248 1474
spec 6349 127 6350
spec 6340 17 6351
spec 6325 112 6352
spec 6311 1 6353
spec 6298 5 6354
mp 6287 6355 1474
mp 755 6356 1474
mp 752 6357 1474
mp 108 6283 6358
= 1820 999
imp 6360 89
all 6361
imp 6362 89
= 6273 374
= 6277 374
imp 6365 518
imp 6364 6366
imp 6363 6367
= 4659 1725
imp 6369 89
all 6370
imp 6371 89
+ 1164 248
= 6373 379
+ 6305 127
= 6375 379
imp 6376 204
imp 6374 6377
imp 6372 6378
all 6379
= 3498 260
imp 6381 89
all 6382
imp 6383 89
+ 1847 374
= 6385 259
imp 6386 6321
imp 6384 6387
all 6388
all 6389
spec 6340 112 6351
spec 6390 17 6391
spec 6380 5 6392
spec 6368 1 6393
mp 749 6394 1474
mp 752 6395 1474
mp 755 6396 1474
mp 204 6359 6397
subst 5827 5 1 6398 5829
subst 3321 1 5 6399 3323
refl 6258
law 6401
subst 6279 5 1 6400 6402
= 1 6292
refl 754
law 6405
subst 6404 754 248 1474 6406
subst 6275 754 6258 6403 6407
subst 6274 248 6258 6408 1474
mp 6259 6271 6409
mp 6257 1474 6410
intro 6411
gen 6412
mp 6256 1474 6413
intro 6414
dne 6415
mp 37 1474 6416
intro 6417
gen 6418
mp 772 1474 6419
intro 6420
dne 6421
intro 6422
mp 780 1474 1474
intro 6424
intro 6425
mp 782 1474 6426
intro 6427
dne 6428
mp 780 6423 6429
intro 6430
mp 426 1474 1474
intro 6432
intro 6433
mp 782 1474 6434
intro 6435
dne 6436
mp 426 6431 6437
intro 6438
mp 783 6439 1474
intro 6440
mp 773 1474 1474
intro 6442
intro 6443
mp 775 1474 6444
intro 6445
dne 6446
mp 773 6441 6447
intro 6448
mp 768 1474 1474
intro 6450
intro 6451
mp 775 1474 6452
intro 6453
dne 6454
mp 768 6449 6455
intro 6456
mp 776 6457 1474
intro 6458
intro 6459
gen 6460
gen 6461
gen 6462
gen 6463
mp 789 6254 6464
intro 6465
s 6273
+ 6467 1
= 6468 6273
imp 6469 89
all 6470
imp 6471 89
spec 181 751 1474
+ 6292 1
= 6474 6273
imp 6475 89
all 6476
imp 6477 89
= 6468 6292
imp 6479 89
all 6480
imp 6481 89
* 999 112
+ 6483 248
s 6484
+ 6485 1
* 999 17
+ 6487 127
= 6486 6488
imp 6489 89
all 6490
imp 6491 89
+ 6488 1
= 6493 5
imp 6494 89
all 6495
imp 6496 89
= 6486 5
imp 6498 89
all 6499
imp 6500 89
imp 6497 6501
imp 6492 6502
* 1725 127
+ 6504 374
s 6505
+ 6506 1
= 6507 17
imp 6508 89
all 6509
imp 6510 89
= 6507 5
imp 6512 89
all 6513
imp 6514 89
imp 108 6515
imp 6511 6516
all 6517
s 751
spec 125 6519 1474
spec 6518 754 6520
spec 6503 751 6521
+ 6272 745
+ 6523 1
= 6524 6292
imp 6525 89
all 6526
imp 6527 89
= 6468 6523
imp 6529 89
all 6530
imp 6531 89
+ 6483 999
= 6486 6533
imp 6534 89
all 6535
imp 6536 89
+ 6533 1
= 6538 5
imp 6539 89
all 6540
imp 6541 89
imp 6542 6501
imp 6537 6543
+ 750 743
spec 6518 6545 6520
spec 6544 754 6546
+ 6272 743
+ 6548 1
= 6549 6523
imp 6550 89
all 6551
imp 6552 89
= 6468 6548
imp 6554 89
all 6555
imp 6556 89
+ 6483 745
= 6486 6558
imp 6559 89
all 6560
imp 6561 89
+ 6558 1
= 6563 5
imp 6564 89
all 6565
imp 6566 89
imp 6567 6501
imp 6562 6568
+ 750 241
spec 6518 6570 6520
spec 6569 6545 6571
= 6519 6570
= 6467 1
imp 6574 6501
spec 110 6519 1474
spec 6575 6570 6576
= 1 6548
addS 750 112
law 6579
refl 6570
law 6581
subst 6578 6570 6519 6580 6582
mp 6573 6577 6583
mp 6557 6572 6584
+ 6272 1
= 6586 6272
imp 6587 89
all 6588
imp 6589 89
+ 6483 1
= 6591 6483
imp 6592 89
all 6593
imp 6594 89
= 1820 5
imp 6596 89
all 6597
imp 6598 89
+ 6483 5
= 6563 6600
imp 6601 89
all 6602
imp 6603 89
imp 6599 6604
imp 6595 6605
+ 6504 1
= 6607 6504
imp 6608 89
all 6609
imp 6610 89
+ 6504 17
+ 6612 1
+ 6504 5
= 6613 6614
imp 6615 89
all 6616
imp 6617 89
imp 108 6618
imp 6611 6619
all 6620
* 260 248
+ 6622 1
= 6623 112
imp 6624 89
all 6625
imp 6626 89
+ 6622 17
+ 6628 1
= 6629 135
imp 6630 89
all 6631
imp 6632 89
imp 108 6633
imp 6627 6634
all 6635
all 6636
spec 144 750 1474
spec 6637 750 6638
spec 6621 241 6639
spec 6606 743 6640
spec 92 750 1474
mp 6590 6641 6642
mp 749 6643 1474
mp 6553 6585 6644
mp 6532 6547 6645
+ 897 1
= 6647 6292
imp 6648 89
all 6649
imp 6650 89
= 6524 897
imp 6652 89
all 6653
imp 6654 89
= 6538 6487
imp 6656 89
all 6657
imp 6658 89
+ 6487 1
= 6660 5
imp 6661 89
all 6662
imp 6663 89
imp 6664 6542
imp 6659 6665
+ 6504 1725
+ 6667 1
= 6668 17
imp 6669 89
all 6670
imp 6671 89
= 6668 5
imp 6673 89
all 6674
imp 6675 89
imp 108 6676
imp 6672 6677
all 6678
spec 125 6545 1474
spec 6679 753 6680
spec 6666 754 6681
* 745 168
+ 6683 1
= 6684 897
imp 6685 89
all 6686
imp 6687 89
= 6524 6683
imp 6689 89
all 6690
imp 6691 89
* 999 241
= 6538 6693
imp 6694 89
all 6695
imp 6696 89
+ 6693 1
= 6698 5
imp 6699 89
all 6700
imp 6701 89
imp 6702 6542
imp 6697 6703
* 743 6
spec 6679 6705 6680
spec 6704 753 6706
= 6545 6705
= 6523 1
imp 6709 6542
spec 110 6545 1474
spec 6710 6705 6711
= 1 6683
mulS 743 5
law 6714
refl 6705
law 6716
subst 6713 6705 6545 6715 6717
mp 6708 6712 6718
mp 6692 6707 6719
= 1820 745
imp 6721 89
all 6722
imp 6723 89
= 4659 999
imp 6725 89
all 6726
imp 6727 89
= 6698 1164
imp 6729 89
all 6730
imp 6731 89
imp 5414 6732
imp 6728 6733
= 3498 1725
imp 6735 89
all 6736
imp 6737 89
* 1725 17
+ 6739 1
= 6740 1847
imp 6741 89
all 6742
imp 6743 89
imp 108 6744
imp 6738 6745
all 6746
= 3325 112
imp 6748 89
all 6749
imp 6750 89
+ 3499 1
= 6752 148
imp 6753 89
all 6754
imp 6755 89
imp 108 6756
imp 6751 6757
all 6758
all 6759
spec 157 743 1474
spec 6760 743 6761
spec 6747 6 6762
spec 6734 1 6763
spec 92 743 1474
mp 6724 6764 6765
mp 186 6766 1474
mp 6688 6720 6767
mp 6655 6682 6768
= 754 754
spec 6649 17 1474
mp 6770 6771 6406
intro 6772
mp 6651 6769 6773
mp 6528 6646 6774
mp 6482 6522 6775
= 754 751
= 6292 1
imp 6778 6497
spec 110 754 1474
spec 6779 751 6780
= 1 6273
refl 751
law 6783
subst 6782 751 248 1474 6784
subst 6778 248 751 6785 1474
mp 6777 6781 6786
mp 6478 6776 6787
mp 6472 6473 6788
intro 6789
imp 204 89
spec 741 1 1474
spec 740 5 6792
mp 6791 6793 1474
mp 186 6790 6794
intro 6795
dne 6796
intro 6797
intro 6798
intro 6799
gen 6800
gen 6801
gen 6802
gen 6803
gen 6804
gen 6805
mp 764 6466 6806
intro 6807
imp 3321 89
spec 209 5 3271
imp 526 518
spec 206 5 1474
spec 6811 1 6812
mp 200 6813 1474
mp 204 6810 6814
imp 5793 121
spec 110 5 1474
spec 6816 1 6817
subst 3321 1 5 1474 3323
mp 104 6818 6819
mp 108 1474 6820
intro 6821
mp 6809 6815 6822
intro 6823
gen 6824
gen 6825
mp 742 6808 6826
intro 6827
+ 5 456
= 6829 127
spec 5637 456 1474
* 5 243
+ 17 6832
= 6833 1
= 25 42
spec 15 5 1474
spec 6835 456 6836
subst 6834 457 127 6229 6837
mp 6830 6831 6838
intro 6839
mp 5639 1474 6840
intro 6841
gen 6842
mp 460 6221 6843
intro 6844
dne 6845
intro 6846
gen 6847
gen 6848
gen 6849
gen 6850
mp 739 6828 6851
intro 6852
= 7 127
imp 6854 89
all 6855
imp 6856 89
* 6 248
s 6858
* 6859 1
* 2889 17
s 6861
= 6860 6862
imp 6863 89
all 6864
imp 6865 89
imp 6857 6866
all 6867
imp 6868 89
all 6869
imp 204 567
imp 483 6871
all 6872
* 6 374
s 6874
* 6875 1
* 2803 17
s 6877
= 6876 6878
imp 6879 89
all 6880
imp 6881 89
imp 622 6882
all 6883
imp 6884 89
all 6885
imp 6886 89
imp 6873 6887
imp 559 6888
spec 639 17 1474
spec 6889 5 6890
mp 677 6891 1474
mp 684 6892 1474
= 5 3056
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 3055 6898
imp 6899 89
imp 879 5075
imp 864 6901
all 6902
all 6903
imp 6904 89
imp 6900 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
s 6223
* 242 248
+ 6912 17
* 6911 6913
+ 248 6914
= 6915 250
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 247 6920
imp 6921 89
* 2971 112
s 6923
* 2970 379
+ 6925 127
* 6924 6926
+ 379 6927
= 6928 703
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 701 6933
imp 6934 89
imp 710 6935
imp 695 6936
all 6937
all 6938
imp 6939 89
imp 6922 6940
imp 6941 89
s 447
* 441 127
+ 6944 5
* 6943 6945
+ 127 6946
spec 6908 6947 1474
= 25 242
imp 6949 89
all 6950
imp 6951 89
imp 121 5802
spec 175 5 1474
spec 6953 441 6954
= 128 242
imp 6956 89
all 6957
imp 6958 89
= 25 127
imp 6960 89
all 6961
imp 6962 89
= 113 248
imp 6964 89
all 6965
imp 6966 89
imp 4838 121
imp 6967 6968
= 128 17
imp 6970 89
all 6971
imp 6972 89
imp 108 817
imp 6973 6974
all 6975
spec 125 5 1474
spec 6976 112 6977
spec 6969 441 6978
mp 6963 6979 1474
+ 2761 1
= 6981 242
imp 6982 89
all 6983
imp 6984 89
= 128 2761
imp 6986 89
all 6987
imp 6988 89
* 51 248
= 4834 6990
imp 6991 89
all 6992
imp 6993 89
+ 6990 1
= 6995 5
imp 6996 89
all 6997
imp 6998 89
imp 6999 4838
imp 6994 7000
= 4846 17
imp 7002 89
all 7003
imp 7004 89
imp 108 4850
imp 7005 7006
all 7007
spec 125 112 1474
spec 7008 2738 7009
spec 7001 441 7010
= 112 2738
imp 5900 4838
spec 110 112 1474
spec 7013 2738 7014
= 1 2761
spec 56 112 1474
refl 2738
law 7018
subst 7016 2738 112 7017 7019
mp 7012 7015 7020
mp 6989 7011 7021
= 128 127
imp 7023 89
all 7024
imp 7025 89
= 216 241
imp 7027 89
all 7028
imp 7029 89
= 216 743
imp 7031 89
all 7032
imp 7033 89
= 6995 750
imp 7035 89
all 7036
imp 7037 89
imp 4838 7038
imp 7034 7039
= 216 745
imp 7041 89
all 7042
imp 7043 89
+ 2776 1
= 7045 897
imp 7046 89
all 7047
imp 7048 89
imp 108 7049
imp 7044 7050
all 7051
= 7045 148
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 677 7057
all 7058
all 7059
spec 157 51 1474
spec 7060 168 7061
spec 7052 112 7062
spec 7040 112 7063
spec 220 17 1474
mp 7030 7064 7065
spec 92 112 1474
mp 7026 7066 7067
mp 6985 7022 7068
mp 6959 6980 7069
mp 6952 6955 7070
mp 247 1474 7071
* 1 6945
+ 7073 127
* 7074 442
+ 7075 5
= 6947 7076
spec 6917 7074 1474
s 654
* 7079 6913
+ 248 7080
* 1 6913
+ 7082 248
* 7083 243
+ 7084 17
= 7081 7085
s 6104
* 2888 374
+ 7088 5
* 7087 7089
+ 374 7090
* 1 7089
+ 7092 374
* 7093 2889
+ 7094 5
= 7091 7095
all 7096
s 6123
* 2970 17
+ 7099 5
* 7098 7100
+ 17 7101
* 1 7100
+ 7103 17
* 7104 2971
+ 7105 5
= 7102 7106
all 7107
all 7108
spec 652 441 1474
spec 7109 127 7110
spec 7097 5 7111
spec 7086 1 7112
mp 7077 7078 7113
intro 7114
mp 6919 7072 7115
intro 7116
mp 6922 1474 7117
= 6170 6927
imp 7119 89
all 7120
imp 7121 89
* 2844 1
= 7123 5
imp 7124 89
all 7125
imp 7126 89
= 3385 2850
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 2848 7132
imp 7133 89
imp 7127 7134
imp 2857 7135
+ 7088 112
* 6862 7137
* 743 259
s 7139
= 169 7140
imp 7141 89
all 7142
imp 7143 89
* 1 7140
+ 7145 17
= 276 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7144 7151
imp 7152 89
* 7140 1
= 7154 5
imp 7155 89
all 7156
imp 7157 89
+ 276 5
= 7159 7146
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7144 7164
imp 7165 89
imp 7158 7166
imp 7153 7167
all 7168
= 169 5231
imp 7170 89
all 7171
imp 7172 89
+ 5236 17
= 920 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
* 5231 1
= 7182 5
imp 7183 89
all 7184
imp 7185 89
+ 920 5
= 7187 7174
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7173 7192
imp 7193 89
imp 7186 7194
imp 7181 7195
all 7196
all 7197
= 927 250
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 247 7203
imp 7204 89
+ 927 5
= 7206 250
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 247 7211
imp 7212 89
imp 658 7213
imp 7205 7214
all 7215
all 7216
all 7217
spec 672 374 1474
spec 7218 248 7219
spec 7198 5 7220
spec 7169 1 7221
spec 7136 7138 7222
mp 710 7223 1474
= 6170 6924
imp 7225 89
all 7226
imp 7227 89
* 999 379
s 7229
* 7230 127
s 7231
= 7123 7232
imp 7233 89
all 7234
imp 7235 89
* 7232 5
= 7123 7237
imp 7238 89
all 7239
imp 7240 89
imp 7236 7241
= 7154 17
imp 7243 89
all 7244
imp 7245 89
= 7154 69
imp 7247 89
all 7248
imp 7249 89
imp 7246 7250
all 7251
spec 503 6859 1474
spec 7252 6862 7253
spec 7242 7137 7254
* 6 379
s 7256
* 7257 1
= 7258 7232
imp 7259 89
all 7260
imp 7261 89
imp 915 7262
spec 7263 5 1474
mp 695 7264 1474
mp 7228 7255 7265
mp 7122 7224 7266
intro 7267
intro 7268
gen 7269
gen 7270
mp 6939 7118 7271
intro 7272
mp 6942 6948 7273
intro 7274
mp 6910 1474 7275
intro 7276
gen 7277
mp 6870 6893 7278
intro 7279
dne 7280
intro 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 734 6853 7288
intro 7289
mp 247 1474 1474
intro 7291
intro 7292
mp 256 1474 7293
intro 7294
dne 7295
mp 247 1474 7296
mp 254 1474 1474
intro 7298
intro 7299
mp 256 1474 7300
intro 7301
dne 7302
+ 374 17
= 7304 3056
imp 7305 89
all 7306
imp 7307 89
= 6104 17
imp 7309 89
all 7310
+ 2976 127
= 3790 7312
imp 7313 89
all 7314
imp 7315 89
* 8 2889
+ 7317 112
= 7304 7318
spec 7314 8 1474
* 18 2971
+ 7321 127
= 5129 7322
* 5 2889
+ 7324 112
refl 374
law 7326
subst 2800 374 7325 1474 7327
* 17 2971
+ 7329 127
+ 7330 1
= 7331 7322
= 1 112
* 2971 5
= 1 7334
refl 6104
law 7336
subst 7335 6104 17 1474 7337
refl 17
law 7339
subst 7333 17 6104 7338 7340
+ 7330 7334
= 7342 1
* 127 248
* 1 7344
* 1 248
* 5 7344
* 5 248
+ 7348 112
+ 7347 7349
+ 5 7350
+ 7346 7351
+ 7345 7352
+ 1 7353
= 1 7322
= 7322 1
+ 7347 7348
+ 5 7357
+ 7346 7358
+ 7345 7359
+ 1 7360
+ 7361 112
* 248 374
* 5 7363
* 5 374
* 17 7363
* 17 374
+ 7366 7367
+ 17 7368
+ 7365 7369
+ 7364 7370
+ 5 7371
+ 7372 127
= 7373 1
+ 7360 112
+ 1 7375
+ 7371 127
+ 5 7377
= 7378 8
= 7377 1
+ 7359 112
+ 7345 7381
+ 7370 127
+ 7364 7383
+ 7364 1
= 7384 7385
= 7383 1
+ 7358 112
+ 7346 7388
+ 7369 127
+ 7365 7390
+ 7365 1
= 7391 7392
= 7390 1
+ 7357 112
+ 5 7395
+ 7368 127
+ 17 7397
= 7398 25
+ 7368 1
+ 7367 1
+ 7366 7401
= 7400 7402
* 374 379
* 112 7404
+ 7405 5
+ 7406 1
+ 7405 8
= 7407 7408
all 7409
spec 23 7347 1474
spec 7410 7348 7411
spec 7403 112 7412
refl 7396
law 7414
subst 7399 7395 7350 7413 7415
+ 7369 1
+ 17 7400
= 7417 7418
+ 112 8
= 159 7420
all 7421
spec 23 5 1474
spec 7422 7357 7423
spec 7419 112 7424
subst 7394 7396 7351 7416 7425
refl 7389
law 7427
subst 7393 7388 7351 7426 7428
+ 7370 1
+ 7365 7417
= 7430 7431
* 17 379
+ 7433 5
+ 7434 1
+ 7433 8
= 7435 7436
all 7437
spec 23 7346 1474
spec 7438 7358 7439
spec 7432 112 7440
subst 7387 7389 7352 7429 7441
refl 7382
law 7443
subst 7386 7381 7352 7442 7444
+ 7371 1
+ 7364 7430
= 7446 7447
* 17 7404
+ 7449 5
+ 7450 1
+ 7449 8
= 7451 7452
all 7453
spec 23 7345 1474
spec 7454 7359 7455
spec 7448 112 7456
subst 7380 7382 7353 7445 7457
refl 7376
law 7459
subst 7379 7375 7353 7458 7460
+ 7372 1
+ 5 7446
= 7462 7463
spec 23 1 1474
spec 22 7360 7465
spec 7464 112 7466
subst 7374 7376 7354 7461 7467
= 7322 6260
= 7321 1
+ 7344 248
+ 51 7471
* 13 7472
+ 5 17
+ 7363 374
+ 51 7475
* 7474 7476
= 7477 1
+ 7345 7346
+ 1 7479
+ 7480 7358
+ 7364 7365
+ 5 7482
+ 7483 7369
= 7484 1
+ 7479 7358
+ 1 7486
+ 7482 7369
+ 5 7488
= 7489 8
+ 7482 1
+ 7364 7392
= 7491 7492
spec 7454 7346 7455
spec 7493 7358 7494
refl 7487
law 7496
subst 7490 7486 7360 7495 7497
+ 7483 1
+ 5 7491
= 7499 7500
spec 22 7479 7465
spec 7501 7358 7502
subst 7485 7487 7361 7498 7503
* 1 7472
* 5 7472
+ 7505 7506
* 5 7476
* 17 7476
+ 7508 7509
= 7510 1
+ 7480 7506
+ 7483 7509
= 7513 7499
= 7509 1
* 5 51
* 5 7471
+ 7516 7517
* 17 51
* 17 7475
+ 7519 7520
= 7521 1
+ 5 7517
+ 17 7520
= 7524 25
+ 7363 1
* 17 7526
+ 7366 70
= 7527 7528
* 112 8
+ 148 492
= 7530 7531
all 7532
spec 74 5 1474
spec 7533 7344 7534
spec 7529 248 7535
refl 7523
law 7537
subst 7525 7517 7357 7536 7538
+ 1 7520
= 7521 7540
spec 53 5 1474
refl 7518
law 7543
subst 7541 7516 5 7542 7544
subst 7522 7523 7358 7539 7545
* 17 216
+ 7519 70
= 7547 7548
spec 7533 51 7534
spec 7549 7471 7550
subst 7515 7518 7358 7546 7551
refl 7512
law 7553
subst 7514 7506 7358 7552 7554
+ 1 7509
= 7510 7556
= 7508 1
* 1 7471
+ 52 7559
* 5 7475
+ 7516 7561
= 7562 1
+ 1 7559
+ 5 7561
= 7565 8
* 5 7526
+ 7364 59
= 7567 7568
spec 74 1 1474
spec 73 7344 7570
spec 7569 248 7571
refl 7564
law 7573
subst 7566 7559 7479 7572 7574
+ 1 7561
= 7562 7576
spec 53 1 1474
refl 7560
law 7579
subst 7577 52 1 7578 7580
subst 7563 7564 7480 7575 7581
* 5 216
+ 7516 59
= 7583 7584
spec 73 51 7570
spec 7585 7471 7586
subst 7558 7560 7480 7582 7587
refl 7507
law 7589
subst 7557 7505 7480 7588 7590
subst 7511 7512 7481 7555 7591
* 7474 1
+ 59 70
= 7593 7594
spec 80 1 1474
spec 79 5 7596
spec 7595 7472 7597
subst 7478 7507 7481 7592 7598
subst 7478 7481 7361 7504 7599
* 13 2889
* 7474 2971
= 7602 7593
= 2971 1
+ 7471 51
+ 7475 51
= 7606 1
+ 51 248
+ 7344 7608
+ 7363 216
+ 51 7526
= 7610 7611
+ 7404 8
+ 7404 1
+ 5 7614
= 7613 7615
all 7616
spec 34 7344 1474
spec 7617 51 7618
spec 7612 248 7619
+ 248 51
+ 7344 7621
+ 374 51
+ 7363 7623
= 7624 7526
+ 1 374
= 4846 7626
spec 15 248 1474
spec 7627 51 7628
refl 7622
law 7630
subst 7625 7621 7608 7629 7631
+ 7475 1
+ 7363 4846
= 7633 7634
+ 7404 5
+ 7636 1
= 7637 7613
all 7638
spec 23 7344 1474
spec 7639 248 7640
spec 7635 51 7641
subst 7607 7622 7609 7632 7642
subst 7607 7609 7472 7620 7643
s 7471
= 1 7606
+ 7471 0
s 7647
+ 7475 0
s 7649
= 7650 193
add0 7471
law 7652
refl 7648
law 7654
subst 7651 7647 7471 7653 7655
addS 7471 0
law 7657
subst 7607 7648 7645 7656 7658
refl 7605
law 7660
subst 7646 7605 7645 7659 7661
= 2971 193
= 2970 1
+ 51 127
* 7665 248
* 7608 374
= 7667 1
+ 248 7344
spec 7627 7344 7628
+ 6990 7344
* 51 374
+ 7672 7363
+ 1 7363
= 7673 7674
spec 56 248 1474
refl 7671
law 7677
subst 7675 6990 248 7676 7678
* 7608 1
* 248 1
+ 55 7681
= 7680 7682
+ 51 5
* 7684 1
+ 55 59
= 7685 7686
all 7687
spec 80 51 1474
spec 7688 127 7689
spec 7683 248 7690
subst 7668 7671 7669 7679 7691
subst 7668 7669 7471 7670 7692
* 1 374
= 2970 7694
= 745 1
+ 127 51
= 4834 6264
spec 15 127 1474
spec 7698 51 7699
= 1 7621
= 7621 1
+ 127 0
s 7703
+ 248 0
s 7705
= 7706 193
add0 127
law 7708
refl 7704
law 7710
subst 7707 7703 127 7709 7711
addS 127 0
law 7713
subst 7702 7704 743 7712 7714
refl 7697
law 7716
subst 7701 7697 743 7715 7717
subst 7696 7697 7665 7700 7718
refl 2888
law 7720
subst 7695 743 7665 7719 7721
subst 7664 7666 7471 7693 7722
refl 2889
law 7724
subst 7663 2888 7471 7723 7725
subst 7604 7645 7605 7662 7726
subst 7604 7605 7472 7644 7727
refl 7601
law 7729
subst 7603 2889 7472 7728 7730
= 7321 2976
spec 6835 1 6836
refl 7317
law 7734
subst 7732 8 13 7733 7735
subst 7470 7601 7473 7731 7736
subst 7470 7473 7361 7600 7737
refl 7318
law 7739
subst 7469 7317 7361 7738 7740
subst 7356 7362 7354 7468 7741
subst 7355 7318 7354 7742 7740
+ 7351 7480
+ 7367 127
+ 7366 7745
+ 17 7746
+ 7747 7483
= 7748 1
+ 7346 7350
+ 7345 7750
+ 1 7751
+ 5 7752
+ 7365 7746
+ 7364 7754
+ 5 7755
+ 17 7756
= 7757 1
+ 5 7751
+ 1 7759
+ 17 7755
+ 5 7761
= 7762 8
= 7761 1
+ 5 7750
+ 7345 7765
+ 17 7754
+ 7364 7767
= 7768 7385
+ 17 7392
+ 7365 25
= 7770 7771
+ 5 113
= 7420 7773
all 7774
spec 34 5 1474
spec 7775 7346 7776
spec 7772 7350 7777
refl 7766
law 7779
subst 7769 7765 7352 7778 7780
+ 17 7385
+ 7364 25
= 7782 7783
spec 7775 7345 7776
spec 7784 7750 7785
subst 7764 7766 7353 7781 7786
refl 7760
law 7788
subst 7763 7759 7353 7787 7789
spec 7775 1 7776
spec 32 7751 7791
subst 7758 7760 7354 7790 7792
+ 7350 7480
+ 5 7794
+ 7746 7483
+ 17 7796
= 7797 25
= 7796 1
+ 7346 7349
+ 7345 7800
+ 1 7801
+ 7347 7802
+ 7365 7745
+ 7364 7804
+ 5 7805
+ 7366 7806
= 7807 1
+ 7347 7801
+ 1 7809
+ 7366 7805
+ 5 7811
= 7812 8
= 7811 1
+ 7347 7800
+ 7345 7815
+ 7366 7804
+ 7364 7817
= 7818 7385
+ 7366 7392
+ 7366 1
+ 7365 7821
= 7820 7822
+ 7405 1
+ 5 7824
= 7408 7825
all 7826
spec 34 7347 1474
spec 7827 7346 7828
spec 7823 7349 7829
refl 7816
law 7831
subst 7819 7815 7750 7830 7832
+ 7366 7385
+ 7364 7821
= 7834 7835
spec 7827 7345 7828
spec 7836 7800 7837
subst 7814 7816 7751 7833 7838
refl 7810
law 7840
subst 7813 7809 7751 7839 7841
+ 7366 8
+ 5 7821
= 7843 7844
spec 7827 1 7828
spec 7845 7801 7846
subst 7808 7810 7752 7842 7847
+ 7349 7480
+ 7347 7849
+ 7745 7483
+ 7366 7851
= 7852 7821
= 7851 1
+ 7346 112
+ 7345 7855
+ 1 7856
+ 7348 7857
+ 7365 127
+ 7364 7859
+ 5 7860
+ 7367 7861
= 7862 1
+ 7348 7856
+ 1 7864
+ 7367 7860
+ 5 7866
= 7867 8
= 7866 1
+ 7348 7855
+ 7345 7870
+ 7367 7859
+ 7364 7872
= 7873 7385
+ 7367 7392
+ 7365 7401
= 7875 7876
* 112 379
+ 7878 8
+ 7878 1
+ 5 7880
= 7879 7881
all 7882
spec 34 7348 1474
spec 7883 7346 7884
spec 7877 112 7885
refl 7871
law 7887
subst 7874 7870 7800 7886 7888
+ 7367 7385
+ 7364 7401
= 7890 7891
spec 7883 7345 7884
spec 7892 7855 7893
subst 7869 7871 7801 7889 7894
refl 7865
law 7896
subst 7868 7864 7801 7895 7897
+ 7367 8
+ 5 7401
= 7899 7900
spec 7883 1 7884
spec 7901 7856 7902
subst 7863 7865 7802 7898 7903
+ 112 7480
+ 7348 7905
+ 127 7483
+ 7367 7907
= 7908 7401
= 7907 1
+ 112 7479
+ 1 7911
+ 127 7482
+ 5 7913
= 7914 8
= 7913 1
+ 112 7346
+ 7345 7917
+ 127 7365
+ 7364 7919
= 7920 7385
= 128 6260
spec 15 112 1474
spec 7922 7346 7923
refl 7918
law 7925
subst 7921 7917 7855 7924 7926
+ 127 7385
+ 7364 128
= 7928 7929
+ 248 8
+ 5 4834
= 7931 7932
all 7933
spec 34 112 1474
spec 7934 7345 7935
spec 7930 7346 7936
subst 7916 7918 7856 7927 7937
refl 7912
law 7939
subst 7915 7911 7856 7938 7940
+ 127 8
+ 5 128
= 7942 7943
spec 7934 1 7935
spec 7944 7479 7945
subst 7910 7912 7857 7941 7946
refl 7906
law 7948
subst 7909 7905 7857 7947 7949
+ 7745 1
+ 7367 128
= 7951 7952
+ 7878 5
+ 7954 1
= 7955 7879
all 7956
spec 23 7348 1474
spec 7957 112 7958
spec 7953 7480 7959
subst 7854 7906 7858 7950 7960
subst 7854 7858 7802 7904 7961
refl 7850
law 7963
subst 7853 7849 7802 7962 7964
+ 7746 1
+ 7366 7951
= 7966 7967
spec 7410 7349 7411
spec 7968 7480 7969
subst 7799 7850 7803 7965 7970
subst 7799 7803 7752 7848 7971
refl 7795
law 7973
subst 7798 7794 7752 7972 7974
+ 7747 1
+ 17 7966
= 7976 7977
spec 7422 7350 7423
spec 7978 7480 7979
subst 7749 7795 7753 7975 7980
subst 7749 7753 7354 7793 7981
+ 7351 6104
+ 7747 7334
= 7984 7976
= 7334 1
* 7472 1
* 7476 5
= 7988 1
* 7471 1
+ 55 7990
* 7475 5
+ 222 7992
= 7993 1
+ 1 7990
+ 5 7992
= 7996 8
= 7992 1
* 7344 1
+ 7999 7681
* 7363 5
* 374 5
+ 8001 8002
= 8003 1
+ 7345 7681
+ 7364 8002
= 8006 7385
* 374 1
= 8008 7694
spec 66 248 1474
spec 8009 1 8010
refl 8005
law 8012
subst 8007 7681 7346 8011 8013
+ 1 8002
= 8003 8015
= 8001 1
* 127 7346
* 248 7365
= 8019 1
* 1 127
* 8021 248
* 7348 1
* 5 7681
= 8023 8024
spec 86 1 1474
spec 85 127 8026
spec 8025 248 8027
* 127 1
* 8029 248
* 248 5
* 8031 374
= 8032 7694
= 7681 7346
spec 66 127 1474
spec 8034 1 8035
refl 8030
law 8037
subst 8033 8029 8021 8036 8038
= 1 8032
* 8031 1
* 248 59
= 8041 8042
* 8002 1
* 374 59
= 8044 8045
all 8046
spec 86 127 1474
spec 8047 1 8048
spec 8043 248 8049
subst 8040 8030 8018 8050 8038
subst 8020 8030 8022 8039 8051
subst 8020 8022 7345 8028 8052
* 127 7681
* 248 8002
= 8055 7681
refl 8054
law 8057
subst 8056 7681 7346 8011 8058
* 7363 1
* 248 8008
= 8060 8061
spec 8047 248 8048
spec 8062 1 8063
subst 8017 8054 8018 8059 8064
subst 8017 8018 7345 8053 8065
refl 8000
law 8067
subst 8016 7999 7345 8066 8068
subst 8004 8005 7479 8014 8069
* 7475 1
+ 8060 8008
= 8071 8072
* 7636 1
* 7404 1
+ 8075 59
= 8074 8076
all 8077
spec 80 7344 1474
spec 8078 248 8079
spec 8073 1 8080
subst 7998 8000 7479 8070 8081
refl 7995
law 8083
subst 7997 7990 7479 8082 8084
+ 1 7992
= 7993 8086
spec 56 1 1474
refl 7991
law 8089
subst 8087 55 1 8088 8090
subst 7994 7995 7480 8085 8091
* 7476 1
+ 55 8071
= 8093 8094
spec 7688 7471 7689
spec 8095 1 8096
subst 7989 7991 7480 8092 8097
= 7334 64
subst 8099 2889 7472 7728 7337
subst 7986 7987 7480 8098 8100
refl 7983
law 8102
subst 7985 6104 7480 8101 8103
+ 1 7334
= 7342 8105
= 7330 1
= 7330 6260
= 7329 1
= 7329 70
refl 7324
law 8111
subst 8110 2889 7472 7728 8112
subst 8109 7506 7358 7552 8113
refl 7325
law 8115
subst 8108 7324 7358 8114 8116
subst 8107 7388 7351 7426 8117
+ 7325 6104
refl 8119
law 8120
subst 8106 7325 7351 8118 8121
subst 7343 7983 7744 8104 8122
subst 7343 7744 7354 7982 8123
subst 7343 7354 7318 7743 8124
subst 7332 6104 17 7341 8125
subst 7323 7325 374 7328 8126
mp 7319 7320 8127
intro 8128
mp 7316 1474 8129
intro 8130
gen 8131
mp 7311 1474 8132
intro 8133
dne 8134
mp 7308 1474 8135
intro 8136
gen 8137
mp 253 7303 8138
intro 8139
dne 8140
mp 663 7297 8141
intro 8142
intro 8143
intro 8144
gen 8145
gen 8146
gen 8147
gen 8148
gen 8149
mp 673 7290 8150
intro 8151
* 127 112
+ 8153 17
* 847 8154
+ 112 8155
= 8156 1
* 5 112
* 1 8158
* 17 112
* 1 8160
* 112 112
* 17 8162
* 1 8163
+ 17 8160
+ 5 8165
+ 8164 8166
+ 8161 8167
+ 8159 8168
+ 64 8169
* 5 8154
+ 8171 112
* 8172 743
+ 8173 17
= 1 8174
= 8174 1
+ 8164 8165
+ 8161 8177
+ 8159 8178
+ 64 8179
+ 8180 5
* 5 17
* 17 127
* 5 8183
* 112 127
* 5 8185
* 127 127
* 112 8187
* 5 8188
+ 112 8185
+ 8189 8190
+ 8186 8191
+ 8184 8192
+ 8182 8193
+ 8194 17
= 8195 1
+ 8179 5
+ 64 8197
+ 8193 17
+ 8182 8199
+ 8182 1
= 8200 8201
= 8199 1
+ 8178 5
+ 8159 8204
+ 8192 17
+ 8184 8206
+ 8184 1
= 8207 8208
= 8206 1
+ 8177 5
+ 8161 8211
+ 8191 17
+ 8186 8213
+ 8186 1
= 8214 8215
= 8213 1
+ 8165 5
+ 8164 8218
+ 8190 17
+ 8189 8220
+ 8189 1
= 8221 8222
= 8220 1
+ 5 8160
+ 17 8225
+ 112 25
+ 17 113
= 8227 8228
all 7944
spec 34 17 1474
spec 8230 5 8231
spec 8229 8160 8232
+ 8160 5
+ 17 8234
+ 8185 17
+ 112 8236
= 8237 113
+ 8185 1
+ 1 8185
= 8239 8240
spec 15 8160 1474
spec 8241 5 8242
refl 8235
law 8244
subst 8238 8234 8225 8243 8245
+ 8190 1
+ 112 8239
= 8247 8248
+ 4939 1
= 8250 7942
all 8251
spec 23 17 1474
spec 8252 8160 8253
spec 8249 5 8254
subst 8224 8235 8226 8246 8255
subst 8224 8226 8166 8233 8256
refl 8219
law 8258
subst 8223 8218 8166 8257 8259
+ 8191 1
+ 8189 8247
= 8261 8262
* 248 248
* 127 8264
* 17 8265
+ 8266 5
+ 8267 1
+ 8266 8
= 8268 8269
all 8270
spec 23 8164 1474
spec 8271 8165 8272
spec 8263 5 8273
subst 8217 8219 8167 8260 8274
refl 8212
law 8276
subst 8216 8211 8167 8275 8277
+ 8192 1
+ 8186 8261
= 8279 8280
* 17 7344
+ 8282 5
+ 8283 1
+ 8282 8
= 8284 8285
all 8286
spec 23 8161 1474
spec 8287 8177 8288
spec 8281 5 8289
subst 8210 8212 8168 8278 8290
refl 8205
law 8292
subst 8209 8204 8168 8291 8293
+ 8193 1
+ 8184 8279
= 8295 8296
* 112 248
* 17 8298
+ 8299 5
+ 8300 1
+ 8299 8
= 8301 8302
all 8303
spec 23 8159 1474
spec 8304 8178 8305
spec 8297 5 8306
subst 8203 8205 8169 8294 8307
refl 8198
law 8309
subst 8202 8197 8169 8308 8310
+ 8194 1
+ 8182 8295
= 8312 8313
+ 8234 1
+ 8160 8
= 8315 8316
all 8317
spec 23 64 1474
spec 8318 8179 8319
spec 8314 5 8320
subst 8196 8198 8170 8311 8321
= 8174 42
= 8173 1
+ 8161 17
+ 64 8325
+ 51 112
* 8326 8327
+ 8186 112
+ 8182 8329
* 8330 7665
= 8331 1
+ 64 8159
+ 8333 8178
+ 8182 8184
+ 8335 1
+ 8182 8208
= 8336 8337
spec 8318 8159 8319
spec 8338 8178 8339
* 64 8327
* 8325 8327
+ 8341 8342
* 8182 7665
* 8329 7665
+ 8344 8345
= 8346 1
+ 8333 8342
+ 8335 8345
= 8349 8336
= 8345 1
+ 8161 8164
+ 8352 8165
+ 8186 8189
+ 8354 1
+ 8186 8222
= 8355 8356
spec 8287 8164 8288
spec 8357 8165 8358
* 8161 8327
* 17 8327
+ 8360 8361
* 8186 7665
* 112 7665
+ 8363 8364
= 8365 1
+ 8352 8361
+ 8354 8364
= 8368 8355
= 8364 1
+ 7519 8160
* 112 51
+ 8372 8185
= 8373 8240
spec 53 17 1474
refl 8371
law 8376
subst 8374 7519 17 8375 8377
* 112 216
+ 8372 492
= 8379 8380
* 127 8
* 127 5
+ 8383 8029
= 8382 8384
all 8385
spec 74 17 1474
spec 8386 51 8387
spec 8381 112 8388
subst 8370 8371 8165 8378 8389
refl 8367
law 8391
subst 8369 8361 8165 8390 8392
+ 1 8364
= 8365 8394
= 8363 1
* 8161 51
* 8161 112
+ 8397 8398
* 8186 51
* 8186 127
+ 8400 8401
= 8402 1
+ 8161 8398
+ 8186 8401
= 8405 8215
= 8401 1
* 8160 112
* 1 8408
* 8185 127
* 5 8410
= 8411 59
* 8185 1
* 112 8029
= 8413 8414
* 8383 1
* 127 59
= 8416 8417
all 8418
spec 86 17 1474
spec 8419 112 8420
spec 8415 112 8421
refl 8409
law 8423
subst 8412 8408 8163 8422 8424
* 8186 1
* 5 8413
= 8426 8427
spec 85 8160 8026
spec 8428 112 8429
subst 8407 8409 8164 8425 8430
refl 8404
law 8432
subst 8406 8398 8164 8431 8433
+ 1 8401
= 8402 8435
spec 53 8161 1474
refl 8399
law 8438
subst 8436 8397 8161 8437 8439
subst 8403 8404 8352 8434 8440
* 8186 216
+ 8400 8426
= 8442 8443
* 8282 8
* 8282 5
* 8282 1
+ 8446 8447
= 8445 8448
all 8449
spec 74 8161 1474
spec 8450 51 8451
spec 8444 112 8452
subst 8396 8399 8352 8441 8453
refl 8362
law 8455
subst 8395 8360 8352 8454 8456
subst 8366 8367 8353 8393 8457
* 8329 1
+ 8426 492
= 8459 8460
* 8283 1
+ 8447 59
= 8462 8463
all 8464
spec 80 8161 1474
spec 8465 17 8466
spec 8461 8327 8467
subst 8351 8362 8353 8458 8468
subst 8351 8353 8178 8359 8469
refl 8348
law 8471
subst 8350 8342 8178 8470 8472
+ 1 8345
= 8346 8474
= 8344 1
* 64 51
* 64 112
+ 8477 8478
* 8182 51
* 8182 127
+ 8480 8481
= 8482 1
+ 64 8478
+ 8182 8481
= 8485 8201
* 8182 1
* 5 70
= 8487 8488
spec 85 5 8026
spec 8489 112 8490
refl 8484
law 8492
subst 8486 8478 8159 8491 8493
+ 1 8481
= 8482 8495
spec 53 64 1474
refl 8479
law 8498
subst 8496 8477 64 8497 8499
subst 8483 8484 8333 8494 8500
* 8182 216
+ 8480 8487
= 8502 8503
* 8160 8
* 8160 5
* 8160 1
+ 8506 8507
= 8505 8508
all 8509
spec 74 64 1474
spec 8510 51 8511
spec 8504 112 8512
subst 8476 8479 8333 8501 8513
refl 8343
law 8515
subst 8475 8341 8333 8514 8516
subst 8347 8348 8334 8473 8517
* 8330 1
+ 8487 8459
= 8519 8520
* 8234 1
+ 8507 59
= 8522 8523
all 8524
spec 80 64 1474
spec 8525 8325 8526
spec 8521 8327 8527
subst 8332 8343 8334 8518 8528
subst 8332 8334 8180 8340 8529
* 8326 241
* 8330 743
= 8532 8519
= 743 1
+ 112 51
spec 7922 51 7923
= 1 7697
= 7697 1
+ 112 0
s 8539
= 7704 193
add0 112
law 8542
refl 8540
law 8544
subst 8541 8539 112 8543 8545
addS 112 0
law 8547
subst 8538 8540 241 8546 8548
refl 8535
law 8550
subst 8537 8535 241 8549 8551
subst 8534 8535 8327 8536 8552
refl 8531
law 8554
subst 8533 241 8327 8553 8555
* 1 743
= 8173 8557
= 8172 1
+ 64 8161
+ 8560 17
+ 8182 8186
+ 8562 1
+ 8182 8215
= 8563 8564
spec 8318 8161 8319
spec 8565 17 8566
= 8172 5129
= 8171 1
* 1 8225
* 5 25
+ 8182 59
= 8571 8572
spec 73 5 7570
spec 8573 8160 8574
= 8171 59
= 8154 1
= 8154 42
= 8029 8021
spec 66 112 1474
spec 8579 17 8580
refl 642
law 8582
subst 8578 548 8160 8581 8583
subst 8577 8234 8225 8243 8584
refl 645
law 8586
subst 8576 642 8225 8585 8587
subst 8569 8570 8560 8575 8588
refl 646
law 8590
subst 8568 645 8560 8589 8591
subst 8559 8561 8326 8567 8592
refl 647
law 8594
subst 8558 646 8326 8593 8595
subst 8324 8531 8328 8556 8596
subst 8324 8328 8180 8530 8597
refl 648
law 8599
subst 8323 647 8180 8598 8600
subst 8176 8181 8170 8322 8601
subst 8175 648 8170 8602 8600
+ 8164 8225
+ 8161 8604
+ 8159 8605
+ 64 8606
+ 17 8607
+ 17 8185
+ 8189 8609
+ 8186 8610
+ 8184 8611
+ 8182 8612
+ 112 8613
= 8614 1
+ 17 8606
+ 64 8616
+ 112 8612
+ 8182 8618
= 8619 8201
= 8618 1
+ 17 8605
+ 8159 8622
+ 112 8611
+ 8184 8624
= 8625 8208
= 8624 1
+ 17 8604
+ 8161 8628
+ 112 8610
+ 8186 8630
= 8631 8215
= 8630 1
+ 8164 8226
+ 112 8609
+ 8189 8635
= 8636 8222
refl 8634
law 8638
subst 8637 8226 8166 8233 8639
+ 112 8222
+ 8189 113
= 8641 8642
spec 8230 8164 8231
spec 8643 8225 8644
subst 8633 8634 8167 8640 8645
refl 8629
law 8647
subst 8632 8628 8167 8646 8648
+ 112 8215
+ 8186 113
= 8650 8651
spec 8230 8161 8231
spec 8652 8604 8653
subst 8627 8629 8168 8649 8654
refl 8623
law 8656
subst 8626 8622 8168 8655 8657
+ 112 8208
+ 8184 113
= 8659 8660
spec 8230 8159 8231
spec 8661 8605 8662
subst 8621 8623 8169 8658 8663
refl 8617
law 8665
subst 8620 8616 8169 8664 8666
+ 112 8201
+ 8182 113
= 8668 8669
spec 8230 64 8231
spec 8670 8606 8671
subst 8615 8617 8170 8667 8672
= 8156 113
= 8155 1
* 1 112
+ 1 8676
+ 51 8677
* 8678 8225
* 5 127
+ 5 8680
+ 51 8681
* 8682 8609
= 8683 1
+ 8159 8352
+ 64 8685
+ 8225 8686
+ 8184 8354
+ 8182 8688
+ 8609 8689
= 8690 1
+ 8164 8160
+ 8161 8692
+ 8159 8693
+ 64 8694
+ 5 8695
+ 8189 8185
+ 8186 8697
+ 8184 8698
+ 8182 8699
+ 17 8700
= 8701 1
+ 5 8694
+ 64 8703
+ 17 8699
+ 8182 8705
= 8706 8201
= 8705 1
+ 5 8693
+ 8159 8709
+ 17 8698
+ 8184 8711
= 8712 8208
= 8711 1
+ 5 8692
+ 8161 8715
+ 17 8697
+ 8186 8717
= 8718 8215
+ 17 8222
+ 8189 25
= 8720 8721
spec 7775 8164 7776
spec 8722 8160 8723
refl 8716
law 8725
subst 8719 8715 8604 8724 8726
+ 17 8215
+ 8186 25
= 8728 8729
spec 7775 8161 7776
spec 8730 8692 8731
subst 8714 8716 8605 8727 8732
refl 8710
law 8734
subst 8713 8709 8605 8733 8735
+ 17 8208
+ 8184 25
= 8737 8738
spec 7775 8159 7776
spec 8739 8693 8740
subst 8708 8710 8606 8736 8741
refl 8704
law 8743
subst 8707 8703 8606 8742 8744
+ 17 8201
+ 8182 25
= 8746 8747
spec 7775 64 7776
spec 8748 8694 8749
subst 8702 8704 8607 8745 8750
+ 8160 8686
+ 5 8752
+ 8185 8689
+ 17 8754
= 8755 25
= 8754 1
+ 8160 8685
+ 64 8758
+ 8185 8688
+ 8182 8760
= 8761 8201
= 8760 1
+ 8160 8352
+ 8159 8764
+ 8185 8354
+ 8184 8766
= 8767 8208
= 8766 1
+ 8160 8164
+ 8161 8770
+ 8185 8189
+ 8186 8772
= 8773 8215
spec 8241 8164 8242
refl 8771
law 8776
subst 8774 8770 8692 8775 8777
+ 8185 8215
+ 8186 8239
= 8779 8780
+ 7344 8
+ 7344 1
+ 5 8783
= 8782 8784
all 8785
spec 34 8160 1474
spec 8786 8161 8787
spec 8781 8164 8788
subst 8769 8771 8693 8778 8789
refl 8765
law 8791
subst 8768 8764 8693 8790 8792
+ 8185 8208
+ 8184 8239
= 8794 8795
spec 8786 8159 8787
spec 8796 8352 8797
subst 8763 8765 8694 8793 8798
refl 8759
law 8800
subst 8762 8758 8694 8799 8801
+ 8185 8201
+ 8182 8239
= 8803 8804
spec 8786 64 8787
spec 8805 8685 8806
subst 8757 8759 8695 8802 8807
refl 8753
law 8809
subst 8756 8752 8695 8808 8810
+ 8609 1
+ 17 8239
= 8812 8813
spec 7422 8160 7423
spec 8814 8686 8815
subst 8691 8753 8696 8811 8816
subst 8691 8696 8607 8751 8817
* 51 8225
* 8677 8225
+ 8819 8820
* 51 8609
* 8681 8609
+ 8822 8823
= 8824 1
+ 8225 8820
+ 8609 8823
= 8827 8812
= 8823 1
+ 8159 8164
+ 8560 8830
+ 8184 8189
+ 8562 8832
= 8833 1
+ 8161 8830
+ 64 8835
+ 8186 8832
+ 8182 8837
= 8838 8201
+ 8186 8208
+ 8184 8215
= 8840 8841
+ 8282 1
+ 5 8843
= 8285 8844
all 8845
spec 34 8161 1474
spec 8846 8159 8847
spec 8842 8164 8848
refl 8836
law 8850
subst 8839 8835 8685 8849 8851
spec 8565 8830 8566
subst 8834 8836 8686 8852 8853
* 8676 8225
+ 8570 8855
* 5 8609
* 8680 8609
+ 8857 8858
= 8859 1
+ 8560 8855
+ 8562 8858
= 8862 8563
= 8858 1
* 8676 5
* 8676 8160
+ 8865 8866
* 8680 17
* 8680 8185
+ 8868 8869
= 8870 1
+ 8159 8866
+ 8184 8869
= 8873 8208
= 8869 1
* 112 8160
* 1 8876
* 127 8185
* 5 8878
= 8879 59
= 8878 1
* 548 112
* 8153 127
= 8883 8021
refl 8882
law 8885
subst 8884 548 8160 8581 8886
= 1 8883
* 8153 1
* 127 492
= 8889 8890
all 8043
spec 86 112 1474
spec 8892 17 8893
spec 8891 112 8894
subst 8888 8882 8876 8895 8886
subst 8881 8882 8408 8887 8896
subst 8881 8408 8163 8422 8897
refl 8877
law 8899
subst 8880 8876 8163 8898 8900
* 8680 1
* 5 8029
= 8902 8903
spec 85 112 8026
spec 8904 8160 8905
subst 8875 8877 8164 8901 8906
refl 8872
law 8908
subst 8874 8866 8164 8907 8909
+ 1 8869
= 8870 8911
= 8868 1
* 1 148
* 5 146
= 8915 59
spec 8579 5 8580
refl 8914
law 8918
subst 8916 148 8158 8917 8919
spec 8904 5 8905
subst 8913 8914 8159 8920 8921
refl 8867
law 8923
subst 8912 8865 8159 8922 8924
subst 8871 8872 8830 8910 8925
* 8680 25
+ 8868 8902
= 8927 8928
* 17 248
* 8930 8
* 8930 5
* 8930 1
+ 8932 8933
= 8931 8934
all 8935
spec 74 8676 1474
spec 8936 5 8937
spec 8929 8160 8938
subst 8864 8867 8830 8926 8939
refl 8861
law 8941
subst 8863 8855 8830 8940 8942
+ 1 8858
= 8859 8944
refl 8856
law 8946
subst 8945 8570 8560 8575 8947
subst 8860 8861 8831 8943 8948
* 8681 1
+ 59 8902
= 8950 8951
spec 79 8676 7596
spec 8952 8225 8953
subst 8829 8856 8831 8949 8954
subst 8829 8831 8686 8854 8955
refl 8826
law 8957
subst 8828 8820 8686 8956 8958
+ 1 8823
= 8824 8960
= 8822 1
* 51 8160
+ 222 8963
* 51 8185
+ 2776 8965
= 8966 1
+ 5 8963
+ 17 8965
= 8969 25
spec 56 8160 1474
refl 8968
law 8972
subst 8970 8963 8160 8971 8973
+ 1 8965
= 8966 8975
spec 56 5 1474
refl 8964
law 8978
subst 8976 222 5 8977 8979
subst 8967 8968 8225 8974 8980
* 51 25
+ 2776 55
= 8982 8983
* 51 8
+ 222 55
= 8985 8986
all 8987
spec 74 51 1474
spec 8988 5 8989
spec 8984 8160 8990
subst 8962 8964 8225 8981 8991
refl 8821
law 8993
subst 8961 8819 8225 8992 8994
subst 8825 8826 8687 8959 8995
* 8682 1
+ 55 8950
= 8997 8998
spec 7688 8677 7689
spec 8999 8225 9000
subst 8684 8821 8687 8996 9001
subst 8684 8687 8607 8818 9002
* 8678 642
* 8682 8154
= 9005 8997
refl 9004
law 9007
subst 9006 642 8225 8585 9008
* 1 8154
= 8155 9010
= 847 1
+ 8677 51
+ 8681 51
= 9014 1
+ 51 8676
+ 1 9016
+ 5 216
+ 51 8
= 9018 9019
spec 34 1 1474
spec 33 51 9021
spec 9020 8676 9022
+ 8676 51
+ 1 9024
+ 8680 51
+ 5 9026
= 9027 8
+ 8680 1
+ 1 8680
= 9029 9030
spec 15 8676 1474
spec 9031 51 9032
refl 9025
law 9034
subst 9028 9024 9016 9033 9035
+ 8681 1
+ 5 9029
= 9037 9038
spec 22 8676 7465
spec 9039 51 9040
subst 9015 9025 9017 9036 9041
subst 9015 9017 8678 9023 9042
s 8677
= 1 9014
+ 8677 0
s 9046
+ 8681 0
s 9048
= 9049 193
add0 8677
law 9051
refl 9047
law 9053
subst 9050 9046 8677 9052 9054
addS 8677 0
law 9056
subst 9015 9047 9044 9055 9057
refl 9013
law 9059
subst 9045 9013 9044 9058 9060
= 847 193
= 750 1
* 8327 1
* 7665 5
= 9065 1
+ 55 492
+ 222 8383
= 9068 1
+ 1 492
+ 5 8383
= 9071 8
spec 8579 1 8580
refl 9070
law 9074
subst 9072 492 8676 9073 9075
+ 1 8383
= 9068 9077
refl 9067
law 9079
subst 9078 55 1 8088 9080
subst 9069 9070 8677 9076 9081
* 7665 1
+ 55 8029
= 9083 9084
spec 7688 112 7689
spec 9085 1 9086
subst 9066 9067 8677 9082 9087
= 750 64
refl 427
law 9090
subst 9089 241 8327 8553 9091
subst 9063 9064 8677 9088 9092
refl 641
law 9094
subst 9062 427 8677 9093 9095
subst 9012 9044 9013 9061 9096
subst 9012 9013 8678 9043 9097
refl 643
law 9099
subst 9011 641 8678 9098 9100
subst 8675 9004 8679 9009 9101
subst 8675 8679 8607 9003 9102
refl 644
law 9104
subst 8674 643 8607 9103 9105
subst 8157 8608 8170 8673 9106
subst 8157 8170 648 8603 9107
gen 9108
gen 9109
gen 9110
gen 9111
mp 653 8152 9112
intro 9113
imp 622 6866
all 9115
imp 9116 89
all 9117
imp 9118 89
imp 204 9119
all 9120
spec 9120 1 1474
spec 92 1 1474
mp 92 9122 9123
intro 9124
imp 426 6866
all 9126
imp 9127 89
all 9128
imp 9129 89
imp 578 9130
imp 9120 9131
all 9132
imp 240 631
all 9134
imp 9135 89
all 9136
imp 9137 89
imp 97 9138
ind 9120
* 6 112
s 9141
* 9142 1
* 442 0
s 9144
= 9143 9145
imp 9146 89
all 9147
imp 9148 89
imp 240 9149
all 9150
spec 9136 0 1474
spec 181 1 1474
imp 97 186
imp 5381 9154
= 258 17
imp 9156 89
all 9157
imp 9158 89
imp 108 5414
imp 9159 9160
all 9161
spec 125 193 1474
spec 9162 0 9163
spec 9155 1 9164
mp 240 9165 1474
spec 97 1 1474
mp 97 9166 9167
mp 180 9153 9168
intro 9169
dne 9170
intro 9171
gen 9172
mp 9151 9152 9173
intro 9174
intro 9175
mp 9139 9140 9176
spec 6067 5 6068
mp 102 9178 6070
mp 578 9179 1474
mp 204 1474 9180
= 7 743
imp 9182 89
all 9183
imp 9184 89
* 2971 17
s 9186
= 6876 9187
imp 9188 89
all 9189
imp 9190 89
imp 9185 9191
all 9192
imp 9193 89
all 9194
imp 9195 89
* 583 5
= 9197 7087
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
= 169 112
imp 9204 89
all 9205
imp 9206 89
= 113 112
imp 9208 89
all 9209
imp 9210 89
* 697 5
= 9212 7098
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 6857 9219
imp 7026 9220
imp 5516 9221
imp 5509 9222
imp 5013 5558
imp 483 9224
all 9225
* 866 5
s 7123
= 9227 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 578 9235
imp 5639 9236
imp 9226 9237
imp 5554 9238
all 9239
= 216 379
imp 9241 89
all 9242
imp 9243 89
= 59 259
imp 9245 89
all 9246
imp 9247 89
imp 563 9248
imp 483 9249
all 9250
* 3131 5
* 5712 1
s 9253
= 9252 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 578 9261
imp 574 9262
imp 9251 9263
imp 9244 9264
all 9265
all 9266
spec 599 112 1474
spec 9267 17 9268
spec 9240 17 9269
spec 9223 5 9270
mp 559 9271 1474
mp 570 9272 1474
spec 92 17 1474
mp 9211 9273 9274
mp 9207 9275 1474
* 7230 17
s 9277
= 7258 9278
imp 9279 89
all 9280
imp 9281 89
imp 1353 9282
all 9283
imp 9284 89
all 9285
imp 9286 89
* 5813 1
* 5847 17
s 9289
= 9288 9290
imp 9291 89
all 9292
imp 9293 89
imp 1003 9294
all 9295
imp 9296 89
all 9297
imp 9298 89
* 127 9278
+ 9300 17
* 7230 9301
s 9302
= 7258 9303
imp 9304 89
all 9305
imp 9306 89
imp 1353 9307
all 9308
* 17 7087
+ 9310 1
spec 9297 9311 1474
* 3131 1
= 9313 5
imp 9314 89
all 9315
imp 9316 89
s 7334
* 6924 9318
* 112 9318
+ 9320 5
* 2971 9321
s 9322
= 1 9303
* 7230 1
s 9325
* 127 9326
+ 9327 1
* 7230 9328
s 9329
* 7232 9326
= 9330 9331
* 5847 1
s 9333
* 5 9334
+ 9335 1
* 5847 9336
s 9337
* 5847 5
s 9339
* 9340 9334
= 9338 9341
all 9342
spec 610 2971 1474
spec 9343 112 9344
spec 9332 5 9345
refl 9323
law 9347
subst 9324 9323 9319 9346 9348
= 1 127
imp 9350 89
* 7232 9278
= 7258 9352
imp 9353 89
all 9354
imp 9355 89
* 5847 248
s 9357
= 9313 9358
imp 9359 89
all 9360
imp 9361 89
* 9358 5
= 9313 9363
imp 9364 89
all 9365
imp 9366 89
imp 9362 9367
= 7182 17
imp 9369 89
all 9370
imp 9371 89
= 7182 69
imp 9373 89
all 9374
imp 9375 89
imp 9372 9376
all 9377
* 193 374
s 9379
spec 503 9380 1474
spec 9378 6924 9381
spec 9368 9318 9382
= 9288 9358
imp 9384 89
all 9385
imp 9386 89
imp 915 9387
spec 9388 1 1474
spec 209 127 3271
spec 505 127 3273
mp 1353 9391 1474
mp 4842 9390 9392
mp 9351 9393 1474
mp 1029 9389 9394
mp 7262 9383 9395
mp 9356 1474 9396
intro 9397
* 5847 112
s 9399
* 9358 9400
= 9288 9401
imp 9402 89
all 9403
imp 9404 89
subst 3321 1 127 1474 3323
* 999 259
s 9407
* 9408 1
= 9409 5
imp 9410 89
all 9411
imp 9412 89
* 9318 6924
= 1 9352
* 7232 1
* 1 7232
= 9416 9417
spec 66 6924 1474
spec 9418 9318 9419
refl 9319
law 9421
subst 9415 9319 9414 9420 9422
* 745 379
s 9424
* 9425 1
= 9426 9278
imp 9427 89
all 9428
imp 9429 89
= 9409 9400
imp 9431 89
all 9432
imp 9433 89
* 9400 5
= 9409 9435
imp 9436 89
all 9437
imp 9438 89
imp 9434 9439
* 1725 276
s 9441
* 9442 1
= 9443 17
imp 9444 89
all 9445
imp 9446 89
= 9443 69
imp 9448 89
all 9449
imp 9450 89
imp 9447 9451
all 9452
* 743 374
s 9454
spec 503 9455 1474
spec 9453 9318 9456
spec 9440 6924 9457
* 9455 17
= 9459 9318
spec 9428 17 1474
mp 9460 9461 1474
intro 9462
mp 9430 9458 9463
subst 9413 9414 9319 9423 9464
subst 9405 127 1 9406 9465
mp 9356 1474 9466
intro 9467
mp 9351 9398 9468
intro 9469
dne 9470
subst 9317 9319 9323 9349 9471
intro 9472
gen 9473
mp 9309 9312 9474
intro 9475
mp 9299 1474 9476
intro 9477
gen 9478
mp 9200 1474 9479
intro 9480
dne 9481
mp 9287 1474 9482
intro 9483
gen 9484
mp 9203 9276 9485
intro 9486
dne 9487
mp 9196 1474 9488
intro 9489
gen 9490
mp 9118 9181 9491
intro 9492
dne 9493
intro 9494
intro 9495
gen 9496
mp 9133 9177 9497
mp 9121 9125 9498
intro 9499
intro 9500
gen 9501
gen 9502
mp 640 9114 9503
intro 9504
s 148
* 17 9506
+ 9507 5
* 112 9508
s 9509
= 9510 1
* 17 17
* 5 9512
* 1 9513
* 1 17
+ 9515 8182
+ 9514 9516
+ 51 9517
s 548
* 9519 9506
= 1 9520
= 9520 1
+ 51 8182
+ 51 9515
* 9523 9524
+ 51 8160
+ 51 8158
* 9526 9527
= 9528 1
+ 9514 8182
+ 9524 9530
* 5 8163
+ 9532 8160
+ 9527 9533
= 9534 1
+ 9515 9530
+ 51 9536
+ 8158 9533
+ 51 9538
= 9539 216
+ 9532 1
+ 8158 9541
+ 8158 1
+ 9532 9543
= 9542 9544
+ 8183 8
+ 8183 1
+ 5 9547
= 9546 9548
all 9549
spec 34 9515 1474
spec 9550 9514 9551
spec 9545 8182 9552
refl 9537
law 9554
subst 9540 9536 9517 9553 9555
+ 9527 1
+ 51 9543
= 9557 9558
+ 7684 1
= 9560 9019
all 9561
spec 23 51 1474
spec 9562 9515 9563
spec 9559 9530 9564
subst 9535 9537 9518 9556 9565
* 51 9524
* 8182 9524
+ 9567 9568
* 51 9527
* 8160 9527
+ 9570 9571
= 9572 1
+ 9524 9568
+ 9527 9571
= 9575 9557
= 9571 1
+ 8182 9514
+ 8160 1
+ 1 8160
= 9579 9580
spec 15 8182 1474
spec 9581 9514 9582
* 8182 9515
+ 8480 9584
* 8160 51
* 8160 8158
+ 9586 9587
= 9588 1
+ 8182 9584
+ 8160 9587
= 9591 9579
= 9587 1
* 1 9512
* 5 9594
* 5 8162
* 17 9596
= 9597 1
* 64 9512
spec 8489 9512 8490
* 59 9512
* 69 8162
* 1 8162
= 9602 9603
= 70 9515
spec 66 5 1474
spec 9605 1 9606
refl 9601
law 9608
subst 9604 59 64 9607 9609
= 1 9602
* 148 1
* 112 59
= 9612 9613
all 9614
spec 86 5 1474
spec 9615 1 9616
spec 84 9512 9617
subst 9611 9601 9595 9618 9609
subst 9598 9601 9599 9610 9619
subst 9598 9599 9514 9600 9620
* 17 9515
* 5 9622
* 112 8158
* 17 9624
= 9625 70
= 9624 1
* 9515 17
* 8158 1
* 5 492
= 9629 9630
spec 85 17 8026
spec 9631 17 9632
* 70 17
* 148 112
= 9635 8676
= 492 8676
spec 66 17 1474
spec 9637 1 9638
refl 9634
law 9640
subst 9636 70 9515 9639 9641
= 1 9635
spec 8419 1 8420
spec 9614 17 9644
subst 9643 9634 9622 9645 9641
subst 9627 9634 9628 9642 9646
subst 9627 9628 9594 9633 9647
refl 9623
law 9649
subst 9626 9622 9594 9648 9650
* 17 492
= 8507 9652
spec 9615 17 9616
spec 9653 9515 9654
subst 9593 9623 9595 9651 9655
subst 9593 9595 9514 9621 9656
refl 9590
law 9658
subst 9592 9584 9514 9657 9659
+ 1 9587
= 9588 9661
spec 53 8182 1474
refl 9585
law 9664
subst 9662 8480 8182 9663 9665
subst 9589 9590 9578 9660 9666
* 8160 216
+ 9586 8507
= 9668 9669
* 8185 8
* 8185 5
+ 9672 8413
= 9671 9673
all 9674
spec 74 8182 1474
spec 9675 51 9676
spec 9670 9515 9677
subst 9577 9585 9578 9667 9678
subst 9577 9578 9530 9583 9679
refl 9574
law 9681
subst 9576 9568 9530 9680 9682
+ 1 9571
= 9572 9684
= 9570 1
* 51 51
* 51 9515
+ 9687 9688
* 51 8158
+ 9687 9690
= 9691 1
+ 51 9688
+ 51 9690
= 9694 216
spec 56 9515 1474
refl 9693
law 9697
subst 9695 9688 9515 9696 9698
+ 1 9690
= 9691 9700
spec 56 51 1474
refl 9689
law 9703
subst 9701 9687 51 9702 9704
subst 9692 9693 9524 9699 9705
* 51 216
+ 9687 55
= 9707 9708
spec 8988 51 8989
spec 9709 9515 9710
subst 9686 9689 9524 9706 9711
refl 9569
law 9713
subst 9685 9567 9524 9712 9714
subst 9573 9574 9531 9683 9715
* 9526 1
+ 55 8507
= 9717 9718
spec 7688 8182 7689
spec 9719 9524 9720
subst 9529 9569 9531 9716 9721
subst 9529 9531 9518 9566 9722
* 9523 601
* 9526 9506
= 9725 9717
= 9506 1
+ 9515 51
+ 1 8158
= 9543 9729
spec 15 9515 1474
spec 9730 51 9731
s 9515
+ 8158 51
= 1 9734
= 9734 1
+ 9515 0
s 9737
+ 8158 0
s 9739
= 9740 193
add0 9515
law 9742
refl 9738
law 9744
subst 9741 9737 9515 9743 9745
addS 9515 0
law 9747
subst 9736 9738 9733 9746 9748
refl 9728
law 9750
subst 9735 9728 9733 9749 9751
= 9506 193
refl 601
law 9754
subst 9753 70 9515 9639 9755
subst 9727 9733 9728 9752 9756
subst 9727 9728 9524 9732 9757
refl 9724
law 9759
subst 9726 601 9524 9758 9760
* 1 9506
= 9520 9762
= 9519 1
+ 8182 51
spec 9581 51 9582
s 8182
+ 8160 51
= 1 9768
= 9768 1
+ 8182 0
s 9771
+ 8160 0
s 9773
= 9774 193
add0 8182
law 9776
refl 9772
law 9778
subst 9775 9771 8182 9777 9779
addS 8182 0
law 9781
subst 9770 9772 9767 9780 9782
refl 9765
law 9784
subst 9769 9765 9767 9783 9785
= 9519 193
spec 9637 5 9638
refl 606
law 9789
subst 9787 69 8182 9788 9790
subst 9764 9767 9765 9786 9791
subst 9764 9765 9523 9766 9792
refl 607
law 9794
subst 9763 606 9523 9793 9795
subst 9522 9724 9525 9761 9796
subst 9522 9525 9518 9723 9797
subst 9521 607 9518 9798 9795
+ 9517 51
+ 8158 8160
+ 9532 9801
+ 9802 51
= 9803 1
+ 51 9516
+ 9514 9805
+ 9532 216
+ 51 9541
= 9807 9808
* 17 8188
+ 9810 8
+ 9810 1
+ 5 9812
= 9811 9813
all 9814
spec 34 9514 1474
spec 9815 51 9816
spec 9809 9516 9817
+ 9516 51
+ 9514 9819
+ 9801 51
+ 9532 9821
= 9822 9541
= 9821 1
+ 9515 9523
+ 8158 216
= 9826 9558
spec 9550 51 9551
spec 9827 8182 9828
+ 9515 9765
+ 8158 9768
= 9831 9543
refl 9830
law 9833
subst 9832 9765 9523 9766 9834
+ 9801 1
+ 8158 9579
= 9836 9837
+ 8183 5
+ 9839 1
= 9840 9546
all 9841
spec 23 9515 1474
spec 9842 8182 9843
spec 9838 51 9844
subst 9824 9830 9825 9835 9845
subst 9824 9825 9805 9829 9846
refl 9820
law 9848
subst 9823 9819 9805 9847 9849
+ 9802 1
+ 9532 9836
= 9851 9852
+ 9810 5
+ 9854 1
= 9855 9811
all 9856
spec 23 9514 1474
spec 9857 9516 9858
spec 9853 51 9859
subst 9804 9820 9806 9850 9860
subst 9804 9806 9518 9818 9861
s 9517
= 1 9803
+ 9517 0
s 9865
+ 9802 0
s 9867
= 9868 193
add0 9517
law 9870
refl 9866
law 9872
subst 9869 9865 9517 9871 9873
addS 9517 0
law 9875
subst 9804 9866 9863 9874 9876
refl 9800
law 9878
subst 9864 9800 9863 9877 9879
= 9510 193
= 9509 1
* 1 8182
+ 9883 5
+ 1 9884
* 17 9885
* 5 8160
+ 9887 17
+ 5 9888
* 112 9889
= 9890 1
* 17 9884
+ 70 9892
* 112 9888
+ 148 9894
= 9895 1
+ 9515 9892
+ 8158 9894
= 9898 9543
= 9894 1
* 17 9883
+ 9901 69
* 112 9887
+ 9903 548
= 9904 1
+ 9514 69
+ 9532 548
= 9907 9541
refl 9906
law 9909
subst 9908 69 8182 9788 9910
+ 1 548
= 9904 9912
= 9903 1
* 17 8182
* 1 9915
* 5 8876
= 9917 59
= 8876 1
* 8182 17
spec 9653 17 9654
* 69 17
= 8882 8676
refl 9922
law 9924
subst 9923 69 8182 9788 9925
= 1 8882
* 548 1
* 112 70
= 9928 9929
spec 8419 5 8420
spec 9930 17 9931
subst 9927 9922 9915 9932 9925
subst 9919 9922 9920 9926 9933
subst 9919 9920 9513 9921 9934
refl 9916
law 9936
subst 9918 9915 9513 9935 9937
* 9515 8182
spec 9631 8182 9632
* 70 8182
* 148 8160
= 9942 8161
refl 9941
law 9944
subst 9943 70 9515 9639 9945
= 1 9942
spec 9614 8182 9644
subst 9947 9941 9901 9948 9945
subst 9914 9941 9939 9946 9949
subst 9914 9939 9916 9940 9950
subst 9914 9916 9514 9938 9951
refl 9902
law 9953
subst 9913 9901 9514 9952 9954
subst 9905 9906 9530 9911 9955
+ 9887 1
* 112 9957
+ 9903 492
= 9958 9959
spec 8386 9883 8387
spec 9960 5 9961
subst 9900 9902 9530 9956 9962
refl 9897
law 9964
subst 9899 9892 9530 9963 9965
+ 1 9894
= 9895 9967
refl 9893
law 9969
subst 9968 70 9515 9639 9970
subst 9896 9897 9536 9966 9971
spec 8386 1 8387
spec 7532 9884 9973
subst 9891 9893 9536 9972 9974
subst 9891 9536 9517 9553 9975
= 9509 492
= 9508 1
+ 9884 1
+ 9888 5
= 9980 1
+ 9883 13
+ 9887 8
+ 5 9957
= 9983 9984
* 17 8185
+ 9986 8
+ 9986 1
+ 5 9988
= 9987 9989
all 9990
spec 34 9883 1474
spec 9991 1 9992
spec 9985 5 9993
+ 9883 8
+ 9887 18
= 9996 9957
refl 9995
law 9998
subst 9997 8 13 7733 9999
+ 9888 1
+ 9887 25
= 10001 10002
+ 9986 5
+ 10004 1
= 10005 9987
all 10006
spec 23 9883 1474
spec 10007 5 10008
spec 10003 1 10009
subst 9981 9995 9982 10000 10010
subst 9981 9982 9885 9994 10011
= 9508 13
= 9507 1
* 5 9524
* 17 9527
= 10016 1
+ 5 9883
spec 6835 9883 6836
* 5 9515
+ 7516 10020
* 17 8158
+ 7519 10022
= 10023 1
+ 5 10020
+ 17 10022
= 10026 25
= 10022 1
* 64 17
spec 8489 17 8490
* 59 17
* 69 112
= 10032 8676
refl 10031
law 10034
subst 10033 59 64 9607 10035
= 1 10032
spec 84 17 9617
subst 10037 10031 10020 10038 10035
subst 10028 10031 10029 10036 10039
subst 10028 10029 9883 10030 10040
refl 10025
law 10042
subst 10027 10020 9883 10041 10043
+ 1 10022
= 10023 10045
refl 10021
law 10047
subst 10046 7516 5 7542 10048
subst 10024 10025 10018 10044 10049
spec 7549 9515 7550
subst 10017 10021 10018 10050 10051
subst 10017 10018 9884 10019 10052
= 9507 70
refl 602
law 10055
subst 10054 601 9524 9758 10056
subst 10014 10015 9884 10053 10057
refl 603
law 10059
subst 10013 602 9884 10058 10060
subst 9978 9979 9885 10012 10061
refl 604
law 10063
subst 9977 603 9885 10062 10064
subst 9882 9886 9517 9976 10065
refl 605
law 10067
subst 9881 604 9517 10066 10068
subst 9511 9863 9800 9880 10069
subst 9511 9800 9518 9862 10070
subst 9511 9518 607 9799 10071
gen 10072
gen 10073
gen 10074
mp 611 9505 10075
intro 10076
* 2803 5
* 9455 1
s 10079
= 10078 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
= 58 248
imp 10088 89
all 10089
spec 5515 193 1474
spec 220 1 1474
mp 220 10091 10092
= 113 127
imp 10094 89
all 10095
imp 10096 89
imp 817 186
imp 5343 10098
spec 9162 17 9163
spec 10099 112 10100
+ 193 5
= 10102 17
spec 620 5 1474
+ 6 17
= 10105 1
+ 51 13
+ 168 5
= 1 10108
= 10108 1
+ 51 17
+ 10111 5
= 10112 1
+ 51 18
= 10114 216
refl 9019
law 10116
subst 10115 8 13 7733 10117
+ 10111 1
+ 51 25
= 10119 10120
spec 9562 5 9563
spec 10121 1 10122
subst 10113 9019 10107 10118 10123
= 10108 13
= 168 1
+ 5 51
spec 6835 51 6836
+ 17 51
= 1 10129
= 10129 1
+ 5 0
s 10132
+ 17 0
s 10134
= 10135 193
add0 5
law 10137
refl 10133
law 10139
subst 10136 10132 5 10138 10140
addS 5 0
law 10142
subst 10131 10133 6 10141 10143
refl 10127
law 10145
subst 10130 10127 6 10144 10146
subst 10126 10127 7684 10128 10147
refl 7
law 10149
subst 10125 6 7684 10148 10150
subst 10110 9560 10107 10124 10151
subst 10109 7 10107 10152 10150
+ 216 5
spec 9562 1 9563
spec 9561 5 10155
= 10105 42
= 6 1
+ 1 51
spec 15 1 1474
spec 14 51 10160
= 1 10127
= 10127 1
+ 1 0
s 10164
= 10133 193
add0 1
law 10167
refl 10165
law 10169
subst 10166 10164 1 10168 10170
addS 1 0
law 10172
subst 10163 10165 193 10171 10173
refl 10159
law 10175
subst 10162 10159 193 10174 10176
subst 10158 10159 216 10161 10177
refl 10102
law 10179
subst 10157 193 216 10178 10180
subst 10106 10154 10107 10156 10181
subst 10106 10107 7 10153 10182
subst 10106 7 17 1474 10183
mp 10103 10104 10184
intro 10185
mp 622 10101 10186
mp 10097 10187 1474
mp 6857 10093 10188
* 3098 5
s 9426
= 10190 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
* 2803 1
* 2802 2802
* 2802 10200
s 10201
= 10199 10202
imp 10203 89
all 10204
= 216 2802
imp 10206 89
all 10207
imp 10208 89
spec 546 579 1474
= 216 750
imp 10211 89
all 10212
imp 10213 89
imp 483 10214
imp 7034 10215
spec 490 168 1474
spec 10216 248 10217
mp 7030 10218 7065
mp 5554 10219 1474
mp 10209 10210 10220
* 745 259
s 10222
* 10223 5
s 9409
= 10224 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
* 743 17
* 743 3097
* 10233 10234
+ 10235 5
* 3098 10236
= 10237 10191
imp 10238 89
all 10239
imp 10240 89
* 241 5
* 241 2802
* 10242 10243
+ 10244 1
spec 10230 10245 1474
* 2803 10245
* 9455 10244
s 10248
= 10247 10249
spec 10239 10244 1474
= 10237 1
* 2803 10244
+ 10253 10199
* 3098 10235
+ 10255 10190
= 10256 1
+ 10253 10202
* 3097 3097
* 3097 10259
s 10260
+ 10255 10261
= 10262 1
* 696 10244
s 10264
+ 10253 10265
* 2843 10235
s 10267
+ 10255 10268
= 10269 1
+ 2803 696
* 10271 10244
s 10272
+ 3098 2843
* 10274 10235
s 10275
* 1 10235
s 10277
= 10276 10278
= 1 9425
= 9425 1
+ 241 168
* 10282 374
s 10283
+ 743 241
* 10285 379
s 10286
= 10287 1
+ 2802 696
s 10289
= 1 10274
+ 3098 1
+ 3097 1
s 10293
= 10292 10294
spec 11 2802 1474
spec 10295 696 10296
refl 10271
law 10298
subst 10291 10271 10290 10297 10299
= 10287 193
* 10285 1
+ 753 427
= 10302 10303
+ 745 5
* 10305 1
+ 6276 59
= 10306 10307
all 10308
spec 80 241 1474
spec 10309 168 10310
spec 10304 374 10311
refl 10284
law 10313
subst 10301 10283 10289 10312 10314
subst 10288 10290 10271 10300 10315
* 1 379
s 10317
= 9425 10318
+ 241 17
s 10320
= 1 10285
addS 241 17
law 10323
refl 10282
law 10325
subst 10322 10282 10321 10324 10326
= 745 193
+ 743 112
= 1 10329
refl 10320
law 10331
subst 10330 10320 127 1474 10332
refl 743
law 10334
subst 10328 127 10320 10333 10335
subst 7696 10321 10282 10327 10336
refl 9455
law 10338
subst 10319 743 10282 10337 10339
subst 10281 10284 10271 10316 10340
subst 10280 9455 10271 10341 10339
refl 10273
law 10343
subst 10279 10271 9455 10342 10344
+ 10253 10264
s 10346
+ 10255 10267
s 10348
= 10349 193
= 1 10275
* 10274 1
* 3098 1
* 2843 1
+ 10353 10354
= 10352 10355
+ 10223 5
* 10357 1
* 10223 1
+ 10359 59
= 10358 10360
all 10361
spec 80 2803 1474
spec 10362 696 10363
spec 10356 10244 10364
refl 10272
law 10366
subst 10351 10272 10346 10365 10367
refl 10347
law 10369
subst 10350 10346 10272 10368 10370
addS 10253 10264
law 10372
subst 10270 10347 10273 10371 10373
subst 10270 10273 10249 10345 10374
+ 10255 193
= 10262 10376
= 1 10267
= 10267 1
* 168 10242
* 374 10243
* 10380 10381
* 379 10234
* 1 10383
= 10384 10260
* 241 10233
= 1 10386
= 10386 1
* 168 5
* 241 10389
* 241 17
* 743 10391
= 10392 753
refl 10390
law 10394
subst 10393 10389 374 1474 10395
+ 9887 8158
+ 8182 10397
+ 5 10398
= 1 10392
= 10392 1
+ 5 8182
* 8327 10402
* 7665 8165
= 10404 1
+ 10402 10397
+ 8165 1
+ 17 9579
= 10407 10408
spec 7422 8182 7423
spec 10409 10397 10410
* 51 10402
* 112 10402
+ 10412 10413
* 51 8165
* 127 8165
+ 10415 10416
= 10417 1
+ 10402 10413
+ 8165 10416
= 10420 10407
= 10416 1
+ 8158 9887
+ 1 8183
= 9547 10424
spec 15 8158 1474
spec 10425 9887 10426
* 112 8182
+ 148 10428
* 127 8160
+ 146 10430
= 10431 1
+ 8158 10428
+ 8183 10430
= 10434 9547
= 10430 1
* 5 548
* 17 8153
= 10438 70
refl 10437
law 10440
subst 10439 548 8160 8581 10441
* 8158 17
* 8183 1
* 17 8029
= 10444 10445
spec 9615 112 9616
spec 10446 17 10447
* 148 17
* 146 112
= 10450 8676
refl 10449
law 10452
subst 10451 148 8158 8917 10453
= 1 10450
* 146 1
* 127 70
= 10456 10457
spec 8892 5 8893
spec 10458 17 10459
subst 10455 10449 10428 10460 10453
subst 10436 10449 10443 10454 10461
subst 10436 10443 10437 10448 10462
subst 10436 10437 9887 10442 10463
refl 10433
law 10465
subst 10435 10428 9887 10464 10466
+ 1 10430
= 10431 10468
refl 10429
law 10470
subst 10469 148 8158 8917 10471
subst 10432 10433 10423 10467 10472
* 127 25
+ 146 8029
= 10474 10475
* 248 8
+ 8031 7681
= 10477 10478
all 10479
spec 74 112 1474
spec 10480 5 10481
spec 10476 8182 10482
subst 10422 10429 10423 10473 10483
subst 10422 10423 10397 10427 10484
refl 10419
law 10486
subst 10421 10413 10397 10485 10487
+ 1 10416
= 10417 10489
= 10415 1
* 51 8182
+ 222 10492
+ 2776 8963
= 10494 1
+ 5 10492
+ 17 8963
= 10497 25
spec 56 8182 1474
refl 10496
law 10500
subst 10498 10492 8182 10499 10501
+ 1 8963
= 10494 10503
refl 10493
law 10505
subst 10504 222 5 8977 10506
subst 10495 10496 10402 10502 10507
spec 8984 8182 8990
subst 10491 10493 10402 10508 10509
refl 10414
law 10511
subst 10490 10412 10402 10510 10512
subst 10418 10419 10406 10488 10513
spec 9085 10402 9086
subst 10405 10414 10406 10514 10515
subst 10405 10406 10399 10411 10516
* 8327 10389
* 7665 10391
= 10519 9083
= 10391 1
* 10111 5
* 8327 17
= 10523 1
+ 222 69
+ 2776 548
= 10526 1
+ 5 69
+ 17 548
= 10529 25
refl 10528
law 10531
subst 10530 69 8182 9788 10532
= 10526 9912
refl 10525
law 10535
subst 10534 222 5 8977 10536
subst 10527 10528 10402 10533 10537
= 9064 9067
spec 7688 17 7689
spec 10539 5 10540
subst 10524 10525 10402 10538 10541
= 10391 9515
= 241 1
spec 5130 51 5131
= 1 8535
= 8535 1
= 8540 193
add0 17
law 10549
refl 10135
law 10551
subst 10548 10134 17 10550 10552
addS 17 0
law 10554
subst 10547 10135 168 10553 10555
refl 10129
law 10557
subst 10546 10129 168 10556 10558
subst 10544 10129 10111 10545 10559
refl 10389
law 10561
subst 10543 168 10111 10560 10562
subst 10521 10522 10402 10542 10563
refl 10518
law 10565
subst 10520 10389 10402 10564 10566
* 1 10391
= 10392 10568
subst 10569 241 8327 8553 10395
subst 10401 10518 10403 10567 10570
subst 10401 10403 10399 10517 10571
subst 10400 10390 10399 10572 10395
+ 5 8158
* 10111 10574
+ 17 8183
* 8327 10576
= 10577 1
+ 8182 9887
+ 10574 10579
+ 8160 9986
+ 10576 10581
= 10582 1
+ 8158 10579
+ 5 10584
+ 8183 10581
+ 17 10586
= 10587 25
= 10586 1
+ 8182 10423
+ 8183 9986
+ 8160 10591
= 10592 9579
refl 10590
law 10594
subst 10593 10423 10397 10427 10595
+ 8183 9579
+ 8160 9547
= 10597 10598
+ 8298 8
+ 8298 1
+ 5 10601
= 10600 10602
all 10603
spec 34 8158 1474
spec 10604 8182 10605
spec 10599 9887 10606
subst 10589 10590 10398 10596 10607
refl 10585
law 10609
subst 10588 10584 10398 10608 10610
+ 10576 1
+ 17 9547
= 10612 10613
spec 7422 8158 7423
spec 10614 10579 10615
subst 10583 10585 10399 10611 10616
* 51 10574
* 17 10574
+ 10618 10619
* 51 10576
* 112 10576
+ 10621 10622
= 10623 1
+ 10574 10619
+ 10576 10622
= 10626 10612
= 10622 1
+ 69 10022
* 112 8183
+ 548 10630
= 10631 1
+ 8182 10022
+ 8160 10630
= 10634 9579
= 10630 1
* 8182 112
spec 9653 112 9654
* 548 127
= 10639 8021
refl 10032
law 10641
subst 10640 69 8182 9788 10642
= 1 10639
spec 9930 112 9931
subst 10644 10032 10022 10645 10642
subst 10636 10032 10637 10643 10646
subst 10636 10637 9887 10638 10647
refl 10633
law 10649
subst 10635 10022 9887 10648 10650
+ 1 10630
= 10631 10652
refl 10629
law 10654
subst 10653 69 8182 9788 10655
subst 10632 10633 10579 10651 10656
* 112 25
+ 548 492
= 10658 10659
spec 8386 5 8387
spec 10660 8158 10661
subst 10628 10629 10579 10657 10662
refl 10625
law 10664
subst 10627 10619 10579 10663 10665
+ 1 10622
= 10623 10667
= 10621 1
+ 222 9690
* 51 8183
+ 2776 10671
= 10672 1
+ 5 9690
+ 17 10671
= 10675 25
spec 56 8158 1474
refl 10674
law 10678
subst 10676 9690 8158 10677 10679
+ 1 10671
= 10672 10681
refl 10670
law 10683
subst 10682 222 5 8977 10684
subst 10673 10674 10574 10680 10685
spec 8984 8158 8990
subst 10669 10670 10574 10686 10687
refl 10620
law 10689
subst 10668 10618 10574 10688 10690
subst 10624 10625 10580 10666 10691
spec 10539 10574 10540
subst 10578 10620 10580 10692 10693
subst 10578 10580 10399 10617 10694
* 10111 10242
* 8327 10233
= 10697 9064
= 10233 1
* 8327 5
* 7665 17
= 10701 1
+ 222 148
+ 2776 146
= 10704 1
+ 5 148
+ 17 146
= 10707 25
refl 10706
law 10709
subst 10708 148 8158 8917 10710
+ 1 146
= 10704 10712
refl 10703
law 10714
subst 10713 222 5 8977 10715
subst 10705 10706 10574 10711 10716
spec 9085 5 9086
subst 10702 10703 10574 10717 10718
= 10233 9515
refl 10242
law 10721
subst 10720 241 8327 8553 10722
subst 10699 10700 10574 10719 10723
refl 10696
law 10725
subst 10698 10242 10574 10724 10726
* 1 10233
= 10386 10728
refl 10380
law 10730
subst 10729 168 10111 10560 10731
subst 10388 10696 10575 10727 10732
subst 10388 10575 10399 10695 10733
subst 10388 10399 10390 10573 10734
subst 10388 10390 2802 10396 10735
subst 10387 10380 2802 10736 10731
* 3097 1
= 10738 10260
= 1 10383
= 10383 1
* 374 241
* 10742 2802
* 379 743
* 10744 3097
* 1 3097
= 10745 10746
* 379 1
= 10748 10317
spec 66 374 1474
spec 10749 241 10750
refl 10743
law 10752
subst 10747 10742 2802 10751 10753
= 1 10745
* 10744 1
* 379 753
= 10756 10757
* 259 5
* 10759 1
* 259 59
= 10760 10761
all 10762
spec 86 374 1474
spec 10763 241 10764
spec 10758 2802 10765
subst 10755 10743 10381 10766 10753
subst 10741 10743 10200 10754 10767
refl 10381
law 10769
subst 10740 10381 10200 10768 10770
refl 10201
law 10772
subst 10739 10200 10381 10771 10773
subst 10385 2802 10380 10737 10774
* 10233 1
* 2843 10776
* 10386 10748
= 10777 10778
* 7139 59
* 259 1
* 750 10781
= 10780 10782
all 10783
* 6272 59
* 897 70
= 10785 10786
all 10787
all 10788
spec 554 168 1474
spec 10789 374 10790
spec 10784 10242 10791
spec 10779 10243 10792
subst 10379 10382 10201 10775 10793
refl 10264
law 10795
subst 10378 10264 10201 10794 10796
refl 10258
law 10798
subst 10377 10201 10264 10797 10799
subst 10263 10266 10249 10375 10800
+ 10255 1
= 10256 10802
refl 10254
law 10804
subst 10803 10199 10202 1474 10805
subst 10257 10258 10249 10801 10806
+ 10235 1
* 3098 10808
+ 10255 10353
= 10809 10810
* 10223 8
+ 10224 10359
= 10812 10813
all 10814
spec 74 2803 1474
spec 10815 10244 10816
spec 10811 1 10817
subst 10252 10254 10249 10807 10818
mp 10250 10251 10819
intro 10820
mp 10241 10246 10821
intro 10822
mp 10232 1474 10823
intro 10824
gen 10825
mp 10205 10221 10826
intro 10827
dne 10828
mp 10198 1474 10829
intro 10830
gen 10831
mp 10090 10189 10832
intro 10833
dne 10834
mp 10087 1474 10835
intro 10836
gen 10837
mp 577 1474 10838
intro 10839
dne 10840
intro 10841
intro 10842
intro 10843
intro 10844
gen 10845
gen 10846
gen 10847
gen 10848
mp 600 10077 10849
intro 10850
* 8153 69
= 10852 1
* 112 83
* 112 69
* 127 10855
= 10856 1
* 112 8488
* 146 148
= 1 10859
spec 10458 70 10459
refl 550
law 10862
subst 10860 550 10858 10861 10863
= 10856 8029
= 10855 1
* 17 148
= 1 10867
= 10867 1
= 10867 70
refl 8488
law 10871
subst 10870 70 9515 9639 10872
subst 10869 10020 9883 10041 10873
subst 10868 8488 9883 10874 10872
* 17 64
= 10428 1
* 1 69
= 10437 59
refl 10878
law 10880
subst 10879 69 8182 9788 10881
* 9515 5
spec 9631 5 9632
* 70 5
= 10449 9515
refl 10885
law 10887
subst 10886 70 9515 9639 10888
= 1 10449
spec 9614 5 9644
subst 10890 10885 10876 10891 10888
subst 10877 10885 10883 10889 10892
subst 10877 10883 10878 10884 10893
subst 10877 10878 9883 10882 10894
= 10855 492
refl 83
law 10897
subst 10896 59 64 9607 10898
subst 10866 10876 9883 10895 10899
subst 10866 9883 8488 10875 10900
refl 10854
law 10902
subst 10865 83 8488 10901 10903
subst 10857 10858 550 10864 10904
spec 8891 59 8894
subst 10853 10854 550 10905 10906
gen 10907
gen 10908
gen 10909
gen 10910
mp 555 10851 10911
intro 10912
spec 537 1 1474
mp 483 10914 1474
* 168 1
* 17 9512
s 10917
= 10916 10918
imp 10919 89
all 10920
imp 10921 89
s 59
* 6 10923
= 10924 541
spec 10920 10923 1474
s 64
* 193 10927
* 1 1
* 1 10929
s 10930
= 10928 10931
subst 5827 5 193 1474 5829
s 6
* 6 5
s 10935
* 10934 10936
= 10937 1
+ 10929 10930
+ 10929 10939
+ 10929 10940
+ 1 10941
+ 1 10942
+ 1 10943
+ 51 10944
+ 51 10945
* 193 193
* 193 10947
s 10948
* 6 6
* 6 10950
s 10951
= 1 10952
= 10952 1
+ 10945 51
+ 539 540
+ 539 10956
+ 539 10957
+ 5 10958
+ 5 10959
+ 5 10960
+ 51 10961
+ 10962 51
= 10963 1
+ 10944 51
+ 51 10965
+ 10961 51
+ 51 10967
= 10968 216
= 10967 1
+ 51 10943
+ 1 10971
spec 9020 10943 9022
+ 10943 51
+ 1 10974
+ 10960 51
+ 5 10976
= 10977 8
= 10976 1
+ 51 10942
+ 1 10980
spec 9020 10942 9022
+ 10942 51
+ 1 10983
+ 10959 51
+ 5 10985
= 10986 8
= 10985 1
+ 51 10941
+ 1 10989
spec 9020 10941 9022
+ 10941 51
+ 1 10992
+ 10958 51
+ 5 10994
= 10995 8
= 10994 1
+ 51 10940
+ 10929 10998
+ 539 216
+ 539 1
+ 51 11001
= 11000 11002
+ 9512 8
+ 9512 1
+ 5 11005
= 11004 11006
all 11007
spec 34 10929 1474
spec 11008 51 11009
spec 11003 10940 11010
+ 10940 51
+ 10929 11012
+ 10957 51
+ 539 11014
= 11015 11001
= 11014 1
+ 51 10939
+ 10929 11018
spec 11003 10939 11010
+ 10939 51
+ 10929 11021
+ 10956 51
+ 539 11023
= 11024 11001
= 11023 1
+ 51 10930
+ 10929 11027
spec 11003 10930 11010
+ 10930 51
+ 10929 11030
+ 540 51
+ 539 11032
= 11033 11001
+ 540 1
+ 1 540
= 11035 11036
spec 15 10930 1474
spec 11037 51 11038
refl 11031
law 11040
subst 11034 11030 11027 11039 11041
+ 10956 1
+ 539 11035
= 11043 11044
+ 9512 5
+ 11046 1
= 11047 11004
all 11048
spec 23 10929 1474
spec 11049 10930 11050
spec 11045 51 11051
subst 11026 11031 11028 11042 11052
subst 11026 11028 11018 11029 11053
refl 11022
law 11055
subst 11025 11021 11018 11054 11056
+ 10957 1
+ 539 11043
= 11058 11059
spec 11049 10939 11050
spec 11060 51 11061
subst 11017 11022 11019 11057 11062
subst 11017 11019 10998 11020 11063
refl 11013
law 11065
subst 11016 11012 10998 11064 11066
+ 10958 1
+ 539 11058
= 11068 11069
spec 11049 10940 11050
spec 11070 51 11071
subst 10997 11013 10999 11067 11072
subst 10997 10999 10989 11011 11073
refl 10993
law 11075
subst 10996 10992 10989 11074 11076
+ 10959 1
+ 5 11068
= 11078 11079
spec 22 10941 7465
spec 11080 51 11081
subst 10988 10993 10990 11077 11082
subst 10988 10990 10980 10991 11083
refl 10984
law 11085
subst 10987 10983 10980 11084 11086
+ 10960 1
+ 5 11078
= 11088 11089
spec 22 10942 7465
spec 11090 51 11091
subst 10979 10984 10981 11087 11092
subst 10979 10981 10971 10982 11093
refl 10975
law 11095
subst 10978 10974 10971 11094 11096
+ 10961 1
+ 5 11088
= 11098 11099
spec 22 10943 7465
spec 11100 51 11101
subst 10970 10975 10972 11097 11102
subst 10970 10972 10945 10973 11103
refl 10966
law 11105
subst 10969 10965 10945 11104 11106
+ 10962 1
+ 51 11098
= 11108 11109
spec 9562 10944 9563
spec 11110 51 11111
subst 10964 10966 10946 11107 11112
s 10945
= 1 10963
+ 10945 0
s 11116
+ 10962 0
s 11118
= 11119 193
add0 10945
law 11121
refl 11117
law 11123
subst 11120 11116 10945 11122 11124
addS 10945 0
law 11126
subst 10964 11117 11114 11125 11127
refl 10955
law 11129
subst 11115 10955 11114 11128 11130
= 10952 193
= 10951 1
+ 1 10929
+ 1 11134
+ 51 11135
* 216 11136
+ 5 539
+ 5 11138
+ 51 11139
* 7684 11140
= 11141 1
+ 1 10940
+ 11136 11143
+ 5 10957
+ 11140 11145
= 11146 1
+ 11135 11143
+ 51 11148
+ 11139 11145
+ 51 11150
= 11151 216
= 11150 1
+ 11134 11143
+ 1 11154
+ 11138 11145
+ 5 11156
= 11157 8
= 11156 1
+ 10929 11143
+ 1 11160
+ 539 11145
+ 5 11162
= 11163 8
+ 539 8
+ 5 11001
= 11165 11166
spec 11008 1 11009
spec 11167 10940 11168
refl 11161
law 11170
subst 11164 11160 10942 11169 11171
+ 11138 1
= 11173 11166
spec 22 10929 7465
spec 11174 11143 11175
subst 11159 11161 10943 11172 11176
refl 11155
law 11178
subst 11158 11154 10943 11177 11179
+ 11139 1
+ 5 11173
= 11181 11182
spec 22 11134 7465
spec 11183 11143 11184
subst 11153 11155 10944 11180 11185
refl 11149
law 11187
subst 11152 11148 10944 11186 11188
+ 11140 1
+ 51 11181
= 11190 11191
spec 9562 11135 9563
spec 11192 11143 11193
subst 11147 11149 10945 11189 11194
* 51 11136
* 1 11136
+ 11196 11197
* 51 11140
* 5 11140
+ 11199 11200
= 11201 1
+ 11136 11197
+ 11140 11200
= 11204 11190
= 11200 1
* 1 11135
+ 52 11207
* 5 11139
+ 7516 11209
= 11210 1
+ 1 11207
+ 5 11209
= 11213 8
= 11209 1
* 1 11134
+ 10929 11216
* 5 11138
+ 539 11218
= 11219 11001
* 5 8
+ 539 59
= 11221 11222
spec 73 1 7570
spec 11223 10929 11224
refl 11217
law 11226
subst 11220 11216 10939 11225 11227
spec 11223 11134 11224
subst 11215 11217 10940 11228 11229
refl 11212
law 11231
subst 11214 11207 10940 11230 11232
+ 1 11209
= 11210 11234
refl 11208
law 11236
subst 11235 52 1 7578 11237
subst 11211 11212 11143 11233 11238
spec 7585 11135 7586
subst 11206 11208 11143 11239 11240
refl 11203
law 11242
subst 11205 11197 11143 11241 11243
+ 1 11200
= 11201 11245
= 11199 1
* 51 11135
+ 9687 11248
* 51 11139
+ 9687 11250
= 11251 1
+ 51 11248
+ 51 11250
= 11254 216
= 11250 1
* 51 11134
+ 55 11257
* 51 11138
+ 222 11259
= 11260 1
+ 1 11257
+ 5 11259
= 11263 8
= 11259 1
* 51 10929
+ 55 11266
* 51 539
+ 222 11268
= 11269 1
+ 1 11266
+ 5 11268
= 11272 8
spec 56 10929 1474
refl 11271
law 11275
subst 11273 11266 10929 11274 11276
+ 1 11268
= 11269 11278
refl 11267
law 11280
subst 11279 55 1 8088 11281
subst 11270 11271 11134 11277 11282
spec 8988 1 8989
spec 8987 10929 11284
subst 11265 11267 11134 11283 11285
refl 11262
law 11287
subst 11264 11257 11134 11286 11288
+ 1 11259
= 11260 11290
refl 11258
law 11292
subst 11291 55 1 8088 11293
subst 11261 11262 11135 11289 11294
spec 8987 11134 11284
subst 11256 11258 11135 11295 11296
refl 11253
law 11298
subst 11255 11248 11135 11297 11299
+ 1 11250
= 11251 11301
refl 11249
law 11303
subst 11302 9687 51 9702 11304
subst 11252 11253 11136 11300 11305
spec 9709 11135 9710
subst 11247 11249 11136 11306 11307
refl 11198
law 11309
subst 11246 11196 11136 11308 11310
subst 11202 11203 11144 11244 11311
spec 7688 1 7689
spec 7687 11136 11313
subst 11142 11198 11144 11312 11314
subst 11142 11144 10945 11195 11315
* 216 10947
* 7684 10950
= 11318 7685
= 10950 1
* 216 216
* 7684 7684
= 11322 1
+ 216 11134
spec 9561 11134 10155
* 1 216
+ 9707 11326
* 51 7684
* 5 7684
+ 11328 11329
= 11330 1
+ 216 11326
+ 7684 11329
= 11333 9560
= 11329 1
+ 52 10929
+ 7516 539
+ 1 539
= 11337 11338
refl 11336
law 11340
subst 11339 52 1 7578 11341
spec 7585 1 7586
subst 11335 11336 11134 11342 11343
refl 11332
law 11345
subst 11334 11326 11134 11344 11346
+ 1 11329
= 11330 11348
= 11328 1
+ 9687 222
= 11351 1
+ 51 55
+ 51 222
= 11354 216
refl 11353
law 11356
subst 11355 55 1 8088 11357
+ 1 222
= 11351 11359
refl 9708
law 11361
subst 11360 9687 51 9702 11362
subst 11352 11353 216 11358 11363
spec 9709 1 9710
subst 11350 9708 216 11364 11365
refl 11327
law 11367
subst 11349 9707 216 11366 11368
subst 11331 11332 11324 11347 11369
spec 7687 216 11313
subst 11323 11327 11324 11370 11371
subst 11323 11324 11136 11325 11372
* 216 193
* 7684 6
= 11375 7685
refl 11374
law 11377
subst 11376 193 216 10178 11378
* 1 6
= 10950 11380
refl 10947
law 11382
subst 11381 193 216 10178 11383
subst 11320 11374 11321 11379 11384
subst 11320 11321 11136 11373 11385
refl 11317
law 11387
subst 11319 10947 11136 11386 11388
* 1 10950
= 10951 11390
refl 10948
law 11392
subst 11391 193 216 10178 11393
subst 11133 11317 11137 11389 11394
subst 11133 11137 10945 11316 11395
refl 10949
law 11397
subst 11132 10948 10945 11396 11398
subst 10954 11114 10955 11131 11399
subst 10954 10955 10946 11113 11400
subst 10953 10949 10946 11401 11398
+ 51 216
+ 51 11134
* 11403 11404
+ 51 7684
+ 51 11138
* 11406 11407
= 11408 1
+ 1 11143
+ 51 11410
+ 11404 11411
+ 5 11145
+ 51 11413
+ 11407 11414
= 11415 1
+ 11134 11411
+ 51 11417
+ 11138 11414
+ 51 11419
= 11420 216
= 11419 1
+ 10929 11411
+ 1 11423
+ 539 11414
+ 5 11425
= 11426 8
= 11425 1
+ 10929 11410
+ 51 11429
+ 539 11413
+ 51 11431
= 11432 216
= 11431 1
spec 11167 11143 11168
subst 11434 11161 10943 11172 11435
refl 11430
law 11437
subst 11433 11429 10943 11436 11438
spec 11003 11410 11010
subst 11428 11430 10971 11439 11440
refl 11424
law 11442
subst 11427 11423 10971 11441 11443
spec 11174 11411 11175
subst 11422 11424 10972 11444 11445
subst 11422 10972 10945 10973 11446
refl 11418
law 11448
subst 11421 11417 10945 11447 11449
+ 11407 1
+ 51 11173
= 11451 11452
spec 9562 11134 9563
spec 11453 11411 11454
subst 11416 11418 10946 11450 11455
* 51 11404
* 216 11404
+ 11457 11458
* 51 11407
* 7684 11407
+ 11460 11461
= 11462 1
+ 11404 11458
+ 11407 11461
= 11465 11451
= 11461 1
+ 1 10939
+ 11404 11468
+ 5 10956
+ 11407 11470
= 11471 1
+ 11134 11468
+ 51 11473
+ 11138 11470
+ 51 11475
= 11476 216
= 11475 1
+ 10929 11468
+ 1 11479
+ 539 11470
+ 5 11481
= 11482 8
spec 11167 10939 11168
refl 11480
law 11485
subst 11483 11479 11143 11484 11486
spec 11174 11468 11175
subst 11478 11480 11410 11487 11488
refl 11474
law 11490
subst 11477 11473 11410 11489 11491
spec 11453 11468 11454
subst 11472 11474 11411 11492 11493
* 1 11404
+ 11457 11495
* 5 11407
+ 11460 11497
= 11498 1
+ 11404 11495
+ 11407 11497
= 11501 11451
= 11497 1
+ 52 11216
+ 7516 11218
= 11505 1
+ 1 11216
+ 5 11218
= 11508 8
refl 11507
law 11510
subst 11509 11216 10939 11225 11511
+ 1 11218
= 11505 11513
refl 11504
law 11515
subst 11514 52 1 7578 11516
subst 11506 11507 11468 11512 11517
spec 7585 11134 7586
subst 11503 11504 11468 11518 11519
refl 11500
law 11521
subst 11502 11495 11468 11520 11522
+ 1 11497
= 11498 11524
= 11460 1
+ 9687 11257
+ 9687 11259
= 11528 1
+ 51 11257
+ 51 11259
= 11531 216
refl 11530
law 11533
subst 11532 11257 11134 11286 11534
= 11528 11290
refl 11527
law 11537
subst 11536 9687 51 9702 11538
subst 11529 11530 11404 11535 11539
spec 9709 11134 9710
subst 11526 11527 11404 11540 11541
refl 11496
law 11543
subst 11525 11457 11404 11542 11544
subst 11499 11500 11469 11523 11545
spec 7687 11404 11313
subst 11467 11496 11469 11546 11547
subst 11467 11469 11411 11494 11548
refl 11464
law 11550
subst 11466 11458 11411 11549 11551
+ 1 11461
= 11462 11553
refl 11459
law 11555
subst 11554 11457 11404 11542 11556
subst 11463 11464 11412 11552 11557
* 11406 1
+ 55 7685
= 11559 11560
spec 7688 216 7689
spec 11561 11404 11562
subst 11409 11459 11412 11558 11563
subst 11409 11412 10946 11456 11564
* 193 1
s 11566
* 11403 11567
* 11406 10936
= 11569 11559
= 10936 1
+ 11134 51
+ 11138 51
= 11573 1
+ 51 10929
+ 1 11575
spec 9020 10929 9022
+ 10929 51
+ 1 11578
+ 539 51
+ 5 11580
= 11581 8
= 11001 11338
spec 15 10929 1474
spec 11583 51 11584
refl 11579
law 11586
subst 11582 11578 11575 11585 11587
spec 11174 51 11175
subst 11574 11579 11576 11588 11589
subst 11574 11576 11404 11577 11590
s 11134
= 1 11573
+ 11134 0
s 11594
+ 11138 0
s 11596
= 11597 193
add0 11134
law 11599
refl 11595
law 11601
subst 11598 11594 11134 11600 11602
addS 11134 0
law 11604
subst 11574 11595 11592 11603 11605
refl 11572
law 11607
subst 11593 11572 11592 11606 11608
= 10936 193
= 10935 1
* 216 1
* 7684 5
= 11613 1
+ 55 10929
+ 222 539
= 11616 11338
refl 11615
law 11618
subst 11617 55 1 8088 11619
spec 7687 1 11313
subst 11614 11615 11134 11620 11621
= 10935 64
refl 11566
law 11624
subst 11623 193 216 10178 11625
subst 11611 11612 11134 11622 11626
refl 11567
law 11628
subst 11610 11566 11134 11627 11629
subst 11571 11592 11572 11609 11630
subst 11571 11572 11404 11591 11631
refl 11568
law 11633
subst 11570 11567 11404 11632 11634
* 1 10936
= 10937 11636
s 193
= 10934 1
+ 216 51
+ 7684 51
= 11641 1
+ 51 10159
+ 51 10127
= 11644 216
refl 11643
law 11646
subst 11645 10159 216 10161 11647
spec 9561 51 10155
subst 11642 11643 11403 11648 11649
s 216
= 1 11641
+ 216 0
s 11653
+ 7684 0
s 11655
= 11656 193
add0 216
law 11658
refl 11654
law 11660
subst 11657 11653 216 11659 11661
addS 216 0
law 11663
subst 11642 11654 11651 11662 11664
refl 11640
law 11666
subst 11652 11640 11651 11665 11667
= 10934 193
refl 11638
law 11670
subst 11669 193 216 10178 11671
subst 11639 11651 11640 11668 11672
subst 11639 11640 11403 11650 11673
* 11638 11567
refl 11675
law 11676
subst 11637 11638 11403 11674 11677
subst 10938 11568 11405 11635 11678
subst 10938 11405 10946 11565 11679
subst 10938 10946 10949 11402 11680
subst 10932 193 5 10933 11681
mp 10925 10926 11682
intro 11683
mp 10922 1474 11684
intro 11685
gen 11686
mp 196 10915 11687
intro 11688
dne 11689
intro 11690
gen 11691
mp 547 10913 11692
intro 11693
spec 198 1 1474
= 0 1
imp 11696 89
imp 483 11697
spec 189 0 1474
spec 11698 1 11699
mp 483 11700 1474
subst 3321 1 0 1474 3323
mp 11696 11701 11702
intro 11703
mp 192 11695 11704
intro 11705
gen 11706
mp 538 11694 11707
intro 11708
= 8 241
imp 11710 89
all 11711
imp 11712 89
imp 11713 522
imp 483 11714
all 11715
imp 11716 526
imp 11717 89
imp 11718 89
imp 483 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 534 11724
all 11725
= 8 0
imp 11727 89
all 11728
imp 11729 89
imp 11730 522
imp 483 11731
all 11732
imp 11733 200
imp 11734 89
imp 11735 89
imp 483 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
ind 534
= 59 168
imp 11743 89
all 11744
imp 11745 89
imp 11730 11746
imp 483 11747
all 11748
imp 102 89
imp 11749 11750
imp 11751 89
imp 11752 89
imp 220 11753
imp 11754 89
spec 11739 193 1474
mp 220 1474 10092
= 216 0
imp 11758 89
all 11759
imp 11760 89
spec 181 0 1474
imp 108 483
imp 479 11763
all 11764
spec 125 51 1474
spec 11765 1 11766
spec 11764 0 11767
mp 483 11768 1474
mp 11730 11769 1474
mp 11761 11762 11770
intro 11771
dne 11772
intro 11773
intro 11774
gen 11775
mp 11749 1474 11776
mp 102 11777 6070
intro 11778
mp 11752 11757 11779
intro 11780
mp 11755 11756 11781
intro 11782
mp 11741 11742 11783
= 8 743
imp 11785 89
all 11786
imp 11787 89
imp 11788 522
imp 483 11789
all 11790
imp 817 89
imp 11791 11792
imp 11793 89
imp 11794 89
imp 483 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
* 5 168
= 216 11801
imp 11802 89
all 11803
imp 11804 89
* 17 241
= 59 11806
imp 11807 89
all 11808
imp 11809 89
imp 11713 11810
imp 483 11811
all 11812
= 113 11801
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 11813 11818
imp 11819 89
imp 11820 89
imp 11805 11821
imp 11822 89
spec 11798 11380 1474
= 216 168
imp 11825 89
all 11826
imp 11827 89
spec 490 1 1474
spec 489 6 11829
mp 483 11830 1474
spec 220 5 1474
mp 11828 11831 11832
mp 11805 1474 11833
= 1 168
imp 11835 89
= 70 112
imp 11837 89
all 11838
imp 11839 89
= 70 148
imp 11841 89
all 11842
imp 11843 89
imp 11840 11844
spec 503 1 1474
spec 502 5 11846
spec 11845 168 11847
imp 563 615
imp 483 11849
spec 11850 1 1474
mp 483 11851 1474
spec 505 17 3273
spec 209 168 3271
mp 11713 11854 1474
mp 11836 11855 1474
mp 426 11853 11856
mp 518 11852 11857
mp 522 11848 11858
mp 11810 1474 11859
intro 11860
= 64 11801
spec 11808 5 1474
= 9515 11806
subst 3321 1 168 1474 3323
* 1 241
= 427 11866
spec 66 168 1474
spec 11867 5 11868
subst 11864 168 1 11865 11869
mp 11862 11863 11870
intro 11871
mp 11810 1474 11872
intro 11873
mp 11836 11861 11874
intro 11875
dne 11876
intro 11877
intro 11878
gen 11879
mp 11813 1474 11880
= 8 11801
imp 11882 89
all 11883
imp 11884 89
spec 5122 1 5123
spec 6975 11380 11886
mp 121 11887 1474
spec 513 1 1474
spec 512 6 11889
mp 11828 11890 11832
mp 11885 11888 11891
mp 11817 11881 11892
intro 11893
mp 11820 11834 11894
intro 11895
mp 11823 11824 11896
intro 11897
intro 11898
mp 121 1474 1474
intro 11900
intro 11901
mp 527 1474 11902
intro 11903
dne 11904
mp 121 11899 11905
intro 11906
mp 525 1474 1474
intro 11908
intro 11909
mp 527 1474 11910
intro 11911
dne 11912
mp 525 11907 11913
intro 11914
mp 528 1474 1474
intro 11916
intro 11917
mp 530 1474 11918
intro 11919
dne 11920
mp 528 11915 11921
intro 11922
mp 530 1474 5321
intro 11924
dne 11925
mp 483 11923 11926
intro 11927
mp 531 11928 1474
mp 11800 1474 11929
intro 11930
gen 11931
mp 533 1474 11932
intro 11933
dne 11934
intro 11935
gen 11936
mp 11726 11784 11937
gen 11938
mp 536 11709 11939
intro 11940
+ 7519 1
= 11942 69
imp 11943 89
all 11944
imp 11945 89
= 25 7519
imp 11947 89
all 11948
imp 11949 89
= 113 8372
imp 11951 89
all 11952
imp 11953 89
+ 8372 1
= 11955 5
imp 11956 89
all 11957
imp 11958 89
imp 11959 121
imp 11954 11960
spec 6976 7516 6977
spec 11961 59 11962
= 5 7516
spec 6816 7516 6817
= 1 7519
refl 7516
law 11967
subst 11966 7516 5 7542 11968
mp 11964 11965 11969
mp 11950 11963 11970
= 11955 148
imp 11972 89
all 11973
imp 11974 89
imp 483 11975
imp 9211 11976
= 147 8383
imp 11978 89
all 11979
imp 11980 89
imp 108 11981
imp 7026 11982
all 11983
= 4834 112
imp 11985 89
all 11986
imp 11987 89
* 248 17
+ 11989 1
= 11990 148
imp 11991 89
all 11992
imp 11993 89
imp 108 11994
imp 11988 11995
all 11996
all 11997
spec 157 5 1474
spec 11998 5 11999
spec 11984 51 12000
spec 11977 1 12001
mp 5356 12002 5358
mp 483 12003 1474
mp 11946 11971 12004
intro 12005
gen 12006
gen 12007
mp 514 11941 12008
intro 12009
+ 10129 1
= 12011 10127
imp 12012 89
all 12013
imp 12014 89
= 8250 18
imp 12016 89
all 12017
imp 12018 89
imp 12019 6973
all 12020
spec 166 5 1474
spec 12021 1 12022
spec 164 51 12023
= 169 10127
imp 12025 89
all 12026
imp 12027 89
= 12011 168
imp 12029 89
all 12030
imp 12031 89
+ 8535 1
= 12033 241
imp 12034 89
all 12035
imp 12036 89
= 12033 5
imp 12038 89
all 12039
imp 12040 89
imp 5414 12041
imp 12037 12042
+ 7697 1
= 12044 17
imp 12045 89
all 12046
imp 12047 89
= 12044 5
imp 12049 89
all 12050
imp 12051 89
imp 108 12052
imp 12048 12053
all 12054
spec 125 10127 1474
spec 12055 6 12056
spec 12043 10159 12057
= 10127 6
imp 10131 12041
spec 110 10127 1474
spec 12060 6 12061
refl 6
law 12063
subst 11835 6 7684 10148 12064
subst 10131 7684 6 12065 10128
mp 12059 12062 12066
mp 12032 12058 12067
= 7 10127
imp 12069 89
all 12070
imp 12071 89
= 258 168
imp 12073 89
all 12074
imp 12075 89
imp 186 5414
imp 12076 12077
spec 5423 193 5424
spec 12078 10159 12079
mp 173 12080 1474
= 193 10159
imp 10158 186
spec 110 193 1474
spec 12083 10159 12084
subst 10162 10159 216 10161 10176
subst 10158 216 10159 12086 10178
mp 12082 12085 12087
mp 12072 12081 12088
mp 12028 12068 12089
mp 12015 12024 12090
intro 12091
gen 12092
gen 12093
mp 507 12010 12094
intro 12095
= 8029 548
imp 12097 89
all 12098
imp 12099 89
* 112 64
= 12101 69
spec 12098 64 1474
* 127 8182
= 12104 1
* 492 5
* 8383 17
= 12107 9515
refl 12106
law 12109
subst 12108 492 17 1474 12110
= 1 12107
spec 8892 1 8893
spec 8418 5 12113
subst 12112 12106 12101 12114 12110
subst 12105 12106 69 12111 12115
mp 12102 12103 12116
intro 12117
mp 12100 1474 12118
intro 12119
gen 12120
mp 495 1474 12121
intro 12122
dne 12123
intro 12124
gen 12125
gen 12126
gen 12127
mp 504 12096 12128
intro 12129
+ 9687 1
= 12131 69
imp 12132 89
all 12133
imp 12134 89
= 216 9687
imp 12136 89
all 12137
imp 12138 89
= 12131 5
imp 12140 89
all 12141
imp 12142 89
imp 12143 483
imp 12139 12144
spec 11765 9687 11766
spec 12145 59 12146
= 51 9687
= 51 1
imp 12149 483
spec 110 51 1474
spec 12150 9687 12151
= 1 9687
refl 9687
law 12154
subst 12153 9687 51 9702 12155
mp 12148 12152 12156
mp 12139 12147 12157
= 12131 148
imp 12159 89
all 12160
imp 12161 89
imp 483 12162
imp 677 12163
= 7045 8383
imp 12165 89
all 12166
imp 12167 89
imp 108 12168
imp 559 12169
all 12170
spec 7060 5 7061
spec 12171 51 12172
spec 12164 1 12173
mp 479 12174 1474
mp 483 12175 1474
mp 12135 12158 12176
intro 12177
intro 12178
gen 12179
gen 12180
mp 491 12130 12181
intro 12182
imp 455 89
all 12184
= 6088 17
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 798 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
* 193 5
spec 439 12196 1474
spec 12195 17 12197
imp 806 89
all 12199
imp 12200 89
spec 12199 1 1474
imp 6095 806
* 580 1
+ 12204 5
= 12205 374
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 2488 12210
imp 12211 89
imp 12212 2497
all 12213
= 448 379
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 446 12219
imp 12220 89
= 379 457
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 446 12226
imp 12227 89
imp 12221 12228
all 12229
all 12230
spec 468 112 1474
spec 12231 17 12232
spec 12214 5 12233
spec 12203 1 12234
mp 455 12235 1474
mp 464 12202 12236
intro 12237
mp 12201 1474 12238
intro 12239
gen 12240
mp 12185 12198 12241
intro 12242
dne 12243
gen 12244
gen 12245
gen 12246
mp 475 12183 12247
intro 12248
mp 454 1474 6211
intro 12250
dne 12251
mp 446 1474 12252
mp 452 1474 1474
intro 12254
intro 12255
mp 454 1474 12256
intro 12257
dne 12258
spec 252 1 1474
= 248 1
= 1 6224
subst 12262 448 127 1474 6235
subst 12261 448 457 6236 12263
mp 458 12260 12264
intro 12265
mp 254 1474 12266
intro 12267
gen 12268
mp 451 12259 12269
intro 12270
dne 12271
mp 461 12253 12272
intro 12273
intro 12274
gen 12275
gen 12276
gen 12277
gen 12278
mp 469 12249 12279
intro 12280
= 428 168
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 426 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 438 12291
all 12292
= 7 168
imp 12294 89
all 12295
imp 12296 89
+ 10916 5
= 12298 0
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12297 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
ind 438
+ 58 0
= 12310 0
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 220 12315
imp 12316 89
spec 12306 0 1474
* 193 0
+ 12319 0
= 12320 0
spec 12312 0 1474
* 6 0
+ 12323 0
= 12324 1
mul0 193
law 12326
add0 12319
law 12328
subst 12325 12319 0 12327 12329
mp 12321 12322 12330
intro 12331
mp 12314 11757 12332
intro 12333
mp 12317 12318 12334
intro 12335
mp 12308 12309 12336
+ 753 5
= 12338 241
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 9185 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
mp 432 1474 1474
intro 12349
intro 12350
mp 434 1474 12351
intro 12352
dne 12353
+ 6276 5
= 12355 743
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 1353 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
= 6 241
imp 12366 89
s 168
+ 12368 1
= 12369 743
imp 12370 89
all 12371
imp 12372 89
+ 753 168
= 12374 241
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
spec 12363 6 1474
imp 10126 89
= 3154 5
imp 12384 89
all 12385
imp 12386 89
imp 12383 12387
imp 5414 12388
spec 210 6 1474
spec 12389 241 12390
mp 5364 12391 1474
mp 12367 12392 1474
mp 12373 1474 12393
+ 427 6
= 12395 168
spec 12376 1 1474
+ 750 168
= 12398 1
s 428
s 6258
= 12401 193
refl 12400
law 12403
subst 12402 428 17 1474 12404
addS 427 5
law 12406
subst 12399 12400 168 12405 12407
mp 12396 12397 12408
intro 12409
mp 12378 12394 12410
intro 12411
mp 12381 12382 12412
intro 12413
mp 12365 1474 12414
intro 12415
+ 753 0
= 12417 241
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 7034 12422
imp 12423 89
spec 12363 0 1474
spec 220 112 1474
mp 7034 1474 12426
* 241 193
+ 12428 0
= 12429 168
spec 12419 193 1474
+ 6705 0
= 12432 1
+ 427 241
= 6545 1
+ 64 1
+ 64 168
= 12436 12437
= 1 743
subst 11835 6 241 1474 12064
refl 241
law 12441
subst 12439 241 6 12440 12442
+ 58 6
refl 12444
law 12445
subst 12438 6 241 12443 12446
subst 12435 12395 168 12408 12447
mulS 241 1
law 12449
add0 12428
law 12451
subst 12433 12428 12434 12450 12452
subst 12433 12434 168 12448 12453
mp 12430 12431 12454
intro 12455
mp 12421 12427 12456
intro 12457
mp 12424 12425 12458
intro 12459
mp 12365 1474 12460
intro 12461
mp 12367 12416 12462
intro 12463
dne 12464
mp 12365 1474 12465
intro 12466
gen 12467
mp 431 12354 12468
intro 12469
dne 12470
intro 12471
mp 434 1474 6434
intro 12473
dne 12474
mp 426 12472 12475
mp 12348 1474 12476
intro 12477
gen 12478
mp 437 1474 12479
intro 12480
dne 12481
intro 12482
gen 12483
mp 12293 12337 12484
gen 12485
mp 440 12281 12486
intro 12487
= 0 229
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 227 12493
imp 12494 89
= 0 250
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 247 12500
imp 12501 89
* 1880 1880
+ 12503 248
s 12504
* 12505 374
s 12506
= 7 12507
imp 12508 89
all 12509
imp 12510 89
* 1 12507
+ 12512 5
= 379 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12511 12518
imp 12519 89
= 0 312
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 310 12525
imp 12526 89
imp 12527 89
imp 12520 12528
imp 12529 89
imp 12530 89
imp 12502 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 240 12539
all 12540
imp 12541 89
imp 12495 12542
imp 12543 89
imp 12544 89
imp 12495 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
spec 417 0 1474
* 51 0
s 12552
= 216 12553
imp 12554 89
all 12555
imp 12556 89
* 1 12553
+ 12558 0
= 0 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12557 12564
imp 12565 89
* 241 0
s 12567
= 169 12568
imp 12569 89
all 12570
imp 12571 89
* 1 12568
+ 12573 17
= 0 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12572 12579
imp 12580 89
* 304 0
s 12582
= 303 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 18
= 0 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
imp 12596 89
imp 980 12597
imp 12598 89
imp 12599 89
imp 12581 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 240 12608
all 12609
imp 12610 89
imp 12566 12611
imp 12612 89
imp 12613 89
imp 12566 12614
imp 12615 89
spec 12548 0 1474
spec 220 12552 1474
mp 12557 1474 12618
* 0 12553
+ 12620 0
= 0 12621
spec 12561 0 1474
= 1 12621
= 12621 1
+ 0 0
add0 0
law 12627
= 12621 10164
= 12620 1
* 0 51
spec 49 51 1474
= 12620 48
= 12553 193
mul0 51
law 12635
refl 12553
law 12637
subst 12634 12552 0 12636 12638
refl 12620
law 12640
subst 12633 12553 51 12639 12641
subst 12630 12631 0 12632 12642
refl 12621
law 12644
subst 12629 12620 0 12643 12645
subst 12625 12626 0 12628 12646
subst 12624 12621 0 12647 12645
mp 12622 12623 12648
intro 12649
mp 12563 12619 12650
intro 12651
mp 12566 1474 12652
mp 12610 12653 9173
intro 12654
mp 12613 12653 12655
intro 12656
mp 12616 12617 12657
intro 12658
mp 12550 12551 12659
intro 12660
gen 12661
gen 12662
gen 12663
mp 422 12488 12664
intro 12665
* 284 927
s 12667
= 7 12668
imp 12669 89
all 12670
imp 12671 89
* 1 12668
+ 12673 5
= 285 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12672 12679
imp 12680 89
imp 12681 320
imp 12682 89
imp 12683 89
imp 257 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 1865 12692
all 12693
imp 12694 89
imp 1861 12695
imp 12696 89
imp 12697 89
imp 236 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 12528
imp 12707 89
imp 12708 89
imp 12502 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 240 12717
all 12718
imp 12719 89
imp 12495 12720
imp 12721 89
imp 12722 89
imp 12495 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
spec 368 0 1474
imp 1222 12597
imp 12730 89
imp 12731 89
imp 12581 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 240 12740
all 12741
imp 12742 89
imp 12566 12743
imp 12744 89
imp 12745 89
imp 12566 12746
imp 12747 89
spec 12726 0 1474
mp 12742 12653 9173
intro 12750
mp 12745 12653 12751
intro 12752
mp 12748 12749 12753
intro 12754
mp 12728 12729 12755
intro 12756
gen 12757
gen 12758
gen 12759
mp 373 12666 12760
intro 12761
imp 97 220
spec 175 0 1474
spec 12763 1 12764
mp 97 12765 9167
gen 12766
mp 221 12762 12767
intro 12768
spec 5423 1 5424
spec 9161 5 12770
spec 5796 1 5797
mp 108 12772 1474
mp 187 12773 1474
mp 186 12771 12774
mp 204 12775 1474
mp 5405 5406 12776
intro 12777
dne 12778
intro 12779
intro 12780
gen 12781
gen 12782
mp 215 12769 12783
intro 12784
mp 192 11695 1474
= 744 112
imp 12787 89
all 12788
imp 12789 89
spec 12788 1 1474
+ 743 5
= 12792 1
= 1 133
refl 135
law 12795
subst 12794 135 17 1474 12796
subst 7333 17 135 12797 7340
= 12792 128
+ 51 5129
+ 112 193
+ 127 6
= 1 12802
= 12802 1
+ 112 216
+ 127 7684
= 12806 1
+ 51 113
+ 51 4939
= 12809 216
spec 7922 1 7923
refl 12808
law 12812
subst 12810 113 5129 12811 12813
+ 127 216
+ 51 128
= 12815 12816
spec 7934 51 7935
spec 12817 1 12818
subst 12807 12808 12800 12814 12819
= 12802 128
refl 12801
law 12822
subst 12821 193 216 10178 12823
subst 12804 12805 12800 12820 12824
subst 12803 12801 12800 12825 12823
+ 8327 1
+ 7665 5
= 12828 1
+ 7665 1
= 12830 12816
spec 9562 112 9563
spec 12831 1 12832
subst 12829 12808 12800 12814 12833
= 12792 13
refl 258
law 12836
subst 12835 241 8327 8553 12837
subst 12793 12827 12800 12834 12838
subst 12793 12800 12801 12826 12839
subst 12799 193 5 10933 12840
subst 12793 135 17 12798 12841
mp 9156 12791 12842
intro 12843
mp 12790 1474 12844
intro 12845
gen 12846
mp 196 12786 12847
intro 12848
dne 12849
mp 9159 1474 12850
intro 12851
= 112 1
= 112 113
= 1 8539
refl 10134
law 12856
subst 12855 10134 17 10550 12857
subst 12854 0 1 11702 12858
subst 12853 25 5 1474 12859
mp 37 1474 12860
intro 12861
dne 12862
mp 9159 1474 12863
intro 12864
mp 192 12852 12865
intro 12866
dne 12867
mp 9159 1474 12868
intro 12869
gen 12870
mp 107 1474 12871
intro 12872
dne 12873
intro 12874
intro 12875
gen 12876
gen 12877
mp 211 12785 12878
intro 12879
imp 186 89
= 8 168
imp 12882 89
all 12883
imp 12884 89
imp 12881 12885
all 12886
imp 206 12887
all 12888
imp 97 89
imp 12890 11730
all 12891
ind 206
mp 97 1474 9167
intro 12894
dne 12895
intro 12896
gen 12897
mp 12892 12893 12898
= 25 241
imp 12900 89
all 12901
imp 12902 89
spec 175 1 1474
spec 174 17 12904
imp 11792 563
spec 12906 1 1474
= 744 6
imp 12908 89
all 12909
imp 12910 89
imp 817 12911
spec 175 17 1474
spec 12912 1 12913
mp 121 12914 1474
subst 3202 193 5 10933 12915
mp 9159 1474 12916
intro 12917
mp 526 12907 12918
mp 518 12905 12919
subst 11788 193 5 10933 12920
mp 12903 1474 12921
intro 12922
gen 12923
mp 196 12786 12924
intro 12925
dne 12926
mp 12885 1474 12927
intro 12928
spec 97 6 1474
subst 11713 0 1 11702 12930
mp 12885 1474 12931
intro 12932
mp 192 12929 12933
intro 12934
dne 12935
intro 12936
gen 12937
intro 12938
gen 12939
mp 12889 12899 12940
mp 207 12880 12941
intro 12942
= 193 0
imp 12944 89
= 6 193
imp 12946 89
all 12947
imp 12948 89
imp 12945 12949
imp 198 12950
all 12951
= 0 0
imp 12953 89
= 0 193
imp 12955 89
all 12956
imp 12957 89
imp 12954 12958
ind 198
refl 0
law 12961
mp 12953 1474 12962
intro 12963
dne 12964
intro 12965
mp 12959 12960 12966
= 193 193
spec 12947 1 1474
refl 193
law 12970
mp 12968 12969 12971
intro 12972
intro 12973
intro 12974
gen 12975
mp 12952 12967 12976
mp 199 12943 12977
intro 12978
mp 186 12771 1474
spec 110 1 1474
spec 109 5 12981
subst 5827 5 1 1474 5829
mp 3321 12982 12983
mp 204 12980 12984
mp 5405 5406 12985
intro 12986
intro 12987
gen 12988
gen 12989
mp 190 12979 12990
intro 12991
nz 1
law 12993
+ 5 193
= 12995 10132
+ 1 6
= 12997 10164
= 6 0
imp 12998 12999
+ 1 168
= 13001 13
= 168 5
imp 13002 13003
all 13004
spec 46 193 1474
spec 13005 0 13006
spec 13000 5 13007
+ 17 6
= 13009 1
= 1 10134
refl 10132
law 13012
subst 13011 10132 5 10138 13013
subst 10110 5 10132 13014 1474
+ 17 7684
= 13016 1
+ 17 216
= 13018 10120
spec 7775 51 7776
spec 13019 1 13020
subst 13017 9019 10107 10118 13021
= 13009 25
refl 12995
law 13024
subst 13023 193 216 10178 13025
subst 13010 9018 10107 13022 13026
subst 13010 10107 7 10153 13027
subst 13010 7 10132 13015 13028
mp 12996 13008 13029
mp 12944 12994 13030
mp 89 1474 13031
intro 13032
gen 13033
mp 179 1474 13034
intro 13035
dne 13036
intro 13037
gen 13038
mp 182 12992 13039
intro 13040
spec 12074 1 1474
+ 241 5
= 13043 193
= 1 135
refl 25
law 13046
subst 13045 25 5 1474 13047
subst 5827 5 25 13048 5829
= 13043 1
+ 51 42
s 25
= 1 3064
= 3064 1
+ 42 51
+ 5 112
+ 13056 51
= 13057 1
+ 1 10111
spec 9020 17 9022
+ 1 10129
+ 5 8535
= 13062 8
refl 13061
law 13064
subst 13063 10129 10111 10545 13065
+ 13056 1
= 13067 7773
spec 22 17 7465
spec 13068 51 13069
subst 13058 13061 13059 13066 13070
subst 13058 13059 13051 13060 13071
s 42
= 1 13057
+ 42 0
s 13075
+ 13056 0
s 13077
= 13078 193
add0 42
law 13080
refl 13076
law 13082
subst 13079 13075 42 13081 13083
addS 42 0
law 13085
subst 13058 13076 13073 13084 13086
refl 13055
law 13088
subst 13074 13055 13073 13087 13089
= 3064 193
spec 5130 1 5131
refl 13052
law 13093
subst 13091 25 42 13092 13094
subst 13054 13073 13055 13090 13095
subst 13054 13055 13051 13072 13096
subst 13053 13052 13051 13097 13094
+ 8327 5
= 13099 1
+ 51 135
= 13101 216
refl 10120
law 13103
subst 13102 25 42 13092 13104
= 12827 12808
spec 9562 17 9563
spec 13106 1 13107
subst 13100 10120 13051 13105 13108
= 13043 13
refl 169
law 13111
subst 13110 168 10111 10560 13112
subst 13050 10119 13051 13109 13113
subst 13050 13051 13052 13098 13114
subst 13044 25 5 13049 13115
mp 170 13042 13116
intro 13117
mp 12076 1474 13118
intro 13119
gen 13120
mp 107 1474 13121
intro 13122
dne 13123
intro 13124
gen 13125
gen 13126
mp 176 13041 13127
intro 13128
spec 130 1 1474
+ 113 5
= 13131 18
= 8250 113
= 4939 112
imp 13133 13134
= 4782 8
= 4781 5
imp 13136 13137
all 13138
spec 40 113 1474
spec 13139 17 13140
spec 13135 5 13141
+ 4939 17
= 13143 1
+ 1 13056
+ 133 5
= 1 13146
= 13146 1
+ 17 127
+ 13149 5
= 13150 1
+ 5 5129
spec 32 112 7791
+ 17 4939
= 13154 25
refl 7773
law 13156
subst 13155 113 5129 12811 13157
+ 13149 1
+ 17 128
= 13159 13160
spec 7422 112 7423
spec 13161 1 13162
subst 13151 7773 13152 13158 13163
subst 13151 13152 13145 13153 13164
= 13146 13
spec 7922 5 7923
refl 159
law 13168
subst 13166 135 13056 13167 13169
subst 13148 13067 13145 13165 13170
subst 13147 159 13145 13171 13169
+ 5129 5
+ 5 127
+ 13174 17
= 13175 1
+ 1 135
+ 5 133
= 13178 8
refl 13177
law 13180
subst 13179 135 13056 13167 13181
+ 13174 1
= 13183 7943
spec 22 112 7465
spec 13184 5 13185
subst 13176 13177 13145 13182 13186
= 13143 42
refl 13131
law 13189
subst 13188 113 5129 12811 13190
subst 13144 13173 13145 13187 13191
subst 13144 13145 159 13172 13192
subst 13144 159 18 1474 13193
mp 13132 13142 13194
mp 114 13130 13195
intro 13196
mp 132 1474 13197
intro 13198
gen 13199
mp 162 1474 13200
intro 13201
dne 13202
intro 13203
gen 13204
gen 13205
gen 13206
mp 167 13129 13207
intro 13208
* 248 112
+ 13210 1
= 13211 146
imp 13212 89
all 13213
imp 13214 89
* 374 127
+ 13216 1
= 13217 13210
imp 13218 89
all 13219
imp 13220 89
+ 8158 8029
+ 13210 13222
= 13223 146
spec 13219 13222 1474
+ 8183 64
+ 13216 13226
= 13227 8676
= 1 7304
refl 659
law 13230
subst 13229 659 127 1474 13231
subst 6226 127 659 13232 6228
* 7304 5
+ 8183 13234
+ 13216 13235
* 7304 1
= 13236 13237
= 1 4939
refl 113
law 13240
subst 13239 113 17 1474 13241
subst 7333 17 113 13242 7340
= 13236 1
+ 8158 8298
+ 7346 13245
+ 64 13246
* 659 113
* 7304 4939
= 1 13249
= 13249 1
+ 5 248
* 13252 5129
+ 17 374
* 13254 13174
= 13255 1
+ 64 8158
+ 7346 8298
+ 13257 13258
+ 8182 8183
* 127 374
+ 7365 13261
+ 13260 13262
= 13263 1
+ 8158 13258
+ 64 13265
+ 8183 13262
+ 8182 13267
= 13268 8201
+ 8183 7392
+ 7365 9547
= 13270 13271
spec 10604 7346 10605
spec 13272 8298 13273
refl 13266
law 13275
subst 13269 13265 13246 13274 13276
+ 13260 1
+ 8182 9547
= 13278 13279
spec 8318 8158 8319
spec 13280 13258 13281
subst 13264 13266 13247 13277 13282
* 5 5129
* 248 5129
+ 13284 13285
* 17 13174
* 374 13174
+ 13287 13288
= 13289 1
+ 13257 13285
+ 13260 13288
= 13292 13278
= 13288 1
+ 7681 13210
+ 8002 13216
= 13296 1
+ 7346 13210
+ 7365 13216
= 13299 7392
spec 8009 112 8010
refl 13298
law 13302
subst 13300 13210 8298 13301 13303
+ 1 13216
= 13296 13305
refl 13295
law 13307
subst 13306 7681 7346 8011 13308
subst 13297 13298 13258 13304 13309
* 374 8
+ 8002 8008
= 13311 13312
* 379 8
* 379 5
+ 13315 10748
= 13314 13316
all 13317
spec 74 248 1474
spec 13318 1 13319
spec 13313 112 13320
subst 13294 13295 13258 13310 13321
refl 13291
law 13323
subst 13293 13285 13258 13322 13324
+ 1 13288
= 13289 13326
= 13287 1
+ 59 8158
+ 69 8183
= 13330 10424
refl 13329
law 13332
subst 13331 59 64 9607 13333
spec 7533 1 7534
spec 72 112 13335
subst 13328 13329 13257 13334 13336
refl 13286
law 13338
subst 13327 13284 13257 13337 13339
subst 13290 13291 13259 13325 13340
* 13254 1
+ 70 8008
= 13342 13343
* 135 1
+ 492 59
= 13345 13346
all 13347
spec 80 5 1474
spec 13348 248 13349
spec 13344 5129 13350
subst 13256 13286 13259 13341 13351
subst 13256 13259 13247 13283 13352
* 13252 113
* 13254 4939
= 13355 13342
refl 13354
law 13357
subst 13356 113 5129 12811 13358
* 1 4939
= 13249 13360
spec 7627 5 7628
refl 13248
law 13363
subst 13361 659 13252 13362 13364
subst 13251 13354 13253 13359 13365
subst 13251 13253 13247 13353 13366
subst 13250 13248 13247 13367 13364
+ 7346 8158
+ 64 13369
+ 8298 13370
+ 7365 8183
+ 8182 13372
+ 13261 13373
= 13374 1
+ 8298 13369
+ 64 13376
+ 13261 13372
+ 8182 13378
= 13379 8201
= 13378 1
+ 8298 8158
+ 7346 13382
+ 13261 8183
+ 7365 13384
= 13385 7392
+ 13261 1
+ 1 13261
= 13387 13388
spec 15 8298 1474
spec 13389 8158 13390
refl 13383
law 13392
subst 13386 13382 13245 13391 13393
+ 13261 7392
+ 7365 13387
= 13395 13396
* 248 379
+ 13398 8
+ 13398 1
+ 5 13400
= 13399 13401
all 13402
spec 34 8298 1474
spec 13403 7346 13404
spec 13397 8158 13405
subst 13381 13383 13246 13394 13406
refl 13377
law 13408
subst 13380 13376 13246 13407 13409
+ 13261 8201
+ 8182 13387
= 13411 13412
spec 13403 64 13404
spec 13413 13369 13414
subst 13375 13377 13247 13410 13415
* 659 1
+ 8158 13417
+ 8298 13418
+ 13261 13235
= 13420 13387
= 13235 1
+ 64 7346
+ 8158 13423
+ 8182 7365
+ 8183 13425
= 13426 1
+ 8158 7346
+ 64 13428
+ 8183 7365
+ 8182 13430
= 13431 8201
spec 10425 7346 10426
refl 13429
law 13434
subst 13432 13428 13369 13433 13435
+ 8183 8201
= 13437 13279
spec 10604 64 10605
spec 13438 7346 13439
subst 13427 13429 13370 13436 13440
= 13235 9547
= 13234 1
* 13252 1
* 13254 5
= 13445 1
+ 59 7681
+ 69 8002
= 13448 1
+ 64 7681
+ 8182 8002
= 13451 8201
refl 13450
law 13453
subst 13452 7681 7346 8011 13454
= 13448 8015
refl 13447
law 13457
subst 13456 59 64 9607 13458
subst 13449 13450 13423 13455 13459
spec 13344 1 13350
subst 13446 13447 13423 13460 13461
= 13234 64
refl 13417
law 13464
subst 13463 659 13252 13362 13465
subst 13443 13444 13423 13462 13466
refl 13418
law 13468
subst 13442 13417 13423 13467 13469
subst 13422 13424 13370 13441 13470
refl 13419
law 13472
subst 13421 13418 13370 13471 13473
+ 1 13235
= 13236 13475
+ 13210 13418
refl 13477
law 13478
subst 13476 13210 8298 13301 13479
subst 13244 13419 13371 13474 13480
subst 13244 13371 13247 13416 13481
subst 13244 13247 13248 13368 13482
subst 13238 113 17 13243 13483
subst 13228 659 127 13233 13484
mp 13224 13225 13485
intro 13486
mp 13221 1474 13487
intro 13488
gen 13489
mp 116 1474 13490
intro 13491
dne 13492
mp 13215 1474 13493
intro 13494
gen 13495
mp 131 1474 13496
intro 13497
dne 13498
intro 13499
intro 13500
gen 13501
gen 13502
gen 13503
gen 13504
mp 158 13209 13505
intro 13506
+ 1880 1
= 13508 133
imp 13509 89
all 13510
imp 13511 89
+ 374 127
+ 13513 1
= 13514 1880
imp 13515 89
all 13516
imp 13517 89
+ 1880 8
= 13519 133
spec 13516 8 1474
+ 13513 18
= 13522 5129
+ 7304 1
= 13522 13524
= 13522 1
+ 112 248
+ 5 13527
+ 1 13528
+ 659 113
+ 7304 4939
= 1 13531
= 13531 1
+ 13252 5129
+ 13254 13174
= 13535 1
+ 1 13527
+ 5 13537
spec 32 13527 7791
+ 248 5129
+ 5 13540
+ 374 13174
+ 17 13542
= 13543 25
= 13542 1
+ 1 1880
+ 5 13513
= 13547 8
spec 7627 112 7628
refl 13546
law 13550
subst 13548 1880 13527 13549 13551
+ 374 8
+ 5 4846
= 13553 13554
+ 379 8
+ 5 4861
= 13556 13557
all 13558
spec 34 248 1474
spec 13559 1 13560
spec 13555 112 13561
subst 13545 13546 13537 13552 13562
refl 13541
law 13564
subst 13544 13540 13537 13563 13565
+ 13254 1
+ 17 4846
= 13567 13568
spec 7422 248 7423
spec 13569 5129 13570
subst 13536 13541 13538 13566 13571
subst 13536 13538 13529 13539 13572
+ 13252 113
+ 13254 4939
= 13575 13567
refl 13574
law 13577
subst 13576 113 5129 12811 13578
+ 1 4939
= 13531 13580
refl 13530
law 13582
subst 13581 659 13252 13362 13583
subst 13533 13574 13534 13579 13584
subst 13533 13534 13529 13573 13585
subst 13532 13530 13529 13586 13583
+ 13527 13
+ 127 374
+ 13589 7474
= 13590 1
+ 1 13252
+ 112 13592
+ 5 13254
+ 127 13594
= 13595 1
+ 112 13252
+ 1 13597
+ 127 13254
+ 5 13599
= 13600 8
+ 127 25
= 13602 13160
spec 7934 5 7935
spec 13603 248 13604
refl 13598
law 13606
subst 13601 13597 13528 13605 13607
spec 7944 13252 7945
subst 13596 13598 13529 13608 13609
+ 248 13
+ 112 13611
+ 374 7474
+ 127 13613
= 13614 128
= 13613 1
+ 1 659
+ 5 7304
= 13618 8
refl 13617
law 13620
subst 13619 659 13252 13362 13621
spec 13555 5 13561
subst 13616 13617 13592 13622 13623
refl 13612
law 13625
subst 13615 13611 13592 13624 13626
+ 13589 1
+ 127 4846
= 13628 13629
+ 659 1
= 13631 7931
all 13632
spec 23 112 1474
spec 13633 248 13634
spec 13630 13 13635
subst 13591 13612 13593 13627 13636
subst 13591 13593 13529 13610 13637
+ 13527 8
+ 13589 18
= 13640 13628
refl 13639
law 13642
subst 13641 8 13 7733 13643
+ 1 18
= 13522 13645
refl 13519
law 13647
subst 13646 1880 13527 13549 13648
subst 13526 13639 13588 13644 13649
subst 13526 13588 13529 13638 13650
subst 13526 13529 13530 13587 13651
subst 13525 113 17 13243 13652
subst 13523 659 127 13233 13653
mp 13520 13521 13654
intro 13655
mp 13518 1474 13656
intro 13657
gen 13658
mp 116 1474 13659
intro 13660
dne 13661
mp 13512 1474 13662
intro 13663
gen 13664
mp 131 1474 13665
intro 13666
dne 13667
intro 13668
intro 13669
gen 13670
gen 13671
gen 13672
gen 13673
mp 145 13507 13674
intro 13675
= 7942 17
spec 11986 8 1474
+ 248 18
= 13679 1
= 13679 13
= 1 4781
subst 13682 4939 112 1474 4946
refl 112
law 13684
subst 9350 112 4939 13683 13685
+ 1 13174
+ 4781 5
= 1 13688
= 13688 1
+ 5126 5
= 13691 1
+ 5 6260
spec 32 127 7791
+ 17 659
= 13695 25
spec 7698 1 7699
refl 7943
law 13698
subst 13696 128 6260 13697 13699
+ 5126 1
+ 17 4834
= 13701 13702
spec 7422 127 7423
spec 13703 1 13704
subst 13692 7943 13693 13700 13705
subst 13692 13693 13687 13694 13706
= 13688 13
spec 7698 5 7699
refl 8250
law 13710
subst 13708 4939 13174 13709 13711
subst 13690 13183 13687 13707 13712
subst 13689 8250 13687 13713 13711
+ 127 13
+ 248 7474
= 13716 1
+ 5 4781
= 13718 8
refl 13580
law 13720
subst 13719 4939 13174 13709 13721
all 13555
spec 34 127 1474
spec 13723 1 13724
spec 7933 5 13725
subst 13717 13580 13687 13722 13726
= 13679 4834
refl 7942
law 13729
subst 13728 8 13 7733 13730
subst 13680 13715 13687 13727 13731
subst 13680 13687 8250 13714 13732
subst 13681 4939 112 13686 13733
subst 13680 113 17 13243 13734
mp 13677 13678 13735
intro 13736
mp 11988 1474 13737
intro 13738
gen 13739
mp 116 1474 13740
intro 13741
dne 13742
mp 6973 1474 13743
intro 13744
gen 13745
mp 116 1474 13746
intro 13747
dne 13748
intro 13749
intro 13750
gen 13751
gen 13752
gen 13753
mp 126 13676 13754
intro 13755
= 10132 1
spec 106 0 1474
= 10134 1
subst 13759 5 1 1474 10138
mp 13757 13758 13760
intro 13761
intro 13762
gen 13763
gen 13764
mp 111 13756 13765
intro 13766
= 10159 193
spec 100 51 1474
= 1 6
subst 13770 193 216 10178 12971
subst 10163 216 193 13771 10161
mp 13768 13769 13772
intro 13773
gen 13774
mp 103 13767 13775
intro 13776
spec 95 1 1474
spec 3 1 1474
mp 3 13778 13779
intro 13780
gen 13781
mp 98 13777 13782
intro 13783
= 10164 1
spec 90 0 1474
mp 13785 13786 10168
intro 13787
gen 13788
mp 93 13784 13789
intro 13790
* 69 193
* 5 193
* 17 13793
= 13792 13794
imp 84 13795
all 13796
* 59 0
* 1 0
* 5 13799
= 13798 13800
ind 84
* 69 0
= 13803 1
* 5 0
* 17 0
= 13806 70
= 1 13805
mul0 1
law 13809
refl 13799
law 13811
subst 13808 13799 0 13810 13812
refl 13805
law 13814
subst 13807 0 13799 13813 13815
= 1 13806
mul0 5
law 13818
subst 13817 13805 0 13819 13815
subst 11696 13805 13800 13816 13820
mul0 59
law 13822
subst 13804 0 13800 13821 13823
mp 13801 13802 13824
* 548 6
= 13826 1
+ 82 69
* 548 5
+ 13829 548
= 13830 1
+ 83 69
+ 10855 548
= 13833 1
+ 59 5
* 17 13835
+ 69 17
* 112 13837
= 13838 492
* 17 6
= 1 13840
mulS 5 1
law 13842
refl 13793
law 13844
subst 13841 13793 13835 13843 13845
refl 13836
law 13847
subst 13839 13835 13793 13846 13848
= 1 13838
+ 69 1
* 112 13851
+ 10855 492
= 13852 13853
spec 8386 59 8387
spec 13854 5 13855
subst 13850 13836 13832 13856 13848
subst 13834 13836 13794 13849 13857
= 13830 9912
refl 13828
law 13860
subst 13859 82 83 1474 13861
subst 13831 13832 13794 13858 13862
mulS 69 1
law 13864
subst 13827 13828 13794 13863 13865
intro 13866
gen 13867
mp 13797 13825 13868
gen 13869
gen 13870
mp 87 13791 13871
intro 13872
* 2543 5
= 13874 1
* 1 18
* 5 2543
= 13877 1
+ 9515 64
+ 8158 8182
= 13880 1
+ 70 64
+ 148 8182
+ 148 1
= 13883 13884
spec 66 1 1474
spec 65 5 13886
refl 13882
law 13888
subst 13885 64 59 13887 13889
+ 1 8182
= 13880 13891
spec 65 17 13886
refl 13879
law 13894
subst 13892 9515 70 13893 13895
subst 13881 13882 77 13890 13896
* 5 113
+ 8158 59
= 13898 13899
spec 73 17 7570
spec 13900 5 13901
subst 13878 13879 77 13897 13902
* 2543 1
* 1 2543
= 13904 13905
spec 66 18 1474
spec 13906 1 13907
subst 13875 13876 77 13903 13908
gen 13909
gen 13910
gen 13911
mp 81 13873 13912
intro 13913
* 17 12995
* 17 193
+ 69 13916
= 13915 13917
imp 72 13918
all 13919
* 5 10164
+ 59 13805
= 13921 13922
ind 72
* 17 10132
= 13925 1
= 69 1
+ 59 0
+ 69 0
= 13929 13851
refl 13928
law 13931
subst 13930 0 13805 13820 13932
= 1 13929
add0 59
law 13935
subst 13934 13928 59 13936 13932
subst 13927 13928 13922 13933 13937
= 13925 70
refl 13921
law 13940
subst 13939 10164 1 10168 13941
subst 13926 59 13922 13938 13942
mp 13923 13924 13943
* 112 13009
= 13945 1
* 17 9
* 112 302
= 13948 1
+ 68 17
* 112 18
+ 13951 112
= 13952 1
+ 71 17
+ 548 148
+ 13955 112
= 13956 1
+ 70 17
+ 69 13958
+ 148 112
+ 548 13960
+ 548 1
= 13961 13962
* 112 6
= 1 13964
mulS 17 1
law 13966
refl 13916
law 13968
subst 13965 13916 13958 13967 13969
refl 13959
law 13971
subst 13963 13958 13916 13970 13972
+ 13955 1
+ 548 13884
= 13974 13975
+ 8153 5
+ 13977 1
+ 8153 8
= 13978 13979
all 13980
spec 23 69 1474
spec 13981 70 13982
spec 13976 17 13983
subst 13957 13959 13917 13973 13984
= 13952 5129
refl 13950
law 13987
subst 13986 68 71 1474 13988
subst 13953 13954 13917 13985 13989
mulS 17 8
law 13991
subst 13949 13950 13917 13990 13992
= 13945 492
addS 5 1
law 13995
refl 13915
law 13997
subst 13994 12995 9 13996 13998
subst 13946 13947 13917 13993 13999
intro 14000
gen 14001
mp 13920 13944 14002
gen 14003
gen 14004
mp 75 13914 14005
intro 14006
= 13793 12196
imp 65 14008
all 14009
= 13799 48
ind 65
= 13805 1
* 0 5
= 1 14014
spec 49 1 1474
refl 48
law 14017
subst 14015 48 0 14016 14018
subst 14013 0 48 14019 13810
mp 14011 14012 14020
= 13840 1
= 13837 1
+ 64 5
* 6 17
= 1 14025
spec 62 1 1474
spec 61 5 14027
refl 12196
law 14029
subst 14026 12196 14024 14028 14030
= 13837 42
refl 13835
law 14033
subst 14032 59 64 1474 14034
subst 14023 14024 12196 14031 14035
subst 14022 13835 12196 14036 13843
intro 14037
gen 14038
mp 14010 14021 14039
gen 14040
mp 67 14007 14041
intro 14042
* 6 193
+ 13793 193
= 14044 14045
imp 61 14046
all 14047
+ 13799 0
= 12319 14049
ind 61
= 12323 1
+ 13805 0
= 1 14053
add0 13799
law 14055
refl 14049
law 14057
subst 14054 14049 13799 14056 14058
subst 11696 13799 14049 14059 13813
subst 14052 0 14049 14060 12327
mp 14050 14051 14061
* 168 6
= 14063 1
+ 10389 168
= 14065 1
+ 60 6
+ 69 5
+ 14068 168
= 14069 1
+ 60 5
s 14071
+ 14068 17
s 14073
= 14074 1
+ 13835 1
s 14076
+ 13837 5
s 14078
= 14079 1
+ 13835 193
+ 13837 6
= 14082 12997
refl 14081
law 14084
subst 14083 13835 13793 13846 14085
= 1 14082
addS 13835 1
law 14088
subst 14087 14081 14077 14089 14085
subst 14080 14081 14045 14086 14090
= 14074 193
+ 14068 1
+ 13851 5
= 14093 14094
+ 642 1
+ 13962 5
= 14096 14097
all 14098
spec 29 59 1474
spec 14099 1 14100
spec 14095 5 14101
refl 14072
law 14103
subst 14092 14071 14076 14102 14104
subst 14075 14077 14045 14091 14105
addS 60 5
law 14107
subst 14070 14072 14045 14106 14108
= 14065 13001
subst 14110 58 60 1474 12446
subst 14066 14067 14045 14109 14111
mulS 6 1
law 14113
subst 14064 12444 14045 14112 14114
intro 14115
gen 14116
mp 14048 14062 14117
gen 14118
mp 63 14043 14119
intro 14120
* 51 193
= 14122 193
imp 56 14123
all 14124
= 12552 0
ind 56
mp 14126 14127 12636
* 51 6
= 14129 1
+ 55 51
+ 222 51
= 14132 1
+ 55 0
s 14134
+ 222 0
s 14136
= 14137 1
s 55
= 223 193
refl 14139
law 14141
subst 14140 55 1 1474 14142
= 14137 193
add0 55
law 14145
refl 14135
law 14147
subst 14144 14134 55 14146 14148
subst 14138 14139 193 14143 14149
addS 55 0
law 14151
subst 14133 14135 193 14150 14152
mulS 51 1
law 14154
subst 14130 14131 193 14153 14155
intro 14156
gen 14157
mp 14125 14128 14158
mp 57 14121 14159
intro 14160
= 7516 1
+ 13799 1
+ 13805 5
= 14164 1
= 14164 13
refl 14163
law 14167
subst 14166 13799 0 13810 14168
subst 14165 2 1 13779 14169
mulS 1 0
law 14171
subst 14162 14163 1 14170 14172
gen 14173
mp 54 14161 14174
intro 14175
* 0 193
= 14177 0
imp 49 14178
all 14179
* 0 0
= 14181 0
ind 49
mul0 0
law 14184
mp 14182 14183 14185
* 0 6
= 14187 1
+ 48 0
+ 14014 0
= 14190 1
add0 48
law 14192
subst 14191 48 0 1474 14193
mulS 0 1
law 14195
subst 14188 14189 0 14194 14196
intro 14197
gen 14198
mp 14180 14186 14199
mp 50 14176 14200
intro 14201
= 113 25
imp 14203 6257
= 128 8
= 127 5
imp 14205 14206
all 14207
spec 40 17 1474
spec 14208 5 14209
spec 14204 1 14210
= 135 1
= 13056 1
spec 14 5 10160
subst 14213 13 8 14214 1474
subst 14212 42 8 14215 13092
mp 36 14211 14216
intro 14217
gen 14218
gen 14219
gen 14220
mp 47 14202 14221
intro 14222
+ 17 193
= 14224 12995
imp 14225 37
imp 38 14226
all 14227
= 10132 10164
imp 14229 104
ind 38
subst 13759 10164 1 10168 1474
subst 5793 10132 1 14232 13014
intro 14233
mp 14230 14231 14234
= 13052 9
inj 25 8
law 14237
+ 112 6
= 14239 1
subst 14240 12995 9 13996 1474
= 1 14239
addS 17 1
law 14243
refl 14224
law 14245
subst 14242 14224 13052 14244 14246
subst 13054 14224 9 14241 14247
mp 14236 14238 14248
mp 36 1474 14249
intro 14250
intro 14251
gen 14252
mp 14228 14235 14253
gen 14254
gen 14255
mp 41 14223 14256
intro 14257
+ 112 18
= 14259 1
+ 2543 5
= 14261 1
+ 7474 1
+ 17 112
+ 14264 1
= 14265 8228
spec 7422 17 7423
spec 14266 1 14267
= 14261 13
spec 5130 5 5131
refl 19
law 14271
subst 14269 18 7474 14270 14272
subst 14262 14263 31 14268 14273
= 1 14261
+ 2543 1
= 14276 8227
spec 8252 5 8253
spec 14277 1 14278
subst 14275 19 20 14279 14272
subst 14260 19 31 14274 14280
gen 14281
gen 14282
gen 14283
mp 35 14258 14284
intro 14285
+ 17 13
+ 135 17
= 1 14288
spec 8252 1 8253
spec 7421 5 14290
refl 26
law 14292
subst 14289 26 14287 14291 14293
= 14259 113
refl 20
law 14296
subst 14295 8 13 7733 14297
subst 14260 14287 26 14294 14298
subst 14262 20 26 14299 14279
gen 14300
gen 14301
gen 14302
mp 30 14286 14303
intro 14304
+ 18 193
+ 17 12995
= 14306 14307
imp 21 14308
all 14309
+ 8 0
+ 5 10164
= 14311 14312
ind 21
+ 18 0
= 14315 1
= 18 25
= 1 10132
refl 10164
law 14319
subst 14318 10164 1 10168 14320
refl 8
law 14322
subst 14317 1 10164 14321 14323
add0 8
law 14325
subst 14316 8 14312 14324 14326
mp 14313 14314 14327
+ 2543 6
= 14329 1
s 19
s 14261
= 14332 1
s 20
s 14259
= 14335 1
+ 17 9
+ 112 302
= 14338 113
= 1 13009
subst 14340 12995 9 13996 13025
refl 14337
law 14342
subst 14339 9 12995 14341 14343
= 1 14338
addS 17 8
law 14346
subst 14345 14337 14334 14347 14343
subst 14336 14337 14307 14344 14348
= 14332 193
refl 14331
law 14351
subst 14350 19 20 1474 14352
subst 14333 14334 14307 14349 14353
addS 18 1
law 14355
subst 14330 14331 14307 14354 14356
intro 14357
gen 14358
mp 14310 14328 14359
gen 14360
gen 14361
mp 24 14305 14362
intro 14363
= 12995 10102
imp 14 14365
all 14366
= 10164 2
ind 14
+ 0 5
= 1 14370
refl 2
law 14372
subst 14371 2 1 13779 14373
subst 13757 1 2 14374 10168
mp 14368 14369 14375
= 302 1
s 13
= 1 10105
spec 11 1 1474
spec 10 5 14380
subst 14379 10102 14378 14381 10180
= 302 193
refl 9
law 14384
subst 14383 8 13 1474 14385
subst 14377 14378 10102 14382 14386
subst 13010 9 10102 14387 13996
intro 14388
gen 14389
mp 14367 14376 14390
gen 14391
mp 16 14364 14392
intro 14393
+ 6 193
s 12995
= 14395 14396
imp 10 14397
all 14398
+ 193 0
= 14400 10165
ind 10
+ 6 0
= 14403 1
subst 12946 1 10164 14321 12971
add0 193
law 14406
subst 14404 193 10165 14405 14407
mp 14401 14402 14408
+ 168 6
= 14410 1
s 7
s 10108
= 14413 1
s 9
s 302
= 14416 193
refl 14415
law 14418
subst 14417 9 12995 14341 14419
= 14413 193
refl 14412
law 14422
subst 14421 7 9 1474 14423
subst 14414 14415 14396 14420 14424
addS 6 1
law 14426
subst 14411 14412 14396 14425 14427
intro 14428
gen 14429
mp 14399 14409 14430
gen 14431
mp 12 14394 14432
intro 14433
+ 0 193
= 14435 193
imp 3 14436
all 14437
= 12626 0
ind 3
mp 14439 14440 12628
+ 0 6
= 14442 1
s 2
s 14370
= 14445 193
refl 14444
law 14447
subst 14446 2 1 1474 14448
addS 0 1
law 14450
subst 14443 14444 193 14449 14451
intro 14452
gen 14453
mp 14438 14441 14454
mp 4 14434 14455"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n7 + n12) * (n7 + n12)) + n7)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (((n7 + n12) * (n7 + n12)) + n7)) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n7 + n12) * (n7 + n12)) + n7)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (((n7 + n12) * (n7 + n12)) + n7)) * n1))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
