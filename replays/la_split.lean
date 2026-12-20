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
s 67
* 68 4
s 69
= 24 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 22
= 12 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
v n11
s 84
= 43 85
imp 86 8
all 87
imp 88 8
v n8
+ 22 90
* 91 91
+ 92 22
s 93
v n14
* 94 95
s 96
= 43 97
imp 98 8
all 99
imp 100 8
v n15
* 2 97
+ 103 4
= 102 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 101 109
imp 110 8
+ 12 4
s 112
+ 113 2
s 23
* 115 25
s 116
= 114 117
imp 118 8
all 119
imp 120 8
* 2 117
+ 122 112
= 44 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 111 131
imp 132 8
imp 133 8
imp 65 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 89 142
all 143
imp 144 8
imp 83 145
imp 146 8
imp 147 8
imp 21 148
imp 149 8
imp 150 8
all 151
imp 152 8
imp 153 8
all 154
imp 155 8
imp 156 131
imp 157 8
imp 158 8
imp 65 159
imp 160 8
imp 161 8
all 162
imp 163 8
imp 164 8
all 165
imp 166 8
imp 48 167
all 168
imp 169 8
imp 41 170
imp 171 8
imp 172 8
imp 21 173
imp 174 8
imp 175 8
all 176
imp 177 8
imp 178 8
all 179
imp 180 8
+ 26 2
v n6
s 183
* 184 4
s 185
= 182 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 25
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
v n7
= 43 200
imp 201 8
all 202
imp 203 8
v n12
s 205
* 206 4
s 207
= 24 208
imp 209 8
all 210
imp 211 8
* 2 208
+ 213 22
= 12 214
imp 215 8
all 216
imp 217 8
imp 218 8
imp 212 219
imp 220 8
v n13
= 43 222
imp 223 8
all 224
imp 225 8
v n16
* 94 227
s 228
= 43 229
imp 230 8
all 231
imp 232 8
v n17
* 2 229
+ 235 4
= 234 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 233 241
imp 242 8
imp 243 131
imp 244 8
imp 245 8
imp 65 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 226 254
all 255
imp 256 8
imp 221 257
imp 258 8
imp 259 8
imp 21 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 131
imp 269 8
imp 270 8
imp 65 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 204 279
all 280
imp 281 8
imp 199 282
imp 283 8
imp 284 8
imp 21 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
= 24 186
imp 294 8
all 295
imp 296 8
+ 191 22
= 12 298
imp 299 8
all 300
imp 301 8
imp 302 8
imp 297 303
imp 304 8
+ 66 22
* 306 306
+ 307 66
s 308
* 309 84
s 310
= 43 311
imp 312 8
all 313
imp 314 8
* 2 311
+ 316 4
= 205 317
imp 318 8
all 319
imp 320 8
imp 321 8
imp 315 322
imp 323 8
imp 324 131
imp 325 8
imp 326 8
imp 65 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 204 335
all 336
imp 337 8
imp 305 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
+ 4 2
= 12 350
imp 351 8
imp 349 352
imp 353 8
imp 354 8
imp 293 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 181 363
all 364
all 365
all 366
all 367
all 368"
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
= 7 17
imp 423 89
all 424
imp 425 89
imp 200 426
all 427
all 428
s 127
+ 430 1
s 248
= 431 432
imp 433 89
all 434
imp 435 89
* 430 5
+ 437 112
= 438 248
* 430 1
+ 440 17
= 441 248
imp 442 204
imp 439 443
imp 436 444
all 445
all 446
all 447
all 448
all 449
all 450
= 169 241
imp 452 89
all 453
imp 454 89
* 241 1
+ 456 17
= 457 127
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
= 7 241
imp 465 89
all 466
imp 467 89
+ 456 5
= 469 127
imp 470 89
all 471
imp 472 89
imp 473 89
imp 468 474
imp 475 89
imp 476 104
imp 464 477
all 478
all 479
all 480
all 481
* 168 112
s 483
= 7 484
imp 485 89
all 486
imp 487 89
* 1 484
+ 489 5
= 127 490
imp 491 89
all 492
imp 493 89
imp 494 89
imp 488 495
imp 496 89
* 484 1
+ 498 5
= 499 127
imp 500 89
all 501
imp 502 89
imp 503 89
imp 488 504
imp 505 89
imp 497 506
all 507
all 508
all 509
all 510
= 7 243
imp 512 89
all 513
imp 514 89
+ 249 5
= 248 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 515 521
imp 522 89
imp 523 104
imp 257 524
all 525
all 526
all 527
all 528
all 529
= 258 223
imp 531 89
all 532
imp 533 89
+ 228 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 534 540
imp 541 89
s 276
* 543 5
s 544
= 258 545
imp 546 89
all 547
imp 548 89
* 1 545
+ 550 112
= 17 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 549 556
imp 557 89
v n10
= 7 559
imp 560 89
all 561
imp 562 89
* 284 292
s 564
= 7 565
imp 566 89
all 567
imp 568 89
v n14
* 1 565
+ 571 5
= 570 572
imp 573 89
all 574
imp 575 89
imp 576 89
imp 569 577
imp 578 89
imp 579 320
imp 580 89
imp 581 89
imp 257 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 563 590
all 591
imp 592 89
imp 558 593
imp 594 89
imp 595 89
imp 236 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 320
imp 605 89
imp 606 89
imp 257 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 240 615
all 616
imp 617 89
imp 542 618
imp 619 89
imp 620 89
imp 236 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 629 191
all 630
all 631
all 632
all 633
s 430
* 635 5
s 636
= 258 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 112
= 17 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
= 7 432
imp 651 89
all 652
imp 653 89
s 559
* 655 5
s 656
= 258 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 112
= 17 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
v n11
= 7 671
imp 672 89
all 673
imp 674 89
* 284 570
s 676
= 7 677
imp 678 89
all 679
imp 680 89
v n15
* 1 677
+ 683 5
= 682 684
imp 685 89
all 686
imp 687 89
imp 688 89
imp 681 689
imp 690 89
imp 691 320
imp 692 89
imp 693 89
imp 257 694
imp 695 89
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 675 702
all 703
imp 704 89
imp 670 705
imp 706 89
imp 707 89
imp 236 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 320
imp 717 89
imp 718 89
imp 257 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 654 727
all 728
imp 729 89
imp 650 730
imp 731 89
imp 732 89
imp 236 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
s 374
* 742 5
s 743
= 431 744
imp 745 89
all 746
imp 747 89
* 1 744
+ 749 127
= 17 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 748 755
imp 756 89
= 7 379
imp 758 89
all 759
imp 760 89
s 285
* 762 5
s 763
= 258 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 112
= 17 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
= 7 292
imp 778 89
all 779
imp 780 89
v n16
* 284 782
s 783
= 7 784
imp 785 89
all 786
imp 787 89
v n17
* 1 784
+ 790 5
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 788 796
imp 797 89
imp 798 320
imp 799 89
imp 800 89
imp 257 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 781 809
all 810
imp 811 89
imp 777 812
imp 813 89
imp 814 89
imp 236 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 320
imp 824 89
imp 825 89
imp 257 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 761 834
all 835
imp 836 89
imp 757 837
imp 838 89
imp 839 89
imp 236 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
s 379
* 849 5
s 850
= 258 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 112
= 17 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
= 7 259
imp 865 89
all 866
imp 867 89
+ 112 276
* 869 869
+ 870 112
s 871
* 872 671
s 873
= 7 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 5
= 285 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 320
imp 888 89
imp 889 89
imp 257 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 868 898
all 899
imp 900 89
imp 864 901
imp 902 89
imp 903 89
imp 236 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 17 8
imp 913 89
imp 912 914
imp 915 89
imp 916 89
imp 848 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 741 925
all 926
all 927
all 928
all 929
all 930
* 284 276
s 932
= 7 933
imp 934 89
all 935
imp 936 89
* 1 933
+ 938 5
= 559 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 937 944
imp 945 89
imp 946 320
imp 947 89
imp 948 89
imp 257 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 654 957
all 958
imp 959 89
imp 650 960
imp 961 89
imp 962 89
imp 236 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
+ 112 559
* 972 972
+ 973 112
s 974
* 975 671
s 976
= 7 977
imp 978 89
all 979
imp 980 89
* 1 977
+ 982 5
= 285 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 981 988
imp 989 89
imp 990 320
imp 991 89
imp 992 89
imp 257 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 761 1001
all 1002
imp 1003 89
imp 757 1004
imp 1005 89
imp 1006 89
imp 236 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
+ 127 248
* 1016 1016
+ 1017 127
s 1018
* 1019 374
s 1020
= 7 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 5
= 379 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 914
imp 1035 89
imp 1036 89
imp 1015 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 971 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 216 17
imp 1052 89
all 1053
imp 1054 89
= 216 5
imp 1056 89
all 1057
imp 1058 89
= 216 69
imp 1060 89
all 1061
imp 1062 89
imp 1059 1063
imp 1055 1064
all 1065
all 1066
* 112 1
= 1068 17
imp 1069 89
all 1070
imp 1071 89
= 1068 69
imp 1073 89
all 1074
imp 1075 89
imp 1072 1076
all 1077
all 1078
all 1079
imp 173 108
all 1081
all 1082
= 25 69
imp 1084 89
all 1085
imp 1086 89
imp 1059 1087
all 1088
all 1089
= 8 112
imp 1091 89
all 1092
imp 1093 89
= 59 17
imp 1095 89
all 1096
imp 1097 89
imp 1094 1098
imp 1059 1099
all 1100
imp 121 89
imp 1101 1102
imp 1103 89
imp 1104 89
imp 1059 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
all 1110
all 1111
= 469 17
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 468 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
all 1122
all 1123
imp 506 497
all 1125
all 1126
all 1127
all 1128
imp 497 89
all 1130
imp 1131 89
all 1132
all 1133
all 1134
imp 1059 197
all 1136
* 5 5
* 5 1138
s 1139
= 58 1140
imp 1141 89
all 1142
imp 1143 89
imp 1059 1144
all 1145
* 112 17
* 1147 59
* 148 70
= 1148 1149
all 1150
all 1151
all 1152
all 1153
= 216 127
imp 1155 89
all 1156
imp 1157 89
= 8 127
imp 1159 89
all 1160
imp 1161 89
= 59 248
imp 1163 89
all 1164
imp 1165 89
imp 1162 1166
imp 1059 1167
all 1168
= 25 112
imp 1170 89
all 1171
imp 1172 89
* 168 248
s 1174
* 1175 5
* 241 248
s 1177
* 1178 1
s 1179
= 1176 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 426 1187
imp 1173 1188
imp 1169 1189
imp 1158 1190
all 1191
all 1192
all 1193
all 1194
s 70
* 5 1196
+ 1197 1
* 17 1198
s 1199
s 69
* 1201 1196
= 1200 1202
all 1203
all 1204
all 1205
= 59 112
imp 1207 89
all 1208
imp 1209 89
imp 204 1210
imp 1059 1211
all 1212
= 7 112
imp 1214 89
all 1215
imp 1216 89
* 6 127
s 1218
* 1219 1
* 243 17
s 1221
= 1220 1222
imp 1223 89
all 1224
imp 1225 89
imp 1217 1226
all 1227
imp 1228 89
all 1229
imp 1230 89
imp 1213 1231
imp 1055 1232
all 1233
all 1234
s 456
+ 1147 5
* 1236 1237
+ 17 1238
* 1 1237
+ 1240 17
* 1241 241
+ 1242 5
= 1239 1243
all 1244
all 1245
all 1246
all 1247
* 243 1
= 1249 5
imp 1250 89
all 1251
imp 1252 89
+ 248 5
= 1254 250
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 247 1259
imp 1260 89
imp 1253 1261
imp 257 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 216 112
imp 1269 89
all 1270
imp 1271 89
= 59 127
imp 1273 89
all 1274
imp 1275 89
imp 1094 1276
imp 1059 1277
all 1278
= 5 250
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
= 169 248
imp 1287 89
all 1288
imp 1289 89
* 168 374
s 1291
= 7 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 5
= 379 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
= 112 1298
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1296 1310
imp 1311 89
imp 1305 1312
imp 1290 1313
all 1314
all 1315
imp 1316 89
imp 1286 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1094 1322
imp 1279 1323
imp 1272 1324
all 1325
all 1326
all 1327
all 1328
imp 497 1162
all 1330
all 1331
all 1332
all 1333
= 128 5
imp 1335 89
all 1336
imp 1337 89
* 168 127
s 1339
= 7 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 5
= 112 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
imp 1305 1353
imp 1290 1354
all 1355
all 1356
imp 1357 89
all 1358
imp 1359 89
imp 1338 1360
imp 1101 1361
imp 1059 1362
all 1363
all 1364
all 1365
all 1366
s 437
= 258 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 112
= 17 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
= 169 374
imp 1382 89
all 1383
imp 1384 89
* 168 379
s 1386
= 7 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 5
= 259 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 497
imp 1385 1401
all 1402
all 1403
imp 1404 89
imp 1381 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
all 1414
all 1415
all 1416
* 432 5
s 1418
= 431 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 127
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
= 7 374
imp 1433 89
all 1434
imp 1435 89
s 671
* 1437 5
s 1438
= 258 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 112
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
= 7 285
imp 1453 89
all 1454
imp 1455 89
* 284 682
s 1457
= 7 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 5
= 782 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 320
imp 1472 89
imp 1473 89
imp 257 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1456 1482
all 1483
imp 1484 89
imp 1452 1485
imp 1486 89
imp 1487 89
imp 236 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 320
imp 1497 89
imp 1498 89
imp 257 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1436 1507
all 1508
imp 1509 89
imp 1432 1510
imp 1511 89
imp 1512 89
imp 236 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
= 258 744
imp 1522 89
all 1523
imp 1524 89
+ 749 112
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
* 284 559
s 1534
= 7 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 5
= 671 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 320
imp 1549 89
imp 1550 89
imp 257 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 761 1559
all 1560
imp 1561 89
imp 1533 1562
imp 1563 89
imp 1564 89
imp 236 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
+ 127 112
s 1574
+ 1575 1
s 432
* 1577 5
s 1578
= 1576 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 1574
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
= 7 742
imp 1593 89
all 1594
imp 1595 89
imp 1596 1507
all 1597
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 236 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1573 1610
imp 1521 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
+ 276 112
* 1619 1619
+ 1620 276
s 1621
* 1622 559
s 1623
= 7 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 5
= 671 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 320
imp 1638 89
imp 1639 89
imp 257 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1436 1648
all 1649
imp 1650 89
imp 1432 1651
imp 1652 89
imp 1653 89
imp 236 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
* 1574 1574
+ 1663 127
s 1664
* 1665 248
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 374 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
imp 1596 1648
all 1681
imp 1682 89
imp 1592 1683
imp 1684 89
imp 1685 89
imp 236 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1680 1694
imp 1662 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
= 7 248
imp 1703 89
all 1704
imp 1705 89
s 655
* 1707 5
s 1708
= 258 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 112
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
= 7 1437
imp 1723 89
all 1724
imp 1725 89
imp 1726 702
all 1727
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 89
imp 236 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 320
imp 1741 89
imp 1742 89
imp 257 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1706 1751
all 1752
imp 1753 89
imp 1381 1754
imp 1755 89
imp 1756 89
imp 236 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
+ 559 112
* 1766 1766
+ 1767 559
s 1768
* 1769 671
s 1770
= 7 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 5
= 285 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 320
imp 1785 89
imp 1786 89
imp 257 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 761 1795
all 1796
imp 1797 89
imp 1533 1798
imp 1799 89
imp 1800 89
imp 236 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 914
imp 1810 89
imp 1811 89
imp 848 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1765 1820
all 1821
imp 654 1751
all 1823
imp 1824 89
imp 650 1825
imp 1826 89
imp 1827 89
imp 236 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
s 742
* 1837 5
s 1838
= 431 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 127
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
= 7 849
imp 1853 89
all 1854
imp 1855 89
imp 1856 834
all 1857
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
imp 236 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
= 258 1839
imp 1871 89
all 1872
imp 1873 89
+ 1844 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1856 1795
all 1883
imp 1884 89
imp 1882 1885
imp 1886 89
imp 1887 89
imp 236 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 914
imp 1897 89
imp 1898 89
imp 1870 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1836 1907
all 1908
imp 1822 1909
all 1910
s 543
* 1912 5
s 1913
= 258 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 112
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
= 7 655
imp 1928 89
all 1929
imp 1930 89
imp 1931 590
all 1932
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 236 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 320
imp 1946 89
imp 1947 89
imp 257 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 240 1956
all 1957
imp 1958 89
imp 542 1959
imp 1960 89
imp 1961 89
imp 236 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 431 223
imp 1971 89
all 1972
imp 1973 89
+ 228 127
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 240 1507
all 1983
imp 1984 89
imp 1982 1985
imp 1986 89
imp 1987 89
imp 236 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 240 1648
all 1997
imp 1998 89
imp 542 1999
imp 2000 89
imp 2001 89
imp 236 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 914
imp 2011 89
imp 2012 89
imp 1996 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1970 2021
all 2022
ind 1822
imp 240 727
all 2025
imp 2026 89
imp 236 2027
imp 2028 89
imp 2029 89
imp 236 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
+ 259 112
* 2039 2039
+ 2040 259
s 2041
* 2042 276
s 2043
= 7 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 5
= 559 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
imp 2057 320
imp 2058 89
imp 2059 89
imp 257 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 240 2068
all 2069
imp 2070 89
imp 542 2071
imp 2072 89
imp 2073 89
imp 236 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 5 2
imp 2083 89
imp 2082 2084
imp 2085 89
imp 2086 89
imp 2038 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
hyp
spec 2019 0 2093
imp 236 618
imp 2095 89
imp 2096 89
imp 236 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
+ 379 112
* 2106 2106
+ 2107 379
s 2108
* 2109 259
s 2110
= 7 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 5
= 276 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 320
imp 2125 89
imp 2126 89
imp 257 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 240 2135
all 2136
imp 2137 89
imp 236 2138
imp 2139 89
imp 2140 89
imp 236 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
+ 0 0
= 1 2150
imp 2151 89
imp 2149 2152
imp 2153 89
imp 2154 89
imp 2105 2155
imp 2156 89
spec 2090 0 2093
imp 280 702
all 2159
imp 2160 89
imp 275 2161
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
imp 2172 320
imp 2173 89
imp 2174 89
imp 257 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 240 2183
all 2184
imp 2185 89
imp 236 2186
imp 2187 89
imp 2188 89
imp 236 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
= 782 294
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 291 2202
imp 2203 89
imp 2204 320
imp 2205 89
imp 2206 89
imp 257 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 280 2215
all 2216
imp 2217 89
imp 275 2218
imp 2219 89
imp 2220 89
imp 236 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 320
imp 2230 89
imp 2231 89
imp 257 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 240 2240
all 2241
imp 2242 89
imp 236 2243
imp 2244 89
imp 2245 89
imp 236 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
all 2254
spec 372 112 2093
spec 2255 17 2256
spec 2197 5 2257
mp 2105 2093 2258
* 378 276
s 2260
= 7 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 5
= 559 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 320
imp 2275 89
imp 2276 89
imp 257 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 240 2285
all 2286
imp 2287 89
imp 236 2288
imp 2289 89
imp 2290 89
imp 236 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
= 671 387
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 385 2304
imp 2305 89
imp 2306 320
imp 2307 89
imp 2308 89
imp 257 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 240 2317
all 2318
imp 2319 89
imp 236 2320
imp 2321 89
imp 2322 89
imp 236 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
all 2331
spec 421 112 2093
spec 2332 17 2333
spec 2299 5 2334
mp 2149 2093 2335
add0 0
law 2337
refl 2150
law 2339
subst 2151 2150 0 2338 2340
imp 240 1751
all 2342
imp 2343 89
imp 542 2344
imp 2345 89
imp 2346 89
imp 236 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 191
imp 563 1482
all 2357
imp 2358 89
imp 558 2359
imp 2360 89
imp 2361 89
imp 236 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 320
imp 2371 89
imp 2372 89
imp 257 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 240 2381
all 2382
imp 2383 89
imp 542 2384
imp 2385 89
imp 2386 89
imp 236 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 191
all 2396
= 789 572
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 569 2402
imp 2403 89
imp 2404 320
imp 2405 89
imp 2406 89
imp 257 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 563 2415
all 2416
imp 2417 89
imp 558 2418
imp 2419 89
imp 2420 89
imp 236 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 320
imp 2430 89
imp 2431 89
imp 257 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 240 2440
all 2441
imp 2442 89
imp 542 2443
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
imp 2454 191
all 2455
all 2456
spec 633 112 2093
spec 2457 17 2458
spec 2397 6 2459
spec 2356 1 2460
mp 1970 2461 2093
subst 104 0 2150 2341 2462
mp 2151 2336 2463
intro 2464
mp 2154 2259 2465
intro 2466
mp 2157 2158 2467
intro 2468
mp 2092 2094 2469
intro 2470
intro 2471
gen 2472
mp 2023 2024 2473
s 762
* 2475 5
s 2476
= 258 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 112
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
s 292
= 7 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 809
all 2496
imp 2497 89
imp 2490 2498
imp 2499 89
imp 2500 89
imp 236 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 320
imp 2510 89
imp 2511 89
imp 257 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 761 2520
all 2521
imp 2522 89
imp 757 2523
imp 2524 89
imp 2525 89
imp 236 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
s 849
* 2535 5
s 2536
= 258 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 112
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
= 7 260
imp 2551 89
all 2552
imp 2553 89
imp 2554 898
all 2555
imp 2556 89
imp 2550 2557
imp 2558 89
imp 2559 89
imp 236 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 914
imp 2569 89
imp 2570 89
imp 2534 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
= 258 1579
imp 2579 89
all 2580
imp 2581 89
+ 1584 112
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
s 1437
* 2591 5
s 2592
= 258 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 112
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
= 7 762
imp 2607 89
all 2608
imp 2609 89
imp 2610 1482
all 2611
imp 2612 89
imp 2606 2613
imp 2614 89
imp 2615 89
imp 236 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 320
imp 2625 89
imp 2626 89
imp 257 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 1596 2635
all 2636
imp 2637 89
imp 2590 2638
imp 2639 89
imp 2640 89
imp 236 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 431 851
imp 2650 89
all 2651
imp 2652 89
+ 856 127
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
s 2491
* 2662 5
s 2663
= 258 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 112
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
s 570
= 7 2678
imp 2679 89
all 2680
imp 2681 89
* 284 789
s 2683
= 7 2684
imp 2685 89
all 2686
imp 2687 89
v n18
* 1 2684
+ 2690 5
= 2689 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2688 2696
imp 2697 89
imp 2698 320
imp 2699 89
imp 2700 89
imp 257 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2682 2709
all 2710
imp 2711 89
imp 2677 2712
imp 2713 89
imp 2714 89
imp 236 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 320
imp 2724 89
imp 2725 89
imp 257 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 868 2734
all 2735
imp 2736 89
imp 2661 2737
imp 2738 89
imp 2739 89
imp 236 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
s 260
* 2749 5
s 2750
= 258 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 112
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
= 7 543
imp 2765 89
all 2766
imp 2767 89
* 975 285
s 2769
= 7 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 5
= 292 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 320
imp 2784 89
imp 2785 89
imp 257 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2768 2794
all 2795
imp 2796 89
imp 2764 2797
imp 2798 89
imp 2799 89
imp 236 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 914
imp 2809 89
imp 2810 89
imp 2748 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2649 2819
imp 654 2520
all 2821
imp 2822 89
imp 650 2823
imp 2824 89
imp 2825 89
imp 236 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
s 2678
* 2835 5
s 2836
= 258 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 112
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
s 682
= 7 2851
imp 2852 89
all 2853
imp 2854 89
* 284 2689
s 2856
= 7 2857
imp 2858 89
all 2859
imp 2860 89
v n19
* 1 2857
+ 2863 5
= 2862 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2861 2869
imp 2870 89
imp 2871 320
imp 2872 89
imp 2873 89
imp 257 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2855 2882
all 2883
imp 2884 89
imp 2850 2885
imp 2886 89
imp 2887 89
imp 236 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 320
imp 2897 89
imp 2898 89
imp 257 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 761 2907
all 2908
imp 2909 89
imp 757 2910
imp 2911 89
imp 2912 89
imp 236 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
* 872 292
s 2922
= 7 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 5
= 570 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 320
imp 2937 89
imp 2938 89
imp 257 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 1931 2947
all 2948
imp 2949 89
imp 1927 2950
imp 2951 89
imp 2952 89
imp 236 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 914
imp 2962 89
imp 2963 89
imp 2921 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2834 2972
all 2973
imp 675 2709
all 2975
imp 2976 89
imp 670 2977
imp 2978 89
imp 2979 89
imp 236 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 320
imp 2989 89
imp 2990 89
imp 257 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 654 2999
all 3000
imp 3001 89
imp 650 3002
imp 3003 89
imp 3004 89
imp 236 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
* 284 2862
s 3014
= 7 3015
imp 3016 89
all 3017
imp 3018 89
v n20
* 1 3015
+ 3021 5
= 3020 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3019 3027
imp 3028 89
imp 3029 320
imp 3030 89
imp 3031 89
imp 257 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 781 3040
all 3041
imp 3042 89
imp 777 3043
imp 3044 89
imp 3045 89
imp 236 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 320
imp 3055 89
imp 3056 89
imp 257 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 761 3065
all 3066
imp 3067 89
imp 757 3068
imp 3069 89
imp 3070 89
imp 236 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
* 872 570
s 3080
= 7 3081
imp 3082 89
all 3083
imp 3084 89
* 1 3081
+ 3086 5
= 682 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 320
imp 3095 89
imp 3096 89
imp 257 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 868 3105
all 3106
imp 3107 89
imp 864 3108
imp 3109 89
imp 3110 89
imp 236 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 914
imp 3120 89
imp 3121 89
imp 3079 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3013 3130
all 3131
all 3132
= 2862 684
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 681 3138
imp 3139 89
imp 3140 320
imp 3141 89
imp 3142 89
imp 257 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 675 3151
all 3152
imp 3153 89
imp 670 3154
imp 3155 89
imp 3156 89
imp 236 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 320
imp 3166 89
imp 3167 89
imp 257 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 654 3176
all 3177
imp 3178 89
imp 650 3179
imp 3180 89
imp 3181 89
imp 236 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
v n21
= 3191 791
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 788 3196
imp 3197 89
imp 3198 320
imp 3199 89
imp 3200 89
imp 257 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 781 3209
all 3210
imp 3211 89
imp 777 3212
imp 3213 89
imp 3214 89
imp 236 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 320
imp 3224 89
imp 3225 89
imp 257 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 761 3234
all 3235
imp 3236 89
imp 757 3237
imp 3238 89
imp 3239 89
imp 236 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
= 782 880
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 878 3253
imp 3254 89
imp 3255 320
imp 3256 89
imp 3257 89
imp 257 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 868 3266
all 3267
imp 3268 89
imp 864 3269
imp 3270 89
imp 3271 89
imp 236 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 914
imp 3281 89
imp 3282 89
imp 3248 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3190 3291
all 3292
all 3293
all 3294
spec 930 127 2093
spec 3295 112 3296
spec 3133 168 3297
spec 2974 5 3298
spec 2820 1 3299
mp 1836 3300 2093
= 431 2537
imp 3302 89
all 3303
imp 3304 89
+ 2542 127
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
* 2491 5
s 3314
= 258 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 112
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
= 7 570
imp 3329 89
all 3330
imp 3331 89
imp 3332 2709
all 3333
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
imp 236 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 320
imp 3347 89
imp 3348 89
imp 257 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 2554 3357
all 3358
imp 3359 89
imp 3313 3360
imp 3361 89
imp 3362 89
imp 236 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
+ 671 112
* 3372 3372
+ 3373 671
s 3374
* 3375 285
s 3376
= 7 3377
imp 3378 89
all 3379
imp 3380 89
* 1 3377
+ 3382 5
= 292 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3381 3388
imp 3389 89
imp 3390 320
imp 3391 89
imp 3392 89
imp 257 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 2554 3401
all 3402
imp 3403 89
imp 2550 3404
imp 3405 89
imp 3406 89
imp 236 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 112 8
imp 3416 89
imp 3415 3417
imp 3418 89
imp 3419 89
imp 3371 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 431 2751
imp 3429 89
all 3430
imp 3431 89
+ 2756 127
= 17 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
* 2678 5
s 3441
= 258 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 112
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
= 7 682
imp 3456 89
all 3457
imp 3458 89
imp 3459 2882
all 3460
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3464 89
imp 236 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 320
imp 3474 89
imp 3475 89
imp 257 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 2768 3484
all 3485
imp 3486 89
imp 3440 3487
imp 3488 89
imp 3489 89
imp 236 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
+ 285 112
* 3499 3499
+ 3500 285
s 3501
* 3502 292
s 3503
= 7 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 5
= 570 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 320
imp 3518 89
imp 3519 89
imp 257 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 2768 3528
all 3529
imp 3530 89
imp 2764 3531
imp 3532 89
imp 3533 89
imp 236 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 127 8
imp 3543 89
imp 3542 3544
imp 3545 89
imp 3546 89
imp 3498 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
= 431 545
imp 3556 89
all 3557
imp 3558 89
+ 550 127
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
+ 112 671
* 3568 3568
+ 3569 112
s 3570
* 3571 292
s 3572
= 7 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 5
= 570 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 320
imp 3587 89
imp 3588 89
imp 257 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 563 3597
all 3598
imp 3599 89
imp 3567 3600
imp 3601 89
imp 3602 89
imp 236 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 379 374
* 3612 3612
+ 3613 379
s 3614
* 3615 259
s 3616
= 7 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 5
= 276 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 914
imp 3631 89
imp 3632 89
imp 3611 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
= 431 657
imp 3641 89
all 3642
imp 3643 89
+ 662 127
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
+ 112 285
* 3653 3653
+ 3654 112
s 3655
* 3656 570
s 3657
= 7 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 5
= 682 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
imp 3671 320
imp 3672 89
imp 3673 89
imp 257 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 675 3682
all 3683
imp 3684 89
imp 3652 3685
imp 3686 89
imp 3687 89
imp 236 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
+ 259 379
* 3697 3697
+ 3698 259
s 3699
* 3700 276
s 3701
= 7 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 5
= 559 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
imp 3715 914
imp 3716 89
imp 3717 89
imp 3696 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 2808 3726
imp 654 3597
all 3728
imp 3729 89
imp 650 3730
imp 3731 89
imp 3732 89
imp 236 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
+ 112 292
* 3742 3742
+ 3743 112
s 3744
* 3745 682
s 3746
= 7 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 5
= 782 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 320
imp 3761 89
imp 3762 89
imp 257 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 761 3771
all 3772
imp 3773 89
imp 757 3774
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
+ 127 259
* 3786 3786
+ 3787 127
s 3788
* 3789 559
s 3790
= 7 3791
imp 3792 89
all 3793
imp 3794 89
* 1 3791
+ 3796 5
= 671 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3795 3802
imp 3803 89
imp 3804 914
imp 3805 89
imp 3806 89
imp 3785 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3741 3815
all 3816
imp 654 702
all 3818
imp 3819 89
imp 650 3820
imp 3821 89
imp 3822 89
imp 236 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 975 782
s 3832
= 7 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 5
= 789 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
imp 3846 320
imp 3847 89
imp 3848 89
imp 257 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 761 3857
all 3858
imp 3859 89
imp 757 3860
imp 3861 89
imp 3862 89
imp 236 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
* 1019 671
s 3872
= 7 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 5
= 285 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 914
imp 3887 89
imp 3888 89
imp 3871 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3831 3897
all 3898
all 3899
= 782 939
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 937 3905
imp 3906 89
imp 3907 320
imp 3908 89
imp 3909 89
imp 257 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 654 3918
all 3919
imp 3920 89
imp 650 3921
imp 3922 89
imp 3923 89
imp 236 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
= 2689 983
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 981 3937
imp 3938 89
imp 3939 320
imp 3940 89
imp 3941 89
imp 257 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 761 3950
all 3951
imp 3952 89
imp 757 3953
imp 3954 89
imp 3955 89
imp 236 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
= 292 1027
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 1025 3969
imp 3970 89
imp 3971 914
imp 3972 89
imp 3973 89
imp 3964 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3932 3982
all 3983
all 3984
all 3985
spec 1050 374 2093
spec 3986 248 3987
spec 3900 112 3988
spec 3817 127 3989
spec 3727 1 3990
mp 2568 3991 2093
= 431 1914
imp 3993 89
all 3994
imp 3995 89
+ 1919 127
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
* 2851 5
s 4005
= 258 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 112
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
= 7 782
imp 4020 89
all 4021
imp 4022 89
imp 4023 3040
all 4024
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4028 89
imp 236 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 320
imp 4038 89
imp 4039 89
imp 257 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 1931 4048
all 4049
imp 4050 89
imp 4004 4051
imp 4052 89
imp 4053 89
imp 236 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
+ 292 112
* 4063 4063
+ 4064 292
s 4065
* 4066 570
s 4067
= 7 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 5
= 682 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 4081 320
imp 4082 89
imp 4083 89
imp 257 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 1931 4092
all 4093
imp 4094 89
imp 1927 4095
imp 4096 89
imp 4097 89
imp 236 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
= 248 8
imp 4107 89
imp 4106 4108
imp 4109 89
imp 4110 89
imp 4062 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
= 431 1709
imp 4120 89
all 4121
imp 4122 89
+ 1714 127
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
s 782
* 4132 5
s 4133
= 258 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 112
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
= 7 789
imp 4148 89
all 4149
imp 4150 89
* 284 3020
s 4152
= 7 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 5
= 3191 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
imp 4166 320
imp 4167 89
imp 4168 89
imp 257 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4151 4177
all 4178
imp 4179 89
imp 4147 4180
imp 4181 89
imp 4182 89
imp 236 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 320
imp 4192 89
imp 4193 89
imp 257 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 1726 4202
all 4203
imp 4204 89
imp 4131 4205
imp 4206 89
imp 4207 89
imp 236 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
+ 570 112
* 4217 4217
+ 4218 570
s 4219
* 4220 682
s 4221
= 7 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 5
= 782 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 320
imp 4236 89
imp 4237 89
imp 257 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 1726 4246
all 4247
imp 4248 89
imp 1722 4249
imp 4250 89
imp 4251 89
imp 236 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 374 8
imp 4261 89
imp 4260 4262
imp 4263 89
imp 4264 89
imp 4216 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 675 4202
all 4274
imp 4275 89
imp 3652 4276
imp 4277 89
imp 4278 89
imp 236 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 675 4246
all 4288
imp 4289 89
imp 670 4290
imp 4291 89
imp 4292 89
imp 236 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 4108
imp 4302 89
imp 4303 89
imp 4287 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
+ 742 1
= 4312 262
imp 4313 89
all 4314
imp 4315 89
+ 267 374
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 280 2907
all 4325
imp 4326 89
imp 4324 4327
imp 4328 89
imp 4329 89
imp 236 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
s 2851
* 4339 5
s 4340
= 258 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 112
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
= 7 4132
imp 4355 89
all 4356
imp 4357 89
imp 4358 3040
all 4359
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 89
imp 236 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 320
imp 4373 89
imp 4374 89
imp 257 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 563 4383
all 4384
imp 4385 89
imp 558 4386
imp 4387 89
imp 4388 89
imp 236 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
= 431 1439
imp 4398 89
all 4399
imp 4400 89
+ 1444 127
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
s 789
* 4410 5
s 4411
= 258 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 112
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
= 7 2689
imp 4426 89
all 4427
imp 4428 89
* 284 3191
s 4430
= 7 4431
imp 4432 89
all 4433
imp 4434 89
v n22
* 1 4431
+ 4437 5
= 4436 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4435 4443
imp 4444 89
imp 4445 320
imp 4446 89
imp 4447 89
imp 257 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4429 4456
all 4457
imp 4458 89
imp 4425 4459
imp 4460 89
imp 4461 89
imp 236 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 320
imp 4471 89
imp 4472 89
imp 257 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 1456 4481
all 4482
imp 4483 89
imp 4409 4484
imp 4485 89
imp 4486 89
imp 236 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
+ 682 112
* 4496 4496
+ 4497 682
s 4498
* 4499 782
s 4500
= 7 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 5
= 789 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
imp 4514 320
imp 4515 89
imp 4516 89
imp 257 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 1456 4525
all 4526
imp 4527 89
imp 1452 4528
imp 4529 89
imp 4530 89
imp 236 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 914
imp 4540 89
imp 4541 89
imp 4495 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4397 4550
spec 4551 112 2093
mp 4338 4552 2093
= 431 2593
imp 4554 89
all 4555
imp 4556 89
+ 2598 127
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 2610 4481
all 4566
imp 4567 89
imp 4565 4568
imp 4569 89
imp 4570 89
imp 236 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 2610 4525
all 4580
imp 4581 89
imp 2606 4582
imp 4583 89
imp 4584 89
imp 236 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 379 8
imp 4594 89
imp 4593 4595
imp 4596 89
imp 4597 89
imp 4579 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
= 431 2477
imp 4607 89
all 4608
imp 4609 89
+ 2482 127
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
s 2689
* 4619 5
s 4620
= 258 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 112
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
= 7 2862
imp 4635 89
all 4636
imp 4637 89
* 284 4436
s 4639
= 7 4640
imp 4641 89
all 4642
imp 4643 89
v n23
* 1 4640
+ 4646 5
= 4645 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4644 4652
imp 4653 89
imp 4654 320
imp 4655 89
imp 4656 89
imp 257 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4638 4665
all 4666
imp 4667 89
imp 4634 4668
imp 4669 89
imp 4670 89
imp 236 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 320
imp 4680 89
imp 4681 89
imp 257 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 2495 4690
all 4691
imp 4692 89
imp 4618 4693
imp 4694 89
imp 4695 89
imp 236 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
+ 782 112
* 4705 4705
+ 4706 782
s 4707
* 4708 789
s 4709
= 7 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 5
= 2689 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 320
imp 4724 89
imp 4725 89
imp 257 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 2495 4734
all 4735
imp 4736 89
imp 2490 4737
imp 4738 89
imp 4739 89
imp 236 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
= 259 8
imp 4749 89
imp 4748 4750
imp 4751 89
imp 4752 89
imp 4704 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
+ 248 379
s 4762
+ 4763 1
= 4764 2593
imp 4765 89
all 4766
imp 4767 89
+ 2598 4762
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4768 4774
imp 4775 89
imp 4776 4568
imp 4777 89
imp 4778 89
imp 236 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
+ 17 127
+ 4788 1
= 379 4789
imp 4790 89
imp 4593 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
+ 5 112
spec 4759 4800 2093
+ 127 374
s 4802
+ 4803 1
= 4804 1709
imp 4805 89
all 4806
imp 4807 89
+ 1714 4802
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4808 4814
imp 4815 89
imp 4816 4205
imp 4817 89
imp 4818 89
imp 236 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
+ 112 248
s 4828
+ 4829 1
= 4830 1709
imp 4831 89
all 4832
imp 4833 89
+ 1714 4828
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 4249
imp 4843 89
imp 4844 89
imp 236 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
+ 4800 42
= 374 4854
imp 4855 89
imp 4853 4856
imp 4857 89
imp 4858 89
imp 4827 4859
imp 4860 89
spec 4797 42 2093
= 4312 1439
imp 4863 89
all 4864
imp 4865 89
+ 1444 374
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 1456 3771
all 4875
imp 4876 89
imp 4874 4877
imp 4878 89
imp 4879 89
imp 236 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
+ 432 1
= 4889 1439
imp 4890 89
all 4891
imp 4892 89
+ 1444 248
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4901 4484
imp 4902 89
imp 4903 89
imp 236 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
+ 112 570
* 4913 4913
+ 4914 112
s 4915
* 4916 782
s 4917
= 7 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 5
= 789 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 320
imp 4932 89
imp 4933 89
imp 257 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 781 4942
all 4943
imp 4944 89
imp 777 4945
imp 4946 89
imp 4947 89
imp 236 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
+ 248 112
s 4957
+ 4958 1
= 4959 2593
imp 4960 89
all 4961
imp 4962 89
+ 2598 4957
= 17 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 4971 4568
imp 4972 89
imp 4973 89
imp 236 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4956 4982
imp 4912 4983
= 431 764
imp 4985 89
all 4986
imp 4987 89
+ 769 127
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 781 4690
all 4997
imp 4998 89
imp 4996 4999
imp 5000 89
imp 5001 89
imp 236 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
+ 112 682
* 5011 5011
+ 5012 112
s 5013
* 5014 789
s 5015
= 7 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 5
= 2689 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 320
imp 5030 89
imp 5031 89
imp 257 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 3332 5040
all 5041
imp 5042 89
imp 3328 5043
imp 5044 89
imp 5045 89
imp 236 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
= 1576 2477
imp 5055 89
all 5056
imp 5057 89
+ 2482 1574
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 4693
imp 5067 89
imp 5068 89
imp 236 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5054 5077
imp 5010 5078
all 5079
s 2862
* 5081 5
s 5082
= 258 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 112
= 17 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
= 7 3020
imp 5097 89
all 5098
imp 5099 89
* 284 4645
s 5101
= 7 5102
imp 5103 89
all 5104
imp 5105 89
v n24
* 1 5102
+ 5108 5
= 5107 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5106 5114
imp 5115 89
imp 5116 320
imp 5117 89
imp 5118 89
imp 257 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5100 5127
all 5128
imp 5129 89
imp 5096 5130
imp 5131 89
imp 5132 89
imp 236 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 320
imp 5142 89
imp 5143 89
imp 257 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 1436 5152
all 5153
imp 5154 89
imp 1432 5155
imp 5156 89
imp 5157 89
imp 236 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 1596 5152
all 5167
imp 5168 89
imp 1592 5169
imp 5170 89
imp 5171 89
imp 236 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 3473 5180
imp 5166 5181
all 5182
all 5183
* 284 5107
s 5185
= 7 5186
imp 5187 89
all 5188
imp 5189 89
v n25
* 1 5186
+ 5192 5
= 5191 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5190 5198
imp 5199 89
imp 5200 320
imp 5201 89
imp 5202 89
imp 257 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 1456 5211
all 5212
imp 5213 89
imp 1452 5214
imp 5215 89
imp 5216 89
imp 236 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 320
imp 5226 89
imp 5227 89
imp 257 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 1436 5236
all 5237
imp 5238 89
imp 1432 5239
imp 5240 89
imp 5241 89
imp 236 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 761 3040
all 5251
imp 5252 89
imp 1533 5253
imp 5254 89
imp 5255 89
imp 236 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 1596 5236
all 5265
imp 5266 89
imp 1592 5267
imp 5268 89
imp 5269 89
imp 236 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5264 5278
imp 5250 5279
all 5280
all 5281
all 5282
v n26
= 5284 1464
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 1462 5289
imp 5290 89
imp 5291 320
imp 5292 89
imp 5293 89
imp 257 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 1456 5302
all 5303
imp 5304 89
imp 1452 5305
imp 5306 89
imp 5307 89
imp 236 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 320
imp 5317 89
imp 5318 89
imp 257 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 1436 5327
all 5328
imp 5329 89
imp 1432 5330
imp 5331 89
imp 5332 89
imp 236 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
= 3191 1541
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 1539 5346
imp 5347 89
imp 5348 320
imp 5349 89
imp 5350 89
imp 257 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 761 5359
all 5360
imp 5361 89
imp 1533 5362
imp 5363 89
imp 5364 89
imp 236 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 1596 5327
all 5374
imp 5375 89
imp 1592 5376
imp 5377 89
imp 5378 89
imp 236 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5373 5387
imp 5341 5388
all 5389
all 5390
all 5391
all 5392
spec 1617 559 2093
spec 5393 276 5394
spec 5283 259 5395
spec 5184 379 5396
spec 5080 5 5397
spec 4984 112 5398
mp 4287 5399 2093
mp 4888 5400 2093
mp 4827 2093 5401
+ 276 259
* 5403 5403
+ 5404 276
s 5405
* 5406 559
s 5407
= 258 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 112
= 671 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 4409 4528
imp 5422 89
imp 5423 89
imp 236 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
+ 559 276
* 5433 5433
+ 5434 559
s 5435
* 5436 671
s 5437
= 7 5438
imp 5439 89
all 5440
imp 5441 89
* 1 5438
+ 5443 5
= 285 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
= 1576 2593
imp 5452 89
all 5453
imp 5454 89
+ 2598 1574
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 4582
imp 5464 89
imp 5465 89
imp 236 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5451 5474
imp 5432 5475
imp 781 4734
all 5477
imp 5478 89
imp 4996 5479
imp 5480 89
imp 5481 89
imp 236 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
+ 671 559
* 5491 5491
+ 5492 671
s 5493
* 5494 285
s 5495
= 7 5496
imp 5497 89
all 5498
imp 5499 89
* 1 5496
+ 5501 5
= 292 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
imp 5066 4737
imp 5510 89
imp 5511 89
imp 236 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5509 5520
imp 5490 5521
all 5522
+ 789 112
* 5524 5524
+ 5525 789
s 5526
* 5527 2689
s 5528
= 7 5529
imp 5530 89
all 5531
imp 5532 89
* 1 5529
+ 5534 5
= 2862 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5533 5540
imp 5541 89
imp 5542 320
imp 5543 89
imp 5544 89
imp 257 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 1436 5553
all 5554
imp 5555 89
imp 1432 5556
imp 5557 89
imp 5558 89
imp 236 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 1596 5553
all 5568
imp 5569 89
imp 1592 5570
imp 5571 89
imp 5572 89
imp 236 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 3517 5581
imp 5567 5582
all 5583
all 5584
* 1622 2862
s 5586
= 7 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 5
= 3020 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5600 320
imp 5601 89
imp 5602 89
imp 257 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 1436 5611
all 5612
imp 5613 89
imp 1432 5614
imp 5615 89
imp 5616 89
imp 236 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
* 1665 570
s 5626
= 7 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 5
= 682 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
imp 1596 5611
all 5641
imp 5642 89
imp 1592 5643
imp 5644 89
imp 5645 89
imp 236 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5640 5654
imp 5625 5655
all 5656
all 5657
all 5658
= 3191 1630
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 1628 5664
imp 5665 89
imp 5666 320
imp 5667 89
imp 5668 89
imp 257 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 1436 5677
all 5678
imp 5679 89
imp 1432 5680
imp 5681 89
imp 5682 89
imp 236 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
= 782 1673
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 1671 5696
imp 5697 89
imp 1596 5677
all 5699
imp 5700 89
imp 1592 5701
imp 5702 89
imp 5703 89
imp 236 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5698 5712
imp 5691 5713
all 5714
all 5715
all 5716
all 5717
spec 1701 559 2093
spec 5718 276 5719
spec 5659 259 5720
spec 5585 379 5721
spec 5523 1 5722
spec 5476 17 5723
mp 4301 5724 2093
mp 5421 5725 2093
mp 4853 2093 5726
= 379 1
+ 248 127
+ 1 248
+ 4788 4800
= 5730 5731
= 1 374
refl 248
law 5734
subst 5733 248 8 2093 5735
= 19 5731
+ 112 17
= 1 248
refl 127
law 5740
subst 5739 127 5738 2093 5741
+ 18 1574
= 5743 1
+ 17 112
+ 5 5745
+ 1 5746
= 1 5731
= 5731 1
+ 1 5745
+ 5 5750
+ 112 8
+ 5 113
= 5752 5753
all 5754
spec 34 5 2093
spec 5755 1 5756
spec 32 5745 5757
+ 112 42
+ 5 5759
+ 127 4800
+ 17 5761
= 5762 25
= 5761 1
+ 1 5738
+ 5 1574
= 5766 8
+ 1 127
= 128 5768
spec 15 112 2093
spec 5769 17 5770
refl 5765
law 5772
subst 5767 5738 5745 5771 5773
+ 127 8
+ 5 128
= 5775 5776
+ 248 8
+ 248 1
+ 5 5779
= 5778 5780
all 5781
spec 34 112 2093
spec 5782 1 5783
spec 5777 17 5784
subst 5764 5765 5750 5774 5785
refl 5760
law 5787
subst 5763 5759 5750 5786 5788
+ 17 128
= 4789 5790
= 159 5752
all 5792
spec 23 5 2093
spec 5793 112 5794
spec 5791 42 5795
subst 5749 5760 5751 5789 5796
subst 5749 5751 5747 5758 5797
refl 4854
law 5799
subst 5748 4854 5747 5798 5800
+ 13 5745
+ 5 17
+ 5803 1
= 5804 31
spec 23 1 2093
spec 22 5 5806
spec 5805 5745 5807
+ 13 5738
+ 5803 1574
= 5810 5804
refl 5809
law 5812
subst 5811 5738 5745 5771 5813
+ 1 1574
= 5743 5815
= 25 42
spec 15 5 2093
spec 5817 1 5818
+ 8 5738
refl 5820
law 5821
subst 5816 8 13 5819 5822
subst 5744 5809 5802 5814 5823
subst 5744 5802 5747 5808 5824
subst 5744 5747 4854 5801 5825
subst 5737 5738 127 5742 5826
subst 5732 8 248 5736 5827
subst 5728 5729 4854 5828 2093
mp 4855 5727 5829
intro 5830
mp 4858 5402 5831
intro 5832
mp 4861 4862 5833
intro 5834
mp 4799 4801 5835
intro 5836
intro 5837
mp 4107 2093 2093
intro 5839
intro 5840
mp 4302 2093 5841
intro 5842
dne 5843
mp 4107 5838 5844
intro 5845
mp 4301 2093 2093
intro 5847
intro 5848
mp 4302 2093 5849
intro 5850
dne 5851
mp 4301 5846 5852
intro 5853
mp 4303 2093 2093
intro 5855
intro 5856
mp 4305 2093 5857
intro 5858
dne 5859
mp 4303 5854 5860
intro 5861
mp 4287 2093 2093
intro 5863
intro 5864
mp 4305 2093 5865
intro 5866
dne 5867
mp 4287 5862 5868
intro 5869
mp 4306 5870 2093
mp 4761 2093 5871
intro 5872
gen 5873
mp 4308 2093 5874
intro 5875
dne 5876
mp 4606 2093 5877
intro 5878
gen 5879
mp 4311 4553 5880
intro 5881
dne 5882
intro 5883
mp 913 2093 2093
intro 5885
intro 5886
mp 3631 2093 5887
intro 5888
dne 5889
mp 913 5884 5890
intro 5891
mp 3630 2093 2093
intro 5893
intro 5894
mp 3631 2093 5895
intro 5896
dne 5897
mp 3630 5892 5898
intro 5899
mp 3632 2093 2093
intro 5901
intro 5902
mp 3634 2093 5903
intro 5904
dne 5905
mp 3632 5900 5906
intro 5907
mp 3611 2093 2093
intro 5909
intro 5910
mp 3634 2093 5911
intro 5912
dne 5913
mp 3611 5908 5914
intro 5915
mp 3635 5916 2093
mp 4273 2093 5917
intro 5918
gen 5919
mp 3637 2093 5920
intro 5921
dne 5922
mp 4119 2093 5923
intro 5924
gen 5925
mp 3640 3992 5926
intro 5927
dne 5928
intro 5929
mp 2569 2093 5887
intro 5931
dne 5932
mp 913 5930 5933
intro 5934
mp 2568 2093 2093
intro 5936
intro 5937
mp 2569 2093 5938
intro 5939
dne 5940
mp 2568 5935 5941
intro 5942
mp 2570 2093 2093
intro 5944
intro 5945
mp 2572 2093 5946
intro 5947
dne 5948
mp 2570 5943 5949
intro 5950
mp 2534 2093 2093
intro 5952
intro 5953
mp 2572 2093 5954
intro 5955
dne 5956
mp 2534 5951 5957
intro 5958
mp 2573 5959 2093
mp 3555 2093 5960
intro 5961
gen 5962
mp 2575 2093 5963
intro 5964
dne 5965
mp 3428 2093 5966
intro 5967
gen 5968
mp 2578 3301 5969
intro 5970
dne 5971
intro 5972
gen 5973
intro 5974
gen 5975
mp 1911 2474 5976
gen 5977
gen 5978
gen 5979
intro 5980
s 5729
+ 5982 1
= 5983 1839
imp 5984 89
all 5985
imp 5986 89
+ 1844 5729
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 1885
imp 5996 89
imp 5997 89
imp 236 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
+ 374 248
s 6007
+ 6008 1
= 6009 2537
imp 6010 89
all 6011
imp 6012 89
+ 2542 6007
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 3404
imp 6022 89
imp 6023 89
imp 236 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
= 169 543
imp 6033 89
all 6034
imp 6035 89
= 7 1175
imp 6037 89
all 6038
imp 6039 89
* 1 1175
+ 6041 5
= 374 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
imp 6049 497
imp 6036 6050
all 6051
all 6052
imp 6053 89
imp 6021 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
= 169 655
imp 6062 89
all 6063
imp 6064 89
imp 1305 497
imp 6065 6066
all 6067
all 6068
imp 6069 89
imp 2764 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
= 276 1393
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 1391 6083
imp 6084 89
imp 6085 497
imp 1385 6086
all 6087
all 6088
imp 6089 89
imp 1381 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
all 6098
all 6099
spec 1416 5 2093
spec 6100 1 6101
spec 1414 430 6102
spec 6078 5738 6103
s 3612
+ 6105 1
= 6106 2751
imp 6107 89
all 6108
imp 6109 89
+ 2756 3612
= 17 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6110 6116
imp 6117 89
imp 6118 3531
imp 6119 89
imp 6120 89
imp 236 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
s 3697
+ 6130 1
= 6131 1914
imp 6132 89
all 6133
imp 6134 89
+ 1919 3697
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 4095
imp 6144 89
imp 6145 89
imp 236 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
= 112 229
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 227 6159
imp 6160 89
= 112 6111
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6110 6166
imp 6167 89
= 374 250
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 247 6173
imp 6174 89
= 374 312
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 310 6180
imp 6181 89
imp 6182 89
imp 3517 6183
imp 6184 89
imp 6185 89
imp 6175 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 2768 6194
all 6195
imp 6196 89
imp 6168 6197
imp 6198 89
imp 6199 89
imp 6161 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
spec 6152 5 2093
spec 6203 1 2093
* 51 112
s 6208
= 216 6209
imp 6210 89
all 6211
imp 6212 89
* 1 6209
+ 6214 0
= 127 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6213 6220
imp 6221 89
= 216 849
imp 6223 89
all 6224
imp 6225 89
= 216 260
imp 6227 89
all 6228
imp 6229 89
* 51 127
s 6231
= 7 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 5
= 248 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
* 51 17
s 6246
= 7 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 5
= 112 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
imp 6245 6260
imp 6230 6261
spec 6052 0 2093
spec 6262 0 6263
spec 220 374 2093
mp 6226 6264 6265
mp 6222 6266 2093
mp 236 2093 6267
mp 6021 2093 2093
= 1 379
imp 6270 89
* 241 374
s 6272
= 169 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 17
= 379 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
* 304 374
s 6287
= 303 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 18
= 379 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
imp 3390 6302
imp 6303 89
imp 6304 89
imp 6286 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
* 241 379
s 6313
= 169 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 17
= 259 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
* 304 379
s 6328
= 303 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 18
= 259 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6342 89
imp 3517 6343
imp 6344 89
imp 6345 89
imp 6327 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 280 6354
spec 6355 1 2093
mp 868 6356 2093
* 430 248
s 6358
= 169 6359
imp 6360 89
all 6361
imp 6362 89
* 1 6359
+ 6364 17
= 374 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6363 6370
imp 6371 89
+ 285 127
* 6373 6373
+ 6374 285
s 6375
* 6376 292
s 6377
= 7 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 5
= 570 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
* 635 248
s 6392
= 303 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 18
= 374 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 89
imp 6391 6407
imp 6408 89
imp 6409 89
imp 6372 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
* 432 374
s 6419
= 169 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 17
= 379 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
+ 292 248
* 6434 6434
+ 6435 292
s 6436
* 6437 570
s 6438
= 7 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 5
= 682 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
* 1577 374
s 6453
= 303 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 18
= 379 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 89
imp 6452 6468
imp 6469 89
imp 6470 89
imp 6433 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
= 258 6359
imp 6480 89
all 6481
imp 6482 89
+ 6364 112
= 374 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
s 135
+ 6492 1
= 6493 6393
imp 6494 89
all 6495
imp 6496 89
+ 6398 135
= 374 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
imp 6505 89
imp 6391 6506
imp 6507 89
imp 6508 89
imp 6491 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
spec 6477 5 2093
spec 6512 1 2093
= 258 655
imp 6517 89
all 6518
imp 6519 89
= 431 1437
imp 6521 89
all 6522
imp 6523 89
* 430 379
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 259 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
= 7 6359
imp 6540 89
all 6541
imp 6542 89
+ 6364 5
= 374 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6543 6549
imp 6550 89
imp 6539 6551
imp 6524 6552
= 169 762
imp 6554 89
all 6555
imp 6556 89
* 168 259
s 6558
= 7 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 5
= 276 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 1305
imp 6557 6573
all 6574
spec 6575 17 2093
spec 6553 5 6576
mp 6520 6577 2093
mp 6286 6578 2093
mp 257 2093 6579
mp 3390 2093 2093
+ 304 1
= 6582 655
imp 6583 89
all 6584
imp 6585 89
+ 635 1
= 6587 1437
imp 6588 89
all 6589
imp 6590 89
* 635 379
s 6592
= 7 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 5
= 259 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
= 7 6393
imp 6607 89
all 6608
imp 6609 89
+ 6398 5
= 374 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6606 6618
imp 6591 6619
spec 6575 168 2093
spec 6620 8 6621
= 258 559
imp 6623 89
all 6624
imp 6625 89
= 431 5
imp 6627 89
all 6628
imp 6629 89
= 6587 6
imp 6631 89
all 6632
imp 6633 89
imp 6630 6634
spec 175 168 2093
spec 6635 276 6636
mp 6626 6637 2093
mp 6586 6622 6638
mp 6301 6639 2093
mp 319 6581 6640
intro 6641
mp 3392 6580 6642
intro 6643
mp 3395 6516 6644
intro 6645
mp 6514 6515 6646
intro 6647
intro 6648
mp 6301 2093 2093
intro 6650
intro 6651
mp 6303 2093 6652
intro 6653
dne 6654
mp 6301 6649 6655
intro 6656
intro 6581
intro 6658
mp 6303 2093 6659
intro 6660
dne 6661
mp 3390 6657 6662
intro 6663
mp 6304 2093 2093
intro 6665
intro 6666
mp 6306 2093 6667
intro 6668
dne 6669
mp 6304 6664 6670
intro 6671
mp 6286 2093 2093
intro 6673
intro 6674
mp 6306 2093 6675
intro 6676
dne 6677
mp 6286 6672 6678
intro 6679
mp 6307 6680 2093
mp 6479 2093 6681
intro 6682
gen 6683
mp 6309 2093 6684
intro 6685
dne 6686
mp 6418 2093 6687
intro 6688
gen 6689
mp 6312 6357 6690
intro 6691
dne 6692
intro 6693
= 8 259
imp 6695 89
all 6696
imp 6697 89
spec 210 1 2093
spec 209 379 6699
spec 1082 1 2093
spec 1081 379 6701
mp 2554 6702 2093
mp 6698 6700 6703
mp 6271 6704 2093
mp 868 6694 6705
mp 3401 2093 6706
intro 6707
= 169 1178
imp 6709 89
all 6710
imp 6711 89
* 1 1178
+ 6713 17
= 374 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6712 6719
imp 6720 89
* 304 248
s 6722
= 303 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 18
= 374 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
imp 6736 89
imp 3517 6737
imp 6738 89
imp 6739 89
imp 6721 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
= 1 5
refl 1
law 6750
subst 6749 1 379 2093 6751
+ 260 1
* 543 112
s 6754
= 6753 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 259
= 127 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
+ 259 5
s 6769
+ 6770 1
* 1912 112
s 6772
= 6771 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 6769
= 127 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
imp 6786 89
imp 5451 6787
imp 6788 89
imp 6789 89
imp 6768 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
* 655 127
s 6796
= 169 6797
imp 6798 89
all 6799
imp 6800 89
* 1 6797
+ 6802 17
= 248 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6801 6808
imp 6809 89
* 1707 127
s 6811
= 303 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 18
= 248 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
imp 6825 89
imp 5509 6826
imp 6827 89
imp 6828 89
imp 6810 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
spec 6835 374 2093
+ 849 1
* 260 17
s 6838
= 6837 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 379
= 112 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
= 4312 5408
imp 6853 89
all 6854
imp 6855 89
+ 5413 374
= 671 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
* 2749 17
s 6865
= 6106 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 3612
= 112 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
imp 6864 6880
imp 6881 89
imp 6882 89
imp 6852 6883
imp 6884 89
spec 6793 248 2093
* 260 127
s 6887
= 6837 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 379
= 248 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
= 6753 260
imp 6902 89
all 6903
imp 6904 89
+ 543 1
= 6906 543
imp 6907 89
all 6908
imp 6909 89
* 543 248
s 6911
= 7 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 5
= 374 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
= 7 6755
imp 6926 89
all 6927
imp 6928 89
+ 6760 5
= 127 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
imp 6925 6937
imp 6910 6938
= 248 1346
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 1344 6944
imp 6945 89
imp 1305 6946
imp 6065 6947
all 6948
spec 6949 379 2093
spec 6939 374 6950
spec 92 849 2093
mp 6905 6951 6952
mp 6901 6953 2093
mp 6852 2093 6954
mp 6864 2093 2093
mp 6879 6956 2093
intro 6957
mp 6882 6955 6958
intro 6959
mp 6885 6886 6960
intro 6961
mp 6795 6836 6962
intro 6963
subst 6748 379 1 6752 6964
mp 3401 2093 6965
intro 6966
mp 6271 6708 6967
intro 6968
dne 6969
intro 6970
gen 6971
mp 3403 6269 6972
intro 6973
mp 6023 6268 6974
intro 6975
mp 6026 6207 6976
intro 6977
mp 6205 6206 6978
intro 6979
intro 6980
mp 6053 2093 2093
intro 6982
intro 6983
mp 6055 2093 6984
intro 6985
dne 6986
mp 6053 6981 6987
intro 6988
intro 6269
intro 6990
mp 6055 2093 6991
intro 6992
dne 6993
mp 6021 6989 6994
intro 6995
mp 6056 6996 2093
mp 6154 2093 6997
intro 6998
gen 6999
mp 6058 2093 7000
intro 7001
dne 7002
mp 6129 2093 7003
intro 7004
gen 7005
mp 6061 6104 7006
intro 7007
dne 7008
intro 7009
mp 1650 2093 2093
intro 7011
intro 7012
mp 1652 2093 7013
intro 7014
dne 7015
mp 1650 7010 7016
intro 7017
mp 1432 2093 2093
intro 7019
intro 7020
mp 1652 2093 7021
intro 7022
dne 7023
mp 1432 7018 7024
intro 7025
mp 1653 2093 2093
intro 7027
intro 7028
mp 1655 2093 7029
intro 7030
dne 7031
mp 1653 7026 7032
intro 7033
mp 236 2093 2093
intro 7035
intro 7036
mp 1655 2093 7037
intro 7038
dne 7039
mp 236 7034 7040
intro 7041
mp 1656 7042 2093
mp 6032 2093 7043
intro 7044
gen 7045
mp 1658 2093 7046
intro 7047
dne 7048
mp 6006 2093 7049
intro 7050
gen 7051
mp 1661 2093 7052
intro 7053
dne 7054
intro 7055
intro 7056
gen 7057
gen 7058
gen 7059
gen 7060
gen 7061
gen 7062
mp 1702 5981 7063
intro 7064
imp 5995 1859
imp 7066 89
imp 7067 89
imp 236 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 6021 3360
imp 7077 89
imp 7078 89
imp 236 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 6118 3487
imp 7088 89
imp 7089 89
imp 236 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 6143 4051
imp 7099 89
imp 7100 89
imp 236 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 3473 6183
imp 7110 89
imp 7111 89
imp 6175 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 2768 7120
all 7121
imp 7122 89
imp 6168 7123
imp 7124 89
imp 7125 89
imp 6161 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
spec 7107 5 2093
spec 7129 1 2093
imp 3346 6302
imp 7134 89
imp 7135 89
imp 6286 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 3473 6343
imp 7144 89
imp 7145 89
imp 6327 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 280 7154
spec 7155 1 2093
mp 868 7156 2093
* 872 2689
s 7158
= 7 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5
= 2862 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
imp 7172 320
imp 7173 89
imp 7174 89
imp 257 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 3459 7183
all 7184
imp 7185 89
imp 3455 7186
imp 7187 89
imp 7188 89
imp 236 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 6407
imp 7198 89
imp 7199 89
imp 6372 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
* 975 2862
s 7209
= 7 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 5
= 3020 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
imp 7223 320
imp 7224 89
imp 7225 89
imp 257 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 4023 7234
all 7235
imp 7236 89
imp 4019 7237
imp 7238 89
imp 7239 89
imp 236 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 6468
imp 7249 89
imp 7250 89
imp 6433 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7197 6506
imp 7260 89
imp 7261 89
imp 6491 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
spec 7257 5 2093
spec 7265 1 2093
mp 3346 2093 2093
mp 319 7270 6640
intro 7271
mp 3348 6580 7272
intro 7273
mp 3351 7269 7274
intro 7275
mp 7267 7268 7276
intro 7277
intro 7278
mp 7134 2093 6652
intro 7280
dne 7281
mp 6301 7279 7282
intro 7283
intro 7270
intro 7285
mp 7134 2093 7286
intro 7287
dne 7288
mp 3346 7284 7289
intro 7290
mp 7135 2093 2093
intro 7292
intro 7293
mp 7137 2093 7294
intro 7295
dne 7296
mp 7135 7291 7297
intro 7298
mp 7137 2093 6675
intro 7300
dne 7301
mp 6286 7299 7302
intro 7303
mp 7138 7304 2093
mp 7259 2093 7305
intro 7306
gen 7307
mp 7140 2093 7308
intro 7309
dne 7310
mp 7208 2093 7311
intro 7312
gen 7313
mp 7143 7157 7314
intro 7315
dne 7316
intro 7317
mp 868 7318 6705
mp 3357 2093 7319
intro 7320
imp 3473 6737
imp 7322 89
imp 7323 89
imp 6721 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 4956 6787
imp 7333 89
imp 7334 89
imp 6768 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 5054 6826
imp 7341 89
imp 7342 89
imp 6810 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
spec 7349 374 2093
= 6753 1439
imp 7351 89
all 7352
imp 7353 89
+ 1444 259
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 4877
imp 7363 89
imp 7364 89
imp 236 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 6880
imp 7374 89
imp 7375 89
imp 6852 7376
imp 7377 89
spec 7338 248 2093
mp 7373 2093 2093
mp 6879 7380 2093
intro 7381
mp 7375 6955 7382
intro 7383
mp 7378 7379 7384
intro 7385
mp 7340 7350 7386
intro 7387
subst 7332 379 1 6752 7388
mp 3357 2093 7389
intro 7390
mp 6271 7321 7391
intro 7392
dne 7393
intro 7394
gen 7395
mp 3359 6269 7396
intro 7397
mp 7078 6268 7398
intro 7399
mp 7081 7133 7400
intro 7401
mp 7131 7132 7402
intro 7403
intro 7404
mp 6053 7405 6987
intro 7406
mp 6021 7407 6994
intro 7408
mp 6056 7409 2093
mp 7109 2093 7410
intro 7411
gen 7412
mp 6058 2093 7413
intro 7414
dne 7415
mp 7098 2093 7416
intro 7417
gen 7418
mp 6061 6104 7419
intro 7420
dne 7421
intro 7422
mp 1509 2093 2093
intro 7424
intro 7425
mp 1511 2093 7426
intro 7427
dne 7428
mp 1509 7423 7429
intro 7430
mp 1511 2093 7021
intro 7432
dne 7433
mp 1432 7431 7434
intro 7435
mp 1512 2093 2093
intro 7437
intro 7438
mp 1514 2093 7439
intro 7440
dne 7441
mp 1512 7436 7442
intro 7443
mp 1514 2093 7037
intro 7445
dne 7446
mp 236 7444 7447
intro 7448
mp 1515 7449 2093
mp 7087 2093 7450
intro 7451
gen 7452
mp 1517 2093 7453
intro 7454
dne 7455
mp 7076 2093 7456
intro 7457
gen 7458
mp 1520 2093 7459
intro 7460
dne 7461
intro 7462
intro 7463
gen 7464
gen 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 1618 7065 7470
intro 7471
imp 1162 1098
imp 1059 7473
all 7474
+ 248 17
+ 7476 1
= 7477 5
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
imp 1059 7485
imp 7486 89
imp 7487 89
all 7488
+ 375 1
= 7490 5
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 1101 7495
imp 7496 89
imp 7497 89
imp 1059 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
spec 1111 113 2093
spec 7503 5 7504
= 169 379
imp 7506 89
all 7507
imp 7508 89
imp 6572 497
imp 7509 7510
all 7511
all 7512
imp 7513 89
imp 1432 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 1400 1353
imp 1385 7523
all 7524
all 7525
imp 7526 89
all 7527
= 5779 5
imp 7529 89
all 7530
imp 7531 89
= 8 248
imp 7533 89
all 7534
imp 7535 89
imp 7536 1098
imp 1059 7537
all 7538
+ 374 1
= 7540 5
imp 7541 89
all 7542
imp 7543 89
imp 6572 1353
imp 7509 7545
all 7546
all 7547
imp 7548 89
all 7549
imp 7550 89
imp 7544 7551
imp 7539 7552
imp 1059 7553
+ 379 1
= 7555 5
imp 7556 89
all 7557
imp 7558 89
* 168 276
s 7560
= 7 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 5
= 559 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
imp 7574 1353
imp 1290 7575
all 7576
all 7577
imp 7578 89
all 7579
imp 7580 89
imp 7559 7581
imp 1101 7582
imp 1059 7583
all 7584
+ 259 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
= 671 1298
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 1296 7595
imp 7596 89
imp 7597 1353
imp 1290 7598
all 7599
all 7600
imp 7601 89
all 7602
imp 7603 89
imp 7590 7604
imp 1101 7605
imp 1059 7606
all 7607
all 7608
spec 1366 127 2093
spec 7609 112 7610
spec 7585 17 7611
spec 7554 1 7612
mp 1059 7613 2093
mp 7475 7614 2093
= 5779 7476
imp 7616 89
all 7617
imp 7618 89
= 7540 375
imp 7620 89
all 7621
imp 7622 89
imp 7494 7544
imp 7623 7624
= 7555 17
imp 7626 89
all 7627
imp 7628 89
imp 108 7559
imp 7629 7630
all 7631
+ 127 5
spec 125 127 2093
spec 7632 7633 7634
spec 7625 1 7635
= 7633 7633
spec 7617 5 2093
refl 7633
law 7639
mp 7637 7638 7640
intro 7641
mp 7619 7636 7642
mp 7481 7643 2093
mp 7532 7615 7644
= 4889 744
imp 7646 89
all 7647
imp 7648 89
+ 749 248
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
= 169 259
imp 7658 89
all 7659
imp 7660 89
imp 7574 497
imp 7661 7662
all 7663
all 7664
imp 7665 89
imp 7657 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
* 432 112
s 7675
= 431 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 127
= 5 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
= 127 6042
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 6040 7694
imp 7695 89
= 112 6042
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 6040 7701
imp 7702 89
imp 7696 7703
imp 7509 7704
all 7705
all 7706
imp 7707 89
imp 7689 7708
imp 7709 89
imp 7710 89
all 7711
imp 7536 1210
imp 1059 7713
all 7714
= 8 374
imp 7716 89
all 7717
imp 7718 89
imp 7719 1276
imp 1059 7720
all 7721
* 742 127
s 7723
= 169 7724
imp 7725 89
all 7726
imp 7727 89
* 1 7724
+ 7729 17
= 5 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
= 248 1298
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 1296 7742
imp 7743 89
imp 7744 1312
imp 7661 7745
all 7746
all 7747
imp 7748 89
imp 7737 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 1094 7754
imp 7722 7755
imp 1272 7756
imp 1094 1166
imp 1059 7758
all 7759
= 5 6714
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 6712 7765
imp 7766 89
= 374 1393
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 1391 7772
imp 7773 89
= 112 1393
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 1391 7779
imp 7780 89
imp 7774 7781
imp 1290 7782
all 7783
all 7784
imp 7785 89
imp 7767 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 1162 7791
imp 7760 7792
imp 1158 7793
all 7794
spec 1328 1 2093
spec 1327 5 7796
spec 7795 112 7797
spec 7757 17 7798
mp 1055 7799 2093
mp 7715 7800 2093
= 7490 17
imp 7802 89
all 7803
imp 7804 89
= 113 375
imp 7806 89
all 7807
imp 7808 89
+ 379 127
= 128 7810
imp 7811 89
all 7812
imp 7813 89
+ 7810 1
= 7815 5
imp 7816 89
all 7817
imp 7818 89
imp 7819 1338
imp 7814 7820
= 5779 17
imp 7822 89
all 7823
imp 7824 89
imp 108 7532
imp 7825 7826
all 7827
spec 125 17 2093
spec 7828 7476 7829
spec 7821 5 7830
+ 17 248
= 7832 7476
spec 7807 248 2093
+ 1 112
= 113 7835
spec 15 17 2093
spec 7836 248 7837
mp 7833 7834 7838
intro 7839
mp 7809 7831 7840
mp 7805 7841 2093
mp 117 7801 7842
= 4312 851
imp 7844 89
all 7845
imp 7846 89
+ 856 374
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
= 169 276
imp 7856 89
all 7857
imp 7858 89
* 168 559
s 7860
= 7 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 5
= 671 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
imp 7874 497
imp 7859 7875
all 7876
all 7877
imp 7878 89
imp 7855 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
spec 7885 1 2093
imp 6572 7703
imp 7509 7889
all 7890
all 7891
imp 7892 89
imp 7689 7893
imp 7894 89
spec 7669 17 2093
mp 7689 2093 2093
= 258 259
imp 7898 89
all 7899
imp 7900 89
= 7 6273
imp 7902 89
all 7903
imp 7904 89
+ 6278 5
= 248 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
= 127 7906
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7905 7918
imp 7919 89
imp 7913 7920
imp 7901 7921
= 248 1393
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 1391 7927
imp 7928 89
imp 7774 7929
imp 7859 7930
all 7931
spec 7932 5 2093
spec 7922 1 7933
mp 7509 7934 2093
* 241 276
s 7936
= 7 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 5
= 559 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 7950 7913
imp 7901 7951
imp 7874 7774
imp 7859 7953
all 7954
spec 7955 5 2093
spec 7952 1 7956
mp 7509 7957 2093
mp 6572 7958 2093
mp 7696 7935 7959
intro 7960
intro 7961
gen 7962
gen 7963
mp 7892 7897 7964
intro 7965
mp 7895 7896 7966
intro 7967
mp 7671 7888 7968
intro 7969
intro 7970
mp 7707 2093 2093
intro 7972
intro 7973
mp 7709 2093 7974
intro 7975
dne 7976
mp 7707 7971 7977
intro 7978
intro 7897
intro 7980
mp 7709 2093 7981
intro 7982
dne 7983
mp 7689 7979 7984
intro 7985
mp 7710 7986 2093
mp 7887 2093 7987
intro 7988
gen 7989
mp 7712 7843 7990
intro 7991
dne 7992
mp 7674 2093 7993
intro 7994
gen 7995
mp 7528 7645 7996
intro 7997
dne 7998
intro 7999
mp 7481 2093 2093
intro 8001
intro 8002
mp 7483 2093 8003
intro 8004
dne 8005
mp 7481 8000 8006
intro 8007
mp 7475 2093 2093
intro 8009
intro 8010
mp 7483 2093 8011
intro 8012
dne 8013
mp 7475 8008 8014
intro 8015
mp 7484 2093 2093
intro 8017
intro 8018
mp 7486 2093 8019
intro 8020
dne 8021
mp 7484 8016 8022
intro 8023
mp 1059 2093 2093
intro 8025
intro 8026
mp 7486 2093 8027
intro 8028
dne 8029
mp 1059 8024 8030
intro 8031
mp 7487 8032 2093
mp 7522 2093 8033
intro 8034
gen 8035
mp 7489 7505 8036
intro 8037
dne 8038
gen 8039
gen 8040
gen 8041
gen 8042
mp 1417 7472 8043
intro 8044
= 169 127
imp 8046 89
all 8047
imp 8048 89
imp 1400 7703
imp 8049 8050
all 8051
all 8052
imp 8053 89
all 8054
imp 8055 89
imp 1094 8056
all 8057
= 25 17
imp 8059 89
all 8060
imp 8061 89
spec 8057 5 2093
spec 92 5 2093
mp 8062 8063 8064
intro 8065
= 169 430
imp 8067 89
all 8068
imp 8069 89
imp 8070 8050
all 8071
all 8072
imp 8073 89
all 8074
imp 8075 89
imp 1217 8076
imp 8057 8077
all 8078
= 2 17
imp 8080 89
all 8081
imp 8082 89
= 169 0
imp 8084 89
all 8085
imp 8086 89
imp 8087 1354
all 8088
all 8089
imp 8090 89
all 8091
imp 8092 89
imp 8083 8093
ind 8057
= 0 490
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 488 8100
imp 8101 89
imp 6049 8102
imp 8087 8103
all 8104
all 8105
spec 8091 0 2093
= 169 17
imp 8108 89
all 8109
imp 8110 89
spec 181 5 2093
= 258 0
imp 8113 89
all 8114
imp 8115 89
= 258 5
imp 8117 89
all 8118
imp 8119 89
imp 97 8120
imp 8116 8121
= 431 17
imp 8123 89
all 8124
imp 8125 89
imp 108 6630
imp 8126 8127
all 8128
spec 125 6 2093
spec 8129 0 8130
spec 8122 5 8131
mp 8087 8132 2093
spec 97 5 2093
mp 8083 8133 8134
mp 8111 8112 8135
intro 8136
dne 8137
intro 8138
intro 8139
gen 8140
gen 8141
mp 8106 8107 8142
intro 8143
intro 8144
mp 8094 8095 8145
mp 1094 2093 2093
= 169 432
imp 8148 89
all 8149
imp 8150 89
imp 6572 1312
imp 8151 8152
all 8153
all 8154
imp 8155 89
all 8156
imp 8157 89
= 379 7906
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 7905 8163
imp 8164 89
imp 8165 89
all 8166
imp 1400 89
all 8168
imp 8169 89
= 276 490
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 488 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
all 8180
spec 1134 248 2093
spec 8181 127 8182
spec 8170 5 8183
= 169 742
imp 8185 89
all 8186
imp 8187 89
imp 7574 7781
imp 8188 8189
all 8190
all 8191
imp 8192 89
all 8193
imp 8194 89
= 5 6365
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 6363 8200
imp 8201 89
imp 7929 7781
imp 1385 8203
all 8204
all 8205
imp 8206 89
imp 8202 8207
imp 8208 89
imp 8209 89
all 8210
= 216 248
imp 8212 89
all 8213
imp 8214 89
= 59 374
imp 8216 89
all 8217
imp 8218 89
imp 7536 8219
imp 1059 8220
all 8221
= 5 6426
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 6424 8227
imp 8228 89
= 374 6565
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 6563 8234
imp 8235 89
= 112 6565
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 6563 8241
imp 8242 89
imp 8236 8243
imp 7509 8244
all 8245
all 8246
imp 8247 89
imp 8229 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 7536 8253
imp 8222 8254
imp 8215 8255
= 216 374
imp 8257 89
all 8258
imp 8259 89
= 59 379
imp 8261 89
all 8262
imp 8263 89
imp 1094 8264
imp 1059 8265
all 8266
= 5 6320
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 6318 8272
imp 8273 89
= 379 7567
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 7565 8279
imp 8280 89
= 112 7567
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 7565 8286
imp 8287 89
imp 8281 8288
imp 1290 8289
all 8290
all 8291
imp 8292 89
imp 8274 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 7719 8298
imp 8267 8299
imp 8260 8300
all 8301
= 259 1298
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 1296 8307
imp 8308 89
imp 8309 1312
imp 1290 8310
all 8311
all 8312
imp 8313 89
imp 1286 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 1094 8319
imp 1279 8320
imp 1272 8321
all 8322
all 8323
spec 1328 5 2093
spec 8324 112 8325
spec 8302 17 8326
spec 8256 1 8327
mp 1158 8328 2093
= 8 379
imp 8330 89
all 8331
imp 8332 89
imp 8333 8219
imp 1059 8334
spec 8335 1 2093
mp 1059 8336 2093
= 128 374
imp 8338 89
all 8339
imp 8340 89
= 25 248
imp 8342 89
all 8343
imp 8344 89
imp 7532 108
imp 8345 8346
spec 125 1 2093
spec 124 112 8348
spec 8347 248 8349
mp 1162 8350 2093
mp 8341 8351 2093
mp 7719 8337 8352
intro 8353
intro 8354
gen 8355
mp 1169 8329 8356
= 7555 127
imp 8358 89
all 8359
imp 8360 89
= 25 259
imp 8362 89
all 8363
imp 8364 89
imp 7590 108
imp 8365 8366
spec 124 374 8348
spec 8367 112 8368
imp 6539 6698
= 8 276
imp 8371 89
all 8372
imp 8373 89
imp 6572 8374
all 8375
= 559 490
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 488 8381
imp 8382 89
= 8 559
imp 8384 89
all 8385
imp 8386 89
imp 8383 8387
all 8388
all 8389
spec 1333 374 2093
spec 8390 248 8391
spec 8376 17 8392
spec 8370 1 8393
mp 8165 8394 2093
mp 8333 8369 8395
mp 8361 8396 2093
mp 1162 8357 8397
= 169 849
imp 8399 89
all 8400
imp 8401 89
imp 7874 8243
imp 8402 8403
all 8404
all 8405
imp 8406 89
all 8407
imp 8408 89
spec 8407 1 2093
= 5 248
imp 8411 89
= 258 379
imp 8413 89
all 8414
imp 8415 89
* 241 259
s 8417
= 7 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 5
= 374 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
= 127 8424
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8422 8436
imp 8437 89
imp 8431 8438
imp 8416 8439
= 248 7567
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 7565 8445
imp 8446 89
imp 8281 8447
imp 7661 8448
all 8449
spec 8450 5 2093
spec 8440 1 8451
mp 1385 8452 2093
* 241 559
s 8454
= 7 8455
imp 8456 89
all 8457
imp 8458 89
* 1 8455
+ 8460 5
= 671 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8459 8466
imp 8467 89
imp 8468 8431
imp 8416 8469
* 168 671
s 8471
= 7 8472
imp 8473 89
all 8474
imp 8475 89
* 1 8472
+ 8477 5
= 285 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8476 8483
imp 8484 89
imp 8485 8281
imp 7661 8486
all 8487
spec 8488 5 2093
spec 8470 1 8489
mp 1385 8490 2093
mp 7574 8491 2093
mp 7929 8453 8492
intro 8493
= 25 374
imp 8495 89
all 8496
imp 8497 89
= 17 1
imp 8499 89
imp 8500 8120
imp 121 8501
spec 210 5 2093
spec 8502 248 8503
= 258 6
imp 8505 89
all 8506
imp 8507 89
imp 8508 121
spec 1082 5 2093
spec 8509 248 8510
mp 8188 8511 2093
mp 8498 8504 8512
mp 8412 8513 2093
mp 1385 8494 8514
mp 7781 2093 8515
intro 8516
* 6 259
s 8518
= 169 8519
imp 8520 89
all 8521
imp 8522 89
* 1 8519
+ 8524 17
= 127 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8523 8530
imp 8531 89
= 1 17
refl 5
law 8534
subst 8533 5 248 2093 8535
* 742 276
s 8537
= 7 8538
imp 8539 89
all 8540
imp 8541 89
* 1 8538
+ 8543 5
= 559 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8542 8549
imp 8550 89
* 849 259
s 8552
= 7 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 5
= 127 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
= 431 8538
imp 8567 89
all 8568
imp 8569 89
+ 8543 127
= 559 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8570 8576
imp 8577 89
* 849 559
s 8579
= 4889 8580
imp 8581 89
all 8582
imp 8583 89
* 1 8580
+ 8585 248
= 671 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8584 8591
imp 8592 89
= 7 8580
imp 8594 89
all 8595
imp 8596 89
+ 8585 5
= 671 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8597 8603
imp 8604 89
= 127 1
imp 8605 8606
imp 8593 8607
* 260 671
s 8609
= 169 8610
imp 8611 89
all 8612
imp 8613 89
* 1 8610
+ 8615 17
= 285 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8614 8621
imp 8622 89
= 7 8610
imp 8624 89
all 8625
imp 8626 89
+ 8615 5
= 285 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 104
imp 8623 8636
all 8637
* 241 285
s 8639
= 169 8640
imp 8641 89
all 8642
imp 8643 89
* 1 8640
+ 8645 17
= 292 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8644 8651
imp 8652 89
= 7 8640
imp 8654 89
all 8655
imp 8656 89
+ 8645 5
= 292 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
imp 8665 104
imp 8653 8666
all 8667
all 8668
= 570 250
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 247 8674
imp 8675 89
= 570 516
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 515 8681
imp 8682 89
imp 8683 104
imp 8676 8684
all 8685
all 8686
all 8687
spec 529 276 2093
spec 8688 259 8689
spec 8669 248 8690
spec 8638 112 8691
spec 8608 1 8692
mp 8578 8693 2093
mp 8551 8694 2093
subst 8566 112 1 8695 2093
intro 8696
* 6 559
s 8698
= 169 8699
imp 8700 89
all 8701
imp 8702 89
* 1 8699
+ 8704 17
= 671 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8703 8710
imp 8711 89
subst 5733 248 5 8536 5735
subst 8712 5 248 8713 2093
mp 8551 8697 8714
subst 8532 248 5 8536 8715
mp 7781 2093 8716
intro 8717
mp 8412 8517 8718
intro 8719
dne 8720
intro 8721
intro 8722
gen 8723
gen 8724
mp 8192 8410 8725
intro 8726
intro 8727
mp 8206 2093 2093
intro 8729
intro 8730
mp 8208 2093 8731
intro 8732
dne 8733
mp 8206 8728 8734
intro 8735
mp 8202 2093 2093
intro 8737
intro 8738
mp 8208 2093 8739
intro 8740
dne 8741
mp 8202 8736 8742
intro 8743
mp 8209 8744 2093
mp 8409 2093 8745
intro 8746
gen 8747
mp 8211 8398 8748
intro 8749
dne 8750
mp 8195 2093 8751
intro 8752
gen 8753
mp 8167 8184 8754
intro 8755
dne 8756
mp 8158 2093 8757
intro 8758
gen 8759
mp 8055 8147 8760
intro 8761
dne 8762
intro 8763
= 25 168
imp 8765 89
all 8766
imp 8767 89
imp 186 108
imp 8768 8769
spec 124 193 8348
spec 8770 17 8771
spec 102 1 2093
mp 102 8772 8773
mp 1217 8774 2093
mp 1094 8764 8775
intro 8776
intro 8777
gen 8778
mp 8079 8146 8779
mp 8058 8066 8780
intro 8781
intro 8782
intro 8783
gen 8784
gen 8785
gen 8786
gen 8787
mp 1367 8045 8788
intro 8789
mp 494 2093 2093
intro 8791
intro 8792
mp 496 2093 8793
intro 8794
dne 8795
+ 5 489
= 8797 127
spec 8343 489 2093
* 5 243
+ 17 8800
= 8801 1
subst 5739 127 490 2093 5741
spec 5817 489 5818
subst 8802 490 127 8803 8804
mp 8798 8799 8805
intro 8806
mp 8345 2093 8807
intro 8808
gen 8809
mp 493 8796 8810
intro 8811
dne 8812
intro 8813
gen 8814
gen 8815
gen 8816
gen 8817
mp 1334 8790 8818
intro 8819
= 7 127
imp 8821 89
all 8822
imp 8823 89
* 6 248
s 8825
* 8826 1
* 6359 17
s 8828
= 8827 8829
imp 8830 89
all 8831
imp 8832 89
imp 8824 8833
all 8834
imp 8835 89
all 8836
imp 204 1166
imp 1059 8838
all 8839
* 6 374
s 8841
* 8842 1
* 6273 17
s 8844
= 8843 8845
imp 8846 89
all 8847
imp 8848 89
imp 1217 8849
all 8850
imp 8851 89
all 8852
imp 8853 89
imp 8840 8854
imp 1158 8855
spec 1234 17 2093
spec 8856 5 8857
mp 1272 8858 2093
mp 1279 8859 2093
= 5 6484
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 6483 8865
imp 8866 89
imp 1400 7781
imp 1385 8868
all 8869
all 8870
imp 8871 89
imp 8867 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
* 243 5
s 8878
* 242 248
+ 8880 17
* 8879 8881
+ 248 8882
= 8883 250
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 247 8888
imp 8889 89
* 6420 112
s 8891
* 6419 379
+ 8893 127
* 8892 8894
+ 379 8895
= 8896 1298
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 1296 8901
imp 8902 89
imp 1305 8903
imp 1290 8904
all 8905
all 8906
imp 8907 89
imp 8890 8908
imp 8909 89
s 498
* 483 127
+ 8912 5
* 8911 8913
+ 127 8914
spec 8875 8915 2093
= 25 242
imp 8917 89
all 8918
imp 8919 89
imp 121 8508
spec 175 5 2093
spec 8921 483 8922
= 128 242
imp 8924 89
all 8925
imp 8926 89
= 25 127
imp 8928 89
all 8929
imp 8930 89
= 113 248
imp 8932 89
all 8933
imp 8934 89
imp 7532 121
imp 8935 8936
= 128 17
imp 8938 89
all 8939
imp 8940 89
imp 108 1338
imp 8941 8942
all 8943
spec 125 5 2093
spec 8944 112 8945
spec 8937 483 8946
mp 8931 8947 2093
+ 6231 1
= 8949 242
imp 8950 89
all 8951
imp 8952 89
= 128 6231
imp 8954 89
all 8955
imp 8956 89
* 51 248
= 5779 8958
imp 8959 89
all 8960
imp 8961 89
+ 8958 1
= 8963 5
imp 8964 89
all 8965
imp 8966 89
imp 8967 7532
imp 8962 8968
= 7540 17
imp 8970 89
all 8971
imp 8972 89
imp 108 7544
imp 8973 8974
all 8975
spec 125 112 2093
spec 8976 6208 8977
spec 8969 483 8978
= 112 6208
imp 8606 7532
spec 110 112 2093
spec 8981 6208 8982
= 1 6231
spec 56 112 2093
refl 6208
law 8986
subst 8984 6208 112 8985 8987
mp 8980 8983 8988
mp 8957 8979 8989
= 128 127
imp 8991 89
all 8992
imp 8993 89
= 216 241
imp 8995 89
all 8996
imp 8997 89
= 216 430
imp 8999 89
all 9000
imp 9001 89
= 8963 437
imp 9003 89
all 9004
imp 9005 89
imp 7532 9006
imp 9002 9007
= 216 432
imp 9009 89
all 9010
imp 9011 89
+ 6246 1
= 9013 1418
imp 9014 89
all 9015
imp 9016 89
imp 108 9017
imp 9012 9018
all 9019
= 9013 148
imp 9021 89
all 9022
imp 9023 89
imp 108 9024
imp 1272 9025
all 9026
all 9027
spec 157 51 2093
spec 9028 168 9029
spec 9020 112 9030
spec 9008 112 9031
spec 220 17 2093
mp 8998 9032 9033
spec 92 112 2093
mp 8994 9034 9035
mp 8953 8990 9036
mp 8927 8948 9037
mp 8920 8923 9038
mp 247 2093 9039
* 1 8913
+ 9041 127
* 9042 484
+ 9043 5
= 8915 9044
spec 8885 9042 2093
s 1249
* 9047 8881
+ 248 9048
* 1 8881
+ 9050 248
* 9051 243
+ 9052 17
= 9049 9053
* 6359 1
s 9055
* 6358 374
+ 9057 5
* 9056 9058
+ 374 9059
* 1 9058
+ 9061 374
* 9062 6359
+ 9063 5
= 9060 9064
all 9065
* 6420 1
s 9067
* 6419 17
+ 9069 5
* 9068 9070
+ 17 9071
* 1 9070
+ 9073 17
* 9074 6420
+ 9075 5
= 9072 9076
all 9077
all 9078
spec 1247 483 2093
spec 9079 127 9080
spec 9066 5 9081
spec 9054 1 9082
mp 9045 9046 9083
intro 9084
mp 8887 9040 9085
intro 9086
mp 8890 2093 9087
* 1292 1
= 9089 8895
imp 9090 89
all 9091
imp 9092 89
* 6314 1
= 9094 5
imp 9095 89
all 9096
imp 9097 89
= 6769 6320
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 6318 9103
imp 9104 89
imp 9098 9105
imp 6327 9106
+ 9057 112
* 8829 9108
* 430 259
s 9110
= 169 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 17
= 276 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
* 9111 1
= 9125 5
imp 9126 89
all 9127
imp 9128 89
+ 276 5
= 9130 9117
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9115 9135
imp 9136 89
imp 9129 9137
imp 9124 9138
all 9139
= 169 7937
imp 9141 89
all 9142
imp 9143 89
+ 7942 17
= 559 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9144 9150
imp 9151 89
* 7937 1
= 9153 5
imp 9154 89
all 9155
imp 9156 89
+ 559 5
= 9158 9145
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9144 9163
imp 9164 89
imp 9157 9165
imp 9152 9166
all 9167
all 9168
= 671 250
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 247 9174
imp 9175 89
+ 671 5
= 9177 250
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 247 9182
imp 9183 89
imp 1253 9184
imp 9176 9185
all 9186
all 9187
all 9188
spec 1267 374 2093
spec 9189 248 9190
spec 9169 5 9191
spec 9140 1 9192
spec 9107 9109 9193
mp 1305 9194 2093
= 9089 8892
imp 9196 89
all 9197
imp 9198 89
* 742 379
s 9200
* 9201 127
s 9202
= 9094 9203
imp 9204 89
all 9205
imp 9206 89
* 9203 5
= 9094 9208
imp 9209 89
all 9210
imp 9211 89
imp 9207 9212
= 9125 17
imp 9214 89
all 9215
imp 9216 89
= 9125 69
imp 9218 89
all 9219
imp 9220 89
imp 9217 9221
all 9222
spec 1079 8826 2093
spec 9223 8829 9224
spec 9213 9108 9225
* 6 379
s 9227
* 9228 1
= 9229 9203
imp 9230 89
all 9231
imp 9232 89
imp 1436 9233
spec 9234 5 2093
mp 1290 9235 2093
mp 9199 9226 9236
mp 9093 9195 9237
intro 9238
intro 9239
gen 9240
gen 9241
mp 8907 9088 9242
intro 9243
mp 8910 8916 9244
intro 9245
mp 8877 2093 9246
intro 9247
gen 9248
mp 8837 8860 9249
intro 9250
dne 9251
intro 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
gen 9258
mp 1329 8820 9259
intro 9260
mp 247 2093 2093
intro 9262
intro 9263
mp 256 2093 9264
intro 9265
dne 9266
mp 247 2093 9267
mp 254 2093 2093
intro 9269
intro 9270
mp 256 2093 9271
intro 9272
dne 9273
+ 374 17
= 9275 6484
imp 9276 89
all 9277
imp 9278 89
= 9055 17
imp 9280 89
all 9281
+ 6425 127
= 2106 9283
imp 9284 89
all 9285
imp 9286 89
* 8 6359
+ 9288 112
= 9275 9289
spec 9285 8 2093
* 18 6420
+ 9292 127
= 7835 9293
* 5 6359
+ 9295 112
refl 374
law 9297
subst 6270 374 9296 2093 9298
* 17 6420
+ 9300 127
+ 9301 1
= 9302 9293
= 1 112
* 6420 5
= 1 9305
refl 9055
law 9307
subst 9306 9055 17 2093 9308
refl 17
law 9310
subst 9304 17 9055 9309 9311
+ 9301 9305
= 9313 1
* 127 248
* 1 9315
* 1 248
* 5 9315
* 5 248
+ 9319 112
+ 9318 9320
+ 5 9321
+ 9317 9322
+ 9316 9323
+ 1 9324
= 1 9293
= 9293 1
+ 9318 9319
+ 5 9328
+ 9317 9329
+ 9316 9330
+ 1 9331
+ 9332 112
* 248 374
* 5 9334
* 5 374
* 17 9334
* 17 374
+ 9337 9338
+ 17 9339
+ 9336 9340
+ 9335 9341
+ 5 9342
+ 9343 127
= 9344 1
+ 9331 112
+ 1 9346
+ 9342 127
+ 5 9348
= 9349 8
= 9348 1
+ 9330 112
+ 9316 9352
+ 9341 127
+ 9335 9354
+ 9335 1
= 9355 9356
= 9354 1
+ 9329 112
+ 9317 9359
+ 9340 127
+ 9336 9361
+ 9336 1
= 9362 9363
= 9361 1
+ 9328 112
+ 5 9366
+ 9339 127
+ 17 9368
= 9369 25
+ 9339 1
+ 9338 1
+ 9337 9372
= 9371 9373
* 374 379
* 112 9375
+ 9376 5
+ 9377 1
+ 9376 8
= 9378 9379
all 9380
spec 23 9318 2093
spec 9381 9319 9382
spec 9374 112 9383
refl 9367
law 9385
subst 9370 9366 9321 9384 9386
+ 9340 1
+ 17 9371
= 9388 9389
spec 5793 9328 5794
spec 9390 112 9391
subst 9365 9367 9322 9387 9392
refl 9360
law 9394
subst 9364 9359 9322 9393 9395
+ 9341 1
+ 9336 9388
= 9397 9398
* 17 379
+ 9400 5
+ 9401 1
+ 9400 8
= 9402 9403
all 9404
spec 23 9317 2093
spec 9405 9329 9406
spec 9399 112 9407
subst 9358 9360 9323 9396 9408
refl 9353
law 9410
subst 9357 9352 9323 9409 9411
+ 9342 1
+ 9335 9397
= 9413 9414
* 17 9375
+ 9416 5
+ 9417 1
+ 9416 8
= 9418 9419
all 9420
spec 23 9316 2093
spec 9421 9330 9422
spec 9415 112 9423
subst 9351 9353 9324 9412 9424
refl 9347
law 9426
subst 9350 9346 9324 9425 9427
+ 9343 1
+ 5 9413
= 9429 9430
spec 22 9331 5806
spec 9431 112 9432
subst 9345 9347 9325 9428 9433
= 9293 5768
= 9292 1
+ 9315 248
+ 51 9437
* 13 9438
+ 9334 374
+ 51 9440
* 5803 9441
= 9442 1
+ 9316 9317
+ 1 9444
+ 9445 9329
+ 9335 9336
+ 5 9447
+ 9448 9340
= 9449 1
+ 9444 9329
+ 1 9451
+ 9447 9340
+ 5 9453
= 9454 8
+ 9447 1
+ 9335 9363
= 9456 9457
spec 9421 9317 9422
spec 9458 9329 9459
refl 9452
law 9461
subst 9455 9451 9331 9460 9462
+ 9448 1
+ 5 9456
= 9464 9465
spec 22 9444 5806
spec 9466 9329 9467
subst 9450 9452 9332 9463 9468
* 1 9438
* 5 9438
+ 9470 9471
* 5 9441
* 17 9441
+ 9473 9474
= 9475 1
+ 9445 9471
+ 9448 9474
= 9478 9464
= 9474 1
* 5 51
* 5 9437
+ 9481 9482
* 17 51
* 17 9440
+ 9484 9485
= 9486 1
+ 5 9482
+ 17 9485
= 9489 25
+ 9334 1
* 17 9491
+ 9337 70
= 9492 9493
* 112 8
+ 148 1068
= 9495 9496
all 9497
spec 74 5 2093
spec 9498 9315 9499
spec 9494 248 9500
refl 9488
law 9502
subst 9490 9482 9328 9501 9503
+ 1 9485
= 9486 9505
spec 53 5 2093
refl 9483
law 9508
subst 9506 9481 5 9507 9509
subst 9487 9488 9329 9504 9510
* 17 216
+ 9484 70
= 9512 9513
spec 9498 51 9499
spec 9514 9437 9515
subst 9480 9483 9329 9511 9516
refl 9477
law 9518
subst 9479 9471 9329 9517 9519
+ 1 9474
= 9475 9521
= 9473 1
* 1 9437
+ 52 9524
* 5 9440
+ 9481 9526
= 9527 1
+ 1 9524
+ 5 9526
= 9530 8
* 5 9491
+ 9335 59
= 9532 9533
spec 74 1 2093
spec 73 9315 9535
spec 9534 248 9536
refl 9529
law 9538
subst 9531 9524 9444 9537 9539
+ 1 9526
= 9527 9541
spec 53 1 2093
refl 9525
law 9544
subst 9542 52 1 9543 9545
subst 9528 9529 9445 9540 9546
* 5 216
+ 9481 59
= 9548 9549
spec 73 51 9535
spec 9550 9437 9551
subst 9523 9525 9445 9547 9552
refl 9472
law 9554
subst 9522 9470 9445 9553 9555
subst 9476 9477 9446 9520 9556
* 5803 1
+ 59 70
= 9558 9559
spec 80 1 2093
spec 79 5 9561
spec 9560 9438 9562
subst 9443 9472 9446 9557 9563
subst 9443 9446 9332 9469 9564
* 13 6359
* 5803 6420
= 9567 9558
= 6420 1
+ 9437 51
+ 9440 51
= 9571 1
+ 51 248
+ 9315 9573
+ 9334 216
+ 51 9491
= 9575 9576
+ 9375 8
+ 9375 1
+ 5 9579
= 9578 9580
all 9581
spec 34 9315 2093
spec 9582 51 9583
spec 9577 248 9584
+ 248 51
+ 9315 9586
+ 374 51
+ 9334 9588
= 9589 9491
+ 1 374
= 7540 9591
spec 15 248 2093
spec 9592 51 9593
refl 9587
law 9595
subst 9590 9586 9573 9594 9596
+ 9440 1
+ 9334 7540
= 9598 9599
+ 9375 5
+ 9601 1
= 9602 9578
all 9603
spec 23 9315 2093
spec 9604 248 9605
spec 9600 51 9606
subst 9572 9587 9574 9597 9607
subst 9572 9574 9438 9585 9608
s 9437
= 1 9571
+ 9437 0
s 9612
+ 9440 0
s 9614
= 9615 193
add0 9437
law 9617
refl 9613
law 9619
subst 9616 9612 9437 9618 9620
addS 9437 0
law 9622
subst 9572 9613 9610 9621 9623
refl 9570
law 9625
subst 9611 9570 9610 9624 9626
= 6420 193
= 6419 1
+ 51 127
* 9630 248
* 9573 374
= 9632 1
+ 248 9315
spec 9592 9315 9593
+ 8958 9315
* 51 374
+ 9637 9334
+ 1 9334
= 9638 9639
spec 56 248 2093
refl 9636
law 9642
subst 9640 8958 248 9641 9643
* 9573 1
* 248 1
+ 55 9646
= 9645 9647
+ 51 5
* 9649 1
+ 55 59
= 9650 9651
all 9652
spec 80 51 2093
spec 9653 127 9654
spec 9648 248 9655
subst 9633 9636 9634 9644 9656
subst 9633 9634 9437 9635 9657
* 1 374
= 6419 9659
= 432 1
+ 127 51
= 5779 5730
spec 15 127 2093
spec 9663 51 9664
= 1 9586
= 9586 1
+ 127 0
s 9668
+ 248 0
s 9670
= 9671 193
add0 127
law 9673
refl 9669
law 9675
subst 9672 9668 127 9674 9676
addS 127 0
law 9678
subst 9667 9669 430 9677 9679
refl 9662
law 9681
subst 9666 9662 430 9680 9682
subst 9661 9662 9630 9665 9683
refl 6358
law 9685
subst 9660 430 9630 9684 9686
subst 9629 9631 9437 9658 9687
refl 6359
law 9689
subst 9628 6358 9437 9688 9690
subst 9569 9610 9570 9627 9691
subst 9569 9570 9438 9609 9692
refl 9566
law 9694
subst 9568 6359 9438 9693 9695
= 9292 6425
refl 9288
law 9698
subst 9697 8 13 5819 9699
subst 9436 9566 9439 9696 9700
subst 9436 9439 9332 9565 9701
refl 9289
law 9703
subst 9435 9288 9332 9702 9704
subst 9327 9333 9325 9434 9705
subst 9326 9289 9325 9706 9704
+ 9322 9445
+ 9338 127
+ 9337 9709
+ 17 9710
+ 9711 9448
= 9712 1
+ 9317 9321
+ 9316 9714
+ 1 9715
+ 5 9716
+ 9336 9710
+ 9335 9718
+ 5 9719
+ 17 9720
= 9721 1
+ 5 9715
+ 1 9723
+ 17 9719
+ 5 9725
= 9726 8
= 9725 1
+ 5 9714
+ 9316 9729
+ 17 9718
+ 9335 9731
= 9732 9356
+ 17 9363
+ 9336 25
= 9734 9735
spec 5755 9317 5756
spec 9736 9321 9737
refl 9730
law 9739
subst 9733 9729 9323 9738 9740
+ 17 9356
+ 9335 25
= 9742 9743
spec 5755 9316 5756
spec 9744 9714 9745
subst 9728 9730 9324 9741 9746
refl 9724
law 9748
subst 9727 9723 9324 9747 9749
spec 32 9715 5757
subst 9722 9724 9325 9750 9751
+ 9321 9445
+ 5 9753
+ 9710 9448
+ 17 9755
= 9756 25
= 9755 1
+ 9317 9320
+ 9316 9759
+ 1 9760
+ 9318 9761
+ 9336 9709
+ 9335 9763
+ 5 9764
+ 9337 9765
= 9766 1
+ 9318 9760
+ 1 9768
+ 9337 9764
+ 5 9770
= 9771 8
= 9770 1
+ 9318 9759
+ 9316 9774
+ 9337 9763
+ 9335 9776
= 9777 9356
+ 9337 9363
+ 9337 1
+ 9336 9780
= 9779 9781
+ 9376 1
+ 5 9783
= 9379 9784
all 9785
spec 34 9318 2093
spec 9786 9317 9787
spec 9782 9320 9788
refl 9775
law 9790
subst 9778 9774 9714 9789 9791
+ 9337 9356
+ 9335 9780
= 9793 9794
spec 9786 9316 9787
spec 9795 9759 9796
subst 9773 9775 9715 9792 9797
refl 9769
law 9799
subst 9772 9768 9715 9798 9800
+ 9337 8
+ 5 9780
= 9802 9803
spec 9786 1 9787
spec 9804 9760 9805
subst 9767 9769 9716 9801 9806
+ 9320 9445
+ 9318 9808
+ 9709 9448
+ 9337 9810
= 9811 9780
= 9810 1
+ 9317 112
+ 9316 9814
+ 1 9815
+ 9319 9816
+ 9336 127
+ 9335 9818
+ 5 9819
+ 9338 9820
= 9821 1
+ 9319 9815
+ 1 9823
+ 9338 9819
+ 5 9825
= 9826 8
= 9825 1
+ 9319 9814
+ 9316 9829
+ 9338 9818
+ 9335 9831
= 9832 9356
+ 9338 9363
+ 9336 9372
= 9834 9835
* 112 379
+ 9837 8
+ 9837 1
+ 5 9839
= 9838 9840
all 9841
spec 34 9319 2093
spec 9842 9317 9843
spec 9836 112 9844
refl 9830
law 9846
subst 9833 9829 9759 9845 9847
+ 9338 9356
+ 9335 9372
= 9849 9850
spec 9842 9316 9843
spec 9851 9814 9852
subst 9828 9830 9760 9848 9853
refl 9824
law 9855
subst 9827 9823 9760 9854 9856
+ 9338 8
+ 5 9372
= 9858 9859
spec 9842 1 9843
spec 9860 9815 9861
subst 9822 9824 9761 9857 9862
+ 112 9445
+ 9319 9864
+ 127 9448
+ 9338 9866
= 9867 9372
= 9866 1
+ 112 9444
+ 1 9870
+ 127 9447
+ 5 9872
= 9873 8
= 9872 1
+ 112 9317
+ 9316 9876
+ 127 9336
+ 9335 9878
= 9879 9356
spec 5769 9317 5770
refl 9877
law 9882
subst 9880 9876 9814 9881 9883
+ 127 9356
+ 9335 128
= 9885 9886
spec 5782 9316 5783
spec 9887 9317 9888
subst 9875 9877 9815 9884 9889
refl 9871
law 9891
subst 9874 9870 9815 9890 9892
spec 5777 9444 5784
subst 9869 9871 9816 9893 9894
refl 9865
law 9896
subst 9868 9864 9816 9895 9897
+ 9709 1
+ 9338 128
= 9899 9900
+ 9837 5
+ 9902 1
= 9903 9838
all 9904
spec 23 9319 2093
spec 9905 112 9906
spec 9901 9445 9907
subst 9813 9865 9817 9898 9908
subst 9813 9817 9761 9863 9909
refl 9809
law 9911
subst 9812 9808 9761 9910 9912
+ 9710 1
+ 9337 9899
= 9914 9915
spec 9381 9320 9382
spec 9916 9445 9917
subst 9758 9809 9762 9913 9918
subst 9758 9762 9716 9807 9919
refl 9754
law 9921
subst 9757 9753 9716 9920 9922
+ 9711 1
+ 17 9914
= 9924 9925
spec 5793 9321 5794
spec 9926 9445 9927
subst 9713 9754 9717 9923 9928
subst 9713 9717 9325 9752 9929
+ 9322 9055
+ 9711 9305
= 9932 9924
= 9305 1
* 9438 1
* 9441 5
= 9936 1
* 9437 1
+ 55 9938
* 9440 5
+ 222 9940
= 9941 1
+ 1 9938
+ 5 9940
= 9944 8
= 9940 1
* 9315 1
+ 9947 9646
* 9334 5
* 374 5
+ 9949 9950
= 9951 1
+ 9316 9646
+ 9335 9950
= 9954 9356
* 374 1
= 9956 9659
spec 66 248 2093
spec 9957 1 9958
refl 9953
law 9960
subst 9955 9646 9317 9959 9961
+ 1 9950
= 9951 9963
= 9949 1
* 127 9317
* 248 9336
= 9967 1
* 1 127
* 9969 248
* 9319 1
* 5 9646
= 9971 9972
spec 86 1 2093
spec 85 127 9974
spec 9973 248 9975
* 127 1
* 9977 248
* 248 5
* 9979 374
= 9980 9659
= 9646 9317
spec 66 127 2093
spec 9982 1 9983
refl 9978
law 9985
subst 9981 9977 9969 9984 9986
= 1 9980
* 9979 1
* 248 59
= 9989 9990
* 9950 1
* 374 59
= 9992 9993
all 9994
spec 86 127 2093
spec 9995 1 9996
spec 9991 248 9997
subst 9988 9978 9966 9998 9986
subst 9968 9978 9970 9987 9999
subst 9968 9970 9316 9976 10000
* 127 9646
* 248 9950
= 10003 9646
refl 10002
law 10005
subst 10004 9646 9317 9959 10006
* 9334 1
* 248 9956
= 10008 10009
spec 9995 248 9996
spec 10010 1 10011
subst 9965 10002 9966 10007 10012
subst 9965 9966 9316 10001 10013
refl 9948
law 10015
subst 9964 9947 9316 10014 10016
subst 9952 9953 9444 9962 10017
* 9440 1
+ 10008 9956
= 10019 10020
* 9601 1
* 9375 1
+ 10023 59
= 10022 10024
all 10025
spec 80 9315 2093
spec 10026 248 10027
spec 10021 1 10028
subst 9946 9948 9444 10018 10029
refl 9943
law 10031
subst 9945 9938 9444 10030 10032
+ 1 9940
= 9941 10034
spec 56 1 2093
refl 9939
law 10037
subst 10035 55 1 10036 10038
subst 9942 9943 9445 10033 10039
* 9441 1
+ 55 10019
= 10041 10042
spec 9653 9437 9654
spec 10043 1 10044
subst 9937 9939 9445 10040 10045
= 9305 64
subst 10047 6359 9438 9693 9308
subst 9934 9935 9445 10046 10048
refl 9931
law 10050
subst 9933 9055 9445 10049 10051
+ 1 9305
= 9313 10053
= 9301 1
= 9301 5768
= 9300 1
= 9300 70
refl 9295
law 10059
subst 10058 6359 9438 9693 10060
subst 10057 9471 9329 9517 10061
refl 9296
law 10063
subst 10056 9295 9329 10062 10064
subst 10055 9359 9322 9393 10065
+ 9296 9055
refl 10067
law 10068
subst 10054 9296 9322 10066 10069
subst 9314 9931 9708 10052 10070
subst 9314 9708 9325 9930 10071
subst 9314 9325 9289 9707 10072
subst 9303 9055 17 9312 10073
subst 9294 9296 374 9299 10074
mp 9290 9291 10075
intro 10076
mp 9287 2093 10077
intro 10078
gen 10079
mp 9282 2093 10080
intro 10081
dne 10082
mp 9279 2093 10083
intro 10084
gen 10085
mp 253 9274 10086
intro 10087
dne 10088
mp 1258 9268 10089
intro 10090
intro 10091
intro 10092
gen 10093
gen 10094
gen 10095
gen 10096
gen 10097
mp 1268 9261 10098
intro 10099
* 127 112
+ 10101 17
* 1368 10102
+ 112 10103
= 10104 1
* 5 112
* 1 10106
* 17 112
* 1 10108
* 112 112
* 17 10110
* 1 10111
+ 17 10108
+ 5 10113
+ 10112 10114
+ 10109 10115
+ 10107 10116
+ 64 10117
* 5 10102
+ 10119 112
* 10120 430
+ 10121 17
= 1 10122
= 10122 1
+ 10112 10113
+ 10109 10125
+ 10107 10126
+ 64 10127
+ 10128 5
* 5 17
* 17 127
* 5 10131
* 112 127
* 5 10133
* 127 127
* 112 10135
* 5 10136
+ 112 10133
+ 10137 10138
+ 10134 10139
+ 10132 10140
+ 10130 10141
+ 10142 17
= 10143 1
+ 10127 5
+ 64 10145
+ 10141 17
+ 10130 10147
+ 10130 1
= 10148 10149
= 10147 1
+ 10126 5
+ 10107 10152
+ 10140 17
+ 10132 10154
+ 10132 1
= 10155 10156
= 10154 1
+ 10125 5
+ 10109 10159
+ 10139 17
+ 10134 10161
+ 10134 1
= 10162 10163
= 10161 1
+ 10113 5
+ 10112 10166
+ 10138 17
+ 10137 10168
+ 10137 1
= 10169 10170
= 10168 1
+ 5 10108
+ 17 10173
+ 112 25
+ 17 113
= 10175 10176
all 5777
spec 34 17 2093
spec 10178 5 10179
spec 10177 10108 10180
+ 10108 5
+ 17 10182
+ 10133 17
+ 112 10184
= 10185 113
+ 10133 1
+ 1 10133
= 10187 10188
spec 15 10108 2093
spec 10189 5 10190
refl 10183
law 10192
subst 10186 10182 10173 10191 10193
+ 10138 1
+ 112 10187
= 10195 10196
+ 7633 1
= 10198 5775
all 10199
spec 23 17 2093
spec 10200 10108 10201
spec 10197 5 10202
subst 10172 10183 10174 10194 10203
subst 10172 10174 10114 10181 10204
refl 10167
law 10206
subst 10171 10166 10114 10205 10207
+ 10139 1
+ 10137 10195
= 10209 10210
* 248 248
* 127 10212
* 17 10213
+ 10214 5
+ 10215 1
+ 10214 8
= 10216 10217
all 10218
spec 23 10112 2093
spec 10219 10113 10220
spec 10211 5 10221
subst 10165 10167 10115 10208 10222
refl 10160
law 10224
subst 10164 10159 10115 10223 10225
+ 10140 1
+ 10134 10209
= 10227 10228
* 17 9315
+ 10230 5
+ 10231 1
+ 10230 8
= 10232 10233
all 10234
spec 23 10109 2093
spec 10235 10125 10236
spec 10229 5 10237
subst 10158 10160 10116 10226 10238
refl 10153
law 10240
subst 10157 10152 10116 10239 10241
+ 10141 1
+ 10132 10227
= 10243 10244
* 112 248
* 17 10246
+ 10247 5
+ 10248 1
+ 10247 8
= 10249 10250
all 10251
spec 23 10107 2093
spec 10252 10126 10253
spec 10245 5 10254
subst 10151 10153 10117 10242 10255
refl 10146
law 10257
subst 10150 10145 10117 10256 10258
+ 10142 1
+ 10130 10243
= 10260 10261
+ 10182 1
+ 10108 8
= 10263 10264
all 10265
spec 23 64 2093
spec 10266 10127 10267
spec 10262 5 10268
subst 10144 10146 10118 10259 10269
= 10122 42
= 10121 1
+ 10109 17
+ 64 10273
+ 51 112
* 10274 10275
+ 10134 112
+ 10130 10277
* 10278 9630
= 10279 1
+ 64 10107
+ 10281 10126
+ 10130 10132
+ 10283 1
+ 10130 10156
= 10284 10285
spec 10266 10107 10267
spec 10286 10126 10287
* 64 10275
* 10273 10275
+ 10289 10290
* 10130 9630
* 10277 9630
+ 10292 10293
= 10294 1
+ 10281 10290
+ 10283 10293
= 10297 10284
= 10293 1
+ 10109 10112
+ 10300 10113
+ 10134 10137
+ 10302 1
+ 10134 10170
= 10303 10304
spec 10235 10112 10236
spec 10305 10113 10306
* 10109 10275
* 17 10275
+ 10308 10309
* 10134 9630
* 112 9630
+ 10311 10312
= 10313 1
+ 10300 10309
+ 10302 10312
= 10316 10303
= 10312 1
+ 9484 10108
* 112 51
+ 10320 10133
= 10321 10188
spec 53 17 2093
refl 10319
law 10324
subst 10322 9484 17 10323 10325
* 112 216
+ 10320 1068
= 10327 10328
* 127 8
* 127 5
+ 10331 9977
= 10330 10332
all 10333
spec 74 17 2093
spec 10334 51 10335
spec 10329 112 10336
subst 10318 10319 10113 10326 10337
refl 10315
law 10339
subst 10317 10309 10113 10338 10340
+ 1 10312
= 10313 10342
= 10311 1
* 10109 51
* 10109 112
+ 10345 10346
* 10134 51
* 10134 127
+ 10348 10349
= 10350 1
+ 10109 10346
+ 10134 10349
= 10353 10163
= 10349 1
* 10108 112
* 1 10356
* 10133 127
* 5 10358
= 10359 59
* 10133 1
* 112 9977
= 10361 10362
* 10331 1
* 127 59
= 10364 10365
all 10366
spec 86 17 2093
spec 10367 112 10368
spec 10363 112 10369
refl 10357
law 10371
subst 10360 10356 10111 10370 10372
* 10134 1
* 5 10361
= 10374 10375
spec 85 10108 9974
spec 10376 112 10377
subst 10355 10357 10112 10373 10378
refl 10352
law 10380
subst 10354 10346 10112 10379 10381
+ 1 10349
= 10350 10383
spec 53 10109 2093
refl 10347
law 10386
subst 10384 10345 10109 10385 10387
subst 10351 10352 10300 10382 10388
* 10134 216
+ 10348 10374
= 10390 10391
* 10230 8
* 10230 5
* 10230 1
+ 10394 10395
= 10393 10396
all 10397
spec 74 10109 2093
spec 10398 51 10399
spec 10392 112 10400
subst 10344 10347 10300 10389 10401
refl 10310
law 10403
subst 10343 10308 10300 10402 10404
subst 10314 10315 10301 10341 10405
* 10277 1
+ 10374 1068
= 10407 10408
* 10231 1
+ 10395 59
= 10410 10411
all 10412
spec 80 10109 2093
spec 10413 17 10414
spec 10409 10275 10415
subst 10299 10310 10301 10406 10416
subst 10299 10301 10126 10307 10417
refl 10296
law 10419
subst 10298 10290 10126 10418 10420
+ 1 10293
= 10294 10422
= 10292 1
* 64 51
* 64 112
+ 10425 10426
* 10130 51
* 10130 127
+ 10428 10429
= 10430 1
+ 64 10426
+ 10130 10429
= 10433 10149
* 10130 1
* 5 70
= 10435 10436
spec 85 5 9974
spec 10437 112 10438
refl 10432
law 10440
subst 10434 10426 10107 10439 10441
+ 1 10429
= 10430 10443
spec 53 64 2093
refl 10427
law 10446
subst 10444 10425 64 10445 10447
subst 10431 10432 10281 10442 10448
* 10130 216
+ 10428 10435
= 10450 10451
* 10108 8
* 10108 5
* 10108 1
+ 10454 10455
= 10453 10456
all 10457
spec 74 64 2093
spec 10458 51 10459
spec 10452 112 10460
subst 10424 10427 10281 10449 10461
refl 10291
law 10463
subst 10423 10289 10281 10462 10464
subst 10295 10296 10282 10421 10465
* 10278 1
+ 10435 10407
= 10467 10468
* 10182 1
+ 10455 59
= 10470 10471
all 10472
spec 80 64 2093
spec 10473 10273 10474
spec 10469 10275 10475
subst 10280 10291 10282 10466 10476
subst 10280 10282 10128 10288 10477
* 10274 241
* 10278 430
= 10480 10467
= 430 1
+ 112 51
spec 5769 51 5770
= 1 9662
= 9662 1
+ 112 0
s 10487
= 9669 193
add0 112
law 10490
refl 10488
law 10492
subst 10489 10487 112 10491 10493
addS 112 0
law 10495
subst 10486 10488 241 10494 10496
refl 10483
law 10498
subst 10485 10483 241 10497 10499
subst 10482 10483 10275 10484 10500
refl 10479
law 10502
subst 10481 241 10275 10501 10503
* 1 430
= 10121 10505
= 10120 1
+ 64 10109
+ 10508 17
+ 10130 10134
+ 10510 1
+ 10130 10163
= 10511 10512
spec 10266 10109 10267
spec 10513 17 10514
= 10120 7835
= 10119 1
* 1 10173
* 5 25
+ 10130 59
= 10519 10520
spec 73 5 9535
spec 10521 10108 10522
= 10119 59
= 10102 1
= 10102 42
= 9977 9969
spec 66 112 2093
spec 10527 17 10528
refl 1237
law 10530
subst 10526 1147 10108 10529 10531
subst 10525 10182 10173 10191 10532
refl 1240
law 10534
subst 10524 1237 10173 10533 10535
subst 10517 10518 10508 10523 10536
refl 1241
law 10538
subst 10516 1240 10508 10537 10539
subst 10507 10509 10274 10515 10540
refl 1242
law 10542
subst 10506 1241 10274 10541 10543
subst 10272 10479 10276 10504 10544
subst 10272 10276 10128 10478 10545
refl 1243
law 10547
subst 10271 1242 10128 10546 10548
subst 10124 10129 10118 10270 10549
subst 10123 1243 10118 10550 10548
+ 10112 10173
+ 10109 10552
+ 10107 10553
+ 64 10554
+ 17 10555
+ 17 10133
+ 10137 10557
+ 10134 10558
+ 10132 10559
+ 10130 10560
+ 112 10561
= 10562 1
+ 17 10554
+ 64 10564
+ 112 10560
+ 10130 10566
= 10567 10149
= 10566 1
+ 17 10553
+ 10107 10570
+ 112 10559
+ 10132 10572
= 10573 10156
= 10572 1
+ 17 10552
+ 10109 10576
+ 112 10558
+ 10134 10578
= 10579 10163
= 10578 1
+ 10112 10174
+ 112 10557
+ 10137 10583
= 10584 10170
refl 10582
law 10586
subst 10585 10174 10114 10181 10587
+ 112 10170
+ 10137 113
= 10589 10590
spec 10178 10112 10179
spec 10591 10173 10592
subst 10581 10582 10115 10588 10593
refl 10577
law 10595
subst 10580 10576 10115 10594 10596
+ 112 10163
+ 10134 113
= 10598 10599
spec 10178 10109 10179
spec 10600 10552 10601
subst 10575 10577 10116 10597 10602
refl 10571
law 10604
subst 10574 10570 10116 10603 10605
+ 112 10156
+ 10132 113
= 10607 10608
spec 10178 10107 10179
spec 10609 10553 10610
subst 10569 10571 10117 10606 10611
refl 10565
law 10613
subst 10568 10564 10117 10612 10614
+ 112 10149
+ 10130 113
= 10616 10617
spec 10178 64 10179
spec 10618 10554 10619
subst 10563 10565 10118 10615 10620
= 10104 113
= 10103 1
* 1 112
+ 1 10624
+ 51 10625
* 10626 10173
* 5 127
+ 5 10628
+ 51 10629
* 10630 10557
= 10631 1
+ 10107 10300
+ 64 10633
+ 10173 10634
+ 10132 10302
+ 10130 10636
+ 10557 10637
= 10638 1
+ 10112 10108
+ 10109 10640
+ 10107 10641
+ 64 10642
+ 5 10643
+ 10137 10133
+ 10134 10645
+ 10132 10646
+ 10130 10647
+ 17 10648
= 10649 1
+ 5 10642
+ 64 10651
+ 17 10647
+ 10130 10653
= 10654 10149
= 10653 1
+ 5 10641
+ 10107 10657
+ 17 10646
+ 10132 10659
= 10660 10156
= 10659 1
+ 5 10640
+ 10109 10663
+ 17 10645
+ 10134 10665
= 10666 10163
+ 17 10170
+ 10137 25
= 10668 10669
spec 5755 10112 5756
spec 10670 10108 10671
refl 10664
law 10673
subst 10667 10663 10552 10672 10674
+ 17 10163
+ 10134 25
= 10676 10677
spec 5755 10109 5756
spec 10678 10640 10679
subst 10662 10664 10553 10675 10680
refl 10658
law 10682
subst 10661 10657 10553 10681 10683
+ 17 10156
+ 10132 25
= 10685 10686
spec 5755 10107 5756
spec 10687 10641 10688
subst 10656 10658 10554 10684 10689
refl 10652
law 10691
subst 10655 10651 10554 10690 10692
+ 17 10149
+ 10130 25
= 10694 10695
spec 5755 64 5756
spec 10696 10642 10697
subst 10650 10652 10555 10693 10698
+ 10108 10634
+ 5 10700
+ 10133 10637
+ 17 10702
= 10703 25
= 10702 1
+ 10108 10633
+ 64 10706
+ 10133 10636
+ 10130 10708
= 10709 10149
= 10708 1
+ 10108 10300
+ 10107 10712
+ 10133 10302
+ 10132 10714
= 10715 10156
= 10714 1
+ 10108 10112
+ 10109 10718
+ 10133 10137
+ 10134 10720
= 10721 10163
spec 10189 10112 10190
refl 10719
law 10724
subst 10722 10718 10640 10723 10725
+ 10133 10163
+ 10134 10187
= 10727 10728
+ 9315 8
+ 9315 1
+ 5 10731
= 10730 10732
all 10733
spec 34 10108 2093
spec 10734 10109 10735
spec 10729 10112 10736
subst 10717 10719 10641 10726 10737
refl 10713
law 10739
subst 10716 10712 10641 10738 10740
+ 10133 10156
+ 10132 10187
= 10742 10743
spec 10734 10107 10735
spec 10744 10300 10745
subst 10711 10713 10642 10741 10746
refl 10707
law 10748
subst 10710 10706 10642 10747 10749
+ 10133 10149
+ 10130 10187
= 10751 10752
spec 10734 64 10735
spec 10753 10633 10754
subst 10705 10707 10643 10750 10755
refl 10701
law 10757
subst 10704 10700 10643 10756 10758
+ 10557 1
+ 17 10187
= 10760 10761
spec 5793 10108 5794
spec 10762 10634 10763
subst 10639 10701 10644 10759 10764
subst 10639 10644 10555 10699 10765
* 51 10173
* 10625 10173
+ 10767 10768
* 51 10557
* 10629 10557
+ 10770 10771
= 10772 1
+ 10173 10768
+ 10557 10771
= 10775 10760
= 10771 1
+ 10107 10112
+ 10508 10778
+ 10132 10137
+ 10510 10780
= 10781 1
+ 10109 10778
+ 64 10783
+ 10134 10780
+ 10130 10785
= 10786 10149
+ 10134 10156
+ 10132 10163
= 10788 10789
+ 10230 1
+ 5 10791
= 10233 10792
all 10793
spec 34 10109 2093
spec 10794 10107 10795
spec 10790 10112 10796
refl 10784
law 10798
subst 10787 10783 10633 10797 10799
spec 10513 10778 10514
subst 10782 10784 10634 10800 10801
* 10624 10173
+ 10518 10803
* 5 10557
* 10628 10557
+ 10805 10806
= 10807 1
+ 10508 10803
+ 10510 10806
= 10810 10511
= 10806 1
* 10624 5
* 10624 10108
+ 10813 10814
* 10628 17
* 10628 10133
+ 10816 10817
= 10818 1
+ 10107 10814
+ 10132 10817
= 10821 10156
= 10817 1
* 112 10108
* 1 10824
* 127 10133
* 5 10826
= 10827 59
= 10826 1
* 1147 112
* 10101 127
= 10831 9969
refl 10830
law 10833
subst 10832 1147 10108 10529 10834
= 1 10831
* 10101 1
* 127 1068
= 10837 10838
all 9991
spec 86 112 2093
spec 10840 17 10841
spec 10839 112 10842
subst 10836 10830 10824 10843 10834
subst 10829 10830 10356 10835 10844
subst 10829 10356 10111 10370 10845
refl 10825
law 10847
subst 10828 10824 10111 10846 10848
* 10628 1
* 5 9977
= 10850 10851
spec 85 112 9974
spec 10852 10108 10853
subst 10823 10825 10112 10849 10854
refl 10820
law 10856
subst 10822 10814 10112 10855 10857
+ 1 10817
= 10818 10859
= 10816 1
* 1 148
* 5 146
= 10863 59
spec 10527 5 10528
refl 10862
law 10866
subst 10864 148 10106 10865 10867
spec 10852 5 10853
subst 10861 10862 10107 10868 10869
refl 10815
law 10871
subst 10860 10813 10107 10870 10872
subst 10819 10820 10778 10858 10873
* 10628 25
+ 10816 10850
= 10875 10876
* 17 248
* 10878 8
* 10878 5
* 10878 1
+ 10880 10881
= 10879 10882
all 10883
spec 74 10624 2093
spec 10884 5 10885
spec 10877 10108 10886
subst 10812 10815 10778 10874 10887
refl 10809
law 10889
subst 10811 10803 10778 10888 10890
+ 1 10806
= 10807 10892
refl 10804
law 10894
subst 10893 10518 10508 10523 10895
subst 10808 10809 10779 10891 10896
* 10629 1
+ 59 10850
= 10898 10899
spec 79 10624 9561
spec 10900 10173 10901
subst 10777 10804 10779 10897 10902
subst 10777 10779 10634 10802 10903
refl 10774
law 10905
subst 10776 10768 10634 10904 10906
+ 1 10771
= 10772 10908
= 10770 1
* 51 10108
+ 222 10911
* 51 10133
+ 6246 10913
= 10914 1
+ 5 10911
+ 17 10913
= 10917 25
spec 56 10108 2093
refl 10916
law 10920
subst 10918 10911 10108 10919 10921
+ 1 10913
= 10914 10923
spec 56 5 2093
refl 10912
law 10926
subst 10924 222 5 10925 10927
subst 10915 10916 10173 10922 10928
* 51 25
+ 6246 55
= 10930 10931
* 51 8
+ 222 55
= 10933 10934
all 10935
spec 74 51 2093
spec 10936 5 10937
spec 10932 10108 10938
subst 10910 10912 10173 10929 10939
refl 10769
law 10941
subst 10909 10767 10173 10940 10942
subst 10773 10774 10635 10907 10943
* 10630 1
+ 55 10898
= 10945 10946
spec 9653 10625 9654
spec 10947 10173 10948
subst 10632 10769 10635 10944 10949
subst 10632 10635 10555 10766 10950
* 10626 1237
* 10630 10102
= 10953 10945
refl 10952
law 10955
subst 10954 1237 10173 10533 10956
* 1 10102
= 10103 10958
= 1368 1
+ 10625 51
+ 10629 51
= 10962 1
+ 51 10624
+ 1 10964
+ 5 216
+ 51 8
= 10966 10967
spec 34 1 2093
spec 33 51 10969
spec 10968 10624 10970
+ 10624 51
+ 1 10972
+ 10628 51
+ 5 10974
= 10975 8
+ 10628 1
+ 1 10628
= 10977 10978
spec 15 10624 2093
spec 10979 51 10980
refl 10973
law 10982
subst 10976 10972 10964 10981 10983
+ 10629 1
+ 5 10977
= 10985 10986
spec 22 10624 5806
spec 10987 51 10988
subst 10963 10973 10965 10984 10989
subst 10963 10965 10626 10971 10990
s 10625
= 1 10962
+ 10625 0
s 10994
+ 10629 0
s 10996
= 10997 193
add0 10625
law 10999
refl 10995
law 11001
subst 10998 10994 10625 11000 11002
addS 10625 0
law 11004
subst 10963 10995 10992 11003 11005
refl 10961
law 11007
subst 10993 10961 10992 11006 11008
= 1368 193
= 437 1
* 10275 1
* 9630 5
= 11013 1
+ 55 1068
+ 222 10331
= 11016 1
+ 1 1068
+ 5 10331
= 11019 8
spec 10527 1 10528
refl 11018
law 11022
subst 11020 1068 10624 11021 11023
+ 1 10331
= 11016 11025
refl 11015
law 11027
subst 11026 55 1 10036 11028
subst 11017 11018 10625 11024 11029
* 9630 1
+ 55 9977
= 11031 11032
spec 9653 112 9654
spec 11033 1 11034
subst 11014 11015 10625 11030 11035
= 437 64
refl 456
law 11038
subst 11037 241 10275 10501 11039
subst 11011 11012 10625 11036 11040
refl 1236
law 11042
subst 11010 456 10625 11041 11043
subst 10960 10992 10961 11009 11044
subst 10960 10961 10626 10991 11045
refl 1238
law 11047
subst 10959 1236 10626 11046 11048
subst 10623 10952 10627 10957 11049
subst 10623 10627 10555 10951 11050
refl 1239
law 11052
subst 10622 1238 10555 11051 11053
subst 10105 10556 10118 10621 11054
subst 10105 10118 1243 10551 11055
gen 11056
gen 11057
gen 11058
gen 11059
mp 1248 10100 11060
intro 11061
imp 1217 8833
all 11063
imp 11064 89
all 11065
imp 11066 89
imp 204 11067
all 11068
spec 11068 1 2093
spec 92 1 2093
mp 92 11070 11071
intro 11072
imp 468 8833
all 11074
imp 11075 89
all 11076
imp 11077 89
imp 426 11078
imp 11068 11079
all 11080
imp 240 1226
all 11082
imp 11083 89
all 11084
imp 11085 89
imp 97 11086
ind 11068
* 6 112
s 11089
* 11090 1
* 484 0
s 11092
= 11091 11093
imp 11094 89
all 11095
imp 11096 89
imp 240 11097
all 11098
spec 11084 0 2093
spec 181 1 2093
imp 97 186
imp 8087 11102
= 258 17
imp 11104 89
all 11105
imp 11106 89
imp 108 8120
imp 11107 11108
all 11109
spec 125 193 2093
spec 11110 0 11111
spec 11103 1 11112
mp 240 11113 2093
spec 97 1 2093
mp 97 11114 11115
mp 180 11101 11116
intro 11117
dne 11118
intro 11119
gen 11120
mp 11099 11100 11121
intro 11122
intro 11123
mp 11087 11088 11124
spec 8770 5 8771
mp 102 11126 8773
mp 426 11127 2093
mp 204 2093 11128
= 7 430
imp 11130 89
all 11131
imp 11132 89
* 6420 17
s 11134
= 8843 11135
imp 11136 89
all 11137
imp 11138 89
imp 11133 11139
all 11140
imp 11141 89
all 11142
imp 11143 89
* 1178 5
= 11145 9056
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
= 169 112
imp 11152 89
all 11153
imp 11154 89
= 113 112
imp 11156 89
all 11157
imp 11158 89
* 1292 5
= 11160 9068
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 8824 11167
imp 8994 11168
imp 8222 11169
imp 8215 11170
imp 7719 8264
imp 1059 11172
all 11173
* 1387 5
s 9094
= 11175 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 426 11183
imp 8345 11184
imp 11174 11185
imp 8260 11186
all 11187
= 216 379
imp 11189 89
all 11190
imp 11191 89
= 59 259
imp 11193 89
all 11194
imp 11195 89
imp 1162 11196
imp 1059 11197
all 11198
* 6559 5
* 8418 1
s 11201
= 11200 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 426 11209
imp 1173 11210
imp 11199 11211
imp 11192 11212
all 11213
all 11214
spec 1194 112 2093
spec 11215 17 11216
spec 11188 17 11217
spec 11171 5 11218
mp 1158 11219 2093
mp 1169 11220 2093
spec 92 17 2093
mp 11159 11221 11222
mp 11155 11223 2093
* 9201 17
s 11225
= 9229 11226
imp 11227 89
all 11228
imp 11229 89
imp 654 11230
all 11231
imp 11232 89
all 11233
imp 11234 89
* 8519 1
* 8553 17
s 11237
= 11236 11238
imp 11239 89
all 11240
imp 11241 89
imp 1596 11242
all 11243
imp 11244 89
all 11245
imp 11246 89
* 127 11226
+ 11248 17
* 9201 11249
s 11250
= 9229 11251
imp 11252 89
all 11253
imp 11254 89
imp 654 11255
all 11256
* 17 9056
+ 11258 1
spec 11245 11259 2093
* 6559 1
= 11261 5
imp 11262 89
all 11263
imp 11264 89
s 9305
* 8892 11266
* 112 11266
+ 11268 5
* 6420 11269
s 11270
= 1 11251
* 9201 1
s 11273
* 127 11274
+ 11275 1
* 9201 11276
s 11277
* 9203 11274
= 11278 11279
* 8553 1
s 11281
* 5 11282
+ 11283 1
* 8553 11284
s 11285
* 8553 5
s 11287
* 11288 11282
= 11286 11289
all 11290
spec 1205 6420 2093
spec 11291 112 11292
spec 11280 5 11293
refl 11271
law 11295
subst 11272 11271 11267 11294 11296
= 1 127
imp 11298 89
* 9203 11226
= 9229 11300
imp 11301 89
all 11302
imp 11303 89
* 8553 248
s 11305
= 11261 11306
imp 11307 89
all 11308
imp 11309 89
* 11306 5
= 11261 11311
imp 11312 89
all 11313
imp 11314 89
imp 11310 11315
= 9153 17
imp 11317 89
all 11318
imp 11319 89
= 9153 69
imp 11321 89
all 11322
imp 11323 89
imp 11320 11324
all 11325
* 193 374
s 11327
spec 1079 11328 2093
spec 11326 8892 11329
spec 11316 11266 11330
= 11236 11306
imp 11332 89
all 11333
imp 11334 89
imp 1436 11335
spec 11336 1 2093
spec 209 127 6699
spec 1081 127 6701
mp 654 11339 2093
mp 7536 11338 11340
mp 11299 11341 2093
mp 1706 11337 11342
mp 9233 11331 11343
mp 11304 2093 11344
intro 11345
* 8553 112
s 11347
* 11306 11348
= 11236 11349
imp 11350 89
all 11351
imp 11352 89
subst 6749 1 127 2093 6751
* 742 259
s 11355
* 11356 1
= 11357 5
imp 11358 89
all 11359
imp 11360 89
* 11266 8892
= 1 11300
* 9203 1
* 1 9203
= 11364 11365
spec 66 8892 2093
spec 11366 11266 11367
refl 11267
law 11369
subst 11363 11267 11362 11368 11370
* 432 379
s 11372
* 11373 1
= 11374 11226
imp 11375 89
all 11376
imp 11377 89
= 11357 11348
imp 11379 89
all 11380
imp 11381 89
* 11348 5
= 11357 11383
imp 11384 89
all 11385
imp 11386 89
imp 11382 11387
* 849 276
s 11389
* 11390 1
= 11391 17
imp 11392 89
all 11393
imp 11394 89
= 11391 69
imp 11396 89
all 11397
imp 11398 89
imp 11395 11399
all 11400
* 430 374
s 11402
spec 1079 11403 2093
spec 11401 11266 11404
spec 11388 8892 11405
* 11403 17
= 11407 11266
spec 11376 17 2093
mp 11408 11409 2093
intro 11410
mp 11378 11406 11411
subst 11361 11362 11267 11371 11412
subst 11353 127 1 11354 11413
mp 11304 2093 11414
intro 11415
mp 11299 11346 11416
intro 11417
dne 11418
subst 11265 11267 11271 11297 11419
intro 11420
gen 11421
mp 11257 11260 11422
intro 11423
mp 11247 2093 11424
intro 11425
gen 11426
mp 11148 2093 11427
intro 11428
dne 11429
mp 11235 2093 11430
intro 11431
gen 11432
mp 11151 11224 11433
intro 11434
dne 11435
mp 11144 2093 11436
intro 11437
gen 11438
mp 11066 11129 11439
intro 11440
dne 11441
intro 11442
intro 11443
gen 11444
mp 11081 11125 11445
mp 11069 11073 11446
intro 11447
intro 11448
gen 11449
gen 11450
mp 1235 11062 11451
intro 11452
s 148
* 17 11454
+ 11455 5
* 112 11456
s 11457
= 11458 1
* 17 17
* 5 11460
* 1 11461
* 1 17
+ 11463 10130
+ 11462 11464
+ 51 11465
s 1147
* 11467 11454
= 1 11468
= 11468 1
+ 51 10130
+ 51 11463
* 11471 11472
+ 51 10108
+ 51 10106
* 11474 11475
= 11476 1
+ 11462 10130
+ 11472 11478
* 5 10111
+ 11480 10108
+ 11475 11481
= 11482 1
+ 11463 11478
+ 51 11484
+ 10106 11481
+ 51 11486
= 11487 216
+ 11480 1
+ 10106 11489
+ 10106 1
+ 11480 11491
= 11490 11492
+ 10131 8
+ 10131 1
+ 5 11495
= 11494 11496
all 11497
spec 34 11463 2093
spec 11498 11462 11499
spec 11493 10130 11500
refl 11485
law 11502
subst 11488 11484 11465 11501 11503
+ 11475 1
+ 51 11491
= 11505 11506
+ 9649 1
= 11508 10967
all 11509
spec 23 51 2093
spec 11510 11463 11511
spec 11507 11478 11512
subst 11483 11485 11466 11504 11513
* 51 11472
* 10130 11472
+ 11515 11516
* 51 11475
* 10108 11475
+ 11518 11519
= 11520 1
+ 11472 11516
+ 11475 11519
= 11523 11505
= 11519 1
+ 10130 11462
+ 10108 1
+ 1 10108
= 11527 11528
spec 15 10130 2093
spec 11529 11462 11530
* 10130 11463
+ 10428 11532
* 10108 51
* 10108 10106
+ 11534 11535
= 11536 1
+ 10130 11532
+ 10108 11535
= 11539 11527
= 11535 1
* 1 11460
* 5 11542
* 5 10110
* 17 11544
= 11545 1
* 64 11460
spec 10437 11460 10438
* 59 11460
* 69 10110
* 1 10110
= 11550 11551
= 70 11463
spec 66 5 2093
spec 11553 1 11554
refl 11549
law 11556
subst 11552 59 64 11555 11557
= 1 11550
* 148 1
* 112 59
= 11560 11561
all 11562
spec 86 5 2093
spec 11563 1 11564
spec 84 11460 11565
subst 11559 11549 11543 11566 11557
subst 11546 11549 11547 11558 11567
subst 11546 11547 11462 11548 11568
* 17 11463
* 5 11570
* 112 10106
* 17 11572
= 11573 70
= 11572 1
* 11463 17
* 10106 1
* 5 1068
= 11577 11578
spec 85 17 9974
spec 11579 17 11580
* 70 17
* 148 112
= 11583 10624
= 1068 10624
spec 66 17 2093
spec 11585 1 11586
refl 11582
law 11588
subst 11584 70 11463 11587 11589
= 1 11583
spec 10367 1 10368
spec 11562 17 11592
subst 11591 11582 11570 11593 11589
subst 11575 11582 11576 11590 11594
subst 11575 11576 11542 11581 11595
refl 11571
law 11597
subst 11574 11570 11542 11596 11598
* 17 1068
= 10455 11600
spec 11563 17 11564
spec 11601 11463 11602
subst 11541 11571 11543 11599 11603
subst 11541 11543 11462 11569 11604
refl 11538
law 11606
subst 11540 11532 11462 11605 11607
+ 1 11535
= 11536 11609
spec 53 10130 2093
refl 11533
law 11612
subst 11610 10428 10130 11611 11613
subst 11537 11538 11526 11608 11614
* 10108 216
+ 11534 10455
= 11616 11617
* 10133 8
* 10133 5
+ 11620 10361
= 11619 11621
all 11622
spec 74 10130 2093
spec 11623 51 11624
spec 11618 11463 11625
subst 11525 11533 11526 11615 11626
subst 11525 11526 11478 11531 11627
refl 11522
law 11629
subst 11524 11516 11478 11628 11630
+ 1 11519
= 11520 11632
= 11518 1
* 51 51
* 51 11463
+ 11635 11636
* 51 10106
+ 11635 11638
= 11639 1
+ 51 11636
+ 51 11638
= 11642 216
spec 56 11463 2093
refl 11641
law 11645
subst 11643 11636 11463 11644 11646
+ 1 11638
= 11639 11648
spec 56 51 2093
refl 11637
law 11651
subst 11649 11635 51 11650 11652
subst 11640 11641 11472 11647 11653
* 51 216
+ 11635 55
= 11655 11656
spec 10936 51 10937
spec 11657 11463 11658
subst 11634 11637 11472 11654 11659
refl 11517
law 11661
subst 11633 11515 11472 11660 11662
subst 11521 11522 11479 11631 11663
* 11474 1
+ 55 10455
= 11665 11666
spec 9653 10130 9654
spec 11667 11472 11668
subst 11477 11517 11479 11664 11669
subst 11477 11479 11466 11514 11670
* 11471 1196
* 11474 11454
= 11673 11665
= 11454 1
+ 11463 51
+ 1 10106
= 11491 11677
spec 15 11463 2093
spec 11678 51 11679
s 11463
+ 10106 51
= 1 11682
= 11682 1
+ 11463 0
s 11685
+ 10106 0
s 11687
= 11688 193
add0 11463
law 11690
refl 11686
law 11692
subst 11689 11685 11463 11691 11693
addS 11463 0
law 11695
subst 11684 11686 11681 11694 11696
refl 11676
law 11698
subst 11683 11676 11681 11697 11699
= 11454 193
refl 1196
law 11702
subst 11701 70 11463 11587 11703
subst 11675 11681 11676 11700 11704
subst 11675 11676 11472 11680 11705
refl 11672
law 11707
subst 11674 1196 11472 11706 11708
* 1 11454
= 11468 11710
= 11467 1
+ 10130 51
spec 11529 51 11530
s 10130
+ 10108 51
= 1 11716
= 11716 1
+ 10130 0
s 11719
+ 10108 0
s 11721
= 11722 193
add0 10130
law 11724
refl 11720
law 11726
subst 11723 11719 10130 11725 11727
addS 10130 0
law 11729
subst 11718 11720 11715 11728 11730
refl 11713
law 11732
subst 11717 11713 11715 11731 11733
= 11467 193
spec 11585 5 11586
refl 1201
law 11737
subst 11735 69 10130 11736 11738
subst 11712 11715 11713 11734 11739
subst 11712 11713 11471 11714 11740
refl 1202
law 11742
subst 11711 1201 11471 11741 11743
subst 11470 11672 11473 11709 11744
subst 11470 11473 11466 11671 11745
subst 11469 1202 11466 11746 11743
+ 11465 51
+ 10106 10108
+ 11480 11749
+ 11750 51
= 11751 1
+ 51 11464
+ 11462 11753
+ 11480 216
+ 51 11489
= 11755 11756
* 17 10136
+ 11758 8
+ 11758 1
+ 5 11760
= 11759 11761
all 11762
spec 34 11462 2093
spec 11763 51 11764
spec 11757 11464 11765
+ 11464 51
+ 11462 11767
+ 11749 51
+ 11480 11769
= 11770 11489
= 11769 1
+ 11463 11471
+ 10106 216
= 11774 11506
spec 11498 51 11499
spec 11775 10130 11776
+ 11463 11713
+ 10106 11716
= 11779 11491
refl 11778
law 11781
subst 11780 11713 11471 11714 11782
+ 11749 1
+ 10106 11527
= 11784 11785
+ 10131 5
+ 11787 1
= 11788 11494
all 11789
spec 23 11463 2093
spec 11790 10130 11791
spec 11786 51 11792
subst 11772 11778 11773 11783 11793
subst 11772 11773 11753 11777 11794
refl 11768
law 11796
subst 11771 11767 11753 11795 11797
+ 11750 1
+ 11480 11784
= 11799 11800
+ 11758 5
+ 11802 1
= 11803 11759
all 11804
spec 23 11462 2093
spec 11805 11464 11806
spec 11801 51 11807
subst 11752 11768 11754 11798 11808
subst 11752 11754 11466 11766 11809
s 11465
= 1 11751
+ 11465 0
s 11813
+ 11750 0
s 11815
= 11816 193
add0 11465
law 11818
refl 11814
law 11820
subst 11817 11813 11465 11819 11821
addS 11465 0
law 11823
subst 11752 11814 11811 11822 11824
refl 11748
law 11826
subst 11812 11748 11811 11825 11827
= 11458 193
= 11457 1
* 1 10130
+ 11831 5
+ 1 11832
* 17 11833
* 5 10108
+ 11835 17
+ 5 11836
* 112 11837
= 11838 1
* 17 11832
+ 70 11840
* 112 11836
+ 148 11842
= 11843 1
+ 11463 11840
+ 10106 11842
= 11846 11491
= 11842 1
* 17 11831
+ 11849 69
* 112 11835
+ 11851 1147
= 11852 1
+ 11462 69
+ 11480 1147
= 11855 11489
refl 11854
law 11857
subst 11856 69 10130 11736 11858
+ 1 1147
= 11852 11860
= 11851 1
* 17 10130
* 1 11863
* 5 10824
= 11865 59
= 10824 1
* 10130 17
spec 11601 17 11602
* 69 17
= 10830 10624
refl 11870
law 11872
subst 11871 69 10130 11736 11873
= 1 10830
* 1147 1
* 112 70
= 11876 11877
spec 10367 5 10368
spec 11878 17 11879
subst 11875 11870 11863 11880 11873
subst 11867 11870 11868 11874 11881
subst 11867 11868 11461 11869 11882
refl 11864
law 11884
subst 11866 11863 11461 11883 11885
* 11463 10130
spec 11579 10130 11580
* 70 10130
* 148 10108
= 11890 10109
refl 11889
law 11892
subst 11891 70 11463 11587 11893
= 1 11890
spec 11562 10130 11592
subst 11895 11889 11849 11896 11893
subst 11862 11889 11887 11894 11897
subst 11862 11887 11864 11888 11898
subst 11862 11864 11462 11886 11899
refl 11850
law 11901
subst 11861 11849 11462 11900 11902
subst 11853 11854 11478 11859 11903
+ 11835 1
* 112 11905
+ 11851 1068
= 11906 11907
spec 10334 11831 10335
spec 11908 5 11909
subst 11848 11850 11478 11904 11910
refl 11845
law 11912
subst 11847 11840 11478 11911 11913
+ 1 11842
= 11843 11915
refl 11841
law 11917
subst 11916 70 11463 11587 11918
subst 11844 11845 11484 11914 11919
spec 10334 1 10335
spec 9497 11832 11921
subst 11839 11841 11484 11920 11922
subst 11839 11484 11465 11501 11923
= 11457 1068
= 11456 1
+ 11832 1
+ 11836 5
= 11928 1
+ 11831 13
+ 11835 8
+ 5 11905
= 11931 11932
* 17 10133
+ 11934 8
+ 11934 1
+ 5 11936
= 11935 11937
all 11938
spec 34 11831 2093
spec 11939 1 11940
spec 11933 5 11941
+ 11831 8
+ 11835 18
= 11944 11905
refl 11943
law 11946
subst 11945 8 13 5819 11947
+ 11836 1
+ 11835 25
= 11949 11950
+ 11934 5
+ 11952 1
= 11953 11935
all 11954
spec 23 11831 2093
spec 11955 5 11956
spec 11951 1 11957
subst 11929 11943 11930 11948 11958
subst 11929 11930 11833 11942 11959
= 11456 13
= 11455 1
* 5 11472
* 17 11475
= 11964 1
+ 5 11831
spec 5817 11831 5818
* 5 11463
+ 9481 11968
* 17 10106
+ 9484 11970
= 11971 1
+ 5 11968
+ 17 11970
= 11974 25
= 11970 1
* 64 17
spec 10437 17 10438
* 59 17
* 69 112
= 11980 10624
refl 11979
law 11982
subst 11981 59 64 11555 11983
= 1 11980
spec 84 17 11565
subst 11985 11979 11968 11986 11983
subst 11976 11979 11977 11984 11987
subst 11976 11977 11831 11978 11988
refl 11973
law 11990
subst 11975 11968 11831 11989 11991
+ 1 11970
= 11971 11993
refl 11969
law 11995
subst 11994 9481 5 9507 11996
subst 11972 11973 11966 11992 11997
spec 9514 11463 9515
subst 11965 11969 11966 11998 11999
subst 11965 11966 11832 11967 12000
= 11455 70
refl 1197
law 12003
subst 12002 1196 11472 11706 12004
subst 11962 11963 11832 12001 12005
refl 1198
law 12007
subst 11961 1197 11832 12006 12008
subst 11926 11927 11833 11960 12009
refl 1199
law 12011
subst 11925 1198 11833 12010 12012
subst 11830 11834 11465 11924 12013
refl 1200
law 12015
subst 11829 1199 11465 12014 12016
subst 11459 11811 11748 11828 12017
subst 11459 11748 11466 11810 12018
subst 11459 11466 1202 11747 12019
gen 12020
gen 12021
gen 12022
mp 1206 11453 12023
intro 12024
* 6273 5
* 11403 1
s 12027
= 12026 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
= 58 248
imp 12036 89
all 12037
spec 8221 193 2093
spec 220 1 2093
mp 220 12039 12040
= 113 127
imp 12042 89
all 12043
imp 12044 89
imp 1338 186
imp 8049 12046
spec 11110 17 11111
spec 12047 112 12048
+ 193 5
= 12050 17
spec 1215 5 2093
+ 6 17
= 12053 1
+ 51 13
+ 168 5
= 1 12056
= 12056 1
+ 51 17
+ 12059 5
= 12060 1
+ 51 18
= 12062 216
refl 10967
law 12064
subst 12063 8 13 5819 12065
+ 12059 1
+ 51 25
= 12067 12068
spec 11510 5 11511
spec 12069 1 12070
subst 12061 10967 12055 12066 12071
= 12056 13
= 168 1
+ 5 51
spec 5817 51 5818
+ 17 51
= 1 12077
= 12077 1
+ 5 0
s 12080
+ 17 0
s 12082
= 12083 193
add0 5
law 12085
refl 12081
law 12087
subst 12084 12080 5 12086 12088
addS 5 0
law 12090
subst 12079 12081 6 12089 12091
refl 12075
law 12093
subst 12078 12075 6 12092 12094
subst 12074 12075 9649 12076 12095
refl 7
law 12097
subst 12073 6 9649 12096 12098
subst 12058 11508 12055 12072 12099
subst 12057 7 12055 12100 12098
+ 216 5
spec 11510 1 11511
spec 11509 5 12103
= 12053 42
= 6 1
+ 1 51
spec 15 1 2093
spec 14 51 12108
= 1 12075
= 12075 1
+ 1 0
s 12112
= 12081 193
add0 1
law 12115
refl 12113
law 12117
subst 12114 12112 1 12116 12118
addS 1 0
law 12120
subst 12111 12113 193 12119 12121
refl 12107
law 12123
subst 12110 12107 193 12122 12124
subst 12106 12107 216 12109 12125
refl 12050
law 12127
subst 12105 193 216 12126 12128
subst 12054 12102 12055 12104 12129
subst 12054 12055 7 12101 12130
subst 12054 7 17 2093 12131
mp 12051 12052 12132
intro 12133
mp 1217 12049 12134
mp 12045 12135 2093
mp 8824 12041 12136
* 6526 5
s 11374
= 12138 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
* 6273 1
* 6272 6272
* 6272 12148
s 12149
= 12147 12150
imp 12151 89
all 12152
= 216 6272
imp 12154 89
all 12155
imp 12156 89
spec 1145 1174 2093
= 216 437
imp 12159 89
all 12160
imp 12161 89
imp 1059 12162
imp 9002 12163
spec 1066 168 2093
spec 12164 248 12165
mp 8998 12166 9033
mp 8260 12167 2093
mp 12157 12158 12168
* 432 259
s 12170
* 12171 5
s 11357
= 12172 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
* 430 17
* 430 6525
* 12181 12182
+ 12183 5
* 6526 12184
= 12185 12139
imp 12186 89
all 12187
imp 12188 89
* 241 5
* 241 6272
* 12190 12191
+ 12192 1
spec 12178 12193 2093
* 6273 12193
* 11403 12192
s 12196
= 12195 12197
spec 12187 12192 2093
= 12185 1
* 6273 12192
+ 12201 12147
* 6526 12183
+ 12203 12138
= 12204 1
+ 12201 12150
* 6525 6525
* 6525 12207
s 12208
+ 12203 12209
= 12210 1
* 1291 12192
s 12212
+ 12201 12213
* 6313 12183
s 12215
+ 12203 12216
= 12217 1
+ 6273 1291
* 12219 12192
s 12220
+ 6526 6313
* 12222 12183
s 12223
* 1 12183
s 12225
= 12224 12226
= 1 11373
= 11373 1
+ 241 168
* 12230 374
s 12231
+ 430 241
* 12233 379
s 12234
= 12235 1
+ 6272 1291
s 12237
= 1 12222
+ 6526 1
+ 6525 1
s 12241
= 12240 12242
spec 11 6272 2093
spec 12243 1291 12244
refl 12219
law 12246
subst 12239 12219 12238 12245 12247
= 12235 193
* 12233 1
+ 440 456
= 12250 12251
+ 432 5
* 12253 1
* 432 1
+ 12255 59
= 12254 12256
all 12257
spec 80 241 2093
spec 12258 168 12259
spec 12252 374 12260
refl 12232
law 12262
subst 12249 12231 12237 12261 12263
subst 12236 12238 12219 12248 12264
* 1 379
s 12266
= 11373 12267
+ 241 17
s 12269
= 1 12233
addS 241 17
law 12272
refl 12230
law 12274
subst 12271 12230 12270 12273 12275
= 432 193
+ 430 112
= 1 12278
refl 12269
law 12280
subst 12279 12269 127 2093 12281
refl 430
law 12283
subst 12277 127 12269 12282 12284
subst 9661 12270 12230 12276 12285
refl 11403
law 12287
subst 12268 430 12230 12286 12288
subst 12229 12232 12219 12265 12289
subst 12228 11403 12219 12290 12288
refl 12221
law 12292
subst 12227 12219 11403 12291 12293
+ 12201 12212
s 12295
+ 12203 12215
s 12297
= 12298 193
= 1 12223
* 12222 1
* 6526 1
* 6313 1
+ 12302 12303
= 12301 12304
+ 12171 5
* 12306 1
* 12171 1
+ 12308 59
= 12307 12309
all 12310
spec 80 6273 2093
spec 12311 1291 12312
spec 12305 12192 12313
refl 12220
law 12315
subst 12300 12220 12295 12314 12316
refl 12296
law 12318
subst 12299 12295 12220 12317 12319
addS 12201 12212
law 12321
subst 12218 12296 12221 12320 12322
subst 12218 12221 12197 12294 12323
+ 12203 193
= 12210 12325
= 1 12215
= 12215 1
* 168 12190
* 374 12191
* 12329 12330
* 379 12182
* 1 12332
= 12333 12208
* 241 12181
= 1 12335
= 12335 1
* 168 5
* 241 12338
* 241 17
* 430 12340
= 12341 440
refl 12339
law 12343
subst 12342 12338 374 2093 12344
+ 11835 10106
+ 10130 12346
+ 5 12347
= 1 12341
= 12341 1
+ 5 10130
* 10275 12351
* 9630 10113
= 12353 1
+ 12351 12346
+ 10113 1
+ 17 11527
= 12356 12357
spec 5793 10130 5794
spec 12358 12346 12359
* 51 12351
* 112 12351
+ 12361 12362
* 51 10113
* 127 10113
+ 12364 12365
= 12366 1
+ 12351 12362
+ 10113 12365
= 12369 12356
= 12365 1
+ 10106 11835
+ 1 10131
= 11495 12373
spec 15 10106 2093
spec 12374 11835 12375
* 112 10130
+ 148 12377
* 127 10108
+ 146 12379
= 12380 1
+ 10106 12377
+ 10131 12379
= 12383 11495
= 12379 1
* 5 1147
* 17 10101
= 12387 70
refl 12386
law 12389
subst 12388 1147 10108 10529 12390
* 10106 17
* 10131 1
* 17 9977
= 12393 12394
spec 11563 112 11564
spec 12395 17 12396
* 148 17
* 146 112
= 12399 10624
refl 12398
law 12401
subst 12400 148 10106 10865 12402
= 1 12399
* 146 1
* 127 70
= 12405 12406
spec 10840 5 10841
spec 12407 17 12408
subst 12404 12398 12377 12409 12402
subst 12385 12398 12392 12403 12410
subst 12385 12392 12386 12397 12411
subst 12385 12386 11835 12391 12412
refl 12382
law 12414
subst 12384 12377 11835 12413 12415
+ 1 12379
= 12380 12417
refl 12378
law 12419
subst 12418 148 10106 10865 12420
subst 12381 12382 12372 12416 12421
* 127 25
+ 146 9977
= 12423 12424
* 248 8
+ 9979 9646
= 12426 12427
all 12428
spec 74 112 2093
spec 12429 5 12430
spec 12425 10130 12431
subst 12371 12378 12372 12422 12432
subst 12371 12372 12346 12376 12433
refl 12368
law 12435
subst 12370 12362 12346 12434 12436
+ 1 12365
= 12366 12438
= 12364 1
* 51 10130
+ 222 12441
+ 6246 10911
= 12443 1
+ 5 12441
+ 17 10911
= 12446 25
spec 56 10130 2093
refl 12445
law 12449
subst 12447 12441 10130 12448 12450
+ 1 10911
= 12443 12452
refl 12442
law 12454
subst 12453 222 5 10925 12455
subst 12444 12445 12351 12451 12456
spec 10932 10130 10938
subst 12440 12442 12351 12457 12458
refl 12363
law 12460
subst 12439 12361 12351 12459 12461
subst 12367 12368 12355 12437 12462
spec 11033 12351 11034
subst 12354 12363 12355 12463 12464
subst 12354 12355 12348 12360 12465
* 10275 12338
* 9630 12340
= 12468 11031
= 12340 1
* 12059 5
* 10275 17
= 12472 1
+ 222 69
+ 6246 1147
= 12475 1
+ 5 69
+ 17 1147
= 12478 25
refl 12477
law 12480
subst 12479 69 10130 11736 12481
= 12475 11860
refl 12474
law 12484
subst 12483 222 5 10925 12485
subst 12476 12477 12351 12482 12486
= 11012 11015
spec 9653 17 9654
spec 12488 5 12489
subst 12473 12474 12351 12487 12490
= 12340 11463
= 241 1
spec 7836 51 7837
= 1 10483
= 10483 1
= 10488 193
add0 17
law 12498
refl 12083
law 12500
subst 12497 12082 17 12499 12501
addS 17 0
law 12503
subst 12496 12083 168 12502 12504
refl 12077
law 12506
subst 12495 12077 168 12505 12507
subst 12493 12077 12059 12494 12508
refl 12338
law 12510
subst 12492 168 12059 12509 12511
subst 12470 12471 12351 12491 12512
refl 12467
law 12514
subst 12469 12338 12351 12513 12515
* 1 12340
= 12341 12517
subst 12518 241 10275 10501 12344
subst 12350 12467 12352 12516 12519
subst 12350 12352 12348 12466 12520
subst 12349 12339 12348 12521 12344
+ 5 10106
* 12059 12523
+ 17 10131
* 10275 12525
= 12526 1
+ 10130 11835
+ 12523 12528
+ 10108 11934
+ 12525 12530
= 12531 1
+ 10106 12528
+ 5 12533
+ 10131 12530
+ 17 12535
= 12536 25
= 12535 1
+ 10130 12372
+ 10131 11934
+ 10108 12540
= 12541 11527
refl 12539
law 12543
subst 12542 12372 12346 12376 12544
+ 10131 11527
+ 10108 11495
= 12546 12547
+ 10246 8
+ 10246 1
+ 5 12550
= 12549 12551
all 12552
spec 34 10106 2093
spec 12553 10130 12554
spec 12548 11835 12555
subst 12538 12539 12347 12545 12556
refl 12534
law 12558
subst 12537 12533 12347 12557 12559
+ 12525 1
+ 17 11495
= 12561 12562
spec 5793 10106 5794
spec 12563 12528 12564
subst 12532 12534 12348 12560 12565
* 51 12523
* 17 12523
+ 12567 12568
* 51 12525
* 112 12525
+ 12570 12571
= 12572 1
+ 12523 12568
+ 12525 12571
= 12575 12561
= 12571 1
+ 69 11970
* 112 10131
+ 1147 12579
= 12580 1
+ 10130 11970
+ 10108 12579
= 12583 11527
= 12579 1
* 10130 112
spec 11601 112 11602
* 1147 127
= 12588 9969
refl 11980
law 12590
subst 12589 69 10130 11736 12591
= 1 12588
spec 11878 112 11879
subst 12593 11980 11970 12594 12591
subst 12585 11980 12586 12592 12595
subst 12585 12586 11835 12587 12596
refl 12582
law 12598
subst 12584 11970 11835 12597 12599
+ 1 12579
= 12580 12601
refl 12578
law 12603
subst 12602 69 10130 11736 12604
subst 12581 12582 12528 12600 12605
* 112 25
+ 1147 1068
= 12607 12608
spec 10334 5 10335
spec 12609 10106 12610
subst 12577 12578 12528 12606 12611
refl 12574
law 12613
subst 12576 12568 12528 12612 12614
+ 1 12571
= 12572 12616
= 12570 1
+ 222 11638
* 51 10131
+ 6246 12620
= 12621 1
+ 5 11638
+ 17 12620
= 12624 25
spec 56 10106 2093
refl 12623
law 12627
subst 12625 11638 10106 12626 12628
+ 1 12620
= 12621 12630
refl 12619
law 12632
subst 12631 222 5 10925 12633
subst 12622 12623 12523 12629 12634
spec 10932 10106 10938
subst 12618 12619 12523 12635 12636
refl 12569
law 12638
subst 12617 12567 12523 12637 12639
subst 12573 12574 12529 12615 12640
spec 12488 12523 12489
subst 12527 12569 12529 12641 12642
subst 12527 12529 12348 12566 12643
* 12059 12190
* 10275 12181
= 12646 11012
= 12181 1
* 10275 5
* 9630 17
= 12650 1
+ 222 148
+ 6246 146
= 12653 1
+ 5 148
+ 17 146
= 12656 25
refl 12655
law 12658
subst 12657 148 10106 10865 12659
+ 1 146
= 12653 12661
refl 12652
law 12663
subst 12662 222 5 10925 12664
subst 12654 12655 12523 12660 12665
spec 11033 5 11034
subst 12651 12652 12523 12666 12667
= 12181 11463
refl 12190
law 12670
subst 12669 241 10275 10501 12671
subst 12648 12649 12523 12668 12672
refl 12645
law 12674
subst 12647 12190 12523 12673 12675
* 1 12181
= 12335 12677
refl 12329
law 12679
subst 12678 168 12059 12509 12680
subst 12337 12645 12524 12676 12681
subst 12337 12524 12348 12644 12682
subst 12337 12348 12339 12522 12683
subst 12337 12339 6272 12345 12684
subst 12336 12329 6272 12685 12680
* 6525 1
= 12687 12208
= 1 12332
= 12332 1
* 374 241
* 12691 6272
* 379 430
* 12693 6525
* 1 6525
= 12694 12695
* 379 1
= 12697 12266
spec 66 374 2093
spec 12698 241 12699
refl 12692
law 12701
subst 12696 12691 6272 12700 12702
= 1 12694
* 12693 1
* 379 440
= 12705 12706
* 259 5
* 12708 1
* 259 59
= 12709 12710
all 12711
spec 86 374 2093
spec 12712 241 12713
spec 12707 6272 12714
subst 12704 12692 12330 12715 12702
subst 12690 12692 12148 12703 12716
refl 12330
law 12718
subst 12689 12330 12148 12717 12719
refl 12149
law 12721
subst 12688 12148 12330 12720 12722
subst 12334 6272 12329 12686 12723
* 12181 1
* 6313 12725
* 12335 12697
= 12726 12727
* 9110 59
* 259 1
* 437 12730
= 12729 12731
all 12732
* 432 17
* 12734 59
* 1418 70
= 12735 12736
all 12737
all 12738
spec 1153 168 2093
spec 12739 374 12740
spec 12733 12190 12741
spec 12728 12191 12742
subst 12328 12331 12149 12724 12743
refl 12212
law 12745
subst 12327 12212 12149 12744 12746
refl 12206
law 12748
subst 12326 12149 12212 12747 12749
subst 12211 12214 12197 12324 12750
+ 12203 1
= 12204 12752
refl 12202
law 12754
subst 12753 12147 12150 2093 12755
subst 12205 12206 12197 12751 12756
+ 12183 1
* 6526 12758
+ 12203 12302
= 12759 12760
* 12171 8
+ 12172 12308
= 12762 12763
all 12764
spec 74 6273 2093
spec 12765 12192 12766
spec 12761 1 12767
subst 12200 12202 12197 12757 12768
mp 12198 12199 12769
intro 12770
mp 12189 12194 12771
intro 12772
mp 12180 2093 12773
intro 12774
gen 12775
mp 12153 12169 12776
intro 12777
dne 12778
mp 12146 2093 12779
intro 12780
gen 12781
mp 12038 12137 12782
intro 12783
dne 12784
mp 12035 2093 12785
intro 12786
gen 12787
mp 425 2093 12788
intro 12789
dne 12790
intro 12791
intro 12792
intro 12793
intro 12794
gen 12795
gen 12796
gen 12797
gen 12798
mp 1195 12025 12799
intro 12800
* 10101 69
= 12802 1
* 112 83
* 112 69
* 127 12805
= 12806 1
* 112 10436
* 146 148
= 1 12809
spec 12407 70 12408
refl 1149
law 12812
subst 12810 1149 12808 12811 12813
= 12806 9977
= 12805 1
* 17 148
= 1 12817
= 12817 1
= 12817 70
refl 10436
law 12821
subst 12820 70 11463 11587 12822
subst 12819 11968 11831 11989 12823
subst 12818 10436 11831 12824 12822
* 17 64
= 12377 1
* 1 69
= 12386 59
refl 12828
law 12830
subst 12829 69 10130 11736 12831
* 11463 5
spec 11579 5 11580
* 70 5
= 12398 11463
refl 12835
law 12837
subst 12836 70 11463 11587 12838
= 1 12398
spec 11562 5 11592
subst 12840 12835 12826 12841 12838
subst 12827 12835 12833 12839 12842
subst 12827 12833 12828 12834 12843
subst 12827 12828 11831 12832 12844
= 12805 1068
refl 83
law 12847
subst 12846 59 64 11555 12848
subst 12816 12826 11831 12845 12849
subst 12816 11831 10436 12825 12850
refl 12804
law 12852
subst 12815 83 10436 12851 12853
subst 12807 12808 1149 12814 12854
spec 10839 59 10842
subst 12803 12804 1149 12855 12856
gen 12857
gen 12858
gen 12859
gen 12860
mp 1154 12801 12861
intro 12862
spec 1136 1 2093
mp 1059 12864 2093
* 168 1
* 17 11460
s 12867
= 12866 12868
imp 12869 89
all 12870
imp 12871 89
s 59
* 6 12873
= 12874 1140
spec 12870 12873 2093
s 64
* 193 12877
* 1 1
* 1 12879
s 12880
= 12878 12881
subst 8533 5 193 2093 8535
s 6
* 6 5
s 12885
* 12884 12886
= 12887 1
+ 12879 12880
+ 12879 12889
+ 12879 12890
+ 1 12891
+ 1 12892
+ 1 12893
+ 51 12894
+ 51 12895
* 193 193
* 193 12897
s 12898
* 6 6
* 6 12900
s 12901
= 1 12902
= 12902 1
+ 12895 51
+ 1138 1139
+ 1138 12906
+ 1138 12907
+ 5 12908
+ 5 12909
+ 5 12910
+ 51 12911
+ 12912 51
= 12913 1
+ 12894 51
+ 51 12915
+ 12911 51
+ 51 12917
= 12918 216
= 12917 1
+ 51 12893
+ 1 12921
spec 10968 12893 10970
+ 12893 51
+ 1 12924
+ 12910 51
+ 5 12926
= 12927 8
= 12926 1
+ 51 12892
+ 1 12930
spec 10968 12892 10970
+ 12892 51
+ 1 12933
+ 12909 51
+ 5 12935
= 12936 8
= 12935 1
+ 51 12891
+ 1 12939
spec 10968 12891 10970
+ 12891 51
+ 1 12942
+ 12908 51
+ 5 12944
= 12945 8
= 12944 1
+ 51 12890
+ 12879 12948
+ 1138 216
+ 1138 1
+ 51 12951
= 12950 12952
+ 11460 8
+ 11460 1
+ 5 12955
= 12954 12956
all 12957
spec 34 12879 2093
spec 12958 51 12959
spec 12953 12890 12960
+ 12890 51
+ 12879 12962
+ 12907 51
+ 1138 12964
= 12965 12951
= 12964 1
+ 51 12889
+ 12879 12968
spec 12953 12889 12960
+ 12889 51
+ 12879 12971
+ 12906 51
+ 1138 12973
= 12974 12951
= 12973 1
+ 51 12880
+ 12879 12977
spec 12953 12880 12960
+ 12880 51
+ 12879 12980
+ 1139 51
+ 1138 12982
= 12983 12951
+ 1139 1
+ 1 1139
= 12985 12986
spec 15 12880 2093
spec 12987 51 12988
refl 12981
law 12990
subst 12984 12980 12977 12989 12991
+ 12906 1
+ 1138 12985
= 12993 12994
+ 11460 5
+ 12996 1
= 12997 12954
all 12998
spec 23 12879 2093
spec 12999 12880 13000
spec 12995 51 13001
subst 12976 12981 12978 12992 13002
subst 12976 12978 12968 12979 13003
refl 12972
law 13005
subst 12975 12971 12968 13004 13006
+ 12907 1
+ 1138 12993
= 13008 13009
spec 12999 12889 13000
spec 13010 51 13011
subst 12967 12972 12969 13007 13012
subst 12967 12969 12948 12970 13013
refl 12963
law 13015
subst 12966 12962 12948 13014 13016
+ 12908 1
+ 1138 13008
= 13018 13019
spec 12999 12890 13000
spec 13020 51 13021
subst 12947 12963 12949 13017 13022
subst 12947 12949 12939 12961 13023
refl 12943
law 13025
subst 12946 12942 12939 13024 13026
+ 12909 1
+ 5 13018
= 13028 13029
spec 22 12891 5806
spec 13030 51 13031
subst 12938 12943 12940 13027 13032
subst 12938 12940 12930 12941 13033
refl 12934
law 13035
subst 12937 12933 12930 13034 13036
+ 12910 1
+ 5 13028
= 13038 13039
spec 22 12892 5806
spec 13040 51 13041
subst 12929 12934 12931 13037 13042
subst 12929 12931 12921 12932 13043
refl 12925
law 13045
subst 12928 12924 12921 13044 13046
+ 12911 1
+ 5 13038
= 13048 13049
spec 22 12893 5806
spec 13050 51 13051
subst 12920 12925 12922 13047 13052
subst 12920 12922 12895 12923 13053
refl 12916
law 13055
subst 12919 12915 12895 13054 13056
+ 12912 1
+ 51 13048
= 13058 13059
spec 11510 12894 11511
spec 13060 51 13061
subst 12914 12916 12896 13057 13062
s 12895
= 1 12913
+ 12895 0
s 13066
+ 12912 0
s 13068
= 13069 193
add0 12895
law 13071
refl 13067
law 13073
subst 13070 13066 12895 13072 13074
addS 12895 0
law 13076
subst 12914 13067 13064 13075 13077
refl 12905
law 13079
subst 13065 12905 13064 13078 13080
= 12902 193
= 12901 1
+ 1 12879
+ 1 13084
+ 51 13085
* 216 13086
+ 5 1138
+ 5 13088
+ 51 13089
* 9649 13090
= 13091 1
+ 1 12890
+ 13086 13093
+ 5 12907
+ 13090 13095
= 13096 1
+ 13085 13093
+ 51 13098
+ 13089 13095
+ 51 13100
= 13101 216
= 13100 1
+ 13084 13093
+ 1 13104
+ 13088 13095
+ 5 13106
= 13107 8
= 13106 1
+ 12879 13093
+ 1 13110
+ 1138 13095
+ 5 13112
= 13113 8
+ 1138 8
+ 5 12951
= 13115 13116
spec 12958 1 12959
spec 13117 12890 13118
refl 13111
law 13120
subst 13114 13110 12892 13119 13121
+ 13088 1
= 13123 13116
spec 22 12879 5806
spec 13124 13093 13125
subst 13109 13111 12893 13122 13126
refl 13105
law 13128
subst 13108 13104 12893 13127 13129
+ 13089 1
+ 5 13123
= 13131 13132
spec 22 13084 5806
spec 13133 13093 13134
subst 13103 13105 12894 13130 13135
refl 13099
law 13137
subst 13102 13098 12894 13136 13138
+ 13090 1
+ 51 13131
= 13140 13141
spec 11510 13085 11511
spec 13142 13093 13143
subst 13097 13099 12895 13139 13144
* 51 13086
* 1 13086
+ 13146 13147
* 51 13090
* 5 13090
+ 13149 13150
= 13151 1
+ 13086 13147
+ 13090 13150
= 13154 13140
= 13150 1
* 1 13085
+ 52 13157
* 5 13089
+ 9481 13159
= 13160 1
+ 1 13157
+ 5 13159
= 13163 8
= 13159 1
* 1 13084
+ 12879 13166
* 5 13088
+ 1138 13168
= 13169 12951
* 5 8
+ 1138 59
= 13171 13172
spec 73 1 9535
spec 13173 12879 13174
refl 13167
law 13176
subst 13170 13166 12889 13175 13177
spec 13173 13084 13174
subst 13165 13167 12890 13178 13179
refl 13162
law 13181
subst 13164 13157 12890 13180 13182
+ 1 13159
= 13160 13184
refl 13158
law 13186
subst 13185 52 1 9543 13187
subst 13161 13162 13093 13183 13188
spec 9550 13085 9551
subst 13156 13158 13093 13189 13190
refl 13153
law 13192
subst 13155 13147 13093 13191 13193
+ 1 13150
= 13151 13195
= 13149 1
* 51 13085
+ 11635 13198
* 51 13089
+ 11635 13200
= 13201 1
+ 51 13198
+ 51 13200
= 13204 216
= 13200 1
* 51 13084
+ 55 13207
* 51 13088
+ 222 13209
= 13210 1
+ 1 13207
+ 5 13209
= 13213 8
= 13209 1
* 51 12879
+ 55 13216
* 51 1138
+ 222 13218
= 13219 1
+ 1 13216
+ 5 13218
= 13222 8
spec 56 12879 2093
refl 13221
law 13225
subst 13223 13216 12879 13224 13226
+ 1 13218
= 13219 13228
refl 13217
law 13230
subst 13229 55 1 10036 13231
subst 13220 13221 13084 13227 13232
spec 10936 1 10937
spec 10935 12879 13234
subst 13215 13217 13084 13233 13235
refl 13212
law 13237
subst 13214 13207 13084 13236 13238
+ 1 13209
= 13210 13240
refl 13208
law 13242
subst 13241 55 1 10036 13243
subst 13211 13212 13085 13239 13244
spec 10935 13084 13234
subst 13206 13208 13085 13245 13246
refl 13203
law 13248
subst 13205 13198 13085 13247 13249
+ 1 13200
= 13201 13251
refl 13199
law 13253
subst 13252 11635 51 11650 13254
subst 13202 13203 13086 13250 13255
spec 11657 13085 11658
subst 13197 13199 13086 13256 13257
refl 13148
law 13259
subst 13196 13146 13086 13258 13260
subst 13152 13153 13094 13194 13261
spec 9653 1 9654
spec 9652 13086 13263
subst 13092 13148 13094 13262 13264
subst 13092 13094 12895 13145 13265
* 216 12897
* 9649 12900
= 13268 9650
= 12900 1
* 216 216
* 9649 9649
= 13272 1
+ 216 13084
spec 11509 13084 12103
* 1 216
+ 11655 13276
* 51 9649
* 5 9649
+ 13278 13279
= 13280 1
+ 216 13276
+ 9649 13279
= 13283 11508
= 13279 1
+ 52 12879
+ 9481 1138
+ 1 1138
= 13287 13288
refl 13286
law 13290
subst 13289 52 1 9543 13291
spec 9550 1 9551
subst 13285 13286 13084 13292 13293
refl 13282
law 13295
subst 13284 13276 13084 13294 13296
+ 1 13279
= 13280 13298
= 13278 1
+ 11635 222
= 13301 1
+ 51 55
+ 51 222
= 13304 216
refl 13303
law 13306
subst 13305 55 1 10036 13307
+ 1 222
= 13301 13309
refl 11656
law 13311
subst 13310 11635 51 11650 13312
subst 13302 13303 216 13308 13313
spec 11657 1 11658
subst 13300 11656 216 13314 13315
refl 13277
law 13317
subst 13299 11655 216 13316 13318
subst 13281 13282 13274 13297 13319
spec 9652 216 13263
subst 13273 13277 13274 13320 13321
subst 13273 13274 13086 13275 13322
* 216 193
* 9649 6
= 13325 9650
refl 13324
law 13327
subst 13326 193 216 12126 13328
* 1 6
= 12900 13330
refl 12897
law 13332
subst 13331 193 216 12126 13333
subst 13270 13324 13271 13329 13334
subst 13270 13271 13086 13323 13335
refl 13267
law 13337
subst 13269 12897 13086 13336 13338
* 1 12900
= 12901 13340
refl 12898
law 13342
subst 13341 193 216 12126 13343
subst 13083 13267 13087 13339 13344
subst 13083 13087 12895 13266 13345
refl 12899
law 13347
subst 13082 12898 12895 13346 13348
subst 12904 13064 12905 13081 13349
subst 12904 12905 12896 13063 13350
subst 12903 12899 12896 13351 13348
+ 51 216
+ 51 13084
* 13353 13354
+ 51 9649
+ 51 13088
* 13356 13357
= 13358 1
+ 1 13093
+ 51 13360
+ 13354 13361
+ 5 13095
+ 51 13363
+ 13357 13364
= 13365 1
+ 13084 13361
+ 51 13367
+ 13088 13364
+ 51 13369
= 13370 216
= 13369 1
+ 12879 13361
+ 1 13373
+ 1138 13364
+ 5 13375
= 13376 8
= 13375 1
+ 12879 13360
+ 51 13379
+ 1138 13363
+ 51 13381
= 13382 216
= 13381 1
spec 13117 13093 13118
subst 13384 13111 12893 13122 13385
refl 13380
law 13387
subst 13383 13379 12893 13386 13388
spec 12953 13360 12960
subst 13378 13380 12921 13389 13390
refl 13374
law 13392
subst 13377 13373 12921 13391 13393
spec 13124 13361 13125
subst 13372 13374 12922 13394 13395
subst 13372 12922 12895 12923 13396
refl 13368
law 13398
subst 13371 13367 12895 13397 13399
+ 13357 1
+ 51 13123
= 13401 13402
spec 11510 13084 11511
spec 13403 13361 13404
subst 13366 13368 12896 13400 13405
* 51 13354
* 216 13354
+ 13407 13408
* 51 13357
* 9649 13357
+ 13410 13411
= 13412 1
+ 13354 13408
+ 13357 13411
= 13415 13401
= 13411 1
+ 1 12889
+ 13354 13418
+ 5 12906
+ 13357 13420
= 13421 1
+ 13084 13418
+ 51 13423
+ 13088 13420
+ 51 13425
= 13426 216
= 13425 1
+ 12879 13418
+ 1 13429
+ 1138 13420
+ 5 13431
= 13432 8
spec 13117 12889 13118
refl 13430
law 13435
subst 13433 13429 13093 13434 13436
spec 13124 13418 13125
subst 13428 13430 13360 13437 13438
refl 13424
law 13440
subst 13427 13423 13360 13439 13441
spec 13403 13418 13404
subst 13422 13424 13361 13442 13443
* 1 13354
+ 13407 13445
* 5 13357
+ 13410 13447
= 13448 1
+ 13354 13445
+ 13357 13447
= 13451 13401
= 13447 1
+ 52 13166
+ 9481 13168
= 13455 1
+ 1 13166
+ 5 13168
= 13458 8
refl 13457
law 13460
subst 13459 13166 12889 13175 13461
+ 1 13168
= 13455 13463
refl 13454
law 13465
subst 13464 52 1 9543 13466
subst 13456 13457 13418 13462 13467
spec 9550 13084 9551
subst 13453 13454 13418 13468 13469
refl 13450
law 13471
subst 13452 13445 13418 13470 13472
+ 1 13447
= 13448 13474
= 13410 1
+ 11635 13207
+ 11635 13209
= 13478 1
+ 51 13207
+ 51 13209
= 13481 216
refl 13480
law 13483
subst 13482 13207 13084 13236 13484
= 13478 13240
refl 13477
law 13487
subst 13486 11635 51 11650 13488
subst 13479 13480 13354 13485 13489
spec 11657 13084 11658
subst 13476 13477 13354 13490 13491
refl 13446
law 13493
subst 13475 13407 13354 13492 13494
subst 13449 13450 13419 13473 13495
spec 9652 13354 13263
subst 13417 13446 13419 13496 13497
subst 13417 13419 13361 13444 13498
refl 13414
law 13500
subst 13416 13408 13361 13499 13501
+ 1 13411
= 13412 13503
refl 13409
law 13505
subst 13504 13407 13354 13492 13506
subst 13413 13414 13362 13502 13507
* 13356 1
+ 55 9650
= 13509 13510
spec 9653 216 9654
spec 13511 13354 13512
subst 13359 13409 13362 13508 13513
subst 13359 13362 12896 13406 13514
* 193 1
s 13516
* 13353 13517
* 13356 12886
= 13519 13509
= 12886 1
+ 13084 51
+ 13088 51
= 13523 1
+ 51 12879
+ 1 13525
spec 10968 12879 10970
+ 12879 51
+ 1 13528
+ 1138 51
+ 5 13530
= 13531 8
= 12951 13288
spec 15 12879 2093
spec 13533 51 13534
refl 13529
law 13536
subst 13532 13528 13525 13535 13537
spec 13124 51 13125
subst 13524 13529 13526 13538 13539
subst 13524 13526 13354 13527 13540
s 13084
= 1 13523
+ 13084 0
s 13544
+ 13088 0
s 13546
= 13547 193
add0 13084
law 13549
refl 13545
law 13551
subst 13548 13544 13084 13550 13552
addS 13084 0
law 13554
subst 13524 13545 13542 13553 13555
refl 13522
law 13557
subst 13543 13522 13542 13556 13558
= 12886 193
= 12885 1
* 216 1
* 9649 5
= 13563 1
+ 55 12879
+ 222 1138
= 13566 13288
refl 13565
law 13568
subst 13567 55 1 10036 13569
spec 9652 1 13263
subst 13564 13565 13084 13570 13571
= 12885 64
refl 13516
law 13574
subst 13573 193 216 12126 13575
subst 13561 13562 13084 13572 13576
refl 13517
law 13578
subst 13560 13516 13084 13577 13579
subst 13521 13542 13522 13559 13580
subst 13521 13522 13354 13541 13581
refl 13518
law 13583
subst 13520 13517 13354 13582 13584
* 1 12886
= 12887 13586
s 193
= 12884 1
+ 216 51
+ 9649 51
= 13591 1
+ 51 12107
+ 51 12075
= 13594 216
refl 13593
law 13596
subst 13595 12107 216 12109 13597
spec 11509 51 12103
subst 13592 13593 13353 13598 13599
s 216
= 1 13591
+ 216 0
s 13603
+ 9649 0
s 13605
= 13606 193
add0 216
law 13608
refl 13604
law 13610
subst 13607 13603 216 13609 13611
addS 216 0
law 13613
subst 13592 13604 13601 13612 13614
refl 13590
law 13616
subst 13602 13590 13601 13615 13617
= 12884 193
refl 13588
law 13620
subst 13619 193 216 12126 13621
subst 13589 13601 13590 13618 13622
subst 13589 13590 13353 13600 13623
* 13588 13517
refl 13625
law 13626
subst 13587 13588 13353 13624 13627
subst 12888 13518 13355 13585 13628
subst 12888 13355 12896 13515 13629
subst 12888 12896 12899 13352 13630
subst 12882 193 5 12883 13631
mp 12875 12876 13632
intro 13633
mp 12872 2093 13634
intro 13635
gen 13636
mp 196 12865 13637
intro 13638
dne 13639
intro 13640
gen 13641
mp 1146 12863 13642
intro 13643
spec 198 1 2093
= 0 1
imp 13646 89
imp 1059 13647
spec 189 0 2093
spec 13648 1 13649
mp 1059 13650 2093
subst 6749 1 0 2093 6751
mp 13646 13651 13652
intro 13653
mp 192 13645 13654
intro 13655
gen 13656
mp 1137 13644 13657
intro 13658
imp 506 89
all 13660
+ 1249 5
= 13662 17
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 515 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
* 193 5
spec 1123 13673 2093
spec 13672 17 13674
imp 523 89
all 13676
imp 13677 89
spec 13676 1 2093
= 13662 248
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 515 13684
imp 13685 89
imp 13686 523
* 1175 1
+ 13688 5
= 13689 374
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 6040 13694
imp 13695 89
imp 13696 6049
all 13697
= 499 379
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 488 13703
imp 13704 89
= 379 490
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 488 13710
imp 13711 89
imp 13705 13712
all 13713
all 13714
spec 1128 112 2093
spec 13715 17 13716
spec 13698 5 13717
spec 13687 1 13718
mp 506 13719 2093
mp 497 13679 13720
intro 13721
mp 13678 2093 13722
intro 13723
gen 13724
mp 13661 13675 13725
intro 13726
dne 13727
gen 13728
gen 13729
gen 13730
mp 1135 13659 13731
intro 13732
mp 488 2093 2093
intro 13734
intro 13735
mp 505 2093 13736
intro 13737
dne 13738
mp 488 2093 13739
mp 503 2093 2093
intro 13741
intro 13742
mp 505 2093 13743
intro 13744
dne 13745
spec 252 1 2093
= 248 1
+ 8878 17
= 13749 42
= 1249 249
spec 66 484 2093
spec 13751 1 13752
refl 499
law 13754
subst 13750 498 489 13753 13755
= 1 13749
subst 13757 499 127 2093 13755
subst 13748 499 490 13756 13758
mp 491 13747 13759
intro 13760
mp 254 2093 13761
intro 13762
gen 13763
mp 502 13746 13764
intro 13765
dne 13766
mp 494 13740 13767
intro 13768
intro 13769
gen 13770
gen 13771
gen 13772
gen 13773
mp 1129 13733 13774
intro 13775
= 469 168
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 468 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 1122 13786
all 13787
= 7 168
imp 13789 89
all 13790
imp 13791 89
+ 12866 5
= 13793 0
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13792 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
ind 1122
+ 58 0
= 13805 0
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 220 13810
imp 13811 89
spec 13801 0 2093
mp 220 2093 12040
* 193 0
+ 13815 0
= 13816 0
spec 13807 0 2093
* 6 0
+ 13819 0
= 13820 1
mul0 193
law 13822
add0 13815
law 13824
subst 13821 13815 0 13823 13825
mp 13817 13818 13826
intro 13827
mp 13809 13814 13828
intro 13829
mp 13812 13813 13830
intro 13831
mp 13803 13804 13832
+ 440 5
= 13834 241
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 11133 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
mp 1116 2093 2093
intro 13845
intro 13846
mp 1118 2093 13847
intro 13848
dne 13849
+ 12255 5
= 13851 430
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 654 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
= 6 241
imp 13862 89
s 168
+ 13864 1
= 13865 430
imp 13866 89
all 13867
imp 13868 89
+ 440 168
= 13870 241
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13869 13875
imp 13876 89
spec 13859 6 2093
imp 12074 89
= 6582 5
imp 13880 89
all 13881
imp 13882 89
imp 13879 13883
imp 8120 13884
spec 210 6 2093
spec 13885 241 13886
mp 8070 13887 2093
mp 13863 13888 2093
mp 13869 2093 13889
+ 456 6
= 13891 168
spec 13872 1 2093
+ 437 168
= 13894 1
s 469
+ 437 17
s 13897
= 13898 193
refl 13896
law 13900
subst 13899 469 17 2093 13901
addS 456 5
law 13903
subst 13895 13896 168 13902 13904
mp 13892 13893 13905
intro 13906
mp 13874 13890 13907
intro 13908
mp 13877 13878 13909
intro 13910
mp 13861 2093 13911
intro 13912
+ 440 0
= 13914 241
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 9002 13919
imp 13920 89
spec 13859 0 2093
spec 220 112 2093
mp 9002 2093 13923
* 241 193
+ 13925 0
= 13926 168
spec 13916 193 2093
* 430 6
+ 13929 0
= 13930 1
+ 456 241
+ 437 430
= 13933 1
+ 64 1
+ 64 168
= 13935 13936
= 1 430
= 1 168
refl 6
law 13940
subst 13939 6 241 2093 13941
refl 241
law 13943
subst 13938 241 6 13942 13944
+ 58 6
refl 13946
law 13947
subst 13937 6 241 13945 13948
subst 13934 13891 168 13905 13949
mulS 241 1
law 13951
add0 13925
law 13953
subst 13931 13925 13932 13952 13954
subst 13931 13932 168 13950 13955
mp 13927 13928 13956
intro 13957
mp 13918 13924 13958
intro 13959
mp 13921 13922 13960
intro 13961
mp 13861 2093 13962
intro 13963
mp 13863 13913 13964
intro 13965
dne 13966
mp 13861 2093 13967
intro 13968
gen 13969
mp 1115 13850 13970
intro 13971
dne 13972
intro 13973
mp 468 2093 2093
intro 13975
intro 13976
mp 1118 2093 13977
intro 13978
dne 13979
mp 468 13974 13980
mp 13844 2093 13981
intro 13982
gen 13983
mp 1121 2093 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 13788 13833 13989
gen 13990
mp 1124 13776 13991
intro 13992
= 8 241
imp 13994 89
all 13995
imp 13996 89
imp 13997 1098
imp 1059 13998
all 13999
imp 14000 1102
imp 14001 89
imp 14002 89
imp 1059 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 1110 14008
all 14009
= 8 0
imp 14011 89
all 14012
imp 14013 89
imp 14014 1098
imp 1059 14015
all 14016
imp 14017 200
imp 14018 89
imp 14019 89
imp 1059 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
ind 1110
= 59 168
imp 14027 89
all 14028
imp 14029 89
imp 14014 14030
imp 1059 14031
all 14032
imp 102 89
imp 14033 14034
imp 14035 89
imp 14036 89
imp 220 14037
imp 14038 89
spec 14023 193 2093
= 216 0
imp 14041 89
all 14042
imp 14043 89
spec 181 0 2093
imp 108 1059
imp 1055 14046
all 14047
spec 125 51 2093
spec 14048 1 14049
spec 14047 0 14050
mp 1059 14051 2093
mp 14014 14052 2093
mp 14044 14045 14053
intro 14054
dne 14055
intro 14056
intro 14057
gen 14058
mp 14033 2093 14059
mp 102 14060 8773
intro 14061
mp 14036 13814 14062
intro 14063
mp 14039 14040 14064
intro 14065
mp 14025 14026 14066
= 8 430
imp 14068 89
all 14069
imp 14070 89
imp 14071 1098
imp 1059 14072
all 14073
imp 1338 89
imp 14074 14075
imp 14076 89
imp 14077 89
imp 1059 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
* 5 168
= 216 14084
imp 14085 89
all 14086
imp 14087 89
* 17 241
= 59 14089
imp 14090 89
all 14091
imp 14092 89
imp 13997 14093
imp 1059 14094
all 14095
= 113 14084
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14096 14101
imp 14102 89
imp 14103 89
imp 14088 14104
imp 14105 89
spec 14081 13330 2093
= 216 168
imp 14108 89
all 14109
imp 14110 89
spec 1066 1 2093
spec 1065 6 14112
mp 1059 14113 2093
spec 220 5 2093
mp 14111 14114 14115
mp 14088 2093 14116
imp 13939 89
= 70 112
imp 14119 89
all 14120
imp 14121 89
= 70 148
imp 14123 89
all 14124
imp 14125 89
imp 14122 14126
spec 1079 1 2093
spec 1078 5 14128
spec 14127 168 14129
imp 1162 1210
imp 1059 14131
spec 14132 1 2093
mp 1059 14133 2093
spec 1081 17 6701
spec 209 168 6699
mp 13997 14136 2093
mp 14118 14137 2093
mp 468 14135 14138
mp 1094 14134 14139
mp 1098 14130 14140
mp 14093 2093 14141
intro 14142
= 64 14084
spec 14091 5 2093
= 11463 14089
subst 6749 1 168 2093 6751
* 1 241
= 456 14148
spec 66 168 2093
spec 14149 5 14150
subst 14146 168 1 14147 14151
mp 14144 14145 14152
intro 14153
mp 14093 2093 14154
intro 14155
mp 14118 14143 14156
intro 14157
dne 14158
intro 14159
intro 14160
gen 14161
mp 14096 2093 14162
= 8 14084
imp 14164 89
all 14165
imp 14166 89
spec 7828 1 7829
spec 8943 13330 14168
mp 121 14169 2093
spec 1089 1 2093
spec 1088 6 14171
mp 14111 14172 14115
mp 14167 14170 14173
mp 14100 14163 14174
intro 14175
mp 14103 14117 14176
intro 14177
mp 14106 14107 14178
intro 14179
intro 14180
mp 121 2093 2093
intro 14182
intro 14183
mp 1103 2093 14184
intro 14185
dne 14186
mp 121 14181 14187
intro 14188
mp 1101 2093 2093
intro 14190
intro 14191
mp 1103 2093 14192
intro 14193
dne 14194
mp 1101 14189 14195
intro 14196
mp 1104 2093 2093
intro 14198
intro 14199
mp 1106 2093 14200
intro 14201
dne 14202
mp 1104 14197 14203
intro 14204
mp 1106 2093 8027
intro 14206
dne 14207
mp 1059 14205 14208
intro 14209
mp 1107 14210 2093
mp 14083 2093 14211
intro 14212
gen 14213
mp 1109 2093 14214
intro 14215
dne 14216
intro 14217
gen 14218
mp 14010 14067 14219
gen 14220
mp 1112 13993 14221
intro 14222
+ 9484 1
= 14224 69
imp 14225 89
all 14226
imp 14227 89
= 25 9484
imp 14229 89
all 14230
imp 14231 89
= 113 10320
imp 14233 89
all 14234
imp 14235 89
+ 10320 1
= 14237 5
imp 14238 89
all 14239
imp 14240 89
imp 14241 121
imp 14236 14242
spec 8944 9481 8945
spec 14243 59 14244
= 5 9481
imp 8499 121
spec 110 5 2093
spec 14247 9481 14248
= 1 9484
refl 9481
law 14251
subst 14250 9481 5 9507 14252
mp 14246 14249 14253
mp 14232 14245 14254
= 14237 148
imp 14256 89
all 14257
imp 14258 89
imp 1059 14259
imp 11159 14260
= 147 10331
imp 14262 89
all 14263
imp 14264 89
imp 108 14265
imp 8994 14266
all 14267
= 5779 112
imp 14269 89
all 14270
imp 14271 89
* 248 17
+ 14273 1
= 14274 148
imp 14275 89
all 14276
imp 14277 89
imp 108 14278
imp 14272 14279
all 14280
all 14281
spec 157 5 2093
spec 14282 5 14283
spec 14268 51 14284
spec 14261 1 14285
mp 8062 14286 8064
mp 1059 14287 2093
mp 14228 14255 14288
intro 14289
gen 14290
gen 14291
mp 1090 14223 14292
intro 14293
+ 12077 1
= 14295 12075
imp 14296 89
all 14297
imp 14298 89
= 10198 18
imp 14300 89
all 14301
imp 14302 89
imp 14303 8941
all 14304
spec 166 5 2093
spec 14305 1 14306
spec 164 51 14307
= 169 12075
imp 14309 89
all 14310
imp 14311 89
= 14295 168
imp 14313 89
all 14314
imp 14315 89
+ 10483 1
= 14317 241
imp 14318 89
all 14319
imp 14320 89
= 14317 5
imp 14322 89
all 14323
imp 14324 89
imp 8120 14325
imp 14321 14326
+ 9662 1
= 14328 17
imp 14329 89
all 14330
imp 14331 89
= 14328 5
imp 14333 89
all 14334
imp 14335 89
imp 108 14336
imp 14332 14337
all 14338
spec 125 12075 2093
spec 14339 6 14340
spec 14327 12107 14341
= 12075 6
imp 12079 14325
spec 110 12075 2093
spec 14344 6 14345
subst 13939 6 9649 12096 13941
subst 12079 9649 6 14347 12076
mp 14343 14346 14348
mp 14316 14342 14349
= 7 12075
imp 14351 89
all 14352
imp 14353 89
= 258 168
imp 14355 89
all 14356
imp 14357 89
imp 186 8120
imp 14358 14359
spec 8129 193 8130
spec 14360 12107 14361
mp 173 14362 2093
= 193 12107
imp 12106 186
spec 110 193 2093
spec 14365 12107 14366
subst 12110 12107 216 12109 12124
subst 12106 216 12107 14368 12126
mp 14364 14367 14369
mp 14354 14363 14370
mp 14312 14350 14371
mp 14299 14308 14372
intro 14373
gen 14374
gen 14375
mp 1083 14294 14376
intro 14377
= 9977 1147
imp 14379 89
all 14380
imp 14381 89
* 112 64
= 14383 69
spec 14380 64 2093
* 127 10130
= 14386 1
* 1068 5
* 10331 17
= 14389 11463
refl 14388
law 14391
subst 14390 1068 17 2093 14392
= 1 14389
spec 10840 1 10841
spec 10366 5 14395
subst 14394 14388 14383 14396 14392
subst 14387 14388 69 14393 14397
mp 14384 14385 14398
intro 14399
mp 14382 2093 14400
intro 14401
gen 14402
mp 1071 2093 14403
intro 14404
dne 14405
intro 14406
gen 14407
gen 14408
gen 14409
mp 1080 14378 14410
intro 14411
+ 11635 1
= 14413 69
imp 14414 89
all 14415
imp 14416 89
= 216 11635
imp 14418 89
all 14419
imp 14420 89
= 14413 5
imp 14422 89
all 14423
imp 14424 89
imp 14425 1059
imp 14421 14426
spec 14048 11635 14049
spec 14427 59 14428
= 51 11635
= 51 1
imp 14431 1059
spec 110 51 2093
spec 14432 11635 14433
= 1 11635
refl 11635
law 14436
subst 14435 11635 51 11650 14437
mp 14430 14434 14438
mp 14421 14429 14439
= 14413 148
imp 14441 89
all 14442
imp 14443 89
imp 1059 14444
imp 1272 14445
= 9013 10331
imp 14447 89
all 14448
imp 14449 89
imp 108 14450
imp 1158 14451
all 14452
spec 9028 5 9029
spec 14453 51 14454
spec 14446 1 14455
mp 1055 14456 2093
mp 1059 14457 2093
mp 14417 14440 14458
intro 14459
intro 14460
gen 14461
gen 14462
mp 1067 14412 14463
intro 14464
* 3571 285
s 14466
= 7 14467
imp 14468 89
all 14469
imp 14470 89
* 1 14467
+ 14472 5
= 292 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14471 14478
imp 14479 89
imp 14480 320
imp 14481 89
imp 14482 89
imp 257 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 868 14491
all 14492
imp 14493 89
imp 2661 14494
imp 14495 89
imp 14496 89
imp 236 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
+ 248 374
* 14506 14506
+ 14507 248
s 14508
* 14509 379
s 14510
= 7 14511
imp 14512 89
all 14513
imp 14514 89
* 1 14511
+ 14516 5
= 259 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14515 14522
imp 14523 89
imp 14524 3417
imp 14525 89
imp 14526 89
imp 14505 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
= 431 262
imp 14536 89
all 14537
imp 14538 89
+ 267 127
= 17 14540
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14539 14545
imp 14546 89
* 3656 292
s 14548
= 7 14549
imp 14550 89
all 14551
imp 14552 89
* 1 14549
+ 14554 5
= 570 14555
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 14553 14560
imp 14561 89
imp 14562 320
imp 14563 89
imp 14564 89
imp 257 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 280 14573
all 14574
imp 14575 89
imp 14547 14576
imp 14577 89
imp 14578 89
imp 236 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
+ 374 379
* 14588 14588
+ 14589 374
s 14590
* 14591 259
s 14592
= 7 14593
imp 14594 89
all 14595
imp 14596 89
* 1 14593
+ 14598 5
= 276 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14597 14604
imp 14605 89
imp 14606 3544
imp 14607 89
imp 14608 89
imp 14587 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
* 742 112
s 14618
= 169 14619
imp 14620 89
all 14621
imp 14622 89
* 1 14619
+ 14624 17
= 127 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 14623 14630
imp 14631 89
* 1837 112
s 14633
= 303 14634
imp 14635 89
all 14636
imp 14637 89
* 1 14634
+ 14639 18
= 127 14640
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 14638 14645
imp 14646 89
imp 14647 89
imp 14606 14648
imp 14649 89
imp 14650 89
imp 14632 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
all 14657
= 431 430
imp 14659 89
all 14660
imp 14661 89
spec 958 112 2093
spec 92 241 2093
mp 14662 14663 14664
* 3745 570
s 14666
= 7 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 5
= 682 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
imp 14680 320
imp 14681 89
imp 14682 89
imp 257 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 563 14691
all 14692
imp 14693 89
imp 3567 14694
imp 14695 89
imp 14696 89
imp 236 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
+ 379 259
* 14706 14706
+ 14707 379
s 14708
* 14709 276
s 14710
= 7 14711
imp 14712 89
all 14713
imp 14714 89
* 1 14711
+ 14716 5
= 559 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14715 14722
imp 14723 89
imp 14724 4108
imp 14725 89
imp 14726 89
imp 14705 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
* 4916 682
s 14736
= 7 14737
imp 14738 89
all 14739
imp 14740 89
* 1 14737
+ 14742 5
= 782 14743
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 14741 14748
imp 14749 89
imp 14750 320
imp 14751 89
imp 14752 89
imp 257 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 675 14761
all 14762
imp 14763 89
imp 3652 14764
imp 14765 89
imp 14766 89
imp 236 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
+ 259 276
* 14776 14776
+ 14777 259
s 14778
* 14779 559
s 14780
= 7 14781
imp 14782 89
all 14783
imp 14784 89
* 1 14781
+ 14786 5
= 671 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 14785 14792
imp 14793 89
imp 14794 4262
imp 14795 89
imp 14796 89
imp 14775 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 4889 545
imp 14806 89
all 14807
imp 14808 89
+ 550 248
= 17 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
imp 14817 14694
imp 14818 89
imp 14819 89
imp 236 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
= 248 25
imp 14829 89
imp 14724 14830
imp 14831 89
imp 14832 89
imp 14828 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
spec 14803 5 2093
spec 14836 1 2093
= 248 229
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 227 14845
imp 14846 89
= 248 857
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 855 14852
imp 14853 89
= 259 250
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 247 14859
imp 14860 89
= 259 312
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 310 14866
imp 14867 89
imp 14868 89
imp 14480 14869
imp 14870 89
imp 14871 89
imp 14861 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 868 14880
all 14881
imp 14882 89
imp 14854 14883
imp 14884 89
imp 14885 89
imp 14847 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
spec 14585 112 2093
imp 990 6302
imp 14893 89
imp 14894 89
imp 6286 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 761 14903
all 14904
imp 14905 89
imp 14632 14906
imp 14907 89
imp 14908 89
imp 6222 14909
imp 14910 89
spec 14889 17 2093
mp 6222 2093 2093
mp 14632 2093 2093
imp 14480 6343
imp 14915 89
imp 14916 89
imp 6327 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 2554 14925
spec 14926 1 2093
= 7555 849
imp 14928 89
all 14929
imp 14930 89
imp 7590 186
imp 7661 14932
spec 11110 374 11111
spec 14933 742 14934
mp 761 14935 2093
spec 102 374 2093
mp 14931 14936 14937
mp 1856 14927 14938
intro 14939
gen 14940
mp 14905 14914 14941
intro 14942
mp 14908 14913 14943
intro 14944
mp 14911 14912 14945
intro 14946
mp 14891 14892 14947
intro 14948
mp 14587 2093 14949
mp 14606 2093 2093
= 4889 14634
imp 14952 89
all 14953
imp 14954 89
+ 14639 248
= 127 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
* 2535 127
s 14964
= 4312 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 374
= 248 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
= 7 14965
imp 14979 89
all 14980
imp 14981 89
+ 14970 5
= 248 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14982 14988
imp 14989 89
imp 14990 13748
imp 14978 14991
* 2749 248
s 14993
= 169 14994
imp 14995 89
all 14996
imp 14997 89
* 1 14994
+ 14999 17
= 374 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
= 7 14994
imp 15008 89
all 15009
imp 15010 89
+ 14999 5
= 374 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
imp 15019 104
imp 15007 15020
all 15021
imp 8165 104
imp 6286 15023
all 15024
all 15025
= 259 516
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 515 15031
imp 15032 89
imp 15033 104
imp 14861 15034
all 15035
all 15036
all 15037
spec 529 112 2093
spec 15038 17 15039
spec 15026 432 15040
spec 15022 127 15041
spec 14992 8 15042
mp 14963 15043 2093
mp 14647 15044 2093
mp 3543 14951 15045
intro 15046
mp 14608 14950 15047
intro 15048
mp 14611 14840 15049
intro 15050
mp 14838 14839 15051
intro 15052
intro 15053
mp 14647 2093 2093
intro 15055
intro 15056
mp 14649 2093 15057
intro 15058
dne 15059
mp 14647 15054 15060
intro 15061
intro 14951
intro 15063
mp 14649 2093 15064
intro 15065
dne 15066
mp 14606 15062 15067
intro 15068
mp 14650 2093 2093
intro 15070
intro 15071
mp 14652 2093 15072
intro 15073
dne 15074
mp 14650 15069 15075
intro 15076
intro 14914
intro 15078
mp 14652 2093 15079
intro 15080
dne 15081
mp 14632 15077 15082
intro 15083
mp 14653 15084 2093
mp 14805 2093 15085
intro 15086
gen 15087
mp 14655 2093 15088
intro 15089
dne 15090
mp 14735 2093 15091
intro 15092
gen 15093
mp 14658 14665 15094
intro 15095
dne 15096
intro 15097
mp 959 2093 2093
intro 15099
intro 15100
mp 961 2093 15101
intro 15102
dne 15103
mp 959 15098 15104
intro 15105
mp 650 2093 2093
intro 15107
intro 15108
mp 961 2093 15109
intro 15110
dne 15111
mp 650 15106 15112
intro 15113
mp 962 2093 2093
intro 15115
intro 15116
mp 964 2093 15117
intro 15118
dne 15119
mp 962 15114 15120
intro 15121
mp 964 2093 7037
intro 15123
dne 15124
mp 236 15122 15125
intro 15126
mp 965 15127 2093
mp 14617 2093 15128
intro 15129
gen 15130
mp 967 2093 15131
intro 15132
dne 15133
mp 14535 2093 15134
intro 15135
gen 15136
mp 970 2093 15137
intro 15138
dne 15139
intro 15140
gen 15141
gen 15142
gen 15143
gen 15144
gen 15145
mp 1051 14465 15146
intro 15147
imp 868 3357
all 15149
imp 15150 89
imp 2661 15151
imp 15152 89
imp 15153 89
imp 236 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 280 2794
all 15163
imp 15164 89
imp 275 15165
imp 15166 89
imp 15167 89
imp 236 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15176 3417
imp 15177 89
imp 15178 89
imp 15162 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 280 3484
all 15188
imp 15189 89
imp 14547 15190
imp 15191 89
imp 15192 89
imp 236 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 558 3600
imp 15202 89
imp 15203 89
imp 236 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 3544
imp 15213 89
imp 15214 89
imp 15201 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15212 14648
imp 15224 89
imp 15225 89
imp 14632 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
spec 728 112 2093
mp 14662 15234 14664
imp 563 4048
all 15236
imp 15237 89
imp 3567 15238
imp 15239 89
imp 15240 89
imp 236 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 670 3685
imp 15250 89
imp 15251 89
imp 236 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 4108
imp 15261 89
imp 15262 89
imp 15249 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 1452 4877
imp 15272 89
imp 15273 89
imp 236 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 4262
imp 15283 89
imp 15284 89
imp 4287 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 14817 15238
imp 15294 89
imp 15295 89
imp 236 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
imp 15260 14830
imp 15305 89
imp 15306 89
imp 15304 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
spec 15291 5 2093
spec 15310 1 2093
imp 3346 14869
imp 15315 89
imp 15316 89
imp 14861 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 868 15325
all 15326
imp 15327 89
imp 14854 15328
imp 15329 89
imp 15330 89
imp 14847 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
spec 15199 112 2093
imp 823 6302
imp 15338 89
imp 15339 89
imp 6286 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 761 15348
all 15349
imp 15350 89
imp 14632 15351
imp 15352 89
imp 15353 89
imp 6222 15354
imp 15355 89
spec 15334 17 2093
imp 3346 6343
imp 15358 89
imp 15359 89
imp 6327 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 2554 15368
spec 15369 1 2093
mp 1856 15370 14938
intro 15371
gen 15372
mp 15350 14914 15373
intro 15374
mp 15353 14913 15375
intro 15376
mp 15356 15357 15377
intro 15378
mp 15336 15337 15379
intro 15380
mp 15201 2093 15381
mp 15212 2093 2093
mp 3543 15383 15045
intro 15384
mp 15214 15382 15385
intro 15386
mp 15217 15314 15387
intro 15388
mp 15312 15313 15389
intro 15390
intro 15391
mp 15224 2093 15057
intro 15393
dne 15394
mp 14647 15392 15395
intro 15396
intro 15383
intro 15398
mp 15224 2093 15399
intro 15400
dne 15401
mp 15212 15397 15402
intro 15403
mp 15225 2093 2093
intro 15405
intro 15406
mp 15227 2093 15407
intro 15408
dne 15409
mp 15225 15404 15410
intro 15411
mp 15227 2093 15079
intro 15413
dne 15414
mp 14632 15412 15415
intro 15416
mp 15228 15417 2093
mp 15293 2093 15418
intro 15419
gen 15420
mp 15230 2093 15421
intro 15422
dne 15423
mp 15271 2093 15424
intro 15425
gen 15426
mp 15233 15235 15427
intro 15428
dne 15429
intro 15430
mp 729 2093 2093
intro 15432
intro 15433
mp 731 2093 15434
intro 15435
dne 15436
mp 729 15431 15437
intro 15438
mp 731 2093 15109
intro 15440
dne 15441
mp 650 15439 15442
intro 15443
mp 732 2093 2093
intro 15445
intro 15446
mp 734 2093 15447
intro 15448
dne 15449
mp 732 15444 15450
intro 15451
mp 734 2093 7037
intro 15453
dne 15454
mp 236 15452 15455
intro 15456
mp 735 15457 2093
mp 15223 2093 15458
intro 15459
gen 15460
mp 737 2093 15461
intro 15462
dne 15463
mp 15187 2093 15464
intro 15465
gen 15466
mp 740 2093 15467
intro 15468
dne 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
gen 15475
mp 931 15148 15476
intro 15477
= 5 0
= 17 0
= 431 6247
imp 15481 89
all 15482
imp 15483 89
+ 6252 127
= 112 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15484 15490
imp 15491 89
= 112 1
imp 6260 15493
imp 15492 15494
= 169 6209
imp 15496 89
all 15497
imp 15498 89
+ 6214 17
= 127 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15499 15505
imp 15506 89
= 7 6209
imp 15508 89
all 15509
imp 15510 89
+ 6214 5
= 127 15512
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 15511 15517
imp 15518 89
imp 15519 104
imp 15507 15520
all 15521
= 374 516
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
imp 515 15527
imp 15528 89
imp 15529 104
imp 6175 15530
all 15531
all 15532
all 15533
spec 529 5 2093
spec 15534 1 15535
spec 527 0 15536
spec 15522 17 15537
spec 15495 0 15538
mp 542 15539 2093
mp 236 15540 2093
intro 15541
mp 617 2093 2093
intro 15543
intro 15544
mp 619 2093 15545
intro 15546
dne 15547
mp 617 15542 15548
intro 15549
mp 542 2093 2093
intro 15551
intro 15552
mp 619 2093 15553
intro 15554
dne 15555
mp 542 15550 15556
intro 15557
mp 620 2093 2093
intro 15559
intro 15560
mp 622 2093 15561
intro 15562
dne 15563
mp 620 15558 15564
intro 15565
mp 622 2093 7037
intro 15567
dne 15568
mp 236 15566 15569
intro 15570
mp 623 15571 2093
mp 15480 2093 15572
intro 15573
gen 15574
mp 625 2093 15575
intro 15576
dne 15577
mp 15479 2093 15578
intro 15579
gen 15580
mp 628 2093 15581
intro 15582
dne 15583
intro 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 634 15478 15589
intro 15590
+ 1249 17
= 15592 248
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 247 15597
imp 15598 89
+ 9055 112
= 15600 374
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 6483 15605
imp 15606 89
+ 9055 5
= 15608 374
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 6543 15613
imp 15614 89
imp 15615 8499
imp 15607 15616
+ 9067 17
= 15618 379
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 6424 15623
imp 15624 89
= 7 6420
imp 15626 89
all 15627
imp 15628 89
+ 9067 5
= 15630 379
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
imp 15637 104
imp 15625 15638
all 15639
= 457 259
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 455 15645
imp 15646 89
= 469 259
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
imp 468 15652
imp 15653 89
imp 15654 104
imp 15647 15655
all 15656
all 15657
spec 481 127 2093
spec 15658 483 15659
spec 15640 5 15660
spec 15617 1 15661
imp 6551 15615
+ 9089 5
= 15664 379
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 1296 15669
imp 15670 89
imp 1305 15671
all 15672
= 259 490
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 488 15678
imp 15679 89
= 499 259
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 488 15685
imp 15686 89
imp 15680 15687
all 15688
all 15689
spec 510 127 2093
spec 15690 112 15691
spec 15673 17 15692
spec 15663 5 15693
mp 257 15694 2093
mp 15599 15662 15695
spec 15663 1 15693
mp 523 15697 2093
mp 13686 15696 15698
intro 15699
intro 15700
gen 15701
gen 15702
gen 15703
gen 15704
gen 15705
mp 530 15591 15706
intro 15707
mp 496 2093 13736
intro 15709
dne 15710
mp 488 2093 15711
spec 15594 1 2093
= 13749 1
subst 15714 490 127 8803 13756
mp 500 15713 15715
intro 15716
mp 15596 2093 15717
intro 15718
gen 15719
mp 493 8796 15720
intro 15721
dne 15722
mp 503 15712 15723
intro 15724
intro 15725
gen 15726
gen 15727
gen 15728
gen 15729
mp 511 15708 15730
intro 15731
imp 442 89
all 15733
= 112 17
= 438 13897
= 5768 7835
= 127 112
imp 15737 15738
= 5730 13
= 248 5
imp 15740 15741
all 15742
spec 46 112 2093
spec 15743 17 15744
spec 15739 437 15745
+ 12734 127
= 15747 1
= 374 1
+ 12255 112
+ 12734 112
= 15750 15751
imp 1094 8499
imp 121 15753
spec 214 5 2093
spec 15754 1 15755
= 258 432
imp 15757 89
all 15758
imp 15759 89
= 431 742
imp 15761 89
all 15762
imp 15763 89
+ 1418 112
= 15765 374
+ 12255 127
= 15767 374
imp 15768 204
imp 15766 15769
imp 15764 15770
= 4889 849
imp 15772 89
all 15773
imp 15774 89
+ 743 127
= 15776 379
* 742 1
+ 15778 248
= 15779 379
imp 15780 204
imp 15777 15781
imp 15775 15782
all 15783
= 4312 260
imp 15785 89
all 15786
imp 15787 89
+ 850 248
= 15789 259
* 849 1
+ 15791 17
= 15792 259
imp 15793 204
imp 15790 15794
imp 15788 15795
all 15796
all 15797
= 431 543
imp 15799 89
all 15800
imp 15801 89
+ 261 112
= 15803 276
* 260 1
+ 15805 17
= 15806 276
imp 15807 204
imp 15804 15808
imp 15802 15809
all 15810
all 15811
all 15812
= 438 559
= 441 559
imp 15815 204
imp 15814 15816
imp 436 15817
all 15818
all 15819
all 15820
all 15821
spec 450 248 2093
spec 15822 127 15823
spec 15813 17 15824
spec 15798 112 15825
spec 15784 1 15826
spec 15771 5 15827
mp 15760 15828 2093
mp 442 15829 2093
mp 439 15830 2093
mp 108 15756 15831
= 4889 742
imp 15833 89
all 15834
imp 15835 89
= 15747 374
= 15750 374
imp 15838 1094
imp 15837 15839
imp 15836 15840
= 4312 849
imp 15842 89
all 15843
imp 15844 89
+ 743 248
= 15846 379
+ 15778 127
= 15848 379
imp 15849 204
imp 15847 15850
imp 15845 15851
all 15852
= 6837 260
imp 15854 89
all 15855
imp 15856 89
+ 850 374
= 15858 259
imp 15859 15794
imp 15857 15860
all 15861
all 15862
spec 15813 112 15824
spec 15863 17 15864
spec 15853 5 15865
spec 15841 1 15866
mp 436 15867 2093
mp 439 15868 2093
mp 442 15869 2093
mp 204 15832 15870
subst 8533 5 1 15871 8535
subst 6749 1 5 15872 6751
refl 13897
law 15874
subst 15752 5 1 15873 15875
= 1 15765
refl 441
law 15878
subst 15877 441 248 2093 15879
subst 15749 441 13897 15876 15880
subst 15748 248 13897 15881 2093
mp 15736 15746 15882
mp 15735 2093 15883
intro 15884
gen 15885
mp 15734 2093 15886
intro 15887
dne 15888
mp 37 2093 15889
intro 15890
gen 15891
mp 460 2093 15892
intro 15893
dne 15894
intro 15895
mp 473 2093 2093
intro 15897
intro 15898
mp 475 2093 15899
intro 15900
dne 15901
mp 473 15896 15902
intro 15903
mp 475 2093 13977
intro 15905
dne 15906
mp 468 15904 15907
intro 15908
mp 476 15909 2093
intro 15910
mp 461 2093 2093
intro 15912
intro 15913
mp 463 2093 15914
intro 15915
dne 15916
mp 461 15911 15917
intro 15918
mp 455 2093 2093
intro 15920
intro 15921
mp 463 2093 15922
intro 15923
dne 15924
mp 455 15919 15925
intro 15926
mp 464 15927 2093
intro 15928
intro 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 482 15732 15934
intro 15935
s 15747
+ 15937 1
= 15938 15747
imp 15939 89
all 15940
imp 15941 89
spec 181 438 2093
+ 15765 1
= 15944 15747
imp 15945 89
all 15946
imp 15947 89
= 15938 15765
imp 15949 89
all 15950
imp 15951 89
+ 14618 248
s 15953
+ 15954 1
* 742 17
+ 15956 127
= 15955 15957
imp 15958 89
all 15959
imp 15960 89
+ 15957 1
= 15962 5
imp 15963 89
all 15964
imp 15965 89
= 15955 5
imp 15967 89
all 15968
imp 15969 89
imp 15966 15970
imp 15961 15971
* 849 127
+ 15973 374
s 15974
+ 15975 1
= 15976 17
imp 15977 89
all 15978
imp 15979 89
= 15976 5
imp 15981 89
all 15982
imp 15983 89
imp 108 15984
imp 15980 15985
all 15986
s 438
spec 125 15988 2093
spec 15987 441 15989
spec 15972 438 15990
+ 12734 432
+ 15992 1
= 15993 15765
imp 15994 89
all 15995
imp 15996 89
= 15938 15992
imp 15998 89
all 15999
imp 16000 89
+ 14618 742
= 15955 16002
imp 16003 89
all 16004
imp 16005 89
+ 16002 1
= 16007 5
imp 16008 89
all 16009
imp 16010 89
imp 16011 15970
imp 16006 16012
spec 15987 13933 15989
spec 16013 441 16014
+ 12734 430
+ 16016 1
= 16017 15992
imp 16018 89
all 16019
imp 16020 89
= 15938 16016
imp 16022 89
all 16023
imp 16024 89
+ 14618 432
= 15955 16026
imp 16027 89
all 16028
imp 16029 89
+ 16026 1
= 16031 5
imp 16032 89
all 16033
imp 16034 89
imp 16035 15970
imp 16030 16036
+ 437 241
spec 15987 16038 15989
spec 16037 13933 16039
= 15988 16038
= 15937 1
imp 16042 15970
spec 110 15988 2093
spec 16043 16038 16044
= 1 16016
addS 437 112
law 16047
refl 16038
law 16049
subst 16046 16038 15988 16048 16050
mp 16041 16045 16051
mp 16025 16040 16052
+ 12734 1
= 16054 12734
imp 16055 89
all 16056
imp 16057 89
+ 14618 1
= 16059 14618
imp 16060 89
all 16061
imp 16062 89
= 4889 5
imp 16064 89
all 16065
imp 16066 89
+ 14618 5
= 16031 16068
imp 16069 89
all 16070
imp 16071 89
imp 16067 16072
imp 16063 16073
+ 15973 1
= 16075 15973
imp 16076 89
all 16077
imp 16078 89
+ 15973 17
+ 16080 1
+ 15973 5
= 16081 16082
imp 16083 89
all 16084
imp 16085 89
imp 108 16086
imp 16079 16087
all 16088
* 260 248
+ 16090 1
= 16091 112
imp 16092 89
all 16093
imp 16094 89
+ 16090 17
+ 16096 1
= 16097 135
imp 16098 89
all 16099
imp 16100 89
imp 108 16101
imp 16095 16102
all 16103
all 16104
spec 144 437 2093
spec 16105 437 16106
spec 16089 241 16107
spec 16074 430 16108
spec 92 437 2093
mp 16058 16109 16110
mp 436 16111 2093
mp 16021 16053 16112
mp 16001 16015 16113
+ 1418 1
= 16115 15765
imp 16116 89
all 16117
imp 16118 89
= 15993 1418
imp 16120 89
all 16121
imp 16122 89
= 16007 15956
imp 16124 89
all 16125
imp 16126 89
+ 15956 1
= 16128 5
imp 16129 89
all 16130
imp 16131 89
imp 16132 16011
imp 16127 16133
+ 15973 849
+ 16135 1
= 16136 17
imp 16137 89
all 16138
imp 16139 89
= 16136 5
imp 16141 89
all 16142
imp 16143 89
imp 108 16144
imp 16140 16145
all 16146
spec 125 13933 2093
spec 16147 440 16148
spec 16134 441 16149
* 432 168
+ 16151 1
= 16152 1418
imp 16153 89
all 16154
imp 16155 89
= 15993 16151
imp 16157 89
all 16158
imp 16159 89
* 742 241
= 16007 16161
imp 16162 89
all 16163
imp 16164 89
+ 16161 1
= 16166 5
imp 16167 89
all 16168
imp 16169 89
imp 16170 16011
imp 16165 16171
spec 16147 13929 16148
spec 16172 440 16173
= 13933 13929
= 15992 1
imp 16176 16011
spec 110 13933 2093
spec 16177 13929 16178
= 1 16151
mulS 430 5
law 16181
refl 13929
law 16183
subst 16180 13929 13933 16182 16184
mp 16175 16179 16185
mp 16160 16174 16186
= 4889 432
imp 16188 89
all 16189
imp 16190 89
= 4312 742
imp 16192 89
all 16193
imp 16194 89
= 16166 743
imp 16196 89
all 16197
imp 16198 89
imp 8120 16199
imp 16195 16200
= 6837 849
imp 16202 89
all 16203
imp 16204 89
* 849 17
+ 16206 1
= 16207 850
imp 16208 89
all 16209
imp 16210 89
imp 108 16211
imp 16205 16212
all 16213
= 6753 112
imp 16215 89
all 16216
imp 16217 89
+ 6838 1
= 16219 148
imp 16220 89
all 16221
imp 16222 89
imp 108 16223
imp 16218 16224
all 16225
all 16226
spec 157 430 2093
spec 16227 430 16228
spec 16214 6 16229
spec 16201 1 16230
spec 92 430 2093
mp 16191 16231 16232
mp 186 16233 2093
mp 16156 16187 16234
mp 16123 16150 16235
= 441 441
spec 16117 17 2093
mp 16237 16238 15879
intro 16239
mp 16119 16236 16240
mp 15997 16114 16241
mp 15952 15991 16242
= 441 438
= 15765 1
imp 16245 15966
spec 110 441 2093
spec 16246 438 16247
= 1 15747
refl 438
law 16250
subst 16249 438 248 2093 16251
subst 16245 248 438 16252 2093
mp 16244 16248 16253
mp 15948 16243 16254
mp 15942 15943 16255
intro 16256
imp 204 89
spec 428 1 2093
spec 427 5 16259
mp 16258 16260 2093
mp 186 16257 16261
intro 16262
dne 16263
intro 16264
intro 16265
intro 16266
gen 16267
gen 16268
gen 16269
gen 16270
gen 16271
gen 16272
mp 451 15936 16273
intro 16274
imp 6749 89
spec 209 5 6699
imp 1102 1094
spec 206 5 2093
spec 16278 1 16279
mp 200 16280 2093
mp 204 16277 16281
spec 14247 1 14248
subst 6749 1 5 2093 6751
mp 104 16283 16284
mp 108 2093 16285
intro 16286
mp 16276 16282 16287
intro 16288
gen 16289
gen 16290
mp 429 16275 16291
intro 16292
= 0 229
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
imp 227 16298
imp 16299 89
= 0 250
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 247 16305
imp 16306 89
* 4957 4957
+ 16308 248
s 16309
* 16310 374
s 16311
= 7 16312
imp 16313 89
all 16314
imp 16315 89
* 1 16312
+ 16317 5
= 379 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 16316 16323
imp 16324 89
= 0 312
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 310 16330
imp 16331 89
imp 16332 89
imp 16325 16333
imp 16334 89
imp 16335 89
imp 16307 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 240 16344
all 16345
imp 16346 89
imp 16300 16347
imp 16348 89
imp 16349 89
imp 16300 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
spec 417 0 2093
* 51 0
s 16357
= 216 16358
imp 16359 89
all 16360
imp 16361 89
* 1 16358
+ 16363 0
= 0 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16362 16369
imp 16370 89
* 241 0
s 16372
= 169 16373
imp 16374 89
all 16375
imp 16376 89
* 1 16373
+ 16378 17
= 0 16379
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 16377 16384
imp 16385 89
* 304 0
s 16387
= 303 16388
imp 16389 89
all 16390
imp 16391 89
* 1 16388
+ 16393 18
= 0 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16392 16399
imp 16400 89
imp 16401 89
imp 1680 16402
imp 16403 89
imp 16404 89
imp 16386 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 240 16413
all 16414
imp 16415 89
imp 16371 16416
imp 16417 89
imp 16418 89
imp 16371 16419
imp 16420 89
spec 16353 0 2093
spec 220 16357 2093
mp 16362 2093 16423
* 0 16358
+ 16425 0
= 0 16426
spec 16366 0 2093
= 1 16426
= 16426 1
= 16426 12112
= 16425 1
* 0 51
spec 49 51 2093
= 16425 48
= 16358 193
mul0 51
law 16437
refl 16358
law 16439
subst 16436 16357 0 16438 16440
refl 16425
law 16442
subst 16435 16358 51 16441 16443
subst 16432 16433 0 16434 16444
refl 16426
law 16446
subst 16431 16425 0 16445 16447
subst 16430 2150 0 2338 16448
subst 16429 16426 0 16449 16447
mp 16427 16428 16450
intro 16451
mp 16368 16424 16452
intro 16453
mp 16371 2093 16454
mp 16415 16455 11121
intro 16456
mp 16418 16455 16457
intro 16458
mp 16421 16422 16459
intro 16460
mp 16355 16356 16461
intro 16462
gen 16463
gen 16464
gen 16465
mp 422 16293 16466
intro 16467
* 284 671
s 16469
= 7 16470
imp 16471 89
all 16472
imp 16473 89
* 1 16470
+ 16475 5
= 285 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 16474 16481
imp 16482 89
imp 16483 320
imp 16484 89
imp 16485 89
imp 257 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 868 16494
all 16495
imp 16496 89
imp 864 16497
imp 16498 89
imp 16499 89
imp 236 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 16333
imp 16509 89
imp 16510 89
imp 16307 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 240 16519
all 16520
imp 16521 89
imp 16300 16522
imp 16523 89
imp 16524 89
imp 16300 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
spec 368 0 2093
imp 1573 16402
imp 16532 89
imp 16533 89
imp 16386 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 240 16542
all 16543
imp 16544 89
imp 16371 16545
imp 16546 89
imp 16547 89
imp 16371 16548
imp 16549 89
spec 16528 0 2093
mp 16544 16455 11121
intro 16552
mp 16547 16455 16553
intro 16554
mp 16550 16551 16555
intro 16556
mp 16530 16531 16557
intro 16558
gen 16559
gen 16560
gen 16561
mp 373 16468 16562
intro 16563
imp 97 220
spec 175 0 2093
spec 16565 1 16566
mp 97 16567 11115
gen 16568
mp 221 16564 16569
intro 16570
spec 8129 1 8130
spec 11109 5 16572
spec 8502 1 8503
mp 108 16574 2093
mp 187 16575 2093
mp 186 16573 16576
mp 204 16577 2093
mp 8111 8112 16578
intro 16579
dne 16580
intro 16581
intro 16582
gen 16583
gen 16584
mp 215 16571 16585
intro 16586
mp 192 13645 2093
= 431 112
imp 16589 89
all 16590
imp 16591 89
spec 16590 1 2093
+ 430 5
= 16594 1
= 1 133
refl 135
law 16597
subst 16596 135 17 2093 16598
subst 9304 17 135 16599 9311
= 16594 128
+ 51 7835
+ 112 193
+ 127 6
= 1 16604
= 16604 1
+ 112 216
+ 127 9649
= 16608 1
+ 51 113
+ 51 7633
= 16611 216
spec 5769 1 5770
refl 16610
law 16614
subst 16612 113 7835 16613 16615
+ 127 216
+ 51 128
= 16617 16618
spec 5782 51 5783
spec 16619 1 16620
subst 16609 16610 16602 16616 16621
= 16604 128
refl 16603
law 16624
subst 16623 193 216 12126 16625
subst 16606 16607 16602 16622 16626
subst 16605 16603 16602 16627 16625
+ 10275 1
+ 9630 5
= 16630 1
+ 9630 1
= 16632 16618
spec 11510 112 11511
spec 16633 1 16634
subst 16631 16610 16602 16616 16635
= 16594 13
refl 258
law 16638
subst 16637 241 10275 10501 16639
subst 16595 16629 16602 16636 16640
subst 16595 16602 16603 16628 16641
subst 16601 193 5 12883 16642
subst 16595 135 17 16600 16643
mp 11104 16593 16644
intro 16645
mp 16592 2093 16646
intro 16647
gen 16648
mp 196 16588 16649
intro 16650
dne 16651
mp 11107 2093 16652
intro 16653
= 112 113
= 1 10487
refl 12082
law 16657
subst 16656 12082 17 12499 16658
subst 16655 0 1 13652 16659
subst 15493 25 5 2093 16660
mp 37 2093 16661
intro 16662
dne 16663
mp 11107 2093 16664
intro 16665
mp 192 16654 16666
intro 16667
dne 16668
mp 11107 2093 16669
intro 16670
gen 16671
mp 107 2093 16672
intro 16673
dne 16674
intro 16675
intro 16676
gen 16677
gen 16678
mp 211 16587 16679
intro 16680
imp 186 89
= 8 168
imp 16683 89
all 16684
imp 16685 89
imp 16682 16686
all 16687
imp 206 16688
all 16689
imp 97 89
imp 16691 14014
all 16692
ind 206
mp 97 2093 11115
intro 16695
dne 16696
intro 16697
gen 16698
mp 16693 16694 16699
= 25 241
imp 16701 89
all 16702
imp 16703 89
spec 175 1 2093
spec 174 17 16705
imp 14075 1162
spec 16707 1 2093
= 431 6
imp 16709 89
all 16710
imp 16711 89
imp 1338 16712
spec 175 17 2093
spec 16713 1 16714
mp 121 16715 2093
subst 6630 193 5 12883 16716
mp 11107 2093 16717
intro 16718
mp 1102 16708 16719
mp 1094 16706 16720
subst 14071 193 5 12883 16721
mp 16704 2093 16722
intro 16723
gen 16724
mp 196 16588 16725
intro 16726
dne 16727
mp 16686 2093 16728
intro 16729
spec 97 6 2093
subst 13997 0 1 13652 16731
mp 16686 2093 16732
intro 16733
mp 192 16730 16734
intro 16735
dne 16736
intro 16737
gen 16738
intro 16739
gen 16740
mp 16690 16700 16741
mp 207 16681 16742
intro 16743
= 193 0
imp 16745 89
= 6 193
imp 16747 89
all 16748
imp 16749 89
imp 16746 16750
imp 198 16751
all 16752
= 0 0
imp 16754 89
= 0 193
imp 16756 89
all 16757
imp 16758 89
imp 16755 16759
ind 198
refl 0
law 16762
mp 16754 2093 16763
intro 16764
dne 16765
intro 16766
mp 16760 16761 16767
= 193 193
spec 16748 1 2093
refl 193
law 16771
mp 16769 16770 16772
intro 16773
intro 16774
intro 16775
gen 16776
mp 16753 16768 16777
mp 199 16744 16778
intro 16779
mp 186 16573 2093
spec 110 1 2093
spec 109 5 16782
subst 8533 5 1 2093 8535
mp 6749 16783 16784
mp 204 16781 16785
mp 8111 8112 16786
intro 16787
intro 16788
gen 16789
gen 16790
mp 190 16780 16791
intro 16792
nz 1
law 16794
+ 5 193
= 16796 12080
+ 1 6
= 16798 12112
= 6 0
imp 16799 16800
+ 1 168
= 16802 13
= 168 5
imp 16803 16804
all 16805
spec 46 193 2093
spec 16806 0 16807
spec 16801 5 16808
+ 17 6
= 16810 1
= 1 12082
refl 12080
law 16813
subst 16812 12080 5 12086 16814
subst 12058 5 12080 16815 2093
+ 17 9649
= 16817 1
+ 17 216
= 16819 12068
spec 5755 51 5756
spec 16820 1 16821
subst 16818 10967 12055 12066 16822
= 16810 25
refl 16796
law 16825
subst 16824 193 216 12126 16826
subst 16811 10966 12055 16823 16827
subst 16811 12055 7 12101 16828
subst 16811 7 12080 16816 16829
mp 16797 16809 16830
mp 16745 16795 16831
mp 89 2093 16832
intro 16833
gen 16834
mp 179 2093 16835
intro 16836
dne 16837
intro 16838
gen 16839
mp 182 16793 16840
intro 16841
spec 14356 1 2093
+ 241 5
= 16844 193
= 1 135
refl 25
law 16847
subst 16846 25 5 2093 16848
subst 8533 5 25 16849 8535
= 16844 1
+ 51 42
s 25
= 1 6492
= 6492 1
+ 42 51
+ 4800 51
= 16857 1
+ 1 12059
spec 10968 17 10970
+ 1 12077
+ 5 10483
= 16862 8
refl 16861
law 16864
subst 16863 12077 12059 12494 16865
+ 4800 1
= 16867 5753
spec 22 17 5806
spec 16868 51 16869
subst 16858 16861 16859 16866 16870
subst 16858 16859 16852 16860 16871
s 42
= 1 16857
+ 42 0
s 16875
+ 4800 0
s 16877
= 16878 193
add0 42
law 16880
refl 16876
law 16882
subst 16879 16875 42 16881 16883
addS 42 0
law 16885
subst 16858 16876 16873 16884 16886
refl 16856
law 16888
subst 16874 16856 16873 16887 16889
= 6492 193
spec 7836 1 7837
refl 16853
law 16893
subst 16891 25 42 16892 16894
subst 16855 16873 16856 16890 16895
subst 16855 16856 16852 16872 16896
subst 16854 16853 16852 16897 16894
+ 10275 5
= 16899 1
+ 51 135
= 16901 216
refl 12068
law 16903
subst 16902 25 42 16892 16904
= 16629 16610
spec 11510 17 11511
spec 16906 1 16907
subst 16900 12068 16852 16905 16908
= 16844 13
refl 169
law 16911
subst 16910 168 12059 12509 16912
subst 16851 12067 16852 16909 16913
subst 16851 16852 16853 16898 16914
subst 16845 25 5 16850 16915
mp 170 16843 16916
intro 16917
mp 14358 2093 16918
intro 16919
gen 16920
mp 107 2093 16921
intro 16922
dne 16923
intro 16924
gen 16925
gen 16926
mp 176 16842 16927
intro 16928
spec 130 1 2093
+ 113 5
= 16931 18
= 10198 113
= 7633 112
imp 16933 16934
= 7477 8
= 7476 5
imp 16936 16937
all 16938
spec 40 113 2093
spec 16939 17 16940
spec 16935 5 16941
+ 7633 17
= 16943 1
+ 1 4800
+ 133 5
= 1 16946
= 16946 1
+ 4788 5
= 16949 1
+ 5 7835
spec 32 112 5757
+ 17 7633
= 16953 25
refl 5753
law 16955
subst 16954 113 7835 16613 16956
spec 5791 1 5795
subst 16950 5753 16951 16957 16958
subst 16950 16951 16945 16952 16959
= 16946 13
spec 5769 5 5770
refl 159
law 16963
subst 16961 135 4800 16962 16964
subst 16948 16867 16945 16960 16965
subst 16947 159 16945 16966 16964
+ 7835 5
+ 5 127
+ 16969 17
= 16970 1
+ 1 135
+ 5 133
= 16973 8
refl 16972
law 16975
subst 16974 135 4800 16962 16976
+ 16969 1
= 16978 5776
spec 22 112 5806
spec 16979 5 16980
subst 16971 16972 16945 16977 16981
= 16943 42
refl 16931
law 16984
subst 16983 113 7835 16613 16985
subst 16944 16968 16945 16982 16986
subst 16944 16945 159 16967 16987
subst 16944 159 18 2093 16988
mp 16932 16942 16989
mp 114 16930 16990
intro 16991
mp 132 2093 16992
intro 16993
gen 16994
mp 162 2093 16995
intro 16996
dne 16997
intro 16998
gen 16999
gen 17000
gen 17001
mp 167 16929 17002
intro 17003
* 248 112
+ 17005 1
= 17006 146
imp 17007 89
all 17008
imp 17009 89
* 374 127
+ 17011 1
= 17012 17005
imp 17013 89
all 17014
imp 17015 89
+ 10106 9977
+ 17005 17017
= 17018 146
spec 17014 17017 2093
+ 10131 64
+ 17011 17021
= 17022 10624
= 1 9275
refl 1254
law 17025
subst 17024 1254 127 2093 17026
subst 5739 127 1254 17027 5741
* 9275 5
+ 10131 17029
+ 17011 17030
* 9275 1
= 17031 17032
= 1 7633
refl 113
law 17035
subst 17034 113 17 2093 17036
subst 9304 17 113 17037 9311
= 17031 1
+ 10106 10246
+ 9317 17040
+ 64 17041
* 1254 113
* 9275 7633
= 1 17044
= 17044 1
+ 5 248
* 17047 7835
+ 17 374
* 17049 16969
= 17050 1
+ 64 10106
+ 9317 10246
+ 17052 17053
+ 10130 10131
* 127 374
+ 9336 17056
+ 17055 17057
= 17058 1
+ 10106 17053
+ 64 17060
+ 10131 17057
+ 10130 17062
= 17063 10149
+ 10131 9363
+ 9336 11495
= 17065 17066
spec 12553 9317 12554
spec 17067 10246 17068
refl 17061
law 17070
subst 17064 17060 17041 17069 17071
+ 17055 1
+ 10130 11495
= 17073 17074
spec 10266 10106 10267
spec 17075 17053 17076
subst 17059 17061 17042 17072 17077
* 5 7835
* 248 7835
+ 17079 17080
* 17 16969
* 374 16969
+ 17082 17083
= 17084 1
+ 17052 17080
+ 17055 17083
= 17087 17073
= 17083 1
+ 9646 17005
+ 9950 17011
= 17091 1
+ 9317 17005
+ 9336 17011
= 17094 9363
spec 9957 112 9958
refl 17093
law 17097
subst 17095 17005 10246 17096 17098
+ 1 17011
= 17091 17100
refl 17090
law 17102
subst 17101 9646 9317 9959 17103
subst 17092 17093 17053 17099 17104
* 374 8
+ 9950 9956
= 17106 17107
* 379 8
* 379 5
+ 17110 12697
= 17109 17111
all 17112
spec 74 248 2093
spec 17113 1 17114
spec 17108 112 17115
subst 17089 17090 17053 17105 17116
refl 17086
law 17118
subst 17088 17080 17053 17117 17119
+ 1 17083
= 17084 17121
= 17082 1
+ 59 10106
+ 69 10131
= 17125 12373
refl 17124
law 17127
subst 17126 59 64 11555 17128
spec 9498 1 9499
spec 72 112 17130
subst 17123 17124 17052 17129 17131
refl 17081
law 17133
subst 17122 17079 17052 17132 17134
subst 17085 17086 17054 17120 17135
* 17049 1
+ 70 9956
= 17137 17138
* 135 1
+ 1068 59
= 17140 17141
all 17142
spec 80 5 2093
spec 17143 248 17144
spec 17139 7835 17145
subst 17051 17081 17054 17136 17146
subst 17051 17054 17042 17078 17147
* 17047 113
* 17049 7633
= 17150 17137
refl 17149
law 17152
subst 17151 113 7835 16613 17153
* 1 7633
= 17044 17155
spec 9592 5 9593
refl 17043
law 17158
subst 17156 1254 17047 17157 17159
subst 17046 17149 17048 17154 17160
subst 17046 17048 17042 17148 17161
subst 17045 17043 17042 17162 17159
+ 9317 10106
+ 64 17164
+ 10246 17165
+ 9336 10131
+ 10130 17167
+ 17056 17168
= 17169 1
+ 10246 17164
+ 64 17171
+ 17056 17167
+ 10130 17173
= 17174 10149
= 17173 1
+ 10246 10106
+ 9317 17177
+ 17056 10131
+ 9336 17179
= 17180 9363
+ 17056 1
+ 1 17056
= 17182 17183
spec 15 10246 2093
spec 17184 10106 17185
refl 17178
law 17187
subst 17181 17177 17040 17186 17188
+ 17056 9363
+ 9336 17182
= 17190 17191
* 248 379
+ 17193 8
+ 17193 1
+ 5 17195
= 17194 17196
all 17197
spec 34 10246 2093
spec 17198 9317 17199
spec 17192 10106 17200
subst 17176 17178 17041 17189 17201
refl 17172
law 17203
subst 17175 17171 17041 17202 17204
+ 17056 10149
+ 10130 17182
= 17206 17207
spec 17198 64 17199
spec 17208 17164 17209
subst 17170 17172 17042 17205 17210
* 1254 1
+ 10106 17212
+ 10246 17213
+ 17056 17030
= 17215 17182
= 17030 1
+ 64 9317
+ 10106 17218
+ 10130 9336
+ 10131 17220
= 17221 1
+ 10106 9317
+ 64 17223
+ 10131 9336
+ 10130 17225
= 17226 10149
spec 12374 9317 12375
refl 17224
law 17229
subst 17227 17223 17164 17228 17230
+ 10131 10149
= 17232 17074
spec 12553 64 12554
spec 17233 9317 17234
subst 17222 17224 17165 17231 17235
= 17030 11495
= 17029 1
* 17047 1
* 17049 5
= 17240 1
+ 59 9646
+ 69 9950
= 17243 1
+ 64 9646
+ 10130 9950
= 17246 10149
refl 17245
law 17248
subst 17247 9646 9317 9959 17249
= 17243 9963
refl 17242
law 17252
subst 17251 59 64 11555 17253
subst 17244 17245 17218 17250 17254
spec 17139 1 17145
subst 17241 17242 17218 17255 17256
= 17029 64
refl 17212
law 17259
subst 17258 1254 17047 17157 17260
subst 17238 17239 17218 17257 17261
refl 17213
law 17263
subst 17237 17212 17218 17262 17264
subst 17217 17219 17165 17236 17265
refl 17214
law 17267
subst 17216 17213 17165 17266 17268
+ 1 17030
= 17031 17270
+ 17005 17213
refl 17272
law 17273
subst 17271 17005 10246 17096 17274
subst 17039 17214 17166 17269 17275
subst 17039 17166 17042 17211 17276
subst 17039 17042 17043 17163 17277
subst 17033 113 17 17038 17278
subst 17023 1254 127 17028 17279
mp 17019 17020 17280
intro 17281
mp 17016 2093 17282
intro 17283
gen 17284
mp 116 2093 17285
intro 17286
dne 17287
mp 17010 2093 17288
intro 17289
gen 17290
mp 131 2093 17291
intro 17292
dne 17293
intro 17294
intro 17295
gen 17296
gen 17297
gen 17298
gen 17299
mp 158 17004 17300
intro 17301
+ 4957 1
= 17303 133
imp 17304 89
all 17305
imp 17306 89
+ 374 127
+ 17308 1
= 17309 4957
imp 17310 89
all 17311
imp 17312 89
+ 4957 8
= 17314 133
spec 17311 8 2093
+ 17308 18
= 17317 7835
+ 9275 1
= 17317 17319
= 17317 1
+ 5 4828
+ 1 17322
+ 1254 113
+ 9275 7633
= 1 17325
= 17325 1
+ 17047 7835
+ 17049 16969
= 17329 1
+ 1 4828
+ 5 17331
spec 32 4828 5757
+ 248 7835
+ 5 17334
+ 374 16969
+ 17 17336
= 17337 25
= 17336 1
+ 1 4957
+ 5 17308
= 17341 8
spec 9592 112 9593
refl 17340
law 17344
subst 17342 4957 4828 17343 17345
+ 374 8
+ 5 7540
= 17347 17348
+ 379 8
+ 5 7555
= 17350 17351
all 17352
spec 34 248 2093
spec 17353 1 17354
spec 17349 112 17355
subst 17339 17340 17331 17346 17356
refl 17335
law 17358
subst 17338 17334 17331 17357 17359
+ 17049 1
+ 17 7540
= 17361 17362
spec 5793 248 5794
spec 17363 7835 17364
subst 17330 17335 17332 17360 17365
subst 17330 17332 17323 17333 17366
+ 17047 113
+ 17049 7633
= 17369 17361
refl 17368
law 17371
subst 17370 113 7835 16613 17372
+ 1 7633
= 17325 17374
refl 17324
law 17376
subst 17375 1254 17047 17157 17377
subst 17327 17368 17328 17373 17378
subst 17327 17328 17323 17367 17379
subst 17326 17324 17323 17380 17377
+ 4828 13
+ 4802 5803
= 17383 1
+ 1 17047
+ 112 17385
+ 5 17049
+ 127 17387
= 17388 1
+ 112 17047
+ 1 17390
+ 127 17049
+ 5 17392
= 17393 8
+ 127 25
= 17395 5790
spec 5782 5 5783
spec 17396 248 17397
refl 17391
law 17399
subst 17394 17390 17322 17398 17400
spec 5777 17047 5784
subst 17389 17391 17323 17401 17402
+ 248 13
+ 112 17404
+ 374 5803
+ 127 17406
= 17407 128
= 17406 1
+ 1 1254
+ 5 9275
= 17411 8
refl 17410
law 17413
subst 17412 1254 17047 17157 17414
spec 17349 5 17355
subst 17409 17410 17385 17415 17416
refl 17405
law 17418
subst 17408 17404 17385 17417 17419
+ 4802 1
+ 127 7540
= 17421 17422
+ 1254 1
= 17424 5778
all 17425
spec 23 112 2093
spec 17426 248 17427
spec 17423 13 17428
subst 17384 17405 17386 17420 17429
subst 17384 17386 17323 17403 17430
+ 4828 8
+ 4802 18
= 17433 17421
refl 17432
law 17435
subst 17434 8 13 5819 17436
+ 1 18
= 17317 17438
refl 17314
law 17440
subst 17439 4957 4828 17343 17441
subst 17321 17432 17382 17437 17442
subst 17321 17382 17323 17431 17443
subst 17321 17323 17324 17381 17444
subst 17320 113 17 17038 17445
subst 17318 1254 127 17028 17446
mp 17315 17316 17447
intro 17448
mp 17313 2093 17449
intro 17450
gen 17451
mp 116 2093 17452
intro 17453
dne 17454
mp 17307 2093 17455
intro 17456
gen 17457
mp 131 2093 17458
intro 17459
dne 17460
intro 17461
intro 17462
gen 17463
gen 17464
gen 17465
gen 17466
mp 145 17302 17467
intro 17468
= 5775 17
spec 14270 8 2093
+ 248 18
= 17472 1
= 17472 13
= 1 7476
subst 17475 7633 112 2093 7640
refl 112
law 17477
subst 11298 112 7633 17476 17478
+ 1 16969
+ 7476 5
= 1 17481
= 17481 1
+ 7832 5
= 17484 1
+ 5 5768
spec 32 127 5757
+ 17 1254
= 17488 25
spec 9663 1 9664
refl 5776
law 17491
subst 17489 128 5768 17490 17492
+ 7832 1
+ 17 5779
= 17494 17495
spec 5793 127 5794
spec 17496 1 17497
subst 17485 5776 17486 17493 17498
subst 17485 17486 17480 17487 17499
= 17481 13
spec 9663 5 9664
refl 10198
law 17503
subst 17501 7633 16969 17502 17504
subst 17483 16978 17480 17500 17505
subst 17482 10198 17480 17506 17504
+ 127 13
+ 248 5803
= 17509 1
+ 5 7476
= 17511 8
refl 17374
law 17513
subst 17512 7633 16969 17502 17514
all 17349
spec 34 127 2093
spec 17516 1 17517
spec 5781 5 17518
subst 17510 17374 17480 17515 17519
= 17472 5779
refl 5775
law 17522
subst 17521 8 13 5819 17523
subst 17473 17508 17480 17520 17524
subst 17473 17480 10198 17507 17525
subst 17474 7633 112 17479 17526
subst 17473 113 17 17038 17527
mp 17470 17471 17528
intro 17529
mp 14272 2093 17530
intro 17531
gen 17532
mp 116 2093 17533
intro 17534
dne 17535
mp 8941 2093 17536
intro 17537
gen 17538
mp 116 2093 17539
intro 17540
dne 17541
intro 17542
intro 17543
gen 17544
gen 17545
gen 17546
mp 126 17469 17547
intro 17548
= 12080 1
spec 106 0 2093
= 12082 1
subst 17552 5 1 2093 12086
mp 17550 17551 17553
intro 17554
intro 17555
gen 17556
gen 17557
mp 111 17549 17558
intro 17559
= 12107 193
spec 100 51 2093
= 1 6
subst 17563 193 216 12126 16772
subst 12111 216 193 17564 12109
mp 17561 17562 17565
intro 17566
gen 17567
mp 103 17560 17568
intro 17569
spec 95 1 2093
spec 3 1 2093
mp 3 17571 17572
intro 17573
gen 17574
mp 98 17570 17575
intro 17576
= 12112 1
spec 90 0 2093
mp 17578 17579 12116
intro 17580
gen 17581
mp 93 17577 17582
intro 17583
* 69 193
* 5 193
* 17 17586
= 17585 17587
imp 84 17588
all 17589
* 59 0
* 1 0
* 5 17592
= 17591 17593
ind 84
* 69 0
= 17596 1
* 5 0
* 17 0
= 17599 70
= 1 17598
mul0 1
law 17602
refl 17592
law 17604
subst 17601 17592 0 17603 17605
refl 17598
law 17607
subst 17600 0 17592 17606 17608
= 1 17599
mul0 5
law 17611
subst 17610 17598 0 17612 17608
subst 13646 17598 17593 17609 17613
mul0 59
law 17615
subst 17597 0 17593 17614 17616
mp 17594 17595 17617
* 1147 6
= 17619 1
+ 82 69
* 1147 5
+ 17622 1147
= 17623 1
+ 83 69
+ 12805 1147
= 17626 1
+ 59 5
* 17 17628
+ 69 17
* 112 17630
= 17631 1068
* 17 6
= 1 17633
mulS 5 1
law 17635
refl 17586
law 17637
subst 17634 17586 17628 17636 17638
refl 17629
law 17640
subst 17632 17628 17586 17639 17641
= 1 17631
+ 69 1
* 112 17644
+ 12805 1068
= 17645 17646
spec 10334 59 10335
spec 17647 5 17648
subst 17643 17629 17625 17649 17641
subst 17627 17629 17587 17642 17650
= 17623 11860
refl 17621
law 17653
subst 17652 82 83 2093 17654
subst 17624 17625 17587 17651 17655
mulS 69 1
law 17657
subst 17620 17621 17587 17656 17658
intro 17659
gen 17660
mp 17590 17618 17661
gen 17662
gen 17663
mp 87 17584 17664
intro 17665
* 5738 5
= 17667 1
* 1 18
* 5 5738
= 17670 1
+ 11463 64
+ 10106 10130
= 17673 1
+ 70 64
+ 148 10130
+ 148 1
= 17676 17677
spec 66 1 2093
spec 65 5 17679
refl 17675
law 17681
subst 17678 64 59 17680 17682
+ 1 10130
= 17673 17684
spec 65 17 17679
refl 17672
law 17687
subst 17685 11463 70 17686 17688
subst 17674 17675 77 17683 17689
* 5 113
+ 10106 59
= 17691 17692
spec 73 17 9535
spec 17693 5 17694
subst 17671 17672 77 17690 17695
* 5738 1
* 1 5738
= 17697 17698
spec 66 18 2093
spec 17699 1 17700
subst 17668 17669 77 17696 17701
gen 17702
gen 17703
gen 17704
mp 81 17666 17705
intro 17706
* 17 16796
* 17 193
+ 69 17709
= 17708 17710
imp 72 17711
all 17712
* 5 12112
+ 59 17598
= 17714 17715
ind 72
* 17 12080
= 17718 1
= 69 1
+ 59 0
+ 69 0
= 17722 17644
refl 17721
law 17724
subst 17723 0 17598 17613 17725
= 1 17722
add0 59
law 17728
subst 17727 17721 59 17729 17725
subst 17720 17721 17715 17726 17730
= 17718 70
refl 17714
law 17733
subst 17732 12112 1 12116 17734
subst 17719 59 17715 17731 17735
mp 17716 17717 17736
* 112 16810
= 17738 1
* 17 9
* 112 302
= 17741 1
+ 68 17
* 112 18
+ 17744 112
= 17745 1
+ 71 17
+ 1147 148
+ 17748 112
= 17749 1
+ 70 17
+ 69 17751
+ 148 112
+ 1147 17753
+ 1147 1
= 17754 17755
* 112 6
= 1 17757
mulS 17 1
law 17759
refl 17709
law 17761
subst 17758 17709 17751 17760 17762
refl 17752
law 17764
subst 17756 17751 17709 17763 17765
+ 17748 1
+ 1147 17677
= 17767 17768
+ 10101 5
+ 17770 1
+ 10101 8
= 17771 17772
all 17773
spec 23 69 2093
spec 17774 70 17775
spec 17769 17 17776
subst 17750 17752 17710 17766 17777
= 17745 7835
refl 17743
law 17780
subst 17779 68 71 2093 17781
subst 17746 17747 17710 17778 17782
mulS 17 8
law 17784
subst 17742 17743 17710 17783 17785
= 17738 1068
addS 5 1
law 17788
refl 17708
law 17790
subst 17787 16796 9 17789 17791
subst 17739 17740 17710 17786 17792
intro 17793
gen 17794
mp 17713 17737 17795
gen 17796
gen 17797
mp 75 17707 17798
intro 17799
= 17586 13673
imp 65 17801
all 17802
= 17592 48
ind 65
= 17598 1
* 0 5
= 1 17807
spec 49 1 2093
refl 48
law 17810
subst 17808 48 0 17809 17811
subst 17806 0 48 17812 17603
mp 17804 17805 17813
= 17633 1
= 17630 1
+ 64 5
* 6 17
= 1 17818
spec 62 1 2093
spec 61 5 17820
refl 13673
law 17822
subst 17819 13673 17817 17821 17823
= 17630 42
refl 17628
law 17826
subst 17825 59 64 2093 17827
subst 17816 17817 13673 17824 17828
subst 17815 17628 13673 17829 17636
intro 17830
gen 17831
mp 17803 17814 17832
gen 17833
mp 67 17800 17834
intro 17835
* 6 193
+ 17586 193
= 17837 17838
imp 61 17839
all 17840
+ 17592 0
= 13815 17842
ind 61
= 13819 1
+ 17598 0
= 1 17846
add0 17592
law 17848
refl 17842
law 17850
subst 17847 17842 17592 17849 17851
subst 13646 17592 17842 17852 17606
subst 17845 0 17842 17853 13823
mp 17843 17844 17854
* 168 6
= 17856 1
+ 12338 168
= 17858 1
+ 60 6
+ 69 5
+ 17861 168
= 17862 1
+ 60 5
s 17864
+ 17861 17
s 17866
= 17867 1
+ 17628 1
s 17869
+ 17630 5
s 17871
= 17872 1
+ 17628 193
+ 17630 6
= 17875 16798
refl 17874
law 17877
subst 17876 17628 17586 17639 17878
= 1 17875
addS 17628 1
law 17881
subst 17880 17874 17870 17882 17878
subst 17873 17874 17838 17879 17883
= 17867 193
+ 17861 1
+ 17644 5
= 17886 17887
+ 1237 1
+ 17755 5
= 17889 17890
all 17891
spec 29 59 2093
spec 17892 1 17893
spec 17888 5 17894
refl 17865
law 17896
subst 17885 17864 17869 17895 17897
subst 17868 17870 17838 17884 17898
addS 60 5
law 17900
subst 17863 17865 17838 17899 17901
= 17858 16802
subst 17903 58 60 2093 13948
subst 17859 17860 17838 17902 17904
mulS 6 1
law 17906
subst 17857 13946 17838 17905 17907
intro 17908
gen 17909
mp 17841 17855 17910
gen 17911
mp 63 17836 17912
intro 17913
* 51 193
= 17915 193
imp 56 17916
all 17917
= 16357 0
ind 56
mp 17919 17920 16438
* 51 6
= 17922 1
+ 55 51
+ 222 51
= 17925 1
+ 55 0
s 17927
+ 222 0
s 17929
= 17930 1
s 55
= 223 193
refl 17932
law 17934
subst 17933 55 1 2093 17935
= 17930 193
add0 55
law 17938
refl 17928
law 17940
subst 17937 17927 55 17939 17941
subst 17931 17932 193 17936 17942
addS 55 0
law 17944
subst 17926 17928 193 17943 17945
mulS 51 1
law 17947
subst 17923 17924 193 17946 17948
intro 17949
gen 17950
mp 17918 17921 17951
mp 57 17914 17952
intro 17953
= 9481 1
+ 17592 1
+ 17598 5
= 17957 1
= 17957 13
refl 17956
law 17960
subst 17959 17592 0 17603 17961
subst 17958 2 1 17572 17962
mulS 1 0
law 17964
subst 17955 17956 1 17963 17965
gen 17966
mp 54 17954 17967
intro 17968
* 0 193
= 17970 0
imp 49 17971
all 17972
* 0 0
= 17974 0
ind 49
mul0 0
law 17977
mp 17975 17976 17978
* 0 6
= 17980 1
+ 48 0
+ 17807 0
= 17983 1
add0 48
law 17985
subst 17984 48 0 2093 17986
mulS 0 1
law 17988
subst 17981 17982 0 17987 17989
intro 17990
gen 17991
mp 17973 17979 17992
mp 50 17969 17993
intro 17994
= 113 25
imp 17996 15735
= 128 8
= 127 5
imp 17998 17999
all 18000
spec 40 17 2093
spec 18001 5 18002
spec 17997 1 18003
= 135 1
= 4800 1
spec 14 5 12108
subst 18006 13 8 18007 2093
subst 18005 42 8 18008 16892
mp 36 18004 18009
intro 18010
gen 18011
gen 18012
gen 18013
mp 47 17995 18014
intro 18015
+ 17 193
= 18017 16796
imp 18018 37
imp 38 18019
all 18020
= 12080 12112
imp 18022 104
ind 38
subst 17552 12112 1 12116 2093
subst 8499 12080 1 18025 16815
intro 18026
mp 18023 18024 18027
= 16853 9
inj 25 8
law 18030
+ 112 6
= 18032 1
subst 18033 16796 9 17789 2093
= 1 18032
addS 17 1
law 18036
refl 18017
law 18038
subst 18035 18017 16853 18037 18039
subst 16855 18017 9 18034 18040
mp 18029 18031 18041
mp 36 2093 18042
intro 18043
intro 18044
gen 18045
mp 18021 18028 18046
gen 18047
gen 18048
mp 41 18016 18049
intro 18050
+ 112 18
= 18052 1
+ 5738 5
= 18054 1
+ 5745 1
= 18056 10176
spec 5793 17 5794
spec 18057 1 18058
= 18054 13
spec 7836 5 7837
refl 19
law 18062
subst 18060 18 5803 18061 18063
subst 18055 5804 31 18059 18064
= 1 18054
+ 5738 1
= 18067 10175
spec 10200 5 10201
spec 18068 1 18069
subst 18066 19 20 18070 18063
subst 18053 19 31 18065 18071
gen 18072
gen 18073
gen 18074
mp 35 18051 18075
intro 18076
+ 17 13
+ 135 17
= 1 18079
spec 10200 1 10201
spec 5792 5 18081
refl 26
law 18083
subst 18080 26 18078 18082 18084
= 18052 113
refl 20
law 18087
subst 18086 8 13 5819 18088
subst 18053 18078 26 18085 18089
subst 18055 20 26 18090 18070
gen 18091
gen 18092
gen 18093
mp 30 18077 18094
intro 18095
+ 18 193
+ 17 16796
= 18097 18098
imp 21 18099
all 18100
+ 8 0
+ 5 12112
= 18102 18103
ind 21
+ 18 0
= 18106 1
= 18 25
= 1 12080
refl 12112
law 18110
subst 18109 12112 1 12116 18111
refl 8
law 18113
subst 18108 1 12112 18112 18114
add0 8
law 18116
subst 18107 8 18103 18115 18117
mp 18104 18105 18118
+ 5738 6
= 18120 1
s 19
s 18054
= 18123 1
s 20
s 18052
= 18126 1
+ 17 9
+ 112 302
= 18129 113
= 1 16810
subst 18131 16796 9 17789 16826
refl 18128
law 18133
subst 18130 9 16796 18132 18134
= 1 18129
addS 17 8
law 18137
subst 18136 18128 18125 18138 18134
subst 18127 18128 18098 18135 18139
= 18123 193
refl 18122
law 18142
subst 18141 19 20 2093 18143
subst 18124 18125 18098 18140 18144
addS 18 1
law 18146
subst 18121 18122 18098 18145 18147
intro 18148
gen 18149
mp 18101 18119 18150
gen 18151
gen 18152
mp 24 18096 18153
intro 18154
= 16796 12050
imp 14 18156
all 18157
= 12112 2
ind 14
+ 0 5
= 1 18161
refl 2
law 18163
subst 18162 2 1 17572 18164
subst 17550 1 2 18165 12116
mp 18159 18160 18166
= 302 1
s 13
= 1 12053
spec 11 1 2093
spec 10 5 18171
subst 18170 12050 18169 18172 12128
= 302 193
refl 9
law 18175
subst 18174 8 13 2093 18176
subst 18168 18169 12050 18173 18177
subst 16811 9 12050 18178 17789
intro 18179
gen 18180
mp 18158 18167 18181
gen 18182
mp 16 18155 18183
intro 18184
+ 6 193
s 16796
= 18186 18187
imp 10 18188
all 18189
+ 193 0
= 18191 12113
ind 10
+ 6 0
= 18194 1
subst 16747 1 12112 18112 16772
add0 193
law 18197
subst 18195 193 12113 18196 18198
mp 18192 18193 18199
+ 168 6
= 18201 1
s 7
s 12056
= 18204 1
s 9
s 302
= 18207 193
refl 18206
law 18209
subst 18208 9 16796 18132 18210
= 18204 193
refl 18203
law 18213
subst 18212 7 9 2093 18214
subst 18205 18206 18187 18211 18215
addS 6 1
law 18217
subst 18202 18203 18187 18216 18218
intro 18219
gen 18220
mp 18190 18200 18221
gen 18222
mp 12 18185 18223
intro 18224
+ 0 193
= 18226 193
imp 3 18227
all 18228
= 2150 0
ind 3
mp 18230 18231 2338
+ 0 6
= 18233 1
s 2
s 18161
= 18236 193
refl 18235
law 18238
subst 18237 2 1 2093 18239
addS 0 1
law 18241
subst 18234 18235 193 18240 18242
intro 18243
gen 18244
mp 18229 18232 18245
mp 4 18225 18246"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n2)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) + n16)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n2))) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (((n12 + n7) * (n12 + n7)) + n12)) * n1))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (((n14 + n9) * (n14 + n9)) + n14)) * n1))) + n16)))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (((n2 + n9) * (n2 + n9)) + n2)) * n1))) + n11)))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ (n4 = (n5 + n6)))))))))))) :=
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
