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
= 24 6
imp 66 8
all 67
imp 68 8
+ 13 22
= 12 70
imp 71 8
all 72
imp 73 8
imp 74 8
imp 69 75
imp 76 8
= 43 0
imp 78 8
all 79
imp 80 8
v n8
+ 22 82
* 83 83
+ 84 22
s 85
v n13
* 86 87
s 88
= 43 89
imp 90 8
all 91
imp 92 8
v n14
* 2 89
+ 95 4
= 94 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 93 101
imp 102 8
+ 12 4
s 104
+ 105 2
s 23
* 107 25
s 108
= 106 109
imp 110 8
all 111
imp 112 8
* 2 109
+ 114 104
= 44 115
imp 116 8
all 117
imp 118 8
imp 119 8
imp 113 120
imp 121 8
imp 122 8
imp 103 123
imp 124 8
imp 125 8
imp 65 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 81 134
all 135
imp 136 8
imp 77 137
imp 138 8
imp 139 8
imp 21 140
imp 141 8
imp 142 8
all 143
imp 144 8
imp 145 8
all 146
imp 147 8
imp 148 123
imp 149 8
imp 150 8
imp 65 151
imp 152 8
imp 153 8
all 154
imp 155 8
imp 156 8
all 157
imp 158 8
imp 48 159
all 160
imp 161 8
imp 41 162
imp 163 8
imp 164 8
imp 21 165
imp 166 8
imp 167 8
all 168
imp 169 8
imp 170 8
all 171
imp 172 8
= 2 0
imp 173 174
all 175
all 176
all 177
all 178"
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
s 219
= 345 829
imp 830 89
all 831
imp 832 89
* 1 829
+ 834 112
= 17 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 833 840
imp 841 89
= 7 213
imp 843 89
all 844
imp 845 89
imp 361 435
all 847
imp 848 89
imp 357 849
imp 850 89
imp 851 89
imp 344 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 424
imp 861 89
imp 862 89
imp 309 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 846 871
all 872
imp 873 89
imp 842 874
imp 875 89
imp 876 89
imp 344 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 174
all 886
imp 499 871
all 888
imp 889 89
imp 495 890
imp 891 89
imp 892 89
imp 344 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 174
all 902
imp 887 903
all 904
* 388 609
s 906
= 7 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 5
= 389 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 424
imp 921 89
imp 922 89
imp 309 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 361 931
all 932
imp 933 89
imp 357 934
imp 935 89
imp 936 89
imp 344 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 424
imp 946 89
imp 947 89
imp 309 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 361 956
all 957
imp 958 89
imp 357 959
imp 960 89
imp 961 89
imp 344 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 174
all 971
ind 887
imp 361 871
all 974
imp 975 89
imp 357 976
imp 977 89
imp 978 89
imp 344 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 174
imp 383 547
all 989
imp 990 89
imp 378 991
imp 992 89
imp 993 89
imp 344 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 424
imp 1003 89
imp 1004 89
imp 309 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 361 1013
all 1014
imp 1015 89
imp 357 1016
imp 1017 89
imp 1018 89
imp 344 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 174
all 1028
= 630 398
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 395 1034
imp 1035 89
imp 1036 424
imp 1037 89
imp 1038 89
imp 309 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 383 1047
all 1048
imp 1049 89
imp 378 1050
imp 1051 89
imp 1052 89
imp 344 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 424
imp 1062 89
imp 1063 89
imp 309 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 361 1072
all 1073
imp 1074 89
imp 357 1075
imp 1076 89
imp 1077 89
imp 344 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 174
all 1087
all 1088
hyp
spec 478 17 1090
spec 1089 5 1091
spec 1029 0 1092
spec 988 1 1093
mp 970 1094 1090
intro 1095
gen 1096
mp 972 973 1097
* 388 527
s 1099
= 7 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 5
= 630 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 424
imp 1114 89
imp 1115 89
imp 309 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 361 1124
all 1125
imp 1126 89
imp 357 1127
imp 1128 89
imp 1129 89
imp 344 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 424
imp 1139 89
imp 1140 89
imp 309 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 608 1149
all 1150
imp 1151 89
imp 603 1152
imp 1153 89
imp 1154 89
imp 344 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
* 720 379
s 1164
= 7 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 5
= 516 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 424
imp 1179 89
imp 1180 89
imp 309 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 361 1189
all 1190
imp 1191 89
imp 357 1192
imp 1193 89
imp 1194 89
imp 344 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 762
imp 1204 89
imp 1205 89
imp 1163 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
s 214
* 1214 5
s 1215
= 345 1216
imp 1217 89
all 1218
imp 1219 89
* 1 1216
+ 1221 112
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1220 1227
imp 1228 89
= 7 588
imp 1230 89
all 1231
imp 1232 89
imp 361 547
all 1234
imp 1235 89
imp 357 1236
imp 1237 89
imp 1238 89
imp 344 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 424
imp 1248 89
imp 1249 89
imp 309 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1233 1258
all 1259
imp 1260 89
imp 1229 1261
imp 1262 89
imp 1263 89
imp 344 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
= 212 699
imp 1273 89
all 1274
imp 1275 89
+ 704 127
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 361 657
all 1285
imp 1286 89
imp 357 1287
imp 1288 89
imp 1289 89
imp 344 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 424
imp 1299 89
imp 1300 89
imp 309 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 716 1309
all 1310
imp 1311 89
imp 1284 1312
imp 1313 89
imp 1314 89
imp 344 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
+ 112 379
* 1324 1324
+ 1325 112
s 1326
* 1327 516
s 1328
= 7 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 5
= 609 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 424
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
imp 361 1353
all 1354
imp 1355 89
imp 357 1356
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
imp 1367 762
imp 1368 89
imp 1369 89
imp 1323 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1272 1378
imp 499 1149
all 1380
imp 1381 89
imp 495 1382
imp 1383 89
imp 1384 89
imp 344 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
* 388 637
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
v n18
* 1 1395
+ 1401 5
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1399 1407
imp 1408 89
imp 1409 424
imp 1410 89
imp 1411 89
imp 309 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 361 1420
all 1421
imp 1422 89
imp 357 1423
imp 1424 89
imp 1425 89
imp 344 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 424
imp 1435 89
imp 1436 89
imp 309 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 608 1445
all 1446
imp 1447 89
imp 603 1448
imp 1449 89
imp 1450 89
imp 344 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 720 609
s 1460
= 7 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 5
= 389 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 424
imp 1475 89
imp 1476 89
imp 309 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 361 1485
all 1486
imp 1487 89
imp 357 1488
imp 1489 89
imp 1490 89
imp 344 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 762
imp 1500 89
imp 1501 89
imp 1459 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1393 1510
all 1511
imp 520 657
all 1513
imp 1514 89
imp 515 1515
imp 1516 89
imp 1517 89
imp 344 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 424
imp 1527 89
imp 1528 89
imp 309 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 499 1537
all 1538
imp 1539 89
imp 495 1540
imp 1541 89
imp 1542 89
imp 344 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
* 388 1400
s 1552
= 7 1553
imp 1554 89
all 1555
imp 1556 89
v n19
* 1 1553
+ 1559 5
= 1558 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1557 1565
imp 1566 89
imp 1567 424
imp 1568 89
imp 1569 89
imp 309 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 629 1578
all 1579
imp 1580 89
imp 625 1581
imp 1582 89
imp 1583 89
imp 344 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 424
imp 1593 89
imp 1594 89
imp 309 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 608 1603
all 1604
imp 1605 89
imp 603 1606
imp 1607 89
imp 1608 89
imp 344 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
* 720 389
s 1618
= 7 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 5
= 396 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 424
imp 1633 89
imp 1634 89
imp 309 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 716 1643
all 1644
imp 1645 89
imp 712 1646
imp 1647 89
imp 1648 89
imp 344 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 762
imp 1658 89
imp 1659 89
imp 1617 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1551 1668
all 1669
all 1670
= 1400 529
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 526 1676
imp 1677 89
imp 1678 424
imp 1679 89
imp 1680 89
imp 309 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 520 1689
all 1690
imp 1691 89
imp 515 1692
imp 1693 89
imp 1694 89
imp 344 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 424
imp 1704 89
imp 1705 89
imp 309 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 499 1714
all 1715
imp 1716 89
imp 495 1717
imp 1718 89
imp 1719 89
imp 344 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
v n20
= 1729 639
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 636 1734
imp 1735 89
imp 1736 424
imp 1737 89
imp 1738 89
imp 309 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 629 1747
all 1748
imp 1749 89
imp 625 1750
imp 1751 89
imp 1752 89
imp 344 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 424
imp 1762 89
imp 1763 89
imp 309 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 608 1772
all 1773
imp 1774 89
imp 603 1775
imp 1776 89
imp 1777 89
imp 344 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 527 728
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 726 1791
imp 1792 89
imp 1793 424
imp 1794 89
imp 1795 89
imp 309 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 716 1804
all 1805
imp 1806 89
imp 712 1807
imp 1808 89
imp 1809 89
imp 344 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 762
imp 1819 89
imp 1820 89
imp 1786 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1728 1829
all 1830
all 1831
all 1832
spec 778 112 1090
spec 1833 17 1834
spec 1671 0 1835
spec 1512 5 1836
spec 1379 1 1837
mp 901 1838 1090
= 5 0
= 17 0
= 112 1
= 25 0
= 1 5
imp 1367 174
* 783 609
s 1846
= 7 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 5
= 389 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 424
imp 1861 89
imp 1862 89
imp 309 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 361 1871
all 1872
imp 1873 89
imp 357 1874
imp 1875 89
imp 1876 89
imp 344 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 174
all 1886
= 396 791
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 789 1892
imp 1893 89
imp 1894 424
imp 1895 89
imp 1896 89
imp 309 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 361 1905
all 1906
imp 1907 89
imp 357 1908
imp 1909 89
imp 1910 89
imp 344 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 174
all 1920
all 1921
spec 827 213 1090
spec 1922 127 1923
spec 1887 112 1924
spec 1845 1 1925
mp 1203 1926 1090
refl 1
law 1928
subst 1844 1 0 1927 1929
+ 17 0
= 1931 1
imp 712 1312
imp 1933 89
imp 1934 89
imp 344 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 174
spec 1944 5 1090
mp 1163 1945 1090
add0 5
law 1947
subst 1932 5 0 1946 1948
subst 1843 0 1 1930 1949
subst 1842 8 0 1950 1090
intro 1951
mp 761 1090 1090
intro 1953
intro 1954
mp 1204 1090 1955
intro 1956
dne 1957
mp 761 1952 1958
intro 1959
mp 1203 1090 1090
intro 1961
intro 1962
mp 1204 1090 1963
intro 1964
dne 1965
mp 1203 1960 1966
intro 1967
mp 1205 1090 1090
intro 1969
intro 1970
mp 1207 1090 1971
intro 1972
dne 1973
mp 1205 1968 1974
intro 1975
mp 1163 1090 1090
intro 1977
intro 1978
mp 1207 1090 1979
intro 1980
dne 1981
mp 1163 1976 1982
intro 1983
mp 1208 1984 1090
mp 1841 1090 1985
intro 1986
gen 1987
mp 1210 1090 1988
intro 1989
dne 1990
mp 1840 1090 1991
intro 1992
gen 1993
mp 1213 1839 1994
intro 1995
dne 1996
intro 1997
gen 1998
intro 1999
gen 2000
mp 905 1098 2001
gen 2002
gen 2003
intro 2004
* 51 17
s 2006
= 212 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 127
= 112 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
= 7 2007
imp 2021 89
all 2022
imp 2023 89
+ 2012 5
= 112 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 1842
imp 2020 2033
* 51 112
s 2035
= 160 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 17
= 127 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
= 7 2036
imp 2050 89
all 2051
imp 2052 89
+ 2041 5
= 127 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 104
imp 2049 2062
all 2063
= 587 302
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 300 2069
imp 2070 89
= 587 314
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 313 2076
imp 2077 89
imp 2078 104
imp 2071 2079
all 2080
all 2081
all 2082
spec 327 5 1090
spec 2083 1 2084
spec 325 0 2085
spec 2064 17 2086
spec 2034 0 2087
mp 357 2088 1090
mp 344 2089 1090
intro 2090
mp 811 1090 1090
intro 2092
intro 2093
mp 813 1090 2094
intro 2095
dne 2096
mp 811 2091 2097
intro 2098
mp 357 1090 1090
intro 2100
intro 2101
mp 813 1090 2102
intro 2103
dne 2104
mp 357 2099 2105
intro 2106
mp 814 1090 1090
intro 2108
intro 2109
mp 816 1090 2110
intro 2111
dne 2112
mp 814 2107 2113
intro 2114
mp 344 1090 1090
intro 2116
intro 2117
mp 816 1090 2118
intro 2119
dne 2120
mp 344 2115 2121
intro 2122
mp 817 2123 1090
mp 1841 1090 2124
intro 2125
gen 2126
mp 819 1090 2127
intro 2128
dne 2129
mp 1840 1090 2130
intro 2131
gen 2132
mp 822 1090 2133
intro 2134
dne 2135
intro 2136
gen 2137
gen 2138
gen 2139
gen 2140
mp 828 2005 2141
intro 2142
s 389
* 2144 5
s 2145
= 345 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 112
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
= 7 396
imp 2160 89
all 2161
imp 2162 89
imp 2163 1420
all 2164
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 89
imp 344 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 424
imp 2178 89
imp 2179 89
imp 309 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 716 2188
all 2189
imp 2190 89
imp 1284 2191
imp 2192 89
imp 2193 89
imp 344 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
s 384
* 2203 5
s 2204
= 345 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 112
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
= 7 362
imp 2219 89
all 2220
imp 2221 89
* 1327 609
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 389 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 424
imp 2238 89
imp 2239 89
imp 309 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2222 2248
all 2249
imp 2250 89
imp 2218 2251
imp 2252 89
imp 2253 89
imp 344 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
= 112 8
imp 2263 89
imp 2262 2264
imp 2265 89
imp 2266 89
imp 2202 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 212 2205
imp 2276 89
all 2277
imp 2278 89
+ 2210 127
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
s 396
* 2288 5
s 2289
= 345 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 112
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 7 527
imp 2304 89
all 2305
imp 2306 89
imp 2307 1578
all 2308
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 344 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 424
imp 2322 89
imp 2323 89
imp 309 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2222 2332
all 2333
imp 2334 89
imp 2287 2335
imp 2336 89
imp 2337 89
imp 344 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
+ 112 516
* 2347 2347
+ 2348 112
s 2349
* 2350 389
s 2351
= 7 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 5
= 396 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
imp 2365 424
imp 2366 89
imp 2367 89
imp 309 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 383 2376
all 2377
imp 2378 89
imp 378 2379
imp 2380 89
imp 2381 89
imp 344 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 127 8
imp 2391 89
imp 2390 2392
imp 2393 89
imp 2394 89
imp 2346 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
* 588 112
s 2404
= 160 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 17
= 127 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
s 588
* 2419 112
s 2420
= 407 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 18
= 127 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2390 2435
imp 2436 89
imp 2437 89
imp 2418 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
= 212 211
imp 2446 89
all 2447
imp 2448 89
spec 573 112 1090
spec 92 234 1090
mp 2449 2450 2451
= 212 365
imp 2453 89
all 2454
imp 2455 89
+ 370 127
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
s 527
* 2465 5
s 2466
= 345 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 112
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
= 7 630
imp 2481 89
all 2482
imp 2483 89
* 388 1558
s 2485
= 7 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 5
= 1729 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 424
imp 2500 89
imp 2501 89
imp 309 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2484 2510
all 2511
imp 2512 89
imp 2480 2513
imp 2514 89
imp 2515 89
imp 344 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 424
imp 2525 89
imp 2526 89
imp 309 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 383 2535
all 2536
imp 2537 89
imp 2464 2538
imp 2539 89
imp 2540 89
imp 344 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
+ 112 609
* 2550 2550
+ 2551 112
s 2552
* 2553 396
s 2554
= 7 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 5
= 527 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 424
imp 2569 89
imp 2570 89
imp 309 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 520 2579
all 2580
imp 2581 89
imp 515 2582
imp 2583 89
imp 2584 89
imp 344 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 213 8
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
imp 2549 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
= 212 502
imp 2607 89
all 2608
imp 2609 89
+ 507 127
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
s 630
* 2619 5
s 2620
= 345 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 112
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
= 7 637
imp 2635 89
all 2636
imp 2637 89
* 388 1729
s 2639
= 7 2640
imp 2641 89
all 2642
imp 2643 89
v n21
* 1 2640
+ 2646 5
= 2645 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2644 2652
imp 2653 89
imp 2654 424
imp 2655 89
imp 2656 89
imp 309 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2638 2665
all 2666
imp 2667 89
imp 2634 2668
imp 2669 89
imp 2670 89
imp 344 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 424
imp 2680 89
imp 2681 89
imp 309 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 520 2690
all 2691
imp 2692 89
imp 2618 2693
imp 2694 89
imp 2695 89
imp 344 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
s 516
* 2705 5
s 2706
= 345 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 112
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
= 7 609
imp 2721 89
all 2722
imp 2723 89
+ 112 389
* 2725 2725
+ 2726 112
s 2727
* 2728 527
s 2729
= 7 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 5
= 630 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 424
imp 2744 89
imp 2745 89
imp 309 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2724 2754
all 2755
imp 2756 89
imp 2720 2757
imp 2758 89
imp 2759 89
imp 344 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 587 8
imp 2769 89
imp 2768 2770
imp 2771 89
imp 2772 89
imp 2704 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
+ 214 1
= 2782 365
imp 2783 89
all 2784
imp 2785 89
+ 370 213
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 2538
imp 2795 89
imp 2796 89
imp 344 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 213 25
imp 2806 89
imp 2593 2807
imp 2808 89
imp 2809 89
imp 2805 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
spec 2779 5 1090
spec 2813 1 1090
= 213 337
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 335 2822
imp 2823 89
= 213 705
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 703 2829
imp 2830 89
= 384 302
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 300 2836
imp 2837 89
= 384 416
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 414 2843
imp 2844 89
imp 2845 89
imp 2177 2846
imp 2847 89
imp 2848 89
imp 2838 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 716 2857
all 2858
imp 2859 89
imp 2831 2860
imp 2861 89
imp 2862 89
imp 2824 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
spec 2344 112 1090
= 329 2036
imp 2870 89
all 2871
imp 2872 89
+ 2041 0
= 127 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
* 234 587
s 2882
= 160 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 17
= 604 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
* 408 587
s 2897
= 407 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 18
= 604 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 671 2912
imp 2913 89
imp 2914 89
imp 2896 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 608 2923
all 2924
imp 2925 89
imp 2418 2926
imp 2927 89
imp 2928 89
imp 2881 2929
imp 2930 89
spec 2866 17 1090
mp 2881 1090 1090
mp 2418 1090 1090
= 7 697
imp 2935 89
all 2936
imp 2937 89
= 7 2203
imp 2939 89
all 2940
imp 2941 89
* 234 604
s 2943
= 160 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 17
= 384 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
* 408 604
s 2958
= 407 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 18
= 384 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
imp 2972 89
imp 2177 2973
imp 2974 89
imp 2975 89
imp 2957 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2942 2984
spec 2985 1 1090
+ 604 1
= 2987 697
imp 2988 89
all 2989
imp 2990 89
= 160 384
imp 2992 89
all 2993
imp 2994 89
+ 384 1
= 2996 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 195
imp 2995 3001
= 345 17
imp 3003 89
all 3004
imp 3005 89
= 345 5
imp 3007 89
all 3008
imp 3009 89
imp 108 3010
imp 3006 3011
all 3012
spec 125 176 1090
spec 3013 587 3014
spec 3002 588 3015
mp 608 3016 1090
spec 102 587 1090
mp 2991 3017 3018
mp 2938 2986 3019
intro 3020
gen 3021
mp 2925 2934 3022
intro 3023
mp 2928 2933 3024
intro 3025
mp 2931 2932 3026
intro 3027
mp 2868 2869 3028
intro 3029
mp 2346 1090 3030
mp 2390 1090 1090
= 2782 2421
imp 3033 89
all 3034
imp 3035 89
+ 2426 213
= 127 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
+ 588 1
s 697
* 3046 127
s 3047
= 3045 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 587
= 213 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
= 7 3048
imp 3062 89
all 3063
imp 3064 89
+ 3053 5
= 213 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
= 213 1
imp 3073 3074
imp 3061 3075
s 2203
* 3077 213
s 3078
= 160 3079
imp 3080 89
all 3081
imp 3082 89
* 1 3079
+ 3084 17
= 587 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
= 7 3079
imp 3093 89
all 3094
imp 3095 89
+ 3084 5
= 587 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 3104 104
imp 3092 3105
all 3106
= 7 2883
imp 3108 89
all 3109
imp 3110 89
+ 2888 5
= 604 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 104
imp 2896 3120
all 3121
all 3122
= 384 314
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 313 3128
imp 3129 89
imp 3130 104
imp 2838 3131
all 3132
all 3133
all 3134
spec 327 112 1090
spec 3135 17 3136
spec 3123 214 3137
spec 3107 127 3138
spec 3076 8 3139
mp 3044 3140 1090
mp 2434 3141 1090
mp 2391 3032 3142
intro 3143
mp 2394 3031 3144
intro 3145
mp 2397 2817 3146
intro 3147
mp 2815 2816 3148
intro 3149
intro 3150
mp 2434 1090 1090
intro 3152
intro 3153
mp 2436 1090 3154
intro 3155
dne 3156
mp 2434 3151 3157
intro 3158
intro 3032
intro 3160
mp 2436 1090 3161
intro 3162
dne 3163
mp 2390 3159 3164
intro 3165
mp 2437 1090 1090
intro 3167
intro 3168
mp 2439 1090 3169
intro 3170
dne 3171
mp 2437 3166 3172
intro 3173
intro 2934
intro 3175
mp 2439 1090 3176
intro 3177
dne 3178
mp 2418 3174 3179
intro 3180
mp 2440 3181 1090
mp 2781 1090 3182
intro 3183
gen 3184
mp 2442 1090 3185
intro 3186
dne 3187
mp 2606 1090 3188
intro 3189
gen 3190
mp 2445 2452 3191
intro 3192
dne 3193
intro 3194
mp 574 1090 1090
intro 3196
intro 3197
mp 576 1090 3198
intro 3199
dne 3200
mp 574 3195 3201
intro 3202
mp 495 1090 1090
intro 3204
intro 3205
mp 576 1090 3206
intro 3207
dne 3208
mp 495 3203 3209
intro 3210
mp 577 1090 1090
intro 3212
intro 3213
mp 579 1090 3214
intro 3215
dne 3216
mp 577 3211 3217
intro 3218
mp 579 1090 2118
intro 3220
dne 3221
mp 344 3219 3222
intro 3223
mp 580 3224 1090
mp 2403 1090 3225
intro 3226
gen 3227
mp 582 1090 3228
intro 3229
dne 3230
mp 2275 1090 3231
intro 3232
gen 3233
mp 585 1090 3234
intro 3235
dne 3236
intro 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
mp 779 2143 3243
intro 3244
mp 462 1090 1090
intro 3246
intro 3247
mp 464 1090 3248
intro 3249
dne 3250
mp 462 2091 3251
intro 3252
mp 464 1090 2102
intro 3254
dne 3255
mp 357 3253 3256
intro 3257
mp 465 1090 1090
intro 3259
intro 3260
mp 467 1090 3261
intro 3262
dne 3263
mp 465 3258 3264
intro 3265
mp 467 1090 2118
intro 3267
dne 3268
mp 344 3266 3269
intro 3270
mp 468 3271 1090
mp 1841 1090 3272
intro 3273
gen 3274
mp 470 1090 3275
intro 3276
dne 3277
mp 1840 1090 3278
intro 3279
gen 3280
mp 473 1090 3281
intro 3282
dne 3283
intro 3284
gen 3285
gen 3286
gen 3287
gen 3288
mp 479 3245 3289
intro 3290
* 296 1
+ 3292 5
= 3293 213
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 313 3298
imp 3299 89
+ 3292 17
= 3301 213
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 300 3306
imp 3307 89
* 211 213
s 3309
= 345 3310
imp 3311 89
all 3312
imp 3313 89
* 3310 1
+ 3315 112
= 3316 587
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
= 7 3310
imp 3324 89
all 3325
imp 3326 89
+ 3315 5
= 3328 587
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
= 17 1
imp 3335 3336
imp 3323 3337
* 214 587
s 3339
= 160 3340
imp 3341 89
all 3342
imp 3343 89
* 3340 1
+ 3345 17
= 3346 604
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
= 7 3340
imp 3354 89
all 3355
imp 3356 89
+ 3345 5
= 3358 604
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
imp 3365 104
imp 3353 3366
all 3367
= 240 384
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 238 3373
imp 3374 89
= 252 384
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 251 3380
imp 3381 89
imp 3382 104
imp 3375 3383
all 3384
all 3385
spec 264 127 1090
spec 3386 266 3387
spec 3368 5 3388
spec 3338 1 3389
* 1 3310
+ 3391 5
= 587 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3327 3397
imp 3398 89
imp 3399 3335
* 159 587
s 3401
= 7 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 5
= 604 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
* 3402 1
+ 3416 5
= 3417 604
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3406 3422
imp 3423 89
imp 3415 3424
all 3425
= 384 273
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 271 3431
imp 3432 89
= 282 384
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 271 3438
imp 3439 89
imp 3433 3440
all 3441
all 3442
spec 293 127 1090
spec 3443 112 3444
spec 3426 17 3445
spec 3400 5 3446
mp 309 3447 1090
mp 3308 3390 3448
spec 3400 1 3446
mp 321 3450 1090
mp 3300 3449 3451
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
gen 3457
gen 3458
mp 328 3291 3459
intro 3460
mp 271 1090 1090
intro 3462
intro 3463
mp 279 1090 3464
intro 3465
dne 3466
mp 271 1090 3467
mp 277 1090 1090
intro 3469
intro 3470
mp 279 1090 3471
intro 3472
dne 3473
spec 3303 1 1090
* 296 5
+ 3476 17
= 3477 1
= 1 213
refl 127
law 3480
subst 3479 127 273 1090 3481
= 3477 42
= 3292 301
spec 66 267 1090
spec 3484 1 3485
refl 282
law 3487
subst 3483 281 272 3486 3488
subst 3478 273 127 3482 3489
mp 283 3475 3490
intro 3491
mp 3305 1090 3492
intro 3493
gen 3494
mp 276 3474 3495
intro 3496
dne 3497
mp 286 3468 3498
intro 3499
intro 3500
gen 3501
gen 3502
gen 3503
gen 3504
mp 294 3461 3505
intro 3506
imp 224 89
all 3508
= 112 17
+ 219 17
= 220 3511
+ 1 127
+ 1 112
= 3513 3514
= 127 112
imp 3515 3516
+ 1 213
= 3518 13
= 213 5
imp 3519 3520
all 3521
spec 46 112 1090
spec 3522 17 3523
spec 3517 219 3524
* 214 17
+ 3526 127
= 3527 1
= 587 1
* 214 1
+ 3530 112
+ 3526 112
= 3531 3532
= 1 17
= 8 112
imp 3535 89
all 3536
imp 3537 89
imp 3538 3336
imp 121 3539
spec 202 5 1090
spec 3540 1 3541
= 345 214
imp 3543 89
all 3544
imp 3545 89
= 212 588
imp 3547 89
all 3548
imp 3549 89
* 214 5
+ 3551 112
= 3552 587
+ 3530 127
= 3554 587
imp 3555 187
imp 3553 3556
imp 3550 3557
= 2782 697
imp 3559 89
all 3560
imp 3561 89
+ 589 127
= 3563 604
* 588 1
+ 3565 213
= 3566 604
imp 3567 187
imp 3564 3568
imp 3562 3569
all 3570
= 3045 2203
imp 3572 89
all 3573
imp 3574 89
+ 698 213
= 3576 384
* 697 1
+ 3578 17
= 3579 384
imp 3580 187
imp 3577 3581
imp 3575 3582
all 3583
all 3584
= 212 363
imp 3586 89
all 3587
imp 3588 89
+ 2204 112
= 3590 362
* 2203 1
+ 3592 17
= 3593 362
imp 3594 187
imp 3591 3595
imp 3589 3596
all 3597
all 3598
all 3599
= 220 379
= 223 379
imp 3602 187
imp 3601 3603
imp 218 3604
all 3605
all 3606
all 3607
all 3608
spec 232 213 1090
spec 3609 127 3610
spec 3600 17 3611
spec 3585 112 3612
spec 3571 1 3613
spec 3558 5 3614
mp 3546 3615 1090
mp 224 3616 1090
mp 221 3617 1090
mp 108 3542 3618
= 2782 588
imp 3620 89
all 3621
imp 3622 89
= 3527 587
= 3531 587
imp 3625 3538
imp 3624 3626
imp 3623 3627
= 3045 697
imp 3629 89
all 3630
imp 3631 89
+ 589 213
= 3633 604
+ 3565 127
= 3635 604
imp 3636 187
imp 3634 3637
imp 3632 3638
all 3639
+ 697 1
= 3641 2203
imp 3642 89
all 3643
imp 3644 89
+ 698 587
= 3646 384
imp 3647 3581
imp 3645 3648
all 3649
all 3650
spec 3600 112 3611
spec 3651 17 3652
spec 3640 5 3653
spec 3628 1 3654
mp 218 3655 1090
mp 221 3656 1090
mp 224 3657 1090
mp 187 3619 3658
refl 5
law 3660
subst 3534 5 1 3659 3661
subst 1844 1 5 3662 1929
refl 3511
law 3664
subst 3533 5 1 3663 3665
= 1 3552
refl 223
law 3668
subst 3667 223 213 1090 3669
subst 3529 223 3511 3666 3670
subst 3528 213 3511 3671 1090
mp 3512 3525 3672
mp 3510 1090 3673
intro 3674
gen 3675
mp 3509 1090 3676
intro 3677
dne 3678
mp 37 1090 3679
intro 3680
gen 3681
mp 243 1090 3682
intro 3683
dne 3684
intro 3685
mp 256 1090 1090
intro 3687
intro 3688
mp 258 1090 3689
intro 3690
dne 3691
mp 256 3686 3692
intro 3693
mp 251 1090 1090
intro 3695
intro 3696
mp 258 1090 3697
intro 3698
dne 3699
mp 251 3694 3700
intro 3701
mp 259 3702 1090
intro 3703
mp 244 1090 1090
intro 3705
intro 3706
mp 246 1090 3707
intro 3708
dne 3709
mp 244 3704 3710
intro 3711
mp 238 1090 1090
intro 3713
intro 3714
mp 246 1090 3715
intro 3716
dne 3717
mp 238 3712 3718
intro 3719
mp 247 3720 1090
intro 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
mp 265 3507 3727
intro 3728
s 3527
+ 3730 1
= 3731 3527
imp 3732 89
all 3733
imp 3734 89
spec 172 220 1090
+ 3552 1
= 3737 3527
imp 3738 89
all 3739
imp 3740 89
= 3731 3552
imp 3742 89
all 3743
imp 3744 89
+ 2404 213
s 3746
+ 3747 1
* 588 17
+ 3749 127
= 3748 3750
imp 3751 89
all 3752
imp 3753 89
+ 3750 1
= 3755 5
imp 3756 89
all 3757
imp 3758 89
= 3748 5
imp 3760 89
all 3761
imp 3762 89
imp 3759 3763
imp 3754 3764
* 697 127
+ 3766 587
s 3767
+ 3768 1
= 3769 17
imp 3770 89
all 3771
imp 3772 89
= 3769 5
imp 3774 89
all 3775
imp 3776 89
imp 108 3777
imp 3773 3778
all 3779
s 220
spec 125 3781 1090
spec 3780 223 3782
spec 3765 220 3783
+ 3526 214
+ 3785 1
= 3786 3552
imp 3787 89
all 3788
imp 3789 89
= 3731 3785
imp 3791 89
all 3792
imp 3793 89
+ 2404 588
= 3748 3795
imp 3796 89
all 3797
imp 3798 89
+ 3795 1
= 3800 5
imp 3801 89
all 3802
imp 3803 89
imp 3804 3763
imp 3799 3805
+ 219 211
spec 3780 3807 3782
spec 3806 223 3808
+ 3526 211
+ 3810 1
= 3811 3785
imp 3812 89
all 3813
imp 3814 89
= 3731 3810
imp 3816 89
all 3817
imp 3818 89
+ 2404 214
= 3748 3820
imp 3821 89
all 3822
imp 3823 89
+ 3820 1
= 3825 5
imp 3826 89
all 3827
imp 3828 89
imp 3829 3763
imp 3824 3830
+ 219 234
spec 3780 3832 3782
spec 3831 3807 3833
= 3781 3832
= 3730 1
imp 3836 3763
spec 110 3781 1090
spec 3837 3832 3838
= 1 3810
addS 219 112
law 3841
refl 3832
law 3843
subst 3840 3832 3781 3842 3844
mp 3835 3839 3845
mp 3819 3834 3846
+ 3526 1
= 3848 3526
imp 3849 89
all 3850
imp 3851 89
+ 2404 1
= 3853 2404
imp 3854 89
all 3855
imp 3856 89
= 2782 5
imp 3858 89
all 3859
imp 3860 89
+ 2404 5
= 3825 3862
imp 3863 89
all 3864
imp 3865 89
imp 3861 3866
imp 3857 3867
+ 3766 1
= 3869 3766
imp 3870 89
all 3871
imp 3872 89
+ 3766 17
+ 3874 1
+ 3766 5
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
imp 108 3880
imp 3873 3881
all 3882
* 2203 213
+ 3884 1
= 3885 112
imp 3886 89
all 3887
imp 3888 89
+ 3884 17
+ 3890 1
= 3891 135
imp 3892 89
all 3893
imp 3894 89
imp 108 3895
imp 3889 3896
all 3897
all 3898
spec 144 219 1090
spec 3899 219 3900
spec 3883 234 3901
spec 3868 211 3902
spec 92 219 1090
mp 3852 3903 3904
mp 218 3905 1090
mp 3815 3847 3906
mp 3794 3809 3907
+ 3551 1
= 3909 3552
imp 3910 89
all 3911
imp 3912 89
= 3786 3551
imp 3914 89
all 3915
imp 3916 89
= 3800 3749
imp 3918 89
all 3919
imp 3920 89
+ 3749 1
= 3922 5
imp 3923 89
all 3924
imp 3925 89
imp 3926 3804
imp 3921 3927
+ 3766 697
+ 3929 1
= 3930 17
imp 3931 89
all 3932
imp 3933 89
= 3930 5
imp 3935 89
all 3936
imp 3937 89
imp 108 3938
imp 3934 3939
all 3940
spec 125 3807 1090
spec 3941 222 3942
spec 3928 223 3943
* 214 159
+ 3945 1
= 3946 3551
imp 3947 89
all 3948
imp 3949 89
= 3786 3945
imp 3951 89
all 3952
imp 3953 89
* 588 234
= 3800 3955
imp 3956 89
all 3957
imp 3958 89
+ 3955 1
= 3960 5
imp 3961 89
all 3962
imp 3963 89
imp 3964 3804
imp 3959 3965
* 211 6
spec 3941 3967 3942
spec 3966 222 3968
= 3807 3967
= 3785 1
imp 3971 3804
spec 110 3807 1090
spec 3972 3967 3973
= 1 3945
mulS 211 5
law 3976
refl 3967
law 3978
subst 3975 3967 3807 3977 3979
mp 3970 3974 3980
mp 3954 3969 3981
= 2782 214
imp 3983 89
all 3984
imp 3985 89
= 3045 588
imp 3987 89
all 3988
imp 3989 89
= 3960 589
imp 3991 89
all 3992
imp 3993 89
imp 3010 3994
imp 3990 3995
= 3641 697
imp 3997 89
all 3998
imp 3999 89
* 697 17
+ 4001 1
= 4002 698
imp 4003 89
all 4004
imp 4005 89
imp 108 4006
imp 4000 4007
all 4008
+ 2203 1
= 4010 112
imp 4011 89
all 4012
imp 4013 89
* 2203 17
+ 4015 1
= 4016 148
imp 4017 89
all 4018
imp 4019 89
imp 108 4020
imp 4014 4021
all 4022
all 4023
spec 157 211 1090
spec 4024 211 4025
spec 4009 6 4026
spec 3996 1 4027
spec 92 211 1090
mp 3986 4028 4029
mp 195 4030 1090
mp 3950 3982 4031
mp 3917 3944 4032
= 223 223
spec 3911 17 1090
mp 4034 4035 3669
intro 4036
mp 3913 4033 4037
mp 3790 3908 4038
mp 3745 3784 4039
= 223 220
= 3552 1
imp 4042 3759
spec 110 223 1090
spec 4043 220 4044
= 1 3527
refl 220
law 4047
subst 4046 220 213 1090 4048
subst 4042 213 220 4049 1090
mp 4041 4045 4050
mp 3741 4040 4051
mp 3735 3736 4052
intro 4053
imp 187 89
spec 209 1 1090
spec 208 5 4056
mp 4055 4057 1090
mp 195 4054 4058
intro 4059
dne 4060
intro 4061
intro 4062
intro 4063
gen 4064
gen 4065
gen 4066
gen 4067
gen 4068
gen 4069
mp 233 3729 4070
intro 4071
imp 1844 89
spec 198 1 1090
spec 197 5 4074
imp 121 89
imp 4076 3538
spec 189 5 1090
spec 4077 1 4078
mp 183 4079 1090
mp 187 4075 4080
imp 3336 121
spec 110 5 1090
spec 4082 1 4083
subst 1844 1 5 1090 1929
mp 104 4084 4085
mp 108 1090 4086
intro 4087
mp 4073 4081 4088
intro 4089
gen 4090
gen 4091
mp 210 4072 4092
intro 4093
= 160 17
imp 4095 89
all 4096
imp 4097 89
spec 172 5 1090
= 212 17
imp 4100 89
all 4101
imp 4102 89
= 212 5
imp 4104 89
all 4105
imp 4106 89
imp 108 4107
imp 4103 4108
all 4109
spec 125 6 1090
spec 4110 1 4111
spec 3012 5 4112
imp 3336 89
imp 4114 3010
imp 121 4115
spec 198 5 1090
spec 4116 1 4117
mp 108 4118 1090
mp 191 4119 1090
mp 195 4113 4120
mp 187 4121 1090
mp 4098 4099 4122
intro 4123
dne 4124
intro 4125
intro 4126
gen 4127
gen 4128
mp 203 4094 4129
intro 4130
spec 181 1 1090
mp 175 4132 1090
= 212 112
imp 4134 89
all 4135
imp 4136 89
spec 4135 1 1090
+ 211 5
= 4139 1
= 1 112
= 1 133
refl 135
law 4143
subst 4142 135 17 1090 4144
refl 17
law 4146
subst 4141 17 135 4145 4147
= 4139 128
subst 3534 5 176 1090 3661
+ 51 3514
+ 112 176
+ 127 6
= 1 4153
= 4153 1
+ 112 329
+ 51 5
+ 127 4157
= 4158 1
+ 51 113
+ 127 5
+ 51 4161
= 4162 329
= 128 3513
spec 15 112 1090
spec 4164 1 4165
refl 4160
law 4167
subst 4163 113 3514 4166 4168
+ 127 329
+ 51 128
= 4170 4171
+ 213 8
+ 213 1
+ 5 4174
= 4173 4175
all 4176
spec 34 112 1090
spec 4177 51 4178
spec 4172 1 4179
subst 4159 4160 4151 4169 4180
= 4153 128
= 6 1
+ 1 51
spec 15 1 1090
spec 14 51 4185
+ 5 51
= 1 4187
= 4187 1
+ 1 0
s 4190
+ 5 0
s 4192
= 4193 176
add0 1
law 4195
refl 4191
law 4197
subst 4194 4190 1 4196 4198
addS 1 0
law 4200
subst 4189 4191 176 4199 4201
refl 4184
law 4203
subst 4188 4184 176 4202 4204
subst 4183 4184 329 4186 4205
refl 4152
law 4207
subst 4182 176 329 4206 4208
subst 4155 4156 4151 4181 4209
subst 4154 4152 4151 4210 4208
+ 51 112
+ 4212 1
+ 51 127
+ 4214 5
= 4215 1
+ 4214 1
= 4217 4171
+ 4157 1
+ 51 8
= 4219 4220
all 4221
spec 23 51 1090
spec 4222 112 4223
spec 4218 1 4224
subst 4216 4160 4151 4169 4225
= 4139 13
= 211 1
+ 112 51
spec 4164 51 4165
+ 127 51
= 1 4231
= 4231 1
+ 112 0
s 4234
+ 127 0
s 4236
= 4237 176
add0 112
law 4239
refl 4235
law 4241
subst 4238 4234 112 4240 4242
addS 112 0
law 4244
subst 4233 4235 234 4243 4245
refl 4229
law 4247
subst 4232 4229 234 4246 4248
subst 4228 4229 4212 4230 4249
refl 345
law 4251
subst 4227 234 4212 4250 4252
subst 4140 4213 4151 4226 4253
subst 4140 4151 4152 4211 4254
subst 4149 176 5 4150 4255
subst 4140 135 17 4148 4256
mp 3003 4138 4257
intro 4258
mp 4137 1090 4259
intro 4260
gen 4261
mp 179 4133 4262
intro 4263
dne 4264
mp 3006 1090 4265
intro 4266
= 112 113
subst 1844 1 0 1090 1929
= 1 4234
add0 17
law 4271
refl 1931
law 4273
subst 4270 1931 17 4272 4274
subst 4268 0 1 4269 4275
subst 1842 25 5 1090 4276
mp 37 1090 4277
intro 4278
dne 4279
mp 3006 1090 4280
intro 4281
mp 175 4267 4282
intro 4283
dne 4284
mp 3006 1090 4285
intro 4286
gen 4287
mp 107 1090 4288
intro 4289
dne 4290
intro 4291
intro 4292
gen 4293
gen 4294
mp 199 4131 4295
intro 4296
imp 195 89
= 8 159
imp 4299 89
all 4300
imp 4301 89
imp 4298 4302
all 4303
imp 189 4304
all 4305
imp 97 89
= 8 0
imp 4308 89
all 4309
imp 4310 89
imp 4307 4311
all 4312
ind 189
spec 97 1 1090
mp 97 1090 4315
intro 4316
dne 4317
intro 4318
gen 4319
mp 4313 4314 4320
= 25 234
imp 4322 89
all 4323
imp 4324 89
= 8 211
imp 4326 89
all 4327
imp 4328 89
spec 166 1 1090
spec 165 17 4330
= 128 5
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
= 8 127
imp 4337 89
all 4338
imp 4339 89
imp 4336 4340
spec 4341 1 1090
= 212 6
imp 4343 89
all 4344
imp 4345 89
imp 4335 4346
spec 166 17 1090
spec 4347 1 4348
mp 121 4349 1090
subst 4107 176 5 4150 4350
mp 3006 1090 4351
intro 4352
mp 4076 4342 4353
mp 3538 4331 4354
subst 4329 176 5 4150 4355
mp 4325 1090 4356
intro 4357
gen 4358
mp 179 4133 4359
intro 4360
dne 4361
mp 4302 1090 4362
intro 4363
= 8 234
imp 4365 89
all 4366
imp 4367 89
spec 97 6 1090
subst 4368 0 1 4269 4369
mp 4302 1090 4370
intro 4371
mp 175 4364 4372
intro 4373
dne 4374
intro 4375
gen 4376
intro 4377
gen 4378
mp 4306 4321 4379
mp 190 4297 4380
intro 4381
= 176 0
imp 4383 89
= 6 176
imp 4385 89
all 4386
imp 4387 89
imp 4384 4388
imp 181 4389
all 4390
= 0 0
imp 4392 89
= 0 176
imp 4394 89
all 4395
imp 4396 89
imp 4393 4397
ind 181
refl 0
law 4400
mp 4392 1090 4401
intro 4402
dne 4403
intro 4404
mp 4398 4399 4405
= 176 176
spec 4386 1 1090
refl 176
law 4409
mp 4407 4408 4410
intro 4411
intro 4412
intro 4413
gen 4414
mp 4391 4406 4415
mp 182 4382 4416
intro 4417
nz 1
law 4419
+ 5 176
= 4421 4192
+ 1 6
= 4423 4190
= 6 0
imp 4424 4425
+ 1 159
= 4427 13
= 159 5
imp 4428 4429
all 4430
spec 46 176 1090
spec 4431 0 4432
spec 4426 5 4433
+ 17 6
= 4435 1
+ 159 5
= 4437 1
= 1 1931
refl 4192
law 4440
subst 4439 4192 5 1948 4441
subst 4438 5 4192 4442 1090
+ 51 13
= 1 4437
+ 51 17
+ 4446 5
= 4447 1
+ 51 18
= 4449 329
= 25 42
spec 15 5 1090
spec 4451 1 4452
refl 4220
law 4454
subst 4450 8 13 4453 4455
+ 4446 1
+ 51 25
= 4457 4458
spec 4222 5 4223
spec 4459 1 4460
subst 4448 4220 4444 4456 4461
= 4437 13
= 159 1
spec 4451 51 4452
+ 17 51
= 1 4466
= 4466 1
s 1931
= 4469 176
refl 4193
law 4471
subst 4470 4192 5 1948 4472
addS 5 0
law 4474
subst 4468 4193 6 4473 4475
refl 4187
law 4477
subst 4467 4187 6 4476 4478
subst 4464 4187 4157 4465 4479
refl 7
law 4481
subst 4463 6 4157 4480 4482
subst 4438 4219 4444 4462 4483
subst 4445 7 4444 4484 4482
+ 5 329
+ 17 4157
= 4487 1
+ 17 329
= 4489 4458
+ 112 8
+ 5 113
= 4491 4492
all 4493
spec 34 5 1090
spec 4494 51 4495
spec 4490 1 4496
subst 4488 4220 4444 4456 4497
= 4435 25
refl 4421
law 4500
subst 4499 176 329 4206 4501
subst 4436 4486 4444 4498 4502
subst 4436 4444 7 4485 4503
subst 4436 7 4192 4443 4504
mp 4422 4434 4505
mp 4383 4420 4506
mp 89 1090 4507
intro 4508
gen 4509
mp 170 1090 4510
intro 4511
dne 4512
intro 4513
gen 4514
mp 173 4418 4515
intro 4516
= 345 159
imp 4518 89
all 4519
imp 4520 89
spec 4519 1 1090
+ 234 5
= 4523 176
= 1 135
refl 25
law 4526
subst 4525 25 5 1090 4527
subst 3534 5 25 4528 3661
= 4523 1
+ 51 42
s 25
s 135
= 1 4533
= 4533 1
+ 42 51
+ 5 112
+ 4537 51
= 4538 1
+ 1 4446
= 4486 4220
spec 34 1 1090
spec 33 51 4542
spec 4541 17 4543
+ 1 4466
+ 5 4229
= 4546 8
= 113 3514
spec 15 17 1090
spec 4548 51 4549
refl 4545
law 4551
subst 4547 4466 4446 4550 4552
+ 4537 1
= 4554 4492
spec 23 1 1090
spec 22 17 4556
spec 4555 51 4557
subst 4539 4545 4540 4553 4558
subst 4539 4540 4531 4544 4559
s 42
= 1 4538
+ 42 0
s 4563
+ 4537 0
s 4565
= 4566 176
add0 42
law 4568
refl 4564
law 4570
subst 4567 4563 42 4569 4571
addS 42 0
law 4573
subst 4539 4564 4561 4572 4574
refl 4536
law 4576
subst 4562 4536 4561 4575 4577
= 4533 176
spec 4548 1 4549
refl 4532
law 4581
subst 4579 25 42 4580 4582
subst 4535 4561 4536 4578 4583
subst 4535 4536 4531 4560 4584
subst 4534 4532 4531 4585 4582
+ 4212 5
= 4587 1
+ 51 135
= 4589 329
refl 4458
law 4591
subst 4590 25 42 4580 4592
= 4213 4160
spec 4222 17 4223
spec 4594 1 4595
subst 4588 4458 4531 4593 4596
= 4523 13
= 234 1
= 1 4229
= 4229 1
= 4235 176
refl 4469
law 4603
subst 4602 1931 17 4272 4604
addS 17 0
law 4606
subst 4601 4469 159 4605 4607
refl 4466
law 4609
subst 4600 4466 159 4608 4610
subst 4599 4466 4446 4550 4611
refl 160
law 4613
subst 4598 159 4446 4612 4614
subst 4530 4457 4531 4597 4615
subst 4530 4531 4532 4586 4616
subst 4524 25 5 4529 4617
mp 161 4522 4618
intro 4619
mp 4521 1090 4620
intro 4621
gen 4622
mp 107 1090 4623
intro 4624
dne 4625
intro 4626
gen 4627
gen 4628
mp 167 4517 4629
intro 4630
* 213 112
+ 4632 1
= 4633 146
imp 4634 89
all 4635
imp 4636 89
* 587 127
+ 4638 1
= 4639 4632
imp 4640 89
all 4641
imp 4642 89
* 5 112
* 127 1
+ 4644 4645
+ 4632 4646
= 4647 146
spec 4641 4646 1090
* 17 127
+ 4650 64
+ 4638 4651
* 1 112
= 4652 4653
+ 213 5
+ 587 17
= 1 4656
refl 4655
law 4658
subst 4657 4655 127 1090 4659
subst 3479 127 4655 4660 3481
* 4656 5
+ 4650 4662
+ 4638 4663
* 4656 1
= 4664 4665
= 1 4161
refl 113
law 4668
subst 4667 113 17 1090 4669
subst 4141 17 113 4670 4147
= 4664 1
* 1 213
* 112 213
+ 4644 4674
+ 4673 4675
+ 64 4676
* 4655 113
* 4656 4161
= 1 4679
= 4679 1
+ 5 213
* 4682 3514
+ 17 587
+ 5 127
* 4684 4685
= 4686 1
+ 64 4644
+ 4673 4674
+ 4688 4689
* 5 17
+ 4691 4650
* 5 587
* 127 587
+ 4693 4694
+ 4692 4695
= 4696 1
+ 4644 4689
+ 64 4698
+ 4650 4695
+ 4691 4700
+ 4691 1
= 4701 4702
+ 4693 1
+ 4650 4704
+ 4650 1
+ 4693 4706
= 4705 4707
+ 4674 8
+ 4674 1
+ 5 4710
= 4709 4711
all 4712
spec 34 4644 1090
spec 4713 4673 4714
spec 4708 4674 4715
refl 4699
law 4717
subst 4703 4698 4676 4716 4718
+ 4692 1
+ 4691 4706
= 4720 4721
* 17 112
+ 4723 5
+ 4724 1
+ 4723 8
= 4725 4726
all 4727
spec 23 64 1090
spec 4728 4644 4729
spec 4722 4689 4730
subst 4697 4699 4677 4719 4731
* 5 3514
* 213 3514
+ 4733 4734
* 17 4685
* 587 4685
+ 4736 4737
= 4738 1
+ 4688 4734
+ 4692 4737
= 4741 4720
= 4737 1
* 213 1
+ 4744 4632
* 587 5
+ 4746 4638
= 4747 1
+ 4673 4632
+ 4693 4638
= 4750 4704
* 587 1
* 1 587
= 4752 4753
spec 66 213 1090
spec 4754 112 4755
refl 4749
law 4757
subst 4751 4632 4674 4756 4758
+ 1 4638
= 4747 4760
spec 4754 1 4755
refl 4745
law 4763
subst 4761 4744 4673 4762 4764
subst 4748 4749 4689 4759 4765
* 587 8
+ 4746 4752
= 4767 4768
* 604 8
* 604 5
* 604 1
+ 4771 4772
= 4770 4773
all 4774
spec 74 213 1090
spec 4775 1 4776
spec 4769 112 4777
subst 4743 4745 4689 4766 4778
refl 4740
law 4780
subst 4742 4734 4689 4779 4781
+ 1 4737
= 4738 4783
= 4736 1
+ 59 4644
+ 69 4650
+ 1 4650
= 4787 4788
* 1 17
= 70 4790
spec 66 5 1090
spec 4791 1 4792
refl 4786
law 4794
subst 4789 59 64 4793 4795
* 112 8
* 112 1
+ 148 4798
= 4797 4799
all 4800
spec 74 5 1090
spec 4801 1 4802
spec 72 112 4803
subst 4785 4786 4688 4796 4804
refl 4735
law 4806
subst 4784 4733 4688 4805 4807
subst 4739 4740 4690 4782 4808
* 4684 1
+ 70 4752
= 4810 4811
* 135 1
+ 4798 59
= 4813 4814
all 4815
spec 80 5 1090
spec 4816 213 4817
spec 4812 3514 4818
subst 4687 4735 4690 4809 4819
subst 4687 4690 4677 4732 4820
* 4682 113
* 4684 4161
= 4823 4810
refl 4822
law 4825
subst 4824 113 3514 4166 4826
* 1 4161
= 4679 4828
+ 587 1
+ 1 587
= 4830 4831
spec 15 213 1090
spec 4832 5 4833
refl 4678
law 4835
subst 4829 4655 4682 4834 4836
subst 4681 4822 4683 4827 4837
subst 4681 4683 4677 4821 4838
subst 4680 4678 4677 4839 4836
+ 4673 4644
+ 64 4841
+ 4674 4842
+ 4693 4650
+ 4691 4844
+ 4694 4845
= 4846 1
+ 4674 4841
+ 64 4848
+ 4694 4844
+ 4691 4850
= 4851 4702
= 4850 1
+ 4674 4644
+ 4673 4854
+ 4694 4650
+ 4693 4856
= 4857 4704
+ 4694 1
+ 1 4694
= 4859 4860
spec 15 4674 1090
spec 4861 4644 4862
refl 4855
law 4864
subst 4858 4854 4675 4863 4865
+ 4694 4704
+ 4693 4859
= 4867 4868
* 213 604
+ 4870 8
+ 4870 1
+ 5 4872
= 4871 4873
all 4874
spec 34 4674 1090
spec 4875 4673 4876
spec 4869 4644 4877
subst 4853 4855 4676 4866 4878
refl 4849
law 4880
subst 4852 4848 4676 4879 4881
+ 4694 4702
+ 4691 4859
= 4883 4884
spec 4875 64 4876
spec 4885 4841 4886
subst 4847 4849 4677 4882 4887
* 4655 1
+ 4644 4889
+ 4674 4890
+ 4694 4663
= 4892 4859
= 4663 1
+ 64 4673
+ 4644 4895
+ 4691 4693
+ 4650 4897
= 4898 1
+ 4644 4673
+ 64 4900
+ 4650 4693
+ 4691 4902
= 4903 4702
= 4706 4788
spec 15 4644 1090
spec 4905 4673 4906
refl 4901
law 4908
subst 4904 4900 4841 4907 4909
+ 4650 4702
= 4911 4721
spec 4713 64 4714
spec 4912 4673 4913
subst 4899 4901 4842 4910 4914
= 4663 4706
= 4662 1
* 4682 1
* 4684 5
= 4919 1
+ 59 4744
+ 69 4746
= 4922 1
+ 64 4744
+ 4691 4746
= 4925 4702
refl 4924
law 4927
subst 4926 4744 4673 4762 4928
+ 1 4746
= 4922 4930
refl 4921
law 4932
subst 4931 59 64 4793 4933
subst 4923 4924 4895 4929 4934
spec 4812 1 4818
subst 4920 4921 4895 4935 4936
= 4662 64
refl 4889
law 4939
subst 4938 4655 4682 4834 4940
subst 4917 4918 4895 4937 4941
refl 4890
law 4943
subst 4916 4889 4895 4942 4944
subst 4894 4896 4842 4915 4945
refl 4891
law 4947
subst 4893 4890 4842 4946 4948
+ 1 4663
= 4664 4950
+ 4632 4890
refl 4952
law 4953
subst 4951 4632 4674 4756 4954
subst 4672 4891 4843 4949 4955
subst 4672 4843 4677 4888 4956
subst 4672 4677 4678 4840 4957
subst 4666 113 17 4671 4958
subst 4654 4655 127 4661 4959
mp 4648 4649 4960
intro 4961
mp 4643 1090 4962
intro 4963
gen 4964
mp 116 1090 4965
intro 4966
dne 4967
mp 4637 1090 4968
intro 4969
gen 4970
mp 131 1090 4971
intro 4972
dne 4973
intro 4974
intro 4975
gen 4976
gen 4977
gen 4978
gen 4979
mp 158 4631 4980
intro 4981
+ 213 112
+ 4983 1
= 4984 133
imp 4985 89
all 4986
imp 4987 89
+ 587 127
+ 4989 1
= 4990 4983
imp 4991 89
all 4992
imp 4993 89
+ 4983 8
= 4995 133
spec 4992 8 1090
+ 4989 18
= 4998 3514
+ 4656 1
= 4998 5000
= 4998 1
+ 112 213
+ 5 5003
+ 1 5004
+ 4655 113
+ 4656 4161
= 1 5007
= 5007 1
+ 4682 3514
+ 4684 4685
= 5011 1
+ 1 5003
+ 5 5013
spec 4494 1 4495
spec 32 5003 5015
+ 213 3514
+ 5 5017
+ 587 4685
+ 17 5019
= 5020 25
= 5019 1
+ 1 4983
+ 5 4989
= 5024 8
spec 4832 112 4833
refl 5023
law 5027
subst 5025 4983 5003 5026 5028
+ 587 8
+ 5 4830
= 5030 5031
+ 604 8
+ 5 2987
= 5033 5034
all 5035
spec 34 213 1090
spec 5036 1 5037
spec 5032 112 5038
subst 5022 5023 5013 5029 5039
refl 5018
law 5041
subst 5021 5017 5013 5040 5042
+ 4684 1
+ 17 4830
= 5044 5045
+ 135 1
= 5047 4491
all 5048
spec 23 5 1090
spec 5049 213 5050
spec 5046 3514 5051
subst 5012 5018 5014 5043 5052
subst 5012 5014 5005 5016 5053
+ 4682 113
+ 4684 4161
= 5056 5044
refl 5055
law 5058
subst 5057 113 3514 4166 5059
+ 1 4161
= 5007 5061
refl 5006
law 5063
subst 5062 4655 4682 4834 5064
subst 5009 5055 5010 5060 5065
subst 5009 5010 5005 5054 5066
subst 5008 5006 5005 5067 5064
+ 5003 13
+ 127 587
+ 5 17
+ 5070 5071
= 5072 1
+ 1 4682
+ 112 5074
+ 5 4684
+ 127 5076
= 5077 1
+ 112 4682
+ 1 5079
+ 127 4684
+ 5 5081
= 5082 8
+ 127 25
+ 17 128
= 5084 5085
spec 4177 5 4178
spec 5086 213 5087
refl 5080
law 5089
subst 5083 5079 5004 5088 5090
+ 127 8
+ 5 128
= 5092 5093
spec 4177 1 4178
spec 5094 4682 5095
subst 5078 5080 5005 5091 5096
+ 213 13
+ 112 5098
+ 587 5071
+ 127 5100
= 5101 128
= 5100 1
+ 1 4655
+ 5 4656
= 5105 8
refl 5104
law 5107
subst 5106 4655 4682 4834 5108
spec 5032 5 5038
subst 5103 5104 5074 5109 5110
refl 5099
law 5112
subst 5102 5098 5074 5111 5113
+ 5070 1
+ 127 4830
= 5115 5116
+ 4655 1
= 5118 4173
all 5119
spec 23 112 1090
spec 5120 213 5121
spec 5117 13 5122
subst 5073 5099 5075 5114 5123
subst 5073 5075 5005 5097 5124
+ 5003 8
+ 5070 18
= 5127 5115
refl 5126
law 5129
subst 5128 8 13 4453 5130
+ 1 18
= 4998 5132
refl 4995
law 5134
subst 5133 4983 5003 5026 5135
subst 5002 5126 5069 5131 5136
subst 5002 5069 5005 5125 5137
subst 5002 5005 5006 5068 5138
subst 5001 113 17 4671 5139
subst 4999 4655 127 4661 5140
mp 4996 4997 5141
intro 5142
mp 4994 1090 5143
intro 5144
gen 5145
mp 116 1090 5146
intro 5147
dne 5148
mp 4988 1090 5149
intro 5150
gen 5151
mp 131 1090 5152
intro 5153
dne 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
gen 5160
mp 145 4982 5161
intro 5162
= 128 17
imp 5164 89
all 5165
imp 5166 89
= 4174 112
imp 5168 89
all 5169
imp 5170 89
= 5092 17
spec 5169 8 1090
+ 213 18
= 5174 1
= 5174 13
= 1 127
+ 213 17
= 1 5178
refl 4161
law 5180
subst 5179 4161 112 1090 5181
refl 112
law 5183
subst 5177 112 4161 5182 5184
+ 1 4685
+ 4161 1
+ 5178 5
= 1 5188
= 5188 1
+ 4685 1
+ 17 213
+ 5192 5
= 5193 1
+ 5 3513
spec 32 127 5015
+ 17 4655
= 5197 25
= 4174 3518
spec 15 127 1090
spec 5199 1 5200
refl 5093
law 5202
subst 5198 128 3513 5201 5203
+ 5192 1
+ 17 4174
= 5205 5206
spec 5049 127 5050
spec 5207 1 5208
subst 5194 5093 5195 5204 5209
subst 5194 5195 5186 5196 5210
= 5188 13
spec 5199 5 5200
refl 5187
law 5214
subst 5212 4161 4685 5213 5215
subst 5190 5191 5186 5211 5216
subst 5189 5187 5186 5217 5215
+ 127 13
+ 213 5071
= 5220 1
+ 5 5178
= 5222 8
refl 5061
law 5224
subst 5223 4161 4685 5213 5225
all 5032
spec 34 127 1090
spec 5227 1 5228
spec 4176 5 5229
subst 5221 5061 5186 5226 5230
= 5174 4174
refl 5092
law 5233
subst 5232 8 13 4453 5234
subst 5175 5219 5186 5231 5235
subst 5175 5186 5187 5218 5236
subst 5176 4161 112 5185 5237
subst 5175 113 17 4671 5238
mp 5172 5173 5239
intro 5240
mp 5171 1090 5241
intro 5242
gen 5243
mp 116 1090 5244
intro 5245
dne 5246
mp 5167 1090 5247
intro 5248
gen 5249
mp 116 1090 5250
intro 5251
dne 5252
intro 5253
intro 5254
gen 5255
gen 5256
gen 5257
mp 126 5163 5258
intro 5259
= 4192 1
spec 106 0 1090
subst 1932 5 1 1090 1948
mp 5261 5262 5263
intro 5264
intro 5265
gen 5266
gen 5267
mp 111 5260 5268
intro 5269
= 4184 176
spec 100 51 1090
= 1 6
subst 5273 176 329 4206 4410
subst 4189 329 176 5274 4186
mp 5271 5272 5275
intro 5276
gen 5277
mp 103 5270 5278
intro 5279
spec 95 1 1090
spec 3 1 1090
mp 3 5281 5282
intro 5283
gen 5284
mp 98 5280 5285
intro 5286
= 4190 1
spec 90 0 1090
mp 5288 5289 4196
intro 5290
gen 5291
mp 93 5287 5292
intro 5293
* 69 176
* 5 176
* 17 5296
= 5295 5297
imp 84 5298
all 5299
* 59 0
* 1 0
* 5 5302
= 5301 5303
ind 84
* 69 0
= 5306 1
= 0 1
* 5 0
* 17 0
= 5310 70
= 1 5309
mul0 1
law 5313
refl 5302
law 5315
subst 5312 5302 0 5314 5316
refl 5309
law 5318
subst 5311 0 5302 5317 5319
= 1 5310
mul0 5
law 5322
subst 5321 5309 0 5323 5319
subst 5308 5309 5303 5320 5324
mul0 59
law 5326
subst 5307 0 5303 5325 5327
mp 5304 5305 5328
* 112 17
* 5330 6
= 5331 1
+ 82 69
* 5330 5
+ 5334 5330
= 5335 1
+ 83 69
* 112 69
+ 5338 5330
= 5339 1
+ 59 5
* 17 5341
+ 69 17
* 112 5343
= 5344 4798
* 17 6
= 1 5346
mulS 5 1
law 5348
refl 5296
law 5350
subst 5347 5296 5341 5349 5351
refl 5342
law 5353
subst 5345 5341 5296 5352 5354
= 1 5344
+ 69 1
* 112 5357
+ 5338 4798
= 5358 5359
* 127 8
* 127 5
+ 5362 4645
= 5361 5363
all 5364
spec 74 17 1090
spec 5365 59 5366
spec 5360 5 5367
subst 5356 5342 5337 5368 5354
subst 5340 5342 5297 5355 5369
+ 1 5330
= 5335 5371
refl 5333
law 5373
subst 5372 82 83 1090 5374
subst 5336 5337 5297 5370 5375
mulS 69 1
law 5377
subst 5332 5333 5297 5376 5378
intro 5379
gen 5380
mp 5300 5329 5381
gen 5382
gen 5383
mp 87 5294 5384
intro 5385
+ 112 17
* 5387 5
= 5388 1
* 1 18
* 5 5387
= 5391 1
+ 4790 64
+ 4644 4691
= 5394 1
+ 70 64
+ 148 4691
+ 148 1
= 5397 5398
spec 66 1 1090
spec 65 5 5400
refl 5396
law 5402
subst 5399 64 59 5401 5403
+ 1 4691
= 5394 5405
spec 65 17 5400
refl 5393
law 5408
subst 5406 4790 70 5407 5409
subst 5395 5396 77 5404 5410
* 5 113
+ 4644 59
= 5412 5413
spec 74 1 1090
spec 73 17 5415
spec 5414 5 5416
subst 5392 5393 77 5411 5417
* 5387 1
* 1 5387
= 5419 5420
spec 66 18 1090
spec 5421 1 5422
subst 5389 5390 77 5418 5423
gen 5424
gen 5425
gen 5426
mp 81 5386 5427
intro 5428
* 17 4421
* 17 176
+ 69 5431
= 5430 5432
imp 72 5433
all 5434
* 5 4190
+ 59 5309
= 5436 5437
ind 72
* 17 4192
= 5440 1
= 69 1
+ 59 0
+ 69 0
= 5444 5357
refl 5443
law 5446
subst 5445 0 5309 5324 5447
= 1 5444
add0 59
law 5450
subst 5449 5443 59 5451 5447
subst 5442 5443 5437 5448 5452
= 5440 70
refl 5436
law 5455
subst 5454 4190 1 4196 5456
subst 5441 59 5437 5453 5457
mp 5438 5439 5458
* 112 4435
= 5460 1
* 17 9
* 112 406
= 5463 1
+ 68 17
* 112 18
+ 5466 112
= 5467 1
+ 71 17
+ 5330 148
+ 5470 112
= 5471 1
+ 70 17
+ 69 5473
+ 148 112
+ 5330 5475
+ 5330 1
= 5476 5477
* 112 6
= 1 5479
mulS 17 1
law 5481
refl 5431
law 5483
subst 5480 5431 5473 5482 5484
refl 5474
law 5486
subst 5478 5473 5431 5485 5487
+ 5470 1
+ 5330 5398
= 5489 5490
* 127 112
+ 5492 5
+ 5493 1
+ 5492 8
= 5494 5495
all 5496
spec 23 69 1090
spec 5497 70 5498
spec 5491 17 5499
subst 5472 5474 5432 5488 5500
= 5467 3514
refl 5465
law 5503
subst 5502 68 71 1090 5504
subst 5468 5469 5432 5501 5505
mulS 17 8
law 5507
subst 5464 5465 5432 5506 5508
= 5460 4798
addS 5 1
law 5511
refl 5430
law 5513
subst 5510 4421 9 5512 5514
subst 5461 5462 5432 5509 5515
intro 5516
gen 5517
mp 5435 5459 5518
gen 5519
gen 5520
mp 75 5429 5521
intro 5522
* 176 5
= 5296 5524
imp 65 5525
all 5526
= 5302 48
ind 65
= 5309 1
* 0 5
= 1 5531
spec 49 1 1090
refl 48
law 5534
subst 5532 48 0 5533 5535
subst 5530 0 48 5536 5314
mp 5528 5529 5537
= 5346 1
= 5343 1
+ 64 5
* 6 17
= 1 5542
spec 62 1 1090
spec 61 5 5544
refl 5524
law 5546
subst 5543 5524 5541 5545 5547
= 5343 42
refl 5341
law 5550
subst 5549 59 64 1090 5551
subst 5540 5541 5524 5548 5552
subst 5539 5341 5524 5553 5349
intro 5554
gen 5555
mp 5527 5538 5556
gen 5557
mp 67 5523 5558
intro 5559
* 6 176
+ 5296 176
= 5561 5562
imp 61 5563
all 5564
* 176 0
+ 5302 0
= 5566 5567
ind 61
* 6 0
= 5570 1
+ 5309 0
= 1 5572
add0 5302
law 5574
refl 5567
law 5576
subst 5573 5567 5302 5575 5577
subst 5308 5302 5567 5578 5317
mul0 176
law 5580
subst 5571 0 5567 5579 5581
mp 5568 5569 5582
* 159 6
= 5584 1
+ 58 6
* 159 5
+ 5587 159
= 5588 1
+ 60 6
+ 69 5
+ 5591 159
= 5592 1
+ 60 5
s 5594
+ 5591 17
s 5596
= 5597 1
+ 5341 1
s 5599
+ 5343 5
s 5601
= 5602 1
+ 5341 176
+ 5343 6
= 5605 4423
refl 5604
law 5607
subst 5606 5341 5296 5352 5608
= 1 5605
addS 5341 1
law 5611
subst 5610 5604 5600 5612 5608
subst 5603 5604 5562 5609 5613
= 5597 176
+ 5591 1
+ 5357 5
= 5616 5617
+ 5330 5
+ 5619 1
+ 5477 5
= 5620 5621
all 5622
spec 29 59 1090
spec 5623 1 5624
spec 5618 5 5625
refl 5595
law 5627
subst 5615 5594 5599 5626 5628
subst 5598 5600 5562 5614 5629
addS 60 5
law 5631
subst 5593 5595 5562 5630 5632
= 5588 4427
refl 5586
law 5635
subst 5634 58 60 1090 5636
subst 5589 5590 5562 5633 5637
mulS 6 1
law 5639
subst 5585 5586 5562 5638 5640
intro 5641
gen 5642
mp 5565 5583 5643
gen 5644
mp 63 5560 5645
intro 5646
* 51 176
= 5648 176
imp 56 5649
all 5650
* 51 0
= 5652 0
ind 56
mul0 51
law 5655
mp 5653 5654 5656
* 51 6
= 5658 1
+ 55 51
+ 330 51
= 5661 1
+ 55 0
s 5663
+ 330 0
s 5665
= 5666 1
s 55
= 331 176
refl 5668
law 5670
subst 5669 55 1 1090 5671
= 5666 176
add0 55
law 5674
refl 5664
law 5676
subst 5673 5663 55 5675 5677
subst 5667 5668 176 5672 5678
addS 55 0
law 5680
subst 5662 5664 176 5679 5681
mulS 51 1
law 5683
subst 5659 5660 176 5682 5684
intro 5685
gen 5686
mp 5651 5657 5687
mp 57 5647 5688
intro 5689
* 5 51
= 5691 1
+ 5302 1
+ 5309 5
= 5694 1
= 5694 13
refl 5693
law 5697
subst 5696 5302 0 5314 5698
subst 5695 2 1 5282 5699
mulS 1 0
law 5701
subst 5692 5693 1 5700 5702
gen 5703
mp 54 5690 5704
intro 5705
* 0 176
= 5707 0
imp 49 5708
all 5709
* 0 0
= 5711 0
ind 49
mul0 0
law 5714
mp 5712 5713 5715
* 0 6
= 5717 1
+ 48 0
+ 5531 0
= 5720 1
add0 48
law 5722
subst 5721 48 0 1090 5723
mulS 0 1
law 5725
subst 5718 5719 0 5724 5726
intro 5727
gen 5728
mp 5710 5716 5729
mp 50 5706 5730
intro 5731
= 113 25
imp 5733 3510
= 128 8
= 127 5
imp 5735 5736
all 5737
spec 40 17 1090
spec 5738 5 5739
spec 5734 1 5740
= 135 1
= 4537 1
spec 14 5 4185
subst 5743 13 8 5744 1090
subst 5742 42 8 5745 4580
mp 36 5741 5746
intro 5747
gen 5748
gen 5749
gen 5750
mp 47 5732 5751
intro 5752
+ 17 176
= 5754 4421
imp 5755 37
imp 38 5756
all 5757
= 4192 4190
imp 5759 104
ind 38
subst 1932 4190 1 4196 1090
subst 3336 4192 1 5762 4442
intro 5763
mp 5760 5761 5764
= 4532 9
inj 25 8
law 5767
+ 112 6
= 5769 1
subst 5770 4421 9 5512 1090
= 1 5769
addS 17 1
law 5773
refl 5754
law 5775
subst 5772 5754 4532 5774 5776
subst 4535 5754 9 5771 5777
mp 5766 5768 5778
mp 36 1090 5779
intro 5780
intro 5781
gen 5782
mp 5758 5765 5783
gen 5784
gen 5785
mp 41 5753 5786
intro 5787
+ 112 18
= 5789 1
+ 5387 5
= 5791 1
+ 5071 1
+ 17 112
+ 5794 1
+ 17 113
= 5795 5796
spec 5049 17 5050
spec 5797 1 5798
= 5791 13
spec 4548 5 4549
refl 19
law 5802
subst 5800 18 5071 5801 5803
subst 5792 5793 31 5799 5804
= 1 5791
+ 5387 1
+ 112 25
= 5807 5808
= 5187 5092
all 5810
spec 23 17 1090
spec 5811 5 5812
spec 5809 1 5813
subst 5806 19 20 5814 5803
subst 5790 19 31 5805 5815
gen 5816
gen 5817
gen 5818
mp 35 5788 5819
intro 5820
+ 17 13
+ 135 17
= 1 5823
spec 5811 1 5812
spec 5048 5 5825
refl 26
law 5827
subst 5824 26 5822 5826 5828
= 5789 113
refl 20
law 5831
subst 5830 8 13 4453 5832
subst 5790 5822 26 5829 5833
subst 5792 20 26 5834 5814
gen 5835
gen 5836
gen 5837
mp 30 5821 5838
intro 5839
+ 18 176
+ 17 4421
= 5841 5842
imp 21 5843
all 5844
+ 8 0
+ 5 4190
= 5846 5847
ind 21
+ 18 0
= 5850 1
= 18 25
= 1 4192
refl 4190
law 5854
subst 5853 4190 1 4196 5855
refl 8
law 5857
subst 5852 1 4190 5856 5858
add0 8
law 5860
subst 5851 8 5847 5859 5861
mp 5848 5849 5862
+ 5387 6
= 5864 1
s 19
s 5791
= 5867 1
s 20
s 5789
= 5870 1
+ 17 9
+ 112 406
= 5873 113
= 1 4435
subst 5875 4421 9 5512 4501
refl 5872
law 5877
subst 5874 9 4421 5876 5878
= 1 5873
addS 17 8
law 5881
subst 5880 5872 5869 5882 5878
subst 5871 5872 5842 5879 5883
= 5867 176
refl 5866
law 5886
subst 5885 19 20 1090 5887
subst 5868 5869 5842 5884 5888
addS 18 1
law 5890
subst 5865 5866 5842 5889 5891
intro 5892
gen 5893
mp 5845 5863 5894
gen 5895
gen 5896
mp 24 5840 5897
intro 5898
+ 176 5
= 4421 5900
imp 14 5901
all 5902
= 4190 2
ind 14
+ 0 5
= 1 5906
refl 2
law 5908
subst 5907 2 1 5282 5909
subst 5261 1 2 5910 4196
mp 5904 5905 5911
= 406 1
s 13
+ 6 17
= 1 5915
spec 11 1 1090
spec 10 5 5917
refl 5900
law 5919
subst 5916 5900 5914 5918 5920
= 406 176
refl 9
law 5923
subst 5922 8 13 1090 5924
subst 5913 5914 5900 5921 5925
subst 4436 9 5900 5926 5512
intro 5927
gen 5928
mp 5903 5912 5929
gen 5930
mp 16 5899 5931
intro 5932
+ 6 176
s 4421
= 5934 5935
imp 10 5936
all 5937
+ 176 0
= 5939 4191
ind 10
+ 6 0
= 5942 1
subst 4385 1 4190 5856 4410
add0 176
law 5945
subst 5943 176 4191 5944 5946
mp 5940 5941 5947
+ 159 6
= 5949 1
s 7
s 4437
= 5952 1
s 9
s 406
= 5955 176
refl 5954
law 5957
subst 5956 9 4421 5876 5958
= 5952 176
refl 5951
law 5961
subst 5960 7 9 1090 5962
subst 5953 5954 5935 5959 5963
addS 6 1
law 5965
subst 5950 5951 5935 5964 5966
intro 5967
gen 5968
mp 5938 5948 5969
gen 5970
mp 12 5933 5971
intro 5972
+ 0 176
= 5974 176
imp 3 5975
all 5976
+ 0 0
= 5978 0
ind 3
add0 0
law 5981
mp 5979 5980 5982
+ 0 6
= 5984 1
s 2
s 5906
= 5987 176
refl 5986
law 5989
subst 5988 2 1 1090 5990
addS 0 1
law 5992
subst 5985 5986 176 5991 5993
intro 5994
gen 5995
mp 5977 5983 5996
mp 4 5973 5997"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = 0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = 0)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ (((n11 + n6) * (n11 + n6)) + n11)) * n1))) + n13)))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) :=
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
