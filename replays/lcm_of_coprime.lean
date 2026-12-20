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
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
* 9 1
* 9 0
= 20 21
imp 22 5
all 23
imp 24 5
= 2 21
imp 26 5
all 27
imp 28 5
* 3 1
= 30 0
imp 31 5
all 32
imp 33 5
= 20 0
imp 35 5
all 36
imp 37 5
* 3 9
* 39 1
= 40 0
imp 41 5
all 42
imp 43 5
imp 38 44
imp 34 45
all 46
imp 47 5
imp 29 48
imp 49 5
imp 50 5
imp 25 51
imp 52 5
imp 19 53
all 54
all 55"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
imp 245 207
all 246
= 7 17
imp 248 89
all 249
imp 250 89
imp 210 251
all 252
all 253
s 137
+ 255 1
v n5
s 257
= 256 258
imp 259 89
all 260
imp 261 89
* 255 5
+ 263 122
= 264 257
* 255 1
+ 266 17
= 267 257
imp 268 214
imp 265 269
imp 262 270
all 271
all 272
all 273
all 274
all 275
all 276
s 122
+ 278 1
= 279 257
imp 280 89
all 281
imp 282 89
* 137 122
+ 284 17
= 285 257
imp 286 89
imp 283 287
imp 288 89
= 7 257
imp 290 89
all 291
imp 292 89
* 137 5
+ 294 1
= 295 257
imp 296 89
imp 293 297
imp 298 89
= 122 5
= 17 1
imp 301 89
imp 300 302
imp 303 89
imp 299 304
imp 289 305
all 306
all 307
all 308
all 309
all 310
all 311
= 17 0
= 5 0
imp 313 314
= 241 122
imp 316 89
all 317
imp 318 89
= 7 137
imp 320 89
all 321
imp 322 89
* 122 17
+ 324 1
= 325 137
imp 326 89
imp 323 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 319 332
imp 333 89
imp 315 334
imp 335 89
imp 313 201
+ 158 1
= 338 137
imp 339 89
imp 323 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 319 345
imp 346 89
imp 337 347
imp 348 89
imp 349 114
imp 336 350
all 351
all 352
all 353
all 354
= 7 122
imp 356 89
all 357
imp 358 89
+ 69 1
= 360 122
imp 361 89
imp 359 362
imp 363 89
imp 364 336
all 365
all 366
all 367
all 368
* 122 1
= 370 17
imp 371 89
all 372
imp 373 89
= 338 17
imp 375 89
imp 323 376
imp 377 89
imp 378 89
all 379
imp 380 89
imp 319 381
imp 382 89
imp 337 383
imp 384 89
= 70 5
imp 385 386
imp 374 387
all 388
all 389
all 390
= 370 69
imp 392 89
all 393
imp 394 89
imp 374 395
all 396
all 397
all 398
imp 226 89
all 400
imp 401 89
imp 402 201
all 403
= 59 17
imp 405 89
all 406
imp 407 89
imp 408 408
imp 102 409
all 410
imp 411 89
imp 92 412
imp 413 89
imp 414 89
imp 102 415
imp 416 89
all 417
= 241 6
imp 419 89
all 420
imp 421 89
all 422
= 7 278
imp 424 89
all 425
imp 426 89
* 278 1
+ 428 5
= 429 17
imp 430 89
all 431
imp 432 89
imp 433 89
imp 427 434
imp 435 89
imp 436 89
all 437
imp 438 89
all 439
all 440
imp 364 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 245 447
all 448
all 449
= 1 122
imp 313 451
+ 370 5
= 453 137
imp 454 89
all 455
imp 456 89
imp 457 89
imp 359 458
imp 459 89
imp 319 460
imp 461 89
imp 452 462
imp 463 89
imp 364 464
all 465
all 466
all 467
all 468
= 1 17
imp 314 470
= 241 17
imp 472 89
all 473
imp 474 89
+ 70 5
= 476 122
imp 477 89
all 478
imp 479 89
imp 480 89
imp 251 481
imp 482 89
imp 475 483
imp 484 89
imp 471 485
imp 486 89
imp 487 89
all 488
imp 489 89
all 490
all 491
imp 183 118
all 493
all 494
= 59 122
imp 496 89
all 497
imp 498 89
= 59 137
imp 500 89
all 501
imp 502 89
imp 499 408
imp 503 504
all 505
imp 506 89
imp 408 507
imp 508 89
imp 509 89
imp 499 510
imp 511 89
imp 503 408
imp 499 513
all 514
imp 515 89
imp 499 516
imp 517 89
imp 518 89
imp 408 519
imp 520 89
imp 512 521
all 522
all 523
all 524
= 370 18
imp 526 89
all 527
imp 528 89
= 370 5
imp 530 89
all 531
imp 532 89
imp 529 533
imp 374 534
all 535
all 536
all 537
imp 529 374
imp 533 539
all 540
all 541
all 542
+ 17 158
+ 0 370
= 544 545
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 386 89
all 553
imp 554 89
imp 552 555
all 556
all 557
* 257 5
+ 137 559
* 257 1
+ 122 561
= 560 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
+ 122 559
+ 17 561
= 570 571
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 560 571
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 578 585
imp 569 586
all 587
all 588
all 589
all 590
+ 122 294
* 137 1
+ 17 593
= 592 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
+ 17 294
+ 122 593
= 602 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 601 610
all 611
all 612
all 613
= 593 122
imp 615 89
all 616
imp 617 89
imp 601 578
imp 618 619
all 620
all 621
all 622
all 623
imp 555 552
all 625
all 626
= 59 257
imp 628 89
all 629
imp 630 89
imp 631 408
imp 503 632
all 633
imp 634 89
imp 503 635
imp 636 89
imp 637 89
imp 499 638
imp 639 89
imp 499 632
all 641
imp 642 89
imp 503 643
imp 644 89
imp 645 89
imp 408 646
imp 647 89
imp 640 648
imp 569 649
all 650
all 651
all 652
all 653
imp 314 201
imp 475 444
imp 656 89
imp 655 657
imp 658 89
imp 659 89
all 660
imp 661 89
all 662
all 663
imp 464 364
imp 336 665
imp 319 666
all 667
all 668
all 669
all 670
imp 464 361
imp 336 672
all 673
all 674
all 675
all 676
+ 137 370
= 544 678
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 487 685
all 686
all 687
all 688
= 122 0
= 5 17
imp 690 691
= 241 137
imp 693 89
all 694
imp 695 89
= 179 137
imp 697 89
all 698
imp 699 89
+ 593 17
= 701 122
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
imp 696 708
imp 709 89
imp 692 710
imp 711 89
imp 631 513
all 713
imp 714 89
imp 499 715
imp 716 89
imp 717 89
imp 503 718
imp 719 89
imp 648 720
imp 712 721
all 722
all 723
all 724
all 725
= 25 122
imp 727 89
all 728
imp 729 89
imp 512 89
all 731
imp 732 89
imp 730 733
all 734
all 735
all 736
all 733
all 738
imp 555 533
imp 374 740
all 741
all 742
all 743
* 324 1
= 745 158
imp 746 89
all 747
imp 748 89
imp 555 749
all 750
all 751
all 752
imp 313 89
imp 749 555
imp 754 755
all 756
all 757
all 758
= 370 257
imp 760 89
all 761
imp 762 89
= 370 137
imp 764 89
all 765
imp 766 89
v n6
= 59 768
imp 769 89
all 770
imp 771 89
imp 631 503
imp 772 773
all 774
imp 775 89
imp 767 776
imp 777 89
imp 778 89
imp 763 779
imp 780 89
* 17 257
= 59 782
imp 783 89
all 784
imp 785 89
* 17 137
= 59 787
imp 788 89
all 789
imp 790 89
* 17 122
= 59 792
imp 793 89
all 794
imp 795 89
imp 791 796
imp 786 797
imp 781 798
all 799
all 800
all 801
all 802
all 803
= 0 0
imp 805 201
= 241 0
imp 807 89
all 808
imp 809 89
= 7 0
imp 811 89
all 812
imp 813 89
* 0 5
+ 815 1
= 816 17
imp 817 89
imp 814 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 810 823
imp 824 89
imp 806 825
imp 826 89
imp 827 201
all 828
all 829
= 70 137
imp 831 89
all 832
imp 833 89
= 70 122
imp 835 89
all 836
imp 837 89
imp 503 499
imp 631 839
all 840
imp 841 89
imp 838 842
imp 843 89
imp 844 89
imp 834 845
imp 846 89
= 360 284
imp 848 89
imp 359 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 475 854
imp 855 89
imp 655 856
imp 857 89
= 593 5
imp 859 89
all 860
imp 861 89
= 561 5
imp 863 89
all 864
imp 865 89
imp 862 555
imp 866 867
all 868
imp 869 89
imp 533 870
imp 871 89
imp 872 89
imp 862 873
imp 874 89
imp 858 875
imp 847 876
all 877
all 878
all 879
all 880
imp 114 555
all 882
all 883
= 1 51
imp 408 885
imp 499 886
all 887
= 55 17
imp 889 89
all 890
imp 891 89
= 59 51
imp 893 89
all 894
imp 895 89
imp 408 896
imp 499 897
all 898
imp 899 89
imp 97 900
imp 901 89
imp 902 89
imp 892 903
imp 904 89
imp 888 905
all 906
all 907
= 51 0
imp 909 99
= 241 51
imp 911 89
all 912
imp 913 89
= 7 51
imp 915 89
all 916
imp 917 89
* 51 69
+ 919 1
= 920 69
imp 921 89
imp 918 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 914 927
imp 928 89
imp 910 929
imp 930 89
= 55 122
imp 932 89
all 933
imp 934 89
imp 499 896
imp 503 936
all 937
imp 938 89
imp 892 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 909 201
* 51 5
+ 946 1
= 947 324
imp 948 89
imp 918 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 914 954
imp 955 89
imp 945 956
imp 957 89
imp 533 555
imp 862 959
all 960
imp 961 89
imp 555 962
imp 963 89
imp 964 89
imp 533 965
imp 966 89
imp 958 967
imp 944 968
= 70 257
imp 970 89
all 971
imp 972 89
imp 772 839
all 974
imp 975 89
imp 838 976
imp 977 89
imp 978 89
imp 973 979
imp 980 89
* 257 122
= 360 982
imp 983 89
imp 359 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 475 989
imp 990 89
imp 655 991
imp 992 89
* 768 1
= 994 5
imp 995 89
all 996
imp 997 89
imp 998 867
all 999
imp 1000 89
imp 533 1001
imp 1002 89
imp 1003 89
imp 866 1004
imp 1005 89
imp 993 1006
imp 981 1007
all 1008
all 1009
hyp
spec 880 5 1011
spec 1010 1 1012
spec 878 51 1013
spec 969 59 1014
imp 503 886
all 1016
imp 503 897
all 1018
imp 1019 89
imp 97 1020
imp 1021 89
imp 1022 89
imp 935 1023
imp 1024 89
imp 1017 1025
spec 907 5 1011
spec 1026 1 1027
mp 888 1028 1011
mp 905 1015 1029
* 51 59
+ 1031 0
= 1032 59
imp 1033 89
imp 914 1034
imp 1035 89
= 69 0
imp 909 1037
* 51 324
+ 1039 1
= 1040 324
imp 1041 89
imp 918 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 914 1047
imp 1048 89
imp 1038 1049
imp 1050 89
imp 924 1051
imp 909 314
* 51 17
+ 1054 1
= 1055 284
imp 1056 89
imp 918 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 914 1062
imp 1063 89
imp 1053 1064
imp 1065 89
imp 951 1066
all 1067
* 257 137
= 325 1069
imp 1070 89
imp 323 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 319 1076
imp 1077 89
imp 315 1078
imp 1079 89
imp 851 1080
all 1081
all 1082
spec 368 59 1011
spec 1083 51 1084
spec 1068 59 1085
spec 1052 0 1086
spec 422 0 1011
mp 914 1011 1088
+ 919 0
= 1090 1
= 1 69
* 1 17
= 70 1093
spec 66 5 1011
spec 1094 1 1095
refl 59
law 1097
subst 1092 59 64 1096 1098
+ 64 0
add0 64
law 1101
+ 1 0
= 1090 1103
= 919 1
* 51 64
spec 56 64 1011
= 919 55
refl 1031
law 1109
subst 1108 59 64 1096 1110
subst 1105 1106 64 1107 1111
refl 1032
law 1113
subst 1104 1031 64 1112 1114
subst 1091 1100 64 1102 1115
subst 1091 64 59 1099 1116
mp 1033 1089 1117
intro 1118
mp 1036 1087 1119
mp 931 1030 1120
intro 1121
gen 1122
gen 1123
intro 1124
spec 97 5 1011
mp 892 1011 1126
spec 97 1 1011
mp 97 1011 1128
spec 883 1 1011
spec 882 51 1130
imp 499 885
imp 503 1132
spec 1133 1 1011
mp 499 1134 1011
mp 408 1135 1011
mp 885 1131 1136
intro 1137
intro 1138
gen 1139
mp 899 1129 1140
intro 1141
mp 902 1127 1142
intro 1143
intro 1144
gen 1145
gen 1146
mp 908 1125 1147
intro 1148
spec 92 5 1011
subst 533 5 1 1011 1150
intro 1151
gen 1152
gen 1153
mp 884 1149 1154
intro 1155
imp 314 89
mp 844 1011 1011
intro 1158
intro 1159
mp 846 1011 1160
intro 1161
dne 1162
mp 838 1011 1011
intro 1164
intro 1165
mp 843 1163 1166
intro 1167
dne 1168
= 561 17
imp 1170 89
all 1171
imp 1172 89
spec 1171 1 1011
= 122 203
imp 1175 89
all 1176
spec 208 17 1011
mp 754 1178 1011
= 559 17
* 559 203
= 1181 230
* 768 17
* 1183 203
* 122 203
= 1184 1185
= 1183 122
imp 1186 1187
v n7
* 1189 122
* 1190 203
= 1191 231
= 1190 5
imp 1192 1193
all 1194
spec 239 559 1011
spec 1195 17 1196
spec 1188 1 1197
* 1183 1
= 1199 370
* 1183 137
= 1201 1
* 257 158
* 768 156
= 1204 1
* 768 257
= 1206 1
* 1 137
= 593 1208
spec 66 122 1011
spec 1209 17 1210
= 1 284
imp 690 313
+ 284 1
= 1214 1206
imp 1215 89
imp 293 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 696 1221
imp 1222 89
imp 1213 1223
imp 1224 89
= 593 1206
imp 1226 89
all 1227
imp 1228 89
* 1189 768
= 561 1230
imp 1231 89
all 1232
imp 1233 89
= 137 0
imp 1235 201
= 241 257
imp 1237 89
all 1238
imp 1239 89
= 7 768
imp 1241 89
all 1242
imp 1243 89
+ 559 1
= 1245 1230
imp 1246 89
imp 1244 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1240 1252
imp 1253 89
imp 1236 1254
imp 1255 89
imp 1256 1226
imp 1234 1257
= 994 17
imp 1259 89
all 1260
imp 1261 89
= 257 0
imp 1263 201
= 241 768
imp 1265 89
all 1266
imp 1267 89
= 7 1189
imp 1269 89
all 1270
imp 1271 89
* 768 5
+ 1273 1
= 1274 17
imp 1275 89
imp 1272 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1268 1281
imp 1282 89
imp 1264 1283
imp 1284 89
imp 1285 863
imp 1262 1286
all 1287
spec 390 122 1011
spec 1288 1069 1289
spec 1258 17 1290
= 593 768
imp 1292 89
all 1293
imp 1294 89
= 561 1189
imp 1296 89
all 1297
imp 1298 89
* 1189 5
= 561 1300
imp 1301 89
all 1302
imp 1303 89
imp 1299 1304
= 994 69
imp 1306 89
all 1307
imp 1308 89
imp 1262 1309
all 1310
spec 398 122 1011
spec 1311 257 1312
spec 1305 137 1313
= 593 257
imp 1315 89
all 1316
imp 1317 89
= 59 1189
imp 1319 89
all 1320
imp 1321 89
imp 772 631
imp 1322 1323
all 1324
imp 1325 89
imp 1318 1326
imp 1327 89
imp 1328 89
imp 1295 1329
mp 1295 1011 1011
intro 1331
intro 1332
mp 1330 1011 1333
intro 1334
dne 1335
mp 1295 1314 1336
mp 1229 1291 1337
mp 1225 1338 1011
refl 324
law 1340
subst 1212 324 1069 1339 1341
subst 1207 324 792 1211 1342
= 1204 994
refl 1203
law 1345
subst 1344 158 137 1011 1346
subst 1205 1069 792 1343 1347
* 122 257
* 5 1349
= 1 1204
* 5 122
* 257 1352
* 768 787
= 1354 1
* 5 982
* 768 137
* 17 1357
= 1358 70
* 1 768
= 994 1360
spec 66 257 1011
spec 1361 122 1362
refl 1356
law 1364
subst 1359 982 1349 1363 1365
* 5 257
* 1367 122
* 17 768
* 1369 1
* 17 994
= 1370 1371
* 158 1
* 122 59
= 1373 1374
all 1375
spec 86 5 1011
spec 1376 257 1377
spec 1372 122 1378
* 559 122
= 1201 1208
spec 1361 5 1362
refl 1380
law 1383
subst 1381 559 1367 1382 1384
= 1 1201
* 768 70
= 1199 1387
* 1300 1
* 1189 59
= 1389 1390
all 1391
spec 86 257 1011
spec 1392 5 1393
spec 1388 122 1394
subst 1386 1380 1353 1395 1384
subst 1355 1380 1368 1385 1396
subst 1355 1368 1356 1379 1397
subst 1355 1356 1350 1366 1398
spec 1209 5 1210
subst 1344 158 1352 1400 1346
subst 1205 1353 1350 1399 1401
subst 1351 1203 1350 1402 1346
* 1369 137
= 1404 1
subst 1405 1356 1350 1366 1379
subst 1202 1368 1350 1406 1385
subst 1202 1350 1203 1403 1407
subst 1202 1203 792 1348 1408
subst 1200 122 203 1011 1409
mp 1182 1198 1410
mp 1180 1011 1411
intro 1412
gen 1413
mp 1177 1179 1414
intro 1415
dne 1416
mp 859 1174 1417
intro 1418
mp 1173 1011 1419
intro 1420
gen 1421
mp 837 1169 1422
intro 1423
dne 1424
mp 862 1011 1425
mp 834 1011 1011
intro 1427
intro 1428
mp 846 1011 1429
intro 1430
dne 1431
= 593 17
imp 1433 89
all 1434
imp 1435 89
spec 1434 1 1011
= 294 17
* 294 203
= 1439 230
* 257 17
* 1441 203
= 1442 1185
= 1441 122
imp 1443 1444
* 768 122
* 1446 203
= 1447 231
= 1446 5
imp 1448 1449
all 1450
spec 239 294 1011
spec 1451 17 1452
spec 1445 1 1453
* 1441 1
= 1455 370
* 1441 137
= 1457 1
* 158 137
* 156 257
= 1460 1
* 1 257
= 1460 1462
refl 1459
law 1464
subst 1463 158 257 1011 1465
subst 1461 1069 792 1343 1466
* 122 137
* 5 1468
= 1 1460
* 1352 137
* 787 1
* 17 593
= 1472 1473
spec 1376 122 1377
spec 1474 137 1475
subst 1463 158 1352 1400 1465
subst 1461 1471 1469 1476 1477
subst 1470 1459 1469 1478 1465
* 5 137
* 1480 122
* 782 137
= 1482 1
* 5 284
* 17 1069
= 1485 70
= 561 1462
spec 66 137 1011
spec 1487 122 1488
refl 1484
law 1490
subst 1486 284 1468 1489 1491
* 782 1
* 17 561
= 1493 1494
spec 1376 137 1377
spec 1495 122 1496
subst 1483 1484 1469 1492 1497
= 1457 1208
spec 1487 5 1488
* 294 122
refl 1501
law 1502
subst 1499 294 1480 1500 1503
subst 1458 1481 1469 1498 1504
subst 1458 1469 1459 1479 1505
subst 1458 1459 792 1467 1506
subst 1456 122 203 1011 1507
mp 1440 1454 1508
mp 1438 1011 1509
intro 1510
gen 1511
mp 1177 1179 1512
intro 1513
dne 1514
mp 530 1437 1515
intro 1516
mp 1436 1011 1517
intro 1518
gen 1519
mp 833 1432 1520
intro 1521
dne 1522
mp 533 1011 1523
= 561 1480
imp 1525 89
all 1526
= 561 1367
imp 1528 89
all 1529
imp 1530 89
* 5 768
= 561 1532
imp 1533 89
all 1534
imp 1535 89
imp 1330 89
= 561 768
imp 1538 89
all 1539
imp 1540 89
v n8
= 59 1542
imp 1543 89
all 1544
imp 1545 89
imp 1322 772
imp 1546 1547
all 1548
imp 1549 89
imp 1541 1550
imp 1551 89
imp 1552 89
imp 1299 1553
imp 1554 89
* 17 1189
= 59 1556
imp 1557 89
all 1558
imp 1559 89
= 59 1369
imp 1561 89
all 1562
imp 1563 89
imp 1564 786
imp 1560 1565
imp 1555 1566
= 994 1542
imp 1568 89
all 1569
imp 1570 89
= 994 1189
imp 1572 89
all 1573
imp 1574 89
v n9
= 59 1576
imp 1577 89
all 1578
imp 1579 89
imp 1546 1322
imp 1580 1581
all 1582
imp 1583 89
imp 1575 1584
imp 1585 89
imp 1586 89
imp 1571 1587
imp 1588 89
* 17 1542
= 59 1590
imp 1591 89
all 1592
imp 1593 89
imp 1560 1564
imp 1594 1595
imp 1589 1596
all 1597
= 370 1576
imp 1599 89
all 1600
imp 1601 89
= 370 1542
imp 1603 89
all 1604
imp 1605 89
v n10
= 59 1607
imp 1608 89
all 1609
imp 1610 89
imp 1580 503
imp 1611 1612
all 1613
imp 1614 89
imp 1606 1615
imp 1616 89
imp 1617 89
imp 1602 1618
imp 1619 89
* 17 1576
= 59 1621
imp 1622 89
all 1623
imp 1624 89
imp 1594 796
imp 1625 1626
imp 1620 1627
all 1628
all 1629
= 370 1607
imp 1631 89
all 1632
imp 1633 89
v n11
= 59 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 773
all 1640
imp 1641 89
imp 767 1642
imp 1643 89
imp 1644 89
imp 1634 1645
imp 1646 89
* 17 1607
= 59 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 797
imp 1647 1653
all 1654
all 1655
all 1656
spec 803 257 1011
spec 1657 137 1658
spec 1630 122 1659
spec 1598 1 1660
spec 1567 137 1661
mp 1537 1662 1011
spec 1361 1 1362
= 1 1273
refl 561
law 1666
subst 1665 561 5 1011 1667
subst 301 561 1462 1664 1668
subst 998 5 1462 1669 1011
mp 1536 1663 1670
spec 1529 1 1011
spec 1487 1 1488
mp 1209 1672 1673
intro 1674
mp 1531 1671 1675
spec 616 1 1011
= 257 203
imp 1678 89
all 1679
imp 1235 89
spec 208 137 1011
mp 1681 1682 1011
= 294 122
= 1439 1185
* 137 203
= 1442 1686
= 1441 137
imp 1687 1688
spec 1451 122 1452
spec 1689 1 1690
= 1455 593
* 1441 768
= 1693 1
* 1069 5
* 1206 17
= 1696 1
* 1230 5
* 1542 1189
* 1699 17
= 1700 1
* 1189 1273
* 1189 17
* 1542 1703
= 1704 1
* 1189 782
* 122 768
* 1542 1707
= 1708 1
* 1703 257
* 1542 122
* 1711 768
= 1712 1360
refl 1710
law 1714
subst 1713 1703 122 1011 1715
* 257 1189
* 17 1717
= 1 1712
= 1712 1
* 1556 257
* 122 1542
* 1722 768
= 1723 1
* 1189 257
* 17 1725
* 1542 768
* 122 1727
= 1728 370
* 1542 1
* 1 1542
= 1730 1731
spec 66 1189 1011
spec 1732 257 1733
refl 1726
law 1735
subst 1729 1725 1717 1734 1736
* 1722 1
* 122 1730
= 1738 1739
* 294 1
* 137 59
= 1741 1742
all 1743
spec 86 17 1011
spec 1744 1189 1745
spec 1740 257 1746
subst 1724 1726 1718 1737 1747
spec 1732 17 1733
subst 1713 1703 1556 1749 1715
subst 1720 1721 1718 1748 1750
subst 1719 1710 1718 1751 1715
* 1711 1
* 1542 370
= 1753 1754
* 1576 5
* 1756 1
* 1576 59
= 1757 1758
all 1759
spec 86 1189 1011
spec 1760 17 1761
spec 1755 257 1762
subst 1719 1710 1706 1763 1715
subst 1709 1710 1721 1750 1764
subst 1709 1721 1726 1747 1765
subst 1709 1726 1718 1737 1766
subst 1709 1718 1710 1752 1767
subst 1709 1710 1349 1716 1768
= 1704 1730
refl 1702
law 1771
subst 1770 1273 782 1011 1772
subst 1705 1706 1349 1769 1773
* 768 1189
* 5 1775
= 1 1704
* 1189 1532
* 1542 1556
= 1779 1
* 5 1230
* 17 1699
= 1782 70
spec 1732 768 1733
refl 1781
law 1785
subst 1783 1230 1775 1784 1786
* 5 1189
* 1788 768
* 1590 1
* 17 1730
= 1790 1791
spec 1376 1189 1377
spec 1792 768 1793
* 1300 768
* 1542 17
* 1796 1189
* 1 1189
= 1797 1798
spec 1732 5 1733
refl 1795
law 1801
subst 1799 1300 1788 1800 1802
= 1 1797
* 1796 1
* 1542 70
= 1805 1806
spec 1760 5 1761
spec 1807 768 1808
subst 1804 1795 1778 1809 1802
subst 1780 1795 1789 1803 1810
subst 1780 1789 1781 1794 1811
subst 1780 1781 1776 1787 1812
* 1189 1
= 1814 1798
spec 66 768 1011
spec 1815 5 1816
subst 1770 1273 1532 1817 1772
subst 1705 1778 1776 1813 1818
subst 1777 1702 1776 1819 1772
* 1775 5
* 1189 1542
* 1822 17
= 1823 1
* 768 1788
* 1189 1590
= 1826 1
* 1532 1189
* 1556 1
* 17 1814
= 1829 1830
spec 1376 768 1377
spec 1831 1189 1832
* 1273 1189
* 1703 1542
= 1835 1731
refl 1834
law 1837
subst 1836 1273 1532 1817 1838
= 1 1835
* 1703 1
* 1189 70
= 1841 1842
* 1542 5
* 1844 1
* 1542 59
= 1845 1846
all 1847
spec 86 768 1011
spec 1848 5 1849
spec 1843 1189 1850
subst 1840 1834 1825 1851 1838
subst 1827 1834 1828 1839 1852
subst 1827 1828 1776 1833 1853
* 768 1300
* 1189 1796
= 1856 1814
refl 1855
law 1858
subst 1857 1300 1788 1800 1859
* 1822 1
* 1189 1730
= 1861 1862
spec 1848 1189 1849
spec 1863 5 1864
subst 1824 1855 1825 1860 1865
subst 1824 1825 1776 1854 1866
= 1700 1093
refl 1698
law 1869
subst 1868 1230 1775 1784 1870
subst 1701 1821 1776 1867 1871
subst 1701 1776 1702 1820 1872
subst 1701 1702 1349 1774 1873
= 1696 1093
imp 1263 1235
+ 1206 1
= 1877 1699
imp 1878 89
imp 1272 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1268 1884
imp 1885 89
imp 1876 1886
imp 1887 89
= 994 1699
imp 1889 89
all 1890
imp 1891 89
* 1576 1542
= 1814 1893
imp 1894 89
all 1895
imp 1896 89
= 768 0
imp 1898 201
= 241 1189
imp 1900 89
all 1901
imp 1902 89
= 7 1542
imp 1904 89
all 1905
imp 1906 89
+ 1300 1
= 1908 1893
imp 1909 89
imp 1907 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1903 1915
imp 1916 89
imp 1899 1917
imp 1918 89
imp 1919 1889
imp 1897 1920
= 1730 17
imp 1922 89
all 1923
imp 1924 89
= 1189 0
imp 1926 201
= 241 1542
imp 1928 89
all 1929
imp 1930 89
= 7 1576
imp 1932 89
all 1933
imp 1934 89
+ 1844 1
= 1936 17
imp 1937 89
imp 1935 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1931 1943
imp 1944 89
imp 1927 1945
imp 1946 89
= 1814 5
imp 1947 1948
imp 1925 1949
all 1950
spec 390 257 1011
spec 1951 1230 1952
spec 1921 137 1953
= 1814 1576
imp 1955 89
all 1956
imp 1957 89
= 1814 1756
imp 1959 89
all 1960
imp 1961 89
imp 1958 1962
= 1730 69
imp 1964 89
all 1965
imp 1966 89
imp 1925 1967
all 1968
spec 398 257 1011
spec 1969 1189 1970
spec 1963 768 1971
mp 1571 1011 1011
intro 1973
intro 1974
mp 1588 1011 1975
intro 1976
dne 1977
mp 1571 1972 1978
mp 1892 1954 1979
mp 1888 1980 1011
refl 1695
law 1982
subst 1875 1069 1230 1981 1983
subst 1697 1698 1349 1874 1984
* 137 257
* 5 1986
= 1 1696
* 1986 5
* 257 768
* 1990 17
= 1991 1
* 137 1367
* 257 1369
= 1994 1
* 1480 257
spec 1495 257 1496
* 294 257
= 1693 1360
refl 1998
law 2000
subst 1999 294 1480 1500 2001
= 1 1693
* 257 70
= 1455 2004
* 1273 1
* 768 59
= 2006 2007
all 2008
spec 86 137 1011
spec 2009 5 2010
spec 2005 257 2011
subst 2003 1998 1993 2012 2001
subst 1995 1998 1996 2002 2013
subst 1995 1996 1987 1997 2014
* 137 559
* 257 1183
= 2017 561
refl 2016
law 2019
subst 2018 559 1367 1382 2020
* 1990 1
* 257 994
= 2022 2023
spec 2009 257 2010
spec 2024 5 2025
subst 1992 2016 1993 2021 2026
subst 1992 1993 1987 2015 2027
spec 1361 137 1362
subst 1875 1069 1986 2029 1983
subst 1697 1989 1987 2028 2030
subst 1988 1695 1987 2031 1983
subst 1694 1996 1987 1997 2002
subst 1694 1987 1695 2032 2033
subst 1694 1695 1349 1985 2034
subst 1692 257 203 1011 2035
mp 1685 1691 2036
mp 1684 1011 2037
intro 2038
gen 2039
mp 1680 1683 2040
intro 2041
dne 2042
mp 371 1677 2043
intro 2044
mp 618 1011 2045
intro 2046
gen 2047
mp 1527 1676 2048
intro 2049
dne 2050
mp 374 1011 2051
intro 2052
gen 2053
mp 865 1011 2054
intro 2055
dne 2056
intro 2057
intro 2058
gen 2059
mp 869 1524 2060
intro 2061
mp 872 1426 2062
intro 2063
mp 875 1011 2064
intro 2065
imp 866 555
imp 998 2067
all 2068
imp 2069 89
imp 862 2070
imp 2071 89
imp 2072 89
imp 866 2073
imp 2074 89
= 1 5
= 816 284
imp 2077 89
imp 814 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 810 2083
imp 2084 89
imp 806 2085
imp 2086 89
= 816 1069
imp 2088 89
imp 814 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 810 2094
imp 2095 89
imp 806 2096
imp 2097 89
imp 2098 201
spec 829 324 1011
spec 2099 1 2100
imp 201 314
* 5 17
+ 2103 1
= 2104 1069
imp 2105 89
imp 251 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 245 2111
imp 2112 89
imp 2102 2113
imp 2114 89
subst 2115 5 0 1011 1011
mp 2087 2101 2116
refl 1
law 2118
subst 2076 1 0 2117 2119
= 370 0
imp 2121 89
all 2122
imp 2123 89
= 48 5
imp 2125 89
all 2126
imp 2127 89
imp 862 2128
imp 866 2129
all 2130
imp 2131 89
imp 2124 2132
imp 2133 89
= 593 0
imp 2135 89
all 2136
imp 2137 89
spec 102 122 1011
mp 2138 1011 2139
spec 102 17 1011
mp 2124 1011 2141
imp 998 862
imp 1295 2143
imp 555 866
imp 1173 2145
all 2146
spec 743 17 1011
spec 2147 137 2148
spec 2144 1 2149
mp 763 1011 1011
intro 2151
intro 2152
mp 780 1011 2153
intro 2154
dne 2155
mp 763 2150 2156
mp 866 2157 1011
subst 408 17 0 1011 2158
intro 2159
intro 2160
gen 2161
mp 2131 2142 2162
intro 2163
mp 2134 2140 2164
intro 2165
subst 2075 0 1 2120 2166
mp 875 1011 2167
intro 2168
mp 1157 2066 2169
intro 2170
dne 2171
intro 2172
intro 2173
gen 2174
gen 2175
gen 2176
gen 2177
mp 881 1156 2178
intro 2179
mp 806 1011 1011
intro 2181
intro 2182
mp 826 1011 2183
intro 2184
dne 2185
refl 0
law 2187
mp 805 2186 2188
intro 2189
gen 2190
gen 2191
mp 830 2180 2192
intro 2193
= 59 1707
imp 2195 89
all 2196
imp 2197 89
= 59 1349
imp 2199 89
all 2200
imp 2201 89
* 137 1189
= 59 2203
imp 2204 89
all 2205
imp 2206 89
* 137 768
= 59 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 408
imp 2207 2213
all 2214
imp 2215 89
imp 2202 2216
imp 2217 89
imp 2218 89
imp 2198 2219
imp 2220 89
imp 2221 89
all 2222
* 257 1542
= 59 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 504
all 2229
imp 2230 89
imp 408 2231
imp 2232 89
imp 2233 89
imp 2207 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
spec 738 1480 1011
spec 2239 1352 2240
= 70 1468
imp 2242 89
all 2243
imp 2244 89
= 370 1349
imp 2246 89
all 2247
imp 2248 89
= 370 1707
imp 2250 89
all 2251
imp 2252 89
mp 2218 1011 1011
intro 2254
intro 2255
mp 2220 1011 2256
intro 2257
dne 2258
mp 2215 1011 1011
intro 2260
intro 2261
mp 2217 2259 2262
intro 2263
dne 2264
spec 2214 17 2265
= 782 782
spec 2251 257 1011
refl 782
law 2269
mp 2267 2268 2270
intro 2271
mp 2253 2266 2272
= 787 787
spec 2247 137 1011
refl 787
law 2276
mp 2274 2275 2277
intro 2278
mp 2249 2273 2279
= 370 1986
imp 2281 89
all 2282
imp 2283 89
= 70 1986
imp 2285 89
all 2286
imp 2287 89
imp 533 862
imp 618 2289
spec 2147 5 2148
spec 2290 1468 2291
= 370 2208
imp 2293 89
all 2294
imp 2295 89
= 370 2203
imp 2297 89
all 2298
imp 2299 89
= 59 1717
imp 2301 89
all 2302
imp 2303 89
imp 2304 499
imp 2228 2305
= 70 2208
imp 2307 89
all 2308
imp 2309 89
all 2306
imp 2311 89
imp 2310 2312
= 70 2203
imp 2314 89
all 2315
imp 2316 89
imp 2313 89
imp 2318 89
imp 2317 2319
mp 2318 1011 1011
intro 2321
intro 2322
mp 2320 1011 2323
intro 2324
dne 2325
mp 2311 1011 1011
intro 2327
intro 2328
mp 2313 2326 2329
intro 2330
dne 2331
spec 2306 17 2332
mp 2300 2333 1011
mp 2296 2334 1011
mp 374 2292 2335
= 59 1990
imp 2337 89
all 2338
imp 2339 89
= 1455 559
imp 2341 89
all 2342
imp 2343 89
imp 555 2344
= 1199 1273
imp 2346 89
all 2347
imp 2348 89
imp 555 2349
all 2350
spec 752 122 1011
spec 2351 1 2352
spec 2345 137 2353
mp 1552 1011 1011
intro 2355
intro 2356
mp 1554 1011 2357
intro 2358
dne 2359
mp 1549 1011 1011
intro 2361
intro 2362
mp 1551 2360 2363
intro 2364
dne 2365
spec 1548 1 2366
= 1741 2203
imp 2368 89
all 2369
imp 2370 89
imp 690 89
imp 2344 555
imp 1681 2373
imp 1263 89
imp 2349 555
imp 2375 2376
all 2377
spec 758 122 1011
spec 2378 1 2379
spec 2374 768 2380
mp 2372 2381 1011
= 1 294
refl 370
law 2384
subst 2383 370 5 1011 2385
mp 2317 1011 1011
intro 2387
intro 2388
mp 2320 1011 2389
intro 2390
dne 2391
subst 2228 5 370 2386 2392
mp 2371 2382 2393
mp 1322 2367 2394
= 1741 2208
imp 2396 89
all 2397
imp 2398 89
spec 2374 257 2380
mp 2372 2400 1011
mp 2310 1011 1011
intro 2402
intro 2403
mp 2313 2326 2404
intro 2405
dne 2406
subst 2304 5 370 2386 2407
mp 2399 2401 2408
mp 772 2395 2409
mp 631 2354 2410
subst 2340 370 5 1011 2411
mp 2288 2336 2412
mp 2284 1011 2413
intro 2414
gen 2415
mp 532 2280 2416
intro 2417
dne 2418
mp 2245 1011 2419
intro 2420
gen 2421
mp 2223 2241 2422
intro 2423
dne 2424
mp 796 1011 2425
intro 2426
= 1 792
* 1 122
= 2429 0
refl 5
law 2431
subst 470 5 0 1011 2432
spec 49 17 1011
subst 2430 0 5 2433 2434
refl 2103
law 2436
subst 2428 2103 0 2435 2437
spec 102 1 1011
subst 555 0 2103 2438 2439
mp 796 1011 2440
intro 2441
mp 1157 2427 2442
intro 2443
dne 2444
intro 2445
intro 2446
intro 2447
gen 2448
gen 2449
gen 2450
gen 2451
gen 2452
mp 804 2194 2453
intro 2454
spec 372 1 1011
= 137 203
imp 2457 89
all 2458
spec 208 122 1011
mp 2372 2460 1011
= 158 17
* 158 203
= 2463 230
* 156 203
= 2465 1185
= 156 122
imp 2466 2467
* 982 203
= 2469 231
= 982 5
imp 2470 2471
all 2472
spec 239 158 1011
spec 2473 17 2474
spec 2468 1 2475
* 156 1
= 2477 370
* 284 5
* 1069 17
= 2480 1
spec 1487 17 1488
subst 2481 156 787 2482 1011
= 1 2480
* 1468 5
* 1986 17
= 2486 1
* 122 1480
* 137 782
= 2489 1
* 137 70
= 2477 2491
* 559 1
* 257 59
= 2493 2494
all 2495
spec 86 122 1011
spec 2496 5 2497
spec 2492 137 2498
subst 1470 1459 2488 2499 1465
subst 2490 1459 1471 1477 2500
subst 2490 1471 1469 1476 2501
* 122 294
* 137 1441
= 2504 593
refl 2503
law 2506
subst 2505 294 1480 1500 2507
* 1986 1
* 137 561
= 2509 2510
spec 2496 137 2497
spec 2511 5 2512
subst 2487 2503 2488 2508 2513
subst 2487 2488 1469 2502 2514
= 2480 1093
refl 2479
law 2517
subst 2516 284 1468 1489 2518
subst 2481 2485 1469 2515 2519
subst 2484 2479 1469 2520 2518
subst 1461 1469 2479 2521 1478
subst 1461 2479 787 2483 2522
subst 2478 137 203 1011 2523
mp 2464 2476 2524
mp 2462 1011 2525
intro 2526
gen 2527
mp 2459 2461 2528
intro 2529
dne 2530
mp 386 2456 2531
intro 2532
mp 374 1011 2533
intro 2534
gen 2535
mp 748 1011 2536
intro 2537
dne 2538
intro 2539
intro 2540
gen 2541
gen 2542
gen 2543
mp 759 2455 2544
intro 2545
* 284 1
= 2547 156
imp 2548 89
all 2549
imp 2550 89
spec 2549 1 1011
= 2479 1
* 122 70
* 137 158
= 2555 593
refl 2554
law 2557
subst 2556 70 5 1011 2558
* 1 792
= 1 2555
= 2555 1
* 122 1093
* 137 1352
= 2564 1
* 1 324
= 1484 59
refl 2566
law 2568
subst 2567 324 792 1211 2569
* 2429 17
* 1480 1
* 5 593
= 2572 2573
spec 86 1 1011
spec 85 122 2575
spec 2574 17 2576
* 370 17
= 1501 2429
spec 1209 1 1210
refl 2578
law 2581
subst 2579 370 2429 2580 2582
= 1 1501
spec 2496 1 2497
spec 1743 17 2585
subst 2584 2578 2563 2586 2582
subst 2565 2578 2571 2583 2587
subst 2565 2571 2566 2577 2588
subst 2565 2566 2560 2570 2589
= 370 2429
spec 66 17 1011
spec 2591 1 2592
subst 2556 70 1093 2593 2558
subst 2562 2563 2560 2590 2594
subst 2561 2554 2560 2595 2558
* 792 1
= 2485 1
* 17 2429
= 2488 1
* 1093 122
* 1352 1
* 5 370
= 2602 2603
spec 85 17 2575
spec 2604 122 2605
* 70 122
= 1459 1208
refl 2607
law 2609
subst 2608 70 1093 2593 2610
= 1 1459
spec 1744 1 1745
spec 1375 122 2613
subst 2612 2607 2599 2614 2610
subst 2600 2607 2601 2611 2615
subst 2600 2601 2560 2606 2616
* 17 370
= 2503 370
refl 2618
law 2620
subst 2619 370 2429 2580 2621
* 1468 1
* 122 593
= 2623 2624
spec 1744 122 1745
spec 2625 1 2626
subst 2598 2618 2599 2622 2627
subst 2598 2599 2560 2617 2628
= 2479 64
refl 745
law 2631
subst 2630 324 792 1211 2632
subst 2553 2597 2560 2629 2633
subst 2553 2560 2554 2596 2634
subst 2553 2554 158 2559 2635
mp 746 2552 2636
intro 2637
mp 2551 1011 2638
intro 2639
gen 2640
mp 554 1011 2641
intro 2642
dne 2643
intro 2644
gen 2645
gen 2646
gen 2647
mp 753 2546 2648
intro 2649
= 561 122
imp 2651 89
all 2652
imp 2653 89
= 1742 17
spec 2652 59 1011
* 257 69
= 2657 1
* 1441 5
= 2659 1
= 2659 64
refl 1741
law 2662
subst 2661 294 122 1011 2663
subst 2660 370 17 1011 2664
= 1 2659
spec 2005 1 2011
subst 2666 1741 1742 2667 2663
subst 2658 1741 17 2665 2668
mp 2655 2656 2669
intro 2670
mp 2654 1011 2671
intro 2672
gen 2673
mp 373 1011 2674
intro 2675
dne 2676
mp 1436 1011 2677
intro 2678
gen 2679
mp 373 1011 2680
intro 2681
dne 2682
intro 2683
intro 2684
gen 2685
gen 2686
gen 2687
mp 744 2650 2688
intro 2689
= 25 17
imp 2691 89
all 2692
imp 2693 89
= 123 122
imp 2695 89
all 2696
imp 2697 89
imp 631 504
all 2699
imp 2700 89
imp 408 2701
imp 2702 89
imp 2703 89
imp 503 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2698 2709
= 25 137
imp 2711 89
all 2712
imp 2713 89
imp 2714 733
all 2715
spec 736 5 1011
spec 2716 5 2717
spec 2710 1 2718
spec 107 5 1011
mp 2694 2719 2720
gen 2721
gen 2722
mp 739 2690 2723
intro 2724
= 25 278
imp 2726 89
all 2727
imp 2728 89
imp 2729 733
all 2730
all 2731
imp 736 2732
all 2733
= 25 0
imp 2735 89
all 2736
imp 2737 89
imp 2738 733
all 2739
all 2740
ind 736
imp 499 409
all 2743
imp 2744 89
imp 92 2745
imp 2746 89
imp 2747 89
imp 408 2748
imp 2749 89
spec 731 1 1011
= 70 17
imp 2752 89
all 2753
imp 2754 89
imp 499 499
imp 408 2756
all 2757
imp 2758 89
imp 2755 2759
imp 2760 89
imp 2761 89
imp 555 2762
imp 2763 89
spec 403 5 1011
mp 2738 2765 1011
subst 470 5 0 2766 2432
spec 417 1 1011
subst 2764 0 5 2767 2768
mp 2750 2751 2769
intro 2770
intro 2771
gen 2772
gen 2773
mp 2741 2742 2774
imp 313 2076
= 453 17
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 359 2781
imp 2782 89
imp 319 2783
imp 2784 89
imp 2776 2785
imp 2786 89
imp 2787 89
all 2788
spec 491 1 1011
spec 490 5 2790
imp 720 89
all 2792
imp 2793 89
imp 648 89
all 2795
= 8 137
imp 2797 89
all 2798
imp 2799 89
= 25 257
imp 2801 89
all 2802
imp 2803 89
imp 2804 733
= 25 768
imp 2806 89
all 2807
imp 2808 89
imp 2809 733
all 2810
spec 2811 1 1011
spec 2805 17 2812
= 7 255
imp 2814 89
all 2815
imp 2816 89
spec 494 1 1011
spec 493 122 2818
= 123 255
imp 2820 89
all 2821
imp 2822 89
= 138 5
imp 2824 89
all 2825
imp 2826 89
imp 2827 196
imp 700 2828
= 279 17
imp 2830 89
all 2831
imp 2832 89
= 279 5
imp 2834 89
all 2835
imp 2836 89
imp 118 2837
imp 2833 2838
all 2839
spec 135 203 1011
spec 2840 17 2841
spec 2829 278 2842
mp 2784 1011 1011
intro 2844
intro 2845
mp 2786 1011 2846
intro 2847
dne 2848
= 0 17
imp 2850 89
= 2 122
imp 2852 89
all 2853
imp 2854 89
= 0 1
imp 2856 89
imp 2857 245
imp 112 2858
spec 220 0 1011
spec 2859 17 2860
spec 112 17 1011
mp 2855 2861 2862
subst 201 0 17 1011 2188
mp 313 1011 2864
intro 2865
mp 2851 2863 2866
mp 319 2849 2867
mp 359 1011 1011
intro 2869
intro 2870
mp 2782 2868 2871
intro 2872
dne 2873
mp 359 2843 2874
mp 2823 2875 1011
mp 2817 2819 2876
mp 2800 2813 2877
imp 772 632
all 2879
imp 2880 89
imp 503 2881
imp 2882 89
imp 2883 89
imp 631 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
spec 2887 1 1011
= 17 122
imp 1235 2891
+ 561 122
= 2893 137
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 283 2898
imp 2899 89
imp 1240 2900
imp 2901 89
imp 2892 2902
imp 2903 89
imp 772 408
imp 503 2905
all 2906
imp 2907 89
imp 631 2908
imp 2909 89
imp 2910 89
imp 499 2911
imp 2912 89
imp 2913 2886
imp 2904 2914
= 5 137
imp 1263 2916
= 179 768
imp 2918 89
all 2919
imp 2920 89
+ 994 17
= 2922 257
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 1268 2929
imp 2930 89
imp 2917 2931
imp 2932 89
imp 1322 408
imp 499 2934
all 2935
imp 2936 89
imp 772 2937
imp 2938 89
imp 2939 89
imp 408 2940
imp 2941 89
imp 1322 2905
all 2943
imp 2944 89
imp 631 2945
imp 2946 89
imp 2947 89
imp 772 2948
imp 2949 89
imp 2942 2950
imp 2933 2951
all 2952
imp 1898 691
= 179 1189
imp 2955 89
all 2956
imp 2957 89
+ 1814 17
= 2959 122
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 1903 2966
imp 2967 89
imp 2954 2968
imp 2969 89
imp 1546 408
imp 499 2971
all 2972
imp 2973 89
imp 1322 2974
imp 2975 89
imp 2976 89
imp 408 2977
imp 2978 89
imp 1546 513
all 2980
imp 2981 89
imp 499 2982
imp 2983 89
imp 2984 89
imp 1322 2985
imp 2986 89
imp 2979 2987
imp 2970 2988
all 2989
all 2990
spec 725 122 1011
spec 2991 17 2992
spec 2953 5 2993
spec 2915 1 2994
mp 712 2995 1011
mp 648 2996 1011
mp 720 2890 2997
intro 2998
mp 2889 1011 2999
intro 3000
gen 3001
mp 2796 2878 3002
intro 3003
dne 3004
mp 2794 1011 3005
intro 3006
gen 3007
mp 2789 2791 3008
intro 3009
dne 3010
mp 733 1011 3011
intro 3012
subst 2764 0 5 2433 2768
mp 2750 2751 3014
intro 3015
mp 733 1011 3016
intro 3017
mp 1157 3013 3018
intro 3019
dne 3020
intro 3021
gen 3022
gen 3023
intro 3024
gen 3025
mp 2734 2775 3026
mp 737 2725 3027
intro 3028
imp 631 2905
all 3030
imp 3031 89
imp 631 3032
imp 3033 89
imp 3034 89
imp 503 3035
imp 3036 89
imp 3037 2886
imp 772 504
all 3039
imp 3040 89
imp 408 3041
imp 3042 89
imp 3043 89
imp 631 3044
imp 3045 89
imp 499 2905
all 3047
imp 3048 89
imp 631 3049
imp 3050 89
imp 3051 89
imp 408 3052
imp 3053 89
imp 3046 3054
all 3055
spec 524 17 1011
spec 3056 122 3057
spec 3038 1 3058
+ 137 561
= 570 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
+ 137 1273
+ 257 994
= 3068 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 2913 3037
imp 3076 3077
+ 257 1300
+ 122 1814
= 3079 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 631 2934
all 3088
imp 3089 89
imp 772 3090
imp 3091 89
imp 3092 89
imp 503 3093
imp 3094 89
imp 3095 2942
imp 3087 3096
all 3097
+ 137 1844
+ 122 1730
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 503 2971
all 3108
imp 3109 89
imp 1322 3110
imp 3111 89
imp 3112 89
imp 499 3113
imp 3114 89
imp 3115 2979
imp 3107 3116
all 3117
all 3118
spec 653 122 1011
spec 3119 5 3120
spec 3098 17 3121
spec 3078 1 3122
imp 1235 451
+ 561 5
= 3125 137
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 293 3130
imp 3131 89
imp 1240 3132
imp 3133 89
imp 3124 3134
imp 3135 89
+ 17 1273
= 3137 3069
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3136 3144
= 1 137
imp 314 3146
= 476 257
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 251 3152
imp 3153 89
imp 475 3154
imp 3155 89
imp 3147 3156
imp 3157 89
+ 768 370
= 544 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3158 3166
all 3167
spec 688 17 1011
spec 3168 122 3169
spec 3145 5 3170
mp 712 3171 1011
mp 3067 3123 3172
mp 648 3173 1011
mp 640 3059 3174
intro 3175
intro 3176
gen 3177
gen 3178
gen 3179
gen 3180
mp 726 3029 3181
intro 3182
imp 349 89
all 3184
= 360 257
imp 3186 89
imp 359 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 475 3192
imp 3193 89
imp 655 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
spec 663 17 1011
spec 3199 5 3200
+ 257 593
= 592 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
spec 3207 1 1011
+ 5 70
* 17 0
+ 122 3212
= 3211 3213
spec 680 0 1011
= 544 1
+ 158 17
= 3217 1
* 122 0
+ 137 3219
= 1 3220
= 3220 1
+ 122 0
add0 122
law 3224
= 3220 138
mul0 17
law 3227
refl 3213
law 3229
subst 3226 3212 0 3228 3230
subst 3222 3223 122 3225 3231
subst 3221 3213 122 3232 3230
= 5 122
imp 313 3234
= 179 122
imp 3236 89
all 3237
imp 3238 89
+ 370 17
= 3240 137
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 319 3247
imp 3248 89
imp 3235 3249
imp 3250 89
imp 690 314
= 157 257
imp 3253 89
imp 293 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 696 3259
imp 3260 89
imp 3252 3261
imp 3262 89
imp 690 3146
+ 593 5
= 3265 257
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 323 3270
imp 3271 89
imp 696 3272
imp 3273 89
imp 3264 3274
imp 3275 89
imp 3276 339
imp 3263 3277
imp 1235 314
+ 1441 1
= 3280 768
imp 3281 89
imp 1244 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1240 3287
imp 3288 89
imp 3279 3289
imp 3290 89
= 1 257
imp 1235 3292
= 3125 768
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 293 3298
imp 3299 89
imp 1240 3300
imp 3301 89
imp 3293 3302
imp 3303 89
imp 3304 296
imp 3291 3305
all 3306
= 325 1189
imp 3308 89
imp 323 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 319 3314
imp 3315 89
imp 315 3316
imp 3317 89
= 1 768
imp 313 3319
= 453 1189
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 359 3325
imp 3326 89
imp 319 3327
imp 3328 89
imp 3320 3329
imp 3330 89
= 360 768
imp 3331 3332
imp 3318 3333
all 3334
all 3335
spec 676 122 1011
spec 3336 17 3337
spec 3307 1 3338
spec 3278 5 3339
mp 349 3340 1011
mp 3251 3341 1011
subst 3218 122 3213 3233 3342
+ 1093 5
= 1 3217
= 3217 42
refl 476
law 3347
subst 3346 70 1093 2593 3348
subst 3345 476 3344 3349 3348
+ 5 1093
= 25 42
spec 15 5 1011
spec 3352 1093 3353
= 544 25
refl 3211
law 3356
subst 3355 70 1093 2593 3357
subst 3216 3351 3344 3354 3358
subst 3216 3344 476 3350 3359
subst 3216 476 3213 3343 3360
mp 3214 3215 3361
intro 3362
mp 682 3210 3363
intro 3364
mp 3209 1011 3365
intro 3366
gen 3367
mp 3185 3201 3368
intro 3369
dne 3370
intro 3371
gen 3372
gen 3373
gen 3374
mp 689 3183 3375
intro 3376
= 1214 257
imp 3378 89
imp 293 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 696 3384
imp 3385 89
imp 1213 3386
imp 3387 89
imp 3276 329
imp 3388 3389
imp 696 3390
imp 3304 299
imp 3291 3392
imp 1240 3393
all 3394
imp 3332 89
imp 359 3396
imp 3397 89
imp 3331 3398
imp 3318 3399
imp 319 3400
all 3401
all 3402
spec 670 122 1011
spec 3403 17 3404
spec 3395 5 3405
spec 3391 1 3406
mp 319 3407 2867
mp 336 3408 1011
mp 464 3409 1011
mp 361 1011 1011
intro 3411
intro 3412
mp 363 3410 3413
intro 3414
dne 3415
mp 361 1011 3416
intro 3417
+ 324 5
= 3419 1
mp 452 1011 1011
intro 3421
intro 3422
mp 463 1011 3423
intro 3424
dne 3425
mp 313 3426 1011
spec 3 1 1011
= 3419 13
= 324 1
spec 49 5 1011
= 324 1093
refl 69
law 3433
subst 3432 17 0 1011 3434
subst 3430 815 0 3431 3435
refl 360
law 3437
subst 3429 69 0 3436 3438
subst 3420 2 1 3428 3439
subst 3420 1 122 3427 3440
mp 361 1011 3441
intro 3442
mp 754 3418 3443
intro 3444
dne 3445
intro 3446
intro 3447
gen 3448
gen 3449
gen 3450
gen 3451
mp 677 3377 3452
intro 3453
mp 333 1011 1011
intro 3455
intro 3456
mp 335 1011 3457
intro 3458
dne 3459
mp 319 3460 1011
= 3419 137
imp 3462 89
imp 700 3463
imp 3464 89
= 701 257
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 700 3470
imp 3471 89
imp 283 3467
imp 3473 89
+ 1069 1
= 3475 768
imp 3476 89
imp 1244 3477
imp 3478 89
= 122 1
imp 691 89
imp 3480 3481
= 179 257
imp 3483 89
all 3484
imp 3485 89
+ 284 5
= 3487 257
imp 3488 89
imp 3486 3489
imp 3490 89
= 279 768
imp 3492 89
all 3493
imp 3494 89
+ 1069 17
= 3496 768
imp 3497 89
imp 3495 3498
imp 3499 89
= 1245 768
imp 3501 89
imp 1244 3502
imp 3503 89
= 137 5
imp 3505 302
imp 3506 89
imp 3504 3507
imp 3500 3508
= 256 1189
imp 3510 89
all 3511
imp 3512 89
+ 1206 122
= 3514 1189
imp 3515 89
imp 3513 3516
imp 3517 89
= 1274 1189
imp 3519 89
imp 1272 3520
imp 3521 89
= 257 5
imp 3480 89
imp 3523 3524
imp 3525 89
imp 3522 3526
imp 3518 3527
all 3528
= 279 1542
imp 3530 89
all 3531
imp 3532 89
+ 1230 17
= 3534 1542
imp 3535 89
imp 3533 3536
imp 3537 89
= 1908 1542
imp 3539 89
imp 1907 3540
imp 3541 89
= 768 5
imp 3543 302
imp 3544 89
imp 3542 3545
imp 3538 3546
all 3547
all 3548
= 279 1576
imp 3550 89
all 3551
imp 3552 89
+ 1711 17
= 3554 1576
imp 3555 89
imp 3553 3556
imp 3557 89
= 1936 1576
imp 3559 89
imp 1935 3560
imp 3561 89
imp 3562 304
imp 3558 3563
all 3564
all 3565
all 3566
= 285 1607
imp 3568 89
imp 283 3569
imp 3570 89
= 295 1607
imp 3572 89
imp 293 3573
imp 3574 89
imp 3575 304
imp 3571 3576
all 3577
all 3578
all 3579
all 3580
spec 311 257 1011
spec 3581 137 3582
spec 3567 122 3583
spec 3549 5 3584
spec 3529 1 3585
spec 3509 17 3586
mp 3491 3587 1011
mp 3474 3588 1011
mp 691 1011 1011
intro 3590
intro 3591
mp 3482 3589 3592
intro 3593
dne 3594
subst 3479 5 17 3595 1011
intro 3596
mp 283 1011 1011
mp 3466 3598 1011
intro 3599
mp 3474 3597 3600
mp 289 1011 3601
intro 3602
gen 3603
mp 3468 1011 3604
intro 3605
dne 3606
intro 3607
mp 3469 1011 1011
intro 3609
intro 3610
mp 3471 1011 3611
intro 3612
dne 3613
mp 3469 3608 3614
intro 3615
mp 700 1011 1011
intro 3617
intro 3618
mp 3471 1011 3619
intro 3620
dne 3621
mp 700 3616 3622
intro 3623
imp 690 2916
imp 696 3472
imp 3626 89
imp 3625 3627
mp 3626 1011 1011
intro 3629
intro 3630
mp 3628 1011 3631
intro 3632
dne 3633
mp 696 3634 1011
mp 3472 3624 3635
intro 3636
mp 326 1011 1011
intro 3638
intro 3639
mp 328 1011 3640
intro 3641
dne 3642
mp 326 3637 3643
intro 3644
mp 323 1011 1011
intro 3646
intro 3647
mp 328 1011 3648
intro 3649
dne 3650
mp 323 3645 3651
intro 3652
mp 329 3653 1011
mp 3465 1011 3654
intro 3655
gen 3656
mp 331 3461 3657
intro 3658
dne 3659
intro 3660
intro 3661
intro 3662
gen 3663
gen 3664
gen 3665
gen 3666
mp 671 3454 3667
intro 3668
= 360 137
imp 3670 89
imp 359 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 245 3679
spec 449 5 1011
spec 3680 1 3681
spec 2859 1 2860
spec 112 1 1011
mp 112 3683 3684
subst 201 0 1 1011 2188
mp 201 1011 3686
intro 3687
mp 2857 3685 3688
mp 245 3682 3689
imp 3185 89
imp 690 201
imp 299 89
all 3693
imp 3694 89
imp 696 3695
imp 3696 89
imp 3692 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
spec 3700 5 1011
imp 329 3388
imp 299 3291
all 3705
imp 3398 3318
all 3707
all 3708
spec 368 122 1011
spec 3709 17 3710
spec 3706 5 3711
spec 3704 1 3712
mp 364 3713 1011
mp 336 3703 3714
intro 3715
mp 3702 1011 3716
intro 3717
gen 3718
mp 443 1011 3719
intro 3720
dne 3721
mp 3691 1011 3722
intro 3723
gen 3724
mp 446 3690 3725
intro 3726
dne 3727
mp 662 1011 3728
intro 3729
imp 201 805
* 5 0
+ 3732 1
= 3733 17
imp 3734 89
imp 251 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 245 3740
imp 3741 89
imp 3731 3742
imp 3743 89
spec 660 0 1011
intro 2188
mp 3731 1011 3746
imp 245 2857
spec 199 0 1011
spec 3748 1 3749
mp 245 3750 1011
subst 2076 1 0 1011 2119
mp 2856 3751 3752
intro 3753
dne 3754
intro 3755
mp 3741 3747 3756
intro 3757
mp 3744 3745 3758
intro 3759
mp 662 1011 3760
intro 3761
mp 202 3730 3762
intro 3763
dne 3764
gen 3765
gen 3766
mp 664 3669 3767
intro 3768
+ 122 69
+ 0 70
= 3770 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
spec 557 1 1011
spec 556 5 3779
+ 137 69
= 3781 3771
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
+ 137 70
= 3770 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 137 158
+ 257 370
= 3797 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
+ 257 158
+ 17 370
= 3806 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
= 3797 3807
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3814 3821
imp 3805 3822
+ 257 294
= 3824 603
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
= 3824 594
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 601 3838
imp 3831 3839
all 3840
spec 590 1 1011
spec 589 5 3842
spec 3841 17 3843
spec 3823 0 3844
+ 122 70
= 3781 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
= 544 3798
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3814 3860
spec 613 1 1011
spec 612 17 3862
spec 3861 5 3863
+ 257 1273
+ 17 994
= 3865 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 3814
imp 973 3874
= 370 768
imp 3876 89
all 3877
imp 3878 89
+ 122 1300
+ 17 1814
= 3880 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 601
imp 3879 3889
all 3890
spec 623 1 1011
spec 622 122 3892
spec 3891 17 3893
spec 3875 5 3894
mp 637 1011 1011
intro 3896
intro 3897
mp 639 1011 3898
intro 3899
dne 3900
mp 503 1011 1011
intro 3902
intro 3903
mp 636 3901 3904
intro 3905
dne 3906
mp 503 3895 3907
mp 569 3908 1011
mp 3853 3864 3909
mp 3796 3845 3910
spec 626 1 1011
spec 625 17 3912
mp 499 1011 1011
intro 3914
intro 3915
mp 639 1011 3916
intro 3917
dne 3918
mp 499 3913 3919
mp 3788 3911 3920
mp 3778 3780 3921
mp 408 1011 3922
mp 503 1011 3907
imp 772 499
imp 631 3925
all 3926
imp 3927 89
imp 973 3928
imp 3929 89
imp 3930 89
imp 834 3931
mp 3930 1011 1011
intro 3933
intro 3934
mp 3932 1011 3935
intro 3936
dne 3937
mp 3927 1011 1011
intro 3939
intro 3940
mp 3929 3938 3941
intro 3942
dne 3943
spec 3926 1 3944
+ 257 69
= 3946 3771
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
spec 556 122 3779
= 3946 3789
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
+ 768 158
= 3962 3798
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
= 3962 3807
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3814 3976
imp 3969 3977
+ 1189 294
= 3979 603
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 3979 594
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 601 3993
imp 3986 3994
all 3995
spec 589 122 3842
spec 3996 17 3997
spec 3978 0 3998
+ 257 70
= 3781 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
spec 3861 122 3863
= 70 768
imp 4009 89
all 4010
imp 4011 89
= 3079 3881
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 3814
imp 4012 4020
= 370 1189
imp 4022 89
all 4023
imp 4024 89
+ 122 1844
+ 17 1730
= 4026 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 601
imp 4025 4035
all 4036
spec 622 137 3892
spec 4037 17 4038
spec 4021 122 4039
mp 631 4040 1011
+ 137 994
= 3865 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
+ 768 1300
= 4050 3881
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
+ 17 1300
+ 768 1814
= 4058 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4057 4066
+ 17 1844
= 4068 3100
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4034 4075
all 4076
spec 613 137 1011
spec 4077 122 4078
spec 4067 17 4079
mp 4049 4080 1011
mp 3076 4041 4081
mp 4007 4008 4082
mp 3961 3999 4083
mp 499 3913 1011
mp 3788 4084 4085
mp 3953 3954 4086
mp 503 3945 4087
mp 631 4088 1011
intro 4089
intro 4090
gen 4091
mp 642 3924 4092
intro 4093
mp 645 3923 4094
intro 4095
intro 4096
intro 4097
gen 4098
gen 4099
gen 4100
gen 4101
mp 654 3769 4102
intro 4103
+ 0 593
= 592 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
+ 17 3219
= 4113 545
imp 4114 89
all 4115
imp 4116 89
spec 4110 0 1011
+ 5 3212
= 4119 3771
spec 4115 1 1011
= 4113 1
= 158 1
+ 0 158
= 1 4124
= 4124 1
+ 0 1093
spec 3 1093 1011
= 4124 2
refl 3771
law 4130
subst 4129 70 1093 2593 4131
subst 4126 4127 1093 4128 4132
subst 4125 3771 1093 4133 4131
subst 4123 1093 3771 4134 2593
= 1 158
refl 70
law 4137
subst 4136 70 5 1011 4138
subst 301 70 3771 4135 4139
+ 5 0
add0 5
law 4142
= 4113 25
refl 4119
law 4145
subst 4144 3212 0 3228 4146
subst 4122 4141 5 4143 4147
subst 4122 5 3771 4140 4148
mp 4120 4121 4149
intro 4150
mp 4117 4118 4151
intro 4152
mp 4112 1011 4153
intro 4154
gen 4155
mp 554 1011 4156
intro 4157
dne 4158
intro 4159
gen 4160
gen 4161
mp 627 4104 4162
intro 4163
+ 122 994
= 3068 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
+ 137 1814
= 3079 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 768 1844
+ 257 1730
= 4181 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
* 1189 324
+ 257 4190
= 4191 4173
imp 4192 89
all 4193
imp 4194 89
spec 4187 69 1011
* 768 69
+ 137 4197
+ 122 1387
= 4198 4199
spec 4193 70 1011
= 4191 1
* 1183 5
+ 137 4203
* 1190 17
+ 257 4205
= 4206 1
+ 257 1183
= 4208 1
= 3068 1
+ 122 1199
* 1190 5
+ 137 4212
= 4213 1
* 1 1369
+ 4215 122
* 1189 158
+ 137 4217
= 1 4218
= 4218 1
+ 122 4215
+ 1 137
= 138 4222
spec 15 122 1011
spec 4223 4215 4224
= 4218 138
= 4217 1
* 768 1093
* 1189 1352
= 4229 1
* 1 1183
* 5 1190
= 4232 59
spec 1815 17 1816
refl 4231
law 4235
subst 4233 1183 1369 4234 4236
* 1360 17
* 1788 1
* 5 1814
= 4239 4240
spec 85 768 2575
spec 4241 17 4242
* 994 17
* 1300 122
= 4245 2429
spec 1815 1 1816
refl 4244
law 4248
subst 4246 994 1360 4247 4249
= 1 4245
spec 1848 1 1849
spec 1391 17 4252
subst 4251 4244 4228 4253 4249
subst 4230 4244 4238 4250 4254
subst 4230 4238 4231 4243 4255
subst 4230 4231 4215 4237 4256
= 4217 1814
refl 1387
law 4259
subst 4258 70 1093 2593 4260
subst 4227 4228 4215 4257 4261
refl 4199
law 4263
subst 4226 1387 4215 4262 4264
subst 4220 4221 4216 4225 4265
subst 4219 4199 4216 4266 4264
= 4213 138
= 4212 1
* 122 1189
* 4270 5
= 4271 1
* 17 1360
* 122 1788
= 4274 1
* 1093 768
spec 2604 768 2605
* 70 768
* 158 1189
= 4279 1798
refl 4278
law 4281
subst 4280 70 1093 2593 4282
= 1 4279
spec 1375 768 2613
subst 4284 4278 4273 4285 4282
subst 4275 4278 4276 4283 4286
subst 4275 4276 4215 4277 4287
* 122 1300
= 4289 370
refl 1371
law 4291
subst 4290 994 1360 4247 4292
* 4270 1
* 122 1814
= 4294 4295
spec 1744 768 1745
spec 4296 1 4297
subst 4272 1371 4273 4293 4298
subst 4272 4273 4215 4288 4299
= 4212 64
refl 1199
law 4302
subst 4301 1183 1369 4234 4303
subst 4269 1370 4215 4300 4304
refl 4211
law 4306
subst 4268 1199 4215 4305 4307
subst 4214 4221 4216 4225 4308
subst 4214 4216 4199 4267 4309
+ 137 64
= 3068 4311
= 1 1190
refl 1183
law 4314
subst 4313 1183 257 1011 4315
refl 562
law 4317
subst 4312 257 1183 4316 4318
subst 4210 4211 4199 4310 4319
subst 4209 562 4199 4320 1011
+ 257 1093
= 4206 4322
refl 4204
law 4324
subst 4323 1183 257 1011 4325
subst 4207 560 4199 4321 4326
* 5 1369
+ 4328 137
= 1 4206
+ 137 4328
+ 257 1
+ 1 257
= 4332 4333
spec 15 137 1011
spec 4334 4328 4335
= 4206 4332
= 4205 1
* 1369 5
* 4270 17
= 4340 1
* 17 1532
* 122 1556
= 4343 1
* 2103 768
= 2597 2618
spec 1376 17 1377
spec 4346 768 4347
* 69 768
* 324 1189
= 4350 1798
spec 2591 5 2592
refl 4349
law 4353
subst 4351 69 2103 4352 4354
= 1 4350
= 745 2554
spec 1744 5 1745
spec 4357 768 4358
subst 4356 4349 4342 4359 4354
subst 4344 4349 4345 4355 4360
subst 4344 4345 4328 4348 4361
* 17 1273
* 122 1703
= 4364 370
refl 4363
law 4366
subst 4365 1273 1532 1817 4367
spec 4296 5 4297
subst 4341 4363 4342 4368 4369
subst 4341 4342 4328 4362 4370
= 4205 1093
refl 4203
law 4373
subst 4372 1183 1369 4234 4374
subst 4338 4339 4328 4371 4375
subst 4337 4203 4328 4376 4325
subst 4207 4331 4329 4336 4377
subst 4330 4204 4329 4378 4325
= 4191 4332
= 4190 1
* 768 2103
* 1189 792
= 4383 1
* 5 1183
* 17 1190
= 4386 70
refl 4385
law 4388
subst 4387 1183 1369 4234 4389
* 1532 17
spec 1831 17 1832
* 1273 17
* 1703 122
= 4394 2429
refl 4393
law 4396
subst 4395 1273 1532 1817 4397
= 1 4394
spec 1843 17 1850
subst 4399 4393 4382 4400 4397
subst 4384 4393 4391 4398 4401
subst 4384 4391 4385 4392 4402
subst 4384 4385 4328 4390 4403
= 4190 1814
refl 4197
law 4406
subst 4405 69 2103 4352 4407
subst 4381 4382 4328 4404 4408
refl 4198
law 4410
subst 4380 4197 4328 4409 4411
subst 4202 4331 4329 4336 4412
subst 4202 4329 4204 4379 4413
subst 4202 4204 4199 4327 4414
mp 4200 4201 4415
intro 4416
mp 4195 4196 4417
intro 4418
mp 4189 1011 4419
intro 4420
gen 4421
mp 565 1011 4422
intro 4423
dne 4424
mp 4180 1011 4425
intro 4426
gen 4427
mp 568 1011 4428
intro 4429
dne 4430
mp 4172 1011 4431
intro 4432
gen 4433
mp 617 1011 4434
intro 4435
dne 4436
intro 4437
intro 4438
gen 4439
gen 4440
gen 4441
gen 4442
mp 624 4164 4443
intro 4444
spec 3074 1 1011
= 594 592
spec 3062 5 1011
+ 137 1441
= 1 4449
refl 592
law 4451
subst 4450 592 594 1011 4452
mp 4447 4448 4453
intro 4454
mp 3064 4446 4455
intro 4456
mp 3076 1011 4457
intro 4458
gen 4459
mp 597 1011 4460
intro 4461
dne 4462
mp 3067 1011 4463
intro 4464
gen 4465
mp 600 1011 4466
intro 4467
dne 4468
intro 4469
gen 4470
gen 4471
gen 4472
mp 614 4445 4473
intro 4474
= 3865 4165
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
= 4050 4173
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
+ 1189 1844
= 4490 4182
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
+ 1542 1756
* 1576 1
+ 768 4499
= 4498 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
* 1542 143
+ 1189 4508
= 4509 4182
imp 4510 89
all 4511
imp 4512 89
spec 4505 145 1011
* 1189 145
+ 768 4515
* 1189 25
+ 137 4517
= 4516 4518
spec 4511 25 1011
= 4509 1
+ 768 1190
+ 4522 1300
* 1542 137
+ 1189 4524
+ 4525 1796
= 4526 1
+ 257 1703
+ 4528 1300
+ 768 1711
+ 4530 1796
= 4531 1
+ 3079 1703
+ 768 1796
+ 4534 1711
= 4535 1
+ 4173 1703
+ 257 1844
+ 4538 1711
= 4539 1
+ 1556 137
+ 1798 4541
* 1542 145
+ 257 4543
= 1 4544
= 4544 1
+ 1798 1556
+ 137 4547
* 5 1542
+ 4549 1722
+ 257 4550
= 4551 1
+ 137 1556
+ 1798 4553
+ 257 1722
+ 4549 4555
+ 4549 1
= 4556 4557
spec 4334 1556 4335
refl 4554
law 4560
subst 4558 4553 4541 4559 4561
+ 257 4557
+ 4549 4332
= 4563 4564
+ 768 8
+ 768 1
+ 5 4567
= 4566 4568
all 4569
spec 34 137 1011
spec 4570 1798 4571
spec 4565 1556 4572
subst 4552 4554 4542 4562 4573
= 4544 4332
= 4543 1
* 1189 42
+ 5 122
* 1542 4578
= 4579 1
+ 1814 1703
+ 1844 1711
= 4582 1
+ 1798 1703
+ 4549 1711
= 4585 4557
refl 4584
law 4587
subst 4586 1703 1556 1749 4588
+ 1 1711
= 4582 4590
spec 1732 1 1733
refl 4581
law 4593
subst 4591 1814 1798 4592 4594
subst 4583 4584 4547 4589 4595
* 1542 8
+ 1844 1730
= 4597 4598
* 1576 8
+ 1756 4499
= 4600 4601
all 4602
spec 74 1189 1011
spec 4603 1 4604
spec 4599 17 4605
subst 4580 4581 4547 4596 4606
= 4543 1730
+ 1 122
= 123 4609
spec 15 17 1011
spec 4610 1 4611
refl 4517
law 4613
subst 4608 25 42 4612 4614
subst 4576 4577 4547 4607 4615
refl 4518
law 4617
subst 4575 4517 4547 4616 4618
subst 4546 4548 4542 4574 4619
subst 4545 4518 4542 4620 4618
+ 1798 137
+ 4622 1556
+ 4549 257
+ 4624 1722
= 4625 1
+ 4624 1
= 4627 4564
+ 1621 5
+ 4629 1
+ 1621 8
= 4630 4631
all 4632
spec 23 1798 1011
spec 4633 137 4634
spec 4628 1556 4635
subst 4626 4554 4542 4562 4636
+ 4622 1703
+ 4624 1711
= 4639 4627
refl 4638
law 4641
subst 4640 1703 1556 1749 4642
= 4539 4590
= 4538 1
+ 137 1798
spec 4334 1798 4335
= 4538 4332
refl 4173
law 4649
subst 4648 1814 1798 4592 4650
subst 4645 4646 4622 4647 4651
refl 4537
law 4653
subst 4644 4173 4622 4652 4654
subst 4540 4638 4623 4643 4655
subst 4540 4623 4542 4637 4656
subst 4540 4542 4518 4621 4657
= 4535 4590
refl 4533
law 4660
subst 4659 3079 4173 1011 4661
subst 4536 4537 4518 4658 4662
+ 1556 257
+ 1788 4664
= 1 4535
+ 1788 257
+ 4667 1556
+ 1590 768
+ 4669 1722
= 4670 1
+ 257 1556
+ 1788 4672
+ 768 1722
+ 1590 4674
+ 1590 1
= 4675 4676
+ 1 768
= 4567 4678
spec 15 257 1011
spec 4679 1556 4680
refl 4673
law 4682
subst 4677 4672 4664 4681 4683
+ 4669 1
+ 1590 4567
= 4685 4686
* 122 1576
+ 4688 5
+ 4689 1
+ 4688 8
= 4690 4691
all 4692
spec 23 1788 1011
spec 4693 257 4694
spec 4687 1556 4695
subst 4671 4673 4665 4684 4696
+ 4667 1703
+ 4669 1711
= 4699 4685
refl 4698
law 4701
subst 4700 1703 1556 1749 4702
= 4534 1
+ 257 1788
spec 4679 1788 4680
= 4534 4567
refl 3079
law 4708
subst 4707 1300 1788 1800 4709
subst 4704 4705 4667 4706 4710
subst 4659 3079 4667 4711 4661
subst 4536 4698 4668 4703 4712
subst 4536 4668 4665 4697 4713
subst 4666 4533 4665 4714 4661
+ 4664 1788
+ 1722 768
+ 4717 1590
= 4718 1
+ 1556 4667
+ 1722 4676
+ 1722 1
+ 1590 4722
= 4721 4723
* 137 1576
+ 4725 8
+ 4725 1
+ 5 4727
= 4726 4728
all 4729
spec 34 1556 1011
spec 4730 1788 4731
spec 4724 257 4732
+ 1556 4705
+ 768 1590
+ 1722 4735
= 4736 4722
refl 4734
law 4738
subst 4737 4705 4667 4706 4739
+ 4717 1
+ 1722 4567
= 4741 4742
+ 4725 5
+ 4744 1
= 4745 4726
all 4746
spec 23 1556 1011
spec 4747 257 4748
spec 4743 1788 4749
subst 4719 4734 4720 4740 4750
subst 4719 4720 4665 4733 4751
+ 4664 1300
+ 4717 1796
= 4754 4741
refl 4753
law 4756
subst 4755 1300 1788 1800 4757
+ 1 1796
= 4531 4759
= 4530 1
= 4530 4567
refl 4528
law 4763
subst 4762 1703 1556 1749 4764
subst 4761 4672 4664 4681 4765
refl 4529
law 4767
subst 4760 4528 4664 4766 4768
subst 4532 4753 4716 4758 4769
subst 4532 4716 4665 4752 4770
subst 4532 4665 4533 4715 4771
subst 4532 4533 4518 4663 4772
= 4526 4759
refl 4523
law 4775
subst 4774 4522 4528 1011 4776
subst 4527 4529 4518 4773 4777
+ 4270 768
+ 1788 4779
= 1 4526
+ 4779 1788
* 137 1542
+ 4783 1189
+ 4784 1590
= 4785 1
+ 1788 768
+ 4270 4787
+ 4783 4676
+ 4783 1
+ 1590 4790
= 4789 4791
* 257 1576
+ 4793 8
+ 4793 1
+ 5 4795
= 4794 4796
all 4797
spec 34 4270 1011
spec 4798 1788 4799
spec 4792 768 4800
+ 768 1788
+ 4270 4802
+ 1189 1590
+ 4783 4804
= 4805 4790
+ 1189 1
+ 1 1189
= 4807 4808
spec 15 768 1011
spec 4809 1788 4810
refl 4803
law 4812
subst 4806 4802 4787 4811 4813
+ 4784 1
+ 4783 4807
= 4815 4816
+ 4793 5
+ 4818 1
= 4819 4794
all 4820
spec 23 4270 1011
spec 4821 768 4822
spec 4817 1788 4823
subst 4786 4803 4788 4814 4824
subst 4786 4788 4780 4801 4825
+ 4779 1300
+ 4784 1796
= 4828 4815
refl 4827
law 4830
subst 4829 1300 1788 1800 4831
= 4525 1
+ 768 4270
spec 4809 4270 4810
= 4525 4807
spec 1732 122 1733
refl 4522
law 4838
subst 4836 1190 4270 4837 4839
subst 4833 4834 4779 4835 4840
subst 4774 4522 4779 4841 4776
subst 4527 4827 4782 4832 4842
subst 4527 4782 4780 4826 4843
subst 4781 4523 4780 4844 4776
+ 1788 4270
+ 768 4846
+ 1590 4783
+ 1189 4848
= 4849 1
+ 1788 4834
+ 1189 4783
+ 1590 4852
= 4853 4676
refl 4851
law 4855
subst 4854 4834 4779 4835 4856
+ 1189 4676
+ 1590 4807
= 4858 4859
+ 1542 8
+ 1542 1
+ 5 4862
= 4861 4863
all 4864
spec 34 768 1011
spec 4865 1788 4866
spec 4860 4270 4867
subst 4850 4851 4780 4857 4868
= 4509 4807
= 4508 1
* 1189 4578
+ 17 137
* 1542 4873
= 4874 1
+ 1300 1190
+ 1796 4524
= 4877 1
+ 1788 1190
+ 1590 4524
= 4880 4676
refl 4879
law 4882
subst 4881 1190 4270 4837 4883
+ 1 4524
= 4877 4885
refl 4876
law 4887
subst 4886 1300 1788 1800 4888
subst 4878 4879 4846 4884 4889
* 1542 25
+ 1796 1730
= 4891 4892
spec 4603 5 4604
spec 4893 122 4894
subst 4875 4876 4846 4890 4895
= 4508 1730
spec 4223 5 4224
refl 4515
law 4899
subst 4897 145 4578 4898 4900
subst 4871 4872 4846 4896 4901
refl 4516
law 4903
subst 4870 4515 4846 4902 4904
subst 4521 4847 4780 4869 4905
subst 4521 4780 4523 4845 4906
subst 4521 4523 4518 4778 4907
mp 4519 4520 4908
intro 4909
mp 4513 4514 4910
intro 4911
mp 4507 1011 4912
intro 4913
gen 4914
mp 4176 1011 4915
intro 4916
dne 4917
mp 4497 1011 4918
intro 4919
gen 4920
mp 4179 1011 4921
intro 4922
dne 4923
mp 4489 1011 4924
intro 4925
gen 4926
mp 565 1011 4927
intro 4928
dne 4929
mp 4482 1011 4930
intro 4931
gen 4932
mp 568 1011 4933
intro 4934
dne 4935
intro 4936
intro 4937
gen 4938
gen 4939
gen 4940
gen 4941
mp 591 4475 4942
intro 4943
+ 122 156
= 593 4945
imp 4946 89
all 4947
imp 4948 89
= 593 156
imp 4950 89
all 4951
imp 4952 89
+ 137 5
= 561 4954
imp 4955 89
all 4956
imp 4957 89
= 561 137
imp 4959 89
all 4960
imp 4961 89
imp 4958 4962
imp 866 4963
= 994 18
imp 4965 89
all 4966
imp 4967 89
imp 4968 1262
imp 998 4969
all 4970
spec 542 122 1011
spec 4971 17 4972
spec 4964 158 4973
= 158 158
spec 4951 5 1011
refl 158
law 4977
mp 4975 4976 4978
intro 4979
mp 4953 4974 4980
= 370 544
spec 4947 1 1011
= 294 1
= 1 4945
refl 544
law 4986
subst 4985 544 545 1011 4987
+ 0 294
= 1 4989
= 4989 1
+ 0 2429
spec 3 2429 1011
= 4989 2
refl 545
law 4995
subst 4994 370 2429 2580 4996
subst 4991 4992 2429 4993 4997
subst 4990 545 2429 4998 4996
subst 4984 2429 545 4999 2580
subst 4984 545 544 4988 5000
mp 4982 4983 5001
intro 5002
mp 4949 4981 5003
mp 618 1011 5004
intro 5005
gen 5006
mp 548 1011 5007
intro 5008
dne 5009
mp 374 1011 5010
intro 5011
gen 5012
mp 551 1011 5013
intro 5014
dne 5015
intro 5016
gen 5017
gen 5018
mp 558 4944 5019
intro 5020
+ 5 17
= 370 5022
imp 5023 89
all 5024
imp 5025 89
= 593 18
imp 5027 89
all 5028
imp 5029 89
imp 5030 862
imp 1436 5031
= 561 18
imp 5033 89
all 5034
imp 5035 89
imp 5036 866
imp 1173 5037
all 5038
spec 537 17 1011
spec 5039 1 5040
spec 5032 5 5041
mp 533 5042 1011
spec 3352 1 3353
subst 862 8 13 5044 1011
mp 5026 5043 5045
intro 5046
intro 5047
gen 5048
gen 5049
gen 5050
mp 543 5021 5051
intro 5052
+ 122 17
= 593 5054
imp 5055 89
all 5056
+ 137 122
+ 5058 1
= 5059 137
imp 5060 89
all 5061
imp 5062 89
refl 17
law 5064
subst 451 17 0 1011 5065
spec 102 137 1011
subst 998 0 17 5066 5067
intro 5068
= 123 0
imp 5070 89
all 5071
imp 5072 89
spec 403 17 1011
+ 122 137
+ 5075 1
+ 0 137
= 5076 5077
imp 5078 89
all 5079
imp 5080 89
+ 4954 1
+ 0 5
= 5082 5083
imp 5084 89
all 5085
imp 5086 89
= 138 0
imp 5088 89
all 5089
imp 5090 89
imp 5087 5091
+ 257 5
+ 5093 1
= 5094 18
imp 5095 89
all 5096
imp 5097 89
= 4332 17
imp 5099 89
all 5100
imp 5101 89
imp 5098 5102
all 5103
spec 176 17 1011
spec 5104 0 5105
spec 5092 122 5106
= 5059 5077
imp 5108 89
all 5109
imp 5110 89
= 5076 5058
imp 5112 89
all 5113
imp 5114 89
+ 137 257
+ 5116 1
+ 257 137
= 5117 5118
imp 5119 89
all 5120
imp 5121 89
+ 5118 1
= 5123 5
imp 5124 89
all 5125
imp 5126 89
= 5117 5
imp 5128 89
all 5129
imp 5130 89
imp 5127 5131
imp 5122 5132
+ 0 122
+ 257 768
+ 5135 1
= 5136 17
imp 5137 89
all 5138
imp 5139 89
= 5136 5
imp 5141 89
all 5142
imp 5143 89
imp 118 5144
imp 5140 5145
all 5146
+ 17 122
spec 135 5148 1011
spec 5147 5054 5149
spec 5133 5134 5150
= 5148 5054
= 5075 1
imp 5153 5131
spec 120 5148 1011
spec 5154 5054 5155
= 1 5058
spec 4223 17 4224
refl 5054
law 5159
subst 5157 5054 5148 5158 5160
mp 5152 5156 5161
mp 5115 5151 5162
= 138 5077
imp 5164 89
all 5165
imp 5166 89
= 5123 257
imp 5168 89
all 5169
imp 5170 89
= 4332 5
imp 5172 89
all 5173
imp 5174 89
imp 5175 5127
imp 5171 5176
+ 768 257
+ 5178 1
= 5179 17
imp 5180 89
all 5181
imp 5182 89
= 5179 5
imp 5184 89
all 5185
imp 5186 89
imp 118 5187
imp 5183 5188
all 5189
spec 135 5054 1011
spec 5190 122 5191
spec 5177 5134 5192
mp 5063 5193 1011
= 122 5134
= 137 1
imp 5196 5175
spec 120 122 1011
spec 5197 5134 5198
= 1 5077
spec 3 122 1011
refl 5134
law 5202
subst 5200 5134 122 5201 5203
mp 5195 5199 5204
mp 5167 5194 5205
mp 5111 5163 5206
mp 5081 5107 5207
mp 5073 5074 5208
mp 313 5069 5209
intro 5210
= 1245 137
imp 5212 89
all 5213
imp 5214 89
= 5059 559
imp 5216 89
all 5217
imp 5218 89
= 5123 1183
imp 5220 89
all 5221
imp 5222 89
+ 1183 1
= 5224 5
imp 5225 89
all 5226
imp 5227 89
imp 5228 5127
imp 5223 5229
spec 5190 593 5191
spec 5230 122 5231
= 5054 593
= 5058 1
imp 5234 5127
spec 120 5054 1011
spec 5235 593 5236
= 1 559
refl 593
law 5239
subst 5238 593 5054 1011 5240
mp 5233 5237 5241
mp 5219 5232 5242
= 3280 137
imp 5244 89
all 5245
imp 5246 89
= 1245 1441
imp 5248 89
all 5249
imp 5250 89
= 5224 1446
imp 5252 89
all 5253
imp 5254 89
+ 1446 1
= 5256 5
imp 5257 89
all 5258
imp 5259 89
imp 5260 5228
imp 5255 5261
+ 1190 1
= 5263 17
imp 5264 89
all 5265
imp 5266 89
= 5263 5
imp 5268 89
all 5269
imp 5270 89
imp 118 5271
imp 5267 5272
all 5273
spec 135 593 1011
spec 5274 294 5275
spec 5262 122 5276
= 4332 257
imp 5278 89
all 5279
imp 5280 89
= 4567 768
imp 5282 89
all 5283
imp 5284 89
= 5224 1273
imp 5286 89
all 5287
imp 5288 89
imp 118 5289
imp 5285 5290
= 4807 1189
imp 5292 89
all 5293
imp 5294 89
+ 1703 1
= 5296 1300
imp 5297 89
all 5298
imp 5299 89
imp 118 5300
imp 5295 5301
all 5302
= 4862 122
imp 5304 89
all 5305
imp 5306 89
+ 1796 1
= 5308 158
imp 5309 89
all 5310
imp 5311 89
imp 118 5312
imp 5307 5313
all 5314
all 5315
spec 167 137 1011
spec 5316 137 5317
spec 5303 1 5318
spec 5291 5 5319
spec 107 137 1011
mp 5281 5320 5321
imp 131 89
= 8 122
imp 5324 89
all 5325
imp 5326 89
imp 5323 5327
spec 216 5 1011
spec 5328 1 5329
mp 210 5330 1011
mp 214 5322 5331
mp 5251 5277 5332
= 1441 1
imp 5334 5260
spec 120 294 1011
spec 5335 122 5336
mp 1684 5337 1011
mp 5247 5333 5338
mp 5215 5243 5339
mp 5063 5211 5340
mp 2654 1011 5341
intro 5342
= 994 137
imp 5344 89
all 5345
imp 5346 89
spec 5345 1 1011
= 3060 5058
+ 1 1273
= 5350 4222
= 1273 137
imp 5351 5352
+ 1 1703
= 5354 13
= 1703 5
imp 5355 5356
all 5357
spec 46 561 1011
spec 5358 122 5359
spec 5353 137 5360
= 3865 1
+ 1441 561
+ 1446 1273
= 5364 1
* 257 25
* 768 145
= 5367 1
= 5367 994
refl 5366
law 5370
subst 5369 25 5 1011 5371
subst 5368 559 5058 1011 5372
= 1 5367
* 768 123
+ 1446 994
= 5375 5376
* 1189 8
+ 1300 1814
= 5378 5379
all 5380
spec 74 257 1011
spec 5381 17 5382
spec 5377 1 5383
subst 5374 5366 5363 5384 5371
subst 5365 5366 5058 5373 5385
= 3865 5350
= 1 1446
refl 1441
law 5389
subst 5388 1441 137 1011 5390
refl 3060
law 5392
subst 5387 137 1441 5391 5393
subst 5362 5363 5058 5386 5394
mp 5349 5361 5395
mp 2651 5348 5396
intro 5397
mp 5347 1011 5398
intro 5399
gen 5400
mp 117 1011 5401
intro 5402
dne 5403
mp 2654 1011 5404
intro 5405
mp 210 5343 5406
intro 5407
dne 5408
mp 2654 1011 5409
intro 5410
gen 5411
mp 5057 1011 5412
intro 5413
dne 5414
mp 1436 1011 5415
intro 5416
gen 5417
mp 373 1011 5418
intro 5419
dne 5420
intro 5421
intro 5422
gen 5423
gen 5424
gen 5425
mp 538 5053 5426
intro 5427
mp 509 1011 1011
intro 5429
intro 5430
mp 511 1011 5431
intro 5432
dne 5433
mp 408 1011 1011
intro 5435
intro 5436
mp 508 5434 5437
intro 5438
dne 5439
mp 408 1011 5440
mp 511 1011 3916
intro 5442
dne 5443
mp 499 1011 5444
mp 841 1011 1011
intro 5446
intro 5447
mp 843 1163 5448
intro 5449
dne 5450
spec 840 1 5451
mp 503 5452 1011
mp 499 5453 1011
intro 5454
intro 5455
gen 5456
mp 515 5445 5457
intro 5458
mp 518 5441 5459
intro 5460
intro 5461
gen 5462
gen 5463
gen 5464
mp 525 5428 5465
intro 5466
+ 17 51
+ 5468 1
+ 5 51
= 5469 5470
imp 5471 89
all 5472
imp 5473 89
= 5082 18
imp 5475 89
all 5476
imp 5477 89
= 138 17
imp 5479 89
all 5480
imp 5481 89
imp 5478 5482
all 5483
spec 176 5 1011
spec 5484 1 5485
spec 174 51 5486
= 179 5470
imp 5488 89
all 5489
imp 5490 89
= 5469 178
imp 5492 89
all 5493
imp 5494 89
+ 122 51
+ 5496 1
= 5497 278
imp 5498 89
all 5499
imp 5500 89
= 5497 5
imp 5502 89
all 5503
imp 5504 89
imp 2837 5505
imp 5501 5506
+ 1 51
+ 137 51
+ 5509 1
= 5510 17
imp 5511 89
all 5512
imp 5513 89
= 5510 5
imp 5515 89
all 5516
imp 5517 89
imp 118 5518
imp 5514 5519
all 5520
spec 135 5470 1011
spec 5521 6 5522
spec 5507 5508 5523
= 5470 6
= 5468 1
imp 5526 5505
spec 120 5470 1011
spec 5527 6 5528
+ 51 5
= 1 178
= 178 1
spec 3352 51 3353
= 1 5468
s 4141
+ 17 0
s 5536
= 5537 203
refl 5535
law 5539
subst 5538 4141 5 4143 5540
addS 5 0
law 5542
subst 5526 5535 6 5541 5543
refl 5470
law 5545
subst 5534 5470 6 5544 5546
subst 5532 5470 5530 5533 5547
refl 6
law 5549
subst 5531 6 5530 5548 5550
subst 5526 5530 6 5551 5533
mp 5525 5529 5552
mp 5495 5524 5553
= 7 5470
imp 5555 89
all 5556
imp 5557 89
= 279 178
imp 5559 89
all 5560
imp 5561 89
imp 196 2837
imp 5562 5563
= 256 17
imp 5565 89
all 5566
imp 5567 89
= 256 5
imp 5569 89
all 5570
imp 5571 89
imp 118 5572
imp 5568 5573
all 5574
spec 135 6 1011
spec 5575 203 5576
spec 5564 5508 5577
mp 183 5578 1011
= 203 5508
= 6 1
imp 5581 196
spec 120 203 1011
spec 5582 5508 5583
= 1 5470
spec 15 1 1011
spec 14 51 5586
refl 5508
law 5588
subst 5585 5508 241 5587 5589
= 5470 1
s 1103
= 5535 203
add0 1
law 5594
refl 5592
law 5596
subst 5593 1103 1 5595 5597
addS 1 0
law 5599
subst 5591 5592 203 5598 5600
subst 5585 5508 203 5601 5589
subst 5581 5508 241 5587 5602
subst 5581 241 5508 5590 5603
mp 5580 5584 5604
mp 5558 5579 5605
mp 5491 5554 5606
mp 5474 5487 5607
intro 5608
gen 5609
gen 5610
mp 495 5467 5611
intro 5612
imp 464 89
all 5614
imp 5615 89
imp 3276 89
all 5617
imp 5618 89
spec 5617 1 1011
imp 329 3276
imp 299 3304
all 5622
imp 3398 3331
all 5624
all 5625
spec 468 122 1011
spec 5626 17 5627
spec 5623 5 5628
spec 5621 1 5629
mp 364 5630 1011
mp 464 5620 5631
intro 5632
mp 5619 1011 5633
intro 5634
gen 5635
mp 443 1011 5636
intro 5637
dne 5638
mp 5616 1011 5639
intro 5640
gen 5641
mp 446 3690 5642
intro 5643
dne 5644
mp 490 1011 5645
intro 5646
= 5 5
imp 201 5648
+ 59 17
= 5650 17
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 196 5655
imp 5656 89
imp 245 5657
imp 5658 89
imp 5649 5659
imp 5660 89
spec 488 5 1011
intro 2432
mp 5649 1011 5663
mp 5658 5664 3756
intro 5665
mp 5661 5662 5666
intro 5667
mp 490 1011 5668
intro 5669
mp 202 5647 5670
intro 5671
dne 5672
gen 5673
gen 5674
mp 492 5613 5675
intro 5676
spec 3748 17 3749
= 241 178
imp 5679 89
all 5680
imp 5681 89
imp 196 245
imp 5682 5683
imp 118 245
imp 475 5685
all 5686
spec 135 51 1011
spec 5687 203 5688
spec 5684 17 5689
imp 112 422
spec 185 0 1011
spec 5691 1 5692
mp 112 5693 3684
mp 422 5690 5694
mp 363 1011 2871
intro 5696
dne 5697
mp 359 5695 5698
mp 319 5678 5699
mp 2850 5700 5066
intro 5701
dne 5702
intro 5703
mp 452 1011 5704
mp 359 1011 5698
spec 455 5 1011
mp 363 1011 3413
intro 5708
dne 5709
mp 361 5707 5710
intro 5711
mp 457 5706 5712
intro 5713
intro 5714
mp 461 5705 5715
intro 5716
intro 5717
gen 5718
gen 5719
gen 5720
gen 5721
mp 469 5677 5722
intro 5723
spec 246 1 1011
mp 245 5725 1011
imp 345 89
all 5727
imp 5728 89
imp 3192 89
all 5730
imp 5731 89
subst 470 5 203 1011 2432
= 7 178
imp 5734 89
all 5735
imp 5736 89
* 178 1
+ 5738 5
= 5739 137
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
imp 5746 89
all 5747
spec 440 1 1011
spec 439 17 5749
* 278 5
+ 5751 1
= 5752 257
imp 5753 89
imp 2817 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
= 7 258
imp 5763 89
all 5764
imp 5765 89
+ 263 1
= 5767 768
imp 5768 89
imp 5766 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
spec 5775 1 1011
= 179 278
imp 5779 89
all 5780
imp 5781 89
imp 5782 5741
imp 5783 89
spec 5757 5 1011
mp 5782 1011 1011
mp 5740 5786 1011
intro 5787
mp 5784 5785 5788
intro 5789
mp 5759 5778 5790
intro 5791
mp 5777 1011 5792
intro 5793
gen 5794
mp 5742 1011 5795
intro 5796
dne 5797
intro 5798
mp 5743 1011 1011
intro 5800
intro 5801
mp 5745 1011 5802
intro 5803
dne 5804
mp 5743 5799 5805
intro 5806
mp 5737 1011 1011
intro 5808
intro 5809
mp 5745 1011 5810
intro 5811
dne 5812
mp 5737 5807 5813
intro 5814
mp 5746 5815 1011
mp 5762 1011 5816
intro 5817
gen 5818
mp 5748 5750 5819
intro 5820
dne 5821
subst 5732 203 5 5733 5822
mp 5729 1011 5823
intro 5824
gen 5825
mp 206 5726 5826
intro 5827
dne 5828
intro 5829
gen 5830
gen 5831
mp 450 5724 5832
intro 5833
= 429 178
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 427 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 439 5844
all 5845
= 5739 0
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5737 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
ind 439
+ 58 0
= 5858 0
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 422 5863
imp 5864 89
spec 5854 0 1011
spec 422 1 1011
mp 422 1011 5867
* 203 0
+ 5869 0
= 5870 0
spec 5860 0 1011
* 6 0
+ 5873 0
= 5874 1
mul0 203
law 5876
add0 5869
law 5878
subst 5875 5869 0 5877 5879
mp 5871 5872 5880
intro 5881
mp 5862 5868 5882
intro 5883
mp 5865 5866 5884
intro 5885
mp 5856 5857 5886
+ 266 5
= 5888 278
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 2817 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
mp 433 1011 1011
intro 5899
intro 5900
mp 435 1011 5901
intro 5902
dne 5903
* 258 1
+ 5905 5
= 5906 255
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5766 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
= 6 278
imp 5917 89
s 178
+ 5919 1
= 5920 255
imp 5921 89
all 5922
imp 5923 89
+ 266 178
= 5925 278
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
spec 5914 6 1011
= 179 255
imp 5934 89
all 5935
imp 5936 89
imp 5532 89
s 278
+ 5939 1
= 5940 5
imp 5941 89
all 5942
imp 5943 89
imp 5938 5944
imp 2837 5945
spec 220 6 1011
spec 5946 278 5947
mp 5937 5948 1011
mp 5918 5949 1011
mp 5924 1011 5950
+ 428 6
= 5952 178
spec 5927 1 1011
+ 263 178
= 5955 1
s 429
+ 263 17
s 5958
= 5959 203
refl 5957
law 5961
subst 5960 429 17 1011 5962
addS 428 5
law 5964
subst 5956 5957 178 5963 5965
mp 5953 5954 5966
intro 5967
mp 5929 5951 5968
intro 5969
mp 5932 5933 5970
intro 5971
mp 5916 1011 5972
intro 5973
= 241 255
imp 5975 89
all 5976
imp 5977 89
+ 266 0
= 5979 278
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
spec 5914 0 1011
spec 422 122 1011
mp 5978 1011 5988
* 278 203
+ 5990 0
= 5991 178
spec 5981 203 1011
* 255 6
+ 5994 0
= 5995 1
+ 428 278
+ 263 255
= 5998 1
+ 64 1
+ 64 178
= 6000 6001
= 1 255
subst 5531 6 278 1011 5550
refl 278
law 6005
subst 6003 278 6 6004 6006
+ 58 6
refl 6008
law 6009
subst 6002 6 278 6007 6010
subst 5999 5952 178 5966 6011
mulS 278 1
law 6013
add0 5990
law 6015
subst 5996 5990 5997 6014 6016
subst 5996 5997 178 6012 6017
mp 5992 5993 6018
intro 6019
mp 5983 5989 6020
intro 6021
mp 5986 5987 6022
intro 6023
mp 5916 1011 6024
intro 6025
mp 5918 5974 6026
intro 6027
dne 6028
mp 5916 1011 6029
intro 6030
gen 6031
mp 432 5904 6032
intro 6033
dne 6034
intro 6035
mp 427 1011 1011
intro 6037
intro 6038
mp 435 1011 6039
intro 6040
dne 6041
mp 427 6036 6042
mp 5898 1011 6043
intro 6044
gen 6045
mp 438 1011 6046
intro 6047
dne 6048
intro 6049
gen 6050
mp 5846 5887 6051
gen 6052
mp 441 5834 6053
intro 6054
gen 5694
mp 423 6055 6056
intro 6057
mp 102 1011 2439
spec 92 1 1011
mp 92 1011 6060
intro 1011
intro 6062
gen 6063
mp 411 6061 6064
intro 6065
mp 414 6059 6066
intro 6067
gen 6068
mp 418 6058 6069
intro 6070
spec 224 1 1011
spec 223 0 6072
mp 402 6073 1011
mp 112 6074 3684
intro 6075
gen 6076
mp 404 6071 6077
intro 6078
= 593 324
imp 6080 89
all 6081
imp 6082 89
* 122 64
= 6084 69
spec 6081 64 1011
* 137 2103
= 6087 1
* 370 5
* 294 17
= 6090 1093
refl 6089
law 6092
subst 6091 370 17 1011 6093
= 1 6090
spec 1743 5 2585
subst 6095 6089 6084 6096 6093
subst 6088 6089 69 6094 6097
mp 6085 6086 6098
intro 6099
mp 6083 1011 6100
intro 6101
gen 6102
mp 373 1011 6103
intro 6104
dne 6105
intro 6106
gen 6107
gen 6108
gen 6109
mp 399 6079 6110
intro 6111
= 156 1
= 156 593
= 295 122
imp 6115 89
imp 293 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 696 6121
imp 6122 89
imp 3692 6123
imp 6124 89
= 157 122
imp 6126 89
imp 293 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 696 6132
imp 6133 89
imp 3252 6134
imp 6135 89
imp 1235 313
+ 982 1
= 6138 137
imp 6139 89
imp 1244 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 1240 6145
imp 6146 89
imp 6137 6147
imp 6148 89
imp 1244 5213
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 1240 6154
imp 6155 89
imp 1236 6156
imp 6157 89
imp 6158 301
imp 6149 6159
imp 1263 314
= 5224 257
imp 6162 89
imp 1272 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 1268 6168
imp 6169 89
imp 6161 6170
imp 6171 89
= 1274 257
imp 6173 89
imp 1272 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 1268 6179
imp 6180 89
imp 1264 6181
imp 6182 89
imp 6183 114
imp 6172 6184
all 6185
= 325 768
imp 6187 89
imp 323 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 319 6193
imp 6194 89
imp 315 6195
imp 6196 89
= 338 768
imp 6198 89
imp 323 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 319 6204
imp 6205 89
imp 337 6206
imp 6207 89
imp 6208 114
imp 6197 6209
all 6210
all 6211
spec 354 17 1011
spec 6212 122 6213
spec 6186 5 6214
spec 6160 1 6215
mp 6136 6216 1011
+ 370 0
= 6218 17
imp 6219 89
imp 696 6220
imp 6221 89
imp 1244 5245
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 1240 6227
imp 6228 89
imp 3279 6229
imp 6230 89
imp 6118 6231
imp 6151 6172
all 6233
imp 3189 6197
all 6235
all 6236
spec 368 17 1011
spec 6237 122 6238
spec 6234 1 6239
spec 6232 0 6240
= 0 122
imp 6242 89
= 2 137
imp 6244 89
all 6245
imp 6246 89
spec 2859 122 2860
spec 112 122 1011
mp 6247 6248 6249
subst 201 0 122 1011 2188
mp 690 1011 6251
intro 6252
mp 6243 6250 6253
mp 696 1011 6254
+ 294 0
= 6256 1
subst 2383 370 2429 2580 2385
+ 2429 0
add0 2429
law 6260
= 6256 1103
refl 6218
law 6263
subst 6262 370 2429 2580 6264
subst 6257 6259 2429 6261 6265
subst 6257 2429 370 6258 6266
subst 6257 370 17 1011 6267
mp 6219 6255 6268
intro 6269
mp 6222 6241 6270
mp 6125 6217 6271
subst 6114 5 1 6272 4978
subst 6113 370 17 1011 6273
mp 2462 1011 6274
intro 6275
* 0 17
= 6277 1
= 815 1
= 815 64
refl 122
law 6281
subst 3146 122 0 1011 6282
refl 48
law 6284
subst 6280 0 122 6283 6285
subst 6279 370 17 1011 6286
= 1 815
spec 49 1 1011
subst 6288 48 0 6289 6285
subst 6278 0 48 6290 3431
subst 6278 48 17 6287 6291
= 156 1093
subst 6293 122 0 1011 4978
subst 6113 815 17 6292 6294
mp 2462 1011 6295
intro 6296
mp 2372 6276 6297
intro 6298
dne 6299
mp 2462 1011 6300
intro 6301
gen 6302
mp 373 1011 6303
intro 6304
dne 6305
intro 6306
intro 6307
gen 6308
gen 6309
gen 6310
mp 391 6112 6311
intro 6312
mp 315 1011 5704
spec 330 1 1011
mp 364 6315 1011
intro 6316
intro 6317
mp 333 6314 6318
intro 6319
intro 6320
gen 6321
gen 6322
gen 6323
gen 6324
mp 369 6313 6325
intro 6326
mp 319 3460 2867
mp 3260 1011 1011
intro 6329
intro 6330
mp 3262 1011 6331
intro 6332
dne 6333
mp 696 6334 6254
= 122 17
imp 6336 197
= 6138 768
imp 6338 89
imp 1244 6339
imp 6340 89
= 137 122
imp 6342 302
imp 6343 89
imp 6341 6344
imp 3500 6345
spec 3529 17 3585
spec 6346 1 6347
mp 3491 6348 1011
mp 3256 6349 1011
mp 6336 1011 1011
intro 6351
intro 6352
mp 6337 6350 6353
intro 6354
dne 6355
intro 6356
mp 3253 1011 1011
intro 6358
intro 6359
mp 3255 1011 6360
intro 6361
dne 6362
mp 3253 6357 6363
intro 6364
mp 293 1011 1011
intro 6366
intro 6367
mp 3255 1011 6368
intro 6369
dne 6370
mp 293 6365 6371
intro 6372
mp 3256 6373 1011
mp 6336 1011 6374
intro 6375
gen 6376
mp 3258 6335 6377
intro 6378
dne 6379
intro 6380
mp 326 6381 3643
intro 6382
mp 323 6383 3651
intro 6384
mp 329 6385 1011
mp 37 1011 6386
intro 6387
gen 6388
mp 331 6328 6389
intro 6390
dne 6391
mp 114 1011 6392
intro 6393
mp 337 1011 1011
intro 6395
intro 6396
mp 348 1011 6397
intro 6398
dne 6399
mp 313 6400 1011
subst 2076 1 0 6401 2119
mp 315 1011 1011
intro 6403
intro 6404
mp 335 1011 6405
intro 6406
dne 6407
mp 313 6408 1011
subst 301 0 1 6402 6409
mp 114 1011 6410
intro 6411
mp 754 6394 6412
intro 6413
dne 6414
intro 6415
intro 6416
gen 6417
gen 6418
gen 6419
gen 6420
mp 355 6327 6421
intro 6422
spec 246 137 1011
= 241 278
imp 6425 89
all 6426
imp 6427 89
imp 5572 245
imp 5978 6429
spec 5687 178 5688
spec 6430 137 6431
spec 5691 17 5692
mp 2855 6433 2862
mp 6428 6432 6434
intro 3598
intro 6436
mp 288 1011 6437
intro 6438
dne 6439
mp 283 6435 6440
mp 1240 6424 6441
= 137 17
imp 300 89
imp 6443 6444
imp 6445 89
= 256 6
imp 6447 89
all 6448
imp 6449 89
* 203 137
+ 6451 122
= 6452 768
imp 6453 89
imp 6450 6454
imp 6455 89
* 203 17
+ 6457 5
= 6458 768
imp 6459 89
imp 183 6460
imp 6461 89
= 123 257
imp 6463 89
all 6464
imp 6465 89
= 4332 122
imp 6467 89
all 6468
imp 6469 89
= 4567 5
imp 6471 89
all 6472
imp 6473 89
= 8 768
imp 6475 89
all 6476
imp 6477 89
= 257 1
imp 6478 6479
imp 6474 6480
spec 224 137 1011
spec 6481 17 6482
* 6 122
+ 6484 17
= 6485 1189
+ 58 137
= 6487 1189
imp 6488 2800
imp 6486 6489
imp 5562 6490
= 256 278
imp 6492 89
all 6493
imp 6494 89
* 178 5
+ 6496 122
= 6497 1542
+ 5738 257
= 6499 1542
imp 6500 214
imp 6498 6501
imp 6495 6502
all 6503
+ 258 1
= 6505 255
imp 6506 89
all 6507
imp 6508 89
+ 5751 137
= 6510 1576
+ 428 17
= 6512 1576
imp 6513 214
imp 6511 6514
imp 6509 6515
all 6516
all 6517
= 264 1607
= 267 1607
imp 6520 214
imp 6519 6521
imp 262 6522
all 6523
all 6524
all 6525
= 264 1635
= 267 1635
imp 6528 214
imp 6527 6529
imp 262 6530
all 6531
all 6532
all 6533
all 6534
spec 276 768 1011
spec 6535 1 6536
spec 6526 5 6537
spec 6518 122 6538
spec 6504 17 6539
spec 6491 137 6540
mp 183 6541 1011
mp 6459 6542 1011
mp 6453 6543 1011
mp 6470 6483 6544
= 6505 178
imp 6546 89
all 6547
imp 6548 89
* 6 257
+ 6550 137
= 6551 1189
+ 58 17
= 6553 1189
imp 6554 6478
imp 6552 6555
imp 6549 6556
s 768
+ 6558 1
= 6559 278
imp 6560 89
all 6561
imp 6562 89
+ 6496 257
= 6564 1542
+ 5738 122
= 6566 1542
imp 6567 214
imp 6565 6568
imp 6563 6569
all 6570
s 1189
+ 6572 1
= 6573 255
imp 6574 89
all 6575
imp 6576 89
+ 5751 768
= 6578 1576
imp 6579 6514
imp 6577 6580
all 6581
all 6582
spec 6526 122 6537
spec 6583 5 6584
spec 6571 137 6585
spec 6557 17 6586
mp 6450 6587 1011
mp 6453 6588 1011
mp 6459 6589 1011
mp 6466 6545 6590
mp 6443 1011 6591
+ 6451 5
= 6452 6593
= 4222 42
imp 6595 6443
= 4333 13
imp 6597 3523
all 6598
spec 46 122 1011
spec 6599 5 6600
spec 6596 6451 6601
= 6551 1
= 1189 1
= 6485 6553
refl 137
law 6606
subst 3292 137 17 6591 6607
refl 6458
law 6609
subst 6605 17 137 6608 6610
= 1 6485
subst 6612 6458 768 1011 6610
subst 6604 6458 6593 6611 6613
subst 6603 768 6593 6614 1011
mp 6594 6602 6615
mp 300 6592 6616
intro 6617
intro 6618
mp 6459 1011 1011
intro 6620
intro 6621
mp 6461 1011 6622
intro 6623
dne 6624
mp 6459 6619 6625
intro 6626
mp 183 1011 1011
intro 6628
intro 6629
mp 6461 1011 6630
intro 6631
dne 6632
mp 183 6627 6633
intro 6634
+ 2429 17
= 6636 1189
imp 6637 89
imp 2837 6638
imp 6639 89
subst 6640 257 203 1011 1011
mp 6462 6635 6641
intro 6642
mp 6453 1011 1011
intro 6644
intro 6645
mp 6455 1011 6646
intro 6647
dne 6648
mp 6453 6643 6649
intro 6650
mp 6450 1011 1011
intro 6652
intro 6653
mp 6455 1011 6654
intro 6655
dne 6656
mp 6450 6651 6657
intro 6658
= 6505 5
imp 6660 89
all 6661
imp 6662 89
+ 1462 137
= 6664 1189
imp 6665 89
imp 6663 6666
imp 6667 89
subst 6668 257 203 1011 1011
mp 6456 6659 6669
mp 6446 1011 6670
intro 6671
gen 6672
mp 1680 6442 6673
intro 6674
dne 6675
intro 6676
intro 6677
gen 6678
gen 6679
gen 6680
gen 6681
gen 6682
gen 6683
mp 312 6423 6684
intro 6685
* 258 17
+ 6687 137
s 6688
+ 6689 1
= 6690 6688
imp 6691 89
all 6692
imp 6693 89
spec 191 264 1011
* 258 5
+ 6696 122
+ 6697 1
= 6698 6688
imp 6699 89
all 6700
imp 6701 89
= 6690 6697
imp 6703 89
all 6704
imp 6705 89
* 6558 122
+ 6707 257
s 6708
+ 6709 1
* 6558 17
+ 6711 137
= 6710 6712
imp 6713 89
all 6714
imp 6715 89
+ 6712 1
= 6717 5
imp 6718 89
all 6719
imp 6720 89
= 6710 5
imp 6722 89
all 6723
imp 6724 89
imp 6721 6725
imp 6716 6726
* 6572 137
+ 6728 768
s 6729
+ 6730 1
= 6731 17
imp 6732 89
all 6733
imp 6734 89
= 6731 5
imp 6736 89
all 6737
imp 6738 89
imp 118 6739
imp 6735 6740
all 6741
s 264
spec 135 6743 1011
spec 6742 267 6744
spec 6727 264 6745
+ 6687 258
+ 6747 1
= 6748 6697
imp 6749 89
all 6750
imp 6751 89
= 6690 6747
imp 6753 89
all 6754
imp 6755 89
+ 6707 6558
= 6710 6757
imp 6758 89
all 6759
imp 6760 89
+ 6757 1
= 6762 5
imp 6763 89
all 6764
imp 6765 89
imp 6766 6725
imp 6761 6767
spec 6742 5998 6744
spec 6768 267 6769
+ 6687 255
+ 6771 1
= 6772 6747
imp 6773 89
all 6774
imp 6775 89
= 6690 6771
imp 6777 89
all 6778
imp 6779 89
+ 6707 258
= 6710 6781
imp 6782 89
all 6783
imp 6784 89
+ 6781 1
= 6786 5
imp 6787 89
all 6788
imp 6789 89
imp 6790 6725
imp 6785 6791
+ 263 278
spec 6742 6793 6744
spec 6792 5998 6794
= 6743 6793
= 6689 1
imp 6797 6725
spec 120 6743 1011
spec 6798 6793 6799
= 1 6771
addS 263 122
law 6802
refl 6793
law 6804
subst 6801 6793 6743 6803 6805
mp 6796 6800 6806
mp 6780 6795 6807
+ 6687 1
= 6809 6687
imp 6810 89
all 6811
imp 6812 89
+ 6707 1
= 6814 6707
imp 6815 89
all 6816
imp 6817 89
+ 6707 5
= 6786 6819
imp 6820 89
all 6821
imp 6822 89
imp 6663 6823
imp 6818 6824
+ 6728 1
= 6826 6728
imp 6827 89
all 6828
imp 6829 89
+ 6728 17
+ 6831 1
+ 6728 5
= 6832 6833
imp 6834 89
all 6835
imp 6836 89
imp 118 6837
imp 6830 6838
all 6839
s 1542
* 6841 257
+ 6842 1
= 6843 122
imp 6844 89
all 6845
imp 6846 89
+ 6842 17
+ 6848 1
= 6849 145
imp 6850 89
all 6851
imp 6852 89
imp 118 6853
imp 6847 6854
all 6855
all 6856
spec 154 263 1011
spec 6857 263 6858
spec 6840 278 6859
spec 6825 255 6860
spec 107 263 1011
mp 6813 6861 6862
mp 262 6863 1011
mp 6776 6808 6864
mp 6756 6770 6865
+ 6696 1
= 6867 6697
imp 6868 89
all 6869
imp 6870 89
= 6748 6696
imp 6872 89
all 6873
imp 6874 89
= 6762 6711
imp 6876 89
all 6877
imp 6878 89
+ 6711 1
= 6880 5
imp 6881 89
all 6882
imp 6883 89
imp 6884 6766
imp 6879 6885
+ 6728 6572
+ 6887 1
= 6888 17
imp 6889 89
all 6890
imp 6891 89
= 6888 5
imp 6893 89
all 6894
imp 6895 89
imp 118 6896
imp 6892 6897
all 6898
spec 135 5998 1011
spec 6899 266 6900
spec 6886 267 6901
* 258 178
+ 6903 1
= 6904 6696
imp 6905 89
all 6906
imp 6907 89
= 6748 6903
imp 6909 89
all 6910
imp 6911 89
* 6558 278
= 6762 6913
imp 6914 89
all 6915
imp 6916 89
+ 6913 1
= 6918 5
imp 6919 89
all 6920
imp 6921 89
imp 6922 6766
imp 6917 6923
spec 6899 5994 6900
spec 6924 266 6925
= 5998 5994
= 6747 1
imp 6928 6766
spec 120 5998 1011
spec 6929 5994 6930
= 1 6903
mulS 255 5
law 6933
refl 5994
law 6935
subst 6932 5994 5998 6934 6936
mp 6927 6931 6937
mp 6912 6926 6938
= 6505 258
imp 6940 89
all 6941
imp 6942 89
= 6559 6558
imp 6944 89
all 6945
imp 6946 89
* 6558 5
= 6918 6948
imp 6949 89
all 6950
imp 6951 89
imp 2837 6952
imp 6947 6953
= 6573 6572
imp 6955 89
all 6956
imp 6957 89
* 6572 17
+ 6959 1
* 6572 5
= 6960 6961
imp 6962 89
all 6963
imp 6964 89
imp 118 6965
imp 6958 6966
all 6967
+ 6841 1
= 6969 122
imp 6970 89
all 6971
imp 6972 89
* 6841 17
+ 6974 1
= 6975 158
imp 6976 89
all 6977
imp 6978 89
imp 118 6979
imp 6973 6980
all 6981
all 6982
spec 167 255 1011
spec 6983 255 6984
spec 6968 6 6985
spec 6954 1 6986
spec 107 255 1011
mp 6943 6987 6988
mp 196 6989 1011
mp 6908 6939 6990
mp 6875 6902 6991
= 267 267
spec 6869 17 1011
refl 267
law 6995
mp 6993 6994 6996
intro 6997
mp 6871 6992 6998
mp 6752 6866 6999
mp 6706 6746 7000
= 267 264
= 6697 1
imp 7003 6721
spec 120 267 1011
spec 7004 264 7005
= 1 6688
refl 264
law 7008
subst 7007 264 257 1011 7009
subst 7003 257 264 7010 1011
mp 7002 7006 7011
mp 6702 7001 7012
mp 6694 6695 7013
intro 7014
imp 214 89
spec 253 1 1011
spec 252 5 7017
mp 7016 7018 1011
mp 196 7015 7019
intro 7020
dne 7021
intro 7022
intro 7023
intro 7024
gen 7025
gen 7026
gen 7027
gen 7028
gen 7029
gen 7030
mp 277 6686 7031
intro 7032
imp 2076 89
spec 220 1 1011
spec 219 5 7035
mp 214 7036 5331
imp 301 131
spec 120 5 1011
spec 7038 1 7039
subst 2076 1 5 1011 2119
mp 114 7040 7041
mp 118 1011 7042
intro 7043
mp 7034 7037 7044
intro 7045
gen 7046
gen 7047
mp 254 7033 7048
intro 7049
spec 208 1 1011
mp 202 7051 3754
intro 7052
gen 7053
mp 247 7050 7054
intro 7055
imp 127 89
= 231 230
= 123 137
imp 7059 89
all 7060
imp 7061 89
= 230 1185
imp 7063 2891
imp 7062 7064
= 1185 231
imp 7066 300
imp 5482 7067
all 7068
spec 236 5 1011
spec 7069 17 7070
spec 7065 1 7071
imp 2827 89
imp 7073 2800
spec 216 17 1011
spec 7074 5 7075
mp 7057 7076 1011
mp 730 7072 7077
* 122 6
= 1 7079
refl 230
law 7081
subst 7080 230 231 1011 7082
mp 7058 7078 7083
subst 470 5 17 7084 2432
mp 37 1011 7085
intro 7086
= 1185 230
imp 7088 6336
imp 142 7089
= 1686 231
imp 7091 3505
imp 5102 7092
all 7093
spec 236 17 1011
spec 7094 5 7095
spec 7090 1 7096
mp 127 7097 1011
mp 232 7098 1011
mp 37 1011 7099
intro 7100
mp 7057 7087 7101
intro 7102
dne 7103
intro 7104
gen 7105
gen 7106
gen 7107
mp 240 7056 7108
intro 7109
* 1 6
= 7111 0
= 137 138
+ 137 0
= 1 7114
refl 3223
law 7116
subst 7115 3223 122 3225 7117
subst 7113 0 1 3752 7118
subst 5196 123 17 1011 7119
intro 7120
= 6000 0
= 2104 0
imp 7123 201
spec 228 64 1011
spec 7124 1 7125
+ 2103 5
= 7127 1
* 5 178
= 1 7129
mulS 1 5
law 7131
refl 7111
law 7133
subst 7130 7111 6000 7132 7134
subst 7128 7111 0 1011 7135
mp 7122 7126 7136
mp 201 7121 7137
intro 7138
+ 7079 7111
+ 7079 0
= 7140 7141
+ 1 7129
= 7143 1103
= 7129 0
imp 7144 7145
* 17 278
+ 1 7147
= 7148 13
= 7147 5
imp 7149 7150
all 7151
spec 46 7111 1011
spec 7152 0 7153
spec 7146 7079 7154
* 137 178
+ 7156 7129
= 7157 1
* 123 6
* 4954 178
= 7160 1
* 17 6
* 122 178
= 7163 1
+ 7156 0
= 1 7165
add0 7079
law 7167
refl 7141
law 7169
subst 7166 7141 7079 7168 7170
= 1 7156
refl 7079
law 7173
subst 7172 7079 7162 1011 7174
subst 7164 7079 7141 7171 7175
* 1 178
= 7160 7177
refl 7159
law 7179
subst 7178 123 17 1011 7180
subst 7161 7162 7141 7176 7181
+ 1352 122
+ 64 7183
+ 1 7184
= 1 7160
* 4609 5530
+ 5 137
+ 51 17
* 7188 7189
= 7190 1
+ 1 64
+ 7192 7183
+ 5 2103
+ 7194 1
+ 5 2104
= 7195 7196
spec 23 1 1011
spec 22 64 7198
spec 7197 7183 7199
* 1 5530
* 122 5530
+ 7201 7202
* 5 7189
* 137 7189
+ 7204 7205
= 7206 1
+ 7192 7202
+ 7194 7205
= 7209 7195
= 7205 1
+ 122 1352
spec 4223 1352 4224
* 122 51
+ 7214 158
* 137 51
+ 7216 156
= 7217 1
+ 122 158
+ 137 156
= 7220 138
refl 7219
law 7222
subst 7221 158 1352 1400 7223
+ 1 156
= 7217 7225
spec 53 122 1011
refl 7215
law 7228
subst 7226 7214 122 7227 7229
subst 7218 7219 7212 7224 7230
* 137 241
+ 7216 593
= 7232 7233
* 257 8
+ 559 561
= 7235 7236
all 7237
spec 74 122 1011
spec 7238 51 7239
spec 7234 5 7240
subst 7211 7215 7212 7231 7241
subst 7211 7212 7183 7213 7242
refl 7208
law 7244
subst 7210 7202 7183 7243 7245
+ 1 7205
= 7206 7247
= 7204 1
+ 52 64
* 5 51
+ 7251 2103
+ 1 2103
= 7252 7253
spec 53 1 1011
refl 7250
law 7256
subst 7254 52 1 7255 7257
* 5 241
+ 7251 59
= 7259 7260
spec 74 1 1011
spec 73 51 7262
spec 7261 5 7263
subst 7249 7250 7192 7258 7264
refl 7203
law 7266
subst 7248 7201 7192 7265 7267
subst 7207 7208 7193 7246 7268
* 7188 1
+ 59 593
= 7270 7271
spec 80 1 1011
spec 79 122 7273
spec 7272 5530 7274
subst 7191 7203 7193 7269 7275
subst 7191 7193 7185 7200 7276
* 4609 6
* 7188 178
= 7279 7270
refl 7278
law 7281
subst 7280 6 5530 5548 7282
spec 4223 1 4224
subst 7178 123 4609 7284 7180
subst 7161 7278 7187 7283 7285
subst 7161 7187 7185 7277 7286
subst 7186 7159 7185 7287 7180
+ 7183 7192
+ 787 137
+ 7290 7194
= 7291 1
+ 64 122
+ 1 7293
+ 1352 7294
+ 2103 137
+ 5 7296
+ 787 7297
= 7298 1
+ 1352 7293
+ 1 7300
+ 787 7296
+ 5 7302
= 7303 8
+ 787 2104
+ 787 1
+ 2103 7306
= 7305 7307
+ 1349 8
+ 1349 1
+ 5 7310
= 7309 7311
all 7312
spec 34 1352 1011
spec 7313 64 7314
spec 7308 122 7315
refl 7301
law 7317
subst 7304 7300 7184 7316 7318
+ 787 8
+ 5 7306
= 7320 7321
spec 7313 1 7314
spec 7322 7293 7323
subst 7299 7301 7185 7319 7324
+ 122 7192
+ 1352 7326
+ 137 7194
+ 787 7328
= 7329 7306
= 7328 1
+ 122 64
+ 1 7332
+ 137 2103
+ 5 7334
= 7335 8
spec 4223 64 4224
refl 7333
law 7338
subst 7336 7332 7293 7337 7339
+ 137 8
+ 5 138
= 7341 7342
+ 257 8
+ 5 4332
= 7344 7345
all 7346
spec 34 122 1011
spec 7347 1 7348
spec 7343 64 7349
subst 7331 7333 7294 7340 7350
refl 7327
law 7352
subst 7330 7326 7294 7351 7353
+ 7290 1
+ 787 138
= 7355 7356
+ 1349 5
+ 7358 1
= 7359 7309
all 7360
spec 23 1352 1011
spec 7361 122 7362
spec 7357 7192 7363
subst 7292 7327 7295 7354 7364
subst 7292 7295 7185 7325 7365
+ 7183 7111
+ 7290 7129
= 7368 7355
= 7129 1
= 7129 59
subst 7371 6 5530 5548 7134
subst 7370 7201 7192 7265 7372
refl 7367
law 7374
subst 7369 7111 7192 7373 7375
= 7157 7143
= 7156 1
= 7156 593
subst 7379 6 5530 5548 7174
subst 7378 7202 7183 7243 7380
refl 7140
law 7382
subst 7377 7079 7183 7381 7383
subst 7158 7367 7289 7376 7384
subst 7158 7289 7185 7366 7385
subst 7158 7185 7159 7288 7386
subst 7158 7159 7141 7182 7387
mp 7142 7155 7388
mp 7112 7139 7389
mp 6336 1011 7390
intro 7391
gen 7392
mp 126 1011 7393
intro 7394
dne 7395
intro 7396
intro 7397
gen 7398
gen 7399
gen 7400
mp 237 7110 7401
intro 7402
+ 5 203
= 7404 0
= 203 0
imp 7405 7406
imp 227 7407
all 7408
= 1103 0
imp 7410 805
ind 227
mp 7411 7412 3746
= 9 0
nz 8
law 7415
s 18
= 7417 1
+ 17 6
= 1 7419
addS 5 1
law 7421
refl 7404
law 7423
subst 7420 7404 9 7422 7424
subst 7418 7404 0 1011 7425
mp 7414 7416 7426
intro 7427
dne 7428
intro 7429
intro 7430
gen 7431
mp 7409 7413 7432
gen 7433
mp 229 7403 7434
intro 7435
= 179 17
imp 7437 89
all 7438
imp 7439 89
spec 191 5 1011
spec 5575 1 5576
spec 2839 5 7442
imp 302 2837
imp 131 7444
spec 220 5 1011
spec 7445 1 7446
mp 118 7447 1011
mp 197 7448 1011
mp 196 7443 7449
mp 214 7450 1011
mp 7440 7441 7451
intro 7452
dne 7453
intro 7454
intro 7455
gen 7456
gen 7457
mp 225 7436 7458
intro 7459
mp 202 7051 1011
= 256 122
imp 7462 89
all 7463
imp 7464 89
spec 7463 1 1011
+ 255 5
= 7467 1
= 1 143
refl 145
law 7470
subst 7469 145 17 1011 7471
subst 451 17 145 7472 5065
= 7467 138
+ 51 4609
+ 122 203
+ 137 6
= 1 7477
= 7477 1
+ 122 241
+ 137 5530
= 7481 1
+ 51 123
+ 51 4954
= 7484 241
refl 7483
law 7486
subst 7485 123 4609 7284 7487
+ 137 241
+ 51 138
= 7489 7490
spec 7347 51 7348
spec 7491 1 7492
subst 7482 7483 7475 7488 7493
= 7477 138
refl 7476
law 7496
subst 7495 203 241 5603 7497
subst 7479 7480 7475 7494 7498
subst 7478 7476 7475 7499 7497
+ 51 122
+ 7501 1
+ 51 137
+ 7503 5
= 7504 1
+ 7503 1
= 7506 7490
+ 5530 1
+ 51 8
= 7508 7509
all 7510
spec 23 51 1011
spec 7511 122 7512
spec 7507 1 7513
subst 7505 7483 7475 7488 7514
= 7467 13
= 255 1
spec 4223 51 4224
= 1 5509
= 5509 1
s 3223
s 7114
= 7522 203
refl 7521
law 7524
subst 7523 3223 122 3225 7525
addS 122 0
law 7527
subst 7520 7521 278 7526 7528
refl 5496
law 7530
subst 7519 5496 278 7529 7531
subst 7517 5496 7501 7518 7532
refl 279
law 7534
subst 7516 278 7501 7533 7535
subst 7468 7502 7475 7515 7536
subst 7468 7475 7476 7500 7537
subst 7474 203 5 5733 7538
subst 7468 145 17 7473 7539
mp 2830 7466 7540
intro 7541
mp 7465 1011 7542
intro 7543
gen 7544
mp 206 7461 7545
intro 7546
dne 7547
mp 2833 1011 7548
intro 7549
= 122 123
= 1 3223
add0 17
law 7553
refl 5536
law 7555
subst 7552 5536 17 7554 7556
subst 7551 0 1 3752 7557
subst 3480 25 5 1011 7558
mp 37 1011 7559
intro 7560
dne 7561
mp 2833 1011 7562
intro 7563
mp 202 7550 7564
intro 7565
dne 7566
mp 2833 1011 7567
intro 7568
gen 7569
mp 117 1011 7570
intro 7571
dne 7572
intro 7573
intro 7574
gen 7575
gen 7576
mp 221 7460 7577
intro 7578
imp 196 89
= 8 178
imp 7581 89
all 7582
imp 7583 89
imp 7580 7584
all 7585
imp 216 7586
all 7587
imp 112 89
imp 7589 402
all 7590
ind 216
mp 112 1011 3684
intro 7593
dne 7594
intro 7595
gen 7596
mp 7591 7592 7597
= 8 255
imp 7599 89
all 7600
imp 7601 89
spec 185 1 1011
spec 184 17 7603
spec 7074 1 1011
imp 2827 6450
spec 185 17 1011
spec 7606 1 7607
mp 131 7608 1011
subst 5572 203 5 5733 7609
mp 2833 1011 7610
intro 7611
mp 5323 7605 7612
mp 5327 7604 7613
subst 7602 203 5 5733 7614
mp 2729 1011 7615
intro 7616
gen 7617
mp 206 7461 7618
intro 7619
dne 7620
mp 7584 1011 7621
intro 7622
= 8 278
imp 7624 89
all 7625
imp 7626 89
spec 112 6 1011
subst 7627 0 1 3752 7628
mp 7584 1011 7629
intro 7630
mp 202 7623 7631
intro 7632
dne 7633
intro 7634
gen 7635
intro 7636
gen 7637
mp 7588 7598 7638
mp 217 7579 7639
intro 7640
imp 7406 89
= 6 203
imp 7643 89
all 7644
imp 7645 89
imp 7642 7646
imp 208 7647
all 7648
imp 805 89
= 0 203
imp 7651 89
all 7652
imp 7653 89
imp 7650 7654
ind 208
mp 805 1011 2188
intro 7657
dne 7658
intro 7659
mp 7655 7656 7660
= 203 203
spec 7644 1 1011
refl 203
law 7664
mp 7662 7663 7665
intro 7666
intro 7667
intro 7668
gen 7669
mp 7649 7661 7670
mp 209 7641 7671
intro 7672
mp 196 7443 1011
spec 120 1 1011
spec 119 5 7675
subst 470 5 1 1011 2432
mp 2076 7676 7677
mp 214 7674 7678
mp 7440 7441 7679
intro 7680
intro 7681
gen 7682
gen 7683
mp 200 7673 7684
intro 7685
nz 1
law 7687
= 7404 4141
+ 1 6
= 7690 1103
= 6 0
imp 7691 7692
+ 1 178
= 7694 13
= 178 5
imp 7695 7696
all 7697
spec 46 203 1011
spec 7698 0 7699
spec 7693 5 7700
= 7419 1
+ 178 5
= 7703 1
= 1 5536
refl 4141
law 7706
subst 7705 4141 5 4143 7707
subst 7704 5 4141 7708 1011
+ 51 13
= 1 7703
+ 7189 5
= 7712 1
+ 51 18
= 7714 241
refl 7509
law 7716
subst 7715 8 13 5044 7717
+ 7189 1
+ 51 25
= 7719 7720
spec 7511 5 7512
spec 7721 1 7722
subst 7713 7509 7710 7718 7723
= 7703 13
refl 7
law 7726
subst 7725 6 5530 5548 7727
subst 7704 7508 7710 7724 7728
subst 7711 7 7710 7729 7727
+ 5 241
+ 17 5530
= 7732 1
+ 17 241
= 7734 7720
+ 122 8
+ 5 123
= 7736 7737
all 7738
spec 34 5 1011
spec 7739 51 7740
spec 7735 1 7741
subst 7733 7509 7710 7718 7742
= 7419 25
subst 7744 203 241 5603 7424
subst 7702 7731 7710 7743 7745
subst 7702 7710 7 7730 7746
subst 7702 7 4141 7709 7747
mp 7689 7701 7748
mp 7406 7688 7749
mp 89 1011 7750
intro 7751
gen 7752
mp 189 1011 7753
intro 7754
dne 7755
intro 7756
gen 7757
mp 192 7686 7758
intro 7759
spec 5560 1 1011
+ 278 5
= 7762 203
= 1 145
refl 25
law 7765
subst 7764 25 5 1011 7766
subst 470 5 25 7767 2432
= 7762 1
+ 51 42
s 25
s 145
= 1 7772
= 7772 1
+ 42 51
+ 4578 51
= 7776 1
+ 1 7189
= 7731 7509
spec 34 1 1011
spec 33 51 7780
spec 7779 17 7781
+ 1 5468
+ 5 5496
= 7784 8
spec 4610 51 4611
refl 7783
law 7787
subst 7785 5468 7189 7786 7788
+ 4578 1
= 7790 7737
spec 22 17 7198
spec 7791 51 7792
subst 7777 7783 7778 7789 7793
subst 7777 7778 7770 7782 7794
s 42
= 1 7776
+ 42 0
s 7798
+ 4578 0
s 7800
= 7801 203
add0 42
law 7803
refl 7799
law 7805
subst 7802 7798 42 7804 7806
addS 42 0
law 7808
subst 7777 7799 7796 7807 7809
refl 7775
law 7811
subst 7797 7775 7796 7810 7812
= 7772 203
refl 7771
law 7815
subst 7814 25 42 4612 7816
subst 7774 7796 7775 7813 7817
subst 7774 7775 7770 7795 7818
subst 7773 7771 7770 7819 7816
+ 7501 5
= 7821 1
+ 51 145
= 7823 241
refl 7720
law 7825
subst 7824 25 42 4612 7826
= 7502 7483
spec 7511 17 7512
spec 7828 1 7829
subst 7822 7720 7770 7827 7830
= 7762 13
= 278 1
= 1 5496
= 5496 1
= 7521 203
refl 5537
law 7837
subst 7836 5536 17 7554 7838
addS 17 0
law 7840
subst 7835 5537 178 7839 7841
refl 5468
law 7843
subst 7834 5468 178 7842 7844
subst 7833 5468 7189 7786 7845
refl 179
law 7847
subst 7832 178 7189 7846 7848
subst 7769 7719 7770 7831 7849
subst 7769 7770 7771 7820 7850
subst 7763 25 5 7768 7851
mp 180 7761 7852
intro 7853
mp 5562 1011 7854
intro 7855
gen 7856
mp 117 1011 7857
intro 7858
dne 7859
intro 7860
gen 7861
gen 7862
mp 186 7760 7863
intro 7864
spec 140 1 1011
+ 123 5
= 7867 18
= 5082 123
= 4954 122
imp 7869 7870
+ 257 17
+ 7872 1
= 7873 8
= 7872 5
imp 7874 7875
all 7876
spec 40 123 1011
spec 7877 17 7878
spec 7871 5 7879
+ 4954 17
= 7881 1
+ 1 4578
+ 143 5
= 1 7884
= 7884 1
+ 4873 5
= 7887 1
+ 5 4609
spec 7739 1 7740
spec 32 122 7890
+ 17 4954
= 7892 25
refl 7737
law 7894
subst 7893 123 4609 7284 7895
+ 4873 1
+ 17 138
= 7897 7898
= 169 7736
all 7900
spec 23 5 1011
spec 7901 122 7902
spec 7899 1 7903
subst 7888 7737 7889 7896 7904
subst 7888 7889 7883 7891 7905
= 7884 13
refl 169
law 7908
subst 7907 145 4578 4898 7909
subst 7886 7790 7883 7906 7910
subst 7885 169 7883 7911 7909
+ 4609 5
+ 7188 17
= 7914 1
+ 1 145
+ 5 143
= 7917 8
refl 7916
law 7919
subst 7918 145 4578 4898 7920
+ 7188 1
= 7922 7342
spec 22 122 7198
spec 7923 5 7924
subst 7915 7916 7883 7921 7925
= 7881 42
refl 7867
law 7928
subst 7927 123 4609 7284 7929
subst 7882 7913 7883 7926 7930
subst 7882 7883 169 7912 7931
subst 7882 169 18 1011 7932
mp 7868 7880 7933
mp 124 7866 7934
intro 7935
mp 142 1011 7936
intro 7937
gen 7938
mp 172 1011 7939
intro 7940
dne 7941
intro 7942
gen 7943
gen 7944
gen 7945
mp 177 7865 7946
intro 7947
= 6138 156
imp 7949 89
all 7950
imp 7951 89
+ 1357 1
= 7953 982
imp 7954 89
all 7955
imp 7956 89
+ 1352 593
+ 982 7958
= 7959 156
spec 7955 7958 1011
+ 787 64
+ 1357 7962
= 7963 2429
+ 768 17
= 1 7965
refl 5093
law 7967
subst 7966 5093 137 1011 7968
subst 3292 137 5093 7969 6607
* 7965 5
+ 787 7971
+ 1357 7972
* 7965 1
= 7973 7974
= 1 4954
refl 123
law 7977
subst 7976 123 17 1011 7978
subst 451 17 123 7979 5065
= 7973 1
+ 1352 1349
+ 1462 7982
+ 64 7983
* 5093 123
* 7965 4954
= 1 7986
= 7986 1
+ 5 257
* 7989 4609
+ 17 768
* 7991 7188
= 7992 1
+ 64 1352
+ 1462 1349
+ 7994 7995
+ 2103 787
+ 1532 2208
+ 7997 7998
= 7999 1
+ 1352 7995
+ 64 8001
+ 787 7998
+ 2103 8003
= 8004 2104
+ 1532 1
+ 787 8006
+ 1532 7306
= 8007 8008
spec 7313 1462 7314
spec 8009 1349 8010
refl 8002
law 8012
subst 8005 8001 7983 8011 8013
+ 7997 1
= 8015 7307
+ 792 5
+ 8017 1
+ 792 8
= 8018 8019
all 8020
spec 23 64 1011
spec 8021 1352 8022
spec 8016 7995 8023
subst 8000 8002 7984 8014 8024
* 5 4609
* 257 4609
+ 8026 8027
* 17 7188
* 768 7188
+ 8029 8030
= 8031 1
+ 7994 8027
+ 7997 8030
= 8034 8015
= 8030 1
+ 561 982
+ 1273 1357
= 8038 1
+ 1462 982
+ 1532 1357
= 8041 8006
refl 8040
law 8043
subst 8042 982 1349 1363 8044
+ 1 1357
= 8038 8046
refl 8037
law 8048
subst 8047 561 1462 1664 8049
subst 8039 8040 7995 8045 8050
* 768 8
+ 1273 994
= 8052 8053
spec 5381 1 5382
spec 8054 122 8055
subst 8036 8037 7995 8051 8056
refl 8033
law 8058
subst 8035 8027 7995 8057 8059
+ 1 8030
= 8031 8061
= 8029 1
+ 59 1352
+ 69 787
+ 1 787
= 8065 8066
refl 8064
law 8068
subst 8067 59 64 1096 8069
* 122 8
+ 158 370
= 8071 8072
all 8073
spec 74 5 1011
spec 8074 1 8075
spec 72 122 8076
subst 8063 8064 7994 8070 8077
refl 8028
law 8079
subst 8062 8026 7994 8078 8080
subst 8032 8033 7996 8060 8081
* 7991 1
+ 70 994
= 8083 8084
* 145 1
+ 370 59
= 8086 8087
all 8088
spec 80 5 1011
spec 8089 257 8090
spec 8085 4609 8091
subst 7993 8028 7996 8082 8092
subst 7993 7996 7984 8025 8093
* 7989 123
* 7991 4954
= 8096 8083
refl 8095
law 8098
subst 8097 123 4609 7284 8099
* 1 4954
= 7986 8101
spec 4679 5 4680
refl 7985
law 8104
subst 8102 5093 7989 8103 8105
subst 7988 8095 7990 8100 8106
subst 7988 7990 7984 8094 8107
subst 7987 7985 7984 8108 8105
+ 1462 1352
+ 64 8110
+ 1349 8111
+ 1532 787
+ 2103 8113
+ 2208 8114
= 8115 1
+ 1349 8110
+ 64 8117
+ 2208 8113
+ 2103 8119
= 8120 2104
= 8119 1
+ 1349 1352
+ 1462 8123
+ 2208 787
+ 1532 8125
= 8126 8006
+ 2208 1
+ 1 2208
= 8128 8129
spec 15 1349 1011
spec 8130 1352 8131
refl 8124
law 8133
subst 8127 8123 7982 8132 8134
+ 2208 8006
+ 1532 8128
= 8136 8137
+ 1717 8
+ 1717 1
+ 5 8140
= 8139 8141
all 8142
spec 34 1349 1011
spec 8143 1462 8144
spec 8138 1352 8145
subst 8122 8124 7983 8135 8146
refl 8118
law 8148
subst 8121 8117 7983 8147 8149
+ 2208 2104
+ 2103 8128
= 8151 8152
spec 8143 64 8144
spec 8153 8110 8154
subst 8116 8118 7984 8150 8155
* 5093 1
+ 1352 8157
+ 1349 8158
+ 2208 7972
= 8160 8128
= 7972 1
+ 64 1462
+ 1352 8163
+ 2103 1532
+ 787 8165
= 8166 1
+ 1352 1462
+ 64 8168
+ 787 1532
+ 2103 8170
= 8171 2104
= 7306 8066
spec 15 1352 1011
spec 8173 1462 8174
refl 8169
law 8176
subst 8172 8168 8110 8175 8177
spec 7308 1462 7315
subst 8167 8169 8111 8178 8179
= 7972 7306
= 7971 1
* 7989 1
* 7991 5
= 8184 1
+ 59 561
+ 69 1273
= 8187 1
+ 64 561
+ 2103 1273
= 8190 2104
refl 8189
law 8192
subst 8191 561 1462 1664 8193
= 8187 5350
refl 8186
law 8196
subst 8195 59 64 1096 8197
subst 8188 8189 8163 8194 8198
spec 8085 1 8091
subst 8185 8186 8163 8199 8200
= 7971 64
refl 8157
law 8203
subst 8202 5093 7989 8103 8204
subst 8182 8183 8163 8201 8205
refl 8158
law 8207
subst 8181 8157 8163 8206 8208
subst 8162 8164 8111 8180 8209
refl 8159
law 8211
subst 8161 8158 8111 8210 8212
+ 1 7972
= 7973 8214
+ 982 8158
refl 8216
law 8217
subst 8215 982 1349 1363 8218
subst 7981 8159 8112 8213 8219
subst 7981 8112 7984 8156 8220
subst 7981 7984 7985 8109 8221
subst 7975 123 17 7980 8222
subst 7964 5093 137 7970 8223
mp 7960 7961 8224
intro 8225
mp 7957 1011 8226
intro 8227
gen 8228
mp 126 1011 8229
intro 8230
dne 8231
mp 7952 1011 8232
intro 8233
gen 8234
mp 141 1011 8235
intro 8236
dne 8237
intro 8238
intro 8239
gen 8240
gen 8241
gen 8242
gen 8243
mp 168 7948 8244
intro 8245
+ 257 122
+ 8247 1
= 8248 143
imp 8249 89
all 8250
imp 8251 89
+ 768 137
+ 8253 1
= 8254 8247
imp 8255 89
all 8256
imp 8257 89
+ 8247 8
= 8259 143
spec 8256 8 1011
+ 8253 18
= 8262 4609
+ 7965 1
= 8262 8264
= 8262 1
+ 122 257
+ 5 8267
+ 1 8268
+ 5093 123
+ 7965 4954
= 1 8271
= 8271 1
+ 7989 4609
+ 7991 7188
= 8275 1
+ 1 8267
+ 5 8277
spec 32 8267 7890
+ 257 4609
+ 5 8280
+ 768 7188
+ 17 8282
= 8283 25
= 8282 1
+ 1 8247
+ 5 8253
= 8287 8
spec 4679 122 4680
refl 8286
law 8290
subst 8288 8247 8267 8289 8291
+ 1189 8
+ 5 4807
= 8293 8294
all 8295
spec 34 257 1011
spec 8296 1 8297
spec 4569 122 8298
subst 8285 8286 8277 8292 8299
refl 8281
law 8301
subst 8284 8280 8277 8300 8302
+ 7991 1
+ 17 4567
= 8304 8305
spec 7901 257 7902
spec 8306 4609 8307
subst 8276 8281 8278 8303 8308
subst 8276 8278 8269 8279 8309
+ 7989 123
+ 7991 4954
= 8312 8304
refl 8311
law 8314
subst 8313 123 4609 7284 8315
+ 1 4954
= 8271 8317
refl 8270
law 8319
subst 8318 5093 7989 8103 8320
subst 8273 8311 8274 8316 8321
subst 8273 8274 8269 8310 8322
subst 8272 8270 8269 8323 8320
+ 8267 13
+ 137 768
+ 8326 5022
= 8327 1
+ 1 7989
+ 122 8329
+ 5 7991
+ 137 8331
= 8332 1
+ 122 7989
+ 1 8334
+ 137 7991
+ 5 8336
= 8337 8
+ 137 25
= 8339 7898
spec 7347 5 7348
spec 8340 257 8341
refl 8335
law 8343
subst 8338 8334 8268 8342 8344
spec 7343 7989 7349
subst 8333 8335 8269 8345 8346
+ 257 13
+ 122 8348
+ 768 5022
+ 137 8350
= 8351 138
= 8350 1
+ 1 5093
+ 5 7965
= 8355 8
refl 8354
law 8357
subst 8356 5093 7989 8103 8358
spec 4569 5 8298
subst 8353 8354 8329 8359 8360
refl 8349
law 8362
subst 8352 8348 8329 8361 8363
+ 8326 1
+ 137 4567
= 8365 8366
= 5094 7344
all 8368
spec 23 122 1011
spec 8369 257 8370
spec 8367 13 8371
subst 8328 8349 8330 8364 8372
subst 8328 8330 8269 8347 8373
+ 8267 8
+ 8326 18
= 8376 8365
refl 8375
law 8378
subst 8377 8 13 5044 8379
+ 1 18
= 8262 8381
refl 8259
law 8383
subst 8382 8247 8267 8289 8384
subst 8266 8375 8325 8380 8385
subst 8266 8325 8269 8374 8386
subst 8266 8269 8270 8324 8387
subst 8265 123 17 7980 8388
subst 8263 5093 137 7970 8389
mp 8260 8261 8390
intro 8391
mp 8258 1011 8392
intro 8393
gen 8394
mp 126 1011 8395
intro 8396
dne 8397
mp 8252 1011 8398
intro 8399
gen 8400
mp 141 1011 8401
intro 8402
dne 8403
intro 8404
intro 8405
gen 8406
gen 8407
gen 8408
gen 8409
mp 155 8246 8410
intro 8411
= 7341 17
spec 6468 8 1011
+ 257 18
= 8415 1
= 8415 13
= 1 7872
refl 4954
law 8419
subst 8418 4954 122 1011 8420
subst 3146 122 4954 8421 6282
+ 1 7188
+ 7872 5
= 1 8424
= 8424 1
+ 17 257
+ 8427 5
= 8428 1
+ 5 4222
spec 32 137 7890
+ 17 5093
= 8432 25
spec 4334 1 4335
refl 7342
law 8435
subst 8433 138 4222 8434 8436
+ 8427 1
+ 17 4332
= 8438 8439
spec 7901 137 7902
spec 8440 1 8441
subst 8429 7342 8430 8437 8442
subst 8429 8430 8423 8431 8443
= 8424 13
spec 4334 5 4335
refl 5082
law 8447
subst 8445 4954 7188 8446 8448
subst 8426 7922 8423 8444 8449
subst 8425 5082 8423 8450 8448
+ 137 13
+ 257 5022
= 8453 1
+ 5 7872
= 8455 8
refl 8317
law 8457
subst 8456 4954 7188 8446 8458
spec 4570 1 4571
spec 7346 5 8460
subst 8454 8317 8423 8459 8461
= 8415 4332
refl 7341
law 8464
subst 8463 8 13 5044 8465
subst 8416 8452 8423 8462 8466
subst 8416 8423 5082 8451 8467
subst 8417 4954 122 8422 8468
subst 8416 123 17 7980 8469
mp 8413 8414 8470
intro 8471
mp 6470 1011 8472
intro 8473
gen 8474
mp 126 1011 8475
intro 8476
dne 8477
mp 5482 1011 8478
intro 8479
gen 8480
mp 126 1011 8481
intro 8482
dne 8483
intro 8484
intro 8485
gen 8486
gen 8487
gen 8488
mp 136 8412 8489
intro 8490
= 4141 1
spec 116 0 1011
= 5536 1
subst 8494 5 1 1011 4143
mp 8492 8493 8495
intro 8496
intro 8497
gen 8498
gen 8499
mp 121 8491 8500
intro 8501
spec 110 1 1011
mp 3 8503 3428
intro 8504
gen 8505
mp 113 8502 8506
intro 8507
= 1103 1
spec 105 0 1011
mp 8509 8510 5595
intro 8511
gen 8512
mp 108 8508 8513
intro 8514
* 1 0
= 8516 0
spec 100 0 1011
mul0 1
law 8519
mp 8517 8518 8520
intro 8521
gen 8522
mp 103 8515 8523
intro 8524
spec 95 1 1011
spec 56 1 1011
mp 56 8526 8527
intro 8528
gen 8529
mp 98 8525 8530
intro 8531
spec 90 51 1011
mp 53 8533 7255
intro 8534
gen 8535
mp 93 8532 8536
intro 8537
* 69 203
* 17 231
= 8539 8540
imp 84 8541
all 8542
* 59 0
* 5 8516
= 8544 8545
ind 84
* 69 0
= 8548 1
= 3212 70
= 1 3732
refl 8516
law 8552
subst 8551 8516 0 8520 8553
refl 3732
law 8555
subst 8550 0 8516 8554 8556
= 1 3212
mul0 5
law 8559
subst 8558 3732 0 8560 8556
subst 2856 3732 8545 8557 8561
mul0 59
law 8563
subst 8549 0 8545 8562 8564
mp 8546 8547 8565
* 324 6
= 8567 1
+ 82 69
* 324 5
+ 8570 324
= 8571 1
+ 83 69
* 122 69
+ 8574 324
= 8575 1
+ 59 5
* 17 8577
+ 69 17
* 122 8579
= 8580 370
= 1 7162
mulS 5 1
law 8583
refl 231
law 8585
subst 8582 231 8577 8584 8586
refl 8578
law 8588
subst 8581 8577 231 8587 8589
= 1 8580
* 122 360
+ 8574 370
= 8592 8593
* 137 8
+ 294 593
= 8595 8596
all 8597
spec 74 17 1011
spec 8598 59 8599
spec 8594 5 8600
subst 8591 8578 8573 8601 8589
subst 8576 8578 8540 8590 8602
+ 1 324
= 8571 8604
refl 8569
law 8606
subst 8605 82 83 1011 8607
subst 8572 8573 8540 8603 8608
mulS 69 1
law 8610
subst 8568 8569 8540 8609 8611
intro 8612
gen 8613
mp 8543 8566 8614
gen 8615
gen 8616
mp 87 8538 8617
intro 8618
* 5054 5
= 8620 1
* 1 18
* 5 5054
= 8623 1
+ 1093 64
+ 1352 2103
= 8626 1
+ 70 64
+ 158 2103
= 8629 338
spec 66 1 1011
spec 65 5 8631
refl 8628
law 8633
subst 8630 64 59 8632 8634
= 8626 7253
spec 65 17 8631
refl 8625
law 8638
subst 8636 1093 70 8637 8639
subst 8627 8628 77 8635 8640
* 5 123
+ 1352 59
= 8642 8643
spec 73 17 7262
spec 8644 5 8645
subst 8624 8625 77 8641 8646
* 5054 1
* 1 5054
= 8648 8649
spec 66 18 1011
spec 8650 1 8651
subst 8621 8622 77 8647 8652
gen 8653
gen 8654
gen 8655
mp 81 8619 8656
intro 8657
* 17 7404
+ 69 230
= 8659 8660
imp 72 8661
all 8662
* 5 1103
+ 59 3732
= 8664 8665
ind 72
* 17 4141
= 8668 1
= 69 1
+ 59 0
+ 69 0
= 8672 360
refl 8671
law 8674
subst 8673 0 3732 8561 8675
= 1 8672
add0 59
law 8678
subst 8677 8671 59 8679 8675
subst 8670 8671 8665 8676 8680
= 8668 70
refl 8664
law 8683
subst 8682 1103 1 5595 8684
subst 8669 59 8665 8681 8685
mp 8666 8667 8686
* 122 7419
= 8688 1
* 17 9
* 122 7417
= 8691 1
+ 68 17
* 122 18
+ 8694 122
= 8695 1
+ 71 17
+ 324 158
+ 8698 122
= 8699 1
+ 70 17
+ 69 8701
+ 158 122
+ 324 8703
= 8704 325
mulS 17 1
law 8706
subst 7080 230 8701 8707 7082
refl 8702
law 8709
subst 8705 8701 230 8708 8710
+ 8698 1
+ 324 338
= 8712 8713
+ 3487 1
+ 284 8
= 8715 8716
all 8717
spec 23 69 1011
spec 8718 70 8719
spec 8714 17 8720
subst 8700 8702 8660 8711 8721
= 8695 4609
refl 8693
law 8724
subst 8723 68 71 1011 8725
subst 8696 8697 8660 8722 8726
mulS 17 8
law 8728
subst 8692 8693 8660 8727 8729
= 8688 370
refl 8659
law 8732
subst 8731 7404 9 7422 8733
subst 8689 8690 8660 8730 8734
intro 8735
gen 8736
mp 8663 8687 8737
gen 8738
gen 8739
mp 75 8658 8740
intro 8741
* 203 5
= 231 8743
imp 65 8744
all 8745
= 8516 48
ind 65
= 3732 1
subst 8749 0 48 6290 8520
mp 8747 8748 8750
= 7162 1
= 8579 1
+ 64 5
* 6 17
= 1 8755
spec 62 1 1011
spec 61 5 8757
refl 8743
law 8759
subst 8756 8743 8754 8758 8760
= 8579 42
refl 8577
law 8763
subst 8762 59 64 1011 8764
subst 8753 8754 8743 8761 8765
subst 8752 8577 8743 8766 8584
intro 8767
gen 8768
mp 8746 8751 8769
gen 8770
mp 67 8742 8771
intro 8772
* 6 203
+ 231 203
= 8774 8775
imp 61 8776
all 8777
+ 8516 0
= 5869 8779
ind 61
= 5873 1
+ 3732 0
= 1 8783
add0 8516
law 8785
refl 8779
law 8787
subst 8784 8779 8516 8786 8788
subst 2856 8516 8779 8789 8554
subst 8782 0 8779 8790 5877
mp 8780 8781 8791
* 178 6
= 8793 1
+ 6496 178
= 8795 1
+ 60 6
+ 69 5
+ 8798 178
= 8799 1
+ 60 5
s 8801
+ 8798 17
s 8803
= 8804 1
+ 8577 1
s 8806
+ 8579 5
s 8808
= 8809 1
+ 8577 203
+ 8579 6
= 8812 7690
refl 8811
law 8814
subst 8813 8577 231 8587 8815
= 1 8812
addS 8577 1
law 8818
subst 8817 8811 8807 8819 8815
subst 8810 8811 8775 8816 8820
= 8804 203
+ 8798 1
+ 360 5
= 8823 8824
+ 3419 1
+ 325 5
= 8826 8827
all 8828
spec 29 59 1011
spec 8829 1 8830
spec 8825 5 8831
refl 8802
law 8833
subst 8822 8801 8806 8832 8834
subst 8805 8807 8775 8821 8835
addS 60 5
law 8837
subst 8800 8802 8775 8836 8838
= 8795 7694
subst 8840 58 60 1011 6010
subst 8796 8797 8775 8839 8841
mulS 6 1
law 8843
subst 8794 6008 8775 8842 8844
intro 8845
gen 8846
mp 8778 8792 8847
gen 8848
mp 63 8773 8849
intro 8850
* 51 203
= 8852 203
imp 56 8853
all 8854
* 51 0
= 8856 0
ind 56
mul0 51
law 8859
mp 8857 8858 8860
* 51 6
= 8862 1
+ 55 51
+ 946 51
= 8865 1
+ 55 0
s 8867
+ 946 0
s 8869
= 8870 1
s 55
s 946
= 8873 203
refl 8872
law 8875
subst 8874 55 1 1011 8876
= 8870 203
add0 55
law 8879
refl 8868
law 8881
subst 8878 8867 55 8880 8882
subst 8871 8872 203 8877 8883
addS 55 0
law 8885
subst 8866 8868 203 8884 8886
mulS 51 1
law 8888
subst 8863 8864 203 8887 8889
intro 8890
gen 8891
mp 8855 8861 8892
mp 57 8851 8893
intro 8894
= 7251 1
+ 8516 1
+ 3732 5
= 8898 1
= 8898 13
refl 8897
law 8901
subst 8900 8516 0 8520 8902
subst 8899 2 1 3428 8903
mulS 1 0
law 8905
subst 8896 8897 1 8904 8906
gen 8907
mp 54 8895 8908
intro 8909
* 0 203
= 8911 0
imp 49 8912
all 8913
* 0 0
= 8915 0
ind 49
mul0 0
law 8918
mp 8916 8917 8919
* 0 6
= 8921 1
+ 48 0
+ 815 0
= 8924 1
add0 48
law 8926
subst 8925 48 0 1011 8927
mulS 0 1
law 8929
subst 8922 8923 0 8928 8930
intro 8931
gen 8932
mp 8914 8920 8933
mp 50 8910 8934
intro 8935
= 123 25
imp 8937 6336
= 138 8
imp 8939 3505
all 8940
spec 40 17 1011
spec 8941 5 8942
spec 8938 1 8943
= 145 1
= 4578 1
spec 14 5 5586
subst 8946 13 8 8947 1011
subst 8945 42 8 8948 4612
mp 36 8944 8949
intro 8950
gen 8951
gen 8952
gen 8953
mp 47 8936 8954
intro 8955
+ 17 203
= 8957 7404
imp 8958 37
imp 38 8959
all 8960
= 4141 1103
imp 8962 114
ind 38
subst 8494 1103 1 5595 1011
subst 301 4141 1 8965 7708
intro 8966
mp 8963 8964 8967
= 7771 9
inj 25 8
law 8970
+ 122 6
= 8972 1
subst 8973 7404 9 7422 1011
= 1 8972
addS 17 1
law 8976
refl 8957
law 8978
subst 8975 8957 7771 8977 8979
subst 7774 8957 9 8974 8980
mp 8969 8971 8981
mp 36 1011 8982
intro 8983
intro 8984
gen 8985
mp 8961 8968 8986
gen 8987
gen 8988
mp 41 8956 8989
intro 8990
+ 122 18
= 8992 1
+ 5054 5
= 8994 1
+ 5022 1
+ 5148 1
+ 17 123
= 8997 8998
spec 7901 17 7902
spec 8999 1 9000
= 8994 13
spec 4610 5 4611
refl 19
law 9004
subst 9002 18 5022 9003 9005
subst 8995 8996 31 9001 9006
= 1 8994
+ 5054 1
+ 122 25
= 9009 9010
= 5082 7341
all 9012
spec 23 17 1011
spec 9013 5 9014
spec 9011 1 9015
subst 9008 19 20 9016 9005
subst 8993 19 31 9007 9017
gen 9018
gen 9019
gen 9020
mp 35 8991 9021
intro 9022
+ 17 13
+ 145 17
= 1 9025
spec 9013 1 9014
spec 7900 5 9027
refl 26
law 9029
subst 9026 26 9024 9028 9030
= 8992 123
refl 20
law 9033
subst 9032 8 13 5044 9034
subst 8993 9024 26 9031 9035
subst 8995 20 26 9036 9016
gen 9037
gen 9038
gen 9039
mp 30 9023 9040
intro 9041
+ 18 203
+ 17 7404
= 9043 9044
imp 21 9045
all 9046
+ 8 0
+ 5 1103
= 9048 9049
ind 21
+ 18 0
= 9052 1
= 18 25
= 1 4141
refl 1103
law 9056
subst 9055 1103 1 5595 9057
refl 8
law 9059
subst 9054 1 1103 9058 9060
add0 8
law 9062
subst 9053 8 9049 9061 9063
mp 9050 9051 9064
+ 5054 6
= 9066 1
s 19
s 8994
= 9069 1
s 20
s 8992
= 9072 1
+ 17 9
+ 122 7417
= 9075 123
refl 9074
law 9077
subst 9076 9 7404 7425 9078
= 1 9075
addS 17 8
law 9081
subst 9080 9074 9071 9082 9078
subst 9073 9074 9044 9079 9083
= 9069 203
refl 9068
law 9086
subst 9085 19 20 1011 9087
subst 9070 9071 9044 9084 9088
addS 18 1
law 9090
subst 9067 9068 9044 9089 9091
intro 9092
gen 9093
mp 9047 9065 9094
gen 9095
gen 9096
mp 24 9042 9097
intro 9098
+ 203 5
= 7404 9100
imp 14 9101
all 9102
= 1103 2
ind 14
= 1 5083
refl 2
law 9107
subst 9106 2 1 3428 9108
subst 8492 1 2 9109 5595
mp 9104 9105 9110
s 13
+ 6 17
= 1 9113
spec 11 1 1011
spec 10 5 9115
refl 9100
law 9117
subst 9114 9100 9112 9116 9118
= 7417 203
refl 9
law 9121
subst 9120 8 13 1011 9122
subst 7418 9112 9100 9119 9123
subst 7702 9 9100 9124 7422
intro 9125
gen 9126
mp 9103 9111 9127
gen 9128
mp 16 9099 9129
intro 9130
+ 6 203
s 7404
= 9132 9133
imp 10 9134
all 9135
+ 203 0
= 9137 5592
ind 10
+ 6 0
= 9140 1
subst 7643 1 1103 9058 7665
add0 203
law 9143
subst 9141 203 5592 9142 9144
mp 9138 9139 9145
+ 178 6
= 9147 1
s 7
s 7703
= 9150 1
s 9
s 7417
= 9153 203
refl 9152
law 9155
subst 9154 9 7404 7425 9156
= 9150 203
refl 9149
law 9159
subst 9158 7 9 1011 9160
subst 9151 9152 9133 9157 9161
addS 6 1
law 9163
subst 9148 9149 9133 9162 9164
intro 9165
gen 9166
mp 9136 9146 9167
gen 9168
mp 12 9131 9169
intro 9170
+ 0 203
= 9172 203
imp 3 9173
all 9174
+ 0 0
= 9176 0
ind 3
add0 0
law 9179
mp 9177 9178 9180
+ 0 6
= 9182 1
s 2
s 5083
= 9185 203
refl 9184
law 9187
subst 9186 2 1 1011 9188
addS 0 1
law 9190
subst 9183 9184 203 9189 9191
intro 9192
gen 9193
mp 9175 9181 9194
mp 4 9171 9195"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((n0 * n2) = (n0 * n1)) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = (n0 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n1) * n3) = n2) → False)) → False)))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((n0 * n2) = (n0 * n1))) ∧ ((∃ n2 : Nat, ((n1 * n2) = (n0 * n1))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n2)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, (((n0 * n1) * n3) = n2)))))))))) :=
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
