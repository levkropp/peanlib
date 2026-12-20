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
  peanis_table% "v n2
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
z
= 14 38
= 1 38
imp 39 40
s 38
+ 42 1
= 43 0
imp 44 5
all 45
imp 46 5
s 14
+ 48 1
= 49 9
imp 50 5
all 51
imp 52 5
* 0 14
+ 54 1
* 3 9
= 55 56
imp 57 5
imp 53 58
imp 59 5
imp 60 5
all 61
imp 62 5
imp 47 63
imp 64 5
imp 41 65
imp 66 5
* 3 1
= 68 14
imp 69 5
all 70
imp 71 5
* 9 1
= 73 14
imp 74 5
all 75
imp 76 5
* 16 1
= 78 14
imp 79 5
all 80
imp 81 5
= 2 14
imp 83 5
all 84
imp 85 5
imp 72 86
imp 82 87
all 88
imp 89 5
imp 77 90
imp 91 5
imp 92 5
imp 72 93
imp 94 5
imp 67 95
imp 37 96
all 97
all 98
all 99
all 100"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
+ 51 1
= 233 5
imp 234 86
all 235
imp 236 86
imp 237 199
all 238
= 7 17
imp 240 86
all 241
imp 242 86
imp 202 243
all 244
all 245
s 129
+ 247 1
v n5
s 249
= 248 250
imp 251 86
all 252
imp 253 86
* 247 5
+ 255 114
= 256 249
* 247 1
+ 258 17
= 259 249
imp 260 206
imp 257 261
imp 254 262
all 263
all 264
all 265
all 266
all 267
all 268
s 114
+ 270 1
= 271 249
imp 272 86
all 273
imp 274 86
* 129 114
+ 276 17
= 277 249
imp 278 86
imp 275 279
imp 280 86
= 7 249
imp 282 86
all 283
imp 284 86
* 129 5
+ 286 1
= 287 249
imp 288 86
imp 285 289
imp 290 86
= 114 5
= 17 1
imp 293 86
imp 292 294
imp 295 86
imp 291 296
imp 281 297
all 298
all 299
all 300
all 301
all 302
all 303
= 17 0
= 5 0
imp 305 306
= 233 114
imp 308 86
all 309
imp 310 86
= 7 129
imp 312 86
all 313
imp 314 86
* 114 17
+ 316 1
= 317 129
imp 318 86
imp 315 319
imp 320 86
imp 321 86
all 322
imp 323 86
imp 311 324
imp 325 86
imp 307 326
imp 327 86
imp 305 193
+ 150 1
= 330 129
imp 331 86
imp 315 332
imp 333 86
imp 334 86
all 335
imp 336 86
imp 311 337
imp 338 86
imp 329 339
imp 340 86
imp 341 106
imp 328 342
all 343
all 344
all 345
all 346
= 7 114
imp 348 86
all 349
imp 350 86
+ 66 1
= 352 114
imp 353 86
imp 351 354
imp 355 86
imp 356 328
all 357
all 358
all 359
all 360
* 114 1
= 362 17
imp 363 86
all 364
imp 365 86
= 330 17
imp 367 86
imp 315 368
imp 369 86
imp 370 86
all 371
imp 372 86
imp 311 373
imp 374 86
imp 329 375
imp 376 86
= 67 5
imp 377 378
imp 366 379
all 380
all 381
all 382
= 362 66
imp 384 86
all 385
imp 386 86
imp 366 387
all 388
all 389
all 390
imp 218 86
all 392
imp 393 86
imp 394 193
all 395
= 56 17
imp 397 86
all 398
imp 399 86
imp 400 400
imp 94 401
all 402
imp 403 86
imp 89 404
imp 405 86
imp 406 86
imp 94 407
imp 408 86
all 409
= 233 6
imp 411 86
all 412
imp 413 86
all 414
= 7 270
imp 416 86
all 417
imp 418 86
* 270 1
+ 420 5
= 421 17
imp 422 86
all 423
imp 424 86
imp 425 86
imp 419 426
imp 427 86
imp 428 86
all 429
imp 430 86
all 431
all 432
imp 356 86
all 434
imp 435 86
imp 436 86
all 437
imp 438 86
imp 237 439
all 440
all 441
= 1 114
imp 305 443
+ 362 5
= 445 129
imp 446 86
all 447
imp 448 86
imp 449 86
imp 351 450
imp 451 86
imp 311 452
imp 453 86
imp 444 454
imp 455 86
imp 356 456
all 457
all 458
all 459
all 460
= 1 17
imp 306 462
= 233 17
imp 464 86
all 465
imp 466 86
+ 67 5
= 468 114
imp 469 86
all 470
imp 471 86
imp 472 86
imp 243 473
imp 474 86
imp 467 475
imp 476 86
imp 463 477
imp 478 86
imp 479 86
all 480
imp 481 86
all 482
all 483
imp 175 110
all 485
all 486
= 56 114
imp 488 86
all 489
imp 490 86
= 56 129
imp 492 86
all 493
imp 494 86
imp 491 400
imp 495 496
all 497
imp 498 86
imp 400 499
imp 500 86
imp 501 86
imp 491 502
imp 503 86
imp 495 400
imp 491 505
all 506
imp 507 86
imp 491 508
imp 509 86
imp 510 86
imp 400 511
imp 512 86
imp 504 513
all 514
all 515
all 516
= 362 18
imp 518 86
all 519
imp 520 86
= 362 5
imp 522 86
all 523
imp 524 86
imp 521 525
imp 366 526
all 527
all 528
all 529
imp 521 366
imp 525 531
all 532
all 533
all 534
+ 17 150
+ 0 362
= 536 537
imp 538 86
all 539
imp 540 86
imp 541 86
all 542
imp 543 86
imp 378 86
all 545
imp 546 86
imp 544 547
all 548
all 549
* 249 5
+ 129 551
* 249 1
+ 114 553
= 552 554
imp 555 86
all 556
imp 557 86
imp 558 86
all 559
imp 560 86
+ 114 551
+ 17 553
= 562 563
imp 564 86
all 565
imp 566 86
imp 567 86
all 568
imp 569 86
= 552 563
imp 571 86
all 572
imp 573 86
imp 574 86
all 575
imp 576 86
imp 570 577
imp 561 578
all 579
all 580
all 581
all 582
+ 114 286
* 129 1
+ 17 585
= 584 586
imp 587 86
all 588
imp 589 86
imp 590 86
all 591
imp 592 86
+ 17 286
+ 114 585
= 594 595
imp 596 86
all 597
imp 598 86
imp 599 86
all 600
imp 601 86
imp 593 602
all 603
all 604
all 605
= 585 114
imp 607 86
all 608
imp 609 86
imp 593 570
imp 610 611
all 612
all 613
all 614
all 615
imp 547 544
all 617
all 618
= 56 249
imp 620 86
all 621
imp 622 86
imp 623 400
imp 495 624
all 625
imp 626 86
imp 495 627
imp 628 86
imp 629 86
imp 491 630
imp 631 86
imp 491 624
all 633
imp 634 86
imp 495 635
imp 636 86
imp 637 86
imp 400 638
imp 639 86
imp 632 640
imp 561 641
all 642
all 643
all 644
all 645
imp 306 193
imp 467 436
imp 648 86
imp 647 649
imp 650 86
imp 651 86
all 652
imp 653 86
all 654
all 655
imp 456 356
imp 328 657
imp 311 658
all 659
all 660
all 661
all 662
imp 456 353
imp 328 664
all 665
all 666
all 667
all 668
+ 129 362
= 536 670
imp 671 86
all 672
imp 673 86
imp 674 86
all 675
imp 676 86
imp 479 677
all 678
all 679
all 680
= 114 0
= 5 17
imp 682 683
= 233 129
imp 685 86
all 686
imp 687 86
= 171 129
imp 689 86
all 690
imp 691 86
+ 585 17
= 693 114
imp 694 86
all 695
imp 696 86
imp 697 86
imp 692 698
imp 699 86
imp 688 700
imp 701 86
imp 684 702
imp 703 86
imp 623 505
all 705
imp 706 86
imp 491 707
imp 708 86
imp 709 86
imp 495 710
imp 711 86
imp 640 712
imp 704 713
all 714
all 715
all 716
all 717
= 25 114
imp 719 86
all 720
imp 721 86
imp 504 86
all 723
imp 724 86
imp 722 725
all 726
all 727
all 728
all 725
all 730
imp 547 525
imp 366 732
all 733
all 734
all 735
* 316 1
= 737 150
imp 738 86
all 739
imp 740 86
imp 547 741
all 742
all 743
all 744
imp 305 86
imp 741 547
imp 746 747
all 748
all 749
all 750
= 362 249
imp 752 86
all 753
imp 754 86
= 362 129
imp 756 86
all 757
imp 758 86
v n6
= 56 760
imp 761 86
all 762
imp 763 86
imp 623 495
imp 764 765
all 766
imp 767 86
imp 759 768
imp 769 86
imp 770 86
imp 755 771
imp 772 86
* 17 249
= 56 774
imp 775 86
all 776
imp 777 86
* 17 129
= 56 779
imp 780 86
all 781
imp 782 86
* 17 114
= 56 784
imp 785 86
all 786
imp 787 86
imp 783 788
imp 778 789
imp 773 790
all 791
all 792
all 793
all 794
all 795
= 0 0
imp 797 193
= 233 0
imp 799 86
all 800
imp 801 86
= 7 0
imp 803 86
all 804
imp 805 86
* 0 5
+ 807 1
= 808 17
imp 809 86
imp 806 810
imp 811 86
imp 812 86
all 813
imp 814 86
imp 802 815
imp 816 86
imp 798 817
imp 818 86
imp 819 193
all 820
all 821
imp 306 86
= 585 5
imp 824 86
all 825
imp 826 86
= 553 5
imp 828 86
all 829
imp 830 86
imp 827 547
imp 831 832
all 833
imp 834 86
imp 525 835
imp 836 86
imp 837 86
imp 827 838
imp 839 86
hyp
= 67 114
imp 842 86
all 843
imp 844 86
imp 495 491
imp 623 846
all 847
imp 848 86
imp 845 849
= 67 129
imp 851 86
all 852
imp 853 86
imp 850 86
imp 855 86
imp 854 856
mp 855 841 841
intro 858
intro 859
mp 857 841 860
intro 861
dne 862
mp 845 841 841
intro 864
intro 865
mp 850 863 866
intro 867
dne 868
= 553 17
imp 870 86
all 871
imp 872 86
spec 871 1 841
= 114 195
imp 875 86
all 876
spec 200 17 841
mp 746 878 841
= 551 17
* 551 195
= 881 222
* 760 17
* 883 195
* 114 195
= 884 885
= 883 114
imp 886 887
v n7
* 889 114
* 890 195
= 891 223
= 890 5
imp 892 893
all 894
spec 231 551 841
spec 895 17 896
spec 888 1 897
* 883 1
= 899 362
* 883 129
= 901 1
* 249 150
* 760 148
= 904 1
* 249 129
* 760 249
= 907 1
* 1 129
= 585 909
spec 63 114 841
spec 910 17 911
= 1 276
imp 682 305
+ 276 1
= 915 907
imp 916 86
imp 285 917
imp 918 86
imp 919 86
all 920
imp 921 86
imp 688 922
imp 923 86
imp 914 924
imp 925 86
= 585 907
imp 927 86
all 928
imp 929 86
* 889 760
= 553 931
imp 932 86
all 933
imp 934 86
= 129 0
imp 936 193
= 233 249
imp 938 86
all 939
imp 940 86
= 7 760
imp 942 86
all 943
imp 944 86
+ 551 1
= 946 931
imp 947 86
imp 945 948
imp 949 86
imp 950 86
all 951
imp 952 86
imp 941 953
imp 954 86
imp 937 955
imp 956 86
imp 957 927
imp 935 958
* 760 1
= 960 17
imp 961 86
all 962
imp 963 86
= 249 0
imp 965 193
= 233 760
imp 967 86
all 968
imp 969 86
= 7 889
imp 971 86
all 972
imp 973 86
* 760 5
+ 975 1
= 976 17
imp 977 86
imp 974 978
imp 979 86
imp 980 86
all 981
imp 982 86
imp 970 983
imp 984 86
imp 966 985
imp 986 86
imp 987 828
imp 964 988
all 989
spec 382 114 841
spec 990 906 991
spec 959 17 992
= 585 760
imp 994 86
all 995
imp 996 86
= 553 889
imp 998 86
all 999
imp 1000 86
* 889 5
= 553 1002
imp 1003 86
all 1004
imp 1005 86
imp 1001 1006
= 960 66
imp 1008 86
all 1009
imp 1010 86
imp 964 1011
all 1012
spec 390 114 841
spec 1013 249 1014
spec 1007 129 1015
= 585 249
imp 1017 86
all 1018
imp 1019 86
= 56 889
imp 1021 86
all 1022
imp 1023 86
imp 764 623
imp 1024 1025
all 1026
imp 1027 86
imp 1020 1028
imp 1029 86
imp 1030 86
imp 997 1031
mp 997 841 841
intro 1033
intro 1034
mp 1032 841 1035
intro 1036
dne 1037
mp 997 1016 1038
mp 930 993 1039
mp 926 1040 841
refl 316
law 1042
subst 913 316 906 1041 1043
subst 908 316 784 912 1044
= 904 960
refl 903
law 1047
subst 1046 150 129 841 1048
subst 905 906 784 1045 1049
* 114 249
* 5 1051
= 1 904
* 5 114
* 249 1054
* 760 779
= 1056 1
* 249 114
* 5 1058
* 760 129
* 17 1060
= 1061 67
* 1 760
= 960 1063
spec 63 249 841
spec 1064 114 1065
refl 1059
law 1067
subst 1062 1058 1051 1066 1068
* 5 249
* 1070 114
* 17 760
* 1072 1
* 17 960
= 1073 1074
* 150 1
* 114 56
= 1076 1077
all 1078
spec 83 5 841
spec 1079 249 1080
spec 1075 114 1081
* 551 114
= 901 909
spec 1064 5 1065
refl 1083
law 1086
subst 1084 551 1070 1085 1087
= 1 901
* 760 67
= 899 1090
* 1002 1
* 889 56
= 1092 1093
all 1094
spec 83 249 841
spec 1095 5 1096
spec 1091 114 1097
subst 1089 1083 1055 1098 1087
subst 1057 1083 1071 1088 1099
subst 1057 1071 1059 1082 1100
subst 1057 1059 1052 1069 1101
spec 910 5 911
subst 1046 150 1054 1103 1048
subst 905 1055 1052 1102 1104
subst 1053 903 1052 1105 1048
* 1072 129
= 1107 1
subst 1108 1059 1052 1069 1082
subst 902 1071 1052 1109 1088
subst 902 1052 903 1106 1110
subst 902 903 784 1050 1111
subst 900 114 195 841 1112
mp 882 898 1113
mp 880 841 1114
intro 1115
gen 1116
mp 877 879 1117
intro 1118
dne 1119
mp 824 874 1120
intro 1121
mp 873 841 1122
intro 1123
gen 1124
mp 844 869 1125
intro 1126
dne 1127
mp 827 841 1128
mp 854 841 841
intro 1130
intro 1131
mp 857 841 1132
intro 1133
dne 1134
= 585 17
imp 1136 86
all 1137
imp 1138 86
spec 1137 1 841
= 286 17
* 286 195
= 1142 222
* 249 17
* 1144 195
= 1145 885
= 1144 114
imp 1146 1147
* 760 114
* 1149 195
= 1150 223
= 1149 5
imp 1151 1152
all 1153
spec 231 286 841
spec 1154 17 1155
spec 1148 1 1156
* 1144 1
= 1158 362
* 1144 129
= 1160 1
* 150 129
* 148 249
= 1163 1
* 1 249
= 1163 1165
refl 1162
law 1167
subst 1166 150 249 841 1168
subst 1164 906 784 1045 1169
* 114 129
* 5 1171
= 1 1163
* 1054 129
* 779 1
* 17 585
= 1175 1176
spec 1079 114 1080
spec 1177 129 1178
subst 1166 150 1054 1103 1168
subst 1164 1174 1172 1179 1180
subst 1173 1162 1172 1181 1168
* 5 129
* 1183 114
* 774 129
= 1185 1
* 5 276
* 17 906
= 1188 67
= 553 1165
spec 63 129 841
spec 1190 114 1191
refl 1187
law 1193
subst 1189 276 1171 1192 1194
* 774 1
* 17 553
= 1196 1197
spec 1079 129 1080
spec 1198 114 1199
subst 1186 1187 1172 1195 1200
= 1160 909
spec 1190 5 1191
* 286 114
refl 1204
law 1205
subst 1202 286 1183 1203 1206
subst 1161 1184 1172 1201 1207
subst 1161 1172 1162 1182 1208
subst 1161 1162 784 1170 1209
subst 1159 114 195 841 1210
mp 1143 1157 1211
mp 1141 841 1212
intro 1213
gen 1214
mp 877 879 1215
intro 1216
dne 1217
mp 522 1140 1218
intro 1219
mp 1139 841 1220
intro 1221
gen 1222
mp 853 1135 1223
intro 1224
dne 1225
mp 525 841 1226
= 553 1183
imp 1228 86
all 1229
= 553 1070
imp 1231 86
all 1232
imp 1233 86
* 5 760
= 553 1235
imp 1236 86
all 1237
imp 1238 86
imp 1032 86
= 553 760
imp 1241 86
all 1242
imp 1243 86
v n8
= 56 1245
imp 1246 86
all 1247
imp 1248 86
imp 1024 764
imp 1249 1250
all 1251
imp 1252 86
imp 1244 1253
imp 1254 86
imp 1255 86
imp 1001 1256
imp 1257 86
* 17 889
= 56 1259
imp 1260 86
all 1261
imp 1262 86
= 56 1072
imp 1264 86
all 1265
imp 1266 86
imp 1267 778
imp 1263 1268
imp 1258 1269
= 960 1245
imp 1271 86
all 1272
imp 1273 86
= 960 889
imp 1275 86
all 1276
imp 1277 86
v n9
= 56 1279
imp 1280 86
all 1281
imp 1282 86
imp 1249 1024
imp 1283 1284
all 1285
imp 1286 86
imp 1278 1287
imp 1288 86
imp 1289 86
imp 1274 1290
imp 1291 86
* 17 1245
= 56 1293
imp 1294 86
all 1295
imp 1296 86
imp 1263 1267
imp 1297 1298
imp 1292 1299
all 1300
= 362 1279
imp 1302 86
all 1303
imp 1304 86
= 362 1245
imp 1306 86
all 1307
imp 1308 86
v n10
= 56 1310
imp 1311 86
all 1312
imp 1313 86
imp 1283 495
imp 1314 1315
all 1316
imp 1317 86
imp 1309 1318
imp 1319 86
imp 1320 86
imp 1305 1321
imp 1322 86
* 17 1279
= 56 1324
imp 1325 86
all 1326
imp 1327 86
imp 1297 788
imp 1328 1329
imp 1323 1330
all 1331
all 1332
= 362 1310
imp 1334 86
all 1335
imp 1336 86
v n11
= 56 1338
imp 1339 86
all 1340
imp 1341 86
imp 1342 765
all 1343
imp 1344 86
imp 759 1345
imp 1346 86
imp 1347 86
imp 1337 1348
imp 1349 86
* 17 1310
= 56 1351
imp 1352 86
all 1353
imp 1354 86
imp 1355 789
imp 1350 1356
all 1357
all 1358
all 1359
spec 795 249 841
spec 1360 129 1361
spec 1333 114 1362
spec 1301 1 1363
spec 1270 129 1364
mp 1240 1365 841
= 960 5
imp 1367 86
all 1368
imp 1369 86
spec 1064 1 1065
= 1 975
refl 553
law 1373
subst 1372 553 5 841 1374
subst 293 553 1165 1371 1375
subst 1370 5 1165 1376 841
mp 1239 1366 1377
spec 1232 1 841
spec 1190 1 1191
mp 910 1379 1380
intro 1381
mp 1234 1378 1382
spec 608 1 841
= 249 195
imp 1385 86
all 1386
imp 936 86
spec 200 129 841
mp 1388 1389 841
= 286 114
= 1142 885
* 129 195
= 1145 1393
= 1144 129
imp 1394 1395
spec 1154 114 1155
spec 1396 1 1397
= 1158 585
* 1144 760
= 1400 1
* 906 5
* 907 17
= 1403 1
* 931 5
* 1245 889
* 1406 17
= 1407 1
* 889 975
* 889 17
* 1245 1410
= 1411 1
* 889 774
* 114 760
* 1245 1414
= 1415 1
* 1410 249
* 1245 114
* 1418 760
= 1419 1063
refl 1417
law 1421
subst 1420 1410 114 841 1422
* 249 889
* 17 1424
= 1 1419
= 1419 1
* 1259 249
* 114 1245
* 1429 760
= 1430 1
* 889 249
* 17 1432
* 1245 760
* 114 1434
= 1435 362
* 1245 1
* 1 1245
= 1437 1438
spec 63 889 841
spec 1439 249 1440
refl 1433
law 1442
subst 1436 1432 1424 1441 1443
* 1429 1
* 114 1437
= 1445 1446
* 286 1
* 129 56
= 1448 1449
all 1450
spec 83 17 841
spec 1451 889 1452
spec 1447 249 1453
subst 1431 1433 1425 1444 1454
spec 1439 17 1440
subst 1420 1410 1259 1456 1422
subst 1427 1428 1425 1455 1457
subst 1426 1417 1425 1458 1422
* 1418 1
* 1245 362
= 1460 1461
* 1279 5
* 1463 1
* 1279 56
= 1464 1465
all 1466
spec 83 889 841
spec 1467 17 1468
spec 1462 249 1469
subst 1426 1417 1413 1470 1422
subst 1416 1417 1428 1457 1471
subst 1416 1428 1433 1454 1472
subst 1416 1433 1425 1444 1473
subst 1416 1425 1417 1459 1474
subst 1416 1417 1051 1423 1475
= 1411 1437
refl 1409
law 1478
subst 1477 975 774 841 1479
subst 1412 1413 1051 1476 1480
* 760 889
* 5 1482
= 1 1411
* 889 1235
* 1245 1259
= 1486 1
* 5 931
* 17 1406
= 1489 67
spec 1439 760 1440
refl 1488
law 1492
subst 1490 931 1482 1491 1493
* 5 889
* 1495 760
* 1293 1
* 17 1437
= 1497 1498
spec 1079 889 1080
spec 1499 760 1500
* 1002 760
* 1245 17
* 1503 889
* 1 889
= 1504 1505
spec 1439 5 1440
refl 1502
law 1508
subst 1506 1002 1495 1507 1509
= 1 1504
* 1503 1
* 1245 67
= 1512 1513
spec 1467 5 1468
spec 1514 760 1515
subst 1511 1502 1485 1516 1509
subst 1487 1502 1496 1510 1517
subst 1487 1496 1488 1501 1518
subst 1487 1488 1483 1494 1519
* 889 1
= 1521 1505
spec 63 760 841
spec 1522 5 1523
subst 1477 975 1235 1524 1479
subst 1412 1485 1483 1520 1525
subst 1484 1409 1483 1526 1479
* 1482 5
* 889 1245
* 1529 17
= 1530 1
* 760 1495
* 889 1293
= 1533 1
* 1235 889
* 1259 1
* 17 1521
= 1536 1537
spec 1079 760 1080
spec 1538 889 1539
* 975 889
* 1410 1245
= 1542 1438
refl 1541
law 1544
subst 1543 975 1235 1524 1545
= 1 1542
* 1410 1
* 889 67
= 1548 1549
* 1245 5
* 1551 1
* 1245 56
= 1552 1553
all 1554
spec 83 760 841
spec 1555 5 1556
spec 1550 889 1557
subst 1547 1541 1532 1558 1545
subst 1534 1541 1535 1546 1559
subst 1534 1535 1483 1540 1560
* 760 1002
* 889 1503
= 1563 1521
refl 1562
law 1565
subst 1564 1002 1495 1507 1566
* 1529 1
* 889 1437
= 1568 1569
spec 1555 889 1556
spec 1570 5 1571
subst 1531 1562 1532 1567 1572
subst 1531 1532 1483 1561 1573
* 1 17
= 1407 1575
refl 1405
law 1577
subst 1576 931 1482 1491 1578
subst 1408 1528 1483 1574 1579
subst 1408 1483 1409 1527 1580
subst 1408 1409 1051 1481 1581
= 1403 1575
imp 965 936
+ 907 1
= 1585 1406
imp 1586 86
imp 974 1587
imp 1588 86
imp 1589 86
all 1590
imp 1591 86
imp 970 1592
imp 1593 86
imp 1584 1594
imp 1595 86
= 960 1406
imp 1597 86
all 1598
imp 1599 86
* 1279 1245
= 1521 1601
imp 1602 86
all 1603
imp 1604 86
= 760 0
imp 1606 193
= 233 889
imp 1608 86
all 1609
imp 1610 86
= 7 1245
imp 1612 86
all 1613
imp 1614 86
+ 1002 1
= 1616 1601
imp 1617 86
imp 1615 1618
imp 1619 86
imp 1620 86
all 1621
imp 1622 86
imp 1611 1623
imp 1624 86
imp 1607 1625
imp 1626 86
imp 1627 1597
imp 1605 1628
= 1437 17
imp 1630 86
all 1631
imp 1632 86
= 889 0
imp 1634 193
= 233 1245
imp 1636 86
all 1637
imp 1638 86
= 7 1279
imp 1640 86
all 1641
imp 1642 86
+ 1551 1
= 1644 17
imp 1645 86
imp 1643 1646
imp 1647 86
imp 1648 86
all 1649
imp 1650 86
imp 1639 1651
imp 1652 86
imp 1635 1653
imp 1654 86
= 1521 5
imp 1655 1656
imp 1633 1657
all 1658
spec 382 249 841
spec 1659 931 1660
spec 1629 129 1661
= 1521 1279
imp 1663 86
all 1664
imp 1665 86
= 1521 1463
imp 1667 86
all 1668
imp 1669 86
imp 1666 1670
= 1437 66
imp 1672 86
all 1673
imp 1674 86
imp 1633 1675
all 1676
spec 390 249 841
spec 1677 889 1678
spec 1671 760 1679
mp 1274 841 841
intro 1681
intro 1682
mp 1291 841 1683
intro 1684
dne 1685
mp 1274 1680 1686
mp 1600 1662 1687
mp 1596 1688 841
refl 1402
law 1690
subst 1583 906 931 1689 1691
subst 1404 1405 1051 1582 1692
* 129 249
* 5 1694
= 1 1403
* 1694 5
* 249 760
* 1698 17
= 1699 1
* 129 1070
* 249 1072
= 1702 1
* 1183 249
spec 1198 249 1199
* 286 249
= 1400 1063
refl 1706
law 1708
subst 1707 286 1183 1203 1709
= 1 1400
* 249 67
= 1158 1712
* 975 1
* 760 56
= 1714 1715
all 1716
spec 83 129 841
spec 1717 5 1718
spec 1713 249 1719
subst 1711 1706 1701 1720 1709
subst 1703 1706 1704 1710 1721
subst 1703 1704 1695 1705 1722
* 129 551
* 249 883
= 1725 553
refl 1724
law 1727
subst 1726 551 1070 1085 1728
* 1698 1
* 249 960
= 1730 1731
spec 1717 249 1718
spec 1732 5 1733
subst 1700 1724 1701 1729 1734
subst 1700 1701 1695 1723 1735
spec 1064 129 1065
subst 1583 906 1694 1737 1691
subst 1404 1697 1695 1736 1738
subst 1696 1402 1695 1739 1691
subst 1401 1704 1695 1705 1710
subst 1401 1695 1402 1740 1741
subst 1401 1402 1051 1693 1742
subst 1399 249 195 841 1743
mp 1392 1398 1744
mp 1391 841 1745
intro 1746
gen 1747
mp 1387 1390 1748
intro 1749
dne 1750
mp 363 1384 1751
intro 1752
mp 610 841 1753
intro 1754
gen 1755
mp 1230 1383 1756
intro 1757
dne 1758
mp 366 841 1759
intro 1760
gen 1761
mp 830 841 1762
intro 1763
dne 1764
intro 1765
intro 1766
gen 1767
mp 834 1227 1768
intro 1769
mp 837 1129 1770
intro 1771
mp 840 841 1772
intro 1773
imp 831 547
imp 1370 1775
all 1776
imp 1777 86
imp 827 1778
imp 1779 86
imp 1780 86
imp 831 1781
imp 1782 86
= 1 5
= 808 276
imp 1785 86
imp 806 1786
imp 1787 86
imp 1788 86
all 1789
imp 1790 86
imp 802 1791
imp 1792 86
imp 798 1793
imp 1794 86
= 808 906
imp 1796 86
imp 806 1797
imp 1798 86
imp 1799 86
all 1800
imp 1801 86
imp 802 1802
imp 1803 86
imp 798 1804
imp 1805 86
imp 1806 193
spec 821 316 841
spec 1807 1 1808
imp 193 306
* 5 17
+ 1811 1
= 1812 906
imp 1813 86
imp 243 1814
imp 1815 86
imp 1816 86
all 1817
imp 1818 86
imp 237 1819
imp 1820 86
imp 1810 1821
imp 1822 86
subst 1823 5 0 841 841
mp 1795 1809 1824
refl 1
law 1826
subst 1784 1 0 1825 1827
= 362 0
imp 1829 86
all 1830
imp 1831 86
= 48 5
imp 1833 86
all 1834
imp 1835 86
imp 827 1836
imp 831 1837
all 1838
imp 1839 86
imp 1832 1840
imp 1841 86
= 585 0
imp 1843 86
all 1844
imp 1845 86
spec 94 114 841
mp 1846 841 1847
spec 94 17 841
mp 1832 841 1849
imp 1370 827
imp 997 1851
imp 547 831
imp 873 1853
all 1854
spec 735 17 841
spec 1855 129 1856
spec 1852 1 1857
mp 755 841 841
intro 1859
intro 1860
mp 772 841 1861
intro 1862
dne 1863
mp 755 1858 1864
mp 831 1865 841
subst 400 17 0 841 1866
intro 1867
intro 1868
gen 1869
mp 1839 1850 1870
intro 1871
mp 1842 1848 1872
intro 1873
subst 1783 0 1 1828 1874
mp 840 841 1875
intro 1876
mp 823 1774 1877
intro 1878
dne 1879
intro 1880
intro 1881
gen 1882
gen 1883
gen 1884
gen 1885
intro 1886
mp 798 841 841
intro 1888
intro 1889
mp 818 841 1890
intro 1891
dne 1892
refl 0
law 1894
mp 797 1893 1895
intro 1896
gen 1897
gen 1898
mp 822 1887 1899
intro 1900
= 56 1414
imp 1902 86
all 1903
imp 1904 86
= 56 1051
imp 1906 86
all 1907
imp 1908 86
* 129 889
= 56 1910
imp 1911 86
all 1912
imp 1913 86
* 129 760
= 56 1915
imp 1916 86
all 1917
imp 1918 86
imp 1919 400
imp 1914 1920
all 1921
imp 1922 86
imp 1909 1923
imp 1924 86
imp 1925 86
imp 1905 1926
imp 1927 86
imp 1928 86
all 1929
* 249 1245
= 56 1931
imp 1932 86
all 1933
imp 1934 86
imp 1935 496
all 1936
imp 1937 86
imp 400 1938
imp 1939 86
imp 1940 86
imp 1914 1941
imp 1942 86
imp 1943 86
all 1944
imp 1945 86
spec 730 1183 841
spec 1946 1054 1947
= 67 1171
imp 1949 86
all 1950
imp 1951 86
= 362 1051
imp 1953 86
all 1954
imp 1955 86
= 362 1414
imp 1957 86
all 1958
imp 1959 86
mp 1925 841 841
intro 1961
intro 1962
mp 1927 841 1963
intro 1964
dne 1965
mp 1922 841 841
intro 1967
intro 1968
mp 1924 1966 1969
intro 1970
dne 1971
spec 1921 17 1972
= 774 774
spec 1958 249 841
refl 774
law 1976
mp 1974 1975 1977
intro 1978
mp 1960 1973 1979
= 779 779
spec 1954 129 841
refl 779
law 1983
mp 1981 1982 1984
intro 1985
mp 1956 1980 1986
= 362 1694
imp 1988 86
all 1989
imp 1990 86
= 67 1694
imp 1992 86
all 1993
imp 1994 86
imp 525 827
imp 610 1996
spec 1855 5 1856
spec 1997 1171 1998
= 362 1915
imp 2000 86
all 2001
imp 2002 86
= 362 1910
imp 2004 86
all 2005
imp 2006 86
= 56 1424
imp 2008 86
all 2009
imp 2010 86
imp 2011 491
imp 1935 2012
= 67 1915
imp 2014 86
all 2015
imp 2016 86
all 2013
imp 2018 86
imp 2017 2019
= 67 1910
imp 2021 86
all 2022
imp 2023 86
imp 2020 86
imp 2025 86
imp 2024 2026
mp 2025 841 841
intro 2028
intro 2029
mp 2027 841 2030
intro 2031
dne 2032
mp 2018 841 841
intro 2034
intro 2035
mp 2020 2033 2036
intro 2037
dne 2038
spec 2013 17 2039
mp 2007 2040 841
mp 2003 2041 841
mp 366 1999 2042
= 56 1698
imp 2044 86
all 2045
imp 2046 86
= 1158 551
imp 2048 86
all 2049
imp 2050 86
imp 547 2051
= 899 975
imp 2053 86
all 2054
imp 2055 86
imp 547 2056
all 2057
spec 744 114 841
spec 2058 1 2059
spec 2052 129 2060
mp 1255 841 841
intro 2062
intro 2063
mp 1257 841 2064
intro 2065
dne 2066
mp 1252 841 841
intro 2068
intro 2069
mp 1254 2067 2070
intro 2071
dne 2072
spec 1251 1 2073
= 1448 1910
imp 2075 86
all 2076
imp 2077 86
imp 682 86
imp 2051 547
imp 1388 2080
imp 965 86
imp 2056 547
imp 2082 2083
all 2084
spec 750 114 841
spec 2085 1 2086
spec 2081 760 2087
mp 2079 2088 841
= 1 286
refl 362
law 2091
subst 2090 362 5 841 2092
mp 2024 841 841
intro 2094
intro 2095
mp 2027 841 2096
intro 2097
dne 2098
subst 1935 5 362 2093 2099
mp 2078 2089 2100
mp 1024 2074 2101
= 1448 1915
imp 2103 86
all 2104
imp 2105 86
spec 2081 249 2087
mp 2079 2107 841
mp 2017 841 841
intro 2109
intro 2110
mp 2020 2033 2111
intro 2112
dne 2113
subst 2011 5 362 2093 2114
mp 2106 2108 2115
mp 764 2102 2116
mp 623 2061 2117
subst 2047 362 5 841 2118
mp 1995 2043 2119
mp 1991 841 2120
intro 2121
gen 2122
mp 524 1987 2123
intro 2124
dne 2125
mp 1952 841 2126
intro 2127
gen 2128
mp 1930 1948 2129
intro 2130
dne 2131
mp 788 841 2132
intro 2133
= 1 784
* 1 114
= 2136 0
refl 5
law 2138
subst 462 5 0 841 2139
spec 49 17 841
subst 2137 0 5 2140 2141
refl 1811
law 2143
subst 2135 1811 0 2142 2144
spec 94 1 841
subst 547 0 1811 2145 2146
mp 788 841 2147
intro 2148
mp 823 2134 2149
intro 2150
dne 2151
intro 2152
intro 2153
intro 2154
gen 2155
gen 2156
gen 2157
gen 2158
gen 2159
mp 796 1901 2160
intro 2161
spec 364 1 841
= 129 195
imp 2164 86
all 2165
spec 200 114 841
mp 2079 2167 841
= 150 17
* 150 195
= 2170 222
* 148 195
= 2172 885
= 148 114
imp 2173 2174
* 1058 195
= 2176 223
= 1058 5
imp 2177 2178
all 2179
spec 231 150 841
spec 2180 17 2181
spec 2175 1 2182
* 148 1
= 2184 362
* 276 5
* 906 17
= 2187 1
spec 1190 17 1191
subst 2188 148 779 2189 841
= 1 2187
* 1171 5
* 1694 17
= 2193 1
* 114 1183
* 129 774
= 2196 1
* 129 67
= 2184 2198
* 551 1
* 249 56
= 2200 2201
all 2202
spec 83 114 841
spec 2203 5 2204
spec 2199 129 2205
subst 1173 1162 2195 2206 1168
subst 2197 1162 1174 1180 2207
subst 2197 1174 1172 1179 2208
* 114 286
* 129 1144
= 2211 585
refl 2210
law 2213
subst 2212 286 1183 1203 2214
* 1694 1
* 129 553
= 2216 2217
spec 2203 129 2204
spec 2218 5 2219
subst 2194 2210 2195 2215 2220
subst 2194 2195 1172 2209 2221
= 2187 1575
refl 2186
law 2224
subst 2223 276 1171 1192 2225
subst 2188 2192 1172 2222 2226
subst 2191 2186 1172 2227 2225
subst 1164 1172 2186 2228 1181
subst 1164 2186 779 2190 2229
subst 2185 129 195 841 2230
mp 2171 2183 2231
mp 2169 841 2232
intro 2233
gen 2234
mp 2166 2168 2235
intro 2236
dne 2237
mp 378 2163 2238
intro 2239
mp 366 841 2240
intro 2241
gen 2242
mp 740 841 2243
intro 2244
dne 2245
intro 2246
intro 2247
gen 2248
gen 2249
gen 2250
mp 751 2162 2251
intro 2252
* 276 1
= 2254 148
imp 2255 86
all 2256
imp 2257 86
spec 2256 1 841
= 2186 1
* 114 67
* 129 150
= 2262 585
refl 2261
law 2264
subst 2263 67 5 841 2265
* 1 784
= 1 2262
= 2262 1
* 114 1575
* 129 1054
= 2271 1
* 1 316
= 1187 56
refl 2273
law 2275
subst 2274 316 784 912 2276
* 2136 17
* 1183 1
* 5 585
= 2279 2280
spec 83 1 841
spec 82 114 2282
spec 2281 17 2283
* 362 17
= 1204 2136
spec 910 1 911
refl 2285
law 2288
subst 2286 362 2136 2287 2289
= 1 1204
spec 2203 1 2204
spec 1450 17 2292
subst 2291 2285 2270 2293 2289
subst 2272 2285 2278 2290 2294
subst 2272 2278 2273 2284 2295
subst 2272 2273 2267 2277 2296
= 362 2136
spec 63 17 841
spec 2298 1 2299
subst 2263 67 1575 2300 2265
subst 2269 2270 2267 2297 2301
subst 2268 2261 2267 2302 2265
* 784 1
= 2192 1
* 17 2136
= 2195 1
* 1575 114
* 1054 1
* 5 362
= 2309 2310
spec 82 17 2282
spec 2311 114 2312
* 67 114
= 1162 909
refl 2314
law 2316
subst 2315 67 1575 2300 2317
= 1 1162
spec 1451 1 1452
spec 1078 114 2320
subst 2319 2314 2306 2321 2317
subst 2307 2314 2308 2318 2322
subst 2307 2308 2267 2313 2323
* 17 362
= 2210 362
refl 2325
law 2327
subst 2326 362 2136 2287 2328
* 1171 1
* 114 585
= 2330 2331
spec 1451 114 1452
spec 2332 1 2333
subst 2305 2325 2306 2329 2334
subst 2305 2306 2267 2324 2335
= 2186 61
refl 737
law 2338
subst 2337 316 784 912 2339
subst 2260 2304 2267 2336 2340
subst 2260 2267 2261 2303 2341
subst 2260 2261 150 2266 2342
mp 738 2259 2343
intro 2344
mp 2258 841 2345
intro 2346
gen 2347
mp 546 841 2348
intro 2349
dne 2350
intro 2351
gen 2352
gen 2353
gen 2354
mp 745 2253 2355
intro 2356
= 553 114
imp 2358 86
all 2359
imp 2360 86
= 1449 17
spec 2359 56 841
* 249 66
= 2364 1
* 1144 5
= 2366 1
= 2366 61
refl 1448
law 2369
subst 2368 286 114 841 2370
subst 2367 362 17 841 2371
= 1 2366
spec 1713 1 1719
subst 2373 1448 1449 2374 2370
subst 2365 1448 17 2372 2375
mp 2362 2363 2376
intro 2377
mp 2361 841 2378
intro 2379
gen 2380
mp 365 841 2381
intro 2382
dne 2383
mp 1139 841 2384
intro 2385
gen 2386
mp 365 841 2387
intro 2388
dne 2389
intro 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 736 2357 2395
intro 2396
= 25 17
imp 2398 86
all 2399
imp 2400 86
= 115 114
imp 2402 86
all 2403
imp 2404 86
imp 623 496
all 2406
imp 2407 86
imp 400 2408
imp 2409 86
imp 2410 86
imp 495 2411
imp 2412 86
imp 2413 86
all 2414
imp 2415 86
imp 2405 2416
= 25 129
imp 2418 86
all 2419
imp 2420 86
imp 2421 725
all 2422
spec 728 5 841
spec 2423 5 2424
spec 2417 1 2425
spec 99 5 841
mp 2401 2426 2427
gen 2428
gen 2429
mp 731 2397 2430
intro 2431
= 25 270
imp 2433 86
all 2434
imp 2435 86
imp 2436 725
all 2437
all 2438
imp 728 2439
all 2440
= 25 0
imp 2442 86
all 2443
imp 2444 86
imp 2445 725
all 2446
all 2447
ind 728
imp 491 401
all 2450
imp 2451 86
imp 89 2452
imp 2453 86
imp 2454 86
imp 400 2455
imp 2456 86
spec 723 1 841
= 67 17
imp 2459 86
all 2460
imp 2461 86
imp 491 491
imp 400 2463
all 2464
imp 2465 86
imp 2462 2466
imp 2467 86
imp 2468 86
imp 547 2469
imp 2470 86
spec 395 5 841
mp 2445 2472 841
subst 462 5 0 2473 2139
spec 409 1 841
subst 2471 0 5 2474 2475
mp 2457 2458 2476
intro 2477
intro 2478
gen 2479
gen 2480
mp 2448 2449 2481
imp 305 1784
= 445 17
imp 2484 86
all 2485
imp 2486 86
imp 2487 86
imp 351 2488
imp 2489 86
imp 311 2490
imp 2491 86
imp 2483 2492
imp 2493 86
imp 2494 86
all 2495
spec 483 1 841
spec 482 5 2497
imp 712 86
all 2499
imp 2500 86
imp 640 86
all 2502
= 8 129
imp 2504 86
all 2505
imp 2506 86
= 25 249
imp 2508 86
all 2509
imp 2510 86
imp 2511 725
= 25 760
imp 2513 86
all 2514
imp 2515 86
imp 2516 725
all 2517
spec 2518 1 841
spec 2512 17 2519
= 7 247
imp 2521 86
all 2522
imp 2523 86
spec 486 1 841
spec 485 114 2525
= 115 247
imp 2527 86
all 2528
imp 2529 86
= 130 5
imp 2531 86
all 2532
imp 2533 86
imp 2534 188
imp 692 2535
= 271 17
imp 2537 86
all 2538
imp 2539 86
= 271 5
imp 2541 86
all 2542
imp 2543 86
imp 110 2544
imp 2540 2545
all 2546
spec 127 195 841
spec 2547 17 2548
spec 2536 270 2549
mp 2491 841 841
intro 2551
intro 2552
mp 2493 841 2553
intro 2554
dne 2555
= 0 17
imp 2557 86
= 2 114
imp 2559 86
all 2560
imp 2561 86
= 0 1
imp 2563 86
imp 2564 237
imp 104 2565
spec 212 0 841
spec 2566 17 2567
spec 104 17 841
mp 2562 2568 2569
subst 193 0 17 841 1895
mp 305 841 2571
intro 2572
mp 2558 2570 2573
mp 311 2556 2574
mp 351 841 841
intro 2576
intro 2577
mp 2489 2575 2578
intro 2579
dne 2580
mp 351 2550 2581
mp 2530 2582 841
mp 2524 2526 2583
mp 2507 2520 2584
imp 764 624
all 2586
imp 2587 86
imp 495 2588
imp 2589 86
imp 2590 86
imp 623 2591
imp 2592 86
imp 2593 86
all 2594
imp 2595 86
spec 2594 1 841
= 17 114
imp 936 2598
+ 553 114
= 2600 129
imp 2601 86
all 2602
imp 2603 86
imp 2604 86
imp 275 2605
imp 2606 86
imp 941 2607
imp 2608 86
imp 2599 2609
imp 2610 86
imp 764 400
imp 495 2612
all 2613
imp 2614 86
imp 623 2615
imp 2616 86
imp 2617 86
imp 491 2618
imp 2619 86
imp 2620 2593
imp 2611 2621
= 5 129
imp 965 2623
= 171 760
imp 2625 86
all 2626
imp 2627 86
+ 960 17
= 2629 249
imp 2630 86
all 2631
imp 2632 86
imp 2633 86
imp 2628 2634
imp 2635 86
imp 970 2636
imp 2637 86
imp 2624 2638
imp 2639 86
imp 1024 400
imp 491 2641
all 2642
imp 2643 86
imp 764 2644
imp 2645 86
imp 2646 86
imp 400 2647
imp 2648 86
imp 1024 2612
all 2650
imp 2651 86
imp 623 2652
imp 2653 86
imp 2654 86
imp 764 2655
imp 2656 86
imp 2649 2657
imp 2640 2658
all 2659
imp 1606 683
= 171 889
imp 2662 86
all 2663
imp 2664 86
+ 1521 17
= 2666 114
imp 2667 86
all 2668
imp 2669 86
imp 2670 86
imp 2665 2671
imp 2672 86
imp 1611 2673
imp 2674 86
imp 2661 2675
imp 2676 86
imp 1249 400
imp 491 2678
all 2679
imp 2680 86
imp 1024 2681
imp 2682 86
imp 2683 86
imp 400 2684
imp 2685 86
imp 1249 505
all 2687
imp 2688 86
imp 491 2689
imp 2690 86
imp 2691 86
imp 1024 2692
imp 2693 86
imp 2686 2694
imp 2677 2695
all 2696
all 2697
spec 717 114 841
spec 2698 17 2699
spec 2660 5 2700
spec 2622 1 2701
mp 704 2702 841
mp 640 2703 841
mp 712 2597 2704
intro 2705
mp 2596 841 2706
intro 2707
gen 2708
mp 2503 2585 2709
intro 2710
dne 2711
mp 2501 841 2712
intro 2713
gen 2714
mp 2496 2498 2715
intro 2716
dne 2717
mp 725 841 2718
intro 2719
subst 2471 0 5 2140 2475
mp 2457 2458 2721
intro 2722
mp 725 841 2723
intro 2724
mp 823 2720 2725
intro 2726
dne 2727
intro 2728
gen 2729
gen 2730
intro 2731
gen 2732
mp 2441 2482 2733
mp 729 2432 2734
intro 2735
imp 623 2612
all 2737
imp 2738 86
imp 623 2739
imp 2740 86
imp 2741 86
imp 495 2742
imp 2743 86
imp 2744 2593
imp 764 496
all 2746
imp 2747 86
imp 400 2748
imp 2749 86
imp 2750 86
imp 623 2751
imp 2752 86
imp 491 2612
all 2754
imp 2755 86
imp 623 2756
imp 2757 86
imp 2758 86
imp 400 2759
imp 2760 86
imp 2753 2761
all 2762
spec 516 17 841
spec 2763 114 2764
spec 2745 1 2765
+ 129 553
= 562 2767
imp 2768 86
all 2769
imp 2770 86
imp 2771 86
all 2772
imp 2773 86
+ 129 975
+ 249 960
= 2775 2776
imp 2777 86
all 2778
imp 2779 86
imp 2780 86
all 2781
imp 2782 86
imp 2620 2744
imp 2783 2784
+ 249 1002
+ 114 1521
= 2786 2787
imp 2788 86
all 2789
imp 2790 86
imp 2791 86
all 2792
imp 2793 86
imp 623 2641
all 2795
imp 2796 86
imp 764 2797
imp 2798 86
imp 2799 86
imp 495 2800
imp 2801 86
imp 2802 2649
imp 2794 2803
all 2804
+ 129 1551
+ 114 1437
= 2806 2807
imp 2808 86
all 2809
imp 2810 86
imp 2811 86
all 2812
imp 2813 86
imp 495 2678
all 2815
imp 2816 86
imp 1024 2817
imp 2818 86
imp 2819 86
imp 491 2820
imp 2821 86
imp 2822 2686
imp 2814 2823
all 2824
all 2825
spec 645 114 841
spec 2826 5 2827
spec 2805 17 2828
spec 2785 1 2829
imp 936 443
+ 553 5
= 2832 129
imp 2833 86
all 2834
imp 2835 86
imp 2836 86
imp 285 2837
imp 2838 86
imp 941 2839
imp 2840 86
imp 2831 2841
imp 2842 86
+ 17 975
= 2844 2776
imp 2845 86
all 2846
imp 2847 86
imp 2848 86
all 2849
imp 2850 86
imp 2843 2851
= 1 129
imp 306 2853
= 468 249
imp 2855 86
all 2856
imp 2857 86
imp 2858 86
imp 243 2859
imp 2860 86
imp 467 2861
imp 2862 86
imp 2854 2863
imp 2864 86
+ 760 362
= 536 2866
imp 2867 86
all 2868
imp 2869 86
imp 2870 86
all 2871
imp 2872 86
imp 2865 2873
all 2874
spec 680 17 841
spec 2875 114 2876
spec 2852 5 2877
mp 704 2878 841
mp 2774 2830 2879
mp 640 2880 841
mp 632 2766 2881
intro 2882
intro 2883
gen 2884
gen 2885
gen 2886
gen 2887
mp 718 2736 2888
intro 2889
imp 341 86
all 2891
= 352 249
imp 2893 86
imp 351 2894
imp 2895 86
imp 2896 86
all 2897
imp 2898 86
imp 467 2899
imp 2900 86
imp 647 2901
imp 2902 86
imp 2903 86
all 2904
imp 2905 86
spec 655 17 841
spec 2906 5 2907
+ 249 585
= 584 2909
imp 2910 86
all 2911
imp 2912 86
imp 2913 86
all 2914
imp 2915 86
spec 2914 1 841
+ 5 67
* 17 0
+ 114 2919
= 2918 2920
spec 672 0 841
= 536 1
+ 150 17
= 2924 1
* 114 0
+ 129 2926
= 1 2927
= 2927 1
+ 114 0
add0 114
law 2931
= 2927 130
mul0 17
law 2934
refl 2920
law 2936
subst 2933 2919 0 2935 2937
subst 2929 2930 114 2932 2938
subst 2928 2920 114 2939 2937
= 5 114
imp 305 2941
= 171 114
imp 2943 86
all 2944
imp 2945 86
+ 362 17
= 2947 129
imp 2948 86
all 2949
imp 2950 86
imp 2951 86
imp 2946 2952
imp 2953 86
imp 311 2954
imp 2955 86
imp 2942 2956
imp 2957 86
imp 682 306
= 149 249
imp 2960 86
imp 285 2961
imp 2962 86
imp 2963 86
all 2964
imp 2965 86
imp 688 2966
imp 2967 86
imp 2959 2968
imp 2969 86
imp 682 2853
+ 585 5
= 2972 249
imp 2973 86
all 2974
imp 2975 86
imp 2976 86
imp 315 2977
imp 2978 86
imp 688 2979
imp 2980 86
imp 2971 2981
imp 2982 86
imp 2983 331
imp 2970 2984
imp 936 306
+ 1144 1
= 2987 760
imp 2988 86
imp 945 2989
imp 2990 86
imp 2991 86
all 2992
imp 2993 86
imp 941 2994
imp 2995 86
imp 2986 2996
imp 2997 86
= 1 249
imp 936 2999
= 2832 760
imp 3001 86
all 3002
imp 3003 86
imp 3004 86
imp 285 3005
imp 3006 86
imp 941 3007
imp 3008 86
imp 3000 3009
imp 3010 86
imp 3011 288
imp 2998 3012
all 3013
= 317 889
imp 3015 86
imp 315 3016
imp 3017 86
imp 3018 86
all 3019
imp 3020 86
imp 311 3021
imp 3022 86
imp 307 3023
imp 3024 86
= 1 760
imp 305 3026
= 445 889
imp 3028 86
all 3029
imp 3030 86
imp 3031 86
imp 351 3032
imp 3033 86
imp 311 3034
imp 3035 86
imp 3027 3036
imp 3037 86
= 352 760
imp 3038 3039
imp 3025 3040
all 3041
all 3042
spec 668 114 841
spec 3043 17 3044
spec 3014 1 3045
spec 2985 5 3046
mp 341 3047 841
mp 2958 3048 841
subst 2925 114 2920 2940 3049
+ 1575 5
= 1 2924
= 2924 42
refl 468
law 3054
subst 3053 67 1575 2300 3055
subst 3052 468 3051 3056 3055
+ 5 1575
= 25 42
spec 15 5 841
spec 3059 1575 3060
= 536 25
refl 2918
law 3063
subst 3062 67 1575 2300 3064
subst 2923 3058 3051 3061 3065
subst 2923 3051 468 3057 3066
subst 2923 468 2920 3050 3067
mp 2921 2922 3068
intro 3069
mp 674 2917 3070
intro 3071
mp 2916 841 3072
intro 3073
gen 3074
mp 2892 2908 3075
intro 3076
dne 3077
intro 3078
gen 3079
gen 3080
gen 3081
mp 681 2890 3082
intro 3083
= 915 249
imp 3085 86
imp 285 3086
imp 3087 86
imp 3088 86
all 3089
imp 3090 86
imp 688 3091
imp 3092 86
imp 914 3093
imp 3094 86
imp 2983 321
imp 3095 3096
imp 688 3097
imp 3011 291
imp 2998 3099
imp 941 3100
all 3101
imp 3039 86
imp 351 3103
imp 3104 86
imp 3038 3105
imp 3025 3106
imp 311 3107
all 3108
all 3109
spec 662 114 841
spec 3110 17 3111
spec 3102 5 3112
spec 3098 1 3113
mp 311 3114 2574
mp 328 3115 841
mp 456 3116 841
mp 353 841 841
intro 3118
intro 3119
mp 355 3117 3120
intro 3121
dne 3122
mp 353 841 3123
intro 3124
+ 316 5
= 3126 1
mp 444 841 841
intro 3128
intro 3129
mp 455 841 3130
intro 3131
dne 3132
mp 305 3133 841
spec 3 1 841
= 3126 13
= 316 1
spec 49 5 841
= 316 1575
refl 66
law 3140
subst 3139 17 0 841 3141
subst 3137 807 0 3138 3142
refl 352
law 3144
subst 3136 66 0 3143 3145
subst 3127 2 1 3135 3146
subst 3127 1 114 3134 3147
mp 353 841 3148
intro 3149
mp 746 3125 3150
intro 3151
dne 3152
intro 3153
intro 3154
gen 3155
gen 3156
gen 3157
gen 3158
mp 669 3084 3159
intro 3160
mp 325 841 841
intro 3162
intro 3163
mp 327 841 3164
intro 3165
dne 3166
mp 311 3167 841
= 3126 129
imp 3169 86
imp 692 3170
imp 3171 86
= 693 249
imp 3173 86
all 3174
imp 3175 86
imp 3176 86
imp 692 3177
imp 3178 86
imp 275 3174
imp 3180 86
+ 906 1
= 3182 760
imp 3183 86
imp 945 3184
imp 3185 86
= 114 1
imp 683 86
imp 3187 3188
= 171 249
imp 3190 86
all 3191
imp 3192 86
+ 276 5
= 3194 249
imp 3195 86
imp 3193 3196
imp 3197 86
= 271 760
imp 3199 86
all 3200
imp 3201 86
+ 906 17
= 3203 760
imp 3204 86
imp 3202 3205
imp 3206 86
= 946 760
imp 3208 86
imp 945 3209
imp 3210 86
= 129 5
imp 3212 294
imp 3213 86
imp 3211 3214
imp 3207 3215
= 248 889
imp 3217 86
all 3218
imp 3219 86
+ 907 114
= 3221 889
imp 3222 86
imp 3220 3223
imp 3224 86
= 976 889
imp 3226 86
imp 974 3227
imp 3228 86
= 249 5
imp 3187 86
imp 3230 3231
imp 3232 86
imp 3229 3233
imp 3225 3234
all 3235
= 271 1245
imp 3237 86
all 3238
imp 3239 86
+ 931 17
= 3241 1245
imp 3242 86
imp 3240 3243
imp 3244 86
= 1616 1245
imp 3246 86
imp 1615 3247
imp 3248 86
= 760 5
imp 3250 294
imp 3251 86
imp 3249 3252
imp 3245 3253
all 3254
all 3255
= 271 1279
imp 3257 86
all 3258
imp 3259 86
+ 1418 17
= 3261 1279
imp 3262 86
imp 3260 3263
imp 3264 86
= 1644 1279
imp 3266 86
imp 1643 3267
imp 3268 86
imp 3269 296
imp 3265 3270
all 3271
all 3272
all 3273
= 277 1310
imp 3275 86
imp 275 3276
imp 3277 86
= 287 1310
imp 3279 86
imp 285 3280
imp 3281 86
imp 3282 296
imp 3278 3283
all 3284
all 3285
all 3286
all 3287
spec 303 249 841
spec 3288 129 3289
spec 3274 114 3290
spec 3256 5 3291
spec 3236 1 3292
spec 3216 17 3293
mp 3198 3294 841
mp 3181 3295 841
mp 683 841 841
intro 3297
intro 3298
mp 3189 3296 3299
intro 3300
dne 3301
subst 3186 5 17 3302 841
intro 3303
mp 275 841 841
mp 3173 3305 841
intro 3306
mp 3181 3304 3307
mp 281 841 3308
intro 3309
gen 3310
mp 3175 841 3311
intro 3312
dne 3313
intro 3314
mp 3176 841 841
intro 3316
intro 3317
mp 3178 841 3318
intro 3319
dne 3320
mp 3176 3315 3321
intro 3322
mp 692 841 841
intro 3324
intro 3325
mp 3178 841 3326
intro 3327
dne 3328
mp 692 3323 3329
intro 3330
imp 682 2623
imp 688 3179
imp 3333 86
imp 3332 3334
mp 3333 841 841
intro 3336
intro 3337
mp 3335 841 3338
intro 3339
dne 3340
mp 688 3341 841
mp 3179 3331 3342
intro 3343
mp 318 841 841
intro 3345
intro 3346
mp 320 841 3347
intro 3348
dne 3349
mp 318 3344 3350
intro 3351
mp 315 841 841
intro 3353
intro 3354
mp 320 841 3355
intro 3356
dne 3357
mp 315 3352 3358
intro 3359
mp 321 3360 841
mp 3172 841 3361
intro 3362
gen 3363
mp 323 3168 3364
intro 3365
dne 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 663 3161 3374
intro 3375
= 352 129
imp 3377 86
imp 351 3378
imp 3379 86
imp 3380 86
all 3381
imp 3382 86
imp 3383 86
all 3384
imp 3385 86
imp 237 3386
spec 441 5 841
spec 3387 1 3388
spec 2566 1 2567
spec 104 1 841
mp 104 3390 3391
subst 193 0 1 841 1895
mp 193 841 3393
intro 3394
mp 2564 3392 3395
mp 237 3389 3396
imp 2892 86
imp 682 193
imp 291 86
all 3400
imp 3401 86
imp 688 3402
imp 3403 86
imp 3399 3404
imp 3405 86
imp 3406 86
all 3407
imp 3408 86
spec 3407 5 841
imp 321 3095
imp 291 2998
all 3412
imp 3105 3025
all 3414
all 3415
spec 360 114 841
spec 3416 17 3417
spec 3413 5 3418
spec 3411 1 3419
mp 356 3420 841
mp 328 3410 3421
intro 3422
mp 3409 841 3423
intro 3424
gen 3425
mp 435 841 3426
intro 3427
dne 3428
mp 3398 841 3429
intro 3430
gen 3431
mp 438 3397 3432
intro 3433
dne 3434
mp 654 841 3435
intro 3436
imp 193 797
* 5 0
+ 3439 1
= 3440 17
imp 3441 86
imp 243 3442
imp 3443 86
imp 3444 86
all 3445
imp 3446 86
imp 237 3447
imp 3448 86
imp 3438 3449
imp 3450 86
spec 652 0 841
intro 1895
mp 3438 841 3453
imp 237 2564
spec 191 0 841
spec 3455 1 3456
mp 237 3457 841
subst 1784 1 0 841 1827
mp 2563 3458 3459
intro 3460
dne 3461
intro 3462
mp 3448 3454 3463
intro 3464
mp 3451 3452 3465
intro 3466
mp 654 841 3467
intro 3468
mp 194 3437 3469
intro 3470
dne 3471
gen 3472
gen 3473
mp 656 3376 3474
intro 3475
+ 114 66
+ 0 67
= 3477 3478
imp 3479 86
all 3480
imp 3481 86
imp 3482 86
all 3483
imp 3484 86
spec 549 1 841
spec 548 5 3486
+ 129 66
= 3488 3478
imp 3489 86
all 3490
imp 3491 86
imp 3492 86
all 3493
imp 3494 86
+ 129 67
= 3477 3496
imp 3497 86
all 3498
imp 3499 86
imp 3500 86
all 3501
imp 3502 86
+ 129 150
+ 249 362
= 3504 3505
imp 3506 86
all 3507
imp 3508 86
imp 3509 86
all 3510
imp 3511 86
+ 249 150
+ 17 362
= 3513 3514
imp 3515 86
all 3516
imp 3517 86
imp 3518 86
all 3519
imp 3520 86
= 3504 3514
imp 3522 86
all 3523
imp 3524 86
imp 3525 86
all 3526
imp 3527 86
imp 3521 3528
imp 3512 3529
+ 249 286
= 3531 595
imp 3532 86
all 3533
imp 3534 86
imp 3535 86
all 3536
imp 3537 86
= 3531 586
imp 3539 86
all 3540
imp 3541 86
imp 3542 86
all 3543
imp 3544 86
imp 593 3545
imp 3538 3546
all 3547
spec 582 1 841
spec 581 5 3549
spec 3548 17 3550
spec 3530 0 3551
+ 114 67
= 3488 3553
imp 3554 86
all 3555
imp 3556 86
imp 3557 86
all 3558
imp 3559 86
= 536 3505
imp 3561 86
all 3562
imp 3563 86
imp 3564 86
all 3565
imp 3566 86
imp 3521 3567
spec 605 1 841
spec 604 17 3569
spec 3568 5 3570
= 67 249
imp 3572 86
all 3573
imp 3574 86
+ 249 975
+ 17 960
= 3576 3577
imp 3578 86
all 3579
imp 3580 86
imp 3581 86
all 3582
imp 3583 86
imp 3584 3521
imp 3575 3585
= 362 760
imp 3587 86
all 3588
imp 3589 86
+ 114 1002
+ 17 1521
= 3591 3592
imp 3593 86
all 3594
imp 3595 86
imp 3596 86
all 3597
imp 3598 86
imp 3599 593
imp 3590 3600
all 3601
spec 615 1 841
spec 614 114 3603
spec 3602 17 3604
spec 3586 5 3605
mp 629 841 841
intro 3607
intro 3608
mp 631 841 3609
intro 3610
dne 3611
mp 495 841 841
intro 3613
intro 3614
mp 628 3612 3615
intro 3616
dne 3617
mp 495 3606 3618
mp 561 3619 841
mp 3560 3571 3620
mp 3503 3552 3621
spec 618 1 841
spec 617 17 3623
mp 491 841 841
intro 3625
intro 3626
mp 631 841 3627
intro 3628
dne 3629
mp 491 3624 3630
mp 3495 3622 3631
mp 3485 3487 3632
mp 400 841 3633
mp 495 841 3618
imp 764 491
imp 623 3636
all 3637
imp 3638 86
imp 3575 3639
imp 3640 86
imp 3641 86
imp 854 3642
mp 3641 841 841
intro 3644
intro 3645
mp 3643 841 3646
intro 3647
dne 3648
mp 3638 841 841
intro 3650
intro 3651
mp 3640 3649 3652
intro 3653
dne 3654
spec 3637 1 3655
+ 249 66
= 3657 3478
imp 3658 86
all 3659
imp 3660 86
imp 3661 86
all 3662
imp 3663 86
spec 548 114 3486
= 3657 3496
imp 3666 86
all 3667
imp 3668 86
imp 3669 86
all 3670
imp 3671 86
+ 760 150
= 3673 3505
imp 3674 86
all 3675
imp 3676 86
imp 3677 86
all 3678
imp 3679 86
= 3673 3514
imp 3681 86
all 3682
imp 3683 86
imp 3684 86
all 3685
imp 3686 86
imp 3521 3687
imp 3680 3688
+ 889 286
= 3690 595
imp 3691 86
all 3692
imp 3693 86
imp 3694 86
all 3695
imp 3696 86
= 3690 586
imp 3698 86
all 3699
imp 3700 86
imp 3701 86
all 3702
imp 3703 86
imp 593 3704
imp 3697 3705
all 3706
spec 581 114 3549
spec 3707 17 3708
spec 3689 0 3709
+ 249 67
= 3488 3711
imp 3712 86
all 3713
imp 3714 86
imp 3715 86
all 3716
imp 3717 86
spec 3568 114 3570
= 67 760
imp 3720 86
all 3721
imp 3722 86
= 2786 3592
imp 3724 86
all 3725
imp 3726 86
imp 3727 86
all 3728
imp 3729 86
imp 3730 3521
imp 3723 3731
= 362 889
imp 3733 86
all 3734
imp 3735 86
+ 114 1551
+ 17 1437
= 3737 3738
imp 3739 86
all 3740
imp 3741 86
imp 3742 86
all 3743
imp 3744 86
imp 3745 593
imp 3736 3746
all 3747
spec 614 129 3603
spec 3748 17 3749
spec 3732 114 3750
mp 623 3751 841
+ 129 960
= 3576 3753
imp 3754 86
all 3755
imp 3756 86
imp 3757 86
all 3758
imp 3759 86
+ 760 1002
= 3761 3592
imp 3762 86
all 3763
imp 3764 86
imp 3765 86
all 3766
imp 3767 86
+ 17 1002
+ 760 1521
= 3769 3770
imp 3771 86
all 3772
imp 3773 86
imp 3774 86
all 3775
imp 3776 86
imp 3768 3777
+ 17 1551
= 3779 2807
imp 3780 86
all 3781
imp 3782 86
imp 3783 86
all 3784
imp 3785 86
imp 3745 3786
all 3787
spec 605 129 841
spec 3788 114 3789
spec 3778 17 3790
mp 3760 3791 841
mp 2783 3752 3792
mp 3718 3719 3793
mp 3672 3710 3794
mp 491 3624 841
mp 3495 3795 3796
mp 3664 3665 3797
mp 495 3656 3798
mp 623 3799 841
intro 3800
intro 3801
gen 3802
mp 634 3635 3803
intro 3804
mp 637 3634 3805
intro 3806
intro 3807
intro 3808
gen 3809
gen 3810
gen 3811
gen 3812
mp 646 3476 3813
intro 3814
+ 0 585
= 584 3816
imp 3817 86
all 3818
imp 3819 86
imp 3820 86
all 3821
imp 3822 86
+ 17 2926
= 3824 537
imp 3825 86
all 3826
imp 3827 86
spec 3821 0 841
+ 5 2919
= 3830 3478
spec 3826 1 841
= 3824 1
= 150 1
+ 0 150
= 1 3835
= 3835 1
+ 0 1575
spec 3 1575 841
= 3835 2
refl 3478
law 3841
subst 3840 67 1575 2300 3842
subst 3837 3838 1575 3839 3843
subst 3836 3478 1575 3844 3842
subst 3834 1575 3478 3845 2300
= 1 150
refl 67
law 3848
subst 3847 67 5 841 3849
subst 293 67 3478 3846 3850
+ 5 0
add0 5
law 3853
= 3824 25
refl 3830
law 3856
subst 3855 2919 0 2935 3857
subst 3833 3852 5 3854 3858
subst 3833 5 3478 3851 3859
mp 3831 3832 3860
intro 3861
mp 3828 3829 3862
intro 3863
mp 3823 841 3864
intro 3865
gen 3866
mp 546 841 3867
intro 3868
dne 3869
intro 3870
gen 3871
gen 3872
mp 619 3815 3873
intro 3874
+ 114 960
= 2775 3876
imp 3877 86
all 3878
imp 3879 86
imp 3880 86
all 3881
imp 3882 86
+ 129 1521
= 2786 3884
imp 3885 86
all 3886
imp 3887 86
imp 3888 86
all 3889
imp 3890 86
+ 760 1551
+ 249 1437
= 3892 3893
imp 3894 86
all 3895
imp 3896 86
imp 3897 86
all 3898
imp 3899 86
* 889 316
+ 249 3901
= 3902 3884
imp 3903 86
all 3904
imp 3905 86
spec 3898 66 841
* 760 66
+ 129 3908
+ 114 1090
= 3909 3910
spec 3904 67 841
= 3902 1
* 883 5
+ 129 3914
* 890 17
+ 249 3916
= 3917 1
+ 249 883
= 3919 1
= 2775 1
+ 114 899
* 890 5
+ 129 3923
= 3924 1
* 1 1072
+ 3926 114
* 889 150
+ 129 3928
= 1 3929
= 3929 1
+ 114 3926
+ 1 129
= 130 3933
spec 15 114 841
spec 3934 3926 3935
= 3929 130
= 3928 1
* 760 1575
* 889 1054
= 3940 1
* 1 883
* 5 890
= 3943 56
spec 1522 17 1523
refl 3942
law 3946
subst 3944 883 1072 3945 3947
* 1063 17
* 1495 1
* 5 1521
= 3950 3951
spec 82 760 2282
spec 3952 17 3953
* 960 17
* 1002 114
= 3956 2136
spec 1522 1 1523
refl 3955
law 3959
subst 3957 960 1063 3958 3960
= 1 3956
spec 1555 1 1556
spec 1094 17 3963
subst 3962 3955 3939 3964 3960
subst 3941 3955 3949 3961 3965
subst 3941 3949 3942 3954 3966
subst 3941 3942 3926 3948 3967
= 3928 1521
refl 1090
law 3970
subst 3969 67 1575 2300 3971
subst 3938 3939 3926 3968 3972
refl 3910
law 3974
subst 3937 1090 3926 3973 3975
subst 3931 3932 3927 3936 3976
subst 3930 3910 3927 3977 3975
= 3924 130
= 3923 1
* 114 889
* 3981 5
= 3982 1
* 17 1063
* 114 1495
= 3985 1
* 1575 760
spec 2311 760 2312
* 67 760
* 150 889
= 3990 1505
refl 3989
law 3992
subst 3991 67 1575 2300 3993
= 1 3990
spec 1078 760 2320
subst 3995 3989 3984 3996 3993
subst 3986 3989 3987 3994 3997
subst 3986 3987 3926 3988 3998
* 114 1002
= 4000 362
refl 1074
law 4002
subst 4001 960 1063 3958 4003
* 3981 1
* 114 1521
= 4005 4006
spec 1451 760 1452
spec 4007 1 4008
subst 3983 1074 3984 4004 4009
subst 3983 3984 3926 3999 4010
= 3923 61
refl 899
law 4013
subst 4012 883 1072 3945 4014
subst 3980 1073 3926 4011 4015
refl 3922
law 4017
subst 3979 899 3926 4016 4018
subst 3925 3932 3927 3936 4019
subst 3925 3927 3910 3978 4020
+ 129 61
= 2775 4022
= 1 890
refl 883
law 4025
subst 4024 883 249 841 4026
refl 554
law 4028
subst 4023 249 883 4027 4029
subst 3921 3922 3910 4021 4030
subst 3920 554 3910 4031 841
+ 249 1575
= 3917 4033
refl 3915
law 4035
subst 4034 883 249 841 4036
subst 3918 552 3910 4032 4037
* 5 1072
+ 4039 129
= 1 3917
+ 129 4039
+ 249 1
+ 1 249
= 4043 4044
spec 15 129 841
spec 4045 4039 4046
= 3917 4043
= 3916 1
* 1072 5
* 3981 17
= 4051 1
* 17 1235
* 114 1259
= 4054 1
* 1811 760
= 2304 2325
spec 1079 17 1080
spec 4057 760 4058
* 66 760
* 316 889
= 4061 1505
spec 2298 5 2299
refl 4060
law 4064
subst 4062 66 1811 4063 4065
= 1 4061
= 737 2261
spec 1451 5 1452
spec 4068 760 4069
subst 4067 4060 4053 4070 4065
subst 4055 4060 4056 4066 4071
subst 4055 4056 4039 4059 4072
* 17 975
* 114 1410
= 4075 362
refl 4074
law 4077
subst 4076 975 1235 1524 4078
spec 4007 5 4008
subst 4052 4074 4053 4079 4080
subst 4052 4053 4039 4073 4081
= 3916 1575
refl 3914
law 4084
subst 4083 883 1072 3945 4085
subst 4049 4050 4039 4082 4086
subst 4048 3914 4039 4087 4036
subst 3918 4042 4040 4047 4088
subst 4041 3915 4040 4089 4036
= 3902 4043
= 3901 1
* 760 1811
* 889 784
= 4094 1
* 5 883
* 17 890
= 4097 67
refl 4096
law 4099
subst 4098 883 1072 3945 4100
* 1235 17
spec 1538 17 1539
* 975 17
* 1410 114
= 4105 2136
refl 4104
law 4107
subst 4106 975 1235 1524 4108
= 1 4105
spec 1550 17 1557
subst 4110 4104 4093 4111 4108
subst 4095 4104 4102 4109 4112
subst 4095 4102 4096 4103 4113
subst 4095 4096 4039 4101 4114
= 3901 1521
refl 3908
law 4117
subst 4116 66 1811 4063 4118
subst 4092 4093 4039 4115 4119
refl 3909
law 4121
subst 4091 3908 4039 4120 4122
subst 3913 4042 4040 4047 4123
subst 3913 4040 3915 4090 4124
subst 3913 3915 3910 4038 4125
mp 3911 3912 4126
intro 4127
mp 3906 3907 4128
intro 4129
mp 3900 841 4130
intro 4131
gen 4132
mp 557 841 4133
intro 4134
dne 4135
mp 3891 841 4136
intro 4137
gen 4138
mp 560 841 4139
intro 4140
dne 4141
mp 3883 841 4142
intro 4143
gen 4144
mp 609 841 4145
intro 4146
dne 4147
intro 4148
intro 4149
gen 4150
gen 4151
gen 4152
gen 4153
mp 616 3875 4154
intro 4155
spec 2781 1 841
= 586 584
spec 2769 5 841
+ 129 1144
= 1 4160
refl 584
law 4162
subst 4161 584 586 841 4163
mp 4158 4159 4164
intro 4165
mp 2771 4157 4166
intro 4167
mp 2783 841 4168
intro 4169
gen 4170
mp 589 841 4171
intro 4172
dne 4173
mp 2774 841 4174
intro 4175
gen 4176
mp 592 841 4177
intro 4178
dne 4179
intro 4180
gen 4181
gen 4182
gen 4183
mp 606 4156 4184
intro 4185
= 3576 3876
imp 4187 86
all 4188
imp 4189 86
imp 4190 86
all 4191
imp 4192 86
= 3761 3884
imp 4194 86
all 4195
imp 4196 86
imp 4197 86
all 4198
imp 4199 86
+ 889 1551
= 4201 3893
imp 4202 86
all 4203
imp 4204 86
imp 4205 86
all 4206
imp 4207 86
+ 1245 1463
* 1279 1
+ 760 4210
= 4209 4211
imp 4212 86
all 4213
imp 4214 86
imp 4215 86
all 4216
imp 4217 86
* 1245 135
+ 889 4219
= 4220 3893
imp 4221 86
all 4222
imp 4223 86
spec 4216 137 841
* 889 137
+ 760 4226
* 889 25
+ 129 4228
= 4227 4229
spec 4222 25 841
= 4220 1
+ 760 890
+ 4233 1002
* 1245 129
+ 889 4235
+ 4236 1503
= 4237 1
+ 249 1410
+ 4239 1002
+ 760 1418
+ 4241 1503
= 4242 1
+ 2786 1410
+ 760 1503
+ 4245 1418
= 4246 1
+ 3884 1410
+ 249 1551
+ 4249 1418
= 4250 1
+ 1259 129
+ 1505 4252
* 1245 137
+ 249 4254
= 1 4255
= 4255 1
+ 1505 1259
+ 129 4258
* 5 1245
+ 4260 1429
+ 249 4261
= 4262 1
+ 129 1259
+ 1505 4264
+ 249 1429
+ 4260 4266
+ 4260 1
= 4267 4268
spec 4045 1259 4046
refl 4265
law 4271
subst 4269 4264 4252 4270 4272
+ 249 4268
+ 4260 4043
= 4274 4275
+ 760 8
+ 760 1
+ 5 4278
= 4277 4279
all 4280
spec 34 129 841
spec 4281 1505 4282
spec 4276 1259 4283
subst 4263 4265 4253 4273 4284
= 4255 4043
= 4254 1
* 889 42
+ 5 114
* 1245 4289
= 4290 1
+ 1521 1410
+ 1551 1418
= 4293 1
+ 1505 1410
+ 4260 1418
= 4296 4268
refl 4295
law 4298
subst 4297 1410 1259 1456 4299
+ 1 1418
= 4293 4301
spec 1439 1 1440
refl 4292
law 4304
subst 4302 1521 1505 4303 4305
subst 4294 4295 4258 4300 4306
* 1245 8
+ 1551 1437
= 4308 4309
* 1279 8
+ 1463 4210
= 4311 4312
all 4313
spec 71 889 841
spec 4314 1 4315
spec 4310 17 4316
subst 4291 4292 4258 4307 4317
= 4254 1437
+ 1 114
= 115 4320
spec 15 17 841
spec 4321 1 4322
refl 4228
law 4324
subst 4319 25 42 4323 4325
subst 4287 4288 4258 4318 4326
refl 4229
law 4328
subst 4286 4228 4258 4327 4329
subst 4257 4259 4253 4285 4330
subst 4256 4229 4253 4331 4329
+ 1505 129
+ 4333 1259
+ 4260 249
+ 4335 1429
= 4336 1
+ 4335 1
= 4338 4275
+ 1324 5
+ 4340 1
+ 1324 8
= 4341 4342
all 4343
spec 23 1505 841
spec 4344 129 4345
spec 4339 1259 4346
subst 4337 4265 4253 4273 4347
+ 4333 1410
+ 4335 1418
= 4350 4338
refl 4349
law 4352
subst 4351 1410 1259 1456 4353
= 4250 4301
= 4249 1
+ 129 1505
spec 4045 1505 4046
= 4249 4043
refl 3884
law 4360
subst 4359 1521 1505 4303 4361
subst 4356 4357 4333 4358 4362
refl 4248
law 4364
subst 4355 3884 4333 4363 4365
subst 4251 4349 4334 4354 4366
subst 4251 4334 4253 4348 4367
subst 4251 4253 4229 4332 4368
= 4246 4301
refl 4244
law 4371
subst 4370 2786 3884 841 4372
subst 4247 4248 4229 4369 4373
+ 1259 249
+ 1495 4375
= 1 4246
+ 1495 249
+ 4378 1259
+ 1293 760
+ 4380 1429
= 4381 1
+ 249 1259
+ 1495 4383
+ 760 1429
+ 1293 4385
+ 1293 1
= 4386 4387
+ 1 760
= 4278 4389
spec 15 249 841
spec 4390 1259 4391
refl 4384
law 4393
subst 4388 4383 4375 4392 4394
+ 4380 1
+ 1293 4278
= 4396 4397
* 114 1279
+ 4399 5
+ 4400 1
+ 4399 8
= 4401 4402
all 4403
spec 23 1495 841
spec 4404 249 4405
spec 4398 1259 4406
subst 4382 4384 4376 4395 4407
+ 4378 1410
+ 4380 1418
= 4410 4396
refl 4409
law 4412
subst 4411 1410 1259 1456 4413
= 4245 1
+ 249 1495
spec 4390 1495 4391
= 4245 4278
refl 2786
law 4419
subst 4418 1002 1495 1507 4420
subst 4415 4416 4378 4417 4421
subst 4370 2786 4378 4422 4372
subst 4247 4409 4379 4414 4423
subst 4247 4379 4376 4408 4424
subst 4377 4244 4376 4425 4372
+ 4375 1495
+ 1429 760
+ 4428 1293
= 4429 1
+ 1259 4378
+ 1429 4387
+ 1429 1
+ 1293 4433
= 4432 4434
* 129 1279
+ 4436 8
+ 4436 1
+ 5 4438
= 4437 4439
all 4440
spec 34 1259 841
spec 4441 1495 4442
spec 4435 249 4443
+ 1259 4416
+ 760 1293
+ 1429 4446
= 4447 4433
refl 4445
law 4449
subst 4448 4416 4378 4417 4450
+ 4428 1
+ 1429 4278
= 4452 4453
+ 4436 5
+ 4455 1
= 4456 4437
all 4457
spec 23 1259 841
spec 4458 249 4459
spec 4454 1495 4460
subst 4430 4445 4431 4451 4461
subst 4430 4431 4376 4444 4462
+ 4375 1002
+ 4428 1503
= 4465 4452
refl 4464
law 4467
subst 4466 1002 1495 1507 4468
+ 1 1503
= 4242 4470
= 4241 1
= 4241 4278
refl 4239
law 4474
subst 4473 1410 1259 1456 4475
subst 4472 4383 4375 4392 4476
refl 4240
law 4478
subst 4471 4239 4375 4477 4479
subst 4243 4464 4427 4469 4480
subst 4243 4427 4376 4463 4481
subst 4243 4376 4244 4426 4482
subst 4243 4244 4229 4374 4483
= 4237 4470
refl 4234
law 4486
subst 4485 4233 4239 841 4487
subst 4238 4240 4229 4484 4488
+ 3981 760
+ 1495 4490
= 1 4237
+ 4490 1495
* 129 1245
+ 4494 889
+ 4495 1293
= 4496 1
+ 1495 760
+ 3981 4498
+ 4494 4387
+ 4494 1
+ 1293 4501
= 4500 4502
* 249 1279
+ 4504 8
+ 4504 1
+ 5 4506
= 4505 4507
all 4508
spec 34 3981 841
spec 4509 1495 4510
spec 4503 760 4511
+ 760 1495
+ 3981 4513
+ 889 1293
+ 4494 4515
= 4516 4501
+ 889 1
+ 1 889
= 4518 4519
spec 15 760 841
spec 4520 1495 4521
refl 4514
law 4523
subst 4517 4513 4498 4522 4524
+ 4495 1
+ 4494 4518
= 4526 4527
+ 4504 5
+ 4529 1
= 4530 4505
all 4531
spec 23 3981 841
spec 4532 760 4533
spec 4528 1495 4534
subst 4497 4514 4499 4525 4535
subst 4497 4499 4491 4512 4536
+ 4490 1002
+ 4495 1503
= 4539 4526
refl 4538
law 4541
subst 4540 1002 1495 1507 4542
= 4236 1
+ 760 3981
spec 4520 3981 4521
= 4236 4518
spec 1439 114 1440
refl 4233
law 4549
subst 4547 890 3981 4548 4550
subst 4544 4545 4490 4546 4551
subst 4485 4233 4490 4552 4487
subst 4238 4538 4493 4543 4553
subst 4238 4493 4491 4537 4554
subst 4492 4234 4491 4555 4487
+ 1495 3981
+ 760 4557
+ 1293 4494
+ 889 4559
= 4560 1
+ 1495 4545
+ 889 4494
+ 1293 4563
= 4564 4387
refl 4562
law 4566
subst 4565 4545 4490 4546 4567
+ 889 4387
+ 1293 4518
= 4569 4570
+ 1245 8
+ 1245 1
+ 5 4573
= 4572 4574
all 4575
spec 34 760 841
spec 4576 1495 4577
spec 4571 3981 4578
subst 4561 4562 4491 4568 4579
= 4220 4518
= 4219 1
* 889 4289
+ 17 129
* 1245 4584
= 4585 1
+ 1002 890
+ 1503 4235
= 4588 1
+ 1495 890
+ 1293 4235
= 4591 4387
refl 4590
law 4593
subst 4592 890 3981 4548 4594
+ 1 4235
= 4588 4596
refl 4587
law 4598
subst 4597 1002 1495 1507 4599
subst 4589 4590 4557 4595 4600
* 1245 25
+ 1503 1437
= 4602 4603
spec 4314 5 4315
spec 4604 114 4605
subst 4586 4587 4557 4601 4606
= 4219 1437
spec 3934 5 3935
refl 4226
law 4610
subst 4608 137 4289 4609 4611
subst 4582 4583 4557 4607 4612
refl 4227
law 4614
subst 4581 4226 4557 4613 4615
subst 4232 4558 4491 4580 4616
subst 4232 4491 4234 4556 4617
subst 4232 4234 4229 4489 4618
mp 4230 4231 4619
intro 4620
mp 4224 4225 4621
intro 4622
mp 4218 841 4623
intro 4624
gen 4625
mp 3887 841 4626
intro 4627
dne 4628
mp 4208 841 4629
intro 4630
gen 4631
mp 3890 841 4632
intro 4633
dne 4634
mp 4200 841 4635
intro 4636
gen 4637
mp 557 841 4638
intro 4639
dne 4640
mp 4193 841 4641
intro 4642
gen 4643
mp 560 841 4644
intro 4645
dne 4646
intro 4647
intro 4648
gen 4649
gen 4650
gen 4651
gen 4652
mp 583 4186 4653
intro 4654
+ 114 148
= 585 4656
imp 4657 86
all 4658
imp 4659 86
= 585 148
imp 4661 86
all 4662
imp 4663 86
+ 129 5
= 553 4665
imp 4666 86
all 4667
imp 4668 86
= 553 129
imp 4670 86
all 4671
imp 4672 86
imp 4669 4673
imp 831 4674
= 960 18
imp 4676 86
all 4677
imp 4678 86
imp 4679 964
imp 1370 4680
all 4681
spec 534 114 841
spec 4682 17 4683
spec 4675 150 4684
= 150 150
spec 4662 5 841
refl 150
law 4688
mp 4686 4687 4689
intro 4690
mp 4664 4685 4691
= 362 536
spec 4658 1 841
= 286 1
= 1 4656
refl 536
law 4697
subst 4696 536 537 841 4698
+ 0 286
= 1 4700
= 4700 1
+ 0 2136
spec 3 2136 841
= 4700 2
refl 537
law 4706
subst 4705 362 2136 2287 4707
subst 4702 4703 2136 4704 4708
subst 4701 537 2136 4709 4707
subst 4695 2136 537 4710 2287
subst 4695 537 536 4699 4711
mp 4693 4694 4712
intro 4713
mp 4660 4692 4714
mp 610 841 4715
intro 4716
gen 4717
mp 540 841 4718
intro 4719
dne 4720
mp 366 841 4721
intro 4722
gen 4723
mp 543 841 4724
intro 4725
dne 4726
intro 4727
gen 4728
gen 4729
mp 550 4655 4730
intro 4731
+ 5 17
= 362 4733
imp 4734 86
all 4735
imp 4736 86
= 585 18
imp 4738 86
all 4739
imp 4740 86
imp 4741 827
imp 1139 4742
= 553 18
imp 4744 86
all 4745
imp 4746 86
imp 4747 831
imp 873 4748
all 4749
spec 529 17 841
spec 4750 1 4751
spec 4743 5 4752
mp 525 4753 841
spec 3059 1 3060
subst 827 8 13 4755 841
mp 4737 4754 4756
intro 4757
intro 4758
gen 4759
gen 4760
gen 4761
mp 535 4732 4762
intro 4763
+ 114 17
= 585 4765
imp 4766 86
all 4767
+ 129 114
+ 4769 1
= 4770 129
imp 4771 86
all 4772
imp 4773 86
refl 17
law 4775
subst 443 17 0 841 4776
spec 94 129 841
subst 1370 0 17 4777 4778
intro 4779
= 115 0
imp 4781 86
all 4782
imp 4783 86
spec 395 17 841
+ 114 129
+ 4786 1
+ 0 129
= 4787 4788
imp 4789 86
all 4790
imp 4791 86
+ 4665 1
+ 0 5
= 4793 4794
imp 4795 86
all 4796
imp 4797 86
= 130 0
imp 4799 86
all 4800
imp 4801 86
imp 4798 4802
+ 249 5
+ 4804 1
= 4805 18
imp 4806 86
all 4807
imp 4808 86
= 4043 17
imp 4810 86
all 4811
imp 4812 86
imp 4809 4813
all 4814
spec 168 17 841
spec 4815 0 4816
spec 4803 114 4817
= 4770 4788
imp 4819 86
all 4820
imp 4821 86
= 4787 4769
imp 4823 86
all 4824
imp 4825 86
+ 129 249
+ 4827 1
+ 249 129
= 4828 4829
imp 4830 86
all 4831
imp 4832 86
+ 4829 1
= 4834 5
imp 4835 86
all 4836
imp 4837 86
= 4828 5
imp 4839 86
all 4840
imp 4841 86
imp 4838 4842
imp 4833 4843
+ 0 114
+ 249 760
+ 4846 1
= 4847 17
imp 4848 86
all 4849
imp 4850 86
= 4847 5
imp 4852 86
all 4853
imp 4854 86
imp 110 4855
imp 4851 4856
all 4857
+ 17 114
spec 127 4859 841
spec 4858 4765 4860
spec 4844 4845 4861
= 4859 4765
= 4786 1
imp 4864 4842
spec 112 4859 841
spec 4865 4765 4866
= 1 4769
spec 3934 17 3935
refl 4765
law 4870
subst 4868 4765 4859 4869 4871
mp 4863 4867 4872
mp 4826 4862 4873
= 130 4788
imp 4875 86
all 4876
imp 4877 86
= 4834 249
imp 4879 86
all 4880
imp 4881 86
= 4043 5
imp 4883 86
all 4884
imp 4885 86
imp 4886 4838
imp 4882 4887
+ 760 249
+ 4889 1
= 4890 17
imp 4891 86
all 4892
imp 4893 86
= 4890 5
imp 4895 86
all 4896
imp 4897 86
imp 110 4898
imp 4894 4899
all 4900
spec 127 4765 841
spec 4901 114 4902
spec 4888 4845 4903
mp 4774 4904 841
= 114 4845
= 129 1
imp 4907 4886
spec 112 114 841
spec 4908 4845 4909
= 1 4788
spec 3 114 841
refl 4845
law 4913
subst 4911 4845 114 4912 4914
mp 4906 4910 4915
mp 4878 4905 4916
mp 4822 4874 4917
mp 4792 4818 4918
mp 4784 4785 4919
mp 305 4780 4920
intro 4921
= 946 129
imp 4923 86
all 4924
imp 4925 86
= 4770 551
imp 4927 86
all 4928
imp 4929 86
= 4834 883
imp 4931 86
all 4932
imp 4933 86
+ 883 1
= 4935 5
imp 4936 86
all 4937
imp 4938 86
imp 4939 4838
imp 4934 4940
spec 4901 585 4902
spec 4941 114 4942
= 4765 585
= 4769 1
imp 4945 4838
spec 112 4765 841
spec 4946 585 4947
= 1 551
refl 585
law 4950
subst 4949 585 4765 841 4951
mp 4944 4948 4952
mp 4930 4943 4953
= 2987 129
imp 4955 86
all 4956
imp 4957 86
= 946 1144
imp 4959 86
all 4960
imp 4961 86
= 4935 1149
imp 4963 86
all 4964
imp 4965 86
+ 1149 1
= 4967 5
imp 4968 86
all 4969
imp 4970 86
imp 4971 4939
imp 4966 4972
+ 890 1
= 4974 17
imp 4975 86
all 4976
imp 4977 86
= 4974 5
imp 4979 86
all 4980
imp 4981 86
imp 110 4982
imp 4978 4983
all 4984
spec 127 585 841
spec 4985 286 4986
spec 4973 114 4987
= 4043 249
imp 4989 86
all 4990
imp 4991 86
= 4278 760
imp 4993 86
all 4994
imp 4995 86
= 4935 975
imp 4997 86
all 4998
imp 4999 86
imp 110 5000
imp 4996 5001
= 4518 889
imp 5003 86
all 5004
imp 5005 86
+ 1410 1
= 5007 1002
imp 5008 86
all 5009
imp 5010 86
imp 110 5011
imp 5006 5012
all 5013
= 4573 114
imp 5015 86
all 5016
imp 5017 86
+ 1503 1
= 5019 150
imp 5020 86
all 5021
imp 5022 86
imp 110 5023
imp 5018 5024
all 5025
all 5026
spec 159 129 841
spec 5027 129 5028
spec 5014 1 5029
spec 5002 5 5030
spec 99 129 841
mp 4992 5031 5032
imp 123 86
= 8 114
imp 5035 86
all 5036
imp 5037 86
imp 5034 5038
spec 208 5 841
spec 5039 1 5040
mp 202 5041 841
mp 206 5033 5042
mp 4962 4988 5043
= 1144 1
imp 5045 4971
spec 112 286 841
spec 5046 114 5047
mp 1391 5048 841
mp 4958 5044 5049
mp 4926 4954 5050
mp 4774 4922 5051
mp 2361 841 5052
intro 5053
= 960 129
imp 5055 86
all 5056
imp 5057 86
spec 5056 1 841
= 2767 4769
+ 1 975
= 5061 3933
= 975 129
imp 5062 5063
+ 1 1410
= 5065 13
= 1410 5
imp 5066 5067
all 5068
spec 46 553 841
spec 5069 114 5070
spec 5064 129 5071
= 3576 1
+ 1144 553
+ 1149 975
= 5075 1
* 249 25
* 760 137
= 5078 1
= 5078 960
refl 5077
law 5081
subst 5080 25 5 841 5082
subst 5079 551 4769 841 5083
= 1 5078
* 760 115
+ 1149 960
= 5086 5087
* 889 8
+ 1002 1521
= 5089 5090
all 5091
spec 71 249 841
spec 5092 17 5093
spec 5088 1 5094
subst 5085 5077 5074 5095 5082
subst 5076 5077 4769 5084 5096
= 3576 5061
= 1 1149
refl 1144
law 5100
subst 5099 1144 129 841 5101
refl 2767
law 5103
subst 5098 129 1144 5102 5104
subst 5073 5074 4769 5097 5105
mp 5060 5072 5106
mp 2358 5059 5107
intro 5108
mp 5058 841 5109
intro 5110
gen 5111
mp 109 841 5112
intro 5113
dne 5114
mp 2361 841 5115
intro 5116
mp 202 5054 5117
intro 5118
dne 5119
mp 2361 841 5120
intro 5121
gen 5122
mp 4768 841 5123
intro 5124
dne 5125
mp 1139 841 5126
intro 5127
gen 5128
mp 365 841 5129
intro 5130
dne 5131
intro 5132
intro 5133
gen 5134
gen 5135
gen 5136
mp 530 4764 5137
intro 5138
mp 501 841 841
intro 5140
intro 5141
mp 503 841 5142
intro 5143
dne 5144
mp 400 841 841
intro 5146
intro 5147
mp 500 5145 5148
intro 5149
dne 5150
mp 400 841 5151
mp 503 841 3627
intro 5153
dne 5154
mp 491 841 5155
mp 848 841 841
intro 5157
intro 5158
mp 850 863 5159
intro 5160
dne 5161
spec 847 1 5162
mp 495 5163 841
mp 491 5164 841
intro 5165
intro 5166
gen 5167
mp 507 5156 5168
intro 5169
mp 510 5152 5170
intro 5171
intro 5172
gen 5173
gen 5174
gen 5175
mp 517 5139 5176
intro 5177
+ 17 51
+ 5179 1
+ 5 51
= 5180 5181
imp 5182 86
all 5183
imp 5184 86
= 4793 18
imp 5186 86
all 5187
imp 5188 86
= 130 17
imp 5190 86
all 5191
imp 5192 86
imp 5189 5193
all 5194
spec 168 5 841
spec 5195 1 5196
spec 166 51 5197
= 171 5181
imp 5199 86
all 5200
imp 5201 86
= 5180 170
imp 5203 86
all 5204
imp 5205 86
+ 114 51
+ 5207 1
= 5208 270
imp 5209 86
all 5210
imp 5211 86
= 5208 5
imp 5213 86
all 5214
imp 5215 86
imp 2544 5216
imp 5212 5217
+ 1 51
+ 129 51
+ 5220 1
= 5221 17
imp 5222 86
all 5223
imp 5224 86
= 5221 5
imp 5226 86
all 5227
imp 5228 86
imp 110 5229
imp 5225 5230
all 5231
spec 127 5181 841
spec 5232 6 5233
spec 5218 5219 5234
= 5181 6
= 5179 1
imp 5237 5216
spec 112 5181 841
spec 5238 6 5239
+ 51 5
= 1 170
= 170 1
spec 3059 51 3060
= 1 5179
s 3852
+ 17 0
s 5247
= 5248 195
refl 5246
law 5250
subst 5249 3852 5 3854 5251
addS 5 0
law 5253
subst 5237 5246 6 5252 5254
refl 5181
law 5256
subst 5245 5181 6 5255 5257
subst 5243 5181 5241 5244 5258
refl 6
law 5260
subst 5242 6 5241 5259 5261
subst 5237 5241 6 5262 5244
mp 5236 5240 5263
mp 5206 5235 5264
= 7 5181
imp 5266 86
all 5267
imp 5268 86
= 271 170
imp 5270 86
all 5271
imp 5272 86
imp 188 2544
imp 5273 5274
= 248 17
imp 5276 86
all 5277
imp 5278 86
= 248 5
imp 5280 86
all 5281
imp 5282 86
imp 110 5283
imp 5279 5284
all 5285
spec 127 6 841
spec 5286 195 5287
spec 5275 5219 5288
mp 175 5289 841
= 195 5219
= 6 1
imp 5292 188
spec 112 195 841
spec 5293 5219 5294
= 1 5181
spec 15 1 841
spec 14 51 5297
refl 5219
law 5299
subst 5296 5219 233 5298 5300
= 5181 1
+ 1 0
s 5303
= 5246 195
add0 1
law 5306
refl 5304
law 5308
subst 5305 5303 1 5307 5309
addS 1 0
law 5311
subst 5302 5304 195 5310 5312
subst 5296 5219 195 5313 5300
subst 5292 5219 233 5298 5314
subst 5292 233 5219 5301 5315
mp 5291 5295 5316
mp 5269 5290 5317
mp 5202 5265 5318
mp 5185 5198 5319
intro 5320
gen 5321
gen 5322
mp 487 5178 5323
intro 5324
imp 456 86
all 5326
imp 5327 86
imp 2983 86
all 5329
imp 5330 86
spec 5329 1 841
imp 321 2983
imp 291 3011
all 5334
imp 3105 3038
all 5336
all 5337
spec 460 114 841
spec 5338 17 5339
spec 5335 5 5340
spec 5333 1 5341
mp 356 5342 841
mp 456 5332 5343
intro 5344
mp 5331 841 5345
intro 5346
gen 5347
mp 435 841 5348
intro 5349
dne 5350
mp 5328 841 5351
intro 5352
gen 5353
mp 438 3397 5354
intro 5355
dne 5356
mp 482 841 5357
intro 5358
= 5 5
imp 193 5360
+ 56 17
= 5362 17
imp 5363 86
all 5364
imp 5365 86
imp 5366 86
imp 188 5367
imp 5368 86
imp 237 5369
imp 5370 86
imp 5361 5371
imp 5372 86
spec 480 5 841
intro 2139
mp 5361 841 5375
mp 5370 5376 3463
intro 5377
mp 5373 5374 5378
intro 5379
mp 482 841 5380
intro 5381
mp 194 5359 5382
intro 5383
dne 5384
gen 5385
gen 5386
mp 484 5325 5387
intro 5388
spec 3455 17 3456
= 233 170
imp 5391 86
all 5392
imp 5393 86
imp 188 237
imp 5394 5395
imp 110 237
imp 467 5397
all 5398
spec 127 51 841
spec 5399 195 5400
spec 5396 17 5401
imp 104 414
spec 177 0 841
spec 5403 1 5404
mp 104 5405 3391
mp 414 5402 5406
mp 355 841 2578
intro 5408
dne 5409
mp 351 5407 5410
mp 311 5390 5411
mp 2557 5412 4777
intro 5413
dne 5414
intro 5415
mp 444 841 5416
mp 351 841 5410
spec 447 5 841
mp 355 841 3120
intro 5420
dne 5421
mp 353 5419 5422
intro 5423
mp 449 5418 5424
intro 5425
intro 5426
mp 453 5417 5427
intro 5428
intro 5429
gen 5430
gen 5431
gen 5432
gen 5433
mp 461 5389 5434
intro 5435
spec 238 1 841
mp 237 5437 841
imp 337 86
all 5439
imp 5440 86
imp 2899 86
all 5442
imp 5443 86
subst 462 5 195 841 2139
= 7 170
imp 5446 86
all 5447
imp 5448 86
* 170 1
+ 5450 5
= 5451 129
imp 5452 86
all 5453
imp 5454 86
imp 5455 86
imp 5449 5456
imp 5457 86
imp 5458 86
all 5459
spec 432 1 841
spec 431 17 5461
* 270 5
+ 5463 1
= 5464 249
imp 5465 86
imp 2524 5466
imp 5467 86
imp 5468 86
all 5469
imp 5470 86
imp 5471 86
all 5472
imp 5473 86
= 7 250
imp 5475 86
all 5476
imp 5477 86
+ 255 1
= 5479 760
imp 5480 86
imp 5478 5481
imp 5482 86
imp 5483 86
all 5484
imp 5485 86
imp 5486 86
all 5487
imp 5488 86
spec 5487 1 841
= 171 270
imp 5491 86
all 5492
imp 5493 86
imp 5494 5453
imp 5495 86
spec 5469 5 841
mp 5494 841 841
mp 5452 5498 841
intro 5499
mp 5496 5497 5500
intro 5501
mp 5471 5490 5502
intro 5503
mp 5489 841 5504
intro 5505
gen 5506
mp 5454 841 5507
intro 5508
dne 5509
intro 5510
mp 5455 841 841
intro 5512
intro 5513
mp 5457 841 5514
intro 5515
dne 5516
mp 5455 5511 5517
intro 5518
mp 5449 841 841
intro 5520
intro 5521
mp 5457 841 5522
intro 5523
dne 5524
mp 5449 5519 5525
intro 5526
mp 5458 5527 841
mp 5474 841 5528
intro 5529
gen 5530
mp 5460 5462 5531
intro 5532
dne 5533
subst 5444 195 5 5445 5534
mp 5441 841 5535
intro 5536
gen 5537
mp 198 5438 5538
intro 5539
dne 5540
intro 5541
gen 5542
gen 5543
mp 442 5436 5544
intro 5545
= 421 170
imp 5547 86
all 5548
imp 5549 86
imp 5550 86
imp 419 5551
imp 5552 86
imp 5553 86
all 5554
imp 5555 86
imp 431 5556
all 5557
= 5451 0
imp 5559 86
all 5560
imp 5561 86
imp 5562 86
imp 5449 5563
imp 5564 86
imp 5565 86
all 5566
imp 5567 86
ind 431
+ 55 0
= 5570 0
imp 5571 86
all 5572
imp 5573 86
imp 5574 86
imp 414 5575
imp 5576 86
spec 5566 0 841
spec 414 1 841
mp 414 841 5579
* 195 0
+ 5581 0
= 5582 0
spec 5572 0 841
* 6 0
+ 5585 0
= 5586 1
mul0 195
law 5588
add0 5581
law 5590
subst 5587 5581 0 5589 5591
mp 5583 5584 5592
intro 5593
mp 5574 5580 5594
intro 5595
mp 5577 5578 5596
intro 5597
mp 5568 5569 5598
+ 258 5
= 5600 270
imp 5601 86
all 5602
imp 5603 86
imp 5604 86
imp 2524 5605
imp 5606 86
imp 5607 86
all 5608
imp 5609 86
mp 425 841 841
intro 5611
intro 5612
mp 427 841 5613
intro 5614
dne 5615
* 250 1
+ 5617 5
= 5618 247
imp 5619 86
all 5620
imp 5621 86
imp 5622 86
imp 5478 5623
imp 5624 86
imp 5625 86
all 5626
imp 5627 86
= 6 270
imp 5629 86
s 170
+ 5631 1
= 5632 247
imp 5633 86
all 5634
imp 5635 86
+ 258 170
= 5637 270
imp 5638 86
all 5639
imp 5640 86
imp 5641 86
imp 5636 5642
imp 5643 86
spec 5626 6 841
= 171 247
imp 5646 86
all 5647
imp 5648 86
imp 5243 86
s 270
+ 5651 1
= 5652 5
imp 5653 86
all 5654
imp 5655 86
imp 5650 5656
imp 2544 5657
spec 212 6 841
spec 5658 270 5659
mp 5649 5660 841
mp 5630 5661 841
mp 5636 841 5662
+ 420 6
= 5664 170
spec 5639 1 841
+ 255 170
= 5667 1
s 421
+ 255 17
s 5670
= 5671 195
refl 5669
law 5673
subst 5672 421 17 841 5674
addS 420 5
law 5676
subst 5668 5669 170 5675 5677
mp 5665 5666 5678
intro 5679
mp 5641 5663 5680
intro 5681
mp 5644 5645 5682
intro 5683
mp 5628 841 5684
intro 5685
= 233 247
imp 5687 86
all 5688
imp 5689 86
+ 258 0
= 5691 270
imp 5692 86
all 5693
imp 5694 86
imp 5695 86
imp 5690 5696
imp 5697 86
spec 5626 0 841
spec 414 114 841
mp 5690 841 5700
* 270 195
+ 5702 0
= 5703 170
spec 5693 195 841
* 247 6
+ 5706 0
= 5707 1
+ 420 270
+ 255 247
= 5710 1
+ 61 1
+ 61 170
= 5712 5713
= 1 247
subst 5242 6 270 841 5261
refl 270
law 5717
subst 5715 270 6 5716 5718
+ 55 6
refl 5720
law 5721
subst 5714 6 270 5719 5722
subst 5711 5664 170 5678 5723
mulS 270 1
law 5725
add0 5702
law 5727
subst 5708 5702 5709 5726 5728
subst 5708 5709 170 5724 5729
mp 5704 5705 5730
intro 5731
mp 5695 5701 5732
intro 5733
mp 5698 5699 5734
intro 5735
mp 5628 841 5736
intro 5737
mp 5630 5686 5738
intro 5739
dne 5740
mp 5628 841 5741
intro 5742
gen 5743
mp 424 5616 5744
intro 5745
dne 5746
intro 5747
mp 419 841 841
intro 5749
intro 5750
mp 427 841 5751
intro 5752
dne 5753
mp 419 5748 5754
mp 5610 841 5755
intro 5756
gen 5757
mp 430 841 5758
intro 5759
dne 5760
intro 5761
gen 5762
mp 5558 5599 5763
gen 5764
mp 433 5546 5765
intro 5766
gen 5406
mp 415 5767 5768
intro 5769
mp 94 841 2146
spec 89 1 841
mp 89 841 5772
intro 841
intro 5774
gen 5775
mp 403 5773 5776
intro 5777
mp 406 5771 5778
intro 5779
gen 5780
mp 410 5770 5781
intro 5782
spec 216 1 841
spec 215 0 5784
mp 394 5785 841
mp 104 5786 3391
intro 5787
gen 5788
mp 396 5783 5789
intro 5790
= 585 316
imp 5792 86
all 5793
imp 5794 86
* 114 61
= 5796 66
spec 5793 61 841
* 129 1811
= 5799 1
* 362 5
* 286 17
= 5802 1575
refl 5801
law 5804
subst 5803 362 17 841 5805
= 1 5802
spec 1450 5 2292
subst 5807 5801 5796 5808 5805
subst 5800 5801 66 5806 5809
mp 5797 5798 5810
intro 5811
mp 5795 841 5812
intro 5813
gen 5814
mp 365 841 5815
intro 5816
dne 5817
intro 5818
gen 5819
gen 5820
gen 5821
mp 391 5791 5822
intro 5823
= 148 1
= 148 585
= 287 114
imp 5827 86
imp 285 5828
imp 5829 86
imp 5830 86
all 5831
imp 5832 86
imp 688 5833
imp 5834 86
imp 3399 5835
imp 5836 86
= 149 114
imp 5838 86
imp 285 5839
imp 5840 86
imp 5841 86
all 5842
imp 5843 86
imp 688 5844
imp 5845 86
imp 2959 5846
imp 5847 86
imp 936 305
+ 1058 1
= 5850 129
imp 5851 86
imp 945 5852
imp 5853 86
imp 5854 86
all 5855
imp 5856 86
imp 941 5857
imp 5858 86
imp 5849 5859
imp 5860 86
imp 945 4924
imp 5862 86
imp 5863 86
all 5864
imp 5865 86
imp 941 5866
imp 5867 86
imp 937 5868
imp 5869 86
imp 5870 293
imp 5861 5871
imp 965 306
= 4935 249
imp 5874 86
imp 974 5875
imp 5876 86
imp 5877 86
all 5878
imp 5879 86
imp 970 5880
imp 5881 86
imp 5873 5882
imp 5883 86
= 976 249
imp 5885 86
imp 974 5886
imp 5887 86
imp 5888 86
all 5889
imp 5890 86
imp 970 5891
imp 5892 86
imp 966 5893
imp 5894 86
imp 5895 106
imp 5884 5896
all 5897
= 317 760
imp 5899 86
imp 315 5900
imp 5901 86
imp 5902 86
all 5903
imp 5904 86
imp 311 5905
imp 5906 86
imp 307 5907
imp 5908 86
= 330 760
imp 5910 86
imp 315 5911
imp 5912 86
imp 5913 86
all 5914
imp 5915 86
imp 311 5916
imp 5917 86
imp 329 5918
imp 5919 86
imp 5920 106
imp 5909 5921
all 5922
all 5923
spec 346 17 841
spec 5924 114 5925
spec 5898 5 5926
spec 5872 1 5927
mp 5848 5928 841
+ 362 0
= 5930 17
imp 5931 86
imp 688 5932
imp 5933 86
imp 945 4956
imp 5935 86
imp 5936 86
all 5937
imp 5938 86
imp 941 5939
imp 5940 86
imp 2986 5941
imp 5942 86
imp 5830 5943
imp 5863 5884
all 5945
imp 2896 5909
all 5947
all 5948
spec 360 17 841
spec 5949 114 5950
spec 5946 1 5951
spec 5944 0 5952
= 0 114
imp 5954 86
= 2 129
imp 5956 86
all 5957
imp 5958 86
spec 2566 114 2567
spec 104 114 841
mp 5959 5960 5961
subst 193 0 114 841 1895
mp 682 841 5963
intro 5964
mp 5955 5962 5965
mp 688 841 5966
+ 286 0
= 5968 1
subst 2090 362 2136 2287 2092
+ 2136 0
add0 2136
law 5972
= 5968 5303
refl 5930
law 5975
subst 5974 362 2136 2287 5976
subst 5969 5971 2136 5973 5977
subst 5969 2136 362 5970 5978
subst 5969 362 17 841 5979
mp 5931 5967 5980
intro 5981
mp 5934 5953 5982
mp 5837 5929 5983
subst 5826 5 1 5984 4689
subst 5825 362 17 841 5985
mp 2169 841 5986
intro 5987
* 0 17
= 5989 1
= 807 1
= 807 61
refl 114
law 5993
subst 2853 114 0 841 5994
refl 48
law 5996
subst 5992 0 114 5995 5997
subst 5991 362 17 841 5998
= 1 807
spec 49 1 841
subst 6000 48 0 6001 5997
subst 5990 0 48 6002 3138
subst 5990 48 17 5999 6003
= 148 1575
subst 6005 114 0 841 4689
subst 5825 807 17 6004 6006
mp 2169 841 6007
intro 6008
mp 2079 5988 6009
intro 6010
dne 6011
mp 2169 841 6012
intro 6013
gen 6014
mp 365 841 6015
intro 6016
dne 6017
intro 6018
intro 6019
gen 6020
gen 6021
gen 6022
mp 383 5824 6023
intro 6024
mp 307 841 5416
spec 322 1 841
mp 356 6027 841
intro 6028
intro 6029
mp 325 6026 6030
intro 6031
intro 6032
gen 6033
gen 6034
gen 6035
gen 6036
mp 361 6025 6037
intro 6038
mp 311 3167 2574
mp 2967 841 841
intro 6041
intro 6042
mp 2969 841 6043
intro 6044
dne 6045
mp 688 6046 5966
= 114 17
imp 6048 189
= 5850 760
imp 6050 86
imp 945 6051
imp 6052 86
= 129 114
imp 6054 294
imp 6055 86
imp 6053 6056
imp 3207 6057
spec 3236 17 3292
spec 6058 1 6059
mp 3198 6060 841
mp 2963 6061 841
mp 6048 841 841
intro 6063
intro 6064
mp 6049 6062 6065
intro 6066
dne 6067
intro 6068
mp 2960 841 841
intro 6070
intro 6071
mp 2962 841 6072
intro 6073
dne 6074
mp 2960 6069 6075
intro 6076
mp 285 841 841
intro 6078
intro 6079
mp 2962 841 6080
intro 6081
dne 6082
mp 285 6077 6083
intro 6084
mp 2963 6085 841
mp 6048 841 6086
intro 6087
gen 6088
mp 2965 6047 6089
intro 6090
dne 6091
intro 6092
mp 318 6093 3350
intro 6094
mp 315 6095 3358
intro 6096
mp 321 6097 841
mp 37 841 6098
intro 6099
gen 6100
mp 323 6040 6101
intro 6102
dne 6103
mp 106 841 6104
intro 6105
mp 329 841 841
intro 6107
intro 6108
mp 340 841 6109
intro 6110
dne 6111
mp 305 6112 841
subst 1784 1 0 6113 1827
mp 307 841 841
intro 6115
intro 6116
mp 327 841 6117
intro 6118
dne 6119
mp 305 6120 841
subst 293 0 1 6114 6121
mp 106 841 6122
intro 6123
mp 746 6106 6124
intro 6125
dne 6126
intro 6127
intro 6128
gen 6129
gen 6130
gen 6131
gen 6132
mp 347 6039 6133
intro 6134
spec 238 129 841
= 233 270
imp 6137 86
all 6138
imp 6139 86
imp 5283 237
imp 5690 6141
spec 5399 170 5400
spec 6142 129 6143
spec 5403 17 5404
mp 2562 6145 2569
mp 6140 6144 6146
intro 3305
intro 6148
mp 280 841 6149
intro 6150
dne 6151
mp 275 6147 6152
mp 941 6136 6153
= 129 17
imp 292 86
imp 6155 6156
imp 6157 86
= 248 6
imp 6159 86
all 6160
imp 6161 86
* 195 129
+ 6163 114
= 6164 760
imp 6165 86
imp 6162 6166
imp 6167 86
* 195 17
+ 6169 5
= 6170 760
imp 6171 86
imp 175 6172
imp 6173 86
= 115 249
imp 6175 86
all 6176
imp 6177 86
= 4043 114
imp 6179 86
all 6180
imp 6181 86
= 4278 5
imp 6183 86
all 6184
imp 6185 86
= 8 760
imp 6187 86
all 6188
imp 6189 86
= 249 1
imp 6190 6191
imp 6186 6192
spec 216 129 841
spec 6193 17 6194
* 6 114
+ 6196 17
= 6197 889
+ 55 129
= 6199 889
imp 6200 2507
imp 6198 6201
imp 5273 6202
= 248 270
imp 6204 86
all 6205
imp 6206 86
* 170 5
+ 6208 114
= 6209 1245
+ 5450 249
= 6211 1245
imp 6212 206
imp 6210 6213
imp 6207 6214
all 6215
+ 250 1
= 6217 247
imp 6218 86
all 6219
imp 6220 86
+ 5463 129
= 6222 1279
+ 420 17
= 6224 1279
imp 6225 206
imp 6223 6226
imp 6221 6227
all 6228
all 6229
= 256 1310
= 259 1310
imp 6232 206
imp 6231 6233
imp 254 6234
all 6235
all 6236
all 6237
= 256 1338
= 259 1338
imp 6240 206
imp 6239 6241
imp 254 6242
all 6243
all 6244
all 6245
all 6246
spec 268 760 841
spec 6247 1 6248
spec 6238 5 6249
spec 6230 114 6250
spec 6216 17 6251
spec 6203 129 6252
mp 175 6253 841
mp 6171 6254 841
mp 6165 6255 841
mp 6182 6195 6256
= 6217 170
imp 6258 86
all 6259
imp 6260 86
* 6 249
+ 6262 129
= 6263 889
+ 55 17
= 6265 889
imp 6266 6190
imp 6264 6267
imp 6261 6268
s 760
+ 6270 1
= 6271 270
imp 6272 86
all 6273
imp 6274 86
+ 6208 249
= 6276 1245
+ 5450 114
= 6278 1245
imp 6279 206
imp 6277 6280
imp 6275 6281
all 6282
s 889
+ 6284 1
= 6285 247
imp 6286 86
all 6287
imp 6288 86
+ 5463 760
= 6290 1279
imp 6291 6226
imp 6289 6292
all 6293
all 6294
spec 6238 114 6249
spec 6295 5 6296
spec 6283 129 6297
spec 6269 17 6298
mp 6162 6299 841
mp 6165 6300 841
mp 6171 6301 841
mp 6178 6257 6302
mp 6155 841 6303
+ 6163 5
= 6164 6305
= 3933 42
imp 6307 6155
= 4044 13
imp 6309 3230
all 6310
spec 46 114 841
spec 6311 5 6312
spec 6308 6163 6313
= 6263 1
= 889 1
= 6197 6265
refl 129
law 6318
subst 2999 129 17 6303 6319
refl 6170
law 6321
subst 6317 17 129 6320 6322
= 1 6197
subst 6324 6170 760 841 6322
subst 6316 6170 6305 6323 6325
subst 6315 760 6305 6326 841
mp 6306 6314 6327
mp 292 6304 6328
intro 6329
intro 6330
mp 6171 841 841
intro 6332
intro 6333
mp 6173 841 6334
intro 6335
dne 6336
mp 6171 6331 6337
intro 6338
mp 175 841 841
intro 6340
intro 6341
mp 6173 841 6342
intro 6343
dne 6344
mp 175 6339 6345
intro 6346
+ 2136 17
= 6348 889
imp 6349 86
imp 2544 6350
imp 6351 86
subst 6352 249 195 841 841
mp 6174 6347 6353
intro 6354
mp 6165 841 841
intro 6356
intro 6357
mp 6167 841 6358
intro 6359
dne 6360
mp 6165 6355 6361
intro 6362
mp 6162 841 841
intro 6364
intro 6365
mp 6167 841 6366
intro 6367
dne 6368
mp 6162 6363 6369
intro 6370
= 6217 5
imp 6372 86
all 6373
imp 6374 86
+ 1165 129
= 6376 889
imp 6377 86
imp 6375 6378
imp 6379 86
subst 6380 249 195 841 841
mp 6168 6371 6381
mp 6158 841 6382
intro 6383
gen 6384
mp 1387 6154 6385
intro 6386
dne 6387
intro 6388
intro 6389
gen 6390
gen 6391
gen 6392
gen 6393
gen 6394
gen 6395
mp 304 6135 6396
intro 6397
* 250 17
+ 6399 129
s 6400
+ 6401 1
= 6402 6400
imp 6403 86
all 6404
imp 6405 86
spec 183 256 841
* 250 5
+ 6408 114
+ 6409 1
= 6410 6400
imp 6411 86
all 6412
imp 6413 86
= 6402 6409
imp 6415 86
all 6416
imp 6417 86
* 6270 114
+ 6419 249
s 6420
+ 6421 1
* 6270 17
+ 6423 129
= 6422 6424
imp 6425 86
all 6426
imp 6427 86
+ 6424 1
= 6429 5
imp 6430 86
all 6431
imp 6432 86
= 6422 5
imp 6434 86
all 6435
imp 6436 86
imp 6433 6437
imp 6428 6438
* 6284 129
+ 6440 760
s 6441
+ 6442 1
= 6443 17
imp 6444 86
all 6445
imp 6446 86
= 6443 5
imp 6448 86
all 6449
imp 6450 86
imp 110 6451
imp 6447 6452
all 6453
s 256
spec 127 6455 841
spec 6454 259 6456
spec 6439 256 6457
+ 6399 250
+ 6459 1
= 6460 6409
imp 6461 86
all 6462
imp 6463 86
= 6402 6459
imp 6465 86
all 6466
imp 6467 86
+ 6419 6270
= 6422 6469
imp 6470 86
all 6471
imp 6472 86
+ 6469 1
= 6474 5
imp 6475 86
all 6476
imp 6477 86
imp 6478 6437
imp 6473 6479
spec 6454 5710 6456
spec 6480 259 6481
+ 6399 247
+ 6483 1
= 6484 6459
imp 6485 86
all 6486
imp 6487 86
= 6402 6483
imp 6489 86
all 6490
imp 6491 86
+ 6419 250
= 6422 6493
imp 6494 86
all 6495
imp 6496 86
+ 6493 1
= 6498 5
imp 6499 86
all 6500
imp 6501 86
imp 6502 6437
imp 6497 6503
+ 255 270
spec 6454 6505 6456
spec 6504 5710 6506
= 6455 6505
= 6401 1
imp 6509 6437
spec 112 6455 841
spec 6510 6505 6511
= 1 6483
addS 255 114
law 6514
refl 6505
law 6516
subst 6513 6505 6455 6515 6517
mp 6508 6512 6518
mp 6492 6507 6519
+ 6399 1
= 6521 6399
imp 6522 86
all 6523
imp 6524 86
+ 6419 1
= 6526 6419
imp 6527 86
all 6528
imp 6529 86
+ 6419 5
= 6498 6531
imp 6532 86
all 6533
imp 6534 86
imp 6375 6535
imp 6530 6536
+ 6440 1
= 6538 6440
imp 6539 86
all 6540
imp 6541 86
+ 6440 17
+ 6543 1
+ 6440 5
= 6544 6545
imp 6546 86
all 6547
imp 6548 86
imp 110 6549
imp 6542 6550
all 6551
s 1245
* 6553 249
+ 6554 1
= 6555 114
imp 6556 86
all 6557
imp 6558 86
+ 6554 17
+ 6560 1
= 6561 137
imp 6562 86
all 6563
imp 6564 86
imp 110 6565
imp 6559 6566
all 6567
all 6568
spec 146 255 841
spec 6569 255 6570
spec 6552 270 6571
spec 6537 247 6572
spec 99 255 841
mp 6525 6573 6574
mp 254 6575 841
mp 6488 6520 6576
mp 6468 6482 6577
+ 6408 1
= 6579 6409
imp 6580 86
all 6581
imp 6582 86
= 6460 6408
imp 6584 86
all 6585
imp 6586 86
= 6474 6423
imp 6588 86
all 6589
imp 6590 86
+ 6423 1
= 6592 5
imp 6593 86
all 6594
imp 6595 86
imp 6596 6478
imp 6591 6597
+ 6440 6284
+ 6599 1
= 6600 17
imp 6601 86
all 6602
imp 6603 86
= 6600 5
imp 6605 86
all 6606
imp 6607 86
imp 110 6608
imp 6604 6609
all 6610
spec 127 5710 841
spec 6611 258 6612
spec 6598 259 6613
* 250 170
+ 6615 1
= 6616 6408
imp 6617 86
all 6618
imp 6619 86
= 6460 6615
imp 6621 86
all 6622
imp 6623 86
* 6270 270
= 6474 6625
imp 6626 86
all 6627
imp 6628 86
+ 6625 1
= 6630 5
imp 6631 86
all 6632
imp 6633 86
imp 6634 6478
imp 6629 6635
spec 6611 5706 6612
spec 6636 258 6637
= 5710 5706
= 6459 1
imp 6640 6478
spec 112 5710 841
spec 6641 5706 6642
= 1 6615
mulS 247 5
law 6645
refl 5706
law 6647
subst 6644 5706 5710 6646 6648
mp 6639 6643 6649
mp 6624 6638 6650
= 6217 250
imp 6652 86
all 6653
imp 6654 86
= 6271 6270
imp 6656 86
all 6657
imp 6658 86
* 6270 5
= 6630 6660
imp 6661 86
all 6662
imp 6663 86
imp 2544 6664
imp 6659 6665
= 6285 6284
imp 6667 86
all 6668
imp 6669 86
* 6284 17
+ 6671 1
* 6284 5
= 6672 6673
imp 6674 86
all 6675
imp 6676 86
imp 110 6677
imp 6670 6678
all 6679
+ 6553 1
= 6681 114
imp 6682 86
all 6683
imp 6684 86
* 6553 17
+ 6686 1
= 6687 150
imp 6688 86
all 6689
imp 6690 86
imp 110 6691
imp 6685 6692
all 6693
all 6694
spec 159 247 841
spec 6695 247 6696
spec 6680 6 6697
spec 6666 1 6698
spec 99 247 841
mp 6655 6699 6700
mp 188 6701 841
mp 6620 6651 6702
mp 6587 6614 6703
= 259 259
spec 6581 17 841
refl 259
law 6707
mp 6705 6706 6708
intro 6709
mp 6583 6704 6710
mp 6464 6578 6711
mp 6418 6458 6712
= 259 256
= 6409 1
imp 6715 6433
spec 112 259 841
spec 6716 256 6717
= 1 6400
refl 256
law 6720
subst 6719 256 249 841 6721
subst 6715 249 256 6722 841
mp 6714 6718 6723
mp 6414 6713 6724
mp 6406 6407 6725
intro 6726
imp 206 86
spec 245 1 841
spec 244 5 6729
mp 6728 6730 841
mp 188 6727 6731
intro 6732
dne 6733
intro 6734
intro 6735
intro 6736
gen 6737
gen 6738
gen 6739
gen 6740
gen 6741
gen 6742
mp 269 6398 6743
intro 6744
imp 1784 86
spec 212 1 841
spec 211 5 6747
mp 206 6748 5042
imp 293 123
spec 112 5 841
spec 6750 1 6751
subst 1784 1 5 841 1827
mp 106 6752 6753
mp 110 841 6754
intro 6755
mp 6746 6749 6756
intro 6757
gen 6758
gen 6759
mp 246 6745 6760
intro 6761
spec 200 1 841
mp 194 6763 3461
intro 6764
gen 6765
mp 239 6762 6766
intro 6767
imp 119 86
= 223 222
= 115 129
imp 6771 86
all 6772
imp 6773 86
= 222 885
imp 6775 2598
imp 6774 6776
= 885 223
imp 6778 292
imp 5193 6779
all 6780
spec 228 5 841
spec 6781 17 6782
spec 6777 1 6783
imp 2534 86
imp 6785 2507
spec 208 17 841
spec 6786 5 6787
mp 6769 6788 841
mp 722 6784 6789
* 114 6
= 1 6791
refl 222
law 6793
subst 6792 222 223 841 6794
mp 6770 6790 6795
subst 462 5 17 6796 2139
mp 37 841 6797
intro 6798
= 885 222
imp 6800 6048
imp 134 6801
= 1393 223
imp 6803 3212
imp 4813 6804
all 6805
spec 228 17 841
spec 6806 5 6807
spec 6802 1 6808
mp 119 6809 841
mp 224 6810 841
mp 37 841 6811
intro 6812
mp 6769 6799 6813
intro 6814
dne 6815
intro 6816
gen 6817
gen 6818
gen 6819
mp 232 6768 6820
intro 6821
* 1 6
= 6823 0
= 129 130
+ 129 0
= 1 6826
refl 2930
law 6828
subst 6827 2930 114 2932 6829
subst 6825 0 1 3459 6830
subst 4907 115 17 841 6831
intro 6832
= 5712 0
= 1812 0
imp 6835 193
spec 220 61 841
spec 6836 1 6837
+ 1811 5
= 6839 1
* 5 170
= 1 6841
mulS 1 5
law 6843
refl 6823
law 6845
subst 6842 6823 5712 6844 6846
subst 6840 6823 0 841 6847
mp 6834 6838 6848
mp 193 6833 6849
intro 6850
+ 6791 6823
+ 6791 0
= 6852 6853
+ 1 6841
= 6855 5303
= 6841 0
imp 6856 6857
* 17 270
+ 1 6859
= 6860 13
= 6859 5
imp 6861 6862
all 6863
spec 46 6823 841
spec 6864 0 6865
spec 6858 6791 6866
* 129 170
+ 6868 6841
= 6869 1
* 115 6
* 4665 170
= 6872 1
* 17 6
* 114 170
= 6875 1
+ 6868 0
= 1 6877
add0 6791
law 6879
refl 6853
law 6881
subst 6878 6853 6791 6880 6882
= 1 6868
refl 6791
law 6885
subst 6884 6791 6874 841 6886
subst 6876 6791 6853 6883 6887
* 1 170
= 6872 6889
refl 6871
law 6891
subst 6890 115 17 841 6892
subst 6873 6874 6853 6888 6893
+ 1054 114
+ 61 6895
+ 1 6896
= 1 6872
* 4320 5241
+ 5 129
+ 51 17
* 6900 6901
= 6902 1
+ 1 61
+ 6904 6895
+ 5 1811
+ 6906 1
+ 5 1812
= 6907 6908
spec 23 1 841
spec 22 61 6910
spec 6909 6895 6911
* 1 5241
* 114 5241
+ 6913 6914
* 5 6901
* 129 6901
+ 6916 6917
= 6918 1
+ 6904 6914
+ 6906 6917
= 6921 6907
= 6917 1
+ 114 1054
spec 3934 1054 3935
* 114 51
+ 6926 150
* 129 51
+ 6928 148
= 6929 1
+ 114 150
+ 129 148
= 6932 130
refl 6931
law 6934
subst 6933 150 1054 1103 6935
+ 1 148
= 6929 6937
spec 53 114 841
refl 6927
law 6940
subst 6938 6926 114 6939 6941
subst 6930 6931 6924 6936 6942
* 129 233
+ 6928 585
= 6944 6945
* 249 8
+ 551 553
= 6947 6948
all 6949
spec 71 114 841
spec 6950 51 6951
spec 6946 5 6952
subst 6923 6927 6924 6943 6953
subst 6923 6924 6895 6925 6954
refl 6920
law 6956
subst 6922 6914 6895 6955 6957
+ 1 6917
= 6918 6959
= 6916 1
+ 52 61
* 5 51
+ 6963 1811
+ 1 1811
= 6964 6965
spec 53 1 841
refl 6962
law 6968
subst 6966 52 1 6967 6969
* 5 233
+ 6963 56
= 6971 6972
spec 71 1 841
spec 70 51 6974
spec 6973 5 6975
subst 6961 6962 6904 6970 6976
refl 6915
law 6978
subst 6960 6913 6904 6977 6979
subst 6919 6920 6905 6958 6980
* 6900 1
+ 56 585
= 6982 6983
spec 77 1 841
spec 76 114 6985
spec 6984 5241 6986
subst 6903 6915 6905 6981 6987
subst 6903 6905 6897 6912 6988
* 4320 6
* 6900 170
= 6991 6982
refl 6990
law 6993
subst 6992 6 5241 5259 6994
spec 3934 1 3935
subst 6890 115 4320 6996 6892
subst 6873 6990 6899 6995 6997
subst 6873 6899 6897 6989 6998
subst 6898 6871 6897 6999 6892
+ 6895 6904
+ 779 129
+ 7002 6906
= 7003 1
+ 61 114
+ 1 7005
+ 1054 7006
+ 1811 129
+ 5 7008
+ 779 7009
= 7010 1
+ 1054 7005
+ 1 7012
+ 779 7008
+ 5 7014
= 7015 8
+ 779 1812
+ 779 1
+ 1811 7018
= 7017 7019
+ 1051 8
+ 1051 1
+ 5 7022
= 7021 7023
all 7024
spec 34 1054 841
spec 7025 61 7026
spec 7020 114 7027
refl 7013
law 7029
subst 7016 7012 6896 7028 7030
+ 779 8
+ 5 7018
= 7032 7033
spec 7025 1 7026
spec 7034 7005 7035
subst 7011 7013 6897 7031 7036
+ 114 6904
+ 1054 7038
+ 129 6906
+ 779 7040
= 7041 7018
= 7040 1
+ 114 61
+ 1 7044
+ 129 1811
+ 5 7046
= 7047 8
spec 3934 61 3935
refl 7045
law 7050
subst 7048 7044 7005 7049 7051
+ 129 8
+ 5 130
= 7053 7054
+ 249 8
+ 5 4043
= 7056 7057
all 7058
spec 34 114 841
spec 7059 1 7060
spec 7055 61 7061
subst 7043 7045 7006 7052 7062
refl 7039
law 7064
subst 7042 7038 7006 7063 7065
+ 7002 1
+ 779 130
= 7067 7068
+ 1051 5
+ 7070 1
= 7071 7021
all 7072
spec 23 1054 841
spec 7073 114 7074
spec 7069 6904 7075
subst 7004 7039 7007 7066 7076
subst 7004 7007 6897 7037 7077
+ 6895 6823
+ 7002 6841
= 7080 7067
= 6841 1
= 6841 56
subst 7083 6 5241 5259 6846
subst 7082 6913 6904 6977 7084
refl 7079
law 7086
subst 7081 6823 6904 7085 7087
= 6869 6855
= 6868 1
= 6868 585
subst 7091 6 5241 5259 6886
subst 7090 6914 6895 6955 7092
refl 6852
law 7094
subst 7089 6791 6895 7093 7095
subst 6870 7079 7001 7088 7096
subst 6870 7001 6897 7078 7097
subst 6870 6897 6871 7000 7098
subst 6870 6871 6853 6894 7099
mp 6854 6867 7100
mp 6824 6851 7101
mp 6048 841 7102
intro 7103
gen 7104
mp 118 841 7105
intro 7106
dne 7107
intro 7108
intro 7109
gen 7110
gen 7111
gen 7112
mp 229 6822 7113
intro 7114
+ 5 195
= 7116 0
= 195 0
imp 7117 7118
imp 219 7119
all 7120
= 5303 0
imp 7122 797
ind 219
mp 7123 7124 3453
= 9 0
nz 8
law 7127
s 18
= 7129 1
+ 17 6
= 1 7131
addS 5 1
law 7133
refl 7116
law 7135
subst 7132 7116 9 7134 7136
subst 7130 7116 0 841 7137
mp 7126 7128 7138
intro 7139
dne 7140
intro 7141
intro 7142
gen 7143
mp 7121 7125 7144
gen 7145
mp 221 7115 7146
intro 7147
= 171 17
imp 7149 86
all 7150
imp 7151 86
spec 183 5 841
spec 5286 1 5287
spec 2546 5 7154
imp 294 2544
imp 123 7156
spec 212 5 841
spec 7157 1 7158
mp 110 7159 841
mp 189 7160 841
mp 188 7155 7161
mp 206 7162 841
mp 7152 7153 7163
intro 7164
dne 7165
intro 7166
intro 7167
gen 7168
gen 7169
mp 217 7148 7170
intro 7171
mp 194 6763 841
= 248 114
imp 7174 86
all 7175
imp 7176 86
spec 7175 1 841
+ 247 5
= 7179 1
= 1 135
refl 137
law 7182
subst 7181 137 17 841 7183
subst 443 17 137 7184 4776
= 7179 130
+ 51 4320
+ 114 195
+ 129 6
= 1 7189
= 7189 1
+ 114 233
+ 129 5241
= 7193 1
+ 51 115
+ 51 4665
= 7196 233
refl 7195
law 7198
subst 7197 115 4320 6996 7199
+ 129 233
+ 51 130
= 7201 7202
spec 7059 51 7060
spec 7203 1 7204
subst 7194 7195 7187 7200 7205
= 7189 130
refl 7188
law 7208
subst 7207 195 233 5315 7209
subst 7191 7192 7187 7206 7210
subst 7190 7188 7187 7211 7209
+ 51 114
+ 7213 1
+ 51 129
+ 7215 5
= 7216 1
+ 7215 1
= 7218 7202
+ 5241 1
+ 51 8
= 7220 7221
all 7222
spec 23 51 841
spec 7223 114 7224
spec 7219 1 7225
subst 7217 7195 7187 7200 7226
= 7179 13
= 247 1
spec 3934 51 3935
= 1 5220
= 5220 1
s 2930
s 6826
= 7234 195
refl 7233
law 7236
subst 7235 2930 114 2932 7237
addS 114 0
law 7239
subst 7232 7233 270 7238 7240
refl 5207
law 7242
subst 7231 5207 270 7241 7243
subst 7229 5207 7213 7230 7244
refl 271
law 7246
subst 7228 270 7213 7245 7247
subst 7180 7214 7187 7227 7248
subst 7180 7187 7188 7212 7249
subst 7186 195 5 5445 7250
subst 7180 137 17 7185 7251
mp 2537 7178 7252
intro 7253
mp 7177 841 7254
intro 7255
gen 7256
mp 198 7173 7257
intro 7258
dne 7259
mp 2540 841 7260
intro 7261
= 114 115
= 1 2930
add0 17
law 7265
refl 5247
law 7267
subst 7264 5247 17 7266 7268
subst 7263 0 1 3459 7269
subst 3187 25 5 841 7270
mp 37 841 7271
intro 7272
dne 7273
mp 2540 841 7274
intro 7275
mp 194 7262 7276
intro 7277
dne 7278
mp 2540 841 7279
intro 7280
gen 7281
mp 109 841 7282
intro 7283
dne 7284
intro 7285
intro 7286
gen 7287
gen 7288
mp 213 7172 7289
intro 7290
imp 188 86
= 8 170
imp 7293 86
all 7294
imp 7295 86
imp 7292 7296
all 7297
imp 208 7298
all 7299
imp 104 86
imp 7301 394
all 7302
ind 208
mp 104 841 3391
intro 7305
dne 7306
intro 7307
gen 7308
mp 7303 7304 7309
= 8 247
imp 7311 86
all 7312
imp 7313 86
spec 177 1 841
spec 176 17 7315
spec 6786 1 841
imp 2534 6162
spec 177 17 841
spec 7318 1 7319
mp 123 7320 841
subst 5283 195 5 5445 7321
mp 2540 841 7322
intro 7323
mp 5034 7317 7324
mp 5038 7316 7325
subst 7314 195 5 5445 7326
mp 2436 841 7327
intro 7328
gen 7329
mp 198 7173 7330
intro 7331
dne 7332
mp 7296 841 7333
intro 7334
= 8 270
imp 7336 86
all 7337
imp 7338 86
spec 104 6 841
subst 7339 0 1 3459 7340
mp 7296 841 7341
intro 7342
mp 194 7335 7343
intro 7344
dne 7345
intro 7346
gen 7347
intro 7348
gen 7349
mp 7300 7310 7350
mp 209 7291 7351
intro 7352
imp 7118 86
= 6 195
imp 7355 86
all 7356
imp 7357 86
imp 7354 7358
imp 200 7359
all 7360
imp 797 86
= 0 195
imp 7363 86
all 7364
imp 7365 86
imp 7362 7366
ind 200
mp 797 841 1895
intro 7369
dne 7370
intro 7371
mp 7367 7368 7372
= 195 195
spec 7356 1 841
refl 195
law 7376
mp 7374 7375 7377
intro 7378
intro 7379
intro 7380
gen 7381
mp 7361 7373 7382
mp 201 7353 7383
intro 7384
mp 188 7155 841
spec 112 1 841
spec 111 5 7387
subst 462 5 1 841 2139
mp 1784 7388 7389
mp 206 7386 7390
mp 7152 7153 7391
intro 7392
intro 7393
gen 7394
gen 7395
mp 192 7385 7396
intro 7397
nz 1
law 7399
= 7116 3852
+ 1 6
= 7402 5303
= 6 0
imp 7403 7404
+ 1 170
= 7406 13
= 170 5
imp 7407 7408
all 7409
spec 46 195 841
spec 7410 0 7411
spec 7405 5 7412
= 7131 1
+ 170 5
= 7415 1
= 1 5247
refl 3852
law 7418
subst 7417 3852 5 3854 7419
subst 7416 5 3852 7420 841
+ 51 13
= 1 7415
+ 6901 5
= 7424 1
+ 51 18
= 7426 233
refl 7221
law 7428
subst 7427 8 13 4755 7429
+ 6901 1
+ 51 25
= 7431 7432
spec 7223 5 7224
spec 7433 1 7434
subst 7425 7221 7422 7430 7435
= 7415 13
refl 7
law 7438
subst 7437 6 5241 5259 7439
subst 7416 7220 7422 7436 7440
subst 7423 7 7422 7441 7439
+ 5 233
+ 17 5241
= 7444 1
+ 17 233
= 7446 7432
+ 114 8
+ 5 115
= 7448 7449
all 7450
spec 34 5 841
spec 7451 51 7452
spec 7447 1 7453
subst 7445 7221 7422 7430 7454
= 7131 25
subst 7456 195 233 5315 7136
subst 7414 7443 7422 7455 7457
subst 7414 7422 7 7442 7458
subst 7414 7 3852 7421 7459
mp 7401 7413 7460
mp 7118 7400 7461
mp 86 841 7462
intro 7463
gen 7464
mp 181 841 7465
intro 7466
dne 7467
intro 7468
gen 7469
mp 184 7398 7470
intro 7471
spec 5271 1 841
+ 270 5
= 7474 195
= 1 137
refl 25
law 7477
subst 7476 25 5 841 7478
subst 462 5 25 7479 2139
= 7474 1
+ 51 42
s 25
s 137
= 1 7484
= 7484 1
+ 42 51
+ 4289 51
= 7488 1
+ 1 6901
= 7443 7221
spec 34 1 841
spec 33 51 7492
spec 7491 17 7493
+ 1 5179
+ 5 5207
= 7496 8
spec 4321 51 4322
refl 7495
law 7499
subst 7497 5179 6901 7498 7500
+ 4289 1
= 7502 7449
spec 22 17 6910
spec 7503 51 7504
subst 7489 7495 7490 7501 7505
subst 7489 7490 7482 7494 7506
s 42
= 1 7488
+ 42 0
s 7510
+ 4289 0
s 7512
= 7513 195
add0 42
law 7515
refl 7511
law 7517
subst 7514 7510 42 7516 7518
addS 42 0
law 7520
subst 7489 7511 7508 7519 7521
refl 7487
law 7523
subst 7509 7487 7508 7522 7524
= 7484 195
refl 7483
law 7527
subst 7526 25 42 4323 7528
subst 7486 7508 7487 7525 7529
subst 7486 7487 7482 7507 7530
subst 7485 7483 7482 7531 7528
+ 7213 5
= 7533 1
+ 51 137
= 7535 233
refl 7432
law 7537
subst 7536 25 42 4323 7538
= 7214 7195
spec 7223 17 7224
spec 7540 1 7541
subst 7534 7432 7482 7539 7542
= 7474 13
= 270 1
= 1 5207
= 5207 1
= 7233 195
refl 5248
law 7549
subst 7548 5247 17 7266 7550
addS 17 0
law 7552
subst 7547 5248 170 7551 7553
refl 5179
law 7555
subst 7546 5179 170 7554 7556
subst 7545 5179 6901 7498 7557
refl 171
law 7559
subst 7544 170 6901 7558 7560
subst 7481 7431 7482 7543 7561
subst 7481 7482 7483 7532 7562
subst 7475 25 5 7480 7563
mp 172 7473 7564
intro 7565
mp 5273 841 7566
intro 7567
gen 7568
mp 109 841 7569
intro 7570
dne 7571
intro 7572
gen 7573
gen 7574
mp 178 7472 7575
intro 7576
spec 132 1 841
+ 115 5
= 7579 18
= 4793 115
= 4665 114
imp 7581 7582
+ 249 17
+ 7584 1
= 7585 8
= 7584 5
imp 7586 7587
all 7588
spec 40 115 841
spec 7589 17 7590
spec 7583 5 7591
+ 4665 17
= 7593 1
+ 1 4289
+ 135 5
= 1 7596
= 7596 1
+ 4584 5
= 7599 1
+ 5 4320
spec 7451 1 7452
spec 32 114 7602
+ 17 4665
= 7604 25
refl 7449
law 7606
subst 7605 115 4320 6996 7607
+ 4584 1
+ 17 130
= 7609 7610
= 161 7448
all 7612
spec 23 5 841
spec 7613 114 7614
spec 7611 1 7615
subst 7600 7449 7601 7608 7616
subst 7600 7601 7595 7603 7617
= 7596 13
refl 161
law 7620
subst 7619 137 4289 4609 7621
subst 7598 7502 7595 7618 7622
subst 7597 161 7595 7623 7621
+ 4320 5
+ 6900 17
= 7626 1
+ 1 137
+ 5 135
= 7629 8
refl 7628
law 7631
subst 7630 137 4289 4609 7632
+ 6900 1
= 7634 7054
spec 22 114 6910
spec 7635 5 7636
subst 7627 7628 7595 7633 7637
= 7593 42
refl 7579
law 7640
subst 7639 115 4320 6996 7641
subst 7594 7625 7595 7638 7642
subst 7594 7595 161 7624 7643
subst 7594 161 18 841 7644
mp 7580 7592 7645
mp 116 7578 7646
intro 7647
mp 134 841 7648
intro 7649
gen 7650
mp 164 841 7651
intro 7652
dne 7653
intro 7654
gen 7655
gen 7656
gen 7657
mp 169 7577 7658
intro 7659
= 5850 148
imp 7661 86
all 7662
imp 7663 86
+ 1060 1
= 7665 1058
imp 7666 86
all 7667
imp 7668 86
+ 1054 585
+ 1058 7670
= 7671 148
spec 7667 7670 841
+ 779 61
+ 1060 7674
= 7675 2136
+ 760 17
= 1 7677
refl 4804
law 7679
subst 7678 4804 129 841 7680
subst 2999 129 4804 7681 6319
* 7677 5
+ 779 7683
+ 1060 7684
* 7677 1
= 7685 7686
= 1 4665
refl 115
law 7689
subst 7688 115 17 841 7690
subst 443 17 115 7691 4776
= 7685 1
+ 1054 1051
+ 1165 7694
+ 61 7695
* 4804 115
* 7677 4665
= 1 7698
= 7698 1
+ 5 249
* 7701 4320
+ 17 760
* 7703 6900
= 7704 1
+ 61 1054
+ 1165 1051
+ 7706 7707
+ 1811 779
+ 1235 1915
+ 7709 7710
= 7711 1
+ 1054 7707
+ 61 7713
+ 779 7710
+ 1811 7715
= 7716 1812
+ 1235 1
+ 779 7718
+ 1235 7018
= 7719 7720
spec 7025 1165 7026
spec 7721 1051 7722
refl 7714
law 7724
subst 7717 7713 7695 7723 7725
+ 7709 1
= 7727 7019
+ 784 5
+ 7729 1
+ 784 8
= 7730 7731
all 7732
spec 23 61 841
spec 7733 1054 7734
spec 7728 7707 7735
subst 7712 7714 7696 7726 7736
* 5 4320
* 249 4320
+ 7738 7739
* 17 6900
* 760 6900
+ 7741 7742
= 7743 1
+ 7706 7739
+ 7709 7742
= 7746 7727
= 7742 1
+ 553 1058
+ 975 1060
= 7750 1
+ 1165 1058
+ 1235 1060
= 7753 7718
refl 7752
law 7755
subst 7754 1058 1051 1066 7756
+ 1 1060
= 7750 7758
refl 7749
law 7760
subst 7759 553 1165 1371 7761
subst 7751 7752 7707 7757 7762
* 760 8
+ 975 960
= 7764 7765
spec 5092 1 5093
spec 7766 114 7767
subst 7748 7749 7707 7763 7768
refl 7745
law 7770
subst 7747 7739 7707 7769 7771
+ 1 7742
= 7743 7773
= 7741 1
+ 56 1054
+ 66 779
+ 1 779
= 7777 7778
= 67 1575
spec 63 5 841
spec 7780 1 7781
refl 7776
law 7783
subst 7779 56 61 7782 7784
* 114 8
+ 150 362
= 7786 7787
all 7788
spec 71 5 841
spec 7789 1 7790
spec 69 114 7791
subst 7775 7776 7706 7785 7792
refl 7740
law 7794
subst 7774 7738 7706 7793 7795
subst 7744 7745 7708 7772 7796
* 7703 1
+ 67 960
= 7798 7799
* 137 1
+ 362 56
= 7801 7802
all 7803
spec 77 5 841
spec 7804 249 7805
spec 7800 4320 7806
subst 7705 7740 7708 7797 7807
subst 7705 7708 7696 7737 7808
* 7701 115
* 7703 4665
= 7811 7798
refl 7810
law 7813
subst 7812 115 4320 6996 7814
* 1 4665
= 7698 7816
spec 4390 5 4391
refl 7697
law 7819
subst 7817 4804 7701 7818 7820
subst 7700 7810 7702 7815 7821
subst 7700 7702 7696 7809 7822
subst 7699 7697 7696 7823 7820
+ 1165 1054
+ 61 7825
+ 1051 7826
+ 1235 779
+ 1811 7828
+ 1915 7829
= 7830 1
+ 1051 7825
+ 61 7832
+ 1915 7828
+ 1811 7834
= 7835 1812
= 7834 1
+ 1051 1054
+ 1165 7838
+ 1915 779
+ 1235 7840
= 7841 7718
+ 1915 1
+ 1 1915
= 7843 7844
spec 15 1051 841
spec 7845 1054 7846
refl 7839
law 7848
subst 7842 7838 7694 7847 7849
+ 1915 7718
+ 1235 7843
= 7851 7852
+ 1424 8
+ 1424 1
+ 5 7855
= 7854 7856
all 7857
spec 34 1051 841
spec 7858 1165 7859
spec 7853 1054 7860
subst 7837 7839 7695 7850 7861
refl 7833
law 7863
subst 7836 7832 7695 7862 7864
+ 1915 1812
+ 1811 7843
= 7866 7867
spec 7858 61 7859
spec 7868 7825 7869
subst 7831 7833 7696 7865 7870
* 4804 1
+ 1054 7872
+ 1051 7873
+ 1915 7684
= 7875 7843
= 7684 1
+ 61 1165
+ 1054 7878
+ 1811 1235
+ 779 7880
= 7881 1
+ 1054 1165
+ 61 7883
+ 779 1235
+ 1811 7885
= 7886 1812
= 7018 7778
spec 15 1054 841
spec 7888 1165 7889
refl 7884
law 7891
subst 7887 7883 7825 7890 7892
spec 7020 1165 7027
subst 7882 7884 7826 7893 7894
= 7684 7018
= 7683 1
* 7701 1
* 7703 5
= 7899 1
+ 56 553
+ 66 975
= 7902 1
+ 61 553
+ 1811 975
= 7905 1812
refl 7904
law 7907
subst 7906 553 1165 1371 7908
= 7902 5061
refl 7901
law 7911
subst 7910 56 61 7782 7912
subst 7903 7904 7878 7909 7913
spec 7800 1 7806
subst 7900 7901 7878 7914 7915
= 7683 61
refl 7872
law 7918
subst 7917 4804 7701 7818 7919
subst 7897 7898 7878 7916 7920
refl 7873
law 7922
subst 7896 7872 7878 7921 7923
subst 7877 7879 7826 7895 7924
refl 7874
law 7926
subst 7876 7873 7826 7925 7927
+ 1 7684
= 7685 7929
+ 1058 7873
refl 7931
law 7932
subst 7930 1058 1051 1066 7933
subst 7693 7874 7827 7928 7934
subst 7693 7827 7696 7871 7935
subst 7693 7696 7697 7824 7936
subst 7687 115 17 7692 7937
subst 7676 4804 129 7682 7938
mp 7672 7673 7939
intro 7940
mp 7669 841 7941
intro 7942
gen 7943
mp 118 841 7944
intro 7945
dne 7946
mp 7664 841 7947
intro 7948
gen 7949
mp 133 841 7950
intro 7951
dne 7952
intro 7953
intro 7954
gen 7955
gen 7956
gen 7957
gen 7958
mp 160 7660 7959
intro 7960
+ 249 114
+ 7962 1
= 7963 135
imp 7964 86
all 7965
imp 7966 86
+ 760 129
+ 7968 1
= 7969 7962
imp 7970 86
all 7971
imp 7972 86
+ 7962 8
= 7974 135
spec 7971 8 841
+ 7968 18
= 7977 4320
+ 7677 1
= 7977 7979
= 7977 1
+ 114 249
+ 5 7982
+ 1 7983
+ 4804 115
+ 7677 4665
= 1 7986
= 7986 1
+ 7701 4320
+ 7703 6900
= 7990 1
+ 1 7982
+ 5 7992
spec 32 7982 7602
+ 249 4320
+ 5 7995
+ 760 6900
+ 17 7997
= 7998 25
= 7997 1
+ 1 7962
+ 5 7968
= 8002 8
spec 4390 114 4391
refl 8001
law 8005
subst 8003 7962 7982 8004 8006
+ 889 8
+ 5 4518
= 8008 8009
all 8010
spec 34 249 841
spec 8011 1 8012
spec 4280 114 8013
subst 8000 8001 7992 8007 8014
refl 7996
law 8016
subst 7999 7995 7992 8015 8017
+ 7703 1
+ 17 4278
= 8019 8020
spec 7613 249 7614
spec 8021 4320 8022
subst 7991 7996 7993 8018 8023
subst 7991 7993 7984 7994 8024
+ 7701 115
+ 7703 4665
= 8027 8019
refl 8026
law 8029
subst 8028 115 4320 6996 8030
+ 1 4665
= 7986 8032
refl 7985
law 8034
subst 8033 4804 7701 7818 8035
subst 7988 8026 7989 8031 8036
subst 7988 7989 7984 8025 8037
subst 7987 7985 7984 8038 8035
+ 7982 13
+ 129 760
+ 8041 4733
= 8042 1
+ 1 7701
+ 114 8044
+ 5 7703
+ 129 8046
= 8047 1
+ 114 7701
+ 1 8049
+ 129 7703
+ 5 8051
= 8052 8
+ 129 25
= 8054 7610
spec 7059 5 7060
spec 8055 249 8056
refl 8050
law 8058
subst 8053 8049 7983 8057 8059
spec 7055 7701 7061
subst 8048 8050 7984 8060 8061
+ 249 13
+ 114 8063
+ 760 4733
+ 129 8065
= 8066 130
= 8065 1
+ 1 4804
+ 5 7677
= 8070 8
refl 8069
law 8072
subst 8071 4804 7701 7818 8073
spec 4280 5 8013
subst 8068 8069 8044 8074 8075
refl 8064
law 8077
subst 8067 8063 8044 8076 8078
+ 8041 1
+ 129 4278
= 8080 8081
= 4805 7056
all 8083
spec 23 114 841
spec 8084 249 8085
spec 8082 13 8086
subst 8043 8064 8045 8079 8087
subst 8043 8045 7984 8062 8088
+ 7982 8
+ 8041 18
= 8091 8080
refl 8090
law 8093
subst 8092 8 13 4755 8094
+ 1 18
= 7977 8096
refl 7974
law 8098
subst 8097 7962 7982 8004 8099
subst 7981 8090 8040 8095 8100
subst 7981 8040 7984 8089 8101
subst 7981 7984 7985 8039 8102
subst 7980 115 17 7692 8103
subst 7978 4804 129 7682 8104
mp 7975 7976 8105
intro 8106
mp 7973 841 8107
intro 8108
gen 8109
mp 118 841 8110
intro 8111
dne 8112
mp 7967 841 8113
intro 8114
gen 8115
mp 133 841 8116
intro 8117
dne 8118
intro 8119
intro 8120
gen 8121
gen 8122
gen 8123
gen 8124
mp 147 7961 8125
intro 8126
= 7053 17
spec 6180 8 841
+ 249 18
= 8130 1
= 8130 13
= 1 7584
refl 4665
law 8134
subst 8133 4665 114 841 8135
subst 2853 114 4665 8136 5994
+ 1 6900
+ 7584 5
= 1 8139
= 8139 1
+ 17 249
+ 8142 5
= 8143 1
+ 5 3933
spec 32 129 7602
+ 17 4804
= 8147 25
spec 4045 1 4046
refl 7054
law 8150
subst 8148 130 3933 8149 8151
+ 8142 1
+ 17 4043
= 8153 8154
spec 7613 129 7614
spec 8155 1 8156
subst 8144 7054 8145 8152 8157
subst 8144 8145 8138 8146 8158
= 8139 13
spec 4045 5 4046
refl 4793
law 8162
subst 8160 4665 6900 8161 8163
subst 8141 7634 8138 8159 8164
subst 8140 4793 8138 8165 8163
+ 129 13
+ 249 4733
= 8168 1
+ 5 7584
= 8170 8
refl 8032
law 8172
subst 8171 4665 6900 8161 8173
spec 4281 1 4282
spec 7058 5 8175
subst 8169 8032 8138 8174 8176
= 8130 4043
refl 7053
law 8179
subst 8178 8 13 4755 8180
subst 8131 8167 8138 8177 8181
subst 8131 8138 4793 8166 8182
subst 8132 4665 114 8137 8183
subst 8131 115 17 7692 8184
mp 8128 8129 8185
intro 8186
mp 6182 841 8187
intro 8188
gen 8189
mp 118 841 8190
intro 8191
dne 8192
mp 5193 841 8193
intro 8194
gen 8195
mp 118 841 8196
intro 8197
dne 8198
intro 8199
intro 8200
gen 8201
gen 8202
gen 8203
mp 128 8127 8204
intro 8205
= 3852 1
spec 108 0 841
= 5247 1
subst 8209 5 1 841 3854
mp 8207 8208 8210
intro 8211
intro 8212
gen 8213
gen 8214
mp 113 8206 8215
intro 8216
spec 102 1 841
mp 3 8218 3135
intro 8219
gen 8220
mp 105 8217 8221
intro 8222
= 5303 1
spec 97 0 841
mp 8224 8225 5307
intro 8226
gen 8227
mp 100 8223 8228
intro 8229
* 1 0
= 8231 0
spec 92 0 841
mul0 1
law 8234
mp 8232 8233 8235
intro 8236
gen 8237
mp 95 8230 8238
intro 8239
spec 87 51 841
mp 53 8241 6967
intro 8242
gen 8243
mp 90 8240 8244
intro 8245
* 66 195
* 17 223
= 8247 8248
imp 81 8249
all 8250
* 56 0
* 5 8231
= 8252 8253
ind 81
* 66 0
= 8256 1
= 2919 67
= 1 3439
refl 8231
law 8260
subst 8259 8231 0 8235 8261
refl 3439
law 8263
subst 8258 0 8231 8262 8264
= 1 2919
mul0 5
law 8267
subst 8266 3439 0 8268 8264
subst 2563 3439 8253 8265 8269
mul0 56
law 8271
subst 8257 0 8253 8270 8272
mp 8254 8255 8273
* 316 6
= 8275 1
+ 79 66
* 316 5
+ 8278 316
= 8279 1
+ 80 66
* 114 66
+ 8282 316
= 8283 1
+ 56 5
* 17 8285
+ 66 17
* 114 8287
= 8288 362
= 1 6874
mulS 5 1
law 8291
refl 223
law 8293
subst 8290 223 8285 8292 8294
refl 8286
law 8296
subst 8289 8285 223 8295 8297
= 1 8288
* 114 352
+ 8282 362
= 8300 8301
* 129 8
+ 286 585
= 8303 8304
all 8305
spec 71 17 841
spec 8306 56 8307
spec 8302 5 8308
subst 8299 8286 8281 8309 8297
subst 8284 8286 8248 8298 8310
+ 1 316
= 8279 8312
refl 8277
law 8314
subst 8313 79 80 841 8315
subst 8280 8281 8248 8311 8316
mulS 66 1
law 8318
subst 8276 8277 8248 8317 8319
intro 8320
gen 8321
mp 8251 8274 8322
gen 8323
gen 8324
mp 84 8246 8325
intro 8326
* 4765 5
= 8328 1
* 1 18
* 5 4765
= 8331 1
+ 1575 61
+ 1054 1811
= 8334 1
+ 67 61
+ 150 1811
= 8337 330
spec 63 1 841
spec 62 5 8339
refl 8336
law 8341
subst 8338 61 56 8340 8342
= 8334 6965
spec 62 17 8339
refl 8333
law 8346
subst 8344 1575 67 8345 8347
subst 8335 8336 74 8343 8348
* 5 115
+ 1054 56
= 8350 8351
spec 70 17 6974
spec 8352 5 8353
subst 8332 8333 74 8349 8354
* 4765 1
* 1 4765
= 8356 8357
spec 63 18 841
spec 8358 1 8359
subst 8329 8330 74 8355 8360
gen 8361
gen 8362
gen 8363
mp 78 8327 8364
intro 8365
* 17 7116
+ 66 222
= 8367 8368
imp 69 8369
all 8370
* 5 5303
+ 56 3439
= 8372 8373
ind 69
* 17 3852
= 8376 1
= 66 1
+ 56 0
+ 66 0
= 8380 352
refl 8379
law 8382
subst 8381 0 3439 8269 8383
= 1 8380
add0 56
law 8386
subst 8385 8379 56 8387 8383
subst 8378 8379 8373 8384 8388
= 8376 67
refl 8372
law 8391
subst 8390 5303 1 5307 8392
subst 8377 56 8373 8389 8393
mp 8374 8375 8394
* 114 7131
= 8396 1
* 17 9
* 114 7129
= 8399 1
+ 65 17
* 114 18
+ 8402 114
= 8403 1
+ 68 17
+ 316 150
+ 8406 114
= 8407 1
+ 67 17
+ 66 8409
+ 150 114
+ 316 8411
= 8412 317
mulS 17 1
law 8414
subst 6792 222 8409 8415 6794
refl 8410
law 8417
subst 8413 8409 222 8416 8418
+ 8406 1
+ 316 330
= 8420 8421
+ 3194 1
+ 276 8
= 8423 8424
all 8425
spec 23 66 841
spec 8426 67 8427
spec 8422 17 8428
subst 8408 8410 8368 8419 8429
= 8403 4320
refl 8401
law 8432
subst 8431 65 68 841 8433
subst 8404 8405 8368 8430 8434
mulS 17 8
law 8436
subst 8400 8401 8368 8435 8437
= 8396 362
refl 8367
law 8440
subst 8439 7116 9 7134 8441
subst 8397 8398 8368 8438 8442
intro 8443
gen 8444
mp 8371 8395 8445
gen 8446
gen 8447
mp 72 8366 8448
intro 8449
* 195 5
= 223 8451
imp 62 8452
all 8453
= 8231 48
ind 62
= 3439 1
subst 8457 0 48 6002 8235
mp 8455 8456 8458
= 6874 1
= 8287 1
+ 61 5
* 6 17
= 1 8463
spec 59 1 841
spec 58 5 8465
refl 8451
law 8467
subst 8464 8451 8462 8466 8468
= 8287 42
refl 8285
law 8471
subst 8470 56 61 841 8472
subst 8461 8462 8451 8469 8473
subst 8460 8285 8451 8474 8292
intro 8475
gen 8476
mp 8454 8459 8477
gen 8478
mp 64 8450 8479
intro 8480
* 6 195
+ 223 195
= 8482 8483
imp 58 8484
all 8485
+ 8231 0
= 5581 8487
ind 58
= 5585 1
+ 3439 0
= 1 8491
add0 8231
law 8493
refl 8487
law 8495
subst 8492 8487 8231 8494 8496
subst 2563 8231 8487 8497 8262
subst 8490 0 8487 8498 5589
mp 8488 8489 8499
* 170 6
= 8501 1
+ 6208 170
= 8503 1
+ 57 6
+ 66 5
+ 8506 170
= 8507 1
+ 57 5
s 8509
+ 8506 17
s 8511
= 8512 1
+ 8285 1
s 8514
+ 8287 5
s 8516
= 8517 1
+ 8285 195
+ 8287 6
= 8520 7402
refl 8519
law 8522
subst 8521 8285 223 8295 8523
= 1 8520
addS 8285 1
law 8526
subst 8525 8519 8515 8527 8523
subst 8518 8519 8483 8524 8528
= 8512 195
+ 8506 1
+ 352 5
= 8531 8532
+ 3126 1
+ 317 5
= 8534 8535
all 8536
spec 29 56 841
spec 8537 1 8538
spec 8533 5 8539
refl 8510
law 8541
subst 8530 8509 8514 8540 8542
subst 8513 8515 8483 8529 8543
addS 57 5
law 8545
subst 8508 8510 8483 8544 8546
= 8503 7406
subst 8548 55 57 841 5722
subst 8504 8505 8483 8547 8549
mulS 6 1
law 8551
subst 8502 5720 8483 8550 8552
intro 8553
gen 8554
mp 8486 8500 8555
gen 8556
mp 60 8481 8557
intro 8558
= 6963 1
+ 8231 1
+ 3439 5
= 8562 1
= 8562 13
refl 8561
law 8565
subst 8564 8231 0 8235 8566
subst 8563 2 1 3135 8567
mulS 1 0
law 8569
subst 8560 8561 1 8568 8570
gen 8571
mp 54 8559 8572
intro 8573
* 0 195
= 8575 0
imp 49 8576
all 8577
* 0 0
= 8579 0
ind 49
mul0 0
law 8582
mp 8580 8581 8583
* 0 6
= 8585 1
+ 48 0
+ 807 0
= 8588 1
add0 48
law 8590
subst 8589 48 0 841 8591
mulS 0 1
law 8593
subst 8586 8587 0 8592 8594
intro 8595
gen 8596
mp 8578 8584 8597
mp 50 8574 8598
intro 8599
= 115 25
imp 8601 6048
= 130 8
imp 8603 3212
all 8604
spec 40 17 841
spec 8605 5 8606
spec 8602 1 8607
= 137 1
= 4289 1
spec 14 5 5297
subst 8610 13 8 8611 841
subst 8609 42 8 8612 4323
mp 36 8608 8613
intro 8614
gen 8615
gen 8616
gen 8617
mp 47 8600 8618
intro 8619
+ 17 195
= 8621 7116
imp 8622 37
imp 38 8623
all 8624
= 3852 5303
imp 8626 106
ind 38
subst 8209 5303 1 5307 841
subst 293 3852 1 8629 7420
intro 8630
mp 8627 8628 8631
= 7483 9
inj 25 8
law 8634
+ 114 6
= 8636 1
subst 8637 7116 9 7134 841
= 1 8636
addS 17 1
law 8640
refl 8621
law 8642
subst 8639 8621 7483 8641 8643
subst 7486 8621 9 8638 8644
mp 8633 8635 8645
mp 36 841 8646
intro 8647
intro 8648
gen 8649
mp 8625 8632 8650
gen 8651
gen 8652
mp 41 8620 8653
intro 8654
+ 114 18
= 8656 1
+ 4765 5
= 8658 1
+ 4733 1
+ 4859 1
+ 17 115
= 8661 8662
spec 7613 17 7614
spec 8663 1 8664
= 8658 13
spec 4321 5 4322
refl 19
law 8668
subst 8666 18 4733 8667 8669
subst 8659 8660 31 8665 8670
= 1 8658
+ 4765 1
+ 114 25
= 8673 8674
= 4793 7053
all 8676
spec 23 17 841
spec 8677 5 8678
spec 8675 1 8679
subst 8672 19 20 8680 8669
subst 8657 19 31 8671 8681
gen 8682
gen 8683
gen 8684
mp 35 8655 8685
intro 8686
+ 17 13
+ 137 17
= 1 8689
spec 8677 1 8678
spec 7612 5 8691
refl 26
law 8693
subst 8690 26 8688 8692 8694
= 8656 115
refl 20
law 8697
subst 8696 8 13 4755 8698
subst 8657 8688 26 8695 8699
subst 8659 20 26 8700 8680
gen 8701
gen 8702
gen 8703
mp 30 8687 8704
intro 8705
+ 18 195
+ 17 7116
= 8707 8708
imp 21 8709
all 8710
+ 8 0
+ 5 5303
= 8712 8713
ind 21
+ 18 0
= 8716 1
= 18 25
= 1 3852
refl 5303
law 8720
subst 8719 5303 1 5307 8721
refl 8
law 8723
subst 8718 1 5303 8722 8724
add0 8
law 8726
subst 8717 8 8713 8725 8727
mp 8714 8715 8728
+ 4765 6
= 8730 1
s 19
s 8658
= 8733 1
s 20
s 8656
= 8736 1
+ 17 9
+ 114 7129
= 8739 115
refl 8738
law 8741
subst 8740 9 7116 7137 8742
= 1 8739
addS 17 8
law 8745
subst 8744 8738 8735 8746 8742
subst 8737 8738 8708 8743 8747
= 8733 195
refl 8732
law 8750
subst 8749 19 20 841 8751
subst 8734 8735 8708 8748 8752
addS 18 1
law 8754
subst 8731 8732 8708 8753 8755
intro 8756
gen 8757
mp 8711 8729 8758
gen 8759
gen 8760
mp 24 8706 8761
intro 8762
+ 195 5
= 7116 8764
imp 14 8765
all 8766
= 5303 2
ind 14
= 1 4794
refl 2
law 8771
subst 8770 2 1 3135 8772
subst 8207 1 2 8773 5307
mp 8768 8769 8774
s 13
+ 6 17
= 1 8777
spec 11 1 841
spec 10 5 8779
refl 8764
law 8781
subst 8778 8764 8776 8780 8782
= 7129 195
refl 9
law 8785
subst 8784 8 13 841 8786
subst 7130 8776 8764 8783 8787
subst 7414 9 8764 8788 7134
intro 8789
gen 8790
mp 8767 8775 8791
gen 8792
mp 16 8763 8793
intro 8794
+ 6 195
s 7116
= 8796 8797
imp 10 8798
all 8799
+ 195 0
= 8801 5304
ind 10
+ 6 0
= 8804 1
subst 7355 1 5303 8722 7377
add0 195
law 8807
subst 8805 195 5304 8806 8808
mp 8802 8803 8809
+ 170 6
= 8811 1
s 7
s 7415
= 8814 1
s 9
s 7129
= 8817 195
refl 8816
law 8819
subst 8818 9 7116 7137 8820
= 8814 195
refl 8813
law 8823
subst 8822 7 9 841 8824
subst 8815 8816 8797 8821 8825
addS 6 1
law 8827
subst 8812 8813 8797 8826 8828
intro 8829
gen 8830
mp 8800 8810 8831
gen 8832
mp 12 8795 8833
intro 8834
+ 0 195
= 8836 195
imp 3 8837
all 8838
+ 0 0
= 8840 0
ind 3
add0 0
law 8843
mp 8841 8842 8844
+ 0 6
= 8846 1
s 2
s 4794
= 8849 195
refl 8848
law 8851
subst 8850 2 1 841 8852
addS 0 1
law 8854
subst 8847 8848 195 8853 8855
intro 8856
gen 8857
mp 8839 8845 8858
mp 4 8835 8859"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = (n0 * n1)))))) → ((∃ n4 : Nat, ((n0 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))))))))) :=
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
