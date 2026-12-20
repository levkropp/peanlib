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
  peanis_table% "v n3
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n4
* 15 1
= 16 3
imp 17 5
all 18
imp 19 5
imp 8 14
imp 20 21
all 22
imp 23 5
imp 14 24
imp 25 5
imp 26 5
imp 8 27
imp 28 5
imp 29 5
all 30
imp 31 5
all 32
all 33"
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
imp 218 86
all 233
imp 234 86
imp 235 193
all 236
= 56 17
imp 238 86
all 239
imp 240 86
imp 241 241
imp 94 242
all 243
imp 244 86
imp 89 245
imp 246 86
imp 247 86
imp 94 248
imp 249 86
all 250
+ 51 1
= 252 5
imp 253 86
all 254
imp 255 86
imp 256 199
all 257
= 252 6
imp 259 86
all 260
imp 261 86
all 262
s 114
= 7 264
imp 265 86
all 266
imp 267 86
* 264 1
+ 269 5
= 270 17
imp 271 86
all 272
imp 273 86
imp 274 86
imp 268 275
imp 276 86
imp 277 86
all 278
imp 279 86
all 280
all 281
= 7 114
imp 283 86
all 284
imp 285 86
+ 66 1
= 287 114
imp 288 86
imp 286 289
imp 290 86
imp 291 86
all 292
imp 293 86
imp 294 86
all 295
imp 296 86
imp 256 297
all 298
all 299
= 17 0
= 1 114
imp 301 302
= 252 114
imp 304 86
all 305
imp 306 86
* 114 1
+ 308 5
= 309 129
imp 310 86
all 311
imp 312 86
imp 313 86
imp 286 314
imp 315 86
imp 307 316
imp 317 86
imp 303 318
imp 319 86
imp 291 320
all 321
all 322
all 323
all 324
= 5 0
= 1 17
imp 326 327
= 252 17
imp 329 86
all 330
imp 331 86
= 7 17
imp 333 86
all 334
imp 335 86
+ 67 5
= 337 114
imp 338 86
all 339
imp 340 86
imp 341 86
imp 336 342
imp 343 86
imp 332 344
imp 345 86
imp 328 346
imp 347 86
imp 348 86
all 349
imp 350 86
all 351
all 352
imp 175 110
all 354
all 355
= 56 114
imp 357 86
all 358
imp 359 86
= 56 129
imp 361 86
all 362
imp 363 86
imp 360 241
imp 364 365
all 366
imp 367 86
imp 241 368
imp 369 86
imp 370 86
imp 360 371
imp 372 86
imp 364 241
imp 360 374
all 375
imp 376 86
imp 360 377
imp 378 86
imp 379 86
imp 241 380
imp 381 86
imp 373 382
all 383
all 384
all 385
= 308 17
imp 387 86
all 388
imp 389 86
= 308 18
imp 391 86
all 392
imp 393 86
= 308 5
imp 395 86
all 396
imp 397 86
imp 394 398
imp 390 399
all 400
all 401
all 402
imp 394 390
imp 398 404
all 405
all 406
all 407
+ 17 150
+ 0 308
= 409 410
imp 411 86
all 412
imp 413 86
imp 414 86
all 415
imp 416 86
= 67 5
imp 418 86
all 419
imp 420 86
imp 417 421
all 422
all 423
v n5
* 425 5
+ 129 426
* 425 1
+ 114 428
= 427 429
imp 430 86
all 431
imp 432 86
imp 433 86
all 434
imp 435 86
+ 114 426
+ 17 428
= 437 438
imp 439 86
all 440
imp 441 86
imp 442 86
all 443
imp 444 86
= 427 438
imp 446 86
all 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 445 452
imp 436 453
all 454
all 455
all 456
all 457
* 129 5
+ 114 459
* 129 1
+ 17 461
= 460 462
imp 463 86
all 464
imp 465 86
imp 466 86
all 467
imp 468 86
+ 17 459
+ 114 461
= 470 471
imp 472 86
all 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 469 478
all 479
all 480
all 481
= 461 114
imp 483 86
all 484
imp 485 86
imp 469 445
imp 486 487
all 488
all 489
all 490
all 491
imp 421 417
all 493
all 494
= 56 425
imp 496 86
all 497
imp 498 86
imp 499 241
imp 364 500
all 501
imp 502 86
imp 364 503
imp 504 86
imp 505 86
imp 360 506
imp 507 86
imp 360 500
all 509
imp 510 86
imp 364 511
imp 512 86
imp 513 86
imp 241 514
imp 515 86
imp 508 516
imp 436 517
all 518
all 519
all 520
all 521
imp 301 326
= 7 129
imp 524 86
all 525
imp 526 86
* 114 17
+ 528 1
= 529 129
imp 530 86
imp 527 531
imp 532 86
imp 533 86
all 534
imp 535 86
imp 307 536
imp 537 86
imp 523 538
imp 539 86
imp 291 540
all 541
all 542
all 543
all 544
imp 326 193
imp 332 294
imp 547 86
imp 546 548
imp 549 86
imp 550 86
all 551
imp 552 86
all 553
all 554
imp 202 336
all 556
all 557
s 129
+ 559 1
s 425
= 560 561
imp 562 86
all 563
imp 564 86
* 559 5
+ 566 114
= 567 425
* 559 1
+ 569 17
= 570 425
imp 571 206
imp 568 572
imp 565 573
all 574
all 575
all 576
all 577
all 578
all 579
+ 264 1
= 581 425
imp 582 86
all 583
imp 584 86
* 129 114
+ 586 17
= 587 425
imp 588 86
imp 585 589
imp 590 86
= 7 425
imp 592 86
all 593
imp 594 86
+ 459 1
= 596 425
imp 597 86
imp 595 598
imp 599 86
= 114 5
= 17 1
imp 602 86
imp 601 603
imp 604 86
imp 600 605
imp 591 606
all 607
all 608
all 609
all 610
all 611
all 612
imp 320 291
imp 540 614
imp 307 615
all 616
all 617
all 618
all 619
imp 320 288
imp 540 621
all 622
all 623
all 624
all 625
+ 129 308
= 409 627
imp 628 86
all 629
imp 630 86
imp 631 86
all 632
imp 633 86
imp 348 634
all 635
all 636
all 637
= 114 0
= 5 17
imp 639 640
= 252 129
imp 642 86
all 643
imp 644 86
= 171 129
imp 646 86
all 647
imp 648 86
+ 461 17
= 650 114
imp 651 86
all 652
imp 653 86
imp 654 86
imp 649 655
imp 656 86
imp 645 657
imp 658 86
imp 641 659
imp 660 86
imp 499 374
all 662
imp 663 86
imp 360 664
imp 665 86
imp 666 86
imp 364 667
imp 668 86
imp 516 669
imp 661 670
all 671
all 672
all 673
all 674
= 25 114
imp 676 86
all 677
imp 678 86
imp 373 86
all 680
imp 681 86
imp 679 682
all 683
all 684
all 685
all 682
all 687
imp 301 193
+ 150 1
= 690 129
imp 691 86
imp 527 692
imp 693 86
imp 694 86
all 695
imp 696 86
imp 307 697
imp 698 86
imp 689 699
imp 700 86
imp 701 106
imp 540 702
all 703
all 704
all 705
all 706
= 690 17
imp 708 86
imp 527 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 307 714
imp 715 86
imp 689 716
imp 717 86
imp 718 418
imp 390 719
all 720
all 721
all 722
= 308 66
imp 724 86
all 725
imp 726 86
imp 390 727
all 728
all 729
all 730
imp 421 398
imp 390 732
all 733
all 734
all 735
* 528 1
= 737 150
imp 738 86
all 739
imp 740 86
imp 421 741
all 742
all 743
all 744
imp 301 86
imp 741 421
imp 746 747
all 748
all 749
all 750
= 308 425
imp 752 86
all 753
imp 754 86
= 308 129
imp 756 86
all 757
imp 758 86
v n6
= 56 760
imp 761 86
all 762
imp 763 86
imp 499 364
imp 764 765
all 766
imp 767 86
imp 759 768
imp 769 86
imp 770 86
imp 755 771
imp 772 86
* 17 425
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
= 252 0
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
= 67 129
imp 823 86
all 824
imp 825 86
= 67 114
imp 827 86
all 828
imp 829 86
imp 364 360
imp 499 831
all 832
imp 833 86
imp 830 834
imp 835 86
imp 836 86
imp 826 837
imp 838 86
= 287 586
imp 840 86
imp 286 841
imp 842 86
imp 843 86
all 844
imp 845 86
imp 332 846
imp 847 86
imp 546 848
imp 849 86
= 461 5
imp 851 86
all 852
imp 853 86
= 428 5
imp 855 86
all 856
imp 857 86
imp 854 421
imp 858 859
all 860
imp 861 86
imp 398 862
imp 863 86
imp 864 86
imp 854 865
imp 866 86
imp 850 867
imp 839 868
all 869
all 870
all 871
all 872
imp 499 365
all 874
imp 875 86
imp 241 876
imp 877 86
imp 878 86
imp 364 879
imp 880 86
imp 881 86
all 882
imp 883 86
hyp
spec 687 5 885
spec 884 1 886
imp 867 86
all 888
imp 889 86
imp 850 86
all 891
* 425 129
= 287 893
imp 894 86
imp 286 895
imp 896 86
imp 897 86
all 898
imp 899 86
imp 332 900
imp 901 86
imp 546 902
imp 903 86
imp 904 86
all 905
imp 906 86
spec 554 66 885
spec 907 1 908
* 760 1
= 910 5
imp 911 86
all 912
imp 913 86
imp 858 421
imp 914 915
all 916
imp 917 86
imp 854 918
imp 919 86
imp 920 86
imp 858 921
imp 922 86
imp 923 86
all 924
imp 925 86
spec 924 1 885
= 690 893
imp 928 86
imp 527 929
imp 930 86
imp 931 86
all 932
imp 933 86
imp 307 934
imp 935 86
imp 689 936
imp 937 86
imp 938 923
imp 773 939
= 67 760
imp 941 86
all 942
imp 943 86
= 67 425
imp 945 86
all 946
imp 947 86
v n7
= 56 949
imp 950 86
all 951
imp 952 86
imp 764 360
imp 953 954
all 955
imp 956 86
imp 948 957
imp 958 86
imp 959 86
imp 944 960
imp 961 86
* 760 425
= 287 963
imp 964 86
imp 286 965
imp 966 86
imp 967 86
all 968
imp 969 86
imp 332 970
imp 971 86
imp 546 972
imp 973 86
* 949 1
= 975 5
imp 976 86
all 977
imp 978 86
imp 914 421
imp 979 980
all 981
imp 982 86
imp 858 983
imp 984 86
imp 985 86
imp 914 986
imp 987 86
imp 974 988
imp 962 989
all 990
= 67 949
imp 992 86
all 993
imp 994 86
v n8
= 56 996
imp 997 86
all 998
imp 999 86
imp 1000 831
all 1001
imp 1002 86
imp 830 1003
imp 1004 86
imp 1005 86
imp 995 1006
imp 1007 86
* 949 114
= 287 1009
imp 1010 86
imp 286 1011
imp 1012 86
imp 1013 86
all 1014
imp 1015 86
imp 332 1016
imp 1017 86
imp 546 1018
imp 1019 86
* 996 1
= 1021 5
imp 1022 86
all 1023
imp 1024 86
imp 1025 859
all 1026
imp 1027 86
imp 398 1028
imp 1029 86
imp 1030 86
imp 979 1031
imp 1032 86
imp 1020 1033
imp 1008 1034
all 1035
all 1036
spec 872 114 885
spec 1037 17 1038
spec 991 5 1039
spec 940 1 1040
mp 839 1041 885
mp 850 1042 885
mp 867 927 1043
intro 1044
mp 926 885 1045
intro 1046
gen 1047
mp 892 909 1048
intro 1049
dne 1050
mp 890 885 1051
intro 1052
gen 1053
mp 681 887 1054
intro 1055
dne 1056
gen 1057
gen 1058
intro 1059
imp 326 86
mp 836 885 885
intro 1062
intro 1063
mp 838 885 1064
intro 1065
dne 1066
mp 830 885 885
intro 1068
intro 1069
mp 835 1067 1070
intro 1071
dne 1072
= 428 17
imp 1074 86
all 1075
imp 1076 86
spec 1075 1 885
= 114 195
imp 1079 86
all 1080
spec 200 17 885
mp 746 1082 885
= 426 17
* 426 195
= 1085 222
* 760 17
* 1087 195
* 114 195
= 1088 1089
= 1087 114
imp 1090 1091
* 1009 195
= 1093 223
= 1009 5
imp 1094 1095
all 1096
spec 231 426 885
spec 1097 17 1098
spec 1092 1 1099
* 1087 1
= 1101 308
* 1087 129
= 1103 1
* 425 150
* 760 148
= 1106 1
= 963 1
* 1 129
= 461 1109
spec 63 114 885
spec 1110 17 1111
= 1 586
imp 639 301
+ 586 1
= 1115 963
imp 1116 86
imp 595 1117
imp 1118 86
imp 1119 86
all 1120
imp 1121 86
imp 645 1122
imp 1123 86
imp 1114 1124
imp 1125 86
= 461 963
imp 1127 86
all 1128
imp 1129 86
* 949 760
= 428 1131
imp 1132 86
all 1133
imp 1134 86
= 129 0
imp 1136 193
= 252 425
imp 1138 86
all 1139
imp 1140 86
= 7 760
imp 1142 86
all 1143
imp 1144 86
+ 426 1
= 1146 1131
imp 1147 86
imp 1145 1148
imp 1149 86
imp 1150 86
all 1151
imp 1152 86
imp 1141 1153
imp 1154 86
imp 1137 1155
imp 1156 86
imp 1157 1127
imp 1135 1158
= 910 17
imp 1160 86
all 1161
imp 1162 86
= 425 0
imp 1164 193
= 252 760
imp 1166 86
all 1167
imp 1168 86
= 7 949
imp 1170 86
all 1171
imp 1172 86
* 760 5
+ 1174 1
= 1175 17
imp 1176 86
imp 1173 1177
imp 1178 86
imp 1179 86
all 1180
imp 1181 86
imp 1169 1182
imp 1183 86
imp 1165 1184
imp 1185 86
imp 1186 855
imp 1163 1187
all 1188
spec 722 114 885
spec 1189 893 1190
spec 1159 17 1191
= 461 760
imp 1193 86
all 1194
imp 1195 86
= 428 949
imp 1197 86
all 1198
imp 1199 86
* 949 5
= 428 1201
imp 1202 86
all 1203
imp 1204 86
imp 1200 1205
= 910 66
imp 1207 86
all 1208
imp 1209 86
imp 1163 1210
all 1211
spec 730 114 885
spec 1212 425 1213
spec 1206 129 1214
= 461 425
imp 1216 86
all 1217
imp 1218 86
imp 764 499
imp 953 1220
all 1221
imp 1222 86
imp 1219 1223
imp 1224 86
imp 1225 86
imp 1196 1226
mp 1196 885 885
intro 1228
intro 1229
mp 1227 885 1230
intro 1231
dne 1232
mp 1196 1215 1233
mp 1130 1192 1234
mp 1126 1235 885
refl 528
law 1237
subst 1113 528 893 1236 1238
subst 1108 528 784 1112 1239
= 1106 910
refl 1105
law 1242
subst 1241 150 129 885 1243
subst 1107 893 784 1240 1244
* 114 425
* 5 1246
= 1 1106
* 5 114
* 425 1249
* 760 779
= 1251 1
* 425 114
* 5 1253
* 760 129
* 17 1255
= 1256 67
* 1 760
= 910 1258
spec 63 425 885
spec 1259 114 1260
refl 1254
law 1262
subst 1257 1253 1246 1261 1263
* 5 425
* 1265 114
* 17 760
* 1267 1
* 17 910
= 1268 1269
* 150 1
* 114 56
= 1271 1272
all 1273
spec 83 5 885
spec 1274 425 1275
spec 1270 114 1276
* 426 114
= 1103 1109
spec 1259 5 1260
refl 1278
law 1281
subst 1279 426 1265 1280 1282
= 1 1103
* 760 67
= 1101 1285
* 1201 1
* 949 56
= 1287 1288
all 1289
spec 83 425 885
spec 1290 5 1291
spec 1286 114 1292
subst 1284 1278 1250 1293 1282
subst 1252 1278 1266 1283 1294
subst 1252 1266 1254 1277 1295
subst 1252 1254 1247 1264 1296
spec 1110 5 1111
subst 1241 150 1249 1298 1243
subst 1107 1250 1247 1297 1299
subst 1248 1105 1247 1300 1243
* 1267 129
= 1302 1
subst 1303 1254 1247 1264 1277
subst 1104 1266 1247 1304 1283
subst 1104 1247 1105 1301 1305
subst 1104 1105 784 1245 1306
subst 1102 114 195 885 1307
mp 1086 1100 1308
mp 1084 885 1309
intro 1310
gen 1311
mp 1081 1083 1312
intro 1313
dne 1314
mp 851 1078 1315
intro 1316
mp 1077 885 1317
intro 1318
gen 1319
mp 829 1073 1320
intro 1321
dne 1322
mp 854 885 1323
mp 826 885 885
intro 1325
intro 1326
mp 838 885 1327
intro 1328
dne 1329
= 461 17
imp 1331 86
all 1332
imp 1333 86
spec 1332 1 885
= 459 17
* 459 195
= 1337 222
* 425 17
* 1339 195
= 1340 1089
= 1339 114
imp 1341 1342
* 760 114
* 1344 195
= 1345 223
= 1344 5
imp 1346 1347
all 1348
spec 231 459 885
spec 1349 17 1350
spec 1343 1 1351
* 1339 1
= 1353 308
* 1339 129
= 1355 1
* 150 129
* 148 425
= 1358 1
* 1 425
= 1358 1360
refl 1357
law 1362
subst 1361 150 425 885 1363
subst 1359 893 784 1240 1364
* 114 129
* 5 1366
= 1 1358
* 1249 129
* 779 1
* 17 461
= 1370 1371
spec 1274 114 1275
spec 1372 129 1373
subst 1361 150 1249 1298 1363
subst 1359 1369 1367 1374 1375
subst 1368 1357 1367 1376 1363
* 5 129
* 1378 114
* 774 129
= 1380 1
* 5 586
* 17 893
= 1383 67
= 428 1360
spec 63 129 885
spec 1385 114 1386
refl 1382
law 1388
subst 1384 586 1366 1387 1389
* 774 1
* 17 428
= 1391 1392
spec 1274 129 1275
spec 1393 114 1394
subst 1381 1382 1367 1390 1395
= 1355 1109
spec 1385 5 1386
* 459 114
refl 1399
law 1400
subst 1397 459 1378 1398 1401
subst 1356 1379 1367 1396 1402
subst 1356 1367 1357 1377 1403
subst 1356 1357 784 1365 1404
subst 1354 114 195 885 1405
mp 1338 1352 1406
mp 1336 885 1407
intro 1408
gen 1409
mp 1081 1083 1410
intro 1411
dne 1412
mp 395 1335 1413
intro 1414
mp 1334 885 1415
intro 1416
gen 1417
mp 825 1330 1418
intro 1419
dne 1420
mp 398 885 1421
= 428 1378
imp 1423 86
all 1424
= 428 1265
imp 1426 86
all 1427
imp 1428 86
* 5 760
= 428 1430
imp 1431 86
all 1432
imp 1433 86
imp 1227 86
= 428 760
imp 1436 86
all 1437
imp 1438 86
imp 953 764
imp 1000 1440
all 1441
imp 1442 86
imp 1439 1443
imp 1444 86
imp 1445 86
imp 1200 1446
imp 1447 86
* 17 949
= 56 1449
imp 1450 86
all 1451
imp 1452 86
= 56 1267
imp 1454 86
all 1455
imp 1456 86
imp 1457 778
imp 1453 1458
imp 1448 1459
= 910 996
imp 1461 86
all 1462
imp 1463 86
= 910 949
imp 1465 86
all 1466
imp 1467 86
v n9
= 56 1469
imp 1470 86
all 1471
imp 1472 86
imp 1000 953
imp 1473 1474
all 1475
imp 1476 86
imp 1468 1477
imp 1478 86
imp 1479 86
imp 1464 1480
imp 1481 86
* 17 996
= 56 1483
imp 1484 86
all 1485
imp 1486 86
imp 1453 1457
imp 1487 1488
imp 1482 1489
all 1490
= 308 1469
imp 1492 86
all 1493
imp 1494 86
= 308 996
imp 1496 86
all 1497
imp 1498 86
v n10
= 56 1500
imp 1501 86
all 1502
imp 1503 86
imp 1473 364
imp 1504 1505
all 1506
imp 1507 86
imp 1499 1508
imp 1509 86
imp 1510 86
imp 1495 1511
imp 1512 86
* 17 1469
= 56 1514
imp 1515 86
all 1516
imp 1517 86
imp 1487 788
imp 1518 1519
imp 1513 1520
all 1521
all 1522
= 308 1500
imp 1524 86
all 1525
imp 1526 86
v n11
= 56 1528
imp 1529 86
all 1530
imp 1531 86
imp 1532 765
all 1533
imp 1534 86
imp 759 1535
imp 1536 86
imp 1537 86
imp 1527 1538
imp 1539 86
* 17 1500
= 56 1541
imp 1542 86
all 1543
imp 1544 86
imp 1545 789
imp 1540 1546
all 1547
all 1548
all 1549
spec 795 425 885
spec 1550 129 1551
spec 1523 114 1552
spec 1491 1 1553
spec 1460 129 1554
mp 1435 1555 885
spec 1259 1 1260
= 1 1174
refl 428
law 1559
subst 1558 428 5 885 1560
subst 602 428 1360 1557 1561
subst 914 5 1360 1562 885
mp 1434 1556 1563
spec 1427 1 885
spec 1385 1 1386
mp 1110 1565 1566
intro 1567
mp 1429 1564 1568
spec 484 1 885
= 425 195
imp 1571 86
all 1572
imp 1136 86
spec 200 129 885
mp 1574 1575 885
= 459 114
= 1337 1089
* 129 195
= 1340 1579
= 1339 129
imp 1580 1581
spec 1349 114 1350
spec 1582 1 1583
= 1353 461
* 1339 760
= 1586 1
* 893 5
* 963 17
= 1589 1
* 1131 5
* 996 949
* 1592 17
= 1593 1
* 949 1174
* 949 17
* 996 1596
= 1597 1
* 949 774
* 114 760
* 996 1600
= 1601 1
* 1596 425
* 996 114
* 1604 760
= 1605 1258
refl 1603
law 1607
subst 1606 1596 114 885 1608
* 425 949
* 17 1610
= 1 1605
= 1605 1
* 1449 425
* 114 996
* 1615 760
= 1616 1
* 949 425
* 17 1618
* 996 760
* 114 1620
= 1621 308
* 1 996
= 1021 1623
spec 63 949 885
spec 1624 425 1625
refl 1619
law 1627
subst 1622 1618 1610 1626 1628
* 1615 1
* 114 1021
= 1630 1631
* 459 1
* 129 56
= 1633 1634
all 1635
spec 83 17 885
spec 1636 949 1637
spec 1632 425 1638
subst 1617 1619 1611 1629 1639
spec 1624 17 1625
subst 1606 1596 1449 1641 1608
subst 1613 1614 1611 1640 1642
subst 1612 1603 1611 1643 1608
* 1604 1
* 996 308
= 1645 1646
* 1469 5
* 1648 1
* 1469 56
= 1649 1650
all 1651
spec 83 949 885
spec 1652 17 1653
spec 1647 425 1654
subst 1612 1603 1599 1655 1608
subst 1602 1603 1614 1642 1656
subst 1602 1614 1619 1639 1657
subst 1602 1619 1611 1629 1658
subst 1602 1611 1603 1644 1659
subst 1602 1603 1246 1609 1660
= 1597 1021
refl 1595
law 1663
subst 1662 1174 774 885 1664
subst 1598 1599 1246 1661 1665
* 760 949
* 5 1667
= 1 1597
* 949 1430
* 996 1449
= 1671 1
* 5 1131
* 17 1592
= 1674 67
spec 1624 760 1625
refl 1673
law 1677
subst 1675 1131 1667 1676 1678
* 5 949
* 1680 760
* 1483 1
* 17 1021
= 1682 1683
spec 1274 949 1275
spec 1684 760 1685
* 1201 760
* 996 17
* 1688 949
* 1 949
= 1689 1690
spec 1624 5 1625
refl 1687
law 1693
subst 1691 1201 1680 1692 1694
= 1 1689
* 1688 1
* 996 67
= 1697 1698
spec 1652 5 1653
spec 1699 760 1700
subst 1696 1687 1670 1701 1694
subst 1672 1687 1681 1695 1702
subst 1672 1681 1673 1686 1703
subst 1672 1673 1668 1679 1704
= 975 1690
spec 63 760 885
spec 1706 5 1707
subst 1662 1174 1430 1708 1664
subst 1598 1670 1668 1705 1709
subst 1669 1595 1668 1710 1664
* 1667 5
* 949 996
* 1713 17
= 1714 1
* 760 1680
* 949 1483
= 1717 1
* 1430 949
* 1449 1
* 17 975
= 1720 1721
spec 1274 760 1275
spec 1722 949 1723
* 1174 949
* 1596 996
= 1726 1623
refl 1725
law 1728
subst 1727 1174 1430 1708 1729
= 1 1726
* 1596 1
* 949 67
= 1732 1733
* 996 5
* 1735 1
* 996 56
= 1736 1737
all 1738
spec 83 760 885
spec 1739 5 1740
spec 1734 949 1741
subst 1731 1725 1716 1742 1729
subst 1718 1725 1719 1730 1743
subst 1718 1719 1668 1724 1744
* 760 1201
* 949 1688
= 1747 975
refl 1746
law 1749
subst 1748 1201 1680 1692 1750
* 1713 1
* 949 1021
= 1752 1753
spec 1739 949 1740
spec 1754 5 1755
subst 1715 1746 1716 1751 1756
subst 1715 1716 1668 1745 1757
* 1 17
= 1593 1759
refl 1591
law 1761
subst 1760 1131 1667 1676 1762
subst 1594 1712 1668 1758 1763
subst 1594 1668 1595 1711 1764
subst 1594 1595 1246 1666 1765
= 1589 1759
imp 1164 1136
+ 963 1
= 1769 1592
imp 1770 86
imp 1173 1771
imp 1772 86
imp 1773 86
all 1774
imp 1775 86
imp 1169 1776
imp 1777 86
imp 1768 1778
imp 1779 86
= 910 1592
imp 1781 86
all 1782
imp 1783 86
* 1469 996
= 975 1785
imp 1786 86
all 1787
imp 1788 86
= 760 0
imp 1790 193
= 252 949
imp 1792 86
all 1793
imp 1794 86
= 7 996
imp 1796 86
all 1797
imp 1798 86
+ 1201 1
= 1800 1785
imp 1801 86
imp 1799 1802
imp 1803 86
imp 1804 86
all 1805
imp 1806 86
imp 1795 1807
imp 1808 86
imp 1791 1809
imp 1810 86
imp 1811 1781
imp 1789 1812
= 1021 17
imp 1814 86
all 1815
imp 1816 86
= 949 0
imp 1818 193
= 252 996
imp 1820 86
all 1821
imp 1822 86
= 7 1469
imp 1824 86
all 1825
imp 1826 86
+ 1735 1
= 1828 17
imp 1829 86
imp 1827 1830
imp 1831 86
imp 1832 86
all 1833
imp 1834 86
imp 1823 1835
imp 1836 86
imp 1819 1837
imp 1838 86
imp 1839 976
imp 1817 1840
all 1841
spec 722 425 885
spec 1842 1131 1843
spec 1813 129 1844
= 975 1469
imp 1846 86
all 1847
imp 1848 86
= 975 1648
imp 1850 86
all 1851
imp 1852 86
imp 1849 1853
= 1021 66
imp 1855 86
all 1856
imp 1857 86
imp 1817 1858
all 1859
spec 730 425 885
spec 1860 949 1861
spec 1854 760 1862
mp 1464 885 885
intro 1864
intro 1865
mp 1481 885 1866
intro 1867
dne 1868
mp 1464 1863 1869
mp 1784 1845 1870
mp 1780 1871 885
refl 1588
law 1873
subst 1767 893 1131 1872 1874
subst 1590 1591 1246 1766 1875
* 129 425
* 5 1877
= 1 1589
* 1877 5
* 425 760
* 1881 17
= 1882 1
* 129 1265
* 425 1267
= 1885 1
* 1378 425
spec 1393 425 1394
* 459 425
= 1586 1258
refl 1889
law 1891
subst 1890 459 1378 1398 1892
= 1 1586
* 425 67
= 1353 1895
* 1174 1
* 760 56
= 1897 1898
all 1899
spec 83 129 885
spec 1900 5 1901
spec 1896 425 1902
subst 1894 1889 1884 1903 1892
subst 1886 1889 1887 1893 1904
subst 1886 1887 1878 1888 1905
* 129 426
* 425 1087
= 1908 428
refl 1907
law 1910
subst 1909 426 1265 1280 1911
* 1881 1
* 425 910
= 1913 1914
spec 1900 425 1901
spec 1915 5 1916
subst 1883 1907 1884 1912 1917
subst 1883 1884 1878 1906 1918
spec 1259 129 1260
subst 1767 893 1877 1920 1874
subst 1590 1880 1878 1919 1921
subst 1879 1588 1878 1922 1874
subst 1587 1887 1878 1888 1893
subst 1587 1878 1588 1923 1924
subst 1587 1588 1246 1876 1925
subst 1585 425 195 885 1926
mp 1578 1584 1927
mp 1577 885 1928
intro 1929
gen 1930
mp 1573 1576 1931
intro 1932
dne 1933
mp 387 1570 1934
intro 1935
mp 486 885 1936
intro 1937
gen 1938
mp 1425 1569 1939
intro 1940
dne 1941
mp 390 885 1942
intro 1943
gen 1944
mp 857 885 1945
intro 1946
dne 1947
intro 1948
intro 1949
gen 1950
mp 861 1422 1951
intro 1952
mp 864 1324 1953
intro 1954
mp 867 885 1955
intro 1956
= 1 5
= 808 586
imp 1959 86
imp 806 1960
imp 1961 86
imp 1962 86
all 1963
imp 1964 86
imp 802 1965
imp 1966 86
imp 798 1967
imp 1968 86
= 808 893
imp 1970 86
imp 806 1971
imp 1972 86
imp 1973 86
all 1974
imp 1975 86
imp 802 1976
imp 1977 86
imp 798 1978
imp 1979 86
imp 1980 193
spec 821 528 885
spec 1981 1 1982
imp 193 326
* 5 17
+ 1985 1
= 1986 893
imp 1987 86
imp 336 1988
imp 1989 86
imp 1990 86
all 1991
imp 1992 86
imp 256 1993
imp 1994 86
imp 1984 1995
imp 1996 86
subst 1997 5 0 885 885
mp 1969 1983 1998
refl 1
law 2000
subst 1958 1 0 1999 2001
= 308 0
imp 2003 86
all 2004
imp 2005 86
= 48 5
imp 2007 86
all 2008
imp 2009 86
imp 854 2010
imp 858 2011
all 2012
imp 2013 86
imp 2006 2014
imp 2015 86
= 461 0
imp 2017 86
all 2018
imp 2019 86
spec 94 114 885
mp 2020 885 2021
spec 94 17 885
mp 2006 885 2023
imp 914 854
imp 1196 2025
imp 421 858
imp 1077 2027
all 2028
spec 735 17 885
spec 2029 129 2030
spec 2026 1 2031
mp 755 885 885
intro 2033
intro 2034
mp 772 885 2035
intro 2036
dne 2037
mp 755 2032 2038
mp 858 2039 885
subst 241 17 0 885 2040
intro 2041
intro 2042
gen 2043
mp 2013 2024 2044
intro 2045
mp 2016 2022 2046
intro 2047
subst 923 0 1 2002 2048
mp 867 885 2049
intro 2050
mp 1061 1957 2051
intro 2052
dne 2053
intro 2054
intro 2055
gen 2056
gen 2057
gen 2058
gen 2059
mp 873 1060 2060
intro 2061
mp 798 885 885
intro 2063
intro 2064
mp 818 885 2065
intro 2066
dne 2067
refl 0
law 2069
mp 797 2068 2070
intro 2071
gen 2072
gen 2073
mp 822 2062 2074
intro 2075
= 56 1600
imp 2077 86
all 2078
imp 2079 86
= 56 1246
imp 2081 86
all 2082
imp 2083 86
* 129 949
= 56 2085
imp 2086 86
all 2087
imp 2088 86
* 129 760
= 56 2090
imp 2091 86
all 2092
imp 2093 86
imp 2094 241
imp 2089 2095
all 2096
imp 2097 86
imp 2084 2098
imp 2099 86
imp 2100 86
imp 2080 2101
imp 2102 86
imp 2103 86
all 2104
* 425 996
= 56 2106
imp 2107 86
all 2108
imp 2109 86
imp 2110 365
all 2111
imp 2112 86
imp 241 2113
imp 2114 86
imp 2115 86
imp 2089 2116
imp 2117 86
imp 2118 86
all 2119
imp 2120 86
spec 687 1378 885
spec 2121 1249 2122
= 67 1366
imp 2124 86
all 2125
imp 2126 86
= 308 1246
imp 2128 86
all 2129
imp 2130 86
= 308 1600
imp 2132 86
all 2133
imp 2134 86
mp 2100 885 885
intro 2136
intro 2137
mp 2102 885 2138
intro 2139
dne 2140
mp 2097 885 885
intro 2142
intro 2143
mp 2099 2141 2144
intro 2145
dne 2146
spec 2096 17 2147
= 774 774
spec 2133 425 885
refl 774
law 2151
mp 2149 2150 2152
intro 2153
mp 2135 2148 2154
= 779 779
spec 2129 129 885
refl 779
law 2158
mp 2156 2157 2159
intro 2160
mp 2131 2155 2161
= 308 1877
imp 2163 86
all 2164
imp 2165 86
= 67 1877
imp 2167 86
all 2168
imp 2169 86
imp 398 854
imp 486 2171
spec 2029 5 2030
spec 2172 1366 2173
= 308 2090
imp 2175 86
all 2176
imp 2177 86
= 308 2085
imp 2179 86
all 2180
imp 2181 86
= 56 1610
imp 2183 86
all 2184
imp 2185 86
imp 2186 360
imp 2110 2187
= 67 2090
imp 2189 86
all 2190
imp 2191 86
all 2188
imp 2193 86
imp 2192 2194
= 67 2085
imp 2196 86
all 2197
imp 2198 86
imp 2195 86
imp 2200 86
imp 2199 2201
mp 2200 885 885
intro 2203
intro 2204
mp 2202 885 2205
intro 2206
dne 2207
mp 2193 885 885
intro 2209
intro 2210
mp 2195 2208 2211
intro 2212
dne 2213
spec 2188 17 2214
mp 2182 2215 885
mp 2178 2216 885
mp 390 2174 2217
= 56 1881
imp 2219 86
all 2220
imp 2221 86
= 1353 426
imp 2223 86
all 2224
imp 2225 86
imp 421 2226
= 1101 1174
imp 2228 86
all 2229
imp 2230 86
imp 421 2231
all 2232
spec 744 114 885
spec 2233 1 2234
spec 2227 129 2235
mp 1445 885 885
intro 2237
intro 2238
mp 1447 885 2239
intro 2240
dne 2241
mp 1442 885 885
intro 2243
intro 2244
mp 1444 2242 2245
intro 2246
dne 2247
spec 1441 1 2248
= 1633 2085
imp 2250 86
all 2251
imp 2252 86
imp 639 86
imp 2226 421
imp 1574 2255
imp 1164 86
imp 2231 421
imp 2257 2258
all 2259
spec 750 114 885
spec 2260 1 2261
spec 2256 760 2262
mp 2254 2263 885
= 1 459
refl 308
law 2266
subst 2265 308 5 885 2267
mp 2199 885 885
intro 2269
intro 2270
mp 2202 885 2271
intro 2272
dne 2273
subst 2110 5 308 2268 2274
mp 2253 2264 2275
mp 953 2249 2276
= 1633 2090
imp 2278 86
all 2279
imp 2280 86
spec 2256 425 2262
mp 2254 2282 885
mp 2192 885 885
intro 2284
intro 2285
mp 2195 2208 2286
intro 2287
dne 2288
subst 2186 5 308 2268 2289
mp 2281 2283 2290
mp 764 2277 2291
mp 499 2236 2292
subst 2222 308 5 885 2293
mp 2170 2218 2294
mp 2166 885 2295
intro 2296
gen 2297
mp 397 2162 2298
intro 2299
dne 2300
mp 2127 885 2301
intro 2302
gen 2303
mp 2105 2123 2304
intro 2305
dne 2306
mp 788 885 2307
intro 2308
= 1 784
* 1 114
= 2311 0
refl 5
law 2313
subst 327 5 0 885 2314
spec 49 17 885
subst 2312 0 5 2315 2316
refl 1985
law 2318
subst 2310 1985 0 2317 2319
spec 94 1 885
subst 421 0 1985 2320 2321
mp 788 885 2322
intro 2323
mp 1061 2309 2324
intro 2325
dne 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
gen 2333
gen 2334
mp 796 2076 2335
intro 2336
spec 388 1 885
= 129 195
imp 2339 86
all 2340
spec 200 114 885
mp 2254 2342 885
= 150 17
* 150 195
= 2345 222
* 148 195
= 2347 1089
= 148 114
imp 2348 2349
* 1253 195
= 2351 223
= 1253 5
imp 2352 2353
all 2354
spec 231 150 885
spec 2355 17 2356
spec 2350 1 2357
* 148 1
= 2359 308
* 586 5
* 893 17
= 2362 1
spec 1385 17 1386
subst 2363 148 779 2364 885
= 1 2362
* 1366 5
* 1877 17
= 2368 1
* 114 1378
* 129 774
= 2371 1
* 129 67
= 2359 2373
* 426 1
* 425 56
= 2375 2376
all 2377
spec 83 114 885
spec 2378 5 2379
spec 2374 129 2380
subst 1368 1357 2370 2381 1363
subst 2372 1357 1369 1375 2382
subst 2372 1369 1367 1374 2383
* 114 459
* 129 1339
= 2386 461
refl 2385
law 2388
subst 2387 459 1378 1398 2389
* 1877 1
* 129 428
= 2391 2392
spec 2378 129 2379
spec 2393 5 2394
subst 2369 2385 2370 2390 2395
subst 2369 2370 1367 2384 2396
= 2362 1759
refl 2361
law 2399
subst 2398 586 1366 1387 2400
subst 2363 2367 1367 2397 2401
subst 2366 2361 1367 2402 2400
subst 1359 1367 2361 2403 1376
subst 1359 2361 779 2365 2404
subst 2360 129 195 885 2405
mp 2346 2358 2406
mp 2344 885 2407
intro 2408
gen 2409
mp 2341 2343 2410
intro 2411
dne 2412
mp 418 2338 2413
intro 2414
mp 390 885 2415
intro 2416
gen 2417
mp 740 885 2418
intro 2419
dne 2420
intro 2421
intro 2422
gen 2423
gen 2424
gen 2425
mp 751 2337 2426
intro 2427
* 586 1
= 2429 148
imp 2430 86
all 2431
imp 2432 86
spec 2431 1 885
= 2361 1
* 114 67
* 129 150
= 2437 461
refl 2436
law 2439
subst 2438 67 5 885 2440
* 1 784
= 1 2437
= 2437 1
* 114 1759
* 129 1249
= 2446 1
* 1 528
= 1382 56
refl 2448
law 2450
subst 2449 528 784 1112 2451
* 2311 17
* 1378 1
* 5 461
= 2454 2455
spec 83 1 885
spec 82 114 2457
spec 2456 17 2458
* 308 17
= 1399 2311
spec 1110 1 1111
refl 2460
law 2463
subst 2461 308 2311 2462 2464
= 1 1399
spec 2378 1 2379
spec 1635 17 2467
subst 2466 2460 2445 2468 2464
subst 2447 2460 2453 2465 2469
subst 2447 2453 2448 2459 2470
subst 2447 2448 2442 2452 2471
= 308 2311
spec 63 17 885
spec 2473 1 2474
subst 2438 67 1759 2475 2440
subst 2444 2445 2442 2472 2476
subst 2443 2436 2442 2477 2440
* 784 1
= 2367 1
* 17 2311
= 2370 1
* 1759 114
* 1249 1
* 5 308
= 2484 2485
spec 82 17 2457
spec 2486 114 2487
* 67 114
= 1357 1109
refl 2489
law 2491
subst 2490 67 1759 2475 2492
= 1 1357
spec 1636 1 1637
spec 1273 114 2495
subst 2494 2489 2481 2496 2492
subst 2482 2489 2483 2493 2497
subst 2482 2483 2442 2488 2498
* 17 308
= 2385 308
refl 2500
law 2502
subst 2501 308 2311 2462 2503
* 1366 1
* 114 461
= 2505 2506
spec 1636 114 1637
spec 2507 1 2508
subst 2480 2500 2481 2504 2509
subst 2480 2481 2442 2499 2510
= 2361 61
refl 737
law 2513
subst 2512 528 784 1112 2514
subst 2435 2479 2442 2511 2515
subst 2435 2442 2436 2478 2516
subst 2435 2436 150 2441 2517
mp 738 2434 2518
intro 2519
mp 2433 885 2520
intro 2521
gen 2522
mp 420 885 2523
intro 2524
dne 2525
intro 2526
gen 2527
gen 2528
gen 2529
mp 745 2428 2530
intro 2531
= 428 114
imp 2533 86
all 2534
imp 2535 86
= 1634 17
spec 2534 56 885
* 425 66
= 2539 1
* 1339 5
= 2541 1
= 2541 61
refl 1633
law 2544
subst 2543 459 114 885 2545
subst 2542 308 17 885 2546
= 1 2541
spec 1896 1 1902
subst 2548 1633 1634 2549 2545
subst 2540 1633 17 2547 2550
mp 2537 2538 2551
intro 2552
mp 2536 885 2553
intro 2554
gen 2555
mp 389 885 2556
intro 2557
dne 2558
mp 1334 885 2559
intro 2560
gen 2561
mp 389 885 2562
intro 2563
dne 2564
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
mp 736 2532 2570
intro 2571
= 461 528
imp 2573 86
all 2574
imp 2575 86
* 114 61
= 2577 66
spec 2574 61 885
* 129 1985
= 2580 1
* 308 5
* 459 17
= 2583 1759
refl 2582
law 2585
subst 2584 308 17 885 2586
= 1 2583
spec 1635 5 2467
subst 2588 2582 2577 2589 2586
subst 2581 2582 66 2587 2590
mp 2578 2579 2591
intro 2592
mp 2576 885 2593
intro 2594
gen 2595
mp 389 885 2596
intro 2597
dne 2598
intro 2599
gen 2600
gen 2601
gen 2602
mp 731 2572 2603
intro 2604
= 148 1
= 148 461
imp 639 193
= 596 114
imp 2609 86
imp 595 2610
imp 2611 86
imp 2612 86
all 2613
imp 2614 86
imp 645 2615
imp 2616 86
imp 2608 2617
imp 2618 86
imp 639 326
= 149 114
imp 2621 86
imp 595 2622
imp 2623 86
imp 2624 86
all 2625
imp 2626 86
imp 645 2627
imp 2628 86
imp 2620 2629
imp 2630 86
imp 1136 301
+ 1253 1
= 2633 129
imp 2634 86
imp 1145 2635
imp 2636 86
imp 2637 86
all 2638
imp 2639 86
imp 1141 2640
imp 2641 86
imp 2632 2642
imp 2643 86
= 1146 129
imp 2645 86
imp 1145 2646
imp 2647 86
imp 2648 86
all 2649
imp 2650 86
imp 1141 2651
imp 2652 86
imp 1137 2653
imp 2654 86
imp 2655 602
imp 2644 2656
imp 1164 326
+ 1087 1
= 2659 425
imp 2660 86
imp 1173 2661
imp 2662 86
imp 2663 86
all 2664
imp 2665 86
imp 1169 2666
imp 2667 86
imp 2658 2668
imp 2669 86
= 1175 425
imp 2671 86
imp 1173 2672
imp 2673 86
imp 2674 86
all 2675
imp 2676 86
imp 1169 2677
imp 2678 86
imp 1165 2679
imp 2680 86
imp 2681 106
imp 2670 2682
all 2683
= 529 760
imp 2685 86
imp 527 2686
imp 2687 86
imp 2688 86
all 2689
imp 2690 86
imp 307 2691
imp 2692 86
imp 523 2693
imp 2694 86
= 690 760
imp 2696 86
imp 527 2697
imp 2698 86
imp 2699 86
all 2700
imp 2701 86
imp 307 2702
imp 2703 86
imp 689 2704
imp 2705 86
imp 2706 106
imp 2695 2707
all 2708
all 2709
spec 706 17 885
spec 2710 114 2711
spec 2684 5 2712
spec 2657 1 2713
mp 2631 2714 885
+ 308 0
= 2716 17
imp 2717 86
imp 645 2718
imp 2719 86
imp 1136 326
+ 1339 1
= 2722 129
imp 2723 86
imp 1145 2724
imp 2725 86
imp 2726 86
all 2727
imp 2728 86
imp 1141 2729
imp 2730 86
imp 2721 2731
imp 2732 86
imp 2612 2733
imp 2648 2670
all 2735
= 287 425
imp 2737 86
imp 286 2738
imp 2739 86
imp 2740 2695
all 2741
all 2742
spec 544 17 885
spec 2743 114 2744
spec 2736 1 2745
spec 2734 0 2746
= 0 114
imp 2748 86
= 2 129
imp 2750 86
all 2751
imp 2752 86
= 0 1
imp 2754 86
imp 2755 256
imp 104 2756
spec 212 0 885
spec 2757 114 2758
spec 104 114 885
mp 2753 2759 2760
subst 193 0 114 885 2070
mp 639 885 2762
intro 2763
mp 2749 2761 2764
mp 645 885 2765
+ 459 0
= 2767 1
subst 2265 308 2311 2462 2267
+ 2311 0
add0 2311
law 2771
+ 1 0
= 2767 2773
refl 2716
law 2775
subst 2774 308 2311 2462 2776
subst 2768 2770 2311 2772 2777
subst 2768 2311 308 2769 2778
subst 2768 308 17 885 2779
mp 2717 2766 2780
intro 2781
mp 2720 2747 2782
mp 2619 2715 2783
refl 150
law 2785
subst 2607 5 1 2784 2786
subst 2606 308 17 885 2787
mp 2344 885 2788
intro 2789
* 0 17
= 2791 1
= 807 1
= 807 61
= 1 129
refl 114
law 2796
subst 2795 114 0 885 2797
refl 48
law 2799
subst 2794 0 114 2798 2800
subst 2793 308 17 885 2801
= 1 807
spec 49 1 885
subst 2803 48 0 2804 2800
spec 49 5 885
subst 2792 0 48 2805 2806
subst 2792 48 17 2802 2807
= 148 1759
subst 2809 114 0 885 2786
subst 2606 807 17 2808 2810
mp 2344 885 2811
intro 2812
mp 2254 2790 2813
intro 2814
dne 2815
mp 2344 885 2816
intro 2817
gen 2818
mp 389 885 2819
intro 2820
dne 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
mp 723 2605 2827
intro 2828
mp 537 885 885
intro 2830
intro 2831
mp 539 885 2832
intro 2833
dne 2834
= 0 17
imp 2836 86
= 2 114
imp 2838 86
all 2839
imp 2840 86
spec 2757 17 2758
spec 104 17 885
mp 2841 2842 2843
subst 193 0 17 885 2070
mp 301 885 2845
intro 2846
mp 2837 2844 2847
mp 307 2835 2848
= 149 425
imp 2850 86
imp 595 2851
imp 2852 86
imp 2853 86
all 2854
imp 2855 86
imp 645 2856
imp 2857 86
imp 2620 2858
mp 2857 885 885
intro 2860
intro 2861
mp 2859 885 2862
intro 2863
dne 2864
mp 645 2865 2765
= 114 17
imp 2867 189
= 171 425
imp 2869 86
all 2870
imp 2871 86
+ 586 5
= 2873 425
imp 2874 86
imp 2872 2875
imp 2876 86
= 581 760
imp 2878 86
all 2879
imp 2880 86
+ 893 17
= 2882 760
imp 2883 86
imp 2881 2884
imp 2885 86
= 2633 760
imp 2887 86
imp 1145 2888
imp 2889 86
= 129 114
imp 2891 603
imp 2892 86
imp 2890 2893
imp 2886 2894
= 560 949
imp 2896 86
all 2897
imp 2898 86
+ 963 114
= 2900 949
imp 2901 86
imp 2899 2902
imp 2903 86
= 1175 949
imp 2905 86
imp 1173 2906
imp 2907 86
= 425 5
= 114 1
imp 2910 86
imp 2909 2911
imp 2912 86
imp 2908 2913
imp 2904 2914
all 2915
= 581 996
imp 2917 86
all 2918
imp 2919 86
+ 1131 17
= 2921 996
imp 2922 86
imp 2920 2923
imp 2924 86
= 1800 996
imp 2926 86
imp 1799 2927
imp 2928 86
= 760 5
imp 2930 603
imp 2931 86
imp 2929 2932
imp 2925 2933
all 2934
all 2935
= 581 1469
imp 2937 86
all 2938
imp 2939 86
+ 1604 17
= 2941 1469
imp 2942 86
imp 2940 2943
imp 2944 86
= 1828 1469
imp 2946 86
imp 1827 2947
imp 2948 86
imp 2949 605
imp 2945 2950
all 2951
all 2952
all 2953
= 587 1500
imp 2955 86
imp 585 2956
imp 2957 86
= 596 1500
imp 2959 86
imp 595 2960
imp 2961 86
imp 2962 605
imp 2958 2963
all 2964
all 2965
all 2966
all 2967
spec 612 425 885
spec 2968 129 2969
spec 2954 114 2970
spec 2936 5 2971
spec 2916 17 2972
spec 2895 1 2973
mp 2877 2974 885
mp 2853 2975 885
mp 2867 885 885
intro 2977
intro 2978
mp 2868 2976 2979
intro 2980
dne 2981
intro 2982
mp 2850 885 885
intro 2984
intro 2985
mp 2852 885 2986
intro 2987
dne 2988
mp 2850 2983 2989
intro 2990
mp 595 885 885
intro 2992
intro 2993
mp 2852 885 2994
intro 2995
dne 2996
mp 595 2991 2997
intro 2998
mp 2853 2999 885
mp 2867 885 3000
intro 3001
gen 3002
mp 2855 2866 3003
intro 3004
dne 3005
intro 3006
mp 530 885 885
intro 3008
intro 3009
mp 532 885 3010
intro 3011
dne 3012
mp 530 3007 3013
intro 3014
mp 527 885 885
intro 3016
intro 3017
mp 532 885 3018
intro 3019
dne 3020
mp 527 3015 3021
intro 3022
mp 533 3023 885
mp 37 885 3024
intro 3025
gen 3026
mp 535 2849 3027
intro 3028
dne 3029
mp 106 885 3030
intro 3031
mp 689 885 885
intro 3033
intro 3034
mp 700 885 3035
intro 3036
dne 3037
mp 301 3038 885
subst 1958 1 0 3039 2001
mp 523 885 885
intro 3041
intro 3042
mp 539 885 3043
intro 3044
dne 3045
mp 301 3046 885
subst 602 0 1 3040 3047
mp 106 885 3048
intro 3049
mp 746 3032 3050
intro 3051
dne 3052
intro 3053
intro 3054
gen 3055
gen 3056
gen 3057
gen 3058
mp 707 2829 3059
intro 3060
= 25 17
imp 3062 86
all 3063
imp 3064 86
= 115 114
imp 3066 86
all 3067
imp 3068 86
imp 3069 884
= 25 129
imp 3071 86
all 3072
imp 3073 86
imp 3074 682
all 3075
spec 685 5 885
spec 3076 5 3077
spec 3070 1 3078
spec 99 5 885
mp 3065 3079 3080
gen 3081
gen 3082
mp 688 3061 3083
intro 3084
= 25 264
imp 3086 86
all 3087
imp 3088 86
imp 3089 682
all 3090
all 3091
imp 685 3092
all 3093
= 25 0
imp 3095 86
all 3096
imp 3097 86
imp 3098 682
all 3099
all 3100
ind 685
imp 360 242
all 3103
imp 3104 86
imp 89 3105
imp 3106 86
imp 3107 86
imp 241 3108
imp 3109 86
spec 680 1 885
= 67 17
imp 3112 86
all 3113
imp 3114 86
imp 360 360
imp 241 3116
all 3117
imp 3118 86
imp 3115 3119
imp 3120 86
imp 3121 86
imp 421 3122
imp 3123 86
spec 236 5 885
mp 3098 3125 885
subst 327 5 0 3126 2314
spec 250 1 885
subst 3124 0 5 3127 3128
mp 3110 3111 3129
intro 3130
intro 3131
gen 3132
gen 3133
mp 3101 3102 3134
imp 301 1958
= 309 17
imp 3137 86
all 3138
imp 3139 86
imp 3140 86
imp 286 3141
imp 3142 86
imp 307 3143
imp 3144 86
imp 3136 3145
imp 3146 86
imp 3147 86
all 3148
spec 352 1 885
spec 351 5 3150
imp 669 86
all 3152
imp 3153 86
imp 516 86
all 3155
= 8 129
imp 3157 86
all 3158
imp 3159 86
= 25 425
imp 3161 86
all 3162
imp 3163 86
imp 3164 682
= 25 760
imp 3166 86
all 3167
imp 3168 86
imp 3169 682
all 3170
spec 3171 1 885
spec 3165 17 3172
= 7 559
imp 3174 86
all 3175
imp 3176 86
spec 355 1 885
spec 354 114 3178
= 115 559
imp 3180 86
all 3181
imp 3182 86
= 130 5
imp 3184 86
all 3185
imp 3186 86
imp 3187 188
imp 649 3188
= 581 17
imp 3190 86
all 3191
imp 3192 86
= 581 5
imp 3194 86
all 3195
imp 3196 86
imp 110 3197
imp 3193 3198
all 3199
spec 127 195 885
spec 3200 17 3201
spec 3189 264 3202
mp 3144 885 885
intro 3204
intro 3205
mp 3146 885 3206
intro 3207
dne 3208
mp 307 3209 2848
mp 286 885 885
intro 3211
intro 3212
mp 3142 3210 3213
intro 3214
dne 3215
mp 286 3203 3216
mp 3183 3217 885
mp 3177 3179 3218
mp 3160 3173 3219
imp 764 500
all 3221
imp 3222 86
imp 364 3223
imp 3224 86
imp 3225 86
imp 499 3226
imp 3227 86
imp 3228 86
all 3229
imp 3230 86
spec 3229 1 885
= 17 114
imp 1136 3233
+ 428 114
= 3235 129
imp 3236 86
all 3237
imp 3238 86
imp 3239 86
imp 585 3240
imp 3241 86
imp 1141 3242
imp 3243 86
imp 3234 3244
imp 3245 86
imp 764 241
imp 364 3247
all 3248
imp 3249 86
imp 499 3250
imp 3251 86
imp 3252 86
imp 360 3253
imp 3254 86
imp 3255 3228
imp 3246 3256
= 5 129
imp 1164 3258
= 171 760
imp 3260 86
all 3261
imp 3262 86
+ 910 17
= 3264 425
imp 3265 86
all 3266
imp 3267 86
imp 3268 86
imp 3263 3269
imp 3270 86
imp 1169 3271
imp 3272 86
imp 3259 3273
imp 3274 86
imp 953 241
imp 360 3276
all 3277
imp 3278 86
imp 764 3279
imp 3280 86
imp 3281 86
imp 241 3282
imp 3283 86
imp 953 3247
all 3285
imp 3286 86
imp 499 3287
imp 3288 86
imp 3289 86
imp 764 3290
imp 3291 86
imp 3284 3292
imp 3275 3293
all 3294
imp 1790 640
= 171 949
imp 3297 86
all 3298
imp 3299 86
+ 975 17
= 3301 114
imp 3302 86
all 3303
imp 3304 86
imp 3305 86
imp 3300 3306
imp 3307 86
imp 1795 3308
imp 3309 86
imp 3296 3310
imp 3311 86
imp 1000 241
imp 360 3313
all 3314
imp 3315 86
imp 953 3316
imp 3317 86
imp 3318 86
imp 241 3319
imp 3320 86
imp 1000 374
all 3322
imp 3323 86
imp 360 3324
imp 3325 86
imp 3326 86
imp 953 3327
imp 3328 86
imp 3321 3329
imp 3312 3330
all 3331
all 3332
spec 674 114 885
spec 3333 17 3334
spec 3295 5 3335
spec 3257 1 3336
mp 661 3337 885
mp 516 3338 885
mp 669 3232 3339
intro 3340
mp 3231 885 3341
intro 3342
gen 3343
mp 3156 3220 3344
intro 3345
dne 3346
mp 3154 885 3347
intro 3348
gen 3349
mp 3149 3151 3350
intro 3351
dne 3352
mp 682 885 3353
intro 3354
subst 3124 0 5 2315 3128
mp 3110 3111 3356
intro 3357
mp 682 885 3358
intro 3359
mp 1061 3355 3360
intro 3361
dne 3362
intro 3363
gen 3364
gen 3365
intro 3366
gen 3367
mp 3094 3135 3368
mp 686 3085 3369
intro 3370
imp 499 3247
all 3372
imp 3373 86
imp 499 3374
imp 3375 86
imp 3376 86
imp 364 3377
imp 3378 86
imp 3379 3228
imp 764 365
all 3381
imp 3382 86
imp 241 3383
imp 3384 86
imp 3385 86
imp 499 3386
imp 3387 86
imp 360 3247
all 3389
imp 3390 86
imp 499 3391
imp 3392 86
imp 3393 86
imp 241 3394
imp 3395 86
imp 3388 3396
all 3397
spec 385 17 885
spec 3398 114 3399
spec 3380 1 3400
+ 129 428
= 437 3402
imp 3403 86
all 3404
imp 3405 86
imp 3406 86
all 3407
imp 3408 86
+ 129 1174
+ 425 910
= 3410 3411
imp 3412 86
all 3413
imp 3414 86
imp 3415 86
all 3416
imp 3417 86
imp 3255 3379
imp 3418 3419
+ 425 1201
+ 114 975
= 3421 3422
imp 3423 86
all 3424
imp 3425 86
imp 3426 86
all 3427
imp 3428 86
imp 499 3276
all 3430
imp 3431 86
imp 764 3432
imp 3433 86
imp 3434 86
imp 364 3435
imp 3436 86
imp 3437 3284
imp 3429 3438
all 3439
+ 129 1735
+ 114 1021
= 3441 3442
imp 3443 86
all 3444
imp 3445 86
imp 3446 86
all 3447
imp 3448 86
imp 364 3313
all 3450
imp 3451 86
imp 953 3452
imp 3453 86
imp 3454 86
imp 360 3455
imp 3456 86
imp 3457 3321
imp 3449 3458
all 3459
all 3460
spec 521 114 885
spec 3461 5 3462
spec 3440 17 3463
spec 3420 1 3464
imp 1136 302
+ 428 5
= 3467 129
imp 3468 86
all 3469
imp 3470 86
imp 3471 86
imp 595 3472
imp 3473 86
imp 1141 3474
imp 3475 86
imp 3466 3476
imp 3477 86
+ 17 1174
= 3479 3411
imp 3480 86
all 3481
imp 3482 86
imp 3483 86
all 3484
imp 3485 86
imp 3478 3486
imp 326 2795
= 337 425
imp 3489 86
all 3490
imp 3491 86
imp 3492 86
imp 336 3493
imp 3494 86
imp 332 3495
imp 3496 86
imp 3488 3497
imp 3498 86
+ 760 308
= 409 3500
imp 3501 86
all 3502
imp 3503 86
imp 3504 86
all 3505
imp 3506 86
imp 3499 3507
all 3508
spec 637 17 885
spec 3509 114 3510
spec 3487 5 3511
mp 661 3512 885
mp 3409 3465 3513
mp 516 3514 885
mp 508 3401 3515
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 675 3371 3522
intro 3523
imp 701 86
all 3525
imp 2740 86
all 3527
imp 3528 86
imp 332 3529
imp 3530 86
imp 546 3531
imp 3532 86
imp 3533 86
all 3534
imp 3535 86
spec 554 17 885
spec 3536 5 3537
+ 425 461
= 460 3539
imp 3540 86
all 3541
imp 3542 86
imp 3543 86
all 3544
imp 3545 86
spec 3544 1 885
+ 5 67
* 17 0
+ 114 3549
= 3548 3550
spec 629 0 885
= 409 1
+ 150 17
= 3554 1
* 114 0
+ 129 3556
= 1 3557
= 3557 1
+ 114 0
add0 114
law 3561
= 3557 130
mul0 17
law 3564
refl 3550
law 3566
subst 3563 3549 0 3565 3567
subst 3559 3560 114 3562 3568
subst 3558 3550 114 3569 3567
= 5 114
imp 301 3571
= 171 114
imp 3573 86
all 3574
imp 3575 86
+ 308 17
= 3577 129
imp 3578 86
all 3579
imp 3580 86
imp 3581 86
imp 3576 3582
imp 3583 86
imp 307 3584
imp 3585 86
imp 3572 3586
imp 3587 86
imp 2859 86
imp 639 2795
+ 461 5
= 3591 425
imp 3592 86
all 3593
imp 3594 86
imp 3595 86
imp 527 3596
imp 3597 86
imp 645 3598
imp 3599 86
imp 3590 3600
imp 3601 86
imp 3602 691
imp 3589 3603
= 2722 760
imp 3605 86
imp 1145 3606
imp 3607 86
imp 3608 86
all 3609
imp 3610 86
imp 1141 3611
imp 3612 86
imp 2721 3613
imp 3614 86
= 1 425
imp 1136 3616
= 3467 760
imp 3618 86
all 3619
imp 3620 86
imp 3621 86
imp 595 3622
imp 3623 86
imp 1141 3624
imp 3625 86
imp 3617 3626
imp 3627 86
imp 3628 597
imp 3615 3629
all 3630
= 529 949
imp 3632 86
imp 527 3633
imp 3634 86
imp 3635 86
all 3636
imp 3637 86
imp 307 3638
imp 3639 86
imp 523 3640
imp 3641 86
= 1 760
imp 301 3643
= 309 949
imp 3645 86
all 3646
imp 3647 86
imp 3648 86
imp 286 3649
imp 3650 86
imp 307 3651
imp 3652 86
imp 3644 3653
imp 3654 86
= 287 760
imp 3655 3656
imp 3642 3657
all 3658
all 3659
spec 625 114 885
spec 3660 17 3661
spec 3631 1 3662
spec 3604 5 3663
mp 701 3664 885
mp 3588 3665 885
subst 3555 114 3550 3570 3666
+ 1759 5
= 1 3554
= 3554 42
refl 337
law 3671
subst 3670 67 1759 2475 3672
subst 3669 337 3668 3673 3672
+ 5 1759
= 25 42
spec 15 5 885
spec 3676 1759 3677
= 409 25
refl 3548
law 3680
subst 3679 67 1759 2475 3681
subst 3553 3675 3668 3678 3682
subst 3553 3668 337 3674 3683
subst 3553 337 3550 3667 3684
mp 3551 3552 3685
intro 3686
mp 631 3547 3687
intro 3688
mp 3546 885 3689
intro 3690
gen 3691
mp 3526 3538 3692
intro 3693
dne 3694
intro 3695
gen 3696
gen 3697
gen 3698
mp 638 3524 3699
intro 3700
= 1115 425
imp 3702 86
imp 595 3703
imp 3704 86
imp 3705 86
all 3706
imp 3707 86
imp 645 3708
imp 3709 86
imp 1114 3710
imp 3711 86
imp 3602 533
imp 3712 3713
imp 645 3714
imp 3628 600
imp 3615 3716
imp 1141 3717
all 3718
imp 3656 86
imp 286 3720
imp 3721 86
imp 3655 3722
imp 3642 3723
imp 307 3724
all 3725
all 3726
spec 619 114 885
spec 3727 17 3728
spec 3719 5 3729
spec 3715 1 3730
mp 307 3731 2848
mp 540 3732 885
mp 320 3733 885
mp 288 885 885
intro 3735
intro 3736
mp 290 3734 3737
intro 3738
dne 3739
mp 288 885 3740
intro 3741
+ 528 5
= 3743 1
mp 303 885 885
intro 3745
intro 3746
mp 319 885 3747
intro 3748
dne 3749
mp 301 3750 885
spec 3 1 885
= 3743 13
= 528 1
= 528 1759
refl 66
law 3756
subst 3755 17 0 885 3757
subst 3754 807 0 2806 3758
refl 287
law 3760
subst 3753 66 0 3759 3761
subst 3744 2 1 3752 3762
subst 3744 1 114 3751 3763
mp 288 885 3764
intro 3765
mp 746 3742 3766
intro 3767
dne 3768
intro 3769
intro 3770
gen 3771
gen 3772
gen 3773
gen 3774
mp 626 3701 3775
intro 3776
mp 307 2835 885
= 3743 129
imp 3779 86
imp 649 3780
imp 3781 86
= 650 425
imp 3783 86
all 3784
imp 3785 86
imp 3786 86
imp 649 3787
imp 3788 86
imp 585 3784
imp 3790 86
+ 893 1
= 3792 760
imp 3793 86
imp 1145 3794
imp 3795 86
imp 640 86
imp 2910 3797
= 1146 760
imp 3799 86
imp 1145 3800
imp 3801 86
= 129 5
imp 3803 603
imp 3804 86
imp 3802 3805
imp 2886 3806
spec 2916 1 2972
spec 3807 17 3808
mp 2877 3809 885
mp 3791 3810 885
mp 640 885 885
intro 3812
intro 3813
mp 3798 3811 3814
intro 3815
dne 3816
subst 3796 5 17 3817 885
intro 3818
mp 585 885 885
mp 3783 3820 885
intro 3821
mp 3791 3819 3822
mp 591 885 3823
intro 3824
gen 3825
mp 3785 885 3826
intro 3827
dne 3828
intro 3829
mp 3786 885 885
intro 3831
intro 3832
mp 3788 885 3833
intro 3834
dne 3835
mp 3786 3830 3836
intro 3837
mp 649 885 885
intro 3839
intro 3840
mp 3788 885 3841
intro 3842
dne 3843
mp 649 3838 3844
intro 3845
imp 639 3258
imp 645 3789
imp 3848 86
imp 3847 3849
mp 3848 885 885
intro 3851
intro 3852
mp 3850 885 3853
intro 3854
dne 3855
mp 645 3856 885
mp 3789 3846 3857
intro 3858
mp 530 3859 3013
intro 3860
mp 527 3861 3021
intro 3862
mp 533 3863 885
mp 3782 885 3864
intro 3865
gen 3866
mp 535 3778 3867
intro 3868
dne 3869
intro 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 620 3777 3877
intro 3878
spec 257 129 885
= 252 264
imp 3881 86
all 3882
imp 3883 86
= 252 559
imp 3885 86
all 3886
imp 3887 86
= 560 5
imp 3889 86
all 3890
imp 3891 86
imp 3892 256
imp 3888 3893
imp 110 256
imp 332 3895
all 3896
spec 127 51 885
spec 3897 170 3898
spec 3894 129 3899
imp 104 262
spec 177 0 885
spec 3901 17 3902
mp 2841 3903 2843
mp 3884 3900 3904
intro 3820
intro 3906
mp 590 885 3907
intro 3908
dne 3909
mp 585 3905 3910
mp 1141 3880 3911
= 129 17
imp 601 86
imp 3913 3914
imp 3915 86
= 560 6
imp 3917 86
all 3918
imp 3919 86
* 195 129
+ 3921 114
= 3922 760
imp 3923 86
imp 3920 3924
imp 3925 86
* 195 17
+ 3927 5
= 3928 760
imp 3929 86
imp 175 3930
imp 3931 86
= 115 425
imp 3933 86
all 3934
imp 3935 86
+ 425 1
= 3937 114
imp 3938 86
all 3939
imp 3940 86
+ 760 1
= 3942 5
imp 3943 86
all 3944
imp 3945 86
= 8 760
imp 3947 86
all 3948
imp 3949 86
= 425 1
imp 3950 3951
imp 3946 3952
spec 216 129 885
spec 3953 17 3954
= 581 170
imp 3956 86
all 3957
imp 3958 86
* 6 114
+ 3960 17
= 3961 949
+ 55 129
= 3963 949
imp 3964 3160
imp 3962 3965
imp 3959 3966
= 560 264
imp 3968 86
all 3969
imp 3970 86
* 170 5
+ 3972 114
= 3973 996
* 170 1
+ 3975 425
= 3976 996
imp 3977 206
imp 3974 3978
imp 3971 3979
all 3980
+ 561 1
= 3982 559
imp 3983 86
all 3984
imp 3985 86
* 264 5
+ 3987 129
= 3988 1469
+ 269 17
= 3990 1469
imp 3991 206
imp 3989 3992
imp 3986 3993
all 3994
all 3995
= 567 1500
= 570 1500
imp 3998 206
imp 3997 3999
imp 565 4000
all 4001
all 4002
all 4003
= 567 1528
= 570 1528
imp 4006 206
imp 4005 4007
imp 565 4008
all 4009
all 4010
all 4011
all 4012
spec 579 760 885
spec 4013 1 4014
spec 4004 5 4015
spec 3996 114 4016
spec 3981 17 4017
spec 3967 129 4018
mp 175 4019 885
mp 3929 4020 885
mp 3923 4021 885
mp 3941 3955 4022
= 3982 170
imp 4024 86
all 4025
imp 4026 86
* 6 425
+ 4028 129
= 4029 949
+ 55 17
= 4031 949
imp 4032 3950
imp 4030 4033
imp 4027 4034
s 760
+ 4036 1
= 4037 264
imp 4038 86
all 4039
imp 4040 86
+ 3972 425
= 4042 996
+ 3975 114
= 4044 996
imp 4045 206
imp 4043 4046
imp 4041 4047
all 4048
s 949
+ 4050 1
= 4051 559
imp 4052 86
all 4053
imp 4054 86
+ 3987 760
= 4056 1469
imp 4057 3992
imp 4055 4058
all 4059
all 4060
spec 4004 114 4015
spec 4061 5 4062
spec 4049 129 4063
spec 4035 17 4064
mp 3920 4065 885
mp 3923 4066 885
mp 3929 4067 885
mp 3936 4023 4068
mp 3913 885 4069
+ 3921 5
= 3922 4071
+ 1 129
= 4073 42
imp 4074 3913
+ 1 425
= 4076 13
imp 4077 2909
all 4078
spec 46 114 885
spec 4079 5 4080
spec 4075 3921 4081
= 4029 1
= 949 1
= 3961 4031
refl 129
law 4086
subst 3616 129 17 4069 4087
refl 3928
law 4089
subst 4085 17 129 4088 4090
= 1 3961
subst 4092 3928 760 885 4090
subst 4084 3928 4071 4091 4093
subst 4083 760 4071 4094 885
mp 4072 4082 4095
mp 601 4070 4096
intro 4097
intro 4098
mp 3929 885 885
intro 4100
intro 4101
mp 3931 885 4102
intro 4103
dne 4104
mp 3929 4099 4105
intro 4106
mp 175 885 885
intro 4108
intro 4109
mp 3931 885 4110
intro 4111
dne 4112
mp 175 4107 4113
intro 4114
+ 2311 17
= 4116 949
imp 4117 86
imp 3197 4118
imp 4119 86
subst 4120 425 195 885 885
mp 3932 4115 4121
intro 4122
mp 3923 885 885
intro 4124
intro 4125
mp 3925 885 4126
intro 4127
dne 4128
mp 3923 4123 4129
intro 4130
mp 3920 885 885
intro 4132
intro 4133
mp 3925 885 4134
intro 4135
dne 4136
mp 3920 4131 4137
intro 4138
= 3982 5
imp 4140 86
all 4141
imp 4142 86
+ 1360 129
= 4144 949
imp 4145 86
imp 4143 4146
imp 4147 86
subst 4148 425 195 885 885
mp 3926 4139 4149
mp 3916 885 4150
intro 4151
gen 4152
mp 1573 3912 4153
intro 4154
dne 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
gen 4162
gen 4163
mp 613 3879 4164
intro 4165
* 561 17
+ 4167 129
s 4168
+ 4169 1
= 4170 4168
imp 4171 86
all 4172
imp 4173 86
spec 183 567 885
* 561 5
+ 4176 114
+ 4177 1
= 4178 4168
imp 4179 86
all 4180
imp 4181 86
= 4170 4177
imp 4183 86
all 4184
imp 4185 86
* 4036 114
+ 4187 425
s 4188
+ 4189 1
* 4036 17
+ 4191 129
= 4190 4192
imp 4193 86
all 4194
imp 4195 86
+ 4192 1
= 4197 5
imp 4198 86
all 4199
imp 4200 86
= 4190 5
imp 4202 86
all 4203
imp 4204 86
imp 4201 4205
imp 4196 4206
* 4050 129
+ 4208 760
s 4209
+ 4210 1
= 4211 17
imp 4212 86
all 4213
imp 4214 86
= 4211 5
imp 4216 86
all 4217
imp 4218 86
imp 110 4219
imp 4215 4220
all 4221
s 567
spec 127 4223 885
spec 4222 570 4224
spec 4207 567 4225
+ 4167 561
+ 4227 1
= 4228 4177
imp 4229 86
all 4230
imp 4231 86
= 4170 4227
imp 4233 86
all 4234
imp 4235 86
+ 4187 4036
= 4190 4237
imp 4238 86
all 4239
imp 4240 86
+ 4237 1
= 4242 5
imp 4243 86
all 4244
imp 4245 86
imp 4246 4205
imp 4241 4247
+ 566 559
spec 4222 4249 4224
spec 4248 570 4250
+ 4167 559
+ 4252 1
= 4253 4227
imp 4254 86
all 4255
imp 4256 86
= 4170 4252
imp 4258 86
all 4259
imp 4260 86
+ 4187 561
= 4190 4262
imp 4263 86
all 4264
imp 4265 86
+ 4262 1
= 4267 5
imp 4268 86
all 4269
imp 4270 86
imp 4271 4205
imp 4266 4272
+ 566 264
spec 4222 4274 4224
spec 4273 4249 4275
= 4223 4274
= 4169 1
imp 4278 4205
spec 112 4223 885
spec 4279 4274 4280
= 1 4252
addS 566 114
law 4283
refl 4274
law 4285
subst 4282 4274 4223 4284 4286
mp 4277 4281 4287
mp 4261 4276 4288
+ 4167 1
= 4290 4167
imp 4291 86
all 4292
imp 4293 86
+ 4187 1
= 4295 4187
imp 4296 86
all 4297
imp 4298 86
+ 4187 5
= 4267 4300
imp 4301 86
all 4302
imp 4303 86
imp 4143 4304
imp 4299 4305
+ 4208 1
= 4307 4208
imp 4308 86
all 4309
imp 4310 86
+ 4208 17
+ 4312 1
+ 4208 5
= 4313 4314
imp 4315 86
all 4316
imp 4317 86
imp 110 4318
imp 4311 4319
all 4320
s 996
* 4322 425
+ 4323 1
= 4324 114
imp 4325 86
all 4326
imp 4327 86
+ 4323 17
+ 4329 1
= 4330 137
imp 4331 86
all 4332
imp 4333 86
imp 110 4334
imp 4328 4335
all 4336
all 4337
spec 146 566 885
spec 4338 566 4339
spec 4321 264 4340
spec 4306 559 4341
spec 99 566 885
mp 4294 4342 4343
mp 565 4344 885
mp 4257 4289 4345
mp 4236 4251 4346
+ 4176 1
= 4348 4177
imp 4349 86
all 4350
imp 4351 86
= 4228 4176
imp 4353 86
all 4354
imp 4355 86
= 4242 4191
imp 4357 86
all 4358
imp 4359 86
+ 4191 1
= 4361 5
imp 4362 86
all 4363
imp 4364 86
imp 4365 4246
imp 4360 4366
+ 4208 4050
+ 4368 1
= 4369 17
imp 4370 86
all 4371
imp 4372 86
= 4369 5
imp 4374 86
all 4375
imp 4376 86
imp 110 4377
imp 4373 4378
all 4379
spec 127 4249 885
spec 4380 569 4381
spec 4367 570 4382
* 561 170
+ 4384 1
= 4385 4176
imp 4386 86
all 4387
imp 4388 86
= 4228 4384
imp 4390 86
all 4391
imp 4392 86
* 4036 264
= 4242 4394
imp 4395 86
all 4396
imp 4397 86
+ 4394 1
= 4399 5
imp 4400 86
all 4401
imp 4402 86
imp 4403 4246
imp 4398 4404
* 559 6
spec 4380 4406 4381
spec 4405 569 4407
= 4249 4406
= 4227 1
imp 4410 4246
spec 112 4249 885
spec 4411 4406 4412
= 1 4384
mulS 559 5
law 4415
refl 4406
law 4417
subst 4414 4406 4249 4416 4418
mp 4409 4413 4419
mp 4393 4408 4420
= 3982 561
imp 4422 86
all 4423
imp 4424 86
= 4037 4036
imp 4426 86
all 4427
imp 4428 86
* 4036 5
= 4399 4430
imp 4431 86
all 4432
imp 4433 86
imp 3197 4434
imp 4429 4435
= 4051 4050
imp 4437 86
all 4438
imp 4439 86
* 4050 17
+ 4441 1
* 4050 5
= 4442 4443
imp 4444 86
all 4445
imp 4446 86
imp 110 4447
imp 4440 4448
all 4449
+ 4322 1
= 4451 114
imp 4452 86
all 4453
imp 4454 86
* 4322 17
+ 4456 1
= 4457 150
imp 4458 86
all 4459
imp 4460 86
imp 110 4461
imp 4455 4462
all 4463
all 4464
spec 159 559 885
spec 4465 559 4466
spec 4450 6 4467
spec 4436 1 4468
spec 99 559 885
mp 4425 4469 4470
mp 188 4471 885
mp 4389 4421 4472
mp 4356 4383 4473
= 570 570
spec 4350 17 885
refl 570
law 4477
mp 4475 4476 4478
intro 4479
mp 4352 4474 4480
mp 4232 4347 4481
mp 4186 4226 4482
= 570 567
= 4177 1
imp 4485 4201
spec 112 570 885
spec 4486 567 4487
= 1 4168
refl 567
law 4490
subst 4489 567 425 885 4491
subst 4485 425 567 4492 885
mp 4484 4488 4493
mp 4182 4483 4494
mp 4174 4175 4495
intro 4496
imp 206 86
spec 557 1 885
spec 556 5 4499
mp 4498 4500 885
mp 188 4497 4501
intro 4502
dne 4503
intro 4504
intro 4505
intro 4506
gen 4507
gen 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 580 4166 4513
intro 4514
imp 1958 86
spec 212 1 885
spec 211 5 4517
imp 123 86
= 8 114
imp 4520 86
all 4521
imp 4522 86
imp 4519 4523
spec 208 5 885
spec 4524 1 4525
mp 202 4526 885
mp 206 4518 4527
imp 602 123
spec 112 5 885
spec 4529 1 4530
subst 1958 1 5 885 2001
mp 106 4531 4532
mp 110 885 4533
intro 4534
mp 4516 4528 4535
intro 4536
gen 4537
gen 4538
mp 558 4515 4539
intro 4540
= 287 129
imp 4542 86
imp 286 4543
imp 4544 86
imp 4545 86
all 4546
imp 4547 86
imp 4548 86
all 4549
imp 4550 86
imp 256 4551
spec 299 5 885
spec 4552 1 4553
spec 2757 1 2758
spec 104 1 885
mp 104 4555 4556
subst 193 0 1 885 2070
mp 193 885 4558
intro 4559
mp 2755 4557 4560
mp 256 4554 4561
imp 3526 86
imp 600 86
all 4564
imp 4565 86
imp 645 4566
imp 4567 86
imp 2608 4568
imp 4569 86
imp 4570 86
all 4571
imp 4572 86
spec 4571 5 885
imp 533 3712
imp 600 3615
all 4576
imp 3722 3642
all 4578
all 4579
spec 544 114 885
spec 4580 17 4581
spec 4577 5 4582
spec 4575 1 4583
mp 291 4584 885
mp 540 4574 4585
intro 4586
mp 4573 885 4587
intro 4588
gen 4589
mp 293 885 4590
intro 4591
dne 4592
mp 4563 885 4593
intro 4594
gen 4595
mp 296 4562 4596
intro 4597
dne 4598
mp 553 885 4599
intro 4600
imp 193 797
* 5 0
+ 4603 1
= 4604 17
imp 4605 86
imp 336 4606
imp 4607 86
imp 4608 86
all 4609
imp 4610 86
imp 256 4611
imp 4612 86
imp 4602 4613
imp 4614 86
spec 551 0 885
intro 2070
mp 4602 885 4617
imp 256 2755
spec 191 0 885
spec 4619 1 4620
mp 256 4621 885
subst 1958 1 0 885 2001
mp 2754 4622 4623
intro 4624
dne 4625
intro 4626
mp 4612 4618 4627
intro 4628
mp 4615 4616 4629
intro 4630
mp 553 885 4631
intro 4632
mp 194 4601 4633
intro 4634
dne 4635
gen 4636
gen 4637
mp 555 4541 4638
intro 4639
spec 4619 17 4620
= 252 170
imp 4642 86
all 4643
imp 4644 86
imp 188 256
imp 4645 4646
spec 3897 195 3898
spec 4647 17 4648
spec 3901 1 3902
mp 104 4650 4556
mp 262 4649 4651
mp 290 885 3213
intro 4653
dne 4654
mp 286 4652 4655
mp 307 4641 4656
refl 17
law 4658
subst 302 17 0 885 4659
mp 2836 4657 4660
intro 4661
dne 4662
intro 4663
mp 523 885 4664
spec 534 1 885
mp 291 4666 885
intro 4667
intro 4668
mp 537 4665 4669
intro 4670
intro 4671
gen 4672
gen 4673
gen 4674
gen 4675
mp 545 4640 4676
intro 4677
+ 114 66
+ 0 67
= 4679 4680
imp 4681 86
all 4682
imp 4683 86
imp 4684 86
all 4685
imp 4686 86
spec 423 1 885
spec 422 5 4688
+ 129 66
= 4690 4680
imp 4691 86
all 4692
imp 4693 86
imp 4694 86
all 4695
imp 4696 86
+ 129 67
= 4679 4698
imp 4699 86
all 4700
imp 4701 86
imp 4702 86
all 4703
imp 4704 86
+ 129 150
+ 425 308
= 4706 4707
imp 4708 86
all 4709
imp 4710 86
imp 4711 86
all 4712
imp 4713 86
+ 425 150
+ 17 308
= 4715 4716
imp 4717 86
all 4718
imp 4719 86
imp 4720 86
all 4721
imp 4722 86
= 4706 4716
imp 4724 86
all 4725
imp 4726 86
imp 4727 86
all 4728
imp 4729 86
imp 4723 4730
imp 4714 4731
+ 425 459
= 4733 471
imp 4734 86
all 4735
imp 4736 86
imp 4737 86
all 4738
imp 4739 86
= 4733 462
imp 4741 86
all 4742
imp 4743 86
imp 4744 86
all 4745
imp 4746 86
imp 469 4747
imp 4740 4748
all 4749
spec 457 1 885
spec 456 5 4751
spec 4750 17 4752
spec 4732 0 4753
+ 114 67
= 4690 4755
imp 4756 86
all 4757
imp 4758 86
imp 4759 86
all 4760
imp 4761 86
= 409 4707
imp 4763 86
all 4764
imp 4765 86
imp 4766 86
all 4767
imp 4768 86
imp 4723 4769
spec 481 1 885
spec 480 17 4771
spec 4770 5 4772
+ 425 1174
+ 17 910
= 4774 4775
imp 4776 86
all 4777
imp 4778 86
imp 4779 86
all 4780
imp 4781 86
imp 4782 4723
imp 948 4783
= 308 760
imp 4785 86
all 4786
imp 4787 86
+ 114 1201
+ 17 975
= 4789 4790
imp 4791 86
all 4792
imp 4793 86
imp 4794 86
all 4795
imp 4796 86
imp 4797 469
imp 4788 4798
all 4799
spec 491 1 885
spec 490 114 4801
spec 4800 17 4802
spec 4784 5 4803
mp 505 885 885
intro 4805
intro 4806
mp 507 885 4807
intro 4808
dne 4809
mp 364 885 885
intro 4811
intro 4812
mp 504 4810 4813
intro 4814
dne 4815
mp 364 4804 4816
mp 436 4817 885
mp 4762 4773 4818
mp 4705 4754 4819
spec 494 1 885
spec 493 17 4821
mp 360 885 885
intro 4823
intro 4824
mp 507 885 4825
intro 4826
dne 4827
mp 360 4822 4828
mp 4697 4820 4829
mp 4687 4689 4830
mp 241 885 4831
mp 364 885 4816
imp 499 954
all 4834
imp 4835 86
imp 948 4836
imp 4837 86
imp 4838 86
imp 826 4839
mp 4838 885 885
intro 4841
intro 4842
mp 4840 885 4843
intro 4844
dne 4845
mp 4835 885 885
intro 4847
intro 4848
mp 4837 4846 4849
intro 4850
dne 4851
spec 4834 1 4852
+ 425 66
= 4854 4680
imp 4855 86
all 4856
imp 4857 86
imp 4858 86
all 4859
imp 4860 86
spec 422 114 4688
= 4854 4698
imp 4863 86
all 4864
imp 4865 86
imp 4866 86
all 4867
imp 4868 86
+ 760 150
= 4870 4707
imp 4871 86
all 4872
imp 4873 86
imp 4874 86
all 4875
imp 4876 86
= 4870 4716
imp 4878 86
all 4879
imp 4880 86
imp 4881 86
all 4882
imp 4883 86
imp 4723 4884
imp 4877 4885
+ 949 459
= 4887 471
imp 4888 86
all 4889
imp 4890 86
imp 4891 86
all 4892
imp 4893 86
= 4887 462
imp 4895 86
all 4896
imp 4897 86
imp 4898 86
all 4899
imp 4900 86
imp 469 4901
imp 4894 4902
all 4903
spec 456 114 4751
spec 4904 17 4905
spec 4886 0 4906
+ 425 67
= 4690 4908
imp 4909 86
all 4910
imp 4911 86
imp 4912 86
all 4913
imp 4914 86
spec 4770 114 4772
= 3421 4790
imp 4917 86
all 4918
imp 4919 86
imp 4920 86
all 4921
imp 4922 86
imp 4923 4723
imp 944 4924
= 308 949
imp 4926 86
all 4927
imp 4928 86
+ 114 1735
+ 17 1021
= 4930 4931
imp 4932 86
all 4933
imp 4934 86
imp 4935 86
all 4936
imp 4937 86
imp 4938 469
imp 4929 4939
all 4940
spec 490 129 4801
spec 4941 17 4942
spec 4925 114 4943
mp 499 4944 885
+ 129 910
= 4774 4946
imp 4947 86
all 4948
imp 4949 86
imp 4950 86
all 4951
imp 4952 86
+ 760 1201
= 4954 4790
imp 4955 86
all 4956
imp 4957 86
imp 4958 86
all 4959
imp 4960 86
+ 17 1201
+ 760 975
= 4962 4963
imp 4964 86
all 4965
imp 4966 86
imp 4967 86
all 4968
imp 4969 86
imp 4961 4970
+ 17 1735
= 4972 3442
imp 4973 86
all 4974
imp 4975 86
imp 4976 86
all 4977
imp 4978 86
imp 4938 4979
all 4980
spec 481 129 885
spec 4981 114 4982
spec 4971 17 4983
mp 4953 4984 885
mp 3418 4945 4985
mp 4915 4916 4986
mp 4869 4907 4987
mp 360 4822 885
mp 4697 4988 4989
mp 4861 4862 4990
mp 364 4853 4991
mp 499 4992 885
intro 4993
intro 4994
gen 4995
mp 510 4833 4996
intro 4997
mp 513 4832 4998
intro 4999
intro 5000
intro 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 522 4678 5006
intro 5007
+ 0 461
= 460 5009
imp 5010 86
all 5011
imp 5012 86
imp 5013 86
all 5014
imp 5015 86
+ 17 3556
= 5017 410
imp 5018 86
all 5019
imp 5020 86
spec 5014 0 885
+ 5 3549
= 5023 4680
spec 5019 1 885
= 5017 1
= 150 1
+ 0 150
= 1 5028
= 5028 1
+ 0 1759
spec 3 1759 885
= 5028 2
refl 4680
law 5034
subst 5033 67 1759 2475 5035
subst 5030 5031 1759 5032 5036
subst 5029 4680 1759 5037 5035
subst 5027 1759 4680 5038 2475
= 1 150
refl 67
law 5041
subst 5040 67 5 885 5042
subst 602 67 4680 5039 5043
+ 5 0
add0 5
law 5046
= 5017 25
refl 5023
law 5049
subst 5048 3549 0 3565 5050
subst 5026 5045 5 5047 5051
subst 5026 5 4680 5044 5052
mp 5024 5025 5053
intro 5054
mp 5021 5022 5055
intro 5056
mp 5016 885 5057
intro 5058
gen 5059
mp 420 885 5060
intro 5061
dne 5062
intro 5063
gen 5064
gen 5065
mp 495 5008 5066
intro 5067
+ 114 910
= 3410 5069
imp 5070 86
all 5071
imp 5072 86
imp 5073 86
all 5074
imp 5075 86
+ 129 975
= 3421 5077
imp 5078 86
all 5079
imp 5080 86
imp 5081 86
all 5082
imp 5083 86
+ 760 1735
+ 425 1021
= 5085 5086
imp 5087 86
all 5088
imp 5089 86
imp 5090 86
all 5091
imp 5092 86
* 949 528
+ 425 5094
= 5095 5077
imp 5096 86
all 5097
imp 5098 86
spec 5091 66 885
* 760 66
+ 129 5101
+ 114 1285
= 5102 5103
spec 5097 67 885
= 5095 1
* 1087 5
+ 129 5107
* 1009 17
+ 425 5109
= 5110 1
+ 425 1087
= 5112 1
= 3410 1
+ 114 1101
* 1009 5
+ 129 5116
= 5117 1
* 1 1267
+ 5119 114
* 949 150
+ 129 5121
= 1 5122
= 5122 1
+ 114 5119
= 130 4073
spec 15 114 885
spec 5126 5119 5127
= 5122 130
= 5121 1
* 760 1759
* 949 1249
= 5132 1
* 1 1087
* 5 1009
= 5135 56
spec 1706 17 1707
refl 5134
law 5138
subst 5136 1087 1267 5137 5139
* 1258 17
* 1680 1
* 5 975
= 5142 5143
spec 82 760 2457
spec 5144 17 5145
* 910 17
* 1201 114
= 5148 2311
spec 1706 1 1707
refl 5147
law 5151
subst 5149 910 1258 5150 5152
= 1 5148
spec 1739 1 1740
spec 1289 17 5155
subst 5154 5147 5131 5156 5152
subst 5133 5147 5141 5153 5157
subst 5133 5141 5134 5146 5158
subst 5133 5134 5119 5140 5159
= 5121 975
refl 1285
law 5162
subst 5161 67 1759 2475 5163
subst 5130 5131 5119 5160 5164
refl 5103
law 5166
subst 5129 1285 5119 5165 5167
subst 5124 5125 5120 5128 5168
subst 5123 5103 5120 5169 5167
= 5117 130
= 5116 1
* 114 949
* 5173 5
= 5174 1
* 17 1258
* 114 1680
= 5177 1
* 1759 760
spec 2486 760 2487
* 67 760
* 150 949
= 5182 1690
refl 5181
law 5184
subst 5183 67 1759 2475 5185
= 1 5182
spec 1273 760 2495
subst 5187 5181 5176 5188 5185
subst 5178 5181 5179 5186 5189
subst 5178 5179 5119 5180 5190
* 114 1201
= 5192 308
refl 1269
law 5194
subst 5193 910 1258 5150 5195
* 5173 1
* 114 975
= 5197 5198
spec 1636 760 1637
spec 5199 1 5200
subst 5175 1269 5176 5196 5201
subst 5175 5176 5119 5191 5202
= 5116 61
refl 1101
law 5205
subst 5204 1087 1267 5137 5206
subst 5172 1268 5119 5203 5207
refl 5115
law 5209
subst 5171 1101 5119 5208 5210
subst 5118 5125 5120 5128 5211
subst 5118 5120 5103 5170 5212
+ 129 61
= 3410 5214
= 1 1009
refl 1087
law 5217
subst 5216 1087 425 885 5218
refl 429
law 5220
subst 5215 425 1087 5219 5221
subst 5114 5115 5103 5213 5222
subst 5113 429 5103 5223 885
+ 425 1759
= 5110 5225
refl 5108
law 5227
subst 5226 1087 425 885 5228
subst 5111 427 5103 5224 5229
* 5 1267
+ 5231 129
= 1 5110
+ 129 5231
= 3937 4076
spec 15 129 885
spec 5235 5231 5236
= 5110 3937
= 5109 1
* 1267 5
* 5173 17
= 5241 1
* 17 1430
* 114 1449
= 5244 1
* 1985 760
= 2479 2500
spec 1274 17 1275
spec 5247 760 5248
* 66 760
* 528 949
= 5251 1690
spec 2473 5 2474
refl 5250
law 5254
subst 5252 66 1985 5253 5255
= 1 5251
= 737 2436
spec 1636 5 1637
spec 5258 760 5259
subst 5257 5250 5243 5260 5255
subst 5245 5250 5246 5256 5261
subst 5245 5246 5231 5249 5262
* 17 1174
* 114 1596
= 5265 308
refl 5264
law 5267
subst 5266 1174 1430 1708 5268
spec 5199 5 5200
subst 5242 5264 5243 5269 5270
subst 5242 5243 5231 5263 5271
= 5109 1759
refl 5107
law 5274
subst 5273 1087 1267 5137 5275
subst 5239 5240 5231 5272 5276
subst 5238 5107 5231 5277 5228
subst 5111 5234 5232 5237 5278
subst 5233 5108 5232 5279 5228
= 5095 3937
= 5094 1
* 760 1985
* 949 784
= 5284 1
* 5 1087
* 17 1009
= 5287 67
refl 5286
law 5289
subst 5288 1087 1267 5137 5290
* 1430 17
spec 1722 17 1723
* 1174 17
* 1596 114
= 5295 2311
refl 5294
law 5297
subst 5296 1174 1430 1708 5298
= 1 5295
spec 1734 17 1741
subst 5300 5294 5283 5301 5298
subst 5285 5294 5292 5299 5302
subst 5285 5292 5286 5293 5303
subst 5285 5286 5231 5291 5304
= 5094 975
refl 5101
law 5307
subst 5306 66 1985 5253 5308
subst 5282 5283 5231 5305 5309
refl 5102
law 5311
subst 5281 5101 5231 5310 5312
subst 5106 5234 5232 5237 5313
subst 5106 5232 5108 5280 5314
subst 5106 5108 5103 5230 5315
mp 5104 5105 5316
intro 5317
mp 5099 5100 5318
intro 5319
mp 5093 885 5320
intro 5321
gen 5322
mp 432 885 5323
intro 5324
dne 5325
mp 5084 885 5326
intro 5327
gen 5328
mp 435 885 5329
intro 5330
dne 5331
mp 5076 885 5332
intro 5333
gen 5334
mp 485 885 5335
intro 5336
dne 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
mp 492 5068 5344
intro 5345
spec 3416 1 885
= 462 460
spec 3404 5 885
+ 129 1339
= 1 5350
refl 460
law 5352
subst 5351 460 462 885 5353
mp 5348 5349 5354
intro 5355
mp 3406 5347 5356
intro 5357
mp 3418 885 5358
intro 5359
gen 5360
mp 465 885 5361
intro 5362
dne 5363
mp 3409 885 5364
intro 5365
gen 5366
mp 468 885 5367
intro 5368
dne 5369
intro 5370
gen 5371
gen 5372
gen 5373
mp 482 5346 5374
intro 5375
= 4774 5069
imp 5377 86
all 5378
imp 5379 86
imp 5380 86
all 5381
imp 5382 86
= 4954 5077
imp 5384 86
all 5385
imp 5386 86
imp 5387 86
all 5388
imp 5389 86
+ 949 1735
= 5391 5086
imp 5392 86
all 5393
imp 5394 86
imp 5395 86
all 5396
imp 5397 86
+ 996 1648
* 1469 1
+ 760 5400
= 5399 5401
imp 5402 86
all 5403
imp 5404 86
imp 5405 86
all 5406
imp 5407 86
* 996 135
+ 949 5409
= 5410 5086
imp 5411 86
all 5412
imp 5413 86
spec 5406 137 885
* 949 137
+ 760 5416
* 949 25
+ 129 5418
= 5417 5419
spec 5412 25 885
= 5410 1
+ 760 1009
+ 5423 1201
* 996 129
+ 949 5425
+ 5426 1688
= 5427 1
+ 425 1596
+ 5429 1201
+ 760 1604
+ 5431 1688
= 5432 1
+ 3421 1596
+ 760 1688
+ 5435 1604
= 5436 1
+ 5077 1596
+ 425 1735
+ 5439 1604
= 5440 1
+ 1449 129
+ 1690 5442
* 996 137
+ 425 5444
= 1 5445
= 5445 1
+ 1690 1449
+ 129 5448
* 5 996
+ 5450 1615
+ 425 5451
= 5452 1
+ 129 1449
+ 1690 5454
+ 425 1615
+ 5450 5456
+ 5450 1
= 5457 5458
spec 5235 1449 5236
refl 5455
law 5461
subst 5459 5454 5442 5460 5462
+ 425 5458
+ 5450 3937
= 5464 5465
+ 760 8
+ 5 3942
= 5467 5468
all 5469
spec 34 129 885
spec 5470 1690 5471
spec 5466 1449 5472
subst 5453 5455 5443 5463 5473
= 5445 3937
= 5444 1
* 949 42
+ 5 114
* 996 5478
= 5479 1
+ 975 1596
+ 1735 1604
= 5482 1
+ 1690 1596
+ 5450 1604
= 5485 5458
refl 5484
law 5487
subst 5486 1596 1449 1641 5488
+ 1 1604
= 5482 5490
spec 1624 1 1625
refl 5481
law 5493
subst 5491 975 1690 5492 5494
subst 5483 5484 5448 5489 5495
* 996 8
+ 1735 1021
= 5497 5498
* 1469 8
+ 1648 5400
= 5500 5501
all 5502
spec 71 949 885
spec 5503 1 5504
spec 5499 17 5505
subst 5480 5481 5448 5496 5506
= 5444 1021
+ 1 114
= 115 5509
spec 15 17 885
spec 5510 1 5511
refl 5418
law 5513
subst 5508 25 42 5512 5514
subst 5476 5477 5448 5507 5515
refl 5419
law 5517
subst 5475 5418 5448 5516 5518
subst 5447 5449 5443 5474 5519
subst 5446 5419 5443 5520 5518
+ 1690 129
+ 5522 1449
+ 5450 425
+ 5524 1615
= 5525 1
+ 5524 1
= 5527 5465
+ 1514 5
+ 5529 1
+ 1514 8
= 5530 5531
all 5532
spec 23 1690 885
spec 5533 129 5534
spec 5528 1449 5535
subst 5526 5455 5443 5463 5536
+ 5522 1596
+ 5524 1604
= 5539 5527
refl 5538
law 5541
subst 5540 1596 1449 1641 5542
= 5440 5490
= 5439 1
+ 129 1690
spec 5235 1690 5236
= 5439 3937
refl 5077
law 5549
subst 5548 975 1690 5492 5550
subst 5545 5546 5522 5547 5551
refl 5438
law 5553
subst 5544 5077 5522 5552 5554
subst 5441 5538 5523 5543 5555
subst 5441 5523 5443 5537 5556
subst 5441 5443 5419 5521 5557
= 5436 5490
refl 5434
law 5560
subst 5559 3421 5077 885 5561
subst 5437 5438 5419 5558 5562
+ 1449 425
+ 1680 5564
= 1 5436
+ 1680 425
+ 5567 1449
+ 1483 760
+ 5569 1615
= 5570 1
+ 425 1449
+ 1680 5572
+ 760 1615
+ 1483 5574
+ 1483 1
= 5575 5576
+ 1 760
= 3942 5578
spec 15 425 885
spec 5579 1449 5580
refl 5573
law 5582
subst 5577 5572 5564 5581 5583
+ 5569 1
+ 1483 3942
= 5585 5586
* 114 1469
+ 5588 5
+ 5589 1
+ 5588 8
= 5590 5591
all 5592
spec 23 1680 885
spec 5593 425 5594
spec 5587 1449 5595
subst 5571 5573 5565 5584 5596
+ 5567 1596
+ 5569 1604
= 5599 5585
refl 5598
law 5601
subst 5600 1596 1449 1641 5602
= 5435 1
+ 425 1680
spec 5579 1680 5580
= 5435 3942
refl 3421
law 5608
subst 5607 1201 1680 1692 5609
subst 5604 5605 5567 5606 5610
subst 5559 3421 5567 5611 5561
subst 5437 5598 5568 5603 5612
subst 5437 5568 5565 5597 5613
subst 5566 5434 5565 5614 5561
+ 5564 1680
+ 1615 760
+ 5617 1483
= 5618 1
+ 1449 5567
+ 1615 5576
+ 1615 1
+ 1483 5622
= 5621 5623
* 129 1469
+ 5625 8
+ 5625 1
+ 5 5627
= 5626 5628
all 5629
spec 34 1449 885
spec 5630 1680 5631
spec 5624 425 5632
+ 1449 5605
+ 760 1483
+ 1615 5635
= 5636 5622
refl 5634
law 5638
subst 5637 5605 5567 5606 5639
+ 5617 1
+ 1615 3942
= 5641 5642
+ 5625 5
+ 5644 1
= 5645 5626
all 5646
spec 23 1449 885
spec 5647 425 5648
spec 5643 1680 5649
subst 5619 5634 5620 5640 5650
subst 5619 5620 5565 5633 5651
+ 5564 1201
+ 5617 1688
= 5654 5641
refl 5653
law 5656
subst 5655 1201 1680 1692 5657
+ 1 1688
= 5432 5659
= 5431 1
= 5431 3942
refl 5429
law 5663
subst 5662 1596 1449 1641 5664
subst 5661 5572 5564 5581 5665
refl 5430
law 5667
subst 5660 5429 5564 5666 5668
subst 5433 5653 5616 5658 5669
subst 5433 5616 5565 5652 5670
subst 5433 5565 5434 5615 5671
subst 5433 5434 5419 5563 5672
= 5427 5659
refl 5424
law 5675
subst 5674 5423 5429 885 5676
subst 5428 5430 5419 5673 5677
+ 5173 760
+ 1680 5679
= 1 5427
+ 5679 1680
* 129 996
+ 5683 949
+ 5684 1483
= 5685 1
+ 1680 760
+ 5173 5687
+ 5683 5576
+ 5683 1
+ 1483 5690
= 5689 5691
* 425 1469
+ 5693 8
+ 5693 1
+ 5 5695
= 5694 5696
all 5697
spec 34 5173 885
spec 5698 1680 5699
spec 5692 760 5700
+ 760 1680
+ 5173 5702
+ 949 1483
+ 5683 5704
= 5705 5690
+ 949 1
+ 1 949
= 5707 5708
spec 15 760 885
spec 5709 1680 5710
refl 5703
law 5712
subst 5706 5702 5687 5711 5713
+ 5684 1
+ 5683 5707
= 5715 5716
+ 5693 5
+ 5718 1
= 5719 5694
all 5720
spec 23 5173 885
spec 5721 760 5722
spec 5717 1680 5723
subst 5686 5703 5688 5714 5724
subst 5686 5688 5680 5701 5725
+ 5679 1201
+ 5684 1688
= 5728 5715
refl 5727
law 5730
subst 5729 1201 1680 1692 5731
= 5426 1
+ 760 5173
spec 5709 5173 5710
= 5426 5707
spec 1624 114 1625
refl 5423
law 5738
subst 5736 1009 5173 5737 5739
subst 5733 5734 5679 5735 5740
subst 5674 5423 5679 5741 5676
subst 5428 5727 5682 5732 5742
subst 5428 5682 5680 5726 5743
subst 5681 5424 5680 5744 5676
+ 1680 5173
+ 760 5746
+ 1483 5683
+ 949 5748
= 5749 1
+ 1680 5734
+ 949 5683
+ 1483 5752
= 5753 5576
refl 5751
law 5755
subst 5754 5734 5679 5735 5756
+ 949 5576
+ 1483 5707
= 5758 5759
+ 996 8
+ 996 1
+ 5 5762
= 5761 5763
all 5764
spec 34 760 885
spec 5765 1680 5766
spec 5760 5173 5767
subst 5750 5751 5680 5757 5768
= 5410 5707
= 5409 1
* 949 5478
+ 17 129
* 996 5773
= 5774 1
+ 1201 1009
+ 1688 5425
= 5777 1
+ 1680 1009
+ 1483 5425
= 5780 5576
refl 5779
law 5782
subst 5781 1009 5173 5737 5783
+ 1 5425
= 5777 5785
refl 5776
law 5787
subst 5786 1201 1680 1692 5788
subst 5778 5779 5746 5784 5789
* 996 25
+ 1688 1021
= 5791 5792
spec 5503 5 5504
spec 5793 114 5794
subst 5775 5776 5746 5790 5795
= 5409 1021
spec 5126 5 5127
refl 5416
law 5799
subst 5797 137 5478 5798 5800
subst 5771 5772 5746 5796 5801
refl 5417
law 5803
subst 5770 5416 5746 5802 5804
subst 5422 5747 5680 5769 5805
subst 5422 5680 5424 5745 5806
subst 5422 5424 5419 5678 5807
mp 5420 5421 5808
intro 5809
mp 5414 5415 5810
intro 5811
mp 5408 885 5812
intro 5813
gen 5814
mp 5080 885 5815
intro 5816
dne 5817
mp 5398 885 5818
intro 5819
gen 5820
mp 5083 885 5821
intro 5822
dne 5823
mp 5390 885 5824
intro 5825
gen 5826
mp 432 885 5827
intro 5828
dne 5829
mp 5383 885 5830
intro 5831
gen 5832
mp 435 885 5833
intro 5834
dne 5835
intro 5836
intro 5837
gen 5838
gen 5839
gen 5840
gen 5841
mp 458 5376 5842
intro 5843
+ 114 148
= 461 5845
imp 5846 86
all 5847
imp 5848 86
= 461 148
imp 5850 86
all 5851
imp 5852 86
+ 129 5
= 428 5854
imp 5855 86
all 5856
imp 5857 86
= 428 129
imp 5859 86
all 5860
imp 5861 86
imp 5858 5862
imp 858 5863
= 910 18
imp 5865 86
all 5866
imp 5867 86
imp 5868 1163
imp 914 5869
all 5870
spec 407 114 885
spec 5871 17 5872
spec 5864 150 5873
= 150 150
spec 5851 5 885
mp 5875 5876 2786
intro 5877
mp 5853 5874 5878
= 308 409
spec 5847 1 885
= 459 1
= 1 5845
refl 409
law 5884
subst 5883 409 410 885 5885
+ 0 459
= 1 5887
= 5887 1
+ 0 2311
spec 3 2311 885
= 5887 2
refl 410
law 5893
subst 5892 308 2311 2462 5894
subst 5889 5890 2311 5891 5895
subst 5888 410 2311 5896 5894
subst 5882 2311 410 5897 2462
subst 5882 410 409 5886 5898
mp 5880 5881 5899
intro 5900
mp 5849 5879 5901
mp 486 885 5902
intro 5903
gen 5904
mp 413 885 5905
intro 5906
dne 5907
mp 390 885 5908
intro 5909
gen 5910
mp 416 885 5911
intro 5912
dne 5913
intro 5914
gen 5915
gen 5916
mp 424 5844 5917
intro 5918
+ 5 17
= 308 5920
imp 5921 86
all 5922
imp 5923 86
= 461 18
imp 5925 86
all 5926
imp 5927 86
imp 5928 854
imp 1334 5929
= 428 18
imp 5931 86
all 5932
imp 5933 86
imp 5934 858
imp 1077 5935
all 5936
spec 402 17 885
spec 5937 1 5938
spec 5930 5 5939
mp 398 5940 885
spec 3676 1 3677
subst 854 8 13 5942 885
mp 5924 5941 5943
intro 5944
intro 5945
gen 5946
gen 5947
gen 5948
mp 408 5919 5949
intro 5950
+ 114 17
= 461 5952
imp 5953 86
all 5954
+ 129 114
+ 5956 1
= 5957 129
imp 5958 86
all 5959
imp 5960 86
spec 94 129 885
subst 914 0 17 4660 5962
intro 5963
= 115 0
imp 5965 86
all 5966
imp 5967 86
spec 236 17 885
+ 114 129
+ 5970 1
+ 0 129
= 5971 5972
imp 5973 86
all 5974
imp 5975 86
+ 5854 1
+ 0 5
= 5977 5978
imp 5979 86
all 5980
imp 5981 86
= 130 0
imp 5983 86
all 5984
imp 5985 86
imp 5982 5986
+ 425 5
+ 5988 1
= 5989 18
imp 5990 86
all 5991
imp 5992 86
= 3937 17
imp 5994 86
all 5995
imp 5996 86
imp 5993 5997
all 5998
spec 168 17 885
spec 5999 0 6000
spec 5987 114 6001
= 5957 5972
imp 6003 86
all 6004
imp 6005 86
= 5971 5956
imp 6007 86
all 6008
imp 6009 86
+ 129 425
+ 6011 1
+ 425 129
= 6012 6013
imp 6014 86
all 6015
imp 6016 86
+ 6013 1
= 6018 5
imp 6019 86
all 6020
imp 6021 86
= 6012 5
imp 6023 86
all 6024
imp 6025 86
imp 6022 6026
imp 6017 6027
+ 0 114
+ 425 760
+ 6030 1
= 6031 17
imp 6032 86
all 6033
imp 6034 86
= 6031 5
imp 6036 86
all 6037
imp 6038 86
imp 110 6039
imp 6035 6040
all 6041
+ 17 114
spec 127 6043 885
spec 6042 5952 6044
spec 6028 6029 6045
= 6043 5952
= 5970 1
imp 6048 6026
spec 112 6043 885
spec 6049 5952 6050
= 1 5956
spec 5126 17 5127
refl 5952
law 6054
subst 6052 5952 6043 6053 6055
mp 6047 6051 6056
mp 6010 6046 6057
= 130 5972
imp 6059 86
all 6060
imp 6061 86
= 6018 425
imp 6063 86
all 6064
imp 6065 86
= 3937 5
imp 6067 86
all 6068
imp 6069 86
imp 6070 6022
imp 6066 6071
+ 760 425
+ 6073 1
= 6074 17
imp 6075 86
all 6076
imp 6077 86
= 6074 5
imp 6079 86
all 6080
imp 6081 86
imp 110 6082
imp 6078 6083
all 6084
spec 127 5952 885
spec 6085 114 6086
spec 6072 6029 6087
mp 5961 6088 885
= 114 6029
= 129 1
imp 6091 6070
spec 112 114 885
spec 6092 6029 6093
= 1 5972
spec 3 114 885
refl 6029
law 6097
subst 6095 6029 114 6096 6098
mp 6090 6094 6099
mp 6062 6089 6100
mp 6006 6058 6101
mp 5976 6002 6102
mp 5968 5969 6103
mp 301 5964 6104
intro 6105
all 2646
imp 6107 86
= 5957 426
imp 6109 86
all 6110
imp 6111 86
= 6018 1087
imp 6113 86
all 6114
imp 6115 86
= 2659 5
imp 6117 86
all 6118
imp 6119 86
imp 6120 6022
imp 6116 6121
spec 6085 461 6086
spec 6122 114 6123
= 5952 461
= 5956 1
imp 6126 6022
spec 112 5952 885
spec 6127 461 6128
= 1 426
refl 461
law 6131
subst 6130 461 5952 885 6132
mp 6125 6129 6133
mp 6112 6124 6134
all 2724
imp 6136 86
= 1146 1339
imp 6138 86
all 6139
imp 6140 86
= 2659 1344
imp 6142 86
all 6143
imp 6144 86
+ 1344 1
= 6146 5
imp 6147 86
all 6148
imp 6149 86
imp 6150 6120
imp 6145 6151
+ 1009 1
= 6153 17
imp 6154 86
all 6155
imp 6156 86
= 6153 5
imp 6158 86
all 6159
imp 6160 86
imp 110 6161
imp 6157 6162
all 6163
spec 127 461 885
spec 6164 459 6165
spec 6152 114 6166
= 3937 425
imp 6168 86
all 6169
imp 6170 86
= 3942 760
imp 6172 86
all 6173
imp 6174 86
= 2659 1174
imp 6176 86
all 6177
imp 6178 86
imp 110 6179
imp 6175 6180
= 5707 949
imp 6182 86
all 6183
imp 6184 86
+ 1596 1
= 6186 1201
imp 6187 86
all 6188
imp 6189 86
imp 110 6190
imp 6185 6191
all 6192
= 5762 114
imp 6194 86
all 6195
imp 6196 86
+ 1688 1
= 6198 150
imp 6199 86
all 6200
imp 6201 86
imp 110 6202
imp 6197 6203
all 6204
all 6205
spec 159 129 885
spec 6206 129 6207
spec 6193 1 6208
spec 6181 5 6209
spec 99 129 885
mp 6171 6210 6211
mp 206 6212 4527
mp 6141 6167 6213
= 1339 1
imp 6215 6150
spec 112 459 885
spec 6216 114 6217
mp 1577 6218 885
mp 6137 6214 6219
mp 6108 6135 6220
mp 5961 6106 6221
mp 2536 885 6222
intro 6223
= 910 129
imp 6225 86
all 6226
imp 6227 86
spec 6226 1 885
= 3402 5956
+ 1 1174
= 6231 4073
= 1174 129
imp 6232 6233
+ 1 1596
= 6235 13
= 1596 5
imp 6236 6237
all 6238
spec 46 428 885
spec 6239 114 6240
spec 6234 129 6241
= 4774 1
+ 1339 428
+ 1344 1174
= 6245 1
* 425 25
* 760 137
= 6248 1
= 6248 910
refl 6247
law 6251
subst 6250 25 5 885 6252
subst 6249 426 5956 885 6253
= 1 6248
* 760 115
+ 1344 910
= 6256 6257
* 949 8
+ 1201 975
= 6259 6260
all 6261
spec 71 425 885
spec 6262 17 6263
spec 6258 1 6264
subst 6255 6247 6244 6265 6252
subst 6246 6247 5956 6254 6266
= 4774 6231
= 1 1344
refl 1339
law 6270
subst 6269 1339 129 885 6271
refl 3402
law 6273
subst 6268 129 1339 6272 6274
subst 6243 6244 5956 6267 6275
mp 6230 6242 6276
mp 2533 6229 6277
intro 6278
mp 6228 885 6279
intro 6280
gen 6281
mp 109 885 6282
intro 6283
dne 6284
mp 2536 885 6285
intro 6286
mp 202 6224 6287
intro 6288
dne 6289
mp 2536 885 6290
intro 6291
gen 6292
mp 5955 885 6293
intro 6294
dne 6295
mp 1334 885 6296
intro 6297
gen 6298
mp 389 885 6299
intro 6300
dne 6301
intro 6302
intro 6303
gen 6304
gen 6305
gen 6306
mp 403 5951 6307
intro 6308
mp 370 885 885
intro 6310
intro 6311
mp 372 885 6312
intro 6313
dne 6314
mp 241 885 885
intro 6316
intro 6317
mp 369 6315 6318
intro 6319
dne 6320
mp 241 885 6321
mp 372 885 4825
intro 6323
dne 6324
mp 360 885 6325
mp 833 885 885
intro 6327
intro 6328
mp 835 1067 6329
intro 6330
dne 6331
spec 832 1 6332
mp 364 6333 885
mp 360 6334 885
intro 6335
intro 6336
gen 6337
mp 376 6326 6338
intro 6339
mp 379 6322 6340
intro 6341
intro 6342
gen 6343
gen 6344
gen 6345
mp 386 6309 6346
intro 6347
+ 17 51
+ 6349 1
+ 5 51
= 6350 6351
imp 6352 86
all 6353
imp 6354 86
= 5977 18
imp 6356 86
all 6357
imp 6358 86
= 130 17
imp 6360 86
all 6361
imp 6362 86
imp 6359 6363
all 6364
spec 168 5 885
spec 6365 1 6366
spec 166 51 6367
= 171 6351
imp 6369 86
all 6370
imp 6371 86
= 6350 170
imp 6373 86
all 6374
imp 6375 86
+ 114 51
+ 6377 1
= 6378 264
imp 6379 86
all 6380
imp 6381 86
= 6378 5
imp 6383 86
all 6384
imp 6385 86
imp 3197 6386
imp 6382 6387
+ 1 51
+ 129 51
+ 6390 1
= 6391 17
imp 6392 86
all 6393
imp 6394 86
= 6391 5
imp 6396 86
all 6397
imp 6398 86
imp 110 6399
imp 6395 6400
all 6401
spec 127 6351 885
spec 6402 6 6403
spec 6388 6389 6404
= 6351 6
= 6349 1
imp 6407 6386
spec 112 6351 885
spec 6408 6 6409
+ 51 5
= 1 170
= 170 1
spec 3676 51 3677
= 1 6349
s 5045
+ 17 0
s 6417
= 6418 195
refl 6416
law 6420
subst 6419 5045 5 5047 6421
addS 5 0
law 6423
subst 6407 6416 6 6422 6424
refl 6351
law 6426
subst 6415 6351 6 6425 6427
subst 6413 6351 6411 6414 6428
refl 6
law 6430
subst 6412 6 6411 6429 6431
subst 6407 6411 6 6432 6414
mp 6406 6410 6433
mp 6376 6405 6434
= 7 6351
imp 6436 86
all 6437
imp 6438 86
imp 188 3197
imp 3959 6440
= 560 17
imp 6442 86
all 6443
imp 6444 86
imp 110 3892
imp 6445 6446
all 6447
spec 127 6 885
spec 6448 195 6449
spec 6441 6389 6450
mp 175 6451 885
= 195 6389
= 6 1
imp 6454 188
spec 112 195 885
spec 6455 6389 6456
= 1 6351
spec 15 1 885
spec 14 51 6459
refl 6389
law 6461
subst 6458 6389 252 6460 6462
= 6351 1
s 2773
= 6416 195
add0 1
law 6467
refl 6465
law 6469
subst 6466 2773 1 6468 6470
addS 1 0
law 6472
subst 6464 6465 195 6471 6473
subst 6458 6389 195 6474 6462
subst 6454 6389 252 6460 6475
subst 6454 252 6389 6463 6476
mp 6453 6457 6477
mp 6439 6452 6478
mp 6372 6435 6479
mp 6355 6368 6480
intro 6481
gen 6482
gen 6483
mp 356 6348 6484
intro 6485
imp 320 86
all 6487
imp 6488 86
imp 3602 86
all 6490
imp 6491 86
spec 6490 1 885
imp 533 3602
imp 600 3628
all 6495
imp 3722 3655
all 6497
all 6498
spec 324 114 885
spec 6499 17 6500
spec 6496 5 6501
spec 6494 1 6502
mp 291 6503 885
mp 320 6493 6504
intro 6505
mp 6492 885 6506
intro 6507
gen 6508
mp 293 885 6509
intro 6510
dne 6511
mp 6489 885 6512
intro 6513
gen 6514
mp 296 4562 6515
intro 6516
dne 6517
mp 351 885 6518
intro 6519
= 5 5
imp 193 6521
+ 56 17
= 6523 17
imp 6524 86
all 6525
imp 6526 86
imp 6527 86
imp 188 6528
imp 6529 86
imp 256 6530
imp 6531 86
imp 6522 6532
imp 6533 86
spec 349 5 885
intro 2314
mp 6522 885 6536
mp 6531 6537 4627
intro 6538
mp 6534 6535 6539
intro 6540
mp 351 885 6541
intro 6542
mp 194 6520 6543
intro 6544
dne 6545
gen 6546
gen 6547
mp 353 6486 6548
intro 6549
mp 303 885 4664
mp 286 885 4655
spec 311 5 885
mp 290 885 3737
intro 6554
dne 6555
mp 288 6553 6556
intro 6557
mp 313 6552 6558
intro 6559
intro 6560
mp 317 6551 6561
intro 6562
intro 6563
gen 6564
gen 6565
gen 6566
gen 6567
mp 325 6550 6568
intro 6569
spec 257 1 885
mp 256 6571 885
imp 697 86
all 6573
imp 6574 86
imp 3529 86
all 6576
imp 6577 86
subst 327 5 195 885 2314
= 7 170
imp 6580 86
all 6581
imp 6582 86
+ 3975 5
= 6584 129
imp 6585 86
all 6586
imp 6587 86
imp 6588 86
imp 6583 6589
imp 6590 86
imp 6591 86
all 6592
spec 281 1 885
spec 280 17 6594
+ 3987 1
= 6596 425
imp 6597 86
imp 3177 6598
imp 6599 86
imp 6600 86
all 6601
imp 6602 86
imp 6603 86
all 6604
imp 6605 86
= 7 561
imp 6607 86
all 6608
imp 6609 86
+ 566 1
= 6611 760
imp 6612 86
imp 6610 6613
imp 6614 86
imp 6615 86
all 6616
imp 6617 86
imp 6618 86
all 6619
imp 6620 86
spec 6619 1 885
= 171 264
imp 6623 86
all 6624
imp 6625 86
imp 6626 6586
imp 6627 86
spec 6601 5 885
mp 6626 885 885
mp 6585 6630 885
intro 6631
mp 6628 6629 6632
intro 6633
mp 6603 6622 6634
intro 6635
mp 6621 885 6636
intro 6637
gen 6638
mp 6587 885 6639
intro 6640
dne 6641
intro 6642
mp 6588 885 885
intro 6644
intro 6645
mp 6590 885 6646
intro 6647
dne 6648
mp 6588 6643 6649
intro 6650
mp 6583 885 885
intro 6652
intro 6653
mp 6590 885 6654
intro 6655
dne 6656
mp 6583 6651 6657
intro 6658
mp 6591 6659 885
mp 6606 885 6660
intro 6661
gen 6662
mp 6593 6595 6663
intro 6664
dne 6665
subst 6578 195 5 6579 6666
mp 6575 885 6667
intro 6668
gen 6669
mp 198 6572 6670
intro 6671
dne 6672
intro 6673
gen 6674
gen 6675
mp 300 6570 6676
intro 6677
= 270 170
imp 6679 86
all 6680
imp 6681 86
imp 6682 86
imp 268 6683
imp 6684 86
imp 6685 86
all 6686
imp 6687 86
imp 280 6688
all 6689
= 6584 0
imp 6691 86
all 6692
imp 6693 86
imp 6694 86
imp 6583 6695
imp 6696 86
imp 6697 86
all 6698
imp 6699 86
ind 280
+ 55 0
= 6702 0
imp 6703 86
all 6704
imp 6705 86
imp 6706 86
imp 262 6707
imp 6708 86
spec 6698 0 885
spec 262 1 885
mp 262 885 6711
* 195 0
+ 6713 0
= 6714 0
spec 6704 0 885
* 6 0
+ 6717 0
= 6718 1
mul0 195
law 6720
add0 6713
law 6722
subst 6719 6713 0 6721 6723
mp 6715 6716 6724
intro 6725
mp 6706 6712 6726
intro 6727
mp 6709 6710 6728
intro 6729
mp 6700 6701 6730
+ 569 5
= 6732 264
imp 6733 86
all 6734
imp 6735 86
imp 6736 86
imp 3177 6737
imp 6738 86
imp 6739 86
all 6740
imp 6741 86
mp 274 885 885
intro 6743
intro 6744
mp 276 885 6745
intro 6746
dne 6747
* 561 1
+ 6749 5
= 6750 559
imp 6751 86
all 6752
imp 6753 86
imp 6754 86
imp 6610 6755
imp 6756 86
imp 6757 86
all 6758
imp 6759 86
= 6 264
imp 6761 86
s 170
+ 6763 1
= 6764 559
imp 6765 86
all 6766
imp 6767 86
+ 569 170
= 6769 264
imp 6770 86
all 6771
imp 6772 86
imp 6773 86
imp 6768 6774
imp 6775 86
spec 6758 6 885
= 171 559
imp 6778 86
all 6779
imp 6780 86
imp 6413 86
s 264
+ 6783 1
= 6784 5
imp 6785 86
all 6786
imp 6787 86
imp 6782 6788
imp 3197 6789
spec 212 6 885
spec 6790 264 6791
mp 6781 6792 885
mp 6762 6793 885
mp 6768 885 6794
+ 269 6
= 6796 170
spec 6771 1 885
+ 566 170
= 6799 1
s 270
+ 566 17
s 6802
= 6803 195
refl 6801
law 6805
subst 6804 270 17 885 6806
addS 269 5
law 6808
subst 6800 6801 170 6807 6809
mp 6797 6798 6810
intro 6811
mp 6773 6795 6812
intro 6813
mp 6776 6777 6814
intro 6815
mp 6760 885 6816
intro 6817
+ 569 0
= 6819 264
imp 6820 86
all 6821
imp 6822 86
imp 6823 86
imp 3888 6824
imp 6825 86
spec 6758 0 885
spec 262 114 885
mp 3888 885 6828
* 264 195
+ 6830 0
= 6831 170
spec 6821 195 885
+ 4406 0
= 6834 1
+ 269 264
= 4249 1
+ 61 1
+ 61 170
= 6838 6839
= 1 559
subst 6412 6 264 885 6431
refl 264
law 6843
subst 6841 264 6 6842 6844
+ 55 6
refl 6846
law 6847
subst 6840 6 264 6845 6848
subst 6837 6796 170 6810 6849
mulS 264 1
law 6851
add0 6830
law 6853
subst 6835 6830 6836 6852 6854
subst 6835 6836 170 6850 6855
mp 6832 6833 6856
intro 6857
mp 6823 6829 6858
intro 6859
mp 6826 6827 6860
intro 6861
mp 6760 885 6862
intro 6863
mp 6762 6818 6864
intro 6865
dne 6866
mp 6760 885 6867
intro 6868
gen 6869
mp 273 6748 6870
intro 6871
dne 6872
intro 6873
mp 268 885 885
intro 6875
intro 6876
mp 276 885 6877
intro 6878
dne 6879
mp 268 6874 6880
mp 6742 885 6881
intro 6882
gen 6883
mp 279 885 6884
intro 6885
dne 6886
intro 6887
gen 6888
mp 6690 6731 6889
gen 6890
mp 282 6678 6891
intro 6892
gen 4651
mp 263 6893 6894
intro 6895
spec 200 1 885
mp 194 6897 4625
intro 6898
gen 6899
mp 258 6896 6900
intro 6901
mp 94 885 2321
spec 89 1 885
mp 89 885 6904
intro 885
intro 6906
gen 6907
mp 244 6905 6908
intro 6909
mp 247 6903 6910
intro 6911
gen 6912
mp 251 6902 6913
intro 6914
spec 216 1 885
spec 215 0 6916
mp 235 6917 885
mp 104 6918 4556
intro 6919
gen 6920
mp 237 6915 6921
intro 6922
imp 119 86
= 223 222
= 115 129
imp 6926 86
all 6927
imp 6928 86
= 222 1089
imp 6930 3233
imp 6929 6931
= 1089 223
imp 6933 601
imp 6363 6934
all 6935
spec 228 5 885
spec 6936 17 6937
spec 6932 1 6938
imp 3187 86
imp 6940 3160
spec 208 17 885
spec 6941 5 6942
mp 6924 6943 885
mp 679 6939 6944
* 114 6
= 1 6946
refl 222
law 6948
subst 6947 222 223 885 6949
mp 6925 6945 6950
subst 327 5 17 6951 2314
mp 37 885 6952
intro 6953
= 1089 222
imp 6955 2867
imp 134 6956
= 1579 223
imp 6958 3803
imp 5997 6959
all 6960
spec 228 17 885
spec 6961 5 6962
spec 6957 1 6963
mp 119 6964 885
mp 224 6965 885
mp 37 885 6966
intro 6967
mp 6924 6954 6968
intro 6969
dne 6970
intro 6971
gen 6972
gen 6973
gen 6974
mp 232 6923 6975
intro 6976
* 1 6
= 6978 0
= 129 130
+ 129 0
= 1 6981
refl 3560
law 6983
subst 6982 3560 114 3562 6984
subst 6980 0 1 4623 6985
subst 6091 115 17 885 6986
intro 6987
= 6838 0
= 1986 0
imp 6990 193
spec 220 61 885
spec 6991 1 6992
+ 1985 5
= 6994 1
* 5 170
= 1 6996
mulS 1 5
law 6998
refl 6978
law 7000
subst 6997 6978 6838 6999 7001
subst 6995 6978 0 885 7002
mp 6989 6993 7003
mp 193 6988 7004
intro 7005
+ 6946 6978
+ 6946 0
= 7007 7008
+ 1 6996
= 7010 2773
= 6996 0
imp 7011 7012
* 17 264
+ 1 7014
= 7015 13
= 7014 5
imp 7016 7017
all 7018
spec 46 6978 885
spec 7019 0 7020
spec 7013 6946 7021
* 129 170
+ 7023 6996
= 7024 1
* 115 6
* 5854 170
= 7027 1
* 17 6
* 114 170
= 7030 1
+ 7023 0
= 1 7032
add0 6946
law 7034
refl 7008
law 7036
subst 7033 7008 6946 7035 7037
= 1 7023
refl 6946
law 7040
subst 7039 6946 7029 885 7041
subst 7031 6946 7008 7038 7042
* 1 170
= 7027 7044
refl 7026
law 7046
subst 7045 115 17 885 7047
subst 7028 7029 7008 7043 7048
+ 1249 114
+ 61 7050
+ 1 7051
= 1 7027
* 5509 6411
+ 5 129
+ 51 17
* 7055 7056
= 7057 1
+ 1 61
+ 7059 7050
+ 5 1985
+ 7061 1
+ 5 1986
= 7062 7063
spec 23 1 885
spec 22 61 7065
spec 7064 7050 7066
* 1 6411
* 114 6411
+ 7068 7069
* 5 7056
* 129 7056
+ 7071 7072
= 7073 1
+ 7059 7069
+ 7061 7072
= 7076 7062
= 7072 1
+ 114 1249
spec 5126 1249 5127
* 114 51
+ 7081 150
* 129 51
+ 7083 148
= 7084 1
+ 114 150
+ 129 148
= 7087 130
refl 7086
law 7089
subst 7088 150 1249 1298 7090
+ 1 148
= 7084 7092
spec 53 114 885
refl 7082
law 7095
subst 7093 7081 114 7094 7096
subst 7085 7086 7079 7091 7097
* 129 252
+ 7083 461
= 7099 7100
* 425 8
+ 426 428
= 7102 7103
all 7104
spec 71 114 885
spec 7105 51 7106
spec 7101 5 7107
subst 7078 7082 7079 7098 7108
subst 7078 7079 7050 7080 7109
refl 7075
law 7111
subst 7077 7069 7050 7110 7112
+ 1 7072
= 7073 7114
= 7071 1
+ 52 61
* 5 51
+ 7118 1985
+ 1 1985
= 7119 7120
spec 53 1 885
refl 7117
law 7123
subst 7121 52 1 7122 7124
* 5 252
+ 7118 56
= 7126 7127
spec 71 1 885
spec 70 51 7129
spec 7128 5 7130
subst 7116 7117 7059 7125 7131
refl 7070
law 7133
subst 7115 7068 7059 7132 7134
subst 7074 7075 7060 7113 7135
* 7055 1
+ 56 461
= 7137 7138
spec 77 1 885
spec 76 114 7140
spec 7139 6411 7141
subst 7058 7070 7060 7136 7142
subst 7058 7060 7052 7067 7143
* 5509 6
* 7055 170
= 7146 7137
refl 7145
law 7148
subst 7147 6 6411 6429 7149
spec 5126 1 5127
subst 7045 115 5509 7151 7047
subst 7028 7145 7054 7150 7152
subst 7028 7054 7052 7144 7153
subst 7053 7026 7052 7154 7047
+ 7050 7059
+ 779 129
+ 7157 7061
= 7158 1
+ 61 114
+ 1 7160
+ 1249 7161
+ 1985 129
+ 5 7163
+ 779 7164
= 7165 1
+ 1249 7160
+ 1 7167
+ 779 7163
+ 5 7169
= 7170 8
+ 779 1986
+ 779 1
+ 1985 7173
= 7172 7174
+ 1246 8
+ 1246 1
+ 5 7177
= 7176 7178
all 7179
spec 34 1249 885
spec 7180 61 7181
spec 7175 114 7182
refl 7168
law 7184
subst 7171 7167 7051 7183 7185
+ 779 8
+ 5 7173
= 7187 7188
spec 7180 1 7181
spec 7189 7160 7190
subst 7166 7168 7052 7186 7191
+ 114 7059
+ 1249 7193
+ 129 7061
+ 779 7195
= 7196 7173
= 7195 1
+ 114 61
+ 1 7199
+ 129 1985
+ 5 7201
= 7202 8
spec 5126 61 5127
refl 7200
law 7205
subst 7203 7199 7160 7204 7206
+ 129 8
+ 5 130
= 7208 7209
+ 425 8
+ 5 3937
= 7211 7212
all 7213
spec 34 114 885
spec 7214 1 7215
spec 7210 61 7216
subst 7198 7200 7161 7207 7217
refl 7194
law 7219
subst 7197 7193 7161 7218 7220
+ 7157 1
+ 779 130
= 7222 7223
+ 1246 5
+ 7225 1
= 7226 7176
all 7227
spec 23 1249 885
spec 7228 114 7229
spec 7224 7059 7230
subst 7159 7194 7162 7221 7231
subst 7159 7162 7052 7192 7232
+ 7050 6978
+ 7157 6996
= 7235 7222
= 6996 1
= 6996 56
subst 7238 6 6411 6429 7001
subst 7237 7068 7059 7132 7239
refl 7234
law 7241
subst 7236 6978 7059 7240 7242
= 7024 7010
= 7023 1
= 7023 461
subst 7246 6 6411 6429 7041
subst 7245 7069 7050 7110 7247
refl 7007
law 7249
subst 7244 6946 7050 7248 7250
subst 7025 7234 7156 7243 7251
subst 7025 7156 7052 7233 7252
subst 7025 7052 7026 7155 7253
subst 7025 7026 7008 7049 7254
mp 7009 7022 7255
mp 6979 7006 7256
mp 2867 885 7257
intro 7258
gen 7259
mp 118 885 7260
intro 7261
dne 7262
intro 7263
intro 7264
gen 7265
gen 7266
gen 7267
mp 229 6977 7268
intro 7269
+ 5 195
= 7271 0
= 195 0
imp 7272 7273
imp 219 7274
all 7275
= 2773 0
imp 7277 797
ind 219
mp 7278 7279 4617
= 9 0
nz 8
law 7282
s 18
= 7284 1
+ 17 6
= 1 7286
addS 5 1
law 7288
refl 7271
law 7290
subst 7287 7271 9 7289 7291
subst 7285 7271 0 885 7292
mp 7281 7283 7293
intro 7294
dne 7295
intro 7296
intro 7297
gen 7298
mp 7276 7280 7299
gen 7300
mp 221 7270 7301
intro 7302
= 171 17
imp 7304 86
all 7305
imp 7306 86
spec 183 5 885
spec 6448 1 6449
spec 3199 5 7309
imp 603 3197
imp 123 7311
spec 212 5 885
spec 7312 1 7313
mp 110 7314 885
mp 189 7315 885
mp 188 7310 7316
mp 206 7317 885
mp 7307 7308 7318
intro 7319
dne 7320
intro 7321
intro 7322
gen 7323
gen 7324
mp 217 7303 7325
intro 7326
mp 194 6897 885
= 560 114
imp 7329 86
all 7330
imp 7331 86
spec 7330 1 885
+ 559 5
= 7334 1
= 1 135
refl 137
law 7337
subst 7336 137 17 885 7338
subst 302 17 137 7339 4659
= 7334 130
+ 51 5509
+ 114 195
+ 129 6
= 1 7344
= 7344 1
+ 114 252
+ 129 6411
= 7348 1
+ 51 115
+ 51 5854
= 7351 252
refl 7350
law 7353
subst 7352 115 5509 7151 7354
+ 129 252
+ 51 130
= 7356 7357
spec 7214 51 7215
spec 7358 1 7359
subst 7349 7350 7342 7355 7360
= 7344 130
refl 7343
law 7363
subst 7362 195 252 6476 7364
subst 7346 7347 7342 7361 7365
subst 7345 7343 7342 7366 7364
+ 51 114
+ 7368 1
+ 51 129
+ 7370 5
= 7371 1
+ 7370 1
= 7373 7357
+ 6411 1
+ 51 8
= 7375 7376
all 7377
spec 23 51 885
spec 7378 114 7379
spec 7374 1 7380
subst 7372 7350 7342 7355 7381
= 7334 13
= 559 1
spec 5126 51 5127
= 1 6390
= 6390 1
s 3560
s 6981
= 7389 195
refl 7388
law 7391
subst 7390 3560 114 3562 7392
addS 114 0
law 7394
subst 7387 7388 264 7393 7395
refl 6377
law 7397
subst 7386 6377 264 7396 7398
subst 7384 6377 7368 7385 7399
refl 581
law 7401
subst 7383 264 7368 7400 7402
subst 7335 7369 7342 7382 7403
subst 7335 7342 7343 7367 7404
subst 7341 195 5 6579 7405
subst 7335 137 17 7340 7406
mp 3190 7333 7407
intro 7408
mp 7332 885 7409
intro 7410
gen 7411
mp 198 7328 7412
intro 7413
dne 7414
mp 3193 885 7415
intro 7416
= 114 115
= 1 3560
add0 17
law 7420
refl 6417
law 7422
subst 7419 6417 17 7421 7423
subst 7418 0 1 4623 7424
subst 2910 25 5 885 7425
mp 37 885 7426
intro 7427
dne 7428
mp 3193 885 7429
intro 7430
mp 194 7417 7431
intro 7432
dne 7433
mp 3193 885 7434
intro 7435
gen 7436
mp 109 885 7437
intro 7438
dne 7439
intro 7440
intro 7441
gen 7442
gen 7443
mp 213 7327 7444
intro 7445
imp 188 86
= 8 170
imp 7448 86
all 7449
imp 7450 86
imp 7447 7451
all 7452
imp 208 7453
all 7454
imp 104 86
imp 7456 235
all 7457
ind 208
mp 104 885 4556
intro 7460
dne 7461
intro 7462
gen 7463
mp 7458 7459 7464
= 8 559
imp 7466 86
all 7467
imp 7468 86
spec 177 1 885
spec 176 17 7470
spec 6941 1 885
imp 3187 3920
spec 177 17 885
spec 7473 1 7474
mp 123 7475 885
subst 3892 195 5 6579 7476
mp 3193 885 7477
intro 7478
mp 4519 7472 7479
mp 4523 7471 7480
subst 7469 195 5 6579 7481
mp 3089 885 7482
intro 7483
gen 7484
mp 198 7328 7485
intro 7486
dne 7487
mp 7451 885 7488
intro 7489
= 8 264
imp 7491 86
all 7492
imp 7493 86
spec 104 6 885
subst 7494 0 1 4623 7495
mp 7451 885 7496
intro 7497
mp 194 7490 7498
intro 7499
dne 7500
intro 7501
gen 7502
intro 7503
gen 7504
mp 7455 7465 7505
mp 209 7446 7506
intro 7507
imp 7273 86
= 6 195
imp 7510 86
all 7511
imp 7512 86
imp 7509 7513
imp 200 7514
all 7515
imp 797 86
= 0 195
imp 7518 86
all 7519
imp 7520 86
imp 7517 7521
ind 200
mp 797 885 2070
intro 7524
dne 7525
intro 7526
mp 7522 7523 7527
= 195 195
spec 7511 1 885
refl 195
law 7531
mp 7529 7530 7532
intro 7533
intro 7534
intro 7535
gen 7536
mp 7516 7528 7537
mp 201 7508 7538
intro 7539
mp 188 7310 885
spec 112 1 885
spec 111 5 7542
subst 327 5 1 885 2314
mp 1958 7543 7544
mp 206 7541 7545
mp 7307 7308 7546
intro 7547
intro 7548
gen 7549
gen 7550
mp 192 7540 7551
intro 7552
nz 1
law 7554
= 7271 5045
+ 1 6
= 7557 2773
= 6 0
imp 7558 7559
+ 1 170
= 7561 13
= 170 5
imp 7562 7563
all 7564
spec 46 195 885
spec 7565 0 7566
spec 7560 5 7567
= 7286 1
+ 170 5
= 7570 1
= 1 6417
refl 5045
law 7573
subst 7572 5045 5 5047 7574
subst 7571 5 5045 7575 885
+ 51 13
= 1 7570
+ 7056 5
= 7579 1
+ 51 18
= 7581 252
refl 7376
law 7583
subst 7582 8 13 5942 7584
+ 7056 1
+ 51 25
= 7586 7587
spec 7378 5 7379
spec 7588 1 7589
subst 7580 7376 7577 7585 7590
= 7570 13
refl 7
law 7593
subst 7592 6 6411 6429 7594
subst 7571 7375 7577 7591 7595
subst 7578 7 7577 7596 7594
+ 5 252
+ 17 6411
= 7599 1
+ 17 252
= 7601 7587
+ 114 8
+ 5 115
= 7603 7604
all 7605
spec 34 5 885
spec 7606 51 7607
spec 7602 1 7608
subst 7600 7376 7577 7585 7609
= 7286 25
subst 7611 195 252 6476 7291
subst 7569 7598 7577 7610 7612
subst 7569 7577 7 7597 7613
subst 7569 7 5045 7576 7614
mp 7556 7568 7615
mp 7273 7555 7616
mp 86 885 7617
intro 7618
gen 7619
mp 181 885 7620
intro 7621
dne 7622
intro 7623
gen 7624
mp 184 7553 7625
intro 7626
spec 3957 1 885
+ 264 5
= 7629 195
= 1 137
refl 25
law 7632
subst 7631 25 5 885 7633
subst 327 5 25 7634 2314
= 7629 1
+ 51 42
s 25
s 137
= 1 7639
= 7639 1
+ 42 51
+ 5478 51
= 7643 1
+ 1 7056
= 7598 7376
spec 34 1 885
spec 33 51 7647
spec 7646 17 7648
+ 1 6349
+ 5 6377
= 7651 8
spec 5510 51 5511
refl 7650
law 7654
subst 7652 6349 7056 7653 7655
+ 5478 1
= 7657 7604
spec 22 17 7065
spec 7658 51 7659
subst 7644 7650 7645 7656 7660
subst 7644 7645 7637 7649 7661
s 42
= 1 7643
+ 42 0
s 7665
+ 5478 0
s 7667
= 7668 195
add0 42
law 7670
refl 7666
law 7672
subst 7669 7665 42 7671 7673
addS 42 0
law 7675
subst 7644 7666 7663 7674 7676
refl 7642
law 7678
subst 7664 7642 7663 7677 7679
= 7639 195
refl 7638
law 7682
subst 7681 25 42 5512 7683
subst 7641 7663 7642 7680 7684
subst 7641 7642 7637 7662 7685
subst 7640 7638 7637 7686 7683
+ 7368 5
= 7688 1
+ 51 137
= 7690 252
refl 7587
law 7692
subst 7691 25 42 5512 7693
= 7369 7350
spec 7378 17 7379
spec 7695 1 7696
subst 7689 7587 7637 7694 7697
= 7629 13
= 264 1
= 1 6377
= 6377 1
= 7388 195
refl 6418
law 7704
subst 7703 6417 17 7421 7705
addS 17 0
law 7707
subst 7702 6418 170 7706 7708
refl 6349
law 7710
subst 7701 6349 170 7709 7711
subst 7700 6349 7056 7653 7712
refl 171
law 7714
subst 7699 170 7056 7713 7715
subst 7636 7586 7637 7698 7716
subst 7636 7637 7638 7687 7717
subst 7630 25 5 7635 7718
mp 172 7628 7719
intro 7720
mp 3959 885 7721
intro 7722
gen 7723
mp 109 885 7724
intro 7725
dne 7726
intro 7727
gen 7728
gen 7729
mp 178 7627 7730
intro 7731
spec 132 1 885
+ 115 5
= 7734 18
= 5977 115
= 5854 114
imp 7736 7737
+ 425 17
+ 7739 1
= 7740 8
= 7739 5
imp 7741 7742
all 7743
spec 40 115 885
spec 7744 17 7745
spec 7738 5 7746
+ 5854 17
= 7748 1
+ 1 5478
+ 135 5
= 1 7751
= 7751 1
+ 5773 5
= 7754 1
+ 5 5509
spec 7606 1 7607
spec 32 114 7757
+ 17 5854
= 7759 25
refl 7604
law 7761
subst 7760 115 5509 7151 7762
+ 5773 1
+ 17 130
= 7764 7765
= 161 7603
all 7767
spec 23 5 885
spec 7768 114 7769
spec 7766 1 7770
subst 7755 7604 7756 7763 7771
subst 7755 7756 7750 7758 7772
= 7751 13
refl 161
law 7775
subst 7774 137 5478 5798 7776
subst 7753 7657 7750 7773 7777
subst 7752 161 7750 7778 7776
+ 5509 5
+ 7055 17
= 7781 1
+ 1 137
+ 5 135
= 7784 8
refl 7783
law 7786
subst 7785 137 5478 5798 7787
+ 7055 1
= 7789 7209
spec 22 114 7065
spec 7790 5 7791
subst 7782 7783 7750 7788 7792
= 7748 42
refl 7734
law 7795
subst 7794 115 5509 7151 7796
subst 7749 7780 7750 7793 7797
subst 7749 7750 161 7779 7798
subst 7749 161 18 885 7799
mp 7735 7747 7800
mp 116 7733 7801
intro 7802
mp 134 885 7803
intro 7804
gen 7805
mp 164 885 7806
intro 7807
dne 7808
intro 7809
gen 7810
gen 7811
gen 7812
mp 169 7732 7813
intro 7814
= 2633 148
imp 7816 86
all 7817
imp 7818 86
+ 1255 1
= 7820 1253
imp 7821 86
all 7822
imp 7823 86
+ 1249 461
+ 1253 7825
= 7826 148
spec 7822 7825 885
+ 779 61
+ 1255 7829
= 7830 2311
+ 760 17
= 1 7832
refl 5988
law 7834
subst 7833 5988 129 885 7835
subst 3616 129 5988 7836 4087
* 7832 5
+ 779 7838
+ 1255 7839
* 7832 1
= 7840 7841
= 1 5854
refl 115
law 7844
subst 7843 115 17 885 7845
subst 302 17 115 7846 4659
= 7840 1
+ 1249 1246
+ 1360 7849
+ 61 7850
* 5988 115
* 7832 5854
= 1 7853
= 7853 1
+ 5 425
* 7856 5509
+ 17 760
* 7858 7055
= 7859 1
+ 61 1249
+ 1360 1246
+ 7861 7862
+ 1985 779
+ 1430 2090
+ 7864 7865
= 7866 1
+ 1249 7862
+ 61 7868
+ 779 7865
+ 1985 7870
= 7871 1986
+ 1430 1
+ 779 7873
+ 1430 7173
= 7874 7875
spec 7180 1360 7181
spec 7876 1246 7877
refl 7869
law 7879
subst 7872 7868 7850 7878 7880
+ 7864 1
= 7882 7174
+ 784 5
+ 7884 1
+ 784 8
= 7885 7886
all 7887
spec 23 61 885
spec 7888 1249 7889
spec 7883 7862 7890
subst 7867 7869 7851 7881 7891
* 5 5509
* 425 5509
+ 7893 7894
* 17 7055
* 760 7055
+ 7896 7897
= 7898 1
+ 7861 7894
+ 7864 7897
= 7901 7882
= 7897 1
+ 428 1253
+ 1174 1255
= 7905 1
+ 1360 1253
+ 1430 1255
= 7908 7873
refl 7907
law 7910
subst 7909 1253 1246 1261 7911
+ 1 1255
= 7905 7913
refl 7904
law 7915
subst 7914 428 1360 1557 7916
subst 7906 7907 7862 7912 7917
* 760 8
+ 1174 910
= 7919 7920
spec 6262 1 6263
spec 7921 114 7922
subst 7903 7904 7862 7918 7923
refl 7900
law 7925
subst 7902 7894 7862 7924 7926
+ 1 7897
= 7898 7928
= 7896 1
+ 56 1249
+ 66 779
+ 1 779
= 7932 7933
= 67 1759
spec 63 5 885
spec 7935 1 7936
refl 7931
law 7938
subst 7934 56 61 7937 7939
* 114 8
+ 150 308
= 7941 7942
all 7943
spec 71 5 885
spec 7944 1 7945
spec 69 114 7946
subst 7930 7931 7861 7940 7947
refl 7895
law 7949
subst 7929 7893 7861 7948 7950
subst 7899 7900 7863 7927 7951
* 7858 1
+ 67 910
= 7953 7954
* 137 1
+ 308 56
= 7956 7957
all 7958
spec 77 5 885
spec 7959 425 7960
spec 7955 5509 7961
subst 7860 7895 7863 7952 7962
subst 7860 7863 7851 7892 7963
* 7856 115
* 7858 5854
= 7966 7953
refl 7965
law 7968
subst 7967 115 5509 7151 7969
* 1 5854
= 7853 7971
spec 5579 5 5580
refl 7852
law 7974
subst 7972 5988 7856 7973 7975
subst 7855 7965 7857 7970 7976
subst 7855 7857 7851 7964 7977
subst 7854 7852 7851 7978 7975
+ 1360 1249
+ 61 7980
+ 1246 7981
+ 1430 779
+ 1985 7983
+ 2090 7984
= 7985 1
+ 1246 7980
+ 61 7987
+ 2090 7983
+ 1985 7989
= 7990 1986
= 7989 1
+ 1246 1249
+ 1360 7993
+ 2090 779
+ 1430 7995
= 7996 7873
+ 2090 1
+ 1 2090
= 7998 7999
spec 15 1246 885
spec 8000 1249 8001
refl 7994
law 8003
subst 7997 7993 7849 8002 8004
+ 2090 7873
+ 1430 7998
= 8006 8007
+ 1610 8
+ 1610 1
+ 5 8010
= 8009 8011
all 8012
spec 34 1246 885
spec 8013 1360 8014
spec 8008 1249 8015
subst 7992 7994 7850 8005 8016
refl 7988
law 8018
subst 7991 7987 7850 8017 8019
+ 2090 1986
+ 1985 7998
= 8021 8022
spec 8013 61 8014
spec 8023 7980 8024
subst 7986 7988 7851 8020 8025
* 5988 1
+ 1249 8027
+ 1246 8028
+ 2090 7839
= 8030 7998
= 7839 1
+ 61 1360
+ 1249 8033
+ 1985 1430
+ 779 8035
= 8036 1
+ 1249 1360
+ 61 8038
+ 779 1430
+ 1985 8040
= 8041 1986
= 7173 7933
spec 15 1249 885
spec 8043 1360 8044
refl 8039
law 8046
subst 8042 8038 7980 8045 8047
spec 7175 1360 7182
subst 8037 8039 7981 8048 8049
= 7839 7173
= 7838 1
* 7856 1
* 7858 5
= 8054 1
+ 56 428
+ 66 1174
= 8057 1
+ 61 428
+ 1985 1174
= 8060 1986
refl 8059
law 8062
subst 8061 428 1360 1557 8063
= 8057 6231
refl 8056
law 8066
subst 8065 56 61 7937 8067
subst 8058 8059 8033 8064 8068
spec 7955 1 7961
subst 8055 8056 8033 8069 8070
= 7838 61
refl 8027
law 8073
subst 8072 5988 7856 7973 8074
subst 8052 8053 8033 8071 8075
refl 8028
law 8077
subst 8051 8027 8033 8076 8078
subst 8032 8034 7981 8050 8079
refl 8029
law 8081
subst 8031 8028 7981 8080 8082
+ 1 7839
= 7840 8084
+ 1253 8028
refl 8086
law 8087
subst 8085 1253 1246 1261 8088
subst 7848 8029 7982 8083 8089
subst 7848 7982 7851 8026 8090
subst 7848 7851 7852 7979 8091
subst 7842 115 17 7847 8092
subst 7831 5988 129 7837 8093
mp 7827 7828 8094
intro 8095
mp 7824 885 8096
intro 8097
gen 8098
mp 118 885 8099
intro 8100
dne 8101
mp 7819 885 8102
intro 8103
gen 8104
mp 133 885 8105
intro 8106
dne 8107
intro 8108
intro 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 160 7815 8114
intro 8115
+ 425 114
+ 8117 1
= 8118 135
imp 8119 86
all 8120
imp 8121 86
+ 760 129
+ 8123 1
= 8124 8117
imp 8125 86
all 8126
imp 8127 86
+ 8117 8
= 8129 135
spec 8126 8 885
+ 8123 18
= 8132 5509
+ 7832 1
= 8132 8134
= 8132 1
+ 114 425
+ 5 8137
+ 1 8138
+ 5988 115
+ 7832 5854
= 1 8141
= 8141 1
+ 7856 5509
+ 7858 7055
= 8145 1
+ 1 8137
+ 5 8147
spec 32 8137 7757
+ 425 5509
+ 5 8150
+ 760 7055
+ 17 8152
= 8153 25
= 8152 1
+ 1 8117
+ 5 8123
= 8157 8
spec 5579 114 5580
refl 8156
law 8160
subst 8158 8117 8137 8159 8161
+ 949 8
+ 5 5707
= 8163 8164
all 8165
spec 34 425 885
spec 8166 1 8167
spec 5469 114 8168
subst 8155 8156 8147 8162 8169
refl 8151
law 8171
subst 8154 8150 8147 8170 8172
+ 7858 1
+ 17 3942
= 8174 8175
spec 7768 425 7769
spec 8176 5509 8177
subst 8146 8151 8148 8173 8178
subst 8146 8148 8139 8149 8179
+ 7856 115
+ 7858 5854
= 8182 8174
refl 8181
law 8184
subst 8183 115 5509 7151 8185
+ 1 5854
= 8141 8187
refl 8140
law 8189
subst 8188 5988 7856 7973 8190
subst 8143 8181 8144 8186 8191
subst 8143 8144 8139 8180 8192
subst 8142 8140 8139 8193 8190
+ 8137 13
+ 129 760
+ 8196 5920
= 8197 1
+ 1 7856
+ 114 8199
+ 5 7858
+ 129 8201
= 8202 1
+ 114 7856
+ 1 8204
+ 129 7858
+ 5 8206
= 8207 8
+ 129 25
= 8209 7765
spec 7214 5 7215
spec 8210 425 8211
refl 8205
law 8213
subst 8208 8204 8138 8212 8214
spec 7210 7856 7216
subst 8203 8205 8139 8215 8216
+ 425 13
+ 114 8218
+ 760 5920
+ 129 8220
= 8221 130
= 8220 1
+ 1 5988
+ 5 7832
= 8225 8
refl 8224
law 8227
subst 8226 5988 7856 7973 8228
spec 5469 5 8168
subst 8223 8224 8199 8229 8230
refl 8219
law 8232
subst 8222 8218 8199 8231 8233
+ 8196 1
+ 129 3942
= 8235 8236
= 5989 7211
all 8238
spec 23 114 885
spec 8239 425 8240
spec 8237 13 8241
subst 8198 8219 8200 8234 8242
subst 8198 8200 8139 8217 8243
+ 8137 8
+ 8196 18
= 8246 8235
refl 8245
law 8248
subst 8247 8 13 5942 8249
+ 1 18
= 8132 8251
refl 8129
law 8253
subst 8252 8117 8137 8159 8254
subst 8136 8245 8195 8250 8255
subst 8136 8195 8139 8244 8256
subst 8136 8139 8140 8194 8257
subst 8135 115 17 7847 8258
subst 8133 5988 129 7837 8259
mp 8130 8131 8260
intro 8261
mp 8128 885 8262
intro 8263
gen 8264
mp 118 885 8265
intro 8266
dne 8267
mp 8122 885 8268
intro 8269
gen 8270
mp 133 885 8271
intro 8272
dne 8273
intro 8274
intro 8275
gen 8276
gen 8277
gen 8278
gen 8279
mp 147 8116 8280
intro 8281
= 7208 17
spec 3939 8 885
+ 425 18
= 8285 1
= 8285 13
= 1 7739
refl 5854
law 8289
subst 8288 5854 114 885 8290
subst 2795 114 5854 8291 2797
+ 1 7055
+ 7739 5
= 1 8294
= 8294 1
+ 17 425
+ 8297 5
= 8298 1
+ 5 4073
spec 32 129 7757
+ 17 5988
= 8302 25
spec 5235 1 5236
refl 7209
law 8305
subst 8303 130 4073 8304 8306
+ 8297 1
+ 17 3937
= 8308 8309
spec 7768 129 7769
spec 8310 1 8311
subst 8299 7209 8300 8307 8312
subst 8299 8300 8293 8301 8313
= 8294 13
spec 5235 5 5236
refl 5977
law 8317
subst 8315 5854 7055 8316 8318
subst 8296 7789 8293 8314 8319
subst 8295 5977 8293 8320 8318
+ 129 13
+ 425 5920
= 8323 1
+ 5 7739
= 8325 8
refl 8187
law 8327
subst 8326 5854 7055 8316 8328
spec 5470 1 5471
spec 7213 5 8330
subst 8324 8187 8293 8329 8331
= 8285 3937
refl 7208
law 8334
subst 8333 8 13 5942 8335
subst 8286 8322 8293 8332 8336
subst 8286 8293 5977 8321 8337
subst 8287 5854 114 8292 8338
subst 8286 115 17 7847 8339
mp 8283 8284 8340
intro 8341
mp 3941 885 8342
intro 8343
gen 8344
mp 118 885 8345
intro 8346
dne 8347
mp 6363 885 8348
intro 8349
gen 8350
mp 118 885 8351
intro 8352
dne 8353
intro 8354
intro 8355
gen 8356
gen 8357
gen 8358
mp 128 8282 8359
intro 8360
= 5045 1
spec 108 0 885
= 6417 1
subst 8364 5 1 885 5047
mp 8362 8363 8365
intro 8366
intro 8367
gen 8368
gen 8369
mp 113 8361 8370
intro 8371
spec 102 1 885
mp 3 8373 3752
intro 8374
gen 8375
mp 105 8372 8376
intro 8377
= 2773 1
spec 97 0 885
mp 8379 8380 6468
intro 8381
gen 8382
mp 100 8378 8383
intro 8384
* 1 0
= 8386 0
spec 92 0 885
mul0 1
law 8389
mp 8387 8388 8390
intro 8391
gen 8392
mp 95 8385 8393
intro 8394
spec 87 51 885
mp 53 8396 7122
intro 8397
gen 8398
mp 90 8395 8399
intro 8400
* 66 195
* 17 223
= 8402 8403
imp 81 8404
all 8405
* 56 0
* 5 8386
= 8407 8408
ind 81
* 66 0
= 8411 1
= 3549 67
= 1 4603
refl 8386
law 8415
subst 8414 8386 0 8390 8416
refl 4603
law 8418
subst 8413 0 8386 8417 8419
= 1 3549
mul0 5
law 8422
subst 8421 4603 0 8423 8419
subst 2754 4603 8408 8420 8424
mul0 56
law 8426
subst 8412 0 8408 8425 8427
mp 8409 8410 8428
* 528 6
= 8430 1
+ 79 66
* 528 5
+ 8433 528
= 8434 1
+ 80 66
* 114 66
+ 8437 528
= 8438 1
+ 56 5
* 17 8440
+ 66 17
* 114 8442
= 8443 308
= 1 7029
mulS 5 1
law 8446
refl 223
law 8448
subst 8445 223 8440 8447 8449
refl 8441
law 8451
subst 8444 8440 223 8450 8452
= 1 8443
* 114 287
+ 8437 308
= 8455 8456
* 129 8
+ 459 461
= 8458 8459
all 8460
spec 71 17 885
spec 8461 56 8462
spec 8457 5 8463
subst 8454 8441 8436 8464 8452
subst 8439 8441 8403 8453 8465
+ 1 528
= 8434 8467
refl 8432
law 8469
subst 8468 79 80 885 8470
subst 8435 8436 8403 8466 8471
mulS 66 1
law 8473
subst 8431 8432 8403 8472 8474
intro 8475
gen 8476
mp 8406 8429 8477
gen 8478
gen 8479
mp 84 8401 8480
intro 8481
* 5952 5
= 8483 1
* 1 18
* 5 5952
= 8486 1
+ 1759 61
+ 1249 1985
= 8489 1
+ 67 61
+ 150 1985
= 8492 690
spec 63 1 885
spec 62 5 8494
refl 8491
law 8496
subst 8493 61 56 8495 8497
= 8489 7120
spec 62 17 8494
refl 8488
law 8501
subst 8499 1759 67 8500 8502
subst 8490 8491 74 8498 8503
* 5 115
+ 1249 56
= 8505 8506
spec 70 17 7129
spec 8507 5 8508
subst 8487 8488 74 8504 8509
* 5952 1
* 1 5952
= 8511 8512
spec 63 18 885
spec 8513 1 8514
subst 8484 8485 74 8510 8515
gen 8516
gen 8517
gen 8518
mp 78 8482 8519
intro 8520
* 17 7271
+ 66 222
= 8522 8523
imp 69 8524
all 8525
* 5 2773
+ 56 4603
= 8527 8528
ind 69
* 17 5045
= 8531 1
= 66 1
+ 56 0
+ 66 0
= 8535 287
refl 8534
law 8537
subst 8536 0 4603 8424 8538
= 1 8535
add0 56
law 8541
subst 8540 8534 56 8542 8538
subst 8533 8534 8528 8539 8543
= 8531 67
refl 8527
law 8546
subst 8545 2773 1 6468 8547
subst 8532 56 8528 8544 8548
mp 8529 8530 8549
* 114 7286
= 8551 1
* 17 9
* 114 7284
= 8554 1
+ 65 17
* 114 18
+ 8557 114
= 8558 1
+ 68 17
+ 528 150
+ 8561 114
= 8562 1
+ 67 17
+ 66 8564
+ 150 114
+ 528 8566
= 8567 529
mulS 17 1
law 8569
subst 6947 222 8564 8570 6949
refl 8565
law 8572
subst 8568 8564 222 8571 8573
+ 8561 1
+ 528 690
= 8575 8576
+ 2873 1
+ 586 8
= 8578 8579
all 8580
spec 23 66 885
spec 8581 67 8582
spec 8577 17 8583
subst 8563 8565 8523 8574 8584
= 8558 5509
refl 8556
law 8587
subst 8586 65 68 885 8588
subst 8559 8560 8523 8585 8589
mulS 17 8
law 8591
subst 8555 8556 8523 8590 8592
= 8551 308
refl 8522
law 8595
subst 8594 7271 9 7289 8596
subst 8552 8553 8523 8593 8597
intro 8598
gen 8599
mp 8526 8550 8600
gen 8601
gen 8602
mp 72 8521 8603
intro 8604
* 195 5
= 223 8606
imp 62 8607
all 8608
= 8386 48
ind 62
= 4603 1
subst 8612 0 48 2805 8390
mp 8610 8611 8613
= 7029 1
= 8442 1
+ 61 5
* 6 17
= 1 8618
spec 59 1 885
spec 58 5 8620
refl 8606
law 8622
subst 8619 8606 8617 8621 8623
= 8442 42
refl 8440
law 8626
subst 8625 56 61 885 8627
subst 8616 8617 8606 8624 8628
subst 8615 8440 8606 8629 8447
intro 8630
gen 8631
mp 8609 8614 8632
gen 8633
mp 64 8605 8634
intro 8635
* 6 195
+ 223 195
= 8637 8638
imp 58 8639
all 8640
+ 8386 0
= 6713 8642
ind 58
= 6717 1
+ 4603 0
= 1 8646
add0 8386
law 8648
refl 8642
law 8650
subst 8647 8642 8386 8649 8651
subst 2754 8386 8642 8652 8417
subst 8645 0 8642 8653 6721
mp 8643 8644 8654
* 170 6
= 8656 1
+ 3972 170
= 8658 1
+ 57 6
+ 66 5
+ 8661 170
= 8662 1
+ 57 5
s 8664
+ 8661 17
s 8666
= 8667 1
+ 8440 1
s 8669
+ 8442 5
s 8671
= 8672 1
+ 8440 195
+ 8442 6
= 8675 7557
refl 8674
law 8677
subst 8676 8440 223 8450 8678
= 1 8675
addS 8440 1
law 8681
subst 8680 8674 8670 8682 8678
subst 8673 8674 8638 8679 8683
= 8667 195
+ 8661 1
+ 287 5
= 8686 8687
+ 3743 1
+ 529 5
= 8689 8690
all 8691
spec 29 56 885
spec 8692 1 8693
spec 8688 5 8694
refl 8665
law 8696
subst 8685 8664 8669 8695 8697
subst 8668 8670 8638 8684 8698
addS 57 5
law 8700
subst 8663 8665 8638 8699 8701
= 8658 7561
subst 8703 55 57 885 6848
subst 8659 8660 8638 8702 8704
mulS 6 1
law 8706
subst 8657 6846 8638 8705 8707
intro 8708
gen 8709
mp 8641 8655 8710
gen 8711
mp 60 8636 8712
intro 8713
= 7118 1
+ 8386 1
+ 4603 5
= 8717 1
= 8717 13
refl 8716
law 8720
subst 8719 8386 0 8390 8721
subst 8718 2 1 3752 8722
mulS 1 0
law 8724
subst 8715 8716 1 8723 8725
gen 8726
mp 54 8714 8727
intro 8728
* 0 195
= 8730 0
imp 49 8731
all 8732
* 0 0
= 8734 0
ind 49
mul0 0
law 8737
mp 8735 8736 8738
* 0 6
= 8740 1
+ 48 0
+ 807 0
= 8743 1
add0 48
law 8745
subst 8744 48 0 885 8746
mulS 0 1
law 8748
subst 8741 8742 0 8747 8749
intro 8750
gen 8751
mp 8733 8739 8752
mp 50 8729 8753
intro 8754
= 115 25
imp 8756 2867
= 130 8
imp 8758 3803
all 8759
spec 40 17 885
spec 8760 5 8761
spec 8757 1 8762
= 137 1
= 5478 1
spec 14 5 6459
subst 8765 13 8 8766 885
subst 8764 42 8 8767 5512
mp 36 8763 8768
intro 8769
gen 8770
gen 8771
gen 8772
mp 47 8755 8773
intro 8774
+ 17 195
= 8776 7271
imp 8777 37
imp 38 8778
all 8779
= 5045 2773
imp 8781 106
ind 38
subst 8364 2773 1 6468 885
subst 602 5045 1 8784 7575
intro 8785
mp 8782 8783 8786
= 7638 9
inj 25 8
law 8789
+ 114 6
= 8791 1
subst 8792 7271 9 7289 885
= 1 8791
addS 17 1
law 8795
refl 8776
law 8797
subst 8794 8776 7638 8796 8798
subst 7641 8776 9 8793 8799
mp 8788 8790 8800
mp 36 885 8801
intro 8802
intro 8803
gen 8804
mp 8780 8787 8805
gen 8806
gen 8807
mp 41 8775 8808
intro 8809
+ 114 18
= 8811 1
+ 5952 5
= 8813 1
+ 5920 1
+ 6043 1
+ 17 115
= 8816 8817
spec 7768 17 7769
spec 8818 1 8819
= 8813 13
spec 5510 5 5511
refl 19
law 8823
subst 8821 18 5920 8822 8824
subst 8814 8815 31 8820 8825
= 1 8813
+ 5952 1
+ 114 25
= 8828 8829
= 5977 7208
all 8831
spec 23 17 885
spec 8832 5 8833
spec 8830 1 8834
subst 8827 19 20 8835 8824
subst 8812 19 31 8826 8836
gen 8837
gen 8838
gen 8839
mp 35 8810 8840
intro 8841
+ 17 13
+ 137 17
= 1 8844
spec 8832 1 8833
spec 7767 5 8846
refl 26
law 8848
subst 8845 26 8843 8847 8849
= 8811 115
refl 20
law 8852
subst 8851 8 13 5942 8853
subst 8812 8843 26 8850 8854
subst 8814 20 26 8855 8835
gen 8856
gen 8857
gen 8858
mp 30 8842 8859
intro 8860
+ 18 195
+ 17 7271
= 8862 8863
imp 21 8864
all 8865
+ 8 0
+ 5 2773
= 8867 8868
ind 21
+ 18 0
= 8871 1
= 18 25
= 1 5045
refl 2773
law 8875
subst 8874 2773 1 6468 8876
refl 8
law 8878
subst 8873 1 2773 8877 8879
add0 8
law 8881
subst 8872 8 8868 8880 8882
mp 8869 8870 8883
+ 5952 6
= 8885 1
s 19
s 8813
= 8888 1
s 20
s 8811
= 8891 1
+ 17 9
+ 114 7284
= 8894 115
refl 8893
law 8896
subst 8895 9 7271 7292 8897
= 1 8894
addS 17 8
law 8900
subst 8899 8893 8890 8901 8897
subst 8892 8893 8863 8898 8902
= 8888 195
refl 8887
law 8905
subst 8904 19 20 885 8906
subst 8889 8890 8863 8903 8907
addS 18 1
law 8909
subst 8886 8887 8863 8908 8910
intro 8911
gen 8912
mp 8866 8884 8913
gen 8914
gen 8915
mp 24 8861 8916
intro 8917
+ 195 5
= 7271 8919
imp 14 8920
all 8921
= 2773 2
ind 14
= 1 5978
refl 2
law 8926
subst 8925 2 1 3752 8927
subst 8362 1 2 8928 6468
mp 8923 8924 8929
s 13
+ 6 17
= 1 8932
spec 11 1 885
spec 10 5 8934
refl 8919
law 8936
subst 8933 8919 8931 8935 8937
= 7284 195
refl 9
law 8940
subst 8939 8 13 885 8941
subst 7285 8931 8919 8938 8942
subst 7569 9 8919 8943 7289
intro 8944
gen 8945
mp 8922 8930 8946
gen 8947
mp 16 8918 8948
intro 8949
+ 6 195
s 7271
= 8951 8952
imp 10 8953
all 8954
+ 195 0
= 8956 6465
ind 10
+ 6 0
= 8959 1
subst 7510 1 2773 8877 7532
add0 195
law 8962
subst 8960 195 6465 8961 8963
mp 8957 8958 8964
+ 170 6
= 8966 1
s 7
s 7570
= 8969 1
s 9
s 7284
= 8972 195
refl 8971
law 8974
subst 8973 9 7271 7292 8975
= 8969 195
refl 8968
law 8978
subst 8977 7 9 885 8979
subst 8970 8971 8952 8976 8980
addS 6 1
law 8982
subst 8967 8968 8952 8981 8983
intro 8984
gen 8985
mp 8955 8965 8986
gen 8987
mp 12 8950 8988
intro 8989
+ 0 195
= 8991 195
imp 3 8992
all 8993
+ 0 0
= 8995 0
ind 3
add0 0
law 8998
mp 8996 8997 8999
+ 0 6
= 9001 1
s 2
s 5978
= 9004 195
refl 9003
law 9006
subst 9005 2 1 885 9007
addS 0 1
law 9009
subst 9002 9003 195 9008 9010
intro 9011
gen 9012
mp 8994 9000 9013
mp 4 8990 9014"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n3)) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))))) :=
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
