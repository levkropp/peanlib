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
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
= 11 1
imp 12 7
all 13
imp 14 7
v n2
= 16 0
imp 15 17
v n3
= 19 0
imp 20 17
+ 1 3
v n4
= 22 23
imp 24 7
all 25
imp 26 7
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 16 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 16
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 19
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 23 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 28 68
s 69
+ 70 3
s 44
* 72 19
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 23 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 50 88
all 89
all 90
s 19
+ 92 3
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 19
= 16 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
+ 28 3
= 123 5
imp 124 7
all 125
imp 126 7
s 5
+ 128 3
* 28 94
= 129 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 127 135
imp 136 7
imp 137 7
imp 122 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 27 143
imp 10 144
imp 145 7
imp 21 146
imp 147 7
imp 148 7
imp 18 149
imp 150 7
= 45 94
imp 152 7
all 153
imp 154 7
v n9
* 28 156
s 157
+ 158 3
= 159 74
imp 160 7
all 161
imp 162 7
+ 79 157
= 23 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 163 169
imp 170 7
imp 67 171
imp 155 172
all 173
all 174
s 23
* 176 28
s 177
= 93 178
imp 179 7
all 180
imp 181 7
* 3 178
+ 183 19
= 16 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 182 189
imp 190 7
imp 191 7
imp 175 192
imp 193 7
imp 194 7
imp 43 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 7
all 201
imp 202 7
= 123 23
imp 204 7
all 205
imp 206 7
+ 16 3
= 208 19
imp 209 7
all 210
imp 211 7
imp 207 212
imp 203 213
imp 151 214
imp 10 215
all 216
all 217
all 218
all 219
all 220"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 259 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 259 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 722 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 259 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 259 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 259 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 1359 89
imp 1363 89
imp 1375 533
hyp
spec 225 17 1377
spec 1376 5 1378
= 722 127
imp 1380 89
all 1381
imp 1382 89
spec 181 112 1377
= 1334 17
imp 1385 89
all 1386
imp 1387 89
= 1334 5
imp 1389 89
all 1390
imp 1391 89
imp 108 1392
imp 1388 1393
+ 927 1
= 1395 17
imp 1396 89
all 1397
imp 1398 89
= 1395 5
imp 1400 89
all 1401
imp 1402 89
imp 108 1403
imp 1399 1404
all 1405
spec 125 304 1377
spec 1406 1 1407
spec 1394 112 1408
= 228 260
imp 1410 89
all 1411
imp 1412 89
+ 260 1
= 1414 51
imp 1415 89
all 1416
imp 1417 89
imp 1418 1284
= 127 0
imp 1420 1284
= 169 862
imp 1422 89
all 1423
imp 1424 89
v n11
* 5 1426
s 1427
+ 1428 1
= 1429 286
imp 1430 89
all 1431
imp 1432 89
+ 291 1427
= 127 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 279 1441
imp 1425 1442
all 1443
all 1444
s 683
* 1446 5
s 1447
= 305 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 112
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
imp 1461 89
imp 1445 1462
imp 1463 89
imp 1464 89
imp 259 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
= 8 260
imp 1474 89
all 1475
imp 1476 89
= 1395 897
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1477 1482
imp 1483 89
imp 1484 89
imp 1473 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1263 1490
imp 1413 1491
imp 1492 89
imp 1421 1493
imp 1494 89
imp 1495 89
imp 1419 1496
imp 1497 89
= 722 112
imp 1499 89
all 1500
imp 1501 89
imp 1049 1302
all 1503
all 1504
imp 1505 1068
imp 1506 89
imp 1507 89
imp 259 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 1392
imp 1502 1517
imp 1498 1518
imp 1263 1519
imp 1413 1520
= 228 683
imp 1522 89
all 1523
imp 1524 89
= 233 260
imp 1526 89
all 1527
imp 1528 89
+ 683 1
= 1530 51
imp 1531 89
all 1532
imp 1533 89
imp 1534 1420
= 389 0
imp 1536 1420
= 169 1286
imp 1538 89
all 1539
imp 1540 89
v n12
* 5 1542
s 1543
+ 1544 1
= 1545 286
imp 1546 89
all 1547
imp 1548 89
+ 291 1543
= 127 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 279 1557
imp 1541 1558
all 1559
all 1560
s 280
* 1562 5
s 1563
= 305 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 112
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1561 1578
imp 1579 89
imp 1580 89
imp 259 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
= 8 683
imp 1590 89
all 1591
imp 1592 89
+ 1446 1
= 1594 281
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1601 89
imp 1589 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1529 1607
imp 1525 1608
imp 1609 89
imp 1537 1610
imp 1611 89
imp 1612 89
imp 1535 1613
imp 1614 89
imp 264 1442
all 1616
all 1617
imp 1618 322
imp 1619 89
imp 1620 89
imp 259 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 1403
imp 1388 1630
imp 1615 1631
imp 1529 1632
imp 1525 1633
all 1634
= 228 280
imp 1636 89
all 1637
imp 1638 89
= 233 683
imp 1640 89
all 1641
imp 1642 89
+ 280 1
= 1644 51
imp 1645 89
all 1646
imp 1647 89
imp 1648 1282
= 260 0
imp 1650 1282
v n13
* 5 1652
s 1653
+ 1654 1
= 1655 286
imp 1656 89
all 1657
imp 1658 89
+ 291 1653
= 127 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 279 1667
imp 1202 1668
all 1669
all 1670
imp 1671 1318
imp 1672 89
imp 1673 89
imp 259 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 8 280
imp 1683 89
all 1684
imp 1685 89
+ 1562 1
= 1687 1122
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1682 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1643 1700
imp 1639 1701
imp 1702 89
imp 1651 1703
imp 1704 89
imp 1705 89
imp 1649 1706
imp 1707 89
imp 264 1558
all 1709
all 1710
imp 1711 322
imp 1712 89
imp 1713 89
imp 259 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
= 1594 5
imp 1723 89
all 1724
imp 1725 89
imp 1722 1726
imp 1359 1727
imp 1708 1728
imp 1643 1729
imp 1639 1730
all 1731
all 1732
= 228 862
imp 1734 89
all 1735
imp 1736 89
+ 862 1
= 1738 51
imp 1739 89
all 1740
imp 1741 89
imp 1742 1282
v n14
* 5 1744
s 1745
+ 1746 1
= 1747 286
imp 1748 89
all 1749
imp 1750 89
+ 291 1745
= 127 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 279 1759
imp 1202 1760
all 1761
all 1762
imp 1763 1318
imp 1764 89
imp 1765 89
imp 259 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
= 1334 1287
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1333 1779
imp 1780 89
imp 1781 89
imp 1774 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 529 1787
imp 1737 1788
imp 1789 89
imp 1285 1790
imp 1791 89
imp 1792 89
imp 1743 1793
imp 1794 89
imp 264 1668
all 1796
all 1797
imp 1798 322
imp 1799 89
imp 1800 89
imp 259 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 1363
imp 1359 1810
imp 1795 1811
imp 529 1812
imp 1737 1813
all 1814
all 1815
all 1816
spec 1372 127 1377
spec 1817 112 1818
spec 1733 17 1819
spec 1635 5 1820
spec 1521 1 1821
mp 1276 1822 1377
imp 108 369
imp 237 1824
all 1825
spec 125 51 1377
spec 1826 1 1827
spec 1825 112 1828
imp 1516 369
imp 1629 369
all 1831
spec 1258 127 1377
= 233 227
imp 1834 89
all 1835
imp 1836 89
= 228 5
imp 1838 89
all 1839
imp 1840 89
imp 1841 369
imp 1837 1842
spec 1826 227 1827
spec 1843 127 1844
spec 102 51 1377
mp 1837 1845 1846
mp 1276 1847 1377
mp 1263 1833 1848
spec 1832 5 1849
spec 1830 1 1850
mp 1151 1851 1377
mp 369 1829 1852
mp 533 1853 1377
mp 529 1823 1854
mp 1355 1855 1377
mp 1359 1856 1377
mp 1151 1857 1377
mp 1363 1409 1858
mp 533 1859 1377
mp 1383 1384 1860
intro 1861
mp 1374 1379 1862
intro 1863
intro 1864
intro 1865
intro 1866
gen 1867
gen 1868
gen 1869
gen 1870
gen 1871
intro 1872
imp 1418 191
imp 1420 191
imp 1629 1485
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1263 1880
imp 1413 1881
imp 1882 89
imp 1875 1883
imp 1884 89
imp 1885 89
imp 1874 1886
imp 1887 89
imp 1888 1880
imp 1263 1889
imp 1413 1890
imp 1534 191
= 305 281
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 337 1897
imp 1898 89
imp 1899 89
imp 1722 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 237 1905
imp 1525 1906
imp 1907 89
imp 244 1908
imp 1909 89
imp 1910 89
imp 1892 1911
imp 1912 89
imp 1913 1905
imp 237 1914
imp 1525 1915
all 1916
spec 364 127 1377
spec 1917 112 1918
spec 1891 17 1919
mp 1276 1920 1377
mp 529 1921 1377
mp 1355 1922 1377
+ 975 1
= 1924 17
imp 1925 89
all 1926
imp 1927 89
* 17 683
= 1395 1929
imp 1930 89
all 1931
imp 1932 89
+ 1929 1
= 1934 5
imp 1935 89
all 1936
imp 1937 89
imp 1938 1403
imp 1933 1939
= 1594 17
imp 1941 89
all 1942
imp 1943 89
imp 108 1726
imp 1944 1945
all 1946
* 1 389
spec 125 306 1377
spec 1947 1948 1949
spec 1940 5 1950
mp 1338 1951 1377
imp 1505 1104
imp 1953 89
imp 1954 89
imp 259 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 169 1562
imp 1964 89
all 1965
imp 1966 89
imp 1967 1302
all 1968
all 1969
* 112 280
s 1971
+ 1972 1
s 927
* 1974 5
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1970 1990
imp 1991 89
imp 1992 89
imp 259 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 1334 127
imp 2002 89
all 2003
imp 2004 89
s 862
= 169 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 1442
all 2011
all 2012
* 127 862
s 2014
+ 2015 1
s 1446
* 2017 5
s 2018
= 2016 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 2014
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
imp 2032 89
imp 2013 2033
imp 2034 89
imp 2035 89
imp 259 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1202 1442
all 2045
all 2046
imp 2047 1318
imp 2048 89
imp 2049 89
imp 259 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1938
imp 2044 2059
imp 2005 2060
imp 1643 2061
= 233 280
imp 2063 89
all 2064
imp 2065 89
= 1395 389
imp 2067 89
all 2068
imp 2069 89
s 1286
= 169 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 1558
all 2076
all 2077
s 1562
* 2079 5
s 2080
= 722 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 127
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2078 2095
imp 2096 89
imp 2097 89
imp 259 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1425 1558
all 2107
all 2108
imp 2109 1462
imp 2110 89
imp 2111 89
imp 259 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 108
imp 2106 2121
imp 2070 2122
imp 2066 2123
all 2124
= 233 862
imp 2126 89
all 2127
imp 2128 89
= 1594 112
imp 2130 89
all 2131
imp 2132 89
s 1426
= 169 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 1668
all 2139
all 2140
s 2006
* 2142 5
s 2143
= 722 2144
imp 2145 89
all 2146
imp 2147 89
* 1 2144
+ 2149 127
= 17 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2148 2155
imp 2156 89
imp 2157 89
imp 2141 2158
imp 2159 89
imp 2160 89
imp 259 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1049 1668
all 2170
all 2171
imp 2172 1068
imp 2173 89
imp 2174 89
imp 259 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 108
imp 2169 2184
imp 2133 2185
imp 2129 2186
all 2187
all 2188
= 233 1286
imp 2190 89
all 2191
imp 2192 89
imp 1763 1221
imp 2194 89
imp 2195 89
imp 259 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 1049 1760
all 2205
all 2206
imp 2207 1068
imp 2208 89
imp 2209 89
imp 259 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 108
imp 2204 2219
imp 132 2220
imp 2193 2221
all 2222
all 2223
all 2224
spec 1271 389 1377
spec 2225 304 2226
spec 2189 17 2227
spec 2125 1948 2228
spec 2062 5 2229
spec 1843 389 1844
mp 1837 2231 1846
mp 1413 2232 1377
mp 1529 2230 2233
mp 1502 2234 1377
* 112 862
s 2236
+ 2237 1
= 2238 2019
imp 2239 89
all 2240
imp 2241 89
+ 2024 2236
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 89
imp 2013 2251
imp 2252 89
imp 2253 89
imp 259 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 1473 2262
imp 931 1558
all 2264
all 2265
* 112 1286
s 2267
+ 2268 1
= 2269 940
imp 2270 89
all 2271
imp 2272 89
+ 945 2267
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
imp 2281 89
imp 2266 2282
imp 2283 89
imp 2284 89
imp 259 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 1722 2293
all 2294
spec 968 389 1377
spec 2295 112 2296
spec 2263 1 2297
mp 1329 2298 1377
mp 2001 2235 2299
mp 1963 2300 1377
mp 1928 1952 2301
intro 2302
mp 1338 1377 1377
intro 2304
intro 2305
mp 1340 1377 2306
intro 2307
dne 2308
mp 1338 2303 2309
intro 2310
mp 1333 1377 1377
intro 2312
intro 2313
mp 1340 1377 2314
intro 2315
dne 2316
mp 1333 2311 2317
intro 2318
mp 1341 1377 1377
intro 2320
intro 2321
mp 1343 1377 2322
intro 2323
dne 2324
mp 1341 2319 2325
intro 2326
mp 1329 1377 1377
intro 2328
intro 2329
mp 1343 1377 2330
intro 2331
dne 2332
mp 1329 2327 2333
intro 2334
mp 1344 2335 1377
mp 1388 1377 2336
intro 2337
gen 2338
mp 1346 1923 2339
intro 2340
dne 2341
intro 2342
intro 2343
intro 2344
intro 2345
intro 2346
gen 2347
gen 2348
gen 2349
gen 2350
gen 2351
mp 1373 1873 2352
intro 2353
= 435 5
imp 2355 89
all 2356
imp 2357 89
imp 192 121
imp 2358 2359
spec 383 5 1377
spec 2360 1 2361
= 1277 127
imp 2363 89
all 2364
imp 2365 89
imp 1425 1302
all 2367
all 2368
= 1334 1448
imp 2370 89
all 2371
imp 2372 89
+ 1453 389
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 2381 89
imp 2369 2382
imp 2383 89
imp 2384 89
imp 259 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1329 2358
imp 2393 2394
imp 2366 2395
= 1414 389
imp 2397 89
all 2398
imp 2399 89
imp 1541 1442
all 2401
all 2402
= 722 1564
imp 2404 89
all 2405
imp 2406 89
+ 1569 127
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 89
imp 2403 2416
imp 2417 89
imp 2418 89
imp 259 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 1473 380
imp 2427 2428
imp 2400 2429
all 2430
= 1530 112
imp 2432 89
all 2433
imp 2434 89
= 169 1426
imp 2436 89
all 2437
imp 2438 89
imp 2439 1558
all 2440
all 2441
* 2006 5
s 2443
= 722 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 127
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2442 2458
imp 2459 89
imp 2460 89
imp 259 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 1049 1558
all 2470
all 2471
imp 2472 1068
imp 2473 89
imp 2474 89
imp 259 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 380
imp 2469 2484
imp 2435 2485
all 2486
all 2487
imp 1671 1221
imp 2489 89
imp 2490 89
imp 259 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2183 380
imp 2499 2500
imp 132 2501
all 2502
all 2503
all 2504
spec 1253 127 1377
spec 2505 112 2506
spec 2488 17 2507
spec 2431 5 2508
spec 2396 1 2509
mp 132 2510 1377
mp 1232 2511 1377
mp 1246 2512 1377
mp 380 2362 2513
= 0 1
imp 2515 89
imp 369 2516
spec 189 0 1377
spec 2517 1 2518
imp 1329 369
mp 1263 1833 1377
spec 1832 17 2521
spec 2520 1 2522
mp 1246 2523 1377
mp 369 2519 2524
= 1 5
refl 1
law 2527
subst 2526 1 0 1377 2528
mp 2515 2525 2529
intro 2530
mp 192 2514 2531
intro 2532
intro 2533
intro 2534
intro 2535
gen 2536
gen 2537
gen 2538
gen 2539
gen 2540
mp 1272 2354 2541
intro 2542
imp 1045 369
all 2544
imp 1256 2545
all 2546
imp 1017 369
all 2548
ind 1256
imp 388 912
all 2551
all 2552
imp 2553 1006
imp 2554 89
imp 2555 89
imp 259 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 1018
spec 1020 5 1377
spec 2565 1 2566
mp 1017 2567 1377
subst 2526 1 51 2568 2528
spec 92 51 1377
subst 369 51 1 2569 2570
intro 2571
gen 2572
mp 2549 2550 2573
= 169 1446
imp 2575 89
all 2576
imp 2577 89
imp 2578 300
all 2579
all 2580
s 723
* 2582 5
s 2583
= 305 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 112
= 17 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
imp 2597 89
imp 2581 2598
imp 2599 89
imp 2600 89
imp 259 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 1205 1318
imp 2610 89
imp 2611 89
imp 259 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
* 1 127
= 5 2621
imp 2622 89
imp 2620 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2609 2628
imp 931 1137
all 2630
all 2631
imp 2632 1034
imp 2633 89
imp 2634 89
imp 259 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 5 1948
imp 2644 89
imp 1516 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2643 2650
all 2651
spec 1090 17 1377
spec 2652 5 2653
spec 2629 1 2654
mp 1045 2655 1377
= 1 17
mp 1081 1377 1377
intro 2658
intro 2659
mp 1083 1377 2660
intro 2661
dne 2662
refl 5
law 2664
subst 2657 5 1080 2663 2665
spec 433 1 1377
spec 432 112 2667
imp 2620 369
spec 2669 1 1377
mp 1079 1377 1377
intro 2671
intro 2672
mp 1083 1377 2673
intro 2674
dne 2675
mp 1079 2670 2676
mp 369 2668 2677
mp 529 2678 1377
subst 369 1080 5 2666 2679
mp 237 1377 2680
intro 2681
gen 2682
mp 1086 2656 2683
intro 2684
dne 2685
intro 2686
gen 2687
intro 2688
gen 2689
mp 2547 2574 2690
intro 2691
gen 2692
mp 1259 2543 2693
intro 2694
imp 1629 89
all 2696
imp 1722 89
all 2698
imp 2699 89
spec 973 389 1377
spec 2700 1 2701
* 127 1
= 2703 112
imp 2704 89
all 2705
imp 2706 89
* 389 1
= 2708 5
imp 2709 89
all 2710
imp 2711 89
imp 1445 2382
imp 2713 89
imp 2714 89
imp 259 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
* 260 112
s 2724
+ 2725 1
= 2726 1448
imp 2727 89
all 2728
imp 2729 89
+ 1453 2724
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 2738 89
imp 1445 2739
imp 2740 89
imp 2741 89
imp 259 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
* 683 127
s 2751
+ 2752 1
= 2753 1564
imp 2754 89
all 2755
imp 2756 89
+ 1569 2751
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2764 89
imp 2765 89
imp 1561 2766
imp 2767 89
imp 2768 89
imp 259 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
* 127 5
= 2778 1
imp 1589 2779
imp 2777 2780
imp 2439 1668
all 2782
all 2783
imp 2784 2458
imp 2785 89
imp 2786 89
imp 259 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
= 305 2444
imp 2796 89
all 2797
imp 2798 89
+ 2449 112
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2807 89
imp 2784 2808
imp 2809 89
imp 2810 89
imp 259 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 104
imp 2795 2820
all 2821
imp 2207 1104
imp 2823 89
imp 2824 89
imp 259 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2218 104
imp 2833 2834
all 2835
all 2836
spec 1120 260 1377
spec 2837 127 2838
spec 2822 435 2839
spec 2781 17 2840
imp 676 1558
all 2842
all 2843
* 304 5
s 2845
= 2753 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 2751
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2844 2860
imp 2861 89
imp 2862 89
imp 259 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
+ 1426 683
= 169 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 1558
all 2877
all 2878
* 683 112
s 2880
+ 2881 1
+ 862 389
s 2883
* 2884 5
s 2885
= 2882 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 2880
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 89
imp 2879 2900
imp 2901 89
imp 2902 89
imp 259 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2483 2911
+ 1542 260
= 169 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 1668
all 2918
all 2919
* 280 112
s 2921
+ 2922 1
+ 1286 127
s 2924
* 2925 5
s 2926
= 2923 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 2921
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
imp 2940 89
imp 2920 2941
imp 2942 89
imp 2943 89
imp 259 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 1809 2952
all 2953
= 1395 1564
imp 2955 89
all 2956
imp 2957 89
+ 1569 260
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 2403 2967
imp 2968 89
imp 2969 89
imp 259 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2442 2808
imp 2979 89
imp 2980 89
imp 259 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 264 1760
all 2990
all 2991
imp 2992 322
imp 2993 89
imp 2994 89
imp 259 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
+ 1652 260
= 169 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 1760
all 3009
all 3010
+ 1426 127
s 3012
* 3013 5
s 3014
= 1162 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 1160
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3011 3029
imp 3030 89
imp 3031 89
imp 259 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3003 3040
all 3041
all 3042
imp 2989 3043
v n15
* 5 3045
s 3046
+ 3047 1
= 3048 286
imp 3049 89
all 3050
imp 3051 89
+ 291 3046
= 127 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 279 3060
imp 264 3061
all 3062
all 3063
imp 3064 322
imp 3065 89
imp 3066 89
imp 259 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 1156 3061
all 3076
all 3077
imp 3078 1180
imp 3079 89
imp 3080 89
imp 259 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3075 3089
all 3090
all 3091
imp 1809 3092
all 3093
spec 1197 260 1377
spec 3094 389 3095
spec 3044 112 3096
mp 2978 3097 1377
spec 2954 5 3098
spec 2912 1 3099
mp 1629 3100 1377
subst 2871 640 127 1377 3101
mp 2750 2841 3102
mp 2723 3103 1377
= 435 435
= 2703 2778
imp 3106 89
spec 3107 1 1377
refl 435
law 3109
mp 3105 3108 3110
intro 3111
subst 2712 435 17 3104 3112
mp 2707 1377 3113
intro 3114
gen 3115
mp 2697 2702 3116
intro 3117
dne 3118
mp 439 1377 3119
intro 3120
gen 3121
mp 131 1377 3122
intro 3123
dne 3124
intro 3125
intro 3126
intro 3127
gen 3128
gen 3129
gen 3130
gen 3131
gen 3132
mp 1254 2695 3133
intro 3134
+ 280 927
= 169 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 1137
all 3141
all 3142
+ 260 306
s 3144
* 3145 5
s 3146
= 1162 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 1160
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3143 3161
imp 3162 89
imp 3163 89
imp 259 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 2643 3172
all 3173
imp 1193 3174
all 3175
imp 388 300
all 3177
all 3178
imp 3179 1006
imp 3180 89
imp 3181 89
imp 259 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
+ 683 0
= 169 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 300
all 3196
all 3197
* 127 112
s 3199
+ 3200 1
+ 389 0
s 3202
* 3203 5
s 3204
= 3201 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 3199
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3198 3219
imp 3220 89
imp 3221 89
imp 259 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3190 3230
all 3231
ind 1193
+ 280 0
= 169 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 1137
all 3239
all 3240
+ 260 0
s 3242
* 3243 5
s 3244
= 305 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 112
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3241 3259
imp 3260 89
imp 3261 89
imp 259 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
= 1 69
= 70 17
imp 388 1137
all 3273
all 3274
imp 3275 1006
imp 3276 89
imp 3277 89
imp 259 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 1018
spec 1020 112 1377
spec 3287 1 3288
mp 3190 3289 1377
subst 2526 1 51 3290 2528
spec 53 5 1377
subst 3272 51 1 3291 3292
refl 59
law 3294
subst 3271 59 5 3293 3295
imp 676 1137
all 3297
all 3298
= 1334 2846
imp 3300 89
all 3301
imp 3302 89
+ 2851 389
= 17 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 89
imp 3299 3312
imp 3313 89
imp 3314 89
imp 259 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
+ 17 0
+ 112 0
= 1 3325
add0 17
law 3327
refl 3324
law 3329
subst 3326 3324 17 3328 3330
subst 3323 17 3324 3331 1377
subst 3270 5 59 3296 3332
intro 3333
gen 3334
mp 3232 3233 3335
imp 2578 1302
all 3337
all 3338
imp 3339 2598
imp 3340 89
imp 3341 89
imp 259 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
* 1 260
= 5 3351
imp 3352 89
imp 2058 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3350 3358
imp 931 1442
all 3360
all 3361
imp 3362 1034
imp 3363 89
imp 3364 89
imp 259 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
* 1 683
= 5 3374
imp 3375 89
imp 2483 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3373 3381
all 3382
spec 1090 127 1377
spec 3383 5 3384
spec 3359 1 3385
mp 2643 3386 1377
+ 862 1446
= 169 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 1302
all 3393
all 3394
* 260 127
s 3396
+ 3397 1
+ 683 723
s 3399
* 3400 5
s 3401
= 3398 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 3396
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3395 3416
imp 3417 89
imp 3418 89
imp 259 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
+ 1286 1562
= 169 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 1442
all 3433
all 3434
s 3136
* 3436 5
s 3437
= 305 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 112
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3435 3452
imp 3453 89
imp 3454 89
imp 259 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
* 435 389
* 2778 260
= 3465 1
* 112 1948
* 127 975
= 3468 2703
subst 2657 5 1948 1377 2665
refl 3467
law 3471
subst 3469 1948 5 3470 3472
* 1 935
= 1 3468
= 3468 1
* 1080 389
* 338 1
* 5 2703
= 3478 3479
spec 86 1 1377
spec 85 112 3481
spec 3480 389 3482
= 3465 3351
= 2703 2621
spec 66 112 1377
spec 3485 1 3486
refl 3464
law 3488
subst 3484 435 1080 3487 3489
= 1 3465
* 2778 1
* 127 59
= 3492 3493
* 389 5
* 3495 1
* 389 59
= 3496 3497
all 3498
spec 86 112 1377
spec 3499 1 3500
spec 3494 389 3501
subst 3491 3464 3467 3502 3489
subst 3476 3464 3477 3490 3503
subst 3476 3477 3474 3483 3504
subst 3475 3467 3474 3505 3472
subst 3466 3477 3474 3483 3490
subst 3466 3474 3467 3506 3507
subst 3466 3467 148 3473 3508
imp 676 1442
all 3510
all 3511
* 2751 862
s 3513
+ 3514 1
= 3515 2846
imp 3516 89
all 3517
imp 3518 89
+ 2851 3513
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3519 3525
imp 3526 89
imp 3527 89
imp 3512 3528
imp 3529 89
imp 3530 89
imp 259 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
s 133
+ 127 168
+ 389 112
s 3542
= 3543 1
+ 17 127
+ 51 3545
+ 389 304
= 1 3547
= 3547 1
+ 51 17
+ 127 3550
+ 51 112
+ 389 3552
= 3553 1
+ 51 133
+ 51 3542
= 3556 233
+ 1 389
= 1277 3558
spec 15 127 1377
spec 3559 17 3560
refl 3555
law 3562
subst 3557 133 3545 3561 3563
+ 389 233
+ 51 1277
= 3565 3566
+ 260 8
+ 5 1414
= 3568 3569
all 3570
spec 34 127 1377
spec 3571 51 3572
spec 3567 17 3573
subst 3554 3555 3546 3564 3574
= 3547 1277
= 304 1
+ 17 51
+ 1 112
= 113 3579
spec 15 17 1377
spec 3580 51 3581
+ 112 51
= 1 3583
= 3583 1
s 3324
s 3325
= 3587 193
refl 3586
law 3589
subst 3588 3324 17 3328 3590
addS 17 0
law 3592
subst 3585 3586 168 3591 3593
refl 3578
law 3595
subst 3584 3578 168 3594 3596
subst 3577 3578 3550 3582 3597
refl 3541
law 3599
subst 3576 168 3550 3598 3600
subst 3549 3551 3546 3575 3601
subst 3548 3541 3546 3602 3600
+ 3545 51
+ 112 389
+ 3605 51
= 3606 1
+ 51 127
+ 17 3608
+ 112 233
+ 51 113
= 3610 3611
+ 127 8
+ 5 128
= 3613 3614
all 3615
spec 34 17 1377
spec 3616 51 3617
spec 3612 127 3618
+ 127 51
+ 17 3620
+ 389 51
+ 112 3622
= 3623 113
spec 3559 51 3560
refl 3621
law 3626
subst 3624 3620 3608 3625 3627
+ 3605 1
+ 112 1277
= 3629 3630
+ 127 5
+ 3632 1
= 3633 3613
all 3634
spec 23 17 1377
spec 3635 127 3636
spec 3631 51 3637
subst 3607 3621 3609 3628 3638
subst 3607 3609 3546 3619 3639
s 3545
= 1 3606
+ 3545 0
s 3643
+ 3605 0
s 3645
= 3646 193
add0 3545
law 3648
refl 3644
law 3650
subst 3647 3643 3545 3649 3651
addS 3545 0
law 3653
subst 3607 3644 3641 3652 3654
refl 3604
law 3656
subst 3642 3604 3641 3655 3657
= 3543 193
refl 3540
law 3660
subst 3659 133 3545 3561 3661
subst 3544 3641 3604 3658 3662
subst 3544 3604 3546 3640 3663
subst 3544 3546 3541 3603 3664
+ 862 683
= 169 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 1302
all 3671
all 3672
+ 683 389
s 3674
* 3675 5
s 3676
= 2726 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 2724
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 89
imp 3673 3691
imp 3692 89
imp 3693 89
imp 259 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
+ 1286 280
= 169 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 1442
all 3708
all 3709
s 1152
* 3711 5
s 3712
= 305 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 112
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
imp 3726 89
imp 3710 3727
imp 3728 89
imp 3729 89
imp 259 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
s 3703
= 169 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 1442
all 3744
all 3745
s 3711
* 3747 5
s 3748
= 2238 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 2236
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
imp 3762 89
imp 3746 3763
imp 3764 89
imp 3765 89
imp 259 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3738 3774
spec 2295 133 2296
spec 3775 435 3776
= 2882 3713
imp 3778 89
all 3779
imp 3780 89
+ 3718 2880
= 17 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3781 3787
imp 3788 89
imp 3789 89
imp 3710 3790
imp 3791 89
imp 3792 89
imp 259 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 2058 3801
spec 3802 1 1377
mp 1516 3803 1377
mp 3702 3777 3804
subst 3539 3540 3541 3665 3805
subst 3463 3464 148 3509 3806
intro 3807
mp 2644 1377 1377
intro 3809
intro 3810
mp 2646 1377 3811
intro 3812
dne 3813
mp 2644 3808 3814
intro 3815
mp 1516 1377 1377
intro 3817
intro 3818
mp 2646 1377 3819
intro 3820
dne 3821
mp 1516 3816 3822
intro 3823
mp 2647 3824 1377
mp 3427 1377 3825
intro 3826
gen 3827
mp 2649 3387 3828
intro 3829
dne 3830
intro 3831
gen 3832
intro 3833
gen 3834
mp 3176 3336 3835
intro 3836
gen 3837
gen 3838
gen 3839
mp 1198 3135 3840
intro 3841
= 722 2584
imp 3843 89
all 3844
imp 3845 89
+ 2589 127
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 89
imp 2581 3855
imp 3856 89
imp 3857 89
imp 259 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 2609 104
imp 3866 3867
all 3868
all 3869
imp 1119 3870
all 3871
= 722 246
imp 3873 89
all 3874
imp 3875 89
+ 251 127
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 2553 3885
imp 3886 89
imp 3887 89
imp 259 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 2564 104
imp 3896 3897
all 3898
all 3899
ind 1119
= 17 1
imp 3190 1018
spec 1020 17 1377
spec 3903 1 3904
mp 2564 3905 1377
subst 2526 1 51 3906 2528
spec 3903 5 3904
mp 3896 3908 1377
subst 3902 51 1 3907 3909
intro 3910
intro 3911
gen 3912
gen 3913
mp 3900 3901 3914
= 17 2621
imp 3916 89
imp 2620 3917
imp 3918 89
imp 3919 89
all 3920
imp 1967 1137
all 3922
all 3923
= 305 1976
imp 3925 89
all 3926
imp 3927 89
+ 1981 112
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 3924 3937
imp 3938 89
imp 3939 89
imp 259 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 2369 1462
imp 3949 89
imp 3950 89
imp 259 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 2645
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3948 3964
imp 931 1302
all 3966
all 3967
imp 3968 1034
imp 3969 89
imp 3970 89
imp 259 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 1049 1442
all 3980
all 3981
imp 3982 1068
imp 3983 89
imp 3984 89
imp 259 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 3353
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3979 3998
all 3999
spec 1090 112 1377
spec 4000 17 4001
spec 3965 5 4002
mp 3866 4003 1377
= 17 1948
imp 4005 89
imp 3959 4006
imp 4007 89
imp 4008 89
all 4009
= 722 1976
imp 4011 89
all 4012
imp 4013 89
+ 1981 127
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 3924 4023
imp 4024 89
imp 4025 89
imp 259 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 2010 1302
all 4035
all 4036
= 305 2019
imp 4038 89
all 4039
imp 4040 89
+ 2024 112
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
imp 4037 4050
imp 4051 89
imp 4052 89
imp 259 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 2403 1578
imp 4062 89
imp 4063 89
imp 259 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 3353
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4061 4077
spec 3383 112 3384
spec 4078 5 4079
mp 4034 4080 1377
= 112 17
= 127 1
* 17 260
= 4084 1
= 1 112
mp 4005 1377 1377
intro 4087
intro 4088
mp 4007 1377 4089
intro 4090
dne 4091
refl 17
law 4093
subst 4086 17 1948 4092 4094
= 4084 3351
= 722 1448
imp 4097 89
all 4098
imp 4099 89
+ 1453 127
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4108 89
imp 2369 4109
imp 4110 89
imp 4111 89
imp 259 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
= 1334 1564
imp 4121 89
all 4122
imp 4123 89
+ 1569 389
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 2403 4133
imp 4134 89
imp 4135 89
imp 259 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4072 3902
imp 4144 4145
imp 2989 104
imp 2469 4147
all 4148
spec 4149 5 1377
spec 4146 1 4150
= 112 390
imp 4152 89
imp 4120 4153
mp 4120 1377 1377
intro 4155
intro 4156
mp 4154 1377 4157
intro 4158
dne 4159
mp 4120 4151 4160
mp 3959 1377 1377
intro 4162
intro 4163
mp 4007 1377 4164
intro 4165
dne 4166
mp 3959 4161 4167
refl 390
law 4169
subst 4096 5 1 4168 4170
subst 4085 1948 17 4095 4171
mp 4152 1377 1377
intro 4173
intro 4174
mp 4154 1377 4175
intro 4176
dne 4177
subst 4083 390 17 4172 4178
mp 4082 1377 4179
intro 4180
gen 4181
mp 4010 4081 4182
intro 4183
dne 4184
mp 37 1377 4185
intro 4186
gen 4187
mp 3921 4004 4188
intro 4189
dne 4190
intro 4191
intro 4192
gen 4193
gen 4194
intro 4195
gen 4196
mp 3872 3915 4197
gen 4198
mp 1121 3842 4199
intro 4200
imp 3921 89
= 112 1948
imp 4203 89
imp 3959 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
* 723 17
s 4210
= 7 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 5
= 112 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
imp 4224 89
all 4225
= 389 272
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 270 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
all 4236
spec 505 5 1377
spec 4237 1 4238
spec 503 112 4239
= 127 3351
imp 4241 89
imp 4072 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
spec 4245 1 1377
= 127 252
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 250 4253
imp 4254 89
= 260 272
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 270 4260
imp 4261 89
= 260 1129
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 1128 4267
imp 4268 89
imp 4262 4269
imp 1202 4270
all 4271
all 4272
= 169 1207
imp 4274 89
all 4275
imp 4276 89
+ 1212 17
= 127 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 4273 4286
imp 4287 89
imp 4288 89
imp 4255 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
spec 3957 17 1377
* 51 17
s 4296
= 228 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 51
= 112 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
* 284 127
s 4311
= 283 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 281
= 389 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 886 4325
imp 1049 4326
all 4327
all 4328
imp 4329 4225
imp 4330 89
imp 4331 89
imp 4310 4332
imp 4333 89
spec 4292 5 1377
mp 4310 1377 1377
= 305 1562
imp 4337 89
all 4338
imp 4339 89
= 7 549
imp 4341 89
all 4342
imp 4343 89
* 1 549
+ 4345 5
= 260 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
s 304
* 4354 389
s 4355
= 1124 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 1122
= 260 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
imp 4353 4369
imp 4340 4370
* 284 260
s 4372
= 1289 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 1287
= 683 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 692 4386
imp 2010 4387
all 4388
spec 4389 5 1377
spec 4371 1 4390
= 1530 1446
imp 4392 89
all 4393
imp 4394 89
= 305 280
imp 4396 89
all 4397
imp 4398 89
= 1644 5
imp 4400 89
all 4401
imp 4402 89
= 305 5
imp 4404 89
all 4405
imp 4406 89
imp 4403 4407
imp 4399 4408
= 722 17
imp 4410 89
all 4411
imp 4412 89
imp 108 1363
imp 4413 4414
all 4415
spec 125 6 1377
spec 4416 260 4417
spec 4409 927 4418
mp 1049 4419 1377
spec 102 260 1377
mp 4395 4420 4421
mp 2578 4391 4422
mp 886 4423 1377
intro 4424
intro 4425
gen 4426
gen 4427
mp 4329 1377 4428
mp 4224 4429 1377
intro 4430
mp 4331 4336 4431
intro 4432
mp 4334 4335 4433
intro 4434
mp 4294 4295 4435
intro 4436
mp 3959 1377 4437
* 2582 17
s 4439
= 977 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 975
= 112 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
= 722 4440
imp 4454 89
all 4455
imp 4456 89
+ 4445 127
= 112 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
* 1974 112
s 4466
= 1334 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 389
= 127 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
= 7 4467
imp 4481 89
all 4482
imp 4483 89
+ 4472 5
= 127 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 4083
imp 4480 4493
* 2017 127
s 4495
= 169 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 17
= 389 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
= 7 4496
imp 4510 89
all 4511
imp 4512 89
+ 4501 5
= 389 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 104
imp 4509 4522
all 4523
= 169 549
imp 4525 89
all 4526
imp 4527 89
+ 4345 17
= 260 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4353 104
imp 4536 4537
all 4538
all 4539
= 683 627
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 625 4545
imp 4546 89
= 683 776
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 775 4552
imp 4553 89
imp 4554 104
imp 4547 4555
all 4556
all 4557
all 4558
spec 789 17 1377
spec 4559 5 4560
spec 4540 306 4561
spec 4524 112 4562
spec 4494 1948 4563
mp 4465 4564 1377
= 1334 723
imp 4566 89
all 4567
imp 4568 89
= 1395 927
imp 4570 89
all 4571
imp 4572 89
* 927 112
s 4574
= 7 4575
imp 4576 89
all 4577
imp 4578 89
* 1 4575
+ 4580 5
= 127 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
= 899 4467
imp 4589 89
all 4590
imp 4591 89
+ 4472 897
= 127 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4588 4600
imp 4573 4601
imp 2578 4326
all 4603
spec 4604 127 1377
spec 4602 1 4605
spec 92 306 1377
mp 4569 4606 4607
mp 4224 4608 1377
mp 4453 4565 4609
mp 4203 4438 4610
intro 4611
mp 4206 4248 4612
intro 4613
mp 4247 1377 4614
intro 4615
gen 4616
mp 4226 4240 4617
intro 4618
dne 4619
intro 4620
mp 1033 1377 1377
intro 4622
intro 4623
mp 1035 1377 4624
intro 4625
dne 4626
mp 1033 4621 4627
intro 4628
mp 934 1377 1377
intro 4630
intro 4631
mp 1035 1377 4632
intro 4633
dne 4634
mp 934 4629 4635
intro 4636
mp 1036 1377 1377
intro 4638
intro 4639
mp 1038 1377 4640
intro 4641
dne 4642
mp 1036 4637 4643
intro 4644
mp 259 1377 1377
intro 4646
intro 4647
mp 1038 1377 4648
intro 4649
dne 4650
mp 259 4645 4651
intro 4652
mp 1039 4653 1377
mp 4209 1377 4654
intro 4655
gen 4656
mp 1041 1377 4657
intro 4658
dne 4659
mp 4202 1377 4660
intro 4661
gen 4662
mp 1044 1377 4663
intro 4664
dne 4665
intro 4666
gen 4667
gen 4668
gen 4669
mp 1091 4201 4670
intro 4671
= 5 51
= 17 51
= 722 4297
imp 4675 89
all 4676
imp 4677 89
+ 4302 127
= 112 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
= 7 4297
imp 4687 89
all 4688
imp 4689 89
+ 4302 5
= 112 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
= 112 1
imp 4698 4699
imp 4686 4700
* 51 112
s 4702
= 169 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 17
= 127 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
= 7 4703
imp 4717 89
all 4718
imp 4719 89
+ 4708 5
= 127 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 4728 104
imp 4716 4729
all 4730
= 260 627
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 625 4736
imp 4737 89
= 260 776
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 775 4743
imp 4744 89
imp 4745 104
imp 4738 4746
all 4747
all 4748
all 4749
spec 789 5 1377
spec 4750 1 4751
spec 787 0 4752
spec 4731 17 4753
spec 4701 51 4754
mp 1005 4755 1377
mp 259 4756 1377
intro 4757
mp 1005 1377 1377
intro 4759
intro 4760
mp 1007 1377 4761
intro 4762
dne 4763
mp 1005 4758 4764
intro 4765
mp 993 1377 1377
intro 4767
intro 4768
mp 1007 1377 4769
intro 4770
dne 4771
mp 993 4766 4772
intro 4773
mp 1008 1377 1377
intro 4775
intro 4776
mp 1010 1377 4777
intro 4778
dne 4779
mp 1008 4774 4780
intro 4781
mp 1010 1377 4648
intro 4783
dne 4784
mp 259 4782 4785
intro 4786
mp 1011 4787 1377
mp 4674 1377 4788
intro 4789
gen 4790
mp 1013 1377 4791
intro 4792
dne 4793
mp 4673 1377 4794
intro 4795
gen 4796
mp 1016 1377 4797
intro 4798
dne 4799
intro 4800
gen 4801
gen 4802
mp 1021 4672 4803
intro 4804
imp 1045 89
all 4806
imp 4807 89
imp 972 4808
all 4809
imp 1017 89
all 4811
imp 4812 89
ind 972
spec 4811 51 1377
spec 420 1 1377
mp 420 4815 4816
intro 4817
mp 4813 4814 4818
imp 2609 89
all 4820
imp 4821 89
* 1 17
spec 4820 4823 1377
* 112 260
s 4825
+ 4826 1
= 4827 2584
imp 4828 89
all 4829
imp 4830 89
+ 2589 4825
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 2581 4840
imp 4841 89
imp 4842 89
imp 259 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 1079 4851
* 112 683
s 4853
+ 4854 1
= 4855 940
imp 4856 89
all 4857
imp 4858 89
+ 945 4853
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 89
imp 2632 4868
imp 4869 89
imp 4870 89
imp 259 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 1151 4879
all 4880
spec 968 17 1377
spec 4881 5 4882
spec 4852 1 4883
mp 926 4884 1377
mp 965 4824 4885
intro 4886
mp 4822 1377 4887
intro 4888
gen 4889
mp 971 1377 4890
intro 4891
dne 4892
intro 4893
gen 4894
mp 4810 4819 4895
gen 4896
mp 974 4805 4897
intro 4898
* 127 260
s 4900
+ 4901 1
= 4902 2584
imp 4903 89
all 4904
imp 4905 89
+ 2589 4900
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
imp 4914 89
imp 2581 4915
imp 4916 89
imp 4917 89
imp 259 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
* 389 683
s 4927
+ 4928 1
= 4929 1976
imp 4930 89
all 4931
imp 4932 89
+ 1981 4927
= 17 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 89
imp 3924 4942
imp 4943 89
imp 4944 89
imp 259 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
= 7 546
imp 4954 89
all 4955
imp 4956 89
* 1 546
+ 4958 5
= 260 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 4966 279
imp 1967 4967
all 4968
all 4969
imp 4970 89
imp 4941 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 692 279
imp 2010 4979
all 4980
all 4981
imp 4982 89
imp 4049 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
* 17 127
= 862 831
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 829 4997
imp 4998 89
imp 4999 279
imp 264 5000
all 5001
all 5002
imp 5003 89
imp 321 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
all 5012
all 5013
spec 854 5 1377
spec 5014 1 5015
spec 852 304 5016
spec 4991 4992 5017
* 260 280
s 5019
+ 5020 1
= 5021 2019
imp 5022 89
all 5023
imp 5024 89
+ 2024 5019
= 17 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
imp 5033 89
imp 4037 5034
imp 5035 89
imp 5036 89
imp 259 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 2075 1442
all 5046
all 5047
* 683 862
s 5049
+ 5050 1
= 5051 2081
imp 5052 89
all 5053
imp 5054 89
+ 2086 5049
= 17 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5063 89
imp 5048 5064
imp 5065 89
imp 5066 89
imp 259 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 112 252
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 250 5080
imp 5081 89
= 389 1294
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 1293 5087
imp 5088 89
imp 4233 5089
imp 2010 5090
all 5091
all 5092
= 112 5026
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5025 5098
imp 5099 89
imp 5100 89
imp 5093 5101
imp 5102 89
imp 5103 89
imp 5082 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
spec 5073 5 1377
spec 5107 1 1377
= 228 4703
imp 5112 89
all 5113
imp 5114 89
+ 4708 51
= 127 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
= 233 927
imp 5124 89
all 5125
imp 5126 89
= 233 1446
imp 5128 89
all 5129
imp 5130 89
* 51 127
s 5132
= 7 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 5
= 389 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 5146 4698
imp 5131 5147
spec 4969 0 1377
spec 5148 51 5149
spec 425 389 1377
mp 5127 5150 5151
mp 5123 5152 1377
mp 259 1377 5153
= 5 683
imp 5155 89
* 284 389
s 5157
= 1124 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 1122
= 260 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
+ 284 1
= 5172 1562
imp 5173 89
all 5174
imp 5175 89
+ 4354 1
= 5177 2006
imp 5178 89
all 5179
imp 5180 89
* 4354 260
s 5182
= 7 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 5
= 683 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
* 4354 127
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 389 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5196 5211
imp 5181 5212
* 1 280
imp 838 4966
imp 2075 5215
all 5216
spec 5217 6 1377
spec 5213 5214 5218
= 5177 6
imp 5220 89
all 5221
imp 5222 89
imp 4407 5223
spec 175 6 1377
spec 5224 683 5225
mp 1202 5226 1377
mp 5176 5219 5227
= 305 862
imp 5229 89
all 5230
imp 5231 89
* 304 260
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 683 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
= 1289 5183
imp 5248 89
all 5249
imp 5250 89
+ 5188 1287
= 683 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5247 5259
imp 5232 5260
* 284 683
s 5262
= 1429 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 1427
= 280 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
imp 838 5276
imp 1541 5277
all 5278
spec 5279 5 1377
spec 5261 1 5280
mp 1202 5281 1377
all 5217
imp 2138 872
all 5284
all 5285
= 305 2006
imp 5287 89
all 5288
imp 5289 89
imp 783 5247
imp 5290 5291
imp 5286 5292
s 1542
= 169 5294
imp 5295 89
all 5296
imp 5297 89
* 168 862
s 5299
= 7 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 5
= 1286 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 838
imp 5298 5314
all 5315
all 5316
imp 4966 838
imp 2075 5318
imp 5317 5319
all 5320
* 168 1286
s 5322
= 7 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 5
= 1426 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 871
imp 676 5337
all 5338
all 5339
imp 692 871
imp 879 5341
imp 5340 5342
all 5343
all 5344
* 168 1426
s 5346
= 7 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5
= 1542 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 1286 685
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 682 5365
imp 5366 89
imp 5360 5367
imp 676 5368
all 5369
all 5370
= 280 802
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 800 5376
imp 5377 89
imp 5378 5313
imp 879 5379
imp 5371 5380
all 5381
all 5382
all 5383
* 168 1542
s 5385
= 7 5386
imp 5387 89
all 5388
imp 5389 89
* 1 5386
+ 5391 5
= 1652 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5390 5397
imp 5398 89
imp 5399 692
imp 676 5400
all 5401
all 5402
imp 886 5336
imp 879 5404
imp 5403 5405
all 5406
all 5407
all 5408
all 5409
= 1744 864
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 861 5415
imp 5416 89
imp 5417 692
imp 676 5418
all 5419
all 5420
= 1542 685
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 682 5426
imp 5427 89
imp 886 5428
imp 879 5429
imp 5421 5430
all 5431
all 5432
all 5433
all 5434
all 5435
spec 895 389 1377
spec 5436 127 5437
spec 5410 112 5438
spec 5384 17 5439
spec 5345 1446 5440
spec 5321 5 5441
spec 5293 1 5442
mp 5283 5443 1377
mp 1967 5444 1377
mp 279 5445 1377
mp 4966 5282 5446
mp 5171 5228 5447
intro 5448
= 25 280
imp 5450 89
all 5451
imp 5452 89
imp 3902 89
imp 5454 4407
imp 121 5455
spec 210 5 1377
spec 5456 683 5457
= 305 6
imp 5459 89
all 5460
imp 5461 89
imp 5462 121
spec 449 5 1377
spec 5463 683 5464
mp 1967 5465 1377
mp 5453 5458 5466
mp 5156 5467 1377
mp 1202 5449 5468
mp 1136 1377 5469
intro 5470
* 17 1286
s 5472
+ 5473 1
s 6
* 5475 127
s 5476
= 5474 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 5472
= 389 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
subst 2657 5 683 1377 2665
* 2142 127
s 5492
= 1289 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 1287
= 389 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
* 1562 112
s 5507
= 7 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 5
= 127 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
= 1594 5508
imp 5522 89
all 5523
imp 5524 89
+ 5513 683
= 127 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
* 2006 127
s 5534
= 1687 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 280
= 389 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
= 7 5535
imp 5549 89
all 5550
imp 5551 89
+ 5540 5
= 389 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
= 683 1
imp 5560 5561
imp 5548 5562
* 2071 389
s 5564
= 169 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 17
= 260 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
= 7 5565
imp 5579 89
all 5580
imp 5581 89
+ 5570 5
= 260 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 104
imp 5578 5591
all 5592
= 169 5234
imp 5594 89
all 5595
imp 5596 89
+ 5239 17
= 683 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
imp 5247 104
imp 5605 5606
all 5607
all 5608
= 280 627
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 625 5614
imp 5615 89
= 280 776
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 775 5621
imp 5622 89
imp 5623 104
imp 5616 5624
all 5625
all 5626
all 5627
spec 789 112 1377
spec 5628 17 5629
spec 5609 683 5630
spec 5593 260 5631
spec 5563 1 5632
* 1562 389
s 5634
= 1594 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 683
= 260 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
= 1687 1562
imp 5649 89
all 5650
imp 5651 89
+ 2006 1
= 5653 2006
imp 5654 89
all 5655
imp 5656 89
* 2006 260
s 5658
= 7 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5
= 683 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 5560
imp 5657 5673
spec 5217 683 1377
spec 5674 260 5675
spec 92 1446 1377
mp 5652 5676 5677
mp 5648 5678 1377
mp 5533 5633 5679
= 169 590
imp 5681 89
all 5682
imp 5683 89
* 1 590
+ 5685 17
= 389 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
subst 5693 5 683 1377 1377
mp 5521 5680 5694
subst 5506 260 1 5695 1377
subst 5490 683 5 5491 5696
mp 1136 1377 5697
intro 5698
mp 5156 5471 5699
intro 5700
dne 5701
intro 5702
intro 5703
gen 5704
gen 5705
mp 3924 1377 5706
mp 4941 5707 1377
intro 5708
mp 4944 5154 5709
intro 5710
mp 4947 5111 5711
intro 5712
mp 5109 5110 5713
intro 5714
intro 5715
mp 4970 1377 1377
intro 5717
intro 5718
mp 4972 1377 5719
intro 5720
dne 5721
mp 4970 5716 5722
intro 5723
mp 4941 1377 1377
intro 5725
intro 5726
mp 4972 1377 5727
intro 5728
dne 5729
mp 4941 5724 5730
intro 5731
mp 4973 5732 1377
mp 5075 1377 5733
intro 5734
gen 5735
mp 4975 1377 5736
intro 5737
dne 5738
mp 5045 1377 5739
intro 5740
gen 5741
mp 4978 5018 5742
intro 5743
dne 5744
intro 5745
mp 321 1377 1377
intro 5747
intro 5748
mp 916 1377 5749
intro 5750
dne 5751
mp 321 5746 5752
intro 5753
mp 915 1377 1377
intro 5755
intro 5756
mp 916 1377 5757
intro 5758
dne 5759
mp 915 5754 5760
intro 5761
mp 917 1377 1377
intro 5763
intro 5764
mp 919 1377 5765
intro 5766
dne 5767
mp 917 5762 5768
intro 5769
mp 919 1377 4648
intro 5771
dne 5772
mp 259 5770 5773
intro 5774
mp 920 5775 1377
mp 4953 1377 5776
intro 5777
gen 5778
mp 922 1377 5779
intro 5780
dne 5781
mp 4926 1377 5782
intro 5783
gen 5784
mp 925 1377 5785
intro 5786
dne 5787
intro 5788
gen 5789
gen 5790
gen 5791
mp 969 4899 5792
intro 5793
* 304 683
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 5
= 280 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
imp 5809 89
all 5810
imp 871 89
all 5812
imp 5813 89
= 1286 272
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 270 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
all 5824
spec 505 260 1377
spec 5825 389 5826
spec 5814 5 5827
= 169 5796
imp 5829 89
all 5830
imp 5831 89
+ 5801 17
= 280 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
* 306 280
s 5841
= 7 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 5
= 862 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
* 306 260
s 5856
= 169 5857
imp 5858 89
all 5859
imp 5860 89
* 1 5857
+ 5862 17
= 683 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5861 5868
imp 5869 89
= 7 5857
imp 5871 89
all 5872
imp 5873 89
+ 5862 5
= 683 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5874 5880
imp 5881 89
imp 5882 104
imp 5870 5883
* 723 683
s 5885
= 169 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 17
= 280 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
= 7 5886
imp 5900 89
all 5901
imp 5902 89
+ 5891 5
= 280 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 104
imp 5899 5912
all 5913
* 304 280
s 5915
= 169 5916
imp 5917 89
all 5918
imp 5919 89
* 1 5916
+ 5921 17
= 862 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5920 5927
imp 5928 89
= 7 5916
imp 5930 89
all 5931
imp 5932 89
+ 5921 5
= 862 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 104
imp 5929 5942
all 5943
all 5944
= 1286 627
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 625 5950
imp 5951 89
= 1286 776
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 775 5957
imp 5958 89
imp 5959 104
imp 5952 5960
all 5961
all 5962
all 5963
spec 789 389 1377
spec 5964 127 5965
spec 5945 17 5966
spec 5914 1 5967
spec 5884 5 5968
= 305 127
imp 5970 89
all 5971
imp 5972 89
= 722 389
imp 5974 89
all 5975
imp 5976 89
imp 5855 5882
imp 5977 5978
imp 264 5314
all 5980
spec 5981 17 1377
spec 5979 1 5982
mp 5973 5983 1377
mp 5809 5984 1377
mp 4353 5969 5985
mp 4536 5986 1377
subst 5855 1 5 5987 1377
mp 5840 1377 5988
intro 5989
gen 5990
mp 5811 5828 5991
intro 5992
dne 5993
intro 5994
intro 5995
intro 5996
gen 5997
gen 5998
gen 5999
gen 6000
gen 6001
gen 6002
gen 6003
mp 896 5794 6004
intro 6005
imp 533 454
imp 369 6007
all 6008
+ 389 17
+ 6010 1
= 6011 5
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
imp 6018 89
imp 369 6019
imp 6020 89
imp 6021 89
all 6022
+ 260 112
+ 6024 1
= 6025 5
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 457 6030
imp 6031 89
imp 6032 89
imp 369 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
spec 467 113 1377
spec 6038 5 6039
imp 871 279
imp 1049 6041
all 6042
all 6043
imp 6044 89
imp 1103 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 838 809
imp 264 6054
all 6055
all 6056
imp 6057 89
all 6058
= 1277 5
imp 6060 89
all 6061
imp 6062 89
imp 1333 454
imp 369 6064
all 6065
= 1414 5
imp 6067 89
all 6068
imp 6069 89
imp 871 809
imp 1049 6071
all 6072
all 6073
imp 6074 89
all 6075
imp 6076 89
imp 6070 6077
imp 6066 6078
imp 369 6079
= 1530 5
imp 6081 89
all 6082
imp 6083 89
imp 5313 809
imp 676 6085
all 6086
all 6087
imp 6088 89
all 6089
imp 6090 89
imp 6084 6091
imp 457 6092
imp 369 6093
all 6094
= 1426 685
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 682 6100
imp 6101 89
imp 6102 809
imp 676 6103
all 6104
all 6105
imp 6106 89
all 6107
imp 6108 89
imp 4403 6109
imp 457 6110
imp 369 6111
all 6112
all 6113
spec 822 127 1377
spec 6114 112 6115
spec 6095 17 6116
spec 6080 1 6117
mp 369 6118 1377
mp 6009 6119 1377
= 1277 6010
imp 6121 89
all 6122
imp 6123 89
= 1414 6024
imp 6125 89
all 6126
imp 6127 89
imp 6029 6070
imp 6128 6129
= 1530 17
imp 6131 89
all 6132
imp 6133 89
imp 108 6084
imp 6134 6135
all 6136
spec 125 127 1377
spec 6137 3632 6138
spec 6130 1 6139
= 3632 3632
spec 6122 5 1377
refl 3632
law 6143
mp 6141 6142 6144
intro 6145
mp 6124 6140 6146
mp 6015 6147 1377
mp 6063 6120 6148
= 1334 1207
imp 6150 89
all 6151
imp 6152 89
+ 1212 389
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 5313 279
imp 1202 6162
all 6163
all 6164
imp 6165 89
imp 6161 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
* 723 112
s 6175
= 722 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 127
= 5 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
= 127 4959
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 4957 6194
imp 6195 89
= 112 4959
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 4957 6201
imp 6202 89
imp 6196 6203
imp 1049 6204
all 6205
all 6206
imp 6207 89
imp 6189 6208
imp 6209 89
imp 6210 89
all 6211
imp 1333 581
imp 369 6213
all 6214
imp 1477 662
imp 369 6216
all 6217
* 927 127
s 6219
= 169 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 17
= 5 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
= 389 685
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 682 6238
imp 6239 89
imp 6240 699
imp 1202 6241
all 6242
all 6243
imp 6244 89
imp 6233 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 337 6250
imp 6218 6251
imp 658 6252
imp 337 537
imp 369 6254
all 6255
= 5 4529
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 4528 6261
imp 6262 89
= 260 831
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 829 6268
imp 6269 89
= 112 831
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 829 6275
imp 6276 89
imp 6270 6277
imp 676 6278
all 6279
all 6280
imp 6281 89
imp 6263 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 533 6287
imp 6256 6288
imp 529 6289
all 6290
spec 715 1 1377
spec 714 5 6292
spec 6291 112 6293
spec 6253 17 6294
mp 237 6295 1377
mp 6215 6296 1377
= 6025 17
imp 6298 89
all 6299
imp 6300 89
= 113 6024
imp 6302 89
all 6303
imp 6304 89
+ 683 127
= 128 6306
imp 6307 89
all 6308
imp 6309 89
+ 6306 1
= 6311 5
imp 6312 89
all 6313
imp 6314 89
imp 6315 794
imp 6310 6316
= 1277 17
imp 6318 89
all 6319
imp 6320 89
imp 108 6063
imp 6321 6322
all 6323
spec 125 17 1377
spec 6324 6010 6325
spec 6317 5 6326
+ 17 389
= 6328 6010
spec 6303 389 1377
spec 3580 389 3581
mp 6329 6330 6331
intro 6332
mp 6305 6327 6333
mp 6301 6334 1377
mp 117 6297 6335
= 1395 1448
imp 6337 89
all 6338
imp 6339 89
+ 1453 260
= 17 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
imp 5336 279
imp 1425 6349
all 6350
all 6351
imp 6352 89
imp 6348 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
spec 6359 1 1377
imp 871 6203
imp 1049 6363
all 6364
all 6365
imp 6366 89
imp 6189 6367
imp 6368 89
spec 6169 17 1377
mp 6189 1377 1377
= 389 5240
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 5238 6376
imp 6377 89
= 127 5240
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 5238 6383
imp 6384 89
imp 6378 6385
imp 4399 6386
= 389 831
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 829 6392
imp 6393 89
imp 6270 6394
imp 1425 6395
all 6396
spec 6397 5 1377
spec 6387 1 6398
mp 1049 6399 1377
* 304 862
s 6401
= 7 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 5
= 1286 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
imp 6415 6378
imp 4399 6416
imp 5336 6270
imp 1425 6418
all 6419
spec 6420 5 1377
spec 6417 1 6421
mp 1049 6422 1377
mp 871 6423 1377
mp 6196 6400 6424
intro 6425
intro 6426
gen 6427
gen 6428
mp 6366 6371 6429
intro 6430
mp 6369 6370 6431
intro 6432
mp 6171 6362 6433
intro 6434
intro 6435
mp 6207 1377 1377
intro 6437
intro 6438
mp 6209 1377 6439
intro 6440
dne 6441
mp 6207 6436 6442
intro 6443
intro 6371
intro 6445
mp 6209 1377 6446
intro 6447
dne 6448
mp 6189 6444 6449
intro 6450
mp 6210 6451 1377
mp 6361 1377 6452
intro 6453
gen 6454
mp 6212 6336 6455
intro 6456
dne 6457
mp 6174 1377 6458
intro 6459
gen 6460
mp 6059 6149 6461
intro 6462
dne 6463
intro 6464
mp 6015 1377 1377
intro 6466
intro 6467
mp 6017 1377 6468
intro 6469
dne 6470
mp 6015 6465 6471
intro 6472
mp 6009 1377 1377
intro 6474
intro 6475
mp 6017 1377 6476
intro 6477
dne 6478
mp 6009 6473 6479
intro 6480
mp 6018 1377 1377
intro 6482
intro 6483
mp 6020 1377 6484
intro 6485
dne 6486
mp 6018 6481 6487
intro 6488
mp 369 1377 1377
intro 6490
intro 6491
mp 6020 1377 6492
intro 6493
dne 6494
mp 369 6489 6495
intro 6496
mp 6021 6497 1377
mp 6053 1377 6498
intro 6499
gen 6500
mp 6023 6040 6501
intro 6502
dne 6503
gen 6504
gen 6505
gen 6506
gen 6507
mp 855 6006 6508
intro 6509
= 169 127
imp 6511 89
all 6512
imp 6513 89
imp 838 6203
imp 6514 6515
all 6516
all 6517
imp 6518 89
all 6519
imp 6520 89
imp 337 6521
all 6522
= 25 17
imp 6524 89
all 6525
imp 6526 89
spec 6522 5 1377
spec 92 5 1377
mp 6527 6528 6529
intro 6530
= 169 306
imp 6532 89
all 6533
imp 6534 89
imp 6535 6515
all 6536
all 6537
imp 6538 89
all 6539
imp 6540 89
imp 588 6541
imp 6522 6542
all 6543
= 2 17
imp 6545 89
all 6546
imp 6547 89
imp 388 810
all 6549
all 6550
imp 6551 89
all 6552
imp 6553 89
imp 6548 6554
ind 6522
= 0 272
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 270 6561
imp 6562 89
imp 4966 6563
imp 388 6564
all 6565
all 6566
spec 6552 0 1377
= 169 17
imp 6569 89
all 6570
imp 6571 89
spec 181 5 1377
= 305 0
imp 6574 89
all 6575
imp 6576 89
imp 97 4407
imp 6577 6578
spec 4416 0 4417
spec 6579 5 6580
mp 388 6581 1377
spec 97 5 1377
mp 6548 6582 6583
mp 6572 6573 6584
intro 6585
dne 6586
intro 6587
intro 6588
gen 6589
gen 6590
mp 6567 6568 6591
intro 6592
intro 6593
mp 6555 6556 6594
mp 337 1377 1377
= 169 723
imp 6597 89
all 6598
imp 6599 89
imp 871 699
imp 6600 6601
all 6602
all 6603
imp 6604 89
all 6605
imp 6606 89
imp 5247 89
all 6608
imp 838 89
all 6610
imp 6611 89
= 862 272
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 270 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
all 6622
spec 505 389 1377
spec 6623 127 6624
spec 6612 5 6625
imp 5313 6277
imp 931 6627
all 6628
all 6629
imp 6630 89
all 6631
imp 6632 89
* 306 389
s 6634
= 169 6635
imp 6636 89
all 6637
imp 6638 89
* 1 6635
+ 6640 17
= 5 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6394 6277
imp 264 6649
all 6650
all 6651
imp 6652 89
imp 6648 6653
imp 6654 89
imp 6655 89
all 6656
= 59 260
imp 6658 89
all 6659
imp 6660 89
imp 1333 6661
imp 369 6662
all 6663
* 723 260
s 6665
= 169 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 17
= 5 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
= 260 864
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 861 6684
imp 6685 89
= 112 864
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 861 6691
imp 6692 89
imp 6686 6693
imp 1049 6694
all 6695
all 6696
imp 6697 89
imp 6679 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 1333 6703
imp 6664 6704
imp 1263 6705
= 59 683
imp 6707 89
all 6708
imp 6709 89
imp 337 6710
imp 369 6711
all 6712
= 5 5833
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 5832 6718
imp 6719 89
= 683 5306
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 5304 6725
imp 6726 89
= 112 5306
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 5304 6732
imp 6733 89
imp 6727 6734
imp 676 6735
all 6736
all 6737
imp 6738 89
imp 6720 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 1477 6744
imp 6713 6745
imp 1529 6746
all 6747
= 280 685
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 682 6753
imp 6754 89
imp 6755 699
imp 676 6756
all 6757
all 6758
imp 6759 89
imp 672 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 337 6765
imp 665 6766
imp 658 6767
all 6768
all 6769
spec 715 5 1377
spec 6770 112 6771
spec 6748 17 6772
spec 6706 1 6773
mp 529 6774 1377
imp 1593 6661
imp 369 6776
spec 6777 1 1377
mp 369 6778 1377
= 128 260
imp 6780 89
all 6781
imp 6782 89
= 25 389
imp 6784 89
all 6785
imp 6786 89
imp 6063 108
imp 6787 6788
spec 125 1 1377
spec 124 112 6790
spec 6789 389 6791
mp 533 6792 1377
mp 6783 6793 1377
mp 1477 6779 6794
intro 6795
intro 6796
gen 6797
mp 540 6775 6798
= 1530 127
imp 6800 89
all 6801
imp 6802 89
imp 4403 108
imp 5453 6804
spec 124 260 6790
spec 6805 112 6806
* 306 683
s 6808
= 7 6809
imp 6810 89
all 6811
imp 6812 89
* 1 6809
+ 6814 5
= 280 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
imp 6822 1686
= 8 862
imp 6824 89
all 6825
imp 6826 89
imp 871 6827
all 6828
= 8 1286
imp 6830 89
all 6831
imp 6832 89
imp 5821 6833
all 6834
all 6835
spec 720 260 1377
spec 6836 389 6837
spec 6829 17 6838
spec 6823 1 6839
mp 5247 6840 1377
mp 1593 6807 6841
mp 6803 6842 1377
mp 533 6799 6843
imp 5336 6693
imp 2578 6845
all 6846
all 6847
imp 6848 89
all 6849
imp 6850 89
spec 6849 1 1377
= 5 389
imp 6853 89
= 305 683
imp 6855 89
all 6856
imp 6857 89
= 260 5934
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 5933 6863
imp 6864 89
= 127 5934
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 5933 6870
imp 6871 89
imp 6865 6872
imp 6858 6873
= 389 5306
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 5304 6879
imp 6880 89
imp 6727 6881
imp 1202 6882
all 6883
spec 6884 5 1377
spec 6874 1 6885
mp 264 6886 1377
* 304 1286
s 6888
= 7 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 5
= 1426 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6902 6865
imp 6858 6903
imp 5360 6727
imp 1202 6905
all 6906
spec 6907 5 1377
spec 6904 1 6908
mp 264 6909 1377
mp 5313 6910 1377
mp 6394 6887 6911
intro 6912
= 25 260
imp 6914 89
all 6915
imp 6916 89
spec 5456 389 5457
spec 5463 389 5464
mp 931 6919 1377
mp 6917 6918 6920
mp 6854 6921 1377
mp 264 6913 6922
mp 6277 1377 6923
intro 6924
* 6 280
s 6926
= 169 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 17
= 127 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
subst 2657 5 389 1377 2665
* 927 862
s 6942
= 7 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 5
= 1286 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
* 1446 280
s 6957
= 7 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 5
= 127 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
= 722 6943
imp 6972 89
all 6973
imp 6974 89
+ 6948 127
= 1286 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6975 6981
imp 6982 89
* 1446 1286
s 6984
= 1334 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 389
= 1426 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
= 7 6985
imp 6999 89
all 7000
imp 7001 89
+ 6990 5
= 1426 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
imp 7010 4083
imp 6998 7011
* 1562 1426
s 7013
= 169 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 17
= 1542 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
= 7 7014
imp 7028 89
all 7029
imp 7030 89
+ 7019 5
= 1542 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
imp 7039 104
imp 7027 7040
all 7041
* 304 1542
s 7043
= 169 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 17
= 1652 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
= 7 7044
imp 7058 89
all 7059
imp 7060 89
+ 7049 5
= 1652 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 104
imp 7057 7070
all 7071
all 7072
= 1744 627
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 625 7078
imp 7079 89
= 1744 776
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 775 7085
imp 7086 89
imp 7087 104
imp 7080 7088
all 7089
all 7090
all 7091
spec 789 862 1377
spec 7092 280 7093
spec 7073 389 7094
spec 7042 112 7095
spec 7012 1 7096
mp 6983 7097 1377
mp 6956 7098 1377
subst 6971 112 1 7099 1377
intro 7100
* 6 1286
s 7102
= 169 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 17
= 1426 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
= 1 260
refl 389
law 7118
subst 7117 389 5 6941 7119
subst 7116 5 389 7120 1377
mp 6956 7101 7121
subst 6940 389 5 6941 7122
mp 6277 1377 7123
intro 7124
mp 6854 6925 7125
intro 7126
dne 7127
intro 7128
intro 7129
gen 7130
gen 7131
mp 6630 6852 7132
intro 7133
intro 7134
mp 6652 1377 1377
intro 7136
intro 7137
mp 6654 1377 7138
intro 7139
dne 7140
mp 6652 7135 7141
intro 7142
mp 6648 1377 1377
intro 7144
intro 7145
mp 6654 1377 7146
intro 7147
dne 7148
mp 6648 7143 7149
intro 7150
mp 6655 7151 1377
mp 6851 1377 7152
intro 7153
gen 7154
mp 6657 6844 7155
intro 7156
dne 7157
mp 6633 1377 7158
intro 7159
gen 7160
mp 6609 6626 7161
intro 7162
dne 7163
mp 6607 1377 7164
intro 7165
gen 7166
mp 6520 6596 7167
intro 7168
dne 7169
intro 7170
= 25 168
imp 7172 89
all 7173
imp 7174 89
imp 186 108
imp 7175 7176
spec 124 193 6790
spec 7177 17 7178
spec 102 1 1377
mp 102 7179 7180
mp 588 7181 1377
mp 337 7171 7182
intro 7183
intro 7184
gen 7185
mp 6544 6595 7186
mp 6523 6531 7187
intro 7188
intro 7189
intro 7190
gen 7191
gen 7192
gen 7193
gen 7194
mp 823 6510 7195
intro 7196
+ 635 5
= 7198 389
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 775 7203
imp 7204 89
+ 635 17
= 7206 389
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 625 7211
imp 7212 89
= 305 6635
imp 7214 89
all 7215
imp 7216 89
* 6635 1
+ 7218 112
= 7219 260
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
= 7 6635
imp 7227 89
all 7228
imp 7229 89
+ 7218 5
= 7231 260
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 7238 3902
imp 7226 7239
* 6666 1
+ 7241 17
= 7242 683
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 6670 7247
imp 7248 89
= 7 6666
imp 7250 89
all 7251
imp 7252 89
+ 7241 5
= 7254 683
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7253 7259
imp 7260 89
imp 7261 104
imp 7249 7262
all 7263
= 746 280
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 745 7269
imp 7270 89
= 474 280
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 472 7276
imp 7277 89
imp 7278 104
imp 7271 7279
all 7280
all 7281
spec 765 127 1377
spec 7282 265 7283
spec 7264 5 7284
spec 7240 1 7285
+ 6640 5
= 260 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7230 7292
imp 7293 89
imp 7294 7238
* 678 1
+ 7296 5
= 7297 683
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 682 7302
imp 7303 89
imp 692 7304
all 7305
= 280 272
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 270 7311
imp 7312 89
= 488 280
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 270 7318
imp 7319 89
imp 7313 7320
all 7321
all 7322
spec 770 127 1377
spec 7323 112 7324
spec 7306 17 7325
spec 7295 5 7326
mp 634 7327 1377
mp 7213 7286 7328
spec 7295 1 7326
mp 783 7330 1377
mp 7205 7329 7331
intro 7332
intro 7333
gen 7334
gen 7335
gen 7336
gen 7337
gen 7338
mp 790 7197 7339
intro 7340
mp 270 1377 1377
intro 7342
intro 7343
mp 278 1377 7344
intro 7345
dne 7346
mp 270 1377 7347
mp 276 1377 1377
intro 7349
intro 7350
mp 278 1377 7351
intro 7352
dne 7353
spec 7208 1 1377
* 593 5
+ 7356 17
= 7357 1
= 1 389
refl 127
law 7360
subst 7359 127 272 1377 7361
= 7357 42
= 635 626
spec 66 266 1377
spec 7364 1 7365
refl 488
law 7367
subst 7363 487 271 7366 7368
subst 7358 272 127 7362 7369
mp 489 7355 7370
intro 7371
mp 7210 1377 7372
intro 7373
gen 7374
mp 275 7354 7375
intro 7376
dne 7377
mp 492 7348 7378
intro 7379
intro 7380
gen 7381
gen 7382
gen 7383
gen 7384
mp 771 7341 7385
intro 7386
imp 732 89
all 7388
+ 307 17
= 728 7390
+ 1 127
= 7392 3579
= 127 112
imp 7393 7394
= 3558 13
= 389 5
imp 7396 7397
all 7398
spec 46 112 1377
spec 7399 17 7400
spec 7395 307 7401
+ 4210 127
= 7403 1
= 260 1
* 723 1
+ 7406 112
+ 4210 112
= 7407 7408
imp 337 3902
imp 121 7410
spec 214 5 1377
spec 7411 1 7412
= 305 723
imp 7414 89
all 7415
imp 7416 89
= 722 927
imp 7418 89
all 7419
imp 7420 89
+ 1053 112
= 7422 260
+ 7406 127
= 7424 260
imp 7425 204
imp 7423 7426
imp 7421 7427
= 1334 1446
imp 7429 89
all 7430
imp 7431 89
+ 1206 127
= 7433 683
* 927 1
+ 7435 389
= 7436 683
imp 7437 204
imp 7434 7438
imp 7432 7439
all 7440
= 1395 1562
imp 7442 89
all 7443
imp 7444 89
+ 1447 389
= 7446 280
* 1446 1
+ 7448 17
= 7449 280
imp 7450 204
imp 7447 7451
imp 7445 7452
all 7453
all 7454
= 722 2006
imp 7456 89
all 7457
imp 7458 89
+ 1563 112
= 7460 862
* 1562 1
+ 7462 17
= 7463 862
imp 7464 204
imp 7461 7465
imp 7459 7466
all 7467
all 7468
all 7469
= 728 1286
= 731 1286
imp 7472 204
imp 7471 7473
imp 727 7474
all 7475
all 7476
all 7477
all 7478
spec 740 389 1377
spec 7479 127 7480
spec 7470 17 7481
spec 7455 112 7482
spec 7441 1 7483
spec 7428 5 7484
mp 7417 7485 1377
mp 732 7486 1377
mp 729 7487 1377
mp 108 7413 7488
= 1334 927
imp 7490 89
all 7491
imp 7492 89
= 7403 260
= 7407 260
imp 7495 337
imp 7494 7496
imp 7493 7497
= 1395 1446
imp 7499 89
all 7500
imp 7501 89
+ 1206 389
= 7503 683
+ 7435 127
= 7505 683
imp 7506 204
imp 7504 7507
imp 7502 7508
all 7509
= 1594 1562
imp 7511 89
all 7512
imp 7513 89
+ 1447 260
= 7515 280
imp 7516 7451
imp 7514 7517
all 7518
all 7519
spec 7470 112 7481
spec 7520 17 7521
spec 7510 5 7522
spec 7498 1 7523
mp 727 7524 1377
mp 729 7525 1377
mp 732 7526 1377
mp 204 7489 7527
subst 2657 5 1 7528 2665
subst 2526 1 5 7529 2528
refl 7390
law 7531
subst 7409 5 1 7530 7532
= 1 7422
refl 731
law 7535
subst 7534 731 389 1377 7536
subst 7405 731 7390 7533 7537
subst 7404 389 7390 7538 1377
mp 7391 7402 7539
mp 4082 1377 7540
intro 7541
gen 7542
mp 7389 1377 7543
intro 7544
dne 7545
mp 37 1377 7546
intro 7547
gen 7548
mp 749 1377 7549
intro 7550
dne 7551
intro 7552
mp 757 1377 1377
intro 7554
intro 7555
mp 759 1377 7556
intro 7557
dne 7558
mp 757 7553 7559
intro 7560
mp 472 1377 1377
intro 7562
intro 7563
mp 759 1377 7564
intro 7565
dne 7566
mp 472 7561 7567
intro 7568
mp 760 7569 1377
intro 7570
mp 750 1377 1377
intro 7572
intro 7573
mp 752 1377 7574
intro 7575
dne 7576
mp 750 7571 7577
intro 7578
mp 745 1377 1377
intro 7580
intro 7581
mp 752 1377 7582
intro 7583
dne 7584
mp 745 7579 7585
intro 7586
mp 753 7587 1377
intro 7588
intro 7589
gen 7590
gen 7591
gen 7592
gen 7593
mp 766 7387 7594
intro 7595
s 7403
+ 7597 1
= 7598 7403
imp 7599 89
all 7600
imp 7601 89
spec 181 728 1377
+ 7422 1
= 7604 7403
imp 7605 89
all 7606
imp 7607 89
= 7598 7422
imp 7609 89
all 7610
imp 7611 89
+ 4574 389
s 7613
+ 7614 1
* 927 17
+ 7616 127
= 7615 7617
imp 7618 89
all 7619
imp 7620 89
+ 7617 1
= 7622 5
imp 7623 89
all 7624
imp 7625 89
= 7615 5
imp 7627 89
all 7628
imp 7629 89
imp 7626 7630
imp 7621 7631
* 1446 127
+ 7633 260
s 7634
+ 7635 1
= 7636 17
imp 7637 89
all 7638
imp 7639 89
= 7636 5
imp 7641 89
all 7642
imp 7643 89
imp 108 7644
imp 7640 7645
all 7646
s 728
spec 125 7648 1377
spec 7647 731 7649
spec 7632 728 7650
+ 4210 723
+ 7652 1
= 7653 7422
imp 7654 89
all 7655
imp 7656 89
= 7598 7652
imp 7658 89
all 7659
imp 7660 89
+ 4574 927
= 7615 7662
imp 7663 89
all 7664
imp 7665 89
+ 7662 1
= 7667 5
imp 7668 89
all 7669
imp 7670 89
imp 7671 7630
imp 7666 7672
+ 307 306
spec 7647 7674 7649
spec 7673 731 7675
+ 4210 306
+ 7677 1
= 7678 7652
imp 7679 89
all 7680
imp 7681 89
= 7598 7677
imp 7683 89
all 7684
imp 7685 89
+ 4574 723
= 7615 7687
imp 7688 89
all 7689
imp 7690 89
+ 7687 1
= 7692 5
imp 7693 89
all 7694
imp 7695 89
imp 7696 7630
imp 7691 7697
+ 307 304
spec 7647 7699 7649
spec 7698 7674 7700
= 7648 7699
= 7597 1
imp 7703 7630
spec 110 7648 1377
spec 7704 7699 7705
= 1 7677
addS 307 112
law 7708
refl 7699
law 7710
subst 7707 7699 7648 7709 7711
mp 7702 7706 7712
mp 7686 7701 7713
+ 4210 1
= 7715 4210
imp 7716 89
all 7717
imp 7718 89
+ 4574 1
= 7720 4574
imp 7721 89
all 7722
imp 7723 89
+ 4574 5
= 7692 7725
imp 7726 89
all 7727
imp 7728 89
imp 1392 7729
imp 7724 7730
+ 7633 1
= 7732 7633
imp 7733 89
all 7734
imp 7735 89
+ 7633 17
+ 7737 1
+ 7633 5
= 7738 7739
imp 7740 89
all 7741
imp 7742 89
imp 108 7743
imp 7736 7744
all 7745
+ 5634 1
= 7747 112
imp 7748 89
all 7749
imp 7750 89
+ 5634 17
+ 7752 1
= 7753 135
imp 7754 89
all 7755
imp 7756 89
imp 108 7757
imp 7751 7758
all 7759
all 7760
spec 144 307 1377
spec 7761 307 7762
spec 7746 304 7763
spec 7731 306 7764
spec 92 307 1377
mp 7719 7765 7766
mp 727 7767 1377
mp 7682 7714 7768
mp 7661 7676 7769
+ 1053 1
= 7771 7422
imp 7772 89
all 7773
imp 7774 89
= 7653 1053
imp 7776 89
all 7777
imp 7778 89
= 7667 7616
imp 7780 89
all 7781
imp 7782 89
+ 7616 1
= 7784 5
imp 7785 89
all 7786
imp 7787 89
imp 7788 7671
imp 7783 7789
+ 7633 1446
+ 7791 1
= 7792 17
imp 7793 89
all 7794
imp 7795 89
= 7792 5
imp 7797 89
all 7798
imp 7799 89
imp 108 7800
imp 7796 7801
all 7802
spec 125 7674 1377
spec 7803 730 7804
spec 7790 731 7805
* 723 168
+ 7807 1
= 7808 1053
imp 7809 89
all 7810
imp 7811 89
= 7653 7807
imp 7813 89
all 7814
imp 7815 89
* 927 304
= 7667 7817
imp 7818 89
all 7819
imp 7820 89
+ 7817 1
= 7822 5
imp 7823 89
all 7824
imp 7825 89
imp 7826 7671
imp 7821 7827
* 306 6
spec 7803 7829 7804
spec 7828 730 7830
= 7674 7829
= 7652 1
imp 7833 7671
spec 110 7674 1377
spec 7834 7829 7835
= 1 7807
mulS 306 5
law 7838
refl 7829
law 7840
subst 7837 7829 7674 7839 7841
mp 7832 7836 7842
mp 7816 7831 7843
= 7822 1206
imp 7845 89
all 7846
imp 7847 89
imp 4407 7848
imp 4573 7849
= 1594 1446
imp 7851 89
all 7852
imp 7853 89
* 1446 17
+ 7855 1
= 7856 1447
imp 7857 89
all 7858
imp 7859 89
imp 108 7860
imp 7854 7861
all 7862
= 1687 112
imp 7864 89
all 7865
imp 7866 89
* 1562 17
+ 7868 1
= 7869 148
imp 7870 89
all 7871
imp 7872 89
imp 108 7873
imp 7867 7874
all 7875
all 7876
spec 157 306 1377
spec 7877 306 7878
spec 7863 6 7879
spec 7850 1 7880
mp 4569 7881 4607
mp 186 7882 1377
mp 7812 7844 7883
mp 7779 7806 7884
= 731 731
spec 7773 17 1377
mp 7886 7887 7536
intro 7888
mp 7775 7885 7889
mp 7657 7770 7890
mp 7612 7651 7891
= 731 728
= 7422 1
imp 7894 7626
spec 110 731 1377
spec 7895 728 7896
= 1 7403
refl 728
law 7899
subst 7898 728 389 1377 7900
subst 7894 389 728 7901 1377
mp 7893 7897 7902
mp 7608 7892 7903
mp 7602 7603 7904
intro 7905
imp 204 89
spec 221 1 1377
spec 220 5 7908
mp 7907 7909 1377
mp 186 7906 7910
intro 7911
dne 7912
intro 7913
intro 7914
intro 7915
gen 7916
gen 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 741 7596 7922
intro 7923
+ 5 271
= 7925 127
spec 6785 271 1377
* 5 593
+ 17 7928
= 7929 1
= 25 42
spec 15 5 1377
spec 7931 271 7932
subst 7930 272 127 7362 7933
mp 7926 7927 7934
intro 7935
mp 6787 1377 7936
intro 7937
gen 7938
mp 275 7354 7939
intro 7940
dne 7941
intro 7942
gen 7943
gen 7944
gen 7945
gen 7946
mp 721 7924 7947
intro 7948
= 7 127
imp 7950 89
all 7951
imp 7952 89
* 6 389
s 7954
* 7955 1
* 6635 17
s 7957
= 7956 7958
imp 7959 89
all 7960
imp 7961 89
imp 7953 7962
all 7963
imp 7964 89
all 7965
imp 204 537
imp 369 7967
all 7968
* 6 260
s 7970
* 7971 1
* 5234 17
s 7973
= 7972 7974
imp 7975 89
all 7976
imp 7977 89
imp 588 7978
all 7979
imp 7980 89
all 7981
imp 7982 89
imp 7969 7983
imp 529 7984
spec 607 17 1377
spec 7985 5 7986
mp 658 7987 1377
mp 665 7988 1377
+ 6640 112
= 5 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7217 7995
imp 7996 89
imp 838 6277
imp 264 7998
all 7999
all 8000
imp 8001 89
imp 7997 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
s 7356
* 592 389
+ 8009 17
* 8008 8010
+ 389 8011
= 8012 627
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 625 8017
imp 8018 89
* 6666 112
s 8020
* 6665 683
+ 8022 127
* 8021 8023
+ 683 8024
= 8025 685
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 682 8030
imp 8031 89
imp 692 8032
imp 676 8033
all 8034
all 8035
imp 8036 89
imp 8019 8037
imp 8038 89
s 487
* 265 127
+ 8041 5
* 8040 8042
+ 127 8043
spec 8005 8044 1377
= 25 592
imp 8046 89
all 8047
imp 8048 89
imp 121 5462
spec 175 5 1377
spec 8050 265 8051
= 128 592
imp 8053 89
all 8054
imp 8055 89
= 25 127
imp 8057 89
all 8058
imp 8059 89
= 113 389
imp 8061 89
all 8062
imp 8063 89
imp 6063 121
imp 8064 8065
= 128 17
imp 8067 89
all 8068
imp 8069 89
imp 108 794
imp 8070 8071
all 8072
spec 125 5 1377
spec 8073 112 8074
spec 8066 265 8075
mp 8060 8076 1377
+ 5132 1
= 8078 592
imp 8079 89
all 8080
imp 8081 89
= 128 5132
imp 8083 89
all 8084
imp 8085 89
* 51 389
= 1277 8087
imp 8088 89
all 8089
imp 8090 89
+ 8087 1
= 8092 5
imp 8093 89
all 8094
imp 8095 89
imp 8096 6063
imp 8091 8097
= 1414 17
imp 8099 89
all 8100
imp 8101 89
imp 108 6070
imp 8102 8103
all 8104
spec 125 112 1377
spec 8105 4702 8106
spec 8098 265 8107
= 112 4702
imp 4083 6063
spec 110 112 1377
spec 8110 4702 8111
= 1 5132
spec 56 112 1377
refl 4702
law 8115
subst 8113 4702 112 8114 8116
mp 8109 8112 8117
mp 8086 8108 8118
= 128 127
imp 8120 89
all 8121
imp 8122 89
= 233 304
imp 8124 89
all 8125
imp 8126 89
= 233 306
imp 8128 89
all 8129
imp 8130 89
= 8092 307
imp 8132 89
all 8133
imp 8134 89
imp 6063 8135
imp 8131 8136
= 233 723
imp 8138 89
all 8139
imp 8140 89
+ 4296 1
= 8142 1053
imp 8143 89
all 8144
imp 8145 89
imp 108 8146
imp 8141 8147
all 8148
= 8142 148
imp 8150 89
all 8151
imp 8152 89
imp 108 8153
imp 658 8154
all 8155
all 8156
spec 157 51 1377
spec 8157 168 8158
spec 8149 112 8159
spec 8137 112 8160
spec 425 17 1377
mp 8127 8161 8162
spec 92 112 1377
mp 8123 8163 8164
mp 8082 8119 8165
mp 8056 8077 8166
mp 8049 8052 8167
mp 625 1377 8168
* 1 8042
+ 8170 127
* 8171 266
+ 8172 5
= 8044 8173
spec 8014 8171 1377
s 635
* 8176 8010
+ 389 8177
* 1 8010
+ 8179 389
* 8180 593
+ 8181 17
= 8178 8182
s 7218
* 6634 260
+ 8185 5
* 8184 8186
+ 260 8187
* 1 8186
+ 8189 260
* 8190 6635
+ 8191 5
= 8188 8192
all 8193
s 7241
* 6665 17
+ 8196 5
* 8195 8197
+ 17 8198
* 1 8197
+ 8200 17
* 8201 6666
+ 8202 5
= 8199 8203
all 8204
all 8205
spec 620 265 1377
spec 8206 127 8207
spec 8194 5 8208
spec 8183 1 8209
mp 8174 8175 8210
intro 8211
mp 8016 8169 8212
intro 8213
mp 8019 1377 8214
= 7296 8024
imp 8216 89
all 8217
imp 8218 89
* 5796 1
= 8220 5
imp 8221 89
all 8222
imp 8223 89
+ 280 5
= 8225 5833
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 5832 8230
imp 8231 89
imp 8224 8232
imp 5840 8233
+ 8185 112
* 7958 8235
= 169 5842
imp 8237 89
all 8238
imp 8239 89
+ 5847 17
= 862 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8240 8246
imp 8247 89
* 5842 1
= 8249 5
imp 8250 89
all 8251
imp 8252 89
+ 862 5
= 8254 8241
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8240 8259
imp 8260 89
imp 8253 8261
imp 8248 8262
all 8263
= 169 6402
imp 8265 89
all 8266
imp 8267 89
+ 6407 17
= 1286 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8268 8274
imp 8275 89
* 6402 1
= 8277 5
imp 8278 89
all 8279
imp 8280 89
+ 1286 5
= 8282 8269
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8268 8287
imp 8288 89
imp 8281 8289
imp 8276 8290
all 8291
all 8292
= 1426 627
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 625 8298
imp 8299 89
+ 1426 5
= 8301 627
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 625 8306
imp 8307 89
imp 639 8308
imp 8300 8309
all 8310
all 8311
all 8312
spec 653 260 1377
spec 8313 389 8314
spec 8293 5 8315
spec 8264 1 8316
spec 8234 8236 8317
mp 692 8318 1377
= 7296 8021
imp 8320 89
all 8321
imp 8322 89
* 927 683
s 8324
* 8325 127
s 8326
= 8220 8327
imp 8328 89
all 8329
imp 8330 89
* 8327 5
= 8220 8332
imp 8333 89
all 8334
imp 8335 89
imp 8331 8336
= 8249 17
imp 8338 89
all 8339
imp 8340 89
= 8249 69
imp 8342 89
all 8343
imp 8344 89
imp 8341 8345
all 8346
spec 446 7955 1377
spec 8347 7958 8348
spec 8337 8235 8349
= 7 260
imp 8351 89
all 8352
imp 8353 89
* 6 683
s 8355
* 8356 1
= 8357 8327
imp 8358 89
all 8359
imp 8360 89
imp 8354 8361
spec 8362 5 1377
mp 676 8363 1377
mp 8323 8350 8364
mp 8219 8319 8365
intro 8366
intro 8367
gen 8368
gen 8369
mp 8036 8215 8370
intro 8371
mp 8039 8045 8372
intro 8373
mp 8007 1377 8374
intro 8375
gen 8376
mp 7966 7989 8377
intro 8378
dne 8379
intro 8380
intro 8381
intro 8382
gen 8383
gen 8384
gen 8385
gen 8386
mp 716 7949 8387
intro 8388
mp 625 1377 1377
intro 8390
intro 8391
mp 633 1377 8392
intro 8393
dne 8394
mp 625 1377 8395
mp 631 1377 1377
intro 8397
intro 8398
mp 633 1377 8399
intro 8400
dne 8401
+ 260 17
= 8403 7990
imp 8404 89
all 8405
imp 8406 89
= 7218 17
imp 8408 89
all 8409
+ 683 112
+ 6671 127
= 8411 8412
imp 8413 89
all 8414
imp 8415 89
* 8 6635
+ 8417 112
= 8403 8418
spec 8414 8 1377
* 18 6666
+ 8421 127
= 3579 8422
* 5 6635
+ 8424 112
= 1 683
refl 260
law 8427
subst 8426 260 8425 1377 8428
* 17 6666
+ 8430 127
+ 8431 1
= 8432 8422
* 6666 5
= 1 8434
refl 7218
law 8436
subst 8435 7218 17 1377 8437
subst 4086 17 7218 8438 4094
+ 8431 8434
= 8440 1
* 127 389
* 1 8442
* 5 8442
+ 390 112
+ 8444 8445
+ 5 8446
+ 1948 8447
+ 8443 8448
+ 1 8449
= 1 8422
= 8422 1
+ 8444 390
+ 5 8453
+ 1948 8454
+ 8443 8455
+ 1 8456
+ 8457 112
* 389 260
* 5 8459
* 17 8459
+ 8461 4084
+ 17 8462
+ 975 8463
+ 8460 8464
+ 5 8465
+ 8466 127
= 8467 1
+ 8456 112
+ 1 8469
+ 8465 127
+ 5 8471
= 8472 8
= 8471 1
+ 8455 112
+ 8443 8475
+ 8464 127
+ 8460 8477
+ 8460 1
= 8478 8479
= 8477 1
+ 8454 112
+ 1948 8482
+ 8463 127
+ 975 8484
= 8485 1924
= 8484 1
+ 8453 112
+ 5 8488
+ 8462 127
+ 17 8490
= 8491 25
+ 8462 1
+ 4084 1
+ 8461 8494
= 8493 8495
* 260 683
* 112 8497
+ 8498 5
+ 8499 1
+ 8498 8
= 8500 8501
all 8502
spec 23 8444 1377
spec 8503 390 8504
spec 8496 112 8505
refl 8489
law 8507
subst 8492 8488 8446 8506 8508
+ 8463 1
+ 17 8493
= 8510 8511
+ 112 8
= 159 8513
all 8514
spec 23 5 1377
spec 8515 8453 8516
spec 8512 112 8517
subst 8487 8489 8447 8509 8518
refl 8483
law 8520
subst 8486 8482 8447 8519 8521
+ 8464 1
+ 975 8510
= 8523 8524
+ 1929 5
+ 8526 1
+ 1929 8
= 8527 8528
all 8529
spec 23 1948 1377
spec 8530 8454 8531
spec 8525 112 8532
subst 8481 8483 8448 8522 8533
refl 8476
law 8535
subst 8480 8475 8448 8534 8536
+ 8465 1
+ 8460 8523
= 8538 8539
* 17 8497
+ 8541 5
+ 8542 1
+ 8541 8
= 8543 8544
all 8545
spec 23 8443 1377
spec 8546 8455 8547
spec 8540 112 8548
subst 8474 8476 8449 8537 8549
refl 8470
law 8551
subst 8473 8469 8449 8550 8552
+ 8466 1
+ 5 8538
= 8554 8555
spec 23 1 1377
spec 22 8456 8557
spec 8556 112 8558
subst 8468 8470 8450 8553 8559
= 8422 7392
= 8421 1
+ 8442 389
+ 51 8563
* 13 8564
+ 5 17
+ 8459 260
+ 51 8567
* 8566 8568
= 8569 1
+ 8443 1948
+ 1 8571
+ 8572 8454
+ 8460 975
+ 5 8574
+ 8575 8463
= 8576 1
+ 8571 8454
+ 1 8578
+ 8574 8463
+ 5 8580
= 8581 8
+ 8574 1
+ 8460 1924
= 8583 8584
spec 8546 1948 8547
spec 8585 8454 8586
refl 8579
law 8588
subst 8582 8578 8456 8587 8589
+ 8575 1
+ 5 8583
= 8591 8592
spec 22 8571 8557
spec 8593 8454 8594
subst 8577 8579 8457 8590 8595
* 1 8564
* 5 8564
+ 8597 8598
* 5 8568
* 17 8568
+ 8600 8601
= 8602 1
+ 8572 8598
+ 8575 8601
= 8605 8591
= 8601 1
* 5 51
* 5 8563
+ 8608 8609
* 17 51
* 17 8567
+ 8611 8612
= 8613 1
+ 5 8609
+ 17 8612
= 8616 25
+ 8459 1
* 17 8618
+ 8461 70
= 8619 8620
* 112 8
+ 148 435
= 8622 8623
all 8624
spec 74 5 1377
spec 8625 8442 8626
spec 8621 389 8627
refl 8615
law 8629
subst 8617 8609 8453 8628 8630
+ 1 8612
= 8613 8632
refl 8610
law 8634
subst 8633 8608 5 3292 8635
subst 8614 8615 8454 8631 8636
* 17 233
+ 8611 70
= 8638 8639
spec 8625 51 8626
spec 8640 8563 8641
subst 8607 8610 8454 8637 8642
refl 8604
law 8644
subst 8606 8598 8454 8643 8645
+ 1 8601
= 8602 8647
= 8600 1
* 1 8563
+ 52 8650
* 5 8567
+ 8608 8652
= 8653 1
+ 1 8650
+ 5 8652
= 8656 8
* 5 8618
+ 8460 59
= 8658 8659
spec 74 1 1377
spec 73 8442 8661
spec 8660 389 8662
refl 8655
law 8664
subst 8657 8650 8571 8663 8665
+ 1 8652
= 8653 8667
spec 53 1 1377
refl 8651
law 8670
subst 8668 52 1 8669 8671
subst 8654 8655 8572 8666 8672
* 5 233
+ 8608 59
= 8674 8675
spec 73 51 8661
spec 8676 8563 8677
subst 8649 8651 8572 8673 8678
refl 8599
law 8680
subst 8648 8597 8572 8679 8681
subst 8603 8604 8573 8646 8682
* 8566 1
+ 59 70
= 8684 8685
spec 80 1 1377
spec 79 5 8687
spec 8686 8564 8688
subst 8570 8599 8573 8683 8689
subst 8570 8573 8457 8596 8690
* 13 6635
* 8566 6666
= 8693 8684
= 6666 1
+ 8563 51
+ 8567 51
= 8697 1
+ 51 389
+ 8442 8699
+ 8459 233
+ 51 8618
= 8701 8702
+ 8497 8
+ 8497 1
+ 5 8705
= 8704 8706
all 8707
spec 34 8442 1377
spec 8708 51 8709
spec 8703 389 8710
+ 8442 3622
+ 260 51
+ 8459 8713
= 8714 8618
+ 1 260
= 1414 8716
spec 15 389 1377
spec 8717 51 8718
refl 8712
law 8720
subst 8715 3622 8699 8719 8721
+ 8567 1
+ 8459 1414
= 8723 8724
+ 8497 5
+ 8726 1
= 8727 8704
all 8728
spec 23 8442 1377
spec 8729 389 8730
spec 8725 51 8731
subst 8698 8712 8700 8722 8732
subst 8698 8700 8564 8711 8733
s 8563
= 1 8697
+ 8563 0
s 8737
+ 8567 0
s 8739
= 8740 193
add0 8563
law 8742
refl 8738
law 8744
subst 8741 8737 8563 8743 8745
addS 8563 0
law 8747
subst 8698 8738 8735 8746 8748
refl 8696
law 8750
subst 8736 8696 8735 8749 8751
= 6666 193
= 6665 1
* 3608 389
* 8699 260
= 8756 1
+ 389 8442
spec 8717 8442 8718
+ 8087 8442
* 51 260
+ 8761 8459
+ 1 8459
= 8762 8763
spec 56 389 1377
refl 8760
law 8766
subst 8764 8087 389 8765 8767
* 8699 1
+ 55 2708
= 8769 8770
+ 51 5
* 8772 1
+ 55 59
= 8773 8774
all 8775
spec 80 51 1377
spec 8776 127 8777
spec 8771 389 8778
subst 8757 8760 8758 8768 8779
subst 8757 8758 8563 8759 8780
= 6665 3351
= 723 1
= 1 3622
= 3622 1
+ 127 0
s 8786
= 3203 193
add0 127
law 8789
refl 8787
law 8791
subst 8788 8786 127 8790 8792
addS 127 0
law 8794
subst 8785 8787 306 8793 8795
refl 3620
law 8797
subst 8784 3620 306 8796 8798
subst 8783 3620 3608 3625 8799
refl 6634
law 8801
subst 8782 306 3608 8800 8802
subst 8754 8755 8563 8781 8803
refl 6635
law 8805
subst 8753 6634 8563 8804 8806
subst 8695 8735 8696 8752 8807
subst 8695 8696 8564 8734 8808
refl 8692
law 8810
subst 8694 6635 8564 8809 8811
= 8421 6671
spec 7931 1 7932
refl 8417
law 8815
subst 8813 8 13 8814 8816
subst 8562 8692 8565 8812 8817
subst 8562 8565 8457 8691 8818
refl 8418
law 8820
subst 8561 8417 8457 8819 8821
subst 8452 8458 8450 8560 8822
subst 8451 8418 8450 8823 8821
+ 8447 8572
+ 4084 127
+ 8461 8826
+ 17 8827
+ 8828 8575
= 8829 1
+ 1948 8446
+ 8443 8831
+ 1 8832
+ 5 8833
+ 975 8827
+ 8460 8835
+ 5 8836
+ 17 8837
= 8838 1
+ 5 8832
+ 1 8840
+ 17 8836
+ 5 8842
= 8843 8
= 8842 1
+ 5 8831
+ 8443 8846
+ 17 8835
+ 8460 8848
= 8849 8479
+ 17 1924
+ 975 25
= 8851 8852
+ 5 113
= 8513 8854
all 8855
spec 34 5 1377
spec 8856 1948 8857
spec 8853 8446 8858
refl 8847
law 8860
subst 8850 8846 8448 8859 8861
+ 17 8479
+ 8460 25
= 8863 8864
spec 8856 8443 8857
spec 8865 8831 8866
subst 8845 8847 8449 8862 8867
refl 8841
law 8869
subst 8844 8840 8449 8868 8870
spec 8856 1 8857
spec 32 8832 8872
subst 8839 8841 8450 8871 8873
+ 8446 8572
+ 5 8875
+ 8827 8575
+ 17 8877
= 8878 25
= 8877 1
+ 1948 8445
+ 8443 8881
+ 1 8882
+ 8444 8883
+ 975 8826
+ 8460 8885
+ 5 8886
+ 8461 8887
= 8888 1
+ 8444 8882
+ 1 8890
+ 8461 8886
+ 5 8892
= 8893 8
= 8892 1
+ 8444 8881
+ 8443 8896
+ 8461 8885
+ 8460 8898
= 8899 8479
+ 8461 1924
+ 8461 1
+ 975 8902
= 8901 8903
+ 8498 1
+ 5 8905
= 8501 8906
all 8907
spec 34 8444 1377
spec 8908 1948 8909
spec 8904 8445 8910
refl 8897
law 8912
subst 8900 8896 8831 8911 8913
+ 8461 8479
+ 8460 8902
= 8915 8916
spec 8908 8443 8909
spec 8917 8881 8918
subst 8895 8897 8832 8914 8919
refl 8891
law 8921
subst 8894 8890 8832 8920 8922
+ 8461 8
+ 5 8902
= 8924 8925
spec 8908 1 8909
spec 8926 8882 8927
subst 8889 8891 8833 8923 8928
+ 8445 8572
+ 8444 8930
+ 8826 8575
+ 8461 8932
= 8933 8902
= 8932 1
+ 1948 112
+ 8443 8936
+ 1 8937
+ 390 8938
+ 975 127
+ 8460 8940
+ 5 8941
+ 4084 8942
= 8943 1
+ 390 8937
+ 1 8945
+ 4084 8941
+ 5 8947
= 8948 8
= 8947 1
+ 390 8936
+ 8443 8951
+ 4084 8940
+ 8460 8953
= 8954 8479
+ 4084 1924
+ 975 8494
= 8956 8957
+ 4853 8
+ 4853 1
+ 5 8960
= 8959 8961
all 8962
spec 34 390 1377
spec 8963 1948 8964
spec 8958 112 8965
refl 8952
law 8967
subst 8955 8951 8881 8966 8968
+ 4084 8479
+ 8460 8494
= 8970 8971
spec 8963 8443 8964
spec 8972 8936 8973
subst 8950 8952 8882 8969 8974
refl 8946
law 8976
subst 8949 8945 8882 8975 8977
+ 4084 8
+ 5 8494
= 8979 8980
spec 8963 1 8964
spec 8981 8937 8982
subst 8944 8946 8883 8978 8983
+ 112 8572
+ 390 8985
+ 127 8575
+ 4084 8987
= 8988 8494
= 8987 1
+ 112 8571
+ 1 8991
+ 127 8574
+ 5 8993
= 8994 8
= 8993 1
+ 112 1948
+ 8443 8997
+ 127 975
+ 8460 8999
= 9000 8479
= 128 7392
spec 15 112 1377
spec 9002 1948 9003
refl 8998
law 9005
subst 9001 8997 8936 9004 9006
+ 127 8479
+ 8460 128
= 9008 9009
+ 389 8
+ 5 1277
= 9011 9012
all 9013
spec 34 112 1377
spec 9014 8443 9015
spec 9010 1948 9016
subst 8996 8998 8937 9007 9017
refl 8992
law 9019
subst 8995 8991 8937 9018 9020
spec 9014 1 9015
spec 3615 8571 9022
subst 8990 8992 8938 9021 9023
refl 8986
law 9025
subst 8989 8985 8938 9024 9026
+ 8826 1
+ 4084 128
= 9028 9029
+ 4853 5
+ 9031 1
= 9032 8959
all 9033
spec 23 390 1377
spec 9034 112 9035
spec 9030 8572 9036
subst 8935 8986 8939 9027 9037
subst 8935 8939 8883 8984 9038
refl 8931
law 9040
subst 8934 8930 8883 9039 9041
+ 8827 1
+ 8461 9028
= 9043 9044
spec 8503 8445 8504
spec 9045 8572 9046
subst 8880 8931 8884 9042 9047
subst 8880 8884 8833 8929 9048
refl 8876
law 9050
subst 8879 8875 8833 9049 9051
+ 8828 1
+ 17 9043
= 9053 9054
spec 8515 8446 8516
spec 9055 8572 9056
subst 8830 8876 8834 9052 9057
subst 8830 8834 8450 8874 9058
+ 8447 7218
+ 8828 8434
= 9061 9053
= 8434 1
* 8564 1
* 8568 5
= 9065 1
* 8563 1
+ 55 9067
* 8567 5
+ 245 9069
= 9070 1
+ 1 9067
+ 5 9069
= 9073 8
= 9069 1
* 8442 1
+ 9076 2708
* 8459 5
* 260 5
+ 9078 9079
= 9080 1
+ 8443 2708
+ 8460 9079
= 9083 8479
* 260 1
= 9085 3351
spec 66 389 1377
spec 9086 1 9087
refl 9082
law 9089
subst 9084 2708 1948 9088 9090
+ 1 9079
= 9080 9092
= 9078 1
* 127 1948
* 389 975
= 9096 1
* 2621 389
* 390 1
* 5 2708
= 9099 9100
spec 85 127 3481
spec 9101 389 9102
* 2703 389
* 3495 260
= 9105 3351
= 2708 1948
spec 66 127 1377
spec 9107 1 9108
refl 9104
law 9110
subst 9106 2703 2621 9109 9111
= 1 9105
* 9079 1
* 260 59
= 9114 9115
all 9116
spec 86 127 1377
spec 9117 1 9118
spec 3498 389 9119
subst 9113 9104 9095 9120 9111
subst 9097 9104 9098 9112 9121
subst 9097 9098 8443 9103 9122
* 127 2708
* 389 9079
= 9125 2708
refl 9124
law 9127
subst 9126 2708 1948 9088 9128
* 8459 1
* 389 9085
= 9130 9131
spec 9117 389 9118
spec 9132 1 9133
subst 9094 9124 9095 9129 9134
subst 9094 9095 8443 9123 9135
refl 9077
law 9137
subst 9093 9076 8443 9136 9138
subst 9081 9082 8571 9091 9139
* 8567 1
+ 9130 9085
= 9141 9142
* 8726 1
* 8497 1
+ 9145 59
= 9144 9146
all 9147
spec 80 8442 1377
spec 9148 389 9149
spec 9143 1 9150
subst 9075 9077 8571 9140 9151
refl 9072
law 9153
subst 9074 9067 8571 9152 9154
+ 1 9069
= 9070 9156
spec 56 1 1377
refl 9068
law 9159
subst 9157 55 1 9158 9160
subst 9071 9072 8572 9155 9161
* 8568 1
+ 55 9141
= 9163 9164
spec 8776 8563 8777
spec 9165 1 9166
subst 9066 9068 8572 9162 9167
= 8434 64
subst 9169 6635 8564 8809 8437
subst 9063 9064 8572 9168 9170
refl 9060
law 9172
subst 9062 7218 8572 9171 9173
+ 1 8434
= 8440 9175
= 8431 1
= 8431 7392
= 8430 1
= 8430 70
refl 8424
law 9181
subst 9180 6635 8564 8809 9182
subst 9179 8598 8454 8643 9183
refl 8425
law 9185
subst 9178 8424 8454 9184 9186
subst 9177 8482 8447 8519 9187
+ 8425 7218
refl 9189
law 9190
subst 9176 8425 8447 9188 9191
subst 8441 9060 8825 9174 9192
subst 8441 8825 8450 9059 9193
subst 8441 8450 8418 8824 9194
subst 8433 7218 17 8439 9195
subst 8423 8425 260 8429 9196
mp 8419 8420 9197
intro 9198
mp 8416 1377 9199
intro 9200
gen 9201
mp 8410 1377 9202
intro 9203
dne 9204
mp 8407 1377 9205
intro 9206
gen 9207
mp 630 8402 9208
intro 9209
dne 9210
mp 644 8396 9211
intro 9212
intro 9213
intro 9214
gen 9215
gen 9216
gen 9217
gen 9218
gen 9219
mp 654 8389 9220
intro 9221
+ 3199 17
* 308 9223
+ 112 9224
= 9225 1
* 5 112
* 1 9227
* 17 112
* 1 9229
* 112 112
* 17 9231
* 1 9232
+ 17 9229
+ 5 9234
+ 9233 9235
+ 9230 9236
+ 9228 9237
+ 64 9238
* 5 9223
+ 9240 112
* 9241 306
+ 9242 17
= 1 9243
= 9243 1
+ 9233 9234
+ 9230 9246
+ 9228 9247
+ 64 9248
+ 9249 5
* 5 17
* 5 4992
* 112 127
* 5 9253
* 127 127
* 112 9255
* 5 9256
+ 112 9253
+ 9257 9258
+ 9254 9259
+ 9252 9260
+ 9251 9261
+ 9262 17
= 9263 1
+ 9248 5
+ 64 9265
+ 9261 17
+ 9251 9267
+ 9251 1
= 9268 9269
= 9267 1
+ 9247 5
+ 9228 9272
+ 9260 17
+ 9252 9274
+ 9252 1
= 9275 9276
= 9274 1
+ 9246 5
+ 9230 9279
+ 9259 17
+ 9254 9281
+ 9254 1
= 9282 9283
= 9281 1
+ 9234 5
+ 9233 9286
+ 9258 17
+ 9257 9288
+ 9257 1
= 9289 9290
= 9288 1
+ 5 9229
+ 17 9293
+ 112 25
+ 17 113
= 9295 9296
spec 3616 5 3617
spec 9297 9229 9298
+ 9229 5
+ 17 9300
+ 9253 17
+ 112 9302
= 9303 113
+ 9253 1
+ 1 9253
= 9305 9306
spec 15 9229 1377
spec 9307 5 9308
refl 9301
law 9310
subst 9304 9300 9293 9309 9311
+ 9258 1
+ 112 9305
= 9313 9314
spec 3635 9229 3636
spec 9315 5 9316
subst 9292 9301 9294 9312 9317
subst 9292 9294 9235 9299 9318
refl 9287
law 9320
subst 9291 9286 9235 9319 9321
+ 9259 1
+ 9257 9313
= 9323 9324
* 389 389
* 127 9326
* 17 9327
+ 9328 5
+ 9329 1
+ 9328 8
= 9330 9331
all 9332
spec 23 9233 1377
spec 9333 9234 9334
spec 9325 5 9335
subst 9285 9287 9236 9322 9336
refl 9280
law 9338
subst 9284 9279 9236 9337 9339
+ 9260 1
+ 9254 9323
= 9341 9342
* 17 8442
+ 9344 5
+ 9345 1
+ 9344 8
= 9346 9347
all 9348
spec 23 9230 1377
spec 9349 9246 9350
spec 9343 5 9351
subst 9278 9280 9237 9340 9352
refl 9273
law 9354
subst 9277 9272 9237 9353 9355
+ 9261 1
+ 9252 9341
= 9357 9358
* 17 935
+ 9360 5
+ 9361 1
+ 9360 8
= 9362 9363
all 9364
spec 23 9228 1377
spec 9365 9247 9366
spec 9359 5 9367
subst 9271 9273 9238 9356 9368
refl 9266
law 9370
subst 9270 9265 9238 9369 9371
+ 9262 1
+ 9251 9357
= 9373 9374
+ 9300 1
+ 9229 8
= 9376 9377
all 9378
spec 23 64 1377
spec 9379 9248 9380
spec 9375 5 9381
subst 9264 9266 9239 9372 9382
= 9243 42
= 9242 1
+ 9230 17
+ 64 9386
* 9387 3552
+ 9254 112
+ 9251 9389
* 9390 3608
= 9391 1
+ 64 9228
+ 9393 9247
+ 9251 9252
+ 9395 1
+ 9251 9276
= 9396 9397
spec 9379 9228 9380
spec 9398 9247 9399
* 64 3552
* 9386 3552
+ 9401 9402
* 9251 3608
* 9389 3608
+ 9404 9405
= 9406 1
+ 9393 9402
+ 9395 9405
= 9409 9396
= 9405 1
+ 9230 9233
+ 9412 9234
+ 9254 9257
+ 9414 1
+ 9254 9290
= 9415 9416
spec 9349 9233 9350
spec 9417 9234 9418
* 9230 3552
* 17 3552
+ 9420 9421
* 9254 3608
* 112 3608
+ 9423 9424
= 9425 1
+ 9412 9421
+ 9414 9424
= 9428 9415
= 9424 1
+ 8611 9229
* 112 51
+ 9432 9253
= 9433 9306
spec 53 17 1377
refl 9431
law 9436
subst 9434 8611 17 9435 9437
* 112 233
+ 9432 435
= 9439 9440
* 127 8
+ 2778 2703
= 9442 9443
all 9444
spec 74 17 1377
spec 9445 51 9446
spec 9441 112 9447
subst 9430 9431 9234 9438 9448
refl 9427
law 9450
subst 9429 9421 9234 9449 9451
+ 1 9424
= 9425 9453
= 9423 1
* 9230 51
* 9230 112
+ 9456 9457
* 9254 51
* 9254 127
+ 9459 9460
= 9461 1
+ 9230 9457
+ 9254 9460
= 9464 9283
= 9460 1
* 9229 112
* 1 9467
* 9253 127
* 5 9469
= 9470 59
* 9253 1
* 112 2703
= 9472 9473
all 3494
spec 86 17 1377
spec 9475 112 9476
spec 9474 112 9477
refl 9468
law 9479
subst 9471 9467 9232 9478 9480
* 9254 1
* 5 9472
= 9482 9483
spec 85 9229 3481
spec 9484 112 9485
subst 9466 9468 9233 9481 9486
refl 9463
law 9488
subst 9465 9457 9233 9487 9489
+ 1 9460
= 9461 9491
spec 53 9230 1377
refl 9458
law 9494
subst 9492 9456 9230 9493 9495
subst 9462 9463 9412 9490 9496
* 9254 233
+ 9459 9482
= 9498 9499
* 9344 8
* 9344 5
* 9344 1
+ 9502 9503
= 9501 9504
all 9505
spec 74 9230 1377
spec 9506 51 9507
spec 9500 112 9508
subst 9455 9458 9412 9497 9509
refl 9422
law 9511
subst 9454 9420 9412 9510 9512
subst 9426 9427 9413 9452 9513
* 9389 1
+ 9482 435
= 9515 9516
* 9345 1
+ 9503 59
= 9518 9519
all 9520
spec 80 9230 1377
spec 9521 17 9522
spec 9517 3552 9523
subst 9411 9422 9413 9514 9524
subst 9411 9413 9247 9419 9525
refl 9408
law 9527
subst 9410 9402 9247 9526 9528
+ 1 9405
= 9406 9530
= 9404 1
* 64 51
* 64 112
+ 9533 9534
* 9251 51
* 9251 127
+ 9536 9537
= 9538 1
+ 64 9534
+ 9251 9537
= 9541 9269
* 9251 1
* 5 70
= 9543 9544
spec 85 5 3481
spec 9545 112 9546
refl 9540
law 9548
subst 9542 9534 9228 9547 9549
+ 1 9537
= 9538 9551
spec 53 64 1377
refl 9535
law 9554
subst 9552 9533 64 9553 9555
subst 9539 9540 9393 9550 9556
* 9251 233
+ 9536 9543
= 9558 9559
* 9229 8
* 9229 5
* 9229 1
+ 9562 9563
= 9561 9564
all 9565
spec 74 64 1377
spec 9566 51 9567
spec 9560 112 9568
subst 9532 9535 9393 9557 9569
refl 9403
law 9571
subst 9531 9401 9393 9570 9572
subst 9407 9408 9394 9529 9573
* 9390 1
+ 9543 9515
= 9575 9576
* 9300 1
+ 9563 59
= 9578 9579
all 9580
spec 80 64 1377
spec 9581 9386 9582
spec 9577 3552 9583
subst 9392 9403 9394 9574 9584
subst 9392 9394 9249 9400 9585
* 9387 304
* 9390 306
= 9588 9575
= 306 1
spec 9002 51 9003
= 1 3620
= 3620 1
= 8787 193
add0 112
law 9595
refl 3587
law 9597
subst 9594 3325 112 9596 9598
addS 112 0
law 9600
subst 9593 3587 304 9599 9601
refl 3583
law 9603
subst 9592 3583 304 9602 9604
subst 9590 3583 3552 9591 9605
refl 9587
law 9607
subst 9589 304 3552 9606 9608
* 1 306
= 9242 9610
= 9241 1
+ 64 9230
+ 9613 17
+ 9251 9254
+ 9615 1
+ 9251 9283
= 9616 9617
spec 9379 9230 9380
spec 9618 17 9619
= 9241 3579
= 9240 1
* 1 9293
* 5 25
+ 9251 59
= 9624 9625
spec 73 5 8661
spec 9626 9229 9627
= 9240 59
= 9223 1
= 9223 42
spec 3485 17 3486
refl 610
law 9633
subst 9631 518 9229 9632 9634
subst 9630 9300 9293 9309 9635
refl 613
law 9637
subst 9629 610 9293 9636 9638
subst 9622 9623 9613 9628 9639
refl 614
law 9641
subst 9621 613 9613 9640 9642
subst 9612 9614 9387 9620 9643
refl 615
law 9645
subst 9611 614 9387 9644 9646
subst 9385 9587 9388 9609 9647
subst 9385 9388 9249 9586 9648
refl 616
law 9650
subst 9384 615 9249 9649 9651
subst 9245 9250 9239 9383 9652
subst 9244 616 9239 9653 9651
+ 9233 9293
+ 9230 9655
+ 9228 9656
+ 64 9657
+ 17 9658
+ 17 9253
+ 9257 9660
+ 9254 9661
+ 9252 9662
+ 9251 9663
+ 112 9664
= 9665 1
+ 17 9657
+ 64 9667
+ 112 9663
+ 9251 9669
= 9670 9269
= 9669 1
+ 17 9656
+ 9228 9673
+ 112 9662
+ 9252 9675
= 9676 9276
= 9675 1
+ 17 9655
+ 9230 9679
+ 112 9661
+ 9254 9681
= 9682 9283
= 9681 1
+ 9233 9294
+ 112 9660
+ 9257 9686
= 9687 9290
refl 9685
law 9689
subst 9688 9294 9235 9299 9690
+ 112 9290
+ 9257 113
= 9692 9693
spec 3616 9233 3617
spec 9694 9293 9695
subst 9684 9685 9236 9691 9696
refl 9680
law 9698
subst 9683 9679 9236 9697 9699
+ 112 9283
+ 9254 113
= 9701 9702
spec 3616 9230 3617
spec 9703 9655 9704
subst 9678 9680 9237 9700 9705
refl 9674
law 9707
subst 9677 9673 9237 9706 9708
+ 112 9276
+ 9252 113
= 9710 9711
spec 3616 9228 3617
spec 9712 9656 9713
subst 9672 9674 9238 9709 9714
refl 9668
law 9716
subst 9671 9667 9238 9715 9717
+ 112 9269
+ 9251 113
= 9719 9720
spec 3616 64 3617
spec 9721 9657 9722
subst 9666 9668 9239 9718 9723
= 9225 113
= 9224 1
+ 1 1080
+ 51 9727
* 9728 9293
+ 5 338
+ 51 9730
* 9731 9660
= 9732 1
+ 9228 9412
+ 64 9734
+ 9293 9735
+ 9252 9414
+ 9251 9737
+ 9660 9738
= 9739 1
+ 9233 9229
+ 9230 9741
+ 9228 9742
+ 64 9743
+ 5 9744
+ 9257 9253
+ 9254 9746
+ 9252 9747
+ 9251 9748
+ 17 9749
= 9750 1
+ 5 9743
+ 64 9752
+ 17 9748
+ 9251 9754
= 9755 9269
= 9754 1
+ 5 9742
+ 9228 9758
+ 17 9747
+ 9252 9760
= 9761 9276
= 9760 1
+ 5 9741
+ 9230 9764
+ 17 9746
+ 9254 9766
= 9767 9283
+ 17 9290
+ 9257 25
= 9769 9770
spec 8856 9233 8857
spec 9771 9229 9772
refl 9765
law 9774
subst 9768 9764 9655 9773 9775
+ 17 9283
+ 9254 25
= 9777 9778
spec 8856 9230 8857
spec 9779 9741 9780
subst 9763 9765 9656 9776 9781
refl 9759
law 9783
subst 9762 9758 9656 9782 9784
+ 17 9276
+ 9252 25
= 9786 9787
spec 8856 9228 8857
spec 9788 9742 9789
subst 9757 9759 9657 9785 9790
refl 9753
law 9792
subst 9756 9752 9657 9791 9793
+ 17 9269
+ 9251 25
= 9795 9796
spec 8856 64 8857
spec 9797 9743 9798
subst 9751 9753 9658 9794 9799
+ 9229 9735
+ 5 9801
+ 9253 9738
+ 17 9803
= 9804 25
= 9803 1
+ 9229 9734
+ 64 9807
+ 9253 9737
+ 9251 9809
= 9810 9269
= 9809 1
+ 9229 9412
+ 9228 9813
+ 9253 9414
+ 9252 9815
= 9816 9276
= 9815 1
+ 9229 9233
+ 9230 9819
+ 9253 9257
+ 9254 9821
= 9822 9283
spec 9307 9233 9308
refl 9820
law 9825
subst 9823 9819 9741 9824 9826
+ 9253 9283
+ 9254 9305
= 9828 9829
+ 8442 8
+ 8442 1
+ 5 9832
= 9831 9833
all 9834
spec 34 9229 1377
spec 9835 9230 9836
spec 9830 9233 9837
subst 9818 9820 9742 9827 9838
refl 9814
law 9840
subst 9817 9813 9742 9839 9841
+ 9253 9276
+ 9252 9305
= 9843 9844
spec 9835 9228 9836
spec 9845 9412 9846
subst 9812 9814 9743 9842 9847
refl 9808
law 9849
subst 9811 9807 9743 9848 9850
+ 9253 9269
+ 9251 9305
= 9852 9853
spec 9835 64 9836
spec 9854 9734 9855
subst 9806 9808 9744 9851 9856
refl 9802
law 9858
subst 9805 9801 9744 9857 9859
+ 9660 1
+ 17 9305
= 9861 9862
spec 8515 9229 8516
spec 9863 9735 9864
subst 9740 9802 9745 9860 9865
subst 9740 9745 9658 9800 9866
* 51 9293
* 9727 9293
+ 9868 9869
* 51 9660
* 9730 9660
+ 9871 9872
= 9873 1
+ 9293 9869
+ 9660 9872
= 9876 9861
= 9872 1
+ 9228 9233
+ 9613 9879
+ 9252 9257
+ 9615 9881
= 9882 1
+ 9230 9879
+ 64 9884
+ 9254 9881
+ 9251 9886
= 9887 9269
+ 9254 9276
+ 9252 9283
= 9889 9890
+ 9344 1
+ 5 9892
= 9347 9893
all 9894
spec 34 9230 1377
spec 9895 9228 9896
spec 9891 9233 9897
refl 9885
law 9899
subst 9888 9884 9734 9898 9900
spec 9618 9879 9619
subst 9883 9885 9735 9901 9902
* 1080 9293
+ 9623 9904
* 5 9660
* 338 9660
+ 9906 9907
= 9908 1
+ 9613 9904
+ 9615 9907
= 9911 9616
= 9907 1
* 1080 5
* 1080 9229
+ 9914 9915
* 338 17
* 338 9253
+ 9917 9918
= 9919 1
+ 9228 9915
+ 9252 9918
= 9922 9276
= 9918 1
* 112 9229
* 1 9925
* 127 9253
* 5 9927
= 9928 59
= 9927 1
* 518 112
* 3199 127
= 9932 2621
refl 9931
law 9934
subst 9933 518 9229 9632 9935
= 1 9932
* 3199 1
* 127 435
= 9938 9939
spec 3499 17 3500
spec 9940 112 9941
subst 9937 9931 9925 9942 9935
subst 9930 9931 9467 9936 9943
subst 9930 9467 9232 9478 9944
refl 9926
law 9946
subst 9929 9925 9232 9945 9947
spec 3480 9229 3482
subst 9924 9926 9233 9948 9949
refl 9921
law 9951
subst 9923 9915 9233 9950 9952
+ 1 9918
= 9919 9954
= 9917 1
* 1 148
* 5 146
= 9958 59
spec 3485 5 3486
refl 9957
law 9961
subst 9959 148 9227 9960 9962
spec 3480 5 3482
subst 9956 9957 9228 9963 9964
refl 9916
law 9966
subst 9955 9914 9228 9965 9967
subst 9920 9921 9879 9953 9968
* 338 25
+ 9917 3478
= 9970 9971
* 17 389
* 9973 8
* 9973 5
* 9973 1
+ 9975 9976
= 9974 9977
all 9978
spec 74 1080 1377
spec 9979 5 9980
spec 9972 9229 9981
subst 9913 9916 9879 9969 9982
refl 9910
law 9984
subst 9912 9904 9879 9983 9985
+ 1 9907
= 9908 9987
refl 9905
law 9989
subst 9988 9623 9613 9628 9990
subst 9909 9910 9880 9986 9991
* 9730 1
+ 59 3478
= 9993 9994
spec 79 1080 8687
spec 9995 9293 9996
subst 9878 9905 9880 9992 9997
subst 9878 9880 9735 9903 9998
refl 9875
law 10000
subst 9877 9869 9735 9999 10001
+ 1 9872
= 9873 10003
= 9871 1
* 51 9229
+ 245 10006
* 51 9253
+ 4296 10008
= 10009 1
+ 5 10006
+ 17 10008
= 10012 25
spec 56 9229 1377
refl 10011
law 10015
subst 10013 10006 9229 10014 10016
+ 1 10008
= 10009 10018
spec 56 5 1377
refl 10007
law 10021
subst 10019 245 5 10020 10022
subst 10010 10011 9293 10017 10023
* 51 25
+ 4296 55
= 10025 10026
* 51 8
+ 245 55
= 10028 10029
all 10030
spec 74 51 1377
spec 10031 5 10032
spec 10027 9229 10033
subst 10005 10007 9293 10024 10034
refl 9870
law 10036
subst 10004 9868 9293 10035 10037
subst 9874 9875 9736 10002 10038
* 9731 1
+ 55 9993
= 10040 10041
spec 8776 9727 8777
spec 10042 9293 10043
subst 9733 9870 9736 10039 10044
subst 9733 9736 9658 9867 10045
* 9728 610
* 9731 9223
= 10048 10040
refl 10047
law 10050
subst 10049 610 9293 9636 10051
* 1 9223
= 9224 10053
= 308 1
+ 9727 51
+ 9730 51
= 10057 1
+ 51 1080
+ 1 10059
+ 5 233
+ 51 8
= 10061 10062
spec 34 1 1377
spec 33 51 10064
spec 10063 1080 10065
+ 1080 51
+ 1 10067
+ 338 51
+ 5 10069
= 10070 8
+ 338 1
+ 1 338
= 10072 10073
spec 15 1080 1377
spec 10074 51 10075
refl 10068
law 10077
subst 10071 10067 10059 10076 10078
+ 9730 1
+ 5 10072
= 10080 10081
spec 22 1080 8557
spec 10082 51 10083
subst 10058 10068 10060 10079 10084
subst 10058 10060 9728 10066 10085
s 9727
= 1 10057
+ 9727 0
s 10089
+ 9730 0
s 10091
= 10092 193
add0 9727
law 10094
refl 10090
law 10096
subst 10093 10089 9727 10095 10097
addS 9727 0
law 10099
subst 10058 10090 10087 10098 10100
refl 10056
law 10102
subst 10088 10056 10087 10101 10103
= 308 193
= 307 1
* 3552 1
* 3608 5
= 10108 1
+ 55 435
+ 245 2778
= 10111 1
+ 1 435
+ 5 2778
= 10114 8
refl 10113
law 10116
subst 10115 435 1080 3487 10117
+ 1 2778
= 10111 10119
refl 10110
law 10121
subst 10120 55 1 9158 10122
subst 10112 10113 9727 10118 10123
* 3608 1
+ 55 2703
= 10125 10126
spec 8776 112 8777
spec 10127 1 10128
subst 10109 10110 9727 10124 10129
= 307 64
refl 473
law 10132
subst 10131 304 3552 9606 10133
subst 10106 10107 9727 10130 10134
refl 609
law 10136
subst 10105 473 9727 10135 10137
subst 10055 10087 10056 10104 10138
subst 10055 10056 9728 10086 10139
refl 611
law 10141
subst 10054 609 9728 10140 10142
subst 9726 10047 9729 10052 10143
subst 9726 9729 9658 10046 10144
refl 612
law 10146
subst 9725 611 9658 10145 10147
subst 9226 9659 9239 9724 10148
subst 9226 9239 616 9654 10149
gen 10150
gen 10151
gen 10152
gen 10153
mp 621 9222 10154
intro 10155
imp 588 7962
all 10157
imp 10158 89
all 10159
imp 10160 89
imp 204 10161
all 10162
spec 10162 1 1377
spec 92 1 1377
mp 92 10164 10165
intro 10166
imp 472 7962
all 10168
imp 10169 89
all 10170
imp 10171 89
imp 219 10172
imp 10162 10173
all 10174
= 7 0
imp 10176 89
all 10177
imp 10178 89
imp 10179 599
all 10180
imp 10181 89
all 10182
imp 10183 89
imp 97 10184
ind 10162
* 6 112
s 10187
* 10188 1
* 266 0
s 10190
= 10189 10191
imp 10192 89
all 10193
imp 10194 89
imp 10179 10195
all 10196
spec 10182 0 1377
spec 181 1 1377
imp 97 186
imp 388 10200
imp 108 4407
imp 1359 10202
all 10203
spec 125 193 1377
spec 10204 0 10205
spec 10201 1 10206
mp 10179 10207 1377
spec 97 1 1377
mp 97 10208 10209
mp 180 10199 10210
intro 10211
dne 10212
intro 10213
gen 10214
mp 10197 10198 10215
intro 10216
intro 10217
mp 10185 10186 10218
spec 7177 5 7178
mp 102 10220 7180
mp 219 10221 1377
mp 204 1377 10222
= 7 306
imp 10224 89
all 10225
imp 10226 89
* 6666 17
s 10228
= 7972 10229
imp 10230 89
all 10231
imp 10232 89
imp 10227 10233
all 10234
imp 10235 89
all 10236
imp 10237 89
* 549 5
= 10239 8184
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
= 113 112
imp 10246 89
all 10247
imp 10248 89
* 678 5
= 10250 8195
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 7953 10257
imp 8123 10258
imp 6664 10259
imp 1263 10260
imp 1477 6710
imp 369 10262
all 10263
* 825 5
s 8220
= 10265 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 219 10273
imp 6787 10274
imp 10264 10275
imp 1529 10276
all 10277
= 59 280
imp 10279 89
all 10280
imp 10281 89
imp 533 10282
imp 369 10283
all 10284
* 857 5
* 5916 1
s 10287
= 10286 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 219 10295
imp 544 10296
imp 10285 10297
imp 1643 10298
all 10299
all 10300
spec 565 112 1377
spec 10301 17 10302
spec 10278 17 10303
spec 10261 5 10304
mp 529 10305 1377
mp 540 10306 1377
spec 92 17 1377
mp 10249 10307 10308
mp 879 10309 1377
= 7 723
imp 10311 89
all 10312
imp 10313 89
* 8325 17
s 10315
= 8357 10316
imp 10317 89
all 10318
imp 10319 89
imp 10314 10320
all 10321
imp 10322 89
all 10323
imp 10324 89
= 7 927
imp 10326 89
all 10327
imp 10328 89
* 6927 1
* 6958 17
s 10331
= 10330 10332
imp 10333 89
all 10334
imp 10335 89
imp 10329 10336
all 10337
imp 10338 89
all 10339
imp 10340 89
* 127 10316
+ 10342 17
* 8325 10343
s 10344
= 8357 10345
imp 10346 89
all 10347
imp 10348 89
imp 10314 10349
all 10350
* 17 8184
+ 10352 1
spec 10339 10353 1377
* 857 1
= 10355 5
imp 10356 89
all 10357
imp 10358 89
s 8434
* 8021 10360
* 112 10360
+ 10362 5
* 6666 10363
s 10364
= 1 10345
* 8325 1
s 10367
* 127 10368
+ 10369 1
* 8325 10370
s 10371
* 8327 10368
= 10372 10373
* 6958 1
s 10375
* 5 10376
+ 10377 1
* 6958 10378
s 10379
* 6958 5
s 10381
* 10382 10376
= 10380 10383
all 10384
spec 576 6666 1377
spec 10385 112 10386
spec 10374 5 10387
refl 10365
law 10389
subst 10366 10365 10361 10388 10390
= 1 127
imp 10392 89
* 8327 10316
= 8357 10394
imp 10395 89
all 10396
imp 10397 89
* 6958 389
s 10399
= 10355 10400
imp 10401 89
all 10402
imp 10403 89
* 10400 5
= 10355 10405
imp 10406 89
all 10407
imp 10408 89
imp 10404 10409
= 8277 17
imp 10411 89
all 10412
imp 10413 89
= 8277 69
imp 10415 89
all 10416
imp 10417 89
imp 10414 10418
all 10419
* 193 260
s 10421
spec 446 10422 1377
spec 10420 8021 10423
spec 10410 10360 10424
= 7 389
imp 10426 89
all 10427
imp 10428 89
= 10330 10400
imp 10430 89
all 10431
imp 10432 89
imp 8354 10433
spec 10434 1 1377
spec 210 1 1377
spec 209 127 10436
spec 449 1 1377
spec 448 127 10438
mp 10314 10439 1377
mp 1333 10437 10440
mp 10393 10441 1377
mp 10429 10435 10442
mp 8361 10425 10443
mp 10398 1377 10444
intro 10445
* 6958 112
s 10447
* 10400 10448
= 10330 10449
imp 10450 89
all 10451
imp 10452 89
subst 2526 1 127 1377 2528
* 927 280
s 10455
* 10456 1
= 10457 5
imp 10458 89
all 10459
imp 10460 89
* 10360 8021
= 1 10394
* 8327 1
* 1 8327
= 10464 10465
spec 66 8021 1377
spec 10466 10360 10467
refl 10361
law 10469
subst 10463 10361 10462 10468 10470
* 5886 1
= 10472 10316
imp 10473 89
all 10474
imp 10475 89
= 10457 10448
imp 10477 89
all 10478
imp 10479 89
* 10448 5
= 10457 10481
imp 10482 89
all 10483
imp 10484 89
imp 10480 10485
* 1446 862
s 10487
* 10488 1
= 10489 17
imp 10490 89
all 10491
imp 10492 89
= 10489 69
imp 10494 89
all 10495
imp 10496 89
imp 10493 10497
all 10498
spec 446 5857 1377
spec 10499 10360 10500
spec 10486 8021 10501
* 5857 17
= 10503 10360
spec 10474 17 1377
mp 10504 10505 1377
intro 10506
mp 10476 10502 10507
subst 10461 10462 10361 10471 10508
subst 10453 127 1 10454 10509
mp 10398 1377 10510
intro 10511
mp 10393 10446 10512
intro 10513
dne 10514
subst 10359 10361 10365 10391 10515
intro 10516
gen 10517
mp 10351 10354 10518
intro 10519
mp 10341 1377 10520
intro 10521
gen 10522
mp 10242 1377 10523
intro 10524
dne 10525
mp 10325 1377 10526
intro 10527
gen 10528
mp 10245 10310 10529
intro 10530
dne 10531
mp 10238 1377 10532
intro 10533
gen 10534
mp 10160 10223 10535
intro 10536
dne 10537
intro 10538
intro 10539
gen 10540
mp 10175 10219 10541
mp 10163 10167 10542
intro 10543
intro 10544
gen 10545
gen 10546
mp 608 10156 10547
intro 10548
s 148
* 17 10550
+ 10551 5
* 112 10552
s 10553
= 10554 1
* 17 17
* 5 10556
* 1 10557
+ 4823 9251
+ 10558 10559
+ 51 10560
s 518
* 10562 10550
= 1 10563
= 10563 1
+ 51 9251
+ 51 4823
* 10566 10567
+ 51 9229
+ 51 9227
* 10569 10570
= 10571 1
+ 10558 9251
+ 10567 10573
* 5 9232
+ 10575 9229
+ 10570 10576
= 10577 1
+ 4823 10573
+ 51 10579
+ 9227 10576
+ 51 10581
= 10582 233
+ 10575 1
+ 9227 10584
+ 9227 1
+ 10575 10586
= 10585 10587
+ 4992 8
+ 4992 1
+ 5 10590
= 10589 10591
all 10592
spec 34 4823 1377
spec 10593 10558 10594
spec 10588 9251 10595
refl 10580
law 10597
subst 10583 10579 10560 10596 10598
+ 10570 1
+ 51 10586
= 10600 10601
+ 8772 1
= 10603 10062
all 10604
spec 23 51 1377
spec 10605 4823 10606
spec 10602 10573 10607
subst 10578 10580 10561 10599 10608
* 51 10567
* 9251 10567
+ 10610 10611
* 51 10570
* 9229 10570
+ 10613 10614
= 10615 1
+ 10567 10611
+ 10570 10614
= 10618 10600
= 10614 1
+ 9251 10558
+ 9229 1
+ 1 9229
= 10622 10623
spec 15 9251 1377
spec 10624 10558 10625
* 9251 4823
+ 9536 10627
* 9229 51
* 9229 9227
+ 10629 10630
= 10631 1
+ 9251 10627
+ 9229 10630
= 10634 10622
= 10630 1
* 1 10556
* 5 10637
* 5 9231
* 17 10639
= 10640 1
* 64 10556
spec 9545 10556 9546
* 59 10556
* 69 9231
* 1 9231
= 10645 10646
= 70 4823
spec 66 5 1377
spec 10648 1 10649
refl 10644
law 10651
subst 10647 59 64 10650 10652
= 1 10645
* 148 1
* 112 59
= 10655 10656
all 10657
spec 86 5 1377
spec 10658 1 10659
spec 84 10556 10660
subst 10654 10644 10638 10661 10652
subst 10641 10644 10642 10653 10662
subst 10641 10642 10558 10643 10663
* 17 4823
* 5 10665
* 112 9227
* 17 10667
= 10668 70
= 10667 1
* 4823 17
* 9227 1
* 5 435
= 10672 10673
spec 85 17 3481
spec 10674 17 10675
* 70 17
* 148 112
= 10678 1080
= 435 1080
spec 66 17 1377
spec 10680 1 10681
refl 10677
law 10683
subst 10679 70 4823 10682 10684
= 1 10678
spec 9475 1 9476
spec 10657 17 10687
subst 10686 10677 10665 10688 10684
subst 10670 10677 10671 10685 10689
subst 10670 10671 10637 10676 10690
refl 10666
law 10692
subst 10669 10665 10637 10691 10693
* 17 435
= 9563 10695
spec 10658 17 10659
spec 10696 4823 10697
subst 10636 10666 10638 10694 10698
subst 10636 10638 10558 10664 10699
refl 10633
law 10701
subst 10635 10627 10558 10700 10702
+ 1 10630
= 10631 10704
spec 53 9251 1377
refl 10628
law 10707
subst 10705 9536 9251 10706 10708
subst 10632 10633 10621 10703 10709
* 9229 233
+ 10629 9563
= 10711 10712
* 9253 8
* 9253 5
+ 10715 9472
= 10714 10716
all 10717
spec 74 9251 1377
spec 10718 51 10719
spec 10713 4823 10720
subst 10620 10628 10621 10710 10721
subst 10620 10621 10573 10626 10722
refl 10617
law 10724
subst 10619 10611 10573 10723 10725
+ 1 10614
= 10615 10727
= 10613 1
* 51 51
* 51 4823
+ 10730 10731
* 51 9227
+ 10730 10733
= 10734 1
+ 51 10731
+ 51 10733
= 10737 233
spec 56 4823 1377
refl 10736
law 10740
subst 10738 10731 4823 10739 10741
+ 1 10733
= 10734 10743
spec 56 51 1377
refl 10732
law 10746
subst 10744 10730 51 10745 10747
subst 10735 10736 10567 10742 10748
* 51 233
+ 10730 55
= 10750 10751
spec 10031 51 10032
spec 10752 4823 10753
subst 10729 10732 10567 10749 10754
refl 10612
law 10756
subst 10728 10610 10567 10755 10757
subst 10616 10617 10574 10726 10758
* 10569 1
+ 55 9563
= 10760 10761
spec 8776 9251 8777
spec 10762 10567 10763
subst 10572 10612 10574 10759 10764
subst 10572 10574 10561 10609 10765
* 10566 567
* 10569 10550
= 10768 10760
= 10550 1
+ 4823 51
+ 1 9227
= 10586 10772
spec 15 4823 1377
spec 10773 51 10774
s 4823
+ 9227 51
= 1 10777
= 10777 1
+ 4823 0
s 10780
+ 9227 0
s 10782
= 10783 193
add0 4823
law 10785
refl 10781
law 10787
subst 10784 10780 4823 10786 10788
addS 4823 0
law 10790
subst 10779 10781 10776 10789 10791
refl 10771
law 10793
subst 10778 10771 10776 10792 10794
= 10550 193
refl 567
law 10797
subst 10796 70 4823 10682 10798
subst 10770 10776 10771 10795 10799
subst 10770 10771 10567 10775 10800
refl 10767
law 10802
subst 10769 567 10567 10801 10803
* 1 10550
= 10563 10805
= 10562 1
+ 9251 51
spec 10624 51 10625
s 9251
+ 9229 51
= 1 10811
= 10811 1
+ 9251 0
s 10814
+ 9229 0
s 10816
= 10817 193
add0 9251
law 10819
refl 10815
law 10821
subst 10818 10814 9251 10820 10822
addS 9251 0
law 10824
subst 10813 10815 10810 10823 10825
refl 10808
law 10827
subst 10812 10808 10810 10826 10828
= 10562 193
spec 10680 5 10681
refl 572
law 10832
subst 10830 69 9251 10831 10833
subst 10807 10810 10808 10829 10834
subst 10807 10808 10566 10809 10835
refl 573
law 10837
subst 10806 572 10566 10836 10838
subst 10565 10767 10568 10804 10839
subst 10565 10568 10561 10766 10840
subst 10564 573 10561 10841 10838
+ 10560 51
+ 9227 9229
+ 10575 10844
+ 10845 51
= 10846 1
+ 51 10559
+ 10558 10848
+ 10575 233
+ 51 10584
= 10850 10851
* 17 9256
+ 10853 8
+ 10853 1
+ 5 10855
= 10854 10856
all 10857
spec 34 10558 1377
spec 10858 51 10859
spec 10852 10559 10860
+ 10559 51
+ 10558 10862
+ 10844 51
+ 10575 10864
= 10865 10584
= 10864 1
+ 4823 10566
+ 9227 233
= 10869 10601
spec 10593 51 10594
spec 10870 9251 10871
+ 4823 10808
+ 9227 10811
= 10874 10586
refl 10873
law 10876
subst 10875 10808 10566 10809 10877
+ 10844 1
+ 9227 10622
= 10879 10880
+ 4992 5
+ 10882 1
= 10883 10589
all 10884
spec 23 4823 1377
spec 10885 9251 10886
spec 10881 51 10887
subst 10867 10873 10868 10878 10888
subst 10867 10868 10848 10872 10889
refl 10863
law 10891
subst 10866 10862 10848 10890 10892
+ 10845 1
+ 10575 10879
= 10894 10895
+ 10853 5
+ 10897 1
= 10898 10854
all 10899
spec 23 10558 1377
spec 10900 10559 10901
spec 10896 51 10902
subst 10847 10863 10849 10893 10903
subst 10847 10849 10561 10861 10904
s 10560
= 1 10846
+ 10560 0
s 10908
+ 10845 0
s 10910
= 10911 193
add0 10560
law 10913
refl 10909
law 10915
subst 10912 10908 10560 10914 10916
addS 10560 0
law 10918
subst 10847 10909 10906 10917 10919
refl 10843
law 10921
subst 10907 10843 10906 10920 10922
= 10554 193
= 10553 1
* 1 9251
+ 10926 5
+ 1 10927
* 17 10928
* 5 9229
+ 10930 17
+ 5 10931
* 112 10932
= 10933 1
* 17 10927
+ 70 10935
* 112 10931
+ 148 10937
= 10938 1
+ 4823 10935
+ 9227 10937
= 10941 10586
= 10937 1
* 17 10926
+ 10944 69
* 112 10930
+ 10946 518
= 10947 1
+ 10558 69
+ 10575 518
= 10950 10584
refl 10949
law 10952
subst 10951 69 9251 10831 10953
+ 1 518
= 10947 10955
= 10946 1
* 17 9251
* 1 10958
* 5 9925
= 10960 59
= 9925 1
* 9251 17
spec 10696 17 10697
* 69 17
= 9931 1080
refl 10965
law 10967
subst 10966 69 9251 10831 10968
= 1 9931
* 518 1
* 112 70
= 10971 10972
spec 9475 5 9476
spec 10973 17 10974
subst 10970 10965 10958 10975 10968
subst 10962 10965 10963 10969 10976
subst 10962 10963 10557 10964 10977
refl 10959
law 10979
subst 10961 10958 10557 10978 10980
* 4823 9251
spec 10674 9251 10675
* 70 9251
* 148 9229
= 10985 9230
refl 10984
law 10987
subst 10986 70 4823 10682 10988
= 1 10985
spec 10657 9251 10687
subst 10990 10984 10944 10991 10988
subst 10957 10984 10982 10989 10992
subst 10957 10982 10959 10983 10993
subst 10957 10959 10558 10981 10994
refl 10945
law 10996
subst 10956 10944 10558 10995 10997
subst 10948 10949 10573 10954 10998
+ 10930 1
* 112 11000
+ 10946 435
= 11001 11002
spec 9445 10926 9446
spec 11003 5 11004
subst 10943 10945 10573 10999 11005
refl 10940
law 11007
subst 10942 10935 10573 11006 11008
+ 1 10937
= 10938 11010
refl 10936
law 11012
subst 11011 70 4823 10682 11013
subst 10939 10940 10579 11009 11014
spec 9445 1 9446
spec 8624 10927 11016
subst 10934 10936 10579 11015 11017
subst 10934 10579 10560 10596 11018
= 10553 435
= 10552 1
+ 10927 1
+ 10931 5
= 11023 1
+ 10926 13
+ 10930 8
+ 5 11000
= 11026 11027
* 17 9253
+ 11029 8
+ 11029 1
+ 5 11031
= 11030 11032
all 11033
spec 34 10926 1377
spec 11034 1 11035
spec 11028 5 11036
+ 10926 8
+ 10930 18
= 11039 11000
refl 11038
law 11041
subst 11040 8 13 8814 11042
+ 10931 1
+ 10930 25
= 11044 11045
+ 11029 5
+ 11047 1
= 11048 11030
all 11049
spec 23 10926 1377
spec 11050 5 11051
spec 11046 1 11052
subst 11024 11038 11025 11043 11053
subst 11024 11025 10928 11037 11054
= 10552 13
= 10551 1
* 5 10567
* 17 10570
= 11059 1
+ 5 10926
spec 7931 10926 7932
* 5 4823
+ 8608 11063
* 17 9227
+ 8611 11065
= 11066 1
+ 5 11063
+ 17 11065
= 11069 25
= 11065 1
* 64 17
spec 9545 17 9546
* 59 17
* 69 112
= 11075 1080
refl 11074
law 11077
subst 11076 59 64 10650 11078
= 1 11075
spec 84 17 10660
subst 11080 11074 11063 11081 11078
subst 11071 11074 11072 11079 11082
subst 11071 11072 10926 11073 11083
refl 11068
law 11085
subst 11070 11063 10926 11084 11086
+ 1 11065
= 11066 11088
refl 11064
law 11090
subst 11089 8608 5 3292 11091
subst 11067 11068 11061 11087 11092
spec 8640 4823 8641
subst 11060 11064 11061 11093 11094
subst 11060 11061 10927 11062 11095
= 10551 70
refl 568
law 11098
subst 11097 567 10567 10801 11099
subst 11057 11058 10927 11096 11100
refl 569
law 11102
subst 11056 568 10927 11101 11103
subst 11021 11022 10928 11055 11104
refl 570
law 11106
subst 11020 569 10928 11105 11107
subst 10925 10929 10560 11019 11108
refl 571
law 11110
subst 10924 570 10560 11109 11111
subst 10555 10906 10843 10923 11112
subst 10555 10843 10561 10905 11113
subst 10555 10561 573 10842 11114
gen 11115
gen 11116
gen 11117
mp 577 10549 11118
intro 11119
* 5234 5
* 5857 1
s 11122
= 11121 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
= 58 389
imp 11131 89
all 11132
spec 6663 193 1377
spec 425 1 1377
mp 425 11134 11135
= 113 127
imp 11137 89
all 11138
imp 11139 89
imp 794 186
imp 6514 11141
spec 10204 17 10205
spec 11142 112 11143
+ 193 5
= 11145 17
spec 586 5 1377
+ 6 17
= 11148 1
+ 51 13
+ 168 5
= 1 11151
= 11151 1
+ 3550 5
= 11154 1
+ 51 18
= 11156 233
refl 10062
law 11158
subst 11157 8 13 8814 11159
+ 3550 1
+ 51 25
= 11161 11162
spec 10605 5 10606
spec 11163 1 11164
subst 11155 10062 11150 11160 11165
= 11151 13
= 168 1
+ 5 51
spec 7931 51 7932
= 1 3578
= 3578 1
+ 5 0
s 11173
= 3586 193
add0 5
law 11176
refl 11174
law 11178
subst 11175 11173 5 11177 11179
addS 5 0
law 11181
subst 11172 11174 6 11180 11182
refl 11169
law 11184
subst 11171 11169 6 11183 11185
subst 11168 11169 8772 11170 11186
refl 7
law 11188
subst 11167 6 8772 11187 11189
subst 11153 10603 11150 11166 11190
subst 11152 7 11150 11191 11189
+ 233 5
spec 10605 1 10606
spec 10604 5 11194
= 11148 42
= 6 1
+ 1 51
spec 15 1 1377
spec 14 51 11199
= 1 11169
= 11169 1
+ 1 0
s 11203
= 11174 193
add0 1
law 11206
refl 11204
law 11208
subst 11205 11203 1 11207 11209
addS 1 0
law 11211
subst 11202 11204 193 11210 11212
refl 11198
law 11214
subst 11201 11198 193 11213 11215
subst 11197 11198 233 11200 11216
refl 11145
law 11218
subst 11196 193 233 11217 11219
subst 11149 11193 11150 11195 11220
subst 11149 11150 7 11192 11221
subst 11149 7 17 1377 11222
mp 11146 11147 11223
intro 11224
mp 588 11144 11225
mp 11140 11226 1377
mp 7953 11136 11227
* 6809 5
s 10472
= 11229 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
* 5234 1
* 5233 5233
* 5233 11239
s 11240
= 11238 11241
imp 11242 89
all 11243
= 233 5233
imp 11245 89
all 11246
imp 11247 89
spec 516 545 1377
= 233 307
imp 11250 89
all 11251
imp 11252 89
imp 369 11253
imp 8131 11254
spec 433 168 1377
spec 11255 389 11256
mp 8127 11257 8162
mp 1529 11258 1377
mp 11248 11249 11259
* 723 280
s 11261
* 11262 5
s 10457
= 11263 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
* 306 17
* 306 6808
* 11272 11273
+ 11274 5
* 6809 11275
= 11276 11230
imp 11277 89
all 11278
imp 11279 89
* 304 5233
* 2845 11281
+ 11282 1
spec 11269 11283 1377
* 5234 11283
* 5857 11282
s 11286
= 11285 11287
spec 11278 11282 1377
= 11276 1
* 5234 11282
+ 11291 11238
* 6809 11274
+ 11293 11229
= 11294 1
+ 11291 11241
* 6808 6808
* 6808 11297
s 11298
+ 11293 11299
= 11300 1
* 677 11282
s 11302
+ 11291 11303
* 5795 11274
s 11305
+ 11293 11306
= 11307 1
+ 5234 677
* 11309 11282
s 11310
+ 6809 5795
* 11312 11274
s 11313
* 1 11274
s 11315
= 11314 11316
= 1 5886
= 5886 1
+ 304 168
* 11320 260
s 11321
+ 306 304
* 11323 683
s 11324
= 11325 1
+ 5233 677
s 11327
= 1 11312
+ 6809 1
+ 6808 1
s 11331
= 11330 11332
spec 11 5233 1377
spec 11333 677 11334
refl 11309
law 11336
subst 11329 11309 11328 11335 11337
= 11325 193
* 11323 1
+ 730 473
= 11340 11341
+ 723 5
* 11343 1
+ 7406 59
= 11344 11345
all 11346
spec 80 304 1377
spec 11347 168 11348
spec 11342 260 11349
refl 11322
law 11351
subst 11339 11321 11327 11350 11352
subst 11326 11328 11309 11338 11353
s 3374
= 5886 11355
+ 304 17
s 11357
= 1 11323
addS 304 17
law 11360
refl 11320
law 11362
subst 11359 11320 11358 11361 11363
= 723 193
+ 306 112
= 1 11366
refl 11357
law 11368
subst 11367 11357 127 1377 11369
refl 306
law 11371
subst 11365 127 11357 11370 11372
subst 8783 11358 11320 11364 11373
refl 5857
law 11375
subst 11356 306 11320 11374 11376
subst 11319 11322 11309 11354 11377
subst 11318 5857 11309 11378 11376
refl 11311
law 11380
subst 11317 11309 5857 11379 11381
+ 11291 11302
s 11383
+ 11293 11305
s 11385
= 11386 193
= 1 11313
* 11312 1
* 6809 1
* 5795 1
+ 11390 11391
= 11389 11392
+ 11262 5
* 11394 1
* 11262 1
+ 11396 59
= 11395 11397
all 11398
spec 80 5234 1377
spec 11399 677 11400
spec 11393 11282 11401
refl 11310
law 11403
subst 11388 11310 11383 11402 11404
refl 11384
law 11406
subst 11387 11383 11310 11405 11407
addS 11291 11302
law 11409
subst 11308 11384 11311 11408 11410
subst 11308 11311 11287 11382 11411
+ 11293 193
= 11300 11413
= 1 11305
= 11305 1
* 168 2845
* 260 11281
* 11417 11418
* 683 11273
* 1 11420
= 11421 11298
* 304 11272
= 1 11423
= 11423 1
* 168 5
* 304 11426
* 304 17
* 306 11428
= 11429 730
refl 11427
law 11431
subst 11430 11426 260 1377 11432
+ 10930 9227
+ 9251 11434
+ 5 11435
= 1 11429
= 11429 1
+ 5 9251
* 3552 11439
* 3608 9234
= 11441 1
+ 11439 11434
+ 9234 1
+ 17 10622
= 11444 11445
spec 8515 9251 8516
spec 11446 11434 11447
* 51 11439
* 112 11439
+ 11449 11450
* 51 9234
* 127 9234
+ 11452 11453
= 11454 1
+ 11439 11450
+ 9234 11453
= 11457 11444
= 11453 1
+ 9227 10930
+ 1 4992
= 10590 11461
spec 15 9227 1377
spec 11462 10930 11463
* 112 9251
+ 148 11465
* 127 9229
+ 146 11467
= 11468 1
+ 9227 11465
+ 4992 11467
= 11471 10590
= 11467 1
* 5 518
* 17 3199
= 11475 70
refl 11474
law 11477
subst 11476 518 9229 9632 11478
* 9227 17
* 4992 1
* 17 2703
= 11481 11482
spec 10658 112 10659
spec 11483 17 11484
* 148 17
* 146 112
= 11487 1080
refl 11486
law 11489
subst 11488 148 9227 9960 11490
= 1 11487
* 146 1
* 127 70
= 11493 11494
spec 3499 5 3500
spec 11495 17 11496
subst 11492 11486 11465 11497 11490
subst 11473 11486 11480 11491 11498
subst 11473 11480 11474 11485 11499
subst 11473 11474 10930 11479 11500
refl 11470
law 11502
subst 11472 11465 10930 11501 11503
+ 1 11467
= 11468 11505
refl 11466
law 11507
subst 11506 148 9227 9960 11508
subst 11469 11470 11460 11504 11509
* 127 25
+ 146 2703
= 11511 11512
* 389 8
+ 3495 2708
= 11514 11515
all 11516
spec 74 112 1377
spec 11517 5 11518
spec 11513 9251 11519
subst 11459 11466 11460 11510 11520
subst 11459 11460 11434 11464 11521
refl 11456
law 11523
subst 11458 11450 11434 11522 11524
+ 1 11453
= 11454 11526
= 11452 1
* 51 9251
+ 245 11529
+ 4296 10006
= 11531 1
+ 5 11529
+ 17 10006
= 11534 25
spec 56 9251 1377
refl 11533
law 11537
subst 11535 11529 9251 11536 11538
+ 1 10006
= 11531 11540
refl 11530
law 11542
subst 11541 245 5 10020 11543
subst 11532 11533 11439 11539 11544
spec 10027 9251 10033
subst 11528 11530 11439 11545 11546
refl 11451
law 11548
subst 11527 11449 11439 11547 11549
subst 11455 11456 11443 11525 11550
spec 10127 11439 10128
subst 11442 11451 11443 11551 11552
subst 11442 11443 11436 11448 11553
* 3552 11426
* 3608 11428
= 11556 10125
= 11428 1
* 3550 5
* 3552 17
= 11560 1
+ 245 69
+ 4296 518
= 11563 1
+ 5 69
+ 17 518
= 11566 25
refl 11565
law 11568
subst 11567 69 9251 10831 11569
= 11563 10955
refl 11562
law 11572
subst 11571 245 5 10020 11573
subst 11564 11565 11439 11570 11574
= 10107 10110
spec 8776 17 8777
spec 11576 5 11577
subst 11561 11562 11439 11575 11578
= 11428 4823
refl 11426
law 11581
subst 11580 168 3550 3598 11582
subst 11558 11559 11439 11579 11583
refl 11555
law 11585
subst 11557 11426 11439 11584 11586
* 1 11428
= 11429 11588
subst 11589 304 3552 9606 11432
subst 11438 11555 11440 11587 11590
subst 11438 11440 11436 11554 11591
subst 11437 11427 11436 11592 11432
+ 5 9227
* 3550 11594
+ 17 4992
* 3552 11596
= 11597 1
+ 9251 10930
+ 11594 11599
+ 9229 11029
+ 11596 11601
= 11602 1
+ 9227 11599
+ 5 11604
+ 4992 11601
+ 17 11606
= 11607 25
= 11606 1
+ 9251 11460
+ 4992 11029
+ 9229 11611
= 11612 10622
refl 11610
law 11614
subst 11613 11460 11434 11464 11615
+ 4992 10622
+ 9229 10590
= 11617 11618
+ 935 8
+ 935 1
+ 5 11621
= 11620 11622
all 11623
spec 34 9227 1377
spec 11624 9251 11625
spec 11619 10930 11626
subst 11609 11610 11435 11616 11627
refl 11605
law 11629
subst 11608 11604 11435 11628 11630
+ 11596 1
+ 17 10590
= 11632 11633
spec 8515 9227 8516
spec 11634 11599 11635
subst 11603 11605 11436 11631 11636
* 51 11594
* 17 11594
+ 11638 11639
* 51 11596
* 112 11596
+ 11641 11642
= 11643 1
+ 11594 11639
+ 11596 11642
= 11646 11632
= 11642 1
+ 69 11065
* 112 4992
+ 518 11650
= 11651 1
+ 9251 11065
+ 9229 11650
= 11654 10622
= 11650 1
* 9251 112
spec 10696 112 10697
* 518 127
= 11659 2621
refl 11075
law 11661
subst 11660 69 9251 10831 11662
= 1 11659
spec 10973 112 10974
subst 11664 11075 11065 11665 11662
subst 11656 11075 11657 11663 11666
subst 11656 11657 10930 11658 11667
refl 11653
law 11669
subst 11655 11065 10930 11668 11670
+ 1 11650
= 11651 11672
refl 11649
law 11674
subst 11673 69 9251 10831 11675
subst 11652 11653 11599 11671 11676
* 112 25
+ 518 435
= 11678 11679
spec 9445 5 9446
spec 11680 9227 11681
subst 11648 11649 11599 11677 11682
refl 11645
law 11684
subst 11647 11639 11599 11683 11685
+ 1 11642
= 11643 11687
= 11641 1
+ 245 10733
* 51 4992
+ 4296 11691
= 11692 1
+ 5 10733
+ 17 11691
= 11695 25
spec 56 9227 1377
refl 11694
law 11698
subst 11696 10733 9227 11697 11699
+ 1 11691
= 11692 11701
refl 11690
law 11703
subst 11702 245 5 10020 11704
subst 11693 11694 11594 11700 11705
spec 10027 9227 10033
subst 11689 11690 11594 11706 11707
refl 11640
law 11709
subst 11688 11638 11594 11708 11710
subst 11644 11645 11600 11686 11711
spec 11576 11594 11577
subst 11598 11640 11600 11712 11713
subst 11598 11600 11436 11637 11714
* 3550 2845
* 3552 11272
= 11717 10107
= 11272 1
* 3552 5
* 3608 17
= 11721 1
+ 245 148
+ 4296 146
= 11724 1
+ 5 148
+ 17 146
= 11727 25
refl 11726
law 11729
subst 11728 148 9227 9960 11730
+ 1 146
= 11724 11732
refl 11723
law 11734
subst 11733 245 5 10020 11735
subst 11725 11726 11594 11731 11736
spec 10127 5 10128
subst 11722 11723 11594 11737 11738
= 11272 4823
refl 2845
law 11741
subst 11740 304 3552 9606 11742
subst 11719 11720 11594 11739 11743
refl 11716
law 11745
subst 11718 2845 11594 11744 11746
* 1 11272
= 11423 11748
refl 11417
law 11750
subst 11749 168 3550 3598 11751
subst 11425 11716 11595 11747 11752
subst 11425 11595 11436 11715 11753
subst 11425 11436 11427 11593 11754
subst 11425 11427 5233 11433 11755
subst 11424 11417 5233 11756 11751
* 6808 1
= 11758 11298
= 1 11420
= 11420 1
* 260 304
* 11762 5233
* 683 306
* 11764 6808
* 1 6808
= 11765 11766
* 683 1
= 11768 3374
spec 66 260 1377
spec 11769 304 11770
refl 11763
law 11772
subst 11767 11762 5233 11771 11773
= 1 11765
* 11764 1
* 683 730
= 11776 11777
* 280 5
* 11779 1
* 280 59
= 11780 11781
all 11782
spec 86 260 1377
spec 11783 304 11784
spec 11778 5233 11785
subst 11775 11763 11418 11786 11773
subst 11761 11763 11239 11774 11787
refl 11418
law 11789
subst 11760 11418 11239 11788 11790
refl 11240
law 11792
subst 11759 11239 11418 11791 11793
subst 11422 5233 11417 11757 11794
* 11272 1
* 5795 11796
* 11423 11768
= 11797 11798
* 5841 59
* 280 1
* 307 11801
= 11800 11802
all 11803
* 4210 59
* 1053 70
= 11805 11806
all 11807
all 11808
spec 524 168 1377
spec 11809 260 11810
spec 11804 2845 11811
spec 11799 11281 11812
subst 11416 11419 11240 11795 11813
refl 11302
law 11815
subst 11415 11302 11240 11814 11816
refl 11296
law 11818
subst 11414 11240 11302 11817 11819
subst 11301 11304 11287 11412 11820
+ 11293 1
= 11294 11822
refl 11292
law 11824
subst 11823 11238 11241 1377 11825
subst 11295 11296 11287 11821 11826
+ 11274 1
* 6809 11828
+ 11293 11390
= 11829 11830
* 11262 8
+ 11263 11396
= 11832 11833
all 11834
spec 74 5234 1377
spec 11835 11282 11836
spec 11831 1 11837
subst 11290 11292 11287 11827 11838
mp 11288 11289 11839
intro 11840
mp 11280 11284 11841
intro 11842
mp 11271 1377 11843
intro 11844
gen 11845
mp 11244 11260 11846
intro 11847
dne 11848
mp 11237 1377 11849
intro 11850
gen 11851
mp 11133 11228 11852
intro 11853
dne 11854
mp 11130 1377 11855
intro 11856
gen 11857
mp 218 1377 11858
intro 11859
dne 11860
intro 11861
intro 11862
intro 11863
intro 11864
gen 11865
gen 11866
gen 11867
gen 11868
mp 566 11120 11869
intro 11870
* 3199 69
= 11872 1
* 112 83
* 112 69
* 127 11875
= 11876 1
* 112 9544
* 146 148
= 1 11879
spec 11495 70 11496
refl 520
law 11882
subst 11880 520 11878 11881 11883
= 11876 2703
= 11875 1
* 17 148
= 1 11887
= 11887 1
= 11887 70
refl 9544
law 11891
subst 11890 70 4823 10682 11892
subst 11889 11063 10926 11084 11893
subst 11888 9544 10926 11894 11892
* 17 64
= 11465 1
* 1 69
= 11474 59
refl 11898
law 11900
subst 11899 69 9251 10831 11901
* 4823 5
spec 10674 5 10675
* 70 5
= 11486 4823
refl 11905
law 11907
subst 11906 70 4823 10682 11908
= 1 11486
spec 10657 5 10687
subst 11910 11905 11896 11911 11908
subst 11897 11905 11903 11909 11912
subst 11897 11903 11898 11904 11913
subst 11897 11898 10926 11902 11914
= 11875 435
refl 83
law 11917
subst 11916 59 64 10650 11918
subst 11886 11896 10926 11915 11919
subst 11886 10926 9544 11895 11920
refl 11874
law 11922
subst 11885 83 9544 11921 11923
subst 11877 11878 520 11884 11924
spec 9940 59 9941
subst 11873 11874 520 11925 11926
gen 11927
gen 11928
gen 11929
gen 11930
mp 525 11871 11931
intro 11932
spec 507 1 1377
mp 369 11934 1377
* 168 1
* 17 10556
s 11937
= 11936 11938
imp 11939 89
all 11940
imp 11941 89
s 59
* 6 11943
= 11944 511
spec 11940 11943 1377
s 64
* 193 11947
* 1 1
* 1 11949
s 11950
= 11948 11951
subst 2657 5 193 1377 2665
* 6 5
s 11954
* 5475 11955
= 11956 1
+ 11949 11950
+ 11949 11958
+ 11949 11959
+ 1 11960
+ 1 11961
+ 1 11962
+ 51 11963
+ 51 11964
* 193 193
* 193 11966
s 11967
* 6 6
* 6 11969
s 11970
= 1 11971
= 11971 1
+ 11964 51
+ 509 510
+ 509 11975
+ 509 11976
+ 5 11977
+ 5 11978
+ 5 11979
+ 51 11980
+ 11981 51
= 11982 1
+ 11963 51
+ 51 11984
+ 11980 51
+ 51 11986
= 11987 233
= 11986 1
+ 51 11962
+ 1 11990
spec 10063 11962 10065
+ 11962 51
+ 1 11993
+ 11979 51
+ 5 11995
= 11996 8
= 11995 1
+ 51 11961
+ 1 11999
spec 10063 11961 10065
+ 11961 51
+ 1 12002
+ 11978 51
+ 5 12004
= 12005 8
= 12004 1
+ 51 11960
+ 1 12008
spec 10063 11960 10065
+ 11960 51
+ 1 12011
+ 11977 51
+ 5 12013
= 12014 8
= 12013 1
+ 51 11959
+ 11949 12017
+ 509 233
+ 509 1
+ 51 12020
= 12019 12021
+ 10556 8
+ 10556 1
+ 5 12024
= 12023 12025
all 12026
spec 34 11949 1377
spec 12027 51 12028
spec 12022 11959 12029
+ 11959 51
+ 11949 12031
+ 11976 51
+ 509 12033
= 12034 12020
= 12033 1
+ 51 11958
+ 11949 12037
spec 12022 11958 12029
+ 11958 51
+ 11949 12040
+ 11975 51
+ 509 12042
= 12043 12020
= 12042 1
+ 51 11950
+ 11949 12046
spec 12022 11950 12029
+ 11950 51
+ 11949 12049
+ 510 51
+ 509 12051
= 12052 12020
+ 510 1
+ 1 510
= 12054 12055
spec 15 11950 1377
spec 12056 51 12057
refl 12050
law 12059
subst 12053 12049 12046 12058 12060
+ 11975 1
+ 509 12054
= 12062 12063
+ 10556 5
+ 12065 1
= 12066 12023
all 12067
spec 23 11949 1377
spec 12068 11950 12069
spec 12064 51 12070
subst 12045 12050 12047 12061 12071
subst 12045 12047 12037 12048 12072
refl 12041
law 12074
subst 12044 12040 12037 12073 12075
+ 11976 1
+ 509 12062
= 12077 12078
spec 12068 11958 12069
spec 12079 51 12080
subst 12036 12041 12038 12076 12081
subst 12036 12038 12017 12039 12082
refl 12032
law 12084
subst 12035 12031 12017 12083 12085
+ 11977 1
+ 509 12077
= 12087 12088
spec 12068 11959 12069
spec 12089 51 12090
subst 12016 12032 12018 12086 12091
subst 12016 12018 12008 12030 12092
refl 12012
law 12094
subst 12015 12011 12008 12093 12095
+ 11978 1
+ 5 12087
= 12097 12098
spec 22 11960 8557
spec 12099 51 12100
subst 12007 12012 12009 12096 12101
subst 12007 12009 11999 12010 12102
refl 12003
law 12104
subst 12006 12002 11999 12103 12105
+ 11979 1
+ 5 12097
= 12107 12108
spec 22 11961 8557
spec 12109 51 12110
subst 11998 12003 12000 12106 12111
subst 11998 12000 11990 12001 12112
refl 11994
law 12114
subst 11997 11993 11990 12113 12115
+ 11980 1
+ 5 12107
= 12117 12118
spec 22 11962 8557
spec 12119 51 12120
subst 11989 11994 11991 12116 12121
subst 11989 11991 11964 11992 12122
refl 11985
law 12124
subst 11988 11984 11964 12123 12125
+ 11981 1
+ 51 12117
= 12127 12128
spec 10605 11963 10606
spec 12129 51 12130
subst 11983 11985 11965 12126 12131
s 11964
= 1 11982
+ 11964 0
s 12135
+ 11981 0
s 12137
= 12138 193
add0 11964
law 12140
refl 12136
law 12142
subst 12139 12135 11964 12141 12143
addS 11964 0
law 12145
subst 11983 12136 12133 12144 12146
refl 11974
law 12148
subst 12134 11974 12133 12147 12149
= 11971 193
= 11970 1
+ 1 11949
+ 1 12153
+ 51 12154
* 233 12155
+ 5 509
+ 5 12157
+ 51 12158
* 8772 12159
= 12160 1
+ 1 11959
+ 12155 12162
+ 5 11976
+ 12159 12164
= 12165 1
+ 12154 12162
+ 51 12167
+ 12158 12164
+ 51 12169
= 12170 233
= 12169 1
+ 12153 12162
+ 1 12173
+ 12157 12164
+ 5 12175
= 12176 8
= 12175 1
+ 11949 12162
+ 1 12179
+ 509 12164
+ 5 12181
= 12182 8
+ 509 8
+ 5 12020
= 12184 12185
spec 12027 1 12028
spec 12186 11959 12187
refl 12180
law 12189
subst 12183 12179 11961 12188 12190
+ 12157 1
= 12192 12185
spec 22 11949 8557
spec 12193 12162 12194
subst 12178 12180 11962 12191 12195
refl 12174
law 12197
subst 12177 12173 11962 12196 12198
+ 12158 1
+ 5 12192
= 12200 12201
spec 22 12153 8557
spec 12202 12162 12203
subst 12172 12174 11963 12199 12204
refl 12168
law 12206
subst 12171 12167 11963 12205 12207
+ 12159 1
+ 51 12200
= 12209 12210
spec 10605 12154 10606
spec 12211 12162 12212
subst 12166 12168 11964 12208 12213
* 51 12155
* 1 12155
+ 12215 12216
* 51 12159
* 5 12159
+ 12218 12219
= 12220 1
+ 12155 12216
+ 12159 12219
= 12223 12209
= 12219 1
* 1 12154
+ 52 12226
* 5 12158
+ 8608 12228
= 12229 1
+ 1 12226
+ 5 12228
= 12232 8
= 12228 1
* 1 12153
+ 11949 12235
* 5 12157
+ 509 12237
= 12238 12020
* 5 8
+ 509 59
= 12240 12241
spec 73 1 8661
spec 12242 11949 12243
refl 12236
law 12245
subst 12239 12235 11958 12244 12246
spec 12242 12153 12243
subst 12234 12236 11959 12247 12248
refl 12231
law 12250
subst 12233 12226 11959 12249 12251
+ 1 12228
= 12229 12253
refl 12227
law 12255
subst 12254 52 1 8669 12256
subst 12230 12231 12162 12252 12257
spec 8676 12154 8677
subst 12225 12227 12162 12258 12259
refl 12222
law 12261
subst 12224 12216 12162 12260 12262
+ 1 12219
= 12220 12264
= 12218 1
* 51 12154
+ 10730 12267
* 51 12158
+ 10730 12269
= 12270 1
+ 51 12267
+ 51 12269
= 12273 233
= 12269 1
* 51 12153
+ 55 12276
* 51 12157
+ 245 12278
= 12279 1
+ 1 12276
+ 5 12278
= 12282 8
= 12278 1
* 51 11949
+ 55 12285
* 51 509
+ 245 12287
= 12288 1
+ 1 12285
+ 5 12287
= 12291 8
spec 56 11949 1377
refl 12290
law 12294
subst 12292 12285 11949 12293 12295
+ 1 12287
= 12288 12297
refl 12286
law 12299
subst 12298 55 1 9158 12300
subst 12289 12290 12153 12296 12301
spec 10031 1 10032
spec 10030 11949 12303
subst 12284 12286 12153 12302 12304
refl 12281
law 12306
subst 12283 12276 12153 12305 12307
+ 1 12278
= 12279 12309
refl 12277
law 12311
subst 12310 55 1 9158 12312
subst 12280 12281 12154 12308 12313
spec 10030 12153 12303
subst 12275 12277 12154 12314 12315
refl 12272
law 12317
subst 12274 12267 12154 12316 12318
+ 1 12269
= 12270 12320
refl 12268
law 12322
subst 12321 10730 51 10745 12323
subst 12271 12272 12155 12319 12324
spec 10752 12154 10753
subst 12266 12268 12155 12325 12326
refl 12217
law 12328
subst 12265 12215 12155 12327 12329
subst 12221 12222 12163 12263 12330
spec 8776 1 8777
spec 8775 12155 12332
subst 12161 12217 12163 12331 12333
subst 12161 12163 11964 12214 12334
* 233 11966
* 8772 11969
= 12337 8773
= 11969 1
* 233 233
* 8772 8772
= 12341 1
+ 233 12153
spec 10604 12153 11194
* 1 233
+ 10750 12345
* 51 8772
* 5 8772
+ 12347 12348
= 12349 1
+ 233 12345
+ 8772 12348
= 12352 10603
= 12348 1
+ 52 11949
+ 8608 509
+ 1 509
= 12356 12357
refl 12355
law 12359
subst 12358 52 1 8669 12360
spec 8676 1 8677
subst 12354 12355 12153 12361 12362
refl 12351
law 12364
subst 12353 12345 12153 12363 12365
+ 1 12348
= 12349 12367
= 12347 1
+ 10730 245
= 12370 1
+ 51 55
+ 51 245
= 12373 233
refl 12372
law 12375
subst 12374 55 1 9158 12376
+ 1 245
= 12370 12378
refl 10751
law 12380
subst 12379 10730 51 10745 12381
subst 12371 12372 233 12377 12382
spec 10752 1 10753
subst 12369 10751 233 12383 12384
refl 12346
law 12386
subst 12368 10750 233 12385 12387
subst 12350 12351 12343 12366 12388
spec 8775 233 12332
subst 12342 12346 12343 12389 12390
subst 12342 12343 12155 12344 12391
* 233 193
* 8772 6
= 12394 8773
refl 12393
law 12396
subst 12395 193 233 11217 12397
* 1 6
= 11969 12399
refl 11966
law 12401
subst 12400 193 233 11217 12402
subst 12339 12393 12340 12398 12403
subst 12339 12340 12155 12392 12404
refl 12336
law 12406
subst 12338 11966 12155 12405 12407
* 1 11969
= 11970 12409
refl 11967
law 12411
subst 12410 193 233 11217 12412
subst 12152 12336 12156 12408 12413
subst 12152 12156 11964 12335 12414
refl 11968
law 12416
subst 12151 11967 11964 12415 12417
subst 11973 12133 11974 12150 12418
subst 11973 11974 11965 12132 12419
subst 11972 11968 11965 12420 12417
+ 51 233
+ 51 12153
* 12422 12423
+ 51 8772
+ 51 12157
* 12425 12426
= 12427 1
+ 1 12162
+ 51 12429
+ 12423 12430
+ 5 12164
+ 51 12432
+ 12426 12433
= 12434 1
+ 12153 12430
+ 51 12436
+ 12157 12433
+ 51 12438
= 12439 233
= 12438 1
+ 11949 12430
+ 1 12442
+ 509 12433
+ 5 12444
= 12445 8
= 12444 1
+ 11949 12429
+ 51 12448
+ 509 12432
+ 51 12450
= 12451 233
= 12450 1
spec 12186 12162 12187
subst 12453 12180 11962 12191 12454
refl 12449
law 12456
subst 12452 12448 11962 12455 12457
spec 12022 12429 12029
subst 12447 12449 11990 12458 12459
refl 12443
law 12461
subst 12446 12442 11990 12460 12462
spec 12193 12430 12194
subst 12441 12443 11991 12463 12464
subst 12441 11991 11964 11992 12465
refl 12437
law 12467
subst 12440 12436 11964 12466 12468
+ 12426 1
+ 51 12192
= 12470 12471
spec 10605 12153 10606
spec 12472 12430 12473
subst 12435 12437 11965 12469 12474
* 51 12423
* 233 12423
+ 12476 12477
* 51 12426
* 8772 12426
+ 12479 12480
= 12481 1
+ 12423 12477
+ 12426 12480
= 12484 12470
= 12480 1
+ 1 11958
+ 12423 12487
+ 5 11975
+ 12426 12489
= 12490 1
+ 12153 12487
+ 51 12492
+ 12157 12489
+ 51 12494
= 12495 233
= 12494 1
+ 11949 12487
+ 1 12498
+ 509 12489
+ 5 12500
= 12501 8
spec 12186 11958 12187
refl 12499
law 12504
subst 12502 12498 12162 12503 12505
spec 12193 12487 12194
subst 12497 12499 12429 12506 12507
refl 12493
law 12509
subst 12496 12492 12429 12508 12510
spec 12472 12487 12473
subst 12491 12493 12430 12511 12512
* 1 12423
+ 12476 12514
* 5 12426
+ 12479 12516
= 12517 1
+ 12423 12514
+ 12426 12516
= 12520 12470
= 12516 1
+ 52 12235
+ 8608 12237
= 12524 1
+ 1 12235
+ 5 12237
= 12527 8
refl 12526
law 12529
subst 12528 12235 11958 12244 12530
+ 1 12237
= 12524 12532
refl 12523
law 12534
subst 12533 52 1 8669 12535
subst 12525 12526 12487 12531 12536
spec 8676 12153 8677
subst 12522 12523 12487 12537 12538
refl 12519
law 12540
subst 12521 12514 12487 12539 12541
+ 1 12516
= 12517 12543
= 12479 1
+ 10730 12276
+ 10730 12278
= 12547 1
+ 51 12276
+ 51 12278
= 12550 233
refl 12549
law 12552
subst 12551 12276 12153 12305 12553
= 12547 12309
refl 12546
law 12556
subst 12555 10730 51 10745 12557
subst 12548 12549 12423 12554 12558
spec 10752 12153 10753
subst 12545 12546 12423 12559 12560
refl 12515
law 12562
subst 12544 12476 12423 12561 12563
subst 12518 12519 12488 12542 12564
spec 8775 12423 12332
subst 12486 12515 12488 12565 12566
subst 12486 12488 12430 12513 12567
refl 12483
law 12569
subst 12485 12477 12430 12568 12570
+ 1 12480
= 12481 12572
refl 12478
law 12574
subst 12573 12476 12423 12561 12575
subst 12482 12483 12431 12571 12576
* 12425 1
+ 55 8773
= 12578 12579
spec 8776 233 8777
spec 12580 12423 12581
subst 12428 12478 12431 12577 12582
subst 12428 12431 11965 12475 12583
* 193 1
s 12585
* 12422 12586
* 12425 11955
= 12588 12578
= 11955 1
+ 12153 51
+ 12157 51
= 12592 1
+ 51 11949
+ 1 12594
spec 10063 11949 10065
+ 11949 51
+ 1 12597
+ 509 51
+ 5 12599
= 12600 8
= 12020 12357
spec 15 11949 1377
spec 12602 51 12603
refl 12598
law 12605
subst 12601 12597 12594 12604 12606
spec 12193 51 12194
subst 12593 12598 12595 12607 12608
subst 12593 12595 12423 12596 12609
s 12153
= 1 12592
+ 12153 0
s 12613
+ 12157 0
s 12615
= 12616 193
add0 12153
law 12618
refl 12614
law 12620
subst 12617 12613 12153 12619 12621
addS 12153 0
law 12623
subst 12593 12614 12611 12622 12624
refl 12591
law 12626
subst 12612 12591 12611 12625 12627
= 11955 193
= 11954 1
* 233 1
* 8772 5
= 12632 1
+ 55 11949
+ 245 509
= 12635 12357
refl 12634
law 12637
subst 12636 55 1 9158 12638
spec 8775 1 12332
subst 12633 12634 12153 12639 12640
= 11954 64
refl 12585
law 12643
subst 12642 193 233 11217 12644
subst 12630 12631 12153 12641 12645
refl 12586
law 12647
subst 12629 12585 12153 12646 12648
subst 12590 12611 12591 12628 12649
subst 12590 12591 12423 12610 12650
refl 12587
law 12652
subst 12589 12586 12423 12651 12653
* 1 11955
= 11956 12655
s 193
= 5475 1
+ 233 51
+ 8772 51
= 12660 1
+ 51 11198
+ 51 11169
= 12663 233
refl 12662
law 12665
subst 12664 11198 233 11200 12666
spec 10604 51 11194
subst 12661 12662 12422 12667 12668
s 233
= 1 12660
+ 233 0
s 12672
+ 8772 0
s 12674
= 12675 193
add0 233
law 12677
refl 12673
law 12679
subst 12676 12672 233 12678 12680
addS 233 0
law 12682
subst 12661 12673 12670 12681 12683
refl 12659
law 12685
subst 12671 12659 12670 12684 12686
= 5475 193
refl 12657
law 12689
subst 12688 193 233 11217 12690
subst 12658 12670 12659 12687 12691
subst 12658 12659 12422 12669 12692
* 12657 12586
refl 12694
law 12695
subst 12656 12657 12422 12693 12696
subst 11957 12587 12424 12654 12697
subst 11957 12424 11965 12584 12698
subst 11957 11965 11968 12421 12699
subst 11952 193 5 11953 12700
mp 11945 11946 12701
intro 12702
mp 11942 1377 12703
intro 12704
gen 12705
mp 196 11935 12706
intro 12707
dne 12708
intro 12709
gen 12710
mp 517 11933 12711
intro 12712
spec 198 1 1377
mp 369 2519 1377
mp 2515 12715 2529
intro 12716
mp 192 12714 12717
intro 12718
gen 12719
mp 508 12713 12720
intro 12721
imp 495 89
all 12723
= 7198 17
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 775 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
* 193 5
spec 485 12735 1377
spec 12734 17 12736
imp 783 89
all 12738
imp 12739 89
spec 12738 1 1377
imp 7205 783
* 546 1
+ 12743 5
= 12744 260
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 4957 12749
imp 12750 89
imp 12751 4966
all 12752
= 488 683
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 270 12758
imp 12759 89
= 683 272
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 270 12765
imp 12766 89
imp 12760 12767
all 12768
all 12769
spec 499 112 1377
spec 12770 17 12771
spec 12753 5 12772
spec 12742 1 12773
mp 495 12774 1377
mp 279 12741 12775
intro 12776
mp 12740 1377 12777
intro 12778
gen 12779
mp 12724 12737 12780
intro 12781
dne 12782
gen 12783
gen 12784
gen 12785
mp 506 12722 12786
intro 12787
mp 494 1377 7344
intro 12789
dne 12790
mp 270 1377 12791
mp 492 1377 1377
intro 12793
intro 12794
mp 494 1377 12795
intro 12796
dne 12797
spec 629 1 1377
= 389 1
= 1 7357
subst 12801 488 127 1377 7368
subst 12800 488 272 7369 12802
mp 273 12799 12803
intro 12804
mp 631 1377 12805
intro 12806
gen 12807
mp 491 12798 12808
intro 12809
dne 12810
mp 276 12792 12811
intro 12812
intro 12813
gen 12814
gen 12815
gen 12816
gen 12817
mp 500 12788 12818
intro 12819
= 474 168
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
imp 472 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 484 12830
all 12831
= 7 168
imp 12833 89
all 12834
imp 12835 89
+ 11936 5
= 12837 0
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12836 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
ind 484
+ 58 0
= 12849 0
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 425 12854
imp 12855 89
spec 12845 0 1377
mp 425 1377 11135
* 193 0
+ 12859 0
= 12860 0
spec 12851 0 1377
* 6 0
+ 12863 0
= 12864 1
mul0 193
law 12866
add0 12859
law 12868
subst 12865 12859 0 12867 12869
mp 12861 12862 12870
intro 12871
mp 12853 12858 12872
intro 12873
mp 12856 12857 12874
intro 12875
mp 12847 12848 12876
+ 730 5
= 12878 304
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 10227 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
mp 478 1377 1377
intro 12889
intro 12890
mp 480 1377 12891
intro 12892
dne 12893
+ 7406 5
= 12895 306
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 10314 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
= 6 304
imp 12906 89
= 5172 306
imp 12908 89
all 12909
imp 12910 89
+ 730 168
= 12912 304
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12911 12917
imp 12918 89
spec 12903 6 1377
imp 11168 89
= 5177 5
imp 12922 89
all 12923
imp 12924 89
imp 12921 12925
imp 4407 12926
spec 210 6 1377
spec 12927 304 12928
mp 6535 12929 1377
mp 12907 12930 1377
mp 12911 1377 12931
+ 473 6
= 12933 168
spec 12914 1 1377
+ 307 168
= 12936 1
s 474
s 7390
= 12939 193
refl 12938
law 12941
subst 12940 474 17 1377 12942
addS 473 5
law 12944
subst 12937 12938 168 12943 12945
mp 12934 12935 12946
intro 12947
mp 12916 12932 12948
intro 12949
mp 12919 12920 12950
intro 12951
mp 12905 1377 12952
intro 12953
+ 730 0
= 12955 304
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 8131 12960
imp 12961 89
spec 12903 0 1377
spec 425 112 1377
mp 8131 1377 12964
* 304 193
+ 12966 0
= 12967 168
spec 12957 193 1377
+ 7829 0
= 12970 1
+ 473 304
= 7674 1
+ 64 1
+ 64 168
= 12974 12975
= 1 306
= 1 168
refl 6
law 12979
subst 12978 6 304 1377 12980
refl 304
law 12982
subst 12977 304 6 12981 12983
+ 58 6
refl 12985
law 12986
subst 12976 6 304 12984 12987
subst 12973 12933 168 12946 12988
mulS 304 1
law 12990
add0 12966
law 12992
subst 12971 12966 12972 12991 12993
subst 12971 12972 168 12989 12994
mp 12968 12969 12995
intro 12996
mp 12959 12965 12997
intro 12998
mp 12962 12963 12999
intro 13000
mp 12905 1377 13001
intro 13002
mp 12907 12954 13003
intro 13004
dne 13005
mp 12905 1377 13006
intro 13007
gen 13008
mp 477 12894 13009
intro 13010
dne 13011
intro 13012
mp 480 1377 7564
intro 13014
dne 13015
mp 472 13013 13016
mp 12888 1377 13017
intro 13018
gen 13019
mp 483 1377 13020
intro 13021
dne 13022
intro 13023
gen 13024
mp 12832 12877 13025
gen 13026
mp 486 12820 13027
intro 13028
= 8 304
imp 13030 89
all 13031
imp 13032 89
imp 13033 454
imp 369 13034
all 13035
imp 13036 458
imp 13037 89
imp 13038 89
imp 369 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 466 13044
all 13045
= 8 0
imp 13047 89
all 13048
imp 13049 89
imp 13050 454
imp 369 13051
all 13052
imp 13053 200
imp 13054 89
imp 13055 89
imp 369 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
ind 466
= 59 168
imp 13063 89
all 13064
imp 13065 89
imp 13050 13066
imp 369 13067
all 13068
imp 102 89
imp 13069 13070
imp 13071 89
imp 13072 89
imp 425 13073
imp 13074 89
spec 13059 193 1377
= 233 0
imp 13077 89
all 13078
imp 13079 89
spec 181 0 1377
spec 1825 0 1828
mp 369 13082 1377
mp 13050 13083 1377
mp 13080 13081 13084
intro 13085
dne 13086
intro 13087
intro 13088
gen 13089
mp 13069 1377 13090
mp 102 13091 7180
intro 13092
mp 13072 12858 13093
intro 13094
mp 13075 13076 13095
intro 13096
mp 13061 13062 13097
= 8 306
imp 13099 89
all 13100
imp 13101 89
imp 13102 454
imp 369 13103
all 13104
imp 794 89
imp 13105 13106
imp 13107 89
imp 13108 89
imp 369 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
* 5 168
= 233 13115
imp 13116 89
all 13117
imp 13118 89
* 17 304
= 59 13120
imp 13121 89
all 13122
imp 13123 89
imp 13033 13124
imp 369 13125
all 13126
= 113 13115
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13127 13132
imp 13133 89
imp 13134 89
imp 13119 13135
imp 13136 89
spec 13112 12399 1377
= 233 168
imp 13139 89
all 13140
imp 13141 89
spec 432 6 2667
mp 369 13143 1377
spec 425 5 1377
mp 13142 13144 13145
mp 13119 1377 13146
imp 12978 89
= 70 112
imp 13149 89
all 13150
imp 13151 89
= 70 148
imp 13153 89
all 13154
imp 13155 89
imp 13152 13156
spec 446 1 1377
spec 445 5 13158
spec 13157 168 13159
imp 533 581
imp 369 13161
spec 13162 1 1377
mp 369 13163 1377
spec 448 17 10438
spec 209 168 10436
mp 13033 13166 1377
mp 13148 13167 1377
mp 472 13165 13168
mp 337 13164 13169
mp 454 13160 13170
mp 13124 1377 13171
intro 13172
= 64 13115
spec 13122 5 1377
= 4823 13120
subst 2526 1 168 1377 2528
* 1 304
= 473 13178
spec 66 168 1377
spec 13179 5 13180
subst 13176 168 1 13177 13181
mp 13174 13175 13182
intro 13183
mp 13124 1377 13184
intro 13185
mp 13148 13173 13186
intro 13187
dne 13188
intro 13189
intro 13190
gen 13191
mp 13127 1377 13192
= 8 13115
imp 13194 89
all 13195
imp 13196 89
spec 6324 1 6325
spec 8072 12399 13198
mp 121 13199 1377
spec 375 1 1377
spec 374 6 13201
mp 13142 13202 13145
mp 13197 13200 13203
mp 13131 13193 13204
intro 13205
mp 13134 13147 13206
intro 13207
mp 13137 13138 13208
intro 13209
intro 13210
mp 121 1377 1377
intro 13212
intro 13213
mp 459 1377 13214
intro 13215
dne 13216
mp 121 13211 13217
intro 13218
mp 457 1377 1377
intro 13220
intro 13221
mp 459 1377 13222
intro 13223
dne 13224
mp 457 13219 13225
intro 13226
mp 460 1377 1377
intro 13228
intro 13229
mp 462 1377 13230
intro 13231
dne 13232
mp 460 13227 13233
intro 13234
mp 462 1377 6492
intro 13236
dne 13237
mp 369 13235 13238
intro 13239
mp 463 13240 1377
mp 13114 1377 13241
intro 13242
gen 13243
mp 465 1377 13244
intro 13245
dne 13246
intro 13247
gen 13248
mp 13046 13098 13249
gen 13250
mp 468 13029 13251
intro 13252
+ 3578 1
= 13254 11169
imp 13255 89
all 13256
imp 13257 89
= 3633 18
imp 13259 89
all 13260
imp 13261 89
imp 13262 8070
all 13263
spec 166 5 1377
spec 13264 1 13265
spec 164 51 13266
= 169 11169
imp 13268 89
all 13269
imp 13270 89
= 13254 168
imp 13272 89
all 13273
imp 13274 89
+ 3583 1
= 13276 304
imp 13277 89
all 13278
imp 13279 89
= 13276 5
imp 13281 89
all 13282
imp 13283 89
imp 4407 13284
imp 13280 13285
+ 3620 1
= 13287 17
imp 13288 89
all 13289
imp 13290 89
= 13287 5
imp 13292 89
all 13293
imp 13294 89
imp 108 13295
imp 13291 13296
all 13297
spec 125 11169 1377
spec 13298 6 13299
spec 13286 11198 13300
= 11169 6
imp 11172 13284
spec 110 11169 1377
spec 13303 6 13304
subst 12978 6 8772 11187 12980
subst 11172 8772 6 13306 11170
mp 13302 13305 13307
mp 13275 13301 13308
= 7 11169
imp 13310 89
all 13311
imp 13312 89
= 305 168
imp 13314 89
all 13315
imp 13316 89
imp 186 4407
imp 13317 13318
spec 4416 193 4417
spec 13319 11198 13320
mp 173 13321 1377
= 193 11198
imp 11197 186
spec 110 193 1377
spec 13324 11198 13325
subst 11201 11198 233 11200 11215
subst 11197 233 11198 13327 11217
mp 13323 13326 13328
mp 13313 13322 13329
mp 13271 13309 13330
mp 13258 13267 13331
intro 13332
gen 13333
gen 13334
mp 450 13253 13335
intro 13336
= 2703 518
imp 13338 89
all 13339
imp 13340 89
* 112 64
= 13342 69
spec 13339 64 1377
* 127 9251
= 13345 1
* 435 5
* 2778 17
= 13348 4823
refl 13347
law 13350
subst 13349 435 17 1377 13351
= 1 13348
spec 3494 5 3501
subst 13353 13347 13342 13354 13351
subst 13346 13347 69 13352 13355
mp 13343 13344 13356
intro 13357
mp 13341 1377 13358
intro 13359
gen 13360
mp 438 1377 13361
intro 13362
dne 13363
intro 13364
gen 13365
gen 13366
gen 13367
mp 447 13337 13368
intro 13369
+ 10730 1
= 13371 69
imp 13372 89
all 13373
imp 13374 89
= 233 10730
imp 13376 89
all 13377
imp 13378 89
= 13371 5
imp 13380 89
all 13381
imp 13382 89
imp 13383 369
imp 13379 13384
spec 1826 10730 1827
spec 13385 59 13386
= 51 10730
= 51 1
imp 13389 369
spec 110 51 1377
spec 13390 10730 13391
= 1 10730
refl 10730
law 13394
subst 13393 10730 51 10745 13395
mp 13388 13392 13396
mp 13379 13387 13397
= 13371 148
imp 13399 89
all 13400
imp 13401 89
imp 369 13402
imp 658 13403
= 8142 2778
imp 13405 89
all 13406
imp 13407 89
imp 108 13408
imp 529 13409
all 13410
spec 8157 5 8158
spec 13411 51 13412
spec 13404 1 13413
mp 237 13414 1377
mp 369 13415 1377
mp 13375 13398 13416
intro 13417
intro 13418
gen 13419
gen 13420
mp 434 13370 13421
intro 13422
imp 97 425
spec 175 0 1377
spec 13424 1 13425
mp 97 13426 10209
gen 13427
mp 426 13423 13428
intro 13429
= 51 252
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 250 13435
imp 13436 89
= 51 272
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 270 13442
imp 13443 89
s 338
+ 13445 1
= 13446 286
imp 13447 89
all 13448
imp 13449 89
+ 291 338
= 51 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13450 13456
imp 13457 89
imp 13444 13458
imp 388 13459
all 13460
all 13461
imp 13437 89
imp 13462 13463
imp 13464 89
imp 13465 89
imp 13437 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
spec 418 51 1377
s 10730
= 228 13473
imp 13474 89
all 13475
imp 13476 89
* 1 13473
+ 13478 51
= 51 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13477 13484
imp 13485 89
* 168 51
s 13487
= 7 13488
imp 13489 89
all 13490
imp 13491 89
* 1 13488
+ 13493 5
= 51 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
s 9227
+ 13502 1
* 284 51
s 13504
= 13503 13505
imp 13506 89
all 13507
imp 13508 89
* 1 13505
+ 13510 9227
= 51 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13509 13516
imp 13517 89
imp 13501 13518
imp 388 13519
all 13520
all 13521
imp 13486 89
imp 13522 13523
imp 13524 89
imp 13525 89
imp 13486 13526
imp 13527 89
spec 13469 51 1377
+ 227 0
= 13530 13473
spec 13475 0 1377
= 13530 1
+ 51 51
= 1 13473
= 13473 1
= 1 13534
= 13534 1
+ 51 0
s 13539
= 13540 193
add0 51
law 13542
refl 13540
law 13544
subst 13541 13539 51 13543 13545
addS 51 0
law 13547
subst 13538 13540 227 13546 13548
refl 13534
law 13550
subst 13537 13534 227 13549 13551
= 13473 193
refl 13473
law 13554
subst 13553 10730 51 10745 13555
subst 13536 227 13534 13552 13556
subst 13535 13473 13534 13557 13555
+ 13534 0
add0 13534
law 13560
= 13530 11203
refl 13530
law 13563
subst 13562 227 13534 13552 13564
subst 13533 13559 13534 13561 13565
subst 13533 13534 13473 13558 13566
mp 13531 13532 13567
intro 13568
mp 13477 1377 13569
* 0 13473
+ 13571 51
= 51 13572
spec 13481 0 1377
= 1 13572
= 13572 1
+ 0 51
spec 3 51 1377
= 13572 11198
= 13571 1
* 0 13534
spec 49 13534 1377
= 13571 48
refl 13571
law 13584
subst 13583 13473 13534 13557 13585
subst 13580 13581 0 13582 13586
refl 13572
law 13588
subst 13579 13571 0 13587 13589
subst 13576 13577 51 13578 13590
subst 13575 13572 51 13591 13589
mp 13573 13574 13592
intro 13593
mp 13483 13570 13594
intro 13595
mp 13486 1377 13596
mp 13522 1377 6591
mp 13486 13598 13596
intro 13599
mp 13525 13597 13600
intro 13601
mp 13528 13529 13602
intro 13603
mp 13471 13472 13604
intro 13605
gen 13606
mp 421 13430 13607
intro 13608
+ 148 1
= 13610 17
imp 13611 89
all 13612
imp 13613 89
= 113 148
imp 13615 89
all 13616
imp 13617 89
= 128 146
imp 13619 89
all 13620
imp 13621 89
= 147 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 794
imp 13622 13627
spec 6324 70 6325
spec 13628 5 13629
= 128 2778
imp 13631 89
all 13632
imp 13633 89
imp 369 13634
spec 375 17 1377
spec 13635 1 13636
imp 2516 369
imp 97 13638
spec 210 0 1377
spec 13639 1 13640
mp 97 13641 10209
refl 0
law 13643
subst 191 0 1 1377 13644
mp 191 1377 13645
intro 13646
mp 2516 13642 13647
mp 369 13637 13648
mp 13618 13630 13649
= 148 1
imp 13651 13626
spec 110 70 1377
spec 13652 5 13653
mp 377 13654 1377
mp 13614 13650 13655
intro 13656
* 17 0
mul0 17
law 13659
= 148 435
refl 70
law 13662
subst 13661 1 0 1377 13663
subst 13651 13658 0 13660 13664
= 1 148
subst 13666 70 5 1377 13663
subst 3902 70 0 13665 13667
mp 243 1377 13668
intro 13669
mp 192 13657 13670
mp 117 1377 13671
intro 13672
gen 13673
mp 379 1377 13674
intro 13675
dne 13676
intro 13677
intro 13678
gen 13679
gen 13680
mp 384 13609 13681
intro 13682
+ 8611 1
= 13684 69
imp 13685 89
all 13686
imp 13687 89
= 25 8611
imp 13689 89
all 13690
imp 13691 89
= 113 9432
imp 13693 89
all 13694
imp 13695 89
+ 9432 1
= 13697 5
imp 13698 89
all 13699
imp 13700 89
imp 13701 121
imp 13696 13702
spec 8073 8608 8074
spec 13703 59 13704
= 5 8608
imp 3902 121
spec 110 5 1377
spec 13707 8608 13708
= 1 8611
refl 8608
law 13711
subst 13710 8608 5 3292 13712
mp 13706 13709 13713
mp 13692 13705 13714
= 13697 148
imp 13716 89
all 13717
imp 13718 89
imp 369 13719
imp 10249 13720
= 147 2778
imp 13722 89
all 13723
imp 13724 89
imp 108 13725
imp 8123 13726
all 13727
= 1277 112
imp 13729 89
all 13730
imp 13731 89
* 389 17
+ 13733 1
= 13734 148
imp 13735 89
all 13736
imp 13737 89
imp 108 13738
imp 13732 13739
all 13740
all 13741
spec 157 5 1377
spec 13742 5 13743
spec 13728 51 13744
spec 13721 1 13745
mp 6527 13746 6529
mp 369 13747 1377
mp 13688 13715 13748
intro 13749
gen 13750
gen 13751
mp 376 13683 13752
intro 13753
mp 356 1377 1377
intro 13755
intro 13756
mp 358 1377 13757
intro 13758
dne 13759
mp 353 1377 1377
intro 13761
intro 13762
mp 355 13760 13763
intro 13764
dne 13765
mp 232 13766 1377
mp 237 13767 1377
intro 13768
intro 13769
intro 13770
gen 13771
gen 13772
gen 13773
mp 365 13754 13774
intro 13775
mp 186 1377 7910
intro 13777
dne 13778
intro 13779
gen 13780
gen 13781
mp 226 13776 13782
intro 13783
imp 2526 89
spec 209 5 10436
imp 458 337
spec 206 5 1377
spec 13787 1 13788
mp 200 13789 1377
mp 204 13786 13790
spec 13707 1 13708
subst 2526 1 5 1377 2528
mp 104 13792 13793
mp 108 1377 13794
intro 13795
mp 13785 13791 13796
intro 13797
gen 13798
gen 13799
mp 222 13784 13800
intro 13801
spec 4416 1 4417
spec 10203 5 13803
spec 5456 1 5457
mp 108 13805 1377
mp 187 13806 1377
mp 186 13804 13807
mp 204 13808 1377
mp 6572 6573 13809
intro 13810
dne 13811
intro 13812
intro 13813
gen 13814
gen 13815
mp 215 13802 13816
intro 13817
mp 192 12714 1377
spec 1500 1 1377
+ 306 5
= 13821 1
= 1 133
refl 135
law 13824
subst 13823 135 17 1377 13825
subst 4086 17 135 13826 4094
= 13821 128
+ 51 3579
+ 112 193
+ 127 6
= 1 13831
= 13831 1
+ 127 8772
= 13834 1
+ 51 3632
= 13836 233
spec 9002 1 9003
refl 3611
law 13839
subst 13837 113 3579 13838 13840
+ 127 233
+ 51 128
= 13842 13843
spec 9014 51 9015
spec 13844 1 13845
subst 13835 3611 13829 13841 13846
= 13831 128
refl 13830
law 13849
subst 13848 193 233 11217 13850
subst 13833 3610 13829 13847 13851
subst 13832 13830 13829 13852 13850
+ 3552 1
+ 3608 5
= 13855 1
+ 3608 1
= 13857 13843
spec 10605 112 10606
spec 13858 1 13859
subst 13856 3611 13829 13841 13860
= 13821 13
refl 305
law 13863
subst 13862 304 3552 9606 13864
subst 13822 13854 13829 13861 13865
subst 13822 13829 13830 13853 13866
subst 13828 193 5 11953 13867
subst 13822 135 17 13827 13868
mp 1356 13820 13869
intro 13870
mp 1502 1377 13871
intro 13872
gen 13873
mp 196 13819 13874
intro 13875
dne 13876
mp 1359 1377 13877
intro 13878
= 112 113
subst 13880 0 1 2529 3331
subst 4699 25 5 1377 13881
mp 37 1377 13882
intro 13883
dne 13884
mp 1359 1377 13885
intro 13886
mp 192 13879 13887
intro 13888
dne 13889
mp 1359 1377 13890
intro 13891
gen 13892
mp 107 1377 13893
intro 13894
dne 13895
intro 13896
intro 13897
gen 13898
gen 13899
mp 211 13818 13900
intro 13901
= 8 168
imp 13903 89
all 13904
imp 13905 89
imp 223 13906
all 13907
imp 206 13908
all 13909
imp 97 89
imp 13911 13050
all 13912
ind 206
mp 97 1377 10209
intro 13915
dne 13916
intro 13917
gen 13918
mp 13913 13914 13919
= 25 304
imp 13921 89
all 13922
imp 13923 89
spec 175 1 1377
spec 174 17 13925
imp 13106 533
spec 13927 1 1377
= 722 6
imp 13929 89
all 13930
imp 13931 89
imp 794 13932
spec 175 17 1377
spec 13933 1 13934
mp 121 13935 1377
subst 1363 193 5 11953 13936
mp 1359 1377 13937
intro 13938
mp 458 13928 13939
mp 337 13926 13940
subst 13102 193 5 11953 13941
mp 13924 1377 13942
intro 13943
gen 13944
mp 196 13819 13945
intro 13946
dne 13947
mp 13906 1377 13948
intro 13949
spec 97 6 1377
subst 13033 0 1 2529 13951
mp 13906 1377 13952
intro 13953
mp 192 13950 13954
intro 13955
dne 13956
intro 13957
gen 13958
intro 13959
gen 13960
mp 13910 13920 13961
mp 207 13902 13962
intro 13963
= 193 0
imp 13965 89
= 6 193
imp 13967 89
all 13968
imp 13969 89
imp 13966 13970
imp 198 13971
all 13972
= 0 0
imp 13974 89
= 0 193
imp 13976 89
all 13977
imp 13978 89
imp 13975 13979
ind 198
mp 13974 1377 13644
intro 13982
dne 13983
intro 13984
mp 13980 13981 13985
= 193 193
spec 13968 1 1377
refl 193
law 13989
mp 13987 13988 13990
intro 13991
intro 13992
intro 13993
gen 13994
mp 13973 13986 13995
mp 199 13964 13996
intro 13997
mp 186 13804 1377
spec 110 1 1377
spec 109 5 14000
subst 2657 5 1 1377 2665
mp 2526 14001 14002
mp 204 13999 14003
mp 6572 6573 14004
intro 14005
intro 14006
gen 14007
gen 14008
mp 190 13998 14009
intro 14010
nz 1
law 14012
+ 5 193
= 14014 11173
+ 1 6
= 14016 11203
= 6 0
imp 14017 14018
+ 1 168
= 14020 13
= 168 5
imp 14021 14022
all 14023
spec 46 193 1377
spec 14024 0 14025
spec 14019 5 14026
+ 17 6
= 14028 1
= 1 3324
refl 11173
law 14031
subst 14030 11173 5 11177 14032
subst 11153 5 11173 14033 1377
+ 17 8772
= 14035 1
+ 17 233
= 14037 11162
spec 8856 51 8857
spec 14038 1 14039
subst 14036 10062 11150 11160 14040
= 14028 25
refl 14014
law 14043
subst 14042 193 233 11217 14044
subst 14029 10061 11150 14041 14045
subst 14029 11150 7 11192 14046
subst 14029 7 11173 14034 14047
mp 14015 14027 14048
mp 13965 14013 14049
mp 89 1377 14050
intro 14051
gen 14052
mp 179 1377 14053
intro 14054
dne 14055
intro 14056
gen 14057
mp 182 14011 14058
intro 14059
spec 13315 1 1377
+ 304 5
= 14062 193
= 1 135
refl 25
law 14065
subst 14064 25 5 1377 14066
subst 2657 5 25 14067 2665
= 14062 1
+ 51 42
s 25
s 135
= 1 14072
= 14072 1
+ 42 51
+ 5 112
+ 14076 51
= 14077 1
+ 1 3550
spec 10063 17 10065
+ 1 3578
+ 5 3583
= 14082 8
refl 14081
law 14084
subst 14083 3578 3550 3582 14085
+ 14076 1
= 14087 8854
spec 22 17 8557
spec 14088 51 14089
subst 14078 14081 14079 14086 14090
subst 14078 14079 14070 14080 14091
s 42
= 1 14077
+ 42 0
s 14095
+ 14076 0
s 14097
= 14098 193
add0 42
law 14100
refl 14096
law 14102
subst 14099 14095 42 14101 14103
addS 42 0
law 14105
subst 14078 14096 14093 14104 14106
refl 14075
law 14108
subst 14094 14075 14093 14107 14109
= 14072 193
spec 3580 1 3581
refl 14071
law 14113
subst 14111 25 42 14112 14114
subst 14074 14093 14075 14110 14115
subst 14074 14075 14070 14092 14116
subst 14073 14071 14070 14117 14114
+ 3552 5
= 14119 1
+ 51 135
= 14121 233
refl 11162
law 14123
subst 14122 25 42 14112 14124
= 13854 3611
spec 10605 17 10606
spec 14126 1 14127
subst 14120 11162 14070 14125 14128
= 14062 13
refl 169
law 14131
subst 14130 168 3550 3598 14132
subst 14069 11161 14070 14129 14133
subst 14069 14070 14071 14118 14134
subst 14063 25 5 14068 14135
mp 170 14061 14136
intro 14137
mp 13317 1377 14138
intro 14139
gen 14140
mp 107 1377 14141
intro 14142
dne 14143
intro 14144
gen 14145
gen 14146
mp 176 14060 14147
intro 14148
spec 130 1 1377
+ 113 5
= 14151 18
= 3633 113
= 3632 112
imp 14153 14154
= 6011 8
= 6010 5
imp 14156 14157
all 14158
spec 40 113 1377
spec 14159 17 14160
spec 14155 5 14161
+ 3632 17
= 14163 1
+ 1 14076
+ 133 5
= 1 14166
= 14166 1
+ 3545 5
= 14169 1
+ 5 3579
spec 32 112 8872
+ 17 3632
= 14173 25
refl 8854
law 14175
subst 14174 113 3579 13838 14176
+ 3545 1
+ 17 128
= 14178 14179
spec 8515 112 8516
spec 14180 1 14181
subst 14170 8854 14171 14177 14182
subst 14170 14171 14165 14172 14183
= 14166 13
spec 9002 5 9003
refl 159
law 14187
subst 14185 135 14076 14186 14188
subst 14168 14087 14165 14184 14189
subst 14167 159 14165 14190 14188
+ 3579 5
+ 5 127
+ 14193 17
= 14194 1
+ 1 135
+ 5 133
= 14197 8
refl 14196
law 14199
subst 14198 135 14076 14186 14200
+ 14193 1
= 14202 3614
spec 22 112 8557
spec 14203 5 14204
subst 14195 14196 14165 14201 14205
= 14163 42
refl 14151
law 14208
subst 14207 113 3579 13838 14209
subst 14164 14192 14165 14206 14210
subst 14164 14165 159 14191 14211
subst 14164 159 18 1377 14212
mp 14152 14162 14213
mp 114 14150 14214
intro 14215
mp 132 1377 14216
intro 14217
gen 14218
mp 162 1377 14219
intro 14220
dne 14221
intro 14222
gen 14223
gen 14224
gen 14225
mp 167 14149 14226
intro 14227
+ 1160 1
= 14229 146
imp 14230 89
all 14231
imp 14232 89
+ 3396 1
= 14234 1160
imp 14235 89
all 14236
imp 14237 89
+ 9227 2703
+ 1160 14239
= 14240 146
spec 14236 14239 1377
+ 4992 64
+ 3396 14243
= 14244 1080
= 1 8403
refl 640
law 14247
subst 14246 640 127 1377 14248
subst 7359 127 640 14249 7361
* 8403 5
+ 4992 14251
+ 3396 14252
* 8403 1
= 14253 14254
= 1 3632
refl 113
law 14257
subst 14256 113 17 1377 14258
subst 4086 17 113 14259 4094
= 14253 1
+ 9227 935
+ 1948 14262
+ 64 14263
* 640 113
* 8403 3632
= 1 14266
= 14266 1
+ 5 389
* 14269 3579
+ 17 260
* 14271 14193
= 14272 1
+ 64 9227
+ 1948 935
+ 14274 14275
+ 9251 4992
+ 975 4900
+ 14277 14278
= 14279 1
+ 9227 14275
+ 64 14281
+ 4992 14278
+ 9251 14283
= 14284 9269
+ 4992 1924
+ 975 10590
= 14286 14287
spec 11624 1948 11625
spec 14288 935 14289
refl 14282
law 14291
subst 14285 14281 14263 14290 14292
+ 14277 1
+ 9251 10590
= 14294 14295
spec 9379 9227 9380
spec 14296 14275 14297
subst 14280 14282 14264 14293 14298
* 5 3579
* 389 3579
+ 14300 14301
* 17 14193
* 260 14193
+ 14303 14304
= 14305 1
+ 14274 14301
+ 14277 14304
= 14308 14294
= 14304 1
+ 2708 1160
+ 9079 3396
= 14312 1
+ 1948 1160
+ 975 3396
= 14315 1924
spec 9086 112 9087
refl 14314
law 14318
subst 14316 1160 935 14317 14319
+ 1 3396
= 14312 14321
refl 14311
law 14323
subst 14322 2708 1948 9088 14324
subst 14313 14314 14275 14320 14325
* 260 8
+ 9079 9085
= 14327 14328
* 683 8
* 683 5
+ 14331 11768
= 14330 14332
all 14333
spec 74 389 1377
spec 14334 1 14335
spec 14329 112 14336
subst 14310 14311 14275 14326 14337
refl 14307
law 14339
subst 14309 14301 14275 14338 14340
+ 1 14304
= 14305 14342
= 14303 1
+ 59 9227
+ 69 4992
= 14346 11461
refl 14345
law 14348
subst 14347 59 64 10650 14349
spec 8625 1 8626
spec 72 112 14351
subst 14344 14345 14274 14350 14352
refl 14302
law 14354
subst 14343 14300 14274 14353 14355
subst 14306 14307 14276 14341 14356
* 14271 1
+ 70 9085
= 14358 14359
* 135 1
+ 435 59
= 14361 14362
all 14363
spec 80 5 1377
spec 14364 389 14365
spec 14360 3579 14366
subst 14273 14302 14276 14357 14367
subst 14273 14276 14264 14299 14368
* 14269 113
* 14271 3632
= 14371 14358
refl 14370
law 14373
subst 14372 113 3579 13838 14374
* 1 3632
= 14266 14376
spec 8717 5 8718
refl 14265
law 14379
subst 14377 640 14269 14378 14380
subst 14268 14370 14270 14375 14381
subst 14268 14270 14264 14369 14382
subst 14267 14265 14264 14383 14380
+ 1948 9227
+ 64 14385
+ 935 14386
+ 975 4992
+ 9251 14388
+ 4900 14389
= 14390 1
+ 935 14385
+ 64 14392
+ 4900 14388
+ 9251 14394
= 14395 9269
= 14394 1
+ 935 9227
+ 1948 14398
+ 4900 4992
+ 975 14400
= 14401 1924
+ 4900 1
+ 1 4900
= 14403 14404
spec 15 935 1377
spec 14405 9227 14406
refl 14399
law 14408
subst 14402 14398 14262 14407 14409
+ 4900 1924
+ 975 14403
= 14411 14412
+ 4927 8
+ 4927 1
+ 5 14415
= 14414 14416
all 14417
spec 34 935 1377
spec 14418 1948 14419
spec 14413 9227 14420
subst 14397 14399 14263 14410 14421
refl 14393
law 14423
subst 14396 14392 14263 14422 14424
+ 4900 9269
+ 9251 14403
= 14426 14427
spec 14418 64 14419
spec 14428 14385 14429
subst 14391 14393 14264 14425 14430
* 640 1
+ 9227 14432
+ 935 14433
+ 4900 14252
= 14435 14403
= 14252 1
+ 64 1948
+ 9227 14438
+ 9251 975
+ 4992 14440
= 14441 1
+ 9227 1948
+ 64 14443
+ 4992 975
+ 9251 14445
= 14446 9269
spec 11462 1948 11463
refl 14444
law 14449
subst 14447 14443 14385 14448 14450
+ 4992 9269
= 14452 14295
spec 11624 64 11625
spec 14453 1948 14454
subst 14442 14444 14386 14451 14455
= 14252 10590
= 14251 1
* 14269 1
* 14271 5
= 14460 1
+ 59 2708
+ 69 9079
= 14463 1
+ 64 2708
+ 9251 9079
= 14466 9269
refl 14465
law 14468
subst 14467 2708 1948 9088 14469
= 14463 9092
refl 14462
law 14472
subst 14471 59 64 10650 14473
subst 14464 14465 14438 14470 14474
spec 14360 1 14366
subst 14461 14462 14438 14475 14476
= 14251 64
refl 14432
law 14479
subst 14478 640 14269 14378 14480
subst 14458 14459 14438 14477 14481
refl 14433
law 14483
subst 14457 14432 14438 14482 14484
subst 14437 14439 14386 14456 14485
refl 14434
law 14487
subst 14436 14433 14386 14486 14488
+ 1 14252
= 14253 14490
+ 1160 14433
refl 14492
law 14493
subst 14491 1160 935 14317 14494
subst 14261 14434 14387 14489 14495
subst 14261 14387 14264 14431 14496
subst 14261 14264 14265 14384 14497
subst 14255 113 17 14260 14498
subst 14245 640 127 14250 14499
mp 14241 14242 14500
intro 14501
mp 14238 1377 14502
intro 14503
gen 14504
mp 116 1377 14505
intro 14506
dne 14507
mp 14233 1377 14508
intro 14509
gen 14510
mp 131 1377 14511
intro 14512
dne 14513
intro 14514
intro 14515
gen 14516
gen 14517
gen 14518
gen 14519
mp 158 14228 14520
intro 14521
+ 3542 1
= 14523 133
imp 14524 89
all 14525
imp 14526 89
+ 1163 1
= 14528 3542
imp 14529 89
all 14530
imp 14531 89
+ 3542 8
= 14533 133
spec 14530 8 1377
+ 1163 18
= 14536 3579
+ 8403 1
= 14536 14538
= 14536 1
+ 5 3605
+ 1 14541
+ 640 113
+ 8403 3632
= 1 14544
= 14544 1
+ 14269 3579
+ 14271 14193
= 14548 1
+ 1 3605
+ 5 14550
spec 32 3605 8872
+ 389 3579
+ 5 14553
+ 260 14193
+ 17 14555
= 14556 25
= 14555 1
+ 1 3542
+ 5 1163
= 14560 8
spec 8717 112 8718
refl 14559
law 14563
subst 14561 3542 3605 14562 14564
+ 683 8
+ 5 1530
= 14566 14567
all 14568
spec 34 389 1377
spec 14569 1 14570
spec 3570 112 14571
subst 14558 14559 14550 14565 14572
refl 14554
law 14574
subst 14557 14553 14550 14573 14575
+ 14271 1
+ 17 1414
= 14577 14578
spec 8515 389 8516
spec 14579 3579 14580
subst 14549 14554 14551 14576 14581
subst 14549 14551 14542 14552 14582
+ 14269 113
+ 14271 3632
= 14585 14577
refl 14584
law 14587
subst 14586 113 3579 13838 14588
+ 1 3632
= 14544 14590
refl 14543
law 14592
subst 14591 640 14269 14378 14593
subst 14546 14584 14547 14589 14594
subst 14546 14547 14542 14583 14595
subst 14545 14543 14542 14596 14593
+ 3605 13
+ 127 260
+ 14599 8566
= 14600 1
+ 1 14269
+ 112 14602
+ 5 14271
+ 127 14604
= 14605 1
+ 112 14269
+ 1 14607
+ 127 14271
+ 5 14609
= 14610 8
+ 127 25
= 14612 14179
spec 9014 5 9015
spec 14613 389 14614
refl 14608
law 14616
subst 14611 14607 14541 14615 14617
spec 3615 14269 9022
subst 14606 14608 14542 14618 14619
+ 389 13
+ 112 14621
+ 260 8566
+ 127 14623
= 14624 128
= 14623 1
+ 1 640
+ 5 8403
= 14628 8
refl 14627
law 14630
subst 14629 640 14269 14378 14631
spec 3570 5 14571
subst 14626 14627 14602 14632 14633
refl 14622
law 14635
subst 14625 14621 14602 14634 14636
+ 14599 1
+ 127 1414
= 14638 14639
+ 640 1
= 14641 9011
all 14642
spec 23 112 1377
spec 14643 389 14644
spec 14640 13 14645
subst 14601 14622 14603 14637 14646
subst 14601 14603 14542 14620 14647
+ 3605 8
+ 14599 18
= 14650 14638
refl 14649
law 14652
subst 14651 8 13 8814 14653
+ 1 18
= 14536 14655
refl 14533
law 14657
subst 14656 3542 3605 14562 14658
subst 14540 14649 14598 14654 14659
subst 14540 14598 14542 14648 14660
subst 14540 14542 14543 14597 14661
subst 14539 113 17 14260 14662
subst 14537 640 127 14250 14663
mp 14534 14535 14664
intro 14665
mp 14532 1377 14666
intro 14667
gen 14668
mp 116 1377 14669
intro 14670
dne 14671
mp 14527 1377 14672
intro 14673
gen 14674
mp 131 1377 14675
intro 14676
dne 14677
intro 14678
intro 14679
gen 14680
gen 14681
gen 14682
gen 14683
mp 145 14522 14684
intro 14685
= 3613 17
spec 13730 8 1377
+ 389 18
= 14689 1
= 14689 13
= 1 6010
subst 14692 3632 112 1377 6144
refl 112
law 14694
subst 10392 112 3632 14693 14695
+ 1 14193
+ 6010 5
= 1 14698
= 14698 1
+ 6328 5
= 14701 1
+ 5 7392
spec 32 127 8872
+ 17 640
= 14705 25
spec 3559 1 3560
refl 3614
law 14708
subst 14706 128 7392 14707 14709
+ 6328 1
+ 17 1277
= 14711 14712
spec 8515 127 8516
spec 14713 1 14714
subst 14702 3614 14703 14710 14715
subst 14702 14703 14697 14704 14716
= 14698 13
spec 3559 5 3560
refl 3633
law 14720
subst 14718 3632 14193 14719 14721
subst 14700 14202 14697 14717 14722
subst 14699 3633 14697 14723 14721
+ 127 13
+ 389 8566
= 14726 1
+ 5 6010
= 14728 8
refl 14590
law 14730
subst 14729 3632 14193 14719 14731
spec 3571 1 3572
spec 9013 5 14733
subst 14727 14590 14697 14732 14734
= 14689 1277
refl 3613
law 14737
subst 14736 8 13 8814 14738
subst 14690 14725 14697 14735 14739
subst 14690 14697 3633 14724 14740
subst 14691 3632 112 14696 14741
subst 14690 113 17 14260 14742
mp 14687 14688 14743
intro 14744
mp 13732 1377 14745
intro 14746
gen 14747
mp 116 1377 14748
intro 14749
dne 14750
mp 8070 1377 14751
intro 14752
gen 14753
mp 116 1377 14754
intro 14755
dne 14756
intro 14757
intro 14758
gen 14759
gen 14760
gen 14761
mp 126 14686 14762
intro 14763
= 11173 1
spec 106 0 1377
= 3324 1
subst 14767 5 1 1377 11177
mp 14765 14766 14768
intro 14769
intro 14770
gen 14771
gen 14772
mp 111 14764 14773
intro 14774
= 11198 193
spec 100 51 1377
= 1 6
subst 14778 193 233 11217 13990
subst 11202 233 193 14779 11200
mp 14776 14777 14780
intro 14781
gen 14782
mp 103 14775 14783
intro 14784
spec 95 1 1377
spec 3 1 1377
mp 3 14786 14787
intro 14788
gen 14789
mp 98 14785 14790
intro 14791
= 11203 1
spec 90 0 1377
mp 14793 14794 11207
intro 14795
gen 14796
mp 93 14792 14797
intro 14798
* 69 193
* 5 193
* 17 14801
= 14800 14802
imp 84 14803
all 14804
* 59 0
* 1 0
* 5 14807
= 14806 14808
ind 84
* 69 0
= 14811 1
* 5 0
= 13658 70
= 1 14813
mul0 1
law 14816
refl 14807
law 14818
subst 14815 14807 0 14817 14819
refl 14813
law 14821
subst 14814 0 14807 14820 14822
= 1 13658
mul0 5
law 14825
subst 14824 14813 0 14826 14822
subst 2515 14813 14808 14823 14827
mul0 59
law 14829
subst 14812 0 14808 14828 14830
mp 14809 14810 14831
* 518 6
= 14833 1
+ 82 69
* 518 5
+ 14836 518
= 14837 1
+ 83 69
+ 11875 518
= 14840 1
+ 59 5
* 17 14842
+ 69 17
* 112 14844
= 14845 435
* 17 6
= 1 14847
mulS 5 1
law 14849
refl 14801
law 14851
subst 14848 14801 14842 14850 14852
refl 14843
law 14854
subst 14846 14842 14801 14853 14855
= 1 14845
+ 69 1
* 112 14858
+ 11875 435
= 14859 14860
spec 9445 59 9446
spec 14861 5 14862
subst 14857 14843 14839 14863 14855
subst 14841 14843 14802 14856 14864
= 14837 10955
refl 14835
law 14867
subst 14866 82 83 1377 14868
subst 14838 14839 14802 14865 14869
mulS 69 1
law 14871
subst 14834 14835 14802 14870 14872
intro 14873
gen 14874
mp 14805 14832 14875
gen 14876
gen 14877
mp 87 14799 14878
intro 14879
+ 112 17
* 14881 5
= 14882 1
* 1 18
* 5 14881
= 14885 1
+ 4823 64
+ 9227 9251
= 14888 1
+ 70 64
+ 148 9251
= 14891 13610
spec 66 1 1377
spec 65 5 14893
refl 14890
law 14895
subst 14892 64 59 14894 14896
+ 1 9251
= 14888 14898
spec 65 17 14893
refl 14887
law 14901
subst 14899 4823 70 14900 14902
subst 14889 14890 77 14897 14903
* 5 113
+ 9227 59
= 14905 14906
spec 73 17 8661
spec 14907 5 14908
subst 14886 14887 77 14904 14909
* 14881 1
* 1 14881
= 14911 14912
spec 66 18 1377
spec 14913 1 14914
subst 14883 14884 77 14910 14915
gen 14916
gen 14917
gen 14918
mp 81 14880 14919
intro 14920
* 17 14014
* 17 193
+ 69 14923
= 14922 14924
imp 72 14925
all 14926
* 5 11203
+ 59 14813
= 14928 14929
ind 72
* 17 11173
= 14932 1
= 69 1
+ 59 0
+ 69 0
= 14936 14858
refl 14935
law 14938
subst 14937 0 14813 14827 14939
= 1 14936
add0 59
law 14942
subst 14941 14935 59 14943 14939
subst 14934 14935 14929 14940 14944
= 14932 70
refl 14928
law 14947
subst 14946 11203 1 11207 14948
subst 14933 59 14929 14945 14949
mp 14930 14931 14950
* 112 14028
= 14952 1
* 17 9
s 18
* 112 14955
= 14956 1
+ 68 17
* 112 18
+ 14959 112
= 14960 1
+ 71 17
+ 518 148
+ 14963 112
= 14964 1
+ 70 17
+ 69 14966
+ 148 112
+ 518 14968
+ 518 1
= 14969 14970
* 112 6
= 1 14972
mulS 17 1
law 14974
refl 14923
law 14976
subst 14973 14923 14966 14975 14977
refl 14967
law 14979
subst 14971 14966 14923 14978 14980
+ 14963 1
+ 518 13610
= 14982 14983
+ 3199 5
+ 14985 1
+ 3199 8
= 14986 14987
all 14988
spec 23 69 1377
spec 14989 70 14990
spec 14984 17 14991
subst 14965 14967 14924 14981 14992
= 14960 3579
refl 14958
law 14995
subst 14994 68 71 1377 14996
subst 14961 14962 14924 14993 14997
mulS 17 8
law 14999
subst 14957 14958 14924 14998 15000
= 14952 435
addS 5 1
law 15003
refl 14922
law 15005
subst 15002 14014 9 15004 15006
subst 14953 14954 14924 15001 15007
intro 15008
gen 15009
mp 14927 14951 15010
gen 15011
gen 15012
mp 75 14921 15013
intro 15014
= 14801 12735
imp 65 15016
all 15017
= 14807 48
ind 65
= 14813 1
* 0 5
= 1 15022
spec 49 1 1377
refl 48
law 15025
subst 15023 48 0 15024 15026
subst 15021 0 48 15027 14817
mp 15019 15020 15028
= 14847 1
= 14844 1
+ 64 5
* 6 17
= 1 15033
spec 62 1 1377
spec 61 5 15035
refl 12735
law 15037
subst 15034 12735 15032 15036 15038
= 14844 42
refl 14842
law 15041
subst 15040 59 64 1377 15042
subst 15031 15032 12735 15039 15043
subst 15030 14842 12735 15044 14850
intro 15045
gen 15046
mp 15018 15029 15047
gen 15048
mp 67 15015 15049
intro 15050
* 6 193
+ 14801 193
= 15052 15053
imp 61 15054
all 15055
+ 14807 0
= 12859 15057
ind 61
= 12863 1
+ 14813 0
= 1 15061
add0 14807
law 15063
refl 15057
law 15065
subst 15062 15057 14807 15064 15066
subst 2515 14807 15057 15067 14820
subst 15060 0 15057 15068 12867
mp 15058 15059 15069
* 168 6
= 15071 1
+ 11426 168
= 15073 1
+ 60 6
+ 69 5
+ 15076 168
= 15077 1
+ 60 5
s 15079
+ 15076 17
s 15081
= 15082 1
+ 14842 1
s 15084
+ 14844 5
s 15086
= 15087 1
+ 14842 193
+ 14844 6
= 15090 14016
refl 15089
law 15092
subst 15091 14842 14801 14853 15093
= 1 15090
addS 14842 1
law 15096
subst 15095 15089 15085 15097 15093
subst 15088 15089 15053 15094 15098
= 15082 193
+ 15076 1
+ 14858 5
= 15101 15102
+ 610 1
+ 14970 5
= 15104 15105
all 15106
spec 29 59 1377
spec 15107 1 15108
spec 15103 5 15109
refl 15080
law 15111
subst 15100 15079 15084 15110 15112
subst 15083 15085 15053 15099 15113
addS 60 5
law 15115
subst 15078 15080 15053 15114 15116
= 15073 14020
subst 15118 58 60 1377 12987
subst 15074 15075 15053 15117 15119
mulS 6 1
law 15121
subst 15072 12985 15053 15120 15122
intro 15123
gen 15124
mp 15056 15070 15125
gen 15126
mp 63 15051 15127
intro 15128
* 51 193
= 15130 193
imp 56 15131
all 15132
* 51 0
= 15134 0
ind 56
mul0 51
law 15137
mp 15135 15136 15138
* 51 6
= 15140 1
+ 55 51
+ 245 51
= 15143 1
+ 55 0
s 15145
+ 245 0
s 15147
= 15148 1
s 55
= 246 193
refl 15150
law 15152
subst 15151 55 1 1377 15153
= 15148 193
add0 55
law 15156
refl 15146
law 15158
subst 15155 15145 55 15157 15159
subst 15149 15150 193 15154 15160
addS 55 0
law 15162
subst 15144 15146 193 15161 15163
mulS 51 1
law 15165
subst 15141 15142 193 15164 15166
intro 15167
gen 15168
mp 15133 15139 15169
mp 57 15129 15170
intro 15171
= 8608 1
+ 14807 1
+ 14813 5
= 15175 1
= 15175 13
refl 15174
law 15178
subst 15177 14807 0 14817 15179
subst 15176 2 1 14787 15180
mulS 1 0
law 15182
subst 15173 15174 1 15181 15183
gen 15184
mp 54 15172 15185
intro 15186
* 0 193
= 15188 0
imp 49 15189
all 15190
* 0 0
= 15192 0
ind 49
mul0 0
law 15195
mp 15193 15194 15196
* 0 6
= 15198 1
+ 48 0
+ 15022 0
= 15201 1
add0 48
law 15203
subst 15202 48 0 1377 15204
mulS 0 1
law 15206
subst 15199 15200 0 15205 15207
intro 15208
gen 15209
mp 15191 15197 15210
mp 50 15187 15211
intro 15212
= 113 25
imp 15214 4082
= 128 8
= 127 5
imp 15216 15217
all 15218
spec 40 17 1377
spec 15219 5 15220
spec 15215 1 15221
= 135 1
= 14076 1
spec 14 5 11199
subst 15224 13 8 15225 1377
subst 15223 42 8 15226 14112
mp 36 15222 15227
intro 15228
gen 15229
gen 15230
gen 15231
mp 47 15213 15232
intro 15233
+ 17 193
= 15235 14014
imp 15236 37
imp 38 15237
all 15238
= 11173 11203
imp 15240 104
ind 38
subst 14767 11203 1 11207 1377
subst 3902 11173 1 15243 14033
intro 15244
mp 15241 15242 15245
= 14071 9
inj 25 8
law 15248
+ 112 6
= 15250 1
subst 15251 14014 9 15004 1377
= 1 15250
addS 17 1
law 15254
refl 15235
law 15256
subst 15253 15235 14071 15255 15257
subst 14074 15235 9 15252 15258
mp 15247 15249 15259
mp 36 1377 15260
intro 15261
intro 15262
gen 15263
mp 15239 15246 15264
gen 15265
gen 15266
mp 41 15234 15267
intro 15268
+ 112 18
= 15270 1
+ 14881 5
= 15272 1
+ 8566 1
+ 17 112
+ 15275 1
= 15276 9296
spec 8515 17 8516
spec 15277 1 15278
= 15272 13
spec 3580 5 3581
refl 19
law 15282
subst 15280 18 8566 15281 15283
subst 15273 15274 31 15279 15284
= 1 15272
+ 14881 1
= 15287 9295
spec 3635 5 3636
spec 15288 1 15289
subst 15286 19 20 15290 15283
subst 15271 19 31 15285 15291
gen 15292
gen 15293
gen 15294
mp 35 15269 15295
intro 15296
+ 17 13
+ 135 17
= 1 15299
spec 3635 1 3636
spec 8514 5 15301
refl 26
law 15303
subst 15300 26 15298 15302 15304
= 15270 113
refl 20
law 15307
subst 15306 8 13 8814 15308
subst 15271 15298 26 15305 15309
subst 15273 20 26 15310 15290
gen 15311
gen 15312
gen 15313
mp 30 15297 15314
intro 15315
+ 18 193
+ 17 14014
= 15317 15318
imp 21 15319
all 15320
+ 8 0
+ 5 11203
= 15322 15323
ind 21
+ 18 0
= 15326 1
= 18 25
= 1 11173
refl 11203
law 15330
subst 15329 11203 1 11207 15331
refl 8
law 15333
subst 15328 1 11203 15332 15334
add0 8
law 15336
subst 15327 8 15323 15335 15337
mp 15324 15325 15338
+ 14881 6
= 15340 1
s 19
s 15272
= 15343 1
s 20
s 15270
= 15346 1
+ 17 9
+ 112 14955
= 15349 113
= 1 14028
subst 15351 14014 9 15004 14044
refl 15348
law 15353
subst 15350 9 14014 15352 15354
= 1 15349
addS 17 8
law 15357
subst 15356 15348 15345 15358 15354
subst 15347 15348 15318 15355 15359
= 15343 193
refl 15342
law 15362
subst 15361 19 20 1377 15363
subst 15344 15345 15318 15360 15364
addS 18 1
law 15366
subst 15341 15342 15318 15365 15367
intro 15368
gen 15369
mp 15321 15339 15370
gen 15371
gen 15372
mp 24 15316 15373
intro 15374
= 14014 11145
imp 14 15376
all 15377
= 11203 2
ind 14
+ 0 5
= 1 15381
refl 2
law 15383
subst 15382 2 1 14787 15384
subst 14765 1 2 15385 11207
mp 15379 15380 15386
= 14955 1
s 13
= 1 11148
spec 11 1 1377
spec 10 5 15391
subst 15390 11145 15389 15392 11219
= 14955 193
refl 9
law 15395
subst 15394 8 13 1377 15396
subst 15388 15389 11145 15393 15397
subst 14029 9 11145 15398 15004
intro 15399
gen 15400
mp 15378 15387 15401
gen 15402
mp 16 15375 15403
intro 15404
+ 6 193
s 14014
= 15406 15407
imp 10 15408
all 15409
+ 193 0
= 15411 11204
ind 10
+ 6 0
= 15414 1
subst 13967 1 11203 15332 13990
add0 193
law 15417
subst 15415 193 11204 15416 15418
mp 15412 15413 15419
+ 168 6
= 15421 1
s 7
s 11151
= 15424 1
s 9
s 14955
= 15427 193
refl 15426
law 15429
subst 15428 9 14014 15352 15430
= 15424 193
refl 15423
law 15433
subst 15432 7 9 1377 15434
subst 15425 15426 15407 15431 15435
addS 6 1
law 15437
subst 15422 15423 15407 15436 15438
intro 15439
gen 15440
mp 15410 15420 15441
gen 15442
mp 12 15405 15443
intro 15444
+ 0 193
= 15446 193
imp 3 15447
all 15448
+ 0 0
= 15450 0
ind 3
add0 0
law 15453
mp 15451 15452 15454
+ 0 6
= 15456 1
s 2
s 15381
= 15459 193
refl 15458
law 15461
subst 15460 2 1 1377 15462
addS 0 1
law 15464
subst 15457 15458 193 15463 15465
intro 15466
gen 15467
mp 15449 15455 15468
mp 4 15445 15469"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 + n5) = n1)) → (∃ n5 : Nat, ((n3 + n5) = n2))))))))))) :=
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
