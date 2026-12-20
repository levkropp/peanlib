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
v n4
+ 19 3
= 20 1
imp 21 7
all 22
imp 23 7
imp 24 17
= 4 19
imp 26 7
all 27
imp 28 7
v n1
s 30
= 31 19
* 1 30
s 33
= 4 34
imp 35 7
all 36
imp 37 7
* 3 34
+ 39 1
= 16 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
s 16
+ 48 3
v n6
= 49 50
imp 51 7
all 52
imp 53 7
+ 31 3
v n3
* 48 56
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 30
= 19 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n11
* 30 72
s 73
+ 74 3
s 48
* 76 56
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 19 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 54 92
all 93
all 94
s 56
+ 96 3
s 19
* 98 30
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 56
= 16 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 95 114
imp 115 7
imp 116 7
imp 47 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
= 55 50
imp 126 7
all 127
imp 128 7
+ 50 3
v n7
* 30 131
= 130 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 129 137
imp 138 7
imp 139 7
imp 125 140
imp 141 7
imp 142 7
imp 32 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 29 151
imp 10 152
imp 153 7
imp 25 154
imp 155 7
imp 156 7
imp 18 157
imp 158 7
+ 56 3
= 160 16
imp 161 7
all 162
imp 163 7
v n9
* 30 165
s 166
+ 167 3
= 168 78
imp 169 7
all 170
imp 171 7
+ 83 166
= 19 173
imp 174 7
all 175
imp 176 7
imp 177 7
imp 172 178
imp 179 7
imp 71 180
imp 54 181
all 182
all 183
imp 184 114
imp 185 7
imp 186 7
imp 47 187
imp 188 7
imp 189 7
all 190
imp 191 7
imp 192 7
all 193
imp 194 7
= 20 30
imp 196 7
all 197
imp 198 7
imp 195 199
imp 164 200
imp 159 201
imp 10 202
all 203
all 204
all 205
all 206
all 207"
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
s 51
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
= 217 17
imp 222 89
all 223
imp 224 89
= 113 51
imp 226 89
all 227
imp 228 89
imp 229 191
= 25 51
imp 231 89
all 232
imp 233 89
imp 234 191
= 6 17
* 51 5
s 237
= 217 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 51
= 17 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n6
= 169 252
imp 253 89
all 254
imp 255 89
* 168 112
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n9
* 5 272
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
s 112
+ 296 1
s 127
* 298 5
s 299
= 297 300
imp 301 89
all 302
imp 303 89
* 1 300
+ 305 112
= 17 306
imp 307 89
all 308
imp 309 89
imp 310 89
imp 304 311
imp 312 89
imp 313 89
imp 295 314
imp 315 89
imp 316 89
imp 251 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 7 127
imp 326 89
all 327
imp 328 89
v n5
* 5 330
= 128 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
imp 338 89
imp 325 339
imp 340 89
imp 341 89
imp 236 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 225 350
imp 221 351
imp 352 89
imp 235 353
imp 354 89
imp 355 89
imp 230 356
imp 357 89
imp 358 350
imp 225 359
imp 221 360
all 361
all 362
all 363
= 7 17
imp 365 89
all 366
imp 367 89
imp 200 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 331
+ 396 1
= 397 278
imp 398 89
all 399
imp 400 89
+ 283 331
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 271 409
imp 395 410
all 411
all 412
imp 251 89
imp 413 414
imp 415 89
imp 416 89
imp 251 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 296
imp 482 89
all 483
imp 484 89
* 296 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 258 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 262 506
imp 507 89
imp 508 271
all 509
all 510
all 511
all 512
imp 271 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 330
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 330
s 558
* 559 5
* 296 330
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 368 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 296 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 296
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 330 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 330 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 330
imp 686 89
all 687
imp 688 89
* 168 252
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 271 546
all 730
all 731
all 732
all 733
+ 298 1
s 330
= 735 736
imp 737 89
all 738
imp 739 89
+ 299 112
= 741 330
* 298 1
+ 743 17
= 744 330
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 296
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 271 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 330 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 271
imp 256 853
all 854
all 855
imp 856 89
imp 313 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 272 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 330 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 278
imp 913 89
all 914
imp 915 89
+ 283 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 271 924
imp 256 925
all 926
all 927
imp 928 314
imp 929 89
imp 930 89
imp 251 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 252
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 330
s 948
+ 949 1
s 298
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 251 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 252
s 988
+ 989 1
= 990 278
imp 991 89
all 992
imp 993 89
+ 283 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 271 1002
imp 395 1003
all 1004
all 1005
= 297 238
imp 1007 89
all 1008
imp 1009 89
+ 243 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 251 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 297 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 251 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 278
imp 1066 89
all 1067
imp 1068 89
+ 283 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 271 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 297 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 251 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 251 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 252
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 292
all 1156
all 1157
* 330 112
s 1159
+ 1160 1
+ 252 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 251 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 325 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 292
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 251 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 292
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 251 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 330
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 128 51
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
hyp
= 6 127
v n11
* 5 1279
s 1280
+ 1281 1
= 1282 278
imp 1283 89
all 1284
imp 1285 89
+ 283 1280
= 127 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 271 1294
imp 256 1295
all 1296
all 1297
imp 1298 314
imp 1299 89
imp 1300 89
imp 251 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
= 7 252
imp 1310 89
all 1311
imp 1312 89
+ 252 1
= 1314 910
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 1309 1322
imp 1323 89
imp 1324 89
imp 1278 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
+ 330 1
= 1333 51
imp 1334 89
all 1335
imp 1336 89
= 17 0
imp 1337 1338
imp 1275 1338
= 217 330
imp 1341 89
all 1342
imp 1343 89
= 217 127
imp 1345 89
all 1346
imp 1347 89
imp 1332 89
imp 1348 1349
imp 1344 1350
imp 1351 89
imp 1340 1352
imp 1353 89
imp 1354 89
imp 1339 1355
imp 1356 89
= 217 252
imp 1358 89
all 1359
imp 1360 89
= 1314 51
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
imp 1337 191
v n12
* 5 1368
s 1369
+ 1370 1
= 1371 278
imp 1372 89
all 1373
imp 1374 89
+ 283 1369
= 127 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 271 1383
imp 256 1384
all 1385
all 1386
imp 1387 314
imp 1388 89
imp 1389 89
imp 251 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
= 7 696
imp 1399 89
all 1400
imp 1401 89
+ 696 1
= 1403 1063
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 1410 89
imp 1398 1411
imp 1412 89
imp 1413 89
imp 236 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1344 1422
imp 1361 1423
imp 1424 89
imp 1367 1425
imp 1426 89
imp 1427 89
imp 1366 1428
imp 1429 89
imp 1430 1422
imp 1344 1431
imp 1361 1432
= 217 696
imp 1434 89
all 1435
imp 1436 89
= 1403 51
imp 1438 89
all 1439
imp 1440 89
imp 1441 191
v n13
* 5 1443
s 1444
+ 1445 1
= 1446 278
imp 1447 89
all 1448
imp 1449 89
+ 283 1444
= 127 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 271 1458
imp 256 1459
all 1460
all 1461
imp 1462 314
imp 1463 89
imp 1464 89
imp 251 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
= 128 273
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 329 1478
imp 1479 89
imp 1480 89
imp 1473 1481
imp 1482 89
imp 1483 89
imp 236 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 225 1492
imp 1437 1493
imp 1494 89
imp 235 1495
imp 1496 89
imp 1497 89
imp 1442 1498
imp 1499 89
imp 1500 1492
imp 225 1501
imp 1437 1502
all 1503
spec 363 127 1277
spec 1504 112 1505
spec 1433 17 1506
mp 1344 1507 1277
= 1333 5
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
= 7 330
imp 1514 89
all 1515
imp 1516 89
imp 1513 1517
spec 370 112 1277
spec 1518 51 1519
mp 1276 1520 1277
mp 1348 1508 1521
mp 1357 1522 1277
= 1333 17
imp 1524 89
all 1525
imp 1526 89
= 1314 112
imp 1528 89
all 1529
imp 1530 89
+ 910 1
= 1532 112
imp 1533 89
all 1534
imp 1535 89
* 17 843
= 1403 1537
imp 1538 89
all 1539
imp 1540 89
+ 1537 1
= 1542 5
imp 1543 89
all 1544
imp 1545 89
= 1403 5
imp 1547 89
all 1548
imp 1549 89
imp 1546 1550
imp 1541 1551
+ 843 1
= 1553 17
imp 1554 89
all 1555
imp 1556 89
= 1553 5
imp 1558 89
all 1559
imp 1560 89
imp 108 1561
imp 1557 1562
all 1563
* 1 252
spec 125 330 1277
spec 1564 1565 1566
spec 1552 17 1567
mp 1318 1568 1277
imp 1201 1295
all 1570
all 1571
+ 736 1
= 1573 1206
imp 1574 89
all 1575
imp 1576 89
+ 1211 330
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1572 1586
imp 1587 89
imp 1588 89
imp 251 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 944 1295
all 1598
all 1599
* 112 272
s 1601
+ 1602 1
= 1603 953
imp 1604 89
all 1605
imp 1606 89
+ 958 1601
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 1615 89
imp 1600 1616
imp 1617 89
imp 1618 89
imp 251 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
= 169 127
imp 1628 89
all 1629
imp 1630 89
= 372 696
imp 1632 89
all 1633
imp 1634 89
= 372 843
imp 1636 89
all 1637
imp 1638 89
= 297 330
imp 1640 89
all 1641
imp 1642 89
s 696
= 169 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 1384
all 1649
all 1650
v n10
* 127 1652
s 1653
+ 1654 1
s 736
* 1656 5
s 1657
= 1655 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 1653
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 89
imp 1651 1672
imp 1673 89
imp 1674 89
imp 251 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
= 169 272
imp 1684 89
all 1685
imp 1686 89
imp 1687 1384
all 1688
all 1689
* 1644 5
s 1691
= 297 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 112
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1690 1706
imp 1707 89
imp 1708 89
imp 251 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 1546
imp 1683 1718
imp 1643 1719
imp 1639 1720
= 372 272
imp 1722 89
all 1723
imp 1724 89
= 735 252
imp 1726 89
all 1727
imp 1728 89
s 843
= 169 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 1459
all 1735
all 1736
s 940
* 1738 5
s 1739
= 735 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 127
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1737 1754
imp 1755 89
imp 1756 89
imp 251 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 169 1652
imp 1766 89
all 1767
imp 1768 89
imp 1769 1459
all 1770
all 1771
* 1730 5
s 1773
= 297 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 112
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1772 1788
imp 1789 89
imp 1790 89
imp 251 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 108
imp 1765 1800
imp 1729 1801
imp 1725 1802
all 1803
= 372 1652
imp 1805 89
all 1806
imp 1807 89
= 1573 112
imp 1809 89
all 1810
imp 1811 89
s 272
= 169 1813
imp 1814 89
all 1815
imp 1816 89
v n14
* 5 1818
s 1819
+ 1820 1
= 1821 278
imp 1822 89
all 1823
imp 1824 89
+ 283 1819
= 127 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 271 1833
imp 1817 1834
all 1835
all 1836
s 1644
* 1838 5
s 1839
= 735 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 251 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1062 1834
all 1866
all 1867
imp 1868 1097
imp 1869 89
imp 1870 89
imp 251 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 108
imp 1865 1880
imp 1812 1881
imp 1808 1882
all 1883
all 1884
= 372 1279
imp 1886 89
all 1887
imp 1888 89
v n15
* 5 1890
s 1891
+ 1892 1
= 1893 278
imp 1894 89
all 1895
imp 1896 89
+ 283 1891
= 127 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 271 1905
imp 1201 1906
all 1907
all 1908
imp 1909 1220
imp 1910 89
imp 1911 89
imp 251 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1062 1906
all 1921
all 1922
imp 1923 1097
imp 1924 89
imp 1925 89
imp 251 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 108
imp 1920 1935
imp 132 1936
imp 1889 1937
all 1938
all 1939
all 1940
spec 1270 252 1277
spec 1941 6 1942
spec 1885 112 1943
spec 1804 1565 1944
spec 1721 17 1945
= 372 216
imp 1947 89
all 1948
imp 1949 89
= 217 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 376
imp 1950 1955
imp 108 376
imp 435 1957
all 1958
spec 125 51 1277
spec 1959 216 1960
spec 1956 252 1961
spec 102 51 1277
mp 1950 1962 1963
mp 1437 1964 1277
mp 1635 1946 1965
= 8 330
imp 1967 89
all 1968
imp 1969 89
= 1 168
refl 6
law 1972
subst 1971 6 127 1277 1973
subst 1970 127 6 1974 1277
mp 1631 1966 1975
imp 1062 1384
all 1977
all 1978
imp 1979 1097
imp 1980 89
imp 1981 89
imp 251 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 112 1652
s 1991
+ 1992 1
= 1993 1658
imp 1994 89
all 1995
imp 1996 89
+ 1663 1991
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1651 2006
imp 2007 89
imp 2008 89
imp 251 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1990 2017
imp 944 1459
all 2019
all 2020
* 112 1279
s 2022
+ 2023 1
= 2024 953
imp 2025 89
all 2026
imp 2027 89
+ 958 2022
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 2021 2037
imp 2038 89
imp 2039 89
imp 251 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 1473 2048
all 2049
spec 981 252 1277
spec 2050 5 2051
spec 2018 1 2052
mp 1309 2053 1277
mp 1627 1976 2054
mp 1597 2055 1277
mp 1536 1569 2056
intro 2057
mp 1318 1277 1277
intro 2059
intro 2060
mp 1320 1277 2061
intro 2062
dne 2063
mp 1318 2058 2064
intro 2065
mp 1313 1277 1277
intro 2067
intro 2068
mp 1320 1277 2069
intro 2070
dne 2071
mp 1313 2066 2072
intro 2073
mp 1321 1277 1277
intro 2075
intro 2076
mp 1323 1277 2077
intro 2078
dne 2079
mp 1321 2074 2080
intro 2081
mp 1309 1277 1277
intro 2083
intro 2084
mp 1323 1277 2085
intro 2086
dne 2087
mp 1309 2082 2088
intro 2089
mp 1324 1277 1277
intro 2091
intro 2092
mp 1326 1277 2093
intro 2094
dne 2095
mp 1324 2090 2096
intro 2097
mp 1278 1277 1277
intro 2099
intro 2100
mp 1326 1277 2101
intro 2102
dne 2103
mp 1278 2098 2104
intro 2105
mp 1327 2106 1277
mp 1531 1277 2107
intro 2108
gen 2109
mp 1329 1277 2110
intro 2111
dne 2112
mp 1527 1277 2113
intro 2114
gen 2115
mp 1332 1523 2116
intro 2117
dne 2118
mp 807 1277 2119
intro 2120
imp 376 1512
imp 1337 2122
= 1314 17
imp 2124 89
all 2125
imp 2126 89
= 1314 5
imp 2128 89
all 2129
imp 2130 89
imp 108 2131
imp 2127 2132
all 2133
spec 125 112 1277
spec 2134 51 2135
spec 2123 1 2136
mp 1275 2137 1277
* 5 1652
s 2139
+ 2140 1
= 2141 278
imp 2142 89
all 2143
imp 2144 89
+ 283 2139
= 127 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 271 2153
imp 1062 2154
all 2155
all 2156
imp 2157 1097
imp 2158 89
imp 2159 89
imp 251 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 376
imp 1309 376
all 2170
spec 1257 127 1277
spec 1956 127 1961
mp 1950 2173 1963
mp 1344 2174 1277
mp 1262 2172 2175
spec 2171 5 2176
spec 2169 1 2177
mp 325 2178 1277
mp 376 2138 2179
mp 807 1277 2180
intro 2181
mp 1276 2121 2182
intro 2183
dne 2184
intro 2185
intro 2186
intro 2187
intro 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
intro 2194
= 444 5
imp 2196 89
all 2197
imp 2198 89
imp 192 121
imp 2199 2200
spec 390 5 1277
spec 2201 1 2202
= 1333 127
imp 2204 89
all 2205
imp 2206 89
imp 1687 2154
all 2208
all 2209
= 1573 1692
imp 2211 89
all 2212
imp 2213 89
+ 1697 330
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 2210 2223
imp 2224 89
imp 2225 89
imp 251 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 1201 2154
all 2235
all 2236
= 297 1206
imp 2238 89
all 2239
imp 2240 89
+ 1211 112
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 2249 89
imp 2237 2250
imp 2251 89
imp 2252 89
imp 251 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 2199
imp 2234 2262
imp 2207 2263
= 1314 330
imp 2265 89
all 2266
imp 2267 89
imp 1769 1295
all 2269
all 2270
= 735 1774
imp 2272 89
all 2273
imp 2274 89
+ 1779 127
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 2283 89
imp 2271 2284
imp 2285 89
imp 2286 89
imp 251 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 1687 1295
all 2296
all 2297
imp 2298 1706
imp 2299 89
imp 2300 89
imp 251 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 387
imp 2295 2310
imp 2268 2311
all 2312
= 1403 112
imp 2314 89
all 2315
imp 2316 89
= 169 1279
imp 2318 89
all 2319
imp 2320 89
imp 2321 1384
all 2322
all 2323
* 1813 5
s 2325
= 735 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 127
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2324 2340
imp 2341 89
imp 2342 89
imp 251 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 1990 387
imp 2351 2352
imp 2317 2353
all 2354
all 2355
imp 1201 1459
all 2357
all 2358
imp 2359 1220
imp 2360 89
imp 2361 89
imp 251 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 1062 1459
all 2371
all 2372
imp 2373 1097
imp 2374 89
imp 2375 89
imp 251 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 387
imp 2370 2385
imp 132 2386
all 2387
all 2388
all 2389
spec 1252 127 1277
spec 2390 112 2391
spec 2356 17 2392
spec 2313 5 2393
spec 2264 1 2394
mp 132 2395 1277
mp 1231 2396 1277
mp 1245 2397 1277
mp 387 2203 2398
= 0 1
imp 2400 89
imp 376 2401
spec 189 0 1277
spec 2402 1 2403
imp 2261 376
mp 1262 2172 1277
spec 2171 17 2406
spec 2405 1 2407
mp 1245 2408 1277
mp 376 2404 2409
= 1 5
refl 1
law 2412
subst 2411 1 0 1277 2413
mp 2400 2410 2414
intro 2415
mp 192 2399 2416
intro 2417
intro 2418
intro 2419
intro 2420
gen 2421
gen 2422
gen 2423
gen 2424
gen 2425
mp 1271 2195 2426
intro 2427
imp 1058 376
all 2429
imp 1255 2430
all 2431
imp 1030 376
all 2433
ind 1255
imp 395 925
all 2436
all 2437
imp 2438 1019
imp 2439 89
imp 2440 89
imp 251 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 1031
spec 1033 5 1277
spec 2450 1 2451
mp 1030 2452 1277
subst 2411 1 51 2453 2413
spec 92 51 1277
subst 376 51 1 2454 2455
intro 2456
gen 2457
mp 2434 2435 2458
imp 1648 1078
all 2460
all 2461
= 297 1658
imp 2463 89
all 2464
imp 2465 89
+ 1663 112
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 2462 2475
imp 2476 89
imp 2477 89
imp 251 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 1204 2250
imp 2487 89
imp 2488 89
imp 251 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
* 1 127
= 5 2498
imp 2499 89
imp 2497 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2486 2505
imp 944 292
all 2507
all 2508
imp 2509 1047
imp 2510 89
imp 2511 89
imp 251 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
* 1 330
= 5 2521
imp 2522 89
imp 2168 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2520 2528
all 2529
spec 1119 17 1277
spec 2530 5 2531
spec 2506 1 2532
mp 1058 2533 1277
= 1 17
mp 1110 1277 1277
intro 2536
intro 2537
mp 1112 1277 2538
intro 2539
dne 2540
refl 5
law 2542
subst 2535 5 1109 2541 2543
spec 442 1 1277
spec 441 112 2545
imp 2497 376
spec 2547 1 1277
mp 1108 1277 1277
intro 2549
intro 2550
mp 1112 1277 2551
intro 2552
dne 2553
mp 1108 2548 2554
mp 376 2546 2555
mp 542 2556 1277
subst 376 1109 5 2544 2557
mp 435 1277 2558
intro 2559
gen 2560
mp 1115 2534 2561
intro 2562
dne 2563
intro 2564
gen 2565
intro 2566
gen 2567
mp 2432 2459 2568
intro 2569
gen 2570
mp 1258 2428 2571
intro 2572
imp 1309 89
all 2574
imp 1398 89
all 2576
imp 2577 89
spec 986 330 1277
spec 2578 1 2579
* 127 1
= 2581 112
imp 2582 89
all 2583
imp 2584 89
* 330 1
= 2586 5
imp 2587 89
all 2588
imp 2589 89
imp 2298 2223
imp 2591 89
imp 2592 89
imp 251 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
* 252 112
s 2602
+ 2603 1
= 2604 1692
imp 2605 89
all 2606
imp 2607 89
+ 1697 2602
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 89
imp 2298 2617
imp 2618 89
imp 2619 89
imp 251 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 1769 1384
all 2629
all 2630
* 696 127
s 2632
+ 2633 1
= 2634 1774
imp 2635 89
all 2636
imp 2637 89
+ 1779 2632
= 17 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2638 2644
imp 2645 89
imp 2646 89
imp 2631 2647
imp 2648 89
imp 2649 89
imp 251 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2631 1788
imp 2659 89
imp 2660 89
imp 251 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
* 127 5
= 2670 1
imp 2669 2671
imp 2658 2672
imp 2321 1459
all 2674
all 2675
imp 2676 2340
imp 2677 89
imp 2678 89
imp 251 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
= 297 2326
imp 2688 89
all 2689
imp 2690 89
+ 2331 112
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 2676 2700
imp 2701 89
imp 2702 89
imp 251 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 104
imp 2687 2712
all 2713
imp 1868 1133
imp 2715 89
imp 2716 89
imp 251 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 1879 104
imp 2725 2726
all 2727
all 2728
spec 1149 252 1277
spec 2729 127 2730
spec 2714 444 2731
spec 2673 17 2732
imp 689 1384
all 2734
all 2735
* 296 5
s 2737
= 2634 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 2632
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2736 2752
imp 2753 89
imp 2754 89
imp 251 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
+ 1279 696
= 169 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 1384
all 2769
all 2770
* 696 112
s 2772
+ 2773 1
+ 272 330
s 2775
* 2776 5
s 2777
= 2774 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 2772
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 89
imp 2771 2792
imp 2793 89
imp 2794 89
imp 251 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 1990 2803
+ 1368 252
= 169 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 1459
all 2810
all 2811
* 843 112
s 2813
+ 2814 1
+ 1652 127
s 2816
* 2817 5
s 2818
= 2815 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 2813
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2812 2833
imp 2834 89
imp 2835 89
imp 251 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 1473 2844
all 2845
+ 940 1
= 2847 1774
imp 2848 89
all 2849
imp 2850 89
+ 1779 252
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 2271 2860
imp 2861 89
imp 2862 89
imp 251 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2324 2700
imp 2872 89
imp 2873 89
imp 251 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 256 1834
all 2883
all 2884
imp 2885 314
imp 2886 89
imp 2887 89
imp 251 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
+ 1443 252
= 169 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 1834
all 2902
all 2903
+ 1279 127
s 2905
* 2906 5
s 2907
= 1161 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 1159
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2904 2922
imp 2923 89
imp 2924 89
imp 251 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2896 2933
all 2934
all 2935
imp 2882 2936
imp 256 1906
all 2938
all 2939
imp 2940 314
imp 2941 89
imp 2942 89
imp 251 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 1155 1906
all 2952
all 2953
imp 2954 1179
imp 2955 89
imp 2956 89
imp 251 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2951 2965
all 2966
all 2967
imp 1473 2968
all 2969
spec 1196 252 1277
spec 2970 330 2971
spec 2937 112 2972
mp 2871 2973 1277
spec 2846 5 2974
spec 2804 1 2975
mp 1309 2976 1277
subst 2763 653 127 1277 2977
mp 2628 2733 2978
mp 2601 2979 1277
= 444 444
= 2581 2670
imp 2982 89
spec 2983 1 1277
refl 444
law 2985
mp 2981 2984 2986
intro 2987
subst 2590 444 17 2980 2988
mp 2585 1277 2989
intro 2990
gen 2991
mp 2575 2580 2992
intro 2993
dne 2994
mp 448 1277 2995
intro 2996
gen 2997
mp 131 1277 2998
intro 2999
dne 3000
intro 3001
intro 3002
intro 3003
gen 3004
gen 3005
gen 3006
gen 3007
gen 3008
mp 1253 2573 3009
intro 3010
+ 843 940
= 169 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 292
all 3017
all 3018
+ 252 298
s 3020
* 3021 5
s 3022
= 1161 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 1159
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
imp 3019 3037
imp 3038 89
imp 3039 89
imp 251 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 2520 3048
all 3049
imp 1192 3050
all 3051
imp 395 1078
all 3053
all 3054
imp 3055 1019
imp 3056 89
imp 3057 89
imp 251 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
+ 696 0
= 169 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 1078
all 3072
all 3073
* 127 112
s 3075
+ 3076 1
+ 330 0
s 3078
* 3079 5
s 3080
= 3077 3081
imp 3082 89
all 3083
imp 3084 89
* 1 3081
+ 3086 3075
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
imp 3074 3095
imp 3096 89
imp 3097 89
imp 251 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3066 3106
all 3107
ind 1192
+ 843 0
= 169 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 292
all 3115
all 3116
+ 252 0
s 3118
* 3119 5
s 3120
= 297 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 112
= 17 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 3134 89
imp 3117 3135
imp 3136 89
imp 3137 89
imp 251 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 1 69
= 70 17
imp 395 292
all 3149
all 3150
imp 3151 1019
imp 3152 89
imp 3153 89
imp 251 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 1031
spec 1033 112 1277
spec 3163 1 3164
mp 3066 3165 1277
subst 2411 1 51 3166 2413
spec 53 5 1277
subst 3148 51 1 3167 3168
refl 59
law 3170
subst 3147 59 5 3169 3171
imp 689 292
all 3173
all 3174
= 1573 2738
imp 3176 89
all 3177
imp 3178 89
+ 2743 330
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3175 3188
imp 3189 89
imp 3190 89
imp 251 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
+ 17 0
+ 112 0
= 1 3201
add0 17
law 3203
refl 3200
law 3205
subst 3202 3200 17 3204 3206
subst 3199 17 3200 3207 1277
subst 3146 5 59 3172 3208
intro 3209
gen 3210
mp 3108 3109 3211
imp 1648 2154
all 3213
all 3214
imp 3215 2475
imp 3216 89
imp 3217 89
imp 251 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 1572 2250
imp 3227 89
imp 3228 89
imp 251 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
= 5 1565
imp 3238 89
imp 3237 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3226 3244
imp 1600 1047
imp 3246 89
imp 3247 89
imp 251 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
* 1 696
= 5 3257
imp 3258 89
imp 1990 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3256 3264
all 3265
spec 1119 127 1277
spec 3266 5 3267
spec 3245 1 3268
mp 2520 3269 1277
+ 272 1644
= 169 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 2154
all 3276
all 3277
* 252 127
s 3279
+ 3280 1
+ 696 736
s 3282
* 3283 5
s 3284
= 3281 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 3279
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3278 3299
imp 3300 89
imp 3301 89
imp 251 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
+ 1652 1730
= 169 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 1295
all 3316
all 3317
s 3012
* 3319 5
s 3320
= 297 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 112
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 89
imp 3318 3335
imp 3336 89
imp 3337 89
imp 251 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
* 444 330
* 2670 252
= 3348 1
* 112 2521
* 127 988
= 3351 2581
subst 2535 5 2521 1277 2543
refl 3350
law 3354
subst 3352 2521 5 3353 3355
* 1 948
= 1 3351
= 3351 1
* 1109 330
* 5 127
* 3361 1
* 5 2581
= 3362 3363
spec 86 1 1277
spec 85 112 3365
spec 3364 330 3366
= 3348 1565
= 2581 2498
spec 66 112 1277
spec 3369 1 3370
refl 3347
law 3372
subst 3368 444 1109 3371 3373
= 1 3348
* 2670 1
* 127 59
= 3376 3377
* 330 5
* 3379 1
* 330 59
= 3380 3381
all 3382
spec 86 112 1277
spec 3383 1 3384
spec 3378 330 3385
subst 3375 3347 3350 3386 3373
subst 3359 3347 3360 3374 3387
subst 3359 3360 3357 3367 3388
subst 3358 3350 3357 3389 3355
subst 3349 3360 3357 3367 3374
subst 3349 3357 3350 3390 3391
subst 3349 3350 148 3356 3392
imp 689 1295
all 3394
all 3395
* 2632 272
s 3397
+ 3398 1
= 3399 2738
imp 3400 89
all 3401
imp 3402 89
+ 2743 3397
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
imp 3396 3412
imp 3413 89
imp 3414 89
imp 251 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
s 133
+ 127 168
+ 330 112
s 3426
= 3427 1
+ 17 127
+ 51 3429
+ 330 296
= 1 3431
= 3431 1
+ 51 17
+ 127 3434
+ 51 112
+ 330 3436
= 3437 1
+ 51 133
+ 51 3426
= 3440 372
+ 1 330
= 1333 3442
spec 15 127 1277
spec 3443 17 3444
refl 3439
law 3446
subst 3441 133 3429 3445 3447
+ 330 372
+ 51 1333
= 3449 3450
+ 252 8
+ 5 1314
= 3452 3453
all 3454
spec 34 127 1277
spec 3455 51 3456
spec 3451 17 3457
subst 3438 3439 3430 3448 3458
= 3431 1333
= 296 1
+ 17 51
+ 1 112
= 113 3463
spec 15 17 1277
spec 3464 51 3465
+ 112 51
= 1 3467
= 3467 1
s 3200
s 3201
= 3471 193
refl 3470
law 3473
subst 3472 3200 17 3204 3474
addS 17 0
law 3476
subst 3469 3470 168 3475 3477
refl 3462
law 3479
subst 3468 3462 168 3478 3480
subst 3461 3462 3434 3466 3481
refl 3425
law 3483
subst 3460 168 3434 3482 3484
subst 3433 3435 3430 3459 3485
subst 3432 3425 3430 3486 3484
+ 3429 51
+ 112 330
+ 3489 51
= 3490 1
+ 51 127
+ 17 3492
+ 112 372
+ 51 113
= 3494 3495
+ 127 8
+ 5 128
= 3497 3498
all 3499
spec 34 17 1277
spec 3500 51 3501
spec 3496 127 3502
+ 127 51
+ 17 3504
+ 330 51
+ 112 3506
= 3507 113
spec 3443 51 3444
refl 3505
law 3510
subst 3508 3504 3492 3509 3511
+ 3489 1
+ 112 1333
= 3513 3514
+ 127 5
+ 3516 1
= 3517 3497
all 3518
spec 23 17 1277
spec 3519 127 3520
spec 3515 51 3521
subst 3491 3505 3493 3512 3522
subst 3491 3493 3430 3503 3523
s 3429
= 1 3490
+ 3429 0
s 3527
+ 3489 0
s 3529
= 3530 193
add0 3429
law 3532
refl 3528
law 3534
subst 3531 3527 3429 3533 3535
addS 3429 0
law 3537
subst 3491 3528 3525 3536 3538
refl 3488
law 3540
subst 3526 3488 3525 3539 3541
= 3427 193
refl 3424
law 3544
subst 3543 133 3429 3445 3545
subst 3428 3525 3488 3542 3546
subst 3428 3488 3430 3524 3547
subst 3428 3430 3425 3487 3548
+ 272 696
= 169 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 2154
all 3555
all 3556
+ 696 330
s 3558
* 3559 5
s 3560
= 2604 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 2602
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3557 3575
imp 3576 89
imp 3577 89
imp 251 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
+ 1652 843
= 169 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 1295
all 3592
all 3593
s 1151
* 3595 5
s 3596
= 297 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 112
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3594 3611
imp 3612 89
imp 3613 89
imp 251 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
s 3587
= 169 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 1295
all 3628
all 3629
s 3595
* 3631 5
s 3632
= 1603 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 1601
= 17 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 3646 89
imp 3630 3647
imp 3648 89
imp 3649 89
imp 251 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3622 3658
imp 944 1384
all 3660
all 3661
= 1993 953
imp 3663 89
all 3664
imp 3665 89
+ 958 1991
= 17 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 89
imp 3662 3675
imp 3676 89
imp 3677 89
imp 251 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1398 3686
all 3687
spec 981 330 1277
spec 3688 133 3689
spec 3659 444 3690
= 2774 3597
imp 3692 89
all 3693
imp 3694 89
+ 3602 2772
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
imp 3703 89
imp 3594 3704
imp 3705 89
imp 3706 89
imp 251 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3237 3715
spec 3716 1 1277
mp 2168 3717 1277
mp 3586 3691 3718
subst 3423 3424 3425 3549 3719
subst 3346 3347 148 3393 3720
intro 3721
mp 2522 1277 1277
intro 3723
intro 3724
mp 2524 1277 3725
intro 3726
dne 3727
mp 2522 3722 3728
intro 3729
mp 2168 1277 1277
intro 3731
intro 3732
mp 2524 1277 3733
intro 3734
dne 3735
mp 2168 3730 3736
intro 3737
mp 2525 3738 1277
mp 3310 1277 3739
intro 3740
gen 3741
mp 2527 3270 3742
intro 3743
dne 3744
intro 3745
gen 3746
intro 3747
gen 3748
mp 3052 3212 3749
intro 3750
gen 3751
gen 3752
gen 3753
mp 1197 3011 3754
intro 3755
= 735 1658
imp 3757 89
all 3758
imp 3759 89
+ 1663 127
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 89
imp 2462 3769
imp 3770 89
imp 3771 89
imp 251 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 2486 104
imp 3780 3781
all 3782
all 3783
imp 1148 3784
all 3785
= 735 238
imp 3787 89
all 3788
imp 3789 89
+ 243 127
= 17 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 3798 89
imp 2438 3799
imp 3800 89
imp 3801 89
imp 251 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 2449 104
imp 3810 3811
all 3812
all 3813
ind 1148
= 17 1
imp 3066 1031
spec 1033 17 1277
spec 3817 1 3818
mp 2449 3819 1277
subst 2411 1 51 3820 2413
spec 3817 5 3818
mp 3810 3822 1277
subst 3816 51 1 3821 3823
intro 3824
intro 3825
gen 3826
gen 3827
mp 3814 3815 3828
= 17 2498
imp 3830 89
imp 2497 3831
imp 3832 89
imp 3833 89
all 3834
imp 1734 292
all 3836
all 3837
= 297 1740
imp 3839 89
all 3840
imp 3841 89
+ 1745 112
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 3838 3851
imp 3852 89
imp 3853 89
imp 251 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 2210 1706
imp 3863 89
imp 3864 89
imp 251 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 2523
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3862 3878
imp 944 2154
all 3880
all 3881
imp 3882 1047
imp 3883 89
imp 3884 89
imp 251 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 1062 1295
all 3894
all 3895
imp 3896 1097
imp 3897 89
imp 3898 89
imp 251 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 3239
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3893 3912
all 3913
spec 1119 112 1277
spec 3914 17 3915
spec 3879 5 3916
mp 3780 3917 1277
= 17 2521
imp 3919 89
imp 3873 3920
imp 3921 89
imp 3922 89
all 3923
imp 3838 1754
imp 3925 89
imp 3926 89
imp 251 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 1817 2154
all 3936
all 3937
= 297 1840
imp 3939 89
all 3940
imp 3941 89
+ 1845 112
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
imp 3938 3951
imp 3952 89
imp 3953 89
imp 251 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 2271 1788
imp 3963 89
imp 3964 89
imp 251 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 3239
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3962 3978
spec 3266 112 3267
spec 3979 5 3980
mp 3935 3981 1277
= 112 17
= 127 1
* 17 252
= 3985 1
= 1 112
mp 3919 1277 1277
intro 3988
intro 3989
mp 3921 1277 3990
intro 3991
dne 3992
refl 17
law 3994
subst 3987 17 2521 3993 3995
= 3985 1565
= 735 1692
imp 3998 89
all 3999
imp 4000 89
+ 1697 127
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 4009 89
imp 2210 4010
imp 4011 89
imp 4012 89
imp 251 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
= 1573 1774
imp 4022 89
all 4023
imp 4024 89
+ 1779 330
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
imp 4033 89
imp 2271 4034
imp 4035 89
imp 4036 89
imp 251 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 3973 3816
imp 4045 4046
imp 2882 104
imp 2351 4048
all 4049
spec 4050 5 1277
spec 4047 1 4051
= 112 331
imp 4053 89
imp 4021 4054
mp 4021 1277 1277
intro 4056
intro 4057
mp 4055 1277 4058
intro 4059
dne 4060
mp 4021 4052 4061
mp 3873 1277 1277
intro 4063
intro 4064
mp 3921 1277 4065
intro 4066
dne 4067
mp 3873 4062 4068
refl 331
law 4070
subst 3997 5 1 4069 4071
subst 3986 2521 17 3996 4072
mp 4053 1277 1277
intro 4074
intro 4075
mp 4055 1277 4076
intro 4077
dne 4078
subst 3984 331 17 4073 4079
mp 3983 1277 4080
intro 4081
gen 4082
mp 3924 3982 4083
intro 4084
dne 4085
mp 37 1277 4086
intro 4087
gen 4088
mp 3835 3918 4089
intro 4090
dne 4091
intro 4092
intro 4093
gen 4094
gen 4095
intro 4096
gen 4097
mp 3786 3829 4098
gen 4099
mp 1150 3756 4100
intro 4101
imp 3835 89
= 112 2521
imp 4104 89
imp 3873 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
* 736 17
s 4111
= 7 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 5
= 112 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
all 4126
= 330 264
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 262 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
all 4137
spec 518 5 1277
spec 4138 1 4139
spec 516 112 4140
= 127 1565
imp 4142 89
imp 3973 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
spec 4146 1 1277
= 127 244
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 242 4154
imp 4155 89
= 252 264
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 262 4161
imp 4162 89
= 252 284
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 282 4168
imp 4169 89
imp 4163 4170
imp 1201 4171
all 4172
all 4173
= 169 1206
imp 4175 89
all 4176
imp 4177 89
+ 1211 17
= 127 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 4174 4187
imp 4188 89
imp 4189 89
imp 4156 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
spec 3871 17 1277
* 51 17
s 4197
= 217 4198
imp 4199 89
all 4200
imp 4201 89
* 1 4198
+ 4203 51
= 112 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4202 4209
imp 4210 89
* 276 127
s 4212
= 1065 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 1063
= 330 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 899 4226
imp 1062 4227
all 4228
all 4229
imp 4230 4126
imp 4231 89
imp 4232 89
imp 4211 4233
imp 4234 89
spec 4193 5 1277
mp 4211 1277 1277
= 297 1730
imp 4238 89
all 4239
imp 4240 89
= 7 562
imp 4242 89
all 4243
imp 4244 89
* 1 562
+ 4246 5
= 252 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
s 296
* 4255 330
s 4256
= 275 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 273
= 252 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4254 4270
imp 4241 4271
* 276 252
s 4273
= 2141 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 2139
= 696 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 705 4287
imp 1817 4288
all 4289
spec 4290 5 1277
spec 4272 1 4291
= 1403 1644
imp 4293 89
all 4294
imp 4295 89
= 297 843
imp 4297 89
all 4298
imp 4299 89
= 297 5
imp 4301 89
all 4302
imp 4303 89
imp 1561 4304
imp 4300 4305
= 735 17
imp 4307 89
all 4308
imp 4309 89
= 735 5
imp 4311 89
all 4312
imp 4313 89
imp 108 4314
imp 4310 4315
all 4316
spec 125 6 1277
spec 4317 252 4318
spec 4306 940 4319
mp 1062 4320 1277
spec 102 252 1277
mp 4296 4321 4322
mp 1648 4292 4323
mp 899 4324 1277
intro 4325
intro 4326
gen 4327
gen 4328
mp 4230 1277 4329
mp 4125 4330 1277
intro 4331
mp 4232 4237 4332
intro 4333
mp 4235 4236 4334
intro 4335
mp 4195 4196 4336
intro 4337
mp 3873 1277 4338
* 1656 17
s 4340
= 990 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 988
= 112 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
= 735 4341
imp 4355 89
all 4356
imp 4357 89
+ 4346 127
= 112 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
* 1738 112
s 4367
= 1573 4368
imp 4369 89
all 4370
imp 4371 89
* 1 4368
+ 4373 330
= 127 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
= 7 4368
imp 4382 89
all 4383
imp 4384 89
+ 4373 5
= 127 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
imp 4393 3984
imp 4381 4394
* 1838 127
s 4396
= 169 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 17
= 330 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
= 7 4397
imp 4411 89
all 4412
imp 4413 89
+ 4402 5
= 330 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 104
imp 4410 4423
all 4424
= 169 562
imp 4426 89
all 4427
imp 4428 89
+ 4246 17
= 252 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4254 104
imp 4437 4438
all 4439
all 4440
= 696 640
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 638 4446
imp 4447 89
= 696 789
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 788 4453
imp 4454 89
imp 4455 104
imp 4448 4456
all 4457
all 4458
all 4459
spec 802 17 1277
spec 4460 5 4461
spec 4441 298 4462
spec 4425 112 4463
spec 4395 2521 4464
mp 4366 4465 1277
= 1573 736
imp 4467 89
all 4468
imp 4469 89
= 2847 940
imp 4471 89
all 4472
imp 4473 89
* 940 112
s 4475
= 7 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 5
= 127 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
= 912 4368
imp 4490 89
all 4491
imp 4492 89
+ 4373 910
= 127 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4489 4501
imp 4474 4502
imp 1648 4227
all 4504
spec 4505 127 1277
spec 4503 1 4506
spec 92 298 1277
mp 4470 4507 4508
mp 4125 4509 1277
mp 4354 4466 4510
mp 4104 4339 4511
intro 4512
mp 4107 4149 4513
intro 4514
mp 4148 1277 4515
intro 4516
gen 4517
mp 4127 4141 4518
intro 4519
dne 4520
intro 4521
mp 1046 1277 1277
intro 4523
intro 4524
mp 1048 1277 4525
intro 4526
dne 4527
mp 1046 4522 4528
intro 4529
mp 947 1277 1277
intro 4531
intro 4532
mp 1048 1277 4533
intro 4534
dne 4535
mp 947 4530 4536
intro 4537
mp 1049 1277 1277
intro 4539
intro 4540
mp 1051 1277 4541
intro 4542
dne 4543
mp 1049 4538 4544
intro 4545
mp 251 1277 1277
intro 4547
intro 4548
mp 1051 1277 4549
intro 4550
dne 4551
mp 251 4546 4552
intro 4553
mp 1052 4554 1277
mp 4110 1277 4555
intro 4556
gen 4557
mp 1054 1277 4558
intro 4559
dne 4560
mp 4103 1277 4561
intro 4562
gen 4563
mp 1057 1277 4564
intro 4565
dne 4566
intro 4567
gen 4568
gen 4569
gen 4570
mp 1120 4102 4571
intro 4572
= 5 51
= 17 51
= 735 4198
imp 4576 89
all 4577
imp 4578 89
+ 4203 127
= 112 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4579 4585
imp 4586 89
= 7 4198
imp 4588 89
all 4589
imp 4590 89
+ 4203 5
= 112 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
= 112 1
imp 4599 4600
imp 4587 4601
* 51 112
s 4603
= 169 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 17
= 127 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
= 7 4604
imp 4618 89
all 4619
imp 4620 89
+ 4609 5
= 127 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4621 4627
imp 4628 89
imp 4629 104
imp 4617 4630
all 4631
= 252 640
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 638 4637
imp 4638 89
= 252 789
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 788 4644
imp 4645 89
imp 4646 104
imp 4639 4647
all 4648
all 4649
all 4650
spec 802 5 1277
spec 4651 1 4652
spec 800 0 4653
spec 4632 17 4654
spec 4602 51 4655
mp 1018 4656 1277
mp 251 4657 1277
intro 4658
mp 1018 1277 1277
intro 4660
intro 4661
mp 1020 1277 4662
intro 4663
dne 4664
mp 1018 4659 4665
intro 4666
mp 1006 1277 1277
intro 4668
intro 4669
mp 1020 1277 4670
intro 4671
dne 4672
mp 1006 4667 4673
intro 4674
mp 1021 1277 1277
intro 4676
intro 4677
mp 1023 1277 4678
intro 4679
dne 4680
mp 1021 4675 4681
intro 4682
mp 1023 1277 4549
intro 4684
dne 4685
mp 251 4683 4686
intro 4687
mp 1024 4688 1277
mp 4575 1277 4689
intro 4690
gen 4691
mp 1026 1277 4692
intro 4693
dne 4694
mp 4574 1277 4695
intro 4696
gen 4697
mp 1029 1277 4698
intro 4699
dne 4700
intro 4701
gen 4702
gen 4703
mp 1034 4573 4704
intro 4705
imp 1058 89
all 4707
imp 4708 89
imp 985 4709
all 4710
imp 1030 89
all 4712
imp 4713 89
ind 985
spec 4712 51 1277
spec 425 1 1277
mp 425 4716 4717
intro 4718
mp 4714 4715 4719
imp 2486 89
all 4721
imp 4722 89
* 1 17
spec 4721 4724 1277
* 112 252
s 4726
+ 4727 1
= 4728 1658
imp 4729 89
all 4730
imp 4731 89
+ 1663 4726
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 2462 4741
imp 4742 89
imp 4743 89
imp 251 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 1108 4752
* 112 696
s 4754
+ 4755 1
= 4756 953
imp 4757 89
all 4758
imp 4759 89
+ 958 4754
= 17 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 4768 89
imp 2509 4769
imp 4770 89
imp 4771 89
imp 251 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 325 4780
all 4781
spec 981 17 1277
spec 4782 5 4783
spec 4753 1 4784
mp 939 4785 1277
mp 978 4725 4786
intro 4787
mp 4723 1277 4788
intro 4789
gen 4790
mp 984 1277 4791
intro 4792
dne 4793
intro 4794
gen 4795
mp 4711 4720 4796
gen 4797
mp 987 4706 4798
intro 4799
* 127 252
s 4801
+ 4802 1
= 4803 1658
imp 4804 89
all 4805
imp 4806 89
+ 1663 4801
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
imp 2462 4816
imp 4817 89
imp 4818 89
imp 251 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
* 330 696
s 4828
+ 4829 1
= 4830 1740
imp 4831 89
all 4832
imp 4833 89
+ 1745 4828
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 3838 4843
imp 4844 89
imp 4845 89
imp 251 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
= 7 559
imp 4855 89
all 4856
imp 4857 89
* 1 559
+ 4859 5
= 252 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4867 271
imp 1734 4868
all 4869
all 4870
imp 4871 89
imp 4842 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 705 271
imp 1817 4880
all 4881
all 4882
imp 4883 89
imp 3950 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
* 17 127
= 272 845
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 842 4898
imp 4899 89
imp 4900 271
imp 256 4901
all 4902
all 4903
imp 4904 89
imp 313 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
all 4913
all 4914
spec 868 5 1277
spec 4915 1 4916
spec 866 296 4917
spec 4892 4893 4918
* 252 843
s 4920
+ 4921 1
= 4922 1840
imp 4923 89
all 4924
imp 4925 89
+ 1845 4920
= 17 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
imp 4934 89
imp 3938 4935
imp 4936 89
imp 4937 89
imp 251 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
s 1652
= 169 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 1295
all 4952
all 4953
* 696 272
s 4955
+ 4956 1
s 1730
* 4958 5
s 4959
= 4957 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 4955
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 89
imp 4954 4974
imp 4975 89
imp 4976 89
imp 251 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
= 112 244
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 242 4990
imp 4991 89
= 330 2146
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 2145 4997
imp 4998 89
imp 4134 4999
imp 1817 5000
all 5001
all 5002
= 112 4927
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 4926 5008
imp 5009 89
imp 5010 89
imp 5003 5011
imp 5012 89
imp 5013 89
imp 4992 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
spec 4983 5 1277
spec 5017 1 1277
= 217 4604
imp 5022 89
all 5023
imp 5024 89
+ 4609 51
= 127 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
= 372 940
imp 5034 89
all 5035
imp 5036 89
= 372 1644
imp 5038 89
all 5039
imp 5040 89
* 51 127
s 5042
= 7 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 5
= 330 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 4599
imp 5041 5057
spec 4870 0 1277
spec 5058 51 5059
spec 430 330 1277
mp 5037 5060 5061
mp 5033 5062 1277
mp 251 1277 5063
= 5 696
imp 5065 89
* 276 330
s 5067
= 275 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 273
= 252 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
+ 276 1
= 5082 1730
imp 5083 89
all 5084
imp 5085 89
+ 4255 1
= 5087 1813
imp 5088 89
all 5089
imp 5090 89
* 4255 252
s 5092
= 7 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 5
= 696 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
* 4255 127
s 5107
= 7 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 5
= 330 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
imp 5106 5121
imp 5091 5122
* 1 843
imp 852 4867
imp 4951 5125
all 5126
spec 5127 6 1277
spec 5123 5124 5128
= 5087 6
imp 5130 89
all 5131
imp 5132 89
imp 4304 5133
spec 175 6 1277
spec 5134 696 5135
mp 1201 5136 1277
mp 5086 5129 5137
= 297 272
imp 5139 89
all 5140
imp 5141 89
* 296 252
s 5143
= 7 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 5
= 696 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
= 2141 5093
imp 5158 89
all 5159
imp 5160 89
+ 5098 2139
= 696 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5157 5169
imp 5142 5170
* 276 696
s 5172
= 1282 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 1280
= 843 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 852 5186
imp 1769 5187
all 5188
spec 5189 5 1277
spec 5171 1 5190
mp 1201 5191 1277
all 5127
s 1279
= 169 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 885
all 5199
all 5200
= 297 1813
imp 5202 89
all 5203
imp 5204 89
imp 796 5157
imp 5205 5206
imp 5201 5207
s 1368
= 169 5209
imp 5210 89
all 5211
imp 5212 89
* 168 272
s 5214
= 7 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 5
= 1652 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 852
imp 5213 5229
all 5230
all 5231
imp 4867 852
imp 4951 5233
imp 5232 5234
all 5235
* 168 1652
s 5237
= 7 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 5
= 1279 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 5251 884
imp 689 5252
all 5253
all 5254
imp 705 884
imp 892 5256
imp 5255 5257
all 5258
all 5259
* 168 1279
s 5261
= 7 5262
imp 5263 89
all 5264
imp 5265 89
* 1 5262
+ 5267 5
= 1368 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5266 5273
imp 5274 89
= 1652 698
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 695 5280
imp 5281 89
imp 5275 5282
imp 689 5283
all 5284
all 5285
= 843 815
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 813 5291
imp 5292 89
imp 5293 5228
imp 892 5294
imp 5286 5295
all 5296
all 5297
all 5298
* 168 1368
s 5300
= 7 5301
imp 5302 89
all 5303
imp 5304 89
* 1 5301
+ 5306 5
= 1443 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
imp 5314 705
imp 689 5315
all 5316
all 5317
imp 899 5251
imp 892 5319
imp 5318 5320
all 5321
all 5322
all 5323
all 5324
= 1818 877
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 875 5330
imp 5331 89
imp 5332 705
imp 689 5333
all 5334
all 5335
= 1368 698
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 695 5341
imp 5342 89
imp 899 5343
imp 892 5344
imp 5336 5345
all 5346
all 5347
all 5348
all 5349
all 5350
spec 908 330 1277
spec 5351 127 5352
spec 5325 112 5353
spec 5299 17 5354
spec 5260 1644 5355
spec 5236 5 5356
spec 5208 1 5357
mp 5193 5358 1277
mp 1734 5359 1277
mp 271 5360 1277
mp 4867 5192 5361
mp 5081 5138 5362
intro 5363
= 25 843
imp 5365 89
all 5366
imp 5367 89
imp 3816 89
imp 5369 4304
imp 121 5370
spec 210 5 1277
spec 5371 696 5372
= 297 6
imp 5374 89
all 5375
imp 5376 89
imp 5377 121
spec 458 5 1277
spec 5378 696 5379
mp 1734 5380 1277
mp 5368 5373 5381
mp 5066 5382 1277
mp 1201 5364 5383
mp 291 1277 5384
intro 5385
* 17 1652
s 5387
+ 5388 1
s 6
* 5390 127
s 5391
= 5389 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 5387
= 330 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
subst 2535 5 696 1277 2543
s 1813
* 5407 127
s 5408
= 2141 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 2139
= 330 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
* 1730 112
s 5423
= 7 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 5
= 127 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
+ 1644 1
= 5438 5424
imp 5439 89
all 5440
imp 5441 89
+ 5429 696
= 127 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
+ 1730 1
* 1813 127
s 5452
= 5451 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 843
= 330 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
= 7 5453
imp 5467 89
all 5468
imp 5469 89
+ 5458 5
= 330 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
= 696 1
imp 5478 5479
imp 5466 5480
* 4947 330
s 5482
= 169 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 17
= 252 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
= 7 5483
imp 5497 89
all 5498
imp 5499 89
+ 5488 5
= 252 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5508 104
imp 5496 5509
all 5510
= 169 5144
imp 5512 89
all 5513
imp 5514 89
+ 5149 17
= 696 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5522 89
imp 5157 104
imp 5523 5524
all 5525
all 5526
= 843 640
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 638 5532
imp 5533 89
= 843 789
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 788 5539
imp 5540 89
imp 5541 104
imp 5534 5542
all 5543
all 5544
all 5545
spec 802 112 1277
spec 5546 17 5547
spec 5527 696 5548
spec 5511 252 5549
spec 5481 1 5550
* 1730 330
s 5552
= 5438 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 696
= 252 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
= 5451 1730
imp 5567 89
all 5568
imp 5569 89
+ 1813 1
= 5571 1813
imp 5572 89
all 5573
imp 5574 89
* 1813 252
s 5576
= 7 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 5
= 696 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 5478
imp 5575 5591
spec 5127 696 1277
spec 5592 252 5593
spec 92 1644 1277
mp 5570 5594 5595
mp 5566 5596 1277
mp 5450 5551 5597
= 169 603
imp 5599 89
all 5600
imp 5601 89
* 1 603
+ 5603 17
= 330 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
subst 5611 5 696 1277 1277
mp 5437 5598 5612
subst 5422 252 1 5613 1277
subst 5405 696 5 5406 5614
mp 291 1277 5615
intro 5616
mp 5066 5386 5617
intro 5618
dne 5619
intro 5620
intro 5621
gen 5622
gen 5623
mp 3838 1277 5624
mp 4842 5625 1277
intro 5626
mp 4845 5064 5627
intro 5628
mp 4848 5021 5629
intro 5630
mp 5019 5020 5631
intro 5632
intro 5633
mp 4871 1277 1277
intro 5635
intro 5636
mp 4873 1277 5637
intro 5638
dne 5639
mp 4871 5634 5640
intro 5641
mp 4842 1277 1277
intro 5643
intro 5644
mp 4873 1277 5645
intro 5646
dne 5647
mp 4842 5642 5648
intro 5649
mp 4874 5650 1277
mp 4985 1277 5651
intro 5652
gen 5653
mp 4876 1277 5654
intro 5655
dne 5656
mp 4946 1277 5657
intro 5658
gen 5659
mp 4879 4919 5660
intro 5661
dne 5662
intro 5663
mp 313 1277 1277
intro 5665
intro 5666
mp 929 1277 5667
intro 5668
dne 5669
mp 313 5664 5670
intro 5671
mp 928 1277 1277
intro 5673
intro 5674
mp 929 1277 5675
intro 5676
dne 5677
mp 928 5672 5678
intro 5679
mp 930 1277 1277
intro 5681
intro 5682
mp 932 1277 5683
intro 5684
dne 5685
mp 930 5680 5686
intro 5687
mp 932 1277 4549
intro 5689
dne 5690
mp 251 5688 5691
intro 5692
mp 933 5693 1277
mp 4854 1277 5694
intro 5695
gen 5696
mp 935 1277 5697
intro 5698
dne 5699
mp 4827 1277 5700
intro 5701
gen 5702
mp 938 1277 5703
intro 5704
dne 5705
intro 5706
gen 5707
gen 5708
gen 5709
mp 982 4800 5710
intro 5711
* 296 696
s 5713
= 7 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 5
= 843 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
all 5728
imp 884 89
all 5730
imp 5731 89
= 1652 264
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 262 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
all 5742
spec 518 252 1277
spec 5743 330 5744
spec 5732 5 5745
= 169 5714
imp 5747 89
all 5748
imp 5749 89
+ 5719 17
= 843 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5750 5756
imp 5757 89
* 298 843
s 5759
= 7 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 5
= 272 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
* 298 252
s 5774
= 169 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 17
= 696 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
= 7 5775
imp 5789 89
all 5790
imp 5791 89
+ 5780 5
= 696 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
imp 5800 104
imp 5788 5801
* 736 696
s 5803
= 169 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 17
= 843 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
= 7 5804
imp 5818 89
all 5819
imp 5820 89
+ 5809 5
= 843 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 104
imp 5817 5830
all 5831
* 296 843
s 5833
= 169 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 17
= 272 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
= 7 5834
imp 5848 89
all 5849
imp 5850 89
+ 5839 5
= 272 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 5859 104
imp 5847 5860
all 5861
all 5862
= 1652 640
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 638 5868
imp 5869 89
= 1652 789
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 788 5875
imp 5876 89
imp 5877 104
imp 5870 5878
all 5879
all 5880
all 5881
spec 802 330 1277
spec 5882 127 5883
spec 5863 17 5884
spec 5832 1 5885
spec 5802 5 5886
= 297 127
imp 5888 89
all 5889
imp 5890 89
= 735 330
imp 5892 89
all 5893
imp 5894 89
imp 5773 5800
imp 5895 5896
imp 256 5229
all 5898
spec 5899 17 1277
spec 5897 1 5900
mp 5891 5901 1277
mp 5727 5902 1277
mp 4254 5887 5903
mp 4437 5904 1277
subst 5773 1 5 5905 1277
mp 5758 1277 5906
intro 5907
gen 5908
mp 5729 5746 5909
intro 5910
dne 5911
intro 5912
intro 5913
intro 5914
gen 5915
gen 5916
gen 5917
gen 5918
gen 5919
gen 5920
gen 5921
mp 909 5712 5922
intro 5923
imp 546 467
imp 376 5925
all 5926
+ 330 17
+ 5928 1
= 5929 5
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 89
imp 376 5937
imp 5938 89
imp 5939 89
all 5940
+ 252 112
+ 5942 1
= 5943 5
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 470 5948
imp 5949 89
imp 5950 89
imp 376 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
spec 480 113 1277
spec 5956 5 5957
imp 884 271
imp 1062 5959
all 5960
all 5961
imp 5962 89
imp 1132 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 852 822
imp 256 5972
all 5973
all 5974
imp 5975 89
all 5976
imp 1970 467
imp 376 5978
all 5979
imp 884 822
imp 1062 5981
all 5982
all 5983
imp 5984 89
all 5985
imp 5986 89
imp 2131 5987
imp 5980 5988
imp 376 5989
imp 5228 822
imp 689 5991
all 5992
all 5993
imp 5994 89
all 5995
imp 5996 89
imp 1550 5997
imp 470 5998
imp 376 5999
all 6000
= 1279 698
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 695 6006
imp 6007 89
imp 6008 822
imp 689 6009
all 6010
all 6011
imp 6012 89
all 6013
imp 6014 89
imp 1561 6015
imp 470 6016
imp 376 6017
all 6018
all 6019
spec 835 127 1277
spec 6020 112 6021
spec 6001 17 6022
spec 5990 1 6023
mp 376 6024 1277
mp 5927 6025 1277
= 1333 5928
imp 6027 89
all 6028
imp 6029 89
= 1314 5942
imp 6031 89
all 6032
imp 6033 89
imp 5947 2131
imp 6034 6035
= 1403 17
imp 6037 89
all 6038
imp 6039 89
imp 108 1550
imp 6040 6041
all 6042
spec 125 127 1277
spec 6043 3516 6044
spec 6036 1 6045
= 3516 3516
spec 6028 5 1277
refl 3516
law 6049
mp 6047 6048 6050
intro 6051
mp 6030 6046 6052
mp 5933 6053 1277
mp 1512 6026 6054
imp 5228 271
imp 1201 6056
all 6057
all 6058
imp 6059 89
imp 1585 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
* 736 112
s 6069
= 735 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 127
= 5 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
= 127 4860
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 4858 6088
imp 6089 89
= 112 4860
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 4858 6095
imp 6096 89
imp 6090 6097
imp 1062 6098
all 6099
all 6100
imp 6101 89
imp 6083 6102
imp 6103 89
imp 6104 89
all 6105
imp 1970 594
imp 376 6107
all 6108
= 8 252
imp 6110 89
all 6111
imp 6112 89
imp 6113 675
imp 376 6114
all 6115
* 940 127
s 6117
= 169 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 17
= 5 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
= 330 698
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 695 6136
imp 6137 89
imp 6138 712
imp 1201 6139
all 6140
all 6141
imp 6142 89
imp 6131 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 463 6148
imp 6116 6149
imp 671 6150
imp 463 550
imp 376 6152
all 6153
= 5 4430
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 4429 6159
imp 6160 89
= 252 845
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 842 6166
imp 6167 89
= 112 845
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 842 6173
imp 6174 89
imp 6168 6175
imp 689 6176
all 6177
all 6178
imp 6179 89
imp 6161 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 546 6185
imp 6154 6186
imp 542 6187
all 6188
spec 728 1 1277
spec 727 5 6190
spec 6189 112 6191
spec 6151 17 6192
mp 435 6193 1277
mp 6109 6194 1277
= 5943 17
imp 6196 89
all 6197
imp 6198 89
= 113 5942
imp 6200 89
all 6201
imp 6202 89
+ 696 127
= 128 6204
imp 6205 89
all 6206
imp 6207 89
+ 6204 1
= 6209 5
imp 6210 89
all 6211
imp 6212 89
imp 6213 807
imp 6208 6214
imp 108 1512
imp 1527 6216
all 6217
spec 125 17 1277
spec 6218 5928 6219
spec 6215 5 6220
+ 17 330
= 6222 5928
spec 6201 330 1277
spec 3464 330 3465
mp 6223 6224 6225
intro 6226
mp 6203 6221 6227
mp 6199 6228 1277
mp 117 6195 6229
= 2847 1692
imp 6231 89
all 6232
imp 6233 89
+ 1697 252
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 5251 271
imp 1687 6243
all 6244
all 6245
imp 6246 89
imp 6242 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
spec 6253 1 1277
imp 884 6097
imp 1062 6257
all 6258
all 6259
imp 6260 89
imp 6083 6261
imp 6262 89
spec 6063 17 1277
mp 6083 1277 1277
= 330 5150
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 5148 6270
imp 6271 89
= 127 5150
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 5148 6277
imp 6278 89
imp 6272 6279
imp 4300 6280
= 330 845
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 842 6286
imp 6287 89
imp 6168 6288
imp 1687 6289
all 6290
spec 6291 5 1277
spec 6281 1 6292
mp 1062 6293 1277
* 296 272
s 6295
= 7 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 5
= 1652 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6309 6272
imp 4300 6310
imp 5251 6168
imp 1687 6312
all 6313
spec 6314 5 1277
spec 6311 1 6315
mp 1062 6316 1277
mp 884 6317 1277
mp 6090 6294 6318
intro 6319
intro 6320
gen 6321
gen 6322
mp 6260 6265 6323
intro 6324
mp 6263 6264 6325
intro 6326
mp 6065 6256 6327
intro 6328
intro 6329
mp 6101 1277 1277
intro 6331
intro 6332
mp 6103 1277 6333
intro 6334
dne 6335
mp 6101 6330 6336
intro 6337
intro 6265
intro 6339
mp 6103 1277 6340
intro 6341
dne 6342
mp 6083 6338 6343
intro 6344
mp 6104 6345 1277
mp 6255 1277 6346
intro 6347
gen 6348
mp 6106 6230 6349
intro 6350
dne 6351
mp 6068 1277 6352
intro 6353
gen 6354
mp 5977 6055 6355
intro 6356
dne 6357
intro 6358
mp 5933 1277 1277
intro 6360
intro 6361
mp 5935 1277 6362
intro 6363
dne 6364
mp 5933 6359 6365
intro 6366
mp 5927 1277 1277
intro 6368
intro 6369
mp 5935 1277 6370
intro 6371
dne 6372
mp 5927 6367 6373
intro 6374
mp 5936 1277 1277
intro 6376
intro 6377
mp 5938 1277 6378
intro 6379
dne 6380
mp 5936 6375 6381
intro 6382
mp 376 1277 1277
intro 6384
intro 6385
mp 5938 1277 6386
intro 6387
dne 6388
mp 376 6383 6389
intro 6390
mp 5939 6391 1277
mp 5971 1277 6392
intro 6393
gen 6394
mp 5941 5958 6395
intro 6396
dne 6397
gen 6398
gen 6399
gen 6400
gen 6401
mp 869 5924 6402
intro 6403
imp 852 6097
imp 1631 6405
all 6406
all 6407
imp 6408 89
all 6409
imp 6410 89
imp 463 6411
all 6412
= 25 17
imp 6414 89
all 6415
imp 6416 89
spec 6412 5 1277
spec 92 5 1277
mp 6417 6418 6419
intro 6420
= 169 298
imp 6422 89
all 6423
imp 6424 89
imp 6425 6405
all 6426
all 6427
imp 6428 89
all 6429
imp 6430 89
imp 601 6431
imp 6412 6432
all 6433
= 2 17
imp 6435 89
all 6436
imp 6437 89
imp 395 823
all 6439
all 6440
imp 6441 89
all 6442
imp 6443 89
imp 6438 6444
ind 6412
= 0 264
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 262 6451
imp 6452 89
imp 4867 6453
imp 395 6454
all 6455
all 6456
spec 6442 0 1277
= 169 17
imp 6459 89
all 6460
imp 6461 89
spec 181 5 1277
= 297 0
imp 6464 89
all 6465
imp 6466 89
imp 97 4304
imp 6467 6468
spec 4317 0 4318
spec 6469 5 6470
mp 395 6471 1277
spec 97 5 1277
mp 6438 6472 6473
mp 6462 6463 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
mp 6457 6458 6481
intro 6482
intro 6483
mp 6445 6446 6484
mp 463 1277 1277
= 169 736
imp 6487 89
all 6488
imp 6489 89
imp 884 712
imp 6490 6491
all 6492
all 6493
imp 6494 89
all 6495
imp 6496 89
imp 5157 89
all 6498
imp 852 89
all 6500
imp 6501 89
= 272 264
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 262 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
all 6512
spec 518 330 1277
spec 6513 127 6514
spec 6502 5 6515
imp 5228 6175
imp 944 6517
all 6518
all 6519
imp 6520 89
all 6521
imp 6522 89
* 298 330
s 6524
= 169 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 17
= 5 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6288 6175
imp 256 6539
all 6540
all 6541
imp 6542 89
imp 6538 6543
imp 6544 89
imp 6545 89
all 6546
= 59 252
imp 6548 89
all 6549
imp 6550 89
imp 1970 6551
imp 376 6552
all 6553
* 736 252
s 6555
= 169 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 17
= 5 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
= 252 877
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 875 6574
imp 6575 89
= 112 877
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 875 6581
imp 6582 89
imp 6576 6583
imp 1062 6584
all 6585
all 6586
imp 6587 89
imp 6569 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 1970 6593
imp 6554 6594
imp 1262 6595
= 372 252
imp 6597 89
all 6598
imp 6599 89
= 59 696
imp 6601 89
all 6602
imp 6603 89
imp 463 6604
imp 376 6605
all 6606
= 5 5751
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 5750 6612
imp 6613 89
= 696 5221
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 5219 6619
imp 6620 89
= 112 5221
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 5219 6626
imp 6627 89
imp 6621 6628
imp 689 6629
all 6630
all 6631
imp 6632 89
imp 6614 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6113 6638
imp 6607 6639
imp 6600 6640
all 6641
= 843 698
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 695 6647
imp 6648 89
imp 6649 712
imp 689 6650
all 6651
all 6652
imp 6653 89
imp 685 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 463 6659
imp 678 6660
imp 671 6661
all 6662
all 6663
spec 728 5 1277
spec 6664 112 6665
spec 6642 17 6666
spec 6596 1 6667
mp 542 6668 1277
= 8 696
imp 6670 89
all 6671
imp 6672 89
imp 6673 6551
imp 376 6674
spec 6675 1 1277
mp 376 6676 1277
= 128 252
imp 6678 89
all 6679
imp 6680 89
= 25 330
imp 6682 89
all 6683
imp 6684 89
imp 1512 108
imp 6685 6686
spec 125 1 1277
spec 124 112 6688
spec 6687 330 6689
mp 546 6690 1277
mp 6681 6691 1277
mp 6113 6677 6692
intro 6693
intro 6694
gen 6695
mp 553 6669 6696
= 1403 127
imp 6698 89
all 6699
imp 6700 89
imp 1561 108
imp 5368 6702
spec 124 252 6688
spec 6703 112 6704
* 298 696
s 6706
= 7 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 5
= 843 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 8 843
imp 6721 89
all 6722
imp 6723 89
imp 6720 6724
= 8 272
imp 6726 89
all 6727
imp 6728 89
imp 884 6729
all 6730
= 8 1652
imp 6732 89
all 6733
imp 6734 89
imp 5739 6735
all 6736
all 6737
spec 733 252 1277
spec 6738 330 6739
spec 6731 17 6740
spec 6725 1 6741
mp 5157 6742 1277
mp 6673 6705 6743
mp 6701 6744 1277
mp 546 6697 6745
imp 5251 6583
imp 1648 6747
all 6748
all 6749
imp 6750 89
all 6751
imp 6752 89
spec 6751 1 1277
= 5 330
imp 6755 89
= 297 696
imp 6757 89
all 6758
imp 6759 89
= 252 5852
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 5851 6765
imp 6766 89
= 127 5852
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 5851 6772
imp 6773 89
imp 6767 6774
imp 6760 6775
= 330 5221
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 5219 6781
imp 6782 89
imp 6621 6783
imp 1201 6784
all 6785
spec 6786 5 1277
spec 6776 1 6787
mp 256 6788 1277
* 296 1652
s 6790
= 7 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 5
= 1279 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
imp 6804 6767
imp 6760 6805
imp 5275 6621
imp 1201 6807
all 6808
spec 6809 5 1277
spec 6806 1 6810
mp 256 6811 1277
mp 5228 6812 1277
mp 6288 6789 6813
intro 6814
= 25 252
imp 6816 89
all 6817
imp 6818 89
spec 5371 330 5372
spec 5378 330 5379
mp 944 6821 1277
mp 6819 6820 6822
mp 6756 6823 1277
mp 256 6815 6824
mp 6175 1277 6825
intro 6826
* 6 843
s 6828
= 169 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 17
= 127 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
subst 2535 5 330 1277 2543
* 940 272
s 6844
= 7 6845
imp 6846 89
all 6847
imp 6848 89
* 1 6845
+ 6850 5
= 1652 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6849 6856
imp 6857 89
* 1644 843
s 6859
= 7 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 5
= 127 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 735 6845
imp 6874 89
all 6875
imp 6876 89
+ 6850 127
= 1652 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6877 6883
imp 6884 89
* 1644 1652
s 6886
= 1573 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 330
= 1279 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
= 7 6887
imp 6901 89
all 6902
imp 6903 89
+ 6892 5
= 1279 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 3984
imp 6900 6913
* 1730 1279
s 6915
= 169 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 17
= 1368 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
= 7 6916
imp 6930 89
all 6931
imp 6932 89
+ 6921 5
= 1368 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 104
imp 6929 6942
all 6943
* 296 1368
s 6945
= 169 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 17
= 1443 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
= 7 6946
imp 6960 89
all 6961
imp 6962 89
+ 6951 5
= 1443 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 104
imp 6959 6972
all 6973
all 6974
= 1818 640
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 638 6980
imp 6981 89
= 1818 789
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 788 6987
imp 6988 89
imp 6989 104
imp 6982 6990
all 6991
all 6992
all 6993
spec 802 272 1277
spec 6994 843 6995
spec 6975 330 6996
spec 6944 112 6997
spec 6914 1 6998
mp 6885 6999 1277
mp 6858 7000 1277
subst 6873 112 1 7001 1277
intro 7002
* 6 1652
s 7004
= 169 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 17
= 1279 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
= 1 252
refl 330
law 7020
subst 7019 330 5 6843 7021
subst 7018 5 330 7022 1277
mp 6858 7003 7023
subst 6842 330 5 6843 7024
mp 6175 1277 7025
intro 7026
mp 6756 6827 7027
intro 7028
dne 7029
intro 7030
intro 7031
gen 7032
gen 7033
mp 6520 6754 7034
intro 7035
intro 7036
mp 6542 1277 1277
intro 7038
intro 7039
mp 6544 1277 7040
intro 7041
dne 7042
mp 6542 7037 7043
intro 7044
mp 6538 1277 1277
intro 7046
intro 7047
mp 6544 1277 7048
intro 7049
dne 7050
mp 6538 7045 7051
intro 7052
mp 6545 7053 1277
mp 6753 1277 7054
intro 7055
gen 7056
mp 6547 6746 7057
intro 7058
dne 7059
mp 6523 1277 7060
intro 7061
gen 7062
mp 6499 6516 7063
intro 7064
dne 7065
mp 6497 1277 7066
intro 7067
gen 7068
mp 6410 6486 7069
intro 7070
dne 7071
intro 7072
= 25 168
imp 7074 89
all 7075
imp 7076 89
imp 186 108
imp 7077 7078
spec 124 193 6688
spec 7079 17 7080
spec 102 1 1277
mp 102 7081 7082
mp 601 7083 1277
mp 463 7073 7084
intro 7085
intro 7086
gen 7087
mp 6434 6485 7088
mp 6413 6421 7089
intro 7090
intro 7091
intro 7092
gen 7093
gen 7094
gen 7095
gen 7096
mp 836 6404 7097
intro 7098
+ 648 5
= 7100 330
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 788 7105
imp 7106 89
+ 648 17
= 7108 330
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 638 7113
imp 7114 89
= 297 6525
imp 7116 89
all 7117
imp 7118 89
* 6525 1
+ 7120 112
= 7121 252
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
= 7 6525
imp 7129 89
all 7130
imp 7131 89
+ 7120 5
= 7133 252
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 3816
imp 7128 7141
* 6556 1
+ 7143 17
= 7144 696
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 6560 7149
imp 7150 89
= 7 6556
imp 7152 89
all 7153
imp 7154 89
+ 7143 5
= 7156 696
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 104
imp 7151 7164
all 7165
= 759 843
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 758 7171
imp 7172 89
= 487 843
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 485 7178
imp 7179 89
imp 7180 104
imp 7173 7181
all 7182
all 7183
spec 778 127 1277
spec 7184 257 7185
spec 7166 5 7186
spec 7142 1 7187
+ 6530 5
= 252 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7132 7194
imp 7195 89
imp 7196 7140
* 691 1
+ 7198 5
= 7199 696
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 695 7204
imp 7205 89
imp 705 7206
all 7207
= 843 264
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 262 7213
imp 7214 89
= 501 843
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 262 7220
imp 7221 89
imp 7215 7222
all 7223
all 7224
spec 783 127 1277
spec 7225 112 7226
spec 7208 17 7227
spec 7197 5 7228
mp 647 7229 1277
mp 7115 7188 7230
spec 7197 1 7228
mp 796 7232 1277
mp 7107 7231 7233
intro 7234
intro 7235
gen 7236
gen 7237
gen 7238
gen 7239
gen 7240
mp 803 7099 7241
intro 7242
mp 262 1277 1277
intro 7244
intro 7245
mp 270 1277 7246
intro 7247
dne 7248
mp 262 1277 7249
mp 268 1277 1277
intro 7251
intro 7252
mp 270 1277 7253
intro 7254
dne 7255
spec 7110 1 1277
* 606 5
+ 7258 17
= 7259 1
= 1 330
refl 127
law 7262
subst 7261 127 264 1277 7263
= 7259 42
= 648 639
spec 66 258 1277
spec 7266 1 7267
refl 501
law 7269
subst 7265 500 263 7268 7270
subst 7260 264 127 7264 7271
mp 502 7257 7272
intro 7273
mp 7112 1277 7274
intro 7275
gen 7276
mp 267 7256 7277
intro 7278
dne 7279
mp 505 7250 7280
intro 7281
intro 7282
gen 7283
gen 7284
gen 7285
gen 7286
mp 784 7243 7287
intro 7288
imp 745 89
all 7290
+ 299 17
= 741 7292
+ 1 127
= 7294 3463
= 127 112
imp 7295 7296
= 3442 13
= 330 5
imp 7298 7299
all 7300
spec 46 112 1277
spec 7301 17 7302
spec 7297 299 7303
+ 4111 127
= 7305 1
= 252 1
* 736 1
+ 7308 112
+ 4111 112
= 7309 7310
imp 463 3816
imp 121 7312
spec 214 5 1277
spec 7313 1 7314
= 297 736
imp 7316 89
all 7317
imp 7318 89
= 735 940
imp 7320 89
all 7321
imp 7322 89
+ 1082 112
= 7324 252
+ 7308 127
= 7326 252
imp 7327 204
imp 7325 7328
imp 7323 7329
= 1573 1644
imp 7331 89
all 7332
imp 7333 89
+ 1205 127
= 7335 696
* 940 1
+ 7337 330
= 7338 696
imp 7339 204
imp 7336 7340
imp 7334 7341
all 7342
= 2847 1730
imp 7344 89
all 7345
imp 7346 89
+ 1691 330
= 7348 843
* 1644 1
+ 7350 17
= 7351 843
imp 7352 204
imp 7349 7353
imp 7347 7354
all 7355
all 7356
= 735 1813
imp 7358 89
all 7359
imp 7360 89
+ 1773 112
= 7362 272
* 1730 1
+ 7364 17
= 7365 272
imp 7366 204
imp 7363 7367
imp 7361 7368
all 7369
all 7370
all 7371
= 741 1652
= 744 1652
imp 7374 204
imp 7373 7375
imp 740 7376
all 7377
all 7378
all 7379
all 7380
spec 753 330 1277
spec 7381 127 7382
spec 7372 17 7383
spec 7357 112 7384
spec 7343 1 7385
spec 7330 5 7386
mp 7319 7387 1277
mp 745 7388 1277
mp 742 7389 1277
mp 108 7315 7390
= 1573 940
imp 7392 89
all 7393
imp 7394 89
= 7305 252
= 7309 252
imp 7397 463
imp 7396 7398
imp 7395 7399
= 2847 1644
imp 7401 89
all 7402
imp 7403 89
+ 1205 330
= 7405 696
+ 7337 127
= 7407 696
imp 7408 204
imp 7406 7409
imp 7404 7410
all 7411
= 5438 1730
imp 7413 89
all 7414
imp 7415 89
+ 1691 252
= 7417 843
imp 7418 7353
imp 7416 7419
all 7420
all 7421
spec 7372 112 7383
spec 7422 17 7423
spec 7412 5 7424
spec 7400 1 7425
mp 740 7426 1277
mp 742 7427 1277
mp 745 7428 1277
mp 204 7391 7429
subst 2535 5 1 7430 2543
subst 2411 1 5 7431 2413
refl 7292
law 7433
subst 7311 5 1 7432 7434
= 1 7324
refl 744
law 7437
subst 7436 744 330 1277 7438
subst 7307 744 7292 7435 7439
subst 7306 330 7292 7440 1277
mp 7293 7304 7441
mp 3983 1277 7442
intro 7443
gen 7444
mp 7291 1277 7445
intro 7446
dne 7447
mp 37 1277 7448
intro 7449
gen 7450
mp 762 1277 7451
intro 7452
dne 7453
intro 7454
mp 770 1277 1277
intro 7456
intro 7457
mp 772 1277 7458
intro 7459
dne 7460
mp 770 7455 7461
intro 7462
mp 485 1277 1277
intro 7464
intro 7465
mp 772 1277 7466
intro 7467
dne 7468
mp 485 7463 7469
intro 7470
mp 773 7471 1277
intro 7472
mp 763 1277 1277
intro 7474
intro 7475
mp 765 1277 7476
intro 7477
dne 7478
mp 763 7473 7479
intro 7480
mp 758 1277 1277
intro 7482
intro 7483
mp 765 1277 7484
intro 7485
dne 7486
mp 758 7481 7487
intro 7488
mp 766 7489 1277
intro 7490
intro 7491
gen 7492
gen 7493
gen 7494
gen 7495
mp 779 7289 7496
intro 7497
s 7305
+ 7499 1
= 7500 7305
imp 7501 89
all 7502
imp 7503 89
spec 181 741 1277
+ 7324 1
= 7506 7305
imp 7507 89
all 7508
imp 7509 89
= 7500 7324
imp 7511 89
all 7512
imp 7513 89
+ 4475 330
s 7515
+ 7516 1
* 940 17
+ 7518 127
= 7517 7519
imp 7520 89
all 7521
imp 7522 89
+ 7519 1
= 7524 5
imp 7525 89
all 7526
imp 7527 89
= 7517 5
imp 7529 89
all 7530
imp 7531 89
imp 7528 7532
imp 7523 7533
* 1644 127
+ 7535 252
s 7536
+ 7537 1
= 7538 17
imp 7539 89
all 7540
imp 7541 89
= 7538 5
imp 7543 89
all 7544
imp 7545 89
imp 108 7546
imp 7542 7547
all 7548
s 741
spec 125 7550 1277
spec 7549 744 7551
spec 7534 741 7552
+ 4111 736
+ 7554 1
= 7555 7324
imp 7556 89
all 7557
imp 7558 89
= 7500 7554
imp 7560 89
all 7561
imp 7562 89
+ 4475 940
= 7517 7564
imp 7565 89
all 7566
imp 7567 89
+ 7564 1
= 7569 5
imp 7570 89
all 7571
imp 7572 89
imp 7573 7532
imp 7568 7574
+ 299 298
spec 7549 7576 7551
spec 7575 744 7577
+ 4111 298
+ 7579 1
= 7580 7554
imp 7581 89
all 7582
imp 7583 89
= 7500 7579
imp 7585 89
all 7586
imp 7587 89
+ 4475 736
= 7517 7589
imp 7590 89
all 7591
imp 7592 89
+ 7589 1
= 7594 5
imp 7595 89
all 7596
imp 7597 89
imp 7598 7532
imp 7593 7599
+ 299 296
spec 7549 7601 7551
spec 7600 7576 7602
= 7550 7601
= 7499 1
imp 7605 7532
spec 110 7550 1277
spec 7606 7601 7607
= 1 7579
addS 299 112
law 7610
refl 7601
law 7612
subst 7609 7601 7550 7611 7613
mp 7604 7608 7614
mp 7588 7603 7615
+ 4111 1
= 7617 4111
imp 7618 89
all 7619
imp 7620 89
+ 4475 1
= 7622 4475
imp 7623 89
all 7624
imp 7625 89
= 1573 5
imp 7627 89
all 7628
imp 7629 89
+ 4475 5
= 7594 7631
imp 7632 89
all 7633
imp 7634 89
imp 7630 7635
imp 7626 7636
+ 7535 1
= 7638 7535
imp 7639 89
all 7640
imp 7641 89
+ 7535 17
+ 7643 1
+ 7535 5
= 7644 7645
imp 7646 89
all 7647
imp 7648 89
imp 108 7649
imp 7642 7650
all 7651
+ 5552 1
= 7653 112
imp 7654 89
all 7655
imp 7656 89
+ 5552 17
+ 7658 1
= 7659 135
imp 7660 89
all 7661
imp 7662 89
imp 108 7663
imp 7657 7664
all 7665
all 7666
spec 144 299 1277
spec 7667 299 7668
spec 7652 296 7669
spec 7637 298 7670
spec 92 299 1277
mp 7621 7671 7672
mp 740 7673 1277
mp 7584 7616 7674
mp 7563 7578 7675
+ 1082 1
= 7677 7324
imp 7678 89
all 7679
imp 7680 89
= 7555 1082
imp 7682 89
all 7683
imp 7684 89
= 7569 7518
imp 7686 89
all 7687
imp 7688 89
+ 7518 1
= 7690 5
imp 7691 89
all 7692
imp 7693 89
imp 7694 7573
imp 7689 7695
+ 7535 1644
+ 7697 1
= 7698 17
imp 7699 89
all 7700
imp 7701 89
= 7698 5
imp 7703 89
all 7704
imp 7705 89
imp 108 7706
imp 7702 7707
all 7708
spec 125 7576 1277
spec 7709 743 7710
spec 7696 744 7711
* 736 168
+ 7713 1
= 7714 1082
imp 7715 89
all 7716
imp 7717 89
= 7555 7713
imp 7719 89
all 7720
imp 7721 89
* 940 296
= 7569 7723
imp 7724 89
all 7725
imp 7726 89
+ 7723 1
= 7728 5
imp 7729 89
all 7730
imp 7731 89
imp 7732 7573
imp 7727 7733
* 298 6
spec 7709 7735 7710
spec 7734 743 7736
= 7576 7735
= 7554 1
imp 7739 7573
spec 110 7576 1277
spec 7740 7735 7741
= 1 7713
mulS 298 5
law 7744
refl 7735
law 7746
subst 7743 7735 7576 7745 7747
mp 7738 7742 7748
mp 7722 7737 7749
= 7728 1205
imp 7751 89
all 7752
imp 7753 89
imp 4304 7754
imp 4474 7755
= 5438 1644
imp 7757 89
all 7758
imp 7759 89
* 1644 17
+ 7761 1
= 7762 1691
imp 7763 89
all 7764
imp 7765 89
imp 108 7766
imp 7760 7767
all 7768
= 5451 112
imp 7770 89
all 7771
imp 7772 89
* 1730 17
+ 7774 1
= 7775 148
imp 7776 89
all 7777
imp 7778 89
imp 108 7779
imp 7773 7780
all 7781
all 7782
spec 157 298 1277
spec 7783 298 7784
spec 7769 6 7785
spec 7756 1 7786
mp 4470 7787 4508
mp 186 7788 1277
mp 7718 7750 7789
mp 7685 7712 7790
= 744 744
spec 7679 17 1277
mp 7792 7793 7438
intro 7794
mp 7681 7791 7795
mp 7559 7676 7796
mp 7514 7553 7797
= 744 741
= 7324 1
imp 7800 7528
spec 110 744 1277
spec 7801 741 7802
= 1 7305
refl 741
law 7805
subst 7804 741 330 1277 7806
subst 7800 330 741 7807 1277
mp 7799 7803 7808
mp 7510 7798 7809
mp 7504 7505 7810
intro 7811
imp 204 89
spec 370 1 1277
spec 369 5 7814
mp 7813 7815 1277
mp 186 7812 7816
intro 7817
dne 7818
intro 7819
intro 7820
intro 7821
gen 7822
gen 7823
gen 7824
gen 7825
gen 7826
gen 7827
mp 754 7498 7828
intro 7829
+ 5 263
= 7831 127
spec 6683 263 1277
* 5 606
+ 17 7834
= 7835 1
= 25 42
spec 15 5 1277
spec 7837 263 7838
subst 7836 264 127 7264 7839
mp 7832 7833 7840
intro 7841
mp 6685 1277 7842
intro 7843
gen 7844
mp 267 7256 7845
intro 7846
dne 7847
intro 7848
gen 7849
gen 7850
gen 7851
gen 7852
mp 734 7830 7853
intro 7854
* 6 330
s 7856
* 7857 1
* 6525 17
s 7859
= 7858 7860
imp 7861 89
all 7862
imp 7863 89
imp 329 7864
all 7865
imp 7866 89
all 7867
imp 204 550
imp 376 7869
all 7870
* 6 252
s 7872
* 7873 1
* 5144 17
s 7875
= 7874 7876
imp 7877 89
all 7878
imp 7879 89
imp 601 7880
all 7881
imp 7882 89
all 7883
imp 7884 89
imp 7871 7885
imp 542 7886
spec 620 17 1277
spec 7887 5 7888
mp 671 7889 1277
mp 678 7890 1277
+ 6530 112
= 5 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7119 7897
imp 7898 89
imp 852 6175
imp 256 7900
all 7901
all 7902
imp 7903 89
imp 7899 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
s 7258
* 605 330
+ 7911 17
* 7910 7912
+ 330 7913
= 7914 640
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 638 7919
imp 7920 89
* 6556 112
s 7922
* 6555 696
+ 7924 127
* 7923 7925
+ 696 7926
= 7927 698
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 695 7932
imp 7933 89
imp 705 7934
imp 689 7935
all 7936
all 7937
imp 7938 89
imp 7921 7939
imp 7940 89
s 500
* 257 127
+ 7943 5
* 7942 7944
+ 127 7945
spec 7907 7946 1277
= 25 605
imp 7948 89
all 7949
imp 7950 89
imp 121 5377
spec 175 5 1277
spec 7952 257 7953
= 128 605
imp 7955 89
all 7956
imp 7957 89
= 25 127
imp 7959 89
all 7960
imp 7961 89
= 113 330
imp 7963 89
all 7964
imp 7965 89
imp 1512 121
imp 7966 7967
= 128 17
imp 7969 89
all 7970
imp 7971 89
imp 108 807
imp 7972 7973
all 7974
spec 125 5 1277
spec 7975 112 7976
spec 7968 257 7977
mp 7962 7978 1277
+ 5042 1
= 7980 605
imp 7981 89
all 7982
imp 7983 89
= 128 5042
imp 7985 89
all 7986
imp 7987 89
* 51 330
= 1333 7989
imp 7990 89
all 7991
imp 7992 89
+ 7989 1
= 7994 5
imp 7995 89
all 7996
imp 7997 89
imp 7998 1512
imp 7993 7999
spec 2134 4603 2135
spec 8000 257 8001
= 112 4603
imp 3984 1512
spec 110 112 1277
spec 8004 4603 8005
= 1 5042
spec 56 112 1277
refl 4603
law 8009
subst 8007 4603 112 8008 8010
mp 8003 8006 8011
mp 7988 8002 8012
= 128 127
imp 8014 89
all 8015
imp 8016 89
= 372 296
imp 8018 89
all 8019
imp 8020 89
= 372 298
imp 8022 89
all 8023
imp 8024 89
= 7994 299
imp 8026 89
all 8027
imp 8028 89
imp 1512 8029
imp 8025 8030
= 372 736
imp 8032 89
all 8033
imp 8034 89
+ 4197 1
= 8036 1082
imp 8037 89
all 8038
imp 8039 89
imp 108 8040
imp 8035 8041
all 8042
= 8036 148
imp 8044 89
all 8045
imp 8046 89
imp 108 8047
imp 671 8048
all 8049
all 8050
spec 157 51 1277
spec 8051 168 8052
spec 8043 112 8053
spec 8031 112 8054
spec 430 17 1277
mp 8021 8055 8056
spec 92 112 1277
mp 8017 8057 8058
mp 7984 8013 8059
mp 7958 7979 8060
mp 7951 7954 8061
mp 638 1277 8062
* 1 7944
+ 8064 127
* 8065 258
+ 8066 5
= 7946 8067
spec 7916 8065 1277
s 648
* 8070 7912
+ 330 8071
* 1 7912
+ 8073 330
* 8074 606
+ 8075 17
= 8072 8076
s 7120
* 6524 252
+ 8079 5
* 8078 8080
+ 252 8081
* 1 8080
+ 8083 252
* 8084 6525
+ 8085 5
= 8082 8086
all 8087
s 7143
* 6555 17
+ 8090 5
* 8089 8091
+ 17 8092
* 1 8091
+ 8094 17
* 8095 6556
+ 8096 5
= 8093 8097
all 8098
all 8099
spec 633 257 1277
spec 8100 127 8101
spec 8088 5 8102
spec 8077 1 8103
mp 8068 8069 8104
intro 8105
mp 7918 8063 8106
intro 8107
mp 7921 1277 8108
= 7198 7926
imp 8110 89
all 8111
imp 8112 89
* 5714 1
= 8114 5
imp 8115 89
all 8116
imp 8117 89
+ 843 5
= 8119 5751
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 5750 8124
imp 8125 89
imp 8118 8126
imp 5758 8127
+ 8079 112
* 7860 8129
= 169 5760
imp 8131 89
all 8132
imp 8133 89
+ 5765 17
= 272 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
* 5760 1
= 8143 5
imp 8144 89
all 8145
imp 8146 89
+ 272 5
= 8148 8135
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8134 8153
imp 8154 89
imp 8147 8155
imp 8142 8156
all 8157
= 169 6296
imp 8159 89
all 8160
imp 8161 89
+ 6301 17
= 1652 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8162 8168
imp 8169 89
* 6296 1
= 8171 5
imp 8172 89
all 8173
imp 8174 89
+ 1652 5
= 8176 8163
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8162 8181
imp 8182 89
imp 8175 8183
imp 8170 8184
all 8185
all 8186
= 1279 640
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 638 8192
imp 8193 89
+ 1279 5
= 8195 640
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 638 8200
imp 8201 89
imp 652 8202
imp 8194 8203
all 8204
all 8205
all 8206
spec 666 252 1277
spec 8207 330 8208
spec 8187 5 8209
spec 8158 1 8210
spec 8128 8130 8211
mp 705 8212 1277
= 7198 7923
imp 8214 89
all 8215
imp 8216 89
* 940 696
s 8218
* 8219 127
s 8220
= 8114 8221
imp 8222 89
all 8223
imp 8224 89
* 8221 5
= 8114 8226
imp 8227 89
all 8228
imp 8229 89
imp 8225 8230
= 8143 17
imp 8232 89
all 8233
imp 8234 89
= 8143 69
imp 8236 89
all 8237
imp 8238 89
imp 8235 8239
all 8240
spec 455 7857 1277
spec 8241 7860 8242
spec 8231 8129 8243
* 6 696
s 8245
* 8246 1
= 8247 8221
imp 8248 89
all 8249
imp 8250 89
imp 1313 8251
spec 8252 5 1277
mp 689 8253 1277
mp 8217 8244 8254
mp 8113 8213 8255
intro 8256
intro 8257
gen 8258
gen 8259
mp 7938 8109 8260
intro 8261
mp 7941 7947 8262
intro 8263
mp 7909 1277 8264
intro 8265
gen 8266
mp 7868 7891 8267
intro 8268
dne 8269
intro 8270
intro 8271
intro 8272
gen 8273
gen 8274
gen 8275
gen 8276
mp 729 7855 8277
intro 8278
mp 638 1277 1277
intro 8280
intro 8281
mp 646 1277 8282
intro 8283
dne 8284
mp 638 1277 8285
mp 644 1277 1277
intro 8287
intro 8288
mp 646 1277 8289
intro 8290
dne 8291
+ 252 17
= 8293 7892
imp 8294 89
all 8295
imp 8296 89
= 7120 17
imp 8298 89
all 8299
+ 696 112
+ 6561 127
= 8301 8302
imp 8303 89
all 8304
imp 8305 89
* 8 6525
+ 8307 112
= 8293 8308
spec 8304 8 1277
* 18 6556
+ 8311 127
= 3463 8312
* 5 6525
+ 8314 112
= 1 696
refl 252
law 8317
subst 8316 252 8315 1277 8318
* 17 6556
+ 8320 127
+ 8321 1
= 8322 8312
* 6556 5
= 1 8324
refl 7120
law 8326
subst 8325 7120 17 1277 8327
subst 3987 17 7120 8328 3995
+ 8321 8324
= 8330 1
* 127 330
* 1 8332
* 5 8332
+ 331 112
+ 8334 8335
+ 5 8336
+ 2521 8337
+ 8333 8338
+ 1 8339
= 1 8312
= 8312 1
+ 8334 331
+ 5 8343
+ 2521 8344
+ 8333 8345
+ 1 8346
+ 8347 112
* 330 252
* 5 8349
* 17 8349
+ 8351 3985
+ 17 8352
+ 988 8353
+ 8350 8354
+ 5 8355
+ 8356 127
= 8357 1
+ 8346 112
+ 1 8359
+ 8355 127
+ 5 8361
= 8362 8
= 8361 1
+ 8345 112
+ 8333 8365
+ 8354 127
+ 8350 8367
+ 8350 1
= 8368 8369
= 8367 1
+ 8344 112
+ 2521 8372
+ 8353 127
+ 988 8374
+ 988 1
= 8375 8376
= 8374 1
+ 8343 112
+ 5 8379
+ 8352 127
+ 17 8381
= 8382 25
+ 8352 1
+ 3985 1
+ 8351 8385
= 8384 8386
* 252 696
* 112 8388
+ 8389 5
+ 8390 1
+ 8389 8
= 8391 8392
all 8393
spec 23 8334 1277
spec 8394 331 8395
spec 8387 112 8396
refl 8380
law 8398
subst 8383 8379 8336 8397 8399
+ 8353 1
+ 17 8384
= 8401 8402
+ 112 8
= 159 8404
all 8405
spec 23 5 1277
spec 8406 8343 8407
spec 8403 112 8408
subst 8378 8380 8337 8400 8409
refl 8373
law 8411
subst 8377 8372 8337 8410 8412
+ 8354 1
+ 988 8401
= 8414 8415
* 17 696
+ 8417 5
+ 8418 1
+ 8417 8
= 8419 8420
all 8421
spec 23 2521 1277
spec 8422 8344 8423
spec 8416 112 8424
subst 8371 8373 8338 8413 8425
refl 8366
law 8427
subst 8370 8365 8338 8426 8428
+ 8355 1
+ 8350 8414
= 8430 8431
* 17 8388
+ 8433 5
+ 8434 1
+ 8433 8
= 8435 8436
all 8437
spec 23 8333 1277
spec 8438 8345 8439
spec 8432 112 8440
subst 8364 8366 8339 8429 8441
refl 8360
law 8443
subst 8363 8359 8339 8442 8444
+ 8356 1
+ 5 8430
= 8446 8447
spec 23 1 1277
spec 22 8346 8449
spec 8448 112 8450
subst 8358 8360 8340 8445 8451
= 8312 7294
= 8311 1
+ 8332 330
+ 51 8455
* 13 8456
+ 5 17
+ 8349 252
+ 51 8459
* 8458 8460
= 8461 1
+ 8333 2521
+ 1 8463
+ 8464 8344
+ 8350 988
+ 5 8466
+ 8467 8353
= 8468 1
+ 8463 8344
+ 1 8470
+ 8466 8353
+ 5 8472
= 8473 8
+ 8466 1
+ 8350 8376
= 8475 8476
spec 8438 2521 8439
spec 8477 8344 8478
refl 8471
law 8480
subst 8474 8470 8346 8479 8481
+ 8467 1
+ 5 8475
= 8483 8484
spec 22 8463 8449
spec 8485 8344 8486
subst 8469 8471 8347 8482 8487
* 1 8456
* 5 8456
+ 8489 8490
* 5 8460
* 17 8460
+ 8492 8493
= 8494 1
+ 8464 8490
+ 8467 8493
= 8497 8483
= 8493 1
* 5 51
* 5 8455
+ 8500 8501
* 17 51
* 17 8459
+ 8503 8504
= 8505 1
+ 5 8501
+ 17 8504
= 8508 25
+ 8349 1
* 17 8510
+ 8351 70
= 8511 8512
* 112 8
+ 148 444
= 8514 8515
all 8516
spec 74 5 1277
spec 8517 8332 8518
spec 8513 330 8519
refl 8507
law 8521
subst 8509 8501 8343 8520 8522
+ 1 8504
= 8505 8524
refl 8502
law 8526
subst 8525 8500 5 3168 8527
subst 8506 8507 8344 8523 8528
* 17 372
+ 8503 70
= 8530 8531
spec 8517 51 8518
spec 8532 8455 8533
subst 8499 8502 8344 8529 8534
refl 8496
law 8536
subst 8498 8490 8344 8535 8537
+ 1 8493
= 8494 8539
= 8492 1
* 1 8455
+ 52 8542
* 5 8459
+ 8500 8544
= 8545 1
+ 1 8542
+ 5 8544
= 8548 8
* 5 8510
+ 8350 59
= 8550 8551
spec 74 1 1277
spec 73 8332 8553
spec 8552 330 8554
refl 8547
law 8556
subst 8549 8542 8463 8555 8557
+ 1 8544
= 8545 8559
spec 53 1 1277
refl 8543
law 8562
subst 8560 52 1 8561 8563
subst 8546 8547 8464 8558 8564
* 5 372
+ 8500 59
= 8566 8567
spec 73 51 8553
spec 8568 8455 8569
subst 8541 8543 8464 8565 8570
refl 8491
law 8572
subst 8540 8489 8464 8571 8573
subst 8495 8496 8465 8538 8574
* 8458 1
+ 59 70
= 8576 8577
spec 80 1 1277
spec 79 5 8579
spec 8578 8456 8580
subst 8462 8491 8465 8575 8581
subst 8462 8465 8347 8488 8582
* 13 6525
* 8458 6556
= 8585 8576
= 6556 1
+ 8455 51
+ 8459 51
= 8589 1
+ 51 330
+ 8332 8591
+ 8349 372
+ 51 8510
= 8593 8594
+ 8388 8
+ 8388 1
+ 5 8597
= 8596 8598
all 8599
spec 34 8332 1277
spec 8600 51 8601
spec 8595 330 8602
+ 8332 3506
+ 252 51
+ 8349 8605
= 8606 8510
+ 1 252
= 1314 8608
spec 15 330 1277
spec 8609 51 8610
refl 8604
law 8612
subst 8607 3506 8591 8611 8613
+ 8459 1
+ 8349 1314
= 8615 8616
+ 8388 5
+ 8618 1
= 8619 8596
all 8620
spec 23 8332 1277
spec 8621 330 8622
spec 8617 51 8623
subst 8590 8604 8592 8614 8624
subst 8590 8592 8456 8603 8625
s 8455
= 1 8589
+ 8455 0
s 8629
+ 8459 0
s 8631
= 8632 193
add0 8455
law 8634
refl 8630
law 8636
subst 8633 8629 8455 8635 8637
addS 8455 0
law 8639
subst 8590 8630 8627 8638 8640
refl 8588
law 8642
subst 8628 8588 8627 8641 8643
= 6556 193
= 6555 1
* 3492 330
* 8591 252
= 8648 1
+ 330 8332
spec 8609 8332 8610
+ 7989 8332
* 51 252
+ 8653 8349
+ 1 8349
= 8654 8655
spec 56 330 1277
refl 8652
law 8658
subst 8656 7989 330 8657 8659
* 8591 1
+ 55 2586
= 8661 8662
+ 51 5
* 8664 1
+ 55 59
= 8665 8666
all 8667
spec 80 51 1277
spec 8668 127 8669
spec 8663 330 8670
subst 8649 8652 8650 8660 8671
subst 8649 8650 8455 8651 8672
= 6555 1565
= 736 1
= 1 3506
= 3506 1
+ 127 0
s 8678
= 3079 193
add0 127
law 8681
refl 8679
law 8683
subst 8680 8678 127 8682 8684
addS 127 0
law 8686
subst 8677 8679 298 8685 8687
refl 3504
law 8689
subst 8676 3504 298 8688 8690
subst 8675 3504 3492 3509 8691
refl 6524
law 8693
subst 8674 298 3492 8692 8694
subst 8646 8647 8455 8673 8695
refl 6525
law 8697
subst 8645 6524 8455 8696 8698
subst 8587 8627 8588 8644 8699
subst 8587 8588 8456 8626 8700
refl 8584
law 8702
subst 8586 6525 8456 8701 8703
= 8311 6561
spec 7837 1 7838
refl 8307
law 8707
subst 8705 8 13 8706 8708
subst 8454 8584 8457 8704 8709
subst 8454 8457 8347 8583 8710
refl 8308
law 8712
subst 8453 8307 8347 8711 8713
subst 8342 8348 8340 8452 8714
subst 8341 8308 8340 8715 8713
+ 8337 8464
+ 3985 127
+ 8351 8718
+ 17 8719
+ 8720 8467
= 8721 1
+ 2521 8336
+ 8333 8723
+ 1 8724
+ 5 8725
+ 988 8719
+ 8350 8727
+ 5 8728
+ 17 8729
= 8730 1
+ 5 8724
+ 1 8732
+ 17 8728
+ 5 8734
= 8735 8
= 8734 1
+ 5 8723
+ 8333 8738
+ 17 8727
+ 8350 8740
= 8741 8369
+ 17 8376
+ 988 25
= 8743 8744
+ 5 113
= 8404 8746
all 8747
spec 34 5 1277
spec 8748 2521 8749
spec 8745 8336 8750
refl 8739
law 8752
subst 8742 8738 8338 8751 8753
+ 17 8369
+ 8350 25
= 8755 8756
spec 8748 8333 8749
spec 8757 8723 8758
subst 8737 8739 8339 8754 8759
refl 8733
law 8761
subst 8736 8732 8339 8760 8762
spec 8748 1 8749
spec 32 8724 8764
subst 8731 8733 8340 8763 8765
+ 8336 8464
+ 5 8767
+ 8719 8467
+ 17 8769
= 8770 25
= 8769 1
+ 2521 8335
+ 8333 8773
+ 1 8774
+ 8334 8775
+ 988 8718
+ 8350 8777
+ 5 8778
+ 8351 8779
= 8780 1
+ 8334 8774
+ 1 8782
+ 8351 8778
+ 5 8784
= 8785 8
= 8784 1
+ 8334 8773
+ 8333 8788
+ 8351 8777
+ 8350 8790
= 8791 8369
+ 8351 8376
+ 8351 1
+ 988 8794
= 8793 8795
+ 8389 1
+ 5 8797
= 8392 8798
all 8799
spec 34 8334 1277
spec 8800 2521 8801
spec 8796 8335 8802
refl 8789
law 8804
subst 8792 8788 8723 8803 8805
+ 8351 8369
+ 8350 8794
= 8807 8808
spec 8800 8333 8801
spec 8809 8773 8810
subst 8787 8789 8724 8806 8811
refl 8783
law 8813
subst 8786 8782 8724 8812 8814
+ 8351 8
+ 5 8794
= 8816 8817
spec 8800 1 8801
spec 8818 8774 8819
subst 8781 8783 8725 8815 8820
+ 8335 8464
+ 8334 8822
+ 8718 8467
+ 8351 8824
= 8825 8794
= 8824 1
+ 2521 112
+ 8333 8828
+ 1 8829
+ 331 8830
+ 988 127
+ 8350 8832
+ 5 8833
+ 3985 8834
= 8835 1
+ 331 8829
+ 1 8837
+ 3985 8833
+ 5 8839
= 8840 8
= 8839 1
+ 331 8828
+ 8333 8843
+ 3985 8832
+ 8350 8845
= 8846 8369
+ 3985 8376
+ 988 8385
= 8848 8849
+ 4754 8
+ 4754 1
+ 5 8852
= 8851 8853
all 8854
spec 34 331 1277
spec 8855 2521 8856
spec 8850 112 8857
refl 8844
law 8859
subst 8847 8843 8773 8858 8860
+ 3985 8369
+ 8350 8385
= 8862 8863
spec 8855 8333 8856
spec 8864 8828 8865
subst 8842 8844 8774 8861 8866
refl 8838
law 8868
subst 8841 8837 8774 8867 8869
+ 3985 8
+ 5 8385
= 8871 8872
spec 8855 1 8856
spec 8873 8829 8874
subst 8836 8838 8775 8870 8875
+ 112 8464
+ 331 8877
+ 127 8467
+ 3985 8879
= 8880 8385
= 8879 1
+ 112 8463
+ 1 8883
+ 127 8466
+ 5 8885
= 8886 8
= 8885 1
+ 112 2521
+ 8333 8889
+ 127 988
+ 8350 8891
= 8892 8369
= 128 7294
spec 15 112 1277
spec 8894 2521 8895
refl 8890
law 8897
subst 8893 8889 8828 8896 8898
+ 127 8369
+ 8350 128
= 8900 8901
+ 330 8
+ 5 1333
= 8903 8904
all 8905
spec 34 112 1277
spec 8906 8333 8907
spec 8902 2521 8908
subst 8888 8890 8829 8899 8909
refl 8884
law 8911
subst 8887 8883 8829 8910 8912
spec 8906 1 8907
spec 3499 8463 8914
subst 8882 8884 8830 8913 8915
refl 8878
law 8917
subst 8881 8877 8830 8916 8918
+ 8718 1
+ 3985 128
= 8920 8921
+ 4754 5
+ 8923 1
= 8924 8851
all 8925
spec 23 331 1277
spec 8926 112 8927
spec 8922 8464 8928
subst 8827 8878 8831 8919 8929
subst 8827 8831 8775 8876 8930
refl 8823
law 8932
subst 8826 8822 8775 8931 8933
+ 8719 1
+ 8351 8920
= 8935 8936
spec 8394 8335 8395
spec 8937 8464 8938
subst 8772 8823 8776 8934 8939
subst 8772 8776 8725 8821 8940
refl 8768
law 8942
subst 8771 8767 8725 8941 8943
+ 8720 1
+ 17 8935
= 8945 8946
spec 8406 8336 8407
spec 8947 8464 8948
subst 8722 8768 8726 8944 8949
subst 8722 8726 8340 8766 8950
+ 8337 7120
+ 8720 8324
= 8953 8945
= 8324 1
* 8456 1
* 8460 5
= 8957 1
* 8455 1
+ 55 8959
* 8459 5
+ 237 8961
= 8962 1
+ 1 8959
+ 5 8961
= 8965 8
= 8961 1
* 8332 1
+ 8968 2586
* 8349 5
* 252 5
+ 8970 8971
= 8972 1
+ 8333 2586
+ 8350 8971
= 8975 8369
* 252 1
= 8977 1565
spec 66 330 1277
spec 8978 1 8979
refl 8974
law 8981
subst 8976 2586 2521 8980 8982
+ 1 8971
= 8972 8984
= 8970 1
* 127 2521
* 330 988
= 8988 1
* 2498 330
* 331 1
* 5 2586
= 8991 8992
spec 85 127 3365
spec 8993 330 8994
* 2581 330
* 3379 252
= 8997 1565
= 2586 2521
spec 66 127 1277
spec 8999 1 9000
refl 8996
law 9002
subst 8998 2581 2498 9001 9003
= 1 8997
* 8971 1
* 252 59
= 9006 9007
all 9008
spec 86 127 1277
spec 9009 1 9010
spec 3382 330 9011
subst 9005 8996 8987 9012 9003
subst 8989 8996 8990 9004 9013
subst 8989 8990 8333 8995 9014
* 127 2586
* 330 8971
= 9017 2586
refl 9016
law 9019
subst 9018 2586 2521 8980 9020
* 8349 1
* 330 8977
= 9022 9023
spec 9009 330 9010
spec 9024 1 9025
subst 8986 9016 8987 9021 9026
subst 8986 8987 8333 9015 9027
refl 8969
law 9029
subst 8985 8968 8333 9028 9030
subst 8973 8974 8463 8983 9031
* 8459 1
+ 9022 8977
= 9033 9034
* 8618 1
* 8388 1
+ 9037 59
= 9036 9038
all 9039
spec 80 8332 1277
spec 9040 330 9041
spec 9035 1 9042
subst 8967 8969 8463 9032 9043
refl 8964
law 9045
subst 8966 8959 8463 9044 9046
+ 1 8961
= 8962 9048
spec 56 1 1277
refl 8960
law 9051
subst 9049 55 1 9050 9052
subst 8963 8964 8464 9047 9053
* 8460 1
+ 55 9033
= 9055 9056
spec 8668 8455 8669
spec 9057 1 9058
subst 8958 8960 8464 9054 9059
= 8324 64
subst 9061 6525 8456 8701 8327
subst 8955 8956 8464 9060 9062
refl 8952
law 9064
subst 8954 7120 8464 9063 9065
+ 1 8324
= 8330 9067
= 8321 1
= 8321 7294
= 8320 1
= 8320 70
refl 8314
law 9073
subst 9072 6525 8456 8701 9074
subst 9071 8490 8344 8535 9075
refl 8315
law 9077
subst 9070 8314 8344 9076 9078
subst 9069 8372 8337 8410 9079
+ 8315 7120
refl 9081
law 9082
subst 9068 8315 8337 9080 9083
subst 8331 8952 8717 9066 9084
subst 8331 8717 8340 8951 9085
subst 8331 8340 8308 8716 9086
subst 8323 7120 17 8329 9087
subst 8313 8315 252 8319 9088
mp 8309 8310 9089
intro 9090
mp 8306 1277 9091
intro 9092
gen 9093
mp 8300 1277 9094
intro 9095
dne 9096
mp 8297 1277 9097
intro 9098
gen 9099
mp 643 8292 9100
intro 9101
dne 9102
mp 657 8286 9103
intro 9104
intro 9105
intro 9106
gen 9107
gen 9108
gen 9109
gen 9110
gen 9111
mp 667 8279 9112
intro 9113
+ 3075 17
* 300 9115
+ 112 9116
= 9117 1
* 5 112
* 1 9119
* 17 112
* 1 9121
* 112 112
* 17 9123
* 1 9124
+ 17 9121
+ 5 9126
+ 9125 9127
+ 9122 9128
+ 9120 9129
+ 64 9130
* 5 9115
+ 9132 112
* 9133 298
+ 9134 17
= 1 9135
= 9135 1
+ 9125 9126
+ 9122 9138
+ 9120 9139
+ 64 9140
+ 9141 5
* 5 17
* 5 4893
* 112 127
* 5 9145
* 127 127
* 112 9147
* 5 9148
+ 112 9145
+ 9149 9150
+ 9146 9151
+ 9144 9152
+ 9143 9153
+ 9154 17
= 9155 1
+ 9140 5
+ 64 9157
+ 9153 17
+ 9143 9159
+ 9143 1
= 9160 9161
= 9159 1
+ 9139 5
+ 9120 9164
+ 9152 17
+ 9144 9166
+ 9144 1
= 9167 9168
= 9166 1
+ 9138 5
+ 9122 9171
+ 9151 17
+ 9146 9173
+ 9146 1
= 9174 9175
= 9173 1
+ 9126 5
+ 9125 9178
+ 9150 17
+ 9149 9180
+ 9149 1
= 9181 9182
= 9180 1
+ 5 9121
+ 17 9185
+ 112 25
+ 17 113
= 9187 9188
spec 3500 5 3501
spec 9189 9121 9190
+ 9121 5
+ 17 9192
+ 9145 17
+ 112 9194
= 9195 113
+ 9145 1
+ 1 9145
= 9197 9198
spec 15 9121 1277
spec 9199 5 9200
refl 9193
law 9202
subst 9196 9192 9185 9201 9203
+ 9150 1
+ 112 9197
= 9205 9206
spec 3519 9121 3520
spec 9207 5 9208
subst 9184 9193 9186 9204 9209
subst 9184 9186 9127 9191 9210
refl 9179
law 9212
subst 9183 9178 9127 9211 9213
+ 9151 1
+ 9149 9205
= 9215 9216
* 330 330
* 127 9218
* 17 9219
+ 9220 5
+ 9221 1
+ 9220 8
= 9222 9223
all 9224
spec 23 9125 1277
spec 9225 9126 9226
spec 9217 5 9227
subst 9177 9179 9128 9214 9228
refl 9172
law 9230
subst 9176 9171 9128 9229 9231
+ 9152 1
+ 9146 9215
= 9233 9234
* 17 8332
+ 9236 5
+ 9237 1
+ 9236 8
= 9238 9239
all 9240
spec 23 9122 1277
spec 9241 9138 9242
spec 9235 5 9243
subst 9170 9172 9129 9232 9244
refl 9165
law 9246
subst 9169 9164 9129 9245 9247
+ 9153 1
+ 9144 9233
= 9249 9250
* 17 948
+ 9252 5
+ 9253 1
+ 9252 8
= 9254 9255
all 9256
spec 23 9120 1277
spec 9257 9139 9258
spec 9251 5 9259
subst 9163 9165 9130 9248 9260
refl 9158
law 9262
subst 9162 9157 9130 9261 9263
+ 9154 1
+ 9143 9249
= 9265 9266
+ 9192 1
+ 9121 8
= 9268 9269
all 9270
spec 23 64 1277
spec 9271 9140 9272
spec 9267 5 9273
subst 9156 9158 9131 9264 9274
= 9135 42
= 9134 1
+ 9122 17
+ 64 9278
* 9279 3436
+ 9146 112
+ 9143 9281
* 9282 3492
= 9283 1
+ 64 9120
+ 9285 9139
+ 9143 9144
+ 9287 1
+ 9143 9168
= 9288 9289
spec 9271 9120 9272
spec 9290 9139 9291
* 64 3436
* 9278 3436
+ 9293 9294
* 9143 3492
* 9281 3492
+ 9296 9297
= 9298 1
+ 9285 9294
+ 9287 9297
= 9301 9288
= 9297 1
+ 9122 9125
+ 9304 9126
+ 9146 9149
+ 9306 1
+ 9146 9182
= 9307 9308
spec 9241 9125 9242
spec 9309 9126 9310
* 9122 3436
* 17 3436
+ 9312 9313
* 9146 3492
* 112 3492
+ 9315 9316
= 9317 1
+ 9304 9313
+ 9306 9316
= 9320 9307
= 9316 1
+ 8503 9121
* 112 51
+ 9324 9145
= 9325 9198
spec 53 17 1277
refl 9323
law 9328
subst 9326 8503 17 9327 9329
* 112 372
+ 9324 444
= 9331 9332
* 127 8
+ 2670 2581
= 9334 9335
all 9336
spec 74 17 1277
spec 9337 51 9338
spec 9333 112 9339
subst 9322 9323 9126 9330 9340
refl 9319
law 9342
subst 9321 9313 9126 9341 9343
+ 1 9316
= 9317 9345
= 9315 1
* 9122 51
* 9122 112
+ 9348 9349
* 9146 51
* 9146 127
+ 9351 9352
= 9353 1
+ 9122 9349
+ 9146 9352
= 9356 9175
= 9352 1
* 9121 112
* 1 9359
* 9145 127
* 5 9361
= 9362 59
* 9145 1
* 112 2581
= 9364 9365
all 3378
spec 86 17 1277
spec 9367 112 9368
spec 9366 112 9369
refl 9360
law 9371
subst 9363 9359 9124 9370 9372
* 9146 1
* 5 9364
= 9374 9375
spec 85 9121 3365
spec 9376 112 9377
subst 9358 9360 9125 9373 9378
refl 9355
law 9380
subst 9357 9349 9125 9379 9381
+ 1 9352
= 9353 9383
spec 53 9122 1277
refl 9350
law 9386
subst 9384 9348 9122 9385 9387
subst 9354 9355 9304 9382 9388
* 9146 372
+ 9351 9374
= 9390 9391
* 9236 8
* 9236 5
* 9236 1
+ 9394 9395
= 9393 9396
all 9397
spec 74 9122 1277
spec 9398 51 9399
spec 9392 112 9400
subst 9347 9350 9304 9389 9401
refl 9314
law 9403
subst 9346 9312 9304 9402 9404
subst 9318 9319 9305 9344 9405
* 9281 1
+ 9374 444
= 9407 9408
* 9237 1
+ 9395 59
= 9410 9411
all 9412
spec 80 9122 1277
spec 9413 17 9414
spec 9409 3436 9415
subst 9303 9314 9305 9406 9416
subst 9303 9305 9139 9311 9417
refl 9300
law 9419
subst 9302 9294 9139 9418 9420
+ 1 9297
= 9298 9422
= 9296 1
* 64 51
* 64 112
+ 9425 9426
* 9143 51
* 9143 127
+ 9428 9429
= 9430 1
+ 64 9426
+ 9143 9429
= 9433 9161
* 9143 1
* 5 70
= 9435 9436
spec 85 5 3365
spec 9437 112 9438
refl 9432
law 9440
subst 9434 9426 9120 9439 9441
+ 1 9429
= 9430 9443
spec 53 64 1277
refl 9427
law 9446
subst 9444 9425 64 9445 9447
subst 9431 9432 9285 9442 9448
* 9143 372
+ 9428 9435
= 9450 9451
* 9121 8
* 9121 5
* 9121 1
+ 9454 9455
= 9453 9456
all 9457
spec 74 64 1277
spec 9458 51 9459
spec 9452 112 9460
subst 9424 9427 9285 9449 9461
refl 9295
law 9463
subst 9423 9293 9285 9462 9464
subst 9299 9300 9286 9421 9465
* 9282 1
+ 9435 9407
= 9467 9468
* 9192 1
+ 9455 59
= 9470 9471
all 9472
spec 80 64 1277
spec 9473 9278 9474
spec 9469 3436 9475
subst 9284 9295 9286 9466 9476
subst 9284 9286 9141 9292 9477
* 9279 296
* 9282 298
= 9480 9467
= 298 1
spec 8894 51 8895
= 1 3504
= 3504 1
= 8679 193
add0 112
law 9487
refl 3471
law 9489
subst 9486 3201 112 9488 9490
addS 112 0
law 9492
subst 9485 3471 296 9491 9493
refl 3467
law 9495
subst 9484 3467 296 9494 9496
subst 9482 3467 3436 9483 9497
refl 9479
law 9499
subst 9481 296 3436 9498 9500
* 1 298
= 9134 9502
= 9133 1
+ 64 9122
+ 9505 17
+ 9143 9146
+ 9507 1
+ 9143 9175
= 9508 9509
spec 9271 9122 9272
spec 9510 17 9511
= 9133 3463
= 9132 1
* 1 9185
* 5 25
+ 9143 59
= 9516 9517
spec 73 5 8553
spec 9518 9121 9519
= 9132 59
= 9115 1
= 9115 42
spec 3369 17 3370
refl 623
law 9525
subst 9523 531 9121 9524 9526
subst 9522 9192 9185 9201 9527
refl 626
law 9529
subst 9521 623 9185 9528 9530
subst 9514 9515 9505 9520 9531
refl 627
law 9533
subst 9513 626 9505 9532 9534
subst 9504 9506 9279 9512 9535
refl 628
law 9537
subst 9503 627 9279 9536 9538
subst 9277 9479 9280 9501 9539
subst 9277 9280 9141 9478 9540
refl 629
law 9542
subst 9276 628 9141 9541 9543
subst 9137 9142 9131 9275 9544
subst 9136 629 9131 9545 9543
+ 9125 9185
+ 9122 9547
+ 9120 9548
+ 64 9549
+ 17 9550
+ 17 9145
+ 9149 9552
+ 9146 9553
+ 9144 9554
+ 9143 9555
+ 112 9556
= 9557 1
+ 17 9549
+ 64 9559
+ 112 9555
+ 9143 9561
= 9562 9161
= 9561 1
+ 17 9548
+ 9120 9565
+ 112 9554
+ 9144 9567
= 9568 9168
= 9567 1
+ 17 9547
+ 9122 9571
+ 112 9553
+ 9146 9573
= 9574 9175
= 9573 1
+ 9125 9186
+ 112 9552
+ 9149 9578
= 9579 9182
refl 9577
law 9581
subst 9580 9186 9127 9191 9582
+ 112 9182
+ 9149 113
= 9584 9585
spec 3500 9125 3501
spec 9586 9185 9587
subst 9576 9577 9128 9583 9588
refl 9572
law 9590
subst 9575 9571 9128 9589 9591
+ 112 9175
+ 9146 113
= 9593 9594
spec 3500 9122 3501
spec 9595 9547 9596
subst 9570 9572 9129 9592 9597
refl 9566
law 9599
subst 9569 9565 9129 9598 9600
+ 112 9168
+ 9144 113
= 9602 9603
spec 3500 9120 3501
spec 9604 9548 9605
subst 9564 9566 9130 9601 9606
refl 9560
law 9608
subst 9563 9559 9130 9607 9609
+ 112 9161
+ 9143 113
= 9611 9612
spec 3500 64 3501
spec 9613 9549 9614
subst 9558 9560 9131 9610 9615
= 9117 113
= 9116 1
+ 1 1109
+ 51 9619
* 9620 9185
+ 5 3361
+ 51 9622
* 9623 9552
= 9624 1
+ 9120 9304
+ 64 9626
+ 9185 9627
+ 9144 9306
+ 9143 9629
+ 9552 9630
= 9631 1
+ 9125 9121
+ 9122 9633
+ 9120 9634
+ 64 9635
+ 5 9636
+ 9149 9145
+ 9146 9638
+ 9144 9639
+ 9143 9640
+ 17 9641
= 9642 1
+ 5 9635
+ 64 9644
+ 17 9640
+ 9143 9646
= 9647 9161
= 9646 1
+ 5 9634
+ 9120 9650
+ 17 9639
+ 9144 9652
= 9653 9168
= 9652 1
+ 5 9633
+ 9122 9656
+ 17 9638
+ 9146 9658
= 9659 9175
+ 17 9182
+ 9149 25
= 9661 9662
spec 8748 9125 8749
spec 9663 9121 9664
refl 9657
law 9666
subst 9660 9656 9547 9665 9667
+ 17 9175
+ 9146 25
= 9669 9670
spec 8748 9122 8749
spec 9671 9633 9672
subst 9655 9657 9548 9668 9673
refl 9651
law 9675
subst 9654 9650 9548 9674 9676
+ 17 9168
+ 9144 25
= 9678 9679
spec 8748 9120 8749
spec 9680 9634 9681
subst 9649 9651 9549 9677 9682
refl 9645
law 9684
subst 9648 9644 9549 9683 9685
+ 17 9161
+ 9143 25
= 9687 9688
spec 8748 64 8749
spec 9689 9635 9690
subst 9643 9645 9550 9686 9691
+ 9121 9627
+ 5 9693
+ 9145 9630
+ 17 9695
= 9696 25
= 9695 1
+ 9121 9626
+ 64 9699
+ 9145 9629
+ 9143 9701
= 9702 9161
= 9701 1
+ 9121 9304
+ 9120 9705
+ 9145 9306
+ 9144 9707
= 9708 9168
= 9707 1
+ 9121 9125
+ 9122 9711
+ 9145 9149
+ 9146 9713
= 9714 9175
spec 9199 9125 9200
refl 9712
law 9717
subst 9715 9711 9633 9716 9718
+ 9145 9175
+ 9146 9197
= 9720 9721
+ 8332 8
+ 8332 1
+ 5 9724
= 9723 9725
all 9726
spec 34 9121 1277
spec 9727 9122 9728
spec 9722 9125 9729
subst 9710 9712 9634 9719 9730
refl 9706
law 9732
subst 9709 9705 9634 9731 9733
+ 9145 9168
+ 9144 9197
= 9735 9736
spec 9727 9120 9728
spec 9737 9304 9738
subst 9704 9706 9635 9734 9739
refl 9700
law 9741
subst 9703 9699 9635 9740 9742
+ 9145 9161
+ 9143 9197
= 9744 9745
spec 9727 64 9728
spec 9746 9626 9747
subst 9698 9700 9636 9743 9748
refl 9694
law 9750
subst 9697 9693 9636 9749 9751
+ 9552 1
+ 17 9197
= 9753 9754
spec 8406 9121 8407
spec 9755 9627 9756
subst 9632 9694 9637 9752 9757
subst 9632 9637 9550 9692 9758
* 51 9185
* 9619 9185
+ 9760 9761
* 51 9552
* 9622 9552
+ 9763 9764
= 9765 1
+ 9185 9761
+ 9552 9764
= 9768 9753
= 9764 1
+ 9120 9125
+ 9505 9771
+ 9144 9149
+ 9507 9773
= 9774 1
+ 9122 9771
+ 64 9776
+ 9146 9773
+ 9143 9778
= 9779 9161
+ 9146 9168
+ 9144 9175
= 9781 9782
+ 9236 1
+ 5 9784
= 9239 9785
all 9786
spec 34 9122 1277
spec 9787 9120 9788
spec 9783 9125 9789
refl 9777
law 9791
subst 9780 9776 9626 9790 9792
spec 9510 9771 9511
subst 9775 9777 9627 9793 9794
* 1109 9185
+ 9515 9796
* 5 9552
* 3361 9552
+ 9798 9799
= 9800 1
+ 9505 9796
+ 9507 9799
= 9803 9508
= 9799 1
* 1109 5
* 1109 9121
+ 9806 9807
* 3361 17
* 3361 9145
+ 9809 9810
= 9811 1
+ 9120 9807
+ 9144 9810
= 9814 9168
= 9810 1
* 112 9121
* 1 9817
* 127 9145
* 5 9819
= 9820 59
= 9819 1
* 531 112
* 3075 127
= 9824 2498
refl 9823
law 9826
subst 9825 531 9121 9524 9827
= 1 9824
* 3075 1
* 127 444
= 9830 9831
spec 3383 17 3384
spec 9832 112 9833
subst 9829 9823 9817 9834 9827
subst 9822 9823 9359 9828 9835
subst 9822 9359 9124 9370 9836
refl 9818
law 9838
subst 9821 9817 9124 9837 9839
spec 3364 9121 3366
subst 9816 9818 9125 9840 9841
refl 9813
law 9843
subst 9815 9807 9125 9842 9844
+ 1 9810
= 9811 9846
= 9809 1
* 1 148
* 5 146
= 9850 59
spec 3369 5 3370
refl 9849
law 9853
subst 9851 148 9119 9852 9854
spec 3364 5 3366
subst 9848 9849 9120 9855 9856
refl 9808
law 9858
subst 9847 9806 9120 9857 9859
subst 9812 9813 9771 9845 9860
* 3361 25
+ 9809 3362
= 9862 9863
* 17 330
* 9865 8
* 9865 5
* 9865 1
+ 9867 9868
= 9866 9869
all 9870
spec 74 1109 1277
spec 9871 5 9872
spec 9864 9121 9873
subst 9805 9808 9771 9861 9874
refl 9802
law 9876
subst 9804 9796 9771 9875 9877
+ 1 9799
= 9800 9879
refl 9797
law 9881
subst 9880 9515 9505 9520 9882
subst 9801 9802 9772 9878 9883
* 9622 1
+ 59 3362
= 9885 9886
spec 79 1109 8579
spec 9887 9185 9888
subst 9770 9797 9772 9884 9889
subst 9770 9772 9627 9795 9890
refl 9767
law 9892
subst 9769 9761 9627 9891 9893
+ 1 9764
= 9765 9895
= 9763 1
* 51 9121
+ 237 9898
* 51 9145
+ 4197 9900
= 9901 1
+ 5 9898
+ 17 9900
= 9904 25
spec 56 9121 1277
refl 9903
law 9907
subst 9905 9898 9121 9906 9908
+ 1 9900
= 9901 9910
spec 56 5 1277
refl 9899
law 9913
subst 9911 237 5 9912 9914
subst 9902 9903 9185 9909 9915
* 51 25
+ 4197 55
= 9917 9918
* 51 8
+ 237 55
= 9920 9921
all 9922
spec 74 51 1277
spec 9923 5 9924
spec 9919 9121 9925
subst 9897 9899 9185 9916 9926
refl 9762
law 9928
subst 9896 9760 9185 9927 9929
subst 9766 9767 9628 9894 9930
* 9623 1
+ 55 9885
= 9932 9933
spec 8668 9619 8669
spec 9934 9185 9935
subst 9625 9762 9628 9931 9936
subst 9625 9628 9550 9759 9937
* 9620 623
* 9623 9115
= 9940 9932
refl 9939
law 9942
subst 9941 623 9185 9528 9943
* 1 9115
= 9116 9945
= 300 1
+ 9619 51
+ 9622 51
= 9949 1
+ 51 1109
+ 1 9951
+ 5 372
+ 51 8
= 9953 9954
spec 34 1 1277
spec 33 51 9956
spec 9955 1109 9957
+ 1109 51
+ 1 9959
+ 3361 51
+ 5 9961
= 9962 8
+ 3361 1
+ 1 3361
= 9964 9965
spec 15 1109 1277
spec 9966 51 9967
refl 9960
law 9969
subst 9963 9959 9951 9968 9970
+ 9622 1
+ 5 9964
= 9972 9973
spec 22 1109 8449
spec 9974 51 9975
subst 9950 9960 9952 9971 9976
subst 9950 9952 9620 9958 9977
s 9619
= 1 9949
+ 9619 0
s 9981
+ 9622 0
s 9983
= 9984 193
add0 9619
law 9986
refl 9982
law 9988
subst 9985 9981 9619 9987 9989
addS 9619 0
law 9991
subst 9950 9982 9979 9990 9992
refl 9948
law 9994
subst 9980 9948 9979 9993 9995
= 300 193
= 299 1
* 3436 1
* 3492 5
= 10000 1
+ 55 444
+ 237 2670
= 10003 1
+ 1 444
+ 5 2670
= 10006 8
refl 10005
law 10008
subst 10007 444 1109 3371 10009
+ 1 2670
= 10003 10011
refl 10002
law 10013
subst 10012 55 1 9050 10014
subst 10004 10005 9619 10010 10015
* 3492 1
+ 55 2581
= 10017 10018
spec 8668 112 8669
spec 10019 1 10020
subst 10001 10002 9619 10016 10021
= 299 64
refl 486
law 10024
subst 10023 296 3436 9498 10025
subst 9998 9999 9619 10022 10026
refl 622
law 10028
subst 9997 486 9619 10027 10029
subst 9947 9979 9948 9996 10030
subst 9947 9948 9620 9978 10031
refl 624
law 10033
subst 9946 622 9620 10032 10034
subst 9618 9939 9621 9944 10035
subst 9618 9621 9550 9938 10036
refl 625
law 10038
subst 9617 624 9550 10037 10039
subst 9118 9551 9131 9616 10040
subst 9118 9131 629 9546 10041
gen 10042
gen 10043
gen 10044
gen 10045
mp 634 9114 10046
intro 10047
imp 601 7864
all 10049
imp 10050 89
all 10051
imp 10052 89
imp 204 10053
all 10054
spec 10054 1 1277
spec 92 1 1277
mp 92 10056 10057
intro 10058
imp 485 7864
all 10060
imp 10061 89
all 10062
imp 10063 89
imp 368 10064
imp 10054 10065
all 10066
= 7 0
imp 10068 89
all 10069
imp 10070 89
imp 10071 612
all 10072
imp 10073 89
all 10074
imp 10075 89
imp 97 10076
ind 10054
* 6 112
s 10079
* 10080 1
* 258 0
s 10082
= 10081 10083
imp 10084 89
all 10085
imp 10086 89
imp 10071 10087
all 10088
spec 10074 0 1277
spec 181 1 1277
imp 97 186
imp 395 10092
= 297 17
imp 10094 89
all 10095
imp 10096 89
imp 108 4304
imp 10097 10098
all 10099
spec 125 193 1277
spec 10100 0 10101
spec 10093 1 10102
mp 10071 10103 1277
spec 97 1 1277
mp 97 10104 10105
mp 180 10091 10106
intro 10107
dne 10108
intro 10109
gen 10110
mp 10089 10090 10111
intro 10112
intro 10113
mp 10077 10078 10114
spec 7079 5 7080
mp 102 10116 7082
mp 368 10117 1277
mp 204 1277 10118
= 7 298
imp 10120 89
all 10121
imp 10122 89
* 6556 17
s 10124
= 7874 10125
imp 10126 89
all 10127
imp 10128 89
imp 10123 10129
all 10130
imp 10131 89
all 10132
imp 10133 89
* 562 5
= 10135 8078
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
= 113 112
imp 10142 89
all 10143
imp 10144 89
* 691 5
= 10146 8089
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 329 10153
imp 8017 10154
imp 6554 10155
imp 1262 10156
imp 6113 6604
imp 376 10158
all 10159
* 838 5
s 8114
= 10161 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 368 10169
imp 6685 10170
imp 10160 10171
imp 6600 10172
all 10173
= 59 843
imp 10175 89
all 10176
imp 10177 89
imp 546 10178
imp 376 10179
all 10180
* 871 5
* 5834 1
s 10183
= 10182 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 368 10191
imp 557 10192
imp 10181 10193
imp 1635 10194
all 10195
all 10196
spec 578 112 1277
spec 10197 17 10198
spec 10174 17 10199
spec 10157 5 10200
mp 542 10201 1277
mp 553 10202 1277
spec 92 17 1277
mp 10145 10203 10204
mp 892 10205 1277
= 7 736
imp 10207 89
all 10208
imp 10209 89
* 8219 17
s 10211
= 8247 10212
imp 10213 89
all 10214
imp 10215 89
imp 10210 10216
all 10217
imp 10218 89
all 10219
imp 10220 89
= 7 940
imp 10222 89
all 10223
imp 10224 89
* 6829 1
* 6860 17
s 10227
= 10226 10228
imp 10229 89
all 10230
imp 10231 89
imp 10225 10232
all 10233
imp 10234 89
all 10235
imp 10236 89
* 127 10212
+ 10238 17
* 8219 10239
s 10240
= 8247 10241
imp 10242 89
all 10243
imp 10244 89
imp 10210 10245
all 10246
* 17 8078
+ 10248 1
spec 10235 10249 1277
* 871 1
= 10251 5
imp 10252 89
all 10253
imp 10254 89
s 8324
* 7923 10256
* 112 10256
+ 10258 5
* 6556 10259
s 10260
= 1 10241
* 8219 1
s 10263
* 127 10264
+ 10265 1
* 8219 10266
s 10267
* 8221 10264
= 10268 10269
* 6860 1
s 10271
* 5 10272
+ 10273 1
* 6860 10274
s 10275
* 6860 5
s 10277
* 10278 10272
= 10276 10279
all 10280
spec 589 6556 1277
spec 10281 112 10282
spec 10270 5 10283
refl 10261
law 10285
subst 10262 10261 10257 10284 10286
= 1 127
imp 10288 89
* 8221 10212
= 8247 10290
imp 10291 89
all 10292
imp 10293 89
* 6860 330
s 10295
= 10251 10296
imp 10297 89
all 10298
imp 10299 89
* 10296 5
= 10251 10301
imp 10302 89
all 10303
imp 10304 89
imp 10300 10305
= 8171 17
imp 10307 89
all 10308
imp 10309 89
= 8171 69
imp 10311 89
all 10312
imp 10313 89
imp 10310 10314
all 10315
* 193 252
s 10317
spec 455 10318 1277
spec 10316 7923 10319
spec 10306 10256 10320
= 10226 10296
imp 10322 89
all 10323
imp 10324 89
imp 1313 10325
spec 10326 1 1277
spec 210 1 1277
spec 209 127 10328
spec 458 1 1277
spec 457 127 10330
mp 10210 10331 1277
mp 1970 10329 10332
mp 10289 10333 1277
mp 1517 10327 10334
mp 8251 10321 10335
mp 10294 1277 10336
intro 10337
* 6860 112
s 10339
* 10296 10340
= 10226 10341
imp 10342 89
all 10343
imp 10344 89
subst 2411 1 127 1277 2413
* 940 843
s 10347
* 10348 1
= 10349 5
imp 10350 89
all 10351
imp 10352 89
* 10256 7923
= 1 10290
* 8221 1
* 1 8221
= 10356 10357
spec 66 7923 1277
spec 10358 10256 10359
refl 10257
law 10361
subst 10355 10257 10354 10360 10362
* 5804 1
= 10364 10212
imp 10365 89
all 10366
imp 10367 89
= 10349 10340
imp 10369 89
all 10370
imp 10371 89
* 10340 5
= 10349 10373
imp 10374 89
all 10375
imp 10376 89
imp 10372 10377
* 1644 272
s 10379
* 10380 1
= 10381 17
imp 10382 89
all 10383
imp 10384 89
= 10381 69
imp 10386 89
all 10387
imp 10388 89
imp 10385 10389
all 10390
spec 455 5775 1277
spec 10391 10256 10392
spec 10378 7923 10393
* 5775 17
= 10395 10256
spec 10366 17 1277
mp 10396 10397 1277
intro 10398
mp 10368 10394 10399
subst 10353 10354 10257 10363 10400
subst 10345 127 1 10346 10401
mp 10294 1277 10402
intro 10403
mp 10289 10338 10404
intro 10405
dne 10406
subst 10255 10257 10261 10287 10407
intro 10408
gen 10409
mp 10247 10250 10410
intro 10411
mp 10237 1277 10412
intro 10413
gen 10414
mp 10138 1277 10415
intro 10416
dne 10417
mp 10221 1277 10418
intro 10419
gen 10420
mp 10141 10206 10421
intro 10422
dne 10423
mp 10134 1277 10424
intro 10425
gen 10426
mp 10052 10119 10427
intro 10428
dne 10429
intro 10430
intro 10431
gen 10432
mp 10067 10115 10433
mp 10055 10059 10434
intro 10435
intro 10436
gen 10437
gen 10438
mp 621 10048 10439
intro 10440
s 148
* 17 10442
+ 10443 5
* 112 10444
s 10445
= 10446 1
* 17 17
* 5 10448
* 1 10449
+ 4724 9143
+ 10450 10451
+ 51 10452
s 531
* 10454 10442
= 1 10455
= 10455 1
+ 51 9143
+ 51 4724
* 10458 10459
+ 51 9121
+ 51 9119
* 10461 10462
= 10463 1
+ 10450 9143
+ 10459 10465
* 5 9124
+ 10467 9121
+ 10462 10468
= 10469 1
+ 4724 10465
+ 51 10471
+ 9119 10468
+ 51 10473
= 10474 372
+ 10467 1
+ 9119 10476
+ 9119 1
+ 10467 10478
= 10477 10479
+ 4893 8
+ 4893 1
+ 5 10482
= 10481 10483
all 10484
spec 34 4724 1277
spec 10485 10450 10486
spec 10480 9143 10487
refl 10472
law 10489
subst 10475 10471 10452 10488 10490
+ 10462 1
+ 51 10478
= 10492 10493
+ 8664 1
= 10495 9954
all 10496
spec 23 51 1277
spec 10497 4724 10498
spec 10494 10465 10499
subst 10470 10472 10453 10491 10500
* 51 10459
* 9143 10459
+ 10502 10503
* 51 10462
* 9121 10462
+ 10505 10506
= 10507 1
+ 10459 10503
+ 10462 10506
= 10510 10492
= 10506 1
+ 9143 10450
+ 9121 1
+ 1 9121
= 10514 10515
spec 15 9143 1277
spec 10516 10450 10517
* 9143 4724
+ 9428 10519
* 9121 51
* 9121 9119
+ 10521 10522
= 10523 1
+ 9143 10519
+ 9121 10522
= 10526 10514
= 10522 1
* 1 10448
* 5 10529
* 5 9123
* 17 10531
= 10532 1
* 64 10448
spec 9437 10448 9438
* 59 10448
* 69 9123
* 1 9123
= 10537 10538
= 70 4724
spec 66 5 1277
spec 10540 1 10541
refl 10536
law 10543
subst 10539 59 64 10542 10544
= 1 10537
* 148 1
* 112 59
= 10547 10548
all 10549
spec 86 5 1277
spec 10550 1 10551
spec 84 10448 10552
subst 10546 10536 10530 10553 10544
subst 10533 10536 10534 10545 10554
subst 10533 10534 10450 10535 10555
* 17 4724
* 5 10557
* 112 9119
* 17 10559
= 10560 70
= 10559 1
* 4724 17
* 9119 1
* 5 444
= 10564 10565
spec 85 17 3365
spec 10566 17 10567
* 70 17
* 148 112
= 10570 1109
= 444 1109
spec 66 17 1277
spec 10572 1 10573
refl 10569
law 10575
subst 10571 70 4724 10574 10576
= 1 10570
spec 9367 1 9368
spec 10549 17 10579
subst 10578 10569 10557 10580 10576
subst 10562 10569 10563 10577 10581
subst 10562 10563 10529 10568 10582
refl 10558
law 10584
subst 10561 10557 10529 10583 10585
* 17 444
= 9455 10587
spec 10550 17 10551
spec 10588 4724 10589
subst 10528 10558 10530 10586 10590
subst 10528 10530 10450 10556 10591
refl 10525
law 10593
subst 10527 10519 10450 10592 10594
+ 1 10522
= 10523 10596
spec 53 9143 1277
refl 10520
law 10599
subst 10597 9428 9143 10598 10600
subst 10524 10525 10513 10595 10601
* 9121 372
+ 10521 9455
= 10603 10604
* 9145 8
* 9145 5
+ 10607 9364
= 10606 10608
all 10609
spec 74 9143 1277
spec 10610 51 10611
spec 10605 4724 10612
subst 10512 10520 10513 10602 10613
subst 10512 10513 10465 10518 10614
refl 10509
law 10616
subst 10511 10503 10465 10615 10617
+ 1 10506
= 10507 10619
= 10505 1
* 51 51
* 51 4724
+ 10622 10623
* 51 9119
+ 10622 10625
= 10626 1
+ 51 10623
+ 51 10625
= 10629 372
spec 56 4724 1277
refl 10628
law 10632
subst 10630 10623 4724 10631 10633
+ 1 10625
= 10626 10635
spec 56 51 1277
refl 10624
law 10638
subst 10636 10622 51 10637 10639
subst 10627 10628 10459 10634 10640
* 51 372
+ 10622 55
= 10642 10643
spec 9923 51 9924
spec 10644 4724 10645
subst 10621 10624 10459 10641 10646
refl 10504
law 10648
subst 10620 10502 10459 10647 10649
subst 10508 10509 10466 10618 10650
* 10461 1
+ 55 9455
= 10652 10653
spec 8668 9143 8669
spec 10654 10459 10655
subst 10464 10504 10466 10651 10656
subst 10464 10466 10453 10501 10657
* 10458 580
* 10461 10442
= 10660 10652
= 10442 1
+ 4724 51
+ 1 9119
= 10478 10664
spec 15 4724 1277
spec 10665 51 10666
s 4724
+ 9119 51
= 1 10669
= 10669 1
+ 4724 0
s 10672
+ 9119 0
s 10674
= 10675 193
add0 4724
law 10677
refl 10673
law 10679
subst 10676 10672 4724 10678 10680
addS 4724 0
law 10682
subst 10671 10673 10668 10681 10683
refl 10663
law 10685
subst 10670 10663 10668 10684 10686
= 10442 193
refl 580
law 10689
subst 10688 70 4724 10574 10690
subst 10662 10668 10663 10687 10691
subst 10662 10663 10459 10667 10692
refl 10659
law 10694
subst 10661 580 10459 10693 10695
* 1 10442
= 10455 10697
= 10454 1
+ 9143 51
spec 10516 51 10517
s 9143
+ 9121 51
= 1 10703
= 10703 1
+ 9143 0
s 10706
+ 9121 0
s 10708
= 10709 193
add0 9143
law 10711
refl 10707
law 10713
subst 10710 10706 9143 10712 10714
addS 9143 0
law 10716
subst 10705 10707 10702 10715 10717
refl 10700
law 10719
subst 10704 10700 10702 10718 10720
= 10454 193
spec 10572 5 10573
refl 585
law 10724
subst 10722 69 9143 10723 10725
subst 10699 10702 10700 10721 10726
subst 10699 10700 10458 10701 10727
refl 586
law 10729
subst 10698 585 10458 10728 10730
subst 10457 10659 10460 10696 10731
subst 10457 10460 10453 10658 10732
subst 10456 586 10453 10733 10730
+ 10452 51
+ 9119 9121
+ 10467 10736
+ 10737 51
= 10738 1
+ 51 10451
+ 10450 10740
+ 10467 372
+ 51 10476
= 10742 10743
* 17 9148
+ 10745 8
+ 10745 1
+ 5 10747
= 10746 10748
all 10749
spec 34 10450 1277
spec 10750 51 10751
spec 10744 10451 10752
+ 10451 51
+ 10450 10754
+ 10736 51
+ 10467 10756
= 10757 10476
= 10756 1
+ 4724 10458
+ 9119 372
= 10761 10493
spec 10485 51 10486
spec 10762 9143 10763
+ 4724 10700
+ 9119 10703
= 10766 10478
refl 10765
law 10768
subst 10767 10700 10458 10701 10769
+ 10736 1
+ 9119 10514
= 10771 10772
+ 4893 5
+ 10774 1
= 10775 10481
all 10776
spec 23 4724 1277
spec 10777 9143 10778
spec 10773 51 10779
subst 10759 10765 10760 10770 10780
subst 10759 10760 10740 10764 10781
refl 10755
law 10783
subst 10758 10754 10740 10782 10784
+ 10737 1
+ 10467 10771
= 10786 10787
+ 10745 5
+ 10789 1
= 10790 10746
all 10791
spec 23 10450 1277
spec 10792 10451 10793
spec 10788 51 10794
subst 10739 10755 10741 10785 10795
subst 10739 10741 10453 10753 10796
s 10452
= 1 10738
+ 10452 0
s 10800
+ 10737 0
s 10802
= 10803 193
add0 10452
law 10805
refl 10801
law 10807
subst 10804 10800 10452 10806 10808
addS 10452 0
law 10810
subst 10739 10801 10798 10809 10811
refl 10735
law 10813
subst 10799 10735 10798 10812 10814
= 10446 193
= 10445 1
* 1 9143
+ 10818 5
+ 1 10819
* 17 10820
* 5 9121
+ 10822 17
+ 5 10823
* 112 10824
= 10825 1
* 17 10819
+ 70 10827
* 112 10823
+ 148 10829
= 10830 1
+ 4724 10827
+ 9119 10829
= 10833 10478
= 10829 1
* 17 10818
+ 10836 69
* 112 10822
+ 10838 531
= 10839 1
+ 10450 69
+ 10467 531
= 10842 10476
refl 10841
law 10844
subst 10843 69 9143 10723 10845
+ 1 531
= 10839 10847
= 10838 1
* 17 9143
* 1 10850
* 5 9817
= 10852 59
= 9817 1
* 9143 17
spec 10588 17 10589
* 69 17
= 9823 1109
refl 10857
law 10859
subst 10858 69 9143 10723 10860
= 1 9823
* 531 1
* 112 70
= 10863 10864
spec 9367 5 9368
spec 10865 17 10866
subst 10862 10857 10850 10867 10860
subst 10854 10857 10855 10861 10868
subst 10854 10855 10449 10856 10869
refl 10851
law 10871
subst 10853 10850 10449 10870 10872
* 4724 9143
spec 10566 9143 10567
* 70 9143
* 148 9121
= 10877 9122
refl 10876
law 10879
subst 10878 70 4724 10574 10880
= 1 10877
spec 10549 9143 10579
subst 10882 10876 10836 10883 10880
subst 10849 10876 10874 10881 10884
subst 10849 10874 10851 10875 10885
subst 10849 10851 10450 10873 10886
refl 10837
law 10888
subst 10848 10836 10450 10887 10889
subst 10840 10841 10465 10846 10890
+ 10822 1
* 112 10892
+ 10838 444
= 10893 10894
spec 9337 10818 9338
spec 10895 5 10896
subst 10835 10837 10465 10891 10897
refl 10832
law 10899
subst 10834 10827 10465 10898 10900
+ 1 10829
= 10830 10902
refl 10828
law 10904
subst 10903 70 4724 10574 10905
subst 10831 10832 10471 10901 10906
spec 9337 1 9338
spec 8516 10819 10908
subst 10826 10828 10471 10907 10909
subst 10826 10471 10452 10488 10910
= 10445 444
= 10444 1
+ 10819 1
+ 10823 5
= 10915 1
+ 10818 13
+ 10822 8
+ 5 10892
= 10918 10919
* 17 9145
+ 10921 8
+ 10921 1
+ 5 10923
= 10922 10924
all 10925
spec 34 10818 1277
spec 10926 1 10927
spec 10920 5 10928
+ 10818 8
+ 10822 18
= 10931 10892
refl 10930
law 10933
subst 10932 8 13 8706 10934
+ 10823 1
+ 10822 25
= 10936 10937
+ 10921 5
+ 10939 1
= 10940 10922
all 10941
spec 23 10818 1277
spec 10942 5 10943
spec 10938 1 10944
subst 10916 10930 10917 10935 10945
subst 10916 10917 10820 10929 10946
= 10444 13
= 10443 1
* 5 10459
* 17 10462
= 10951 1
+ 5 10818
spec 7837 10818 7838
* 5 4724
+ 8500 10955
* 17 9119
+ 8503 10957
= 10958 1
+ 5 10955
+ 17 10957
= 10961 25
= 10957 1
* 64 17
spec 9437 17 9438
* 59 17
* 69 112
= 10967 1109
refl 10966
law 10969
subst 10968 59 64 10542 10970
= 1 10967
spec 84 17 10552
subst 10972 10966 10955 10973 10970
subst 10963 10966 10964 10971 10974
subst 10963 10964 10818 10965 10975
refl 10960
law 10977
subst 10962 10955 10818 10976 10978
+ 1 10957
= 10958 10980
refl 10956
law 10982
subst 10981 8500 5 3168 10983
subst 10959 10960 10953 10979 10984
spec 8532 4724 8533
subst 10952 10956 10953 10985 10986
subst 10952 10953 10819 10954 10987
= 10443 70
refl 581
law 10990
subst 10989 580 10459 10693 10991
subst 10949 10950 10819 10988 10992
refl 582
law 10994
subst 10948 581 10819 10993 10995
subst 10913 10914 10820 10947 10996
refl 583
law 10998
subst 10912 582 10820 10997 10999
subst 10817 10821 10452 10911 11000
refl 584
law 11002
subst 10816 583 10452 11001 11003
subst 10447 10798 10735 10815 11004
subst 10447 10735 10453 10797 11005
subst 10447 10453 586 10734 11006
gen 11007
gen 11008
gen 11009
mp 590 10441 11010
intro 11011
* 5144 5
* 5775 1
s 11014
= 11013 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
= 58 330
imp 11023 89
all 11024
spec 6553 193 1277
spec 430 1 1277
mp 430 11026 11027
= 113 127
imp 11029 89
all 11030
imp 11031 89
imp 807 186
imp 1631 11033
spec 10100 17 10101
spec 11034 112 11035
+ 193 5
= 11037 17
spec 599 5 1277
+ 6 17
= 11040 1
+ 51 13
+ 168 5
= 1 11043
= 11043 1
+ 3434 5
= 11046 1
+ 51 18
= 11048 372
refl 9954
law 11050
subst 11049 8 13 8706 11051
+ 3434 1
+ 51 25
= 11053 11054
spec 10497 5 10498
spec 11055 1 11056
subst 11047 9954 11042 11052 11057
= 11043 13
= 168 1
+ 5 51
spec 7837 51 7838
= 1 3462
= 3462 1
+ 5 0
s 11065
= 3470 193
add0 5
law 11068
refl 11066
law 11070
subst 11067 11065 5 11069 11071
addS 5 0
law 11073
subst 11064 11066 6 11072 11074
refl 11061
law 11076
subst 11063 11061 6 11075 11077
subst 11060 11061 8664 11062 11078
refl 7
law 11080
subst 11059 6 8664 11079 11081
subst 11045 10495 11042 11058 11082
subst 11044 7 11042 11083 11081
+ 372 5
spec 10497 1 10498
spec 10496 5 11086
= 11040 42
= 6 1
+ 1 51
spec 15 1 1277
spec 14 51 11091
= 1 11061
= 11061 1
+ 1 0
s 11095
= 11066 193
add0 1
law 11098
refl 11096
law 11100
subst 11097 11095 1 11099 11101
addS 1 0
law 11103
subst 11094 11096 193 11102 11104
refl 11090
law 11106
subst 11093 11090 193 11105 11107
subst 11089 11090 372 11092 11108
refl 11037
law 11110
subst 11088 193 372 11109 11111
subst 11041 11085 11042 11087 11112
subst 11041 11042 7 11084 11113
subst 11041 7 17 1277 11114
mp 11038 11039 11115
intro 11116
mp 601 11036 11117
mp 11032 11118 1277
mp 329 11028 11119
* 6707 5
s 10364
= 11121 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
* 5144 1
* 5143 5143
* 5143 11131
s 11132
= 11130 11133
imp 11134 89
all 11135
= 372 5143
imp 11137 89
all 11138
imp 11139 89
spec 529 558 1277
= 372 299
imp 11142 89
all 11143
imp 11144 89
imp 376 11145
imp 8025 11146
spec 442 168 1277
spec 11147 330 11148
mp 8021 11149 8056
mp 6600 11150 1277
mp 11140 11141 11151
* 736 843
s 11153
* 11154 5
s 10349
= 11155 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
* 298 17
* 298 6706
* 11164 11165
+ 11166 5
* 6707 11167
= 11168 11122
imp 11169 89
all 11170
imp 11171 89
* 296 5143
* 2737 11173
+ 11174 1
spec 11161 11175 1277
* 5144 11175
* 5775 11174
s 11178
= 11177 11179
spec 11170 11174 1277
= 11168 1
* 5144 11174
+ 11183 11130
* 6707 11166
+ 11185 11121
= 11186 1
+ 11183 11133
* 6706 6706
* 6706 11189
s 11190
+ 11185 11191
= 11192 1
* 690 11174
s 11194
+ 11183 11195
* 5713 11166
s 11197
+ 11185 11198
= 11199 1
+ 5144 690
* 11201 11174
s 11202
+ 6707 5713
* 11204 11166
s 11205
* 1 11166
s 11207
= 11206 11208
= 1 5804
= 5804 1
+ 296 168
* 11212 252
s 11213
+ 298 296
* 11215 696
s 11216
= 11217 1
+ 5143 690
s 11219
= 1 11204
+ 6707 1
+ 6706 1
s 11223
= 11222 11224
spec 11 5143 1277
spec 11225 690 11226
refl 11201
law 11228
subst 11221 11201 11220 11227 11229
= 11217 193
* 11215 1
+ 743 486
= 11232 11233
+ 736 5
* 11235 1
+ 7308 59
= 11236 11237
all 11238
spec 80 296 1277
spec 11239 168 11240
spec 11234 252 11241
refl 11214
law 11243
subst 11231 11213 11219 11242 11244
subst 11218 11220 11201 11230 11245
s 3257
= 5804 11247
+ 296 17
s 11249
= 1 11215
addS 296 17
law 11252
refl 11212
law 11254
subst 11251 11212 11250 11253 11255
= 736 193
+ 298 112
= 1 11258
refl 11249
law 11260
subst 11259 11249 127 1277 11261
refl 298
law 11263
subst 11257 127 11249 11262 11264
subst 8675 11250 11212 11256 11265
refl 5775
law 11267
subst 11248 298 11212 11266 11268
subst 11211 11214 11201 11246 11269
subst 11210 5775 11201 11270 11268
refl 11203
law 11272
subst 11209 11201 5775 11271 11273
+ 11183 11194
s 11275
+ 11185 11197
s 11277
= 11278 193
= 1 11205
* 11204 1
* 6707 1
* 5713 1
+ 11282 11283
= 11281 11284
+ 11154 5
* 11286 1
* 11154 1
+ 11288 59
= 11287 11289
all 11290
spec 80 5144 1277
spec 11291 690 11292
spec 11285 11174 11293
refl 11202
law 11295
subst 11280 11202 11275 11294 11296
refl 11276
law 11298
subst 11279 11275 11202 11297 11299
addS 11183 11194
law 11301
subst 11200 11276 11203 11300 11302
subst 11200 11203 11179 11274 11303
+ 11185 193
= 11192 11305
= 1 11197
= 11197 1
* 168 2737
* 252 11173
* 11309 11310
* 696 11165
* 1 11312
= 11313 11190
* 296 11164
= 1 11315
= 11315 1
* 168 5
* 296 11318
* 296 17
* 298 11320
= 11321 743
refl 11319
law 11323
subst 11322 11318 252 1277 11324
+ 10822 9119
+ 9143 11326
+ 5 11327
= 1 11321
= 11321 1
+ 5 9143
* 3436 11331
* 3492 9126
= 11333 1
+ 11331 11326
+ 9126 1
+ 17 10514
= 11336 11337
spec 8406 9143 8407
spec 11338 11326 11339
* 51 11331
* 112 11331
+ 11341 11342
* 51 9126
* 127 9126
+ 11344 11345
= 11346 1
+ 11331 11342
+ 9126 11345
= 11349 11336
= 11345 1
+ 9119 10822
+ 1 4893
= 10482 11353
spec 15 9119 1277
spec 11354 10822 11355
* 112 9143
+ 148 11357
* 127 9121
+ 146 11359
= 11360 1
+ 9119 11357
+ 4893 11359
= 11363 10482
= 11359 1
* 5 531
* 17 3075
= 11367 70
refl 11366
law 11369
subst 11368 531 9121 9524 11370
* 9119 17
* 4893 1
* 17 2581
= 11373 11374
spec 10550 112 10551
spec 11375 17 11376
* 148 17
* 146 112
= 11379 1109
refl 11378
law 11381
subst 11380 148 9119 9852 11382
= 1 11379
* 146 1
* 127 70
= 11385 11386
spec 3383 5 3384
spec 11387 17 11388
subst 11384 11378 11357 11389 11382
subst 11365 11378 11372 11383 11390
subst 11365 11372 11366 11377 11391
subst 11365 11366 10822 11371 11392
refl 11362
law 11394
subst 11364 11357 10822 11393 11395
+ 1 11359
= 11360 11397
refl 11358
law 11399
subst 11398 148 9119 9852 11400
subst 11361 11362 11352 11396 11401
* 127 25
+ 146 2581
= 11403 11404
* 330 8
+ 3379 2586
= 11406 11407
all 11408
spec 74 112 1277
spec 11409 5 11410
spec 11405 9143 11411
subst 11351 11358 11352 11402 11412
subst 11351 11352 11326 11356 11413
refl 11348
law 11415
subst 11350 11342 11326 11414 11416
+ 1 11345
= 11346 11418
= 11344 1
* 51 9143
+ 237 11421
+ 4197 9898
= 11423 1
+ 5 11421
+ 17 9898
= 11426 25
spec 56 9143 1277
refl 11425
law 11429
subst 11427 11421 9143 11428 11430
+ 1 9898
= 11423 11432
refl 11422
law 11434
subst 11433 237 5 9912 11435
subst 11424 11425 11331 11431 11436
spec 9919 9143 9925
subst 11420 11422 11331 11437 11438
refl 11343
law 11440
subst 11419 11341 11331 11439 11441
subst 11347 11348 11335 11417 11442
spec 10019 11331 10020
subst 11334 11343 11335 11443 11444
subst 11334 11335 11328 11340 11445
* 3436 11318
* 3492 11320
= 11448 10017
= 11320 1
* 3434 5
* 3436 17
= 11452 1
+ 237 69
+ 4197 531
= 11455 1
+ 5 69
+ 17 531
= 11458 25
refl 11457
law 11460
subst 11459 69 9143 10723 11461
= 11455 10847
refl 11454
law 11464
subst 11463 237 5 9912 11465
subst 11456 11457 11331 11462 11466
= 9999 10002
spec 8668 17 8669
spec 11468 5 11469
subst 11453 11454 11331 11467 11470
= 11320 4724
refl 11318
law 11473
subst 11472 168 3434 3482 11474
subst 11450 11451 11331 11471 11475
refl 11447
law 11477
subst 11449 11318 11331 11476 11478
* 1 11320
= 11321 11480
subst 11481 296 3436 9498 11324
subst 11330 11447 11332 11479 11482
subst 11330 11332 11328 11446 11483
subst 11329 11319 11328 11484 11324
+ 5 9119
* 3434 11486
+ 17 4893
* 3436 11488
= 11489 1
+ 9143 10822
+ 11486 11491
+ 9121 10921
+ 11488 11493
= 11494 1
+ 9119 11491
+ 5 11496
+ 4893 11493
+ 17 11498
= 11499 25
= 11498 1
+ 9143 11352
+ 4893 10921
+ 9121 11503
= 11504 10514
refl 11502
law 11506
subst 11505 11352 11326 11356 11507
+ 4893 10514
+ 9121 10482
= 11509 11510
+ 948 8
+ 948 1
+ 5 11513
= 11512 11514
all 11515
spec 34 9119 1277
spec 11516 9143 11517
spec 11511 10822 11518
subst 11501 11502 11327 11508 11519
refl 11497
law 11521
subst 11500 11496 11327 11520 11522
+ 11488 1
+ 17 10482
= 11524 11525
spec 8406 9119 8407
spec 11526 11491 11527
subst 11495 11497 11328 11523 11528
* 51 11486
* 17 11486
+ 11530 11531
* 51 11488
* 112 11488
+ 11533 11534
= 11535 1
+ 11486 11531
+ 11488 11534
= 11538 11524
= 11534 1
+ 69 10957
* 112 4893
+ 531 11542
= 11543 1
+ 9143 10957
+ 9121 11542
= 11546 10514
= 11542 1
* 9143 112
spec 10588 112 10589
* 531 127
= 11551 2498
refl 10967
law 11553
subst 11552 69 9143 10723 11554
= 1 11551
spec 10865 112 10866
subst 11556 10967 10957 11557 11554
subst 11548 10967 11549 11555 11558
subst 11548 11549 10822 11550 11559
refl 11545
law 11561
subst 11547 10957 10822 11560 11562
+ 1 11542
= 11543 11564
refl 11541
law 11566
subst 11565 69 9143 10723 11567
subst 11544 11545 11491 11563 11568
* 112 25
+ 531 444
= 11570 11571
spec 9337 5 9338
spec 11572 9119 11573
subst 11540 11541 11491 11569 11574
refl 11537
law 11576
subst 11539 11531 11491 11575 11577
+ 1 11534
= 11535 11579
= 11533 1
+ 237 10625
* 51 4893
+ 4197 11583
= 11584 1
+ 5 10625
+ 17 11583
= 11587 25
spec 56 9119 1277
refl 11586
law 11590
subst 11588 10625 9119 11589 11591
+ 1 11583
= 11584 11593
refl 11582
law 11595
subst 11594 237 5 9912 11596
subst 11585 11586 11486 11592 11597
spec 9919 9119 9925
subst 11581 11582 11486 11598 11599
refl 11532
law 11601
subst 11580 11530 11486 11600 11602
subst 11536 11537 11492 11578 11603
spec 11468 11486 11469
subst 11490 11532 11492 11604 11605
subst 11490 11492 11328 11529 11606
* 3434 2737
* 3436 11164
= 11609 9999
= 11164 1
* 3436 5
* 3492 17
= 11613 1
+ 237 148
+ 4197 146
= 11616 1
+ 5 148
+ 17 146
= 11619 25
refl 11618
law 11621
subst 11620 148 9119 9852 11622
+ 1 146
= 11616 11624
refl 11615
law 11626
subst 11625 237 5 9912 11627
subst 11617 11618 11486 11623 11628
spec 10019 5 10020
subst 11614 11615 11486 11629 11630
= 11164 4724
refl 2737
law 11633
subst 11632 296 3436 9498 11634
subst 11611 11612 11486 11631 11635
refl 11608
law 11637
subst 11610 2737 11486 11636 11638
* 1 11164
= 11315 11640
refl 11309
law 11642
subst 11641 168 3434 3482 11643
subst 11317 11608 11487 11639 11644
subst 11317 11487 11328 11607 11645
subst 11317 11328 11319 11485 11646
subst 11317 11319 5143 11325 11647
subst 11316 11309 5143 11648 11643
* 6706 1
= 11650 11190
= 1 11312
= 11312 1
* 252 296
* 11654 5143
* 696 298
* 11656 6706
* 1 6706
= 11657 11658
* 696 1
= 11660 3257
spec 66 252 1277
spec 11661 296 11662
refl 11655
law 11664
subst 11659 11654 5143 11663 11665
= 1 11657
* 11656 1
* 696 743
= 11668 11669
* 843 5
* 11671 1
* 843 59
= 11672 11673
all 11674
spec 86 252 1277
spec 11675 296 11676
spec 11670 5143 11677
subst 11667 11655 11310 11678 11665
subst 11653 11655 11131 11666 11679
refl 11310
law 11681
subst 11652 11310 11131 11680 11682
refl 11132
law 11684
subst 11651 11131 11310 11683 11685
subst 11314 5143 11309 11649 11686
* 11164 1
* 5713 11688
* 11315 11660
= 11689 11690
* 5759 59
* 843 1
* 299 11693
= 11692 11694
all 11695
* 4111 59
* 1082 70
= 11697 11698
all 11699
all 11700
spec 537 168 1277
spec 11701 252 11702
spec 11696 2737 11703
spec 11691 11173 11704
subst 11308 11311 11132 11687 11705
refl 11194
law 11707
subst 11307 11194 11132 11706 11708
refl 11188
law 11710
subst 11306 11132 11194 11709 11711
subst 11193 11196 11179 11304 11712
+ 11185 1
= 11186 11714
refl 11184
law 11716
subst 11715 11130 11133 1277 11717
subst 11187 11188 11179 11713 11718
+ 11166 1
* 6707 11720
+ 11185 11282
= 11721 11722
* 11154 8
+ 11155 11288
= 11724 11725
all 11726
spec 74 5144 1277
spec 11727 11174 11728
spec 11723 1 11729
subst 11182 11184 11179 11719 11730
mp 11180 11181 11731
intro 11732
mp 11172 11176 11733
intro 11734
mp 11163 1277 11735
intro 11736
gen 11737
mp 11136 11152 11738
intro 11739
dne 11740
mp 11129 1277 11741
intro 11742
gen 11743
mp 11025 11120 11744
intro 11745
dne 11746
mp 11022 1277 11747
intro 11748
gen 11749
mp 367 1277 11750
intro 11751
dne 11752
intro 11753
intro 11754
intro 11755
intro 11756
gen 11757
gen 11758
gen 11759
gen 11760
mp 579 11012 11761
intro 11762
* 3075 69
= 11764 1
* 112 83
* 112 69
* 127 11767
= 11768 1
* 112 9436
* 146 148
= 1 11771
spec 11387 70 11388
refl 533
law 11774
subst 11772 533 11770 11773 11775
= 11768 2581
= 11767 1
* 17 148
= 1 11779
= 11779 1
= 11779 70
refl 9436
law 11783
subst 11782 70 4724 10574 11784
subst 11781 10955 10818 10976 11785
subst 11780 9436 10818 11786 11784
* 17 64
= 11357 1
* 1 69
= 11366 59
refl 11790
law 11792
subst 11791 69 9143 10723 11793
* 4724 5
spec 10566 5 10567
* 70 5
= 11378 4724
refl 11797
law 11799
subst 11798 70 4724 10574 11800
= 1 11378
spec 10549 5 10579
subst 11802 11797 11788 11803 11800
subst 11789 11797 11795 11801 11804
subst 11789 11795 11790 11796 11805
subst 11789 11790 10818 11794 11806
= 11767 444
refl 83
law 11809
subst 11808 59 64 10542 11810
subst 11778 11788 10818 11807 11811
subst 11778 10818 9436 11787 11812
refl 11766
law 11814
subst 11777 83 9436 11813 11815
subst 11769 11770 533 11776 11816
spec 9832 59 9833
subst 11765 11766 533 11817 11818
gen 11819
gen 11820
gen 11821
gen 11822
mp 538 11763 11823
intro 11824
spec 520 1 1277
mp 376 11826 1277
* 168 1
* 17 10448
s 11829
= 11828 11830
imp 11831 89
all 11832
imp 11833 89
s 59
* 6 11835
= 11836 524
spec 11832 11835 1277
s 64
* 193 11839
* 1 1
* 1 11841
s 11842
= 11840 11843
subst 2535 5 193 1277 2543
* 6 5
s 11846
* 5390 11847
= 11848 1
+ 11841 11842
+ 11841 11850
+ 11841 11851
+ 1 11852
+ 1 11853
+ 1 11854
+ 51 11855
+ 51 11856
* 193 193
* 193 11858
s 11859
* 6 6
* 6 11861
s 11862
= 1 11863
= 11863 1
+ 11856 51
+ 522 523
+ 522 11867
+ 522 11868
+ 5 11869
+ 5 11870
+ 5 11871
+ 51 11872
+ 11873 51
= 11874 1
+ 11855 51
+ 51 11876
+ 11872 51
+ 51 11878
= 11879 372
= 11878 1
+ 51 11854
+ 1 11882
spec 9955 11854 9957
+ 11854 51
+ 1 11885
+ 11871 51
+ 5 11887
= 11888 8
= 11887 1
+ 51 11853
+ 1 11891
spec 9955 11853 9957
+ 11853 51
+ 1 11894
+ 11870 51
+ 5 11896
= 11897 8
= 11896 1
+ 51 11852
+ 1 11900
spec 9955 11852 9957
+ 11852 51
+ 1 11903
+ 11869 51
+ 5 11905
= 11906 8
= 11905 1
+ 51 11851
+ 11841 11909
+ 522 372
+ 522 1
+ 51 11912
= 11911 11913
+ 10448 8
+ 10448 1
+ 5 11916
= 11915 11917
all 11918
spec 34 11841 1277
spec 11919 51 11920
spec 11914 11851 11921
+ 11851 51
+ 11841 11923
+ 11868 51
+ 522 11925
= 11926 11912
= 11925 1
+ 51 11850
+ 11841 11929
spec 11914 11850 11921
+ 11850 51
+ 11841 11932
+ 11867 51
+ 522 11934
= 11935 11912
= 11934 1
+ 51 11842
+ 11841 11938
spec 11914 11842 11921
+ 11842 51
+ 11841 11941
+ 523 51
+ 522 11943
= 11944 11912
+ 523 1
+ 1 523
= 11946 11947
spec 15 11842 1277
spec 11948 51 11949
refl 11942
law 11951
subst 11945 11941 11938 11950 11952
+ 11867 1
+ 522 11946
= 11954 11955
+ 10448 5
+ 11957 1
= 11958 11915
all 11959
spec 23 11841 1277
spec 11960 11842 11961
spec 11956 51 11962
subst 11937 11942 11939 11953 11963
subst 11937 11939 11929 11940 11964
refl 11933
law 11966
subst 11936 11932 11929 11965 11967
+ 11868 1
+ 522 11954
= 11969 11970
spec 11960 11850 11961
spec 11971 51 11972
subst 11928 11933 11930 11968 11973
subst 11928 11930 11909 11931 11974
refl 11924
law 11976
subst 11927 11923 11909 11975 11977
+ 11869 1
+ 522 11969
= 11979 11980
spec 11960 11851 11961
spec 11981 51 11982
subst 11908 11924 11910 11978 11983
subst 11908 11910 11900 11922 11984
refl 11904
law 11986
subst 11907 11903 11900 11985 11987
+ 11870 1
+ 5 11979
= 11989 11990
spec 22 11852 8449
spec 11991 51 11992
subst 11899 11904 11901 11988 11993
subst 11899 11901 11891 11902 11994
refl 11895
law 11996
subst 11898 11894 11891 11995 11997
+ 11871 1
+ 5 11989
= 11999 12000
spec 22 11853 8449
spec 12001 51 12002
subst 11890 11895 11892 11998 12003
subst 11890 11892 11882 11893 12004
refl 11886
law 12006
subst 11889 11885 11882 12005 12007
+ 11872 1
+ 5 11999
= 12009 12010
spec 22 11854 8449
spec 12011 51 12012
subst 11881 11886 11883 12008 12013
subst 11881 11883 11856 11884 12014
refl 11877
law 12016
subst 11880 11876 11856 12015 12017
+ 11873 1
+ 51 12009
= 12019 12020
spec 10497 11855 10498
spec 12021 51 12022
subst 11875 11877 11857 12018 12023
s 11856
= 1 11874
+ 11856 0
s 12027
+ 11873 0
s 12029
= 12030 193
add0 11856
law 12032
refl 12028
law 12034
subst 12031 12027 11856 12033 12035
addS 11856 0
law 12037
subst 11875 12028 12025 12036 12038
refl 11866
law 12040
subst 12026 11866 12025 12039 12041
= 11863 193
= 11862 1
+ 1 11841
+ 1 12045
+ 51 12046
* 372 12047
+ 5 522
+ 5 12049
+ 51 12050
* 8664 12051
= 12052 1
+ 1 11851
+ 12047 12054
+ 5 11868
+ 12051 12056
= 12057 1
+ 12046 12054
+ 51 12059
+ 12050 12056
+ 51 12061
= 12062 372
= 12061 1
+ 12045 12054
+ 1 12065
+ 12049 12056
+ 5 12067
= 12068 8
= 12067 1
+ 11841 12054
+ 1 12071
+ 522 12056
+ 5 12073
= 12074 8
+ 522 8
+ 5 11912
= 12076 12077
spec 11919 1 11920
spec 12078 11851 12079
refl 12072
law 12081
subst 12075 12071 11853 12080 12082
+ 12049 1
= 12084 12077
spec 22 11841 8449
spec 12085 12054 12086
subst 12070 12072 11854 12083 12087
refl 12066
law 12089
subst 12069 12065 11854 12088 12090
+ 12050 1
+ 5 12084
= 12092 12093
spec 22 12045 8449
spec 12094 12054 12095
subst 12064 12066 11855 12091 12096
refl 12060
law 12098
subst 12063 12059 11855 12097 12099
+ 12051 1
+ 51 12092
= 12101 12102
spec 10497 12046 10498
spec 12103 12054 12104
subst 12058 12060 11856 12100 12105
* 51 12047
* 1 12047
+ 12107 12108
* 51 12051
* 5 12051
+ 12110 12111
= 12112 1
+ 12047 12108
+ 12051 12111
= 12115 12101
= 12111 1
* 1 12046
+ 52 12118
* 5 12050
+ 8500 12120
= 12121 1
+ 1 12118
+ 5 12120
= 12124 8
= 12120 1
* 1 12045
+ 11841 12127
* 5 12049
+ 522 12129
= 12130 11912
* 5 8
+ 522 59
= 12132 12133
spec 73 1 8553
spec 12134 11841 12135
refl 12128
law 12137
subst 12131 12127 11850 12136 12138
spec 12134 12045 12135
subst 12126 12128 11851 12139 12140
refl 12123
law 12142
subst 12125 12118 11851 12141 12143
+ 1 12120
= 12121 12145
refl 12119
law 12147
subst 12146 52 1 8561 12148
subst 12122 12123 12054 12144 12149
spec 8568 12046 8569
subst 12117 12119 12054 12150 12151
refl 12114
law 12153
subst 12116 12108 12054 12152 12154
+ 1 12111
= 12112 12156
= 12110 1
* 51 12046
+ 10622 12159
* 51 12050
+ 10622 12161
= 12162 1
+ 51 12159
+ 51 12161
= 12165 372
= 12161 1
* 51 12045
+ 55 12168
* 51 12049
+ 237 12170
= 12171 1
+ 1 12168
+ 5 12170
= 12174 8
= 12170 1
* 51 11841
+ 55 12177
* 51 522
+ 237 12179
= 12180 1
+ 1 12177
+ 5 12179
= 12183 8
spec 56 11841 1277
refl 12182
law 12186
subst 12184 12177 11841 12185 12187
+ 1 12179
= 12180 12189
refl 12178
law 12191
subst 12190 55 1 9050 12192
subst 12181 12182 12045 12188 12193
spec 9923 1 9924
spec 9922 11841 12195
subst 12176 12178 12045 12194 12196
refl 12173
law 12198
subst 12175 12168 12045 12197 12199
+ 1 12170
= 12171 12201
refl 12169
law 12203
subst 12202 55 1 9050 12204
subst 12172 12173 12046 12200 12205
spec 9922 12045 12195
subst 12167 12169 12046 12206 12207
refl 12164
law 12209
subst 12166 12159 12046 12208 12210
+ 1 12161
= 12162 12212
refl 12160
law 12214
subst 12213 10622 51 10637 12215
subst 12163 12164 12047 12211 12216
spec 10644 12046 10645
subst 12158 12160 12047 12217 12218
refl 12109
law 12220
subst 12157 12107 12047 12219 12221
subst 12113 12114 12055 12155 12222
spec 8668 1 8669
spec 8667 12047 12224
subst 12053 12109 12055 12223 12225
subst 12053 12055 11856 12106 12226
* 372 11858
* 8664 11861
= 12229 8665
= 11861 1
* 372 372
* 8664 8664
= 12233 1
+ 372 12045
spec 10496 12045 11086
* 1 372
+ 10642 12237
* 51 8664
* 5 8664
+ 12239 12240
= 12241 1
+ 372 12237
+ 8664 12240
= 12244 10495
= 12240 1
+ 52 11841
+ 8500 522
+ 1 522
= 12248 12249
refl 12247
law 12251
subst 12250 52 1 8561 12252
spec 8568 1 8569
subst 12246 12247 12045 12253 12254
refl 12243
law 12256
subst 12245 12237 12045 12255 12257
+ 1 12240
= 12241 12259
= 12239 1
+ 10622 237
= 12262 1
+ 51 55
+ 51 237
= 12265 372
refl 12264
law 12267
subst 12266 55 1 9050 12268
+ 1 237
= 12262 12270
refl 10643
law 12272
subst 12271 10622 51 10637 12273
subst 12263 12264 372 12269 12274
spec 10644 1 10645
subst 12261 10643 372 12275 12276
refl 12238
law 12278
subst 12260 10642 372 12277 12279
subst 12242 12243 12235 12258 12280
spec 8667 372 12224
subst 12234 12238 12235 12281 12282
subst 12234 12235 12047 12236 12283
* 372 193
* 8664 6
= 12286 8665
refl 12285
law 12288
subst 12287 193 372 11109 12289
* 1 6
= 11861 12291
refl 11858
law 12293
subst 12292 193 372 11109 12294
subst 12231 12285 12232 12290 12295
subst 12231 12232 12047 12284 12296
refl 12228
law 12298
subst 12230 11858 12047 12297 12299
* 1 11861
= 11862 12301
refl 11859
law 12303
subst 12302 193 372 11109 12304
subst 12044 12228 12048 12300 12305
subst 12044 12048 11856 12227 12306
refl 11860
law 12308
subst 12043 11859 11856 12307 12309
subst 11865 12025 11866 12042 12310
subst 11865 11866 11857 12024 12311
subst 11864 11860 11857 12312 12309
+ 51 372
+ 51 12045
* 12314 12315
+ 51 8664
+ 51 12049
* 12317 12318
= 12319 1
+ 1 12054
+ 51 12321
+ 12315 12322
+ 5 12056
+ 51 12324
+ 12318 12325
= 12326 1
+ 12045 12322
+ 51 12328
+ 12049 12325
+ 51 12330
= 12331 372
= 12330 1
+ 11841 12322
+ 1 12334
+ 522 12325
+ 5 12336
= 12337 8
= 12336 1
+ 11841 12321
+ 51 12340
+ 522 12324
+ 51 12342
= 12343 372
= 12342 1
spec 12078 12054 12079
subst 12345 12072 11854 12083 12346
refl 12341
law 12348
subst 12344 12340 11854 12347 12349
spec 11914 12321 11921
subst 12339 12341 11882 12350 12351
refl 12335
law 12353
subst 12338 12334 11882 12352 12354
spec 12085 12322 12086
subst 12333 12335 11883 12355 12356
subst 12333 11883 11856 11884 12357
refl 12329
law 12359
subst 12332 12328 11856 12358 12360
+ 12318 1
+ 51 12084
= 12362 12363
spec 10497 12045 10498
spec 12364 12322 12365
subst 12327 12329 11857 12361 12366
* 51 12315
* 372 12315
+ 12368 12369
* 51 12318
* 8664 12318
+ 12371 12372
= 12373 1
+ 12315 12369
+ 12318 12372
= 12376 12362
= 12372 1
+ 1 11850
+ 12315 12379
+ 5 11867
+ 12318 12381
= 12382 1
+ 12045 12379
+ 51 12384
+ 12049 12381
+ 51 12386
= 12387 372
= 12386 1
+ 11841 12379
+ 1 12390
+ 522 12381
+ 5 12392
= 12393 8
spec 12078 11850 12079
refl 12391
law 12396
subst 12394 12390 12054 12395 12397
spec 12085 12379 12086
subst 12389 12391 12321 12398 12399
refl 12385
law 12401
subst 12388 12384 12321 12400 12402
spec 12364 12379 12365
subst 12383 12385 12322 12403 12404
* 1 12315
+ 12368 12406
* 5 12318
+ 12371 12408
= 12409 1
+ 12315 12406
+ 12318 12408
= 12412 12362
= 12408 1
+ 52 12127
+ 8500 12129
= 12416 1
+ 1 12127
+ 5 12129
= 12419 8
refl 12418
law 12421
subst 12420 12127 11850 12136 12422
+ 1 12129
= 12416 12424
refl 12415
law 12426
subst 12425 52 1 8561 12427
subst 12417 12418 12379 12423 12428
spec 8568 12045 8569
subst 12414 12415 12379 12429 12430
refl 12411
law 12432
subst 12413 12406 12379 12431 12433
+ 1 12408
= 12409 12435
= 12371 1
+ 10622 12168
+ 10622 12170
= 12439 1
+ 51 12168
+ 51 12170
= 12442 372
refl 12441
law 12444
subst 12443 12168 12045 12197 12445
= 12439 12201
refl 12438
law 12448
subst 12447 10622 51 10637 12449
subst 12440 12441 12315 12446 12450
spec 10644 12045 10645
subst 12437 12438 12315 12451 12452
refl 12407
law 12454
subst 12436 12368 12315 12453 12455
subst 12410 12411 12380 12434 12456
spec 8667 12315 12224
subst 12378 12407 12380 12457 12458
subst 12378 12380 12322 12405 12459
refl 12375
law 12461
subst 12377 12369 12322 12460 12462
+ 1 12372
= 12373 12464
refl 12370
law 12466
subst 12465 12368 12315 12453 12467
subst 12374 12375 12323 12463 12468
* 12317 1
+ 55 8665
= 12470 12471
spec 8668 372 8669
spec 12472 12315 12473
subst 12320 12370 12323 12469 12474
subst 12320 12323 11857 12367 12475
* 193 1
s 12477
* 12314 12478
* 12317 11847
= 12480 12470
= 11847 1
+ 12045 51
+ 12049 51
= 12484 1
+ 51 11841
+ 1 12486
spec 9955 11841 9957
+ 11841 51
+ 1 12489
+ 522 51
+ 5 12491
= 12492 8
= 11912 12249
spec 15 11841 1277
spec 12494 51 12495
refl 12490
law 12497
subst 12493 12489 12486 12496 12498
spec 12085 51 12086
subst 12485 12490 12487 12499 12500
subst 12485 12487 12315 12488 12501
s 12045
= 1 12484
+ 12045 0
s 12505
+ 12049 0
s 12507
= 12508 193
add0 12045
law 12510
refl 12506
law 12512
subst 12509 12505 12045 12511 12513
addS 12045 0
law 12515
subst 12485 12506 12503 12514 12516
refl 12483
law 12518
subst 12504 12483 12503 12517 12519
= 11847 193
= 11846 1
* 372 1
* 8664 5
= 12524 1
+ 55 11841
+ 237 522
= 12527 12249
refl 12526
law 12529
subst 12528 55 1 9050 12530
spec 8667 1 12224
subst 12525 12526 12045 12531 12532
= 11846 64
refl 12477
law 12535
subst 12534 193 372 11109 12536
subst 12522 12523 12045 12533 12537
refl 12478
law 12539
subst 12521 12477 12045 12538 12540
subst 12482 12503 12483 12520 12541
subst 12482 12483 12315 12502 12542
refl 12479
law 12544
subst 12481 12478 12315 12543 12545
* 1 11847
= 11848 12547
s 193
= 5390 1
+ 372 51
+ 8664 51
= 12552 1
+ 51 11090
+ 51 11061
= 12555 372
refl 12554
law 12557
subst 12556 11090 372 11092 12558
spec 10496 51 11086
subst 12553 12554 12314 12559 12560
s 372
= 1 12552
+ 372 0
s 12564
+ 8664 0
s 12566
= 12567 193
add0 372
law 12569
refl 12565
law 12571
subst 12568 12564 372 12570 12572
addS 372 0
law 12574
subst 12553 12565 12562 12573 12575
refl 12551
law 12577
subst 12563 12551 12562 12576 12578
= 5390 193
refl 12549
law 12581
subst 12580 193 372 11109 12582
subst 12550 12562 12551 12579 12583
subst 12550 12551 12314 12561 12584
* 12549 12478
refl 12586
law 12587
subst 12548 12549 12314 12585 12588
subst 11849 12479 12316 12546 12589
subst 11849 12316 11857 12476 12590
subst 11849 11857 11860 12313 12591
subst 11844 193 5 11845 12592
mp 11837 11838 12593
intro 12594
mp 11834 1277 12595
intro 12596
gen 12597
mp 196 11827 12598
intro 12599
dne 12600
intro 12601
gen 12602
mp 530 11825 12603
intro 12604
spec 198 1 1277
mp 376 2404 1277
mp 2400 12607 2414
intro 12608
mp 192 12606 12609
intro 12610
gen 12611
mp 521 12605 12612
intro 12613
imp 508 89
all 12615
= 7100 17
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 788 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
* 193 5
spec 498 12627 1277
spec 12626 17 12628
imp 796 89
all 12630
imp 12631 89
spec 12630 1 1277
imp 7107 796
* 559 1
+ 12635 5
= 12636 252
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 4858 12641
imp 12642 89
imp 12643 4867
all 12644
= 501 696
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 262 12650
imp 12651 89
= 696 264
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 262 12657
imp 12658 89
imp 12652 12659
all 12660
all 12661
spec 512 112 1277
spec 12662 17 12663
spec 12645 5 12664
spec 12634 1 12665
mp 508 12666 1277
mp 271 12633 12667
intro 12668
mp 12632 1277 12669
intro 12670
gen 12671
mp 12616 12629 12672
intro 12673
dne 12674
gen 12675
gen 12676
gen 12677
mp 519 12614 12678
intro 12679
mp 507 1277 7246
intro 12681
dne 12682
mp 262 1277 12683
mp 505 1277 1277
intro 12685
intro 12686
mp 507 1277 12687
intro 12688
dne 12689
spec 642 1 1277
= 330 1
= 1 7259
subst 12693 501 127 1277 7270
subst 12692 501 264 7271 12694
mp 265 12691 12695
intro 12696
mp 644 1277 12697
intro 12698
gen 12699
mp 504 12690 12700
intro 12701
dne 12702
mp 268 12684 12703
intro 12704
intro 12705
gen 12706
gen 12707
gen 12708
gen 12709
mp 513 12680 12710
intro 12711
= 487 168
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 485 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 497 12722
all 12723
= 7 168
imp 12725 89
all 12726
imp 12727 89
+ 11828 5
= 12729 0
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 12728 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
ind 497
+ 58 0
= 12741 0
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 430 12746
imp 12747 89
spec 12737 0 1277
mp 430 1277 11027
* 193 0
+ 12751 0
= 12752 0
spec 12743 0 1277
* 6 0
+ 12755 0
= 12756 1
mul0 193
law 12758
add0 12751
law 12760
subst 12757 12751 0 12759 12761
mp 12753 12754 12762
intro 12763
mp 12745 12750 12764
intro 12765
mp 12748 12749 12766
intro 12767
mp 12739 12740 12768
+ 743 5
= 12770 296
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 10123 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
mp 491 1277 1277
intro 12781
intro 12782
mp 493 1277 12783
intro 12784
dne 12785
+ 7308 5
= 12787 298
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 10210 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
= 6 296
imp 12798 89
= 5082 298
imp 12800 89
all 12801
imp 12802 89
+ 743 168
= 12804 296
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 12803 12809
imp 12810 89
spec 12795 6 1277
imp 11060 89
= 5087 5
imp 12814 89
all 12815
imp 12816 89
imp 12813 12817
imp 4304 12818
spec 210 6 1277
spec 12819 296 12820
mp 6425 12821 1277
mp 12799 12822 1277
mp 12803 1277 12823
+ 486 6
= 12825 168
spec 12806 1 1277
+ 299 168
= 12828 1
s 487
s 7292
= 12831 193
refl 12830
law 12833
subst 12832 487 17 1277 12834
addS 486 5
law 12836
subst 12829 12830 168 12835 12837
mp 12826 12827 12838
intro 12839
mp 12808 12824 12840
intro 12841
mp 12811 12812 12842
intro 12843
mp 12797 1277 12844
intro 12845
+ 743 0
= 12847 296
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 8025 12852
imp 12853 89
spec 12795 0 1277
spec 430 112 1277
mp 8025 1277 12856
* 296 193
+ 12858 0
= 12859 168
spec 12849 193 1277
+ 7735 0
= 12862 1
+ 486 296
= 7576 1
+ 64 1
+ 64 168
= 12866 12867
= 1 298
subst 1971 6 296 1277 1973
refl 296
law 12871
subst 12869 296 6 12870 12872
+ 58 6
refl 12874
law 12875
subst 12868 6 296 12873 12876
subst 12865 12825 168 12838 12877
mulS 296 1
law 12879
add0 12858
law 12881
subst 12863 12858 12864 12880 12882
subst 12863 12864 168 12878 12883
mp 12860 12861 12884
intro 12885
mp 12851 12857 12886
intro 12887
mp 12854 12855 12888
intro 12889
mp 12797 1277 12890
intro 12891
mp 12799 12846 12892
intro 12893
dne 12894
mp 12797 1277 12895
intro 12896
gen 12897
mp 490 12786 12898
intro 12899
dne 12900
intro 12901
mp 493 1277 7466
intro 12903
dne 12904
mp 485 12902 12905
mp 12780 1277 12906
intro 12907
gen 12908
mp 496 1277 12909
intro 12910
dne 12911
intro 12912
gen 12913
mp 12724 12769 12914
gen 12915
mp 499 12712 12916
intro 12917
= 8 296
imp 12919 89
all 12920
imp 12921 89
imp 12922 467
imp 376 12923
all 12924
imp 12925 471
imp 12926 89
imp 12927 89
imp 376 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 479 12933
all 12934
= 8 0
imp 12936 89
all 12937
imp 12938 89
imp 12939 467
imp 376 12940
all 12941
imp 12942 200
imp 12943 89
imp 12944 89
imp 376 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
ind 479
= 59 168
imp 12952 89
all 12953
imp 12954 89
imp 12939 12955
imp 376 12956
all 12957
imp 102 89
imp 12958 12959
imp 12960 89
imp 12961 89
imp 430 12962
imp 12963 89
spec 12948 193 1277
= 372 0
imp 12966 89
all 12967
imp 12968 89
spec 181 0 1277
spec 1959 1 1960
spec 1958 0 12971
mp 376 12972 1277
mp 12939 12973 1277
mp 12969 12970 12974
intro 12975
dne 12976
intro 12977
intro 12978
gen 12979
mp 12958 1277 12980
mp 102 12981 7082
intro 12982
mp 12961 12750 12983
intro 12984
mp 12964 12965 12985
intro 12986
mp 12950 12951 12987
= 8 298
imp 12989 89
all 12990
imp 12991 89
imp 12992 467
imp 376 12993
all 12994
imp 807 89
imp 12995 12996
imp 12997 89
imp 12998 89
imp 376 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
* 5 168
= 372 13005
imp 13006 89
all 13007
imp 13008 89
* 17 296
= 59 13010
imp 13011 89
all 13012
imp 13013 89
imp 12922 13014
imp 376 13015
all 13016
= 113 13005
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13017 13022
imp 13023 89
imp 13024 89
imp 13009 13025
imp 13026 89
spec 13002 12291 1277
= 372 168
imp 13029 89
all 13030
imp 13031 89
spec 441 6 2545
mp 376 13033 1277
spec 430 5 1277
mp 13032 13034 13035
mp 13009 1277 13036
imp 1971 89
= 70 112
imp 13039 89
all 13040
imp 13041 89
= 70 148
imp 13043 89
all 13044
imp 13045 89
imp 13042 13046
spec 455 1 1277
spec 454 5 13048
spec 13047 168 13049
imp 546 594
imp 376 13051
spec 13052 1 1277
mp 376 13053 1277
spec 457 17 10330
spec 209 168 10328
mp 12922 13056 1277
mp 13038 13057 1277
mp 485 13055 13058
mp 463 13054 13059
mp 467 13050 13060
mp 13014 1277 13061
intro 13062
= 64 13005
spec 13012 5 1277
= 4724 13010
subst 2411 1 168 1277 2413
* 1 296
= 486 13068
spec 66 168 1277
spec 13069 5 13070
subst 13066 168 1 13067 13071
mp 13064 13065 13072
intro 13073
mp 13014 1277 13074
intro 13075
mp 13038 13063 13076
intro 13077
dne 13078
intro 13079
intro 13080
gen 13081
mp 13017 1277 13082
= 8 13005
imp 13084 89
all 13085
imp 13086 89
spec 6218 1 6219
spec 7974 12291 13088
mp 121 13089 1277
spec 382 1 1277
spec 381 6 13091
mp 13032 13092 13035
mp 13087 13090 13093
mp 13021 13083 13094
intro 13095
mp 13024 13037 13096
intro 13097
mp 13027 13028 13098
intro 13099
intro 13100
mp 121 1277 1277
intro 13102
intro 13103
mp 472 1277 13104
intro 13105
dne 13106
mp 121 13101 13107
intro 13108
mp 470 1277 1277
intro 13110
intro 13111
mp 472 1277 13112
intro 13113
dne 13114
mp 470 13109 13115
intro 13116
mp 473 1277 1277
intro 13118
intro 13119
mp 475 1277 13120
intro 13121
dne 13122
mp 473 13117 13123
intro 13124
mp 475 1277 6386
intro 13126
dne 13127
mp 376 13125 13128
intro 13129
mp 476 13130 1277
mp 13004 1277 13131
intro 13132
gen 13133
mp 478 1277 13134
intro 13135
dne 13136
intro 13137
gen 13138
mp 12935 12988 13139
gen 13140
mp 481 12918 13141
intro 13142
+ 3462 1
= 13144 11061
imp 13145 89
all 13146
imp 13147 89
= 3517 18
imp 13149 89
all 13150
imp 13151 89
imp 13152 7972
all 13153
spec 166 5 1277
spec 13154 1 13155
spec 164 51 13156
= 169 11061
imp 13158 89
all 13159
imp 13160 89
= 13144 168
imp 13162 89
all 13163
imp 13164 89
+ 3467 1
= 13166 296
imp 13167 89
all 13168
imp 13169 89
= 13166 5
imp 13171 89
all 13172
imp 13173 89
imp 4304 13174
imp 13170 13175
+ 3504 1
= 13177 17
imp 13178 89
all 13179
imp 13180 89
= 13177 5
imp 13182 89
all 13183
imp 13184 89
imp 108 13185
imp 13181 13186
all 13187
spec 125 11061 1277
spec 13188 6 13189
spec 13176 11090 13190
= 11061 6
imp 11064 13174
spec 110 11061 1277
spec 13193 6 13194
subst 1971 6 8664 11079 1973
subst 11064 8664 6 13196 11062
mp 13192 13195 13197
mp 13165 13191 13198
= 7 11061
imp 13200 89
all 13201
imp 13202 89
= 297 168
imp 13204 89
all 13205
imp 13206 89
imp 186 4304
imp 13207 13208
spec 4317 193 4318
spec 13209 11090 13210
mp 173 13211 1277
= 193 11090
imp 11089 186
spec 110 193 1277
spec 13214 11090 13215
subst 11093 11090 372 11092 11107
subst 11089 372 11090 13217 11109
mp 13213 13216 13218
mp 13203 13212 13219
mp 13161 13199 13220
mp 13148 13157 13221
intro 13222
gen 13223
gen 13224
mp 459 13143 13225
intro 13226
= 2581 531
imp 13228 89
all 13229
imp 13230 89
* 112 64
= 13232 69
spec 13229 64 1277
* 127 9143
= 13235 1
* 444 5
* 2670 17
= 13238 4724
refl 13237
law 13240
subst 13239 444 17 1277 13241
= 1 13238
spec 3378 5 3385
subst 13243 13237 13232 13244 13241
subst 13236 13237 69 13242 13245
mp 13233 13234 13246
intro 13247
mp 13231 1277 13248
intro 13249
gen 13250
mp 447 1277 13251
intro 13252
dne 13253
intro 13254
gen 13255
gen 13256
gen 13257
mp 456 13227 13258
intro 13259
+ 10622 1
= 13261 69
imp 13262 89
all 13263
imp 13264 89
= 372 10622
imp 13266 89
all 13267
imp 13268 89
= 13261 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 376
imp 13269 13274
spec 1959 10622 1960
spec 13275 59 13276
= 51 10622
= 51 1
imp 13279 376
spec 110 51 1277
spec 13280 10622 13281
= 1 10622
refl 10622
law 13284
subst 13283 10622 51 10637 13285
mp 13278 13282 13286
mp 13269 13277 13287
= 13261 148
imp 13289 89
all 13290
imp 13291 89
imp 376 13292
imp 671 13293
= 8036 2670
imp 13295 89
all 13296
imp 13297 89
imp 108 13298
imp 542 13299
all 13300
spec 8051 5 8052
spec 13301 51 13302
spec 13294 1 13303
mp 435 13304 1277
mp 376 13305 1277
mp 13265 13288 13306
intro 13307
intro 13308
gen 13309
gen 13310
mp 443 13260 13311
intro 13312
imp 97 430
spec 175 0 1277
spec 13314 1 13315
mp 97 13316 10105
gen 13317
mp 431 13313 13318
intro 13319
= 51 244
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 242 13325
imp 13326 89
= 51 264
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 262 13332
imp 13333 89
s 3361
+ 13335 1
= 13336 278
imp 13337 89
all 13338
imp 13339 89
+ 283 3361
= 51 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
imp 13334 13348
imp 395 13349
all 13350
all 13351
imp 13327 89
imp 13352 13353
imp 13354 89
imp 13355 89
imp 13327 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
spec 423 51 1277
s 10622
= 217 13363
imp 13364 89
all 13365
imp 13366 89
* 1 13363
+ 13368 51
= 51 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13367 13374
imp 13375 89
* 168 51
s 13377
= 7 13378
imp 13379 89
all 13380
imp 13381 89
* 1 13378
+ 13383 5
= 51 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13382 13389
imp 13390 89
s 9119
+ 13392 1
* 276 51
s 13394
= 13393 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 9119
= 51 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
imp 13391 13408
imp 395 13409
all 13410
all 13411
imp 13376 89
imp 13412 13413
imp 13414 89
imp 13415 89
imp 13376 13416
imp 13417 89
spec 13359 51 1277
+ 216 0
= 13420 13363
spec 13365 0 1277
= 13420 1
+ 51 51
= 1 13363
= 13363 1
= 1 13424
= 13424 1
+ 51 0
s 13429
= 13430 193
add0 51
law 13432
refl 13430
law 13434
subst 13431 13429 51 13433 13435
addS 51 0
law 13437
subst 13428 13430 216 13436 13438
refl 13424
law 13440
subst 13427 13424 216 13439 13441
= 13363 193
refl 13363
law 13444
subst 13443 10622 51 10637 13445
subst 13426 216 13424 13442 13446
subst 13425 13363 13424 13447 13445
+ 13424 0
add0 13424
law 13450
= 13420 11095
refl 13420
law 13453
subst 13452 216 13424 13442 13454
subst 13423 13449 13424 13451 13455
subst 13423 13424 13363 13448 13456
mp 13421 13422 13457
intro 13458
mp 13367 1277 13459
* 0 13363
+ 13461 51
= 51 13462
spec 13371 0 1277
= 1 13462
= 13462 1
+ 0 51
spec 3 51 1277
= 13462 11090
= 13461 1
* 0 13424
spec 49 13424 1277
= 13461 48
refl 13461
law 13474
subst 13473 13363 13424 13447 13475
subst 13470 13471 0 13472 13476
refl 13462
law 13478
subst 13469 13461 0 13477 13479
subst 13466 13467 51 13468 13480
subst 13465 13462 51 13481 13479
mp 13463 13464 13482
intro 13483
mp 13373 13460 13484
intro 13485
mp 13376 1277 13486
mp 13412 1277 6481
mp 13376 13488 13486
intro 13489
mp 13415 13487 13490
intro 13491
mp 13418 13419 13492
intro 13493
mp 13361 13362 13494
intro 13495
gen 13496
mp 426 13320 13497
intro 13498
+ 148 1
= 13500 17
imp 13501 89
all 13502
imp 13503 89
= 113 148
imp 13505 89
all 13506
imp 13507 89
= 128 146
imp 13509 89
all 13510
imp 13511 89
= 147 5
imp 13513 89
all 13514
imp 13515 89
imp 13516 807
imp 13512 13517
spec 6218 70 6219
spec 13518 5 13519
= 128 2670
imp 13521 89
all 13522
imp 13523 89
imp 376 13524
spec 382 17 1277
spec 13525 1 13526
imp 2401 376
imp 97 13528
spec 210 0 1277
spec 13529 1 13530
mp 97 13531 10105
refl 0
law 13533
subst 191 0 1 1277 13534
mp 191 1277 13535
intro 13536
mp 2401 13532 13537
mp 376 13527 13538
mp 13508 13520 13539
= 148 1
imp 13541 13516
spec 110 70 1277
spec 13542 5 13543
mp 384 13544 1277
mp 13504 13540 13545
intro 13546
= 5 0
* 17 0
mul0 17
law 13550
= 148 444
refl 70
law 13553
subst 13552 1 0 1277 13554
subst 13541 13549 0 13551 13555
= 1 148
subst 13557 70 5 1277 13554
subst 3816 70 0 13556 13558
mp 13548 1277 13559
intro 13560
mp 192 13547 13561
mp 117 1277 13562
intro 13563
gen 13564
mp 386 1277 13565
intro 13566
dne 13567
intro 13568
intro 13569
gen 13570
gen 13571
mp 391 13499 13572
intro 13573
+ 8503 1
= 13575 69
imp 13576 89
all 13577
imp 13578 89
= 25 8503
imp 13580 89
all 13581
imp 13582 89
= 113 9324
imp 13584 89
all 13585
imp 13586 89
+ 9324 1
= 13588 5
imp 13589 89
all 13590
imp 13591 89
imp 13592 121
imp 13587 13593
spec 7975 8500 7976
spec 13594 59 13595
= 5 8500
imp 3816 121
spec 110 5 1277
spec 13598 8500 13599
= 1 8503
refl 8500
law 13602
subst 13601 8500 5 3168 13603
mp 13597 13600 13604
mp 13583 13596 13605
= 13588 148
imp 13607 89
all 13608
imp 13609 89
imp 376 13610
imp 10145 13611
= 147 2670
imp 13613 89
all 13614
imp 13615 89
imp 108 13616
imp 8017 13617
all 13618
= 1333 112
imp 13620 89
all 13621
imp 13622 89
* 330 17
+ 13624 1
= 13625 148
imp 13626 89
all 13627
imp 13628 89
imp 108 13629
imp 13623 13630
all 13631
all 13632
spec 157 5 1277
spec 13633 5 13634
spec 13619 51 13635
spec 13612 1 13636
mp 6417 13637 6419
mp 376 13638 1277
mp 13579 13606 13639
intro 13640
gen 13641
gen 13642
mp 383 13574 13643
intro 13644
imp 2411 89
spec 209 5 10328
imp 471 463
spec 206 5 1277
spec 13648 1 13649
mp 200 13650 1277
mp 204 13647 13651
spec 13598 1 13599
subst 2411 1 5 1277 2413
mp 104 13653 13654
mp 108 1277 13655
intro 13656
mp 13646 13652 13657
intro 13658
gen 13659
gen 13660
mp 371 13645 13661
intro 13662
mp 355 1277 1277
intro 13664
intro 13665
mp 357 1277 13666
intro 13667
dne 13668
mp 352 1277 1277
intro 13670
intro 13671
mp 354 13669 13672
intro 13673
dne 13674
mp 221 13675 1277
mp 225 13676 1277
intro 13677
intro 13678
intro 13679
gen 13680
gen 13681
gen 13682
mp 364 13663 13683
intro 13684
spec 4317 1 4318
spec 10099 5 13686
spec 5371 1 5372
mp 108 13688 1277
mp 187 13689 1277
mp 186 13687 13690
mp 204 13691 1277
mp 6462 6463 13692
intro 13693
dne 13694
intro 13695
intro 13696
gen 13697
gen 13698
mp 215 13685 13699
intro 13700
mp 192 12606 1277
= 735 112
imp 13703 89
all 13704
imp 13705 89
spec 13704 1 1277
+ 298 5
= 13708 1
= 1 133
refl 135
law 13711
subst 13710 135 17 1277 13712
subst 3987 17 135 13713 3995
= 13708 128
+ 51 3463
+ 112 193
+ 127 6
= 1 13718
= 13718 1
+ 127 8664
= 13721 1
+ 51 3516
= 13723 372
spec 8894 1 8895
refl 3495
law 13726
subst 13724 113 3463 13725 13727
+ 127 372
+ 51 128
= 13729 13730
spec 8906 51 8907
spec 13731 1 13732
subst 13722 3495 13716 13728 13733
= 13718 128
refl 13717
law 13736
subst 13735 193 372 11109 13737
subst 13720 3494 13716 13734 13738
subst 13719 13717 13716 13739 13737
+ 3436 1
+ 3492 5
= 13742 1
+ 3492 1
= 13744 13730
spec 10497 112 10498
spec 13745 1 13746
subst 13743 3495 13716 13728 13747
= 13708 13
refl 297
law 13750
subst 13749 296 3436 9498 13751
subst 13709 13741 13716 13748 13752
subst 13709 13716 13717 13740 13753
subst 13715 193 5 11845 13754
subst 13709 135 17 13714 13755
mp 10094 13707 13756
intro 13757
mp 13706 1277 13758
intro 13759
gen 13760
mp 196 13702 13761
intro 13762
dne 13763
mp 10097 1277 13764
intro 13765
= 112 113
subst 13767 0 1 2414 3207
subst 4600 25 5 1277 13768
mp 37 1277 13769
intro 13770
dne 13771
mp 10097 1277 13772
intro 13773
mp 192 13766 13774
intro 13775
dne 13776
mp 10097 1277 13777
intro 13778
gen 13779
mp 107 1277 13780
intro 13781
dne 13782
intro 13783
intro 13784
gen 13785
gen 13786
mp 211 13701 13787
intro 13788
imp 186 89
= 8 168
imp 13791 89
all 13792
imp 13793 89
imp 13790 13794
all 13795
imp 206 13796
all 13797
imp 97 89
imp 13799 12939
all 13800
ind 206
mp 97 1277 10105
intro 13803
dne 13804
intro 13805
gen 13806
mp 13801 13802 13807
= 25 296
imp 13809 89
all 13810
imp 13811 89
spec 175 1 1277
spec 174 17 13813
imp 12996 546
spec 13815 1 1277
= 735 6
imp 13817 89
all 13818
imp 13819 89
imp 807 13820
spec 175 17 1277
spec 13821 1 13822
mp 121 13823 1277
subst 4314 193 5 11845 13824
mp 10097 1277 13825
intro 13826
mp 471 13816 13827
mp 463 13814 13828
subst 12992 193 5 11845 13829
mp 13812 1277 13830
intro 13831
gen 13832
mp 196 13702 13833
intro 13834
dne 13835
mp 13794 1277 13836
intro 13837
spec 97 6 1277
subst 12922 0 1 2414 13839
mp 13794 1277 13840
intro 13841
mp 192 13838 13842
intro 13843
dne 13844
intro 13845
gen 13846
intro 13847
gen 13848
mp 13798 13808 13849
mp 207 13789 13850
intro 13851
= 193 0
imp 13853 89
= 6 193
imp 13855 89
all 13856
imp 13857 89
imp 13854 13858
imp 198 13859
all 13860
= 0 0
imp 13862 89
= 0 193
imp 13864 89
all 13865
imp 13866 89
imp 13863 13867
ind 198
mp 13862 1277 13534
intro 13870
dne 13871
intro 13872
mp 13868 13869 13873
= 193 193
spec 13856 1 1277
refl 193
law 13877
mp 13875 13876 13878
intro 13879
intro 13880
intro 13881
gen 13882
mp 13861 13874 13883
mp 199 13852 13884
intro 13885
mp 186 13687 1277
spec 110 1 1277
spec 109 5 13888
subst 2535 5 1 1277 2543
mp 2411 13889 13890
mp 204 13887 13891
mp 6462 6463 13892
intro 13893
intro 13894
gen 13895
gen 13896
mp 190 13886 13897
intro 13898
nz 1
law 13900
+ 5 193
= 13902 11065
+ 1 6
= 13904 11095
= 6 0
imp 13905 13906
+ 1 168
= 13908 13
= 168 5
imp 13909 13910
all 13911
spec 46 193 1277
spec 13912 0 13913
spec 13907 5 13914
+ 17 6
= 13916 1
= 1 3200
refl 11065
law 13919
subst 13918 11065 5 11069 13920
subst 11045 5 11065 13921 1277
+ 17 8664
= 13923 1
+ 17 372
= 13925 11054
spec 8748 51 8749
spec 13926 1 13927
subst 13924 9954 11042 11052 13928
= 13916 25
refl 13902
law 13931
subst 13930 193 372 11109 13932
subst 13917 9953 11042 13929 13933
subst 13917 11042 7 11084 13934
subst 13917 7 11065 13922 13935
mp 13903 13915 13936
mp 13853 13901 13937
mp 89 1277 13938
intro 13939
gen 13940
mp 179 1277 13941
intro 13942
dne 13943
intro 13944
gen 13945
mp 182 13899 13946
intro 13947
spec 13205 1 1277
+ 296 5
= 13950 193
= 1 135
refl 25
law 13953
subst 13952 25 5 1277 13954
subst 2535 5 25 13955 2543
= 13950 1
+ 51 42
s 25
s 135
= 1 13960
= 13960 1
+ 42 51
+ 5 112
+ 13964 51
= 13965 1
+ 1 3434
spec 9955 17 9957
+ 1 3462
+ 5 3467
= 13970 8
refl 13969
law 13972
subst 13971 3462 3434 3466 13973
+ 13964 1
= 13975 8746
spec 22 17 8449
spec 13976 51 13977
subst 13966 13969 13967 13974 13978
subst 13966 13967 13958 13968 13979
s 42
= 1 13965
+ 42 0
s 13983
+ 13964 0
s 13985
= 13986 193
add0 42
law 13988
refl 13984
law 13990
subst 13987 13983 42 13989 13991
addS 42 0
law 13993
subst 13966 13984 13981 13992 13994
refl 13963
law 13996
subst 13982 13963 13981 13995 13997
= 13960 193
spec 3464 1 3465
refl 13959
law 14001
subst 13999 25 42 14000 14002
subst 13962 13981 13963 13998 14003
subst 13962 13963 13958 13980 14004
subst 13961 13959 13958 14005 14002
+ 3436 5
= 14007 1
+ 51 135
= 14009 372
refl 11054
law 14011
subst 14010 25 42 14000 14012
= 13741 3495
spec 10497 17 10498
spec 14014 1 14015
subst 14008 11054 13958 14013 14016
= 13950 13
refl 169
law 14019
subst 14018 168 3434 3482 14020
subst 13957 11053 13958 14017 14021
subst 13957 13958 13959 14006 14022
subst 13951 25 5 13956 14023
mp 170 13949 14024
intro 14025
mp 13207 1277 14026
intro 14027
gen 14028
mp 107 1277 14029
intro 14030
dne 14031
intro 14032
gen 14033
gen 14034
mp 176 13948 14035
intro 14036
spec 130 1 1277
+ 113 5
= 14039 18
= 3517 113
= 3516 112
imp 14041 14042
= 5929 8
= 5928 5
imp 14044 14045
all 14046
spec 40 113 1277
spec 14047 17 14048
spec 14043 5 14049
+ 3516 17
= 14051 1
+ 1 13964
+ 133 5
= 1 14054
= 14054 1
+ 3429 5
= 14057 1
+ 5 3463
spec 32 112 8764
+ 17 3516
= 14061 25
refl 8746
law 14063
subst 14062 113 3463 13725 14064
+ 3429 1
+ 17 128
= 14066 14067
spec 8406 112 8407
spec 14068 1 14069
subst 14058 8746 14059 14065 14070
subst 14058 14059 14053 14060 14071
= 14054 13
spec 8894 5 8895
refl 159
law 14075
subst 14073 135 13964 14074 14076
subst 14056 13975 14053 14072 14077
subst 14055 159 14053 14078 14076
+ 3463 5
+ 5 127
+ 14081 17
= 14082 1
+ 1 135
+ 5 133
= 14085 8
refl 14084
law 14087
subst 14086 135 13964 14074 14088
+ 14081 1
= 14090 3498
spec 22 112 8449
spec 14091 5 14092
subst 14083 14084 14053 14089 14093
= 14051 42
refl 14039
law 14096
subst 14095 113 3463 13725 14097
subst 14052 14080 14053 14094 14098
subst 14052 14053 159 14079 14099
subst 14052 159 18 1277 14100
mp 14040 14050 14101
mp 114 14038 14102
intro 14103
mp 132 1277 14104
intro 14105
gen 14106
mp 162 1277 14107
intro 14108
dne 14109
intro 14110
gen 14111
gen 14112
gen 14113
mp 167 14037 14114
intro 14115
+ 1159 1
= 14117 146
imp 14118 89
all 14119
imp 14120 89
+ 3279 1
= 14122 1159
imp 14123 89
all 14124
imp 14125 89
+ 9119 2581
+ 1159 14127
= 14128 146
spec 14124 14127 1277
+ 4893 64
+ 3279 14131
= 14132 1109
= 1 8293
refl 653
law 14135
subst 14134 653 127 1277 14136
subst 7261 127 653 14137 7263
* 8293 5
+ 4893 14139
+ 3279 14140
* 8293 1
= 14141 14142
= 1 3516
refl 113
law 14145
subst 14144 113 17 1277 14146
subst 3987 17 113 14147 3995
= 14141 1
+ 9119 948
+ 2521 14150
+ 64 14151
* 653 113
* 8293 3516
= 1 14154
= 14154 1
+ 5 330
* 14157 3463
+ 17 252
* 14159 14081
= 14160 1
+ 64 9119
+ 2521 948
+ 14162 14163
+ 9143 4893
+ 988 4801
+ 14165 14166
= 14167 1
+ 9119 14163
+ 64 14169
+ 4893 14166
+ 9143 14171
= 14172 9161
+ 4893 8376
+ 988 10482
= 14174 14175
spec 11516 2521 11517
spec 14176 948 14177
refl 14170
law 14179
subst 14173 14169 14151 14178 14180
+ 14165 1
+ 9143 10482
= 14182 14183
spec 9271 9119 9272
spec 14184 14163 14185
subst 14168 14170 14152 14181 14186
* 5 3463
* 330 3463
+ 14188 14189
* 17 14081
* 252 14081
+ 14191 14192
= 14193 1
+ 14162 14189
+ 14165 14192
= 14196 14182
= 14192 1
+ 2586 1159
+ 8971 3279
= 14200 1
+ 2521 1159
+ 988 3279
= 14203 8376
spec 8978 112 8979
refl 14202
law 14206
subst 14204 1159 948 14205 14207
+ 1 3279
= 14200 14209
refl 14199
law 14211
subst 14210 2586 2521 8980 14212
subst 14201 14202 14163 14208 14213
* 252 8
+ 8971 8977
= 14215 14216
* 696 8
* 696 5
+ 14219 11660
= 14218 14220
all 14221
spec 74 330 1277
spec 14222 1 14223
spec 14217 112 14224
subst 14198 14199 14163 14214 14225
refl 14195
law 14227
subst 14197 14189 14163 14226 14228
+ 1 14192
= 14193 14230
= 14191 1
+ 59 9119
+ 69 4893
= 14234 11353
refl 14233
law 14236
subst 14235 59 64 10542 14237
spec 8517 1 8518
spec 72 112 14239
subst 14232 14233 14162 14238 14240
refl 14190
law 14242
subst 14231 14188 14162 14241 14243
subst 14194 14195 14164 14229 14244
* 14159 1
+ 70 8977
= 14246 14247
* 135 1
+ 444 59
= 14249 14250
all 14251
spec 80 5 1277
spec 14252 330 14253
spec 14248 3463 14254
subst 14161 14190 14164 14245 14255
subst 14161 14164 14152 14187 14256
* 14157 113
* 14159 3516
= 14259 14246
refl 14258
law 14261
subst 14260 113 3463 13725 14262
* 1 3516
= 14154 14264
spec 8609 5 8610
refl 14153
law 14267
subst 14265 653 14157 14266 14268
subst 14156 14258 14158 14263 14269
subst 14156 14158 14152 14257 14270
subst 14155 14153 14152 14271 14268
+ 2521 9119
+ 64 14273
+ 948 14274
+ 988 4893
+ 9143 14276
+ 4801 14277
= 14278 1
+ 948 14273
+ 64 14280
+ 4801 14276
+ 9143 14282
= 14283 9161
= 14282 1
+ 948 9119
+ 2521 14286
+ 4801 4893
+ 988 14288
= 14289 8376
+ 4801 1
+ 1 4801
= 14291 14292
spec 15 948 1277
spec 14293 9119 14294
refl 14287
law 14296
subst 14290 14286 14150 14295 14297
+ 4801 8376
+ 988 14291
= 14299 14300
+ 4828 8
+ 4828 1
+ 5 14303
= 14302 14304
all 14305
spec 34 948 1277
spec 14306 2521 14307
spec 14301 9119 14308
subst 14285 14287 14151 14298 14309
refl 14281
law 14311
subst 14284 14280 14151 14310 14312
+ 4801 9161
+ 9143 14291
= 14314 14315
spec 14306 64 14307
spec 14316 14273 14317
subst 14279 14281 14152 14313 14318
* 653 1
+ 9119 14320
+ 948 14321
+ 4801 14140
= 14323 14291
= 14140 1
+ 64 2521
+ 9119 14326
+ 9143 988
+ 4893 14328
= 14329 1
+ 9119 2521
+ 64 14331
+ 4893 988
+ 9143 14333
= 14334 9161
spec 11354 2521 11355
refl 14332
law 14337
subst 14335 14331 14273 14336 14338
+ 4893 9161
= 14340 14183
spec 11516 64 11517
spec 14341 2521 14342
subst 14330 14332 14274 14339 14343
= 14140 10482
= 14139 1
* 14157 1
* 14159 5
= 14348 1
+ 59 2586
+ 69 8971
= 14351 1
+ 64 2586
+ 9143 8971
= 14354 9161
refl 14353
law 14356
subst 14355 2586 2521 8980 14357
= 14351 8984
refl 14350
law 14360
subst 14359 59 64 10542 14361
subst 14352 14353 14326 14358 14362
spec 14248 1 14254
subst 14349 14350 14326 14363 14364
= 14139 64
refl 14320
law 14367
subst 14366 653 14157 14266 14368
subst 14346 14347 14326 14365 14369
refl 14321
law 14371
subst 14345 14320 14326 14370 14372
subst 14325 14327 14274 14344 14373
refl 14322
law 14375
subst 14324 14321 14274 14374 14376
+ 1 14140
= 14141 14378
+ 1159 14321
refl 14380
law 14381
subst 14379 1159 948 14205 14382
subst 14149 14322 14275 14377 14383
subst 14149 14275 14152 14319 14384
subst 14149 14152 14153 14272 14385
subst 14143 113 17 14148 14386
subst 14133 653 127 14138 14387
mp 14129 14130 14388
intro 14389
mp 14126 1277 14390
intro 14391
gen 14392
mp 116 1277 14393
intro 14394
dne 14395
mp 14121 1277 14396
intro 14397
gen 14398
mp 131 1277 14399
intro 14400
dne 14401
intro 14402
intro 14403
gen 14404
gen 14405
gen 14406
gen 14407
mp 158 14116 14408
intro 14409
+ 3426 1
= 14411 133
imp 14412 89
all 14413
imp 14414 89
+ 1162 1
= 14416 3426
imp 14417 89
all 14418
imp 14419 89
+ 3426 8
= 14421 133
spec 14418 8 1277
+ 1162 18
= 14424 3463
+ 8293 1
= 14424 14426
= 14424 1
+ 5 3489
+ 1 14429
+ 653 113
+ 8293 3516
= 1 14432
= 14432 1
+ 14157 3463
+ 14159 14081
= 14436 1
+ 1 3489
+ 5 14438
spec 32 3489 8764
+ 330 3463
+ 5 14441
+ 252 14081
+ 17 14443
= 14444 25
= 14443 1
+ 1 3426
+ 5 1162
= 14448 8
spec 8609 112 8610
refl 14447
law 14451
subst 14449 3426 3489 14450 14452
+ 696 8
+ 5 1403
= 14454 14455
all 14456
spec 34 330 1277
spec 14457 1 14458
spec 3454 112 14459
subst 14446 14447 14438 14453 14460
refl 14442
law 14462
subst 14445 14441 14438 14461 14463
+ 14159 1
+ 17 1314
= 14465 14466
spec 8406 330 8407
spec 14467 3463 14468
subst 14437 14442 14439 14464 14469
subst 14437 14439 14430 14440 14470
+ 14157 113
+ 14159 3516
= 14473 14465
refl 14472
law 14475
subst 14474 113 3463 13725 14476
+ 1 3516
= 14432 14478
refl 14431
law 14480
subst 14479 653 14157 14266 14481
subst 14434 14472 14435 14477 14482
subst 14434 14435 14430 14471 14483
subst 14433 14431 14430 14484 14481
+ 3489 13
+ 127 252
+ 14487 8458
= 14488 1
+ 1 14157
+ 112 14490
+ 5 14159
+ 127 14492
= 14493 1
+ 112 14157
+ 1 14495
+ 127 14159
+ 5 14497
= 14498 8
+ 127 25
= 14500 14067
spec 8906 5 8907
spec 14501 330 14502
refl 14496
law 14504
subst 14499 14495 14429 14503 14505
spec 3499 14157 8914
subst 14494 14496 14430 14506 14507
+ 330 13
+ 112 14509
+ 252 8458
+ 127 14511
= 14512 128
= 14511 1
+ 1 653
+ 5 8293
= 14516 8
refl 14515
law 14518
subst 14517 653 14157 14266 14519
spec 3454 5 14459
subst 14514 14515 14490 14520 14521
refl 14510
law 14523
subst 14513 14509 14490 14522 14524
+ 14487 1
+ 127 1314
= 14526 14527
+ 653 1
= 14529 8903
all 14530
spec 23 112 1277
spec 14531 330 14532
spec 14528 13 14533
subst 14489 14510 14491 14525 14534
subst 14489 14491 14430 14508 14535
+ 3489 8
+ 14487 18
= 14538 14526
refl 14537
law 14540
subst 14539 8 13 8706 14541
+ 1 18
= 14424 14543
refl 14421
law 14545
subst 14544 3426 3489 14450 14546
subst 14428 14537 14486 14542 14547
subst 14428 14486 14430 14536 14548
subst 14428 14430 14431 14485 14549
subst 14427 113 17 14148 14550
subst 14425 653 127 14138 14551
mp 14422 14423 14552
intro 14553
mp 14420 1277 14554
intro 14555
gen 14556
mp 116 1277 14557
intro 14558
dne 14559
mp 14415 1277 14560
intro 14561
gen 14562
mp 131 1277 14563
intro 14564
dne 14565
intro 14566
intro 14567
gen 14568
gen 14569
gen 14570
gen 14571
mp 145 14410 14572
intro 14573
= 3497 17
spec 13621 8 1277
+ 330 18
= 14577 1
= 14577 13
= 1 5928
subst 14580 3516 112 1277 6050
refl 112
law 14582
subst 10288 112 3516 14581 14583
+ 1 14081
+ 5928 5
= 1 14586
= 14586 1
+ 6222 5
= 14589 1
+ 5 7294
spec 32 127 8764
+ 17 653
= 14593 25
spec 3443 1 3444
refl 3498
law 14596
subst 14594 128 7294 14595 14597
+ 6222 1
+ 17 1333
= 14599 14600
spec 8406 127 8407
spec 14601 1 14602
subst 14590 3498 14591 14598 14603
subst 14590 14591 14585 14592 14604
= 14586 13
spec 3443 5 3444
refl 3517
law 14608
subst 14606 3516 14081 14607 14609
subst 14588 14090 14585 14605 14610
subst 14587 3517 14585 14611 14609
+ 127 13
+ 330 8458
= 14614 1
+ 5 5928
= 14616 8
refl 14478
law 14618
subst 14617 3516 14081 14607 14619
spec 3455 1 3456
spec 8905 5 14621
subst 14615 14478 14585 14620 14622
= 14577 1333
refl 3497
law 14625
subst 14624 8 13 8706 14626
subst 14578 14613 14585 14623 14627
subst 14578 14585 3517 14612 14628
subst 14579 3516 112 14584 14629
subst 14578 113 17 14148 14630
mp 14575 14576 14631
intro 14632
mp 13623 1277 14633
intro 14634
gen 14635
mp 116 1277 14636
intro 14637
dne 14638
mp 7972 1277 14639
intro 14640
gen 14641
mp 116 1277 14642
intro 14643
dne 14644
intro 14645
intro 14646
gen 14647
gen 14648
gen 14649
mp 126 14574 14650
intro 14651
= 11065 1
spec 106 0 1277
= 3200 1
subst 14655 5 1 1277 11069
mp 14653 14654 14656
intro 14657
intro 14658
gen 14659
gen 14660
mp 111 14652 14661
intro 14662
= 11090 193
spec 100 51 1277
= 1 6
subst 14666 193 372 11109 13878
subst 11094 372 193 14667 11092
mp 14664 14665 14668
intro 14669
gen 14670
mp 103 14663 14671
intro 14672
spec 95 1 1277
spec 3 1 1277
mp 3 14674 14675
intro 14676
gen 14677
mp 98 14673 14678
intro 14679
= 11095 1
spec 90 0 1277
mp 14681 14682 11099
intro 14683
gen 14684
mp 93 14680 14685
intro 14686
* 69 193
* 5 193
* 17 14689
= 14688 14690
imp 84 14691
all 14692
* 59 0
* 1 0
* 5 14695
= 14694 14696
ind 84
* 69 0
= 14699 1
* 5 0
= 13549 70
= 1 14701
mul0 1
law 14704
refl 14695
law 14706
subst 14703 14695 0 14705 14707
refl 14701
law 14709
subst 14702 0 14695 14708 14710
= 1 13549
mul0 5
law 14713
subst 14712 14701 0 14714 14710
subst 2400 14701 14696 14711 14715
mul0 59
law 14717
subst 14700 0 14696 14716 14718
mp 14697 14698 14719
* 531 6
= 14721 1
+ 82 69
* 531 5
+ 14724 531
= 14725 1
+ 83 69
+ 11767 531
= 14728 1
+ 59 5
* 17 14730
+ 69 17
* 112 14732
= 14733 444
* 17 6
= 1 14735
mulS 5 1
law 14737
refl 14689
law 14739
subst 14736 14689 14730 14738 14740
refl 14731
law 14742
subst 14734 14730 14689 14741 14743
= 1 14733
+ 69 1
* 112 14746
+ 11767 444
= 14747 14748
spec 9337 59 9338
spec 14749 5 14750
subst 14745 14731 14727 14751 14743
subst 14729 14731 14690 14744 14752
= 14725 10847
refl 14723
law 14755
subst 14754 82 83 1277 14756
subst 14726 14727 14690 14753 14757
mulS 69 1
law 14759
subst 14722 14723 14690 14758 14760
intro 14761
gen 14762
mp 14693 14720 14763
gen 14764
gen 14765
mp 87 14687 14766
intro 14767
+ 112 17
* 14769 5
= 14770 1
* 1 18
* 5 14769
= 14773 1
+ 4724 64
+ 9119 9143
= 14776 1
+ 70 64
+ 148 9143
= 14779 13500
spec 66 1 1277
spec 65 5 14781
refl 14778
law 14783
subst 14780 64 59 14782 14784
+ 1 9143
= 14776 14786
spec 65 17 14781
refl 14775
law 14789
subst 14787 4724 70 14788 14790
subst 14777 14778 77 14785 14791
* 5 113
+ 9119 59
= 14793 14794
spec 73 17 8553
spec 14795 5 14796
subst 14774 14775 77 14792 14797
* 14769 1
* 1 14769
= 14799 14800
spec 66 18 1277
spec 14801 1 14802
subst 14771 14772 77 14798 14803
gen 14804
gen 14805
gen 14806
mp 81 14768 14807
intro 14808
* 17 13902
* 17 193
+ 69 14811
= 14810 14812
imp 72 14813
all 14814
* 5 11095
+ 59 14701
= 14816 14817
ind 72
* 17 11065
= 14820 1
= 69 1
+ 59 0
+ 69 0
= 14824 14746
refl 14823
law 14826
subst 14825 0 14701 14715 14827
= 1 14824
add0 59
law 14830
subst 14829 14823 59 14831 14827
subst 14822 14823 14817 14828 14832
= 14820 70
refl 14816
law 14835
subst 14834 11095 1 11099 14836
subst 14821 59 14817 14833 14837
mp 14818 14819 14838
* 112 13916
= 14840 1
* 17 9
s 18
* 112 14843
= 14844 1
+ 68 17
* 112 18
+ 14847 112
= 14848 1
+ 71 17
+ 531 148
+ 14851 112
= 14852 1
+ 70 17
+ 69 14854
+ 148 112
+ 531 14856
+ 531 1
= 14857 14858
* 112 6
= 1 14860
mulS 17 1
law 14862
refl 14811
law 14864
subst 14861 14811 14854 14863 14865
refl 14855
law 14867
subst 14859 14854 14811 14866 14868
+ 14851 1
+ 531 13500
= 14870 14871
+ 3075 5
+ 14873 1
+ 3075 8
= 14874 14875
all 14876
spec 23 69 1277
spec 14877 70 14878
spec 14872 17 14879
subst 14853 14855 14812 14869 14880
= 14848 3463
refl 14846
law 14883
subst 14882 68 71 1277 14884
subst 14849 14850 14812 14881 14885
mulS 17 8
law 14887
subst 14845 14846 14812 14886 14888
= 14840 444
addS 5 1
law 14891
refl 14810
law 14893
subst 14890 13902 9 14892 14894
subst 14841 14842 14812 14889 14895
intro 14896
gen 14897
mp 14815 14839 14898
gen 14899
gen 14900
mp 75 14809 14901
intro 14902
= 14689 12627
imp 65 14904
all 14905
= 14695 48
ind 65
= 14701 1
* 0 5
= 1 14910
spec 49 1 1277
refl 48
law 14913
subst 14911 48 0 14912 14914
subst 14909 0 48 14915 14705
mp 14907 14908 14916
= 14735 1
= 14732 1
+ 64 5
* 6 17
= 1 14921
spec 62 1 1277
spec 61 5 14923
refl 12627
law 14925
subst 14922 12627 14920 14924 14926
= 14732 42
refl 14730
law 14929
subst 14928 59 64 1277 14930
subst 14919 14920 12627 14927 14931
subst 14918 14730 12627 14932 14738
intro 14933
gen 14934
mp 14906 14917 14935
gen 14936
mp 67 14903 14937
intro 14938
* 6 193
+ 14689 193
= 14940 14941
imp 61 14942
all 14943
+ 14695 0
= 12751 14945
ind 61
= 12755 1
+ 14701 0
= 1 14949
add0 14695
law 14951
refl 14945
law 14953
subst 14950 14945 14695 14952 14954
subst 2400 14695 14945 14955 14708
subst 14948 0 14945 14956 12759
mp 14946 14947 14957
* 168 6
= 14959 1
+ 11318 168
= 14961 1
+ 60 6
+ 69 5
+ 14964 168
= 14965 1
+ 60 5
s 14967
+ 14964 17
s 14969
= 14970 1
+ 14730 1
s 14972
+ 14732 5
s 14974
= 14975 1
+ 14730 193
+ 14732 6
= 14978 13904
refl 14977
law 14980
subst 14979 14730 14689 14741 14981
= 1 14978
addS 14730 1
law 14984
subst 14983 14977 14973 14985 14981
subst 14976 14977 14941 14982 14986
= 14970 193
+ 14964 1
+ 14746 5
= 14989 14990
+ 623 1
+ 14858 5
= 14992 14993
all 14994
spec 29 59 1277
spec 14995 1 14996
spec 14991 5 14997
refl 14968
law 14999
subst 14988 14967 14972 14998 15000
subst 14971 14973 14941 14987 15001
addS 60 5
law 15003
subst 14966 14968 14941 15002 15004
= 14961 13908
subst 15006 58 60 1277 12876
subst 14962 14963 14941 15005 15007
mulS 6 1
law 15009
subst 14960 12874 14941 15008 15010
intro 15011
gen 15012
mp 14944 14958 15013
gen 15014
mp 63 14939 15015
intro 15016
* 51 193
= 15018 193
imp 56 15019
all 15020
* 51 0
= 15022 0
ind 56
mul0 51
law 15025
mp 15023 15024 15026
* 51 6
= 15028 1
+ 55 51
+ 237 51
= 15031 1
+ 55 0
s 15033
+ 237 0
s 15035
= 15036 1
s 55
= 238 193
refl 15038
law 15040
subst 15039 55 1 1277 15041
= 15036 193
add0 55
law 15044
refl 15034
law 15046
subst 15043 15033 55 15045 15047
subst 15037 15038 193 15042 15048
addS 55 0
law 15050
subst 15032 15034 193 15049 15051
mulS 51 1
law 15053
subst 15029 15030 193 15052 15054
intro 15055
gen 15056
mp 15021 15027 15057
mp 57 15017 15058
intro 15059
= 8500 1
+ 14695 1
+ 14701 5
= 15063 1
= 15063 13
refl 15062
law 15066
subst 15065 14695 0 14705 15067
subst 15064 2 1 14675 15068
mulS 1 0
law 15070
subst 15061 15062 1 15069 15071
gen 15072
mp 54 15060 15073
intro 15074
* 0 193
= 15076 0
imp 49 15077
all 15078
* 0 0
= 15080 0
ind 49
mul0 0
law 15083
mp 15081 15082 15084
* 0 6
= 15086 1
+ 48 0
+ 14910 0
= 15089 1
add0 48
law 15091
subst 15090 48 0 1277 15092
mulS 0 1
law 15094
subst 15087 15088 0 15093 15095
intro 15096
gen 15097
mp 15079 15085 15098
mp 50 15075 15099
intro 15100
= 113 25
imp 15102 3983
= 128 8
= 127 5
imp 15104 15105
all 15106
spec 40 17 1277
spec 15107 5 15108
spec 15103 1 15109
= 135 1
= 13964 1
spec 14 5 11091
subst 15112 13 8 15113 1277
subst 15111 42 8 15114 14000
mp 36 15110 15115
intro 15116
gen 15117
gen 15118
gen 15119
mp 47 15101 15120
intro 15121
+ 17 193
= 15123 13902
imp 15124 37
imp 38 15125
all 15126
= 11065 11095
imp 15128 104
ind 38
subst 14655 11095 1 11099 1277
subst 3816 11065 1 15131 13921
intro 15132
mp 15129 15130 15133
= 13959 9
inj 25 8
law 15136
+ 112 6
= 15138 1
subst 15139 13902 9 14892 1277
= 1 15138
addS 17 1
law 15142
refl 15123
law 15144
subst 15141 15123 13959 15143 15145
subst 13962 15123 9 15140 15146
mp 15135 15137 15147
mp 36 1277 15148
intro 15149
intro 15150
gen 15151
mp 15127 15134 15152
gen 15153
gen 15154
mp 41 15122 15155
intro 15156
+ 112 18
= 15158 1
+ 14769 5
= 15160 1
+ 8458 1
+ 17 112
+ 15163 1
= 15164 9188
spec 8406 17 8407
spec 15165 1 15166
= 15160 13
spec 3464 5 3465
refl 19
law 15170
subst 15168 18 8458 15169 15171
subst 15161 15162 31 15167 15172
= 1 15160
+ 14769 1
= 15175 9187
spec 3519 5 3520
spec 15176 1 15177
subst 15174 19 20 15178 15171
subst 15159 19 31 15173 15179
gen 15180
gen 15181
gen 15182
mp 35 15157 15183
intro 15184
+ 17 13
+ 135 17
= 1 15187
spec 3519 1 3520
spec 8405 5 15189
refl 26
law 15191
subst 15188 26 15186 15190 15192
= 15158 113
refl 20
law 15195
subst 15194 8 13 8706 15196
subst 15159 15186 26 15193 15197
subst 15161 20 26 15198 15178
gen 15199
gen 15200
gen 15201
mp 30 15185 15202
intro 15203
+ 18 193
+ 17 13902
= 15205 15206
imp 21 15207
all 15208
+ 8 0
+ 5 11095
= 15210 15211
ind 21
+ 18 0
= 15214 1
= 18 25
= 1 11065
refl 11095
law 15218
subst 15217 11095 1 11099 15219
refl 8
law 15221
subst 15216 1 11095 15220 15222
add0 8
law 15224
subst 15215 8 15211 15223 15225
mp 15212 15213 15226
+ 14769 6
= 15228 1
s 19
s 15160
= 15231 1
s 20
s 15158
= 15234 1
+ 17 9
+ 112 14843
= 15237 113
= 1 13916
subst 15239 13902 9 14892 13932
refl 15236
law 15241
subst 15238 9 13902 15240 15242
= 1 15237
addS 17 8
law 15245
subst 15244 15236 15233 15246 15242
subst 15235 15236 15206 15243 15247
= 15231 193
refl 15230
law 15250
subst 15249 19 20 1277 15251
subst 15232 15233 15206 15248 15252
addS 18 1
law 15254
subst 15229 15230 15206 15253 15255
intro 15256
gen 15257
mp 15209 15227 15258
gen 15259
gen 15260
mp 24 15204 15261
intro 15262
= 13902 11037
imp 14 15264
all 15265
= 11095 2
ind 14
+ 0 5
= 1 15269
refl 2
law 15271
subst 15270 2 1 14675 15272
subst 14653 1 2 15273 11099
mp 15267 15268 15274
= 14843 1
s 13
= 1 11040
spec 11 1 1277
spec 10 5 15279
subst 15278 11037 15277 15280 11111
= 14843 193
refl 9
law 15283
subst 15282 8 13 1277 15284
subst 15276 15277 11037 15281 15285
subst 13917 9 11037 15286 14892
intro 15287
gen 15288
mp 15266 15275 15289
gen 15290
mp 16 15263 15291
intro 15292
+ 6 193
s 13902
= 15294 15295
imp 10 15296
all 15297
+ 193 0
= 15299 11096
ind 10
+ 6 0
= 15302 1
subst 13855 1 11095 15220 13878
add0 193
law 15305
subst 15303 193 11096 15304 15306
mp 15300 15301 15307
+ 168 6
= 15309 1
s 7
s 11043
= 15312 1
s 9
s 14843
= 15315 193
refl 15314
law 15317
subst 15316 9 13902 15240 15318
= 15312 193
refl 15311
law 15321
subst 15320 7 9 1277 15322
subst 15313 15314 15295 15319 15323
addS 6 1
law 15325
subst 15310 15311 15295 15324 15326
intro 15327
gen 15328
mp 15298 15308 15329
gen 15330
mp 12 15293 15331
intro 15332
+ 0 193
= 15334 193
imp 3 15335
all 15336
+ 0 0
= 15338 0
ind 3
add0 0
law 15341
mp 15339 15340 15342
+ 0 6
= 15344 1
s 2
s 15269
= 15347 193
refl 15346
law 15349
subst 15348 2 1 1277 15350
addS 0 1
law 15352
subst 15345 15346 193 15351 15353
intro 15354
gen 15355
mp 15337 15343 15356
mp 4 15333 15357"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n1 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((∃ n5 : Nat, ((n2 + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n1 + n5) = n4))))))))))) :=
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
