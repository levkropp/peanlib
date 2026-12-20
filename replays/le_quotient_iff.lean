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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 0
v n1
= 12 0
imp 11 13
s 12
+ 15 2
v n4
= 16 17
imp 18 6
all 19
imp 20 6
* 4 10
+ 22 2
= 23 17
imp 24 6
imp 21 25
imp 26 6
imp 27 6
all 28
imp 29 6
imp 9 30
imp 31 6
imp 14 32
imp 33 6
+ 12 2
= 35 10
imp 36 6
all 37
imp 38 6
* 4 12
+ 40 2
= 41 17
imp 42 6
all 43
imp 44 6
imp 39 45
imp 45 39
imp 47 6
imp 46 48
imp 49 6
imp 34 50
imp 9 51
all 52
all 53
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 193 6
imp 200 80
all 201
imp 202 80
all 203
s 98
= 7 205
imp 206 80
all 207
imp 208 80
* 205 1
+ 210 5
= 211 17
imp 212 80
all 213
imp 214 80
imp 215 80
imp 209 216
imp 217 80
imp 218 80
all 219
imp 220 80
all 221
all 222
= 7 98
imp 224 80
all 225
imp 226 80
+ 66 1
= 228 98
imp 229 80
imp 227 230
imp 231 80
imp 232 80
all 233
imp 234 80
imp 235 80
all 236
imp 237 80
imp 197 238
all 239
all 240
= 17 0
= 1 98
imp 242 243
= 193 98
imp 245 80
all 246
imp 247 80
* 98 1
+ 249 5
= 250 113
imp 251 80
all 252
imp 253 80
imp 254 80
imp 227 255
imp 256 80
imp 248 257
imp 258 80
imp 244 259
imp 260 80
imp 232 261
all 262
all 263
all 264
all 265
= 5 0
= 1 17
imp 267 268
= 193 17
imp 270 80
all 271
imp 272 80
= 7 17
imp 274 80
all 275
imp 276 80
+ 67 5
= 278 98
imp 279 80
all 280
imp 281 80
imp 282 80
imp 277 283
imp 284 80
imp 273 285
imp 286 80
imp 269 287
imp 288 80
imp 289 80
all 290
imp 291 80
all 292
all 293
imp 177 277
all 295
all 296
s 113
+ 298 1
v n5
s 300
= 299 301
imp 302 80
all 303
imp 304 80
* 298 5
+ 306 98
= 307 300
* 298 1
+ 309 17
= 310 300
imp 311 181
imp 308 312
imp 305 313
all 314
all 315
all 316
all 317
all 318
all 319
+ 205 1
= 321 300
imp 322 80
all 323
imp 324 80
* 113 98
+ 326 17
= 327 300
imp 328 80
imp 325 329
imp 330 80
= 7 300
imp 332 80
all 333
imp 334 80
* 113 5
+ 336 1
= 337 300
imp 338 80
imp 335 339
imp 340 80
= 98 5
= 17 1
imp 343 80
imp 342 344
imp 345 80
imp 341 346
imp 331 347
all 348
all 349
all 350
all 351
all 352
all 353
imp 242 267
= 7 113
imp 356 80
all 357
imp 358 80
* 98 17
+ 360 1
= 361 113
imp 362 80
imp 359 363
imp 364 80
imp 365 80
all 366
imp 367 80
imp 248 368
imp 369 80
imp 355 370
imp 371 80
imp 261 232
imp 372 373
imp 248 374
all 375
all 376
all 377
all 378
imp 261 229
imp 372 380
all 381
all 382
all 383
all 384
imp 267 168
imp 273 235
imp 387 80
imp 386 388
imp 389 80
all 230
imp 391 80
imp 390 392
all 393
all 394
all 395
= 299 98
imp 397 80
all 398
imp 399 80
s 119
+ 401 1
= 402 121
imp 403 80
all 404
imp 405 80
imp 94 406
imp 400 407
all 408
all 409
all 410
all 411
* 17 6
= 321 413
imp 414 80
all 415
imp 416 80
imp 390 417
imp 273 418
all 419
all 420
all 421
+ 134 1
= 423 113
imp 424 80
all 425
imp 426 80
imp 427 181
imp 181 427
hyp
all 363
imp 431 80
= 423 360
imp 433 80
all 434
imp 435 80
= 133 326
imp 437 80
all 438
imp 439 80
+ 326 1
= 441 5
imp 442 80
all 443
imp 444 80
= 133 5
imp 446 80
all 447
imp 448 80
imp 445 449
imp 440 450
* 300 98
+ 452 1
= 453 17
imp 454 80
all 455
imp 456 80
= 453 5
imp 458 80
all 459
imp 460 80
imp 94 461
imp 457 462
all 463
spec 111 67 430
spec 464 66 465
spec 451 98 466
= 99 98
imp 468 80
all 469
imp 470 80
= 114 113
imp 472 80
all 473
imp 474 80
= 133 336
imp 476 80
all 477
imp 478 80
imp 94 479
imp 475 480
+ 300 1
= 482 300
imp 483 80
all 484
imp 485 80
* 300 17
+ 487 1
* 300 5
= 488 489
imp 490 80
all 491
imp 492 80
imp 94 493
imp 486 494
all 495
v n6
+ 497 1
= 498 98
imp 499 80
all 500
imp 501 80
* 497 17
+ 503 1
= 504 134
imp 505 80
all 506
imp 507 80
imp 94 508
imp 502 509
all 510
all 511
spec 143 17 430
spec 512 17 513
spec 496 1 514
spec 481 5 515
spec 83 17 430
mp 471 516 517
mp 181 518 430
mp 436 467 519
= 98 0
imp 521 168
= 193 113
imp 523 80
all 524
imp 525 80
imp 341 80
all 527
imp 528 80
imp 526 529
imp 530 80
imp 522 531
imp 532 80
all 339
imp 534 80
imp 533 535
= 228 497
imp 537 80
imp 227 538
imp 539 80
imp 540 80
all 541
imp 542 80
imp 273 543
imp 544 80
imp 386 545
imp 546 80
all 538
imp 548 80
imp 547 549
all 550
spec 395 98 430
spec 551 17 552
spec 536 5 553
mp 372 554 430
mp 432 520 555
intro 556
mp 429 430 557
= 299 113
imp 559 80
all 560
imp 561 80
spec 158 98 430
= 299 134
imp 564 80
all 565
imp 566 80
+ 301 1
= 568 132
imp 569 80
all 570
imp 571 80
= 568 5
imp 573 80
all 574
imp 575 80
imp 449 576
imp 572 577
s 497
+ 579 1
= 580 17
imp 581 80
all 582
imp 583 80
= 580 5
imp 585 80
all 586
imp 587 80
imp 94 588
imp 584 589
all 590
spec 111 205 430
spec 591 67 592
spec 578 98 593
* 98 145
+ 595 1
= 596 134
imp 597 80
all 598
imp 599 80
= 299 595
imp 601 80
all 602
imp 603 80
* 113 205
= 568 605
imp 606 80
all 607
imp 608 80
+ 605 1
= 610 5
imp 611 80
all 612
imp 613 80
imp 614 576
imp 609 615
spec 591 413 592
spec 616 67 617
* 113 6
= 568 619
imp 620 80
all 621
imp 622 80
imp 533 623
imp 526 624
= 580 413
imp 626 80
all 627
imp 628 80
imp 547 629
imp 273 630
all 631
spec 421 98 430
spec 632 17 633
spec 625 5 634
mp 248 635 430
mp 372 636 430
mp 604 618 637
= 321 5
imp 639 80
all 640
imp 641 80
= 610 336
imp 643 80
all 644
imp 645 80
imp 642 646
imp 475 647
spec 496 6 514
spec 648 1 649
mp 471 650 517
imp 181 80
spec 296 1 430
spec 295 5 653
mp 652 654 430
mp 163 651 655
mp 600 638 656
mp 567 594 657
mp 427 658 430
mp 562 563 659
intro 660
dne 661
intro 662
mp 428 558 663
intro 664
intro 665
intro 666
gen 667
gen 668
gen 669
gen 670
intro 671
mp 387 430 430
intro 673
intro 674
mp 389 430 675
intro 676
dne 677
mp 273 678 430
+ 5 360
s 680
+ 681 1
= 682 595
imp 683 80
all 684
imp 685 80
= 299 681
imp 687 80
all 688
imp 689 80
+ 17 326
s 691
= 568 692
imp 693 80
all 694
imp 695 80
+ 692 1
= 697 5
imp 698 80
all 699
imp 700 80
imp 701 576
imp 696 702
+ 1 66
s 704
spec 591 705 592
spec 703 413 706
= 205 705
= 298 1
imp 709 576
spec 96 205 430
spec 710 705 711
= 298 170
= 113 1
+ 360 5
= 715 1
* 5 17
+ 1 717
= 1 680
= 680 8
* 1 98
= 249 721
spec 63 17 430
spec 722 5 723
refl 704
law 725
subst 720 66 717 724 726
subst 719 704 718 727 726
+ 717 1
* 17 98
+ 730 1
+ 1 730
= 731 732
spec 15 717 430
spec 733 1 734
= 715 13
refl 228
law 737
subst 736 66 717 724 738
subst 716 729 718 735 739
subst 716 718 704 728 740
= 1 715
subst 742 228 98 430 738
subst 714 228 704 741 743
refl 205
law 745
subst 713 98 704 744 746
mp 708 712 747
mp 690 707 748
+ 98 360
+ 750 1
= 751 595
imp 752 80
all 753
imp 754 80
= 682 750
imp 756 80
all 757
imp 758 80
+ 113 326
= 697 760
imp 761 80
all 762
imp 763 80
+ 760 1
= 765 5
imp 766 80
all 767
imp 768 80
imp 769 701
imp 764 770
* 300 113
+ 98 772
s 773
+ 774 1
= 775 17
imp 776 80
all 777
imp 778 80
= 775 5
imp 780 80
all 781
imp 782 80
imp 94 783
imp 779 784
all 785
+ 17 66
spec 111 705 430
spec 786 787 788
spec 771 413 789
= 361 360
imp 791 80
all 792
imp 793 80
= 146 113
imp 795 80
all 796
imp 797 80
+ 113 5
= 697 799
imp 800 80
all 801
imp 802 80
imp 445 803
imp 798 804
+ 98 17
s 806
+ 807 1
+ 300 5
= 808 809
imp 810 80
all 811
imp 812 80
imp 94 813
imp 325 814
all 815
spec 411 1 430
spec 410 17 817
spec 816 66 818
spec 805 66 819
mp 227 820 430
spec 83 66 430
mp 794 821 822
mp 759 790 823
= 787 413
= 750 1
imp 826 769
spec 96 787 430
spec 827 413 828
+ 717 17
= 1 595
= 595 1
+ 51 5
* 17 833
+ 51 17
* 98 835
= 836 1
+ 17 717
+ 1 98
= 99 839
spec 15 17 430
spec 840 717 841
* 17 51
+ 843 66
* 98 51
+ 845 360
= 846 1
= 750 99
refl 787
law 849
subst 848 66 717 724 850
+ 1 360
= 846 852
spec 53 17 430
refl 844
law 855
subst 853 843 17 854 856
subst 847 787 838 851 857
* 98 193
+ 845 249
= 859 860
* 113 8
* 113 1
+ 336 863
= 862 864
all 865
spec 71 17 430
spec 866 51 867
spec 861 5 868
subst 837 844 838 858 869
subst 837 838 830 842 870
= 595 249
= 145 1
+ 5 51
= 25 42
spec 15 5 430
spec 875 51 876
+ 17 51
= 1 878
= 878 1
+ 5 0
s 881
+ 17 0
s 883
= 884 170
add0 5
law 886
refl 882
law 888
subst 885 881 5 887 889
addS 5 0
law 891
subst 880 882 6 890 892
refl 874
law 894
subst 879 874 6 893 895
subst 873 874 833 877 896
refl 413
law 898
subst 872 6 833 897 899
subst 832 834 830 871 900
subst 831 413 830 901 899
subst 826 838 830 842 851
subst 826 830 413 902 903
mp 825 829 904
mp 755 824 905
mp 686 749 906
intro 907
mp 229 430 430
intro 909
intro 910
mp 231 430 911
intro 912
dne 913
mp 229 908 914
intro 915
mp 227 430 430
intro 917
intro 918
mp 231 430 919
intro 920
dne 921
mp 227 916 922
intro 923
mp 232 924 430
mp 604 430 925
intro 926
gen 927
mp 234 679 928
intro 929
dne 930
intro 931
intro 932
gen 933
gen 934
gen 935
mp 422 672 936
intro 937
+ 298 17
+ 939 1
= 940 121
imp 941 80
all 942
imp 943 80
= 402 939
imp 945 80
all 946
imp 947 80
+ 300 98
s 949
+ 950 1
+ 301 98
= 951 952
imp 953 80
all 954
imp 955 80
+ 952 1
= 957 5
imp 958 80
all 959
imp 960 80
= 951 5
imp 962 80
all 963
imp 964 80
imp 961 965
imp 956 966
+ 497 113
s 968
+ 969 1
= 970 17
imp 971 80
all 972
imp 973 80
= 970 5
imp 975 80
all 976
imp 977 80
imp 94 978
imp 974 979
all 980
+ 205 5
s 121
spec 111 983 430
spec 981 982 984
spec 967 25 985
= 983 982
= 401 1
imp 988 965
spec 96 983 430
spec 989 982 990
= 1 939
s 114
= 299 993
spec 11 98 430
spec 994 5 995
refl 982
law 997
subst 992 982 983 996 998
mp 987 991 999
mp 948 986 1000
= 568 113
imp 1002 80
all 1003
imp 1004 80
= 957 799
imp 1006 80
all 1007
imp 1008 80
imp 107 1009
imp 1005 1010
= 580 300
imp 1012 80
all 1013
imp 1014 80
+ 579 17
+ 1016 1
= 1017 809
imp 1018 80
all 1019
imp 1020 80
imp 94 1021
imp 1015 1022
all 1023
v n7
s 1025
+ 1026 1
= 1027 98
imp 1028 80
all 1029
imp 1030 80
+ 1026 17
+ 1032 1
= 1033 121
imp 1034 80
all 1035
imp 1036 80
imp 94 1037
imp 1031 1038
all 1039
all 1040
spec 130 205 430
spec 1041 17 1042
spec 1024 5 1043
spec 1011 1 1044
mp 400 1045 430
mp 94 1046 430
mp 944 1001 1047
intro 1048
intro 1049
gen 1050
gen 1051
gen 1052
gen 1053
mp 412 938 1054
intro 1055
imp 261 80
all 1057
= 1 113
imp 267 1059
= 278 300
imp 1061 80
all 1062
imp 1063 80
imp 1064 80
imp 277 1065
imp 1066 80
imp 273 1067
imp 1068 80
imp 1060 1069
imp 1070 80
imp 1071 80
all 1072
imp 1073 80
spec 293 17 430
spec 1074 5 1075
spec 363 1 430
imp 521 242
= 441 300
imp 1079 80
imp 335 1080
imp 1081 80
imp 1082 80
all 1083
imp 1084 80
imp 526 1085
imp 1086 80
imp 1078 1087
imp 1088 80
imp 521 1059
+ 863 5
= 1091 300
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
imp 359 1096
imp 1097 80
imp 526 1098
imp 1099 80
imp 1090 1100
imp 1101 80
imp 1102 362
imp 1089 1103
= 113 0
imp 1105 267
= 193 300
imp 1107 80
all 1108
imp 1109 80
= 7 497
imp 1111 80
all 1112
imp 1113 80
= 488 497
imp 1115 80
imp 1114 1116
imp 1117 80
imp 1118 80
all 1119
imp 1120 80
imp 1110 1121
imp 1122 80
imp 1106 1123
imp 1124 80
= 1 300
imp 1105 1126
* 300 1
+ 1128 5
= 1129 497
imp 1130 80
all 1131
imp 1132 80
imp 1133 80
imp 335 1134
imp 1135 80
imp 1110 1136
imp 1137 80
imp 1127 1138
imp 1139 80
imp 1140 338
imp 1125 1141
all 1142
= 361 1025
imp 1144 80
imp 359 1145
imp 1146 80
imp 1147 80
all 1148
imp 1149 80
imp 248 1150
imp 1151 80
imp 355 1152
imp 1153 80
= 1 497
imp 242 1155
= 250 1025
imp 1157 80
all 1158
imp 1159 80
imp 1160 80
imp 227 1161
imp 1162 80
imp 248 1163
imp 1164 80
imp 1156 1165
imp 1166 80
imp 1167 537
imp 1154 1168
all 1169
all 1170
spec 384 98 430
spec 1171 17 1172
spec 1143 5 1173
spec 1104 1 1174
mp 372 1175 430
mp 261 1176 430
mp 229 1077 1177
intro 1178
mp 432 430 1179
intro 1180
gen 1181
mp 1058 1076 1182
intro 1183
dne 1184
intro 1185
gen 1186
gen 1187
gen 1188
mp 396 1056 1189
intro 1190
imp 242 80
imp 1102 365
imp 1089 1193
imp 526 1194
imp 1140 341
imp 1125 1196
imp 1110 1197
all 1198
imp 1167 540
imp 1154 1200
imp 248 1201
all 1202
all 1203
spec 378 98 430
spec 1204 17 1205
spec 1199 5 1206
spec 1195 1 1207
= 0 17
imp 1209 80
= 2 98
imp 1211 80
all 1212
imp 1213 80
= 0 1
imp 1215 80
imp 1216 197
imp 88 1217
spec 187 0 430
spec 1218 17 1219
spec 88 17 430
mp 1214 1220 1221
refl 0
law 1223
subst 168 0 17 430 1224
mp 242 430 1225
intro 1226
mp 1210 1222 1227
mp 248 1208 1228
mp 372 1229 430
mp 261 1230 430
mp 231 1231 911
intro 1232
dne 1233
mp 229 430 1234
intro 1235
mp 244 430 430
intro 1237
intro 1238
mp 260 430 1239
intro 1240
dne 1241
mp 242 1242 430
spec 3 1 430
= 360 1
* 0 5
spec 49 5 430
* 1 17
= 360 1248
refl 66
law 1250
subst 1249 17 0 430 1251
subst 1245 1246 0 1247 1252
subst 736 66 0 1253 738
subst 716 2 1 1244 1254
subst 716 1 98 1243 1255
mp 229 430 1256
intro 1257
mp 1192 1236 1258
intro 1259
dne 1260
intro 1261
intro 1262
gen 1263
gen 1264
gen 1265
gen 1266
mp 385 1191 1267
intro 1268
mp 369 430 430
intro 1270
intro 1271
mp 371 430 1272
intro 1273
dne 1274
mp 248 1275 430
= 715 113
imp 1277 80
imp 798 1278
imp 1279 80
+ 863 17
= 1281 300
imp 1282 80
all 1283
imp 1284 80
imp 1285 80
imp 798 1286
imp 1287 80
imp 325 1283
imp 1289 80
+ 772 1
= 1291 497
imp 1292 80
imp 1114 1293
imp 1294 80
= 98 1
= 5 17
imp 1297 80
imp 1296 1298
= 146 300
imp 1300 80
all 1301
imp 1302 80
+ 326 5
= 1304 300
imp 1305 80
imp 1303 1306
imp 1307 80
= 321 497
imp 1309 80
all 1310
imp 1311 80
+ 772 17
= 1313 497
imp 1314 80
imp 1312 1315
imp 1316 80
+ 489 1
= 1318 497
imp 1319 80
imp 1114 1320
imp 1321 80
= 113 5
imp 1323 344
imp 1324 80
imp 1322 1325
imp 1317 1326
= 299 1025
imp 1328 80
all 1329
imp 1330 80
* 497 300
+ 1332 98
= 1333 1025
imp 1334 80
imp 1331 1335
imp 1336 80
= 7 1025
imp 1338 80
all 1339
imp 1340 80
* 497 5
+ 1342 1
= 1343 1025
imp 1344 80
imp 1341 1345
imp 1346 80
= 300 5
imp 1296 80
imp 1348 1349
imp 1350 80
imp 1347 1351
imp 1337 1352
all 1353
v n8
= 321 1355
imp 1356 80
all 1357
imp 1358 80
* 1025 497
+ 1360 17
= 1361 1355
imp 1362 80
imp 1359 1363
imp 1364 80
= 7 1355
imp 1366 80
all 1367
imp 1368 80
* 1025 5
+ 1370 1
= 1371 1355
imp 1372 80
imp 1369 1373
imp 1374 80
= 497 5
imp 1376 344
imp 1377 80
imp 1375 1378
imp 1365 1379
all 1380
all 1381
v n9
= 321 1383
imp 1384 80
all 1385
imp 1386 80
* 1355 98
+ 1388 17
= 1389 1383
imp 1390 80
imp 1387 1391
imp 1392 80
= 7 1383
imp 1394 80
all 1395
imp 1396 80
* 1355 5
+ 1398 1
= 1399 1383
imp 1400 80
imp 1397 1401
imp 1402 80
imp 1403 346
imp 1393 1404
all 1405
all 1406
all 1407
v n10
= 327 1409
imp 1410 80
imp 325 1411
imp 1412 80
= 337 1409
imp 1414 80
imp 335 1415
imp 1416 80
imp 1417 346
imp 1413 1418
all 1419
all 1420
all 1421
all 1422
spec 353 300 430
spec 1423 113 1424
spec 1408 98 1425
spec 1382 5 1426
spec 1354 1 1427
spec 1327 17 1428
mp 1308 1429 430
mp 1290 1430 430
mp 1297 430 430
intro 1432
intro 1433
mp 1299 1431 1434
intro 1435
dne 1436
subst 1295 5 17 1437 430
intro 1438
mp 325 430 430
mp 1282 1440 430
intro 1441
mp 1290 1439 1442
mp 331 430 1443
intro 1444
gen 1445
mp 1284 430 1446
intro 1447
dne 1448
intro 1449
mp 1285 430 430
intro 1451
intro 1452
mp 1287 430 1453
intro 1454
dne 1455
mp 1285 1450 1456
intro 1457
mp 798 430 430
intro 1459
intro 1460
mp 1287 430 1461
intro 1462
dne 1463
mp 798 1458 1464
intro 1465
= 5 113
imp 521 1467
imp 526 1288
imp 1469 80
imp 1468 1470
mp 1469 430 430
intro 1472
intro 1473
mp 1471 430 1474
intro 1475
dne 1476
mp 526 1477 430
mp 1288 1466 1478
intro 1479
mp 362 430 430
intro 1481
intro 1482
mp 364 430 1483
intro 1484
dne 1485
mp 362 1480 1486
intro 1487
mp 359 430 430
intro 1489
intro 1490
mp 364 430 1491
intro 1492
dne 1493
mp 359 1488 1494
intro 1495
mp 365 1496 430
mp 1280 430 1497
intro 1498
gen 1499
mp 367 1276 1500
intro 1501
dne 1502
intro 1503
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
gen 1509
mp 379 1269 1510
intro 1511
= 300 170
imp 1513 80
all 1514
spec 198 113 430
= 193 205
imp 1517 80
all 1518
imp 1519 80
= 193 298
imp 1521 80
all 1522
imp 1523 80
= 299 5
imp 1525 80
all 1526
imp 1527 80
imp 1528 197
imp 1524 1529
imp 94 197
imp 273 1531
all 1532
spec 111 51 430
spec 1533 145 1534
spec 1530 113 1535
imp 88 203
spec 152 0 430
spec 1537 17 1538
mp 1214 1539 1221
mp 1520 1536 1540
intro 1440
intro 1542
mp 330 430 1543
intro 1544
dne 1545
mp 325 1541 1546
mp 1110 1516 1547
= 113 17
imp 342 80
imp 1549 1550
imp 1551 80
= 299 6
imp 1553 80
all 1554
imp 1555 80
* 170 113
+ 1557 98
= 1558 497
imp 1559 80
imp 1556 1560
imp 1561 80
* 170 17
+ 1563 5
= 1564 497
imp 1565 80
imp 150 1566
imp 1567 80
= 99 300
imp 1569 80
all 1570
imp 1571 80
= 482 98
imp 1573 80
all 1574
imp 1575 80
= 498 5
imp 1577 80
all 1578
imp 1579 80
= 8 497
imp 1581 80
all 1582
imp 1583 80
= 300 1
imp 1584 1585
imp 1580 1586
spec 191 113 430
spec 1587 17 1588
= 321 145
imp 1590 80
all 1591
imp 1592 80
* 6 98
+ 1594 17
= 1595 1025
+ 55 113
= 1597 1025
= 8 113
imp 1599 80
all 1600
imp 1601 80
imp 1598 1602
imp 1596 1603
imp 1593 1604
= 299 205
imp 1606 80
all 1607
imp 1608 80
* 145 5
+ 1610 98
= 1611 1355
* 145 1
+ 1613 300
= 1614 1355
imp 1615 181
imp 1612 1616
imp 1609 1617
all 1618
= 568 298
imp 1620 80
all 1621
imp 1622 80
* 205 5
+ 1624 113
= 1625 1383
+ 210 17
= 1627 1383
imp 1628 181
imp 1626 1629
imp 1623 1630
all 1631
all 1632
= 307 1409
= 310 1409
imp 1635 181
imp 1634 1636
imp 305 1637
all 1638
all 1639
all 1640
v n11
= 307 1642
= 310 1642
imp 1644 181
imp 1643 1645
imp 305 1646
all 1647
all 1648
all 1649
all 1650
spec 319 497 430
spec 1651 1 1652
spec 1641 5 1653
spec 1633 98 1654
spec 1619 17 1655
spec 1605 113 1656
mp 150 1657 430
mp 1565 1658 430
mp 1559 1659 430
mp 1576 1589 1660
= 568 145
imp 1662 80
all 1663
imp 1664 80
* 6 300
+ 1666 113
= 1667 1025
+ 55 17
= 1669 1025
imp 1670 1584
imp 1668 1671
imp 1665 1672
= 580 205
imp 1674 80
all 1675
imp 1676 80
+ 1610 300
= 1678 1355
+ 1613 98
= 1680 1355
imp 1681 181
imp 1679 1682
imp 1677 1683
all 1684
= 1027 298
imp 1686 80
all 1687
imp 1688 80
+ 1624 497
= 1690 1383
imp 1691 1629
imp 1689 1692
all 1693
all 1694
spec 1641 98 1653
spec 1695 5 1696
spec 1685 113 1697
spec 1673 17 1698
mp 1556 1699 430
mp 1559 1700 430
mp 1565 1701 430
mp 1572 1661 1702
mp 1549 430 1703
+ 1557 5
= 1558 1705
+ 1 113
= 1707 42
imp 1708 1549
+ 1 300
= 1710 13
imp 1711 1348
all 1712
spec 46 98 430
spec 1713 5 1714
spec 1709 1557 1715
= 1667 1
= 1025 1
= 1595 1669
refl 113
law 1720
subst 1126 113 17 1703 1721
refl 1564
law 1723
subst 1719 17 113 1722 1724
= 1 1595
subst 1726 1564 497 430 1724
subst 1718 1564 1705 1725 1727
subst 1717 497 1705 1728 430
mp 1706 1716 1729
mp 342 1704 1730
intro 1731
intro 1732
mp 1565 430 430
intro 1734
intro 1735
mp 1567 430 1736
intro 1737
dne 1738
mp 1565 1733 1739
intro 1740
mp 150 430 430
intro 1742
intro 1743
mp 1567 430 1744
intro 1745
dne 1746
mp 150 1741 1747
intro 1748
+ 721 17
= 1750 1025
imp 1751 80
imp 642 1752
imp 1753 80
subst 1754 300 170 430 430
mp 1568 1749 1755
intro 1756
mp 1559 430 430
intro 1758
intro 1759
mp 1561 430 1760
intro 1761
dne 1762
mp 1559 1757 1763
intro 1764
mp 1556 430 430
intro 1766
intro 1767
mp 1561 430 1768
intro 1769
dne 1770
mp 1556 1765 1771
intro 1772
* 1 300
+ 1774 113
= 1775 1025
imp 1776 80
imp 576 1777
imp 1778 80
subst 1779 300 170 430 430
mp 1562 1773 1780
mp 1552 430 1781
intro 1782
gen 1783
mp 1515 1548 1784
intro 1785
dne 1786
intro 1787
intro 1788
gen 1789
gen 1790
gen 1791
gen 1792
gen 1793
gen 1794
mp 354 1512 1795
intro 1796
* 301 17
+ 1798 113
s 1799
+ 1800 1
= 1801 1799
imp 1802 80
all 1803
imp 1804 80
spec 158 307 430
* 301 5
+ 1807 98
+ 1808 1
= 1809 1799
imp 1810 80
all 1811
imp 1812 80
= 1801 1808
imp 1814 80
all 1815
imp 1816 80
* 579 98
+ 1818 300
s 1819
+ 1820 1
* 579 17
+ 1822 113
= 1821 1823
imp 1824 80
all 1825
imp 1826 80
+ 1823 1
= 1828 5
imp 1829 80
all 1830
imp 1831 80
= 1821 5
imp 1833 80
all 1834
imp 1835 80
imp 1832 1836
imp 1827 1837
* 1026 113
+ 1839 497
s 1840
+ 1841 1
= 1842 17
imp 1843 80
all 1844
imp 1845 80
= 1842 5
imp 1847 80
all 1848
imp 1849 80
imp 94 1850
imp 1846 1851
all 1852
s 307
spec 111 1854 430
spec 1853 310 1855
spec 1838 307 1856
+ 1798 301
+ 1858 1
= 1859 1808
imp 1860 80
all 1861
imp 1862 80
= 1801 1858
imp 1864 80
all 1865
imp 1866 80
+ 1818 579
= 1821 1868
imp 1869 80
all 1870
imp 1871 80
+ 1868 1
= 1873 5
imp 1874 80
all 1875
imp 1876 80
imp 1877 1836
imp 1872 1878
+ 306 298
spec 1853 1880 1855
spec 1879 310 1881
+ 1798 298
+ 1883 1
= 1884 1858
imp 1885 80
all 1886
imp 1887 80
= 1801 1883
imp 1889 80
all 1890
imp 1891 80
+ 1818 301
= 1821 1893
imp 1894 80
all 1895
imp 1896 80
+ 1893 1
= 1898 5
imp 1899 80
all 1900
imp 1901 80
imp 1902 1836
imp 1897 1903
+ 306 205
spec 1853 1905 1855
spec 1904 1880 1906
= 1854 1905
= 1800 1
imp 1909 1836
spec 96 1854 430
spec 1910 1905 1911
= 1 1883
addS 306 98
law 1914
refl 1905
law 1916
subst 1913 1905 1854 1915 1917
mp 1908 1912 1918
mp 1892 1907 1919
+ 1798 1
= 1921 1798
imp 1922 80
all 1923
imp 1924 80
+ 1818 1
= 1926 1818
imp 1927 80
all 1928
imp 1929 80
+ 1818 5
= 1898 1931
imp 1932 80
all 1933
imp 1934 80
imp 576 1935
imp 1930 1936
+ 1839 1
= 1938 1839
imp 1939 80
all 1940
imp 1941 80
+ 1839 17
+ 1943 1
+ 1839 5
= 1944 1945
imp 1946 80
all 1947
imp 1948 80
imp 94 1949
imp 1942 1950
all 1951
s 1355
* 1953 300
+ 1954 1
= 1955 98
imp 1956 80
all 1957
imp 1958 80
+ 1954 17
+ 1960 1
= 1961 121
imp 1962 80
all 1963
imp 1964 80
imp 94 1965
imp 1959 1966
all 1967
all 1968
spec 130 306 430
spec 1969 306 1970
spec 1952 205 1971
spec 1937 298 1972
spec 83 306 430
mp 1925 1973 1974
mp 305 1975 430
mp 1888 1920 1976
mp 1867 1882 1977
+ 1807 1
= 1979 1808
imp 1980 80
all 1981
imp 1982 80
= 1859 1807
imp 1984 80
all 1985
imp 1986 80
= 1873 1822
imp 1988 80
all 1989
imp 1990 80
+ 1822 1
= 1992 5
imp 1993 80
all 1994
imp 1995 80
imp 1996 1877
imp 1991 1997
+ 1839 1026
+ 1999 1
= 2000 17
imp 2001 80
all 2002
imp 2003 80
= 2000 5
imp 2005 80
all 2006
imp 2007 80
imp 94 2008
imp 2004 2009
all 2010
spec 111 1880 430
spec 2011 309 2012
spec 1998 310 2013
* 301 145
+ 2015 1
= 2016 1807
imp 2017 80
all 2018
imp 2019 80
= 1859 2015
imp 2021 80
all 2022
imp 2023 80
* 579 205
= 1873 2025
imp 2026 80
all 2027
imp 2028 80
+ 2025 1
= 2030 5
imp 2031 80
all 2032
imp 2033 80
imp 2034 1877
imp 2029 2035
* 298 6
spec 2011 2037 2012
spec 2036 309 2038
= 1880 2037
= 1858 1
imp 2041 1877
spec 96 1880 430
spec 2042 2037 2043
= 1 2015
mulS 298 5
law 2046
refl 2037
law 2048
subst 2045 2037 1880 2047 2049
mp 2040 2044 2050
mp 2024 2039 2051
= 568 301
imp 2053 80
all 2054
imp 2055 80
= 580 579
imp 2057 80
all 2058
imp 2059 80
* 579 5
= 2030 2061
imp 2062 80
all 2063
imp 2064 80
imp 642 2065
imp 2060 2066
= 1027 1026
imp 2068 80
all 2069
imp 2070 80
* 1026 17
+ 2072 1
* 1026 5
= 2073 2074
imp 2075 80
all 2076
imp 2077 80
imp 94 2078
imp 2071 2079
all 2080
+ 1953 1
= 2082 98
imp 2083 80
all 2084
imp 2085 80
* 1953 17
+ 2087 1
= 2088 134
imp 2089 80
all 2090
imp 2091 80
imp 94 2092
imp 2086 2093
all 2094
all 2095
spec 143 298 430
spec 2096 298 2097
spec 2081 6 2098
spec 2067 1 2099
spec 83 298 430
mp 2056 2100 2101
mp 163 2102 430
mp 2020 2052 2103
mp 1987 2014 2104
= 310 310
spec 1981 17 430
refl 310
law 2108
mp 2106 2107 2109
intro 2110
mp 1983 2105 2111
mp 1863 1978 2112
mp 1817 1857 2113
= 310 307
= 1808 1
imp 2116 1832
spec 96 310 430
spec 2117 307 2118
= 1 1799
refl 307
law 2121
subst 2120 307 300 430 2122
subst 2116 300 307 2123 430
mp 2115 2119 2124
mp 1813 2114 2125
mp 1805 1806 2126
intro 2127
mp 163 2128 655
intro 2129
dne 2130
intro 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
mp 320 1797 2140
intro 2141
= 1 5
imp 2143 80
spec 187 1 430
spec 186 5 2145
imp 107 80
= 8 98
imp 2148 80
all 2149
imp 2150 80
imp 2147 2151
spec 183 5 430
spec 2152 1 2153
mp 177 2154 430
mp 181 2146 2155
imp 343 107
spec 96 5 430
spec 2157 1 2158
refl 1
law 2160
subst 2143 1 5 430 2161
mp 90 2159 2162
mp 94 430 2163
intro 2164
mp 2144 2156 2165
intro 2166
gen 2167
gen 2168
mp 297 2142 2169
intro 2170
= 228 113
imp 2172 80
imp 227 2173
imp 2174 80
imp 2175 80
all 2176
imp 2177 80
imp 2178 80
all 2179
imp 2180 80
imp 197 2181
spec 240 5 430
spec 2182 1 2183
spec 1218 1 1219
spec 88 1 430
mp 88 2185 2186
subst 168 0 1 430 1224
mp 168 430 2188
intro 2189
mp 1216 2187 2190
mp 197 2184 2191
imp 1058 80
imp 1102 80
all 2194
imp 2195 80
spec 2194 1 430
imp 365 1102
imp 341 1140
all 2199
imp 540 1167
all 2201
all 2202
spec 265 98 430
spec 2203 17 2204
spec 2200 5 2205
spec 2198 1 2206
mp 232 2207 430
mp 261 2197 2208
intro 2209
mp 2196 430 2210
intro 2211
gen 2212
mp 234 430 2213
intro 2214
dne 2215
mp 2193 430 2216
intro 2217
gen 2218
mp 237 2192 2219
intro 2220
dne 2221
mp 292 430 2222
intro 2223
= 5 5
imp 168 2225
+ 56 17
= 2227 17
imp 2228 80
all 2229
imp 2230 80
imp 2231 80
imp 163 2232
imp 2233 80
imp 197 2234
imp 2235 80
imp 2226 2236
imp 2237 80
spec 290 5 430
refl 5
law 2240
intro 2241
mp 2226 430 2242
imp 197 1216
spec 166 0 430
spec 2244 1 2245
mp 197 2246 430
subst 2143 1 0 430 2161
mp 1215 2247 2248
intro 2249
dne 2250
intro 2251
mp 2235 2243 2252
intro 2253
mp 2238 2239 2254
intro 2255
mp 292 430 2256
intro 2257
mp 169 2224 2258
intro 2259
dne 2260
gen 2261
gen 2262
mp 294 2171 2263
intro 2264
spec 2244 17 2245
= 193 145
imp 2267 80
all 2268
imp 2269 80
imp 163 197
imp 2270 2271
spec 1533 170 1534
spec 2272 17 2273
spec 1537 1 1538
mp 88 2275 2186
mp 203 2274 2276
mp 227 2277 922
mp 248 2266 2278
refl 17
law 2280
subst 243 17 0 430 2281
mp 1209 2279 2282
intro 2283
dne 2284
intro 2285
mp 244 430 2286
mp 227 430 922
spec 252 5 430
mp 229 2289 914
intro 2290
mp 254 2288 2291
intro 2292
intro 2293
mp 258 2287 2294
intro 2295
intro 2296
gen 2297
gen 2298
gen 2299
gen 2300
mp 266 2265 2301
intro 2302
spec 198 1 430
mp 197 2304 430
imp 359 425
imp 2306 80
imp 2307 80
all 2308
imp 2309 80
imp 2310 80
all 2311
imp 2312 80
= 228 300
imp 2314 80
imp 227 2315
imp 2316 80
imp 2317 80
all 2318
imp 2319 80
imp 2320 80
all 2321
imp 2322 80
subst 268 5 170 430 2241
= 7 145
imp 2325 80
all 2326
imp 2327 80
+ 1613 5
= 2329 113
imp 2330 80
all 2331
imp 2332 80
imp 2333 80
imp 2328 2334
imp 2335 80
imp 2336 80
all 2337
spec 222 1 430
spec 221 17 2339
= 7 298
imp 2341 80
all 2342
imp 2343 80
+ 1624 1
= 2345 300
imp 2346 80
imp 2344 2347
imp 2348 80
imp 2349 80
all 2350
imp 2351 80
imp 2352 80
all 2353
imp 2354 80
= 7 301
imp 2356 80
all 2357
imp 2358 80
+ 306 1
= 2360 497
imp 2361 80
imp 2359 2362
imp 2363 80
imp 2364 80
all 2365
imp 2366 80
imp 2367 80
all 2368
imp 2369 80
spec 2368 1 430
= 146 205
imp 2372 80
all 2373
imp 2374 80
imp 2375 2331
imp 2376 80
spec 2350 5 430
mp 2375 430 430
mp 2330 2379 430
intro 2380
mp 2377 2378 2381
intro 2382
mp 2352 2371 2383
intro 2384
mp 2370 430 2385
intro 2386
gen 2387
mp 2332 430 2388
intro 2389
dne 2390
intro 2391
mp 2333 430 430
intro 2393
intro 2394
mp 2335 430 2395
intro 2396
dne 2397
mp 2333 2392 2398
intro 2399
mp 2328 430 430
intro 2401
intro 2402
mp 2335 430 2403
intro 2404
dne 2405
mp 2328 2400 2406
intro 2407
mp 2336 2408 430
mp 2355 430 2409
intro 2410
gen 2411
mp 2338 2340 2412
intro 2413
dne 2414
subst 2323 170 5 2324 2415
mp 2313 430 2416
intro 2417
gen 2418
mp 173 2305 2419
intro 2420
dne 2421
intro 2422
gen 2423
gen 2424
mp 241 2303 2425
intro 2426
= 211 145
imp 2428 80
all 2429
imp 2430 80
imp 2431 80
imp 209 2432
imp 2433 80
imp 2434 80
all 2435
imp 2436 80
imp 221 2437
all 2438
= 2329 0
imp 2440 80
all 2441
imp 2442 80
imp 2443 80
imp 2328 2444
imp 2445 80
imp 2446 80
all 2447
imp 2448 80
ind 221
+ 55 0
= 2451 0
imp 2452 80
all 2453
imp 2454 80
imp 2455 80
imp 203 2456
imp 2457 80
spec 2447 0 430
spec 203 1 430
mp 203 430 2460
* 170 0
+ 2462 0
= 2463 0
spec 2453 0 430
* 6 0
+ 2466 0
= 2467 1
mul0 170
law 2469
add0 2462
law 2471
subst 2468 2462 0 2470 2472
mp 2464 2465 2473
intro 2474
mp 2455 2461 2475
intro 2476
mp 2458 2459 2477
intro 2478
mp 2449 2450 2479
+ 309 5
= 2481 205
imp 2482 80
all 2483
imp 2484 80
imp 2485 80
imp 2344 2486
imp 2487 80
imp 2488 80
all 2489
imp 2490 80
mp 215 430 430
intro 2492
intro 2493
mp 217 430 2494
intro 2495
dne 2496
* 301 1
+ 2498 5
= 2499 298
imp 2500 80
all 2501
imp 2502 80
imp 2503 80
imp 2359 2504
imp 2505 80
imp 2506 80
all 2507
imp 2508 80
= 6 205
imp 2510 80
s 145
+ 2512 1
= 2513 298
imp 2514 80
all 2515
imp 2516 80
+ 309 145
= 2518 205
imp 2519 80
all 2520
imp 2521 80
imp 2522 80
imp 2517 2523
imp 2524 80
spec 2507 6 430
= 146 298
imp 2527 80
all 2528
imp 2529 80
imp 873 80
s 205
+ 2532 1
= 2533 5
imp 2534 80
all 2535
imp 2536 80
imp 2531 2537
imp 642 2538
spec 187 6 430
spec 2539 205 2540
mp 2530 2541 430
mp 2511 2542 430
mp 2517 430 2543
+ 210 6
= 2545 145
spec 2520 1 430
+ 306 145
= 2548 1
s 211
+ 306 17
s 2551
= 2552 170
refl 2550
law 2554
subst 2553 211 17 430 2555
addS 210 5
law 2557
subst 2549 2550 145 2556 2558
mp 2546 2547 2559
intro 2560
mp 2522 2544 2561
intro 2562
mp 2525 2526 2563
intro 2564
mp 2509 430 2565
intro 2566
+ 309 0
= 2568 205
imp 2569 80
all 2570
imp 2571 80
imp 2572 80
imp 1524 2573
imp 2574 80
spec 2507 0 430
spec 203 98 430
mp 1524 430 2577
* 205 170
+ 2579 0
= 2580 145
spec 2570 170 430
+ 2037 0
= 2583 1
+ 210 205
= 1880 1
+ 61 1
+ 61 145
= 2587 2588
= 1 298
= 1 145
refl 6
law 2592
subst 2591 6 205 430 2593
subst 2590 205 6 2594 746
+ 55 6
refl 2596
law 2597
subst 2589 6 205 2595 2598
subst 2586 2545 145 2559 2599
mulS 205 1
law 2601
add0 2579
law 2603
subst 2584 2579 2585 2602 2604
subst 2584 2585 145 2600 2605
mp 2581 2582 2606
intro 2607
mp 2572 2578 2608
intro 2609
mp 2575 2576 2610
intro 2611
mp 2509 430 2612
intro 2613
mp 2511 2567 2614
intro 2615
dne 2616
mp 2509 430 2617
intro 2618
gen 2619
mp 214 2497 2620
intro 2621
dne 2622
intro 2623
mp 209 430 430
intro 2625
intro 2626
mp 217 430 2627
intro 2628
dne 2629
mp 209 2624 2630
mp 2491 430 2631
intro 2632
gen 2633
mp 220 430 2634
intro 2635
dne 2636
intro 2637
gen 2638
mp 2439 2480 2639
gen 2640
mp 223 2427 2641
intro 2642
gen 2276
mp 204 2643 2644
intro 2645
spec 175 1 430
mp 169 2647 2250
intro 2648
gen 2649
mp 199 2646 2650
intro 2651
= 146 17
imp 2653 80
all 2654
imp 2655 80
spec 158 5 430
= 321 17
imp 2658 80
all 2659
imp 2660 80
imp 94 642
imp 2661 2662
= 299 17
imp 2664 80
all 2665
imp 2666 80
imp 94 1528
imp 2667 2668
all 2669
spec 111 6 430
spec 2670 1 2671
spec 2663 5 2672
imp 344 642
imp 107 2674
spec 187 5 430
spec 2675 1 2676
mp 94 2677 430
mp 164 2678 430
mp 163 2673 2679
mp 181 2680 430
mp 2656 2657 2681
intro 2682
dne 2683
intro 2684
intro 2685
gen 2686
gen 2687
mp 192 2652 2688
intro 2689
mp 169 2647 430
spec 398 1 430
+ 298 5
= 2693 1
= 1 119
refl 121
law 2696
subst 2695 121 17 430 2697
subst 243 17 121 2698 2281
= 2693 114
+ 51 839
+ 98 170
+ 113 6
= 1 2703
= 2703 1
+ 98 193
+ 113 833
= 2707 1
+ 51 99
+ 51 799
= 2710 193
= 114 1707
spec 15 98 430
spec 2712 1 2713
refl 2709
law 2715
subst 2711 99 839 2714 2716
+ 113 193
+ 51 114
= 2718 2719
+ 300 8
+ 5 482
= 2721 2722
all 2723
spec 34 98 430
spec 2724 51 2725
spec 2720 1 2726
subst 2708 2709 2701 2717 2727
= 2703 114
= 6 1
+ 1 51
spec 15 1 430
spec 14 51 2732
= 1 874
= 874 1
+ 1 0
s 2736
= 882 170
add0 1
law 2739
refl 2737
law 2741
subst 2738 2736 1 2740 2742
addS 1 0
law 2744
subst 2735 2737 170 2743 2745
refl 2731
law 2747
subst 2734 2731 170 2746 2748
subst 2730 2731 193 2733 2749
refl 2702
law 2751
subst 2729 170 193 2750 2752
subst 2705 2706 2701 2728 2753
subst 2704 2702 2701 2754 2752
+ 51 98
+ 2756 1
+ 51 113
+ 2758 5
= 2759 1
+ 2758 1
= 2761 2719
+ 833 1
+ 51 8
= 2763 2764
all 2765
spec 23 51 430
spec 2766 98 2767
spec 2762 1 2768
subst 2760 2709 2701 2717 2769
= 2693 13
+ 98 51
spec 2712 51 2713
+ 113 51
= 1 2774
= 2774 1
+ 98 0
s 2777
+ 113 0
s 2779
= 2780 170
add0 98
law 2782
refl 2778
law 2784
subst 2781 2777 98 2783 2785
addS 98 0
law 2787
subst 2776 2778 205 2786 2788
refl 2772
law 2790
subst 2775 2772 205 2789 2791
subst 709 2772 2756 2773 2792
refl 321
law 2794
subst 2771 205 2756 2793 2795
subst 2694 2757 2701 2770 2796
subst 2694 2701 2702 2755 2797
subst 2700 170 5 2324 2798
subst 2694 121 17 2699 2799
mp 2658 2692 2800
intro 2801
mp 400 430 2802
intro 2803
gen 2804
mp 173 2691 2805
intro 2806
dne 2807
mp 2661 430 2808
intro 2809
= 98 99
= 1 2777
add0 17
law 2813
refl 883
law 2815
subst 2812 883 17 2814 2816
subst 2811 0 1 2248 2817
subst 1296 25 5 430 2818
mp 37 430 2819
intro 2820
dne 2821
mp 2661 430 2822
intro 2823
mp 169 2810 2824
intro 2825
dne 2826
mp 2661 430 2827
intro 2828
gen 2829
mp 93 430 2830
intro 2831
dne 2832
intro 2833
intro 2834
gen 2835
gen 2836
mp 188 2690 2837
intro 2838
imp 163 80
= 8 145
imp 2841 80
all 2842
imp 2843 80
imp 2840 2844
all 2845
imp 183 2846
all 2847
imp 88 80
= 8 0
imp 2850 80
all 2851
imp 2852 80
imp 2849 2853
all 2854
ind 183
mp 88 430 2186
intro 2857
dne 2858
intro 2859
gen 2860
mp 2855 2856 2861
= 25 205
imp 2863 80
all 2864
imp 2865 80
= 8 298
imp 2867 80
all 2868
imp 2869 80
spec 152 1 430
spec 151 17 2871
= 114 5
imp 2873 80
all 2874
imp 2875 80
imp 2876 80
imp 2877 1602
spec 2878 1 430
imp 2876 1556
spec 152 17 430
spec 2880 1 2881
mp 107 2882 430
subst 1528 170 5 2324 2883
mp 2661 430 2884
intro 2885
mp 2147 2879 2886
mp 2151 2872 2887
subst 2870 170 5 2324 2888
mp 2866 430 2889
intro 2890
gen 2891
mp 173 2691 2892
intro 2893
dne 2894
mp 2844 430 2895
intro 2896
= 8 205
imp 2898 80
all 2899
imp 2900 80
spec 88 6 430
subst 2901 0 1 2248 2902
mp 2844 430 2903
intro 2904
mp 169 2897 2905
intro 2906
dne 2907
intro 2908
gen 2909
intro 2910
gen 2911
mp 2848 2862 2912
mp 184 2839 2913
intro 2914
= 170 0
imp 2916 80
= 6 170
imp 2918 80
all 2919
imp 2920 80
imp 2917 2921
imp 175 2922
all 2923
= 0 0
imp 2925 80
= 0 170
imp 2927 80
all 2928
imp 2929 80
imp 2926 2930
ind 175
mp 2925 430 1224
intro 2933
dne 2934
intro 2935
mp 2931 2932 2936
= 170 170
spec 2919 1 430
refl 170
law 2940
mp 2938 2939 2941
intro 2942
intro 2943
intro 2944
gen 2945
mp 2924 2937 2946
mp 176 2915 2947
intro 2948
mp 163 2673 430
spec 96 1 430
spec 95 5 2951
subst 268 5 1 430 2241
mp 2143 2952 2953
mp 181 2950 2954
mp 2656 2657 2955
intro 2956
intro 2957
gen 2958
gen 2959
mp 167 2949 2960
intro 2961
nz 1
law 2963
+ 5 170
= 2965 881
+ 1 6
= 2967 2736
= 6 0
imp 2968 2969
+ 1 145
= 2971 13
= 145 5
imp 2972 2973
all 2974
spec 46 170 430
spec 2975 0 2976
spec 2970 5 2977
+ 17 6
= 2979 1
+ 145 5
= 2981 1
= 1 883
refl 881
law 2984
subst 2983 881 5 887 2985
subst 2982 5 881 2986 430
+ 51 13
= 1 2981
+ 835 5
= 2990 1
+ 51 18
= 2992 193
spec 875 1 876
refl 2764
law 2995
subst 2993 8 13 2994 2996
+ 835 1
+ 51 25
= 2998 2999
spec 2766 5 2767
spec 3000 1 3001
subst 2991 2764 2988 2997 3002
= 2981 13
refl 7
law 3005
subst 3004 6 833 897 3006
subst 2982 2763 2988 3003 3007
subst 2989 7 2988 3008 3006
+ 5 193
+ 17 833
= 3011 1
+ 17 193
= 3013 2999
+ 98 8
+ 5 99
= 3015 3016
all 3017
spec 34 5 430
spec 3018 51 3019
spec 3014 1 3020
subst 3012 2764 2988 2997 3021
= 2979 25
refl 2965
law 3024
subst 3023 170 193 2750 3025
subst 2980 3010 2988 3022 3026
subst 2980 2988 7 3009 3027
subst 2980 7 881 2987 3028
mp 2966 2978 3029
mp 2916 2964 3030
mp 80 430 3031
intro 3032
gen 3033
mp 156 430 3034
intro 3035
dne 3036
intro 3037
gen 3038
mp 159 2962 3039
intro 3040
spec 1591 1 430
= 982 170
= 1 121
refl 25
law 3045
subst 3044 25 5 430 3046
subst 268 5 25 3047 2241
= 982 1
+ 51 42
s 25
= 1 983
= 983 1
+ 42 51
+ 5 98
+ 3055 51
= 3056 1
+ 1 835
= 3010 2764
spec 34 1 430
spec 33 51 3060
spec 3059 17 3061
+ 1 878
+ 5 2772
= 3064 8
spec 840 51 841
refl 3063
law 3067
subst 3065 878 835 3066 3068
+ 3055 1
= 3070 3016
spec 23 1 430
spec 22 17 3072
spec 3071 51 3073
subst 3057 3063 3058 3069 3074
subst 3057 3058 3050 3062 3075
s 42
= 1 3056
+ 42 0
s 3079
+ 3055 0
s 3081
= 3082 170
add0 42
law 3084
refl 3080
law 3086
subst 3083 3079 42 3085 3087
addS 42 0
law 3089
subst 3057 3080 3077 3088 3090
refl 3054
law 3092
subst 3078 3054 3077 3091 3093
= 983 170
spec 840 1 841
refl 3051
law 3097
subst 3095 25 42 3096 3098
subst 3053 3077 3054 3094 3099
subst 3053 3054 3050 3076 3100
subst 3052 3051 3050 3101 3098
+ 2756 5
= 3103 1
+ 51 121
= 3105 193
refl 2999
law 3107
subst 3106 25 42 3096 3108
= 2757 2709
spec 2766 17 2767
spec 3110 1 3111
subst 3104 2999 3050 3109 3112
= 982 13
= 205 1
= 1 2772
= 2772 1
= 2778 170
refl 884
law 3119
subst 3118 883 17 2814 3120
addS 17 0
law 3122
subst 3117 884 145 3121 3123
refl 878
law 3125
subst 3116 878 145 3124 3126
subst 3115 878 835 3066 3127
refl 146
law 3129
subst 3114 145 835 3128 3130
subst 3049 2998 3050 3113 3131
subst 3049 3050 3051 3102 3132
subst 3043 25 5 3048 3133
mp 147 3042 3134
intro 3135
mp 1593 430 3136
intro 3137
gen 3138
mp 93 430 3139
intro 3140
dne 3141
intro 3142
gen 3143
gen 3144
mp 153 3041 3145
intro 3146
= 453 132
imp 3148 80
all 3149
imp 3150 80
* 497 113
+ 3152 1
= 3153 452
imp 3154 80
all 3155
imp 3156 80
* 5 98
+ 3158 863
+ 452 3159
= 3160 132
spec 3155 3159 430
* 17 113
+ 3163 61
+ 3152 3164
= 3165 721
+ 497 17
= 1 3167
refl 809
law 3169
subst 3168 809 113 430 3170
subst 1126 113 809 3171 1721
* 3167 5
+ 3163 3173
+ 3152 3174
* 3167 1
= 3175 3176
= 1 799
refl 99
law 3179
subst 3178 99 17 430 3180
subst 243 17 99 3181 2281
= 3175 1
* 98 300
+ 3158 3184
+ 1774 3185
+ 61 3186
* 809 99
* 3167 799
= 1 3189
= 3189 1
+ 5 300
* 3192 839
+ 17 497
+ 5 113
* 3194 3195
= 3196 1
+ 61 3158
+ 1774 3184
+ 3198 3199
+ 717 3163
* 5 497
* 113 497
+ 3202 3203
+ 3201 3204
= 3205 1
+ 3158 3199
+ 61 3207
+ 3163 3204
+ 717 3209
= 3210 729
+ 3202 1
+ 3163 3212
+ 3163 1
+ 3202 3214
= 3213 3215
+ 3184 8
+ 3184 1
+ 5 3218
= 3217 3219
all 3220
spec 34 3158 430
spec 3221 1774 3222
spec 3216 3184 3223
refl 3208
law 3225
subst 3211 3207 3186 3224 3226
+ 3201 1
+ 717 3214
= 3228 3229
+ 730 5
+ 3231 1
+ 730 8
= 3232 3233
all 3234
spec 23 61 430
spec 3235 3158 3236
spec 3230 3199 3237
subst 3206 3208 3187 3227 3238
* 5 839
* 300 839
+ 3240 3241
* 17 3195
* 497 3195
+ 3243 3244
= 3245 1
+ 3198 3241
+ 3201 3244
= 3248 3228
= 3244 1
+ 1128 452
+ 1342 3152
= 3252 1
+ 1774 452
+ 3202 3152
= 3255 3212
* 497 1
* 1 497
= 3257 3258
spec 63 300 430
spec 3259 98 3260
refl 3254
law 3262
subst 3256 452 3184 3261 3263
+ 1 3152
= 3252 3265
spec 3259 1 3260
refl 3251
law 3268
subst 3266 1128 1774 3267 3269
subst 3253 3254 3199 3264 3270
* 497 8
+ 1342 3257
= 3272 3273
* 1025 8
* 1025 1
+ 1370 3276
= 3275 3277
all 3278
spec 71 300 430
spec 3279 1 3280
spec 3274 98 3281
subst 3250 3251 3199 3271 3282
refl 3247
law 3284
subst 3249 3241 3199 3283 3285
+ 1 3244
= 3245 3287
= 3243 1
+ 56 3158
+ 66 3163
+ 1 3163
= 3291 3292
= 67 1248
spec 63 5 430
spec 3294 1 3295
refl 3290
law 3297
subst 3293 56 61 3296 3298
* 98 8
+ 134 249
= 3300 3301
all 3302
spec 71 5 430
spec 3303 1 3304
spec 69 98 3305
subst 3289 3290 3198 3299 3306
refl 3242
law 3308
subst 3288 3240 3198 3307 3309
subst 3246 3247 3200 3286 3310
* 3194 1
+ 67 3257
= 3312 3313
* 121 1
+ 249 56
= 3315 3316
all 3317
spec 77 5 430
spec 3318 300 3319
spec 3314 839 3320
subst 3197 3242 3200 3311 3321
subst 3197 3200 3187 3239 3322
* 3192 99
* 3194 799
= 3325 3312
refl 3324
law 3327
subst 3326 99 839 2714 3328
* 1 799
= 3189 3330
+ 1 497
= 498 3332
spec 15 300 430
spec 3333 5 3334
refl 3188
law 3336
subst 3331 809 3192 3335 3337
subst 3191 3324 3193 3329 3338
subst 3191 3193 3187 3323 3339
subst 3190 3188 3187 3340 3337
+ 1774 3158
+ 61 3342
+ 3184 3343
+ 3202 3163
+ 717 3345
+ 3203 3346
= 3347 1
+ 3184 3342
+ 61 3349
+ 3203 3345
+ 717 3351
= 3352 729
= 3351 1
+ 3184 3158
+ 1774 3355
+ 3203 3163
+ 3202 3357
= 3358 3212
+ 3203 1
+ 1 3203
= 3360 3361
spec 15 3184 430
spec 3362 3158 3363
refl 3356
law 3365
subst 3359 3355 3185 3364 3366
+ 3203 3212
+ 3202 3360
= 3368 3369
* 300 1025
+ 3371 8
+ 3371 1
+ 5 3373
= 3372 3374
all 3375
spec 34 3184 430
spec 3376 1774 3377
spec 3370 3158 3378
subst 3354 3356 3186 3367 3379
refl 3350
law 3381
subst 3353 3349 3186 3380 3382
+ 3203 729
+ 717 3360
= 3384 3385
spec 3376 61 3377
spec 3386 3342 3387
subst 3348 3350 3187 3383 3388
* 809 1
+ 3158 3390
+ 3184 3391
+ 3203 3174
= 3393 3360
= 3174 1
+ 61 1774
+ 3158 3396
+ 717 3202
+ 3163 3398
= 3399 1
+ 3158 1774
+ 61 3401
+ 3163 3202
+ 717 3403
= 3404 729
= 3214 3292
spec 15 3158 430
spec 3406 1774 3407
refl 3402
law 3409
subst 3405 3401 3342 3408 3410
+ 3163 729
= 3412 3229
spec 3221 61 3222
spec 3413 1774 3414
subst 3400 3402 3343 3411 3415
= 3174 3214
= 3173 1
* 3192 1
* 3194 5
= 3420 1
+ 56 1128
+ 66 1342
= 3423 1
+ 61 1128
+ 717 1342
= 3426 729
refl 3425
law 3428
subst 3427 1128 1774 3267 3429
+ 1 1342
= 3423 3431
refl 3422
law 3433
subst 3432 56 61 3296 3434
subst 3424 3425 3396 3430 3435
spec 3314 1 3320
subst 3421 3422 3396 3436 3437
= 3173 61
refl 3390
law 3440
subst 3439 809 3192 3335 3441
subst 3418 3419 3396 3438 3442
refl 3391
law 3444
subst 3417 3390 3396 3443 3445
subst 3395 3397 3343 3416 3446
refl 3392
law 3448
subst 3394 3391 3343 3447 3449
+ 1 3174
= 3175 3451
+ 452 3391
refl 3453
law 3454
subst 3452 452 3184 3261 3455
subst 3183 3392 3344 3450 3456
subst 3183 3344 3187 3389 3457
subst 3183 3187 3188 3341 3458
subst 3177 99 17 3182 3459
subst 3166 809 113 3172 3460
mp 3161 3162 3461
intro 3462
mp 3157 430 3463
intro 3464
gen 3465
mp 102 430 3466
intro 3467
dne 3468
mp 3151 430 3469
intro 3470
gen 3471
mp 117 430 3472
intro 3473
dne 3474
intro 3475
intro 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 144 3147 3481
intro 3482
+ 949 1
= 3484 119
imp 3485 80
all 3486
imp 3487 80
+ 968 1
= 3489 949
imp 3490 80
all 3491
imp 3492 80
+ 949 8
= 3494 119
spec 3491 8 430
+ 968 18
= 3497 839
+ 3167 1
= 3497 3499
= 3497 1
+ 98 300
+ 5 3502
+ 1 3503
+ 809 99
+ 3167 799
= 1 3506
= 3506 1
+ 3192 839
+ 3194 3195
= 3510 1
+ 1 3502
+ 5 3512
spec 3018 1 3019
spec 32 3502 3514
+ 300 839
+ 5 3516
+ 497 3195
+ 17 3518
= 3519 25
= 3518 1
+ 1 949
+ 5 968
= 3523 8
spec 3333 98 3334
refl 3522
law 3526
subst 3524 949 3502 3525 3527
+ 497 8
+ 5 498
= 3529 3530
+ 1025 8
+ 1025 1
+ 5 3533
= 3532 3534
all 3535
spec 34 300 430
spec 3536 1 3537
spec 3531 98 3538
subst 3521 3522 3512 3528 3539
refl 3517
law 3541
subst 3520 3516 3512 3540 3542
+ 3194 1
+ 17 498
= 3544 3545
+ 121 1
= 3547 3015
all 3548
spec 23 5 430
spec 3549 300 3550
spec 3546 839 3551
subst 3511 3517 3513 3543 3552
subst 3511 3513 3504 3515 3553
+ 3192 99
+ 3194 799
= 3556 3544
refl 3555
law 3558
subst 3557 99 839 2714 3559
+ 1 799
= 3506 3561
refl 3505
law 3563
subst 3562 809 3192 3335 3564
subst 3508 3555 3509 3560 3565
subst 3508 3509 3504 3554 3566
subst 3507 3505 3504 3567 3564
+ 3502 13
+ 113 497
+ 5 17
+ 3570 3571
= 3572 1
+ 1 3192
+ 98 3574
+ 5 3194
+ 113 3576
= 3577 1
+ 98 3192
+ 1 3579
+ 113 3194
+ 5 3581
= 3582 8
+ 113 25
+ 17 114
= 3584 3585
spec 2724 5 2725
spec 3586 300 3587
refl 3580
law 3589
subst 3583 3579 3503 3588 3590
+ 113 8
+ 5 114
= 3592 3593
spec 2724 1 2725
spec 3594 3192 3595
subst 3578 3580 3504 3591 3596
+ 300 13
+ 98 3598
+ 497 3571
+ 113 3600
= 3601 114
= 3600 1
+ 1 809
+ 5 3167
= 3605 8
refl 3604
law 3607
subst 3606 809 3192 3335 3608
spec 3531 5 3538
subst 3603 3604 3574 3609 3610
refl 3599
law 3612
subst 3602 3598 3574 3611 3613
+ 3570 1
+ 113 498
= 3615 3616
+ 809 1
= 3618 2721
all 3619
spec 23 98 430
spec 3620 300 3621
spec 3617 13 3622
subst 3573 3599 3575 3614 3623
subst 3573 3575 3504 3597 3624
+ 3502 8
+ 3570 18
= 3627 3615
refl 3626
law 3629
subst 3628 8 13 2994 3630
+ 1 18
= 3497 3632
refl 3494
law 3634
subst 3633 949 3502 3525 3635
subst 3501 3626 3569 3631 3636
subst 3501 3569 3504 3625 3637
subst 3501 3504 3505 3568 3638
subst 3500 99 17 3182 3639
subst 3498 809 113 3172 3640
mp 3495 3496 3641
intro 3642
mp 3493 430 3643
intro 3644
gen 3645
mp 102 430 3646
intro 3647
dne 3648
mp 3488 430 3649
intro 3650
gen 3651
mp 117 430 3652
intro 3653
dne 3654
intro 3655
intro 3656
gen 3657
gen 3658
gen 3659
gen 3660
mp 131 3483 3661
intro 3662
= 114 17
imp 3664 80
all 3665
imp 3666 80
= 3592 17
spec 1574 8 430
+ 300 18
= 3670 1
= 3670 13
+ 300 17
= 1 3673
refl 799
law 3675
subst 3674 799 98 430 3676
refl 98
law 3678
subst 1059 98 799 3677 3679
+ 1 3195
+ 799 1
+ 3673 5
= 1 3683
= 3683 1
+ 3195 1
+ 17 300
+ 3687 5
= 3688 1
+ 5 1707
spec 32 113 3514
+ 17 809
= 3692 25
= 482 1710
spec 15 113 430
spec 3694 1 3695
refl 3593
law 3697
subst 3693 114 1707 3696 3698
+ 3687 1
+ 17 482
= 3700 3701
spec 3549 113 3550
spec 3702 1 3703
subst 3689 3593 3690 3699 3704
subst 3689 3690 3681 3691 3705
= 3683 13
spec 3694 5 3695
refl 3682
law 3709
subst 3707 799 3195 3708 3710
subst 3685 3686 3681 3706 3711
subst 3684 3682 3681 3712 3710
+ 113 13
+ 300 3571
= 3715 1
+ 5 3673
= 3717 8
refl 3561
law 3719
subst 3718 799 3195 3708 3720
all 3531
spec 34 113 430
spec 3722 1 3723
spec 2723 5 3724
subst 3716 3561 3681 3721 3725
= 3670 482
refl 3592
law 3728
subst 3727 8 13 2994 3729
subst 3671 3714 3681 3726 3730
subst 3671 3681 3682 3713 3731
subst 3672 799 98 3680 3732
subst 3671 99 17 3182 3733
mp 3668 3669 3734
intro 3735
mp 1576 430 3736
intro 3737
gen 3738
mp 102 430 3739
intro 3740
dne 3741
mp 3667 430 3742
intro 3743
gen 3744
mp 102 430 3745
intro 3746
dne 3747
intro 3748
intro 3749
gen 3750
gen 3751
gen 3752
mp 112 3663 3753
intro 3754
= 881 1
spec 92 0 430
= 883 1
subst 3758 5 1 430 887
mp 3756 3757 3759
intro 3760
intro 3761
gen 3762
gen 3763
mp 97 3755 3764
intro 3765
spec 86 1 430
mp 3 3767 1244
intro 3768
gen 3769
mp 89 3766 3770
intro 3771
= 2736 1
spec 81 0 430
mp 3773 3774 2740
intro 3775
gen 3776
mp 84 3772 3777
intro 3778
* 806 5
= 3780 1
* 1 18
* 5 806
= 3783 1
+ 1248 61
+ 3158 717
= 3786 1
+ 67 61
+ 134 717
= 3789 423
spec 63 1 430
spec 62 5 3791
refl 3788
law 3793
subst 3790 61 56 3792 3794
= 3786 718
spec 62 17 3791
refl 3785
law 3798
subst 3796 1248 67 3797 3799
subst 3787 3788 74 3795 3800
* 5 99
+ 3158 56
= 3802 3803
spec 71 1 430
spec 70 17 3805
spec 3804 5 3806
subst 3784 3785 74 3801 3807
* 806 1
* 1 806
= 3809 3810
spec 63 18 430
spec 3811 1 3812
subst 3781 3782 74 3808 3813
gen 3814
gen 3815
gen 3816
mp 78 3779 3817
intro 3818
* 17 2965
* 17 170
+ 66 3821
= 3820 3822
imp 69 3823
all 3824
* 5 2736
* 5 0
+ 56 3827
= 3826 3828
ind 69
* 17 881
= 3831 1
= 66 1
+ 56 0
+ 66 0
= 3835 228
* 17 0
= 1 3837
mul0 5
law 3839
refl 3827
law 3841
subst 3838 3827 0 3840 3842
refl 3834
law 3844
subst 3836 0 3827 3843 3845
= 1 3835
add0 56
law 3848
subst 3847 3834 56 3849 3845
subst 3833 3834 3828 3846 3850
= 3831 67
refl 3826
law 3853
subst 3852 2736 1 2740 3854
subst 3832 56 3828 3851 3855
mp 3829 3830 3856
* 98 2979
= 3858 1
* 17 9
s 18
* 98 3861
= 3862 1
+ 65 17
* 98 18
+ 3865 98
= 3866 1
+ 68 17
+ 360 134
+ 3869 98
= 3870 1
+ 67 17
+ 66 3872
+ 134 98
+ 360 3874
= 3875 361
* 98 6
= 1 3877
mulS 17 1
law 3879
refl 3821
law 3881
subst 3878 3821 3872 3880 3882
refl 3873
law 3884
subst 3876 3872 3821 3883 3885
+ 3869 1
+ 360 423
= 3887 3888
+ 1304 1
+ 326 8
= 3890 3891
all 3892
spec 23 66 430
spec 3893 67 3894
spec 3889 17 3895
subst 3871 3873 3822 3886 3896
= 3866 839
refl 3864
law 3899
subst 3898 65 68 430 3900
subst 3867 3868 3822 3897 3901
mulS 17 8
law 3903
subst 3863 3864 3822 3902 3904
= 3858 249
addS 5 1
law 3907
refl 3820
law 3909
subst 3906 2965 9 3908 3910
subst 3859 3860 3822 3905 3911
intro 3912
gen 3913
mp 3825 3857 3914
gen 3915
gen 3916
mp 72 3819 3917
intro 3918
* 5 170
* 170 5
= 3920 3921
imp 62 3922
all 3923
* 1 0
= 3925 48
ind 62
= 3827 1
= 1 1246
spec 49 1 430
refl 48
law 3931
subst 3929 48 0 3930 3932
mul0 1
law 3934
subst 3928 0 48 3933 3935
mp 3926 3927 3936
= 413 1
+ 56 5
+ 66 17
= 3940 1
+ 61 5
* 6 17
= 1 3943
spec 59 1 430
spec 58 5 3945
refl 3921
law 3947
subst 3944 3921 3942 3946 3948
= 3940 42
refl 3939
law 3951
subst 3950 56 61 430 3952
subst 3941 3942 3921 3949 3953
mulS 5 1
law 3955
subst 3938 3939 3921 3954 3956
intro 3957
gen 3958
mp 3924 3937 3959
gen 3960
mp 64 3919 3961
intro 3962
* 6 170
+ 3920 170
= 3964 3965
imp 58 3966
all 3967
+ 3925 0
= 2462 3969
ind 58
= 2466 1
+ 3827 0
= 1 3973
add0 3925
law 3975
refl 3969
law 3977
subst 3974 3969 3925 3976 3978
= 1 3827
refl 3925
law 3981
subst 3980 3925 0 3935 3982
subst 1215 3925 3969 3979 3983
subst 3972 0 3969 3984 2470
mp 3970 3971 3985
* 145 6
= 3987 1
+ 1610 145
= 3989 1
+ 57 6
+ 66 5
+ 3992 145
= 3993 1
+ 57 5
s 3995
+ 3992 17
s 3997
= 3998 1
+ 3939 1
s 4000
+ 3940 5
s 4002
= 4003 1
+ 3939 170
+ 3940 6
= 4006 2967
= 1 413
refl 3920
law 4009
subst 4008 3920 3939 3956 4010
refl 4005
law 4012
subst 4007 3939 3920 4011 4013
= 1 4006
addS 3939 1
law 4016
subst 4015 4005 4001 4017 4013
subst 4004 4005 3965 4014 4018
= 3998 170
+ 3992 1
+ 228 5
= 4021 4022
+ 715 1
+ 361 5
= 4024 4025
all 4026
spec 29 56 430
spec 4027 1 4028
spec 4023 5 4029
refl 3996
law 4031
subst 4020 3995 4000 4030 4032
subst 3999 4001 3965 4019 4033
addS 57 5
law 4035
subst 3994 3996 3965 4034 4036
= 3989 2971
subst 4038 55 57 430 2598
subst 3990 3991 3965 4037 4039
mulS 6 1
law 4041
subst 3988 2596 3965 4040 4042
intro 4043
gen 4044
mp 3968 3986 4045
gen 4046
mp 60 3963 4047
intro 4048
* 5 51
= 4050 1
+ 3925 1
+ 3827 5
= 4053 1
= 4053 13
refl 4052
law 4056
subst 4055 3925 0 3935 4057
subst 4054 2 1 1244 4058
mulS 1 0
law 4060
subst 4051 4052 1 4059 4061
gen 4062
mp 54 4049 4063
intro 4064
* 0 170
= 4066 0
imp 49 4067
all 4068
* 0 0
= 4070 0
ind 49
mul0 0
law 4073
mp 4071 4072 4074
* 0 6
= 4076 1
+ 48 0
+ 1246 0
= 4079 1
add0 48
law 4081
subst 4080 48 0 430 4082
mulS 0 1
law 4084
subst 4077 4078 0 4083 4085
intro 4086
gen 4087
mp 4069 4075 4088
mp 50 4065 4089
intro 4090
= 99 25
= 98 17
imp 4092 4093
= 114 8
imp 4095 1323
all 4096
spec 40 17 430
spec 4097 5 4098
spec 4094 1 4099
= 121 1
= 3055 1
spec 14 5 2732
subst 4102 13 8 4103 430
subst 4101 42 8 4104 3096
mp 36 4100 4105
intro 4106
gen 4107
gen 4108
gen 4109
mp 47 4091 4110
intro 4111
+ 17 170
= 4113 2965
imp 4114 37
imp 38 4115
all 4116
= 881 2736
imp 4118 90
ind 38
subst 3758 2736 1 2740 430
subst 343 881 1 4121 2986
intro 4122
mp 4119 4120 4123
= 3051 9
inj 25 8
law 4126
+ 98 6
= 4128 1
subst 4129 2965 9 3908 430
= 1 4128
addS 17 1
law 4132
refl 4113
law 4134
subst 4131 4113 3051 4133 4135
subst 3053 4113 9 4130 4136
mp 4125 4127 4137
mp 36 430 4138
intro 4139
intro 4140
gen 4141
mp 4117 4124 4142
gen 4143
gen 4144
mp 41 4112 4145
intro 4146
+ 98 18
= 4148 1
+ 806 5
= 4150 1
+ 3571 1
+ 17 98
+ 4153 1
+ 17 99
= 4154 4155
spec 3549 17 3550
spec 4156 1 4157
= 4150 13
spec 840 5 841
refl 19
law 4161
subst 4159 18 3571 4160 4162
subst 4151 4152 31 4158 4163
= 1 4150
+ 806 1
+ 98 25
= 4166 4167
= 3682 3592
all 4169
spec 23 17 430
spec 4170 5 4171
spec 4168 1 4172
subst 4165 19 20 4173 4162
subst 4149 19 31 4164 4174
gen 4175
gen 4176
gen 4177
mp 35 4147 4178
intro 4179
+ 17 13
+ 121 17
= 1 4182
spec 4170 1 4171
spec 3548 5 4184
refl 26
law 4186
subst 4183 26 4181 4185 4187
= 4148 99
refl 20
law 4190
subst 4189 8 13 2994 4191
subst 4149 4181 26 4188 4192
subst 4151 20 26 4193 4173
gen 4194
gen 4195
gen 4196
mp 30 4180 4197
intro 4198
+ 18 170
+ 17 2965
= 4200 4201
imp 21 4202
all 4203
+ 8 0
+ 5 2736
= 4205 4206
ind 21
+ 18 0
= 4209 1
= 18 25
= 1 881
refl 2736
law 4213
subst 4212 2736 1 2740 4214
refl 8
law 4216
subst 4211 1 2736 4215 4217
add0 8
law 4219
subst 4210 8 4206 4218 4220
mp 4207 4208 4221
+ 806 6
= 4223 1
s 19
s 4150
= 4226 1
s 20
s 4148
= 4229 1
+ 17 9
+ 98 3861
= 4232 99
= 1 2979
subst 4234 2965 9 3908 3025
refl 4231
law 4236
subst 4233 9 2965 4235 4237
= 1 4232
addS 17 8
law 4240
subst 4239 4231 4228 4241 4237
subst 4230 4231 4201 4238 4242
= 4226 170
refl 4225
law 4245
subst 4244 19 20 430 4246
subst 4227 4228 4201 4243 4247
addS 18 1
law 4249
subst 4224 4225 4201 4248 4250
intro 4251
gen 4252
mp 4204 4222 4253
gen 4254
gen 4255
mp 24 4199 4256
intro 4257
+ 170 5
= 2965 4259
imp 14 4260
all 4261
= 2736 2
ind 14
+ 0 5
= 1 4265
refl 2
law 4267
subst 4266 2 1 1244 4268
subst 3756 1 2 4269 2740
mp 4263 4264 4270
= 3861 1
s 13
+ 6 17
= 1 4274
spec 11 1 430
spec 10 5 4276
refl 4259
law 4278
subst 4275 4259 4273 4277 4279
= 3861 170
refl 9
law 4282
subst 4281 8 13 430 4283
subst 4272 4273 4259 4280 4284
subst 2980 9 4259 4285 3908
intro 4286
gen 4287
mp 4262 4271 4288
gen 4289
mp 16 4258 4290
intro 4291
+ 6 170
s 2965
= 4293 4294
imp 10 4295
all 4296
+ 170 0
= 4298 2737
ind 10
+ 6 0
= 4301 1
subst 2918 1 2736 4215 2941
add0 170
law 4304
subst 4302 170 2737 4303 4305
mp 4299 4300 4306
+ 145 6
= 4308 1
s 7
s 2981
= 4311 1
s 9
s 3861
= 4314 170
refl 4313
law 4316
subst 4315 9 2965 4235 4317
= 4311 170
refl 4310
law 4320
subst 4319 7 9 430 4321
subst 4312 4313 4294 4318 4322
addS 6 1
law 4324
subst 4309 4310 4294 4323 4325
intro 4326
gen 4327
mp 4297 4307 4328
gen 4329
mp 12 4292 4330
intro 4331
+ 0 170
= 4333 170
imp 3 4334
all 4335
+ 0 0
= 4337 0
ind 3
add0 0
law 4340
mp 4338 4339 4341
+ 0 6
= 4343 1
s 2
s 4265
= 4346 170
refl 4345
law 4348
subst 4347 2 1 430 4349
addS 0 1
law 4351
subst 4344 4345 170 4350 4352
intro 4353
gen 4354
mp 4336 4342 4355
mp 4 4332 4356"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → (((∃ n4 : Nat, ((n3 + n4) = n2)) → (∃ n4 : Nat, (((n1 * n3) + n4) = n0))) ∧ ((∃ n4 : Nat, (((n1 * n3) + n4) = n0)) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) :=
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
