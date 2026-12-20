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
* 0 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
s 4
+ 17 2
s 10
* 19 19
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 16 25
imp 26 6
+ 0 2
= 28 10
imp 29 6
all 30
imp 31 6
imp 27 32
imp 9 33
all 34
all 35
all 36"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 17
+ 136 1
= 137 6
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 7 5
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 1 0
imp 151 89
s 1
= 5 153
imp 154 89
all 155
imp 156 89
imp 152 157
all 158
imp 98 89
= 8 17
imp 161 89
all 162
imp 163 89
imp 160 164
all 165
all 166
imp 94 89
= 137 5
imp 169 89
all 170
imp 171 89
imp 168 172
imp 98 173
all 174
all 175
= 7 17
imp 177 89
all 178
imp 179 89
imp 160 180
all 181
all 182
imp 172 89
imp 184 164
all 185
all 186
imp 180 89
hyp
spec 186 1 189
spec 185 5 190
s 102
+ 192 1
= 193 102
imp 194 89
all 195
imp 196 89
spec 149 17 189
* 6 6
+ 199 1
= 200 102
imp 201 89
all 202
imp 203 89
= 193 199
imp 205 89
all 206
imp 207 89
s 117
+ 209 1
* 136 136
= 210 211
imp 212 89
all 213
imp 214 89
+ 211 1
= 216 5
imp 217 89
all 218
imp 219 89
= 210 5
imp 221 89
all 222
imp 223 89
imp 220 224
imp 215 225
v n5
s 227
+ 228 1
= 229 17
imp 230 89
all 231
imp 232 89
= 229 5
imp 234 89
all 235
imp 236 89
imp 98 237
imp 233 238
all 239
* 153 153
spec 115 136 189
spec 240 241 242
spec 226 17 243
* 5 5
+ 245 1
= 246 102
imp 247 89
all 248
imp 249 89
imp 208 89
imp 250 251
mp 208 189 189
intro 253
intro 254
mp 252 189 255
intro 256
dne 257
mp 208 244 258
* 17 17
+ 260 1
= 261 102
imp 262 89
all 263
imp 264 89
= 200 260
imp 266 89
all 267
imp 268 89
* 102 102
= 216 270
imp 271 89
all 272
imp 273 89
+ 270 1
= 275 5
imp 276 89
all 277
imp 278 89
imp 279 220
imp 274 280
* 192 192
+ 282 1
= 283 17
imp 284 89
all 285
imp 286 89
= 283 5
imp 288 89
all 289
imp 290 89
imp 98 291
imp 287 292
all 293
spec 115 241 189
spec 294 245 295
spec 281 17 296
= 137 102
imp 298 89
all 299
imp 300 89
= 216 125
imp 302 89
all 303
imp 304 89
imp 172 305
imp 301 306
= 193 117
imp 308 89
all 309
imp 310 89
* 192 17
+ 312 1
* 117 5
= 313 314
imp 315 89
all 316
imp 317 89
imp 98 318
imp 311 319
all 320
= 210 102
imp 322 89
all 323
imp 324 89
* 209 17
+ 326 1
= 327 125
imp 328 89
all 329
imp 330 89
imp 98 331
imp 325 332
all 333
all 334
spec 134 153 189
spec 335 5 336
spec 321 153 337
spec 307 5 338
mp 180 339 189
mp 180 340 189
mp 269 297 341
mp 265 342 189
mp 204 259 343
mp 197 198 344
intro 345
mp 188 191 346
intro 347
intro 348
gen 349
gen 350
gen 351
intro 352
imp 164 89
spec 182 1 189
spec 181 5 355
mp 354 356 189
mp 172 189 357
intro 358
dne 359
intro 360
gen 361
gen 362
mp 187 353 363
intro 364
= 1 5
imp 366 89
spec 175 1 189
spec 174 5 368
imp 111 89
= 8 102
imp 371 89
all 372
imp 373 89
imp 370 374
spec 166 5 189
spec 375 1 376
mp 160 377 189
mp 164 369 378
= 17 1
imp 380 111
spec 100 5 189
spec 381 1 382
refl 1
law 384
subst 366 1 5 189 385
mp 94 383 386
mp 98 189 387
intro 388
mp 367 379 389
intro 390
gen 391
gen 392
mp 183 365 393
intro 394
= 193 17
imp 396 89
all 397
imp 398 89
spec 158 1 189
mp 152 400 189
spec 323 1 189
+ 209 5
= 403 1
+ 102 5
= 1 102
+ 117 17
= 1 407
refl 405
law 409
subst 408 405 17 189 410
refl 17
law 412
subst 406 17 405 411 413
= 403 118
= 1 17
refl 5
law 417
subst 416 5 153 189 418
+ 1 102
+ 51 420
+ 102 153
+ 117 6
= 1 423
= 423 1
+ 51 1
+ 102 426
+ 51 5
+ 117 428
= 429 1
+ 51 103
+ 117 5
+ 51 432
= 433 426
+ 1 117
= 118 435
spec 15 102 189
spec 436 1 437
refl 431
law 439
subst 434 103 420 438 440
+ 117 426
+ 51 118
= 442 443
+ 227 8
+ 227 1
+ 5 446
= 445 447
all 448
spec 34 102 189
spec 449 51 450
spec 444 1 451
subst 430 431 421 441 452
= 423 118
= 6 1
+ 1 51
spec 15 1 189
spec 14 51 457
+ 5 51
= 1 459
= 459 1
+ 1 0
s 462
+ 5 0
s 464
= 465 153
add0 1
law 467
refl 463
law 469
subst 466 462 1 468 470
addS 1 0
law 472
subst 461 463 153 471 473
refl 456
law 475
subst 460 456 153 474 476
subst 455 456 426 458 477
refl 422
law 479
subst 454 153 426 478 480
subst 425 427 421 453 481
subst 424 422 421 482 480
+ 51 102
+ 484 1
+ 51 117
+ 486 5
= 487 1
+ 486 1
= 489 443
+ 428 1
+ 51 8
= 491 492
all 493
spec 23 51 189
spec 494 102 495
spec 490 1 496
subst 488 431 421 441 497
= 403 13
= 209 1
+ 102 51
spec 436 51 437
+ 117 51
= 1 503
= 503 1
+ 102 0
s 506
+ 117 0
s 508
= 509 153
add0 102
law 511
refl 507
law 513
subst 510 506 102 512 514
addS 102 0
law 516
subst 505 507 192 515 517
refl 501
law 519
subst 504 501 192 518 520
subst 500 501 484 502 521
refl 193
law 523
subst 499 192 484 522 524
subst 404 485 421 498 525
subst 404 421 422 483 526
subst 415 153 5 419 527
subst 404 405 17 414 528
mp 396 402 529
intro 530
mp 325 189 531
intro 532
gen 533
mp 156 401 534
intro 535
dne 536
mp 399 189 537
intro 538
= 102 1
= 102 103
subst 366 1 0 189 385
= 1 506
+ 17 0
add0 17
law 545
refl 544
law 547
subst 543 544 17 546 548
subst 541 0 1 542 549
subst 540 25 5 189 550
mp 37 189 551
intro 552
dne 553
mp 399 189 554
intro 555
mp 152 539 556
intro 557
dne 558
mp 399 189 559
intro 560
gen 561
mp 97 189 562
intro 563
dne 564
intro 565
intro 566
gen 567
gen 568
mp 176 395 569
intro 570
= 8 136
imp 572 89
all 573
imp 574 89
imp 184 575
all 576
imp 166 577
all 578
imp 92 89
= 8 0
imp 581 89
all 582
imp 583 89
imp 580 584
all 585
ind 166
spec 92 1 189
mp 92 189 588
intro 589
dne 590
intro 591
gen 592
mp 586 587 593
= 25 192
imp 595 89
all 596
imp 597 89
= 8 209
imp 599 89
all 600
imp 601 89
spec 143 1 189
spec 142 17 603
= 118 5
imp 605 89
all 606
imp 607 89
imp 608 89
= 8 117
imp 610 89
all 611
imp 612 89
imp 609 613
spec 614 1 189
= 210 6
imp 616 89
all 617
imp 618 89
imp 608 619
spec 143 17 189
spec 620 1 621
mp 111 622 189
subst 224 153 5 419 623
mp 399 189 624
intro 625
mp 370 615 626
mp 374 604 627
subst 602 153 5 419 628
mp 598 189 629
intro 630
gen 631
mp 156 401 632
intro 633
dne 634
mp 575 189 635
intro 636
= 8 192
imp 638 89
all 639
imp 640 89
spec 92 6 189
subst 641 0 1 542 642
mp 575 189 643
intro 644
mp 152 637 645
intro 646
dne 647
intro 648
gen 649
intro 650
gen 651
mp 579 594 652
mp 167 571 653
intro 654
= 153 0
imp 656 89
= 6 153
imp 658 89
all 659
imp 660 89
imp 657 661
imp 158 662
all 663
= 0 0
imp 665 89
= 0 153
imp 667 89
all 668
imp 669 89
imp 666 670
ind 158
refl 0
law 673
mp 665 189 674
intro 675
dne 676
intro 677
mp 671 672 678
= 153 153
spec 659 1 189
refl 153
law 682
mp 680 681 683
intro 684
intro 685
intro 686
gen 687
mp 664 679 688
mp 159 655 689
intro 690
nz 1
law 692
+ 5 153
= 694 464
+ 1 6
= 696 462
= 6 0
imp 697 698
+ 1 136
= 700 13
= 136 5
imp 701 702
all 703
spec 46 153 189
spec 704 0 705
spec 699 5 706
+ 17 6
= 708 1
+ 136 5
= 710 1
= 1 544
add0 5
law 713
refl 464
law 715
subst 712 464 5 714 716
subst 711 5 464 717 189
+ 51 13
= 1 710
+ 51 17
+ 721 5
= 722 1
+ 51 18
= 724 426
= 25 42
spec 15 5 189
spec 726 1 727
refl 492
law 729
subst 725 8 13 728 730
+ 721 1
+ 51 25
= 732 733
spec 494 5 495
spec 734 1 735
subst 723 492 719 731 736
= 710 13
= 136 1
spec 726 51 727
+ 17 51
= 1 741
= 741 1
s 544
= 744 153
refl 465
law 746
subst 745 464 5 714 747
addS 5 0
law 749
subst 743 465 6 748 750
refl 459
law 752
subst 742 459 6 751 753
subst 739 459 428 740 754
refl 7
law 756
subst 738 6 428 755 757
subst 711 491 719 737 758
subst 720 7 719 759 757
+ 5 426
+ 17 428
= 762 1
+ 17 426
= 764 733
+ 102 8
+ 5 103
= 766 767
all 768
spec 34 5 189
spec 769 51 770
spec 765 1 771
subst 763 492 719 731 772
= 708 25
refl 694
law 775
subst 774 153 426 478 776
subst 709 761 719 773 777
subst 709 719 7 760 778
subst 709 7 464 718 779
mp 695 707 780
mp 656 693 781
mp 89 189 782
intro 783
gen 784
mp 147 189 785
intro 786
dne 787
intro 788
gen 789
mp 150 691 790
intro 791
= 193 136
imp 793 89
all 794
imp 795 89
spec 794 1 189
+ 192 5
= 798 153
= 1 405
refl 25
law 801
subst 800 25 5 189 802
subst 416 5 25 803 418
= 798 1
+ 51 42
s 25
s 405
= 1 808
= 808 1
+ 42 51
+ 5 102
+ 812 51
= 813 1
+ 1 721
= 761 492
spec 34 1 189
spec 33 51 817
spec 816 17 818
+ 1 741
+ 5 501
= 821 8
= 103 420
spec 15 17 189
spec 823 51 824
refl 820
law 826
subst 822 741 721 825 827
+ 812 1
= 829 767
spec 23 1 189
spec 22 17 831
spec 830 51 832
subst 814 820 815 828 833
subst 814 815 806 819 834
s 42
= 1 813
+ 42 0
s 838
+ 812 0
s 840
= 841 153
add0 42
law 843
refl 839
law 845
subst 842 838 42 844 846
addS 42 0
law 848
subst 814 839 836 847 849
refl 811
law 851
subst 837 811 836 850 852
= 808 153
spec 823 1 824
refl 807
law 856
subst 854 25 42 855 857
subst 810 836 811 853 858
subst 810 811 806 835 859
subst 809 807 806 860 857
+ 484 5
= 862 1
+ 51 405
= 864 426
refl 733
law 866
subst 865 25 42 855 867
= 485 431
spec 494 17 495
spec 869 1 870
subst 863 733 806 868 871
= 798 13
= 192 1
= 1 501
= 501 1
= 507 153
refl 744
law 878
subst 877 544 17 546 879
addS 17 0
law 881
subst 876 744 136 880 882
refl 741
law 884
subst 875 741 136 883 885
subst 874 741 721 825 886
refl 137
law 888
subst 873 136 721 887 889
subst 805 732 806 872 890
subst 805 806 807 861 891
subst 799 25 5 804 892
mp 138 797 893
intro 894
mp 796 189 895
intro 896
gen 897
mp 97 189 898
intro 899
dne 900
intro 901
gen 902
gen 903
mp 144 792 904
intro 905
* 227 102
+ 907 1
= 908 123
imp 909 89
all 910
imp 911 89
v n6
* 913 117
+ 914 1
= 915 907
imp 916 89
all 917
imp 918 89
* 5 102
* 117 1
+ 920 921
+ 907 922
= 923 123
spec 917 922 189
* 17 117
+ 926 64
+ 914 927
* 1 102
= 928 929
+ 227 5
= 1 227
+ 913 17
= 1 933
refl 931
law 935
subst 934 931 117 189 936
refl 117
law 938
subst 932 117 931 937 939
* 933 5
+ 926 941
+ 914 942
* 933 1
= 943 944
= 1 432
refl 103
law 947
subst 946 103 17 189 948
subst 406 17 103 949 413
= 943 1
* 1 227
* 102 227
+ 920 953
+ 952 954
+ 64 955
* 931 103
* 933 432
= 1 958
= 958 1
+ 5 227
* 961 420
+ 17 913
+ 5 117
* 963 964
= 965 1
+ 64 920
+ 952 953
+ 967 968
* 5 17
+ 970 926
* 5 913
* 117 913
+ 972 973
+ 971 974
= 975 1
+ 920 968
+ 64 977
+ 926 974
+ 970 979
+ 970 1
= 980 981
+ 972 1
+ 926 983
+ 926 1
+ 972 985
= 984 986
+ 953 8
+ 953 1
+ 5 989
= 988 990
all 991
spec 34 920 189
spec 992 952 993
spec 987 953 994
refl 978
law 996
subst 982 977 955 995 997
+ 971 1
+ 970 985
= 999 1000
* 17 102
+ 1002 5
+ 1003 1
+ 1002 8
= 1004 1005
all 1006
spec 23 64 189
spec 1007 920 1008
spec 1001 968 1009
subst 976 978 956 998 1010
* 5 420
* 227 420
+ 1012 1013
* 17 964
* 913 964
+ 1015 1016
= 1017 1
+ 967 1013
+ 971 1016
= 1020 999
= 1016 1
* 227 1
+ 1023 907
* 913 5
+ 1025 914
= 1026 1
+ 952 907
+ 972 914
= 1029 983
* 913 1
* 1 913
= 1031 1032
spec 66 227 189
spec 1033 102 1034
refl 1028
law 1036
subst 1030 907 953 1035 1037
+ 1 914
= 1026 1039
spec 1033 1 1034
refl 1024
law 1042
subst 1040 1023 952 1041 1043
subst 1027 1028 968 1038 1044
* 913 8
+ 1025 1031
= 1046 1047
v n7
* 1049 8
* 1049 5
* 1049 1
+ 1051 1052
= 1050 1053
all 1054
spec 74 227 189
spec 1055 1 1056
spec 1048 102 1057
subst 1022 1024 968 1045 1058
refl 1019
law 1060
subst 1021 1013 968 1059 1061
+ 1 1016
= 1017 1063
= 1015 1
+ 59 920
+ 69 926
+ 1 926
= 1067 1068
* 1 17
= 70 1070
spec 66 5 189
spec 1071 1 1072
refl 1066
law 1074
subst 1069 59 64 1073 1075
* 102 8
* 102 1
+ 125 1078
= 1077 1079
all 1080
spec 74 5 189
spec 1081 1 1082
spec 72 102 1083
subst 1065 1066 967 1076 1084
refl 1014
law 1086
subst 1064 1012 967 1085 1087
subst 1018 1019 969 1062 1088
* 963 1
+ 70 1031
= 1090 1091
* 405 1
+ 1078 59
= 1093 1094
all 1095
spec 80 5 189
spec 1096 227 1097
spec 1092 420 1098
subst 966 1014 969 1089 1099
subst 966 969 956 1011 1100
* 961 103
* 963 432
= 1103 1090
refl 1102
law 1105
subst 1104 103 420 438 1106
* 1 432
= 958 1108
+ 913 1
+ 1 913
= 1110 1111
spec 15 227 189
spec 1112 5 1113
refl 957
law 1115
subst 1109 931 961 1114 1116
subst 960 1102 962 1107 1117
subst 960 962 956 1101 1118
subst 959 957 956 1119 1116
+ 952 920
+ 64 1121
+ 953 1122
+ 972 926
+ 970 1124
+ 973 1125
= 1126 1
+ 953 1121
+ 64 1128
+ 973 1124
+ 970 1130
= 1131 981
= 1130 1
+ 953 920
+ 952 1134
+ 973 926
+ 972 1136
= 1137 983
+ 973 1
+ 1 973
= 1139 1140
spec 15 953 189
spec 1141 920 1142
refl 1135
law 1144
subst 1138 1134 954 1143 1145
+ 973 983
+ 972 1139
= 1147 1148
* 227 1049
+ 1150 8
+ 1150 1
+ 5 1152
= 1151 1153
all 1154
spec 34 953 189
spec 1155 952 1156
spec 1149 920 1157
subst 1133 1135 955 1146 1158
refl 1129
law 1160
subst 1132 1128 955 1159 1161
+ 973 981
+ 970 1139
= 1163 1164
spec 1155 64 1156
spec 1165 1121 1166
subst 1127 1129 956 1162 1167
* 931 1
+ 920 1169
+ 953 1170
+ 973 942
= 1172 1139
= 942 1
+ 64 952
+ 920 1175
+ 970 972
+ 926 1177
= 1178 1
+ 920 952
+ 64 1180
+ 926 972
+ 970 1182
= 1183 981
= 985 1068
spec 15 920 189
spec 1185 952 1186
refl 1181
law 1188
subst 1184 1180 1121 1187 1189
+ 926 981
= 1191 1000
spec 992 64 993
spec 1192 952 1193
subst 1179 1181 1122 1190 1194
= 942 985
= 941 1
* 961 1
* 963 5
= 1199 1
+ 59 1023
+ 69 1025
= 1202 1
+ 64 1023
+ 970 1025
= 1205 981
refl 1204
law 1207
subst 1206 1023 952 1041 1208
+ 1 1025
= 1202 1210
refl 1201
law 1212
subst 1211 59 64 1073 1213
subst 1203 1204 1175 1209 1214
spec 1092 1 1098
subst 1200 1201 1175 1215 1216
= 941 64
refl 1169
law 1219
subst 1218 931 961 1114 1220
subst 1197 1198 1175 1217 1221
refl 1170
law 1223
subst 1196 1169 1175 1222 1224
subst 1174 1176 1122 1195 1225
refl 1171
law 1227
subst 1173 1170 1122 1226 1228
+ 1 942
= 943 1230
+ 907 1170
refl 1232
law 1233
subst 1231 907 953 1035 1234
subst 951 1171 1123 1229 1235
subst 951 1123 956 1168 1236
subst 951 956 957 1120 1237
subst 945 103 17 950 1238
subst 930 931 117 940 1239
mp 924 925 1240
intro 1241
mp 919 189 1242
intro 1243
gen 1244
mp 106 189 1245
intro 1246
dne 1247
mp 912 189 1248
intro 1249
gen 1250
mp 121 189 1251
intro 1252
dne 1253
intro 1254
intro 1255
gen 1256
gen 1257
gen 1258
gen 1259
mp 135 906 1260
intro 1261
= 118 17
imp 1263 89
all 1264
imp 1265 89
= 446 102
imp 1267 89
all 1268
imp 1269 89
+ 117 8
= 1271 17
spec 1268 8 189
+ 227 18
= 1274 1
= 1274 13
= 1 117
+ 227 17
= 1 1278
refl 432
law 1280
subst 1279 432 102 189 1281
refl 102
law 1283
subst 1277 102 432 1282 1284
+ 1 964
+ 432 1
+ 1278 5
= 1 1288
= 1288 1
+ 964 1
+ 17 227
+ 1292 5
= 1293 1
+ 5 435
spec 769 1 770
spec 32 117 1296
+ 5 118
+ 17 931
= 1299 25
+ 1 227
= 446 1301
spec 15 117 189
spec 1302 1 1303
refl 1298
law 1305
subst 1300 118 435 1304 1306
+ 1292 1
+ 17 446
= 1308 1309
+ 405 1
= 1311 766
all 1312
spec 23 5 189
spec 1313 117 1314
spec 1310 1 1315
subst 1294 1298 1295 1307 1316
subst 1294 1295 1286 1297 1317
= 1288 13
spec 1302 5 1303
refl 1287
law 1321
subst 1319 432 964 1320 1322
subst 1290 1291 1286 1318 1323
subst 1289 1287 1286 1324 1322
+ 117 13
+ 5 17
+ 227 1327
= 1328 1
+ 1 432
+ 5 1278
= 1331 8
refl 1330
law 1333
subst 1332 432 964 1320 1334
+ 913 8
+ 5 1110
= 1336 1337
all 1338
spec 34 117 189
spec 1339 1 1340
spec 448 5 1341
subst 1329 1330 1286 1335 1342
= 1274 446
refl 1271
law 1345
subst 1344 8 13 728 1346
subst 1275 1326 1286 1343 1347
subst 1275 1286 1287 1325 1348
subst 1276 432 102 1285 1349
subst 1275 103 17 950 1350
mp 1272 1273 1351
intro 1352
mp 1270 189 1353
intro 1354
gen 1355
mp 106 189 1356
intro 1357
dne 1358
mp 1266 189 1359
intro 1360
gen 1361
mp 106 189 1362
intro 1363
dne 1364
intro 1365
intro 1366
gen 1367
gen 1368
gen 1369
mp 116 1262 1370
intro 1371
= 464 1
spec 96 0 189
= 544 1
subst 1375 5 1 189 714
mp 1373 1374 1376
intro 1377
intro 1378
gen 1379
gen 1380
mp 101 1372 1381
intro 1382
spec 90 1 189
spec 3 1 189
mp 3 1384 1385
intro 1386
gen 1387
mp 93 1383 1388
intro 1389
* 69 153
* 5 153
* 17 1392
= 1391 1393
imp 84 1394
all 1395
* 59 0
* 1 0
* 5 1398
= 1397 1399
ind 84
* 69 0
= 1402 1
= 0 1
* 5 0
* 17 0
= 1406 70
= 1 1405
mul0 1
law 1409
refl 1398
law 1411
subst 1408 1398 0 1410 1412
refl 1405
law 1414
subst 1407 0 1398 1413 1415
= 1 1406
mul0 5
law 1418
subst 1417 1405 0 1419 1415
subst 1404 1405 1399 1416 1420
mul0 59
law 1422
subst 1403 0 1399 1421 1423
mp 1400 1401 1424
* 102 17
* 1426 6
= 1427 1
+ 82 69
* 1426 5
+ 1430 1426
= 1431 1
+ 83 69
* 102 69
+ 1434 1426
= 1435 1
+ 59 5
* 17 1437
+ 69 17
* 102 1439
= 1440 1078
* 17 6
= 1 1442
mulS 5 1
law 1444
refl 1392
law 1446
subst 1443 1392 1437 1445 1447
refl 1438
law 1449
subst 1441 1437 1392 1448 1450
= 1 1440
+ 69 1
* 102 1453
+ 1434 1078
= 1454 1455
* 117 8
+ 314 921
= 1457 1458
all 1459
spec 74 17 189
spec 1460 59 1461
spec 1456 5 1462
subst 1452 1438 1433 1463 1450
subst 1436 1438 1393 1451 1464
+ 1 1426
= 1431 1466
refl 1429
law 1468
subst 1467 82 83 189 1469
subst 1432 1433 1393 1465 1470
mulS 69 1
law 1472
subst 1428 1429 1393 1471 1473
intro 1474
gen 1475
mp 1396 1425 1476
gen 1477
gen 1478
mp 87 1390 1479
intro 1480
+ 102 17
* 1482 5
= 1483 1
* 1 18
* 5 1482
= 1486 1
+ 1070 64
+ 920 970
= 1489 1
+ 70 64
+ 125 970
+ 125 1
= 1492 1493
spec 66 1 189
spec 65 5 1495
refl 1491
law 1497
subst 1494 64 59 1496 1498
+ 1 970
= 1489 1500
spec 65 17 1495
refl 1488
law 1503
subst 1501 1070 70 1502 1504
subst 1490 1491 77 1499 1505
* 5 103
+ 920 59
= 1507 1508
spec 74 1 189
spec 73 17 1510
spec 1509 5 1511
subst 1487 1488 77 1506 1512
* 1482 1
* 1 1482
= 1514 1515
spec 66 18 189
spec 1516 1 1517
subst 1484 1485 77 1513 1518
gen 1519
gen 1520
gen 1521
mp 81 1481 1522
intro 1523
* 17 694
* 17 153
+ 69 1526
= 1525 1527
imp 72 1528
all 1529
* 5 462
+ 59 1405
= 1531 1532
ind 72
* 17 464
= 1535 1
= 69 1
+ 59 0
+ 69 0
= 1539 1453
refl 1538
law 1541
subst 1540 0 1405 1420 1542
= 1 1539
add0 59
law 1545
subst 1544 1538 59 1546 1542
subst 1537 1538 1532 1543 1547
= 1535 70
refl 1531
law 1550
subst 1549 462 1 468 1551
subst 1536 59 1532 1548 1552
mp 1533 1534 1553
* 102 708
= 1555 1
* 17 9
s 18
* 102 1558
= 1559 1
+ 68 17
* 102 18
+ 1562 102
= 1563 1
+ 71 17
+ 1426 125
+ 1566 102
= 1567 1
+ 70 17
+ 69 1569
+ 125 102
+ 1426 1571
+ 1426 1
= 1572 1573
* 102 6
= 1 1575
mulS 17 1
law 1577
refl 1526
law 1579
subst 1576 1526 1569 1578 1580
refl 1570
law 1582
subst 1574 1569 1526 1581 1583
+ 1566 1
+ 1426 1493
= 1585 1586
* 117 102
+ 1588 5
+ 1589 1
+ 1588 8
= 1590 1591
all 1592
spec 23 69 189
spec 1593 70 1594
spec 1587 17 1595
subst 1568 1570 1527 1584 1596
= 1563 420
refl 1561
law 1599
subst 1598 68 71 189 1600
subst 1564 1565 1527 1597 1601
mulS 17 8
law 1603
subst 1560 1561 1527 1602 1604
= 1555 1078
addS 5 1
law 1607
refl 1525
law 1609
subst 1606 694 9 1608 1610
subst 1556 1557 1527 1605 1611
intro 1612
gen 1613
mp 1530 1554 1614
gen 1615
gen 1616
mp 75 1524 1617
intro 1618
* 153 5
= 1392 1620
imp 65 1621
all 1622
= 1398 48
ind 65
= 1405 1
* 0 5
= 1 1627
spec 49 1 189
refl 48
law 1630
subst 1628 48 0 1629 1631
subst 1626 0 48 1632 1410
mp 1624 1625 1633
= 1442 1
= 1439 1
+ 64 5
* 6 17
= 1 1638
spec 62 1 189
spec 61 5 1640
refl 1620
law 1642
subst 1639 1620 1637 1641 1643
= 1439 42
refl 1437
law 1646
subst 1645 59 64 189 1647
subst 1636 1637 1620 1644 1648
subst 1635 1437 1620 1649 1445
intro 1650
gen 1651
mp 1623 1634 1652
gen 1653
mp 67 1619 1654
intro 1655
* 6 153
+ 1392 153
= 1657 1658
imp 61 1659
all 1660
* 153 0
+ 1398 0
= 1662 1663
ind 61
* 6 0
= 1666 1
+ 1405 0
= 1 1668
add0 1398
law 1670
refl 1663
law 1672
subst 1669 1663 1398 1671 1673
subst 1404 1398 1663 1674 1413
mul0 153
law 1676
subst 1667 0 1663 1675 1677
mp 1664 1665 1678
* 136 6
= 1680 1
+ 58 6
* 136 5
+ 1683 136
= 1684 1
+ 60 6
+ 69 5
+ 1687 136
= 1688 1
+ 60 5
s 1690
+ 1687 17
s 1692
= 1693 1
+ 1437 1
s 1695
+ 1439 5
s 1697
= 1698 1
+ 1437 153
+ 1439 6
= 1701 696
refl 1700
law 1703
subst 1702 1437 1392 1448 1704
= 1 1701
addS 1437 1
law 1707
subst 1706 1700 1696 1708 1704
subst 1699 1700 1658 1705 1709
= 1693 153
+ 1687 1
+ 1453 5
= 1712 1713
+ 1426 5
+ 1715 1
+ 1573 5
= 1716 1717
all 1718
spec 29 59 189
spec 1719 1 1720
spec 1714 5 1721
refl 1691
law 1723
subst 1711 1690 1695 1722 1724
subst 1694 1696 1658 1710 1725
addS 60 5
law 1727
subst 1689 1691 1658 1726 1728
= 1684 700
refl 1682
law 1731
subst 1730 58 60 189 1732
subst 1685 1686 1658 1729 1733
mulS 6 1
law 1735
subst 1681 1682 1658 1734 1736
intro 1737
gen 1738
mp 1661 1679 1739
gen 1740
mp 63 1656 1741
intro 1742
* 51 153
= 1744 153
imp 56 1745
all 1746
* 51 0
= 1748 0
ind 56
mul0 51
law 1751
mp 1749 1750 1752
* 51 6
= 1754 1
+ 55 51
* 51 5
+ 1757 51
= 1758 1
+ 55 0
s 1760
+ 1757 0
s 1762
= 1763 1
s 55
s 1757
= 1766 153
refl 1765
law 1768
subst 1767 55 1 189 1769
= 1763 153
add0 55
law 1772
refl 1761
law 1774
subst 1771 1760 55 1773 1775
subst 1764 1765 153 1770 1776
addS 55 0
law 1778
subst 1759 1761 153 1777 1779
mulS 51 1
law 1781
subst 1755 1756 153 1780 1782
intro 1783
gen 1784
mp 1747 1753 1785
mp 57 1743 1786
intro 1787
* 5 51
= 1789 1
+ 1398 1
+ 1405 5
= 1792 1
= 1792 13
refl 1791
law 1795
subst 1794 1398 0 1410 1796
subst 1793 2 1 1385 1797
mulS 1 0
law 1799
subst 1790 1791 1 1798 1800
gen 1801
mp 54 1788 1802
intro 1803
* 0 153
= 1805 0
imp 49 1806
all 1807
* 0 0
= 1809 0
ind 49
mul0 0
law 1812
mp 1810 1811 1813
* 0 6
= 1815 1
+ 48 0
+ 1627 0
= 1818 1
add0 48
law 1820
subst 1819 48 0 189 1821
mulS 0 1
law 1823
subst 1816 1817 0 1822 1824
intro 1825
gen 1826
mp 1808 1814 1827
mp 50 1804 1828
intro 1829
= 103 25
= 102 17
imp 1831 1832
= 118 8
= 117 5
imp 1834 1835
all 1836
spec 40 17 189
spec 1837 5 1838
spec 1833 1 1839
= 405 1
= 812 1
spec 14 5 457
subst 1842 13 8 1843 189
subst 1841 42 8 1844 855
mp 36 1840 1845
intro 1846
gen 1847
gen 1848
gen 1849
mp 47 1830 1850
intro 1851
+ 17 153
= 1853 694
imp 1854 37
imp 38 1855
all 1856
= 464 462
imp 1858 94
ind 38
subst 1375 462 1 468 189
subst 380 464 1 1861 717
intro 1862
mp 1859 1860 1863
= 807 9
inj 25 8
law 1866
+ 102 6
= 1868 1
subst 1869 694 9 1608 189
= 1 1868
addS 17 1
law 1872
refl 1853
law 1874
subst 1871 1853 807 1873 1875
subst 810 1853 9 1870 1876
mp 1865 1867 1877
mp 36 189 1878
intro 1879
intro 1880
gen 1881
mp 1857 1864 1882
gen 1883
gen 1884
mp 41 1852 1885
intro 1886
+ 102 18
= 1888 1
+ 1482 5
= 1890 1
+ 1327 1
+ 17 102
+ 1893 1
+ 17 103
= 1894 1895
spec 1313 17 1314
spec 1896 1 1897
= 1890 13
spec 823 5 824
refl 19
law 1901
subst 1899 18 1327 1900 1902
subst 1891 1892 31 1898 1903
= 1 1890
+ 1482 1
+ 102 25
= 1906 1907
= 1287 1271
all 1909
spec 23 17 189
spec 1910 5 1911
spec 1908 1 1912
subst 1905 19 20 1913 1902
subst 1889 19 31 1904 1914
gen 1915
gen 1916
gen 1917
mp 35 1887 1918
intro 1919
+ 17 13
+ 405 17
= 1 1922
spec 1910 1 1911
spec 1312 5 1924
refl 26
law 1926
subst 1923 26 1921 1925 1927
= 1888 103
refl 20
law 1930
subst 1929 8 13 728 1931
subst 1889 1921 26 1928 1932
subst 1891 20 26 1933 1913
gen 1934
gen 1935
gen 1936
mp 30 1920 1937
intro 1938
+ 18 153
+ 17 694
= 1940 1941
imp 21 1942
all 1943
+ 8 0
+ 5 462
= 1945 1946
ind 21
+ 18 0
= 1949 1
= 18 25
= 1 464
refl 462
law 1953
subst 1952 462 1 468 1954
refl 8
law 1956
subst 1951 1 462 1955 1957
add0 8
law 1959
subst 1950 8 1946 1958 1960
mp 1947 1948 1961
+ 1482 6
= 1963 1
s 19
s 1890
= 1966 1
s 20
s 1888
= 1969 1
+ 17 9
+ 102 1558
= 1972 103
= 1 708
subst 1974 694 9 1608 776
refl 1971
law 1976
subst 1973 9 694 1975 1977
= 1 1972
addS 17 8
law 1980
subst 1979 1971 1968 1981 1977
subst 1970 1971 1941 1978 1982
= 1966 153
refl 1965
law 1985
subst 1984 19 20 189 1986
subst 1967 1968 1941 1983 1987
addS 18 1
law 1989
subst 1964 1965 1941 1988 1990
intro 1991
gen 1992
mp 1944 1962 1993
gen 1994
gen 1995
mp 24 1939 1996
intro 1997
+ 153 5
= 694 1999
imp 14 2000
all 2001
= 462 2
ind 14
+ 0 5
= 1 2005
refl 2
law 2007
subst 2006 2 1 1385 2008
subst 1373 1 2 2009 468
mp 2003 2004 2010
= 1558 1
s 13
+ 6 17
= 1 2014
spec 11 1 189
spec 10 5 2016
refl 1999
law 2018
subst 2015 1999 2013 2017 2019
= 1558 153
refl 9
law 2022
subst 2021 8 13 189 2023
subst 2012 2013 1999 2020 2024
subst 709 9 1999 2025 1608
intro 2026
gen 2027
mp 2002 2011 2028
gen 2029
mp 16 1998 2030
intro 2031
+ 6 153
s 694
= 2033 2034
imp 10 2035
all 2036
+ 153 0
= 2038 463
ind 10
+ 6 0
= 2041 1
subst 658 1 462 1955 683
add0 153
law 2044
subst 2042 153 463 2043 2045
mp 2039 2040 2046
+ 136 6
= 2048 1
s 7
s 710
= 2051 1
s 9
s 1558
= 2054 153
refl 2053
law 2056
subst 2055 9 694 1975 2057
= 2051 153
refl 2050
law 2060
subst 2059 7 9 189 2061
subst 2052 2053 2034 2058 2062
addS 6 1
law 2064
subst 2049 2050 2034 2063 2065
intro 2066
gen 2067
mp 2037 2047 2068
gen 2069
mp 12 2032 2070
intro 2071
+ 0 153
= 2073 153
imp 3 2074
all 2075
+ 0 0
= 2077 0
ind 3
add0 0
law 2080
mp 2078 2079 2081
+ 0 6
= 2083 1
s 2
s 2005
= 2086 153
refl 2085
law 2088
subst 2087 2 1 189 2089
addS 0 1
law 2091
subst 2084 2085 153 2090 2092
intro 2093
gen 2094
mp 2076 2082 2095
mp 4 2072 2096"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
