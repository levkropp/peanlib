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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
+ 13 3
= 27 5
imp 28 7
all 29
imp 30 7
= 4 11
imp 32 7
all 33
imp 34 7
= 12 5
imp 36 7
all 37
imp 38 7
= 3 11
imp 19 40
imp 39 41
all 42
imp 43 7
imp 35 44
imp 45 7
v n4
+ 47 3
= 48 11
imp 49 7
all 50
imp 51 7
= 27 11
imp 53 7
all 54
imp 55 7
imp 52 56
imp 46 57
all 58
* 1 11
s 60
= 4 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 1
= 5 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
s 5
+ 75 3
v n7
= 76 77
imp 78 7
all 79
imp 80 7
s 11
+ 82 3
* 75 13
s 84
= 83 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 11
= 47 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
* 75 11
s 99
+ 100 3
s 75
* 102 13
s 103
= 101 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 99
= 47 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 98 117
imp 81 118
all 119
all 120
s 13
+ 122 3
v n5
s 124
* 125 11
s 126
= 123 127
imp 128 7
all 129
imp 130 7
* 3 127
+ 132 13
= 5 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 121 141
imp 142 7
imp 143 7
imp 74 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
+ 5 3
+ 11 1
= 153 154
imp 155 7
all 156
imp 157 7
imp 152 158
imp 59 159
imp 31 160
imp 26 161
all 162
all 163
all 164"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
imp 188 123
all 231
all 232
s 51
+ 234 1
= 235 5
imp 236 89
all 237
imp 238 89
= 59 17
imp 240 89
all 241
imp 242 89
= 1 51
imp 244 89
= 1 5
imp 245 246
imp 243 247
all 248
imp 249 89
imp 239 250
imp 251 89
imp 252 89
imp 246 89
imp 254 89
imp 245 255
imp 256 89
imp 257 89
imp 243 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 253 263
imp 239 264
all 265
= 48 5
imp 267 89
all 268
imp 269 89
imp 270 206
all 271
= 70 5
imp 273 89
all 274
imp 275 89
= 5 0
imp 277 89
imp 207 278
imp 276 279
all 280
all 281
+ 51 1
= 283 5
imp 284 89
all 285
imp 286 89
= 25 69
imp 288 89
all 289
imp 290 89
imp 287 291
all 292
all 293
imp 207 123
imp 276 295
all 296
all 297
= 7 17
imp 299 89
all 300
imp 301 89
imp 302 89
imp 239 303
imp 304 89
imp 305 89
imp 243 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 253 311
imp 239 312
all 313
* 127 1
= 315 17
imp 316 89
all 317
imp 318 89
= 315 5
imp 320 89
all 321
imp 322 89
imp 276 323
imp 319 324
all 325
all 326
all 327
* 0 0
+ 329 1
= 330 0
imp 331 89
all 332
imp 333 89
* 51 51
= 283 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 215 302
all 343
all 344
imp 201 89
imp 346 219
all 347
all 348
* 5 5
s 350
+ 351 1
* 6 6
= 352 353
imp 354 89
all 355
imp 356 89
all 357
+ 350 1
= 359 350
imp 360 89
all 361
imp 362 89
imp 357 89
imp 363 364
imp 365 89
all 366
= 359 17
imp 368 89
all 369
imp 370 89
= 184 353
imp 372 89
all 373
imp 374 89
imp 375 89
imp 371 376
imp 377 89
s 127
= 359 379
imp 380 89
all 381
imp 382 89
s 379
+ 384 1
= 385 353
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 378 395
all 396
all 397
imp 378 89
all 399
imp 400 89
all 401
= 5 51
imp 403 89
imp 202 253
imp 404 405
imp 276 406
all 407
all 408
= 235 17
imp 410 89
all 411
imp 412 89
imp 201 253
imp 413 414
imp 276 415
all 416
all 417
s 142
+ 419 1
= 420 127
imp 421 89
all 422
imp 423 89
= 283 17
imp 425 89
all 426
imp 427 89
s 161
+ 429 1
= 430 163
imp 431 89
all 432
imp 433 89
imp 123 434
imp 428 435
imp 424 436
all 437
all 438
all 439
all 440
= 7 350
imp 442 89
all 443
imp 444 89
imp 239 445
all 446
imp 378 302
imp 413 448
all 449
all 450
all 448
imp 239 452
all 453
* 17 17
+ 455 1
= 456 127
imp 457 89
all 458
imp 459 89
= 359 127
imp 461 89
all 462
imp 463 89
+ 379 1
= 465 353
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 123
imp 460 473
all 474
all 475
all 476
all 473
imp 243 89
imp 478 479
imp 239 480
all 481
imp 482 89
imp 239 483
imp 484 89
imp 252 485
imp 485 252
imp 487 89
imp 486 488
imp 489 89
all 490
= 59 127
imp 492 89
all 493
imp 494 89
imp 495 89
imp 219 496
imp 239 497
all 498
= 1 17
imp 245 500
imp 495 501
all 502
imp 503 89
imp 413 504
imp 505 89
imp 499 506
imp 375 507
imp 413 508
all 509
all 510
= 235 234
imp 512 89
all 513
imp 514 89
= 59 234
imp 516 89
all 517
imp 518 89
= 1 234
imp 245 520
imp 519 521
all 522
imp 523 89
imp 515 524
imp 525 89
imp 252 479
imp 527 89
imp 528 89
all 529
imp 530 89
imp 245 531
all 532
v n5
s 534
= 420 535
imp 536 89
all 537
imp 538 89
* 419 5
+ 540 127
= 541 534
* 419 1
+ 543 17
= 544 534
imp 545 219
imp 542 546
imp 539 547
all 548
all 549
all 550
all 551
all 552
all 553
= 184 379
imp 555 89
all 556
imp 557 89
* 379 1
+ 559 17
= 560 142
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
= 7 379
imp 568 89
all 569
imp 570 89
+ 559 5
= 572 142
imp 573 89
all 574
imp 575 89
imp 576 89
imp 571 577
imp 578 89
imp 579 119
imp 567 580
all 581
all 582
all 583
all 584
* 183 127
s 586
= 7 587
imp 588 89
all 589
imp 590 89
* 1 587
+ 592 5
= 142 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 591 598
imp 599 89
* 587 1
+ 601 5
= 602 142
imp 603 89
all 604
imp 605 89
imp 606 89
imp 591 607
imp 608 89
imp 600 609
all 610
all 611
all 612
all 613
* 379 142
s 615
= 184 616
imp 617 89
all 618
imp 619 89
* 1 616
+ 621 17
= 534 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 620 627
imp 628 89
= 7 616
imp 630 89
all 631
imp 632 89
+ 621 5
= 534 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 633 639
imp 640 89
imp 641 119
imp 629 642
all 643
all 644
all 645
all 646
all 647
* 51 5
s 649
= 235 650
imp 651 89
all 652
imp 653 89
* 1 650
+ 655 51
= 17 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 654 661
imp 662 89
= 184 0
imp 664 89
all 665
imp 666 89
* 183 5
s 668
+ 669 1
s 183
* 671 127
s 672
= 670 673
imp 674 89
all 675
imp 676 89
* 1 673
+ 678 668
= 142 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 677 684
imp 685 89
imp 600 686
imp 667 687
all 688
all 689
= 465 650
imp 691 89
all 692
imp 693 89
+ 655 127
= 17 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 694 700
imp 701 89
imp 702 89
imp 690 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 244
all 715
= 283 6
imp 717 89
all 718
imp 719 89
all 720
= 572 17
imp 722 89
all 723
imp 724 89
imp 725 89
imp 571 726
imp 727 89
imp 728 89
all 729
imp 730 89
all 731
all 732
imp 609 600
all 734
all 735
all 736
all 737
imp 600 89
all 739
imp 740 89
all 741
all 742
all 743
v n6
s 745
= 184 746
imp 747 89
all 748
imp 749 89
imp 750 687
all 751
all 752
s 419
* 754 5
s 755
= 465 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 127
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 769 89
imp 753 770
imp 771 89
imp 772 89
imp 663 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
v n7
= 184 782
imp 783 89
all 784
imp 785 89
imp 786 687
all 787
all 788
* 535 5
s 790
= 465 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 127
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
imp 804 89
imp 789 805
imp 806 89
imp 807 89
imp 663 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
* 183 1
= 5 817
imp 818 89
imp 816 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 781 824
all 825
all 826
= 283 69
imp 828 89
all 829
imp 830 89
imp 287 831
imp 428 832
all 833
all 834
= 184 745
imp 836 89
all 837
imp 838 89
imp 839 687
all 840
all 841
s 540
= 465 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 127
= 17 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
imp 856 89
imp 842 857
imp 858 89
imp 859 89
imp 663 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 287
all 869
all 870
imp 243 119
imp 276 872
all 873
all 874
= 59 51
imp 876 89
all 877
imp 878 89
imp 879 244
all 880
imp 879 89
imp 252 882
all 883
= 8 0
imp 885 89
all 886
imp 887 89
imp 888 206
all 889
= 315 18
imp 891 89
all 892
imp 893 89
imp 894 323
imp 319 895
all 896
all 897
all 898
imp 663 89
imp 690 900
imp 901 89
imp 902 89
imp 663 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
= 315 69
imp 912 89
all 913
imp 914 89
imp 319 915
all 916
all 917
all 918
= 8 127
imp 920 89
all 921
imp 922 89
imp 923 243
imp 287 924
all 925
imp 136 89
imp 926 927
imp 928 89
imp 929 89
imp 287 930
imp 931 89
imp 932 89
all 933
imp 934 89
all 935
all 936
imp 287 212
all 938
* 5 350
s 940
= 58 941
imp 942 89
all 943
imp 944 89
imp 287 945
all 946
* 127 17
* 948 59
* 163 70
= 949 950
all 951
all 952
all 953
all 954
= 283 142
imp 956 89
all 957
imp 958 89
= 8 142
imp 960 89
all 961
imp 962 89
= 59 534
imp 964 89
all 965
imp 966 89
imp 963 967
imp 287 968
all 969
= 25 127
imp 971 89
all 972
imp 973 89
* 183 534
s 975
* 976 5
* 379 534
s 978
* 979 1
s 980
= 977 981
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 302 988
imp 974 989
imp 970 990
imp 959 991
all 992
all 993
all 994
all 995
s 70
* 5 997
+ 998 1
* 17 999
s 1000
s 69
* 1002 997
= 1001 1003
all 1004
all 1005
all 1006
imp 219 495
imp 287 1008
all 1009
= 7 127
imp 1011 89
all 1012
imp 1013 89
* 6 142
s 1015
* 1016 1
* 616 17
s 1018
= 1017 1019
imp 1020 89
all 1021
imp 1022 89
imp 1014 1023
all 1024
imp 1025 89
all 1026
imp 1027 89
imp 1010 1028
imp 428 1029
all 1030
all 1031
s 559
+ 948 5
* 1033 1034
+ 17 1035
* 1 1034
+ 1037 17
* 1038 379
+ 1039 5
= 1036 1040
all 1041
all 1042
all 1043
all 1044
* 616 1
= 1046 5
imp 1047 89
all 1048
imp 1049 89
+ 534 5
= 1051 622
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 620 1056
imp 1057 89
imp 1050 1058
imp 629 1059
all 1060
all 1061
all 1062
all 1063
all 1064
= 283 127
imp 1066 89
all 1067
imp 1068 89
= 59 142
imp 1070 89
all 1071
imp 1072 89
imp 923 1073
imp 287 1074
all 1075
= 5 622
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 620 1081
imp 1082 89
= 184 534
imp 1084 89
all 1085
imp 1086 89
* 183 745
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 782 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
= 127 1095
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1093 1107
imp 1108 89
imp 1102 1109
imp 1087 1110
all 1111
all 1112
imp 1113 89
imp 1083 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 923 1119
imp 1076 1120
imp 1069 1121
all 1122
all 1123
all 1124
all 1125
imp 600 963
all 1127
all 1128
all 1129
all 1130
= 143 5
imp 1132 89
all 1133
imp 1134 89
* 183 142
s 1136
= 7 1137
imp 1138 89
all 1139
imp 1140 89
* 1 1137
+ 1142 5
= 127 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1102 1150
imp 1087 1151
all 1152
all 1153
imp 1154 89
all 1155
imp 1156 89
imp 1135 1157
imp 926 1158
imp 287 1159
all 1160
all 1161
all 1162
all 1163
* 183 782
s 1165
= 7 1166
imp 1167 89
all 1168
imp 1169 89
v n8
* 1 1166
+ 1172 5
= 1171 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1170 1178
imp 1179 89
imp 1180 600
imp 839 1181
all 1182
all 1183
imp 1184 89
imp 856 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
all 1193
all 1194
all 1195
all 1196
* 183 1171
s 1198
= 7 1199
imp 1200 89
all 1201
imp 1202 89
v n9
* 1 1199
+ 1205 5
= 1204 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1203 1211
imp 1212 89
imp 1213 1102
imp 1087 1214
all 1215
all 1216
= 184 127
imp 1218 89
all 1219
imp 1220 89
= 534 1143
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1141 1226
imp 1227 89
imp 1228 1102
imp 1221 1229
imp 1217 1230
all 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
* 419 127
s 1239
+ 1240 1
= 1241 756
imp 1242 89
all 1243
imp 1244 89
+ 761 1239
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 1253 89
imp 753 1254
imp 1255 89
imp 1256 89
imp 663 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 868 1265
all 1266
all 1267
imp 868 89
all 1269
imp 1270 89
all 1271
imp 868 276
imp 428 1273
all 1274
all 1275
imp 119 276
all 1277
all 1278
= 420 791
imp 1280 89
all 1281
imp 1282 89
+ 796 142
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 1291 89
imp 789 1292
imp 1293 89
imp 1294 89
imp 663 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 816 119
imp 1303 1304
all 1305
all 1306
all 1307
+ 1171 745
= 184 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 687
all 1314
all 1315
+ 745 142
s 1317
* 1318 5
s 1319
= 465 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 127
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1316 1334
imp 1335 89
imp 1336 89
imp 663 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 323
all 1346
all 1347
imp 868 1348
all 1349
all 1350
= 184 1171
imp 1352 89
all 1353
imp 1354 89
imp 1355 687
all 1356
all 1357
* 746 5
s 1359
= 420 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 142
= 17 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
imp 1373 89
imp 1358 1374
imp 1375 89
imp 1376 89
imp 663 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 816 276
imp 1385 1386
all 1387
all 1388
imp 123 1389
all 1390
all 1391
imp 868 323
all 1393
imp 123 1394
imp 428 1395
all 1396
all 1397
+ 17 51
= 59 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 252 1404
imp 1405 89
imp 1406 89
all 1407
+ 1 51
= 1409 51
imp 1410 89
hyp
spec 532 1409 1412
= 0 1
imp 1414 89
imp 287 1415
spec 204 0 1412
spec 1416 1 1417
= 465 1360
imp 1419 89
all 1420
imp 1421 89
+ 1365 127
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1358 1431
imp 1432 89
imp 1433 89
imp 663 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 287
spec 870 17 1412
spec 1443 1 1444
mp 816 1445 1412
mp 287 1418 1446
refl 1
law 1448
subst 246 1 0 1412 1449
mp 1414 1447 1450
intro 1451
+ 0 51
= 1409 1453
= 8 2
imp 1455 277
spec 40 1 1412
spec 39 0 1457
spec 1456 51 1458
+ 5 51
= 1460 1
= 1 1453
spec 3 51 1412
refl 1453
law 1464
subst 1462 1453 51 1463 1465
subst 1461 51 1453 1466 1412
mp 1454 1459 1467
mp 206 1452 1468
intro 1469
mp 1411 1413 1470
= 128 1399
imp 1472 89
all 1473
imp 1474 89
= 8 1399
imp 1476 89
all 1477
imp 1478 89
= 143 17
imp 1480 89
all 1481
imp 1482 89
imp 123 1135
imp 1483 1484
+ 534 1
= 1486 17
imp 1487 89
all 1488
imp 1489 89
= 1486 5
imp 1491 89
all 1492
imp 1493 89
imp 123 1494
imp 1490 1495
all 1496
spec 140 17 1412
spec 1497 1 1498
spec 1485 1460 1499
imp 1494 1135
imp 252 1501
spec 1502 1 1412
mp 252 1503 1412
imp 963 89
spec 221 1 1412
spec 220 127 1506
spec 883 1 1412
mp 252 1508 1412
= 70 127
imp 1510 89
all 1511
imp 1512 89
= 70 150
imp 1514 89
all 1515
imp 1516 89
imp 1517 276
imp 1513 1518
spec 898 1 1412
spec 897 5 1520
spec 1519 51 1521
= 184 1204
imp 1523 89
all 1524
imp 1525 89
imp 1526 687
all 1527
all 1528
s 782
* 1530 5
s 1531
= 465 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 127
= 17 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 89
imp 1529 1546
imp 1547 89
imp 1548 89
imp 663 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 276
spec 1397 1 1412
spec 1396 127 1559
= 283 234
imp 1561 89
all 1562
imp 1563 89
imp 239 287
imp 1564 1565
imp 123 287
imp 428 1567
all 1568
spec 140 51 1412
spec 1569 234 1570
spec 1566 1 1571
spec 117 51 1412
mp 1564 1572 1573
mp 239 1412 1412
intro 1575
intro 1576
mp 251 1412 1577
intro 1578
dne 1579
mp 239 1574 1580
mp 287 1560 1581
mp 963 1582 1412
spec 1558 5 1583
mp 1385 1584 1412
mp 243 1522 1585
mp 1403 1586 1412
mp 879 1509 1587
intro 1588
mp 1505 1507 1589
mp 1135 1504 1590
mp 136 1500 1591
= 1460 0
imp 1593 89
spec 297 1 1412
spec 296 1460 1595
mp 1403 1596 1412
= 6 0
nz 5
law 1599
= 183 1
+ 51 5
= 1 1399
= 25 42
spec 15 5 1412
spec 1604 51 1605
refl 1460
law 1607
subst 1603 1460 1602 1606 1608
= 1399 1
+ 5 0
s 1611
+ 17 0
s 1613
= 1614 208
add0 5
law 1616
refl 1612
law 1618
subst 1615 1611 5 1617 1619
addS 5 0
law 1621
subst 1610 1612 6 1620 1622
subst 1603 1460 6 1623 1608
subst 1601 1460 1602 1606 1624
subst 1601 1602 1460 1609 1625
subst 1601 1460 0 1412 1626
mp 1598 1600 1627
intro 1628
mp 1594 1597 1629
mp 1479 1592 1630
intro 1631
mp 1403 1412 1412
intro 1633
intro 1634
mp 1405 1412 1635
intro 1636
dne 1637
mp 1403 1632 1638
intro 1639
mp 252 1412 1412
intro 1641
intro 1642
mp 1405 1412 1643
intro 1644
dne 1645
mp 252 1640 1646
intro 1647
mp 1406 1648 1412
mp 1475 1412 1649
intro 1650
gen 1651
mp 1408 1471 1652
intro 1653
dne 1654
intro 1655
intro 1656
intro 1657
intro 1658
gen 1659
gen 1660
gen 1661
intro 1662
imp 1442 89
all 1664
spec 1271 17 1412
* 142 1
= 1667 17
imp 1668 89
all 1669
imp 1670 89
= 1667 5
imp 1672 89
all 1673
imp 1674 89
* 534 1
= 1676 17
imp 1677 89
all 1678
imp 1679 89
= 1676 5
imp 1681 89
all 1682
imp 1683 89
imp 276 1684
imp 1680 1685
* 745 1
= 1687 17
imp 1688 89
all 1689
imp 1690 89
= 1687 5
imp 1692 89
all 1693
imp 1694 89
imp 276 1695
imp 1691 1696
all 1697
spec 327 127 1412
spec 1698 1 1699
spec 1686 5 1700
= 283 534
imp 1702 89
all 1703
imp 1704 89
imp 1557 1684
imp 1705 1706
spec 1275 127 1412
spec 1707 1 1708
mp 959 1709 1412
mp 1442 1710 1412
mp 1675 1701 1711
= 420 1532
imp 1713 89
all 1714
imp 1715 89
+ 1537 142
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1529 1725
imp 1726 89
imp 1727 89
imp 663 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1442 276
imp 1736 1737
v n10
= 184 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 687
all 1744
all 1745
s 1171
* 1747 5
s 1748
= 420 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 142
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
imp 1762 89
imp 1746 1763
imp 1764 89
imp 1765 89
imp 663 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 1558
all 1775
v n11
= 184 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 687
all 1782
all 1783
s 1204
* 1785 5
s 1786
= 420 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 142
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1784 1801
imp 1802 89
imp 1803 89
imp 663 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 1386
all 1813
all 1814
imp 1494 1815
spec 1391 127 1412
spec 1816 17 1817
mp 147 1818 1412
spec 1776 1 1819
spec 1738 5 1820
mp 1442 1821 1412
mp 1303 1822 1412
mp 243 1712 1823
mp 1671 1412 1824
intro 1825
gen 1826
mp 1665 1666 1827
intro 1828
dne 1829
intro 1830
gen 1831
intro 1832
intro 1833
gen 1834
gen 1835
mp 1398 1663 1836
intro 1837
+ 1204 534
= 184 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 687
all 1844
all 1845
+ 782 127
s 1847
* 1848 5
s 1849
= 420 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1846 1864
imp 1865 89
imp 1866 89
imp 663 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
+ 1739 745
= 184 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 687
all 1881
all 1882
+ 1171 142
s 1884
* 1885 5
s 1886
= 465 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 127
= 17 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
imp 1883 1901
imp 1902 89
imp 1903 89
imp 663 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 1675
+ 1777 745
= 184 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 687
all 1919
all 1920
+ 1204 142
s 1922
* 1923 5
s 1924
= 465 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 127
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1921 1939
imp 1940 89
imp 1941 89
imp 663 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 1684
all 1951
+ 535 1
= 1953 1532
imp 1954 89
all 1955
imp 1956 89
+ 1537 534
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 89
imp 1529 1966
imp 1967 89
imp 1968 89
imp 663 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 465 1749
imp 1978 89
all 1979
imp 1980 89
+ 1754 127
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 1989 89
imp 1746 1990
imp 1991 89
imp 1992 89
imp 663 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
v n12
+ 2002 745
= 184 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 687
all 2008
all 2009
+ 1739 142
s 2011
* 2012 5
s 2013
= 465 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 127
= 17 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
imp 2027 89
imp 2010 2028
imp 2029 89
imp 2030 89
imp 663 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 323
all 2040
all 2041
imp 2001 2042
spec 1350 142 1412
spec 2043 17 2044
mp 1977 2045 1412
spec 1952 1 2046
spec 1913 5 2047
imp 1087 687
all 2049
all 2050
* 379 5
s 2052
= 1953 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 534
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 663 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 1 1051
refl 143
law 2080
subst 2079 143 127 1412 2081
subst 2078 127 143 2082 1412
mp 1875 2048 2083
mp 319 1412 2084
intro 2085
gen 2086
mp 146 1412 2087
intro 2088
dne 2089
intro 2090
intro 2091
gen 2092
gen 2093
intro 2094
gen 2095
gen 2096
mp 1392 1838 2097
intro 2098
+ 1171 746
= 184 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 687
all 2105
all 2106
+ 745 419
s 2108
* 2109 5
s 2110
= 465 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 127
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2107 2125
imp 2126 89
imp 2127 89
imp 663 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 323
all 2137
imp 1347 2138
all 2139
+ 782 0
= 184 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 687
all 2146
all 2147
+ 534 0
s 2149
* 2150 5
s 2151
= 465 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 127
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
imp 2165 89
imp 2148 2166
imp 2167 89
imp 2168 89
imp 663 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 276
all 2178
ind 1347
= 17 1
imp 2181 323
spec 1278 5 1412
spec 2182 1 2183
= 1953 1360
imp 2185 89
all 2186
imp 2187 89
+ 1365 534
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 89
imp 1358 2197
imp 2198 89
imp 2199 89
imp 663 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1442 2181
imp 2208 2209
imp 1557 119
imp 1736 2211
all 2212
spec 1307 17 1412
spec 2213 5 2214
spec 2210 1 2215
mp 1303 2216 1412
= 420 2053
imp 2218 89
all 2219
imp 2220 89
+ 2058 142
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2051 2230
imp 2231 89
imp 2232 89
imp 663 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
add0 17
law 2242
subst 2241 1613 17 2243 1412
mp 816 2217 2244
mp 119 2184 2245
intro 2246
gen 2247
mp 2179 2180 2248
+ 1204 782
= 184 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 687
all 2255
all 2256
+ 782 534
s 2258
* 2259 5
s 2260
= 465 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 127
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 89
imp 2257 2275
imp 2276 89
imp 2277 89
imp 663 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
s 148
* 2287 1
= 5 2288
imp 2289 89
imp 2286 2290
imp 2291 89
imp 2292 89
all 2293
s 1309
= 184 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 687
all 2300
all 2301
s 1318
* 2303 5
s 2304
= 465 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 127
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2318 89
imp 2302 2319
imp 2320 89
imp 2321 89
imp 663 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
s 2250
= 184 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 687
all 2336
all 2337
s 2259
* 2339 5
s 2340
= 465 2341
imp 2342 89
all 2343
imp 2344 89
* 1 2341
+ 2346 127
= 17 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2345 2352
imp 2353 89
imp 2354 89
imp 2338 2355
imp 2356 89
imp 2357 89
imp 663 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
+ 1739 1171
= 184 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 687
all 2372
all 2373
* 2295 5
s 2375
= 465 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 127
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2374 2390
imp 2391 89
imp 2392 89
imp 663 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
+ 534 127
s 2402
* 2403 1
= 5 2404
imp 2405 89
imp 2401 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2366 2411
spec 826 150 1412
spec 2412 1 2413
+ 127 6
s 150
+ 142 183
= 2417 1
+ 5 127
+ 51 2419
= 1 2287
= 2287 1
+ 2419 51
+ 17 142
+ 2424 51
= 2425 1
+ 51 127
+ 5 2427
+ 17 283
+ 51 25
= 2429 2430
+ 127 8
+ 5 128
= 2432 2433
all 2434
spec 34 5 1412
spec 2435 51 2436
spec 2431 127 2437
+ 127 51
+ 5 2439
+ 142 51
+ 17 2441
= 2442 25
+ 1 142
= 143 2444
spec 15 127 1412
spec 2445 51 2446
refl 2440
law 2448
subst 2443 2439 2427 2447 2449
+ 2424 1
+ 17 143
= 2451 2452
= 174 2432
all 2454
spec 23 5 1412
spec 2455 127 2456
spec 2453 51 2457
subst 2426 2440 2428 2450 2458
subst 2426 2428 2420 2438 2459
s 2419
= 1 2425
+ 2419 0
s 2463
+ 2424 0
s 2465
= 2466 208
add0 2419
law 2468
refl 2464
law 2470
subst 2467 2463 2419 2469 2471
addS 2419 0
law 2473
subst 2426 2464 2461 2472 2474
refl 2423
law 2476
subst 2462 2423 2461 2475 2477
= 2287 208
spec 2445 5 2446
refl 2416
law 2481
subst 2479 150 2419 2480 2482
subst 2422 2461 2423 2478 2483
subst 2422 2423 2420 2460 2484
subst 2421 2416 2420 2485 2482
+ 127 1602
+ 51 17
+ 142 2488
= 2489 1
+ 51 150
+ 51 148
= 2492 283
refl 2491
law 2494
subst 2493 150 2419 2480 2495
+ 142 283
+ 51 143
= 2497 2498
+ 534 8
+ 5 1486
= 2500 2501
all 2502
spec 34 127 1412
spec 2503 51 2504
spec 2499 5 2505
subst 2490 2491 2420 2496 2506
= 2417 143
refl 2415
law 2509
subst 2508 6 1602 1625 2510
subst 2418 2487 2420 2507 2511
subst 2418 2420 2416 2486 2512
subst 2241 2415 2416 2513 1412
mp 2330 2414 2514
refl 5
law 2516
subst 500 5 2288 1412 2517
* 1 2287
* 5 2403
= 2520 1
* 1 17
* 1 142
+ 2522 2523
+ 1 2524
* 2403 5
= 1 2526
= 2526 1
+ 51 2424
* 2529 1
+ 127 534
+ 51 2531
* 2532 5
= 2533 1
* 2424 1
+ 55 2535
* 2531 5
+ 649 2537
= 2538 1
+ 1 2535
+ 5 2537
= 2541 8
= 2537 1
+ 70 1667
* 534 5
+ 163 2545
= 2546 1
+ 2522 1667
* 5 127
+ 2549 2545
+ 2549 1
= 2550 2551
* 1 534
= 1676 2553
spec 66 142 1412
spec 2554 1 2555
refl 2548
law 2557
subst 2552 1667 2523 2556 2558
+ 1 2545
= 2546 2560
* 1 127
= 315 2562
spec 66 17 1412
spec 2563 1 2564
refl 2544
law 2566
subst 2561 70 2522 2565 2567
subst 2547 2548 2524 2559 2568
* 2531 1
+ 315 1676
= 2570 2571
+ 142 5
* 2573 1
+ 1667 59
= 2574 2575
all 2576
spec 80 17 1412
spec 2577 142 2578
spec 2572 1 2579
subst 2543 2544 2524 2569 2580
refl 2540
law 2582
subst 2542 2535 2524 2581 2583
+ 1 2537
= 2538 2585
spec 56 1 1412
refl 2536
law 2588
subst 2586 55 1 2587 2589
subst 2539 2540 2525 2584 2590
* 2532 1
+ 55 2570
= 2592 2593
* 1602 1
+ 55 59
= 2595 2596
all 2597
spec 80 51 1412
spec 2598 2424 2599
spec 2594 1 2600
subst 2534 2536 2525 2591 2601
= 2526 64
= 2403 1
+ 2531 51
= 2605 1
+ 51 142
+ 17 2607
+ 127 283
+ 51 128
= 2609 2610
+ 142 8
+ 5 143
= 2612 2613
all 2614
spec 34 17 1412
spec 2615 51 2616
spec 2611 142 2617
+ 534 51
+ 127 2619
= 2620 128
+ 1 534
= 1486 2622
spec 15 142 1412
spec 2623 51 2624
refl 2442
law 2626
subst 2621 2441 2607 2625 2627
+ 2531 1
+ 127 1486
= 2629 2630
+ 2573 1
= 2632 2612
all 2633
spec 23 17 1412
spec 2634 142 2635
spec 2631 51 2636
subst 2606 2442 2608 2628 2637
subst 2606 2608 2529 2618 2638
s 2424
= 1 2605
+ 2531 0
s 2642
= 2643 208
add0 2424
law 2645
refl 2466
law 2647
subst 2644 2465 2424 2646 2648
addS 2424 0
law 2650
subst 2606 2466 2640 2649 2651
refl 2425
law 2653
subst 2641 2425 2640 2652 2654
= 2403 208
spec 2623 17 2624
refl 2287
law 2658
subst 2656 148 2424 2657 2659
subst 2604 2640 2425 2655 2660
subst 2604 2425 2529 2639 2661
refl 2288
law 2663
subst 2603 2287 2529 2662 2664
subst 2528 2530 2525 2602 2665
subst 2527 2288 2525 2666 2664
* 1 2529
* 5 2532
= 2669 1
* 1 2424
+ 52 2671
* 5 51
* 5 2531
+ 2673 2674
= 2675 1
+ 1 2671
+ 5 2674
= 2678 8
* 5 128
+ 2549 59
= 2680 2681
spec 74 1 1412
spec 73 17 2683
spec 2682 142 2684
refl 2677
law 2686
subst 2679 2671 2524 2685 2687
+ 1 2674
= 2675 2689
spec 53 1 1412
refl 2672
law 2692
subst 2690 52 1 2691 2693
subst 2676 2677 2525 2688 2694
* 5 283
+ 2673 59
= 2696 2697
spec 73 51 2683
spec 2698 2424 2699
subst 2670 2672 2525 2695 2700
= 2520 59
refl 2519
law 2703
subst 2702 2287 2529 2662 2704
subst 2521 2668 2525 2701 2705
subst 2521 2525 2288 2667 2706
= 1676 69
imp 2708 89
all 2709
imp 2710 89
imp 1680 2711
= 1687 69
imp 2713 89
all 2714
imp 2715 89
imp 1691 2716
all 2717
spec 918 127 1412
spec 2718 1 2719
spec 2712 2287 2720
imp 2401 1684
spec 2722 1 1412
mp 2286 2723 1412
mp 1675 2721 2724
subst 1684 2519 2288 2707 2725
subst 1684 2288 5 2518 2726
intro 2727
mp 2289 1412 1412
intro 2729
intro 2730
mp 2291 1412 2731
intro 2732
dne 2733
mp 2289 2728 2734
intro 2735
mp 2286 1412 1412
intro 2737
intro 2738
mp 2291 1412 2739
intro 2740
dne 2741
mp 2286 2736 2742
intro 2743
mp 2292 2744 1412
mp 1671 1412 2745
intro 2746
gen 2747
mp 2294 2515 2748
intro 2749
dne 2750
intro 2751
gen 2752
intro 2753
gen 2754
mp 2140 2249 2755
intro 2756
gen 2757
gen 2758
mp 1351 2099 2759
intro 2760
= 184 1530
imp 2762 89
all 2763
imp 2764 89
imp 2765 687
all 2766
all 2767
s 535
* 2769 5
s 2770
= 420 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 142
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 663 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 465 2771
imp 2797 89
all 2798
imp 2799 89
+ 2776 127
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 2808 89
imp 2768 2809
imp 2810 89
imp 2811 89
imp 663 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 119
imp 2796 2821
all 2822
all 2823
imp 1307 2824
all 2825
= 420 650
imp 2827 89
all 2828
imp 2829 89
+ 655 142
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
imp 690 2839
imp 2840 89
imp 2841 89
imp 663 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 714 119
imp 2850 2851
all 2852
all 2853
ind 1307
spec 715 1 1412
mp 714 2856 1412
subst 246 1 51 2857 1449
spec 715 5 1412
mp 2850 2859 1412
subst 2181 51 1 2858 2860
intro 2861
intro 2862
gen 2863
gen 2864
mp 2854 2855 2865
= 17 559
imp 2867 89
imp 1442 2868
imp 2869 89
imp 2870 89
all 2871
= 184 1747
imp 2873 89
all 2874
imp 2875 89
imp 2876 687
all 2877
all 2878
s 746
* 2880 5
s 2881
= 465 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 127
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2879 2896
imp 2897 89
imp 2898 89
imp 663 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
= 5 543
imp 2908 89
imp 1557 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2907 2914
spec 826 17 1412
spec 2915 5 2916
mp 2796 2917 1412
= 17 543
imp 2919 89
imp 1557 2920
imp 2921 89
imp 2922 89
all 2923
= 420 2882
imp 2925 89
all 2926
imp 2927 89
+ 2887 142
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 89
imp 2879 2937
imp 2938 89
imp 2939 89
imp 663 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 184 1785
imp 2949 89
all 2950
imp 2951 89
imp 2952 687
all 2953
all 2954
s 1530
* 2956 5
s 2957
= 465 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 127
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
imp 2971 89
imp 2955 2972
imp 2973 89
imp 2974 89
imp 663 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
* 535 1
= 5 2984
imp 2985 89
imp 2001 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2983 2991
spec 826 127 1412
spec 2992 5 2993
mp 2948 2994 1412
= 127 17
= 142 1
* 535 17
= 2998 1
= 1 127
mp 2919 1412 1412
intro 3001
intro 3002
mp 2921 1412 3003
intro 3004
dne 3005
refl 17
law 3007
subst 3000 17 543 3006 3008
= 2998 2984
= 1953 1749
imp 3011 89
all 3012
imp 3013 89
+ 1754 534
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 1746 3023
imp 3024 89
imp 3025 89
imp 663 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 2001 2181
imp 3034 3035
= 465 1787
imp 3037 89
all 3038
imp 3039 89
+ 1792 127
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 89
imp 1784 3049
imp 3050 89
imp 3051 89
imp 663 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 119
imp 1812 3061
all 3062
spec 3063 5 1412
spec 3036 1 3064
= 127 540
imp 3066 89
imp 1736 3067
mp 1736 1412 1412
intro 3069
intro 3070
mp 3068 1412 3071
intro 3072
dne 3073
mp 1736 3065 3074
mp 1557 1412 1412
intro 3076
intro 3077
mp 2921 1412 3078
intro 3079
dne 3080
mp 1557 3075 3081
refl 540
law 3083
subst 3010 5 1 3082 3084
subst 2999 543 17 3009 3085
mp 3066 1412 1412
intro 3087
intro 3088
mp 3068 1412 3089
intro 3090
dne 3091
subst 2997 540 17 3086 3092
mp 2996 1412 3093
intro 3094
gen 3095
mp 2924 2995 3096
intro 3097
dne 3098
mp 37 1412 3099
intro 3100
gen 3101
mp 2872 2918 3102
intro 3103
dne 3104
intro 3105
intro 3106
gen 3107
gen 3108
intro 3109
gen 3110
mp 2826 2866 3111
mp 1308 2761 3112
intro 3113
spec 92 5 1412
subst 323 5 1 1412 3115
intro 3116
gen 3117
gen 3118
mp 1279 3114 3119
intro 3120
= 17 208
imp 3122 89
all 3123
spec 938 5 1412
mp 428 3125 1412
= 17 58
imp 3127 89
imp 868 3128
imp 3129 89
imp 3130 89
all 3131
= 184 535
imp 3133 89
all 3134
imp 3135 89
imp 3136 687
all 3137
all 3138
* 384 5
s 3140
= 420 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 142
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3154 89
imp 3139 3155
imp 3156 89
imp 3157 89
imp 663 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
spec 826 1 1412
spec 825 5 3167
subst 2078 17 208 1412 1412
mp 3166 3168 3169
= 1667 127
imp 3171 89
all 3172
imp 3173 89
spec 3172 1 1412
* 142 5
= 3176 1
subst 3000 17 58 1412 3008
= 3176 64
refl 315
law 3180
subst 3179 127 6 1412 3181
subst 3177 58 17 3178 3182
mp 316 3175 3183
intro 3184
intro 3185
mp 3127 1412 1412
intro 3187
intro 3188
mp 3129 1412 3189
intro 3190
dne 3191
mp 3127 3186 3192
intro 3193
mp 868 1412 1412
intro 3195
intro 3196
mp 3129 1412 3197
intro 3198
dne 3199
mp 868 3194 3200
intro 3201
mp 3130 3202 1412
mp 3174 1412 3203
intro 3204
gen 3205
mp 3132 3170 3206
intro 3207
dne 3208
mp 319 1412 3209
intro 3210
gen 3211
mp 3124 3126 3212
intro 3213
dne 3214
intro 3215
intro 3216
gen 3217
gen 3218
mp 1276 3121 3219
intro 3220
imp 781 89
all 3222
imp 3223 89
imp 1271 3224
all 3225
imp 714 89
all 3227
imp 3228 89
ind 1271
spec 3227 51 1412
mp 911 3231 1412
intro 3232
mp 3229 3230 3233
imp 2820 89
all 3235
imp 3236 89
spec 3235 58 1412
* 535 127
s 3239
+ 3240 1
= 3241 2771
imp 3242 89
all 3243
imp 3244 89
+ 2776 3239
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 2768 3254
imp 3255 89
imp 3256 89
imp 663 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 816 3265
spec 1267 5 1412
spec 3266 1 3267
mp 868 3268 1412
mp 1265 3238 3269
intro 3270
mp 3237 1412 3271
intro 3272
gen 3273
mp 1270 1412 3274
intro 3275
dne 3276
intro 3277
gen 3278
mp 3226 3234 3279
mp 1272 3221 3280
intro 3281
* 535 142
s 3283
+ 3284 1
= 3285 2771
imp 3286 89
all 3287
imp 3288 89
+ 2776 3283
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 2768 3298
imp 3299 89
imp 3300 89
imp 663 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
* 746 534
s 3310
+ 3311 1
= 3312 2882
imp 3313 89
all 3314
imp 3315 89
+ 2887 3310
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
imp 3324 89
imp 2879 3325
imp 3326 89
imp 3327 89
imp 663 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 7 976
imp 3337 89
all 3338
imp 3339 89
* 1 976
+ 3341 5
= 745 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3340 3347
imp 3348 89
imp 3349 600
imp 2876 3350
all 3351
all 3352
imp 3353 89
imp 3324 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 1102 600
imp 2952 3362
all 3363
all 3364
imp 3365 89
imp 2971 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
* 379 17
= 1204 1173
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 1170 3380
imp 3381 89
imp 3382 600
imp 839 3383
all 3384
all 3385
imp 3386 89
imp 856 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
all 3395
all 3396
spec 1196 5 1412
spec 3397 1 3398
spec 1194 379 3399
spec 3374 3375 3400
* 1530 745
s 3402
+ 3403 1
= 3404 2958
imp 3405 89
all 3406
imp 3407 89
+ 2963 3402
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 89
imp 2955 3417
imp 3418 89
imp 3419 89
imp 663 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
s 1739
= 184 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 687
all 3434
all 3435
* 1747 782
s 3437
+ 3438 1
s 1747
* 3440 5
s 3441
= 3439 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 3437
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
imp 3455 89
imp 3436 3456
imp 3457 89
imp 3458 89
imp 663 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
= 127 656
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 654 3472
imp 3473 89
= 534 593
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 591 3479
imp 3480 89
= 534 679
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 677 3486
imp 3487 89
imp 3481 3488
imp 2952 3489
all 3490
all 3491
= 127 3409
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3408 3497
imp 3498 89
imp 3499 89
imp 3492 3500
imp 3501 89
imp 3502 89
imp 3474 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
spec 3465 5 1412
spec 3506 1 1412
* 51 127
s 3511
= 235 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 51
= 142 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
= 283 746
imp 3526 89
all 3527
imp 3528 89
= 283 1530
imp 3530 89
all 3531
imp 3532 89
* 51 142
s 3534
= 7 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 5
= 534 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
* 51 17
s 3549
= 7 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 5
= 127 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3548 3563
imp 3533 3564
spec 3352 0 1412
spec 3565 51 3566
spec 720 534 1412
mp 3529 3567 3568
mp 3525 3569 1412
mp 663 1412 3570
= 5 782
imp 3572 89
* 671 534
s 3574
= 670 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 668
= 745 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
+ 671 1
= 3589 1747
imp 3590 89
all 3591
imp 3592 89
= 385 1785
imp 3594 89
all 3595
imp 3596 89
* 384 745
s 3598
= 7 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 5
= 782 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
* 384 142
s 3613
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 534 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3612 3627
imp 3597 3628
imp 1180 3349
imp 3433 3630
all 3631
spec 3632 6 1412
spec 3629 58 3633
= 465 5
imp 3635 89
all 3636
imp 3637 89
= 385 6
imp 3639 89
all 3640
imp 3641 89
imp 3638 3642
spec 190 6 1412
spec 3643 782 3644
mp 1355 3645 1412
mp 3593 3634 3646
= 465 1204
imp 3648 89
all 3649
imp 3650 89
* 379 745
s 3652
= 7 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 5
= 782 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
+ 2053 1
= 3667 3599
imp 3668 89
all 3669
imp 3670 89
+ 3604 2052
= 782 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 3666 3679
imp 3651 3680
* 671 782
s 3682
= 670 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 668
= 1171 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
imp 1180 3696
imp 1743 3697
all 3698
spec 3699 5 1412
spec 3681 1 3700
mp 1355 3701 1412
all 3632
s 1777
= 184 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 1214
all 3709
all 3710
= 465 1785
imp 3712 89
all 3713
imp 3714 89
imp 641 3666
imp 3715 3716
imp 3711 3717
s 2002
= 184 3719
imp 3720 89
all 3721
imp 3722 89
* 183 1204
s 3724
= 7 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 5
= 1739 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
imp 3738 1180
imp 3723 3739
all 3740
all 3741
imp 3349 1180
imp 3433 3743
imp 3742 3744
all 3745
* 183 1739
s 3747
= 7 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 5
= 1777 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 1213
imp 1087 3762
all 3763
all 3764
imp 1102 1213
imp 1221 3766
imp 3765 3767
all 3768
all 3769
* 183 1777
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 2002 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
= 1739 1095
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 1093 3790
imp 3791 89
imp 3785 3792
imp 1087 3793
all 3794
all 3795
= 1171 1143
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 1141 3801
imp 3802 89
imp 3803 3738
imp 1221 3804
imp 3796 3805
all 3806
all 3807
all 3808
* 183 2002
s 3810
= 7 3811
imp 3812 89
all 3813
imp 3814 89
v n13
* 1 3811
+ 3817 5
= 3816 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3815 3823
imp 3824 89
imp 3825 1102
imp 1087 3826
all 3827
all 3828
imp 1228 3761
imp 1221 3830
imp 3829 3831
all 3832
all 3833
all 3834
all 3835
v n14
= 3837 1206
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 1203 3842
imp 3843 89
imp 3844 1102
imp 1087 3845
all 3846
all 3847
= 2002 1095
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 1093 3853
imp 3854 89
imp 1228 3855
imp 1221 3856
imp 3848 3857
all 3858
all 3859
all 3860
all 3861
all 3862
spec 1237 534 1412
spec 3863 142 3864
spec 3836 127 3865
spec 3809 17 3866
spec 3770 1530 3867
spec 3746 5 3868
spec 3718 1 3869
mp 3703 3870 1412
mp 2876 3871 1412
mp 600 3872 1412
mp 3349 3702 3873
mp 3588 3647 3874
intro 3875
= 25 1171
imp 3877 89
all 3878
imp 3879 89
imp 2181 89
imp 3881 3638
imp 136 3882
spec 225 5 1412
spec 3883 782 3884
= 465 6
imp 3886 89
all 3887
imp 3888 89
imp 3889 136
spec 232 5 1412
spec 3890 782 3891
mp 2876 3892 1412
mp 3880 3885 3893
mp 3573 3894 1412
mp 1355 3876 3895
mp 686 1412 3896
intro 3897
* 6 17
s 3899
+ 3900 1
s 6
* 3902 142
s 3903
= 3901 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 3899
= 534 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
subst 500 5 782 1412 2517
+ 1787 1
s 1785
* 3920 142
s 3921
= 3919 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 1786
= 534 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
* 1747 127
s 3936
= 7 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 5
= 142 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
+ 1530 1
= 3951 3937
imp 3952 89
all 3953
imp 3954 89
+ 3942 782
= 142 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
+ 1747 1
* 1785 142
s 3965
= 3964 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 1171
= 534 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
= 7 3966
imp 3980 89
all 3981
imp 3982 89
+ 3971 5
= 534 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
= 782 1
imp 3991 3992
imp 3979 3993
* 3429 534
s 3995
= 184 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 17
= 745 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
= 7 3996
imp 4010 89
all 4011
imp 4012 89
+ 4001 5
= 745 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 119
imp 4009 4022
all 4023
= 184 3653
imp 4025 89
all 4026
imp 4027 89
+ 3658 17
= 782 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
imp 3666 119
imp 4036 4037
all 4038
all 4039
= 1171 622
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 620 4045
imp 4046 89
= 1171 634
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 633 4052
imp 4053 89
imp 4054 119
imp 4047 4055
all 4056
all 4057
all 4058
spec 647 127 1412
spec 4059 17 4060
spec 4040 782 4061
spec 4024 745 4062
spec 3994 1 4063
* 1747 534
s 4065
= 3951 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 782
= 745 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
= 3964 1747
imp 4080 89
all 4081
imp 4082 89
+ 1785 1
= 4084 1785
imp 4085 89
all 4086
imp 4087 89
* 1785 745
s 4089
= 7 4090
imp 4091 89
all 4092
imp 4093 89
* 1 4090
+ 4095 5
= 782 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4094 4101
imp 4102 89
imp 4103 3991
imp 4088 4104
spec 3632 782 1412
spec 4105 745 4106
spec 107 1530 1412
mp 4083 4107 4108
mp 4079 4109 1412
mp 3963 4064 4110
= 184 1016
imp 4112 89
all 4113
imp 4114 89
* 1 1016
+ 4116 17
= 534 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
subst 4124 5 782 1412 1412
mp 3950 4111 4125
subst 3935 745 1 4126 1412
subst 3917 782 5 3918 4127
mp 686 1412 4128
intro 4129
mp 3573 3898 4130
intro 4131
dne 4132
intro 4133
intro 4134
gen 4135
gen 4136
mp 2879 1412 4137
mp 3324 4138 1412
intro 4139
mp 3327 3571 4140
intro 4141
mp 3330 3510 4142
intro 4143
mp 3508 3509 4144
intro 4145
intro 4146
mp 3353 1412 1412
intro 4148
intro 4149
mp 3355 1412 4150
intro 4151
dne 4152
mp 3353 4147 4153
intro 4154
mp 3324 1412 1412
intro 4156
intro 4157
mp 3355 1412 4158
intro 4159
dne 4160
mp 3324 4155 4161
intro 4162
mp 3356 4163 1412
mp 3467 1412 4164
intro 4165
gen 4166
mp 3358 1412 4167
intro 4168
dne 4169
mp 3428 1412 4170
intro 4171
gen 4172
mp 3361 3401 4173
intro 4174
dne 4175
intro 4176
mp 856 1412 1412
intro 4178
intro 4179
mp 858 1412 4180
intro 4181
dne 4182
mp 856 4177 4183
intro 4184
mp 842 1412 1412
intro 4186
intro 4187
mp 858 1412 4188
intro 4189
dne 4190
mp 842 4185 4191
intro 4192
mp 859 1412 1412
intro 4194
intro 4195
mp 861 1412 4196
intro 4197
dne 4198
mp 859 4193 4199
intro 4200
mp 663 1412 1412
intro 4202
intro 4203
mp 861 1412 4204
intro 4205
dne 4206
mp 663 4201 4207
intro 4208
mp 862 4209 1412
mp 3336 1412 4210
intro 4211
gen 4212
mp 864 1412 4213
intro 4214
dne 4215
mp 3309 1412 4216
intro 4217
gen 4218
mp 867 1412 4219
intro 4220
dne 4221
intro 4222
gen 4223
gen 4224
mp 1268 3282 4225
intro 4226
* 379 782
s 4228
= 7 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 5
= 1171 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
imp 4242 89
all 4243
imp 1213 89
all 4245
imp 4246 89
= 1739 593
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 591 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
all 4257
spec 743 745 1412
spec 4258 534 4259
spec 4247 5 4260
= 184 4229
imp 4262 89
all 4263
imp 4264 89
+ 4234 17
= 1171 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
* 419 1171
s 4274
= 7 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 5
= 1204 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
= 184 979
imp 4289 89
all 4290
imp 4291 89
* 1 979
+ 4293 17
= 745 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
= 7 979
imp 4302 89
all 4303
imp 4304 89
+ 4293 5
= 745 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4305 4311
imp 4312 89
* 419 745
s 4314
= 184 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 17
= 782 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
= 7 4315
imp 4329 89
all 4330
imp 4331 89
+ 4320 5
= 782 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 4340 119
imp 4328 4341
* 535 782
s 4343
= 184 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 17
= 1171 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
= 7 4344
imp 4358 89
all 4359
imp 4360 89
+ 4349 5
= 1171 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 4369 119
imp 4357 4370
all 4371
* 379 1171
s 4373
= 184 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 17
= 1204 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
= 7 4374
imp 4388 89
all 4389
imp 4390 89
+ 4379 5
= 1204 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4391 4397
imp 4398 89
imp 4399 119
imp 4387 4400
all 4401
all 4402
= 1739 622
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 620 4408
imp 4409 89
= 1739 634
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 633 4415
imp 4416 89
imp 4417 119
imp 4410 4418
all 4419
all 4420
all 4421
spec 647 534 1412
spec 4422 142 4423
spec 4403 17 4424
spec 4372 1 4425
spec 4342 5 4426
= 465 142
imp 4428 89
all 4429
imp 4430 89
= 420 534
imp 4432 89
all 4433
imp 4434 89
imp 4288 4340
imp 4435 4436
imp 839 3739
all 4438
spec 4439 17 1412
spec 4437 1 4440
mp 4431 4441 1412
mp 4242 4442 1412
mp 4313 4427 4443
mp 4301 4444 1412
subst 4288 1 5 4445 1412
mp 4273 1412 4446
intro 4447
gen 4448
mp 4244 4261 4449
intro 4450
dne 4451
intro 4452
intro 4453
intro 4454
gen 4455
gen 4456
gen 4457
gen 4458
gen 4459
gen 4460
gen 4461
mp 1238 4227 4462
intro 4463
imp 963 243
imp 287 4465
all 4466
+ 534 17
+ 4468 1
= 4469 5
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4467 4474
imp 4475 89
imp 4476 89
imp 287 4477
imp 4478 89
imp 4479 89
all 4480
+ 745 127
+ 4482 1
= 4483 5
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 926 4488
imp 4489 89
imp 4490 89
imp 287 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 936 128 1412
spec 4496 5 4497
imp 1213 600
imp 786 4499
all 4500
all 4501
imp 4502 89
imp 1291 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 1180 1150
imp 839 4512
all 4513
all 4514
imp 4515 89
all 4516
= 8 534
imp 4518 89
all 4519
imp 4520 89
imp 4521 243
imp 287 4522
all 4523
+ 745 1
= 4525 5
imp 4526 89
all 4527
imp 4528 89
imp 1213 1150
imp 786 4530
all 4531
all 4532
imp 4533 89
all 4534
imp 4535 89
imp 4529 4536
imp 4524 4537
imp 287 4538
+ 782 1
= 4540 5
imp 4541 89
all 4542
imp 4543 89
imp 3738 1150
imp 1087 4545
all 4546
all 4547
imp 4548 89
all 4549
imp 4550 89
imp 4544 4551
imp 926 4552
imp 287 4553
all 4554
+ 1171 1
= 4556 5
imp 4557 89
all 4558
imp 4559 89
= 1777 1095
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 1093 4565
imp 4566 89
imp 4567 1150
imp 1087 4568
all 4569
all 4570
imp 4571 89
all 4572
imp 4573 89
imp 4560 4574
imp 926 4575
imp 287 4576
all 4577
all 4578
spec 1163 142 1412
spec 4579 127 4580
spec 4555 17 4581
spec 4539 1 4582
mp 287 4583 1412
mp 4467 4584 1412
= 1486 4468
imp 4586 89
all 4587
imp 4588 89
= 4525 4482
imp 4590 89
all 4591
imp 4592 89
imp 4487 4529
imp 4593 4594
= 4540 17
imp 4596 89
all 4597
imp 4598 89
imp 123 4544
imp 4599 4600
all 4601
spec 140 142 1412
spec 4602 2573 4603
spec 4595 1 4604
= 2573 2573
spec 4587 5 1412
refl 2573
law 4608
mp 4606 4607 4609
intro 4610
mp 4589 4605 4611
mp 4473 4612 1412
mp 1494 4585 4613
imp 3738 600
imp 1355 4615
all 4616
all 4617
imp 4618 89
imp 2196 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 420 3240
imp 4628 89
all 4629
imp 4630 89
* 1 3240
+ 4632 142
= 5 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
= 142 3342
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 3340 4645
imp 4646 89
= 127 3342
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 3340 4652
imp 4653 89
imp 4647 4654
imp 786 4655
all 4656
all 4657
imp 4658 89
imp 4640 4659
imp 4660 89
imp 4661 89
all 4662
imp 4521 495
imp 287 4664
all 4665
= 8 745
imp 4667 89
all 4668
imp 4669 89
imp 4670 1073
imp 287 4671
all 4672
* 746 142
s 4674
= 184 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 17
= 5 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
= 534 1095
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 1093 4693
imp 4694 89
imp 4695 1109
imp 1355 4696
all 4697
all 4698
imp 4699 89
imp 4688 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 923 4705
imp 4673 4706
imp 1069 4707
imp 923 967
imp 287 4709
all 4710
= 5 4294
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4292 4716
imp 4717 89
= 745 1173
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 1170 4723
imp 4724 89
= 127 1173
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 1170 4730
imp 4731 89
imp 4725 4732
imp 1087 4733
all 4734
all 4735
imp 4736 89
imp 4718 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 963 4742
imp 4711 4743
imp 959 4744
all 4745
spec 1125 1 1412
spec 1124 5 4747
spec 4746 127 4748
spec 4708 17 4749
mp 428 4750 1412
mp 4666 4751 1412
= 4483 17
imp 4753 89
all 4754
imp 4755 89
= 128 4482
imp 4757 89
all 4758
imp 4759 89
+ 782 142
= 143 4761
imp 4762 89
all 4763
imp 4764 89
+ 4761 1
= 4766 5
imp 4767 89
all 4768
imp 4769 89
imp 4770 1135
imp 4765 4771
spec 1497 4468 1498
spec 4772 5 4773
+ 17 534
= 4775 4468
spec 4758 534 1412
+ 1 127
= 128 4778
spec 15 17 1412
spec 4779 534 4780
mp 4776 4777 4781
intro 4782
mp 4760 4774 4783
mp 4756 4784 1412
mp 132 4752 4785
+ 746 1
= 4787 1532
imp 4788 89
all 4789
imp 4790 89
+ 1537 745
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 3761 600
imp 1526 4800
all 4801
all 4802
imp 4803 89
imp 4799 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
spec 4810 1 1412
imp 1213 4654
imp 786 4814
all 4815
all 4816
imp 4817 89
imp 4640 4818
imp 4819 89
spec 4622 17 1412
mp 4640 1412 1412
= 465 1171
imp 4823 89
all 4824
imp 4825 89
= 534 3659
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 3657 4831
imp 4832 89
= 142 3659
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 3657 4838
imp 4839 89
imp 4833 4840
imp 4826 4841
= 534 1173
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 1170 4847
imp 4848 89
imp 4725 4849
imp 1526 4850
all 4851
spec 4852 5 1412
spec 4842 1 4853
mp 786 4854 1412
* 379 1204
s 4856
= 7 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 5
= 1739 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
imp 4870 4833
imp 4826 4871
imp 3761 4725
imp 1526 4873
all 4874
spec 4875 5 1412
spec 4872 1 4876
mp 786 4877 1412
mp 1213 4878 1412
mp 4647 4855 4879
intro 4880
intro 4881
gen 4882
gen 4883
mp 4817 4822 4884
intro 4885
mp 4820 4821 4886
intro 4887
mp 4624 4813 4888
intro 4889
intro 4890
mp 4658 1412 1412
intro 4892
intro 4893
mp 4660 1412 4894
intro 4895
dne 4896
mp 4658 4891 4897
intro 4898
intro 4822
intro 4900
mp 4660 1412 4901
intro 4902
dne 4903
mp 4640 4899 4904
intro 4905
mp 4661 4906 1412
mp 4812 1412 4907
intro 4908
gen 4909
mp 4663 4786 4910
intro 4911
dne 4912
mp 4627 1412 4913
intro 4914
gen 4915
mp 4517 4614 4916
intro 4917
dne 4918
intro 4919
mp 4473 1412 1412
intro 4921
intro 4922
mp 4475 1412 4923
intro 4924
dne 4925
mp 4473 4920 4926
intro 4927
mp 4467 1412 1412
intro 4929
intro 4930
mp 4475 1412 4931
intro 4932
dne 4933
mp 4467 4928 4934
intro 4935
mp 4476 1412 1412
intro 4937
intro 4938
mp 4478 1412 4939
intro 4940
dne 4941
mp 4476 4936 4942
intro 4943
mp 287 1412 1412
intro 4945
intro 4946
mp 4478 1412 4947
intro 4948
dne 4949
mp 287 4944 4950
intro 4951
mp 4479 4952 1412
mp 4511 1412 4953
intro 4954
gen 4955
mp 4481 4498 4956
intro 4957
dne 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 1197 4464 4963
intro 4964
= 184 142
imp 4966 89
all 4967
imp 4968 89
imp 1180 4654
imp 4969 4970
all 4971
all 4972
imp 4973 89
all 4974
imp 4975 89
imp 923 4976
all 4977
= 25 17
imp 4979 89
all 4980
imp 4981 89
spec 4977 5 1412
spec 107 5 1412
mp 4982 4983 4984
intro 4985
= 184 419
imp 4987 89
all 4988
imp 4989 89
imp 4990 4970
all 4991
all 4992
imp 4993 89
all 4994
imp 4995 89
imp 1014 4996
imp 4977 4997
all 4998
= 2 17
imp 5000 89
all 5001
imp 5002 89
imp 667 1151
all 5004
all 5005
imp 5006 89
all 5007
imp 5008 89
imp 5003 5009
ind 4977
= 0 593
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 591 5016
imp 5017 89
imp 3349 5018
imp 667 5019
all 5020
all 5021
spec 5007 0 1412
= 184 17
imp 5024 89
all 5025
imp 5026 89
spec 196 5 1412
= 465 0
imp 5029 89
all 5030
imp 5031 89
imp 112 3638
imp 5032 5033
= 420 17
imp 5035 89
all 5036
imp 5037 89
= 420 5
imp 5039 89
all 5040
imp 5041 89
imp 123 5042
imp 5038 5043
all 5044
spec 140 6 1412
spec 5045 0 5046
spec 5034 5 5047
mp 667 5048 1412
spec 112 5 1412
mp 5003 5049 5050
mp 5027 5028 5051
intro 5052
dne 5053
intro 5054
intro 5055
gen 5056
gen 5057
mp 5022 5023 5058
intro 5059
intro 5060
mp 5010 5011 5061
mp 923 1412 1412
imp 1213 1109
imp 3136 5064
all 5065
all 5066
imp 5067 89
all 5068
imp 5069 89
imp 3666 89
all 5071
imp 1180 89
all 5073
imp 5074 89
= 1204 593
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 591 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
all 5085
spec 743 534 1412
spec 5086 142 5087
spec 5075 5 5088
imp 3738 4732
imp 750 5090
all 5091
all 5092
imp 5093 89
all 5094
imp 5095 89
* 419 534
s 5097
= 184 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 17
= 5 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 4849 4732
imp 839 5112
all 5113
all 5114
imp 5115 89
imp 5111 5116
imp 5117 89
imp 5118 89
all 5119
= 59 745
imp 5121 89
all 5122
imp 5123 89
imp 4521 5124
imp 287 5125
all 5126
* 535 745
s 5128
= 184 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 17
= 5 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
= 745 1206
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 1203 5147
imp 5148 89
= 127 1206
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 1203 5154
imp 5155 89
imp 5149 5156
imp 786 5157
all 5158
all 5159
imp 5160 89
imp 5142 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 4521 5166
imp 5127 5167
imp 1705 5168
= 283 745
imp 5170 89
all 5171
imp 5172 89
= 59 782
imp 5174 89
all 5175
imp 5176 89
imp 923 5177
imp 287 5178
all 5179
= 5 4266
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 4265 5185
imp 5186 89
= 782 3731
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 3729 5192
imp 5193 89
= 127 3731
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 3729 5199
imp 5200 89
imp 5194 5201
imp 1087 5202
all 5203
all 5204
imp 5205 89
imp 5187 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 4670 5211
imp 5180 5212
imp 5173 5213
all 5214
= 1171 1095
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 1093 5220
imp 5221 89
imp 5222 1109
imp 1087 5223
all 5224
all 5225
imp 5226 89
imp 1083 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 923 5232
imp 1076 5233
imp 1069 5234
all 5235
all 5236
spec 1125 5 1412
spec 5237 127 5238
spec 5215 17 5239
spec 5169 1 5240
mp 959 5241 1412
= 8 782
imp 5243 89
all 5244
imp 5245 89
imp 5246 5124
imp 287 5247
spec 5248 1 1412
mp 287 5249 1412
= 143 745
imp 5251 89
all 5252
imp 5253 89
= 25 534
imp 5255 89
all 5256
imp 5257 89
imp 1494 123
imp 5258 5259
spec 140 1 1412
spec 139 127 5261
spec 5260 534 5262
mp 963 5263 1412
mp 5254 5264 1412
mp 4670 5250 5265
intro 5266
intro 5267
gen 5268
mp 970 5242 5269
= 4540 142
imp 5271 89
all 5272
imp 5273 89
imp 4560 123
imp 3880 5275
spec 139 745 5261
spec 5276 127 5277
* 419 782
s 5279
= 7 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 5
= 1171 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
= 8 1171
imp 5294 89
all 5295
imp 5296 89
imp 5293 5297
= 8 1204
imp 5299 89
all 5300
imp 5301 89
imp 1213 5302
all 5303
= 8 1739
imp 5305 89
all 5306
imp 5307 89
imp 4254 5308
all 5309
all 5310
spec 1130 745 1412
spec 5311 534 5312
spec 5304 17 5313
spec 5298 1 5314
mp 3666 5315 1412
mp 5246 5278 5316
mp 5274 5317 1412
mp 963 5270 5318
imp 3761 5156
imp 2765 5320
all 5321
all 5322
imp 5323 89
all 5324
imp 5325 89
spec 5324 1 1412
= 5 534
imp 5328 89
= 465 782
imp 5330 89
all 5331
imp 5332 89
= 745 4392
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 4391 5338
imp 5339 89
= 142 4392
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 4391 5345
imp 5346 89
imp 5340 5347
imp 5333 5348
= 534 3731
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 3729 5354
imp 5355 89
imp 5194 5356
imp 1355 5357
all 5358
spec 5359 5 1412
spec 5349 1 5360
mp 839 5361 1412
* 379 1739
s 5363
= 7 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 5
= 1777 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
imp 5377 5340
imp 5333 5378
imp 3785 5194
imp 1355 5380
all 5381
spec 5382 5 1412
spec 5379 1 5383
mp 839 5384 1412
mp 3738 5385 1412
mp 4849 5362 5386
intro 5387
= 25 745
imp 5389 89
all 5390
imp 5391 89
spec 3883 534 3884
spec 3890 534 3891
mp 750 5394 1412
mp 5392 5393 5395
mp 5329 5396 1412
mp 839 5388 5397
mp 4732 1412 5398
intro 5399
* 6 1171
s 5401
= 184 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 17
= 142 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
subst 500 5 534 1412 2517
* 746 1204
s 5417
= 7 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 5
= 1739 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
* 1530 1171
s 5432
= 7 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 5
= 142 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
= 420 5418
imp 5447 89
all 5448
imp 5449 89
+ 5423 142
= 1739 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5450 5456
imp 5457 89
* 1530 1739
s 5459
= 1953 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 534
= 1777 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
= 7 5460
imp 5474 89
all 5475
imp 5476 89
+ 5465 5
= 1777 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 5485 2997
imp 5473 5486
* 1747 1777
s 5488
= 184 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 17
= 2002 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
= 7 5489
imp 5503 89
all 5504
imp 5505 89
+ 5494 5
= 2002 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 119
imp 5502 5515
all 5516
* 379 2002
s 5518
= 184 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 17
= 3816 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
= 7 5519
imp 5533 89
all 5534
imp 5535 89
+ 5524 5
= 3816 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 119
imp 5532 5545
all 5546
all 5547
= 3837 622
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 620 5553
imp 5554 89
= 3837 634
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 633 5560
imp 5561 89
imp 5562 119
imp 5555 5563
all 5564
all 5565
all 5566
spec 647 1204 1412
spec 5567 1171 5568
spec 5548 534 5569
spec 5517 127 5570
spec 5487 1 5571
mp 5458 5572 1412
mp 5431 5573 1412
subst 5446 127 1 5574 1412
intro 5575
* 6 1739
s 5577
= 184 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 17
= 1777 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
= 1 745
refl 534
law 5593
subst 5592 534 5 5416 5594
subst 5591 5 534 5595 1412
mp 5431 5576 5596
subst 5415 534 5 5416 5597
mp 4732 1412 5598
intro 5599
mp 5329 5400 5600
intro 5601
dne 5602
intro 5603
intro 5604
gen 5605
gen 5606
mp 5093 5327 5607
intro 5608
intro 5609
mp 5115 1412 1412
intro 5611
intro 5612
mp 5117 1412 5613
intro 5614
dne 5615
mp 5115 5610 5616
intro 5617
mp 5111 1412 1412
intro 5619
intro 5620
mp 5117 1412 5621
intro 5622
dne 5623
mp 5111 5618 5624
intro 5625
mp 5118 5626 1412
mp 5326 1412 5627
intro 5628
gen 5629
mp 5120 5319 5630
intro 5631
dne 5632
mp 5096 1412 5633
intro 5634
gen 5635
mp 5072 5089 5636
intro 5637
dne 5638
mp 5070 1412 5639
intro 5640
gen 5641
mp 4975 5063 5642
intro 5643
dne 5644
intro 5645
= 25 183
imp 5647 89
all 5648
imp 5649 89
imp 201 123
imp 5650 5651
spec 139 208 5261
spec 5652 17 5653
spec 117 1 1412
mp 117 5654 5655
mp 1014 5656 1412
mp 923 5646 5657
intro 5658
intro 5659
gen 5660
mp 4999 5062 5661
mp 4978 4986 5662
intro 5663
intro 5664
intro 5665
gen 5666
gen 5667
gen 5668
gen 5669
mp 1164 4965 5670
intro 5671
mp 597 1412 1412
intro 5673
intro 5674
mp 599 1412 5675
intro 5676
dne 5677
+ 5 592
= 5679 142
spec 5256 592 1412
* 5 616
+ 17 5682
= 5683 1
= 1 534
refl 142
law 5686
subst 5685 142 593 1412 5687
spec 1604 592 1605
subst 5684 593 142 5688 5689
mp 5680 5681 5690
intro 5691
mp 5258 1412 5692
intro 5693
gen 5694
mp 596 5678 5695
intro 5696
dne 5697
intro 5698
gen 5699
gen 5700
gen 5701
gen 5702
mp 1131 5672 5703
intro 5704
= 7 142
imp 5706 89
all 5707
imp 5708 89
* 6 534
s 5710
* 5711 1
* 5098 17
s 5713
= 5712 5714
imp 5715 89
all 5716
imp 5717 89
imp 5709 5718
all 5719
imp 5720 89
all 5721
imp 219 967
imp 287 5723
all 5724
* 6 745
s 5726
* 5727 1
* 3653 17
s 5729
= 5728 5730
imp 5731 89
all 5732
imp 5733 89
imp 1014 5734
all 5735
imp 5736 89
all 5737
imp 5738 89
imp 5725 5739
imp 959 5740
spec 1031 17 1412
spec 5741 5 5742
mp 1069 5743 1412
mp 1076 5744 1412
= 465 5098
imp 5746 89
all 5747
imp 5748 89
+ 5103 127
= 5 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 1180 4732
imp 839 5758
all 5759
all 5760
imp 5761 89
imp 5757 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
* 616 5
s 5768
* 615 534
+ 5770 17
* 5769 5771
+ 534 5772
= 5773 622
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 620 5778
imp 5779 89
* 5129 127
s 5781
* 5128 782
+ 5783 142
* 5782 5784
+ 782 5785
= 5786 1095
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 1093 5791
imp 5792 89
imp 1102 5793
imp 1087 5794
all 5795
all 5796
imp 5797 89
imp 5780 5798
imp 5799 89
s 601
* 586 142
+ 5802 5
* 5801 5803
+ 142 5804
spec 5765 5805 1412
= 25 615
imp 5807 89
all 5808
imp 5809 89
imp 136 3889
spec 190 5 1412
spec 5811 586 5812
= 143 615
imp 5814 89
all 5815
imp 5816 89
= 25 142
imp 5818 89
all 5819
imp 5820 89
= 128 534
imp 5822 89
all 5823
imp 5824 89
imp 1494 136
imp 5825 5826
all 1485
spec 140 5 1412
spec 5828 127 5829
spec 5827 586 5830
mp 5821 5831 1412
+ 3534 1
= 5833 615
imp 5834 89
all 5835
imp 5836 89
= 143 3534
imp 5838 89
all 5839
imp 5840 89
* 51 534
= 1486 5842
imp 5843 89
all 5844
imp 5845 89
+ 5842 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
imp 5851 1494
imp 5846 5852
= 4525 17
imp 5854 89
all 5855
imp 5856 89
imp 123 4529
imp 5857 5858
all 5859
spec 140 127 1412
spec 5860 3511 5861
spec 5853 586 5862
= 127 3511
imp 2997 1494
spec 125 127 1412
spec 5865 3511 5866
= 1 3534
spec 56 127 1412
refl 3511
law 5870
subst 5868 3511 127 5869 5871
mp 5864 5867 5872
mp 5841 5863 5873
= 143 142
imp 5875 89
all 5876
imp 5877 89
= 283 379
imp 5879 89
all 5880
imp 5881 89
= 283 419
imp 5883 89
all 5884
imp 5885 89
= 5847 540
imp 5887 89
all 5888
imp 5889 89
imp 1494 5890
imp 5886 5891
= 283 535
imp 5893 89
all 5894
imp 5895 89
+ 3549 1
= 5897 790
imp 5898 89
all 5899
imp 5900 89
imp 123 5901
imp 5896 5902
all 5903
= 5897 163
imp 5905 89
all 5906
imp 5907 89
imp 123 5908
imp 1069 5909
all 5910
all 5911
spec 172 51 1412
spec 5912 183 5913
spec 5904 127 5914
spec 5892 127 5915
spec 720 17 1412
mp 5882 5916 5917
spec 107 127 1412
mp 5878 5918 5919
mp 5837 5874 5920
mp 5817 5832 5921
mp 5810 5813 5922
mp 620 1412 5923
* 1 5803
+ 5925 142
* 5926 587
+ 5927 5
= 5805 5928
spec 5775 5926 1412
s 1046
* 5931 5771
+ 534 5932
* 1 5771
+ 5934 534
* 5935 616
+ 5936 17
= 5933 5937
* 5098 1
s 5939
* 5097 745
+ 5941 5
* 5940 5942
+ 745 5943
* 1 5942
+ 5945 745
* 5946 5098
+ 5947 5
= 5944 5948
all 5949
* 5129 1
s 5951
* 5128 17
+ 5953 5
* 5952 5954
+ 17 5955
* 1 5954
+ 5957 17
* 5958 5129
+ 5959 5
= 5956 5960
all 5961
all 5962
spec 1044 586 1412
spec 5963 142 5964
spec 5950 5 5965
spec 5938 1 5966
mp 5929 5930 5967
intro 5968
mp 5777 5924 5969
intro 5970
mp 5780 1412 5971
* 1089 1
= 5973 5785
imp 5974 89
all 5975
imp 5976 89
* 4229 1
= 5978 5
imp 5979 89
all 5980
imp 5981 89
+ 1171 5
= 5983 4266
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 4265 5988
imp 5989 89
imp 5982 5990
imp 4273 5991
+ 5941 127
* 5714 5993
= 184 4275
imp 5995 89
all 5996
imp 5997 89
+ 4280 17
= 1204 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
* 4275 1
= 6007 5
imp 6008 89
all 6009
imp 6010 89
+ 1204 5
= 6012 5999
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 5998 6017
imp 6018 89
imp 6011 6019
imp 6006 6020
all 6021
= 184 4857
imp 6023 89
all 6024
imp 6025 89
+ 4862 17
= 1739 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6026 6032
imp 6033 89
* 4857 1
= 6035 5
imp 6036 89
all 6037
imp 6038 89
+ 1739 5
= 6040 6027
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6026 6045
imp 6046 89
imp 6039 6047
imp 6034 6048
all 6049
all 6050
= 1777 622
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 620 6056
imp 6057 89
+ 1777 5
= 6059 622
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 620 6064
imp 6065 89
imp 1050 6066
imp 6058 6067
all 6068
all 6069
all 6070
spec 1064 745 1412
spec 6071 534 6072
spec 6051 5 6073
spec 6022 1 6074
spec 5992 5994 6075
mp 1102 6076 1412
= 5973 5782
imp 6078 89
all 6079
imp 6080 89
* 746 782
s 6082
* 6083 142
s 6084
= 5978 6085
imp 6086 89
all 6087
imp 6088 89
* 6085 5
= 5978 6090
imp 6091 89
all 6092
imp 6093 89
imp 6089 6094
= 6007 17
imp 6096 89
all 6097
imp 6098 89
= 6007 69
imp 6100 89
all 6101
imp 6102 89
imp 6099 6103
all 6104
spec 918 5711 1412
spec 6105 5714 6106
spec 6095 5993 6107
= 7 745
imp 6109 89
all 6110
imp 6111 89
* 6 782
s 6113
* 6114 1
= 6115 6085
imp 6116 89
all 6117
imp 6118 89
imp 6112 6119
spec 6120 5 1412
mp 1087 6121 1412
mp 6081 6108 6122
mp 5977 6077 6123
intro 6124
intro 6125
gen 6126
gen 6127
mp 5797 5972 6128
intro 6129
mp 5800 5806 6130
intro 6131
mp 5767 1412 6132
intro 6133
gen 6134
mp 5722 5745 6135
intro 6136
dne 6137
intro 6138
intro 6139
intro 6140
gen 6141
gen 6142
gen 6143
gen 6144
mp 1126 5705 6145
intro 6146
mp 620 1412 1412
intro 6148
intro 6149
mp 628 1412 6150
intro 6151
dne 6152
mp 620 1412 6153
mp 626 1412 1412
intro 6155
intro 6156
mp 628 1412 6157
intro 6158
dne 6159
+ 745 17
= 6161 5750
imp 6162 89
all 6163
imp 6164 89
= 5939 17
imp 6166 89
all 6167
+ 5134 142
= 1847 6169
imp 6170 89
all 6171
imp 6172 89
* 8 5098
+ 6174 127
= 6161 6175
spec 6171 8 1412
* 18 5129
+ 6178 142
= 4778 6179
* 5 5098
+ 6181 127
= 1 782
refl 745
law 6184
subst 6183 745 6182 1412 6185
* 17 5129
+ 6187 142
+ 6188 1
= 6189 6179
* 5129 5
= 1 6191
refl 5939
law 6193
subst 6192 5939 17 1412 6194
subst 3000 17 5939 6195 3008
+ 6188 6191
= 6197 1
* 142 534
* 1 6199
* 5 6199
* 5 534
+ 6202 127
+ 6201 6203
+ 5 6204
+ 2553 6205
+ 6200 6206
+ 1 6207
= 1 6179
= 6179 1
+ 6201 6202
+ 5 6211
+ 2553 6212
+ 6200 6213
+ 1 6214
+ 6215 127
* 534 745
* 5 6217
* 5 745
* 17 6217
* 17 745
+ 6220 6221
+ 17 6222
+ 6219 6223
+ 6218 6224
+ 5 6225
+ 6226 142
= 6227 1
+ 6214 127
+ 1 6229
+ 6225 142
+ 5 6231
= 6232 8
= 6231 1
+ 6213 127
+ 6200 6235
+ 6224 142
+ 6218 6237
+ 6218 1
= 6238 6239
= 6237 1
+ 6212 127
+ 2553 6242
+ 6223 142
+ 6219 6244
+ 6219 1
= 6245 6246
= 6244 1
+ 6211 127
+ 5 6249
+ 6222 142
+ 17 6251
= 6252 25
+ 6222 1
+ 6221 1
+ 6220 6255
= 6254 6256
* 745 782
* 127 6258
+ 6259 5
+ 6260 1
+ 6259 8
= 6261 6262
all 6263
spec 23 6201 1412
spec 6264 6202 6265
spec 6257 127 6266
refl 6250
law 6268
subst 6253 6249 6204 6267 6269
+ 6223 1
+ 17 6254
= 6271 6272
spec 2455 6211 2456
spec 6273 127 6274
subst 6248 6250 6205 6270 6275
refl 6243
law 6277
subst 6247 6242 6205 6276 6278
+ 6224 1
+ 6219 6271
= 6280 6281
* 17 782
+ 6283 5
+ 6284 1
+ 6283 8
= 6285 6286
all 6287
spec 23 2553 1412
spec 6288 6212 6289
spec 6282 127 6290
subst 6241 6243 6206 6279 6291
refl 6236
law 6293
subst 6240 6235 6206 6292 6294
+ 6225 1
+ 6218 6280
= 6296 6297
* 17 6258
+ 6299 5
+ 6300 1
+ 6299 8
= 6301 6302
all 6303
spec 23 6200 1412
spec 6304 6213 6305
spec 6298 127 6306
subst 6234 6236 6207 6295 6307
refl 6230
law 6309
subst 6233 6229 6207 6308 6310
+ 6226 1
+ 5 6296
= 6312 6313
spec 23 1 1412
spec 22 6214 6315
spec 6314 127 6316
subst 6228 6230 6208 6311 6317
= 6179 2444
= 6178 1
+ 6199 534
+ 51 6321
* 13 6322
+ 5 17
+ 6217 745
+ 51 6325
* 6324 6326
= 6327 1
+ 6200 2553
+ 1 6329
+ 6330 6212
+ 6218 6219
+ 5 6332
+ 6333 6223
= 6334 1
+ 6329 6212
+ 1 6336
+ 6332 6223
+ 5 6338
= 6339 8
+ 6332 1
+ 6218 6246
= 6341 6342
spec 6304 2553 6305
spec 6343 6212 6344
refl 6337
law 6346
subst 6340 6336 6214 6345 6347
+ 6333 1
+ 5 6341
= 6349 6350
spec 22 6329 6315
spec 6351 6212 6352
subst 6335 6337 6215 6348 6353
* 1 6322
* 5 6322
+ 6355 6356
* 5 6326
* 17 6326
+ 6358 6359
= 6360 1
+ 6330 6356
+ 6333 6359
= 6363 6349
= 6359 1
* 5 6321
+ 2673 6366
* 17 51
* 17 6325
+ 6368 6369
= 6370 1
+ 5 6366
+ 17 6369
= 6373 25
+ 6217 1
* 17 6375
+ 6220 70
= 6376 6377
* 127 8
+ 163 315
= 6379 6380
all 6381
spec 74 5 1412
spec 6382 6199 6383
spec 6378 534 6384
refl 6372
law 6386
subst 6374 6366 6211 6385 6387
+ 1 6369
= 6370 6389
spec 53 5 1412
refl 6367
law 6392
subst 6390 2673 5 6391 6393
subst 6371 6372 6212 6388 6394
* 17 283
+ 6368 70
= 6396 6397
spec 6382 51 6383
spec 6398 6321 6399
subst 6365 6367 6212 6395 6400
refl 6362
law 6402
subst 6364 6356 6212 6401 6403
+ 1 6359
= 6360 6405
= 6358 1
* 1 6321
+ 52 6408
* 5 6325
+ 2673 6410
= 6411 1
+ 1 6408
+ 5 6410
= 6414 8
* 5 6375
+ 6218 59
= 6416 6417
spec 73 6199 2683
spec 6418 534 6419
refl 6413
law 6421
subst 6415 6408 6329 6420 6422
+ 1 6410
= 6411 6424
refl 6409
law 6426
subst 6425 52 1 2691 6427
subst 6412 6413 6330 6423 6428
spec 2698 6321 2699
subst 6407 6409 6330 6429 6430
refl 6357
law 6432
subst 6406 6355 6330 6431 6433
subst 6361 6362 6331 6404 6434
* 6324 1
+ 59 70
= 6436 6437
spec 80 1 1412
spec 79 5 6439
spec 6438 6322 6440
subst 6328 6357 6331 6435 6441
subst 6328 6331 6215 6354 6442
* 13 5098
* 6324 5129
= 6445 6436
= 5129 1
+ 6321 51
+ 6325 51
= 6449 1
+ 51 534
+ 6199 6451
+ 6217 283
+ 51 6375
= 6453 6454
+ 6258 8
+ 6258 1
+ 5 6457
= 6456 6458
all 6459
spec 34 6199 1412
spec 6460 51 6461
spec 6455 534 6462
+ 6199 2619
+ 745 51
+ 6217 6465
= 6466 6375
+ 1 745
= 4525 6468
spec 15 534 1412
spec 6469 51 6470
refl 6464
law 6472
subst 6467 2619 6451 6471 6473
+ 6325 1
+ 6217 4525
= 6475 6476
+ 6258 5
+ 6478 1
= 6479 6456
all 6480
spec 23 6199 1412
spec 6481 534 6482
spec 6477 51 6483
subst 6450 6464 6452 6474 6484
subst 6450 6452 6322 6463 6485
s 6321
= 1 6449
+ 6321 0
s 6489
+ 6325 0
s 6491
= 6492 208
add0 6321
law 6494
refl 6490
law 6496
subst 6493 6489 6321 6495 6497
addS 6321 0
law 6499
subst 6450 6490 6487 6498 6500
refl 6448
law 6502
subst 6488 6448 6487 6501 6503
= 5129 208
= 5128 1
* 2607 534
* 6451 745
= 6508 1
+ 534 6199
spec 6469 6199 6470
+ 5842 6199
* 51 745
+ 6513 6217
+ 1 6217
= 6514 6515
spec 56 534 1412
refl 6512
law 6518
subst 6516 5842 534 6517 6519
* 6451 1
+ 55 1676
= 6521 6522
spec 2598 142 2599
spec 6523 534 6524
subst 6509 6512 6510 6520 6525
subst 6509 6510 6321 6511 6526
* 1 745
= 5128 6528
= 535 1
= 1 2619
= 2619 1
+ 142 0
s 6533
= 2150 208
add0 142
law 6536
refl 6534
law 6538
subst 6535 6533 142 6537 6539
addS 142 0
law 6541
subst 6532 6534 419 6540 6542
refl 2441
law 6544
subst 6531 2441 419 6543 6545
subst 6530 2441 2607 2625 6546
refl 5097
law 6548
subst 6529 419 2607 6547 6549
subst 6506 6507 6321 6527 6550
refl 5098
law 6552
subst 6505 5097 6321 6551 6553
subst 6447 6487 6448 6504 6554
subst 6447 6448 6322 6486 6555
refl 6444
law 6557
subst 6446 5098 6322 6556 6558
= 6178 5134
spec 1604 1 1605
refl 6174
law 6562
subst 6560 8 13 6561 6563
subst 6320 6444 6323 6559 6564
subst 6320 6323 6215 6443 6565
refl 6175
law 6567
subst 6319 6174 6215 6566 6568
subst 6210 6216 6208 6318 6569
subst 6209 6175 6208 6570 6568
+ 6205 6330
+ 6221 142
+ 6220 6573
+ 17 6574
+ 6575 6333
= 6576 1
+ 2553 6204
+ 6200 6578
+ 1 6579
+ 5 6580
+ 6219 6574
+ 6218 6582
+ 5 6583
+ 17 6584
= 6585 1
+ 5 6579
+ 1 6587
+ 17 6583
+ 5 6589
= 6590 8
= 6589 1
+ 5 6578
+ 6200 6593
+ 17 6582
+ 6218 6595
= 6596 6239
+ 17 6246
+ 6219 25
= 6598 6599
spec 2435 2553 2436
spec 6600 6204 6601
refl 6594
law 6603
subst 6597 6593 6206 6602 6604
+ 17 6239
+ 6218 25
= 6606 6607
spec 2435 6200 2436
spec 6608 6578 6609
subst 6592 6594 6207 6605 6610
refl 6588
law 6612
subst 6591 6587 6207 6611 6613
spec 2435 1 2436
spec 32 6579 6615
subst 6586 6588 6208 6614 6616
+ 6204 6330
+ 5 6618
+ 6574 6333
+ 17 6620
= 6621 25
= 6620 1
+ 2553 6203
+ 6200 6624
+ 1 6625
+ 6201 6626
+ 6219 6573
+ 6218 6628
+ 5 6629
+ 6220 6630
= 6631 1
+ 6201 6625
+ 1 6633
+ 6220 6629
+ 5 6635
= 6636 8
= 6635 1
+ 6201 6624
+ 6200 6639
+ 6220 6628
+ 6218 6641
= 6642 6239
+ 6220 6246
+ 6220 1
+ 6219 6645
= 6644 6646
+ 6259 1
+ 5 6648
= 6262 6649
all 6650
spec 34 6201 1412
spec 6651 2553 6652
spec 6647 6203 6653
refl 6640
law 6655
subst 6643 6639 6578 6654 6656
+ 6220 6239
+ 6218 6645
= 6658 6659
spec 6651 6200 6652
spec 6660 6624 6661
subst 6638 6640 6579 6657 6662
refl 6634
law 6664
subst 6637 6633 6579 6663 6665
+ 6220 8
+ 5 6645
= 6667 6668
spec 6651 1 6652
spec 6669 6625 6670
subst 6632 6634 6580 6666 6671
+ 6203 6330
+ 6201 6673
+ 6573 6333
+ 6220 6675
= 6676 6645
= 6675 1
+ 2553 127
+ 6200 6679
+ 1 6680
+ 6202 6681
+ 6219 142
+ 6218 6683
+ 5 6684
+ 6221 6685
= 6686 1
+ 6202 6680
+ 1 6688
+ 6221 6684
+ 5 6690
= 6691 8
= 6690 1
+ 6202 6679
+ 6200 6694
+ 6221 6683
+ 6218 6696
= 6697 6239
+ 6221 6246
+ 6219 6255
= 6699 6700
* 127 782
+ 6702 8
+ 6702 1
+ 5 6704
= 6703 6705
all 6706
spec 34 6202 1412
spec 6707 2553 6708
spec 6701 127 6709
refl 6695
law 6711
subst 6698 6694 6624 6710 6712
+ 6221 6239
+ 6218 6255
= 6714 6715
spec 6707 6200 6708
spec 6716 6679 6717
subst 6693 6695 6625 6713 6718
refl 6689
law 6720
subst 6692 6688 6625 6719 6721
+ 6221 8
+ 5 6255
= 6723 6724
spec 6707 1 6708
spec 6725 6680 6726
subst 6687 6689 6626 6722 6727
+ 127 6330
+ 6202 6729
+ 142 6333
+ 6221 6731
= 6732 6255
= 6731 1
+ 127 6329
+ 1 6735
+ 142 6332
+ 5 6737
= 6738 8
= 6737 1
+ 127 2553
+ 6200 6741
+ 142 6219
+ 6218 6743
= 6744 6239
spec 2445 2553 2446
refl 6742
law 6747
subst 6745 6741 6679 6746 6748
+ 142 6239
+ 6218 143
= 6750 6751
spec 2503 6200 2504
spec 6752 2553 6753
subst 6740 6742 6680 6749 6754
refl 6736
law 6756
subst 6739 6735 6680 6755 6757
spec 2503 1 2504
spec 2614 6329 6759
subst 6734 6736 6681 6758 6760
refl 6730
law 6762
subst 6733 6729 6681 6761 6763
+ 6573 1
+ 6221 143
= 6765 6766
+ 6702 5
+ 6768 1
= 6769 6703
all 6770
spec 23 6202 1412
spec 6771 127 6772
spec 6767 6330 6773
subst 6678 6730 6682 6764 6774
subst 6678 6682 6626 6728 6775
refl 6674
law 6777
subst 6677 6673 6626 6776 6778
+ 6574 1
+ 6220 6765
= 6780 6781
spec 6264 6203 6265
spec 6782 6330 6783
subst 6623 6674 6627 6779 6784
subst 6623 6627 6580 6672 6785
refl 6619
law 6787
subst 6622 6618 6580 6786 6788
+ 6575 1
+ 17 6780
= 6790 6791
spec 2455 6204 2456
spec 6792 6330 6793
subst 6577 6619 6581 6789 6794
subst 6577 6581 6208 6617 6795
+ 6205 5939
+ 6575 6191
= 6798 6790
= 6191 1
* 6322 1
* 6326 5
= 6802 1
* 6321 1
+ 55 6804
* 6325 5
+ 649 6806
= 6807 1
+ 1 6804
+ 5 6806
= 6810 8
= 6806 1
* 6199 1
+ 6813 1676
* 6217 5
* 745 5
+ 6815 6816
= 6817 1
+ 6200 1676
+ 6218 6816
= 6820 6239
= 1687 6528
spec 66 534 1412
spec 6822 1 6823
refl 6819
law 6825
subst 6821 1676 2553 6824 6826
+ 1 6816
= 6817 6828
= 6815 1
* 142 2553
* 534 6219
= 6832 1
* 2523 534
* 6202 1
* 5 1676
= 6835 6836
spec 86 1 1412
spec 85 142 6838
spec 6837 534 6839
* 1667 534
* 2545 745
= 6842 6528
refl 6841
law 6844
subst 6843 1667 2523 2556 6845
= 1 6842
* 2545 1
* 534 59
= 6848 6849
* 6816 1
* 745 59
= 6851 6852
all 6853
spec 86 142 1412
spec 6854 1 6855
spec 6850 534 6856
subst 6847 6841 6831 6857 6845
subst 6833 6841 6834 6846 6858
subst 6833 6834 6200 6840 6859
* 142 1676
* 534 6816
= 6862 1676
refl 6861
law 6864
subst 6863 1676 2553 6824 6865
* 6217 1
* 534 1687
= 6867 6868
spec 6854 534 6855
spec 6869 1 6870
subst 6830 6861 6831 6866 6871
subst 6830 6831 6200 6860 6872
refl 6814
law 6874
subst 6829 6813 6200 6873 6875
subst 6818 6819 6329 6827 6876
* 6325 1
+ 6867 1687
= 6878 6879
* 6478 1
* 6258 1
+ 6882 59
= 6881 6883
all 6884
spec 80 6199 1412
spec 6885 534 6886
spec 6880 1 6887
subst 6812 6814 6329 6877 6888
refl 6809
law 6890
subst 6811 6804 6329 6889 6891
+ 1 6806
= 6807 6893
refl 6805
law 6895
subst 6894 55 1 2587 6896
subst 6808 6809 6330 6892 6897
* 6326 1
+ 55 6878
= 6899 6900
spec 2598 6321 2599
spec 6901 1 6902
subst 6803 6805 6330 6898 6903
= 6191 64
subst 6905 5098 6322 6556 6194
subst 6800 6801 6330 6904 6906
refl 6797
law 6908
subst 6799 5939 6330 6907 6909
+ 1 6191
= 6197 6911
= 6188 1
= 6188 2444
= 6187 1
= 6187 70
refl 6181
law 6917
subst 6916 5098 6322 6556 6918
subst 6915 6356 6212 6401 6919
refl 6182
law 6921
subst 6914 6181 6212 6920 6922
subst 6913 6242 6205 6276 6923
+ 6182 5939
refl 6925
law 6926
subst 6912 6182 6205 6924 6927
subst 6198 6797 6572 6910 6928
subst 6198 6572 6208 6796 6929
subst 6198 6208 6175 6571 6930
subst 6190 5939 17 6196 6931
subst 6180 6182 745 6186 6932
mp 6176 6177 6933
intro 6934
mp 6173 1412 6935
intro 6936
gen 6937
mp 6168 1412 6938
intro 6939
dne 6940
mp 6165 1412 6941
intro 6942
gen 6943
mp 625 6160 6944
intro 6945
dne 6946
mp 1055 6154 6947
intro 6948
intro 6949
intro 6950
gen 6951
gen 6952
gen 6953
gen 6954
gen 6955
mp 1065 6147 6956
intro 6957
* 142 127
+ 6959 17
* 843 6960
+ 127 6961
= 6962 1
* 1 2549
* 17 127
* 1 6965
* 127 127
* 17 6967
* 1 6968
+ 17 6965
+ 5 6970
+ 6969 6971
+ 6966 6972
+ 6964 6973
+ 64 6974
* 5 6960
+ 6976 127
* 6977 419
+ 6978 17
= 1 6979
= 6979 1
+ 6969 6970
+ 6966 6982
+ 6964 6983
+ 64 6984
+ 6985 5
* 5 17
* 17 142
* 5 6988
* 127 142
* 5 6990
* 142 142
* 127 6992
* 5 6993
+ 127 6990
+ 6994 6995
+ 6991 6996
+ 6989 6997
+ 6987 6998
+ 6999 17
= 7000 1
+ 6984 5
+ 64 7002
+ 6998 17
+ 6987 7004
+ 6987 1
= 7005 7006
= 7004 1
+ 6983 5
+ 6964 7009
+ 6997 17
+ 6989 7011
+ 6989 1
= 7012 7013
= 7011 1
+ 6982 5
+ 6966 7016
+ 6996 17
+ 6991 7018
+ 6991 1
= 7019 7020
= 7018 1
+ 6970 5
+ 6969 7023
+ 6995 17
+ 6994 7025
+ 6994 1
= 7026 7027
= 7025 1
+ 5 6965
+ 17 7030
+ 127 25
+ 17 128
= 7032 7033
spec 2615 5 2616
spec 7034 6965 7035
+ 6965 5
+ 17 7037
+ 6990 17
+ 127 7039
= 7040 128
+ 6990 1
+ 1 6990
= 7042 7043
spec 15 6965 1412
spec 7044 5 7045
refl 7038
law 7047
subst 7041 7037 7030 7046 7048
+ 6995 1
+ 127 7042
= 7050 7051
spec 2634 6965 2635
spec 7052 5 7053
subst 7029 7038 7031 7049 7054
subst 7029 7031 6971 7036 7055
refl 7024
law 7057
subst 7028 7023 6971 7056 7058
+ 6996 1
+ 6994 7050
= 7060 7061
* 534 534
* 142 7063
* 17 7064
+ 7065 5
+ 7066 1
+ 7065 8
= 7067 7068
all 7069
spec 23 6969 1412
spec 7070 6970 7071
spec 7062 5 7072
subst 7022 7024 6972 7059 7073
refl 7017
law 7075
subst 7021 7016 6972 7074 7076
+ 6997 1
+ 6991 7060
= 7078 7079
* 17 6199
+ 7081 5
+ 7082 1
+ 7081 8
= 7083 7084
all 7085
spec 23 6966 1412
spec 7086 6982 7087
spec 7080 5 7088
subst 7015 7017 6973 7077 7089
refl 7010
law 7091
subst 7014 7009 6973 7090 7092
+ 6998 1
+ 6989 7078
= 7094 7095
* 127 534
* 17 7097
+ 7098 5
+ 7099 1
+ 7098 8
= 7100 7101
all 7102
spec 23 6964 1412
spec 7103 6983 7104
spec 7096 5 7105
subst 7008 7010 6974 7093 7106
refl 7003
law 7108
subst 7007 7002 6974 7107 7109
+ 6999 1
+ 6987 7094
= 7111 7112
+ 7037 1
+ 6965 8
= 7114 7115
all 7116
spec 23 64 1412
spec 7117 6984 7118
spec 7113 5 7119
subst 7001 7003 6975 7110 7120
= 6979 42
= 6978 1
+ 6966 17
+ 64 7124
* 7125 2427
+ 6991 127
+ 6987 7127
* 7128 2607
= 7129 1
+ 64 6964
+ 7131 6983
+ 6987 6989
+ 7133 1
+ 6987 7013
= 7134 7135
spec 7117 6964 7118
spec 7136 6983 7137
* 64 2427
* 7124 2427
+ 7139 7140
* 6987 2607
* 7127 2607
+ 7142 7143
= 7144 1
+ 7131 7140
+ 7133 7143
= 7147 7134
= 7143 1
+ 6966 6969
+ 7150 6970
+ 6991 6994
+ 7152 1
+ 6991 7027
= 7153 7154
spec 7086 6969 7087
spec 7155 6970 7156
* 6966 2427
* 17 2427
+ 7158 7159
* 6991 2607
* 127 2607
+ 7161 7162
= 7163 1
+ 7150 7159
+ 7152 7162
= 7166 7153
= 7162 1
+ 6368 6965
* 127 51
+ 7170 6990
= 7171 7043
spec 53 17 1412
refl 7169
law 7174
subst 7172 6368 17 7173 7175
* 127 283
+ 7170 315
= 7177 7178
* 142 8
+ 3176 1667
= 7180 7181
all 7182
spec 74 17 1412
spec 7183 51 7184
spec 7179 127 7185
subst 7168 7169 6970 7176 7186
refl 7165
law 7188
subst 7167 7159 6970 7187 7189
+ 1 7162
= 7163 7191
= 7161 1
* 6966 51
* 6966 127
+ 7194 7195
* 6991 51
* 6991 142
+ 7197 7198
= 7199 1
+ 6966 7195
+ 6991 7198
= 7202 7020
= 7198 1
* 6965 127
* 1 7205
* 6990 142
* 5 7207
= 7208 59
* 6990 1
* 127 1667
= 7210 7211
* 3176 1
* 142 59
= 7213 7214
all 7215
spec 86 17 1412
spec 7216 127 7217
spec 7212 127 7218
refl 7206
law 7220
subst 7209 7205 6968 7219 7221
* 6991 1
* 5 7210
= 7223 7224
spec 85 6965 6838
spec 7225 127 7226
subst 7204 7206 6969 7222 7227
refl 7201
law 7229
subst 7203 7195 6969 7228 7230
+ 1 7198
= 7199 7232
spec 53 6966 1412
refl 7196
law 7235
subst 7233 7194 6966 7234 7236
subst 7200 7201 7150 7231 7237
* 6991 283
+ 7197 7223
= 7239 7240
* 7081 8
* 7081 5
* 7081 1
+ 7243 7244
= 7242 7245
all 7246
spec 74 6966 1412
spec 7247 51 7248
spec 7241 127 7249
subst 7193 7196 7150 7238 7250
refl 7160
law 7252
subst 7192 7158 7150 7251 7253
subst 7164 7165 7151 7190 7254
* 7127 1
+ 7223 315
= 7256 7257
* 7082 1
+ 7244 59
= 7259 7260
all 7261
spec 80 6966 1412
spec 7262 17 7263
spec 7258 2427 7264
subst 7149 7160 7151 7255 7265
subst 7149 7151 6983 7157 7266
refl 7146
law 7268
subst 7148 7140 6983 7267 7269
+ 1 7143
= 7144 7271
= 7142 1
* 64 51
* 64 127
+ 7274 7275
* 6987 51
* 6987 142
+ 7277 7278
= 7279 1
+ 64 7275
+ 6987 7278
= 7282 7006
* 6987 1
* 5 70
= 7284 7285
spec 85 5 6838
spec 7286 127 7287
refl 7281
law 7289
subst 7283 7275 6964 7288 7290
+ 1 7278
= 7279 7292
spec 53 64 1412
refl 7276
law 7295
subst 7293 7274 64 7294 7296
subst 7280 7281 7131 7291 7297
* 6987 283
+ 7277 7284
= 7299 7300
* 6965 8
* 6965 5
* 6965 1
+ 7303 7304
= 7302 7305
all 7306
spec 74 64 1412
spec 7307 51 7308
spec 7301 127 7309
subst 7273 7276 7131 7298 7310
refl 7141
law 7312
subst 7272 7139 7131 7311 7313
subst 7145 7146 7132 7270 7314
* 7128 1
+ 7284 7256
= 7316 7317
* 7037 1
+ 7304 59
= 7319 7320
all 7321
spec 80 64 1412
spec 7322 7124 7323
spec 7318 2427 7324
subst 7130 7141 7132 7315 7325
subst 7130 7132 6985 7138 7326
* 7125 379
* 7128 419
= 7329 7316
= 419 1
= 1 2441
= 2441 1
+ 127 0
s 7334
= 6534 208
add0 127
law 7337
refl 7335
law 7339
subst 7336 7334 127 7338 7340
addS 127 0
law 7342
subst 7333 7335 379 7341 7343
refl 2439
law 7345
subst 7332 2439 379 7344 7346
subst 7331 2439 2427 2447 7347
refl 7328
law 7349
subst 7330 379 2427 7348 7350
* 1 419
= 6978 7352
= 6977 1
+ 64 6966
+ 7355 17
+ 6987 6991
+ 7357 1
+ 6987 7020
= 7358 7359
spec 7117 6966 7118
spec 7360 17 7361
= 6977 4778
= 6976 1
* 1 7030
* 5 25
+ 6987 59
= 7366 7367
spec 73 5 2683
spec 7368 6965 7369
= 6976 59
= 6960 1
= 6960 42
= 1667 2523
spec 66 127 1412
spec 7374 17 7375
refl 1034
law 7377
subst 7373 948 6965 7376 7378
subst 7372 7037 7030 7046 7379
refl 1037
law 7381
subst 7371 1034 7030 7380 7382
subst 7364 7365 7355 7370 7383
refl 1038
law 7385
subst 7363 1037 7355 7384 7386
subst 7354 7356 7125 7362 7387
refl 1039
law 7389
subst 7353 1038 7125 7388 7390
subst 7123 7328 7126 7351 7391
subst 7123 7126 6985 7327 7392
refl 1040
law 7394
subst 7122 1039 6985 7393 7395
subst 6981 6986 6975 7121 7396
subst 6980 1040 6975 7397 7395
+ 6969 7030
+ 6966 7399
+ 6964 7400
+ 64 7401
+ 17 7402
+ 17 6990
+ 6994 7404
+ 6991 7405
+ 6989 7406
+ 6987 7407
+ 127 7408
= 7409 1
+ 17 7401
+ 64 7411
+ 127 7407
+ 6987 7413
= 7414 7006
= 7413 1
+ 17 7400
+ 6964 7417
+ 127 7406
+ 6989 7419
= 7420 7013
= 7419 1
+ 17 7399
+ 6966 7423
+ 127 7405
+ 6991 7425
= 7426 7020
= 7425 1
+ 6969 7031
+ 127 7404
+ 6994 7430
= 7431 7027
refl 7429
law 7433
subst 7432 7031 6971 7036 7434
+ 127 7027
+ 6994 128
= 7436 7437
spec 2615 6969 2616
spec 7438 7030 7439
subst 7428 7429 6972 7435 7440
refl 7424
law 7442
subst 7427 7423 6972 7441 7443
+ 127 7020
+ 6991 128
= 7445 7446
spec 2615 6966 2616
spec 7447 7399 7448
subst 7422 7424 6973 7444 7449
refl 7418
law 7451
subst 7421 7417 6973 7450 7452
+ 127 7013
+ 6989 128
= 7454 7455
spec 2615 6964 2616
spec 7456 7400 7457
subst 7416 7418 6974 7453 7458
refl 7412
law 7460
subst 7415 7411 6974 7459 7461
+ 127 7006
+ 6987 128
= 7463 7464
spec 2615 64 2616
spec 7465 7401 7466
subst 7410 7412 6975 7462 7467
= 6962 128
= 6961 1
+ 1 2562
+ 51 7471
* 7472 7030
* 5 142
+ 5 7474
+ 51 7475
* 7476 7404
= 7477 1
+ 6964 7150
+ 64 7479
+ 7030 7480
+ 6989 7152
+ 6987 7482
+ 7404 7483
= 7484 1
+ 6969 6965
+ 6966 7486
+ 6964 7487
+ 64 7488
+ 5 7489
+ 6994 6990
+ 6991 7491
+ 6989 7492
+ 6987 7493
+ 17 7494
= 7495 1
+ 5 7488
+ 64 7497
+ 17 7493
+ 6987 7499
= 7500 7006
= 7499 1
+ 5 7487
+ 6964 7503
+ 17 7492
+ 6989 7505
= 7506 7013
= 7505 1
+ 5 7486
+ 6966 7509
+ 17 7491
+ 6991 7511
= 7512 7020
+ 17 7027
+ 6994 25
= 7514 7515
spec 2435 6969 2436
spec 7516 6965 7517
refl 7510
law 7519
subst 7513 7509 7399 7518 7520
+ 17 7020
+ 6991 25
= 7522 7523
spec 2435 6966 2436
spec 7524 7486 7525
subst 7508 7510 7400 7521 7526
refl 7504
law 7528
subst 7507 7503 7400 7527 7529
+ 17 7013
+ 6989 25
= 7531 7532
spec 2435 6964 2436
spec 7533 7487 7534
subst 7502 7504 7401 7530 7535
refl 7498
law 7537
subst 7501 7497 7401 7536 7538
+ 17 7006
+ 6987 25
= 7540 7541
spec 2435 64 2436
spec 7542 7488 7543
subst 7496 7498 7402 7539 7544
+ 6965 7480
+ 5 7546
+ 6990 7483
+ 17 7548
= 7549 25
= 7548 1
+ 6965 7479
+ 64 7552
+ 6990 7482
+ 6987 7554
= 7555 7006
= 7554 1
+ 6965 7150
+ 6964 7558
+ 6990 7152
+ 6989 7560
= 7561 7013
= 7560 1
+ 6965 6969
+ 6966 7564
+ 6990 6994
+ 6991 7566
= 7567 7020
spec 7044 6969 7045
refl 7565
law 7570
subst 7568 7564 7486 7569 7571
+ 6990 7020
+ 6991 7042
= 7573 7574
+ 6199 8
+ 6199 1
+ 5 7577
= 7576 7578
all 7579
spec 34 6965 1412
spec 7580 6966 7581
spec 7575 6969 7582
subst 7563 7565 7487 7572 7583
refl 7559
law 7585
subst 7562 7558 7487 7584 7586
+ 6990 7013
+ 6989 7042
= 7588 7589
spec 7580 6964 7581
spec 7590 7150 7591
subst 7557 7559 7488 7587 7592
refl 7553
law 7594
subst 7556 7552 7488 7593 7595
+ 6990 7006
+ 6987 7042
= 7597 7598
spec 7580 64 7581
spec 7599 7479 7600
subst 7551 7553 7489 7596 7601
refl 7547
law 7603
subst 7550 7546 7489 7602 7604
+ 7404 1
+ 17 7042
= 7606 7607
spec 2455 6965 2456
spec 7608 7480 7609
subst 7485 7547 7490 7605 7610
subst 7485 7490 7402 7545 7611
* 51 7030
* 7471 7030
+ 7613 7614
* 51 7404
* 7475 7404
+ 7616 7617
= 7618 1
+ 7030 7614
+ 7404 7617
= 7621 7606
= 7617 1
+ 6964 6969
+ 7355 7624
+ 6989 6994
+ 7357 7626
= 7627 1
+ 6966 7624
+ 64 7629
+ 6991 7626
+ 6987 7631
= 7632 7006
+ 6991 7013
+ 6989 7020
= 7634 7635
+ 7081 1
+ 5 7637
= 7084 7638
all 7639
spec 34 6966 1412
spec 7640 6964 7641
spec 7636 6969 7642
refl 7630
law 7644
subst 7633 7629 7479 7643 7645
spec 7360 7624 7361
subst 7628 7630 7480 7646 7647
* 2562 7030
+ 7365 7649
* 5 7404
* 7474 7404
+ 7651 7652
= 7653 1
+ 7355 7649
+ 7357 7652
= 7656 7358
= 7652 1
* 2562 5
* 2562 6965
+ 7659 7660
* 7474 17
* 7474 6990
+ 7662 7663
= 7664 1
+ 6964 7660
+ 6989 7663
= 7667 7013
= 7663 1
* 127 6965
* 1 7670
* 142 6990
* 5 7672
= 7673 59
= 7672 1
* 948 127
* 6959 142
= 7677 2523
refl 7676
law 7679
subst 7678 948 6965 7376 7680
= 1 7677
* 6959 1
* 142 315
= 7683 7684
all 6850
spec 86 127 1412
spec 7686 17 7687
spec 7685 127 7688
subst 7682 7676 7670 7689 7680
subst 7675 7676 7205 7681 7690
subst 7675 7205 6968 7219 7691
refl 7671
law 7693
subst 7674 7670 6968 7692 7694
* 7474 1
* 5 1667
= 7696 7697
spec 85 127 6838
spec 7698 6965 7699
subst 7669 7671 6969 7695 7700
refl 7666
law 7702
subst 7668 7660 6969 7701 7703
+ 1 7663
= 7664 7705
= 7662 1
* 1 163
* 5 161
= 7709 59
spec 7374 5 7375
refl 7708
law 7712
subst 7710 163 2549 7711 7713
spec 7698 5 7699
subst 7707 7708 6964 7714 7715
refl 7661
law 7717
subst 7706 7659 6964 7716 7718
subst 7665 7666 7624 7704 7719
* 7474 25
+ 7662 7696
= 7721 7722
* 17 534
* 7724 8
* 7724 5
* 7724 1
+ 7726 7727
= 7725 7728
all 7729
spec 74 2562 1412
spec 7730 5 7731
spec 7723 6965 7732
subst 7658 7661 7624 7720 7733
refl 7655
law 7735
subst 7657 7649 7624 7734 7736
+ 1 7652
= 7653 7738
refl 7650
law 7740
subst 7739 7365 7355 7370 7741
subst 7654 7655 7625 7737 7742
* 7475 1
+ 59 7696
= 7744 7745
spec 79 2562 6439
spec 7746 7030 7747
subst 7623 7650 7625 7743 7748
subst 7623 7625 7480 7648 7749
refl 7620
law 7751
subst 7622 7614 7480 7750 7752
+ 1 7617
= 7618 7754
= 7616 1
* 51 6965
+ 649 7757
* 51 6990
+ 3549 7759
= 7760 1
+ 5 7757
+ 17 7759
= 7763 25
spec 56 6965 1412
refl 7762
law 7766
subst 7764 7757 6965 7765 7767
+ 1 7759
= 7760 7769
spec 56 5 1412
refl 7758
law 7772
subst 7770 649 5 7771 7773
subst 7761 7762 7030 7768 7774
* 51 25
+ 3549 55
= 7776 7777
* 51 8
+ 649 55
= 7779 7780
all 7781
spec 74 51 1412
spec 7782 5 7783
spec 7778 6965 7784
subst 7756 7758 7030 7775 7785
refl 7615
law 7787
subst 7755 7613 7030 7786 7788
subst 7619 7620 7481 7753 7789
* 7476 1
+ 55 7744
= 7791 7792
spec 2598 7471 2599
spec 7793 7030 7794
subst 7478 7615 7481 7790 7795
subst 7478 7481 7402 7612 7796
* 7472 1034
* 7476 6960
= 7799 7791
refl 7798
law 7801
subst 7800 1034 7030 7380 7802
* 1 6960
= 6961 7804
= 843 1
+ 7471 51
+ 7475 51
= 7808 1
+ 51 2562
+ 1 7810
+ 5 283
+ 51 8
= 7812 7813
spec 34 1 1412
spec 33 51 7815
spec 7814 2562 7816
+ 2562 51
+ 1 7818
+ 7474 51
+ 5 7820
= 7821 8
+ 7474 1
+ 1 7474
= 7823 7824
spec 15 2562 1412
spec 7825 51 7826
refl 7819
law 7828
subst 7822 7818 7810 7827 7829
+ 7475 1
+ 5 7823
= 7831 7832
spec 22 2562 6315
spec 7833 51 7834
subst 7809 7819 7811 7830 7835
subst 7809 7811 7472 7817 7836
s 7471
= 1 7808
+ 7471 0
s 7840
+ 7475 0
s 7842
= 7843 208
add0 7471
law 7845
refl 7841
law 7847
subst 7844 7840 7471 7846 7848
addS 7471 0
law 7850
subst 7809 7841 7838 7849 7851
refl 7807
law 7853
subst 7839 7807 7838 7852 7854
= 843 208
= 540 1
* 2427 1
* 2607 5
= 7859 1
+ 55 315
+ 649 3176
= 7862 1
+ 1 315
+ 5 3176
= 7865 8
spec 7374 1 7375
refl 7864
law 7868
subst 7866 315 2562 7867 7869
+ 1 3176
= 7862 7871
refl 7861
law 7873
subst 7872 55 1 2587 7874
subst 7863 7864 7471 7870 7875
* 2607 1
+ 55 1667
= 7877 7878
spec 2598 127 2599
spec 7879 1 7880
subst 7860 7861 7471 7876 7881
= 540 64
refl 559
law 7884
subst 7883 379 2427 7348 7885
subst 7857 7858 7471 7882 7886
refl 1033
law 7888
subst 7856 559 7471 7887 7889
subst 7806 7838 7807 7855 7890
subst 7806 7807 7472 7837 7891
refl 1035
law 7893
subst 7805 1033 7472 7892 7894
subst 7470 7798 7473 7803 7895
subst 7470 7473 7402 7797 7896
refl 1036
law 7898
subst 7469 1035 7402 7897 7899
subst 6963 7403 6975 7468 7900
subst 6963 6975 1040 7398 7901
gen 7902
gen 7903
gen 7904
gen 7905
mp 1045 6958 7906
intro 7907
imp 1014 5718
all 7909
imp 7910 89
all 7911
imp 7912 89
imp 219 7913
all 7914
spec 7914 1 1412
spec 107 1 1412
mp 107 7916 7917
intro 7918
imp 571 5718
all 7920
imp 7921 89
all 7922
imp 7923 89
imp 302 7924
imp 7914 7925
all 7926
= 7 0
imp 7928 89
all 7929
imp 7930 89
imp 7931 1023
all 7932
imp 7933 89
all 7934
imp 7935 89
imp 112 7936
ind 7914
* 6 127
s 7939
* 7940 1
* 587 0
s 7942
= 7941 7943
imp 7944 89
all 7945
imp 7946 89
imp 7931 7947
all 7948
spec 7934 0 1412
spec 196 1 1412
imp 112 201
imp 667 7952
= 465 17
imp 7954 89
all 7955
imp 7956 89
imp 123 3638
imp 7957 7958
all 7959
spec 140 208 1412
spec 7960 0 7961
spec 7953 1 7962
mp 7931 7963 1412
spec 112 1 1412
mp 112 7964 7965
mp 195 7951 7966
intro 7967
dne 7968
intro 7969
gen 7970
mp 7949 7950 7971
intro 7972
intro 7973
mp 7937 7938 7974
spec 5652 5 5653
mp 117 7976 5655
mp 302 7977 1412
mp 219 1412 7978
= 7 419
imp 7980 89
all 7981
imp 7982 89
* 5129 17
s 7984
= 5728 7985
imp 7986 89
all 7987
imp 7988 89
imp 7983 7989
all 7990
imp 7991 89
all 7992
imp 7993 89
* 979 5
= 7995 5940
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
= 128 127
imp 8002 89
all 8003
imp 8004 89
* 1089 5
= 8006 5952
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 5709 8013
imp 5878 8014
imp 5127 8015
imp 1705 8016
imp 4670 5177
imp 287 8018
all 8019
* 1166 5
s 5978
= 8021 8022
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 302 8029
imp 5258 8030
imp 8020 8031
imp 5173 8032
all 8033
= 283 782
imp 8035 89
all 8036
imp 8037 89
= 59 1171
imp 8039 89
all 8040
imp 8041 89
imp 963 8042
imp 287 8043
all 8044
* 1199 5
* 4374 1
s 8047
= 8046 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 302 8055
imp 974 8056
imp 8045 8057
imp 8038 8058
all 8059
all 8060
spec 995 127 1412
spec 8061 17 8062
spec 8034 17 8063
spec 8017 5 8064
mp 959 8065 1412
mp 970 8066 1412
spec 107 17 1412
mp 8005 8067 8068
mp 1221 8069 1412
= 7 535
imp 8071 89
all 8072
imp 8073 89
* 6083 17
s 8075
= 6115 8076
imp 8077 89
all 8078
imp 8079 89
imp 8074 8080
all 8081
imp 8082 89
all 8083
imp 8084 89
= 7 746
imp 8086 89
all 8087
imp 8088 89
* 5402 1
* 5433 17
s 8091
= 8090 8092
imp 8093 89
all 8094
imp 8095 89
imp 8089 8096
all 8097
imp 8098 89
all 8099
imp 8100 89
* 142 8076
+ 8102 17
* 6083 8103
s 8104
= 6115 8105
imp 8106 89
all 8107
imp 8108 89
imp 8074 8109
all 8110
* 17 5940
+ 8112 1
spec 8099 8113 1412
* 1199 1
= 8115 5
imp 8116 89
all 8117
imp 8118 89
s 6191
* 5782 8120
* 127 8120
+ 8122 5
* 5129 8123
s 8124
= 1 8105
* 6083 1
s 8127
* 142 8128
+ 8129 1
* 6083 8130
s 8131
* 6085 8128
= 8132 8133
* 5433 1
s 8135
* 5 8136
+ 8137 1
* 5433 8138
s 8139
* 5433 5
s 8141
* 8142 8136
= 8140 8143
all 8144
spec 1006 5129 1412
spec 8145 127 8146
spec 8134 5 8147
refl 8125
law 8149
subst 8126 8125 8121 8148 8150
= 1 142
imp 8152 89
* 6085 8076
= 6115 8154
imp 8155 89
all 8156
imp 8157 89
* 5433 534
s 8159
= 8115 8160
imp 8161 89
all 8162
imp 8163 89
* 8160 5
= 8115 8165
imp 8166 89
all 8167
imp 8168 89
imp 8164 8169
= 6035 17
imp 8171 89
all 8172
imp 8173 89
= 6035 69
imp 8175 89
all 8176
imp 8177 89
imp 8174 8178
all 8179
* 208 745
s 8181
spec 918 8182 1412
spec 8180 5782 8183
spec 8170 8120 8184
= 7 534
imp 8186 89
all 8187
imp 8188 89
= 8090 8160
imp 8190 89
all 8191
imp 8192 89
imp 6112 8193
spec 8194 1 1412
spec 225 1 1412
spec 224 142 8196
spec 232 1 1412
spec 231 142 8198
mp 8074 8199 1412
mp 4521 8197 8200
mp 8153 8201 1412
mp 8189 8195 8202
mp 6119 8185 8203
mp 8158 1412 8204
intro 8205
* 5433 127
s 8207
* 8160 8208
= 8090 8209
imp 8210 89
all 8211
imp 8212 89
subst 246 1 142 1412 1449
* 746 1171
s 8215
* 8216 1
= 8217 5
imp 8218 89
all 8219
imp 8220 89
* 8120 5782
= 1 8154
* 6085 1
* 1 6085
= 8224 8225
spec 66 5782 1412
spec 8226 8120 8227
refl 8121
law 8229
subst 8223 8121 8222 8228 8230
* 4344 1
= 8232 8076
imp 8233 89
all 8234
imp 8235 89
= 8217 8208
imp 8237 89
all 8238
imp 8239 89
* 8208 5
= 8217 8241
imp 8242 89
all 8243
imp 8244 89
imp 8240 8245
* 1530 1204
s 8247
* 8248 1
= 8249 17
imp 8250 89
all 8251
imp 8252 89
= 8249 69
imp 8254 89
all 8255
imp 8256 89
imp 8253 8257
all 8258
spec 918 4315 1412
spec 8259 8120 8260
spec 8246 5782 8261
* 4315 17
= 8263 8120
spec 8234 17 1412
mp 8264 8265 1412
intro 8266
mp 8236 8262 8267
subst 8221 8222 8121 8231 8268
subst 8213 142 1 8214 8269
mp 8158 1412 8270
intro 8271
mp 8153 8206 8272
intro 8273
dne 8274
subst 8119 8121 8125 8151 8275
intro 8276
gen 8277
mp 8111 8114 8278
intro 8279
mp 8101 1412 8280
intro 8281
gen 8282
mp 7998 1412 8283
intro 8284
dne 8285
mp 8085 1412 8286
intro 8287
gen 8288
mp 8001 8070 8289
intro 8290
dne 8291
mp 7994 1412 8292
intro 8293
gen 8294
mp 7912 7979 8295
intro 8296
dne 8297
intro 8298
intro 8299
gen 8300
mp 7927 7975 8301
mp 7915 7919 8302
intro 8303
intro 8304
gen 8305
gen 8306
mp 1032 7908 8307
intro 8308
s 163
* 17 8310
+ 8311 5
* 127 8312
s 8313
= 8314 1
* 5 455
* 1 8316
+ 2522 6987
+ 8317 8318
+ 51 8319
s 948
* 8321 8310
= 1 8322
= 8322 1
+ 51 6987
+ 51 2522
* 8325 8326
+ 51 6965
+ 51 2549
* 8328 8329
= 8330 1
+ 8317 6987
+ 8326 8332
* 5 6968
+ 8334 6965
+ 8329 8335
= 8336 1
+ 2522 8332
+ 51 8338
+ 2549 8335
+ 51 8340
= 8341 283
+ 8334 1
+ 2549 8343
+ 8334 2551
= 8344 8345
+ 6988 8
+ 6988 1
+ 5 8348
= 8347 8349
all 8350
spec 34 2522 1412
spec 8351 8317 8352
spec 8346 6987 8353
refl 8339
law 8355
subst 8342 8338 8319 8354 8356
+ 8329 1
+ 51 2551
= 8358 8359
+ 1602 1
= 8361 7813
all 8362
spec 23 51 1412
spec 8363 2522 8364
spec 8360 8332 8365
subst 8337 8339 8320 8357 8366
* 51 8326
* 6987 8326
+ 8368 8369
* 51 8329
* 6965 8329
+ 8371 8372
= 8373 1
+ 8326 8369
+ 8329 8372
= 8376 8358
= 8372 1
+ 6987 8317
+ 6965 1
+ 1 6965
= 8380 8381
spec 15 6987 1412
spec 8382 8317 8383
* 6987 2522
+ 7277 8385
* 6965 51
* 6965 2549
+ 8387 8388
= 8389 1
+ 6987 8385
+ 6965 8388
= 8392 8380
= 8388 1
* 1 455
* 5 8395
* 5 6967
* 17 8397
= 8398 1
* 64 455
spec 7286 455 7287
* 59 455
* 69 6967
* 1 6967
= 8403 8404
= 70 2522
spec 66 5 1412
spec 8406 1 8407
refl 8402
law 8409
subst 8405 59 64 8408 8410
= 1 8403
* 163 1
* 127 59
= 8413 8414
all 8415
spec 86 5 1412
spec 8416 1 8417
spec 84 455 8418
subst 8412 8402 8396 8419 8410
subst 8399 8402 8400 8411 8420
subst 8399 8400 8317 8401 8421
* 17 2522
* 5 8423
* 127 2549
* 17 8425
= 8426 70
= 8425 1
* 2522 17
* 2549 1
* 5 315
= 8430 8431
spec 85 17 6838
spec 8432 17 8433
* 70 17
* 163 127
= 8436 2562
refl 8435
law 8438
subst 8437 70 2522 2565 8439
= 1 8436
spec 7216 1 7217
spec 8415 17 8442
subst 8441 8435 8423 8443 8439
subst 8428 8435 8429 8440 8444
subst 8428 8429 8395 8434 8445
refl 8424
law 8447
subst 8427 8423 8395 8446 8448
* 17 315
= 7304 8450
spec 8416 17 8417
spec 8451 2522 8452
subst 8394 8424 8396 8449 8453
subst 8394 8396 8317 8422 8454
refl 8391
law 8456
subst 8393 8385 8317 8455 8457
+ 1 8388
= 8389 8459
spec 53 6987 1412
refl 8386
law 8462
subst 8460 7277 6987 8461 8463
subst 8390 8391 8379 8458 8464
* 6965 283
+ 8387 7304
= 8466 8467
* 6990 8
* 6990 5
+ 8470 7210
= 8469 8471
all 8472
spec 74 6987 1412
spec 8473 51 8474
spec 8468 2522 8475
subst 8378 8386 8379 8465 8476
subst 8378 8379 8332 8384 8477
refl 8375
law 8479
subst 8377 8369 8332 8478 8480
+ 1 8372
= 8373 8482
= 8371 1
* 51 2522
+ 335 8485
* 51 2549
+ 335 8487
= 8488 1
+ 51 8485
+ 51 8487
= 8491 283
spec 56 2522 1412
refl 8490
law 8494
subst 8492 8485 2522 8493 8495
+ 1 8487
= 8488 8497
spec 56 51 1412
refl 8486
law 8500
subst 8498 335 51 8499 8501
subst 8489 8490 8326 8496 8502
* 51 283
+ 335 55
= 8504 8505
spec 7782 51 7783
spec 8506 2522 8507
subst 8484 8486 8326 8503 8508
refl 8370
law 8510
subst 8483 8368 8326 8509 8511
subst 8374 8375 8333 8481 8512
* 8328 1
+ 55 7304
= 8514 8515
spec 2598 6987 2599
spec 8516 8326 8517
subst 8331 8370 8333 8513 8518
subst 8331 8333 8320 8367 8519
* 8325 997
* 8328 8310
= 8522 8514
= 8310 1
+ 2522 51
+ 1 2549
= 2551 8526
spec 15 2522 1412
spec 8527 51 8528
s 2522
+ 2549 51
= 1 8531
= 8531 1
+ 2522 0
s 8534
+ 2549 0
s 8536
= 8537 208
add0 2522
law 8539
refl 8535
law 8541
subst 8538 8534 2522 8540 8542
addS 2522 0
law 8544
subst 8533 8535 8530 8543 8545
refl 8525
law 8547
subst 8532 8525 8530 8546 8548
= 8310 208
refl 997
law 8551
subst 8550 70 2522 2565 8552
subst 8524 8530 8525 8549 8553
subst 8524 8525 8326 8529 8554
refl 8521
law 8556
subst 8523 997 8326 8555 8557
* 1 8310
= 8322 8559
= 8321 1
+ 6987 51
spec 8382 51 8383
s 6987
+ 6965 51
= 1 8565
= 8565 1
+ 6987 0
s 8568
+ 6965 0
s 8570
= 8571 208
add0 6987
law 8573
refl 8569
law 8575
subst 8572 8568 6987 8574 8576
addS 6987 0
law 8578
subst 8567 8569 8564 8577 8579
refl 8562
law 8581
subst 8566 8562 8564 8580 8582
= 8321 208
spec 2563 5 2564
refl 1002
law 8586
subst 8584 69 6987 8585 8587
subst 8561 8564 8562 8583 8588
subst 8561 8562 8325 8563 8589
refl 1003
law 8591
subst 8560 1002 8325 8590 8592
subst 8324 8521 8327 8558 8593
subst 8324 8327 8320 8520 8594
subst 8323 1003 8320 8595 8592
+ 8319 51
+ 2549 6965
+ 8334 8598
+ 8599 51
= 8600 1
+ 51 8318
+ 8317 8602
+ 8334 283
+ 51 8343
= 8604 8605
* 17 6993
+ 8607 8
+ 8607 1
+ 5 8609
= 8608 8610
all 8611
spec 34 8317 1412
spec 8612 51 8613
spec 8606 8318 8614
+ 8318 51
+ 8317 8616
+ 8598 51
+ 8334 8618
= 8619 8343
= 8618 1
+ 2522 8325
+ 2549 283
= 8623 8359
spec 8351 51 8352
spec 8624 6987 8625
+ 2522 8562
+ 2549 8565
= 8628 2551
refl 8627
law 8630
subst 8629 8562 8325 8563 8631
+ 8598 1
+ 2549 8380
= 8633 8634
+ 6988 5
+ 8636 1
= 8637 8347
all 8638
spec 23 2522 1412
spec 8639 6987 8640
spec 8635 51 8641
subst 8621 8627 8622 8632 8642
subst 8621 8622 8602 8626 8643
refl 8617
law 8645
subst 8620 8616 8602 8644 8646
+ 8599 1
+ 8334 8633
= 8648 8649
+ 8607 5
+ 8651 1
= 8652 8608
all 8653
spec 23 8317 1412
spec 8654 8318 8655
spec 8650 51 8656
subst 8601 8617 8603 8647 8657
subst 8601 8603 8320 8615 8658
s 8319
= 1 8600
+ 8319 0
s 8662
+ 8599 0
s 8664
= 8665 208
add0 8319
law 8667
refl 8663
law 8669
subst 8666 8662 8319 8668 8670
addS 8319 0
law 8672
subst 8601 8663 8660 8671 8673
refl 8597
law 8675
subst 8661 8597 8660 8674 8676
= 8314 208
= 8313 1
* 1 6987
+ 8680 5
+ 1 8681
* 17 8682
* 5 6965
+ 8684 17
+ 5 8685
* 127 8686
= 8687 1
* 17 8681
+ 70 8689
* 127 8685
+ 163 8691
= 8692 1
+ 2522 8689
+ 2549 8691
= 8695 2551
= 8691 1
* 17 8680
+ 8698 69
* 127 8684
+ 8700 948
= 8701 1
+ 8317 69
+ 8334 948
= 8704 8343
refl 8703
law 8706
subst 8705 69 6987 8585 8707
+ 1 948
= 8701 8709
= 8700 1
* 17 6987
* 1 8712
* 5 7670
= 8714 59
= 7670 1
* 6987 17
spec 8451 17 8452
* 69 17
= 7676 2562
refl 8719
law 8721
subst 8720 69 6987 8585 8722
= 1 7676
* 948 1
* 127 70
= 8725 8726
spec 7216 5 7217
spec 8727 17 8728
subst 8724 8719 8712 8729 8722
subst 8716 8719 8717 8723 8730
subst 8716 8717 8316 8718 8731
refl 8713
law 8733
subst 8715 8712 8316 8732 8734
* 2522 6987
spec 8432 6987 8433
* 70 6987
* 163 6965
= 8739 6966
refl 8738
law 8741
subst 8740 70 2522 2565 8742
= 1 8739
spec 8415 6987 8442
subst 8744 8738 8698 8745 8742
subst 8711 8738 8736 8743 8746
subst 8711 8736 8713 8737 8747
subst 8711 8713 8317 8735 8748
refl 8699
law 8750
subst 8710 8698 8317 8749 8751
subst 8702 8703 8332 8708 8752
+ 8684 1
* 127 8754
+ 8700 315
= 8755 8756
spec 7183 8680 7184
spec 8757 5 8758
subst 8697 8699 8332 8753 8759
refl 8694
law 8761
subst 8696 8689 8332 8760 8762
+ 1 8691
= 8692 8764
refl 8690
law 8766
subst 8765 70 2522 2565 8767
subst 8693 8694 8338 8763 8768
spec 7183 1 7184
spec 6381 8681 8770
subst 8688 8690 8338 8769 8771
subst 8688 8338 8319 8354 8772
= 8313 315
= 8312 1
+ 8681 1
+ 8685 5
= 8777 1
+ 8680 13
+ 8684 8
+ 5 8754
= 8780 8781
* 17 6990
+ 8783 8
+ 8783 1
+ 5 8785
= 8784 8786
all 8787
spec 34 8680 1412
spec 8788 1 8789
spec 8782 5 8790
+ 8680 8
+ 8684 18
= 8793 8754
refl 8792
law 8795
subst 8794 8 13 6561 8796
+ 8685 1
+ 8684 25
= 8798 8799
+ 8783 5
+ 8801 1
= 8802 8784
all 8803
spec 23 8680 1412
spec 8804 5 8805
spec 8800 1 8806
subst 8778 8792 8779 8797 8807
subst 8778 8779 8682 8791 8808
= 8312 13
= 8311 1
* 5 8326
* 17 8329
= 8813 1
+ 5 8680
spec 1604 8680 1605
* 5 2522
+ 2673 8817
* 17 2549
+ 6368 8819
= 8820 1
+ 5 8817
+ 17 8819
= 8823 25
= 8819 1
* 64 17
spec 7286 17 7287
* 59 17
* 69 127
= 8829 2562
refl 8828
law 8831
subst 8830 59 64 8408 8832
= 1 8829
spec 84 17 8418
subst 8834 8828 8817 8835 8832
subst 8825 8828 8826 8833 8836
subst 8825 8826 8680 8827 8837
refl 8822
law 8839
subst 8824 8817 8680 8838 8840
+ 1 8819
= 8820 8842
refl 8818
law 8844
subst 8843 2673 5 6391 8845
subst 8821 8822 8815 8841 8846
spec 6398 2522 6399
subst 8814 8818 8815 8847 8848
subst 8814 8815 8681 8816 8849
= 8311 70
refl 998
law 8852
subst 8851 997 8326 8555 8853
subst 8811 8812 8681 8850 8854
refl 999
law 8856
subst 8810 998 8681 8855 8857
subst 8775 8776 8682 8809 8858
refl 1000
law 8860
subst 8774 999 8682 8859 8861
subst 8679 8683 8319 8773 8862
refl 1001
law 8864
subst 8678 1000 8319 8863 8865
subst 8315 8660 8597 8677 8866
subst 8315 8597 8320 8659 8867
subst 8315 8320 1003 8596 8868
gen 8869
gen 8870
gen 8871
mp 1007 8309 8872
intro 8873
* 3653 5
* 4315 1
s 8876
= 8875 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
= 58 534
imp 8885 89
all 8886
spec 5126 208 1412
spec 720 1 1412
mp 720 8888 8889
= 128 142
imp 8891 89
all 8892
imp 8893 89
imp 1135 201
imp 4969 8895
spec 7960 17 7961
spec 8896 127 8897
+ 208 5
= 8899 17
spec 1012 5 1412
+ 6 17
= 8902 1
+ 51 13
+ 183 5
= 1 8905
= 8905 1
+ 2488 5
= 8908 1
+ 51 18
= 8910 283
refl 7813
law 8912
subst 8911 8 13 6561 8913
+ 2488 1
= 8915 2430
spec 8363 5 8364
spec 8916 1 8917
subst 8909 7813 8904 8914 8918
= 8905 13
refl 7
law 8921
subst 8920 6 1602 1625 8922
subst 8907 8361 8904 8919 8923
subst 8906 7 8904 8924 8922
+ 283 5
spec 8363 1 8364
spec 8362 5 8927
= 8902 42
= 6 1
spec 15 1 1412
spec 14 51 8931
= 1 1460
+ 1 0
s 8934
= 1612 208
add0 1
law 8937
refl 8935
law 8939
subst 8936 8934 1 8938 8940
addS 1 0
law 8942
subst 1461 8935 208 8941 8943
refl 1409
law 8945
subst 8933 1409 208 8944 8946
subst 8930 1409 283 8932 8947
refl 8899
law 8949
subst 8929 208 283 8948 8950
subst 8903 8926 8904 8928 8951
subst 8903 8904 7 8925 8952
subst 8903 7 17 1412 8953
mp 8900 8901 8954
intro 8955
mp 1014 8898 8956
mp 8894 8957 1412
mp 5709 8890 8958
* 5280 5
s 8232
= 8960 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
* 3653 1
* 3652 3652
* 3652 8970
s 8971
= 8969 8972
imp 8973 89
all 8974
= 283 3652
imp 8976 89
all 8977
imp 8978 89
spec 946 975 1412
= 283 540
imp 8981 89
all 8982
imp 8983 89
imp 287 8984
imp 5886 8985
spec 834 183 1412
spec 8986 534 8987
mp 5882 8988 5917
mp 5173 8989 1412
mp 8979 8980 8990
* 535 1171
s 8992
* 8993 5
s 8217
= 8994 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
* 419 17
* 419 5279
* 9003 9004
+ 9005 5
* 5280 9006
= 9007 8961
imp 9008 89
all 9009
imp 9010 89
* 379 3652
* 2052 9012
+ 9013 1
spec 9000 9014 1412
* 3653 9014
* 4315 9013
s 9017
= 9016 9018
spec 9009 9013 1412
= 9007 1
* 3653 9013
+ 9022 8969
* 5280 9005
+ 9024 8960
= 9025 1
+ 9022 8972
* 5279 5279
* 5279 9028
s 9029
+ 9024 9030
= 9031 1
* 1088 9013
s 9033
+ 9022 9034
* 4228 9005
s 9036
+ 9024 9037
= 9038 1
+ 3653 1088
* 9040 9013
s 9041
+ 5280 4228
* 9043 9005
s 9044
* 1 9005
s 9046
= 9045 9047
= 1 4344
= 4344 1
+ 379 183
* 9051 745
s 9052
+ 419 379
* 9054 782
s 9055
= 9056 1
+ 3652 1088
s 9058
= 1 9043
+ 5280 1
+ 5279 1
s 9062
= 9061 9063
spec 11 3652 1412
spec 9064 1088 9065
refl 9040
law 9067
subst 9060 9040 9059 9066 9068
= 9056 208
* 9054 1
+ 543 559
= 9071 9072
+ 535 5
* 9074 1
+ 2984 59
= 9075 9076
all 9077
spec 80 379 1412
spec 9078 183 9079
spec 9073 745 9080
refl 9053
law 9082
subst 9070 9052 9058 9081 9083
subst 9057 9059 9040 9069 9084
* 1 782
s 9086
= 4344 9087
+ 379 17
s 9089
= 1 9054
addS 379 17
law 9092
refl 9051
law 9094
subst 9091 9051 9090 9093 9095
= 535 208
+ 419 127
= 1 9098
refl 9089
law 9100
subst 9099 9089 142 1412 9101
refl 419
law 9103
subst 9097 142 9089 9102 9104
subst 6530 9090 9051 9096 9105
refl 4315
law 9107
subst 9088 419 9051 9106 9108
subst 9050 9053 9040 9085 9109
subst 9049 4315 9040 9110 9108
refl 9042
law 9112
subst 9048 9040 4315 9111 9113
+ 9022 9033
s 9115
+ 9024 9036
s 9117
= 9118 208
= 1 9044
* 9043 1
* 5280 1
* 4228 1
+ 9122 9123
= 9121 9124
+ 8993 5
* 9126 1
* 8993 1
+ 9128 59
= 9127 9129
all 9130
spec 80 3653 1412
spec 9131 1088 9132
spec 9125 9013 9133
refl 9041
law 9135
subst 9120 9041 9115 9134 9136
refl 9116
law 9138
subst 9119 9115 9041 9137 9139
addS 9022 9033
law 9141
subst 9039 9116 9042 9140 9142
subst 9039 9042 9018 9114 9143
+ 9024 208
= 9031 9145
= 1 9036
= 9036 1
* 183 2052
* 745 9012
* 9149 9150
* 782 9004
* 1 9152
= 9153 9029
* 379 9003
= 1 9155
= 9155 1
* 379 668
* 419 3375
= 9159 543
refl 9158
law 9161
subst 9160 668 745 1412 9162
+ 8684 2549
+ 6987 9164
+ 5 9165
= 1 9159
= 9159 1
+ 5 6987
* 2427 9169
* 2607 6970
= 9171 1
+ 9169 9164
+ 6970 1
+ 17 8380
= 9174 9175
spec 2455 6987 2456
spec 9176 9164 9177
* 51 9169
* 127 9169
+ 9179 9180
* 51 6970
* 142 6970
+ 9182 9183
= 9184 1
+ 9169 9180
+ 6970 9183
= 9187 9174
= 9183 1
+ 2549 8684
+ 1 6988
= 8348 9191
spec 15 2549 1412
spec 9192 8684 9193
* 127 6987
+ 163 9195
* 142 6965
+ 161 9197
= 9198 1
+ 2549 9195
+ 6988 9197
= 9201 8348
= 9197 1
* 5 948
* 17 6959
= 9205 70
refl 9204
law 9207
subst 9206 948 6965 7376 9208
* 2549 17
* 6988 1
* 17 1667
= 9211 9212
spec 8416 127 8417
spec 9213 17 9214
* 163 17
* 161 127
= 9217 2562
refl 9216
law 9219
subst 9218 163 2549 7711 9220
= 1 9217
* 161 1
* 142 70
= 9223 9224
spec 7686 5 7687
spec 9225 17 9226
subst 9222 9216 9195 9227 9220
subst 9203 9216 9210 9221 9228
subst 9203 9210 9204 9215 9229
subst 9203 9204 8684 9209 9230
refl 9200
law 9232
subst 9202 9195 8684 9231 9233
+ 1 9197
= 9198 9235
refl 9196
law 9237
subst 9236 163 2549 7711 9238
subst 9199 9200 9190 9234 9239
* 142 25
+ 161 1667
= 9241 9242
* 534 8
+ 2545 1676
= 9244 9245
all 9246
spec 74 127 1412
spec 9247 5 9248
spec 9243 6987 9249
subst 9189 9196 9190 9240 9250
subst 9189 9190 9164 9194 9251
refl 9186
law 9253
subst 9188 9180 9164 9252 9254
+ 1 9183
= 9184 9256
= 9182 1
* 51 6987
+ 649 9259
+ 3549 7757
= 9261 1
+ 5 9259
+ 17 7757
= 9264 25
spec 56 6987 1412
refl 9263
law 9267
subst 9265 9259 6987 9266 9268
+ 1 7757
= 9261 9270
refl 9260
law 9272
subst 9271 649 5 7771 9273
subst 9262 9263 9169 9269 9274
spec 7778 6987 7784
subst 9258 9260 9169 9275 9276
refl 9181
law 9278
subst 9257 9179 9169 9277 9279
subst 9185 9186 9173 9255 9280
spec 7879 9169 7880
subst 9172 9181 9173 9281 9282
subst 9172 9173 9166 9178 9283
* 2427 668
* 2607 3375
= 9286 7877
= 3375 1
* 2488 5
* 2427 17
= 9290 1
+ 649 69
+ 3549 948
= 9293 1
+ 5 69
+ 17 948
= 9296 25
refl 9295
law 9298
subst 9297 69 6987 8585 9299
= 9293 8709
refl 9292
law 9302
subst 9301 649 5 7771 9303
subst 9294 9295 9169 9300 9304
= 7858 7861
spec 2598 17 2599
spec 9306 5 9307
subst 9291 9292 9169 9305 9308
= 3375 2522
= 379 1
spec 4779 51 4780
= 1 2439
= 2439 1
= 7335 208
refl 1614
law 9316
subst 9315 1613 17 2243 9317
addS 17 0
law 9319
subst 9314 1614 183 9318 9320
refl 1399
law 9322
subst 9313 1399 183 9321 9323
subst 9311 1399 2488 9312 9324
refl 668
law 9326
subst 9310 183 2488 9325 9327
subst 9288 9289 9169 9309 9328
refl 9285
law 9330
subst 9287 668 9169 9329 9331
* 1 3375
= 9159 9333
subst 9334 379 2427 7348 9162
subst 9168 9285 9170 9332 9335
subst 9168 9170 9166 9284 9336
subst 9167 9158 9166 9337 9162
+ 5 2549
* 2488 9339
+ 17 6988
* 2427 9341
= 9342 1
+ 6987 8684
+ 9339 9344
+ 6965 8783
+ 9341 9346
= 9347 1
+ 2549 9344
+ 5 9349
+ 6988 9346
+ 17 9351
= 9352 25
= 9351 1
+ 6987 9190
+ 6988 8783
+ 6965 9356
= 9357 8380
refl 9355
law 9359
subst 9358 9190 9164 9194 9360
+ 6988 8380
+ 6965 8348
= 9362 9363
+ 7097 8
+ 7097 1
+ 5 9366
= 9365 9367
all 9368
spec 34 2549 1412
spec 9369 6987 9370
spec 9364 8684 9371
subst 9354 9355 9165 9361 9372
refl 9350
law 9374
subst 9353 9349 9165 9373 9375
+ 9341 1
+ 17 8348
= 9377 9378
spec 2455 2549 2456
spec 9379 9344 9380
subst 9348 9350 9166 9376 9381
* 51 9339
* 17 9339
+ 9383 9384
* 51 9341
* 127 9341
+ 9386 9387
= 9388 1
+ 9339 9384
+ 9341 9387
= 9391 9377
= 9387 1
+ 69 8819
* 127 6988
+ 948 9395
= 9396 1
+ 6987 8819
+ 6965 9395
= 9399 8380
= 9395 1
* 6987 127
spec 8451 127 8452
* 948 142
= 9404 2523
refl 8829
law 9406
subst 9405 69 6987 8585 9407
= 1 9404
spec 8727 127 8728
subst 9409 8829 8819 9410 9407
subst 9401 8829 9402 9408 9411
subst 9401 9402 8684 9403 9412
refl 9398
law 9414
subst 9400 8819 8684 9413 9415
+ 1 9395
= 9396 9417
refl 9394
law 9419
subst 9418 69 6987 8585 9420
subst 9397 9398 9344 9416 9421
* 127 25
+ 948 315
= 9423 9424
spec 7183 5 7184
spec 9425 2549 9426
subst 9393 9394 9344 9422 9427
refl 9390
law 9429
subst 9392 9384 9344 9428 9430
+ 1 9387
= 9388 9432
= 9386 1
+ 649 8487
* 51 6988
+ 3549 9436
= 9437 1
+ 5 8487
+ 17 9436
= 9440 25
spec 56 2549 1412
refl 9439
law 9443
subst 9441 8487 2549 9442 9444
+ 1 9436
= 9437 9446
refl 9435
law 9448
subst 9447 649 5 7771 9449
subst 9438 9439 9339 9445 9450
spec 7778 2549 7784
subst 9434 9435 9339 9451 9452
refl 9385
law 9454
subst 9433 9383 9339 9453 9455
subst 9389 9390 9345 9431 9456
spec 9306 9339 9307
subst 9343 9385 9345 9457 9458
subst 9343 9345 9166 9382 9459
* 2488 2052
* 2427 9003
= 9462 7858
= 9003 1
* 2427 5
* 2607 17
= 9466 1
+ 649 163
+ 3549 161
= 9469 1
+ 5 163
+ 17 161
= 9472 25
refl 9471
law 9474
subst 9473 163 2549 7711 9475
+ 1 161
= 9469 9477
refl 9468
law 9479
subst 9478 649 5 7771 9480
subst 9470 9471 9339 9476 9481
spec 7879 5 7880
subst 9467 9468 9339 9482 9483
= 9003 2522
refl 2052
law 9486
subst 9485 379 2427 7348 9487
subst 9464 9465 9339 9484 9488
refl 9461
law 9490
subst 9463 2052 9339 9489 9491
* 1 9003
= 9155 9493
refl 9149
law 9495
subst 9494 183 2488 9325 9496
subst 9157 9461 9340 9492 9497
subst 9157 9340 9166 9460 9498
subst 9157 9166 9158 9338 9499
subst 9157 9158 3652 9163 9500
subst 9156 9149 3652 9501 9496
* 5279 1
= 9503 9029
= 1 9152
= 9152 1
* 745 379
* 9507 3652
* 782 419
* 9509 5279
* 1 5279
= 9510 9511
* 782 1
= 9513 9086
spec 66 745 1412
spec 9514 379 9515
refl 9508
law 9517
subst 9512 9507 3652 9516 9518
= 1 9510
* 9509 1
* 782 543
= 9521 9522
* 1171 5
* 9524 1
* 1171 59
= 9525 9526
all 9527
spec 86 745 1412
spec 9528 379 9529
spec 9523 3652 9530
subst 9520 9508 9150 9531 9518
subst 9506 9508 8970 9519 9532
refl 9150
law 9534
subst 9505 9150 8970 9533 9535
refl 8971
law 9537
subst 9504 8970 9150 9536 9538
subst 9154 3652 9149 9502 9539
* 9003 1
* 4228 9541
* 9155 9513
= 9542 9543
* 4274 59
* 1171 1
* 540 9546
= 9545 9547
all 9548
* 2998 59
* 790 70
= 9550 9551
all 9552
all 9553
spec 954 183 1412
spec 9554 745 9555
spec 9549 2052 9556
spec 9544 9012 9557
subst 9148 9151 8971 9540 9558
refl 9033
law 9560
subst 9147 9033 8971 9559 9561
refl 9027
law 9563
subst 9146 8971 9033 9562 9564
subst 9032 9035 9018 9144 9565
+ 9024 1
= 9025 9567
refl 9023
law 9569
subst 9568 8969 8972 1412 9570
subst 9026 9027 9018 9566 9571
+ 9005 1
* 5280 9573
+ 9024 9122
= 9574 9575
* 8993 8
+ 8994 9128
= 9577 9578
all 9579
spec 74 3653 1412
spec 9580 9013 9581
spec 9576 1 9582
subst 9021 9023 9018 9572 9583
mp 9019 9020 9584
intro 9585
mp 9011 9015 9586
intro 9587
mp 9002 1412 9588
intro 9589
gen 9590
mp 8975 8991 9591
intro 9592
dne 9593
mp 8968 1412 9594
intro 9595
gen 9596
mp 8887 8959 9597
intro 9598
dne 9599
mp 8884 1412 9600
intro 9601
gen 9602
mp 301 1412 9603
intro 9604
dne 9605
intro 9606
intro 9607
intro 9608
intro 9609
gen 9610
gen 9611
gen 9612
gen 9613
mp 996 8874 9614
intro 9615
* 6959 69
= 9617 1
* 127 83
* 127 69
* 142 9620
= 9621 1
* 127 7285
* 161 163
= 1 9624
spec 9225 70 9226
refl 950
law 9627
subst 9625 950 9623 9626 9628
= 9621 1667
= 9620 1
* 17 163
= 1 9632
= 9632 1
= 9632 70
refl 7285
law 9636
subst 9635 70 2522 2565 9637
subst 9634 8817 8680 8838 9638
subst 9633 7285 8680 9639 9637
* 17 64
= 9195 1
* 1 69
= 9204 59
refl 9643
law 9645
subst 9644 69 6987 8585 9646
* 2522 5
spec 8432 5 8433
* 70 5
= 9216 2522
refl 9650
law 9652
subst 9651 70 2522 2565 9653
= 1 9216
spec 8415 5 8442
subst 9655 9650 9641 9656 9653
subst 9642 9650 9648 9654 9657
subst 9642 9648 9643 9649 9658
subst 9642 9643 8680 9647 9659
= 9620 315
refl 83
law 9662
subst 9661 59 64 8408 9663
subst 9631 9641 8680 9660 9664
subst 9631 8680 7285 9640 9665
refl 9619
law 9667
subst 9630 83 7285 9666 9668
subst 9622 9623 950 9629 9669
spec 7685 59 7688
subst 9618 9619 950 9670 9671
gen 9672
gen 9673
gen 9674
gen 9675
mp 955 9616 9676
intro 9677
spec 938 1 1412
mp 287 9679 1412
* 17 455
s 9681
= 817 9682
imp 9683 89
all 9684
imp 9685 89
s 59
* 6 9687
= 9688 941
spec 9684 9687 1412
s 64
* 208 9691
* 1 1
* 1 9693
s 9694
= 9692 9695
subst 500 5 208 1412 2517
* 6 5
s 9698
* 3902 9699
= 9700 1
+ 9693 9694
+ 9693 9702
+ 9693 9703
+ 1 9704
+ 1 9705
+ 1 9706
+ 51 9707
+ 51 9708
* 208 208
* 208 9710
s 9711
* 6 353
s 9713
= 1 9714
= 9714 1
+ 9708 51
+ 350 940
+ 350 9718
+ 350 9719
+ 5 9720
+ 5 9721
+ 5 9722
+ 51 9723
+ 9724 51
= 9725 1
+ 9707 51
+ 51 9727
+ 9723 51
+ 51 9729
= 9730 283
= 9729 1
+ 51 9706
+ 1 9733
spec 7814 9706 7816
+ 9706 51
+ 1 9736
+ 9722 51
+ 5 9738
= 9739 8
= 9738 1
+ 51 9705
+ 1 9742
spec 7814 9705 7816
+ 9705 51
+ 1 9745
+ 9721 51
+ 5 9747
= 9748 8
= 9747 1
+ 51 9704
+ 1 9751
spec 7814 9704 7816
+ 9704 51
+ 1 9754
+ 9720 51
+ 5 9756
= 9757 8
= 9756 1
+ 51 9703
+ 9693 9760
+ 350 283
+ 51 359
= 9762 9763
+ 455 8
+ 5 456
= 9765 9766
all 9767
spec 34 9693 1412
spec 9768 51 9769
spec 9764 9703 9770
+ 9703 51
+ 9693 9772
+ 9719 51
+ 350 9774
= 9775 359
= 9774 1
+ 51 9702
+ 9693 9778
spec 9764 9702 9770
+ 9702 51
+ 9693 9781
+ 9718 51
+ 350 9783
= 9784 359
= 9783 1
+ 51 9694
+ 9693 9787
spec 9764 9694 9770
+ 9694 51
+ 9693 9790
+ 940 51
+ 350 9792
= 9793 359
+ 940 1
+ 1 940
= 9795 9796
spec 15 9694 1412
spec 9797 51 9798
refl 9791
law 9800
subst 9794 9790 9787 9799 9801
+ 9718 1
+ 350 9795
= 9803 9804
+ 455 5
+ 9806 1
= 9807 9765
all 9808
spec 23 9693 1412
spec 9809 9694 9810
spec 9805 51 9811
subst 9786 9791 9788 9802 9812
subst 9786 9788 9778 9789 9813
refl 9782
law 9815
subst 9785 9781 9778 9814 9816
+ 9719 1
+ 350 9803
= 9818 9819
spec 9809 9702 9810
spec 9820 51 9821
subst 9777 9782 9779 9817 9822
subst 9777 9779 9760 9780 9823
refl 9773
law 9825
subst 9776 9772 9760 9824 9826
+ 9720 1
+ 350 9818
= 9828 9829
spec 9809 9703 9810
spec 9830 51 9831
subst 9759 9773 9761 9827 9832
subst 9759 9761 9751 9771 9833
refl 9755
law 9835
subst 9758 9754 9751 9834 9836
+ 9721 1
+ 5 9828
= 9838 9839
spec 22 9704 6315
spec 9840 51 9841
subst 9750 9755 9752 9837 9842
subst 9750 9752 9742 9753 9843
refl 9746
law 9845
subst 9749 9745 9742 9844 9846
+ 9722 1
+ 5 9838
= 9848 9849
spec 22 9705 6315
spec 9850 51 9851
subst 9741 9746 9743 9847 9852
subst 9741 9743 9733 9744 9853
refl 9737
law 9855
subst 9740 9736 9733 9854 9856
+ 9723 1
+ 5 9848
= 9858 9859
spec 22 9706 6315
spec 9860 51 9861
subst 9732 9737 9734 9857 9862
subst 9732 9734 9708 9735 9863
refl 9728
law 9865
subst 9731 9727 9708 9864 9866
+ 9724 1
+ 51 9858
= 9868 9869
spec 8363 9707 8364
spec 9870 51 9871
subst 9726 9728 9709 9867 9872
s 9708
= 1 9725
+ 9708 0
s 9876
+ 9724 0
s 9878
= 9879 208
add0 9708
law 9881
refl 9877
law 9883
subst 9880 9876 9708 9882 9884
addS 9708 0
law 9886
subst 9726 9877 9874 9885 9887
refl 9717
law 9889
subst 9875 9717 9874 9888 9890
= 9714 208
= 9713 1
+ 1 9693
+ 1 9894
+ 51 9895
* 283 9896
+ 5 350
+ 5 9898
+ 51 9899
* 1602 9900
= 9901 1
+ 1 9703
+ 9896 9903
+ 5 9719
+ 9900 9905
= 9906 1
+ 9895 9903
+ 51 9908
+ 9899 9905
+ 51 9910
= 9911 283
= 9910 1
+ 9894 9903
+ 1 9914
+ 9898 9905
+ 5 9916
= 9917 8
= 9916 1
+ 9693 9903
+ 1 9920
+ 350 9905
+ 5 9922
= 9923 8
+ 350 8
+ 5 359
= 9925 9926
spec 9768 1 9769
spec 9927 9703 9928
refl 9921
law 9930
subst 9924 9920 9705 9929 9931
+ 9898 1
= 9933 9926
spec 22 9693 6315
spec 9934 9903 9935
subst 9919 9921 9706 9932 9936
refl 9915
law 9938
subst 9918 9914 9706 9937 9939
+ 9899 1
+ 5 9933
= 9941 9942
spec 22 9894 6315
spec 9943 9903 9944
subst 9913 9915 9707 9940 9945
refl 9909
law 9947
subst 9912 9908 9707 9946 9948
+ 9900 1
+ 51 9941
= 9950 9951
spec 8363 9895 8364
spec 9952 9903 9953
subst 9907 9909 9708 9949 9954
* 51 9896
* 1 9896
+ 9956 9957
* 51 9900
* 5 9900
+ 9959 9960
= 9961 1
+ 9896 9957
+ 9900 9960
= 9964 9950
= 9960 1
* 1 9895
+ 52 9967
* 5 9899
+ 2673 9969
= 9970 1
+ 1 9967
+ 5 9969
= 9973 8
= 9969 1
* 1 9894
+ 9693 9976
* 5 9898
+ 350 9978
= 9979 359
* 5 8
+ 350 59
= 9981 9982
spec 73 1 2683
spec 9983 9693 9984
refl 9977
law 9986
subst 9980 9976 9702 9985 9987
spec 9983 9894 9984
subst 9975 9977 9703 9988 9989
refl 9972
law 9991
subst 9974 9967 9703 9990 9992
+ 1 9969
= 9970 9994
refl 9968
law 9996
subst 9995 52 1 2691 9997
subst 9971 9972 9903 9993 9998
spec 2698 9895 2699
subst 9966 9968 9903 9999 10000
refl 9963
law 10002
subst 9965 9957 9903 10001 10003
+ 1 9960
= 9961 10005
= 9959 1
* 51 9895
+ 335 10008
* 51 9899
+ 335 10010
= 10011 1
+ 51 10008
+ 51 10010
= 10014 283
= 10010 1
* 51 9894
+ 55 10017
* 51 9898
+ 649 10019
= 10020 1
+ 1 10017
+ 5 10019
= 10023 8
= 10019 1
* 51 9693
+ 55 10026
* 51 350
+ 649 10028
= 10029 1
+ 1 10026
+ 5 10028
= 10032 8
spec 56 9693 1412
refl 10031
law 10035
subst 10033 10026 9693 10034 10036
+ 1 10028
= 10029 10038
refl 10027
law 10040
subst 10039 55 1 2587 10041
subst 10030 10031 9894 10037 10042
spec 7782 1 7783
spec 7781 9693 10044
subst 10025 10027 9894 10043 10045
refl 10022
law 10047
subst 10024 10017 9894 10046 10048
+ 1 10019
= 10020 10050
refl 10018
law 10052
subst 10051 55 1 2587 10053
subst 10021 10022 9895 10049 10054
spec 7781 9894 10044
subst 10016 10018 9895 10055 10056
refl 10013
law 10058
subst 10015 10008 9895 10057 10059
+ 1 10010
= 10011 10061
refl 10009
law 10063
subst 10062 335 51 8499 10064
subst 10012 10013 9896 10060 10065
spec 8506 9895 8507
subst 10007 10009 9896 10066 10067
refl 9958
law 10069
subst 10006 9956 9896 10068 10070
subst 9962 9963 9904 10004 10071
spec 2598 1 2599
spec 2597 9896 10073
subst 9902 9958 9904 10072 10074
subst 9902 9904 9708 9955 10075
* 283 9710
* 1602 353
= 10078 2595
= 353 1
* 283 283
* 1602 1602
= 10082 1
+ 283 9894
spec 8362 9894 8927
* 1 283
+ 8504 10086
* 51 1602
* 5 1602
+ 10088 10089
= 10090 1
+ 283 10086
+ 1602 10089
= 10093 8361
= 10089 1
+ 52 9693
+ 2673 350
+ 1 350
= 10097 10098
refl 10096
law 10100
subst 10099 52 1 2691 10101
spec 2698 1 2699
subst 10095 10096 9894 10102 10103
refl 10092
law 10105
subst 10094 10086 9894 10104 10106
+ 1 10089
= 10090 10108
= 10088 1
+ 335 649
= 10111 1
+ 51 55
+ 51 649
= 10114 283
refl 10113
law 10116
subst 10115 55 1 2587 10117
+ 1 649
= 10111 10119
refl 8505
law 10121
subst 10120 335 51 8499 10122
subst 10112 10113 283 10118 10123
spec 8506 1 8507
subst 10110 8505 283 10124 10125
refl 10087
law 10127
subst 10109 8504 283 10126 10128
subst 10091 10092 10084 10107 10129
spec 2597 283 10073
subst 10083 10087 10084 10130 10131
subst 10083 10084 9896 10085 10132
* 283 208
* 1602 6
= 10135 2595
refl 10134
law 10137
subst 10136 208 283 8948 10138
* 1 6
= 353 10140
refl 9710
law 10142
subst 10141 208 283 8948 10143
subst 10080 10134 10081 10139 10144
subst 10080 10081 9896 10133 10145
refl 10077
law 10147
subst 10079 9710 9896 10146 10148
* 1 353
= 9713 10150
refl 9711
law 10152
subst 10151 208 283 8948 10153
subst 9893 10077 9897 10149 10154
subst 9893 9897 9708 10076 10155
refl 9712
law 10157
subst 9892 9711 9708 10156 10158
subst 9716 9874 9717 9891 10159
subst 9716 9717 9709 9873 10160
subst 9715 9712 9709 10161 10158
+ 51 283
+ 51 9894
* 10163 10164
+ 51 1602
+ 51 9898
* 10166 10167
= 10168 1
+ 1 9903
+ 51 10170
+ 10164 10171
+ 5 9905
+ 51 10173
+ 10167 10174
= 10175 1
+ 9894 10171
+ 51 10177
+ 9898 10174
+ 51 10179
= 10180 283
= 10179 1
+ 9693 10171
+ 1 10183
+ 350 10174
+ 5 10185
= 10186 8
= 10185 1
+ 9693 10170
+ 51 10189
+ 350 10173
+ 51 10191
= 10192 283
= 10191 1
spec 9927 9903 9928
subst 10194 9921 9706 9932 10195
refl 10190
law 10197
subst 10193 10189 9706 10196 10198
spec 9764 10170 9770
subst 10188 10190 9733 10199 10200
refl 10184
law 10202
subst 10187 10183 9733 10201 10203
spec 9934 10171 9935
subst 10182 10184 9734 10204 10205
subst 10182 9734 9708 9735 10206
refl 10178
law 10208
subst 10181 10177 9708 10207 10209
+ 10167 1
+ 51 9933
= 10211 10212
spec 8363 9894 8364
spec 10213 10171 10214
subst 10176 10178 9709 10210 10215
* 51 10164
* 283 10164
+ 10217 10218
* 51 10167
* 1602 10167
+ 10220 10221
= 10222 1
+ 10164 10218
+ 10167 10221
= 10225 10211
= 10221 1
+ 1 9702
+ 10164 10228
+ 5 9718
+ 10167 10230
= 10231 1
+ 9894 10228
+ 51 10233
+ 9898 10230
+ 51 10235
= 10236 283
= 10235 1
+ 9693 10228
+ 1 10239
+ 350 10230
+ 5 10241
= 10242 8
spec 9927 9702 9928
refl 10240
law 10245
subst 10243 10239 9903 10244 10246
spec 9934 10228 9935
subst 10238 10240 10170 10247 10248
refl 10234
law 10250
subst 10237 10233 10170 10249 10251
spec 10213 10228 10214
subst 10232 10234 10171 10252 10253
* 1 10164
+ 10217 10255
* 5 10167
+ 10220 10257
= 10258 1
+ 10164 10255
+ 10167 10257
= 10261 10211
= 10257 1
+ 52 9976
+ 2673 9978
= 10265 1
+ 1 9976
+ 5 9978
= 10268 8
refl 10267
law 10270
subst 10269 9976 9702 9985 10271
+ 1 9978
= 10265 10273
refl 10264
law 10275
subst 10274 52 1 2691 10276
subst 10266 10267 10228 10272 10277
spec 2698 9894 2699
subst 10263 10264 10228 10278 10279
refl 10260
law 10281
subst 10262 10255 10228 10280 10282
+ 1 10257
= 10258 10284
= 10220 1
+ 335 10017
+ 335 10019
= 10288 1
+ 51 10017
+ 51 10019
= 10291 283
refl 10290
law 10293
subst 10292 10017 9894 10046 10294
= 10288 10050
refl 10287
law 10297
subst 10296 335 51 8499 10298
subst 10289 10290 10164 10295 10299
spec 8506 9894 8507
subst 10286 10287 10164 10300 10301
refl 10256
law 10303
subst 10285 10217 10164 10302 10304
subst 10259 10260 10229 10283 10305
spec 2597 10164 10073
subst 10227 10256 10229 10306 10307
subst 10227 10229 10171 10254 10308
refl 10224
law 10310
subst 10226 10218 10171 10309 10311
+ 1 10221
= 10222 10313
refl 10219
law 10315
subst 10314 10217 10164 10302 10316
subst 10223 10224 10172 10312 10317
* 10166 1
+ 55 2595
= 10319 10320
spec 2598 283 2599
spec 10321 10164 10322
subst 10169 10219 10172 10318 10323
subst 10169 10172 9709 10216 10324
* 208 1
s 10326
* 10163 10327
* 10166 9699
= 10329 10319
= 9699 1
+ 9894 51
+ 9898 51
= 10333 1
+ 51 9693
+ 1 10335
spec 7814 9693 7816
+ 9693 51
+ 1 10338
+ 350 51
+ 5 10340
= 10341 8
= 359 10098
spec 15 9693 1412
spec 10343 51 10344
refl 10339
law 10346
subst 10342 10338 10335 10345 10347
spec 9934 51 9935
subst 10334 10339 10336 10348 10349
subst 10334 10336 10164 10337 10350
s 9894
= 1 10333
+ 9894 0
s 10354
+ 9898 0
s 10356
= 10357 208
add0 9894
law 10359
refl 10355
law 10361
subst 10358 10354 9894 10360 10362
addS 9894 0
law 10364
subst 10334 10355 10352 10363 10365
refl 10332
law 10367
subst 10353 10332 10352 10366 10368
= 9699 208
= 9698 1
* 283 1
* 1602 5
= 10373 1
+ 55 9693
+ 649 350
= 10376 10098
refl 10375
law 10378
subst 10377 55 1 2587 10379
spec 2597 1 10073
subst 10374 10375 9894 10380 10381
= 9698 64
refl 10326
law 10384
subst 10383 208 283 8948 10385
subst 10371 10372 9894 10382 10386
refl 10327
law 10388
subst 10370 10326 9894 10387 10389
subst 10331 10352 10332 10369 10390
subst 10331 10332 10164 10351 10391
refl 10328
law 10393
subst 10330 10327 10164 10392 10394
* 1 9699
= 9700 10396
s 208
= 3902 1
+ 283 51
+ 1602 51
= 10401 1
+ 51 1409
+ 51 1460
= 10404 283
refl 10403
law 10406
subst 10405 1409 283 8932 10407
spec 8362 51 8927
subst 10402 10403 10163 10408 10409
s 283
= 1 10401
+ 283 0
s 10413
+ 1602 0
s 10415
= 10416 208
add0 283
law 10418
refl 10414
law 10420
subst 10417 10413 283 10419 10421
addS 283 0
law 10423
subst 10402 10414 10411 10422 10424
refl 10400
law 10426
subst 10412 10400 10411 10425 10427
= 3902 208
refl 10398
law 10430
subst 10429 208 283 8948 10431
subst 10399 10411 10400 10428 10432
subst 10399 10400 10163 10410 10433
* 10398 10327
refl 10435
law 10436
subst 10397 10398 10163 10434 10437
subst 9701 10328 10165 10395 10438
subst 9701 10165 9709 10325 10439
subst 9701 9709 9712 10162 10440
subst 9696 208 5 9697 10441
mp 9689 9690 10442
intro 10443
mp 9686 1412 10444
intro 10445
gen 10446
mp 211 9680 10447
intro 10448
dne 10449
intro 10450
gen 10451
mp 947 9678 10452
intro 10453
spec 213 1 1412
mp 287 1418 1412
mp 1414 10456 1450
intro 10457
mp 207 10455 10458
intro 10459
gen 10460
mp 939 10454 10461
intro 10462
= 8 379
imp 10464 89
all 10465
imp 10466 89
imp 10467 243
imp 287 10468
all 10469
imp 10470 927
imp 10471 89
imp 10472 89
imp 287 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 935 10478
all 10479
imp 888 243
imp 287 10481
all 10482
imp 10483 215
imp 10484 89
imp 10485 89
imp 287 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
ind 935
= 59 183
imp 10493 89
all 10494
imp 10495 89
imp 888 10496
imp 287 10497
all 10498
imp 117 89
imp 10499 10500
imp 10501 89
imp 10502 89
imp 720 10503
imp 10504 89
spec 10489 208 1412
mp 720 1412 8889
= 283 0
imp 10508 89
all 10509
imp 10510 89
spec 196 0 1412
spec 1569 1 1570
spec 1568 0 10513
mp 287 10514 1412
mp 888 10515 1412
mp 10511 10512 10516
intro 10517
dne 10518
intro 10519
intro 10520
gen 10521
mp 10499 1412 10522
mp 117 10523 5655
intro 10524
mp 10502 10507 10525
intro 10526
mp 10505 10506 10527
intro 10528
mp 10491 10492 10529
= 8 419
imp 10531 89
all 10532
imp 10533 89
imp 10534 243
imp 287 10535
all 10536
imp 1135 89
imp 10537 10538
imp 10539 89
imp 10540 89
imp 287 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
* 5 183
= 283 10547
imp 10548 89
all 10549
imp 10550 89
* 17 379
= 59 10552
imp 10553 89
all 10554
imp 10555 89
imp 10467 10556
imp 287 10557
all 10558
= 128 10547
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10559 10564
imp 10565 89
imp 10566 89
imp 10551 10567
imp 10568 89
spec 10544 10140 1412
= 283 183
imp 10571 89
all 10572
imp 10573 89
spec 834 1 1412
spec 833 6 10575
mp 287 10576 1412
spec 720 5 1412
mp 10574 10577 10578
mp 10551 1412 10579
= 1 183
imp 10581 89
= 70 163
imp 10583 89
all 10584
imp 10585 89
imp 1513 10586
spec 918 1 1412
spec 917 5 10588
spec 10587 183 10589
imp 963 495
imp 287 10591
spec 10592 1 1412
mp 287 10593 1412
spec 231 17 8198
spec 224 183 8196
mp 10467 10596 1412
mp 10582 10597 1412
mp 571 10595 10598
mp 923 10594 10599
mp 243 10590 10600
mp 10556 1412 10601
intro 10602
= 64 10547
spec 10554 5 1412
= 2522 10552
subst 246 1 183 1412 1449
* 1 379
= 559 10608
spec 66 183 1412
spec 10609 5 10610
subst 10606 183 1 10607 10611
mp 10604 10605 10612
intro 10613
mp 10556 1412 10614
intro 10615
mp 10582 10603 10616
intro 10617
dne 10618
intro 10619
intro 10620
gen 10621
mp 10559 1412 10622
= 8 10547
imp 10624 89
all 10625
imp 10626 89
spec 1485 10140 1499
mp 136 10628 1412
spec 293 1 1412
spec 292 6 10630
mp 10574 10631 10578
mp 10627 10629 10632
mp 10563 10623 10633
intro 10634
mp 10566 10580 10635
intro 10636
mp 10569 10570 10637
intro 10638
intro 10639
mp 136 1412 1412
intro 10641
intro 10642
mp 928 1412 10643
intro 10644
dne 10645
mp 136 10640 10646
intro 10647
mp 926 1412 1412
intro 10649
intro 10650
mp 928 1412 10651
intro 10652
dne 10653
mp 926 10648 10654
intro 10655
mp 929 1412 1412
intro 10657
intro 10658
mp 931 1412 10659
intro 10660
dne 10661
mp 929 10656 10662
intro 10663
mp 931 1412 4947
intro 10665
dne 10666
mp 287 10664 10667
intro 10668
mp 932 10669 1412
mp 10546 1412 10670
intro 10671
gen 10672
mp 934 1412 10673
intro 10674
dne 10675
intro 10676
gen 10677
mp 10480 10530 10678
gen 10679
mp 937 10463 10680
intro 10681
= 1667 948
imp 10683 89
all 10684
imp 10685 89
* 127 64
= 10687 69
spec 10684 64 1412
* 142 6987
= 10690 1
* 315 5
* 3176 17
= 10693 2522
refl 10692
law 10695
subst 10694 315 17 1412 10696
= 1 10693
spec 7686 1 7687
spec 7215 5 10699
subst 10698 10692 10687 10700 10696
subst 10691 10692 69 10697 10701
mp 10688 10689 10702
intro 10703
mp 10686 1412 10704
intro 10705
gen 10706
mp 318 1412 10707
intro 10708
dne 10709
intro 10710
gen 10711
gen 10712
gen 10713
mp 919 10682 10714
intro 10715
= 51 656
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 654 10721
imp 10722 89
= 51 593
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 591 10728
imp 10729 89
= 51 679
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 677 10735
imp 10736 89
imp 10730 10737
imp 667 10738
all 10739
all 10740
imp 10723 89
imp 10741 10742
imp 10743 89
imp 10744 89
imp 10723 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
spec 909 51 1412
s 335
= 235 10752
imp 10753 89
all 10754
imp 10755 89
* 1 10752
+ 10757 51
= 51 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10756 10763
imp 10764 89
* 183 51
s 10766
= 7 10767
imp 10768 89
all 10769
imp 10770 89
* 1 10767
+ 10772 5
= 51 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 10771 10778
imp 10779 89
* 671 51
s 10781
= 670 10782
imp 10783 89
all 10784
imp 10785 89
* 1 10782
+ 10787 668
= 51 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10786 10793
imp 10794 89
imp 10780 10795
imp 667 10796
all 10797
all 10798
imp 10765 89
imp 10799 10800
imp 10801 89
imp 10802 89
imp 10765 10803
imp 10804 89
spec 10748 51 1412
+ 234 0
= 10807 10752
spec 10754 0 1412
= 10807 1
+ 51 51
= 1 10752
= 10752 1
= 1 10811
= 10811 1
+ 51 0
s 10816
= 10817 208
add0 51
law 10819
refl 10817
law 10821
subst 10818 10816 51 10820 10822
addS 51 0
law 10824
subst 10815 10817 234 10823 10825
refl 10811
law 10827
subst 10814 10811 234 10826 10828
= 10752 208
refl 10752
law 10831
subst 10830 335 51 8499 10832
subst 10813 234 10811 10829 10833
subst 10812 10752 10811 10834 10832
+ 10811 0
add0 10811
law 10837
= 10807 8934
refl 10807
law 10840
subst 10839 234 10811 10829 10841
subst 10810 10836 10811 10838 10842
subst 10810 10811 10752 10835 10843
mp 10808 10809 10844
intro 10845
mp 10756 1412 10846
* 0 10752
+ 10848 51
= 51 10849
spec 10760 0 1412
= 1 10849
= 10849 1
= 10849 1409
= 10848 1
* 0 10811
spec 49 10811 1412
= 10848 48
refl 10848
law 10859
subst 10858 10752 10811 10834 10860
subst 10855 10856 0 10857 10861
refl 10849
law 10863
subst 10854 10848 0 10862 10864
subst 10853 1453 51 1463 10865
subst 10852 10849 51 10866 10864
mp 10850 10851 10867
intro 10868
mp 10762 10847 10869
intro 10870
mp 10765 1412 10871
mp 10799 1412 5058
mp 10765 10873 10871
intro 10874
mp 10802 10872 10875
intro 10876
mp 10805 10806 10877
intro 10878
mp 10750 10751 10879
intro 10880
mp 911 10716 10881
intro 10882
+ 127 17
= 1667 10884
imp 10885 89
all 10886
= 1676 127
imp 10888 89
all 10889
imp 10890 89
+ 142 127
+ 10892 1
= 10893 142
imp 10894 89
all 10895
imp 10896 89
= 17 0
subst 3000 17 0 1412 3008
spec 102 142 1412
subst 1695 0 17 10899 10900
intro 10901
= 128 0
imp 10903 89
all 10904
imp 10905 89
spec 889 17 1412
+ 127 142
+ 10908 1
+ 0 142
= 10909 10910
imp 10911 89
all 10912
imp 10913 89
+ 0 5
= 2632 10915
imp 10916 89
all 10917
imp 10918 89
= 143 0
imp 10920 89
all 10921
imp 10922 89
imp 10919 10923
+ 1051 1
= 10925 18
imp 10926 89
all 10927
imp 10928 89
imp 10929 1490
all 10930
spec 181 17 1412
spec 10931 0 10932
spec 10924 127 10933
= 10893 10910
imp 10935 89
all 10936
imp 10937 89
= 10909 10892
imp 10939 89
all 10940
imp 10941 89
+ 142 534
+ 10943 1
+ 534 142
= 10944 10945
imp 10946 89
all 10947
imp 10948 89
+ 10945 1
= 10950 5
imp 10951 89
all 10952
imp 10953 89
= 10944 5
imp 10955 89
all 10956
imp 10957 89
imp 10954 10958
imp 10949 10959
+ 0 127
+ 534 745
+ 10962 1
= 10963 17
imp 10964 89
all 10965
imp 10966 89
= 10963 5
imp 10968 89
all 10969
imp 10970 89
imp 123 10971
imp 10967 10972
all 10973
+ 17 127
spec 140 10975 1412
spec 10974 10884 10976
spec 10960 10961 10977
= 10975 10884
= 10908 1
imp 10980 10958
spec 125 10975 1412
spec 10981 10884 10982
= 1 10892
spec 2445 17 2446
refl 10884
law 10986
subst 10984 10884 10975 10985 10987
mp 10979 10983 10988
mp 10942 10978 10989
= 143 10910
imp 10991 89
all 10992
imp 10993 89
= 10950 534
imp 10995 89
all 10996
imp 10997 89
imp 1494 10954
imp 10998 10999
+ 745 534
+ 11001 1
= 11002 17
imp 11003 89
all 11004
imp 11005 89
= 11002 5
imp 11007 89
all 11008
imp 11009 89
imp 123 11010
imp 11006 11011
all 11012
spec 140 10884 1412
spec 11013 127 11014
spec 11000 10961 11015
mp 10897 11016 1412
= 127 10961
spec 5865 10961 5866
= 1 10910
spec 3 127 1412
refl 10961
law 11022
subst 11020 10961 127 11021 11023
mp 11018 11019 11024
mp 10994 11017 11025
mp 10938 10990 11026
mp 10914 10934 11027
mp 10906 10907 11028
mp 10898 10902 11029
intro 11030
+ 2545 1
= 11032 142
imp 11033 89
all 11034
imp 11035 89
= 10893 2545
imp 11037 89
all 11038
imp 11039 89
* 745 17
= 10950 11041
imp 11042 89
all 11043
imp 11044 89
+ 11041 1
= 11046 5
imp 11047 89
all 11048
imp 11049 89
imp 11050 10954
imp 11045 11051
spec 11013 1667 11014
spec 11052 127 11053
= 10884 1667
= 10892 1
imp 11056 10954
spec 125 10884 1412
spec 11057 1667 11058
= 1 2545
refl 1667
law 11061
subst 11060 1667 10884 1412 11062
mp 11055 11059 11063
mp 11040 11054 11064
* 534 17
+ 11066 1
= 11067 142
imp 11068 89
all 11069
imp 11070 89
= 11032 11066
imp 11072 89
all 11073
imp 11074 89
* 745 127
= 11046 11076
imp 11077 89
all 11078
imp 11079 89
+ 11076 1
= 11081 5
imp 11082 89
all 11083
imp 11084 89
imp 11085 11050
imp 11080 11086
* 782 127
+ 11088 1
= 11089 17
imp 11090 89
all 11091
imp 11092 89
= 11089 5
imp 11094 89
all 11095
imp 11096 89
imp 123 11097
imp 11093 11098
all 11099
spec 140 1667 1412
spec 11100 3176 11101
spec 11087 127 11102
= 1486 534
imp 11104 89
all 11105
imp 11106 89
= 4525 745
imp 11108 89
all 11109
imp 11110 89
= 11046 6816
imp 11112 89
all 11113
imp 11114 89
imp 123 11115
imp 11111 11116
= 4540 782
imp 11118 89
all 11119
imp 11120 89
* 782 17
+ 11122 1
* 782 5
= 11123 11124
imp 11125 89
all 11126
imp 11127 89
imp 123 11128
imp 11121 11129
all 11130
= 4556 127
imp 11132 89
all 11133
imp 11134 89
* 1171 17
+ 11136 1
= 11137 163
imp 11138 89
all 11139
imp 11140 89
imp 123 11141
imp 11135 11142
all 11143
all 11144
spec 172 142 1412
spec 11145 142 11146
spec 11131 1 11147
spec 11117 5 11148
spec 107 142 1412
mp 11107 11149 11150
imp 927 923
spec 221 5 1412
spec 11152 1 11153
mp 215 11154 1412
mp 219 11151 11155
mp 11075 11103 11156
= 3176 127
= 11066 1
imp 11159 11085
spec 125 3176 1412
spec 11160 127 11161
mp 11158 11162 1412
mp 11071 11157 11163
mp 11036 11065 11164
mp 10897 11031 11165
mp 10891 1412 11166
intro 11167
= 1687 142
imp 11169 89
all 11170
imp 11171 89
spec 11170 1 1412
+ 142 1676
= 11174 10892
= 6828 2444
= 6816 142
imp 11176 11177
+ 1 11122
= 11179 13
= 11122 5
imp 11180 11181
all 11182
spec 46 1676 1412
spec 11183 127 11184
spec 11178 142 11185
+ 534 6816
= 11187 1
+ 11066 1676
+ 11076 6816
= 11190 1
* 534 25
* 745 150
= 11193 1
= 11193 1687
refl 11192
law 11196
subst 11195 25 5 1412 11197
subst 11194 2545 10892 1412 11198
= 1 11193
* 745 128
+ 11076 1687
= 11201 11202
* 782 8
+ 11124 9513
= 11204 11205
all 11206
spec 74 534 1412
spec 11207 17 11208
spec 11203 1 11209
subst 11200 11192 11189 11210 11197
subst 11191 11192 10892 11199 11211
= 11187 6828
= 1 11076
refl 11066
law 11215
subst 11214 11066 142 1412 11216
refl 11174
law 11218
subst 11213 142 11066 11217 11219
subst 11188 11189 10892 11212 11220
mp 11175 11186 11221
mp 10888 11173 11222
intro 11223
mp 11172 1412 11224
intro 11225
gen 11226
mp 122 1412 11227
intro 11228
dne 11229
mp 10891 1412 11230
intro 11231
mp 215 11168 11232
intro 11233
dne 11234
mp 10891 1412 11235
intro 11236
gen 11237
mp 10887 1412 11238
intro 11239
dne 11240
mp 1671 1412 11241
intro 11242
gen 11243
mp 318 1412 11244
intro 11245
dne 11246
intro 11247
intro 11248
gen 11249
gen 11250
gen 11251
mp 899 10883 11252
intro 11253
spec 229 1 1412
spec 228 0 11255
mp 888 11256 1412
mp 112 11257 7965
intro 11258
gen 11259
mp 890 11254 11260
intro 11261
= 51 1
imp 11263 89
imp 239 11264
spec 204 51 1412
spec 11265 1 11266
mp 239 11267 1580
subst 246 1 51 1412 1449
mp 11263 11268 11269
intro 11270
spec 880 1 1412
mp 879 11272 1412
mp 244 11271 11273
intro 11274
intro 11275
gen 11276
mp 884 11262 11277
intro 11278
spec 874 1 1412
spec 873 51 11280
mp 879 11281 1412
spec 97 1 1412
mp 97 11282 11283
intro 11284
gen 11285
mp 881 11279 11286
intro 11287
imp 923 2181
imp 136 11289
spec 229 5 1412
spec 11290 1 11291
imp 207 136
imp 323 11293
spec 297 5 1412
spec 11294 1 11295
mp 276 11296 1412
mp 207 11297 1412
mp 123 11292 11298
spec 296 5 1595
mp 243 11300 1412
mp 278 11301 1412
mp 219 11299 11302
mp 119 1412 11303
intro 11304
subst 500 5 0 1412 2517
subst 119 0 5 11306 1412
intro 11307
= 48 17
imp 11309 89
all 11310
imp 11311 89
spec 271 5 1412
subst 495 1 0 1412 1412
mp 11312 11313 11314
mp 277 11308 11315
subst 246 1 5 11316 1449
mp 119 1412 11317
intro 11318
mp 207 11305 11319
intro 11320
dne 11321
mp 119 1412 11322
intro 11323
subst 2181 0 1 1450 1412
intro 11325
spec 271 1 1412
subst 243 5 0 1412 1412
mp 270 11327 11328
mp 206 11326 11329
mp 119 1412 11330
intro 11331
mp 278 11324 11332
intro 11333
dne 11334
intro 11335
intro 11336
gen 11337
gen 11338
mp 875 11288 11339
intro 11340
imp 781 287
all 11342
imp 870 11343
all 11344
imp 714 287
all 11346
ind 870
spec 720 0 1412
subst 287 51 1 2858 11349
intro 11350
gen 11351
mp 11347 11348 11352
= 5 559
imp 11354 89
imp 1442 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 2820 11360
spec 826 5 1412
spec 11361 1 11362
mp 781 11363 1412
subst 500 5 817 1412 2517
spec 8986 1 8987
mp 5882 11366 5917
spec 1443 1 1412
mp 816 11368 1412
mp 287 11367 11369
subst 287 817 5 11365 11370
intro 11371
mp 818 1412 1412
intro 11373
intro 11374
mp 820 1412 11375
intro 11376
dne 11377
mp 818 11372 11378
intro 11379
mp 816 1412 1412
intro 11381
intro 11382
mp 820 1412 11383
intro 11384
dne 11385
mp 816 11380 11386
intro 11387
mp 821 11388 1412
mp 428 1412 11389
intro 11390
gen 11391
mp 823 11364 11392
intro 11393
dne 11394
intro 11395
gen 11396
intro 11397
gen 11398
mp 11345 11353 11399
mp 871 11341 11400
intro 11401
+ 335 1
= 11403 69
imp 11404 89
all 11405
imp 11406 89
= 11403 5
imp 11408 89
all 11409
imp 11410 89
imp 11411 287
imp 339 11412
spec 1569 335 1570
spec 11413 59 11414
= 51 335
imp 11263 287
spec 125 51 1412
spec 11417 335 11418
= 1 335
refl 335
law 11421
subst 11420 335 51 8499 11422
mp 11416 11419 11423
mp 339 11415 11424
= 11403 163
imp 11426 89
all 11427
imp 11428 89
imp 287 11429
imp 1069 11430
= 5897 3176
imp 11432 89
all 11433
imp 11434 89
imp 123 11435
imp 959 11436
all 11437
spec 5912 5 5913
spec 11438 51 11439
spec 11431 1 11440
mp 428 11441 1412
mp 287 11442 1412
mp 11407 11425 11443
intro 11444
intro 11445
gen 11446
gen 11447
mp 835 11402 11448
intro 11449
imp 2872 89
= 127 543
imp 11452 89
imp 1557 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
s 2998
= 7 11459
imp 11460 89
all 11461
imp 11462 89
* 1 11459
+ 11464 5
= 127 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11463 11470
imp 11471 89
imp 11472 89
all 11473
imp 3481 89
all 11475
imp 11476 89
all 11477
spec 743 5 1412
spec 11478 1 11479
spec 741 127 11480
= 142 2984
imp 11482 89
imp 2001 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
spec 11486 1 1412
= 142 656
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 654 11494
imp 11495 89
= 745 593
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 591 11501
imp 11502 89
= 745 679
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 677 11508
imp 11509 89
imp 11503 11510
imp 1355 11511
all 11512
all 11513
= 184 1360
imp 11515 89
all 11516
imp 11517 89
+ 1365 17
= 142 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 89
imp 11514 11527
imp 11528 89
imp 11529 89
imp 11496 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
spec 1555 17 1412
= 235 3550
imp 11537 89
all 11538
imp 11539 89
+ 3555 51
= 127 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
* 671 142
s 11549
= 670 11550
imp 11551 89
all 11552
imp 11553 89
* 1 11550
+ 11555 668
= 534 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11554 11561
imp 11562 89
imp 1228 11563
imp 786 11564
all 11565
all 11566
imp 11567 11473
imp 11568 89
imp 11569 89
imp 11548 11570
imp 11571 89
spec 11533 5 1412
mp 11548 1412 1412
= 465 1747
imp 11575 89
all 11576
imp 11577 89
* 384 534
s 11579
= 3667 11580
imp 11581 89
all 11582
imp 11583 89
* 1 11580
+ 11585 2052
= 745 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11584 11591
imp 11592 89
imp 4313 11593
imp 11578 11594
* 671 745
s 11596
= 670 11597
imp 11598 89
all 11599
imp 11600 89
* 1 11597
+ 11602 668
= 782 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11601 11608
imp 11609 89
imp 1102 11610
imp 2952 11611
all 11612
spec 11613 5 1412
spec 11595 1 11614
= 4540 1530
imp 11616 89
all 11617
imp 11618 89
imp 4560 3638
imp 4826 11620
spec 5045 745 5046
spec 11621 746 11622
mp 786 11623 1412
spec 117 745 1412
mp 11619 11624 11625
mp 2765 11615 11626
mp 1228 11627 1412
intro 11628
intro 11629
gen 11630
gen 11631
mp 11567 1412 11632
mp 11472 11633 1412
intro 11634
mp 11569 11574 11635
intro 11636
mp 11572 11573 11637
intro 11638
mp 11535 11536 11639
intro 11640
mp 1557 1412 11641
+ 791 1
* 2769 17
s 11644
= 11643 11645
imp 11646 89
all 11647
imp 11648 89
* 1 11645
+ 11650 790
= 127 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11649 11656
imp 11657 89
= 420 11645
imp 11659 89
all 11660
imp 11661 89
+ 11650 142
= 127 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
* 2880 127
s 11671
= 1953 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 534
= 142 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
= 7 11672
imp 11686 89
all 11687
imp 11688 89
+ 11677 5
= 142 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11689 11695
imp 11696 89
imp 11697 2997
imp 11685 11698
* 2956 142
s 11700
= 184 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 17
= 534 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
= 7 11701
imp 11715 89
all 11716
imp 11717 89
+ 11706 5
= 534 11719
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 11718 11724
imp 11725 89
imp 11726 119
imp 11714 11727
all 11728
imp 4313 119
imp 4301 11730
all 11731
all 11732
= 782 622
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 620 11738
imp 11739 89
= 782 634
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 633 11745
imp 11746 89
imp 11747 119
imp 11740 11748
all 11749
all 11750
all 11751
spec 647 17 1412
spec 11752 5 11753
spec 11733 419 11754
spec 11729 127 11755
spec 11699 543 11756
mp 11670 11757 1412
= 1953 535
imp 11759 89
all 11760
imp 11761 89
= 4787 746
imp 11763 89
all 11764
imp 11765 89
* 746 127
s 11767
= 7 11768
imp 11769 89
all 11770
imp 11771 89
* 1 11768
+ 11773 5
= 142 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11772 11779
imp 11780 89
+ 1360 1
= 11782 11672
imp 11783 89
all 11784
imp 11785 89
+ 11677 1359
= 142 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11786 11792
imp 11793 89
imp 11781 11794
imp 11766 11795
imp 2765 11564
all 11797
spec 11798 142 1412
spec 11796 1 11799
spec 107 419 1412
mp 11762 11800 11801
mp 11472 11802 1412
mp 11658 11758 11803
mp 11452 11642 11804
intro 11805
mp 11455 11489 11806
intro 11807
mp 11488 1412 11808
intro 11809
gen 11810
mp 11474 11481 11811
intro 11812
dne 11813
intro 11814
mp 769 1412 1412
intro 11816
intro 11817
mp 771 1412 11818
intro 11819
dne 11820
mp 769 11815 11821
intro 11822
mp 753 1412 1412
intro 11824
intro 11825
mp 771 1412 11826
intro 11827
dne 11828
mp 753 11823 11829
intro 11830
mp 772 1412 1412
intro 11832
intro 11833
mp 774 1412 11834
intro 11835
dne 11836
mp 772 11831 11837
intro 11838
mp 774 1412 4204
intro 11840
dne 11841
mp 663 11839 11842
intro 11843
mp 775 11844 1412
mp 11458 1412 11845
intro 11846
gen 11847
mp 777 1412 11848
intro 11849
dne 11850
mp 11451 1412 11851
intro 11852
gen 11853
mp 780 1412 11854
intro 11855
dne 11856
intro 11857
gen 11858
gen 11859
mp 827 11450 11860
intro 11861
imp 609 89
all 11863
+ 1046 5
= 11865 17
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 633 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
* 208 5
spec 732 11876 1412
spec 11875 17 11877
imp 641 89
all 11879
imp 11880 89
spec 11879 1 1412
= 11865 534
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 633 11887
imp 11888 89
imp 11889 641
* 976 1
+ 11891 5
= 11892 745
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 3340 11897
imp 11898 89
imp 11899 3349
all 11900
= 602 782
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 591 11906
imp 11907 89
= 782 593
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 591 11913
imp 11914 89
imp 11908 11915
all 11916
all 11917
spec 737 127 1412
spec 11918 17 11919
spec 11901 5 11920
spec 11890 1 11921
mp 609 11922 1412
mp 600 11882 11923
intro 11924
mp 11881 1412 11925
intro 11926
gen 11927
mp 11864 11878 11928
intro 11929
dne 11930
gen 11931
gen 11932
gen 11933
mp 744 11862 11934
intro 11935
mp 591 1412 1412
intro 11937
intro 11938
mp 608 1412 11939
intro 11940
dne 11941
mp 591 1412 11942
mp 606 1412 1412
intro 11944
intro 11945
mp 608 1412 11946
intro 11947
dne 11948
spec 624 1 1412
= 534 1
+ 5768 17
= 11952 42
= 1046 621
spec 66 587 1412
spec 11954 1 11955
refl 602
law 11957
subst 11953 601 592 11956 11958
= 1 11952
subst 11960 602 142 1412 11958
subst 11951 602 593 11959 11961
mp 594 11950 11962
intro 11963
mp 626 1412 11964
intro 11965
gen 11966
mp 605 11949 11967
intro 11968
dne 11969
mp 597 11943 11970
intro 11971
intro 11972
gen 11973
gen 11974
gen 11975
gen 11976
mp 738 11936 11977
intro 11978
= 572 183
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 571 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 731 11989
all 11990
= 7 183
imp 11992 89
all 11993
imp 11994 89
+ 817 5
= 11996 0
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
ind 731
+ 58 0
= 12008 0
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 720 12013
imp 12014 89
spec 12004 0 1412
* 208 0
+ 12017 0
= 12018 0
spec 12010 0 1412
* 6 0
+ 12021 0
= 12022 1
mul0 208
law 12024
add0 12017
law 12026
subst 12023 12017 0 12025 12027
mp 12019 12020 12028
intro 12029
mp 12012 10507 12030
intro 12031
mp 12015 12016 12032
intro 12033
mp 12006 12007 12034
+ 543 5
= 12036 379
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 7983 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
mp 725 1412 1412
intro 12047
intro 12048
mp 727 1412 12049
intro 12050
dne 12051
+ 2984 5
= 12053 419
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 8074 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
= 6 379
imp 12064 89
= 3589 419
imp 12066 89
all 12067
imp 12068 89
+ 543 183
= 12070 379
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12069 12075
imp 12076 89
spec 12061 6 1412
imp 1601 89
= 385 5
imp 12080 89
all 12081
imp 12082 89
imp 12079 12083
imp 3638 12084
spec 225 6 1412
spec 12085 379 12086
mp 4990 12087 1412
mp 12065 12088 1412
mp 12069 1412 12089
+ 559 6
= 12091 183
spec 12072 1 1412
+ 540 183
= 12094 1
s 572
+ 540 17
s 12097
= 12098 208
refl 12096
law 12100
subst 12099 572 17 1412 12101
addS 559 5
law 12103
subst 12095 12096 183 12102 12104
mp 12092 12093 12105
intro 12106
mp 12074 12090 12107
intro 12108
mp 12077 12078 12109
intro 12110
mp 12063 1412 12111
intro 12112
+ 543 0
= 12114 379
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 5886 12119
imp 12120 89
spec 12061 0 1412
spec 720 127 1412
mp 5886 1412 12123
* 379 208
+ 12125 0
= 12126 183
spec 12116 208 1412
* 419 6
+ 12129 0
= 12130 1
+ 559 379
+ 540 419
= 12133 1
+ 64 1
+ 64 183
= 12135 12136
= 1 419
refl 6
law 12139
subst 10581 6 379 1412 12140
refl 379
law 12142
subst 12138 379 6 12141 12143
+ 58 6
refl 12145
law 12146
subst 12137 6 379 12144 12147
subst 12134 12091 183 12105 12148
mulS 379 1
law 12150
add0 12125
law 12152
subst 12131 12125 12132 12151 12153
subst 12131 12132 183 12149 12154
mp 12127 12128 12155
intro 12156
mp 12118 12124 12157
intro 12158
mp 12121 12122 12159
intro 12160
mp 12063 1412 12161
intro 12162
mp 12065 12113 12163
intro 12164
dne 12165
mp 12063 1412 12166
intro 12167
gen 12168
mp 724 12052 12169
intro 12170
dne 12171
intro 12172
mp 571 1412 1412
intro 12174
intro 12175
mp 727 1412 12176
intro 12177
dne 12178
mp 571 12173 12179
mp 12046 1412 12180
intro 12181
gen 12182
mp 730 1412 12183
intro 12184
dne 12185
intro 12186
gen 12187
mp 11991 12035 12188
gen 12189
mp 733 11979 12190
intro 12191
imp 112 720
spec 190 0 1412
spec 12193 1 12194
mp 112 12195 7965
gen 12196
mp 721 12192 12197
intro 12198
= 17 51
= 420 3550
imp 12201 89
all 12202
imp 12203 89
+ 3555 142
= 127 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
= 127 1
imp 3563 12213
imp 12212 12214
= 184 3512
imp 12216 89
all 12217
imp 12218 89
+ 3517 17
= 142 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12219 12225
imp 12226 89
= 7 3512
imp 12228 89
all 12229
imp 12230 89
+ 3517 5
= 142 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 119
imp 12227 12240
all 12241
= 745 622
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 620 12247
imp 12248 89
= 745 634
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 633 12254
imp 12255 89
imp 12256 119
imp 12249 12257
all 12258
all 12259
all 12260
spec 647 5 1412
spec 12261 1 12262
spec 645 0 12263
spec 12242 17 12264
spec 12215 51 12265
mp 702 12266 1412
mp 663 12267 1412
intro 12268
mp 702 1412 1412
intro 12270
intro 12271
mp 704 1412 12272
intro 12273
dne 12274
mp 702 12269 12275
intro 12276
mp 690 1412 1412
intro 12278
intro 12279
mp 704 1412 12280
intro 12281
dne 12282
mp 690 12277 12283
intro 12284
mp 705 1412 1412
intro 12286
intro 12287
mp 707 1412 12288
intro 12289
dne 12290
mp 705 12285 12291
intro 12292
mp 707 1412 4204
intro 12294
dne 12295
mp 663 12293 12296
intro 12297
mp 708 12298 1412
mp 12200 1412 12299
intro 12300
gen 12301
mp 710 1412 12302
intro 12303
dne 12304
mp 403 1412 12305
intro 12306
gen 12307
mp 713 1412 12308
intro 12309
dne 12310
intro 12311
gen 12312
mp 716 12199 12313
intro 12314
+ 1046 17
= 12316 534
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 620 12321
imp 12322 89
+ 5939 127
= 12324 745
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 5749 12329
imp 12330 89
= 7 5098
imp 12332 89
all 12333
imp 12334 89
+ 5939 5
= 12336 745
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12335 12341
imp 12342 89
imp 12343 2181
imp 12331 12344
+ 5951 17
= 12346 782
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 5133 12351
imp 12352 89
= 7 5129
imp 12354 89
all 12355
imp 12356 89
+ 5951 5
= 12358 782
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 12357 12363
imp 12364 89
imp 12365 119
imp 12353 12366
all 12367
= 560 1171
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 558 12373
imp 12374 89
= 572 1171
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 571 12380
imp 12381 89
imp 12382 119
imp 12375 12383
all 12384
all 12385
spec 584 142 1412
spec 12386 586 12387
spec 12368 5 12388
spec 12345 1 12389
+ 5103 5
= 745 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12335 12396
imp 12397 89
imp 12398 12343
+ 5973 5
= 12400 782
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 1093 12405
imp 12406 89
imp 1102 12407
all 12408
= 1171 593
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 591 12414
imp 12415 89
= 602 1171
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 591 12421
imp 12422 89
imp 12416 12423
all 12424
all 12425
spec 613 142 1412
spec 12426 127 12427
spec 12409 17 12428
spec 12399 5 12429
mp 629 12430 1412
mp 12323 12390 12431
spec 12399 1 12429
mp 641 12433 1412
mp 11889 12432 12434
intro 12435
intro 12436
gen 12437
gen 12438
gen 12439
gen 12440
gen 12441
mp 648 12315 12442
intro 12443
mp 599 1412 11939
intro 12445
dne 12446
mp 591 1412 12447
spec 12318 1 1412
= 11952 1
subst 12450 593 142 5688 11959
mp 603 12449 12451
intro 12452
mp 12320 1412 12453
intro 12454
gen 12455
mp 596 5678 12456
intro 12457
dne 12458
mp 606 12448 12459
intro 12460
intro 12461
gen 12462
gen 12463
gen 12464
gen 12465
mp 614 12444 12466
intro 12467
imp 545 89
all 12469
= 541 12097
= 2444 4778
= 142 127
imp 12472 12473
= 2622 13
= 534 5
imp 12475 12476
all 12477
spec 46 127 1412
spec 12478 17 12479
spec 12474 540 12480
+ 2998 142
= 12482 1
= 745 1
+ 2984 127
+ 2998 127
= 12485 12486
= 465 535
imp 12488 89
all 12489
imp 12490 89
= 420 746
imp 12492 89
all 12493
imp 12494 89
+ 790 127
= 12496 745
+ 2984 142
= 12498 745
imp 12499 219
imp 12497 12500
imp 12495 12501
= 1953 1530
imp 12503 89
all 12504
imp 12505 89
+ 1359 142
= 12507 782
* 746 1
+ 12509 534
= 12510 782
imp 12511 219
imp 12508 12512
imp 12506 12513
all 12514
= 4787 1747
imp 12516 89
all 12517
imp 12518 89
+ 1531 534
= 12520 1171
* 1530 1
+ 12522 17
= 12523 1171
imp 12524 219
imp 12521 12525
imp 12519 12526
all 12527
all 12528
= 420 1785
imp 12530 89
all 12531
imp 12532 89
+ 1748 127
= 12534 1204
* 1747 1
+ 12536 17
= 12537 1204
imp 12538 219
imp 12535 12539
imp 12533 12540
all 12541
all 12542
all 12543
= 541 1739
= 544 1739
imp 12546 219
imp 12545 12547
imp 539 12548
all 12549
all 12550
all 12551
all 12552
spec 553 534 1412
spec 12553 142 12554
spec 12544 17 12555
spec 12529 127 12556
spec 12515 1 12557
spec 12502 5 12558
mp 12491 12559 1412
mp 545 12560 1412
mp 542 12561 1412
mp 123 11292 12562
= 1953 746
imp 12564 89
all 12565
imp 12566 89
= 12482 745
= 12485 745
imp 12569 923
imp 12568 12570
imp 12567 12571
= 4787 1530
imp 12573 89
all 12574
imp 12575 89
+ 1359 534
= 12577 782
+ 12509 142
= 12579 782
imp 12580 219
imp 12578 12581
imp 12576 12582
all 12583
= 3951 1747
imp 12585 89
all 12586
imp 12587 89
+ 1531 745
= 12589 1171
imp 12590 12525
imp 12588 12591
all 12592
all 12593
spec 12544 127 12555
spec 12594 17 12595
spec 12584 5 12596
spec 12572 1 12597
mp 539 12598 1412
mp 542 12599 1412
mp 545 12600 1412
mp 219 12563 12601
subst 500 5 1 12602 2517
subst 246 1 5 12603 1449
refl 12097
law 12605
subst 12487 5 1 12604 12606
= 1 12496
refl 544
law 12609
subst 12608 544 534 1412 12610
subst 12484 544 12097 12607 12611
subst 12483 534 12097 12612 1412
mp 12471 12481 12613
mp 2996 1412 12614
intro 12615
gen 12616
mp 12470 1412 12617
intro 12618
dne 12619
mp 37 1412 12620
intro 12621
gen 12622
mp 563 1412 12623
intro 12624
dne 12625
intro 12626
mp 576 1412 1412
intro 12628
intro 12629
mp 578 1412 12630
intro 12631
dne 12632
mp 576 12627 12633
intro 12634
mp 578 1412 12176
intro 12636
dne 12637
mp 571 12635 12638
intro 12639
mp 579 12640 1412
intro 12641
mp 564 1412 1412
intro 12643
intro 12644
mp 566 1412 12645
intro 12646
dne 12647
mp 564 12642 12648
intro 12649
mp 558 1412 1412
intro 12651
intro 12652
mp 566 1412 12653
intro 12654
dne 12655
mp 558 12650 12656
intro 12657
mp 567 12658 1412
intro 12659
intro 12660
gen 12661
gen 12662
gen 12663
gen 12664
mp 585 12468 12665
intro 12666
s 12482
+ 12668 1
= 12669 12482
imp 12670 89
all 12671
imp 12672 89
spec 196 541 1412
+ 12496 1
= 12675 12482
imp 12676 89
all 12677
imp 12678 89
= 12669 12496
imp 12680 89
all 12681
imp 12682 89
+ 11767 534
s 12684
+ 12685 1
* 746 17
+ 12687 142
= 12686 12688
imp 12689 89
all 12690
imp 12691 89
+ 12688 1
= 12693 5
imp 12694 89
all 12695
imp 12696 89
= 12686 5
imp 12698 89
all 12699
imp 12700 89
imp 12697 12701
imp 12692 12702
* 1530 142
+ 12704 745
s 12705
+ 12706 1
= 12707 17
imp 12708 89
all 12709
imp 12710 89
= 12707 5
imp 12712 89
all 12713
imp 12714 89
imp 123 12715
imp 12711 12716
all 12717
s 541
spec 140 12719 1412
spec 12718 544 12720
spec 12703 541 12721
+ 2998 535
+ 12723 1
= 12724 12496
imp 12725 89
all 12726
imp 12727 89
= 12669 12723
imp 12729 89
all 12730
imp 12731 89
+ 11767 746
= 12686 12733
imp 12734 89
all 12735
imp 12736 89
+ 12733 1
= 12738 5
imp 12739 89
all 12740
imp 12741 89
imp 12742 12701
imp 12737 12743
spec 12718 12133 12720
spec 12744 544 12745
+ 2998 419
+ 12747 1
= 12748 12723
imp 12749 89
all 12750
imp 12751 89
= 12669 12747
imp 12753 89
all 12754
imp 12755 89
+ 11767 535
= 12686 12757
imp 12758 89
all 12759
imp 12760 89
+ 12757 1
= 12762 5
imp 12763 89
all 12764
imp 12765 89
imp 12766 12701
imp 12761 12767
+ 540 379
spec 12718 12769 12720
spec 12768 12133 12770
= 12719 12769
= 12668 1
imp 12773 12701
spec 125 12719 1412
spec 12774 12769 12775
= 1 12747
addS 540 127
law 12778
refl 12769
law 12780
subst 12777 12769 12719 12779 12781
mp 12772 12776 12782
mp 12756 12771 12783
+ 2998 1
= 12785 2998
imp 12786 89
all 12787
imp 12788 89
+ 11767 1
= 12790 11767
imp 12791 89
all 12792
imp 12793 89
= 1953 5
imp 12795 89
all 12796
imp 12797 89
+ 11767 5
= 12762 12799
imp 12800 89
all 12801
imp 12802 89
imp 12798 12803
imp 12794 12804
+ 12704 1
= 12806 12704
imp 12807 89
all 12808
imp 12809 89
+ 12704 17
+ 12811 1
+ 12704 5
= 12812 12813
imp 12814 89
all 12815
imp 12816 89
imp 123 12817
imp 12810 12818
all 12819
+ 4065 1
= 12821 127
imp 12822 89
all 12823
imp 12824 89
+ 4065 17
+ 12826 1
= 12827 150
imp 12828 89
all 12829
imp 12830 89
imp 123 12831
imp 12825 12832
all 12833
all 12834
spec 159 540 1412
spec 12835 540 12836
spec 12820 379 12837
spec 12805 419 12838
spec 107 540 1412
mp 12789 12839 12840
mp 539 12841 1412
mp 12752 12784 12842
mp 12732 12746 12843
+ 790 1
= 12845 12496
imp 12846 89
all 12847
imp 12848 89
= 12724 790
imp 12850 89
all 12851
imp 12852 89
= 12738 12687
imp 12854 89
all 12855
imp 12856 89
+ 12687 1
= 12858 5
imp 12859 89
all 12860
imp 12861 89
imp 12862 12742
imp 12857 12863
+ 12704 1530
+ 12865 1
= 12866 17
imp 12867 89
all 12868
imp 12869 89
= 12866 5
imp 12871 89
all 12872
imp 12873 89
imp 123 12874
imp 12870 12875
all 12876
spec 140 12133 1412
spec 12877 543 12878
spec 12864 544 12879
* 535 183
+ 12881 1
= 12882 790
imp 12883 89
all 12884
imp 12885 89
= 12724 12881
imp 12887 89
all 12888
imp 12889 89
* 746 379
= 12738 12891
imp 12892 89
all 12893
imp 12894 89
+ 12891 1
= 12896 5
imp 12897 89
all 12898
imp 12899 89
imp 12900 12742
imp 12895 12901
spec 12877 12129 12878
spec 12902 543 12903
= 12133 12129
= 12723 1
imp 12906 12742
spec 125 12133 1412
spec 12907 12129 12908
= 1 12881
mulS 419 5
law 12911
refl 12129
law 12913
subst 12910 12129 12133 12912 12914
mp 12905 12909 12915
mp 12890 12904 12916
= 12896 1359
imp 12918 89
all 12919
imp 12920 89
imp 3638 12921
imp 11766 12922
= 3951 1530
imp 12924 89
all 12925
imp 12926 89
* 1530 17
+ 12928 1
= 12929 1531
imp 12930 89
all 12931
imp 12932 89
imp 123 12933
imp 12927 12934
all 12935
= 3964 127
imp 12937 89
all 12938
imp 12939 89
* 1747 17
+ 12941 1
= 12942 163
imp 12943 89
all 12944
imp 12945 89
imp 123 12946
imp 12940 12947
all 12948
all 12949
spec 172 419 1412
spec 12950 419 12951
spec 12936 6 12952
spec 12923 1 12953
mp 11762 12954 11801
mp 201 12955 1412
mp 12886 12917 12956
mp 12853 12880 12957
= 544 544
spec 12847 17 1412
mp 12959 12960 12610
intro 12961
mp 12849 12958 12962
mp 12728 12844 12963
mp 12683 12722 12964
= 544 541
= 12496 1
imp 12967 12697
spec 125 544 1412
spec 12968 541 12969
= 1 12482
refl 541
law 12972
subst 12971 541 534 1412 12973
subst 12967 534 541 12974 1412
mp 12966 12970 12975
mp 12679 12965 12976
mp 12673 12674 12977
intro 12978
imp 219 89
spec 344 1 1412
spec 343 5 12981
mp 12980 12982 1412
mp 201 12979 12983
intro 12984
dne 12985
intro 12986
intro 12987
intro 12988
gen 12989
gen 12990
gen 12991
gen 12992
gen 12993
gen 12994
mp 554 12667 12995
intro 12996
imp 302 532
all 12998
all 12999
= 7 6
imp 13001 89
all 13002
imp 13003 89
imp 11995 532
spec 12999 208 1412
spec 13005 1 13006
spec 107 208 1412
mp 13004 13007 13008
gen 13009
intro 13010
all 13005
imp 12999 13012
all 13013
imp 7931 532
all 13015
ind 12999
mp 13016 13017 7971
spec 313 1 1412
imp 11264 239
imp 287 13020
spec 225 51 1412
spec 13021 1 13022
imp 1415 287
imp 112 13024
spec 225 0 1412
spec 13025 1 13026
mp 112 13027 7965
refl 0
law 13029
subst 206 0 1 1412 13030
mp 206 1412 13031
intro 13032
mp 1415 13028 13033
mp 287 13023 13034
refl 51
law 13036
subst 244 51 1 1412 13037
mp 244 1412 13038
intro 13039
mp 11264 13035 13040
mp 239 13019 13041
mp 253 13042 1412
imp 252 496
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 1014 532
spec 13049 1 1412
mp 302 13050 1412
mp 239 11267 1412
mp 11263 13052 11269
intro 13053
mp 245 13051 13054
imp 1073 89
imp 252 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
spec 13059 1 1412
imp 323 276
imp 1513 13063
spec 327 1 1412
spec 326 5 13065
spec 13064 17 13066
mp 243 13067 1412
mp 1513 13068 1412
mp 495 1641 13069
intro 13070
mp 13045 13062 13071
intro 13072
intro 13073
mp 243 1412 1412
intro 13075
intro 13076
mp 527 1412 13077
intro 13078
dne 13079
mp 243 13074 13080
intro 13081
mp 527 1412 1643
intro 13083
dne 13084
mp 252 13082 13085
intro 13086
mp 528 13087 1412
mp 13061 1412 13088
intro 13089
gen 13090
mp 530 13055 13091
intro 13092
dne 13093
intro 13094
mp 302 1412 1412
intro 13096
intro 13097
mp 304 1412 13098
intro 13099
dne 13100
mp 302 13095 13101
intro 13102
mp 304 1412 1577
intro 13104
dne 13105
mp 239 13103 13106
intro 13107
mp 305 1412 1412
intro 13109
intro 13110
mp 307 1412 13111
intro 13112
dne 13113
mp 305 13108 13114
intro 13115
mp 307 1412 13077
intro 13117
dne 13118
mp 243 13116 13119
intro 13120
mp 308 13121 1412
mp 13048 1412 13122
intro 13123
gen 13124
mp 310 13043 13125
intro 13126
dne 13127
mp 531 1412 13128
intro 13129
imp 92 89
imp 252 13131
imp 13132 89
spec 529 1 1412
spec 92 1 1412
mp 92 1641 13135
intro 13136
mp 13133 13134 13137
intro 13138
mp 531 1412 13139
intro 13140
mp 253 13130 13141
intro 13142
dne 13143
mp 531 1412 13144
intro 13145
* 234 1
= 13147 5
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 526 13152
imp 13153 89
spec 529 234 1412
mp 526 1412 1412
spec 102 234 1412
subst 13151 0 1 1450 13157
mp 13151 13156 13158
intro 13159
mp 13154 13155 13160
intro 13161
mp 531 1412 13162
intro 13163
mp 207 13146 13164
intro 13165
dne 13166
intro 13167
intro 13168
imp 5709 532
spec 13170 1 1412
imp 136 201
imp 1221 13172
spec 7960 5 7961
spec 13173 17 13174
mp 302 13175 1412
spec 3890 17 3891
mp 558 13177 1412
mp 974 13176 13178
mp 1014 13171 13179
intro 13180
gen 13181
mp 12999 13169 13182
intro 13183
gen 13184
intro 13185
gen 13186
mp 13014 13018 13187
mp 13000 13011 13188
mp 533 12997 13189
intro 13190
= 8 51
imp 13192 89
all 13193
imp 13194 89
imp 519 89
imp 13195 13196
imp 239 13197
all 13198
s 234
+ 13200 1
* 234 234
= 13201 13202
imp 13203 89
all 13204
imp 13205 89
= 13201 353
imp 13207 89
all 13208
imp 13209 89
imp 219 13196
imp 239 13211
all 13212
imp 13213 526
imp 13210 13214
imp 515 13215
spec 510 234 1412
spec 13216 51 13217
= 10807 234
spec 513 0 1412
refl 234
law 13221
subst 520 234 10811 10829 13222
subst 10810 10811 234 13223 10843
mp 13219 13220 13224
intro 13225
mp 515 13218 13226
+ 13200 51
= 13228 13202
spec 13204 51 1412
= 13228 1
+ 51 10811
+ 51 13232
= 1 13202
= 13202 1
* 10811 10811
= 13236 1
+ 10811 10811
+ 10811 1
= 13239 10163
spec 8363 51 8364
spec 13240 10811 13241
* 51 10811
+ 13243 13243
= 13244 1
+ 10811 13243
= 13246 13239
= 13243 1
+ 335 335
= 13249 1
+ 51 335
= 13251 283
refl 13251
law 13253
subst 13252 335 51 8499 13254
+ 1 335
= 13249 13256
refl 13249
law 13258
subst 13257 335 51 8499 13259
subst 13250 13251 10811 13255 13260
spec 8506 51 8507
subst 13248 13249 10811 13261 13262
refl 13246
law 13264
subst 13247 13243 10811 13263 13265
+ 1 13243
= 13244 13267
refl 13244
law 13269
subst 13268 13243 10811 13263 13270
subst 13245 13246 13238 13266 13271
* 10811 1
+ 55 55
= 13273 13274
spec 2598 51 2599
spec 13275 10811 13276
subst 13237 13244 13238 13272 13277
subst 13237 13238 13233 13242 13278
* 10811 234
= 13280 13273
refl 13280
law 13282
subst 13281 234 10811 10829 13283
* 1 234
= 13202 13285
refl 13202
law 13287
subst 13286 234 10811 10829 13288
subst 13235 13280 13236 13284 13289
subst 13235 13236 13233 13279 13290
subst 13234 13202 13233 13291 13288
+ 13232 51
= 13293 1
+ 10811 51
+ 51 13295
= 13296 283
spec 13240 51 13241
refl 13296
law 13299
subst 13297 13295 13232 13298 13300
+ 13232 1
+ 51 13239
= 13302 13303
spec 8363 10811 8364
spec 13304 51 13305
subst 13294 13296 13233 13301 13306
= 13228 1409
= 13200 1
s 10811
= 1 13295
= 13295 1
s 10836
= 13313 208
refl 13313
law 13315
subst 13314 10836 10811 10838 13316
addS 10811 0
law 13318
subst 13312 13313 13310 13317 13319
refl 13295
law 13321
subst 13311 13295 13310 13320 13322
= 13200 208
refl 13200
law 13325
subst 13324 234 10811 10829 13326
subst 13309 13310 13295 13323 13327
subst 13309 13295 13232 13298 13328
refl 13228
law 13330
subst 13308 13200 13232 13329 13331
subst 13231 13293 13233 13307 13332
subst 13231 13233 13202 13292 13333
mp 13229 13230 13334
intro 13335
mp 13206 13227 13336
= 235 51
imp 13338 89
all 13339
imp 13340 89
spec 196 51 1412
imp 123 239
imp 413 13343
all 13344
spec 140 234 1412
spec 13345 1 13346
spec 13344 51 13347
mp 239 13348 1412
mp 13195 13349 1412
mp 13341 13342 13350
intro 13351
intro 13352
intro 13353
gen 13354
mp 13199 13337 13355
mp 526 13191 13356
intro 13357
= 359 142
imp 13359 89
all 13360
imp 13361 89
= 420 353
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13362 13367
imp 13368 89
imp 13369 123
all 13370
imp 13371 496
imp 239 13372
all 13373
imp 13374 89
imp 413 13375
imp 13376 89
imp 506 13377
imp 13377 506
imp 13379 89
imp 13378 13380
spec 490 5 1412
mp 13379 1412 1412
intro 13383
intro 13384
mp 13381 13382 13385
intro 13386
dne 13387
mp 413 1412 1412
imp 923 13056
imp 239 13390
spec 13391 1 1412
mp 239 13392 1412
imp 3638 89
imp 13394 923
spec 348 5 1412
spec 13395 1 13396
imp 13369 89
all 13398
spec 401 17 1412
= 420 142
imp 13401 89
all 13402
imp 13403 89
spec 196 127 1412
* 379 379
+ 13406 1
= 13407 142
imp 13408 89
all 13409
imp 13410 89
= 420 13406
imp 13412 89
all 13413
imp 13414 89
* 419 419
= 1953 13416
imp 13417 89
all 13418
imp 13419 89
+ 13416 1
= 13421 5
imp 13422 89
all 13423
imp 13424 89
imp 13425 12798
imp 13420 13426
= 4787 17
imp 13428 89
all 13429
imp 13430 89
= 4787 5
imp 13432 89
all 13433
imp 13434 89
imp 123 13435
imp 13431 13436
all 13437
* 183 183
spec 140 379 1412
spec 13438 13439 13440
spec 13427 127 13441
mp 13415 13442 1412
= 13407 350
imp 13444 89
all 13445
imp 13446 89
= 13421 455
imp 13448 89
all 13449
imp 13450 89
= 456 5
imp 13452 89
all 13453
imp 13454 89
imp 13455 13425
imp 13451 13456
* 535 535
+ 13458 1
= 13459 17
imp 13460 89
all 13461
imp 13462 89
= 13459 5
imp 13464 89
all 13465
imp 13466 89
imp 123 13467
imp 13463 13468
all 13469
spec 140 13439 1412
spec 13470 9693 13471
spec 13457 127 13472
= 13421 69
imp 13474 89
all 13475
imp 13476 89
imp 5042 13477
imp 5038 13478
= 1953 127
imp 13480 89
all 13481
imp 13482 89
= 12785 163
imp 13484 89
all 13485
imp 13486 89
imp 123 13487
imp 13483 13488
all 13489
= 4787 127
imp 13491 89
all 13492
imp 13493 89
= 12858 163
imp 13495 89
all 13496
imp 13497 89
imp 123 13498
imp 13494 13499
all 13500
all 13501
spec 172 183 1412
spec 13502 1 13503
spec 13490 183 13504
spec 13479 1 13505
imp 136 5042
imp 424 13507
= 1953 17
imp 13509 89
all 13510
imp 13511 89
imp 123 12798
imp 13512 13513
all 13514
spec 140 183 1412
spec 13515 5 13516
spec 13508 1 13517
mp 7957 13518 1412
= 359 534
imp 13520 89
all 13521
imp 13522 89
= 1953 353
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 13523 13528
imp 13529 89
imp 13530 136
spec 13531 1 1412
mp 13369 13532 1412
mp 123 13519 13533
mp 3638 13506 13534
mp 3638 13535 13534
mp 13447 13473 13536
mp 13362 1412 1412
intro 13538
intro 13539
mp 13368 1412 13540
intro 13541
dne 13542
mp 13362 13537 13543
mp 13411 13443 13544
mp 13404 13405 13545
mp 89 1412 13546
intro 13547
gen 13548
mp 13399 13400 13549
intro 13550
dne 13551
intro 13552
mp 346 13397 13553
mp 219 13393 13554
mp 495 13555 1412
intro 13556
intro 13557
intro 13558
gen 13559
mp 13374 13389 13560
intro 13561
mp 13377 13388 13562
intro 13563
intro 13564
intro 13565
gen 13566
gen 13567
mp 511 13358 13568
intro 13569
mp 239 1412 1580
imp 472 89
all 13572
spec 401 5 1412
= 235 127
imp 13575 89
all 13576
imp 13577 89
imp 245 3000
imp 1073 13579
all 13580
imp 13581 89
imp 13578 13582
imp 13583 89
imp 3638 253
imp 13578 13585
imp 323 13586
spec 417 5 1412
spec 13587 17 13588
mp 1513 13589 1412
mp 413 13590 1412
= 465 183
imp 13592 89
all 13593
imp 13594 89
imp 201 3638
imp 13595 13596
spec 5045 208 5046
spec 13597 17 13598
spec 5811 1 5812
imp 13369 136
spec 13601 1 1412
mp 472 13602 1412
mp 123 13600 13603
mp 188 13599 13604
imp 13369 5709
spec 453 17 1412
mp 13578 1412 1412
intro 13608
intro 13609
mp 13583 1412 13610
intro 13611
dne 13612
mp 13578 13607 13613
spec 13606 1 13614
mp 472 13615 1412
mp 1014 13605 13616
mp 1221 13591 13617
mp 13584 13618 1412
mp 89 1412 13619
intro 13620
gen 13621
mp 13573 13574 13622
intro 13623
dne 13624
intro 13625
intro 13626
intro 13627
gen 13628
mp 482 13571 13629
intro 13630
intro 13631
mp 486 1412 13632
mp 239 13019 1412
mp 253 13634 1412
imp 13530 123
all 13636
imp 13637 13056
imp 239 13638
spec 13639 1 1412
imp 10898 89
spec 281 1 1412
spec 280 17 13642
= 64 17
spec 493 5 1412
= 6987 1
= 1 69
refl 59
law 13648
subst 13647 59 64 8408 13649
subst 13646 59 17 1412 13650
mp 13644 13645 13651
intro 13652
mp 495 13643 13653
= 0 17
spec 1416 17 1417
spec 1566 17 1571
mp 1564 13657 1573
mp 13578 13658 1412
mp 1069 13656 13659
mp 13655 13660 10899
intro 13661
mp 13641 13654 13662
mp 206 13663 13031
intro 13664
mp 1415 13028 13665
mp 287 13023 13666
= 5 17
imp 3638 3881
spec 204 5 1412
spec 13669 17 13670
mp 1221 13671 1412
= 70 17
subst 13673 51 1 11269 6391
subst 13647 59 5 13674 13649
subst 2181 59 17 1412 13675
mp 13668 13672 13676
intro 13677
mp 244 13678 13038
intro 13679
mp 11264 13667 13680
mp 239 13640 13681
= 456 142
imp 13683 89
all 13684
imp 13685 89
+ 6967 1
= 13687 534
imp 13688 89
all 13689
imp 13690 89
imp 13691 13531
= 456 745
imp 13693 89
all 13694
imp 13695 89
= 359 745
imp 13697 89
all 13698
imp 13699 89
= 4787 353
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13700 13705
imp 13706 89
imp 13707 123
imp 13696 13708
all 13709
spec 476 127 1412
spec 13710 5 13711
spec 13692 1 13712
+ 948 1
= 13714 142
imp 13715 89
all 13716
imp 13717 89
= 456 948
imp 13719 89
all 13720
imp 13721 89
= 13687 6959
imp 13723 89
all 13724
imp 13725 89
+ 6959 1
= 13727 5
imp 13728 89
all 13729
imp 13730 89
= 13687 5
imp 13732 89
all 13733
imp 13734 89
imp 13731 13735
imp 13726 13736
+ 6992 1
= 13738 17
imp 13739 89
all 13740
imp 13741 89
= 13738 5
imp 13743 89
all 13744
imp 13745 89
imp 123 13746
imp 13742 13747
all 13748
spec 140 350 1412
spec 13749 69 13750
spec 13737 127 13751
= 13687 3176
imp 13753 89
all 13754
imp 13755 89
imp 136 13756
imp 8894 13757
= 143 534
imp 13759 89
all 13760
imp 13761 89
= 162 2545
imp 13763 89
all 13764
imp 13765 89
imp 123 13766
imp 13762 13767
all 13768
= 1486 127
imp 13770 89
all 13771
imp 13772 89
= 11067 163
imp 13774 89
all 13775
imp 13776 89
imp 123 13777
imp 13773 13778
all 13779
all 13780
spec 172 5 1412
spec 13781 17 13782
spec 13769 5 13783
spec 13758 5 13784
imp 132 89
imp 10538 963
spec 221 17 1412
spec 13787 5 13788
mp 13786 13789 1412
mp 974 13785 13790
mp 4982 13791 4984
mp 13722 13752 13792
= 69 127
= 948 1
imp 13795 13731
spec 125 69 1412
spec 13796 127 13797
mp 13794 13798 1412
mp 13718 13793 13799
mp 13686 13713 13800
mp 13369 13801 1412
intro 13802
gen 13803
mp 13371 13682 13804
mp 495 13805 13653
mp 89 1412 13806
intro 13807
all 13601
spec 13639 5 1412
mp 413 13810 1412
= 13687 142
imp 13812 89
all 13813
imp 13814 89
= 13738 534
imp 13816 89
all 13817
imp 13818 89
imp 13530 1135
imp 13819 13820
spec 13710 17 13711
spec 13821 1 13822
= 13687 948
imp 13824 89
all 13825
imp 13826 89
= 13738 6959
imp 13828 89
all 13829
imp 13830 89
imp 13731 13746
imp 13831 13832
+ 7063 1
= 13834 17
imp 13835 89
all 13836
imp 13837 89
= 13834 5
imp 13839 89
all 13840
imp 13841 89
imp 123 13842
imp 13838 13843
all 13844
spec 140 455 1412
spec 13845 69 13846
spec 13833 127 13847
= 13738 3176
imp 13849 89
all 13850
imp 13851 89
imp 1135 13852
imp 5878 13853
= 11067 2545
imp 13855 89
all 13856
imp 13857 89
imp 123 13858
imp 11107 13859
all 13860
= 4525 127
imp 13862 89
all 13863
imp 13864 89
= 11046 163
imp 13866 89
all 13867
imp 13868 89
imp 123 13869
imp 13865 13870
all 13871
all 13872
spec 172 17 1412
spec 13873 17 13874
spec 13861 17 13875
spec 13854 5 13876
mp 8005 13877 8068
mp 132 13878 1412
mp 13827 13848 13879
mp 13718 13880 13799
mp 13815 13823 13881
mp 13369 13882 1412
intro 13883
gen 13884
mp 13809 13811 13885
mp 1513 13886 1412
mp 89 1412 13887
intro 13888
mp 215 13808 13889
intro 13890
dne 13891
mp 89 1412 13892
intro 13893
gen 13894
mp 242 1412 13895
intro 13896
dne 13897
intro 13898
mp 302 13899 13101
intro 13900
mp 239 13901 13106
intro 13902
mp 305 13903 13114
intro 13904
mp 243 13905 13119
intro 13906
mp 308 13907 1412
mp 89 1412 13908
intro 13909
gen 13910
mp 310 13635 13911
intro 13912
dne 13913
intro 13914
dne 13915
intro 13916
mp 482 1412 1412
intro 13918
intro 13919
mp 484 1412 13920
intro 13921
dne 13922
mp 482 13917 13923
intro 13924
mp 484 1412 1577
intro 13926
dne 13927
mp 239 13925 13928
intro 13929
mp 485 13930 1412
intro 13931
mp 487 13633 13932
intro 13933
gen 13934
mp 491 13570 13935
intro 13936
spec 348 1 1412
spec 347 5 13938
= 465 127
imp 13940 89
all 13941
imp 13942 89
spec 196 17 1412
+ 353 1
= 13945 127
imp 13946 89
all 13947
imp 13948 89
= 420 13439
imp 13950 89
all 13951
imp 13952 89
+ 13439 1
= 13954 5
imp 13955 89
all 13956
imp 13957 89
imp 13958 5042
imp 13953 13959
spec 13515 9710 13516
spec 13960 17 13961
mp 469 1412 1412
intro 13963
intro 13964
mp 471 1412 13965
intro 13966
dne 13967
mp 469 13962 13968
= 13945 455
imp 13970 89
all 13971
imp 13972 89
= 13954 6967
imp 13974 89
all 13975
imp 13976 89
imp 13735 13958
imp 13977 13978
= 13407 17
imp 13980 89
all 13981
imp 13982 89
= 13407 5
imp 13984 89
all 13985
imp 13986 89
imp 123 13987
imp 13983 13988
all 13989
spec 140 9710 1412
spec 13990 350 13991
spec 13979 17 13992
= 13954 163
imp 13994 89
all 13995
imp 13996 89
imp 201 13997
imp 1221 13998
+ 3375 1
= 14000 3176
imp 14001 89
all 14002
imp 14003 89
imp 123 14004
imp 4431 14005
all 14006
+ 9003 1
= 14008 163
imp 14009 89
all 14010
imp 14011 89
imp 123 14012
imp 424 14013
all 14014
all 14015
spec 172 208 1412
spec 14016 5 14017
spec 14007 208 14018
spec 13999 5 14019
mp 302 14020 1412
mp 302 14021 1412
mp 13973 13993 14022
mp 460 14023 1412
mp 13949 13969 14024
mp 13943 13944 14025
intro 14026
mp 303 13939 14027
intro 14028
intro 14029
gen 14030
gen 14031
gen 14032
mp 477 13937 14033
intro 14034
imp 472 1014
imp 13578 14036
spec 450 5 1412
spec 14037 1 14038
mp 413 14039 1412
mp 378 14040 1412
intro 14041
gen 14042
intro 14043
gen 14044
mp 454 14035 14045
intro 14046
imp 927 1014
spec 344 5 1412
spec 14048 1 14049
= 456 17
imp 14051 89
all 14052
imp 14053 89
= 184 455
imp 14055 89
all 14056
imp 14057 89
= 465 6967
imp 14059 89
all 14060
imp 14061 89
imp 13735 3638
imp 14062 14063
spec 5045 350 5046
spec 14064 5 14065
spec 446 5 1412
mp 413 14067 1412
mp 14058 14066 14068
= 456 350
imp 14070 89
all 14071
imp 14072 89
= 13687 455
imp 14074 89
all 14075
imp 14076 89
imp 13455 13735
imp 14077 14078
spec 13749 9693 13750
spec 14079 5 14080
= 13687 69
imp 14082 89
all 14083
imp 14084 89
imp 136 14085
imp 132 14086
spec 13781 1 13782
spec 170 5 14088
spec 14087 1 14089
mp 123 14090 1412
mp 123 14091 1412
mp 14073 14081 14092
mp 371 1412 1412
intro 14094
intro 14095
mp 377 1412 14096
intro 14097
dne 14098
mp 371 14093 14099
mp 14054 14069 14100
mp 5027 5028 14101
intro 14102
mp 215 14050 14103
intro 14104
intro 14105
gen 14106
gen 14107
mp 451 14047 14108
intro 14109
+ 650 1
= 14111 350
imp 14112 89
all 14113
imp 14114 89
= 7 650
imp 14116 89
all 14117
imp 14118 89
= 184 3550
imp 14120 89
all 14121
imp 14122 89
+ 3550 1
= 14124 5
imp 14125 89
all 14126
imp 14127 89
imp 14128 201
imp 14123 14129
s 55
spec 7960 14131 7961
spec 14130 9693 14132
= 208 14131
imp 8930 201
spec 125 208 1412
spec 14135 14131 14136
= 1 650
= 650 1
= 650 208
refl 14131
law 14141
subst 14140 55 1 2587 14142
subst 14139 208 1409 8947 14143
subst 14139 1409 283 8932 14144
subst 14138 14131 283 14145 14142
subst 8930 283 14131 14146 8948
mp 14134 14137 14147
mp 14119 14133 14148
= 14124 455
imp 14150 89
all 14151
imp 14152 89
imp 13455 14128
imp 14153 14154
+ 3512 1
= 14156 17
imp 14157 89
all 14158
imp 14159 89
= 14156 5
imp 14161 89
all 14162
imp 14163 89
imp 123 14164
imp 14160 14165
all 14166
spec 140 14131 1412
spec 14167 9693 14168
spec 14155 9693 14169
= 14124 69
imp 14171 89
all 14172
imp 14173 89
imp 123 14174
imp 428 14175
imp 413 14176
= 14124 163
imp 14178 89
all 14179
imp 14180 89
imp 123 14181
imp 428 14182
imp 13578 14183
all 14184
all 14185
spec 440 51 1412
spec 14186 1 14187
spec 14185 1 14188
spec 14177 1 14189
mp 239 14190 1412
mp 239 1574 1412
mp 287 14191 14192
mp 107 14193 7917
mp 14115 14170 14194
= 9693 9693
= 350 1
imp 14197 13455
spec 125 9693 1412
spec 14198 9693 14199
refl 9693
law 14201
mp 14196 14200 14202
mp 363 14195 14203
mp 14115 14149 14204
intro 14205
gen 14206
mp 447 14110 14207
intro 14208
= 430 9003
imp 14210 89
all 14211
imp 14212 89
* 534 127
s 14214
+ 14215 1
= 14216 3239
imp 14217 89
all 14218
imp 14219 89
+ 3239 1
= 14221 5
imp 14222 89
all 14223
imp 14224 89
= 14216 5
imp 14226 89
all 14227
imp 14228 89
imp 14225 14229
imp 14220 14230
* 745 142
s 14232
+ 14233 1
= 14234 17
imp 14235 89
all 14236
imp 14237 89
= 14234 5
imp 14239 89
all 14240
imp 14241 89
imp 123 14242
imp 14238 14243
all 14244
spec 140 8310 1412
spec 14245 2052 14246
spec 14231 70 14247
+ 161 51
+ 14249 1
= 14250 9003
imp 14251 89
all 14252
imp 14253 89
= 430 14249
imp 14255 89
all 14256
imp 14257 89
+ 14214 51
= 14216 14259
imp 14260 89
all 14261
imp 14262 89
+ 14259 1
= 14264 5
imp 14265 89
all 14266
imp 14267 89
imp 14268 14229
imp 14263 14269
+ 163 51
spec 14245 14271 14246
spec 14270 2052 14272
= 8310 14271
= 429 1
imp 14275 14229
spec 125 8310 1412
spec 14276 14271 14277
= 1 14249
= 14249 1
spec 9192 51 9193
= 14249 1409
refl 14271
law 14283
subst 14282 163 2549 7711 14284
subst 14280 8531 8329 14281 14285
subst 14279 14271 8329 14286 14284
s 2549
+ 6988 51
= 1 14289
= 14289 1
+ 6988 0
s 14292
= 14293 208
add0 2549
law 14295
refl 8537
law 14297
subst 14294 8536 2549 14296 14298
addS 2549 0
law 14300
subst 14291 8537 14288 14299 14301
refl 8531
law 14303
subst 14290 8531 14288 14302 14304
= 429 208
refl 8310
law 14307
subst 14306 163 2549 7711 14308
subst 14275 14288 8531 14305 14309
subst 14275 8531 8329 14281 14310
subst 14275 8329 14271 14287 14311
mp 14274 14278 14312
mp 14258 14273 14313
+ 161 17
+ 14315 1
= 14316 9003
imp 14317 89
all 14318
imp 14319 89
= 14250 14315
imp 14321 89
all 14322
imp 14323 89
+ 14214 127
= 14264 14325
imp 14326 89
all 14327
imp 14328 89
+ 14325 1
= 14330 5
imp 14331 89
all 14332
imp 14333 89
imp 14334 14268
imp 14329 14335
+ 14232 51
+ 14337 1
= 14338 17
imp 14339 89
all 14340
imp 14341 89
= 14338 5
imp 14343 89
all 14344
imp 14345 89
imp 123 14346
imp 14342 14347
all 14348
+ 163 5
spec 140 14271 1412
spec 14349 14350 14351
spec 14336 2052 14352
= 162 161
imp 14354 89
all 14355
imp 14356 89
+ 14214 1
= 14358 14214
imp 14359 89
all 14360
imp 14361 89
+ 14214 5
= 14264 14363
imp 14364 89
all 14365
imp 14366 89
imp 287 14367
imp 14362 14368
+ 14232 1
= 14370 14232
imp 14371 89
all 14372
imp 14373 89
+ 14232 17
+ 14375 1
+ 14232 5
= 14376 14377
imp 14378 89
all 14379
imp 14380 89
imp 123 14381
imp 14374 14382
all 14383
* 782 534
+ 14385 1
= 14386 127
imp 14387 89
all 14388
imp 14389 89
+ 14385 17
+ 14391 1
= 14392 150
imp 14393 89
all 14394
imp 14395 89
imp 123 14396
imp 14390 14397
all 14398
all 14399
spec 159 163 1412
spec 14400 163 14401
spec 14384 51 14402
spec 14369 5 14403
spec 107 163 1412
mp 14357 14404 14405
mp 428 14406 1412
mp 14324 14353 14407
= 14350 2052
= 14315 1
imp 14410 14334
spec 125 14350 1412
spec 14411 2052 14412
= 1 9003
subst 14414 2052 9339 9489 9487
+ 2549 5
spec 9192 5 9193
= 14315 42
refl 14350
law 14419
subst 14418 163 2549 7711 14420
subst 14410 14416 9339 14417 14421
subst 14410 9339 2052 14415 14422
mp 14409 14413 14423
mp 14320 14408 14424
mp 14254 14314 14425
mp 14213 14248 14426
= 1953 142
imp 14428 89
all 14429
imp 14430 89
= 14221 3176
imp 14432 89
all 14433
imp 14434 89
imp 136 14435
imp 14431 14436
= 4787 534
imp 14438 89
all 14439
imp 14440 89
= 12858 2545
imp 14442 89
all 14443
imp 14444 89
imp 123 14445
imp 14441 14446
all 14447
= 3951 127
imp 14449 89
all 14450
imp 14451 89
= 12929 163
imp 14453 89
all 14454
imp 14455 89
imp 123 14456
imp 14452 14457
all 14458
all 14459
spec 172 379 1412
spec 14460 17 14461
spec 14448 5 14462
spec 14437 1 14463
mp 424 14464 1412
mp 123 14465 1412
mp 14012 14427 14466
intro 14467
intro 14468
intro 14469
gen 14470
gen 14471
gen 14472
gen 14473
mp 441 14209 14474
intro 14475
imp 12200 89
imp 3881 253
imp 14477 14478
imp 323 14479
spec 408 5 1412
spec 14480 1 14481
mp 276 14482 1412
= 51 5
spec 11265 5 11266
mp 413 14485 1412
subst 500 5 51 1412 2517
mp 14484 14486 14487
intro 14488
mp 404 14483 14489
spec 13669 1 13670
mp 201 14491 1412
mp 202 14490 14492
intro 14493
intro 14494
intro 14495
gen 14496
gen 14497
mp 418 14476 14498
intro 14499
mp 249 1412 1412
intro 14501
intro 14502
mp 251 1412 14503
intro 14504
dne 14505
spec 248 5 14506
mp 276 14507 1412
mp 404 14508 1412
mp 119 1412 14509
intro 14510
intro 14511
intro 14512
intro 14513
gen 14514
gen 14515
mp 409 14500 14516
intro 14517
= 359 183
imp 14519 89
all 14520
imp 14521 89
= 3589 353
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14522 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 401 14532
all 14533
= 359 0
imp 14535 89
all 14536
imp 14537 89
= 283 353
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14538 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
ind 401
spec 14546 0 1412
mp 342 14550 1412
intro 14551
mp 14548 14549 14552
= 359 419
imp 14554 89
all 14555
imp 14556 89
+ 754 1
= 14558 353
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14557 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 472 14568
spec 397 5 1412
spec 14569 1 14570
mp 378 14571 1412
mp 395 1412 14572
intro 14573
gen 14574
mp 400 1412 14575
intro 14576
dne 14577
intro 14578
gen 14579
mp 14534 14553 14580
mp 402 14518 14581
intro 14582
= 13945 183
imp 14584 89
all 14585
imp 14586 89
* 3902 3902
= 3589 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14587 14593
imp 14594 89
spec 393 208 1412
* 671 671
= 7 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 13958 14602
imp 14603 89
= 8 13439
imp 14605 89
all 14606
imp 14607 89
imp 14608 10080
imp 13958 14609
spec 229 9710 1412
spec 14610 6 14611
imp 12083 89
imp 14613 10467
spec 348 6 1412
spec 14614 9710 14615
mp 14527 14616 1412
mp 14587 14612 14617
mp 375 1412 1412
intro 14619
intro 14620
mp 377 1412 14621
intro 14622
dne 14623
mp 375 14618 14624
spec 366 208 1412
subst 14604 9710 6 14625 14626
mp 14595 14596 14627
intro 14628
mp 395 1412 14629
intro 14630
spec 393 1 1412
imp 136 13455
imp 460 14633
= 13687 17
imp 14635 89
all 14636
imp 14637 89
imp 123 13735
imp 14638 14639
all 14640
spec 140 9693 1412
spec 14641 5 14642
spec 14634 6 14643
mp 371 14644 14099
spec 117 5 1412
mp 5650 14645 14646
mp 14522 1412 14647
mp 14526 14648 1412
intro 14649
mp 14529 14632 14650
intro 14651
mp 395 1412 14652
intro 14653
mp 14527 14631 14654
intro 14655
dne 14656
intro 14657
gen 14658
gen 14659
mp 398 14583 14660
intro 14661
spec 107 9693 1412
mp 363 1412 14663
spec 357 1 1412
mp 357 14664 14665
intro 14666
gen 14667
mp 367 14662 14668
intro 14669
s 9693
+ 1 1
+ 14671 14672
= 14673 9710
spec 355 14672 1412
+ 5 5
+ 351 14676
= 14677 1
= 1 353
subst 14679 9710 9896 10146 10143
+ 10335 14672
+ 51 350
+ 14682 14676
= 14683 1
+ 9693 14672
+ 51 14685
+ 350 14676
+ 51 14687
= 14688 283
= 14687 1
+ 9693 1
+ 1 14691
+ 350 5
+ 5 14693
= 14694 8
spec 10343 1 10344
refl 14692
law 14697
subst 14695 14691 9894 14696 14698
spec 9927 1 9928
subst 14690 14692 9895 14699 14700
refl 14686
law 14702
subst 14689 14685 9895 14701 14703
+ 14682 1
= 14705 9763
spec 8363 9693 8364
spec 14706 14672 14707
subst 14684 14686 9896 14704 14708
+ 1 14676
= 14677 14710
= 351 1
= 1 10340
= 10340 1
+ 9693 0
s 14715
+ 350 0
s 14717
= 14718 208
add0 9693
law 14720
refl 14716
law 14722
subst 14719 14715 9693 14721 14723
addS 9693 0
law 14725
subst 14714 14716 14671 14724 14726
refl 10338
law 14728
subst 14713 10338 14671 14727 14729
subst 14712 10338 10335 10345 14730
refl 14673
law 14732
subst 14711 14671 10335 14731 14733
subst 14678 14681 9896 14709 14734
subst 14678 9896 9710 14680 14735
mp 14674 14675 14736
intro 14737
gen 14738
mp 358 14670 14739
intro 14740
mp 201 1412 12983
intro 14742
dne 14743
intro 14744
gen 14745
gen 14746
mp 349 14741 14747
intro 14748
spec 224 5 8196
mp 219 14750 11155
imp 2181 136
spec 125 5 1412
spec 14752 1 14753
subst 246 1 5 1412 1449
mp 119 14754 14755
mp 123 1412 14756
intro 14757
mp 254 14751 14758
intro 14759
gen 14760
gen 14761
mp 345 14749 14762
intro 14763
+ 329 0
= 14765 0
spec 332 0 1412
= 14765 1
+ 0 0
add0 0
law 14770
= 14765 8934
mul0 0
law 14773
refl 14765
law 14775
subst 14772 329 0 14774 14776
subst 14768 14769 0 14771 14777
mp 14766 14767 14778
intro 14779
mp 334 1412 14780
= 10816 335
spec 337 0 1412
= 10816 1
subst 14784 51 335 11423 10820
mp 14782 14783 14785
intro 14786
mp 339 14781 14787
intro 14788
mp 342 14764 14789
intro 14790
= 7214 17
spec 10889 59 1412
* 534 69
= 14794 1
* 11066 5
= 14796 1
= 14796 64
refl 7213
law 14799
subst 14798 3176 127 1412 14800
subst 14797 315 17 1412 14801
= 1 14796
* 11066 1
* 534 70
= 14804 14805
spec 6854 5 6855
spec 14806 1 14807
subst 14803 7213 7214 14808 14800
subst 14795 7213 17 14802 14809
mp 14792 14793 14810
intro 14811
mp 10891 1412 14812
intro 14813
gen 14814
mp 318 1412 14815
intro 14816
dne 14817
mp 1671 1412 14818
intro 14819
gen 14820
mp 318 1412 14821
intro 14822
dne 14823
intro 14824
intro 14825
gen 14826
gen 14827
gen 14828
mp 328 14791 14829
intro 14830
spec 265 1 1412
mp 239 14832 1412
mp 253 14833 1412
imp 1014 89
imp 239 14835
imp 14836 89
imp 14837 89
imp 495 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
spec 14841 1 1412
spec 280 5 13642
mp 243 14845 1412
= 0 5
spec 1416 5 1417
spec 1566 5 1571
mp 1564 14849 1573
mp 413 14850 1412
mp 428 14848 14851
mp 14847 14852 11306
intro 14853
mp 278 14846 14854
mp 206 14855 13031
intro 14856
mp 1415 13028 14857
mp 287 13023 14858
mp 11264 14859 13040
mp 239 1412 14860
mp 278 11301 14854
mp 219 14750 14862
mp 254 14863 1412
mp 302 14861 14864
intro 14865
mp 305 13075 14866
intro 14867
mp 308 14844 14868
intro 14869
intro 14870
mp 254 1412 1412
intro 14872
intro 14873
mp 256 1412 14874
intro 14875
dne 14876
mp 254 14871 14877
intro 14878
mp 245 1412 1412
intro 14880
intro 14881
mp 256 1412 14882
intro 14883
dne 14884
mp 245 14879 14885
intro 14886
mp 257 1412 1412
intro 14888
intro 14889
mp 259 1412 14890
intro 14891
dne 14892
mp 257 14887 14893
intro 14894
mp 259 1412 13077
intro 14896
dne 14897
mp 243 14895 14898
intro 14899
mp 260 14900 1412
mp 14843 1412 14901
intro 14902
gen 14903
mp 262 14834 14904
intro 14905
dne 14906
intro 14907
intro 14908
gen 14909
mp 314 14831 14910
intro 14911
+ 163 1
= 14913 17
imp 14914 89
all 14915
imp 14916 89
= 128 163
imp 14918 89
all 14919
imp 14920 89
= 143 161
imp 14922 89
all 14923
imp 14924 89
= 162 5
imp 14926 89
all 14927
imp 14928 89
imp 14929 1135
imp 14925 14930
spec 1497 70 1498
spec 14931 5 14932
= 143 3176
imp 14934 89
all 14935
imp 14936 89
imp 287 14937
spec 293 17 1412
spec 14938 1 14939
mp 287 14940 13034
mp 14921 14933 14941
= 163 1
imp 14943 14929
spec 125 70 1412
spec 14944 5 14945
mp 273 14946 1412
mp 14917 14942 14947
intro 14948
* 17 0
mul0 17
law 14951
= 163 315
refl 70
law 14954
subst 14953 1 0 1412 14955
subst 14943 14950 0 14952 14956
= 1 163
subst 14958 70 5 1412 14955
subst 2181 70 0 14957 14959
mp 277 1412 14960
intro 14961
mp 207 14949 14962
mp 132 1412 14963
intro 14964
gen 14965
mp 275 1412 14966
intro 14967
dne 14968
intro 14969
intro 14970
gen 14971
gen 14972
mp 298 14912 14973
intro 14974
+ 6368 1
= 14976 69
imp 14977 89
all 14978
imp 14979 89
= 25 6368
imp 14981 89
all 14982
imp 14983 89
= 128 7170
imp 14985 89
all 14986
imp 14987 89
+ 7170 1
= 14989 5
imp 14990 89
all 14991
imp 14992 89
imp 14993 136
imp 14988 14994
spec 5828 2673 5829
spec 14995 59 14996
= 5 2673
spec 14752 2673 14753
= 1 6368
refl 2673
law 15001
subst 15000 2673 5 6391 15002
mp 14998 14999 15003
mp 14984 14997 15004
= 14989 163
imp 15006 89
all 15007
imp 15008 89
imp 287 15009
imp 8005 15010
= 162 3176
imp 15012 89
all 15013
imp 15014 89
imp 123 15015
imp 5878 15016
all 15017
spec 13781 5 13782
spec 15018 51 15019
spec 15011 1 15020
mp 4982 15021 4984
mp 287 15022 1412
mp 14980 15005 15023
intro 15024
gen 15025
gen 15026
mp 294 14975 15027
intro 15028
mp 206 1412 11329
intro 15030
intro 15031
intro 15032
gen 15033
gen 15034
mp 282 15029 15035
intro 15036
spec 49 1 1412
* 0 5
= 1 15039
refl 48
law 15041
subst 15040 48 5 1412 15042
subst 2181 48 0 15038 15043
mp 277 1412 15044
intro 15045
gen 15046
mp 269 1412 15047
intro 15048
dne 15049
intro 15050
gen 15051
mp 272 15037 15052
intro 15053
imp 500 89
imp 15055 89
imp 245 15056
imp 15057 89
imp 15058 89
imp 495 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
spec 15062 1 1412
mp 254 14880 1412
intro 15066
mp 257 13075 15067
intro 15068
mp 260 15065 15069
intro 15070
mp 15064 1412 15071
intro 15072
dne 15073
intro 15074
intro 15075
gen 15076
mp 249 1575 15077
intro 15078
mp 252 1412 15079
intro 15080
dne 15081
intro 15082
intro 15083
gen 15084
mp 266 15054 15085
intro 15086
+ 1399 1
= 15088 1460
imp 15089 89
all 15090
imp 15091 89
= 2632 18
imp 15093 89
all 15094
imp 15095 89
imp 15096 1483
all 15097
spec 181 5 1412
spec 15098 1 15099
spec 179 51 15100
= 184 1460
imp 15102 89
all 15103
imp 15104 89
= 15088 183
imp 15106 89
all 15107
imp 15108 89
+ 2439 1
= 15110 379
imp 15111 89
all 15112
imp 15113 89
= 15110 5
imp 15115 89
all 15116
imp 15117 89
imp 3638 15118
imp 15114 15119
+ 2441 1
= 15121 17
imp 15122 89
all 15123
imp 15124 89
= 15121 5
imp 15126 89
all 15127
imp 15128 89
imp 123 15129
imp 15125 15130
all 15131
spec 140 1460 1412
spec 15132 6 15133
spec 15120 1409 15134
= 1460 6
imp 1610 15118
spec 125 1460 1412
spec 15137 6 15138
subst 10581 6 1602 1625 12140
subst 1610 1602 6 15140 1606
mp 15136 15139 15141
mp 15109 15135 15142
= 7 1460
imp 15144 89
all 15145
imp 15146 89
spec 13597 1409 13598
mp 188 15148 1412
= 208 1409
spec 14135 1409 14136
subst 8933 1409 283 8932 8946
subst 8930 283 1409 15152 8948
mp 15150 15151 15153
mp 15147 15149 15154
mp 15105 15143 15155
mp 15092 15101 15156
intro 15157
gen 15158
gen 15159
mp 233 15087 15160
intro 15161
spec 5045 1 5046
spec 7959 5 15163
spec 3883 1 3884
mp 123 15165 1412
mp 202 15166 1412
mp 201 15164 15167
mp 219 15168 1412
mp 5027 5028 15169
intro 15170
dne 15171
intro 15172
intro 15173
gen 15174
gen 15175
mp 230 15162 15176
intro 15177
mp 207 10455 1412
spec 422 1 1412
+ 419 5
= 15181 1
= 1 148
refl 150
law 15184
subst 15183 150 17 1412 15185
subst 3000 17 150 15186 3008
= 15181 143
+ 51 4778
+ 127 208
+ 142 6
= 1 15191
= 15191 1
+ 142 1602
= 15194 1
+ 51 2573
= 15196 283
spec 2445 1 2446
refl 2610
law 15199
subst 15197 128 4778 15198 15200
spec 2499 1 2505
subst 15195 2610 15189 15201 15202
= 15191 143
refl 15190
law 15205
subst 15204 208 283 8948 15206
subst 15193 2609 15189 15203 15207
subst 15192 15190 15189 15208 15206
+ 2427 1
+ 2607 5
= 15211 1
+ 2607 1
= 15213 2498
spec 8363 127 8364
spec 15214 1 15215
subst 15212 2610 15189 15201 15216
= 15181 13
refl 465
law 15219
subst 15218 379 2427 7348 15220
subst 15182 15210 15189 15217 15221
subst 15182 15189 15190 15209 15222
subst 15188 208 5 9697 15223
subst 15182 150 17 15187 15224
mp 7954 15180 15225
intro 15226
mp 424 1412 15227
intro 15228
gen 15229
mp 211 15179 15230
intro 15231
dne 15232
mp 7957 1412 15233
intro 15234
= 127 128
= 1 7334
refl 1613
law 15238
subst 15237 1613 17 2243 15239
subst 15236 0 1 1450 15240
subst 12213 25 5 1412 15241
mp 37 1412 15242
intro 15243
dne 15244
mp 7957 1412 15245
intro 15246
mp 207 15235 15247
intro 15248
dne 15249
mp 7957 1412 15250
intro 15251
gen 15252
mp 122 1412 15253
intro 15254
dne 15255
intro 15256
intro 15257
gen 15258
gen 15259
mp 226 15178 15260
intro 15261
= 8 183
imp 15263 89
all 15264
imp 15265 89
imp 346 15266
all 15267
imp 221 15268
all 15269
imp 112 89
imp 15271 888
all 15272
ind 221
mp 112 1412 7965
intro 15275
dne 15276
intro 15277
gen 15278
mp 15273 15274 15279
= 25 379
imp 15281 89
all 15282
imp 15283 89
spec 190 1 1412
spec 189 17 15285
spec 13787 1 1412
= 420 6
imp 15288 89
all 15289
imp 15290 89
imp 1135 15291
spec 190 17 1412
spec 15292 1 15293
mp 136 15294 1412
subst 5042 208 5 9697 15295
mp 7957 1412 15296
intro 15297
mp 927 15287 15298
mp 923 15286 15299
subst 10534 208 5 9697 15300
mp 15284 1412 15301
intro 15302
gen 15303
mp 211 15179 15304
intro 15305
dne 15306
mp 15266 1412 15307
intro 15308
spec 112 6 1412
subst 10467 0 1 1450 15310
mp 15266 1412 15311
intro 15312
mp 207 15309 15313
intro 15314
dne 15315
intro 15316
gen 15317
intro 15318
gen 15319
mp 15270 15280 15320
mp 222 15262 15321
intro 15322
= 208 0
imp 15324 89
= 6 208
imp 15326 89
all 15327
imp 15328 89
imp 15325 15329
imp 213 15330
all 15331
= 0 0
imp 15333 89
= 0 208
imp 15335 89
all 15336
imp 15337 89
imp 15334 15338
ind 213
mp 15333 1412 13030
intro 15341
dne 15342
intro 15343
mp 15339 15340 15344
= 208 208
spec 15327 1 1412
refl 208
law 15348
mp 15346 15347 15349
intro 15350
intro 15351
intro 15352
gen 15353
mp 15332 15345 15354
mp 214 15323 15355
intro 15356
mp 201 15164 1412
spec 125 1 1412
spec 124 5 15359
subst 500 5 1 1412 2517
mp 246 15360 15361
mp 219 15358 15362
mp 5027 5028 15363
intro 15364
intro 15365
gen 15366
gen 15367
mp 205 15357 15368
intro 15369
nz 1
law 15371
+ 5 208
= 15373 1611
+ 1 6
= 15375 8934
imp 15376 1598
+ 1 183
= 15378 13
= 183 5
imp 15379 15380
all 15381
spec 46 208 1412
spec 15382 0 15383
spec 15377 5 15384
+ 17 6
= 15386 1
= 1 1613
refl 1611
law 15389
subst 15388 1611 5 1617 15390
subst 8907 5 1611 15391 1412
+ 17 1602
= 15393 1
spec 2431 1 2437
subst 15394 7813 8904 8914 15395
= 15386 25
refl 15373
law 15398
subst 15397 208 283 8948 15399
subst 15387 7812 8904 15396 15400
subst 15387 8904 7 8925 15401
subst 15387 7 1611 15392 15402
mp 15374 15385 15403
mp 15324 15372 15404
mp 89 1412 15405
intro 15406
gen 15407
mp 194 1412 15408
intro 15409
dne 15410
intro 15411
gen 15412
mp 197 15370 15413
intro 15414
spec 13593 1 1412
+ 379 5
= 15417 208
= 1 150
refl 25
law 15420
subst 15419 25 5 1412 15421
subst 500 5 25 15422 2517
= 15417 1
+ 51 42
s 25
= 1 2416
= 2416 1
+ 42 51
= 2423 1
+ 1 2488
spec 7814 17 7816
+ 1 1399
= 2440 8
refl 15433
law 15435
subst 15434 1399 2488 9312 15436
+ 2419 1
= 15438 2433
spec 22 17 6315
spec 15439 51 15440
subst 15430 15433 15431 15437 15441
subst 15430 15431 15425 15432 15442
s 42
= 1 2423
+ 42 0
s 15446
= 2464 208
add0 42
law 15449
refl 15447
law 15451
subst 15448 15446 42 15450 15452
addS 42 0
law 15454
subst 15430 15447 15444 15453 15455
refl 15429
law 15457
subst 15445 15429 15444 15456 15458
= 2416 208
spec 4779 1 4780
refl 15426
law 15462
subst 15460 25 42 15461 15463
subst 15428 15444 15429 15459 15464
subst 15428 15429 15425 15443 15465
subst 15427 15426 15425 15466 15463
+ 2427 5
= 15468 1
= 2491 283
refl 2430
law 15471
subst 15470 25 42 15461 15472
= 15210 2610
spec 8363 17 8364
spec 15474 1 15475
subst 15469 2430 15425 15473 15476
= 15417 13
refl 184
law 15479
subst 15478 183 2488 9325 15480
subst 15424 8915 15425 15477 15481
subst 15424 15425 15426 15467 15482
subst 15418 25 5 15423 15483
mp 185 15416 15484
intro 15485
mp 13595 1412 15486
intro 15487
gen 15488
mp 122 1412 15489
intro 15490
dne 15491
intro 15492
gen 15493
gen 15494
mp 191 15415 15495
intro 15496
spec 145 1 1412
+ 128 5
= 15499 18
= 2632 128
= 2573 127
imp 15501 15502
= 4469 8
= 4468 5
imp 15504 15505
all 15506
spec 40 128 1412
spec 15507 17 15508
spec 15503 5 15509
+ 2573 17
= 15511 1
+ 1 2419
+ 148 5
= 1 15514
= 15514 1
+ 2424 5
= 15517 1
+ 5 4778
spec 32 127 6615
+ 17 2573
= 15521 25
refl 2433
law 15523
subst 15522 128 4778 15198 15524
spec 2453 1 2457
subst 15518 2433 15519 15525 15526
subst 15518 15519 15513 15520 15527
= 15514 13
refl 174
law 15530
subst 15529 150 2419 2480 15531
subst 15516 15438 15513 15528 15532
subst 15515 174 15513 15533 15531
+ 4778 5
+ 5 142
+ 15536 17
= 15537 1
+ 1 150
+ 5 148
= 15540 8
refl 15539
law 15542
subst 15541 150 2419 2480 15543
+ 15536 1
= 15545 2613
spec 22 127 6315
spec 15546 5 15547
subst 15538 15539 15513 15544 15548
= 15511 42
refl 15499
law 15551
subst 15550 128 4778 15198 15552
subst 15512 15535 15513 15549 15553
subst 15512 15513 174 15534 15554
subst 15512 174 18 1412 15555
mp 15500 15510 15556
mp 129 15498 15557
intro 15558
mp 147 1412 15559
intro 15560
gen 15561
mp 177 1412 15562
intro 15563
dne 15564
intro 15565
gen 15566
gen 15567
gen 15568
mp 182 15497 15569
intro 15570
= 14358 161
imp 15572 89
all 15573
imp 15574 89
= 14370 14214
imp 15576 89
all 15577
imp 15578 89
+ 2549 1667
+ 14214 15580
= 15581 161
spec 15577 15580 1412
+ 6988 64
+ 14232 15584
= 15585 2562
= 1 6161
refl 1051
law 15588
subst 15587 1051 142 1412 15589
subst 5685 142 1051 15590 5687
* 6161 5
+ 6988 15592
+ 14232 15593
* 6161 1
= 15594 15595
= 1 2573
refl 128
law 15598
subst 15597 128 17 1412 15599
subst 3000 17 128 15600 3008
= 15594 1
+ 2549 7097
+ 2553 15603
+ 64 15604
* 1051 128
* 6161 2573
= 1 15607
= 15607 1
+ 5 534
* 15610 4778
+ 17 745
* 15612 15536
= 15613 1
+ 64 2549
+ 2553 7097
+ 15615 15616
+ 6987 6988
* 142 745
+ 6219 15619
+ 15618 15620
= 15621 1
+ 2549 15616
+ 64 15623
+ 6988 15620
+ 6987 15625
= 15626 7006
+ 6988 6246
+ 6219 8348
= 15628 15629
spec 9369 2553 9370
spec 15630 7097 15631
refl 15624
law 15633
subst 15627 15623 15604 15632 15634
+ 15618 1
+ 6987 8348
= 15636 15637
spec 7117 2549 7118
spec 15638 15616 15639
subst 15622 15624 15605 15635 15640
* 5 4778
* 534 4778
+ 15642 15643
* 17 15536
* 745 15536
+ 15645 15646
= 15647 1
+ 15615 15643
+ 15618 15646
= 15650 15636
= 15646 1
+ 1676 14214
+ 6816 14232
= 15654 1
+ 2553 14214
+ 6219 14232
= 15657 6246
spec 6822 127 6823
refl 15656
law 15660
subst 15658 14214 7097 15659 15661
+ 1 14232
= 15654 15663
refl 15653
law 15665
subst 15664 1676 2553 6824 15666
subst 15655 15656 15616 15662 15667
* 745 8
+ 6816 1687
= 15669 15670
spec 11207 1 11208
spec 15671 127 15672
subst 15652 15653 15616 15668 15673
refl 15649
law 15675
subst 15651 15643 15616 15674 15676
+ 1 15646
= 15647 15678
= 15645 1
+ 59 2549
+ 69 6988
= 15682 9191
refl 15681
law 15684
subst 15683 59 64 8408 15685
spec 6382 1 6383
spec 72 127 15687
subst 15680 15681 15615 15686 15688
refl 15644
law 15690
subst 15679 15642 15615 15689 15691
subst 15648 15649 15617 15677 15692
* 15612 1
+ 70 1687
= 15694 15695
* 150 1
+ 315 59
= 15697 15698
all 15699
spec 80 5 1412
spec 15700 534 15701
spec 15696 4778 15702
subst 15614 15644 15617 15693 15703
subst 15614 15617 15605 15641 15704
* 15610 128
* 15612 2573
= 15707 15694
refl 15706
law 15709
subst 15708 128 4778 15198 15710
* 1 2573
= 15607 15712
spec 6469 5 6470
refl 15606
law 15715
subst 15713 1051 15610 15714 15716
subst 15609 15706 15611 15711 15717
subst 15609 15611 15605 15705 15718
subst 15608 15606 15605 15719 15716
+ 2553 2549
+ 64 15721
+ 7097 15722
+ 6219 6988
+ 6987 15724
+ 15619 15725
= 15726 1
+ 7097 15721
+ 64 15728
+ 15619 15724
+ 6987 15730
= 15731 7006
= 15730 1
+ 7097 2549
+ 2553 15734
+ 15619 6988
+ 6219 15736
= 15737 6246
+ 15619 1
+ 1 15619
= 15739 15740
spec 15 7097 1412
spec 15741 2549 15742
refl 15735
law 15744
subst 15738 15734 15603 15743 15745
+ 15619 6246
+ 6219 15739
= 15747 15748
* 534 782
+ 15750 8
+ 15750 1
+ 5 15752
= 15751 15753
all 15754
spec 34 7097 1412
spec 15755 2553 15756
spec 15749 2549 15757
subst 15733 15735 15604 15746 15758
refl 15729
law 15760
subst 15732 15728 15604 15759 15761
+ 15619 7006
+ 6987 15739
= 15763 15764
spec 15755 64 15756
spec 15765 15721 15766
subst 15727 15729 15605 15762 15767
* 1051 1
+ 2549 15769
+ 7097 15770
+ 15619 15593
= 15772 15739
= 15593 1
+ 64 2553
+ 2549 15775
+ 6987 6219
+ 6988 15777
= 15778 1
+ 2549 2553
+ 64 15780
+ 6988 6219
+ 6987 15782
= 15783 7006
spec 9192 2553 9193
refl 15781
law 15786
subst 15784 15780 15721 15785 15787
+ 6988 7006
= 15789 15637
spec 9369 64 9370
spec 15790 2553 15791
subst 15779 15781 15722 15788 15792
= 15593 8348
= 15592 1
* 15610 1
* 15612 5
= 15797 1
+ 59 1676
+ 69 6816
= 15800 1
+ 64 1676
+ 6987 6816
= 15803 7006
refl 15802
law 15805
subst 15804 1676 2553 6824 15806
= 15800 6828
refl 15799
law 15809
subst 15808 59 64 8408 15810
subst 15801 15802 15775 15807 15811
spec 15696 1 15702
subst 15798 15799 15775 15812 15813
= 15592 64
refl 15769
law 15816
subst 15815 1051 15610 15714 15817
subst 15795 15796 15775 15814 15818
refl 15770
law 15820
subst 15794 15769 15775 15819 15821
subst 15774 15776 15722 15793 15822
refl 15771
law 15824
subst 15773 15770 15722 15823 15825
+ 1 15593
= 15594 15827
+ 14214 15770
refl 15829
law 15830
subst 15828 14214 7097 15659 15831
subst 15602 15771 15723 15826 15832
subst 15602 15723 15605 15768 15833
subst 15602 15605 15606 15720 15834
subst 15596 128 17 15601 15835
subst 15586 1051 142 15591 15836
mp 15582 15583 15837
intro 15838
mp 15579 1412 15839
intro 15840
gen 15841
mp 131 1412 15842
intro 15843
dne 15844
mp 15575 1412 15845
intro 15846
gen 15847
mp 146 1412 15848
intro 15849
dne 15850
intro 15851
intro 15852
gen 15853
gen 15854
gen 15855
gen 15856
mp 173 15571 15857
intro 15858
+ 2402 1
= 15860 148
imp 15861 89
all 15862
imp 15863 89
+ 1317 1
= 15865 2402
imp 15866 89
all 15867
imp 15868 89
+ 2402 8
= 15870 148
spec 15867 8 1412
+ 1317 18
= 15873 4778
+ 6161 1
= 15873 15875
= 15873 1
+ 5 2531
+ 1 15878
+ 1051 128
+ 6161 2573
= 1 15881
= 15881 1
+ 15610 4778
+ 15612 15536
= 15885 1
+ 1 2531
+ 5 15887
spec 32 2531 6615
+ 534 4778
+ 5 15890
+ 745 15536
+ 17 15892
= 15893 25
= 15892 1
+ 1 2402
+ 5 1317
= 15897 8
spec 6469 127 6470
refl 15896
law 15900
subst 15898 2402 2531 15899 15901
+ 745 8
+ 5 4525
= 15903 15904
+ 782 8
+ 5 4540
= 15906 15907
all 15908
spec 34 534 1412
spec 15909 1 15910
spec 15905 127 15911
subst 15895 15896 15887 15902 15912
refl 15891
law 15914
subst 15894 15890 15887 15913 15915
+ 15612 1
+ 17 4525
= 15917 15918
spec 2455 534 2456
spec 15919 4778 15920
subst 15886 15891 15888 15916 15921
subst 15886 15888 15879 15889 15922
+ 15610 128
+ 15612 2573
= 15925 15917
refl 15924
law 15927
subst 15926 128 4778 15198 15928
+ 1 2573
= 15881 15930
refl 15880
law 15932
subst 15931 1051 15610 15714 15933
subst 15883 15924 15884 15929 15934
subst 15883 15884 15879 15923 15935
subst 15882 15880 15879 15936 15933
+ 2531 13
+ 142 745
+ 15939 6324
= 15940 1
+ 1 15610
+ 127 15942
+ 5 15612
+ 142 15944
= 15945 1
+ 127 15610
+ 1 15947
+ 142 15612
+ 5 15949
= 15950 8
+ 142 25
= 15952 2452
spec 2503 5 2504
spec 15953 534 15954
refl 15948
law 15956
subst 15951 15947 15878 15955 15957
spec 2614 15610 6759
subst 15946 15948 15879 15958 15959
+ 534 13
+ 127 15961
+ 745 6324
+ 142 15963
= 15964 143
= 15963 1
+ 1 1051
+ 5 6161
= 15968 8
refl 15967
law 15970
subst 15969 1051 15610 15714 15971
spec 15905 5 15911
subst 15966 15967 15942 15972 15973
refl 15962
law 15975
subst 15965 15961 15942 15974 15976
+ 15939 1
+ 142 4525
= 15978 15979
= 10925 2500
all 15981
spec 23 127 1412
spec 15982 534 15983
spec 15980 13 15984
subst 15941 15962 15943 15977 15985
subst 15941 15943 15879 15960 15986
+ 2531 8
+ 15939 18
= 15989 15978
refl 15988
law 15991
subst 15990 8 13 6561 15992
+ 1 18
= 15873 15994
refl 15870
law 15996
subst 15995 2402 2531 15899 15997
subst 15877 15988 15938 15993 15998
subst 15877 15938 15879 15987 15999
subst 15877 15879 15880 15937 16000
subst 15876 128 17 15601 16001
subst 15874 1051 142 15591 16002
mp 15871 15872 16003
intro 16004
mp 15869 1412 16005
intro 16006
gen 16007
mp 131 1412 16008
intro 16009
dne 16010
mp 15864 1412 16011
intro 16012
gen 16013
mp 146 1412 16014
intro 16015
dne 16016
intro 16017
intro 16018
gen 16019
gen 16020
gen 16021
gen 16022
mp 160 15859 16023
intro 16024
= 2612 17
spec 13771 8 1412
+ 534 18
= 16028 1
= 16028 13
= 1 4468
subst 16031 2573 127 1412 4609
refl 127
law 16033
subst 8152 127 2573 16032 16034
+ 1 15536
+ 4468 5
= 1 16037
= 16037 1
+ 4775 5
= 16040 1
+ 5 2444
spec 32 142 6615
+ 17 1051
= 16044 25
spec 2623 1 2624
refl 2613
law 16047
subst 16045 143 2444 16046 16048
+ 4775 1
+ 17 1486
= 16050 16051
spec 2455 142 2456
spec 16052 1 16053
subst 16041 2613 16042 16049 16054
subst 16041 16042 16036 16043 16055
= 16037 13
spec 2623 5 2624
refl 2632
law 16059
subst 16057 2573 15536 16058 16060
subst 16039 15545 16036 16056 16061
subst 16038 2632 16036 16062 16060
+ 142 13
+ 534 6324
= 16065 1
+ 5 4468
= 16067 8
refl 15930
law 16069
subst 16068 2573 15536 16058 16070
all 15905
spec 34 142 1412
spec 16072 1 16073
spec 2502 5 16074
subst 16066 15930 16036 16071 16075
= 16028 1486
refl 2612
law 16078
subst 16077 8 13 6561 16079
subst 16029 16064 16036 16076 16080
subst 16029 16036 2632 16063 16081
subst 16030 2573 127 16035 16082
subst 16029 128 17 15601 16083
mp 16026 16027 16084
intro 16085
mp 13773 1412 16086
intro 16087
gen 16088
mp 131 1412 16089
intro 16090
dne 16091
mp 1483 1412 16092
intro 16093
gen 16094
mp 131 1412 16095
intro 16096
dne 16097
intro 16098
intro 16099
gen 16100
gen 16101
gen 16102
mp 141 16025 16103
intro 16104
= 1611 1
spec 121 0 1412
= 1613 1
subst 16108 5 1 1412 1617
mp 16106 16107 16109
intro 16110
intro 16111
gen 16112
gen 16113
mp 126 16105 16114
intro 16115
= 1409 208
spec 115 51 1412
= 1 6
subst 16119 208 283 8948 15349
subst 1461 283 208 16120 8932
mp 16117 16118 16121
intro 16122
gen 16123
mp 118 16116 16124
intro 16125
spec 110 1 1412
spec 3 1 1412
mp 3 16127 16128
intro 16129
gen 16130
mp 113 16126 16131
intro 16132
= 8934 1
spec 105 0 1412
mp 16134 16135 8938
intro 16136
gen 16137
mp 108 16133 16138
intro 16139
* 1 0
= 16141 0
spec 100 0 1412
mul0 1
law 16144
mp 16142 16143 16145
intro 16146
gen 16147
mp 103 16140 16148
intro 16149
spec 95 1 1412
mp 56 16151 2587
intro 16152
gen 16153
mp 98 16150 16154
intro 16155
spec 90 51 1412
mp 53 16157 2691
intro 16158
gen 16159
mp 93 16156 16160
intro 16161
* 69 208
* 5 208
* 17 16164
= 16163 16165
imp 84 16166
all 16167
* 59 0
* 5 16141
= 16169 16170
ind 84
* 69 0
= 16173 1
* 5 0
= 14950 70
= 1 16175
refl 16141
law 16178
subst 16177 16141 0 16145 16179
refl 16175
law 16181
subst 16176 0 16141 16180 16182
= 1 14950
mul0 5
law 16185
subst 16184 16175 0 16186 16182
subst 1414 16175 16170 16183 16187
mul0 59
law 16189
subst 16174 0 16170 16188 16190
mp 16171 16172 16191
* 948 6
= 16193 1
+ 82 69
* 948 5
+ 16196 948
= 16197 1
+ 83 69
+ 9620 948
= 16200 1
+ 59 5
* 17 16202
+ 69 17
* 127 16204
= 16205 315
* 17 6
= 1 16207
mulS 5 1
law 16209
refl 16164
law 16211
subst 16208 16164 16202 16210 16212
refl 16203
law 16214
subst 16206 16202 16164 16213 16215
= 1 16205
+ 69 1
* 127 16218
+ 9620 315
= 16219 16220
spec 7183 59 7184
spec 16221 5 16222
subst 16217 16203 16199 16223 16215
subst 16201 16203 16165 16216 16224
= 16197 8709
refl 16195
law 16227
subst 16226 82 83 1412 16228
subst 16198 16199 16165 16225 16229
mulS 69 1
law 16231
subst 16194 16195 16165 16230 16232
intro 16233
gen 16234
mp 16168 16192 16235
gen 16236
gen 16237
mp 87 16162 16238
intro 16239
* 10884 5
= 16241 1
* 1 18
* 5 10884
= 16244 1
+ 2522 64
+ 2549 6987
= 16247 1
+ 70 64
+ 163 6987
= 16250 14913
spec 66 1 1412
spec 65 5 16252
refl 16249
law 16254
subst 16251 64 59 16253 16255
+ 1 6987
= 16247 16257
spec 65 17 16252
refl 16246
law 16260
subst 16258 2522 70 16259 16261
subst 16248 16249 77 16256 16262
spec 2682 5 2684
subst 16245 16246 77 16263 16264
* 10884 1
* 1 10884
= 16266 16267
spec 66 18 1412
spec 16268 1 16269
subst 16242 16243 77 16265 16270
gen 16271
gen 16272
gen 16273
mp 81 16240 16274
intro 16275
* 17 15373
* 17 208
+ 69 16278
= 16277 16279
imp 72 16280
all 16281
* 5 8934
+ 59 16175
= 16283 16284
ind 72
* 17 1611
= 16287 1
= 69 1
+ 59 0
+ 69 0
= 16291 16218
refl 16290
law 16293
subst 16292 0 16175 16187 16294
= 1 16291
add0 59
law 16297
subst 16296 16290 59 16298 16294
subst 16289 16290 16284 16295 16299
= 16287 70
refl 16283
law 16302
subst 16301 8934 1 8938 16303
subst 16288 59 16284 16300 16304
mp 16285 16286 16305
* 127 15386
= 16307 1
* 17 9
s 18
* 127 16310
= 16311 1
+ 68 17
* 127 18
+ 16314 127
= 16315 1
+ 71 17
+ 948 163
+ 16318 127
= 16319 1
+ 70 17
+ 69 16321
+ 163 127
+ 948 16323
= 16324 13714
* 127 6
= 1 16326
mulS 17 1
law 16328
refl 16278
law 16330
subst 16327 16278 16321 16329 16331
refl 16322
law 16333
subst 16325 16321 16278 16332 16334
+ 16318 1
+ 948 14913
= 16336 16337
+ 6959 5
+ 16339 1
+ 6959 8
= 16340 16341
all 16342
spec 23 69 1412
spec 16343 70 16344
spec 16338 17 16345
subst 16320 16322 16279 16335 16346
= 16315 4778
refl 16313
law 16349
subst 16348 68 71 1412 16350
subst 16316 16317 16279 16347 16351
mulS 17 8
law 16353
subst 16312 16313 16279 16352 16354
= 16307 315
addS 5 1
law 16357
refl 16277
law 16359
subst 16356 15373 9 16358 16360
subst 16308 16309 16279 16355 16361
intro 16362
gen 16363
mp 16282 16306 16364
gen 16365
gen 16366
mp 75 16276 16367
intro 16368
= 16164 11876
imp 65 16370
all 16371
= 16141 48
ind 65
= 16175 1
subst 15040 48 0 15038 15042
subst 16375 0 48 16376 16145
mp 16373 16374 16377
= 16207 1
= 16204 1
+ 64 5
= 1 3899
spec 62 1 1412
spec 61 5 16383
refl 11876
law 16385
subst 16382 11876 16381 16384 16386
= 16204 42
refl 16202
law 16389
subst 16388 59 64 1412 16390
subst 16380 16381 11876 16387 16391
subst 16379 16202 11876 16392 16210
intro 16393
gen 16394
mp 16372 16378 16395
gen 16396
mp 67 16369 16397
intro 16398
* 6 208
+ 16164 208
= 16400 16401
imp 61 16402
all 16403
+ 16141 0
= 12017 16405
ind 61
= 12021 1
+ 16175 0
= 1 16409
add0 16141
law 16411
refl 16405
law 16413
subst 16410 16405 16141 16412 16414
subst 1414 16141 16405 16415 16180
subst 16408 0 16405 16416 12025
mp 16406 16407 16417
* 183 6
= 16419 1
+ 668 183
= 16421 1
+ 60 6
+ 69 5
+ 16424 183
= 16425 1
+ 60 5
s 16427
+ 16424 17
s 16429
= 16430 1
+ 16202 1
s 16432
+ 16204 5
s 16434
= 16435 1
+ 16202 208
+ 16204 6
= 16438 15375
refl 16437
law 16440
subst 16439 16202 16164 16213 16441
= 1 16438
addS 16202 1
law 16444
subst 16443 16437 16433 16445 16441
subst 16436 16437 16401 16442 16446
= 16430 208
+ 16424 1
+ 16218 5
= 16449 16450
+ 1034 1
+ 13714 5
= 16452 16453
all 16454
spec 29 59 1412
spec 16455 1 16456
spec 16451 5 16457
refl 16428
law 16459
subst 16448 16427 16432 16458 16460
subst 16431 16433 16401 16447 16461
addS 60 5
law 16463
subst 16426 16428 16401 16462 16464
= 16421 15378
subst 16466 58 60 1412 12147
subst 16422 16423 16401 16465 16467
mulS 6 1
law 16469
subst 16420 12145 16401 16468 16470
intro 16471
gen 16472
mp 16404 16418 16473
gen 16474
mp 63 16399 16475
intro 16476
* 51 208
= 16478 208
imp 56 16479
all 16480
* 51 0
= 16482 0
ind 56
mul0 51
law 16485
mp 16483 16484 16486
* 51 6
= 16488 1
+ 55 51
+ 649 51
= 16491 1
+ 55 0
s 16493
+ 649 0
s 16495
= 16496 1
subst 14140 55 1 1412 14142
= 16496 208
add0 55
law 16500
refl 16494
law 16502
subst 16499 16493 55 16501 16503
subst 16497 14131 208 16498 16504
addS 55 0
law 16506
subst 16492 16494 208 16505 16507
mulS 51 1
law 16509
subst 16489 16490 208 16508 16510
intro 16511
gen 16512
mp 16481 16487 16513
mp 57 16477 16514
intro 16515
= 2673 1
+ 16141 1
+ 16175 5
= 16519 1
= 16519 13
refl 16518
law 16522
subst 16521 16141 0 16145 16523
subst 16520 2 1 16128 16524
mulS 1 0
law 16526
subst 16517 16518 1 16525 16527
gen 16528
mp 54 16516 16529
intro 16530
* 0 208
= 16532 0
imp 49 16533
all 16534
= 329 0
ind 49
mp 16536 16537 14774
* 0 6
= 16539 1
+ 48 0
+ 15039 0
= 16542 1
add0 48
law 16544
subst 16543 48 0 1412 16545
mulS 0 1
law 16547
subst 16540 16541 0 16546 16548
intro 16549
gen 16550
mp 16535 16538 16551
mp 50 16531 16552
intro 16553
= 128 25
imp 16555 2996
= 143 8
= 142 5
imp 16557 16558
all 16559
spec 40 17 1412
spec 16560 5 16561
spec 16556 1 16562
= 150 1
= 2419 1
spec 14 5 8931
subst 16565 13 8 16566 1412
subst 16564 42 8 16567 15461
mp 36 16563 16568
intro 16569
gen 16570
gen 16571
gen 16572
mp 47 16554 16573
intro 16574
+ 17 208
= 16576 15373
imp 16577 37
imp 38 16578
all 16579
= 1611 8934
imp 16581 119
ind 38
subst 16108 8934 1 8938 1412
subst 2181 1611 1 16584 15391
intro 16585
mp 16582 16583 16586
= 15426 9
inj 25 8
law 16589
= 2415 1
subst 16591 15373 9 16358 1412
= 1 2415
addS 17 1
law 16594
refl 16576
law 16596
subst 16593 16576 15426 16595 16597
subst 15428 16576 9 16592 16598
mp 16588 16590 16599
mp 36 1412 16600
intro 16601
intro 16602
gen 16603
mp 16580 16587 16604
gen 16605
gen 16606
mp 41 16575 16607
intro 16608
+ 127 18
= 16610 1
+ 10884 5
= 16612 1
+ 6324 1
+ 10975 1
= 16615 7033
spec 2455 17 2456
spec 16616 1 16617
= 16612 13
spec 4779 5 4780
refl 19
law 16621
subst 16619 18 6324 16620 16622
subst 16613 16614 31 16618 16623
= 1 16612
+ 10884 1
= 16626 7032
spec 2634 5 2635
spec 16627 1 16628
subst 16625 19 20 16629 16622
subst 16611 19 31 16624 16630
gen 16631
gen 16632
gen 16633
mp 35 16609 16634
intro 16635
+ 17 13
+ 150 17
= 1 16638
spec 2634 1 2635
spec 2454 5 16640
refl 26
law 16642
subst 16639 26 16637 16641 16643
= 16610 128
refl 20
law 16646
subst 16645 8 13 6561 16647
subst 16611 16637 26 16644 16648
subst 16613 20 26 16649 16629
gen 16650
gen 16651
gen 16652
mp 30 16636 16653
intro 16654
+ 18 208
+ 17 15373
= 16656 16657
imp 21 16658
all 16659
+ 8 0
+ 5 8934
= 16661 16662
ind 21
+ 18 0
= 16665 1
= 18 25
= 1 1611
refl 8934
law 16669
subst 16668 8934 1 8938 16670
refl 8
law 16672
subst 16667 1 8934 16671 16673
add0 8
law 16675
subst 16666 8 16662 16674 16676
mp 16663 16664 16677
+ 10884 6
= 16679 1
s 19
s 16612
= 16682 1
s 20
s 16610
= 16685 1
+ 17 9
+ 127 16310
= 16688 128
= 1 15386
subst 16690 15373 9 16358 15399
refl 16687
law 16692
subst 16689 9 15373 16691 16693
= 1 16688
addS 17 8
law 16696
subst 16695 16687 16684 16697 16693
subst 16686 16687 16657 16694 16698
= 16682 208
refl 16681
law 16701
subst 16700 19 20 1412 16702
subst 16683 16684 16657 16699 16703
addS 18 1
law 16705
subst 16680 16681 16657 16704 16706
intro 16707
gen 16708
mp 16660 16678 16709
gen 16710
gen 16711
mp 24 16655 16712
intro 16713
= 15373 8899
imp 14 16715
all 16716
= 8934 2
ind 14
= 1 10915
refl 2
law 16721
subst 16720 2 1 16128 16722
subst 16106 1 2 16723 8938
mp 16718 16719 16724
= 16310 1
s 13
= 1 8902
spec 11 1 1412
spec 10 5 16729
subst 16728 8899 16727 16730 8950
= 16310 208
refl 9
law 16733
subst 16732 8 13 1412 16734
subst 16726 16727 8899 16731 16735
subst 15387 9 8899 16736 16358
intro 16737
gen 16738
mp 16717 16725 16739
gen 16740
mp 16 16714 16741
intro 16742
+ 6 208
s 15373
= 16744 16745
imp 10 16746
all 16747
+ 208 0
= 16749 8935
ind 10
+ 6 0
= 16752 1
subst 15326 1 8934 16671 15349
add0 208
law 16755
subst 16753 208 8935 16754 16756
mp 16750 16751 16757
+ 183 6
= 16759 1
s 7
s 8905
= 16762 1
s 9
s 16310
= 16765 208
refl 16764
law 16767
subst 16766 9 15373 16691 16768
= 16762 208
refl 16761
law 16771
subst 16770 7 9 1412 16772
subst 16763 16764 16745 16769 16773
addS 6 1
law 16775
subst 16760 16761 16745 16774 16776
intro 16777
gen 16778
mp 16748 16758 16779
gen 16780
mp 12 16743 16781
intro 16782
+ 0 208
= 16784 208
imp 3 16785
all 16786
= 14769 0
ind 3
mp 16788 16789 14771
+ 0 6
= 16791 1
s 2
s 10915
= 16794 208
refl 16793
law 16796
subst 16795 2 1 1412 16797
addS 0 1
law 16799
subst 16792 16793 208 16798 16800
intro 16801
gen 16802
mp 16787 16790 16803
mp 4 16783 16804"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 11
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 11 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = (n2 + (Nat.succ 0))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n0 + n4) = n3)) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = (n2 + (Nat.succ 0))))))))))) :=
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
