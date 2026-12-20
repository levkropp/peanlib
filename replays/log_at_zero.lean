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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 3 3
imp 9 10
imp 10 10
s 4
+ 13 1
= 14 0
imp 15 6
all 16
imp 17 6
+ 4 1
= 19 3
imp 20 6
all 21
imp 22 6
* 4 0
s 24
= 14 25
imp 26 6
all 27
imp 28 6
v n2
* 1 25
+ 31 4
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
s 30
+ 40 1
= 41 3
imp 42 6
all 43
imp 44 6
s 0
+ 46 1
v n3
* 40 48
s 49
= 47 50
imp 51 6
all 52
imp 53 6
v n4
* 1 50
+ 56 0
= 55 57
imp 58 6
all 59
imp 60 6
imp 61 6
imp 54 62
imp 63 6
v n6
* 0 65
s 66
+ 67 1
s 40
* 69 48
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 1 71
+ 76 66
= 55 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 64 84
imp 45 85
all 86
all 87
s 48
+ 89 1
= 90 25
imp 91 6
all 92
imp 93 6
+ 31 48
= 30 95
imp 96 6
all 97
imp 98 6
imp 99 6
imp 94 100
imp 101 6
imp 102 6
imp 88 103
imp 104 6
imp 105 6
imp 39 106
imp 107 6
imp 108 6
all 109
imp 110 6
imp 111 6
all 112
imp 113 6
= 2 3
imp 115 6
all 116
imp 117 6
* 0 30
= 19 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 118 124
imp 125 6
imp 126 6
imp 114 127
imp 128 6
imp 129 6
all 130
imp 131 6
imp 23 132
imp 18 133
imp 134 6
imp 12 135
imp 136 6
imp 137 6
imp 11 138
imp 139 6
all 140"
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
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
= 0 0
imp 119 119
s 51
+ 121 1
= 122 5
imp 123 89
all 124
imp 125 89
+ 51 1
= 127 0
imp 128 89
all 129
imp 130 89
* 51 5
s 132
= 122 133
imp 134 89
all 135
imp 136 89
* 1 133
+ 138 51
= 17 139
imp 140 89
all 141
imp 142 89
imp 143 89
imp 137 144
imp 145 89
s 17
+ 147 1
= 148 0
imp 149 89
all 150
imp 151 89
* 147 94
s 153
= 7 154
imp 155 89
all 156
imp 157 89
v n4
* 1 154
+ 160 5
= 159 161
imp 162 89
all 163
imp 164 89
imp 165 89
imp 158 166
imp 167 89
v n6
* 5 169
s 170
+ 171 1
s 147
* 173 94
s 174
= 172 175
imp 176 89
all 177
imp 178 89
* 1 175
+ 180 170
= 159 181
imp 182 89
all 183
imp 184 89
imp 185 89
imp 179 186
imp 187 89
imp 168 188
imp 152 189
all 190
all 191
s 94
+ 193 1
= 194 133
imp 195 89
all 196
imp 197 89
+ 138 94
= 17 199
imp 200 89
all 201
imp 202 89
imp 203 89
imp 198 204
imp 205 89
imp 206 89
imp 192 207
imp 208 89
imp 209 89
imp 146 210
imp 211 89
imp 212 89
all 213
imp 214 89
imp 215 89
all 216
imp 217 89
= 8 0
imp 219 89
all 220
imp 221 89
* 5 17
= 127 223
imp 224 89
all 225
imp 226 89
imp 227 89
imp 222 228
imp 229 89
imp 230 89
imp 218 231
imp 232 89
imp 233 89
all 234
imp 235 89
imp 131 236
imp 126 237
imp 238 89
imp 120 239
imp 240 89
= 8 51
imp 242 89
all 243
imp 244 89
imp 245 119
hyp
refl 0
law 248
intro 249
mp 246 247 250
mp 120 247 250
spec 117 0 247
= 2 0
imp 254 89
all 255
imp 256 89
= 2 5
imp 258 89
all 259
imp 260 89
= 127 5
imp 262 89
all 263
imp 264 89
imp 261 265
imp 131 266
= 127 17
imp 268 89
all 269
imp 270 89
imp 103 265
imp 271 272
all 273
spec 111 51 247
spec 274 0 275
spec 267 0 276
mp 131 277 247
spec 92 0 247
mp 257 278 279
mp 131 253 280
intro 281
dne 282
intro 283
intro 284
mp 238 252 285
intro 286
mp 241 251 287
intro 288
gen 289
intro 290
s 1
= 292 0
nz 1
law 294
+ 5 292
+ 5 0
= 296 297
+ 1 6
+ 1 0
= 299 300
= 6 0
imp 301 302
+ 1 147
= 304 13
= 147 5
imp 305 306
all 307
spec 46 292 247
spec 308 0 309
spec 303 5 310
+ 17 6
= 312 1
+ 147 5
= 314 1
+ 17 0
= 1 316
add0 5
law 318
refl 297
law 320
subst 317 297 5 319 321
subst 315 5 297 322 247
+ 51 13
= 1 314
+ 51 5
+ 326 1
+ 51 17
+ 328 5
= 329 1
+ 51 8
+ 51 18
= 332 127
= 25 42
spec 15 5 247
spec 334 1 335
refl 331
law 337
subst 333 8 13 336 338
+ 328 1
+ 51 25
= 340 341
= 327 331
all 343
spec 23 51 247
spec 344 5 345
spec 342 1 346
subst 330 331 324 339 347
= 314 13
= 147 1
+ 5 51
spec 334 51 335
+ 17 51
= 1 353
= 353 1
s 297
s 316
= 357 292
refl 356
law 359
subst 358 297 5 319 360
addS 5 0
law 362
subst 355 356 6 361 363
refl 351
law 365
subst 354 351 6 364 366
subst 350 351 326 352 367
refl 7
law 369
subst 349 6 326 368 370
subst 315 327 324 348 371
subst 325 7 324 372 370
+ 5 127
+ 17 326
= 375 1
+ 17 127
= 377 341
+ 94 8
+ 5 95
= 379 380
all 381
spec 34 5 247
spec 382 51 383
spec 378 1 384
subst 376 331 324 339 385
= 312 25
= 6 1
+ 1 51
spec 15 1 247
spec 14 51 390
= 1 351
= 351 1
s 300
= 356 292
add0 1
law 396
refl 394
law 398
subst 395 300 1 397 399
addS 1 0
law 401
subst 393 394 292 400 402
refl 389
law 404
subst 392 389 292 403 405
subst 388 389 127 391 406
refl 296
law 408
subst 387 292 127 407 409
subst 313 374 324 386 410
subst 313 324 7 373 411
subst 313 7 297 323 412
mp 298 311 413
mp 293 295 414
mp 89 247 415
intro 416
gen 417
mp 115 247 418
intro 419
dne 420
intro 421
gen 422
mp 118 291 423
intro 424
+ 159 1
= 426 17
imp 427 89
all 428
imp 429 89
v n5
+ 431 1
= 432 94
imp 433 89
all 434
imp 435 89
+ 159 8
= 437 17
spec 434 8 247
+ 431 18
= 440 1
= 1 94
+ 159 5
= 1 443
refl 95
law 445
subst 444 95 17 247 446
refl 17
law 448
subst 442 17 95 447 449
= 440 13
= 1 159
+ 431 17
= 1 453
refl 443
law 455
subst 454 443 94 247 456
refl 94
law 458
subst 452 94 443 457 459
+ 5 159
+ 1 461
+ 443 1
+ 453 5
= 1 464
= 464 1
+ 461 1
+ 17 431
+ 468 5
= 469 1
+ 1 159
+ 5 471
spec 382 1 383
spec 32 159 473
+ 5 426
+ 431 5
+ 17 476
= 477 25
+ 1 431
= 432 479
spec 15 159 247
spec 480 1 481
refl 475
law 483
subst 478 426 471 482 484
+ 468 1
+ 17 432
= 486 487
+ 94 5
+ 489 1
= 490 379
all 491
spec 23 5 247
spec 492 159 493
spec 488 1 494
subst 470 475 472 485 495
subst 470 472 462 474 496
= 464 13
spec 480 5 481
refl 463
law 500
subst 498 443 461 499 501
subst 466 467 462 497 502
subst 465 463 462 503 501
+ 159 13
+ 5 17
+ 431 506
= 507 1
+ 1 443
+ 5 453
= 510 8
refl 509
law 512
subst 511 443 461 499 513
+ 431 8
+ 5 432
= 515 516
+ 169 8
+ 169 1
+ 5 519
= 518 520
all 521
spec 34 159 247
spec 522 1 523
spec 517 5 524
subst 508 509 462 514 525
= 440 432
refl 437
law 528
subst 527 8 13 336 529
subst 441 505 462 526 530
subst 441 462 463 504 531
subst 451 443 94 460 532
subst 441 95 17 450 533
mp 438 439 534
intro 535
mp 436 247 536
intro 537
gen 538
mp 98 247 539
intro 540
dne 541
mp 430 247 542
intro 543
gen 544
mp 98 247 545
intro 546
dne 547
intro 548
intro 549
gen 550
gen 551
gen 552
mp 112 425 553
intro 554
= 300 1
spec 90 0 247
mp 556 557 397
intro 558
gen 559
mp 93 555 560
intro 561
* 69 292
* 5 292
* 17 564
= 563 565
imp 84 566
all 567
* 59 0
* 1 0
* 5 570
= 569 571
ind 84
* 69 0
= 574 1
= 0 1
* 5 0
* 17 0
= 578 70
= 1 577
mul0 1
law 581
refl 570
law 583
subst 580 570 0 582 584
refl 577
law 586
subst 579 0 570 585 587
= 1 578
mul0 5
law 590
subst 589 577 0 591 587
subst 576 577 571 588 592
mul0 59
law 594
subst 575 0 571 593 595
mp 572 573 596
* 94 17
* 598 6
= 599 1
+ 82 69
* 598 5
+ 602 598
= 603 1
+ 83 69
* 94 69
+ 606 598
= 607 1
+ 59 5
* 17 609
+ 69 17
* 94 611
* 94 1
= 612 613
* 17 6
= 1 615
mulS 5 1
law 617
refl 564
law 619
subst 616 564 609 618 620
refl 610
law 622
subst 614 609 564 621 623
= 1 612
+ 69 1
* 94 626
+ 606 613
= 627 628
* 159 8
* 159 5
* 159 1
+ 631 632
= 630 633
all 634
spec 74 17 247
spec 635 59 636
spec 629 5 637
subst 625 610 605 638 623
subst 608 610 565 624 639
+ 1 598
= 603 641
refl 601
law 643
subst 642 82 83 247 644
subst 604 605 565 640 645
mulS 69 1
law 647
subst 600 601 565 646 648
intro 649
gen 650
mp 568 597 651
gen 652
gen 653
mp 87 562 654
intro 655
+ 94 17
* 657 5
= 658 1
* 1 18
* 5 657
= 661 1
* 1 17
+ 663 64
* 5 94
+ 665 223
= 666 1
+ 70 64
* 94 5
+ 669 223
+ 669 1
= 670 671
spec 66 1 247
spec 65 5 673
refl 668
law 675
subst 672 64 59 674 676
+ 1 223
= 666 678
spec 65 17 673
refl 664
law 681
subst 679 663 70 680 682
subst 667 668 77 677 683
* 5 95
+ 665 59
= 685 686
spec 74 1 247
spec 73 17 688
spec 687 5 689
subst 662 664 77 684 690
* 657 1
* 1 657
= 692 693
spec 66 18 247
spec 694 1 695
subst 659 660 77 691 696
gen 697
gen 698
gen 699
mp 81 656 700
intro 701
* 17 296
* 17 292
+ 69 704
= 703 705
imp 72 706
all 707
* 5 300
+ 59 577
= 709 710
ind 72
* 17 297
= 713 1
= 69 1
+ 59 0
+ 69 0
= 717 626
refl 716
law 719
subst 718 0 577 592 720
= 1 717
add0 59
law 723
subst 722 716 59 724 720
subst 715 716 710 721 725
= 713 70
refl 709
law 728
subst 727 300 1 397 729
subst 714 59 710 726 730
mp 711 712 731
* 94 312
= 733 1
* 17 9
s 18
* 94 736
= 737 1
+ 68 17
* 94 18
+ 740 94
= 741 1
+ 71 17
+ 598 669
+ 744 94
= 745 1
+ 70 17
+ 69 747
+ 669 94
+ 598 749
+ 598 1
= 750 751
* 94 6
= 1 753
mulS 17 1
law 755
refl 704
law 757
subst 754 704 747 756 758
refl 748
law 760
subst 752 747 704 759 761
+ 744 1
+ 598 671
= 763 764
* 159 94
+ 766 5
+ 767 1
+ 766 8
= 768 769
all 770
spec 23 69 247
spec 771 70 772
spec 765 17 773
subst 746 748 705 762 774
+ 1 94
= 741 776
refl 739
law 778
subst 777 68 71 247 779
subst 742 743 705 775 780
mulS 17 8
law 782
subst 738 739 705 781 783
= 733 613
addS 5 1
law 786
refl 703
law 788
subst 785 296 9 787 789
subst 734 735 705 784 790
intro 791
gen 792
mp 708 732 793
gen 794
gen 795
mp 75 702 796
intro 797
* 292 5
= 564 799
imp 65 800
all 801
= 570 48
ind 65
= 577 1
* 0 5
= 1 806
spec 49 1 247
refl 48
law 809
subst 807 48 0 808 810
subst 805 0 48 811 582
mp 803 804 812
= 615 1
= 611 1
+ 64 5
* 6 17
= 1 817
spec 62 1 247
spec 61 5 819
refl 799
law 821
subst 818 799 816 820 822
= 611 42
refl 609
law 825
subst 824 59 64 247 826
subst 815 816 799 823 827
subst 814 609 799 828 618
intro 829
gen 830
mp 802 813 831
gen 832
mp 67 798 833
intro 834
* 6 292
+ 564 292
= 836 837
imp 61 838
all 839
* 292 0
+ 570 0
= 841 842
ind 61
* 6 0
= 845 1
+ 577 0
= 1 847
add0 570
law 849
refl 842
law 851
subst 848 842 570 850 852
subst 576 570 842 853 585
mul0 292
law 855
subst 846 0 842 854 856
mp 843 844 857
* 147 6
= 859 1
+ 58 6
* 147 5
+ 862 147
= 863 1
+ 60 6
+ 69 5
+ 866 147
= 867 1
+ 60 5
s 869
+ 866 17
s 871
= 872 1
+ 609 1
s 874
+ 611 5
s 876
= 877 1
+ 609 292
+ 611 6
= 880 299
refl 879
law 882
subst 881 609 564 621 883
= 1 880
addS 609 1
law 886
subst 885 879 875 887 883
subst 878 879 837 884 888
= 872 292
+ 866 1
+ 626 5
= 891 892
+ 598 5
+ 894 1
+ 751 5
= 895 896
all 897
spec 29 59 247
spec 898 1 899
spec 893 5 900
refl 870
law 902
subst 890 869 874 901 903
subst 873 875 837 889 904
addS 60 5
law 906
subst 868 870 837 905 907
= 863 304
refl 861
law 910
subst 909 58 60 247 911
subst 864 865 837 908 912
mulS 6 1
law 914
subst 860 861 837 913 915
intro 916
gen 917
mp 840 858 918
gen 919
mp 63 835 920
intro 921
* 51 292
= 923 292
imp 56 924
all 925
* 51 0
= 927 0
ind 56
mul0 51
law 930
mp 928 929 931
* 51 6
= 933 1
+ 55 51
+ 132 51
= 936 1
+ 55 0
s 938
+ 132 0
s 940
= 941 1
s 55
= 133 292
refl 943
law 945
subst 944 55 1 247 946
= 941 292
add0 55
law 949
refl 939
law 951
subst 948 938 55 950 952
subst 942 943 292 947 953
addS 55 0
law 955
subst 937 939 292 954 956
mulS 51 1
law 958
subst 934 935 292 957 959
intro 960
gen 961
mp 926 932 962
mp 57 922 963
intro 964
* 5 51
= 966 1
+ 570 1
+ 577 5
= 969 1
spec 3 1 247
= 969 13
refl 968
law 973
subst 972 570 0 582 974
subst 970 2 1 971 975
mulS 1 0
law 977
subst 967 968 1 976 978
gen 979
mp 54 965 980
intro 981
* 0 292
= 983 0
imp 49 984
all 985
* 0 0
= 987 0
ind 49
mul0 0
law 990
mp 988 989 991
* 0 6
= 993 1
+ 48 0
+ 806 0
= 996 1
add0 48
law 998
subst 997 48 0 247 999
mulS 0 1
law 1001
subst 994 995 0 1000 1002
intro 1003
gen 1004
mp 986 992 1005
mp 50 982 1006
intro 1007
= 95 25
= 94 17
imp 1009 1010
= 426 8
= 159 5
imp 1012 1013
all 1014
spec 40 17 247
spec 1015 5 1016
spec 1011 1 1017
= 489 1
+ 5 94
= 1020 1
spec 14 5 390
subst 1021 13 8 1022 247
= 95 776
spec 15 17 247
spec 1024 1 1025
subst 1019 42 8 1023 1026
mp 36 1018 1027
intro 1028
gen 1029
gen 1030
gen 1031
mp 47 1008 1032
intro 1033
+ 17 292
= 1035 296
imp 1036 37
imp 38 1037
all 1038
= 297 300
= 5 1
imp 1040 1041
ind 38
= 17 1
= 316 1
subst 1045 300 1 397 247
subst 1044 297 1 1046 322
intro 1047
mp 1042 1043 1048
s 25
= 1050 9
inj 25 8
law 1052
s 489
= 1054 1
+ 94 6
= 1056 1
subst 1057 296 9 787 247
= 1 1056
addS 17 1
law 1060
refl 1035
law 1062
subst 1059 1035 1050 1061 1063
subst 1055 1035 9 1058 1064
mp 1051 1053 1065
mp 36 247 1066
intro 1067
intro 1068
gen 1069
mp 1039 1049 1070
gen 1071
gen 1072
mp 41 1034 1073
intro 1074
+ 94 18
= 1076 1
+ 657 5
= 1078 1
+ 506 1
+ 17 94
+ 1081 1
+ 17 95
= 1082 1083
spec 492 17 493
spec 1084 1 1085
= 1078 13
spec 1024 5 1025
refl 19
law 1089
subst 1087 18 506 1088 1090
subst 1079 1080 31 1086 1091
= 1 1078
+ 657 1
+ 94 25
= 1094 1095
= 463 437
all 1097
spec 23 17 247
spec 1098 5 1099
spec 1096 1 1100
subst 1093 19 20 1101 1090
subst 1077 19 31 1092 1102
gen 1103
gen 1104
gen 1105
mp 35 1075 1106
intro 1107
+ 17 13
+ 489 17
= 1 1110
spec 1098 1 1099
spec 491 5 1112
refl 26
law 1114
subst 1111 26 1109 1113 1115
= 1076 95
refl 20
law 1118
subst 1117 8 13 336 1119
subst 1077 1109 26 1116 1120
subst 1079 20 26 1121 1101
gen 1122
gen 1123
gen 1124
mp 30 1108 1125
intro 1126
+ 18 292
+ 17 296
= 1128 1129
imp 21 1130
all 1131
+ 8 0
+ 5 300
= 1133 1134
ind 21
+ 18 0
= 1137 1
= 18 25
= 1 297
refl 300
law 1141
subst 1140 300 1 397 1142
refl 8
law 1144
subst 1139 1 300 1143 1145
add0 8
law 1147
subst 1138 8 1134 1146 1148
mp 1135 1136 1149
+ 657 6
= 1151 1
s 19
s 1078
= 1154 1
s 20
s 1076
= 1157 1
+ 17 9
+ 94 736
= 1160 95
= 1 312
subst 1162 296 9 787 409
refl 1159
law 1164
subst 1161 9 296 1163 1165
= 1 1160
addS 17 8
law 1168
subst 1167 1159 1156 1169 1165
subst 1158 1159 1129 1166 1170
= 1154 292
refl 1153
law 1173
subst 1172 19 20 247 1174
subst 1155 1156 1129 1171 1175
addS 18 1
law 1177
subst 1152 1153 1129 1176 1178
intro 1179
gen 1180
mp 1132 1150 1181
gen 1182
gen 1183
mp 24 1127 1184
intro 1185
+ 292 5
= 296 1187
imp 14 1188
all 1189
= 300 2
ind 14
= 297 1
+ 0 5
= 1 1194
refl 2
law 1196
subst 1195 2 1 971 1197
subst 1193 1 2 1198 397
mp 1191 1192 1199
= 736 1
s 13
+ 6 17
= 1 1203
spec 11 1 247
spec 10 5 1205
refl 1187
law 1207
subst 1204 1187 1202 1206 1208
= 736 292
refl 9
law 1211
subst 1210 8 13 247 1212
subst 1201 1202 1187 1209 1213
subst 313 9 1187 1214 787
intro 1215
gen 1216
mp 1190 1200 1217
gen 1218
mp 16 1186 1219
intro 1220
+ 6 292
s 296
= 1222 1223
imp 10 1224
all 1225
+ 292 0
= 1227 394
ind 10
+ 6 0
= 1230 1
= 6 292
refl 292
law 1233
subst 1232 1 300 1143 1234
add0 292
law 1236
subst 1231 292 394 1235 1237
mp 1228 1229 1238
+ 147 6
= 1240 1
s 7
s 314
= 1243 1
s 9
s 736
= 1246 292
refl 1245
law 1248
subst 1247 9 296 1163 1249
= 1243 292
refl 1242
law 1252
subst 1251 7 9 247 1253
subst 1244 1245 1223 1250 1254
addS 6 1
law 1256
subst 1241 1242 1223 1255 1257
intro 1258
gen 1259
mp 1226 1239 1260
gen 1261
mp 12 1221 1262
intro 1263
+ 0 292
= 1265 292
imp 3 1266
all 1267
+ 0 0
= 1269 0
ind 3
add0 0
law 1272
mp 1270 1271 1273
+ 0 6
= 1275 1
s 2
s 1194
= 1278 292
refl 1277
law 1280
subst 1279 2 1 247 1281
addS 0 1
law 1283
subst 1276 1277 292 1282 1284
intro 1285
gen 1286
mp 1268 1274 1287
mp 4 1264 1288"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → (((((0 = 0) → (0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = 0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n1 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (0 = 0)) ∧ (((0 = 0) → (0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → (∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) ∧ ((∃ n2 : Nat, ((n1 + n2) = 0)) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = (n1 * n0))))))))))) :=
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
