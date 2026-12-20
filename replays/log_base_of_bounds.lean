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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
v n3
* 0 11
= 10 12
imp 13 5
all 14
imp 15 5
z
s 17
s 18
+ 19 1
= 20 11
imp 21 5
all 22
imp 23 5
imp 16 24
imp 8 25
all 26
all 27
all 28"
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
* 113 17
+ 119 1
* 98 5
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
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
= 7 17
imp 173 80
all 174
imp 175 80
imp 156 176
all 177
all 178
= 99 51
imp 180 80
all 181
imp 182 80
imp 183 80
= 114 5
imp 185 80
all 186
imp 187 80
imp 188 80
= 7 113
imp 190 80
all 191
imp 192 80
imp 189 193
hyp
spec 178 17 195
spec 194 51 196
= 133 17
imp 198 80
all 199
imp 200 80
spec 145 5 195
* 5 98
+ 203 1
= 204 17
imp 205 80
all 206
imp 207 80
= 133 203
imp 209 80
all 210
imp 211 80
s 98
+ 213 1
* 17 113
= 214 215
imp 216 80
all 217
imp 218 80
+ 215 1
= 220 5
imp 221 80
all 222
imp 223 80
= 214 5
imp 225 80
all 226
imp 227 80
imp 224 228
imp 219 229
s 113
+ 231 1
= 232 17
imp 233 80
all 234
imp 235 80
= 232 5
imp 237 80
all 238
imp 239 80
imp 94 240
imp 236 241
all 242
* 1 17
spec 111 6 195
spec 243 244 245
spec 230 5 246
mp 212 247 195
= 204 5
imp 249 80
all 250
imp 251 80
= 220 17
imp 253 80
all 254
imp 255 80
imp 94 224
imp 256 257
v n5
* 98 259
+ 260 1
= 261 17
imp 262 80
all 263
imp 264 80
= 261 5
imp 266 80
all 267
imp 268 80
imp 94 269
imp 265 270
all 271
spec 111 244 195
spec 272 1 273
spec 258 5 274
= 204 203
imp 276 80
all 277
imp 278 80
= 220 215
imp 280 80
all 281
imp 282 80
imp 224 224
imp 283 284
spec 272 244 273
spec 285 1 286
= 244 244
= 203 1
imp 289 224
spec 96 244 195
spec 290 244 291
refl 244
law 293
mp 288 292 294
mp 279 287 295
* 5 51
+ 297 1
= 298 5
imp 299 80
all 300
imp 301 80
= 204 297
imp 303 80
all 304
imp 305 80
* 17 51
= 220 307
imp 308 80
all 309
imp 310 80
+ 307 1
= 312 5
imp 313 80
all 314
imp 315 80
imp 316 224
imp 311 317
spec 272 52 273
spec 318 1 319
= 25 17
imp 321 80
all 322
imp 323 80
= 220 66
imp 325 80
all 326
imp 327 80
imp 188 328
imp 324 329
= 99 98
imp 331 80
all 332
imp 333 80
* 98 17
+ 335 1
= 336 121
imp 337 80
all 338
imp 339 80
imp 94 340
imp 334 341
all 342
spec 130 1 195
spec 129 1 344
spec 343 17 345
spec 330 51 346
spec 83 1 195
mp 83 347 348
mp 183 349 195
mp 306 320 350
= 297 1
imp 352 316
spec 96 52 195
spec 353 1 354
spec 53 1 195
mp 53 355 356
mp 302 351 357
mp 252 296 358
mp 252 275 359
mp 160 360 195
mp 208 248 361
mp 201 202 362
intro 363
mp 184 197 364
intro 365
intro 366
gen 367
gen 368
gen 369
intro 370
= 1 5
imp 372 80
spec 171 1 195
spec 170 5 374
imp 107 80
= 8 98
imp 377 80
all 378
imp 379 80
imp 376 380
spec 162 5 195
spec 381 1 382
mp 156 383 195
mp 160 375 384
= 17 1
imp 386 107
spec 96 5 195
spec 387 1 388
refl 1
law 390
subst 372 1 5 195 391
mp 90 389 392
mp 94 195 393
intro 394
mp 373 385 395
intro 396
gen 397
gen 398
mp 179 371 399
intro 400
= 214 17
imp 402 80
all 403
imp 404 80
spec 154 1 195
mp 148 406 195
= 232 98
imp 408 80
all 409
imp 410 80
spec 409 1 195
+ 231 5
= 413 1
+ 98 5
= 1 98
+ 113 17
= 1 417
refl 415
law 419
subst 418 415 17 195 420
refl 17
law 422
subst 416 17 415 421 423
= 413 114
= 1 17
refl 5
law 427
subst 426 5 149 195 428
+ 1 98
+ 51 430
+ 98 149
+ 113 6
= 1 433
= 433 1
+ 51 1
+ 98 436
+ 51 5
+ 113 438
= 439 1
+ 51 99
+ 113 5
+ 51 442
= 443 436
+ 1 113
= 114 445
spec 15 98 195
spec 446 1 447
refl 441
law 449
subst 444 99 430 448 450
+ 113 436
+ 51 114
= 452 453
+ 259 8
+ 259 1
+ 5 456
= 455 457
all 458
spec 34 98 195
spec 459 51 460
spec 454 1 461
subst 440 441 431 451 462
= 433 114
= 6 1
+ 1 51
spec 15 1 195
spec 14 51 467
+ 5 51
= 1 469
= 469 1
+ 1 0
s 472
+ 5 0
s 474
= 475 149
add0 1
law 477
refl 473
law 479
subst 476 472 1 478 480
addS 1 0
law 482
subst 471 473 149 481 483
refl 466
law 485
subst 470 466 149 484 486
subst 465 466 436 468 487
refl 432
law 489
subst 464 149 436 488 490
subst 435 437 431 463 491
subst 434 432 431 492 490
+ 51 98
+ 494 1
+ 51 113
+ 496 5
= 497 1
+ 496 1
= 499 453
+ 438 1
+ 51 8
= 501 502
all 503
spec 23 51 195
spec 504 98 505
spec 500 1 506
subst 498 441 431 451 507
= 413 13
= 231 1
+ 98 51
spec 446 51 447
+ 113 51
= 1 513
= 513 1
+ 98 0
s 516
+ 113 0
s 518
= 519 149
add0 98
law 521
refl 517
law 523
subst 520 516 98 522 524
addS 98 0
law 526
subst 515 517 213 525 527
refl 511
law 529
subst 514 511 213 528 530
subst 510 511 494 512 531
refl 214
law 533
subst 509 213 494 532 534
subst 414 495 431 508 535
subst 414 431 432 493 536
subst 425 149 5 429 537
subst 414 415 17 424 538
mp 402 412 539
intro 540
mp 411 195 541
intro 542
gen 543
mp 152 407 544
intro 545
dne 546
mp 405 195 547
intro 548
= 98 1
= 98 99
subst 372 1 0 195 391
= 1 516
+ 17 0
add0 17
law 555
refl 554
law 557
subst 553 554 17 556 558
subst 551 0 1 552 559
subst 550 25 5 195 560
mp 37 195 561
intro 562
dne 563
mp 405 195 564
intro 565
mp 148 549 566
intro 567
dne 568
mp 405 195 569
intro 570
gen 571
mp 93 195 572
intro 573
dne 574
intro 575
intro 576
gen 577
gen 578
mp 172 401 579
intro 580
imp 168 80
= 8 132
imp 583 80
all 584
imp 585 80
imp 582 586
all 587
imp 162 588
all 589
imp 88 80
= 8 0
imp 592 80
all 593
imp 594 80
imp 591 595
all 596
ind 162
spec 88 1 195
mp 88 195 599
intro 600
dne 601
intro 602
gen 603
mp 597 598 604
= 25 213
imp 606 80
all 607
imp 608 80
= 8 231
imp 610 80
all 611
imp 612 80
spec 139 1 195
spec 138 17 614
= 8 113
imp 616 80
all 617
imp 618 80
imp 189 619
spec 620 1 195
= 232 6
imp 622 80
all 623
imp 624 80
imp 188 625
spec 139 17 195
spec 626 1 627
mp 107 628 195
subst 240 149 5 429 629
mp 405 195 630
intro 631
mp 376 621 632
mp 380 615 633
subst 613 149 5 429 634
mp 609 195 635
intro 636
gen 637
mp 152 407 638
intro 639
dne 640
mp 586 195 641
intro 642
= 8 213
imp 644 80
all 645
imp 646 80
spec 88 6 195
subst 647 0 1 552 648
mp 586 195 649
intro 650
mp 148 643 651
intro 652
dne 653
intro 654
gen 655
intro 656
gen 657
mp 590 605 658
mp 163 581 659
intro 660
= 149 0
imp 662 80
= 6 149
imp 664 80
all 665
imp 666 80
imp 663 667
imp 154 668
all 669
= 0 0
imp 671 80
= 0 149
imp 673 80
all 674
imp 675 80
imp 672 676
ind 154
refl 0
law 679
mp 671 195 680
intro 681
dne 682
intro 683
mp 677 678 684
= 149 149
spec 665 1 195
refl 149
law 688
mp 686 687 689
intro 690
intro 691
intro 692
gen 693
mp 670 685 694
mp 155 661 695
intro 696
nz 1
law 698
+ 5 149
= 700 474
+ 1 6
= 702 472
= 6 0
imp 703 704
+ 1 132
= 706 13
= 132 5
imp 707 708
all 709
spec 46 149 195
spec 710 0 711
spec 705 5 712
+ 17 6
= 714 1
+ 132 5
= 716 1
= 1 554
add0 5
law 719
refl 474
law 721
subst 718 474 5 720 722
subst 717 5 474 723 195
+ 51 13
= 1 716
+ 51 17
+ 727 5
= 728 1
+ 51 18
= 730 436
= 25 42
spec 15 5 195
spec 732 1 733
refl 502
law 735
subst 731 8 13 734 736
+ 727 1
+ 51 25
= 738 739
spec 504 5 505
spec 740 1 741
subst 729 502 725 737 742
= 716 13
= 132 1
spec 732 51 733
+ 17 51
= 1 747
= 747 1
s 554
= 750 149
refl 475
law 752
subst 751 474 5 720 753
addS 5 0
law 755
subst 749 475 6 754 756
refl 469
law 758
subst 748 469 6 757 759
subst 745 469 438 746 760
refl 7
law 762
subst 744 6 438 761 763
subst 717 501 725 743 764
subst 726 7 725 765 763
+ 5 436
+ 17 438
= 768 1
+ 17 436
= 770 739
+ 98 8
+ 5 99
= 772 773
all 774
spec 34 5 195
spec 775 51 776
spec 771 1 777
subst 769 502 725 737 778
= 714 25
refl 700
law 781
subst 780 149 436 488 782
subst 715 767 725 779 783
subst 715 725 7 766 784
subst 715 7 474 724 785
mp 701 713 786
mp 662 699 787
mp 80 195 788
intro 789
gen 790
mp 143 195 791
intro 792
dne 793
intro 794
gen 795
mp 146 697 796
intro 797
= 214 132
imp 799 80
all 800
imp 801 80
spec 800 1 195
+ 213 5
= 804 149
= 1 415
refl 25
law 807
subst 806 25 5 195 808
subst 426 5 25 809 428
= 804 1
+ 51 42
s 25
s 415
= 1 814
= 814 1
+ 42 51
+ 5 98
+ 818 51
= 819 1
+ 1 727
= 767 502
spec 34 1 195
spec 33 51 823
spec 822 17 824
+ 1 747
+ 5 511
= 827 8
= 99 430
spec 15 17 195
spec 829 51 830
refl 826
law 832
subst 828 747 727 831 833
+ 818 1
= 835 773
spec 23 1 195
spec 22 17 837
spec 836 51 838
subst 820 826 821 834 839
subst 820 821 812 825 840
s 42
= 1 819
+ 42 0
s 844
+ 818 0
s 846
= 847 149
add0 42
law 849
refl 845
law 851
subst 848 844 42 850 852
addS 42 0
law 854
subst 820 845 842 853 855
refl 817
law 857
subst 843 817 842 856 858
= 814 149
spec 829 1 830
refl 813
law 862
subst 860 25 42 861 863
subst 816 842 817 859 864
subst 816 817 812 841 865
subst 815 813 812 866 863
+ 494 5
= 868 1
+ 51 415
= 870 436
refl 739
law 872
subst 871 25 42 861 873
= 495 441
spec 504 17 505
spec 875 1 876
subst 869 739 812 874 877
= 804 13
= 213 1
= 1 511
= 511 1
= 517 149
refl 750
law 884
subst 883 554 17 556 885
addS 17 0
law 887
subst 882 750 132 886 888
refl 747
law 890
subst 881 747 132 889 891
subst 880 747 727 831 892
refl 133
law 894
subst 879 132 727 893 895
subst 811 738 812 878 896
subst 811 812 813 867 897
subst 805 25 5 810 898
mp 134 803 899
intro 900
mp 802 195 901
intro 902
gen 903
mp 93 195 904
intro 905
dne 906
intro 907
gen 908
gen 909
mp 140 798 910
intro 911
* 259 98
+ 913 1
= 914 119
imp 915 80
all 916
imp 917 80
v n6
* 919 113
+ 920 1
= 921 913
imp 922 80
all 923
imp 924 80
* 113 1
+ 203 926
+ 913 927
= 928 119
spec 923 927 195
+ 215 61
+ 920 931
* 1 98
= 932 933
+ 259 5
= 1 259
+ 919 17
= 1 937
refl 935
law 939
subst 938 935 113 195 940
refl 113
law 942
subst 936 113 935 941 943
* 937 5
+ 215 945
+ 920 946
* 937 1
= 947 948
= 1 442
refl 99
law 951
subst 950 99 17 195 952
subst 416 17 99 953 423
= 947 1
* 1 259
+ 203 260
+ 956 957
+ 61 958
* 935 99
* 937 442
= 1 961
= 961 1
+ 5 259
* 964 430
+ 17 919
+ 5 113
* 966 967
= 968 1
+ 61 203
+ 956 260
+ 970 971
* 5 17
+ 973 215
* 5 919
* 113 919
+ 975 976
+ 974 977
= 978 1
+ 203 971
+ 61 980
+ 215 977
+ 973 982
+ 973 1
= 983 984
+ 975 1
+ 215 986
+ 975 220
= 987 988
+ 260 8
+ 5 261
= 990 991
all 992
spec 34 203 195
spec 993 956 994
spec 989 260 995
refl 981
law 997
subst 985 980 958 996 998
+ 974 1
+ 973 220
= 1000 1001
* 17 98
+ 1003 5
+ 1004 1
+ 1003 8
= 1005 1006
all 1007
spec 23 61 195
spec 1008 203 1009
spec 1002 971 1010
subst 979 981 959 999 1011
* 5 430
* 259 430
+ 1013 1014
* 17 967
* 919 967
+ 1016 1017
= 1018 1
+ 970 1014
+ 974 1017
= 1021 1000
= 1017 1
* 259 1
+ 1024 913
* 919 5
+ 1026 920
= 1027 1
+ 956 913
+ 975 920
= 1030 986
* 919 1
* 1 919
= 1032 1033
spec 63 259 195
spec 1034 98 1035
refl 1029
law 1037
subst 1031 913 260 1036 1038
+ 1 920
= 1027 1040
spec 1034 1 1035
refl 1025
law 1043
subst 1041 1024 956 1042 1044
subst 1028 1029 971 1039 1045
* 919 8
+ 1026 1032
= 1047 1048
v n7
* 1050 8
* 1050 5
* 1050 1
+ 1052 1053
= 1051 1054
all 1055
spec 71 259 195
spec 1056 1 1057
spec 1049 98 1058
subst 1023 1025 971 1046 1059
refl 1020
law 1061
subst 1022 1014 971 1060 1062
+ 1 1017
= 1018 1064
= 1016 1
+ 56 203
+ 66 215
+ 1 215
= 1068 1069
= 67 244
spec 63 5 195
spec 1071 1 1072
refl 1067
law 1074
subst 1070 56 61 1073 1075
* 98 8
* 98 1
+ 121 1078
= 1077 1079
all 1080
spec 71 5 195
spec 1081 1 1082
spec 69 98 1083
subst 1066 1067 970 1076 1084
refl 1015
law 1086
subst 1065 1013 970 1085 1087
subst 1019 1020 972 1063 1088
* 966 1
+ 67 1032
= 1090 1091
* 415 1
+ 1078 56
= 1093 1094
all 1095
spec 77 5 195
spec 1096 259 1097
spec 1092 430 1098
subst 969 1015 972 1089 1099
subst 969 972 959 1012 1100
* 964 99
* 966 442
= 1103 1090
refl 1102
law 1105
subst 1104 99 430 448 1106
* 1 442
= 961 1108
+ 919 1
+ 1 919
= 1110 1111
spec 15 259 195
spec 1112 5 1113
refl 960
law 1115
subst 1109 935 964 1114 1116
subst 963 1102 965 1107 1117
subst 963 965 959 1101 1118
subst 962 960 959 1119 1116
+ 956 203
+ 61 1121
+ 260 1122
+ 975 215
+ 973 1124
+ 976 1125
= 1126 1
+ 260 1121
+ 61 1128
+ 976 1124
+ 973 1130
= 1131 984
= 1130 1
+ 260 203
+ 956 1134
+ 976 215
+ 975 1136
= 1137 986
+ 976 1
+ 1 976
= 1139 1140
spec 15 260 195
spec 1141 203 1142
refl 1135
law 1144
subst 1138 1134 957 1143 1145
+ 976 986
+ 975 1139
= 1147 1148
* 259 1050
+ 1150 8
+ 1150 1
+ 5 1152
= 1151 1153
all 1154
spec 34 260 195
spec 1155 956 1156
spec 1149 203 1157
subst 1133 1135 958 1146 1158
refl 1129
law 1160
subst 1132 1128 958 1159 1161
+ 976 984
+ 973 1139
= 1163 1164
spec 1155 61 1156
spec 1165 1121 1166
subst 1127 1129 959 1162 1167
* 935 1
+ 203 1169
+ 260 1170
+ 976 946
= 1172 1139
= 946 1
+ 61 956
+ 203 1175
+ 973 975
+ 215 1177
= 1178 1
+ 203 956
+ 61 1180
+ 215 975
+ 973 1182
= 1183 984
= 220 1069
spec 15 203 195
spec 1185 956 1186
refl 1181
law 1188
subst 1184 1180 1121 1187 1189
+ 215 984
= 1191 1001
spec 993 61 994
spec 1192 956 1193
subst 1179 1181 1122 1190 1194
= 946 220
= 945 1
* 964 1
* 966 5
= 1199 1
+ 56 1024
+ 66 1026
= 1202 1
+ 61 1024
+ 973 1026
= 1205 984
refl 1204
law 1207
subst 1206 1024 956 1042 1208
+ 1 1026
= 1202 1210
refl 1201
law 1212
subst 1211 56 61 1073 1213
subst 1203 1204 1175 1209 1214
spec 1092 1 1098
subst 1200 1201 1175 1215 1216
= 945 61
refl 1169
law 1219
subst 1218 935 964 1114 1220
subst 1197 1198 1175 1217 1221
refl 1170
law 1223
subst 1196 1169 1175 1222 1224
subst 1174 1176 1122 1195 1225
refl 1171
law 1227
subst 1173 1170 1122 1226 1228
+ 1 946
= 947 1230
+ 913 1170
refl 1232
law 1233
subst 1231 913 260 1036 1234
subst 955 1171 1123 1229 1235
subst 955 1123 959 1168 1236
subst 955 959 960 1120 1237
subst 949 99 17 954 1238
subst 934 935 113 944 1239
mp 929 930 1240
intro 1241
mp 925 195 1242
intro 1243
gen 1244
mp 102 195 1245
intro 1246
dne 1247
mp 918 195 1248
intro 1249
gen 1250
mp 117 195 1251
intro 1252
dne 1253
intro 1254
intro 1255
gen 1256
gen 1257
gen 1258
gen 1259
mp 131 912 1260
intro 1261
= 114 17
imp 1263 80
all 1264
imp 1265 80
= 456 98
imp 1267 80
all 1268
imp 1269 80
+ 113 8
= 1271 17
spec 1268 8 195
+ 259 18
= 1274 1
= 1274 13
= 1 113
+ 259 17
= 1 1278
refl 442
law 1280
subst 1279 442 98 195 1281
refl 98
law 1283
subst 1277 98 442 1282 1284
+ 1 967
+ 442 1
+ 1278 5
= 1 1288
= 1288 1
+ 967 1
+ 17 259
+ 1292 5
= 1293 1
+ 5 445
spec 775 1 776
spec 32 113 1296
+ 5 114
+ 17 935
= 1299 25
+ 1 259
= 456 1301
spec 15 113 195
spec 1302 1 1303
refl 1298
law 1305
subst 1300 114 445 1304 1306
+ 1292 1
+ 17 456
= 1308 1309
+ 415 1
= 1311 772
all 1312
spec 23 5 195
spec 1313 113 1314
spec 1310 1 1315
subst 1294 1298 1295 1307 1316
subst 1294 1295 1286 1297 1317
= 1288 13
spec 1302 5 1303
refl 1287
law 1321
subst 1319 442 967 1320 1322
subst 1290 1291 1286 1318 1323
subst 1289 1287 1286 1324 1322
+ 113 13
+ 5 17
+ 259 1327
= 1328 1
+ 1 442
+ 5 1278
= 1331 8
refl 1330
law 1333
subst 1332 442 967 1320 1334
+ 919 8
+ 5 1110
= 1336 1337
all 1338
spec 34 113 195
spec 1339 1 1340
spec 458 5 1341
subst 1329 1330 1286 1335 1342
= 1274 456
refl 1271
law 1345
subst 1344 8 13 734 1346
subst 1275 1326 1286 1343 1347
subst 1275 1286 1287 1325 1348
subst 1276 442 98 1285 1349
subst 1275 99 17 954 1350
mp 1272 1273 1351
intro 1352
mp 1270 195 1353
intro 1354
gen 1355
mp 102 195 1356
intro 1357
dne 1358
mp 1266 195 1359
intro 1360
gen 1361
mp 102 195 1362
intro 1363
dne 1364
intro 1365
intro 1366
gen 1367
gen 1368
gen 1369
mp 112 1262 1370
intro 1371
= 474 1
spec 92 0 195
= 554 1
subst 1375 5 1 195 720
mp 1373 1374 1376
intro 1377
intro 1378
gen 1379
gen 1380
mp 97 1372 1381
intro 1382
spec 86 1 195
spec 3 1 195
mp 3 1384 1385
intro 1386
gen 1387
mp 89 1383 1388
intro 1389
= 472 1
spec 81 0 195
mp 1391 1392 478
intro 1393
gen 1394
mp 84 1390 1395
intro 1396
+ 98 17
* 1398 5
= 1399 1
* 1 18
* 5 1398
= 1402 1
+ 244 61
+ 203 973
= 1405 1
+ 67 61
+ 121 973
+ 121 1
= 1408 1409
spec 63 1 195
spec 62 5 1411
refl 1407
law 1413
subst 1410 61 56 1412 1414
+ 1 973
= 1405 1416
spec 62 17 1411
refl 1404
law 1419
subst 1417 244 67 1418 1420
subst 1406 1407 74 1415 1421
* 5 99
+ 203 56
= 1423 1424
spec 71 1 195
spec 70 17 1426
spec 1425 5 1427
subst 1403 1404 74 1422 1428
* 1398 1
* 1 1398
= 1430 1431
spec 63 18 195
spec 1432 1 1433
subst 1400 1401 74 1429 1434
gen 1435
gen 1436
gen 1437
mp 78 1397 1438
intro 1439
* 17 700
* 17 149
+ 66 1442
= 1441 1443
imp 69 1444
all 1445
* 5 472
* 5 0
+ 56 1448
= 1447 1449
ind 69
* 17 474
= 1452 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1456 1457
* 17 0
= 1 1459
mul0 5
law 1461
refl 1448
law 1463
subst 1460 1448 0 1462 1464
refl 1455
law 1466
subst 1458 0 1448 1465 1467
= 1 1456
add0 56
law 1470
subst 1469 1455 56 1471 1467
subst 1454 1455 1449 1468 1472
= 1452 67
refl 1447
law 1475
subst 1474 472 1 478 1476
subst 1453 56 1449 1473 1477
mp 1450 1451 1478
* 98 714
= 1480 1
* 17 9
s 18
* 98 1483
= 1484 1
+ 65 17
* 98 18
+ 1487 98
= 1488 1
+ 68 17
+ 335 121
+ 1491 98
= 1492 1
+ 67 17
+ 66 1494
+ 121 98
+ 335 1496
= 1497 336
* 98 6
= 1 1499
mulS 17 1
law 1501
refl 1442
law 1503
subst 1500 1442 1494 1502 1504
refl 1495
law 1506
subst 1498 1494 1442 1505 1507
+ 1491 1
+ 335 1409
= 1509 1510
* 113 98
+ 1512 5
+ 1513 1
+ 1512 8
= 1514 1515
all 1516
spec 23 66 195
spec 1517 67 1518
spec 1511 17 1519
subst 1493 1495 1443 1508 1520
= 1488 430
refl 1486
law 1523
subst 1522 65 68 195 1524
subst 1489 1490 1443 1521 1525
mulS 17 8
law 1527
subst 1485 1486 1443 1526 1528
= 1480 1078
addS 5 1
law 1531
refl 1441
law 1533
subst 1530 700 9 1532 1534
subst 1481 1482 1443 1529 1535
intro 1536
gen 1537
mp 1446 1479 1538
gen 1539
gen 1540
mp 72 1440 1541
intro 1542
* 5 149
* 149 5
= 1544 1545
imp 62 1546
all 1547
* 1 0
= 1549 48
ind 62
= 1448 1
* 0 5
= 1 1553
spec 49 1 195
refl 48
law 1556
subst 1554 48 0 1555 1557
mul0 1
law 1559
subst 1552 0 48 1558 1560
mp 1550 1551 1561
* 17 6
= 1563 1
+ 56 5
+ 66 17
= 1566 1
+ 61 5
* 6 17
= 1 1569
spec 59 1 195
spec 58 5 1571
refl 1545
law 1573
subst 1570 1545 1568 1572 1574
= 1566 42
refl 1565
law 1577
subst 1576 56 61 195 1578
subst 1567 1568 1545 1575 1579
mulS 5 1
law 1581
subst 1564 1565 1545 1580 1582
intro 1583
gen 1584
mp 1548 1562 1585
gen 1586
mp 64 1543 1587
intro 1588
* 6 149
+ 1544 149
= 1590 1591
imp 58 1592
all 1593
* 149 0
+ 1549 0
= 1595 1596
ind 58
* 6 0
= 1599 1
= 0 1
+ 1448 0
= 1 1602
add0 1549
law 1604
refl 1596
law 1606
subst 1603 1596 1549 1605 1607
= 1 1448
refl 1549
law 1610
subst 1609 1549 0 1560 1611
subst 1601 1549 1596 1608 1612
mul0 149
law 1614
subst 1600 0 1596 1613 1615
mp 1597 1598 1616
* 132 6
= 1618 1
+ 55 6
* 132 5
+ 1621 132
= 1622 1
+ 57 6
+ 66 5
+ 1625 132
= 1626 1
+ 57 5
s 1628
+ 1625 17
s 1630
= 1631 1
+ 1565 1
s 1633
+ 1566 5
s 1635
= 1636 1
+ 1565 149
+ 1566 6
= 1639 702
= 1 1563
refl 1544
law 1642
subst 1641 1544 1565 1582 1643
refl 1638
law 1645
subst 1640 1565 1544 1644 1646
= 1 1639
addS 1565 1
law 1649
subst 1648 1638 1634 1650 1646
subst 1637 1638 1591 1647 1651
= 1631 149
+ 1625 1
+ 1457 5
= 1654 1655
+ 335 5
+ 1657 1
+ 336 5
= 1658 1659
all 1660
spec 29 56 195
spec 1661 1 1662
spec 1656 5 1663
refl 1629
law 1665
subst 1653 1628 1633 1664 1666
subst 1632 1634 1591 1652 1667
addS 57 5
law 1669
subst 1627 1629 1591 1668 1670
= 1622 706
refl 1620
law 1673
subst 1672 55 57 195 1674
subst 1623 1624 1591 1671 1675
mulS 6 1
law 1677
subst 1619 1620 1591 1676 1678
intro 1679
gen 1680
mp 1594 1617 1681
gen 1682
mp 60 1589 1683
intro 1684
+ 1549 1
+ 1448 5
= 1687 1
= 1687 13
refl 1686
law 1690
subst 1689 1549 0 1560 1691
subst 1688 2 1 1385 1692
mulS 1 0
law 1694
subst 352 1686 1 1693 1695
gen 1696
mp 54 1685 1697
intro 1698
* 0 149
= 1700 0
imp 49 1701
all 1702
* 0 0
= 1704 0
ind 49
mul0 0
law 1707
mp 1705 1706 1708
* 0 6
= 1710 1
+ 48 0
+ 1553 0
= 1713 1
add0 48
law 1715
subst 1714 48 0 195 1716
mulS 0 1
law 1718
subst 1711 1712 0 1717 1719
intro 1720
gen 1721
mp 1703 1709 1722
mp 50 1699 1723
intro 1724
= 99 25
= 98 17
imp 1726 1727
= 114 8
= 113 5
imp 1729 1730
all 1731
spec 40 17 195
spec 1732 5 1733
spec 1728 1 1734
= 415 1
= 818 1
spec 14 5 467
subst 1737 13 8 1738 195
subst 1736 42 8 1739 861
mp 36 1735 1740
intro 1741
gen 1742
gen 1743
gen 1744
mp 47 1725 1745
intro 1746
+ 17 149
= 1748 700
imp 1749 37
imp 38 1750
all 1751
= 474 472
imp 1753 90
ind 38
subst 1375 472 1 478 195
subst 386 474 1 1756 723
intro 1757
mp 1754 1755 1758
= 813 9
inj 25 8
law 1761
+ 98 6
= 1763 1
subst 1764 700 9 1532 195
= 1 1763
addS 17 1
law 1767
refl 1748
law 1769
subst 1766 1748 813 1768 1770
subst 816 1748 9 1765 1771
mp 1760 1762 1772
mp 36 195 1773
intro 1774
intro 1775
gen 1776
mp 1752 1759 1777
gen 1778
gen 1779
mp 41 1747 1780
intro 1781
+ 98 18
= 1783 1
+ 1398 5
= 1785 1
+ 1327 1
+ 17 98
+ 1788 1
+ 17 99
= 1789 1790
spec 1313 17 1314
spec 1791 1 1792
= 1785 13
spec 829 5 830
refl 19
law 1796
subst 1794 18 1327 1795 1797
subst 1786 1787 31 1793 1798
= 1 1785
+ 1398 1
+ 98 25
= 1801 1802
= 1287 1271
all 1804
spec 23 17 195
spec 1805 5 1806
spec 1803 1 1807
subst 1800 19 20 1808 1797
subst 1784 19 31 1799 1809
gen 1810
gen 1811
gen 1812
mp 35 1782 1813
intro 1814
+ 17 13
+ 415 17
= 1 1817
spec 1805 1 1806
spec 1312 5 1819
refl 26
law 1821
subst 1818 26 1816 1820 1822
= 1783 99
refl 20
law 1825
subst 1824 8 13 734 1826
subst 1784 1816 26 1823 1827
subst 1786 20 26 1828 1808
gen 1829
gen 1830
gen 1831
mp 30 1815 1832
intro 1833
+ 18 149
+ 17 700
= 1835 1836
imp 21 1837
all 1838
+ 8 0
+ 5 472
= 1840 1841
ind 21
+ 18 0
= 1844 1
= 18 25
= 1 474
refl 472
law 1848
subst 1847 472 1 478 1849
refl 8
law 1851
subst 1846 1 472 1850 1852
add0 8
law 1854
subst 1845 8 1841 1853 1855
mp 1842 1843 1856
+ 1398 6
= 1858 1
s 19
s 1785
= 1861 1
s 20
s 1783
= 1864 1
+ 17 9
+ 98 1483
= 1867 99
= 1 714
subst 1869 700 9 1532 782
refl 1866
law 1871
subst 1868 9 700 1870 1872
= 1 1867
addS 17 8
law 1875
subst 1874 1866 1863 1876 1872
subst 1865 1866 1836 1873 1877
= 1861 149
refl 1860
law 1880
subst 1879 19 20 195 1881
subst 1862 1863 1836 1878 1882
addS 18 1
law 1884
subst 1859 1860 1836 1883 1885
intro 1886
gen 1887
mp 1839 1857 1888
gen 1889
gen 1890
mp 24 1834 1891
intro 1892
+ 149 5
= 700 1894
imp 14 1895
all 1896
= 472 2
ind 14
+ 0 5
= 1 1900
refl 2
law 1902
subst 1901 2 1 1385 1903
subst 1373 1 2 1904 478
mp 1898 1899 1905
= 1483 1
s 13
+ 6 17
= 1 1909
spec 11 1 195
spec 10 5 1911
refl 1894
law 1913
subst 1910 1894 1908 1912 1914
= 1483 149
refl 9
law 1917
subst 1916 8 13 195 1918
subst 1907 1908 1894 1915 1919
subst 715 9 1894 1920 1532
intro 1921
gen 1922
mp 1897 1906 1923
gen 1924
mp 16 1893 1925
intro 1926
+ 6 149
s 700
= 1928 1929
imp 10 1930
all 1931
+ 149 0
= 1933 473
ind 10
+ 6 0
= 1936 1
subst 664 1 472 1850 689
add0 149
law 1939
subst 1937 149 473 1938 1940
mp 1934 1935 1941
+ 132 6
= 1943 1
s 7
s 716
= 1946 1
s 9
s 1483
= 1949 149
refl 1948
law 1951
subst 1950 9 700 1870 1952
= 1946 149
refl 1945
law 1955
subst 1954 7 9 195 1956
subst 1947 1948 1929 1953 1957
addS 6 1
law 1959
subst 1944 1945 1929 1958 1960
intro 1961
gen 1962
mp 1932 1942 1963
gen 1964
mp 12 1927 1965
intro 1966
+ 0 149
= 1968 149
imp 3 1969
all 1970
+ 0 0
= 1972 0
ind 3
add0 0
law 1975
mp 1973 1974 1976
+ 0 6
= 1978 1
s 2
s 1900
= 1981 149
refl 1980
law 1983
subst 1982 2 1 195 1984
addS 0 1
law 1986
subst 1979 1980 149 1985 1987
intro 1988
gen 1989
mp 1971 1977 1990
mp 4 1967 1991"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n2 * n0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n2 * n0))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0))))))) :=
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
