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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
z
s 11
= 10 12
imp 13 6
all 14
imp 15 6
= 11 11
imp 16 17
= 2 11
imp 19 17
s 12
+ 21 2
= 22 4
imp 23 6
all 24
imp 25 6
+ 12 2
= 27 0
imp 28 6
all 29
imp 30 6
* 12 0
s 32
= 22 33
imp 34 6
all 35
imp 36 6
* 2 33
+ 38 12
= 4 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 4
+ 47 2
= 48 11
imp 49 6
all 50
imp 51 6
v n3
* 47 53
s 54
= 3 55
imp 56 6
all 57
imp 58 6
v n4
* 2 55
+ 61 0
= 60 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 59 67
imp 68 6
v n7
* 0 70
s 71
+ 72 2
s 47
* 74 53
s 75
= 73 76
imp 77 6
all 78
imp 79 6
* 2 76
+ 81 71
= 60 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
imp 69 89
imp 52 90
all 91
all 92
s 53
+ 94 2
= 95 33
imp 96 6
all 97
imp 98 6
+ 38 53
= 4 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 99 105
imp 106 6
imp 107 6
imp 93 108
imp 109 6
imp 110 6
imp 46 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
+ 0 2
= 120 4
imp 121 6
all 122
imp 123 6
* 0 53
= 48 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 131 6
imp 132 6
imp 119 133
imp 134 6
imp 135 6
all 136
imp 137 6
imp 31 138
imp 26 139
imp 140 6
imp 20 141
imp 142 6
imp 143 6
imp 18 144
imp 145 6
imp 9 146
all 147
all 148"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
s 0
* 46 1
= 47 1
all 48
= 2 5
bot
imp 50 51
all 52
imp 53 51
all 54
v n3
+ 56 1
= 57 17
imp 58 51
all 59
imp 60 51
= 25 5
imp 62 51
all 63
imp 64 51
= 57 5
imp 66 51
all 67
imp 68 51
imp 65 69
imp 61 70
all 71
all 72
all 73
= 7 5
imp 75 51
all 76
imp 77 51
imp 78 51
all 79
s 46
+ 81 1
* 46 5
s 83
= 82 84
imp 85 51
all 86
imp 87 51
* 1 84
+ 89 46
= 17 90
imp 91 51
all 92
imp 93 51
imp 94 51
imp 88 95
imp 96 51
s 17
+ 98 1
= 99 0
imp 100 51
all 101
imp 102 51
* 98 56
s 104
= 7 105
imp 106 51
all 107
imp 108 51
v n4
* 1 105
+ 111 5
= 110 112
imp 113 51
all 114
imp 115 51
imp 116 51
imp 109 117
imp 118 51
v n5
* 5 120
s 121
+ 122 1
s 98
* 124 56
s 125
= 123 126
imp 127 51
all 128
imp 129 51
* 1 126
+ 131 121
= 110 132
imp 133 51
all 134
imp 135 51
imp 136 51
imp 130 137
imp 138 51
imp 119 139
imp 103 140
all 141
all 142
imp 97 51
imp 143 144
imp 145 51
imp 146 51
imp 97 147
imp 148 51
imp 149 51
all 150
imp 151 51
imp 152 51
all 153
imp 154 51
all 155
= 1 0
= 0 0
imp 157 158
= 82 17
imp 160 51
all 161
imp 162 51
+ 46 1
= 164 5
imp 165 51
all 166
imp 167 51
v n7
* 5 169
s 170
+ 171 1
= 172 126
imp 173 51
all 174
imp 175 51
+ 131 170
= 110 177
imp 178 51
all 179
imp 180 51
imp 181 51
imp 176 182
imp 183 51
imp 119 184
imp 103 185
all 186
all 187
s 56
+ 189 1
= 190 84
imp 191 51
all 192
imp 193 51
+ 89 56
= 17 195
imp 196 51
all 197
imp 198 51
imp 199 51
imp 194 200
imp 201 51
imp 202 51
imp 188 203
imp 204 51
imp 205 51
imp 97 206
imp 207 51
imp 208 51
all 209
imp 210 51
imp 211 51
all 212
imp 213 51
= 8 17
imp 215 51
all 216
imp 217 51
* 5 56
= 99 219
imp 220 51
all 221
imp 222 51
imp 223 51
imp 218 224
imp 225 51
imp 226 51
imp 214 227
imp 228 51
imp 229 51
all 230
imp 231 51
imp 168 232
imp 163 233
imp 234 51
imp 159 235
imp 236 51
= 25 46
imp 238 51
all 239
imp 240 51
imp 241 158
hyp
refl 0
law 244
intro 245
mp 242 243 246
mp 159 243 246
v n6
* 5 249
s 250
+ 251 1
= 252 126
imp 253 51
all 254
imp 255 51
+ 131 250
= 110 257
imp 258 51
all 259
imp 260 51
imp 261 51
imp 256 262
imp 263 51
imp 119 264
imp 103 265
all 266
all 267
imp 268 144
imp 269 51
imp 270 51
imp 97 271
imp 272 51
imp 273 51
all 274
imp 275 51
imp 276 51
all 277
imp 278 51
* 46 17
= 7 280
imp 281 51
all 282
imp 283 51
imp 284 51
imp 168 285
imp 286 51
imp 287 51
imp 279 288
imp 289 51
spec 230 46 243
spec 155 5 243
mp 279 243 292
mp 168 243 243
= 99 5
imp 295 51
all 296
imp 297 51
= 1 280
spec 48 5 243
refl 83
law 301
subst 299 83 5 300 302
subst 298 5 83 303 243
mp 284 294 304
intro 305
mp 287 293 306
intro 307
mp 290 291 308
intro 309
intro 310
intro 311
mp 234 248 312
intro 313
mp 237 247 314
intro 315
intro 316
gen 317
gen 318
intro 319
= 46 90
imp 321 51
all 322
imp 323 51
imp 324 51
imp 88 325
imp 326 51
= 46 112
imp 328 51
all 329
imp 330 51
imp 331 51
imp 109 332
imp 333 51
* 5 110
s 335
+ 336 1
= 337 126
imp 338 51
all 339
imp 340 51
+ 131 335
= 46 342
imp 343 51
all 344
imp 345 51
imp 346 51
imp 341 347
imp 348 51
imp 334 349
imp 103 350
all 351
all 352
imp 327 51
imp 353 354
imp 355 51
imp 356 51
imp 327 357
imp 358 51
imp 359 51
all 360
imp 361 51
spec 153 46 243
* 46 46
s 364
= 82 365
imp 366 51
all 367
imp 368 51
* 1 365
+ 370 46
= 46 371
imp 372 51
all 373
imp 374 51
imp 375 51
imp 369 376
imp 377 51
* 98 46
s 379
= 7 380
imp 381 51
all 382
imp 383 51
* 1 380
+ 385 5
= 46 386
imp 387 51
all 388
imp 389 51
imp 390 51
imp 384 391
imp 392 51
s 219
+ 394 1
* 124 46
s 396
= 395 397
imp 398 51
all 399
imp 400 51
* 1 397
+ 402 219
= 46 403
imp 404 51
all 405
imp 406 51
imp 407 51
imp 401 408
imp 409 51
imp 393 410
imp 103 411
all 412
all 413
imp 378 51
imp 414 415
imp 416 51
imp 417 51
imp 378 418
imp 419 51
spec 360 46 243
+ 81 0
= 422 365
spec 367 0 243
= 422 1
+ 46 46
= 1 365
= 365 1
= 1 426
= 426 1
+ 46 0
s 431
s 1
= 432 433
add0 46
law 435
refl 432
law 437
subst 434 431 46 436 438
addS 46 0
law 440
subst 430 432 81 439 441
refl 426
law 443
subst 429 426 81 442 444
= 365 433
spec 48 46 243
refl 365
law 448
subst 446 364 46 447 449
subst 428 81 426 445 450
subst 427 365 426 451 449
+ 426 0
add0 426
law 454
+ 1 0
= 422 456
refl 422
law 458
subst 457 81 426 445 459
subst 425 453 426 455 460
subst 425 426 365 452 461
mp 423 424 462
intro 463
mp 369 243 464
* 0 365
+ 466 46
= 46 467
spec 373 0 243
= 1 467
= 467 1
+ 0 46
spec 3 46 243
+ 1 46
= 467 474
= 466 1
* 0 426
spec 44 426 243
= 466 43
refl 466
law 480
subst 479 365 426 451 481
subst 476 477 0 478 482
refl 467
law 484
subst 475 466 0 483 485
subst 471 472 46 473 486
subst 470 467 46 487 485
mp 468 469 488
intro 489
mp 375 465 490
intro 491
mp 378 243 492
= 99 17
imp 494 51
all 495
imp 496 51
spec 79 5 243
= 2 17
imp 499 51
all 500
imp 501 51
= 190 0
imp 503 51
all 504
imp 505 51
= 190 5
imp 507 51
all 508
imp 509 51
imp 54 510
imp 506 511
s 110
+ 513 1
= 514 17
imp 515 51
all 516
imp 517 51
= 514 5
imp 519 51
all 520
imp 521 51
imp 65 522
imp 518 523
all 524
spec 73 6 243
spec 525 0 526
spec 512 5 527
mp 103 528 243
spec 54 5 243
mp 502 529 530
mp 497 498 531
intro 532
dne 533
intro 534
intro 535
gen 536
gen 537
mp 414 243 538
mp 378 539 492
intro 540
mp 417 493 541
intro 542
mp 420 421 543
intro 544
mp 362 363 545
intro 546
gen 547
mp 156 320 548
intro 549
= 433 0
nz 1
law 552
+ 5 433
+ 5 0
= 554 555
+ 1 6
= 557 456
= 6 0
imp 558 559
+ 1 98
= 561 13
= 98 5
imp 562 563
all 564
spec 41 433 243
spec 565 0 566
spec 560 5 567
+ 17 6
= 569 1
+ 98 5
= 571 1
+ 17 0
= 1 573
add0 5
law 575
refl 555
law 577
subst 574 555 5 576 578
subst 572 5 555 579 243
+ 46 13
= 1 571
+ 46 5
+ 583 1
+ 46 17
+ 585 5
= 586 1
+ 46 8
+ 46 18
= 589 164
= 25 37
spec 15 5 243
spec 591 1 592
refl 588
law 594
subst 590 8 13 593 595
+ 585 1
+ 46 25
= 597 598
= 584 588
all 600
spec 23 46 243
spec 601 5 602
spec 599 1 603
subst 587 588 581 596 604
= 571 13
= 98 1
+ 5 46
spec 591 46 592
+ 17 46
= 1 610
= 610 1
s 555
s 573
= 614 433
refl 613
law 616
subst 615 555 5 576 617
addS 5 0
law 619
subst 612 613 6 618 620
refl 608
law 622
subst 611 608 6 621 623
subst 607 608 583 609 624
refl 7
law 626
subst 606 6 583 625 627
subst 572 584 581 605 628
subst 582 7 581 629 627
+ 5 164
+ 17 583
= 632 1
+ 17 164
= 634 598
+ 56 8
+ 5 57
= 636 637
all 638
spec 29 5 243
spec 639 46 640
spec 635 1 641
subst 633 588 581 596 642
= 569 25
= 6 1
spec 15 1 243
spec 14 46 646
= 1 608
= 608 1
s 456
= 613 433
add0 1
law 652
refl 650
law 654
subst 651 456 1 653 655
addS 1 0
law 657
subst 649 650 433 656 658
refl 474
law 660
subst 648 474 433 659 661
subst 645 474 164 647 662
refl 554
law 664
subst 644 433 164 663 665
subst 570 631 581 643 666
subst 570 581 7 630 667
subst 570 7 555 580 668
mp 556 568 669
mp 551 553 670
mp 51 243 671
intro 672
gen 673
mp 77 243 674
intro 675
dne 676
intro 677
gen 678
mp 80 550 679
intro 680
+ 110 1
= 682 17
imp 683 51
all 684
imp 685 51
+ 120 1
= 687 56
imp 688 51
all 689
imp 690 51
+ 110 8
= 692 17
spec 689 8 243
+ 120 18
= 695 1
= 1 56
+ 110 5
= 1 698
refl 57
law 700
subst 699 57 17 243 701
refl 17
law 703
subst 697 17 57 702 704
= 695 13
= 1 110
+ 120 17
= 1 708
refl 698
law 710
subst 709 698 56 243 711
refl 56
law 713
subst 707 56 698 712 714
+ 5 110
+ 1 716
+ 698 1
+ 708 5
= 1 719
= 719 1
+ 716 1
+ 17 120
+ 723 5
= 724 1
+ 1 110
+ 5 726
spec 639 1 640
spec 27 110 728
+ 5 682
+ 120 5
+ 17 731
= 732 25
+ 1 120
= 687 734
spec 15 110 243
spec 735 1 736
refl 730
law 738
subst 733 682 726 737 739
+ 723 1
+ 17 687
= 741 742
+ 56 5
+ 744 1
= 745 636
all 746
spec 23 5 243
spec 747 110 748
spec 743 1 749
subst 725 730 727 740 750
subst 725 727 717 729 751
= 719 13
spec 735 5 736
refl 718
law 755
subst 753 698 716 754 756
subst 721 722 717 752 757
subst 720 718 717 758 756
+ 110 13
+ 5 17
+ 120 761
= 762 1
+ 1 698
+ 5 708
= 765 8
refl 764
law 767
subst 766 698 716 754 768
+ 120 8
+ 5 687
= 770 771
+ 249 8
+ 249 1
+ 5 774
= 773 775
all 776
spec 29 110 243
spec 777 1 778
spec 772 5 779
subst 763 764 717 769 780
= 695 687
refl 692
law 783
subst 782 8 13 593 784
subst 696 760 717 781 785
subst 696 717 718 759 786
subst 706 698 56 715 787
subst 696 57 17 705 788
mp 693 694 789
intro 790
mp 691 243 791
intro 792
gen 793
mp 60 243 794
intro 795
dne 796
mp 686 243 797
intro 798
gen 799
mp 60 243 800
intro 801
dne 802
intro 803
intro 804
gen 805
gen 806
gen 807
mp 74 681 808
intro 809
spec 52 1 243
spec 3 1 243
mp 3 811 812
intro 813
gen 814
mp 55 810 815
intro 816
* 46 433
= 818 433
imp 48 819
all 820
* 46 0
= 822 0
ind 48
mul0 46
law 825
mp 823 824 826
* 46 6
= 828 1
+ 47 46
+ 83 46
= 831 1
+ 47 0
s 833
+ 83 0
s 835
= 836 1
s 47
= 84 433
refl 838
law 840
subst 839 47 1 243 841
= 836 433
add0 47
law 844
refl 834
law 846
subst 843 833 47 845 847
subst 837 838 433 842 848
addS 47 0
law 850
subst 832 834 433 849 851
mulS 46 1
law 853
subst 829 830 433 852 854
intro 855
gen 856
mp 821 827 857
mp 49 817 858
intro 859
* 0 433
= 861 0
imp 44 862
all 863
* 0 0
= 865 0
ind 44
mul0 0
law 868
mp 866 867 869
* 0 6
= 871 1
+ 43 0
* 0 5
+ 874 0
= 875 1
add0 43
law 877
subst 876 43 0 243 878
mulS 0 1
law 880
subst 872 873 0 879 881
intro 882
gen 883
mp 864 870 884
mp 45 860 885
intro 886
= 57 25
= 56 17
imp 888 889
= 682 8
= 110 5
imp 891 892
all 893
spec 35 17 243
spec 894 5 895
spec 890 1 896
= 744 1
+ 5 56
= 899 1
spec 14 5 646
subst 900 13 8 901 243
+ 1 56
= 57 903
spec 15 17 243
spec 904 1 905
subst 898 37 8 902 906
mp 31 897 907
intro 908
gen 909
gen 910
gen 911
mp 42 887 912
intro 913
+ 17 433
= 915 554
imp 916 32
imp 33 917
all 918
= 555 456
= 5 1
imp 920 921
ind 33
= 17 1
= 573 1
subst 925 456 1 653 243
subst 924 555 1 926 579
intro 927
mp 922 923 928
s 25
= 930 9
inj 25 8
law 932
s 744
= 934 1
+ 56 6
= 936 1
addS 5 1
law 938
subst 937 554 9 939 243
= 1 936
addS 17 1
law 942
refl 915
law 944
subst 941 915 930 943 945
subst 935 915 9 940 946
mp 931 933 947
mp 31 243 948
intro 949
intro 950
gen 951
mp 919 929 952
gen 953
gen 954
mp 36 914 955
intro 956
+ 56 18
= 958 1
+ 56 17
+ 960 5
= 961 1
+ 761 1
+ 17 56
+ 964 1
+ 17 57
= 965 966
spec 747 17 748
spec 967 1 968
= 961 13
spec 904 5 905
refl 19
law 972
subst 970 18 761 971 973
subst 962 963 26 969 974
= 1 961
+ 960 1
+ 56 25
= 977 978
= 718 692
all 980
spec 23 17 243
spec 981 5 982
spec 979 1 983
subst 976 19 20 984 973
subst 959 19 26 975 985
gen 986
gen 987
gen 988
mp 30 957 989
intro 990
+ 18 433
+ 17 554
= 992 993
imp 21 994
all 995
+ 8 0
+ 5 456
= 997 998
ind 21
+ 18 0
= 1001 1
= 18 25
= 1 555
refl 456
law 1005
subst 1004 456 1 653 1006
refl 8
law 1008
subst 1003 1 456 1007 1009
add0 8
law 1011
subst 1002 8 998 1010 1012
mp 999 1000 1013
+ 960 6
= 1015 1
s 19
s 961
= 1018 1
s 20
s 958
= 1021 1
+ 17 9
s 18
+ 56 1024
= 1025 57
= 1 569
subst 1027 554 9 939 665
refl 1023
law 1029
subst 1026 9 554 1028 1030
= 1 1025
addS 17 8
law 1033
subst 1032 1023 1020 1034 1030
subst 1022 1023 993 1031 1035
= 1018 433
refl 1017
law 1038
subst 1037 19 20 243 1039
subst 1019 1020 993 1036 1040
addS 18 1
law 1042
subst 1016 1017 993 1041 1043
intro 1044
gen 1045
mp 996 1014 1046
gen 1047
gen 1048
mp 24 991 1049
intro 1050
+ 433 5
= 554 1052
imp 14 1053
all 1054
= 456 2
ind 14
= 555 1
+ 0 5
= 1 1059
refl 2
law 1061
subst 1060 2 1 812 1062
subst 1058 1 2 1063 653
mp 1056 1057 1064
= 1024 1
s 13
+ 6 17
= 1 1068
spec 11 1 243
spec 10 5 1070
refl 1052
law 1072
subst 1069 1052 1067 1071 1073
= 1024 433
refl 9
law 1076
subst 1075 8 13 243 1077
subst 1066 1067 1052 1074 1078
subst 570 9 1052 1079 939
intro 1080
gen 1081
mp 1055 1065 1082
gen 1083
mp 16 1051 1084
intro 1085
+ 6 433
s 554
= 1087 1088
imp 10 1089
all 1090
+ 433 0
= 1092 650
ind 10
+ 6 0
= 1095 1
= 6 433
refl 433
law 1098
subst 1097 1 456 1007 1099
add0 433
law 1101
subst 1096 433 650 1100 1102
mp 1093 1094 1103
+ 98 6
= 1105 1
s 7
s 571
= 1108 1
s 9
s 1024
= 1111 433
refl 1110
law 1113
subst 1112 9 554 1028 1114
= 1108 433
refl 1107
law 1117
subst 1116 7 9 243 1118
subst 1109 1110 1088 1115 1119
addS 6 1
law 1121
subst 1106 1107 1088 1120 1122
intro 1123
gen 1124
mp 1091 1104 1125
gen 1126
mp 12 1086 1127
intro 1128
+ 0 433
= 1130 433
imp 3 1131
all 1132
+ 0 0
= 1134 0
ind 3
add0 0
law 1137
mp 1135 1136 1138
+ 0 6
= 1140 1
s 2
s 1059
= 1143 433
refl 1142
law 1145
subst 1144 2 1 243 1146
addS 0 1
law 1148
subst 1141 1142 433 1147 1149
intro 1150
gen 1151
mp 1133 1139 1152
mp 4 1129 1153"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → (((((n1 = 0) → (0 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = 0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n2 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ (((n1 = 0) → (0 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = 0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = (n2 * n0))))))))))))) :=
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
