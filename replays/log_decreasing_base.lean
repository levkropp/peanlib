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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n5
= 11 12
imp 13 7
all 14
imp 15 7
+ 12 3
= 17 1
imp 18 7
all 19
imp 20 7
v n1
= 22 0
imp 21 23
v n2
= 25 0
imp 26 23
= 4 12
imp 28 7
all 29
imp 30 7
+ 1 3
v n3
= 32 33
imp 34 7
all 35
imp 36 7
* 1 22
s 38
= 4 39
imp 40 7
all 41
imp 42 7
* 3 39
+ 44 1
= 25 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 43 50
imp 51 7
s 25
+ 53 3
v n7
= 54 55
imp 56 7
all 57
imp 58 7
s 22
+ 60 3
* 53 33
s 62
= 61 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 22
= 5 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
v n10
* 22 77
s 78
+ 79 3
s 53
* 81 33
s 82
= 80 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 78
= 5 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 76 96
imp 59 97
all 98
all 99
s 33
+ 101 3
s 12
* 103 22
s 104
= 102 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 33
= 25 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 100 119
imp 120 7
imp 121 7
imp 52 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
+ 22 3
= 131 5
imp 132 7
all 133
imp 134 7
s 5
+ 136 3
v n6
* 22 138
= 137 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 135 144
imp 145 7
imp 146 7
imp 130 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 37 152
imp 31 153
imp 154 7
imp 27 155
imp 156 7
imp 157 7
imp 24 158
imp 159 7
= 11 1
imp 161 7
all 162
imp 163 7
= 3 0
imp 164 165
imp 26 165
= 54 138
imp 168 7
all 169
imp 170 7
v n9
* 22 172
s 173
+ 174 3
= 175 83
imp 176 7
all 177
imp 178 7
+ 88 173
= 5 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
imp 76 187
imp 171 188
all 189
all 190
* 136 22
s 192
= 102 193
imp 194 7
all 195
imp 196 7
* 3 193
+ 198 33
= 25 199
imp 200 7
all 201
imp 202 7
imp 203 7
imp 197 204
imp 205 7
imp 206 7
imp 191 207
imp 208 7
imp 209 7
imp 52 210
imp 211 7
imp 212 7
all 213
imp 214 7
imp 215 7
all 216
imp 217 7
* 22 12
= 137 219
imp 220 7
all 221
imp 222 7
imp 223 7
imp 135 224
imp 225 7
imp 226 7
imp 218 227
imp 228 7
imp 229 7
all 230
imp 231 7
imp 37 232
imp 10 233
imp 234 7
imp 167 235
imp 236 7
imp 237 7
imp 166 238
imp 239 7
+ 25 3
= 241 22
imp 242 7
all 243
imp 244 7
imp 240 245
imp 160 246
imp 16 247
imp 10 248
all 249
all 250
all 251
all 252
all 253"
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
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 113 51
imp 902 89
all 903
imp 904 89
imp 905 191
= 5 0
imp 907 191
* 5 747
s 909
+ 910 1
= 911 258
imp 912 89
all 913
imp 914 89
+ 263 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 251 923
imp 740 924
all 925
all 926
imp 927 834
imp 928 89
imp 929 89
imp 232 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
* 5 127
= 722 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 337 944
imp 945 89
imp 946 89
imp 938 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 298 952
imp 901 953
imp 954 89
imp 908 955
imp 956 89
imp 957 89
imp 906 958
imp 959 89
imp 960 952
imp 298 961
imp 901 962
all 963
all 964
all 965
= 70 5
imp 967 89
all 968
imp 969 89
imp 192 108
imp 970 971
all 972
all 973
* 5 569
s 975
+ 976 1
= 977 258
imp 978 89
all 979
imp 980 89
+ 263 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 251 989
imp 236 990
all 991
all 992
= 722 219
imp 994 89
all 995
imp 996 89
+ 224 112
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
imp 232 1009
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
= 722 859
imp 1022 89
all 1023
imp 1024 89
+ 864 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 853 1034
imp 1035 89
imp 1036 89
imp 232 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 576
imp 1046 89
all 1047
imp 1048 89
imp 1049 924
all 1050
all 1051
* 620 5
s 1053
= 722 1054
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
imp 232 1071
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
= 619 1054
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
imp 232 1107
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
* 5 780
s 1122
+ 1123 1
= 1124 258
imp 1125 89
all 1126
imp 1127 89
+ 263 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 251 1136
imp 740 1137
all 1138
all 1139
imp 1140 834
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 747 569
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 252 112
s 1160
+ 1161 1
+ 569 127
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
imp 232 1183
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
imp 845 1194
all 1195
all 1196
all 1197
= 169 747
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 846 5
s 1206
= 619 1207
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
imp 232 1224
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
imp 232 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 970
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 845 302
all 1255
all 1256
imp 302 1257
all 1258
= 289 252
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
= 217 252
imp 1273 89
all 1274
imp 1275 89
+ 252 1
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
= 1289 258
imp 1290 89
all 1291
imp 1292 89
+ 263 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 251 1301
imp 1202 1302
all 1303
all 1304
= 722 1207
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
imp 232 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 252
imp 1330 89
all 1331
imp 1332 89
+ 620 1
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
imp 417 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 722 17
imp 1356 89
all 1357
imp 1358 89
= 619 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 417 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 421 432
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1235 1104
imp 1383 89
imp 1384 89
imp 232 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1079 108
imp 1393 1394
all 1395
all 1396
all 1397
imp 108 1398
all 1399
all 1400
imp 1151 421
imp 432 1402
imp 1355 1403
imp 417 1404
imp 1276 1405
all 1406
all 1407
all 1408
all 1409
all 1410
= 8 0
imp 1412 89
all 1413
imp 1414 89
imp 1415 191
all 1416
imp 960 191
imp 905 1418
all 1419
all 1420
all 1421
all 1405
all 1423
all 1424
all 1425
all 1426
= 25 51
imp 1428 89
all 1429
imp 1430 89
imp 1431 191
= 0 0
imp 1433 191
= 217 17
imp 1435 89
all 1436
imp 1437 89
= 289 0
imp 1439 89
all 1440
imp 1441 89
* 5 112
= 289 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1415 1448
imp 1449 89
imp 1450 89
imp 845 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1442 1456
imp 1438 1457
imp 1458 89
imp 1434 1459
imp 1460 89
imp 1461 89
imp 1432 1462
imp 1463 89
imp 1464 191
all 1465
all 1466
imp 1282 89
hyp
imp 1246 89
all 1470
imp 740 1302
all 1472
all 1473
imp 1474 834
imp 1475 89
imp 1476 89
imp 232 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
spec 892 112 1469
spec 1488 5 1489
v n11
* 5 1491
s 1492
+ 1493 1
= 1494 258
imp 1495 89
all 1496
imp 1497 89
+ 263 1492
= 127 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1498 1504
imp 1505 89
imp 251 1506
imp 1202 1507
all 1508
all 1509
imp 1510 1318
imp 1511 89
imp 1512 89
imp 232 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
v n12
* 5 1524
s 1525
+ 1526 1
= 1527 258
imp 1528 89
all 1529
imp 1530 89
+ 263 1525
= 127 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 251 1539
imp 740 1540
all 1541
all 1542
imp 1543 834
imp 1544 89
imp 1545 89
imp 232 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
spec 892 252 1469
spec 1557 17 1558
= 25 252
imp 1560 89
all 1561
imp 1562 89
imp 1305 1221
imp 1564 89
imp 1565 89
imp 232 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
+ 569 1
= 1575 51
imp 1576 89
all 1577
imp 1578 89
imp 1579 1282
= 127 0
imp 1581 1282
= 217 569
imp 1583 89
all 1584
imp 1585 89
= 8 569
imp 1587 89
all 1588
imp 1589 89
+ 846 1
= 1591 815
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 1598 89
imp 1521 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1263 1604
imp 1586 1605
imp 1606 89
imp 1582 1607
imp 1608 89
imp 1609 89
imp 1580 1610
imp 1611 89
= 217 576
imp 1613 89
all 1614
imp 1615 89
+ 576 1
= 1617 51
imp 1618 89
all 1619
imp 1620 89
imp 1621 1284
= 252 0
imp 1623 1284
= 289 569
imp 1625 89
all 1626
imp 1627 89
= 169 780
imp 1629 89
all 1630
imp 1631 89
imp 1632 1540
all 1633
all 1634
s 576
* 1636 5
s 1637
= 722 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 112
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1635 1652
imp 1653 89
imp 1654 89
imp 232 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 8 576
imp 1664 89
all 1665
imp 1666 89
+ 1636 1
= 1668 909
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 1675 89
imp 1663 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1628 1681
imp 1616 1682
imp 1683 89
imp 1624 1684
imp 1685 89
imp 1686 89
imp 1622 1687
imp 1688 89
imp 1632 1507
all 1690
all 1691
imp 1692 1652
imp 1693 89
imp 1694 89
imp 232 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 1277 127
imp 1704 89
all 1705
imp 1706 89
imp 1590 1707
imp 1703 1708
imp 1689 1709
imp 1616 1710
= 217 747
imp 1712 89
all 1713
imp 1714 89
+ 747 1
= 1716 51
imp 1717 89
all 1718
imp 1719 89
imp 1720 1581
= 569 0
imp 1722 1581
= 289 576
imp 1724 89
all 1725
imp 1726 89
= 169 1286
imp 1728 89
all 1729
imp 1730 89
v n13
* 5 1732
s 1733
+ 1734 1
= 1735 258
imp 1736 89
all 1737
imp 1738 89
+ 263 1733
= 127 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 251 1747
imp 1731 1748
all 1749
all 1750
s 747
* 1752 5
s 1753
= 722 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 112
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
imp 1767 89
imp 1751 1768
imp 1769 89
imp 1770 89
imp 232 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 8 747
imp 1780 89
all 1781
imp 1782 89
+ 1752 1
= 1784 1122
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1779 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1727 1797
imp 1715 1798
imp 1799 89
imp 1723 1800
imp 1801 89
imp 1802 89
imp 1721 1803
imp 1804 89
imp 1667 1563
imp 1554 1806
imp 1805 1807
imp 1715 1808
all 1809
= 217 780
imp 1811 89
all 1812
imp 1813 89
+ 780 1
= 1815 51
imp 1816 89
all 1817
imp 1818 89
imp 1819 1282
= 576 0
imp 1821 1282
= 289 747
imp 1823 89
all 1824
imp 1825 89
v n14
* 5 1827
s 1828
+ 1829 1
= 1830 258
imp 1831 89
all 1832
imp 1833 89
+ 263 1828
= 127 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 251 1842
imp 1202 1843
all 1844
all 1845
imp 1846 1318
imp 1847 89
imp 1848 89
imp 232 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
= 8 780
imp 1858 89
all 1859
imp 1860 89
s 780
+ 1862 1
= 1863 1287
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 1857 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1826 1876
imp 1814 1877
imp 1878 89
imp 1822 1879
imp 1880 89
imp 1881 89
imp 1820 1882
imp 1883 89
imp 740 1748
all 1885
all 1886
imp 1887 834
imp 1888 89
imp 1889 89
imp 232 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1783 432
imp 1898 1899
imp 1884 1900
imp 1814 1901
all 1902
all 1903
= 217 1286
imp 1905 89
all 1906
imp 1907 89
+ 1286 1
= 1909 51
imp 1910 89
all 1911
imp 1912 89
imp 1913 1282
v n15
* 5 1915
s 1916
+ 1917 1
= 1918 258
imp 1919 89
all 1920
imp 1921 89
+ 263 1916
= 127 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 251 1930
imp 1202 1931
all 1932
all 1933
imp 1934 1318
imp 1935 89
imp 1936 89
imp 232 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
= 1334 1492
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1333 1950
imp 1951 89
imp 1952 89
imp 1945 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 417 1958
imp 1908 1959
imp 1960 89
imp 1285 1961
imp 1962 89
imp 1963 89
imp 1914 1964
imp 1965 89
imp 740 1843
all 1967
all 1968
imp 1969 834
imp 1970 89
imp 1971 89
imp 232 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 1374
imp 1966 1981
imp 1908 1982
all 1983
all 1984
all 1985
spec 1381 252 1469
spec 1986 127 1987
spec 1904 17 1988
spec 1810 112 1989
spec 1711 5 1990
mp 1586 1991 1469
mp 1612 1992 1469
mp 1574 1993 1469
= 128 17
imp 1995 89
all 1996
imp 1997 89
imp 108 692
imp 1998 1999
all 2000
spec 125 5 1469
spec 2001 1 2002
spec 123 127 2003
= 1334 1638
imp 2005 89
all 2006
imp 2007 89
+ 1643 252
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 89
imp 1692 2017
imp 2018 89
imp 2019 89
imp 232 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1663 121
imp 2028 2029
imp 1731 1540
all 2031
all 2032
= 619 1754
imp 2034 89
all 2035
imp 2036 89
+ 1759 127
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 2033 2046
imp 2047 89
imp 2048 89
imp 232 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1779 108
imp 2057 2058
all 2059
imp 1049 1748
all 2061
all 2062
imp 2063 1104
imp 2064 89
imp 2065 89
imp 232 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 1049 1843
all 2075
all 2076
imp 2077 1068
imp 2078 89
imp 2079 89
imp 232 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 108
imp 2074 2089
all 2090
all 2091
= 1575 576
imp 2093 89
all 2094
imp 2095 89
= 1617 5
imp 2097 89
all 2098
imp 2099 89
imp 2077 1104
imp 2101 89
imp 2102 89
imp 232 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 1394
all 2112
all 2113
all 2114
imp 2100 2115
spec 1400 252 1469
spec 2116 569 2117
mp 2096 2118 1469
spec 2092 112 2119
spec 2060 5 2120
spec 2030 1 2121
mp 1574 2122 1469
mp 1521 2123 1469
mp 108 2004 2124
= 128 127
imp 2126 89
all 2127
imp 2128 89
imp 1581 1284
= 1591 909
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 1590 2135
imp 2136 89
imp 2137 89
imp 1663 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1263 2143
imp 1616 2144
imp 2145 89
imp 2130 2146
imp 2147 89
imp 2148 89
imp 1622 2149
imp 2150 89
imp 1623 1581
= 1668 1122
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 1667 2157
imp 2158 89
imp 2159 89
imp 1779 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1628 2165
imp 1715 2166
imp 2167 89
imp 2152 2168
imp 2169 89
imp 2170 89
imp 1721 2171
imp 2172 89
= 1277 252
imp 2174 89
all 2175
imp 2176 89
imp 1663 1590
imp 2177 2178
imp 2173 2179
imp 1628 2180
imp 1819 1623
imp 1722 1623
= 169 1491
imp 2184 89
all 2185
imp 2186 89
imp 2187 1843
all 2188
all 2189
* 1862 5
s 2191
= 722 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 112
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2190 2206
imp 2207 89
imp 2208 89
imp 232 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 1784 1287
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 1783 2222
imp 2223 89
imp 2224 89
imp 2217 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 1727 2230
imp 1814 2231
imp 2232 89
imp 2183 2233
imp 2234 89
imp 2235 89
imp 2182 2236
imp 2237 89
= 25 569
imp 2239 89
all 2240
imp 2241 89
imp 1898 1667
imp 2242 2243
imp 2238 2244
imp 1727 2245
all 2246
= 1863 1492
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 1861 2252
imp 2253 89
imp 2254 89
imp 1945 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 1826 2260
imp 1908 2261
imp 2262 89
imp 1822 2263
imp 2264 89
imp 2265 89
imp 1914 2266
imp 2267 89
imp 1980 1783
imp 432 2269
imp 2268 2270
imp 1826 2271
all 2272
all 2273
+ 1491 1
= 2275 51
imp 2276 89
all 2277
imp 2278 89
imp 2279 1282
= 217 1491
imp 2281 89
all 2282
imp 2283 89
v n16
* 5 2285
s 2286
+ 2287 1
= 2288 258
imp 2289 89
all 2290
imp 2291 89
+ 263 2286
= 127 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2292 2298
imp 2299 89
imp 251 2300
imp 1202 2301
all 2302
all 2303
imp 2304 1318
imp 2305 89
imp 2306 89
imp 232 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
= 1334 1525
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 1333 2320
imp 2321 89
imp 2322 89
imp 2315 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 417 2328
imp 2284 2329
imp 2330 89
imp 1285 2331
imp 2332 89
imp 2333 89
imp 2280 2334
imp 2335 89
imp 740 1931
all 2337
all 2338
imp 2339 834
imp 2340 89
imp 2341 89
imp 232 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 421
imp 432 2351
imp 2336 2352
imp 417 2353
all 2354
all 2355
all 2356
spec 1426 569 1469
spec 2357 127 2358
spec 2274 112 2359
spec 2247 112 2360
spec 2181 1 2361
= 0 127
imp 2363 89
= 2 252
imp 2365 89
all 2366
imp 2367 89
= 0 1
imp 2369 89
imp 2370 302
imp 97 2371
spec 210 0 1469
spec 2372 127 2373
spec 97 127 1469
mp 2368 2374 2375
refl 0
law 2377
subst 191 0 127 1469 2378
mp 1581 1469 2379
intro 2380
mp 2364 2376 2381
mp 1263 2362 2382
mp 2151 2383 1469
spec 92 112 1469
mp 2129 2384 2385
mp 1521 2386 1469
mp 1333 2125 2387
mp 1563 1994 2388
mp 132 1469 2389
intro 2390
gen 2391
mp 1523 1559 2392
intro 2393
dne 2394
mp 117 1469 2395
intro 2396
gen 2397
mp 1471 1490 2398
intro 2399
dne 2400
mp 108 1469 2401
intro 2402
= 1 17
imp 1281 907
imp 1433 907
imp 1049 1302
all 2407
all 2408
imp 2409 1068
imp 2410 89
imp 2411 89
imp 232 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
= 289 975
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 1415 2425
imp 2426 89
imp 2427 89
imp 2420 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1442 2433
imp 1276 2434
imp 2435 89
imp 2406 2436
imp 2437 89
imp 2438 89
imp 2405 2439
imp 2440 89
imp 1579 191
imp 740 1507
all 2443
all 2444
imp 2445 834
imp 2446 89
imp 2447 89
imp 232 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
= 289 815
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 1415 2461
imp 2462 89
imp 2463 89
imp 2456 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 1442 2469
imp 1586 2470
imp 2471 89
imp 1434 2472
imp 2473 89
imp 2474 89
imp 2442 2475
imp 2476 89
imp 2477 191
spec 1466 127 1469
spec 2478 5 2479
imp 191 1282
= 169 815
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 204 2486
imp 2487 89
imp 2488 89
imp 1521 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 302 2494
imp 1586 2495
imp 2496 89
imp 2481 2497
imp 2498 89
imp 2499 89
imp 1580 2500
imp 2501 89
subst 2502 17 0 1469 1469
mp 2441 2480 2503
refl 5
law 2505
subst 2404 5 0 2504 2506
spec 97 1 1469
subst 204 0 5 2507 2508
mp 108 1469 2509
intro 2510
mp 1468 2403 2511
intro 2512
dne 2513
intro 2514
intro 2515
intro 2516
intro 2517
gen 2518
gen 2519
gen 2520
gen 2521
gen 2522
intro 2523
mp 1461 1469 1469
intro 2525
intro 2526
mp 1463 1469 2527
intro 2528
dne 2529
mp 1434 1469 1469
intro 2531
intro 2532
mp 1460 2530 2533
intro 2534
dne 2535
mp 1433 2536 2378
intro 2537
gen 2538
gen 2539
mp 1467 2524 2540
intro 2541
imp 1281 89
imp 1579 1284
imp 1703 1599
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1263 2549
imp 1586 2550
imp 2551 89
imp 2130 2552
imp 2553 89
imp 2554 89
imp 2544 2555
imp 2556 89
= 113 127
imp 2558 89
all 2559
imp 2560 89
imp 2420 1333
imp 2561 2562
imp 2557 2563
imp 1263 2564
imp 1586 2565
imp 1621 1581
imp 2033 1768
imp 2568 89
imp 2569 89
imp 232 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 1676
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 1628 2583
imp 1616 2584
imp 2585 89
imp 2152 2586
imp 2587 89
imp 2588 89
imp 2567 2589
imp 2590 89
imp 2456 1590
imp 1563 2592
imp 2591 2593
imp 1628 2594
imp 1616 2595
all 2596
imp 1720 1282
imp 1722 1282
imp 1202 1748
all 2600
all 2601
imp 2602 1318
imp 2603 89
imp 2604 89
imp 232 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 1792
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 1727 2618
imp 1715 2619
imp 2620 89
imp 2599 2621
imp 2622 89
imp 2623 89
imp 2598 2624
imp 2625 89
imp 1554 1667
imp 432 2627
imp 2626 2628
imp 1727 2629
imp 1715 2630
all 2631
all 2632
= 1334 1287
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 1333 2638
imp 2639 89
imp 2640 89
imp 1857 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 417 2646
imp 1814 2647
imp 2648 89
imp 1285 2649
imp 2650 89
imp 2651 89
imp 1820 2652
imp 2653 89
imp 1898 421
imp 432 2655
imp 2654 2656
imp 417 2657
imp 1814 2658
all 2659
all 2660
all 2661
spec 1410 127 1469
spec 2662 112 2663
spec 2633 17 2664
spec 2597 5 2665
spec 2566 1 2666
= 1575 5
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
= 7 569
imp 2673 89
all 2674
imp 2675 89
imp 2672 2676
spec 616 127 1469
spec 2677 51 2678
mp 2543 2679 1469
mp 1276 2667 2680
mp 417 2681 1469
mp 1355 2682 1469
mp 432 2683 1469
mp 1151 2684 1469
mp 421 1469 2685
intro 2686
= 1 5
imp 236 1137
all 2689
all 2690
imp 2691 1006
imp 2692 89
imp 2693 89
imp 232 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 236 1302
all 2703
all 2704
imp 2705 1006
imp 2706 89
imp 2707 89
imp 232 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 1018
spec 1020 127 1469
spec 2717 1 2718
imp 568 1302
all 2720
all 2721
* 356 5
s 2723
= 619 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 127
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 2722 2738
imp 2739 89
imp 2740 89
imp 232 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
= 25 0
imp 2750 89
all 2751
imp 2752 89
spec 1416 5 1469
imp 1581 191
imp 2456 1599
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 1263 2760
imp 1586 2761
imp 2762 89
imp 2755 2763
imp 2764 89
imp 2765 89
imp 2442 2766
imp 2767 89
imp 2768 191
imp 1579 2769
imp 1621 191
= 722 909
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 337 2776
imp 2777 89
imp 2778 89
imp 1554 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 298 2784
imp 1616 2785
imp 2786 89
imp 908 2787
imp 2788 89
imp 2789 89
imp 2771 2790
imp 2791 89
imp 2792 191
imp 1621 2793
all 2794
spec 1421 127 1469
spec 2795 112 2796
spec 2770 17 2797
mp 1281 2798 1469
mp 1355 2799 1469
subst 121 17 0 2800 1469
mp 2753 2754 2801
subst 2749 5 0 2802 1469
mp 2702 2719 2803
refl 1
law 2805
subst 2688 1 51 2804 2806
subst 1333 51 1 2807 1469
mp 421 1469 2808
intro 2809
mp 2543 2687 2810
intro 2811
dne 2812
intro 2813
intro 2814
intro 2815
intro 2816
gen 2817
gen 2818
gen 2819
gen 2820
gen 2821
mp 1427 2542 2822
intro 2823
mp 906 1469 1469
intro 2825
intro 2826
mp 959 1469 2827
intro 2828
dne 2829
mp 905 2830 1469
intro 2831
intro 2832
gen 2833
gen 2834
gen 2835
mp 1422 2824 2836
intro 2837
spec 214 1 1469
spec 213 0 2839
mp 1415 2840 1469
mp 97 2841 2508
intro 2842
gen 2843
mp 1417 2838 2844
intro 2845
imp 2768 2760
imp 1263 2847
imp 1586 2848
imp 2792 2784
imp 298 2850
imp 1616 2851
all 2852
spec 965 127 1469
spec 2853 112 2854
spec 2849 17 2855
mp 1276 2856 1469
mp 417 2857 1469
mp 1355 2858 1469
imp 2409 1104
imp 2860 89
imp 2861 89
imp 232 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
= 128 252
imp 2871 89
all 2872
imp 2873 89
= 1334 1207
imp 2875 89
all 2876
imp 2877 89
+ 1212 252
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
imp 2886 89
imp 1510 2887
imp 2888 89
imp 2889 89
imp 232 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 1703 121
imp 2898 2899
imp 2874 2900
imp 1727 2901
= 1277 569
imp 2903 89
all 2904
imp 2905 89
= 619 1638
imp 2907 89
all 2908
imp 2909 89
+ 1643 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2918 89
imp 1635 2919
imp 2920 89
imp 2921 89
imp 232 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2578 108
imp 2930 2931
imp 2906 2932
imp 1826 2933
all 2934
= 289 780
imp 2936 89
all 2937
imp 2938 89
= 1575 112
imp 2940 89
all 2941
imp 2942 89
imp 1751 2046
imp 2944 89
imp 2945 89
imp 232 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2063 1068
imp 2955 89
imp 2956 89
imp 232 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 108
imp 2954 2966
imp 2943 2967
imp 2939 2968
all 2969
all 2970
= 289 1286
imp 2972 89
all 2973
imp 2974 89
imp 1846 1221
imp 2976 89
imp 2977 89
imp 232 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 2089
imp 132 2987
imp 2975 2988
all 2989
all 2990
all 2991
spec 1271 252 1469
spec 2992 17 2993
spec 2971 112 2994
spec 2935 5 2995
spec 2902 1 2996
= 289 216
imp 2998 89
all 2999
imp 3000 89
= 217 5
imp 3002 89
all 3003
imp 3004 89
imp 3005 302
imp 3001 3006
imp 108 302
imp 298 3008
all 3009
spec 125 51 1469
spec 3010 216 3011
spec 3007 252 3012
spec 102 51 1469
mp 3001 3013 3014
mp 1586 3015 1469
mp 1628 2997 3016
mp 2561 3017 1469
mp 2870 3018 1469
mp 1329 3019 1469
mp 108 2004 3020
mp 1333 3021 1469
intro 3022
mp 1338 1469 1469
intro 3024
intro 3025
mp 1340 1469 3026
intro 3027
dne 3028
mp 1338 3023 3029
intro 3030
mp 1333 1469 1469
intro 3032
intro 3033
mp 1340 1469 3034
intro 3035
dne 3036
mp 1333 3031 3037
intro 3038
mp 1341 1469 1469
intro 3040
intro 3041
mp 1343 1469 3042
intro 3043
dne 3044
mp 1341 3039 3045
intro 3046
mp 1329 1469 1469
intro 3048
intro 3049
mp 1343 1469 3050
intro 3051
dne 3052
mp 1329 3047 3053
intro 3054
mp 1344 3055 1469
mp 1563 1469 3056
intro 3057
gen 3058
mp 1346 2859 3059
intro 3060
dne 3061
intro 3062
intro 3063
intro 3064
intro 3065
intro 3066
gen 3067
gen 3068
gen 3069
gen 3070
gen 3071
mp 1411 2846 3072
intro 3073
= 169 1636
imp 3075 89
all 3076
imp 3077 89
imp 3078 1137
all 3079
all 3080
s 620
* 3082 5
s 3083
= 619 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 127
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 89
imp 3081 3098
imp 3099 89
imp 3100 89
imp 232 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3078 924
all 3110
all 3111
= 722 3084
imp 3113 89
all 3114
imp 3115 89
+ 3089 112
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 3112 3125
imp 3126 89
imp 3127 89
imp 232 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 108
imp 3109 3137
all 3138
all 3139
imp 1397 3140
all 3141
imp 236 924
all 3143
all 3144
= 619 219
imp 3146 89
all 3147
imp 3148 89
+ 224 127
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 3145 3158
imp 3159 89
imp 3160 89
imp 232 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 236 830
all 3170
all 3171
imp 3172 1006
imp 3173 89
imp 3174 89
imp 232 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 108
imp 3169 3184
all 3185
all 3186
ind 1397
= 17 1
imp 3189 121
spec 110 5 1469
spec 3190 1 3191
imp 2702 1018
spec 1020 112 1469
spec 3193 5 3194
mp 3169 3195 1469
subst 2404 5 51 3196 2506
= 51 1
imp 3145 1006
imp 3199 89
imp 3200 89
imp 232 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 1018
spec 1020 17 1469
spec 3210 1 3211
mp 3183 3212 1469
subst 2688 1 51 3213 2806
refl 51
law 3215
subst 3198 51 1 3214 3216
subst 2688 51 5 3197 3217
mp 104 3192 3218
intro 3219
intro 3220
gen 3221
gen 3222
mp 3187 3188 3223
* 1 252
= 17 3225
imp 3226 89
imp 1329 3227
imp 3228 89
imp 3229 89
all 3230
= 169 1752
imp 3232 89
all 3233
imp 3234 89
imp 3235 1302
all 3236
all 3237
s 846
* 3239 5
s 3240
= 722 3241
imp 3242 89
all 3243
imp 3244 89
* 1 3241
+ 3246 112
= 17 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3245 3252
imp 3253 89
imp 3254 89
imp 3238 3255
imp 3256 89
imp 3257 89
imp 232 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
* 1 569
= 5 3267
imp 3268 89
imp 1703 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3266 3274
imp 850 1507
all 3276
all 3277
imp 3278 1034
imp 3279 89
imp 3280 89
imp 232 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 1049 1540
all 3290
all 3291
imp 3292 1068
imp 3293 89
imp 3294 89
imp 232 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
* 1 576
= 5 3304
imp 3305 89
imp 3303 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3289 3311
all 3312
spec 1090 127 1469
spec 3313 17 3314
spec 3275 5 3315
mp 3109 3316 1469
imp 1632 1302
all 3318
all 3319
imp 3320 1652
imp 3321 89
imp 3322 89
imp 232 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 3227
imp 3332 89
imp 3333 89
all 3334
imp 3235 1137
all 3336
all 3337
= 619 3241
imp 3339 89
all 3340
imp 3341 89
+ 3246 127
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
imp 3350 89
imp 3338 3351
imp 3352 89
imp 3353 89
imp 232 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
= 169 1862
imp 3363 89
all 3364
imp 3365 89
imp 3366 1302
all 3367
all 3368
s 1636
* 3370 5
s 3371
= 722 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 112
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3385 89
imp 3369 3386
imp 3387 89
imp 3388 89
imp 232 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 1731 1507
all 3398
all 3399
imp 3400 1768
imp 3401 89
imp 3402 89
imp 232 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 3269
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3397 3416
spec 3313 112 3314
spec 3417 5 3418
mp 3362 3419 1469
* 17 576
+ 3421 1
= 3422 112
imp 3423 89
all 3424
imp 3425 89
= 128 3421
imp 3427 89
all 3428
imp 3429 89
* 112 747
= 1277 3431
imp 3432 89
all 3433
imp 3434 89
+ 3431 1
= 3436 5
imp 3437 89
all 3438
imp 3439 89
= 1277 5
imp 3441 89
all 3442
imp 3443 89
imp 3440 3444
imp 3435 3445
= 1575 17
imp 3447 89
all 3448
imp 3449 89
imp 108 2671
imp 3450 3451
all 3452
spec 125 112 1469
spec 3453 975 3454
spec 3446 17 3455
= 112 975
= 127 1
imp 3458 3444
spec 110 112 1469
spec 3459 975 3460
mp 3457 3461 1469
mp 3430 3456 3462
+ 975 1
= 3464 112
imp 3465 89
all 3466
imp 3467 89
= 3422 975
imp 3469 89
all 3470
imp 3471 89
= 3436 3421
imp 3473 89
all 3474
imp 3475 89
= 3422 5
imp 3477 89
all 3478
imp 3479 89
imp 3480 3440
imp 3476 3481
* 127 780
+ 3483 1
= 3484 17
imp 3485 89
all 3486
imp 3487 89
= 3484 5
imp 3489 89
all 3490
imp 3491 89
imp 108 3492
imp 3488 3493
all 3494
spec 125 975 1469
spec 3495 3225 3496
spec 3482 17 3497
= 1617 569
imp 3499 89
all 3500
imp 3501 89
= 1716 5
imp 3503 89
all 3504
imp 3505 89
= 3436 69
imp 3507 89
all 3508
imp 3509 89
imp 3506 3510
imp 117 3511
= 1277 112
imp 3513 89
all 3514
imp 3515 89
* 252 17
+ 3517 1
= 3518 148
imp 3519 89
all 3520
imp 3521 89
imp 108 3522
imp 3516 3523
all 3524
all 3525
spec 157 5 1469
spec 3526 1 3527
spec 155 569 3528
spec 3512 252 3529
imp 1692 2919
imp 3531 89
imp 3532 89
imp 232 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
= 1334 1754
imp 3542 89
all 3543
imp 3544 89
+ 1759 252
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
imp 3553 89
imp 2033 3554
imp 3555 89
imp 3556 89
imp 232 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3411 121
imp 3565 3566
imp 2187 1748
all 3568
all 3569
= 619 2192
imp 3571 89
all 3572
imp 3573 89
+ 2197 127
= 17 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
imp 3582 89
imp 3570 3583
imp 3584 89
imp 3585 89
imp 232 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 2187 1540
all 3595
all 3596
imp 3597 2206
imp 3598 89
imp 3599 89
imp 232 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 108
imp 3594 3609
all 3610
spec 3611 5 1469
spec 3567 1 3612
mp 3541 3613 1469
mp 3331 3614 1469
mp 108 3530 3615
mp 3502 3616 1469
mp 3472 3498 3617
= 3225 17
= 975 1
imp 3620 3480
spec 110 3225 1469
spec 3621 17 3622
= 1 112
refl 17
law 3625
subst 3624 17 3225 1469 3626
mp 3619 3623 3627
mp 3468 3618 3628
mp 3426 3463 3629
intro 3630
mp 3226 1469 1469
intro 3632
intro 3633
mp 3332 1469 3634
intro 3635
dne 3636
mp 3226 3631 3637
intro 3638
mp 3331 1469 1469
intro 3640
intro 3641
mp 3332 1469 3642
intro 3643
dne 3644
mp 3331 3639 3645
intro 3646
mp 3333 3647 1469
mp 132 1469 3648
intro 3649
gen 3650
mp 3335 3420 3651
intro 3652
dne 3653
intro 3654
mp 3228 1469 3634
intro 3656
dne 3657
mp 3226 3655 3658
intro 3659
mp 3228 1469 3050
intro 3661
dne 3662
mp 1329 3660 3663
intro 3664
mp 3229 3665 1469
mp 117 1469 3666
intro 3667
gen 3668
mp 3231 3317 3669
intro 3670
dne 3671
intro 3672
intro 3673
gen 3674
gen 3675
intro 3676
gen 3677
mp 3142 3224 3678
intro 3679
gen 3680
gen 3681
mp 1401 3074 3682
intro 3683
imp 1359 89
imp 1363 89
imp 3686 421
spec 896 17 1469
spec 3687 5 3688
= 619 127
imp 3690 89
all 3691
imp 3692 89
spec 181 112 1469
= 1334 17
imp 3695 89
all 3696
imp 3697 89
= 1334 5
imp 3699 89
all 3700
imp 3701 89
imp 108 3702
imp 3698 3703
= 1591 17
imp 3705 89
all 3706
imp 3707 89
= 1591 5
imp 3709 89
all 3710
imp 3711 89
imp 108 3712
imp 3708 3713
all 3714
spec 125 356 1469
spec 3715 1 3716
spec 3704 112 3717
= 619 112
imp 3719 89
all 3720
imp 3721 89
imp 2420 3702
imp 3722 3723
imp 2557 3724
imp 1263 3725
imp 1586 3726
imp 2456 3712
imp 3698 3728
imp 2591 3729
imp 1628 3730
imp 1616 3731
all 3732
= 1668 5
imp 3734 89
all 3735
imp 3736 89
imp 1554 3737
imp 1359 3738
imp 2626 3739
imp 1727 3740
imp 1715 3741
all 3742
all 3743
imp 1898 1363
imp 1359 3745
imp 2654 3746
imp 417 3747
imp 1814 3748
all 3749
all 3750
all 3751
spec 1372 127 1469
spec 3752 112 3753
spec 3744 17 3754
spec 3733 5 3755
spec 3727 1 3756
mp 1276 3757 1469
spec 3010 1 3011
spec 3009 112 3759
imp 2420 302
imp 2456 302
all 3762
spec 1258 127 1469
spec 3007 127 3012
mp 3001 3765 3014
mp 1276 3766 1469
mp 1263 3764 3767
spec 3763 5 3768
spec 3761 1 3769
mp 1151 3770 1469
mp 302 3760 3771
mp 421 3772 1469
mp 417 3758 3773
mp 1355 3774 1469
mp 1359 3775 1469
mp 1151 3776 1469
mp 1363 3718 3777
mp 421 3778 1469
mp 3693 3694 3779
intro 3780
mp 3685 3689 3781
intro 3782
intro 3783
intro 3784
intro 3785
gen 3786
gen 3787
gen 3788
gen 3789
gen 3790
mp 1382 3684 3791
intro 3792
= 3464 17
imp 3794 89
all 3795
imp 3796 89
= 1591 3421
imp 3798 89
all 3799
imp 3800 89
imp 3480 3712
imp 3801 3802
= 1668 17
imp 3804 89
all 3805
imp 3806 89
imp 108 3737
imp 3807 3808
all 3809
spec 125 618 1469
spec 3810 3225 3811
spec 3803 5 3812
mp 1338 3813 1469
s 3431
+ 3815 1
= 3816 3241
imp 3817 89
all 3818
imp 3819 89
+ 3246 3431
= 17 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
imp 3828 89
imp 3238 3829
imp 3830 89
imp 3831 89
imp 232 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
= 1334 127
imp 3841 89
all 3842
imp 3843 89
imp 3366 1507
all 3845
all 3846
s 3483
+ 3848 1
= 3849 3372
imp 3850 89
all 3851
imp 3852 89
+ 3377 3483
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 89
imp 3847 3862
imp 3863 89
imp 3864 89
imp 232 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 1521 3480
imp 3873 3874
imp 3844 3875
imp 1727 3876
= 1591 252
imp 3878 89
all 3879
imp 3880 89
s 1286
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 1540
all 3887
all 3888
s 1752
* 3890 5
s 3891
= 619 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 127
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 232 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 1663 108
imp 3917 3918
imp 3881 3919
imp 1826 3920
all 3921
= 1668 112
imp 3923 89
all 3924
imp 3925 89
s 1491
= 169 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 1748
all 3932
all 3933
s 1862
* 3935 5
s 3936
= 619 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 127
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 89
imp 3934 3951
imp 3952 89
imp 3953 89
imp 232 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 2966
imp 3926 3963
imp 2939 3964
all 3965
all 3966
spec 2992 356 2993
spec 3967 17 3968
spec 3922 3225 3969
spec 3877 5 3970
mp 1628 3971 3016
mp 3722 3972 1469
* 112 780
s 3974
+ 3975 1
= 3976 3372
imp 3977 89
all 3978
imp 3979 89
+ 3377 3974
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 3847 3989
imp 3990 89
imp 3991 89
imp 232 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 1703 4000
imp 850 1540
all 4002
all 4003
* 112 1286
s 4005
+ 4006 1
= 4007 859
imp 4008 89
all 4009
imp 4010 89
+ 864 4005
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
imp 4019 89
imp 4004 4020
imp 4021 89
imp 4022 89
imp 232 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 1554 4031
all 4032
spec 887 252 1469
spec 4033 112 4034
spec 4001 1 4035
mp 1329 4036 1469
mp 3840 3973 4037
mp 2870 4038 1469
mp 3797 3814 4039
intro 4040
mp 1338 4041 3029
intro 4042
mp 1333 4043 3037
intro 4044
mp 1341 4045 3045
intro 4046
mp 1329 4047 3053
intro 4048
mp 1344 4049 1469
mp 3698 1469 4050
intro 4051
gen 4052
mp 1346 2859 4053
intro 4054
dne 4055
intro 4056
intro 4057
intro 4058
intro 4059
intro 4060
gen 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 1373 3793 4066
intro 4067
= 311 5
imp 4069 89
all 4070
imp 4071 89
imp 192 121
imp 4072 4073
spec 973 5 1469
spec 4074 1 4075
imp 3320 2017
imp 4077 89
imp 4078 89
imp 232 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 1329 4072
imp 4087 4088
imp 1707 4089
= 1575 252
imp 4091 89
all 4092
imp 4093 89
imp 3400 2046
imp 4095 89
imp 4096 89
imp 232 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 1703 970
imp 4105 4106
imp 4094 4107
all 4108
= 1617 112
imp 4110 89
all 4111
imp 4112 89
imp 3597 3583
imp 4114 89
imp 4115 89
imp 232 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 3303 970
imp 4124 4125
imp 4113 4126
all 4127
all 4128
imp 2602 1221
imp 4130 89
imp 4131 89
imp 232 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2965 970
imp 4140 4141
imp 132 4142
all 4143
all 4144
all 4145
spec 1253 127 1469
spec 4146 112 4147
spec 4129 17 4148
spec 4109 5 4149
spec 4090 1 4150
mp 132 4151 1469
mp 1232 4152 1469
mp 1246 4153 1469
mp 970 4076 4154
imp 302 2370
spec 189 0 1469
spec 4156 1 4157
imp 1329 302
mp 1263 3764 1469
spec 3763 17 4160
spec 4159 1 4161
mp 1246 4162 1469
mp 302 4158 4163
subst 2688 1 0 1469 2806
mp 2369 4164 4165
intro 4166
mp 192 4155 4167
intro 4168
intro 4169
intro 4170
intro 4171
gen 4172
gen 4173
gen 4174
gen 4175
gen 4176
mp 1272 4068 4177
intro 4178
imp 1045 302
all 4180
imp 1256 4181
all 4182
imp 1017 302
all 4184
ind 1256
imp 3183 1018
spec 1020 5 1469
spec 4187 1 4188
mp 1017 4189 1469
subst 2688 1 51 4190 2806
spec 92 51 1469
subst 302 51 1 4191 4192
intro 4193
gen 4194
mp 4185 4186 4195
imp 1205 1318
imp 4197 89
imp 4198 89
imp 232 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
* 1 127
= 5 4208
imp 4209 89
imp 4207 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 3136 4215
imp 850 1137
all 4217
all 4218
imp 4219 1034
imp 4220 89
imp 4221 89
imp 232 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
= 5 3225
imp 4231 89
imp 2420 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4230 4237
all 4238
spec 1090 17 1469
spec 4239 5 4240
spec 4216 1 4241
mp 1045 4242 1469
mp 1081 1469 1469
intro 4244
intro 4245
mp 1083 1469 4246
intro 4247
dne 4248
subst 2404 5 1080 4249 2506
spec 309 1 1469
spec 308 112 4251
imp 4207 302
spec 4253 1 1469
mp 1079 1469 1469
intro 4255
intro 4256
mp 1083 1469 4257
intro 4258
dne 4259
mp 1079 4254 4260
mp 302 4252 4261
mp 417 4262 1469
subst 302 1080 5 4250 4263
mp 298 1469 4264
intro 4265
gen 4266
mp 1086 4243 4267
intro 4268
dne 4269
intro 4270
gen 4271
intro 4272
gen 4273
mp 4183 4196 4274
intro 4275
gen 4276
mp 1259 4179 4277
intro 4278
imp 2456 89
all 4280
spec 1557 1 1558
* 127 1
= 4283 112
imp 4284 89
all 4285
imp 4286 89
* 252 1
= 4288 5
imp 4289 89
all 4290
imp 4291 89
* 569 112
s 4293
+ 4294 1
= 4295 1638
imp 4296 89
all 4297
imp 4298 89
+ 1643 4293
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 89
imp 1692 4308
imp 4309 89
imp 4310 89
imp 232 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
* 576 127
s 4320
+ 4321 1
= 4322 1754
imp 4323 89
all 4324
imp 4325 89
+ 1759 4320
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 2033 4335
imp 4336 89
imp 4337 89
imp 232 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
* 127 5
= 4347 1
imp 2578 4348
imp 4346 4349
imp 3570 2206
imp 4351 89
imp 4352 89
imp 232 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 104
imp 3594 4362
all 4363
imp 2088 104
imp 2111 4365
all 4366
all 4367
spec 1120 569 1469
spec 4368 127 4369
spec 4364 311 4370
spec 4350 17 4371
imp 568 1540
all 4373
all 4374
= 4322 2724
imp 4376 89
all 4377
imp 4378 89
+ 2729 4320
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
imp 4387 89
imp 4375 4388
imp 4389 89
imp 4390 89
imp 232 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
+ 1491 576
= 169 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 1540
all 4405
all 4406
* 576 112
s 4408
+ 4409 1
+ 780 252
s 4411
* 4412 5
s 4413
= 4410 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 4408
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 89
imp 4407 4428
imp 4429 89
imp 4430 89
imp 232 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 3303 4439
+ 1524 569
= 169 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 1748
all 4446
all 4447
* 747 112
s 4449
+ 4450 1
+ 1286 127
s 4452
* 4453 5
s 4454
= 4451 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 4449
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4468 89
imp 4448 4469
imp 4470 89
imp 4471 89
imp 232 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 1898 4480
all 4481
= 1591 1754
imp 4483 89
all 4484
imp 4485 89
+ 1759 569
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
imp 3400 4495
imp 4496 89
imp 4497 89
imp 232 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
+ 1732 569
= 169 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 1843
all 4512
all 4513
+ 1491 127
s 4515
* 4516 5
s 4517
= 1162 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 1160
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4514 4532
imp 4533 89
imp 4534 89
imp 232 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 1980 4543
all 4544
all 4545
imp 3608 4546
imp 1156 1931
all 4548
all 4549
imp 4550 1180
imp 4551 89
imp 4552 89
imp 232 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 2350 4561
all 4562
all 4563
imp 1898 4564
all 4565
spec 1197 569 1469
spec 4566 252 4567
spec 4547 112 4568
mp 4506 4569 1469
spec 4482 5 4570
spec 4440 1 4571
mp 2456 4572 1469
subst 4399 532 127 1469 4573
mp 4319 4372 4574
mp 2028 4575 1469
= 311 311
= 4283 4347
imp 4578 89
spec 4579 1 1469
refl 311
law 4581
mp 4577 4580 4582
intro 4583
subst 4292 311 17 4576 4584
mp 4287 1469 4585
intro 4586
gen 4587
mp 4281 4282 4588
intro 4589
dne 4590
mp 315 1469 4591
intro 4592
gen 4593
mp 131 1469 4594
intro 4595
dne 4596
intro 4597
intro 4598
intro 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
mp 1254 4279 4605
intro 4606
+ 747 846
= 169 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 1137
all 4613
all 4614
+ 569 618
s 4616
* 4617 5
s 4618
= 1162 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 1160
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 4632 89
imp 4615 4633
imp 4634 89
imp 4635 89
imp 232 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4230 4644
all 4645
imp 1193 4646
all 4647
+ 576 0
= 169 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 924
all 4654
all 4655
* 127 112
s 4657
+ 4658 1
+ 252 0
s 4660
* 4661 5
s 4662
= 4659 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 4657
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 89
imp 4656 4677
imp 4678 89
imp 4679 89
imp 232 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 3209 4688
all 4689
ind 1193
+ 747 0
= 169 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 1137
all 4697
all 4698
+ 569 0
s 4700
* 4701 5
s 4702
= 722 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 112
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
imp 4716 89
imp 4699 4717
imp 4718 89
imp 4719 89
imp 232 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
= 1 69
= 70 17
spec 3193 1 3194
mp 3209 4731 1469
subst 2688 1 51 4732 2806
spec 53 5 1469
subst 4730 51 1 4733 4734
refl 59
law 4736
subst 4729 59 5 4735 4737
imp 568 1137
all 4739
all 4740
= 1334 2724
imp 4742 89
all 4743
imp 4744 89
+ 2729 252
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4745 4751
imp 4752 89
imp 4753 89
imp 4741 4754
imp 4755 89
imp 4756 89
imp 232 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
+ 17 0
+ 112 0
= 1 4767
add0 17
law 4769
refl 4766
law 4771
subst 4768 4766 17 4770 4772
subst 4765 17 4766 4773 1469
subst 4728 5 59 4738 4774
intro 4775
gen 4776
mp 4690 4691 4777
imp 3078 1302
all 4779
all 4780
imp 4781 3125
imp 4782 89
imp 4783 89
imp 232 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 1521 3269
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4792 4797
spec 3313 5 3314
spec 4798 1 4799
mp 4230 4800 1469
+ 780 1636
= 169 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 1302
all 4807
all 4808
* 569 127
s 4810
+ 4811 1
+ 576 620
s 4813
* 4814 5
s 4815
= 4812 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 4810
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
imp 4829 89
imp 4809 4830
imp 4831 89
imp 4832 89
imp 232 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
+ 1286 1752
= 169 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 1507
all 4847
all 4848
s 4608
* 4850 5
s 4851
= 722 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 112
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4865 89
imp 4849 4866
imp 4867 89
imp 4868 89
imp 232 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
* 311 252
* 4347 569
= 4879 1
* 112 3225
* 127 975
= 4882 4283
subst 2404 5 3225 1469 2506
refl 4881
law 4885
subst 4883 3225 5 4884 4886
* 1 854
= 1 4882
= 4882 1
* 1080 252
* 939 1
* 5 4283
= 4892 4893
spec 86 1 1469
spec 85 112 4895
spec 4894 252 4896
= 4879 3267
= 4283 4208
spec 66 112 1469
spec 4899 1 4900
refl 4878
law 4902
subst 4898 311 1080 4901 4903
= 1 4879
* 4347 1
* 127 59
= 4906 4907
* 252 5
* 4909 1
* 252 59
= 4910 4911
all 4912
spec 86 112 1469
spec 4913 1 4914
spec 4908 252 4915
subst 4905 4878 4881 4916 4903
subst 4890 4878 4891 4904 4917
subst 4890 4891 4888 4897 4918
subst 4889 4881 4888 4919 4886
subst 4880 4891 4888 4897 4904
subst 4880 4888 4881 4920 4921
subst 4880 4881 148 4887 4922
imp 568 1507
all 4924
all 4925
* 4320 780
s 4927
+ 4928 1
= 4929 2724
imp 4930 89
all 4931
imp 4932 89
+ 2729 4927
= 17 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 89
imp 4926 4942
imp 4943 89
imp 4944 89
imp 232 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
s 133
+ 127 168
+ 252 112
s 4956
= 4957 1
+ 17 127
+ 51 4959
+ 252 356
= 1 4961
= 4961 1
+ 51 17
+ 127 4964
+ 51 112
+ 252 4966
= 4967 1
+ 51 133
+ 51 4956
= 4970 289
+ 1 252
= 1277 4972
spec 15 127 1469
spec 4973 17 4974
refl 4969
law 4976
subst 4971 133 4959 4975 4977
+ 252 289
+ 51 1277
= 4979 4980
+ 569 8
+ 5 1575
= 4982 4983
all 4984
spec 34 127 1469
spec 4985 51 4986
spec 4981 17 4987
subst 4968 4969 4960 4978 4988
= 4961 1277
= 356 1
+ 17 51
+ 1 112
= 113 4993
spec 15 17 1469
spec 4994 51 4995
+ 112 51
= 1 4997
= 4997 1
s 4766
s 4767
= 5001 193
refl 5000
law 5003
subst 5002 4766 17 4770 5004
addS 17 0
law 5006
subst 4999 5000 168 5005 5007
refl 4992
law 5009
subst 4998 4992 168 5008 5010
subst 4991 4992 4964 4996 5011
refl 4955
law 5013
subst 4990 168 4964 5012 5014
subst 4963 4965 4960 4989 5015
subst 4962 4955 4960 5016 5014
+ 4959 51
+ 112 252
+ 5019 51
= 5020 1
+ 51 127
+ 17 5022
+ 112 289
+ 51 113
= 5024 5025
+ 127 8
+ 5 128
= 5027 5028
all 5029
spec 34 17 1469
spec 5030 51 5031
spec 5026 127 5032
+ 127 51
+ 17 5034
+ 252 51
+ 112 5036
= 5037 113
spec 4973 51 4974
refl 5035
law 5040
subst 5038 5034 5022 5039 5041
+ 5019 1
+ 112 1277
= 5043 5044
+ 127 5
+ 5046 1
= 5047 5027
all 5048
spec 23 17 1469
spec 5049 127 5050
spec 5045 51 5051
subst 5021 5035 5023 5042 5052
subst 5021 5023 4960 5033 5053
s 4959
= 1 5020
+ 4959 0
s 5057
+ 5019 0
s 5059
= 5060 193
add0 4959
law 5062
refl 5058
law 5064
subst 5061 5057 4959 5063 5065
addS 4959 0
law 5067
subst 5021 5058 5055 5066 5068
refl 5018
law 5070
subst 5056 5018 5055 5069 5071
= 4957 193
refl 4954
law 5074
subst 5073 133 4959 4975 5075
subst 4958 5055 5018 5072 5076
subst 4958 5018 4960 5054 5077
subst 4958 4960 4955 5017 5078
+ 780 576
= 169 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 1302
all 5085
all 5086
+ 576 252
s 5088
* 5089 5
s 5090
= 4295 5091
imp 5092 89
all 5093
imp 5094 89
* 1 5091
+ 5096 4293
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5095 5102
imp 5103 89
imp 5104 89
imp 5087 5105
imp 5106 89
imp 5107 89
imp 232 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
+ 1286 747
= 169 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 1507
all 5122
all 5123
s 1152
* 5125 5
s 5126
= 722 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 112
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 5124 5141
imp 5142 89
imp 5143 89
imp 232 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
s 5117
= 169 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 1507
all 5158
all 5159
s 5125
* 5161 5
s 5162
= 3976 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 3974
= 17 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
imp 5176 89
imp 5160 5177
imp 5178 89
imp 5179 89
imp 232 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5152 5188
spec 4033 133 4034
spec 5189 311 5190
= 4410 5127
imp 5192 89
all 5193
imp 5194 89
+ 5132 4408
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
imp 5203 89
imp 5124 5204
imp 5205 89
imp 5206 89
imp 232 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 1521 5215
spec 5216 1 1469
mp 2420 5217 1469
mp 5116 5191 5218
subst 4953 4954 4955 5079 5219
subst 4877 4878 148 4923 5220
intro 5221
mp 4231 1469 1469
intro 5223
intro 5224
mp 4233 1469 5225
intro 5226
dne 5227
mp 4231 5222 5228
intro 5229
mp 2420 1469 1469
intro 5231
intro 5232
mp 4233 1469 5233
intro 5234
dne 5235
mp 2420 5230 5236
intro 5237
mp 4234 5238 1469
mp 4841 1469 5239
intro 5240
gen 5241
mp 4236 4801 5242
intro 5243
dne 5244
intro 5245
gen 5246
intro 5247
gen 5248
mp 4648 4778 5249
intro 5250
gen 5251
gen 5252
gen 5253
mp 1198 4607 5254
intro 5255
imp 3112 3098
imp 5257 89
imp 5258 89
imp 232 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 3136 104
imp 5267 5268
all 5269
all 5270
imp 1119 5271
all 5272
imp 3172 3158
imp 5274 89
imp 5275 89
imp 232 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 3183 104
imp 5284 5285
all 5286
all 5287
ind 1119
spec 3210 5 3211
mp 5284 5290 1469
subst 3189 51 1 3214 5291
intro 5292
intro 5293
gen 5294
gen 5295
mp 5288 5289 5296
= 17 4208
imp 5298 89
imp 4207 5299
imp 5300 89
imp 5301 89
all 5302
imp 3338 3255
imp 5304 89
imp 5305 89
imp 232 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 3331 4232
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5314 5319
imp 850 1302
all 5321
all 5322
imp 5323 1034
imp 5324 89
imp 5325 89
imp 232 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 1049 1507
all 5335
all 5336
imp 5337 1068
imp 5338 89
imp 5339 89
imp 232 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 3269
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5334 5353
all 5354
spec 1090 112 1469
spec 5355 17 5356
spec 5320 5 5357
mp 5267 5358 1469
= 112 17
* 17 569
= 5361 1
subst 3624 17 3225 3637 3626
= 5361 3267
imp 3320 2919
imp 5365 89
imp 5366 89
imp 232 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 3400 3554
imp 5376 89
imp 5377 89
imp 232 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 3411 3189
imp 5386 5387
imp 3608 104
imp 4124 5389
all 5390
spec 5391 5 1469
spec 5388 1 5392
= 112 253
imp 5394 89
imp 5375 5395
mp 5375 1469 1469
intro 5397
intro 5398
mp 5396 1469 5399
intro 5400
dne 5401
mp 5375 5393 5402
mp 3331 5403 3645
refl 253
law 5405
subst 5364 5 1 5404 5406
subst 5362 3225 17 5363 5407
mp 5394 1469 1469
intro 5409
intro 5410
mp 5396 1469 5411
intro 5412
dne 5413
subst 3458 253 17 5408 5414
mp 5360 1469 5415
intro 5416
gen 5417
mp 3335 3420 5418
intro 5419
dne 5420
mp 37 1469 5421
intro 5422
gen 5423
mp 5303 5359 5424
intro 5425
dne 5426
intro 5427
intro 5428
gen 5429
gen 5430
intro 5431
gen 5432
mp 5273 5297 5433
gen 5434
mp 1121 5256 5435
intro 5436
imp 5303 89
= 112 3225
imp 5439 89
imp 3331 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
* 620 17
s 5446
= 7 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 5
= 112 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
all 5461
= 252 244
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 242 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
all 5472
spec 393 5 1469
spec 5473 1 5474
spec 391 112 5475
= 127 3267
imp 5477 89
imp 3411 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
spec 5481 1 1469
= 127 225
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 223 5489
imp 5490 89
= 569 244
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 242 5496
imp 5497 89
= 569 1129
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 1128 5503
imp 5504 89
imp 5498 5505
imp 1202 5506
all 5507
all 5508
= 169 1207
imp 5510 89
all 5511
imp 5512 89
+ 1212 17
= 127 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 5509 5522
imp 5523 89
imp 5524 89
imp 5491 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
spec 3329 17 1469
* 51 17
s 5532
= 217 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 51
= 112 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
* 256 127
s 5547
= 911 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 909
= 252 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
imp 804 5561
imp 1049 5562
all 5563
all 5564
imp 5565 5461
imp 5566 89
imp 5567 89
imp 5546 5568
imp 5569 89
spec 5528 5 1469
mp 5546 1469 1469
= 722 1752
imp 5573 89
all 5574
imp 5575 89
= 7 441
imp 5577 89
all 5578
imp 5579 89
* 1 441
+ 5581 5
= 569 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
s 356
* 5590 252
s 5591
= 1124 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 1122
= 569 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
imp 5589 5605
imp 5576 5606
* 256 569
s 5608
= 1289 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 1287
= 576 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 585 5622
imp 3366 5623
all 5624
spec 5625 5 1469
spec 5607 1 5626
= 1617 1636
imp 5628 89
all 5629
imp 5630 89
= 722 747
imp 5632 89
all 5633
imp 5634 89
= 722 5
imp 5636 89
all 5637
imp 5638 89
imp 3506 5639
imp 5635 5640
= 619 17
imp 5642 89
all 5643
imp 5644 89
imp 108 1363
imp 5645 5646
all 5647
spec 125 6 1469
spec 5648 569 5649
spec 5641 846 5650
mp 1049 5651 1469
spec 102 569 1469
mp 5631 5652 5653
mp 3078 5627 5654
mp 804 5655 1469
intro 5656
intro 5657
gen 5658
gen 5659
mp 5565 1469 5660
mp 5460 5661 1469
intro 5662
mp 5567 5572 5663
intro 5664
mp 5570 5571 5665
intro 5666
mp 5530 5531 5667
intro 5668
mp 3331 1469 5669
* 3082 17
s 5671
= 977 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 975
= 112 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
= 619 5672
imp 5686 89
all 5687
imp 5688 89
+ 5677 127
= 112 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
* 3239 112
s 5698
= 1334 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 252
= 127 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
= 7 5699
imp 5713 89
all 5714
imp 5715 89
+ 5704 5
= 127 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5724 3458
imp 5712 5725
* 3370 127
s 5727
= 169 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 17
= 252 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
= 7 5728
imp 5742 89
all 5743
imp 5744 89
+ 5733 5
= 252 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5753 104
imp 5741 5754
all 5755
= 169 441
imp 5757 89
all 5758
imp 5759 89
+ 5581 17
= 569 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5760 5766
imp 5767 89
imp 5589 104
imp 5768 5769
all 5770
all 5771
= 576 519
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 517 5777
imp 5778 89
= 576 674
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 673 5784
imp 5785 89
imp 5786 104
imp 5779 5787
all 5788
all 5789
all 5790
spec 687 17 1469
spec 5791 5 5792
spec 5772 618 5793
spec 5756 112 5794
spec 5726 3225 5795
mp 5697 5796 1469
= 1334 620
imp 5798 89
all 5799
imp 5800 89
= 1591 846
imp 5802 89
all 5803
imp 5804 89
* 846 112
s 5806
= 7 5807
imp 5808 89
all 5809
imp 5810 89
* 1 5807
+ 5812 5
= 127 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5811 5818
imp 5819 89
= 817 5699
imp 5821 89
all 5822
imp 5823 89
+ 5704 815
= 127 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5820 5832
imp 5805 5833
imp 3078 5562
all 5835
spec 5836 127 1469
spec 5834 1 5837
spec 92 618 1469
mp 5801 5838 5839
mp 5460 5840 1469
mp 5685 5797 5841
mp 5439 5670 5842
intro 5843
mp 5442 5484 5844
intro 5845
mp 5483 1469 5846
intro 5847
gen 5848
mp 5462 5476 5849
intro 5850
dne 5851
intro 5852
mp 1033 1469 1469
intro 5854
intro 5855
mp 1035 1469 5856
intro 5857
dne 5858
mp 1033 5853 5859
intro 5860
mp 853 1469 1469
intro 5862
intro 5863
mp 1035 1469 5864
intro 5865
dne 5866
mp 853 5861 5867
intro 5868
mp 1036 1469 1469
intro 5870
intro 5871
mp 1038 1469 5872
intro 5873
dne 5874
mp 1036 5869 5875
intro 5876
mp 232 1469 1469
intro 5878
intro 5879
mp 1038 1469 5880
intro 5881
dne 5882
mp 232 5877 5883
intro 5884
mp 1039 5885 1469
mp 5445 1469 5886
intro 5887
gen 5888
mp 1041 1469 5889
intro 5890
dne 5891
mp 5438 1469 5892
intro 5893
gen 5894
mp 1044 1469 5895
intro 5896
dne 5897
intro 5898
gen 5899
gen 5900
gen 5901
mp 1091 5437 5902
intro 5903
= 5 51
= 17 51
= 619 5533
imp 5907 89
all 5908
imp 5909 89
+ 5538 127
= 112 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
= 7 5533
imp 5919 89
all 5920
imp 5921 89
+ 5538 5
= 112 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
= 112 1
imp 5930 5931
imp 5918 5932
* 51 112
s 5934
= 169 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 17
= 127 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
= 7 5935
imp 5949 89
all 5950
imp 5951 89
+ 5940 5
= 127 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 104
imp 5948 5961
all 5962
= 569 519
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 517 5968
imp 5969 89
= 569 674
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 673 5975
imp 5976 89
imp 5977 104
imp 5970 5978
all 5979
all 5980
all 5981
spec 687 5 1469
spec 5982 1 5983
spec 685 0 5984
spec 5963 17 5985
spec 5933 51 5986
mp 1005 5987 1469
mp 232 5988 1469
intro 5989
mp 1005 1469 1469
intro 5991
intro 5992
mp 1007 1469 5993
intro 5994
dne 5995
mp 1005 5990 5996
intro 5997
mp 993 1469 1469
intro 5999
intro 6000
mp 1007 1469 6001
intro 6002
dne 6003
mp 993 5998 6004
intro 6005
mp 1008 1469 1469
intro 6007
intro 6008
mp 1010 1469 6009
intro 6010
dne 6011
mp 1008 6006 6012
intro 6013
mp 1010 1469 5880
intro 6015
dne 6016
mp 232 6014 6017
intro 6018
mp 1011 6019 1469
mp 5906 1469 6020
intro 6021
gen 6022
mp 1013 1469 6023
intro 6024
dne 6025
mp 5905 1469 6026
intro 6027
gen 6028
mp 1016 1469 6029
intro 6030
dne 6031
intro 6032
gen 6033
gen 6034
mp 1021 5904 6035
intro 6036
+ 148 1
= 6038 17
imp 6039 89
all 6040
imp 6041 89
= 113 148
imp 6043 89
all 6044
imp 6045 89
= 128 146
imp 6047 89
all 6048
imp 6049 89
= 147 5
imp 6051 89
all 6052
imp 6053 89
imp 6054 692
imp 6050 6055
= 1277 17
imp 6057 89
all 6058
imp 6059 89
imp 108 3444
imp 6060 6061
all 6062
spec 125 17 1469
spec 6063 70 6064
spec 6056 5 6065
= 128 4347
imp 6067 89
all 6068
imp 6069 89
imp 302 6070
spec 332 17 1469
spec 6071 1 6072
spec 2372 1 2373
mp 97 6074 2508
subst 191 0 1 1469 2378
mp 191 1469 6076
intro 6077
mp 2370 6075 6078
mp 302 6073 6079
mp 6046 6066 6080
= 148 1
imp 6082 6054
spec 110 70 1469
spec 6083 5 6084
mp 967 6085 1469
mp 6042 6081 6086
intro 6087
* 17 0
mul0 17
law 6090
= 148 311
refl 70
law 6093
subst 6092 1 0 1469 6094
subst 6082 6089 0 6091 6095
= 1 148
subst 6097 70 5 1469 6094
subst 3189 70 0 6096 6098
mp 907 1469 6099
intro 6100
mp 192 6088 6101
mp 117 1469 6102
intro 6103
gen 6104
mp 969 1469 6105
intro 6106
dne 6107
intro 6108
intro 6109
gen 6110
gen 6111
mp 974 6037 6112
intro 6113
mp 957 1469 1469
intro 6115
intro 6116
mp 959 1469 6117
intro 6118
dne 6119
mp 954 1469 1469
intro 6121
intro 6122
mp 956 6120 6123
intro 6124
dne 6125
mp 901 6126 1469
mp 298 6127 1469
intro 6128
intro 6129
intro 6130
gen 6131
gen 6132
gen 6133
mp 966 6114 6134
intro 6135
imp 204 89
spec 616 1 1469
spec 615 5 6138
mp 6137 6139 1469
mp 186 1469 6140
intro 6141
dne 6142
intro 6143
gen 6144
gen 6145
mp 897 6136 6146
intro 6147
imp 1045 89
all 6149
imp 6150 89
imp 891 6151
all 6152
imp 1017 89
all 6154
imp 6155 89
ind 891
spec 6154 51 1469
spec 287 1 1469
mp 287 6158 6159
intro 6160
mp 6156 6157 6161
imp 3136 89
all 6163
imp 6164 89
* 1 17
spec 6163 6166 1469
* 112 569
s 6168
+ 6169 1
= 6170 3084
imp 6171 89
all 6172
imp 6173 89
+ 3089 6168
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 89
imp 3112 6183
imp 6184 89
imp 6185 89
imp 232 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 1079 6194
* 112 576
s 6196
+ 6197 1
= 6198 859
imp 6199 89
all 6200
imp 6201 89
+ 864 6196
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 4219 6211
imp 6212 89
imp 6213 89
imp 232 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 1151 6222
all 6223
spec 887 17 1469
spec 6224 5 6225
spec 6195 1 6226
mp 845 6227 1469
mp 884 6167 6228
intro 6229
mp 6165 1469 6230
intro 6231
gen 6232
mp 890 1469 6233
intro 6234
dne 6235
intro 6236
gen 6237
mp 6153 6162 6238
gen 6239
mp 893 6148 6240
intro 6241
* 127 569
s 6243
+ 6244 1
= 6245 3084
imp 6246 89
all 6247
imp 6248 89
+ 3089 6243
= 17 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6249 6255
imp 6256 89
imp 6257 89
imp 3112 6258
imp 6259 89
imp 6260 89
imp 232 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
* 252 576
s 6270
+ 6271 1
= 6272 3241
imp 6273 89
all 6274
imp 6275 89
+ 3246 6270
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
imp 6284 89
imp 3338 6285
imp 6286 89
imp 6287 89
imp 232 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 7 438
imp 6297 89
all 6298
imp 6299 89
* 1 438
+ 6301 5
= 569 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6309 251
imp 3235 6310
all 6311
all 6312
imp 6313 89
imp 6284 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 585 251
imp 3366 6322
all 6323
all 6324
imp 6325 89
imp 3385 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
* 17 127
= 780 749
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 746 6340
imp 6341 89
imp 6342 251
imp 740 6343
all 6344
all 6345
imp 6346 89
imp 736 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
all 6355
all 6356
spec 772 5 1469
spec 6357 1 6358
spec 770 356 6359
spec 6334 6335 6360
* 569 747
s 6362
+ 6363 1
= 6364 3372
imp 6365 89
all 6366
imp 6367 89
+ 3377 6362
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 3369 6377
imp 6378 89
imp 6379 89
imp 232 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 3886 1507
all 6389
all 6390
* 576 780
s 6392
+ 6393 1
= 6394 3892
imp 6395 89
all 6396
imp 6397 89
+ 3897 6392
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 89
imp 6391 6407
imp 6408 89
imp 6409 89
imp 232 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
= 112 225
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 223 6423
imp 6424 89
= 252 1294
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 1293 6430
imp 6431 89
imp 5469 6432
imp 3366 6433
all 6434
all 6435
= 112 6369
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6368 6441
imp 6442 89
imp 6443 89
imp 6436 6444
imp 6445 89
imp 6446 89
imp 6425 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
spec 6416 5 1469
spec 6450 1 1469
= 217 5935
imp 6455 89
all 6456
imp 6457 89
+ 5940 51
= 127 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
= 289 846
imp 6467 89
all 6468
imp 6469 89
= 289 1636
imp 6471 89
all 6472
imp 6473 89
* 51 127
s 6475
= 7 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 5
= 252 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6489 5930
imp 6474 6490
spec 6312 0 1469
spec 6491 51 6492
spec 293 252 1469
mp 6470 6493 6494
mp 6466 6495 1469
mp 232 1469 6496
= 5 576
imp 6498 89
* 256 252
s 6500
= 1124 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 1122
= 569 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
+ 256 1
= 6515 1752
imp 6516 89
all 6517
imp 6518 89
+ 5590 1
= 6520 1862
imp 6521 89
all 6522
imp 6523 89
* 5590 569
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 576 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
* 5590 127
s 6540
= 7 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 5
= 252 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 6539 6554
imp 6524 6555
* 1 747
imp 756 6309
imp 3886 6558
all 6559
spec 6560 6 1469
spec 6556 6557 6561
= 6520 6
imp 6563 89
all 6564
imp 6565 89
imp 5639 6566
spec 175 6 1469
spec 6567 576 6568
mp 1202 6569 1469
mp 6519 6562 6570
= 722 780
imp 6572 89
all 6573
imp 6574 89
* 356 569
s 6576
= 7 6577
imp 6578 89
all 6579
imp 6580 89
* 1 6577
+ 6582 5
= 576 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6581 6588
imp 6589 89
= 1289 6526
imp 6591 89
all 6592
imp 6593 89
+ 6531 1287
= 576 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 6590 6602
imp 6575 6603
* 256 576
s 6605
= 1494 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 1492
= 747 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
imp 756 6619
imp 1731 6620
all 6621
spec 6622 5 1469
spec 6604 1 6623
mp 1202 6624 1469
all 6560
imp 3931 790
all 6627
all 6628
= 722 1862
imp 6630 89
all 6631
imp 6632 89
imp 681 6590
imp 6633 6634
imp 6629 6635
s 1524
= 169 6637
imp 6638 89
all 6639
imp 6640 89
* 168 780
s 6642
= 7 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 5
= 1286 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
imp 6656 756
imp 6641 6657
all 6658
all 6659
imp 6309 756
imp 3886 6661
imp 6660 6662
all 6663
* 168 1286
s 6665
= 7 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 5
= 1491 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6679 789
imp 568 6680
all 6681
all 6682
imp 585 789
imp 797 6684
imp 6683 6685
all 6686
all 6687
* 168 1491
s 6689
= 7 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 5
= 1524 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 1286 578
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 575 6708
imp 6709 89
imp 6703 6710
imp 568 6711
all 6712
all 6713
= 747 700
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 698 6719
imp 6720 89
imp 6721 6656
imp 797 6722
imp 6714 6723
all 6724
all 6725
all 6726
* 168 1524
s 6728
= 7 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 5
= 1732 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
imp 6742 585
imp 568 6743
all 6744
all 6745
imp 804 6679
imp 797 6747
imp 6746 6748
all 6749
all 6750
all 6751
all 6752
= 1827 782
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 779 6758
imp 6759 89
imp 6760 585
imp 568 6761
all 6762
all 6763
= 1524 578
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 575 6769
imp 6770 89
imp 804 6771
imp 797 6772
imp 6764 6773
all 6774
all 6775
all 6776
all 6777
all 6778
spec 813 252 1469
spec 6779 127 6780
spec 6753 112 6781
spec 6727 17 6782
spec 6688 1636 6783
spec 6664 5 6784
spec 6636 1 6785
mp 6626 6786 1469
mp 3235 6787 1469
mp 251 6788 1469
mp 6309 6625 6789
mp 6514 6571 6790
intro 6791
= 25 747
imp 6793 89
all 6794
imp 6795 89
imp 3189 89
imp 6797 5639
imp 121 6798
spec 210 5 1469
spec 6799 576 6800
= 722 6
imp 6802 89
all 6803
imp 6804 89
imp 6805 121
spec 325 5 1469
spec 6806 576 6807
mp 3235 6808 1469
mp 6796 6801 6809
mp 6499 6810 1469
mp 1202 6792 6811
mp 1136 1469 6812
intro 6813
* 17 1286
s 6815
+ 6816 1
s 6
* 6818 127
s 6819
= 6817 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 6815
= 252 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
subst 2404 5 576 1469 2506
* 3935 127
s 6835
= 1289 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 1287
= 252 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
* 1752 112
s 6850
= 7 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 5
= 127 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
= 1668 6851
imp 6865 89
all 6866
imp 6867 89
+ 6856 576
= 127 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6868 6874
imp 6875 89
* 1862 127
s 6877
= 1784 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 747
= 252 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
= 7 6878
imp 6892 89
all 6893
imp 6894 89
+ 6883 5
= 252 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
= 576 1
imp 6903 6904
imp 6891 6905
* 3882 252
s 6907
= 169 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 17
= 569 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
= 7 6908
imp 6922 89
all 6923
imp 6924 89
+ 6913 5
= 569 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 104
imp 6921 6934
all 6935
= 169 6577
imp 6937 89
all 6938
imp 6939 89
+ 6582 17
= 576 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6590 104
imp 6948 6949
all 6950
all 6951
= 747 519
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 517 6957
imp 6958 89
= 747 674
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 673 6964
imp 6965 89
imp 6966 104
imp 6959 6967
all 6968
all 6969
all 6970
spec 687 112 1469
spec 6971 17 6972
spec 6952 576 6973
spec 6936 569 6974
spec 6906 1 6975
* 1752 252
s 6977
= 1668 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 576
= 569 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
= 1784 1752
imp 6992 89
all 6993
imp 6994 89
= 1863 1862
imp 6996 89
all 6997
imp 6998 89
* 1862 569
s 7000
= 7 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 5
= 576 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
imp 7014 6903
imp 6999 7015
spec 6560 576 1469
spec 7016 569 7017
spec 92 1636 1469
mp 6995 7018 7019
mp 6991 7020 1469
mp 6876 6976 7021
= 169 482
imp 7023 89
all 7024
imp 7025 89
* 1 482
+ 7027 17
= 252 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
subst 7035 5 576 1469 1469
mp 6864 7022 7036
subst 6849 569 1 7037 1469
subst 6833 576 5 6834 7038
mp 1136 1469 7039
intro 7040
mp 6499 6814 7041
intro 7042
dne 7043
intro 7044
intro 7045
gen 7046
gen 7047
mp 3338 1469 7048
mp 6284 7049 1469
intro 7050
mp 6287 6497 7051
intro 7052
mp 6290 6454 7053
intro 7054
mp 6452 6453 7055
intro 7056
intro 7057
mp 6313 1469 1469
intro 7059
intro 7060
mp 6315 1469 7061
intro 7062
dne 7063
mp 6313 7058 7064
intro 7065
mp 6284 1469 1469
intro 7067
intro 7068
mp 6315 1469 7069
intro 7070
dne 7071
mp 6284 7066 7072
intro 7073
mp 6316 7074 1469
mp 6418 1469 7075
intro 7076
gen 7077
mp 6318 1469 7078
intro 7079
dne 7080
mp 6388 1469 7081
intro 7082
gen 7083
mp 6321 6361 7084
intro 7085
dne 7086
intro 7087
mp 736 1469 1469
intro 7089
intro 7090
mp 835 1469 7091
intro 7092
dne 7093
mp 736 7088 7094
intro 7095
mp 833 1469 1469
intro 7097
intro 7098
mp 835 1469 7099
intro 7100
dne 7101
mp 833 7096 7102
intro 7103
mp 836 1469 1469
intro 7105
intro 7106
mp 838 1469 7107
intro 7108
dne 7109
mp 836 7104 7110
intro 7111
mp 838 1469 5880
intro 7113
dne 7114
mp 232 7112 7115
intro 7116
mp 839 7117 1469
mp 6296 1469 7118
intro 7119
gen 7120
mp 841 1469 7121
intro 7122
dne 7123
mp 6269 1469 7124
intro 7125
gen 7126
mp 844 1469 7127
intro 7128
dne 7129
intro 7130
gen 7131
gen 7132
gen 7133
mp 888 6242 7134
intro 7135
* 356 576
s 7137
= 7 7138
imp 7139 89
all 7140
imp 7141 89
* 1 7138
+ 7143 5
= 747 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7142 7149
imp 7150 89
imp 7151 89
all 7152
imp 789 89
all 7154
imp 7155 89
= 1286 244
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 242 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
all 7166
spec 393 569 1469
spec 7167 252 7168
spec 7156 5 7169
= 169 7138
imp 7171 89
all 7172
imp 7173 89
+ 7143 17
= 747 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
* 618 747
s 7183
= 7 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 5
= 780 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
* 618 569
s 7198
= 169 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 17
= 576 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 7 7199
imp 7213 89
all 7214
imp 7215 89
+ 7204 5
= 576 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 104
imp 7212 7225
* 620 576
s 7227
= 169 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 17
= 747 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
= 7 7228
imp 7242 89
all 7243
imp 7244 89
+ 7233 5
= 747 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
imp 7253 104
imp 7241 7254
all 7255
* 356 747
s 7257
= 169 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 17
= 780 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
= 7 7258
imp 7272 89
all 7273
imp 7274 89
+ 7263 5
= 780 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 104
imp 7271 7284
all 7285
all 7286
= 1286 519
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 517 7292
imp 7293 89
= 1286 674
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 673 7299
imp 7300 89
imp 7301 104
imp 7294 7302
all 7303
all 7304
all 7305
spec 687 252 1469
spec 7306 127 7307
spec 7287 17 7308
spec 7256 1 7309
spec 7226 5 7310
= 722 127
imp 7312 89
all 7313
imp 7314 89
= 619 252
imp 7316 89
all 7317
imp 7318 89
imp 7197 7224
imp 7319 7320
imp 740 6657
all 7322
spec 7323 17 1469
spec 7321 1 7324
mp 7315 7325 1469
mp 7151 7326 1469
mp 5589 7311 7327
mp 5768 7328 1469
subst 7197 1 5 7329 1469
mp 7182 1469 7330
intro 7331
gen 7332
mp 7153 7170 7333
intro 7334
dne 7335
intro 7336
intro 7337
intro 7338
gen 7339
gen 7340
gen 7341
gen 7342
gen 7343
gen 7344
gen 7345
mp 814 7136 7346
intro 7347
imp 421 341
imp 302 7349
all 7350
+ 252 17
+ 7352 1
= 7353 5
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
imp 7360 89
imp 302 7361
imp 7362 89
imp 7363 89
all 7364
+ 569 112
+ 7366 1
= 7367 5
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 344 7372
imp 7373 89
imp 7374 89
imp 302 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
spec 354 113 1469
spec 7380 5 7381
imp 789 251
imp 1049 7383
all 7384
all 7385
imp 7386 89
imp 1103 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 756 707
imp 740 7396
all 7397
all 7398
imp 7399 89
all 7400
imp 1333 341
imp 302 7402
all 7403
imp 789 707
imp 1049 7405
all 7406
all 7407
imp 7408 89
all 7409
imp 7410 89
imp 2671 7411
imp 7404 7412
imp 302 7413
imp 6656 707
imp 568 7415
all 7416
all 7417
imp 7418 89
all 7419
imp 7420 89
imp 2100 7421
imp 344 7422
imp 302 7423
all 7424
= 1491 578
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 575 7430
imp 7431 89
imp 7432 707
imp 568 7433
all 7434
all 7435
imp 7436 89
all 7437
imp 7438 89
imp 3506 7439
imp 344 7440
imp 302 7441
all 7442
all 7443
spec 720 127 1469
spec 7444 112 7445
spec 7425 17 7446
spec 7414 1 7447
mp 302 7448 1469
mp 7351 7449 1469
= 1277 7352
imp 7451 89
all 7452
imp 7453 89
= 1575 7366
imp 7455 89
all 7456
imp 7457 89
imp 7371 2671
imp 7458 7459
= 1617 17
imp 7461 89
all 7462
imp 7463 89
imp 108 2100
imp 7464 7465
all 7466
spec 125 127 1469
spec 7467 5046 7468
spec 7460 1 7469
= 5046 5046
spec 7452 5 1469
refl 5046
law 7473
mp 7471 7472 7474
intro 7475
mp 7454 7470 7476
mp 7357 7477 1469
mp 3444 7450 7478
imp 6656 251
imp 1202 7480
all 7481
all 7482
imp 7483 89
imp 2886 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
* 620 112
s 7493
= 619 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 127
= 5 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
= 127 6302
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 6300 7512
imp 7513 89
= 112 6302
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 6300 7519
imp 7520 89
imp 7514 7521
imp 1049 7522
all 7523
all 7524
imp 7525 89
imp 7507 7526
imp 7527 89
imp 7528 89
all 7529
imp 1333 473
imp 302 7531
all 7532
imp 1590 554
imp 302 7534
all 7535
* 846 127
s 7537
= 169 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 17
= 5 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
= 252 578
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 575 7556
imp 7557 89
imp 7558 592
imp 1202 7559
all 7560
all 7561
imp 7562 89
imp 7551 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 337 7568
imp 7536 7569
imp 550 7570
imp 337 425
imp 302 7572
all 7573
= 5 5761
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 5760 7579
imp 7580 89
= 569 749
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 746 7586
imp 7587 89
= 112 749
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 746 7593
imp 7594 89
imp 7588 7595
imp 568 7596
all 7597
all 7598
imp 7599 89
imp 7581 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 421 7605
imp 7574 7606
imp 417 7607
all 7608
spec 608 1 1469
spec 607 5 7610
spec 7609 112 7611
spec 7571 17 7612
mp 298 7613 1469
mp 7533 7614 1469
= 7367 17
imp 7616 89
all 7617
imp 7618 89
= 113 7366
imp 7620 89
all 7621
imp 7622 89
+ 576 127
= 128 7624
imp 7625 89
all 7626
imp 7627 89
+ 7624 1
= 7629 5
imp 7630 89
all 7631
imp 7632 89
imp 7633 692
imp 7628 7634
spec 6063 7352 6064
spec 7635 5 7636
+ 17 252
= 7638 7352
spec 7621 252 1469
spec 4994 252 4995
mp 7639 7640 7641
intro 7642
mp 7623 7637 7643
mp 7619 7644 1469
mp 117 7615 7645
= 1591 1638
imp 7647 89
all 7648
imp 7649 89
+ 1643 569
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 6679 251
imp 1632 7659
all 7660
all 7661
imp 7662 89
imp 7658 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
spec 7669 1 1469
imp 789 7521
imp 1049 7673
all 7674
all 7675
imp 7676 89
imp 7507 7677
imp 7678 89
spec 7487 17 1469
mp 7507 1469 1469
= 252 6583
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 6581 7686
imp 7687 89
= 127 6583
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 6581 7693
imp 7694 89
imp 7688 7695
imp 5635 7696
= 252 749
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 746 7702
imp 7703 89
imp 7588 7704
imp 1632 7705
all 7706
spec 7707 5 1469
spec 7697 1 7708
mp 1049 7709 1469
* 356 780
s 7711
= 7 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 5
= 1286 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
imp 7725 7688
imp 5635 7726
imp 6679 7588
imp 1632 7728
all 7729
spec 7730 5 1469
spec 7727 1 7731
mp 1049 7732 1469
mp 789 7733 1469
mp 7514 7710 7734
intro 7735
intro 7736
gen 7737
gen 7738
mp 7676 7681 7739
intro 7740
mp 7679 7680 7741
intro 7742
mp 7489 7672 7743
intro 7744
intro 7745
mp 7525 1469 1469
intro 7747
intro 7748
mp 7527 1469 7749
intro 7750
dne 7751
mp 7525 7746 7752
intro 7753
intro 7681
intro 7755
mp 7527 1469 7756
intro 7757
dne 7758
mp 7507 7754 7759
intro 7760
mp 7528 7761 1469
mp 7671 1469 7762
intro 7763
gen 7764
mp 7530 7646 7765
intro 7766
dne 7767
mp 7492 1469 7768
intro 7769
gen 7770
mp 7401 7479 7771
intro 7772
dne 7773
intro 7774
mp 7357 1469 1469
intro 7776
intro 7777
mp 7359 1469 7778
intro 7779
dne 7780
mp 7357 7775 7781
intro 7782
mp 7351 1469 1469
intro 7784
intro 7785
mp 7359 1469 7786
intro 7787
dne 7788
mp 7351 7783 7789
intro 7790
mp 7360 1469 1469
intro 7792
intro 7793
mp 7362 1469 7794
intro 7795
dne 7796
mp 7360 7791 7797
intro 7798
mp 302 1469 1469
intro 7800
intro 7801
mp 7362 1469 7802
intro 7803
dne 7804
mp 302 7799 7805
intro 7806
mp 7363 7807 1469
mp 7395 1469 7808
intro 7809
gen 7810
mp 7365 7382 7811
intro 7812
dne 7813
gen 7814
gen 7815
gen 7816
gen 7817
mp 773 7348 7818
intro 7819
= 169 127
imp 7821 89
all 7822
imp 7823 89
imp 756 7521
imp 7824 7825
all 7826
all 7827
imp 7828 89
all 7829
imp 7830 89
imp 337 7831
all 7832
= 25 17
imp 7834 89
all 7835
imp 7836 89
spec 7832 5 1469
spec 92 5 1469
mp 7837 7838 7839
intro 7840
= 169 618
imp 7842 89
all 7843
imp 7844 89
imp 7845 7825
all 7846
all 7847
imp 7848 89
all 7849
imp 7850 89
imp 480 7851
imp 7832 7852
all 7853
= 2 17
imp 7855 89
all 7856
imp 7857 89
imp 236 708
all 7859
all 7860
imp 7861 89
all 7862
imp 7863 89
imp 7858 7864
ind 7832
= 0 244
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 242 7871
imp 7872 89
imp 6309 7873
imp 236 7874
all 7875
all 7876
spec 7862 0 1469
= 169 17
imp 7879 89
all 7880
imp 7881 89
spec 181 5 1469
= 722 0
imp 7884 89
all 7885
imp 7886 89
imp 97 5639
imp 7887 7888
spec 5648 0 5649
spec 7889 5 7890
mp 236 7891 1469
spec 97 5 1469
mp 7858 7892 7893
mp 7882 7883 7894
intro 7895
dne 7896
intro 7897
intro 7898
gen 7899
gen 7900
mp 7877 7878 7901
intro 7902
intro 7903
mp 7865 7866 7904
mp 337 1469 1469
= 169 620
imp 7907 89
all 7908
imp 7909 89
imp 789 592
imp 7910 7911
all 7912
all 7913
imp 7914 89
all 7915
imp 7916 89
imp 6590 89
all 7918
imp 756 89
all 7920
imp 7921 89
= 780 244
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 242 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
all 7932
spec 393 252 1469
spec 7933 127 7934
spec 7922 5 7935
imp 6656 7595
imp 850 7937
all 7938
all 7939
imp 7940 89
all 7941
imp 7942 89
* 618 252
s 7944
= 169 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 17
= 5 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
imp 7704 7595
imp 740 7959
all 7960
all 7961
imp 7962 89
imp 7958 7963
imp 7964 89
imp 7965 89
all 7966
= 59 569
imp 7968 89
all 7969
imp 7970 89
imp 1333 7971
imp 302 7972
all 7973
* 620 569
s 7975
= 169 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 17
= 5 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
= 569 782
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 779 7994
imp 7995 89
= 112 782
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 779 8001
imp 8002 89
imp 7996 8003
imp 1049 8004
all 8005
all 8006
imp 8007 89
imp 7989 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 1333 8013
imp 7974 8014
imp 1263 8015
= 59 576
imp 8017 89
all 8018
imp 8019 89
imp 337 8020
imp 302 8021
all 8022
= 5 7175
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 7174 8028
imp 8029 89
= 576 6649
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 6647 8035
imp 8036 89
= 112 6649
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 6647 8042
imp 8043 89
imp 8037 8044
imp 568 8045
all 8046
all 8047
imp 8048 89
imp 8030 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 1590 8054
imp 8023 8055
imp 1628 8056
all 8057
= 747 578
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 575 8063
imp 8064 89
imp 8065 592
imp 568 8066
all 8067
all 8068
imp 8069 89
imp 564 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 337 8075
imp 557 8076
imp 550 8077
all 8078
all 8079
spec 608 5 1469
spec 8080 112 8081
spec 8058 17 8082
spec 8016 1 8083
mp 417 8084 1469
imp 1667 7971
imp 302 8086
spec 8087 1 1469
mp 302 8088 1469
= 128 569
imp 8090 89
all 8091
imp 8092 89
imp 3444 108
imp 1563 8094
spec 125 1 1469
spec 124 112 8096
spec 8095 252 8097
mp 421 8098 1469
mp 8093 8099 1469
mp 1590 8089 8100
intro 8101
intro 8102
gen 8103
mp 428 8085 8104
= 1617 127
imp 8106 89
all 8107
imp 8108 89
imp 3506 108
imp 6796 8110
spec 124 569 8096
spec 8111 112 8112
* 618 576
s 8114
= 7 8115
imp 8116 89
all 8117
imp 8118 89
* 1 8115
+ 8120 5
= 747 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8119 8126
imp 8127 89
imp 8128 1783
imp 789 1861
all 8130
= 8 1286
imp 8132 89
all 8133
imp 8134 89
imp 7163 8135
all 8136
all 8137
spec 613 569 1469
spec 8138 252 8139
spec 8131 17 8140
spec 8129 1 8141
mp 6590 8142 1469
mp 1667 8113 8143
mp 8109 8144 1469
mp 421 8105 8145
imp 6679 8003
imp 3078 8147
all 8148
all 8149
imp 8150 89
all 8151
imp 8152 89
spec 8151 1 1469
= 5 252
imp 8155 89
= 722 576
imp 8157 89
all 8158
imp 8159 89
= 569 7276
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 7275 8165
imp 8166 89
= 127 7276
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 7275 8172
imp 8173 89
imp 8167 8174
imp 8160 8175
= 252 6649
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 6647 8181
imp 8182 89
imp 8037 8183
imp 1202 8184
all 8185
spec 8186 5 1469
spec 8176 1 8187
mp 740 8188 1469
* 356 1286
s 8190
= 7 8191
imp 8192 89
all 8193
imp 8194 89
* 1 8191
+ 8196 5
= 1491 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8195 8202
imp 8203 89
imp 8204 8167
imp 8160 8205
imp 6703 8037
imp 1202 8207
all 8208
spec 8209 5 1469
spec 8206 1 8210
mp 740 8211 1469
mp 6656 8212 1469
mp 7704 8189 8213
intro 8214
spec 6799 252 6800
spec 6806 252 6807
mp 850 8217 1469
mp 2242 8216 8218
mp 8156 8219 1469
mp 740 8215 8220
mp 7595 1469 8221
intro 8222
* 6 747
s 8224
= 169 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 17
= 127 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
subst 2404 5 252 1469 2506
* 846 780
s 8240
= 7 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 5
= 1286 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
* 1636 747
s 8255
= 7 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 5
= 127 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
= 619 8241
imp 8270 89
all 8271
imp 8272 89
+ 8246 127
= 1286 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
* 1636 1286
s 8282
= 1334 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 252
= 1491 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 7 8283
imp 8297 89
all 8298
imp 8299 89
+ 8288 5
= 1491 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 3458
imp 8296 8309
* 1752 1491
s 8311
= 169 8312
imp 8313 89
all 8314
imp 8315 89
* 1 8312
+ 8317 17
= 1524 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
= 7 8312
imp 8326 89
all 8327
imp 8328 89
+ 8317 5
= 1524 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
imp 8337 104
imp 8325 8338
all 8339
* 356 1524
s 8341
= 169 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 17
= 1732 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
= 7 8342
imp 8356 89
all 8357
imp 8358 89
+ 8347 5
= 1732 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
imp 8367 104
imp 8355 8368
all 8369
all 8370
= 1827 519
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 517 8376
imp 8377 89
= 1827 674
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 673 8383
imp 8384 89
imp 8385 104
imp 8378 8386
all 8387
all 8388
all 8389
spec 687 780 1469
spec 8390 747 8391
spec 8371 252 8392
spec 8340 112 8393
spec 8310 1 8394
mp 8281 8395 1469
mp 8254 8396 1469
subst 8269 112 1 8397 1469
intro 8398
* 6 1286
s 8400
= 169 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 17
= 1491 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
= 1 569
refl 252
law 8416
subst 8415 252 5 8239 8417
subst 8414 5 252 8418 1469
mp 8254 8399 8419
subst 8238 252 5 8239 8420
mp 7595 1469 8421
intro 8422
mp 8156 8223 8423
intro 8424
dne 8425
intro 8426
intro 8427
gen 8428
gen 8429
mp 7940 8154 8430
intro 8431
intro 8432
mp 7962 1469 1469
intro 8434
intro 8435
mp 7964 1469 8436
intro 8437
dne 8438
mp 7962 8433 8439
intro 8440
mp 7958 1469 1469
intro 8442
intro 8443
mp 7964 1469 8444
intro 8445
dne 8446
mp 7958 8441 8447
intro 8448
mp 7965 8449 1469
mp 8153 1469 8450
intro 8451
gen 8452
mp 7967 8146 8453
intro 8454
dne 8455
mp 7943 1469 8456
intro 8457
gen 8458
mp 7919 7936 8459
intro 8460
dne 8461
mp 7917 1469 8462
intro 8463
gen 8464
mp 7830 7906 8465
intro 8466
dne 8467
intro 8468
= 25 168
imp 8470 89
all 8471
imp 8472 89
imp 186 108
imp 8473 8474
spec 124 193 8096
spec 8475 17 8476
spec 102 1 1469
mp 102 8477 8478
mp 480 8479 1469
mp 337 8469 8480
intro 8481
intro 8482
gen 8483
mp 7854 7905 8484
mp 7833 7841 8485
intro 8486
intro 8487
intro 8488
gen 8489
gen 8490
gen 8491
gen 8492
mp 721 7820 8493
intro 8494
+ 527 5
= 8496 252
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 673 8501
imp 8502 89
+ 527 17
= 8504 252
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 517 8509
imp 8510 89
= 722 7945
imp 8512 89
all 8513
imp 8514 89
* 7945 1
+ 8516 112
= 8517 569
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
= 7 7945
imp 8525 89
all 8526
imp 8527 89
+ 8516 5
= 8529 569
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
imp 8536 3189
imp 8524 8537
* 7976 1
+ 8539 17
= 8540 576
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 7980 8545
imp 8546 89
= 7 7976
imp 8548 89
all 8549
imp 8550 89
+ 8539 5
= 8552 576
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
imp 8559 104
imp 8547 8560
all 8561
= 644 747
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 643 8567
imp 8568 89
= 362 747
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 360 8574
imp 8575 89
imp 8576 104
imp 8569 8577
all 8578
all 8579
spec 663 127 1469
spec 8580 237 8581
spec 8562 5 8582
spec 8538 1 8583
+ 7950 5
= 569 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8528 8590
imp 8591 89
imp 8592 8536
* 571 1
+ 8594 5
= 8595 576
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 575 8600
imp 8601 89
imp 585 8602
all 8603
= 747 244
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 242 8609
imp 8610 89
= 376 747
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 242 8616
imp 8617 89
imp 8611 8618
all 8619
all 8620
spec 668 127 1469
spec 8621 112 8622
spec 8604 17 8623
spec 8593 5 8624
mp 526 8625 1469
mp 8511 8584 8626
spec 8593 1 8624
mp 681 8628 1469
mp 8503 8627 8629
intro 8630
intro 8631
gen 8632
gen 8633
gen 8634
gen 8635
gen 8636
mp 688 8495 8637
intro 8638
mp 242 1469 1469
intro 8640
intro 8641
mp 250 1469 8642
intro 8643
dne 8644
mp 242 1469 8645
mp 248 1469 1469
intro 8647
intro 8648
mp 250 1469 8649
intro 8650
dne 8651
spec 8506 1 1469
* 485 5
+ 8654 17
= 8655 1
= 1 252
refl 127
law 8658
subst 8657 127 244 1469 8659
= 8655 42
= 527 518
spec 66 238 1469
spec 8662 1 8663
refl 376
law 8665
subst 8661 375 243 8664 8666
subst 8656 244 127 8660 8667
mp 377 8653 8668
intro 8669
mp 8508 1469 8670
intro 8671
gen 8672
mp 247 8652 8673
intro 8674
dne 8675
mp 380 8646 8676
intro 8677
intro 8678
gen 8679
gen 8680
gen 8681
gen 8682
mp 669 8639 8683
intro 8684
imp 630 89
all 8686
+ 625 17
= 626 8688
+ 1 127
= 8690 4993
= 127 112
imp 8691 8692
= 4972 13
= 252 5
imp 8694 8695
all 8696
spec 46 112 1469
spec 8697 17 8698
spec 8693 625 8699
+ 5446 127
= 8701 1
= 569 1
* 620 1
+ 8704 112
+ 5446 112
= 8705 8706
imp 337 3189
imp 121 8708
spec 214 5 1469
spec 8709 1 8710
= 722 620
imp 8712 89
all 8713
imp 8714 89
= 619 846
imp 8716 89
all 8717
imp 8718 89
+ 1053 112
= 8720 569
+ 8704 127
= 8722 569
imp 8723 204
imp 8721 8724
imp 8719 8725
= 1334 1636
imp 8727 89
all 8728
imp 8729 89
+ 1206 127
= 8731 576
* 846 1
+ 8733 252
= 8734 576
imp 8735 204
imp 8732 8736
imp 8730 8737
all 8738
= 1591 1752
imp 8740 89
all 8741
imp 8742 89
+ 1637 252
= 8744 747
* 1636 1
+ 8746 17
= 8747 747
imp 8748 204
imp 8745 8749
imp 8743 8750
all 8751
all 8752
= 619 1862
imp 8754 89
all 8755
imp 8756 89
+ 1753 112
= 8758 780
* 1752 1
+ 8760 17
= 8761 780
imp 8762 204
imp 8759 8763
imp 8757 8764
all 8765
all 8766
all 8767
= 626 1286
= 629 1286
imp 8770 204
imp 8769 8771
imp 624 8772
all 8773
all 8774
all 8775
all 8776
spec 638 252 1469
spec 8777 127 8778
spec 8768 17 8779
spec 8753 112 8780
spec 8739 1 8781
spec 8726 5 8782
mp 8715 8783 1469
mp 630 8784 1469
mp 627 8785 1469
mp 108 8711 8786
= 1334 846
imp 8788 89
all 8789
imp 8790 89
= 8701 569
= 8705 569
imp 8793 337
imp 8792 8794
imp 8791 8795
= 1591 1636
imp 8797 89
all 8798
imp 8799 89
+ 1206 252
= 8801 576
+ 8733 127
= 8803 576
imp 8804 204
imp 8802 8805
imp 8800 8806
all 8807
= 1668 1752
imp 8809 89
all 8810
imp 8811 89
+ 1637 569
= 8813 747
imp 8814 8749
imp 8812 8815
all 8816
all 8817
spec 8768 112 8779
spec 8818 17 8819
spec 8808 5 8820
spec 8796 1 8821
mp 624 8822 1469
mp 627 8823 1469
mp 630 8824 1469
mp 204 8787 8825
subst 2404 5 1 8826 2506
subst 2688 1 5 8827 2806
refl 8688
law 8829
subst 8707 5 1 8828 8830
= 1 8720
refl 629
law 8833
subst 8832 629 252 1469 8834
subst 8703 629 8688 8831 8835
subst 8702 252 8688 8836 1469
mp 8689 8700 8837
mp 5360 1469 8838
intro 8839
gen 8840
mp 8687 1469 8841
intro 8842
dne 8843
mp 37 1469 8844
intro 8845
gen 8846
mp 647 1469 8847
intro 8848
dne 8849
intro 8850
mp 655 1469 1469
intro 8852
intro 8853
mp 657 1469 8854
intro 8855
dne 8856
mp 655 8851 8857
intro 8858
mp 360 1469 1469
intro 8860
intro 8861
mp 657 1469 8862
intro 8863
dne 8864
mp 360 8859 8865
intro 8866
mp 658 8867 1469
intro 8868
mp 648 1469 1469
intro 8870
intro 8871
mp 650 1469 8872
intro 8873
dne 8874
mp 648 8869 8875
intro 8876
mp 643 1469 1469
intro 8878
intro 8879
mp 650 1469 8880
intro 8881
dne 8882
mp 643 8877 8883
intro 8884
mp 651 8885 1469
intro 8886
intro 8887
gen 8888
gen 8889
gen 8890
gen 8891
mp 664 8685 8892
intro 8893
s 8701
+ 8895 1
= 8896 8701
imp 8897 89
all 8898
imp 8899 89
spec 181 626 1469
+ 8720 1
= 8902 8701
imp 8903 89
all 8904
imp 8905 89
= 8896 8720
imp 8907 89
all 8908
imp 8909 89
+ 5806 252
s 8911
+ 8912 1
* 846 17
+ 8914 127
= 8913 8915
imp 8916 89
all 8917
imp 8918 89
+ 8915 1
= 8920 5
imp 8921 89
all 8922
imp 8923 89
= 8913 5
imp 8925 89
all 8926
imp 8927 89
imp 8924 8928
imp 8919 8929
* 1636 127
+ 8931 569
s 8932
+ 8933 1
= 8934 17
imp 8935 89
all 8936
imp 8937 89
= 8934 5
imp 8939 89
all 8940
imp 8941 89
imp 108 8942
imp 8938 8943
all 8944
s 626
spec 125 8946 1469
spec 8945 629 8947
spec 8930 626 8948
+ 5446 620
+ 8950 1
= 8951 8720
imp 8952 89
all 8953
imp 8954 89
= 8896 8950
imp 8956 89
all 8957
imp 8958 89
+ 5806 846
= 8913 8960
imp 8961 89
all 8962
imp 8963 89
+ 8960 1
= 8965 5
imp 8966 89
all 8967
imp 8968 89
imp 8969 8928
imp 8964 8970
+ 625 618
spec 8945 8972 8947
spec 8971 629 8973
+ 5446 618
+ 8975 1
= 8976 8950
imp 8977 89
all 8978
imp 8979 89
= 8896 8975
imp 8981 89
all 8982
imp 8983 89
+ 5806 620
= 8913 8985
imp 8986 89
all 8987
imp 8988 89
+ 8985 1
= 8990 5
imp 8991 89
all 8992
imp 8993 89
imp 8994 8928
imp 8989 8995
+ 625 356
spec 8945 8997 8947
spec 8996 8972 8998
= 8946 8997
= 8895 1
imp 9001 8928
spec 110 8946 1469
spec 9002 8997 9003
= 1 8975
addS 625 112
law 9006
refl 8997
law 9008
subst 9005 8997 8946 9007 9009
mp 9000 9004 9010
mp 8984 8999 9011
+ 5446 1
= 9013 5446
imp 9014 89
all 9015
imp 9016 89
+ 5806 1
= 9018 5806
imp 9019 89
all 9020
imp 9021 89
+ 5806 5
= 8990 9023
imp 9024 89
all 9025
imp 9026 89
imp 3702 9027
imp 9022 9028
+ 8931 1
= 9030 8931
imp 9031 89
all 9032
imp 9033 89
+ 8931 17
+ 9035 1
+ 8931 5
= 9036 9037
imp 9038 89
all 9039
imp 9040 89
imp 108 9041
imp 9034 9042
all 9043
+ 6977 1
= 9045 112
imp 9046 89
all 9047
imp 9048 89
+ 6977 17
+ 9050 1
= 9051 135
imp 9052 89
all 9053
imp 9054 89
imp 108 9055
imp 9049 9056
all 9057
all 9058
spec 144 625 1469
spec 9059 625 9060
spec 9044 356 9061
spec 9029 618 9062
spec 92 625 1469
mp 9017 9063 9064
mp 624 9065 1469
mp 8980 9012 9066
mp 8959 8974 9067
+ 1053 1
= 9069 8720
imp 9070 89
all 9071
imp 9072 89
= 8951 1053
imp 9074 89
all 9075
imp 9076 89
= 8965 8914
imp 9078 89
all 9079
imp 9080 89
+ 8914 1
= 9082 5
imp 9083 89
all 9084
imp 9085 89
imp 9086 8969
imp 9081 9087
+ 8931 1636
+ 9089 1
= 9090 17
imp 9091 89
all 9092
imp 9093 89
= 9090 5
imp 9095 89
all 9096
imp 9097 89
imp 108 9098
imp 9094 9099
all 9100
spec 125 8972 1469
spec 9101 628 9102
spec 9088 629 9103
* 620 168
+ 9105 1
= 9106 1053
imp 9107 89
all 9108
imp 9109 89
= 8951 9105
imp 9111 89
all 9112
imp 9113 89
* 846 356
= 8965 9115
imp 9116 89
all 9117
imp 9118 89
+ 9115 1
= 9120 5
imp 9121 89
all 9122
imp 9123 89
imp 9124 8969
imp 9119 9125
* 618 6
spec 9101 9127 9102
spec 9126 628 9128
= 8972 9127
= 8950 1
imp 9131 8969
spec 110 8972 1469
spec 9132 9127 9133
= 1 9105
mulS 618 5
law 9136
refl 9127
law 9138
subst 9135 9127 8972 9137 9139
mp 9130 9134 9140
mp 9114 9129 9141
= 9120 1206
imp 9143 89
all 9144
imp 9145 89
imp 5639 9146
imp 5805 9147
= 1668 1636
imp 9149 89
all 9150
imp 9151 89
* 1636 17
+ 9153 1
= 9154 1637
imp 9155 89
all 9156
imp 9157 89
imp 108 9158
imp 9152 9159
all 9160
= 1784 112
imp 9162 89
all 9163
imp 9164 89
* 1752 17
+ 9166 1
= 9167 148
imp 9168 89
all 9169
imp 9170 89
imp 108 9171
imp 9165 9172
all 9173
all 9174
spec 157 618 1469
spec 9175 618 9176
spec 9161 6 9177
spec 9148 1 9178
mp 5801 9179 5839
mp 186 9180 1469
mp 9110 9142 9181
mp 9077 9104 9182
= 629 629
spec 9071 17 1469
mp 9184 9185 8834
intro 9186
mp 9073 9183 9187
mp 8955 9068 9188
mp 8910 8949 9189
= 629 626
= 8720 1
imp 9192 8924
spec 110 629 1469
spec 9193 626 9194
= 1 8701
refl 626
law 9197
subst 9196 626 252 1469 9198
subst 9192 252 626 9199 1469
mp 9191 9195 9200
mp 8906 9190 9201
mp 8900 8901 9202
intro 9203
mp 186 9204 6140
intro 9205
dne 9206
intro 9207
intro 9208
intro 9209
gen 9210
gen 9211
gen 9212
gen 9213
gen 9214
gen 9215
mp 639 8894 9216
intro 9217
imp 2688 89
spec 210 1 1469
spec 209 5 9220
imp 345 337
spec 206 5 1469
spec 9222 1 9223
mp 200 9224 1469
mp 204 9221 9225
subst 2688 1 5 1469 2806
mp 104 3192 9227
mp 108 1469 9228
intro 9229
mp 9219 9226 9230
intro 9231
gen 9232
gen 9233
mp 617 9218 9234
intro 9235
+ 5 243
= 9237 127
spec 1561 243 1469
* 5 485
+ 17 9240
= 9241 1
= 25 42
spec 15 5 1469
spec 9243 243 9244
subst 9242 244 127 8660 9245
mp 9238 9239 9246
intro 9247
mp 1563 1469 9248
intro 9249
gen 9250
mp 247 8652 9251
intro 9252
dne 9253
intro 9254
gen 9255
gen 9256
gen 9257
gen 9258
mp 614 9236 9259
intro 9260
= 7 127
imp 9262 89
all 9263
imp 9264 89
* 6 252
s 9266
* 9267 1
* 7945 17
s 9269
= 9268 9270
imp 9271 89
all 9272
imp 9273 89
imp 9265 9274
all 9275
imp 9276 89
all 9277
imp 204 425
imp 302 9279
all 9280
* 6 569
s 9282
* 9283 1
* 6577 17
s 9285
= 9284 9286
imp 9287 89
all 9288
imp 9289 89
imp 480 9290
all 9291
imp 9292 89
all 9293
imp 9294 89
imp 9281 9295
imp 417 9296
spec 499 17 1469
spec 9297 5 9298
mp 550 9299 1469
mp 557 9300 1469
+ 7950 112
= 5 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 8515 9307
imp 9308 89
imp 756 7595
imp 740 9310
all 9311
all 9312
imp 9313 89
imp 9309 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
s 8654
* 484 252
+ 9321 17
* 9320 9322
+ 252 9323
= 9324 519
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 517 9329
imp 9330 89
* 7976 112
s 9332
* 7975 576
+ 9334 127
* 9333 9335
+ 576 9336
= 9337 578
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 575 9342
imp 9343 89
imp 585 9344
imp 568 9345
all 9346
all 9347
imp 9348 89
imp 9331 9349
imp 9350 89
s 375
* 237 127
+ 9353 5
* 9352 9354
+ 127 9355
spec 9317 9356 1469
= 25 484
imp 9358 89
all 9359
imp 9360 89
imp 121 6805
spec 175 5 1469
spec 9362 237 9363
= 128 484
imp 9365 89
all 9366
imp 9367 89
= 25 127
imp 9369 89
all 9370
imp 9371 89
= 113 252
imp 9373 89
all 9374
imp 9375 89
imp 3444 121
imp 9376 9377
spec 2001 112 2002
spec 9378 237 9379
mp 9372 9380 1469
+ 6475 1
= 9382 484
imp 9383 89
all 9384
imp 9385 89
= 128 6475
imp 9387 89
all 9388
imp 9389 89
* 51 252
= 1277 9391
imp 9392 89
all 9393
imp 9394 89
+ 9391 1
= 9396 5
imp 9397 89
all 9398
imp 9399 89
imp 9400 3444
imp 9395 9401
spec 3453 5934 3454
spec 9402 237 9403
= 112 5934
spec 3459 5934 3460
= 1 6475
spec 56 112 1469
refl 5934
law 9409
subst 9407 5934 112 9408 9410
mp 9405 9406 9411
mp 9390 9404 9412
= 289 356
imp 9414 89
all 9415
imp 9416 89
= 289 618
imp 9418 89
all 9419
imp 9420 89
= 9396 625
imp 9422 89
all 9423
imp 9424 89
imp 3444 9425
imp 9421 9426
= 289 620
imp 9428 89
all 9429
imp 9430 89
+ 5532 1
= 9432 1053
imp 9433 89
all 9434
imp 9435 89
imp 108 9436
imp 9431 9437
all 9438
= 9432 148
imp 9440 89
all 9441
imp 9442 89
imp 108 9443
imp 550 9444
all 9445
all 9446
spec 157 51 1469
spec 9447 168 9448
spec 9439 112 9449
spec 9427 112 9450
spec 293 17 1469
mp 9417 9451 9452
mp 2129 9453 2385
mp 9386 9413 9454
mp 9368 9381 9455
mp 9361 9364 9456
mp 517 1469 9457
* 1 9354
+ 9459 127
* 9460 238
+ 9461 5
= 9356 9462
spec 9326 9460 1469
s 527
* 9465 9322
+ 252 9466
* 1 9322
+ 9468 252
* 9469 485
+ 9470 17
= 9467 9471
s 8516
* 7944 569
+ 9474 5
* 9473 9475
+ 569 9476
* 1 9475
+ 9478 569
* 9479 7945
+ 9480 5
= 9477 9481
all 9482
s 8539
* 7975 17
+ 9485 5
* 9484 9486
+ 17 9487
* 1 9486
+ 9489 17
* 9490 7976
+ 9491 5
= 9488 9492
all 9493
all 9494
spec 512 237 1469
spec 9495 127 9496
spec 9483 5 9497
spec 9472 1 9498
mp 9463 9464 9499
intro 9500
mp 9328 9458 9501
intro 9502
mp 9331 1469 9503
= 8594 9336
imp 9505 89
all 9506
imp 9507 89
* 7138 1
= 9509 5
imp 9510 89
all 9511
imp 9512 89
+ 747 5
= 9514 7175
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 7174 9519
imp 9520 89
imp 9513 9521
imp 7182 9522
+ 9474 112
* 9270 9524
= 169 7184
imp 9526 89
all 9527
imp 9528 89
+ 7189 17
= 780 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9529 9535
imp 9536 89
* 7184 1
= 9538 5
imp 9539 89
all 9540
imp 9541 89
+ 780 5
= 9543 9530
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9529 9548
imp 9549 89
imp 9542 9550
imp 9537 9551
all 9552
= 169 7712
imp 9554 89
all 9555
imp 9556 89
+ 7717 17
= 1286 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
* 7712 1
= 9566 5
imp 9567 89
all 9568
imp 9569 89
+ 1286 5
= 9571 9558
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9557 9576
imp 9577 89
imp 9570 9578
imp 9565 9579
all 9580
all 9581
= 1491 519
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 517 9587
imp 9588 89
+ 1491 5
= 9590 519
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 517 9595
imp 9596 89
imp 531 9597
imp 9589 9598
all 9599
all 9600
all 9601
spec 545 569 1469
spec 9602 252 9603
spec 9582 5 9604
spec 9553 1 9605
spec 9523 9525 9606
mp 585 9607 1469
= 8594 9333
imp 9609 89
all 9610
imp 9611 89
* 846 576
s 9613
* 9614 127
s 9615
= 9509 9616
imp 9617 89
all 9618
imp 9619 89
* 9616 5
= 9509 9621
imp 9622 89
all 9623
imp 9624 89
imp 9620 9625
= 9538 17
imp 9627 89
all 9628
imp 9629 89
= 9538 69
imp 9631 89
all 9632
imp 9633 89
imp 9630 9634
all 9635
spec 322 9267 1469
spec 9636 9270 9637
spec 9626 9524 9638
* 6 576
s 9640
* 9641 1
= 9642 9616
imp 9643 89
all 9644
imp 9645 89
imp 2676 9646
spec 9647 5 1469
mp 568 9648 1469
mp 9612 9639 9649
mp 9508 9608 9650
intro 9651
intro 9652
gen 9653
gen 9654
mp 9348 9504 9655
intro 9656
mp 9351 9357 9657
intro 9658
mp 9319 1469 9659
intro 9660
gen 9661
mp 9278 9301 9662
intro 9663
dne 9664
intro 9665
intro 9666
intro 9667
gen 9668
gen 9669
gen 9670
gen 9671
mp 609 9261 9672
intro 9673
mp 517 1469 1469
intro 9675
intro 9676
mp 525 1469 9677
intro 9678
dne 9679
mp 517 1469 9680
mp 523 1469 1469
intro 9682
intro 9683
mp 525 1469 9684
intro 9685
dne 9686
+ 569 17
= 9688 9302
imp 9689 89
all 9690
imp 9691 89
= 8516 17
imp 9693 89
all 9694
+ 576 112
+ 7981 127
= 9696 9697
imp 9698 89
all 9699
imp 9700 89
* 8 7945
+ 9702 112
= 9688 9703
spec 9699 8 1469
* 18 7976
+ 9706 127
= 4993 9707
* 5 7945
+ 9709 112
= 1 576
refl 569
law 9712
subst 9711 569 9710 1469 9713
* 17 7976
+ 9715 127
+ 9716 1
= 9717 9707
* 7976 5
= 1 9719
refl 8516
law 9721
subst 9720 8516 17 1469 9722
subst 3624 17 8516 9723 3626
+ 9716 9719
= 9725 1
* 127 252
* 1 9727
* 5 9727
+ 253 112
+ 9729 9730
+ 5 9731
+ 3225 9732
+ 9728 9733
+ 1 9734
= 1 9707
= 9707 1
+ 9729 253
+ 5 9738
+ 3225 9739
+ 9728 9740
+ 1 9741
+ 9742 112
* 252 569
* 5 9744
* 17 9744
+ 9746 5361
+ 17 9747
+ 975 9748
+ 9745 9749
+ 5 9750
+ 9751 127
= 9752 1
+ 9741 112
+ 1 9754
+ 9750 127
+ 5 9756
= 9757 8
= 9756 1
+ 9740 112
+ 9728 9760
+ 9749 127
+ 9745 9762
+ 9745 1
= 9763 9764
= 9762 1
+ 9739 112
+ 3225 9767
+ 9748 127
+ 975 9769
= 9770 3464
= 9769 1
+ 9738 112
+ 5 9773
+ 9747 127
+ 17 9775
= 9776 25
+ 9747 1
+ 5361 1
+ 9746 9779
= 9778 9780
* 569 576
* 112 9782
+ 9783 5
+ 9784 1
+ 9783 8
= 9785 9786
all 9787
spec 23 9729 1469
spec 9788 253 9789
spec 9781 112 9790
refl 9774
law 9792
subst 9777 9773 9731 9791 9793
+ 9748 1
+ 17 9778
= 9795 9796
+ 112 8
= 159 9798
all 9799
spec 23 5 1469
spec 9800 9738 9801
spec 9797 112 9802
subst 9772 9774 9732 9794 9803
refl 9768
law 9805
subst 9771 9767 9732 9804 9806
+ 9749 1
+ 975 9795
= 9808 9809
+ 3421 5
+ 9811 1
+ 3421 8
= 9812 9813
all 9814
spec 23 3225 1469
spec 9815 9739 9816
spec 9810 112 9817
subst 9766 9768 9733 9807 9818
refl 9761
law 9820
subst 9765 9760 9733 9819 9821
+ 9750 1
+ 9745 9808
= 9823 9824
* 17 9782
+ 9826 5
+ 9827 1
+ 9826 8
= 9828 9829
all 9830
spec 23 9728 1469
spec 9831 9740 9832
spec 9825 112 9833
subst 9759 9761 9734 9822 9834
refl 9755
law 9836
subst 9758 9754 9734 9835 9837
+ 9751 1
+ 5 9823
= 9839 9840
spec 23 1 1469
spec 22 9741 9842
spec 9841 112 9843
subst 9753 9755 9735 9838 9844
= 9707 8690
= 9706 1
+ 9727 252
+ 51 9848
* 13 9849
+ 5 17
+ 9744 569
+ 51 9852
* 9851 9853
= 9854 1
+ 9728 3225
+ 1 9856
+ 9857 9739
+ 9745 975
+ 5 9859
+ 9860 9748
= 9861 1
+ 9856 9739
+ 1 9863
+ 9859 9748
+ 5 9865
= 9866 8
+ 9859 1
+ 9745 3464
= 9868 9869
spec 9831 3225 9832
spec 9870 9739 9871
refl 9864
law 9873
subst 9867 9863 9741 9872 9874
+ 9860 1
+ 5 9868
= 9876 9877
spec 22 9856 9842
spec 9878 9739 9879
subst 9862 9864 9742 9875 9880
* 1 9849
* 5 9849
+ 9882 9883
* 5 9853
* 17 9853
+ 9885 9886
= 9887 1
+ 9857 9883
+ 9860 9886
= 9890 9876
= 9886 1
* 5 51
* 5 9848
+ 9893 9894
* 17 51
* 17 9852
+ 9896 9897
= 9898 1
+ 5 9894
+ 17 9897
= 9901 25
+ 9744 1
* 17 9903
+ 9746 70
= 9904 9905
* 112 8
+ 148 311
= 9907 9908
all 9909
spec 74 5 1469
spec 9910 9727 9911
spec 9906 252 9912
refl 9900
law 9914
subst 9902 9894 9738 9913 9915
+ 1 9897
= 9898 9917
refl 9895
law 9919
subst 9918 9893 5 4734 9920
subst 9899 9900 9739 9916 9921
* 17 289
+ 9896 70
= 9923 9924
spec 9910 51 9911
spec 9925 9848 9926
subst 9892 9895 9739 9922 9927
refl 9889
law 9929
subst 9891 9883 9739 9928 9930
+ 1 9886
= 9887 9932
= 9885 1
* 1 9848
+ 52 9935
* 5 9852
+ 9893 9937
= 9938 1
+ 1 9935
+ 5 9937
= 9941 8
* 5 9903
+ 9745 59
= 9943 9944
spec 74 1 1469
spec 73 9727 9946
spec 9945 252 9947
refl 9940
law 9949
subst 9942 9935 9856 9948 9950
+ 1 9937
= 9938 9952
spec 53 1 1469
refl 9936
law 9955
subst 9953 52 1 9954 9956
subst 9939 9940 9857 9951 9957
* 5 289
+ 9893 59
= 9959 9960
spec 73 51 9946
spec 9961 9848 9962
subst 9934 9936 9857 9958 9963
refl 9884
law 9965
subst 9933 9882 9857 9964 9966
subst 9888 9889 9858 9931 9967
* 9851 1
+ 59 70
= 9969 9970
spec 80 1 1469
spec 79 5 9972
spec 9971 9849 9973
subst 9855 9884 9858 9968 9974
subst 9855 9858 9742 9881 9975
* 13 7945
* 9851 7976
= 9978 9969
= 7976 1
+ 9848 51
+ 9852 51
= 9982 1
+ 51 252
+ 9727 9984
+ 9744 289
+ 51 9903
= 9986 9987
+ 9782 8
+ 9782 1
+ 5 9990
= 9989 9991
all 9992
spec 34 9727 1469
spec 9993 51 9994
spec 9988 252 9995
+ 9727 5036
+ 569 51
+ 9744 9998
= 9999 9903
+ 1 569
= 1575 10001
spec 15 252 1469
spec 10002 51 10003
refl 9997
law 10005
subst 10000 5036 9984 10004 10006
+ 9852 1
+ 9744 1575
= 10008 10009
+ 9782 5
+ 10011 1
= 10012 9989
all 10013
spec 23 9727 1469
spec 10014 252 10015
spec 10010 51 10016
subst 9983 9997 9985 10007 10017
subst 9983 9985 9849 9996 10018
s 9848
= 1 9982
+ 9848 0
s 10022
+ 9852 0
s 10024
= 10025 193
add0 9848
law 10027
refl 10023
law 10029
subst 10026 10022 9848 10028 10030
addS 9848 0
law 10032
subst 9983 10023 10020 10031 10033
refl 9981
law 10035
subst 10021 9981 10020 10034 10036
= 7976 193
= 7975 1
* 5022 252
* 9984 569
= 10041 1
+ 252 9727
spec 10002 9727 10003
+ 9391 9727
* 51 569
+ 10046 9744
+ 1 9744
= 10047 10048
spec 56 252 1469
refl 10045
law 10051
subst 10049 9391 252 10050 10052
* 9984 1
+ 55 4288
= 10054 10055
+ 51 5
* 10057 1
+ 55 59
= 10058 10059
all 10060
spec 80 51 1469
spec 10061 127 10062
spec 10056 252 10063
subst 10042 10045 10043 10053 10064
subst 10042 10043 9848 10044 10065
= 7975 3267
= 620 1
= 1 5036
= 5036 1
+ 127 0
s 10071
= 4661 193
add0 127
law 10074
refl 10072
law 10076
subst 10073 10071 127 10075 10077
addS 127 0
law 10079
subst 10070 10072 618 10078 10080
refl 5034
law 10082
subst 10069 5034 618 10081 10083
subst 10068 5034 5022 5039 10084
refl 7944
law 10086
subst 10067 618 5022 10085 10087
subst 10039 10040 9848 10066 10088
refl 7945
law 10090
subst 10038 7944 9848 10089 10091
subst 9980 10020 9981 10037 10092
subst 9980 9981 9849 10019 10093
refl 9977
law 10095
subst 9979 7945 9849 10094 10096
= 9706 7981
spec 9243 1 9244
refl 9702
law 10100
subst 10098 8 13 10099 10101
subst 9847 9977 9850 10097 10102
subst 9847 9850 9742 9976 10103
refl 9703
law 10105
subst 9846 9702 9742 10104 10106
subst 9737 9743 9735 9845 10107
subst 9736 9703 9735 10108 10106
+ 9732 9857
+ 5361 127
+ 9746 10111
+ 17 10112
+ 10113 9860
= 10114 1
+ 3225 9731
+ 9728 10116
+ 1 10117
+ 5 10118
+ 975 10112
+ 9745 10120
+ 5 10121
+ 17 10122
= 10123 1
+ 5 10117
+ 1 10125
+ 17 10121
+ 5 10127
= 10128 8
= 10127 1
+ 5 10116
+ 9728 10131
+ 17 10120
+ 9745 10133
= 10134 9764
+ 17 3464
+ 975 25
= 10136 10137
+ 5 113
= 9798 10139
all 10140
spec 34 5 1469
spec 10141 3225 10142
spec 10138 9731 10143
refl 10132
law 10145
subst 10135 10131 9733 10144 10146
+ 17 9764
+ 9745 25
= 10148 10149
spec 10141 9728 10142
spec 10150 10116 10151
subst 10130 10132 9734 10147 10152
refl 10126
law 10154
subst 10129 10125 9734 10153 10155
spec 10141 1 10142
spec 32 10117 10157
subst 10124 10126 9735 10156 10158
+ 9731 9857
+ 5 10160
+ 10112 9860
+ 17 10162
= 10163 25
= 10162 1
+ 3225 9730
+ 9728 10166
+ 1 10167
+ 9729 10168
+ 975 10111
+ 9745 10170
+ 5 10171
+ 9746 10172
= 10173 1
+ 9729 10167
+ 1 10175
+ 9746 10171
+ 5 10177
= 10178 8
= 10177 1
+ 9729 10166
+ 9728 10181
+ 9746 10170
+ 9745 10183
= 10184 9764
+ 9746 3464
+ 9746 1
+ 975 10187
= 10186 10188
+ 9783 1
+ 5 10190
= 9786 10191
all 10192
spec 34 9729 1469
spec 10193 3225 10194
spec 10189 9730 10195
refl 10182
law 10197
subst 10185 10181 10116 10196 10198
+ 9746 9764
+ 9745 10187
= 10200 10201
spec 10193 9728 10194
spec 10202 10166 10203
subst 10180 10182 10117 10199 10204
refl 10176
law 10206
subst 10179 10175 10117 10205 10207
+ 9746 8
+ 5 10187
= 10209 10210
spec 10193 1 10194
spec 10211 10167 10212
subst 10174 10176 10118 10208 10213
+ 9730 9857
+ 9729 10215
+ 10111 9860
+ 9746 10217
= 10218 10187
= 10217 1
+ 3225 112
+ 9728 10221
+ 1 10222
+ 253 10223
+ 975 127
+ 9745 10225
+ 5 10226
+ 5361 10227
= 10228 1
+ 253 10222
+ 1 10230
+ 5361 10226
+ 5 10232
= 10233 8
= 10232 1
+ 253 10221
+ 9728 10236
+ 5361 10225
+ 9745 10238
= 10239 9764
+ 5361 3464
+ 975 9779
= 10241 10242
+ 6196 8
+ 6196 1
+ 5 10245
= 10244 10246
all 10247
spec 34 253 1469
spec 10248 3225 10249
spec 10243 112 10250
refl 10237
law 10252
subst 10240 10236 10166 10251 10253
+ 5361 9764
+ 9745 9779
= 10255 10256
spec 10248 9728 10249
spec 10257 10221 10258
subst 10235 10237 10167 10254 10259
refl 10231
law 10261
subst 10234 10230 10167 10260 10262
+ 5361 8
+ 5 9779
= 10264 10265
spec 10248 1 10249
spec 10266 10222 10267
subst 10229 10231 10168 10263 10268
+ 112 9857
+ 253 10270
+ 127 9860
+ 5361 10272
= 10273 9779
= 10272 1
+ 112 9856
+ 1 10276
+ 127 9859
+ 5 10278
= 10279 8
= 10278 1
+ 112 3225
+ 9728 10282
+ 127 975
+ 9745 10284
= 10285 9764
= 128 8690
spec 15 112 1469
spec 10287 3225 10288
refl 10283
law 10290
subst 10286 10282 10221 10289 10291
+ 127 9764
+ 9745 128
= 10293 10294
+ 252 8
+ 5 1277
= 10296 10297
all 10298
spec 34 112 1469
spec 10299 9728 10300
spec 10295 3225 10301
subst 10281 10283 10222 10292 10302
refl 10277
law 10304
subst 10280 10276 10222 10303 10305
spec 10299 1 10300
spec 5029 9856 10307
subst 10275 10277 10223 10306 10308
refl 10271
law 10310
subst 10274 10270 10223 10309 10311
+ 10111 1
+ 5361 128
= 10313 10314
+ 6196 5
+ 10316 1
= 10317 10244
all 10318
spec 23 253 1469
spec 10319 112 10320
spec 10315 9857 10321
subst 10220 10271 10224 10312 10322
subst 10220 10224 10168 10269 10323
refl 10216
law 10325
subst 10219 10215 10168 10324 10326
+ 10112 1
+ 9746 10313
= 10328 10329
spec 9788 9730 9789
spec 10330 9857 10331
subst 10165 10216 10169 10327 10332
subst 10165 10169 10118 10214 10333
refl 10161
law 10335
subst 10164 10160 10118 10334 10336
+ 10113 1
+ 17 10328
= 10338 10339
spec 9800 9731 9801
spec 10340 9857 10341
subst 10115 10161 10119 10337 10342
subst 10115 10119 9735 10159 10343
+ 9732 8516
+ 10113 9719
= 10346 10338
= 9719 1
* 9849 1
* 9853 5
= 10350 1
* 9848 1
+ 55 10352
* 9852 5
+ 218 10354
= 10355 1
+ 1 10352
+ 5 10354
= 10358 8
= 10354 1
* 9727 1
+ 10361 4288
* 9744 5
* 569 5
+ 10363 10364
= 10365 1
+ 9728 4288
+ 9745 10364
= 10368 9764
* 569 1
= 10370 3267
spec 66 252 1469
spec 10371 1 10372
refl 10367
law 10374
subst 10369 4288 3225 10373 10375
+ 1 10364
= 10365 10377
= 10363 1
* 127 3225
* 252 975
= 10381 1
* 4208 252
* 253 1
* 5 4288
= 10384 10385
spec 85 127 4895
spec 10386 252 10387
* 4283 252
* 4909 569
= 10390 3267
= 4288 3225
spec 66 127 1469
spec 10392 1 10393
refl 10389
law 10395
subst 10391 4283 4208 10394 10396
= 1 10390
* 10364 1
* 569 59
= 10399 10400
all 10401
spec 86 127 1469
spec 10402 1 10403
spec 4912 252 10404
subst 10398 10389 10380 10405 10396
subst 10382 10389 10383 10397 10406
subst 10382 10383 9728 10388 10407
* 127 4288
* 252 10364
= 10410 4288
refl 10409
law 10412
subst 10411 4288 3225 10373 10413
* 9744 1
* 252 10370
= 10415 10416
spec 10402 252 10403
spec 10417 1 10418
subst 10379 10409 10380 10414 10419
subst 10379 10380 9728 10408 10420
refl 10362
law 10422
subst 10378 10361 9728 10421 10423
subst 10366 10367 9856 10376 10424
* 9852 1
+ 10415 10370
= 10426 10427
* 10011 1
* 9782 1
+ 10430 59
= 10429 10431
all 10432
spec 80 9727 1469
spec 10433 252 10434
spec 10428 1 10435
subst 10360 10362 9856 10425 10436
refl 10357
law 10438
subst 10359 10352 9856 10437 10439
+ 1 10354
= 10355 10441
spec 56 1 1469
refl 10353
law 10444
subst 10442 55 1 10443 10445
subst 10356 10357 9857 10440 10446
* 9853 1
+ 55 10426
= 10448 10449
spec 10061 9848 10062
spec 10450 1 10451
subst 10351 10353 9857 10447 10452
= 9719 64
subst 10454 7945 9849 10094 9722
subst 10348 10349 9857 10453 10455
refl 10345
law 10457
subst 10347 8516 9857 10456 10458
+ 1 9719
= 9725 10460
= 9716 1
= 9716 8690
= 9715 1
= 9715 70
refl 9709
law 10466
subst 10465 7945 9849 10094 10467
subst 10464 9883 9739 9928 10468
refl 9710
law 10470
subst 10463 9709 9739 10469 10471
subst 10462 9767 9732 9804 10472
+ 9710 8516
refl 10474
law 10475
subst 10461 9710 9732 10473 10476
subst 9726 10345 10110 10459 10477
subst 9726 10110 9735 10344 10478
subst 9726 9735 9703 10109 10479
subst 9718 8516 17 9724 10480
subst 9708 9710 569 9714 10481
mp 9704 9705 10482
intro 10483
mp 9701 1469 10484
intro 10485
gen 10486
mp 9695 1469 10487
intro 10488
dne 10489
mp 9692 1469 10490
intro 10491
gen 10492
mp 522 9687 10493
intro 10494
dne 10495
mp 536 9681 10496
intro 10497
intro 10498
intro 10499
gen 10500
gen 10501
gen 10502
gen 10503
gen 10504
mp 546 9674 10505
intro 10506
+ 4657 17
* 723 10508
+ 112 10509
= 10510 1
* 1 1443
* 17 112
* 1 10513
* 112 112
* 17 10515
* 1 10516
+ 17 10513
+ 5 10518
+ 10517 10519
+ 10514 10520
+ 10512 10521
+ 64 10522
* 5 10508
+ 10524 112
* 10525 618
+ 10526 17
= 1 10527
= 10527 1
+ 10517 10518
+ 10514 10530
+ 10512 10531
+ 64 10532
+ 10533 5
* 5 17
* 5 6335
* 112 127
* 5 10537
* 127 127
* 112 10539
* 5 10540
+ 112 10537
+ 10541 10542
+ 10538 10543
+ 10536 10544
+ 10535 10545
+ 10546 17
= 10547 1
+ 10532 5
+ 64 10549
+ 10545 17
+ 10535 10551
+ 10535 1
= 10552 10553
= 10551 1
+ 10531 5
+ 10512 10556
+ 10544 17
+ 10536 10558
+ 10536 1
= 10559 10560
= 10558 1
+ 10530 5
+ 10514 10563
+ 10543 17
+ 10538 10565
+ 10538 1
= 10566 10567
= 10565 1
+ 10518 5
+ 10517 10570
+ 10542 17
+ 10541 10572
+ 10541 1
= 10573 10574
= 10572 1
+ 5 10513
+ 17 10577
+ 112 25
+ 17 113
= 10579 10580
spec 5030 5 5031
spec 10581 10513 10582
+ 10513 5
+ 17 10584
+ 10537 17
+ 112 10586
= 10587 113
+ 10537 1
+ 1 10537
= 10589 10590
spec 15 10513 1469
spec 10591 5 10592
refl 10585
law 10594
subst 10588 10584 10577 10593 10595
+ 10542 1
+ 112 10589
= 10597 10598
spec 5049 10513 5050
spec 10599 5 10600
subst 10576 10585 10578 10596 10601
subst 10576 10578 10519 10583 10602
refl 10571
law 10604
subst 10575 10570 10519 10603 10605
+ 10543 1
+ 10541 10597
= 10607 10608
* 252 252
* 127 10610
* 17 10611
+ 10612 5
+ 10613 1
+ 10612 8
= 10614 10615
all 10616
spec 23 10517 1469
spec 10617 10518 10618
spec 10609 5 10619
subst 10569 10571 10520 10606 10620
refl 10564
law 10622
subst 10568 10563 10520 10621 10623
+ 10544 1
+ 10538 10607
= 10625 10626
* 17 9727
+ 10628 5
+ 10629 1
+ 10628 8
= 10630 10631
all 10632
spec 23 10514 1469
spec 10633 10530 10634
spec 10627 5 10635
subst 10562 10564 10521 10624 10636
refl 10557
law 10638
subst 10561 10556 10521 10637 10639
+ 10545 1
+ 10536 10625
= 10641 10642
* 17 854
+ 10644 5
+ 10645 1
+ 10644 8
= 10646 10647
all 10648
spec 23 10512 1469
spec 10649 10531 10650
spec 10643 5 10651
subst 10555 10557 10522 10640 10652
refl 10550
law 10654
subst 10554 10549 10522 10653 10655
+ 10546 1
+ 10535 10641
= 10657 10658
+ 10584 1
+ 10513 8
= 10660 10661
all 10662
spec 23 64 1469
spec 10663 10532 10664
spec 10659 5 10665
subst 10548 10550 10523 10656 10666
= 10527 42
= 10526 1
+ 10514 17
+ 64 10670
* 10671 4966
+ 10538 112
+ 10535 10673
* 10674 5022
= 10675 1
+ 64 10512
+ 10677 10531
+ 10535 10536
+ 10679 1
+ 10535 10560
= 10680 10681
spec 10663 10512 10664
spec 10682 10531 10683
* 64 4966
* 10670 4966
+ 10685 10686
* 10535 5022
* 10673 5022
+ 10688 10689
= 10690 1
+ 10677 10686
+ 10679 10689
= 10693 10680
= 10689 1
+ 10514 10517
+ 10696 10518
+ 10538 10541
+ 10698 1
+ 10538 10574
= 10699 10700
spec 10633 10517 10634
spec 10701 10518 10702
* 10514 4966
* 17 4966
+ 10704 10705
* 10538 5022
* 112 5022
+ 10707 10708
= 10709 1
+ 10696 10705
+ 10698 10708
= 10712 10699
= 10708 1
+ 9896 10513
* 112 51
+ 10716 10537
= 10717 10590
spec 53 17 1469
refl 10715
law 10720
subst 10718 9896 17 10719 10721
* 112 289
+ 10716 311
= 10723 10724
* 127 8
+ 4347 4283
= 10726 10727
all 10728
spec 74 17 1469
spec 10729 51 10730
spec 10725 112 10731
subst 10714 10715 10518 10722 10732
refl 10711
law 10734
subst 10713 10705 10518 10733 10735
+ 1 10708
= 10709 10737
= 10707 1
* 10514 51
* 10514 112
+ 10740 10741
* 10538 51
* 10538 127
+ 10743 10744
= 10745 1
+ 10514 10741
+ 10538 10744
= 10748 10567
= 10744 1
* 10513 112
* 1 10751
* 10537 127
* 5 10753
= 10754 59
* 10537 1
* 112 4283
= 10756 10757
all 4908
spec 86 17 1469
spec 10759 112 10760
spec 10758 112 10761
refl 10752
law 10763
subst 10755 10751 10516 10762 10764
* 10538 1
* 5 10756
= 10766 10767
spec 85 10513 4895
spec 10768 112 10769
subst 10750 10752 10517 10765 10770
refl 10747
law 10772
subst 10749 10741 10517 10771 10773
+ 1 10744
= 10745 10775
spec 53 10514 1469
refl 10742
law 10778
subst 10776 10740 10514 10777 10779
subst 10746 10747 10696 10774 10780
* 10538 289
+ 10743 10766
= 10782 10783
* 10628 8
* 10628 5
* 10628 1
+ 10786 10787
= 10785 10788
all 10789
spec 74 10514 1469
spec 10790 51 10791
spec 10784 112 10792
subst 10739 10742 10696 10781 10793
refl 10706
law 10795
subst 10738 10704 10696 10794 10796
subst 10710 10711 10697 10736 10797
* 10673 1
+ 10766 311
= 10799 10800
* 10629 1
+ 10787 59
= 10802 10803
all 10804
spec 80 10514 1469
spec 10805 17 10806
spec 10801 4966 10807
subst 10695 10706 10697 10798 10808
subst 10695 10697 10531 10703 10809
refl 10692
law 10811
subst 10694 10686 10531 10810 10812
+ 1 10689
= 10690 10814
= 10688 1
* 64 51
* 64 112
+ 10817 10818
* 10535 51
* 10535 127
+ 10820 10821
= 10822 1
+ 64 10818
+ 10535 10821
= 10825 10553
* 10535 1
* 5 70
= 10827 10828
spec 85 5 4895
spec 10829 112 10830
refl 10824
law 10832
subst 10826 10818 10512 10831 10833
+ 1 10821
= 10822 10835
spec 53 64 1469
refl 10819
law 10838
subst 10836 10817 64 10837 10839
subst 10823 10824 10677 10834 10840
* 10535 289
+ 10820 10827
= 10842 10843
* 10513 8
* 10513 5
* 10513 1
+ 10846 10847
= 10845 10848
all 10849
spec 74 64 1469
spec 10850 51 10851
spec 10844 112 10852
subst 10816 10819 10677 10841 10853
refl 10687
law 10855
subst 10815 10685 10677 10854 10856
subst 10691 10692 10678 10813 10857
* 10674 1
+ 10827 10799
= 10859 10860
* 10584 1
+ 10847 59
= 10862 10863
all 10864
spec 80 64 1469
spec 10865 10670 10866
spec 10861 4966 10867
subst 10676 10687 10678 10858 10868
subst 10676 10678 10533 10684 10869
* 10671 356
* 10674 618
= 10872 10859
= 618 1
spec 10287 51 10288
= 1 5034
= 5034 1
= 10072 193
add0 112
law 10879
refl 5001
law 10881
subst 10878 4767 112 10880 10882
addS 112 0
law 10884
subst 10877 5001 356 10883 10885
refl 4997
law 10887
subst 10876 4997 356 10886 10888
subst 10874 4997 4966 10875 10889
refl 10871
law 10891
subst 10873 356 4966 10890 10892
* 1 618
= 10526 10894
= 10525 1
+ 64 10514
+ 10897 17
+ 10535 10538
+ 10899 1
+ 10535 10567
= 10900 10901
spec 10663 10514 10664
spec 10902 17 10903
= 10525 4993
= 10524 1
* 1 10577
* 5 25
+ 10535 59
= 10908 10909
spec 73 5 9946
spec 10910 10513 10911
= 10524 59
= 10508 1
= 10508 42
spec 4899 17 4900
refl 502
law 10917
subst 10915 406 10513 10916 10918
subst 10914 10584 10577 10593 10919
refl 505
law 10921
subst 10913 502 10577 10920 10922
subst 10906 10907 10897 10912 10923
refl 506
law 10925
subst 10905 505 10897 10924 10926
subst 10896 10898 10671 10904 10927
refl 507
law 10929
subst 10895 506 10671 10928 10930
subst 10669 10871 10672 10893 10931
subst 10669 10672 10533 10870 10932
refl 508
law 10934
subst 10668 507 10533 10933 10935
subst 10529 10534 10523 10667 10936
subst 10528 508 10523 10937 10935
+ 10517 10577
+ 10514 10939
+ 10512 10940
+ 64 10941
+ 17 10942
+ 17 10537
+ 10541 10944
+ 10538 10945
+ 10536 10946
+ 10535 10947
+ 112 10948
= 10949 1
+ 17 10941
+ 64 10951
+ 112 10947
+ 10535 10953
= 10954 10553
= 10953 1
+ 17 10940
+ 10512 10957
+ 112 10946
+ 10536 10959
= 10960 10560
= 10959 1
+ 17 10939
+ 10514 10963
+ 112 10945
+ 10538 10965
= 10966 10567
= 10965 1
+ 10517 10578
+ 112 10944
+ 10541 10970
= 10971 10574
refl 10969
law 10973
subst 10972 10578 10519 10583 10974
+ 112 10574
+ 10541 113
= 10976 10977
spec 5030 10517 5031
spec 10978 10577 10979
subst 10968 10969 10520 10975 10980
refl 10964
law 10982
subst 10967 10963 10520 10981 10983
+ 112 10567
+ 10538 113
= 10985 10986
spec 5030 10514 5031
spec 10987 10939 10988
subst 10962 10964 10521 10984 10989
refl 10958
law 10991
subst 10961 10957 10521 10990 10992
+ 112 10560
+ 10536 113
= 10994 10995
spec 5030 10512 5031
spec 10996 10940 10997
subst 10956 10958 10522 10993 10998
refl 10952
law 11000
subst 10955 10951 10522 10999 11001
+ 112 10553
+ 10535 113
= 11003 11004
spec 5030 64 5031
spec 11005 10941 11006
subst 10950 10952 10523 11002 11007
= 10510 113
= 10509 1
+ 1 1080
+ 51 11011
* 11012 10577
+ 5 939
+ 51 11014
* 11015 10944
= 11016 1
+ 10512 10696
+ 64 11018
+ 10577 11019
+ 10536 10698
+ 10535 11021
+ 10944 11022
= 11023 1
+ 10517 10513
+ 10514 11025
+ 10512 11026
+ 64 11027
+ 5 11028
+ 10541 10537
+ 10538 11030
+ 10536 11031
+ 10535 11032
+ 17 11033
= 11034 1
+ 5 11027
+ 64 11036
+ 17 11032
+ 10535 11038
= 11039 10553
= 11038 1
+ 5 11026
+ 10512 11042
+ 17 11031
+ 10536 11044
= 11045 10560
= 11044 1
+ 5 11025
+ 10514 11048
+ 17 11030
+ 10538 11050
= 11051 10567
+ 17 10574
+ 10541 25
= 11053 11054
spec 10141 10517 10142
spec 11055 10513 11056
refl 11049
law 11058
subst 11052 11048 10939 11057 11059
+ 17 10567
+ 10538 25
= 11061 11062
spec 10141 10514 10142
spec 11063 11025 11064
subst 11047 11049 10940 11060 11065
refl 11043
law 11067
subst 11046 11042 10940 11066 11068
+ 17 10560
+ 10536 25
= 11070 11071
spec 10141 10512 10142
spec 11072 11026 11073
subst 11041 11043 10941 11069 11074
refl 11037
law 11076
subst 11040 11036 10941 11075 11077
+ 17 10553
+ 10535 25
= 11079 11080
spec 10141 64 10142
spec 11081 11027 11082
subst 11035 11037 10942 11078 11083
+ 10513 11019
+ 5 11085
+ 10537 11022
+ 17 11087
= 11088 25
= 11087 1
+ 10513 11018
+ 64 11091
+ 10537 11021
+ 10535 11093
= 11094 10553
= 11093 1
+ 10513 10696
+ 10512 11097
+ 10537 10698
+ 10536 11099
= 11100 10560
= 11099 1
+ 10513 10517
+ 10514 11103
+ 10537 10541
+ 10538 11105
= 11106 10567
spec 10591 10517 10592
refl 11104
law 11109
subst 11107 11103 11025 11108 11110
+ 10537 10567
+ 10538 10589
= 11112 11113
+ 9727 8
+ 9727 1
+ 5 11116
= 11115 11117
all 11118
spec 34 10513 1469
spec 11119 10514 11120
spec 11114 10517 11121
subst 11102 11104 11026 11111 11122
refl 11098
law 11124
subst 11101 11097 11026 11123 11125
+ 10537 10560
+ 10536 10589
= 11127 11128
spec 11119 10512 11120
spec 11129 10696 11130
subst 11096 11098 11027 11126 11131
refl 11092
law 11133
subst 11095 11091 11027 11132 11134
+ 10537 10553
+ 10535 10589
= 11136 11137
spec 11119 64 11120
spec 11138 11018 11139
subst 11090 11092 11028 11135 11140
refl 11086
law 11142
subst 11089 11085 11028 11141 11143
+ 10944 1
+ 17 10589
= 11145 11146
spec 9800 10513 9801
spec 11147 11019 11148
subst 11024 11086 11029 11144 11149
subst 11024 11029 10942 11084 11150
* 51 10577
* 11011 10577
+ 11152 11153
* 51 10944
* 11014 10944
+ 11155 11156
= 11157 1
+ 10577 11153
+ 10944 11156
= 11160 11145
= 11156 1
+ 10512 10517
+ 10897 11163
+ 10536 10541
+ 10899 11165
= 11166 1
+ 10514 11163
+ 64 11168
+ 10538 11165
+ 10535 11170
= 11171 10553
+ 10538 10560
+ 10536 10567
= 11173 11174
+ 10628 1
+ 5 11176
= 10631 11177
all 11178
spec 34 10514 1469
spec 11179 10512 11180
spec 11175 10517 11181
refl 11169
law 11183
subst 11172 11168 11018 11182 11184
spec 10902 11163 10903
subst 11167 11169 11019 11185 11186
* 1080 10577
+ 10907 11188
* 5 10944
* 939 10944
+ 11190 11191
= 11192 1
+ 10897 11188
+ 10899 11191
= 11195 10900
= 11191 1
* 1080 5
* 1080 10513
+ 11198 11199
* 939 17
* 939 10537
+ 11201 11202
= 11203 1
+ 10512 11199
+ 10536 11202
= 11206 10560
= 11202 1
* 112 10513
* 1 11209
* 127 10537
* 5 11211
= 11212 59
= 11211 1
* 406 112
* 4657 127
= 11216 4208
refl 11215
law 11218
subst 11217 406 10513 10916 11219
= 1 11216
* 4657 1
* 127 311
= 11222 11223
spec 4913 17 4914
spec 11224 112 11225
subst 11221 11215 11209 11226 11219
subst 11214 11215 10751 11220 11227
subst 11214 10751 10516 10762 11228
refl 11210
law 11230
subst 11213 11209 10516 11229 11231
spec 4894 10513 4896
subst 11208 11210 10517 11232 11233
refl 11205
law 11235
subst 11207 11199 10517 11234 11236
+ 1 11202
= 11203 11238
= 11201 1
* 1 148
* 5 146
= 11242 59
spec 4899 5 4900
refl 11241
law 11245
subst 11243 148 1443 11244 11246
spec 4894 5 4896
subst 11240 11241 10512 11247 11248
refl 11200
law 11250
subst 11239 11198 10512 11249 11251
subst 11204 11205 11163 11237 11252
* 939 25
+ 11201 4892
= 11254 11255
* 17 252
* 11257 8
* 11257 5
* 11257 1
+ 11259 11260
= 11258 11261
all 11262
spec 74 1080 1469
spec 11263 5 11264
spec 11256 10513 11265
subst 11197 11200 11163 11253 11266
refl 11194
law 11268
subst 11196 11188 11163 11267 11269
+ 1 11191
= 11192 11271
refl 11189
law 11273
subst 11272 10907 10897 10912 11274
subst 11193 11194 11164 11270 11275
* 11014 1
+ 59 4892
= 11277 11278
spec 79 1080 9972
spec 11279 10577 11280
subst 11162 11189 11164 11276 11281
subst 11162 11164 11019 11187 11282
refl 11159
law 11284
subst 11161 11153 11019 11283 11285
+ 1 11156
= 11157 11287
= 11155 1
* 51 10513
+ 218 11290
* 51 10537
+ 5532 11292
= 11293 1
+ 5 11290
+ 17 11292
= 11296 25
spec 56 10513 1469
refl 11295
law 11299
subst 11297 11290 10513 11298 11300
+ 1 11292
= 11293 11302
spec 56 5 1469
refl 11291
law 11305
subst 11303 218 5 11304 11306
subst 11294 11295 10577 11301 11307
* 51 25
+ 5532 55
= 11309 11310
* 51 8
+ 218 55
= 11312 11313
all 11314
spec 74 51 1469
spec 11315 5 11316
spec 11311 10513 11317
subst 11289 11291 10577 11308 11318
refl 11154
law 11320
subst 11288 11152 10577 11319 11321
subst 11158 11159 11020 11286 11322
* 11015 1
+ 55 11277
= 11324 11325
spec 10061 11011 10062
spec 11326 10577 11327
subst 11017 11154 11020 11323 11328
subst 11017 11020 10942 11151 11329
* 11012 502
* 11015 10508
= 11332 11324
refl 11331
law 11334
subst 11333 502 10577 10920 11335
* 1 10508
= 10509 11337
= 723 1
+ 11011 51
+ 11014 51
= 11341 1
+ 51 1080
+ 1 11343
+ 5 289
+ 51 8
= 11345 11346
spec 34 1 1469
spec 33 51 11348
spec 11347 1080 11349
+ 1080 51
+ 1 11351
+ 939 51
+ 5 11353
= 11354 8
+ 939 1
+ 1 939
= 11356 11357
spec 15 1080 1469
spec 11358 51 11359
refl 11352
law 11361
subst 11355 11351 11343 11360 11362
+ 11014 1
+ 5 11356
= 11364 11365
spec 22 1080 9842
spec 11366 51 11367
subst 11342 11352 11344 11363 11368
subst 11342 11344 11012 11350 11369
s 11011
= 1 11341
+ 11011 0
s 11373
+ 11014 0
s 11375
= 11376 193
add0 11011
law 11378
refl 11374
law 11380
subst 11377 11373 11011 11379 11381
addS 11011 0
law 11383
subst 11342 11374 11371 11382 11384
refl 11340
law 11386
subst 11372 11340 11371 11385 11387
= 723 193
= 625 1
* 4966 1
* 5022 5
= 11392 1
+ 55 311
+ 218 4347
= 11395 1
+ 1 311
+ 5 4347
= 11398 8
refl 11397
law 11400
subst 11399 311 1080 4901 11401
+ 1 4347
= 11395 11403
refl 11394
law 11405
subst 11404 55 1 10443 11406
subst 11396 11397 11011 11402 11407
* 5022 1
+ 55 4283
= 11409 11410
spec 10061 112 10062
spec 11411 1 11412
subst 11393 11394 11011 11408 11413
= 625 64
refl 361
law 11416
subst 11415 356 4966 10890 11417
subst 11390 11391 11011 11414 11418
refl 501
law 11420
subst 11389 361 11011 11419 11421
subst 11339 11371 11340 11388 11422
subst 11339 11340 11012 11370 11423
refl 503
law 11425
subst 11338 501 11012 11424 11426
subst 11010 11331 11013 11336 11427
subst 11010 11013 10942 11330 11428
refl 504
law 11430
subst 11009 503 10942 11429 11431
subst 10511 10943 10523 11008 11432
subst 10511 10523 508 10938 11433
gen 11434
gen 11435
gen 11436
gen 11437
mp 513 10507 11438
intro 11439
imp 480 9274
all 11441
imp 11442 89
all 11443
imp 11444 89
imp 204 11445
all 11446
spec 11446 1 1469
spec 92 1 1469
mp 92 11448 11449
intro 11450
imp 360 9274
all 11452
imp 11453 89
all 11454
imp 11455 89
imp 436 11456
imp 11446 11457
all 11458
= 7 0
imp 11460 89
all 11461
imp 11462 89
imp 11463 491
all 11464
imp 11465 89
all 11466
imp 11467 89
imp 97 11468
ind 11446
* 6 112
s 11471
* 11472 1
* 238 0
s 11474
= 11473 11475
imp 11476 89
all 11477
imp 11478 89
imp 11463 11479
all 11480
spec 11466 0 1469
spec 181 1 1469
imp 97 186
imp 236 11484
imp 108 5639
imp 1359 11486
all 11487
spec 125 193 1469
spec 11488 0 11489
spec 11485 1 11490
mp 11463 11491 1469
mp 97 11492 2508
mp 180 11483 11493
intro 11494
dne 11495
intro 11496
gen 11497
mp 11481 11482 11498
intro 11499
intro 11500
mp 11469 11470 11501
spec 8475 5 8476
mp 102 11503 8478
mp 436 11504 1469
mp 204 1469 11505
= 7 618
imp 11507 89
all 11508
imp 11509 89
* 7976 17
s 11511
= 9284 11512
imp 11513 89
all 11514
imp 11515 89
imp 11510 11516
all 11517
imp 11518 89
all 11519
imp 11520 89
* 441 5
= 11522 9473
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
= 113 112
imp 11529 89
all 11530
imp 11531 89
* 571 5
= 11533 9484
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 9265 11540
imp 2129 11541
imp 7974 11542
imp 1263 11543
imp 1590 8020
imp 302 11545
all 11546
* 742 5
s 9509
= 11548 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 436 11556
imp 1563 11557
imp 11547 11558
imp 1628 11559
all 11560
= 59 747
imp 11562 89
all 11563
imp 11564 89
imp 421 11565
imp 302 11566
all 11567
* 775 5
* 7258 1
s 11570
= 11569 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 436 11578
imp 432 11579
imp 11568 11580
imp 1727 11581
all 11582
all 11583
spec 457 112 1469
spec 11584 17 11585
spec 11561 17 11586
spec 11544 5 11587
mp 417 11588 1469
mp 428 11589 1469
spec 92 17 1469
mp 11532 11590 11591
mp 797 11592 1469
= 7 620
imp 11594 89
all 11595
imp 11596 89
* 9614 17
s 11598
= 9642 11599
imp 11600 89
all 11601
imp 11602 89
imp 11597 11603
all 11604
imp 11605 89
all 11606
imp 11607 89
= 7 846
imp 11609 89
all 11610
imp 11611 89
* 8225 1
* 8256 17
s 11614
= 11613 11615
imp 11616 89
all 11617
imp 11618 89
imp 11612 11619
all 11620
imp 11621 89
all 11622
imp 11623 89
* 127 11599
+ 11625 17
* 9614 11626
s 11627
= 9642 11628
imp 11629 89
all 11630
imp 11631 89
imp 11597 11632
all 11633
* 17 9473
+ 11635 1
spec 11622 11636 1469
* 775 1
= 11638 5
imp 11639 89
all 11640
imp 11641 89
s 9719
* 9333 11643
* 112 11643
+ 11645 5
* 7976 11646
s 11647
= 1 11628
* 9614 1
s 11650
* 127 11651
+ 11652 1
* 9614 11653
s 11654
* 9616 11651
= 11655 11656
* 8256 1
s 11658
* 5 11659
+ 11660 1
* 8256 11661
s 11662
* 8256 5
s 11664
* 11665 11659
= 11663 11666
all 11667
spec 468 7976 1469
spec 11668 112 11669
spec 11657 5 11670
refl 11648
law 11672
subst 11649 11648 11644 11671 11673
= 1 127
imp 11675 89
* 9616 11599
= 9642 11677
imp 11678 89
all 11679
imp 11680 89
* 8256 252
s 11682
= 11638 11683
imp 11684 89
all 11685
imp 11686 89
* 11683 5
= 11638 11688
imp 11689 89
all 11690
imp 11691 89
imp 11687 11692
= 9566 17
imp 11694 89
all 11695
imp 11696 89
= 9566 69
imp 11698 89
all 11699
imp 11700 89
imp 11697 11701
all 11702
* 193 569
s 11704
spec 322 11705 1469
spec 11703 9333 11706
spec 11693 11643 11707
= 7 252
imp 11709 89
all 11710
imp 11711 89
= 11613 11683
imp 11713 89
all 11714
imp 11715 89
imp 2676 11716
spec 11717 1 1469
spec 209 127 9220
spec 325 1 1469
spec 324 127 11720
mp 11597 11721 1469
mp 1333 11719 11722
mp 11676 11723 1469
mp 11712 11718 11724
mp 9646 11708 11725
mp 11681 1469 11726
intro 11727
* 8256 112
s 11729
* 11683 11730
= 11613 11731
imp 11732 89
all 11733
imp 11734 89
subst 2688 1 127 1469 2806
* 846 747
s 11737
* 11738 1
= 11739 5
imp 11740 89
all 11741
imp 11742 89
* 11643 9333
= 1 11677
* 9616 1
* 1 9616
= 11746 11747
spec 66 9333 1469
spec 11748 11643 11749
refl 11644
law 11751
subst 11745 11644 11744 11750 11752
* 7228 1
= 11754 11599
imp 11755 89
all 11756
imp 11757 89
= 11739 11730
imp 11759 89
all 11760
imp 11761 89
* 11730 5
= 11739 11763
imp 11764 89
all 11765
imp 11766 89
imp 11762 11767
* 1636 780
s 11769
* 11770 1
= 11771 17
imp 11772 89
all 11773
imp 11774 89
= 11771 69
imp 11776 89
all 11777
imp 11778 89
imp 11775 11779
all 11780
spec 322 7199 1469
spec 11781 11643 11782
spec 11768 9333 11783
* 7199 17
= 11785 11643
spec 11756 17 1469
mp 11786 11787 1469
intro 11788
mp 11758 11784 11789
subst 11743 11744 11644 11753 11790
subst 11735 127 1 11736 11791
mp 11681 1469 11792
intro 11793
mp 11676 11728 11794
intro 11795
dne 11796
subst 11642 11644 11648 11674 11797
intro 11798
gen 11799
mp 11634 11637 11800
intro 11801
mp 11624 1469 11802
intro 11803
gen 11804
mp 11525 1469 11805
intro 11806
dne 11807
mp 11608 1469 11808
intro 11809
gen 11810
mp 11528 11593 11811
intro 11812
dne 11813
mp 11521 1469 11814
intro 11815
gen 11816
mp 11444 11506 11817
intro 11818
dne 11819
intro 11820
intro 11821
gen 11822
mp 11459 11502 11823
mp 11447 11451 11824
intro 11825
intro 11826
gen 11827
gen 11828
mp 500 11440 11829
intro 11830
s 148
* 17 11832
+ 11833 5
* 112 11834
s 11835
= 11836 1
* 17 17
* 5 11838
* 1 11839
+ 6166 10535
+ 11840 11841
+ 51 11842
s 406
* 11844 11832
= 1 11845
= 11845 1
+ 51 10535
+ 51 6166
* 11848 11849
+ 51 10513
+ 51 1443
* 11851 11852
= 11853 1
+ 11840 10535
+ 11849 11855
* 5 10516
+ 11857 10513
+ 11852 11858
= 11859 1
+ 6166 11855
+ 51 11861
+ 1443 11858
+ 51 11863
= 11864 289
+ 11857 1
+ 1443 11866
+ 1443 1
+ 11857 11868
= 11867 11869
+ 6335 8
+ 6335 1
+ 5 11872
= 11871 11873
all 11874
spec 34 6166 1469
spec 11875 11840 11876
spec 11870 10535 11877
refl 11862
law 11879
subst 11865 11861 11842 11878 11880
+ 11852 1
+ 51 11868
= 11882 11883
+ 10057 1
= 11885 11346
all 11886
spec 23 51 1469
spec 11887 6166 11888
spec 11884 11855 11889
subst 11860 11862 11843 11881 11890
* 51 11849
* 10535 11849
+ 11892 11893
* 51 11852
* 10513 11852
+ 11895 11896
= 11897 1
+ 11849 11893
+ 11852 11896
= 11900 11882
= 11896 1
+ 10535 11840
+ 10513 1
+ 1 10513
= 11904 11905
spec 15 10535 1469
spec 11906 11840 11907
* 10535 6166
+ 10820 11909
* 10513 51
* 10513 1443
+ 11911 11912
= 11913 1
+ 10535 11909
+ 10513 11912
= 11916 11904
= 11912 1
* 1 11838
* 5 11919
* 5 10515
* 17 11921
= 11922 1
* 64 11838
spec 10829 11838 10830
* 59 11838
* 69 10515
* 1 10515
= 11927 11928
= 70 6166
spec 66 5 1469
spec 11930 1 11931
refl 11926
law 11933
subst 11929 59 64 11932 11934
= 1 11927
* 148 1
* 112 59
= 11937 11938
all 11939
spec 86 5 1469
spec 11940 1 11941
spec 84 11838 11942
subst 11936 11926 11920 11943 11934
subst 11923 11926 11924 11935 11944
subst 11923 11924 11840 11925 11945
* 17 6166
* 5 11947
* 112 1443
* 17 11949
= 11950 70
= 11949 1
* 6166 17
* 1443 1
* 5 311
= 11954 11955
spec 85 17 4895
spec 11956 17 11957
* 70 17
* 148 112
= 11960 1080
= 311 1080
spec 66 17 1469
spec 11962 1 11963
refl 11959
law 11965
subst 11961 70 6166 11964 11966
= 1 11960
spec 10759 1 10760
spec 11939 17 11969
subst 11968 11959 11947 11970 11966
subst 11952 11959 11953 11967 11971
subst 11952 11953 11919 11958 11972
refl 11948
law 11974
subst 11951 11947 11919 11973 11975
* 17 311
= 10847 11977
spec 11940 17 11941
spec 11978 6166 11979
subst 11918 11948 11920 11976 11980
subst 11918 11920 11840 11946 11981
refl 11915
law 11983
subst 11917 11909 11840 11982 11984
+ 1 11912
= 11913 11986
spec 53 10535 1469
refl 11910
law 11989
subst 11987 10820 10535 11988 11990
subst 11914 11915 11903 11985 11991
* 10513 289
+ 11911 10847
= 11993 11994
* 10537 8
* 10537 5
+ 11997 10756
= 11996 11998
all 11999
spec 74 10535 1469
spec 12000 51 12001
spec 11995 6166 12002
subst 11902 11910 11903 11992 12003
subst 11902 11903 11855 11908 12004
refl 11899
law 12006
subst 11901 11893 11855 12005 12007
+ 1 11896
= 11897 12009
= 11895 1
* 51 51
* 51 6166
+ 12012 12013
* 51 1443
+ 12012 12015
= 12016 1
+ 51 12013
+ 51 12015
= 12019 289
spec 56 6166 1469
refl 12018
law 12022
subst 12020 12013 6166 12021 12023
+ 1 12015
= 12016 12025
spec 56 51 1469
refl 12014
law 12028
subst 12026 12012 51 12027 12029
subst 12017 12018 11849 12024 12030
* 51 289
+ 12012 55
= 12032 12033
spec 11315 51 11316
spec 12034 6166 12035
subst 12011 12014 11849 12031 12036
refl 11894
law 12038
subst 12010 11892 11849 12037 12039
subst 11898 11899 11856 12008 12040
* 11851 1
+ 55 10847
= 12042 12043
spec 10061 10535 10062
spec 12044 11849 12045
subst 11854 11894 11856 12041 12046
subst 11854 11856 11843 11891 12047
* 11848 459
* 11851 11832
= 12050 12042
= 11832 1
+ 6166 51
+ 1 1443
= 11868 12054
spec 15 6166 1469
spec 12055 51 12056
s 6166
+ 1443 51
= 1 12059
= 12059 1
+ 6166 0
s 12062
+ 1443 0
s 12064
= 12065 193
add0 6166
law 12067
refl 12063
law 12069
subst 12066 12062 6166 12068 12070
addS 6166 0
law 12072
subst 12061 12063 12058 12071 12073
refl 12053
law 12075
subst 12060 12053 12058 12074 12076
= 11832 193
refl 459
law 12079
subst 12078 70 6166 11964 12080
subst 12052 12058 12053 12077 12081
subst 12052 12053 11849 12057 12082
refl 12049
law 12084
subst 12051 459 11849 12083 12085
* 1 11832
= 11845 12087
= 11844 1
+ 10535 51
spec 11906 51 11907
s 10535
+ 10513 51
= 1 12093
= 12093 1
+ 10535 0
s 12096
+ 10513 0
s 12098
= 12099 193
add0 10535
law 12101
refl 12097
law 12103
subst 12100 12096 10535 12102 12104
addS 10535 0
law 12106
subst 12095 12097 12092 12105 12107
refl 12090
law 12109
subst 12094 12090 12092 12108 12110
= 11844 193
spec 11962 5 11963
refl 464
law 12114
subst 12112 69 10535 12113 12115
subst 12089 12092 12090 12111 12116
subst 12089 12090 11848 12091 12117
refl 465
law 12119
subst 12088 464 11848 12118 12120
subst 11847 12049 11850 12086 12121
subst 11847 11850 11843 12048 12122
subst 11846 465 11843 12123 12120
+ 11842 51
+ 1443 10513
+ 11857 12126
+ 12127 51
= 12128 1
+ 51 11841
+ 11840 12130
+ 11857 289
+ 51 11866
= 12132 12133
* 17 10540
+ 12135 8
+ 12135 1
+ 5 12137
= 12136 12138
all 12139
spec 34 11840 1469
spec 12140 51 12141
spec 12134 11841 12142
+ 11841 51
+ 11840 12144
+ 12126 51
+ 11857 12146
= 12147 11866
= 12146 1
+ 6166 11848
+ 1443 289
= 12151 11883
spec 11875 51 11876
spec 12152 10535 12153
+ 6166 12090
+ 1443 12093
= 12156 11868
refl 12155
law 12158
subst 12157 12090 11848 12091 12159
+ 12126 1
+ 1443 11904
= 12161 12162
+ 6335 5
+ 12164 1
= 12165 11871
all 12166
spec 23 6166 1469
spec 12167 10535 12168
spec 12163 51 12169
subst 12149 12155 12150 12160 12170
subst 12149 12150 12130 12154 12171
refl 12145
law 12173
subst 12148 12144 12130 12172 12174
+ 12127 1
+ 11857 12161
= 12176 12177
+ 12135 5
+ 12179 1
= 12180 12136
all 12181
spec 23 11840 1469
spec 12182 11841 12183
spec 12178 51 12184
subst 12129 12145 12131 12175 12185
subst 12129 12131 11843 12143 12186
s 11842
= 1 12128
+ 11842 0
s 12190
+ 12127 0
s 12192
= 12193 193
add0 11842
law 12195
refl 12191
law 12197
subst 12194 12190 11842 12196 12198
addS 11842 0
law 12200
subst 12129 12191 12188 12199 12201
refl 12125
law 12203
subst 12189 12125 12188 12202 12204
= 11836 193
= 11835 1
* 1 10535
+ 12208 5
+ 1 12209
* 17 12210
* 5 10513
+ 12212 17
+ 5 12213
* 112 12214
= 12215 1
* 17 12209
+ 70 12217
* 112 12213
+ 148 12219
= 12220 1
+ 6166 12217
+ 1443 12219
= 12223 11868
= 12219 1
* 17 12208
+ 12226 69
* 112 12212
+ 12228 406
= 12229 1
+ 11840 69
+ 11857 406
= 12232 11866
refl 12231
law 12234
subst 12233 69 10535 12113 12235
+ 1 406
= 12229 12237
= 12228 1
* 17 10535
* 1 12240
* 5 11209
= 12242 59
= 11209 1
* 10535 17
spec 11978 17 11979
* 69 17
= 11215 1080
refl 12247
law 12249
subst 12248 69 10535 12113 12250
= 1 11215
* 406 1
* 112 70
= 12253 12254
spec 10759 5 10760
spec 12255 17 12256
subst 12252 12247 12240 12257 12250
subst 12244 12247 12245 12251 12258
subst 12244 12245 11839 12246 12259
refl 12241
law 12261
subst 12243 12240 11839 12260 12262
* 6166 10535
spec 11956 10535 11957
* 70 10535
* 148 10513
= 12267 10514
refl 12266
law 12269
subst 12268 70 6166 11964 12270
= 1 12267
spec 11939 10535 11969
subst 12272 12266 12226 12273 12270
subst 12239 12266 12264 12271 12274
subst 12239 12264 12241 12265 12275
subst 12239 12241 11840 12263 12276
refl 12227
law 12278
subst 12238 12226 11840 12277 12279
subst 12230 12231 11855 12236 12280
+ 12212 1
* 112 12282
+ 12228 311
= 12283 12284
spec 10729 12208 10730
spec 12285 5 12286
subst 12225 12227 11855 12281 12287
refl 12222
law 12289
subst 12224 12217 11855 12288 12290
+ 1 12219
= 12220 12292
refl 12218
law 12294
subst 12293 70 6166 11964 12295
subst 12221 12222 11861 12291 12296
spec 10729 1 10730
spec 9909 12209 12298
subst 12216 12218 11861 12297 12299
subst 12216 11861 11842 11878 12300
= 11835 311
= 11834 1
+ 12209 1
+ 12213 5
= 12305 1
+ 12208 13
+ 12212 8
+ 5 12282
= 12308 12309
* 17 10537
+ 12311 8
+ 12311 1
+ 5 12313
= 12312 12314
all 12315
spec 34 12208 1469
spec 12316 1 12317
spec 12310 5 12318
+ 12208 8
+ 12212 18
= 12321 12282
refl 12320
law 12323
subst 12322 8 13 10099 12324
+ 12213 1
+ 12212 25
= 12326 12327
+ 12311 5
+ 12329 1
= 12330 12312
all 12331
spec 23 12208 1469
spec 12332 5 12333
spec 12328 1 12334
subst 12306 12320 12307 12325 12335
subst 12306 12307 12210 12319 12336
= 11834 13
= 11833 1
* 5 11849
* 17 11852
= 12341 1
+ 5 12208
spec 9243 12208 9244
* 5 6166
+ 9893 12345
* 17 1443
+ 9896 12347
= 12348 1
+ 5 12345
+ 17 12347
= 12351 25
= 12347 1
* 64 17
spec 10829 17 10830
* 59 17
* 69 112
= 12357 1080
refl 12356
law 12359
subst 12358 59 64 11932 12360
= 1 12357
spec 84 17 11942
subst 12362 12356 12345 12363 12360
subst 12353 12356 12354 12361 12364
subst 12353 12354 12208 12355 12365
refl 12350
law 12367
subst 12352 12345 12208 12366 12368
+ 1 12347
= 12348 12370
refl 12346
law 12372
subst 12371 9893 5 4734 12373
subst 12349 12350 12343 12369 12374
spec 9925 6166 9926
subst 12342 12346 12343 12375 12376
subst 12342 12343 12209 12344 12377
= 11833 70
refl 460
law 12380
subst 12379 459 11849 12083 12381
subst 12339 12340 12209 12378 12382
refl 461
law 12384
subst 12338 460 12209 12383 12385
subst 12303 12304 12210 12337 12386
refl 462
law 12388
subst 12302 461 12210 12387 12389
subst 12207 12211 11842 12301 12390
refl 463
law 12392
subst 12206 462 11842 12391 12393
subst 11837 12188 12125 12205 12394
subst 11837 12125 11843 12187 12395
subst 11837 11843 465 12124 12396
gen 12397
gen 12398
gen 12399
mp 469 11831 12400
intro 12401
* 6577 5
* 7199 1
s 12404
= 12403 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
= 58 252
imp 12413 89
all 12414
spec 7973 193 1469
spec 293 1 1469
mp 293 12416 12417
imp 692 186
imp 7824 12419
spec 11488 17 11489
spec 12420 112 12421
+ 193 5
= 12423 17
spec 478 5 1469
+ 6 17
= 12426 1
+ 51 13
+ 168 5
= 1 12429
= 12429 1
+ 4964 5
= 12432 1
+ 51 18
= 12434 289
refl 11346
law 12436
subst 12435 8 13 10099 12437
+ 4964 1
+ 51 25
= 12439 12440
spec 11887 5 11888
spec 12441 1 12442
subst 12433 11346 12428 12438 12443
= 12429 13
= 168 1
+ 5 51
spec 9243 51 9244
= 1 4992
= 4992 1
+ 5 0
s 12451
= 5000 193
add0 5
law 12454
refl 12452
law 12456
subst 12453 12451 5 12455 12457
addS 5 0
law 12459
subst 12450 12452 6 12458 12460
refl 12447
law 12462
subst 12449 12447 6 12461 12463
subst 12446 12447 10057 12448 12464
refl 7
law 12466
subst 12445 6 10057 12465 12467
subst 12431 11885 12428 12444 12468
subst 12430 7 12428 12469 12467
+ 289 5
spec 11887 1 11888
spec 11886 5 12472
= 12426 42
= 6 1
+ 1 51
spec 15 1 1469
spec 14 51 12477
= 1 12447
= 12447 1
+ 1 0
s 12481
= 12452 193
add0 1
law 12484
refl 12482
law 12486
subst 12483 12481 1 12485 12487
addS 1 0
law 12489
subst 12480 12482 193 12488 12490
refl 12476
law 12492
subst 12479 12476 193 12491 12493
subst 12475 12476 289 12478 12494
refl 12423
law 12496
subst 12474 193 289 12495 12497
subst 12427 12471 12428 12473 12498
subst 12427 12428 7 12470 12499
subst 12427 7 17 1469 12500
mp 12424 12425 12501
intro 12502
mp 480 12422 12503
mp 2561 12504 1469
mp 9265 12418 12505
* 8115 5
s 11754
= 12507 12508
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
* 6577 1
* 6576 6576
* 6576 12517
s 12518
= 12516 12519
imp 12520 89
all 12521
= 289 6576
imp 12523 89
all 12524
imp 12525 89
spec 404 437 1469
= 289 625
imp 12528 89
all 12529
imp 12530 89
imp 302 12531
imp 9421 12532
spec 309 168 1469
spec 12533 252 12534
mp 9417 12535 9452
mp 1628 12536 1469
mp 12526 12527 12537
* 620 747
s 12539
* 12540 5
s 11739
= 12541 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
* 618 17
* 618 8114
* 12550 12551
+ 12552 5
* 8115 12553
= 12554 12508
imp 12555 89
all 12556
imp 12557 89
* 356 6576
* 2723 12559
+ 12560 1
spec 12547 12561 1469
* 6577 12561
* 7199 12560
s 12564
= 12563 12565
spec 12556 12560 1469
= 12554 1
* 6577 12560
+ 12569 12516
* 8115 12552
+ 12571 12507
= 12572 1
+ 12569 12519
* 8114 8114
* 8114 12575
s 12576
+ 12571 12577
= 12578 1
* 570 12560
s 12580
+ 12569 12581
* 7137 12552
s 12583
+ 12571 12584
= 12585 1
+ 6577 570
* 12587 12560
s 12588
+ 8115 7137
* 12590 12552
s 12591
* 1 12552
s 12593
= 12592 12594
= 1 7228
= 7228 1
+ 356 168
* 12598 569
s 12599
+ 618 356
* 12601 576
s 12602
= 12603 1
+ 6576 570
s 12605
= 1 12590
+ 8115 1
+ 8114 1
s 12609
= 12608 12610
spec 11 6576 1469
spec 12611 570 12612
refl 12587
law 12614
subst 12607 12587 12606 12613 12615
= 12603 193
* 12601 1
+ 628 361
= 12618 12619
+ 620 5
* 12621 1
+ 8704 59
= 12622 12623
all 12624
spec 80 356 1469
spec 12625 168 12626
spec 12620 569 12627
refl 12600
law 12629
subst 12617 12599 12605 12628 12630
subst 12604 12606 12587 12616 12631
s 3304
= 7228 12633
+ 356 17
s 12635
= 1 12601
addS 356 17
law 12638
refl 12598
law 12640
subst 12637 12598 12636 12639 12641
= 620 193
+ 618 112
= 1 12644
refl 12635
law 12646
subst 12645 12635 127 1469 12647
refl 618
law 12649
subst 12643 127 12635 12648 12650
subst 10068 12636 12598 12642 12651
refl 7199
law 12653
subst 12634 618 12598 12652 12654
subst 12597 12600 12587 12632 12655
subst 12596 7199 12587 12656 12654
refl 12589
law 12658
subst 12595 12587 7199 12657 12659
+ 12569 12580
s 12661
+ 12571 12583
s 12663
= 12664 193
= 1 12591
* 12590 1
* 8115 1
* 7137 1
+ 12668 12669
= 12667 12670
+ 12540 5
* 12672 1
* 12540 1
+ 12674 59
= 12673 12675
all 12676
spec 80 6577 1469
spec 12677 570 12678
spec 12671 12560 12679
refl 12588
law 12681
subst 12666 12588 12661 12680 12682
refl 12662
law 12684
subst 12665 12661 12588 12683 12685
addS 12569 12580
law 12687
subst 12586 12662 12589 12686 12688
subst 12586 12589 12565 12660 12689
+ 12571 193
= 12578 12691
= 1 12583
= 12583 1
* 168 2723
* 569 12559
* 12695 12696
* 576 12551
* 1 12698
= 12699 12576
* 356 12550
= 1 12701
= 12701 1
* 168 5
* 356 12704
* 356 17
* 618 12706
= 12707 628
refl 12705
law 12709
subst 12708 12704 569 1469 12710
+ 12212 1443
+ 10535 12712
+ 5 12713
= 1 12707
= 12707 1
+ 5 10535
* 4966 12717
* 5022 10518
= 12719 1
+ 12717 12712
+ 10518 1
+ 17 11904
= 12722 12723
spec 9800 10535 9801
spec 12724 12712 12725
* 51 12717
* 112 12717
+ 12727 12728
* 51 10518
* 127 10518
+ 12730 12731
= 12732 1
+ 12717 12728
+ 10518 12731
= 12735 12722
= 12731 1
+ 1443 12212
+ 1 6335
= 11872 12739
spec 15 1443 1469
spec 12740 12212 12741
* 112 10535
+ 148 12743
* 127 10513
+ 146 12745
= 12746 1
+ 1443 12743
+ 6335 12745
= 12749 11872
= 12745 1
* 5 406
* 17 4657
= 12753 70
refl 12752
law 12755
subst 12754 406 10513 10916 12756
* 1443 17
* 6335 1
* 17 4283
= 12759 12760
spec 11940 112 11941
spec 12761 17 12762
* 148 17
* 146 112
= 12765 1080
refl 12764
law 12767
subst 12766 148 1443 11244 12768
= 1 12765
* 146 1
* 127 70
= 12771 12772
spec 4913 5 4914
spec 12773 17 12774
subst 12770 12764 12743 12775 12768
subst 12751 12764 12758 12769 12776
subst 12751 12758 12752 12763 12777
subst 12751 12752 12212 12757 12778
refl 12748
law 12780
subst 12750 12743 12212 12779 12781
+ 1 12745
= 12746 12783
refl 12744
law 12785
subst 12784 148 1443 11244 12786
subst 12747 12748 12738 12782 12787
* 127 25
+ 146 4283
= 12789 12790
* 252 8
+ 4909 4288
= 12792 12793
all 12794
spec 74 112 1469
spec 12795 5 12796
spec 12791 10535 12797
subst 12737 12744 12738 12788 12798
subst 12737 12738 12712 12742 12799
refl 12734
law 12801
subst 12736 12728 12712 12800 12802
+ 1 12731
= 12732 12804
= 12730 1
* 51 10535
+ 218 12807
+ 5532 11290
= 12809 1
+ 5 12807
+ 17 11290
= 12812 25
spec 56 10535 1469
refl 12811
law 12815
subst 12813 12807 10535 12814 12816
+ 1 11290
= 12809 12818
refl 12808
law 12820
subst 12819 218 5 11304 12821
subst 12810 12811 12717 12817 12822
spec 11311 10535 11317
subst 12806 12808 12717 12823 12824
refl 12729
law 12826
subst 12805 12727 12717 12825 12827
subst 12733 12734 12721 12803 12828
spec 11411 12717 11412
subst 12720 12729 12721 12829 12830
subst 12720 12721 12714 12726 12831
* 4966 12704
* 5022 12706
= 12834 11409
= 12706 1
* 4964 5
* 4966 17
= 12838 1
+ 218 69
+ 5532 406
= 12841 1
+ 5 69
+ 17 406
= 12844 25
refl 12843
law 12846
subst 12845 69 10535 12113 12847
= 12841 12237
refl 12840
law 12850
subst 12849 218 5 11304 12851
subst 12842 12843 12717 12848 12852
= 11391 11394
spec 10061 17 10062
spec 12854 5 12855
subst 12839 12840 12717 12853 12856
= 12706 6166
refl 12704
law 12859
subst 12858 168 4964 5012 12860
subst 12836 12837 12717 12857 12861
refl 12833
law 12863
subst 12835 12704 12717 12862 12864
* 1 12706
= 12707 12866
subst 12867 356 4966 10890 12710
subst 12716 12833 12718 12865 12868
subst 12716 12718 12714 12832 12869
subst 12715 12705 12714 12870 12710
+ 5 1443
* 4964 12872
+ 17 6335
* 4966 12874
= 12875 1
+ 10535 12212
+ 12872 12877
+ 10513 12311
+ 12874 12879
= 12880 1
+ 1443 12877
+ 5 12882
+ 6335 12879
+ 17 12884
= 12885 25
= 12884 1
+ 10535 12738
+ 6335 12311
+ 10513 12889
= 12890 11904
refl 12888
law 12892
subst 12891 12738 12712 12742 12893
+ 6335 11904
+ 10513 11872
= 12895 12896
+ 854 8
+ 854 1
+ 5 12899
= 12898 12900
all 12901
spec 34 1443 1469
spec 12902 10535 12903
spec 12897 12212 12904
subst 12887 12888 12713 12894 12905
refl 12883
law 12907
subst 12886 12882 12713 12906 12908
+ 12874 1
+ 17 11872
= 12910 12911
spec 9800 1443 9801
spec 12912 12877 12913
subst 12881 12883 12714 12909 12914
* 51 12872
* 17 12872
+ 12916 12917
* 51 12874
* 112 12874
+ 12919 12920
= 12921 1
+ 12872 12917
+ 12874 12920
= 12924 12910
= 12920 1
+ 69 12347
* 112 6335
+ 406 12928
= 12929 1
+ 10535 12347
+ 10513 12928
= 12932 11904
= 12928 1
* 10535 112
spec 11978 112 11979
* 406 127
= 12937 4208
refl 12357
law 12939
subst 12938 69 10535 12113 12940
= 1 12937
spec 12255 112 12256
subst 12942 12357 12347 12943 12940
subst 12934 12357 12935 12941 12944
subst 12934 12935 12212 12936 12945
refl 12931
law 12947
subst 12933 12347 12212 12946 12948
+ 1 12928
= 12929 12950
refl 12927
law 12952
subst 12951 69 10535 12113 12953
subst 12930 12931 12877 12949 12954
* 112 25
+ 406 311
= 12956 12957
spec 10729 5 10730
spec 12958 1443 12959
subst 12926 12927 12877 12955 12960
refl 12923
law 12962
subst 12925 12917 12877 12961 12963
+ 1 12920
= 12921 12965
= 12919 1
+ 218 12015
* 51 6335
+ 5532 12969
= 12970 1
+ 5 12015
+ 17 12969
= 12973 25
spec 56 1443 1469
refl 12972
law 12976
subst 12974 12015 1443 12975 12977
+ 1 12969
= 12970 12979
refl 12968
law 12981
subst 12980 218 5 11304 12982
subst 12971 12972 12872 12978 12983
spec 11311 1443 11317
subst 12967 12968 12872 12984 12985
refl 12918
law 12987
subst 12966 12916 12872 12986 12988
subst 12922 12923 12878 12964 12989
spec 12854 12872 12855
subst 12876 12918 12878 12990 12991
subst 12876 12878 12714 12915 12992
* 4964 2723
* 4966 12550
= 12995 11391
= 12550 1
* 4966 5
* 5022 17
= 12999 1
+ 218 148
+ 5532 146
= 13002 1
+ 5 148
+ 17 146
= 13005 25
refl 13004
law 13007
subst 13006 148 1443 11244 13008
+ 1 146
= 13002 13010
refl 13001
law 13012
subst 13011 218 5 11304 13013
subst 13003 13004 12872 13009 13014
spec 11411 5 11412
subst 13000 13001 12872 13015 13016
= 12550 6166
refl 2723
law 13019
subst 13018 356 4966 10890 13020
subst 12997 12998 12872 13017 13021
refl 12994
law 13023
subst 12996 2723 12872 13022 13024
* 1 12550
= 12701 13026
refl 12695
law 13028
subst 13027 168 4964 5012 13029
subst 12703 12994 12873 13025 13030
subst 12703 12873 12714 12993 13031
subst 12703 12714 12705 12871 13032
subst 12703 12705 6576 12711 13033
subst 12702 12695 6576 13034 13029
* 8114 1
= 13036 12576
= 1 12698
= 12698 1
* 569 356
* 13040 6576
* 576 618
* 13042 8114
* 1 8114
= 13043 13044
* 576 1
= 13046 3304
spec 66 569 1469
spec 13047 356 13048
refl 13041
law 13050
subst 13045 13040 6576 13049 13051
= 1 13043
* 13042 1
* 576 628
= 13054 13055
* 747 5
* 13057 1
* 747 59
= 13058 13059
all 13060
spec 86 569 1469
spec 13061 356 13062
spec 13056 6576 13063
subst 13053 13041 12696 13064 13051
subst 13039 13041 12517 13052 13065
refl 12696
law 13067
subst 13038 12696 12517 13066 13068
refl 12518
law 13070
subst 13037 12517 12696 13069 13071
subst 12700 6576 12695 13035 13072
* 12550 1
* 7137 13074
* 12701 13046
= 13075 13076
* 7183 59
* 747 1
* 625 13079
= 13078 13080
all 13081
* 5446 59
* 1053 70
= 13083 13084
all 13085
all 13086
spec 412 168 1469
spec 13087 569 13088
spec 13082 2723 13089
spec 13077 12559 13090
subst 12694 12697 12518 13073 13091
refl 12580
law 13093
subst 12693 12580 12518 13092 13094
refl 12574
law 13096
subst 12692 12518 12580 13095 13097
subst 12579 12582 12565 12690 13098
+ 12571 1
= 12572 13100
refl 12570
law 13102
subst 13101 12516 12519 1469 13103
subst 12573 12574 12565 13099 13104
+ 12552 1
* 8115 13106
+ 12571 12668
= 13107 13108
* 12540 8
+ 12541 12674
= 13110 13111
all 13112
spec 74 6577 1469
spec 13113 12560 13114
spec 13109 1 13115
subst 12568 12570 12565 13105 13116
mp 12566 12567 13117
intro 13118
mp 12558 12562 13119
intro 13120
mp 12549 1469 13121
intro 13122
gen 13123
mp 12522 12538 13124
intro 13125
dne 13126
mp 12515 1469 13127
intro 13128
gen 13129
mp 12415 12506 13130
intro 13131
dne 13132
mp 12412 1469 13133
intro 13134
gen 13135
mp 435 1469 13136
intro 13137
dne 13138
intro 13139
intro 13140
intro 13141
intro 13142
gen 13143
gen 13144
gen 13145
gen 13146
mp 458 12402 13147
intro 13148
* 4657 69
= 13150 1
* 112 83
* 112 69
* 127 13153
= 13154 1
* 112 10828
* 146 148
= 1 13157
spec 12773 70 12774
refl 408
law 13160
subst 13158 408 13156 13159 13161
= 13154 4283
= 13153 1
* 17 148
= 1 13165
= 13165 1
= 13165 70
refl 10828
law 13169
subst 13168 70 6166 11964 13170
subst 13167 12345 12208 12366 13171
subst 13166 10828 12208 13172 13170
* 17 64
= 12743 1
* 1 69
= 12752 59
refl 13176
law 13178
subst 13177 69 10535 12113 13179
* 6166 5
spec 11956 5 11957
* 70 5
= 12764 6166
refl 13183
law 13185
subst 13184 70 6166 11964 13186
= 1 12764
spec 11939 5 11969
subst 13188 13183 13174 13189 13186
subst 13175 13183 13181 13187 13190
subst 13175 13181 13176 13182 13191
subst 13175 13176 12208 13180 13192
= 13153 311
refl 83
law 13195
subst 13194 59 64 11932 13196
subst 13164 13174 12208 13193 13197
subst 13164 12208 10828 13173 13198
refl 13152
law 13200
subst 13163 83 10828 13199 13201
subst 13155 13156 408 13162 13202
spec 11224 59 11225
subst 13151 13152 408 13203 13204
gen 13205
gen 13206
gen 13207
gen 13208
mp 413 13149 13209
intro 13210
spec 395 1 1469
mp 302 13212 1469
* 168 1
* 17 11838
s 13215
= 13214 13216
imp 13217 89
all 13218
imp 13219 89
s 59
* 6 13221
= 13222 399
spec 13218 13221 1469
s 64
* 193 13225
* 1 1
* 1 13227
s 13228
= 13226 13229
subst 2404 5 193 1469 2506
* 6 5
s 13232
* 6818 13233
= 13234 1
+ 13227 13228
+ 13227 13236
+ 13227 13237
+ 1 13238
+ 1 13239
+ 1 13240
+ 51 13241
+ 51 13242
* 193 193
* 193 13244
s 13245
* 6 6
* 6 13247
s 13248
= 1 13249
= 13249 1
+ 13242 51
+ 397 398
+ 397 13253
+ 397 13254
+ 5 13255
+ 5 13256
+ 5 13257
+ 51 13258
+ 13259 51
= 13260 1
+ 13241 51
+ 51 13262
+ 13258 51
+ 51 13264
= 13265 289
= 13264 1
+ 51 13240
+ 1 13268
spec 11347 13240 11349
+ 13240 51
+ 1 13271
+ 13257 51
+ 5 13273
= 13274 8
= 13273 1
+ 51 13239
+ 1 13277
spec 11347 13239 11349
+ 13239 51
+ 1 13280
+ 13256 51
+ 5 13282
= 13283 8
= 13282 1
+ 51 13238
+ 1 13286
spec 11347 13238 11349
+ 13238 51
+ 1 13289
+ 13255 51
+ 5 13291
= 13292 8
= 13291 1
+ 51 13237
+ 13227 13295
+ 397 289
+ 397 1
+ 51 13298
= 13297 13299
+ 11838 8
+ 11838 1
+ 5 13302
= 13301 13303
all 13304
spec 34 13227 1469
spec 13305 51 13306
spec 13300 13237 13307
+ 13237 51
+ 13227 13309
+ 13254 51
+ 397 13311
= 13312 13298
= 13311 1
+ 51 13236
+ 13227 13315
spec 13300 13236 13307
+ 13236 51
+ 13227 13318
+ 13253 51
+ 397 13320
= 13321 13298
= 13320 1
+ 51 13228
+ 13227 13324
spec 13300 13228 13307
+ 13228 51
+ 13227 13327
+ 398 51
+ 397 13329
= 13330 13298
+ 398 1
+ 1 398
= 13332 13333
spec 15 13228 1469
spec 13334 51 13335
refl 13328
law 13337
subst 13331 13327 13324 13336 13338
+ 13253 1
+ 397 13332
= 13340 13341
+ 11838 5
+ 13343 1
= 13344 13301
all 13345
spec 23 13227 1469
spec 13346 13228 13347
spec 13342 51 13348
subst 13323 13328 13325 13339 13349
subst 13323 13325 13315 13326 13350
refl 13319
law 13352
subst 13322 13318 13315 13351 13353
+ 13254 1
+ 397 13340
= 13355 13356
spec 13346 13236 13347
spec 13357 51 13358
subst 13314 13319 13316 13354 13359
subst 13314 13316 13295 13317 13360
refl 13310
law 13362
subst 13313 13309 13295 13361 13363
+ 13255 1
+ 397 13355
= 13365 13366
spec 13346 13237 13347
spec 13367 51 13368
subst 13294 13310 13296 13364 13369
subst 13294 13296 13286 13308 13370
refl 13290
law 13372
subst 13293 13289 13286 13371 13373
+ 13256 1
+ 5 13365
= 13375 13376
spec 22 13238 9842
spec 13377 51 13378
subst 13285 13290 13287 13374 13379
subst 13285 13287 13277 13288 13380
refl 13281
law 13382
subst 13284 13280 13277 13381 13383
+ 13257 1
+ 5 13375
= 13385 13386
spec 22 13239 9842
spec 13387 51 13388
subst 13276 13281 13278 13384 13389
subst 13276 13278 13268 13279 13390
refl 13272
law 13392
subst 13275 13271 13268 13391 13393
+ 13258 1
+ 5 13385
= 13395 13396
spec 22 13240 9842
spec 13397 51 13398
subst 13267 13272 13269 13394 13399
subst 13267 13269 13242 13270 13400
refl 13263
law 13402
subst 13266 13262 13242 13401 13403
+ 13259 1
+ 51 13395
= 13405 13406
spec 11887 13241 11888
spec 13407 51 13408
subst 13261 13263 13243 13404 13409
s 13242
= 1 13260
+ 13242 0
s 13413
+ 13259 0
s 13415
= 13416 193
add0 13242
law 13418
refl 13414
law 13420
subst 13417 13413 13242 13419 13421
addS 13242 0
law 13423
subst 13261 13414 13411 13422 13424
refl 13252
law 13426
subst 13412 13252 13411 13425 13427
= 13249 193
= 13248 1
+ 1 13227
+ 1 13431
+ 51 13432
* 289 13433
+ 5 397
+ 5 13435
+ 51 13436
* 10057 13437
= 13438 1
+ 1 13237
+ 13433 13440
+ 5 13254
+ 13437 13442
= 13443 1
+ 13432 13440
+ 51 13445
+ 13436 13442
+ 51 13447
= 13448 289
= 13447 1
+ 13431 13440
+ 1 13451
+ 13435 13442
+ 5 13453
= 13454 8
= 13453 1
+ 13227 13440
+ 1 13457
+ 397 13442
+ 5 13459
= 13460 8
+ 397 8
+ 5 13298
= 13462 13463
spec 13305 1 13306
spec 13464 13237 13465
refl 13458
law 13467
subst 13461 13457 13239 13466 13468
+ 13435 1
= 13470 13463
spec 22 13227 9842
spec 13471 13440 13472
subst 13456 13458 13240 13469 13473
refl 13452
law 13475
subst 13455 13451 13240 13474 13476
+ 13436 1
+ 5 13470
= 13478 13479
spec 22 13431 9842
spec 13480 13440 13481
subst 13450 13452 13241 13477 13482
refl 13446
law 13484
subst 13449 13445 13241 13483 13485
+ 13437 1
+ 51 13478
= 13487 13488
spec 11887 13432 11888
spec 13489 13440 13490
subst 13444 13446 13242 13486 13491
* 51 13433
* 1 13433
+ 13493 13494
* 51 13437
* 5 13437
+ 13496 13497
= 13498 1
+ 13433 13494
+ 13437 13497
= 13501 13487
= 13497 1
* 1 13432
+ 52 13504
* 5 13436
+ 9893 13506
= 13507 1
+ 1 13504
+ 5 13506
= 13510 8
= 13506 1
* 1 13431
+ 13227 13513
* 5 13435
+ 397 13515
= 13516 13298
* 5 8
+ 397 59
= 13518 13519
spec 73 1 9946
spec 13520 13227 13521
refl 13514
law 13523
subst 13517 13513 13236 13522 13524
spec 13520 13431 13521
subst 13512 13514 13237 13525 13526
refl 13509
law 13528
subst 13511 13504 13237 13527 13529
+ 1 13506
= 13507 13531
refl 13505
law 13533
subst 13532 52 1 9954 13534
subst 13508 13509 13440 13530 13535
spec 9961 13432 9962
subst 13503 13505 13440 13536 13537
refl 13500
law 13539
subst 13502 13494 13440 13538 13540
+ 1 13497
= 13498 13542
= 13496 1
* 51 13432
+ 12012 13545
* 51 13436
+ 12012 13547
= 13548 1
+ 51 13545
+ 51 13547
= 13551 289
= 13547 1
* 51 13431
+ 55 13554
* 51 13435
+ 218 13556
= 13557 1
+ 1 13554
+ 5 13556
= 13560 8
= 13556 1
* 51 13227
+ 55 13563
* 51 397
+ 218 13565
= 13566 1
+ 1 13563
+ 5 13565
= 13569 8
spec 56 13227 1469
refl 13568
law 13572
subst 13570 13563 13227 13571 13573
+ 1 13565
= 13566 13575
refl 13564
law 13577
subst 13576 55 1 10443 13578
subst 13567 13568 13431 13574 13579
spec 11315 1 11316
spec 11314 13227 13581
subst 13562 13564 13431 13580 13582
refl 13559
law 13584
subst 13561 13554 13431 13583 13585
+ 1 13556
= 13557 13587
refl 13555
law 13589
subst 13588 55 1 10443 13590
subst 13558 13559 13432 13586 13591
spec 11314 13431 13581
subst 13553 13555 13432 13592 13593
refl 13550
law 13595
subst 13552 13545 13432 13594 13596
+ 1 13547
= 13548 13598
refl 13546
law 13600
subst 13599 12012 51 12027 13601
subst 13549 13550 13433 13597 13602
spec 12034 13432 12035
subst 13544 13546 13433 13603 13604
refl 13495
law 13606
subst 13543 13493 13433 13605 13607
subst 13499 13500 13441 13541 13608
spec 10061 1 10062
spec 10060 13433 13610
subst 13439 13495 13441 13609 13611
subst 13439 13441 13242 13492 13612
* 289 13244
* 10057 13247
= 13615 10058
= 13247 1
* 289 289
* 10057 10057
= 13619 1
+ 289 13431
spec 11886 13431 12472
* 1 289
+ 12032 13623
* 51 10057
* 5 10057
+ 13625 13626
= 13627 1
+ 289 13623
+ 10057 13626
= 13630 11885
= 13626 1
+ 52 13227
+ 9893 397
+ 1 397
= 13634 13635
refl 13633
law 13637
subst 13636 52 1 9954 13638
spec 9961 1 9962
subst 13632 13633 13431 13639 13640
refl 13629
law 13642
subst 13631 13623 13431 13641 13643
+ 1 13626
= 13627 13645
= 13625 1
+ 12012 218
= 13648 1
+ 51 55
+ 51 218
= 13651 289
refl 13650
law 13653
subst 13652 55 1 10443 13654
+ 1 218
= 13648 13656
refl 12033
law 13658
subst 13657 12012 51 12027 13659
subst 13649 13650 289 13655 13660
spec 12034 1 12035
subst 13647 12033 289 13661 13662
refl 13624
law 13664
subst 13646 12032 289 13663 13665
subst 13628 13629 13621 13644 13666
spec 10060 289 13610
subst 13620 13624 13621 13667 13668
subst 13620 13621 13433 13622 13669
* 289 193
* 10057 6
= 13672 10058
refl 13671
law 13674
subst 13673 193 289 12495 13675
* 1 6
= 13247 13677
refl 13244
law 13679
subst 13678 193 289 12495 13680
subst 13617 13671 13618 13676 13681
subst 13617 13618 13433 13670 13682
refl 13614
law 13684
subst 13616 13244 13433 13683 13685
* 1 13247
= 13248 13687
refl 13245
law 13689
subst 13688 193 289 12495 13690
subst 13430 13614 13434 13686 13691
subst 13430 13434 13242 13613 13692
refl 13246
law 13694
subst 13429 13245 13242 13693 13695
subst 13251 13411 13252 13428 13696
subst 13251 13252 13243 13410 13697
subst 13250 13246 13243 13698 13695
+ 51 289
+ 51 13431
* 13700 13701
+ 51 10057
+ 51 13435
* 13703 13704
= 13705 1
+ 1 13440
+ 51 13707
+ 13701 13708
+ 5 13442
+ 51 13710
+ 13704 13711
= 13712 1
+ 13431 13708
+ 51 13714
+ 13435 13711
+ 51 13716
= 13717 289
= 13716 1
+ 13227 13708
+ 1 13720
+ 397 13711
+ 5 13722
= 13723 8
= 13722 1
+ 13227 13707
+ 51 13726
+ 397 13710
+ 51 13728
= 13729 289
= 13728 1
spec 13464 13440 13465
subst 13731 13458 13240 13469 13732
refl 13727
law 13734
subst 13730 13726 13240 13733 13735
spec 13300 13707 13307
subst 13725 13727 13268 13736 13737
refl 13721
law 13739
subst 13724 13720 13268 13738 13740
spec 13471 13708 13472
subst 13719 13721 13269 13741 13742
subst 13719 13269 13242 13270 13743
refl 13715
law 13745
subst 13718 13714 13242 13744 13746
+ 13704 1
+ 51 13470
= 13748 13749
spec 11887 13431 11888
spec 13750 13708 13751
subst 13713 13715 13243 13747 13752
* 51 13701
* 289 13701
+ 13754 13755
* 51 13704
* 10057 13704
+ 13757 13758
= 13759 1
+ 13701 13755
+ 13704 13758
= 13762 13748
= 13758 1
+ 1 13236
+ 13701 13765
+ 5 13253
+ 13704 13767
= 13768 1
+ 13431 13765
+ 51 13770
+ 13435 13767
+ 51 13772
= 13773 289
= 13772 1
+ 13227 13765
+ 1 13776
+ 397 13767
+ 5 13778
= 13779 8
spec 13464 13236 13465
refl 13777
law 13782
subst 13780 13776 13440 13781 13783
spec 13471 13765 13472
subst 13775 13777 13707 13784 13785
refl 13771
law 13787
subst 13774 13770 13707 13786 13788
spec 13750 13765 13751
subst 13769 13771 13708 13789 13790
* 1 13701
+ 13754 13792
* 5 13704
+ 13757 13794
= 13795 1
+ 13701 13792
+ 13704 13794
= 13798 13748
= 13794 1
+ 52 13513
+ 9893 13515
= 13802 1
+ 1 13513
+ 5 13515
= 13805 8
refl 13804
law 13807
subst 13806 13513 13236 13522 13808
+ 1 13515
= 13802 13810
refl 13801
law 13812
subst 13811 52 1 9954 13813
subst 13803 13804 13765 13809 13814
spec 9961 13431 9962
subst 13800 13801 13765 13815 13816
refl 13797
law 13818
subst 13799 13792 13765 13817 13819
+ 1 13794
= 13795 13821
= 13757 1
+ 12012 13554
+ 12012 13556
= 13825 1
+ 51 13554
+ 51 13556
= 13828 289
refl 13827
law 13830
subst 13829 13554 13431 13583 13831
= 13825 13587
refl 13824
law 13834
subst 13833 12012 51 12027 13835
subst 13826 13827 13701 13832 13836
spec 12034 13431 12035
subst 13823 13824 13701 13837 13838
refl 13793
law 13840
subst 13822 13754 13701 13839 13841
subst 13796 13797 13766 13820 13842
spec 10060 13701 13610
subst 13764 13793 13766 13843 13844
subst 13764 13766 13708 13791 13845
refl 13761
law 13847
subst 13763 13755 13708 13846 13848
+ 1 13758
= 13759 13850
refl 13756
law 13852
subst 13851 13754 13701 13839 13853
subst 13760 13761 13709 13849 13854
* 13703 1
+ 55 10058
= 13856 13857
spec 10061 289 10062
spec 13858 13701 13859
subst 13706 13756 13709 13855 13860
subst 13706 13709 13243 13753 13861
* 193 1
s 13863
* 13700 13864
* 13703 13233
= 13866 13856
= 13233 1
+ 13431 51
+ 13435 51
= 13870 1
+ 51 13227
+ 1 13872
spec 11347 13227 11349
+ 13227 51
+ 1 13875
+ 397 51
+ 5 13877
= 13878 8
= 13298 13635
spec 15 13227 1469
spec 13880 51 13881
refl 13876
law 13883
subst 13879 13875 13872 13882 13884
spec 13471 51 13472
subst 13871 13876 13873 13885 13886
subst 13871 13873 13701 13874 13887
s 13431
= 1 13870
+ 13431 0
s 13891
+ 13435 0
s 13893
= 13894 193
add0 13431
law 13896
refl 13892
law 13898
subst 13895 13891 13431 13897 13899
addS 13431 0
law 13901
subst 13871 13892 13889 13900 13902
refl 13869
law 13904
subst 13890 13869 13889 13903 13905
= 13233 193
= 13232 1
* 289 1
* 10057 5
= 13910 1
+ 55 13227
+ 218 397
= 13913 13635
refl 13912
law 13915
subst 13914 55 1 10443 13916
spec 10060 1 13610
subst 13911 13912 13431 13917 13918
= 13232 64
refl 13863
law 13921
subst 13920 193 289 12495 13922
subst 13908 13909 13431 13919 13923
refl 13864
law 13925
subst 13907 13863 13431 13924 13926
subst 13868 13889 13869 13906 13927
subst 13868 13869 13701 13888 13928
refl 13865
law 13930
subst 13867 13864 13701 13929 13931
* 1 13233
= 13234 13933
s 193
= 6818 1
+ 289 51
+ 10057 51
= 13938 1
+ 51 12476
+ 51 12447
= 13941 289
refl 13940
law 13943
subst 13942 12476 289 12478 13944
spec 11886 51 12472
subst 13939 13940 13700 13945 13946
s 289
= 1 13938
+ 289 0
s 13950
+ 10057 0
s 13952
= 13953 193
add0 289
law 13955
refl 13951
law 13957
subst 13954 13950 289 13956 13958
addS 289 0
law 13960
subst 13939 13951 13948 13959 13961
refl 13937
law 13963
subst 13949 13937 13948 13962 13964
= 6818 193
refl 13935
law 13967
subst 13966 193 289 12495 13968
subst 13936 13948 13937 13965 13969
subst 13936 13937 13700 13947 13970
* 13935 13864
refl 13972
law 13973
subst 13934 13935 13700 13971 13974
subst 13235 13865 13702 13932 13975
subst 13235 13702 13243 13862 13976
subst 13235 13243 13246 13699 13977
subst 13230 193 5 13231 13978
mp 13223 13224 13979
intro 13980
mp 13220 1469 13981
intro 13982
gen 13983
mp 196 13213 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 405 13211 13989
intro 13990
spec 198 1 1469
mp 302 4158 1469
mp 2369 13993 4165
intro 13994
mp 192 13992 13995
intro 13996
gen 13997
mp 396 13991 13998
intro 13999
imp 383 89
all 14001
= 8496 17
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 673 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
* 193 5
spec 373 14013 1469
spec 14012 17 14014
imp 681 89
all 14016
imp 14017 89
spec 14016 1 1469
imp 8503 681
* 438 1
+ 14021 5
= 14022 569
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 6300 14027
imp 14028 89
imp 14029 6309
all 14030
= 376 576
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 242 14036
imp 14037 89
= 576 244
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 242 14043
imp 14044 89
imp 14038 14045
all 14046
all 14047
spec 387 112 1469
spec 14048 17 14049
spec 14031 5 14050
spec 14020 1 14051
mp 383 14052 1469
mp 251 14019 14053
intro 14054
mp 14018 1469 14055
intro 14056
gen 14057
mp 14002 14015 14058
intro 14059
dne 14060
gen 14061
gen 14062
gen 14063
mp 394 14000 14064
intro 14065
mp 382 1469 8642
intro 14067
dne 14068
mp 242 1469 14069
mp 380 1469 1469
intro 14071
intro 14072
mp 382 1469 14073
intro 14074
dne 14075
spec 521 1 1469
= 252 1
= 1 8655
subst 14079 376 127 1469 8666
subst 14078 376 244 8667 14080
mp 245 14077 14081
intro 14082
mp 523 1469 14083
intro 14084
gen 14085
mp 379 14076 14086
intro 14087
dne 14088
mp 248 14070 14089
intro 14090
intro 14091
gen 14092
gen 14093
gen 14094
gen 14095
mp 388 14066 14096
intro 14097
= 362 168
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 360 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 372 14108
all 14109
= 7 168
imp 14111 89
all 14112
imp 14113 89
+ 13214 5
= 14115 0
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
ind 372
+ 58 0
= 14127 0
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 293 14132
imp 14133 89
spec 14123 0 1469
mp 293 1469 12417
* 193 0
+ 14137 0
= 14138 0
spec 14129 0 1469
* 6 0
+ 14141 0
= 14142 1
mul0 193
law 14144
add0 14137
law 14146
subst 14143 14137 0 14145 14147
mp 14139 14140 14148
intro 14149
mp 14131 14136 14150
intro 14151
mp 14134 14135 14152
intro 14153
mp 14125 14126 14154
+ 628 5
= 14156 356
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 11510 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
mp 366 1469 1469
intro 14167
intro 14168
mp 368 1469 14169
intro 14170
dne 14171
+ 8704 5
= 14173 618
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 11597 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
= 6 356
imp 14184 89
= 6515 618
imp 14186 89
all 14187
imp 14188 89
+ 628 168
= 14190 356
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
spec 14181 6 1469
imp 12446 89
= 6520 5
imp 14200 89
all 14201
imp 14202 89
imp 14199 14203
imp 5639 14204
spec 210 6 1469
spec 14205 356 14206
mp 7845 14207 1469
mp 14185 14208 1469
mp 14189 1469 14209
+ 361 6
= 14211 168
spec 14192 1 1469
+ 625 168
= 14214 1
s 362
s 8688
= 14217 193
refl 14216
law 14219
subst 14218 362 17 1469 14220
addS 361 5
law 14222
subst 14215 14216 168 14221 14223
mp 14212 14213 14224
intro 14225
mp 14194 14210 14226
intro 14227
mp 14197 14198 14228
intro 14229
mp 14183 1469 14230
intro 14231
+ 628 0
= 14233 356
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 9421 14238
imp 14239 89
spec 14181 0 1469
spec 293 112 1469
mp 9421 1469 14242
* 356 193
+ 14244 0
= 14245 168
spec 14235 193 1469
+ 9127 0
= 14248 1
+ 361 356
= 8972 1
+ 64 1
+ 64 168
= 14252 14253
= 1 618
= 1 168
refl 6
law 14257
subst 14256 6 356 1469 14258
refl 356
law 14260
subst 14255 356 6 14259 14261
+ 58 6
refl 14263
law 14264
subst 14254 6 356 14262 14265
subst 14251 14211 168 14224 14266
mulS 356 1
law 14268
add0 14244
law 14270
subst 14249 14244 14250 14269 14271
subst 14249 14250 168 14267 14272
mp 14246 14247 14273
intro 14274
mp 14237 14243 14275
intro 14276
mp 14240 14241 14277
intro 14278
mp 14183 1469 14279
intro 14280
mp 14185 14232 14281
intro 14282
dne 14283
mp 14183 1469 14284
intro 14285
gen 14286
mp 365 14172 14287
intro 14288
dne 14289
intro 14290
mp 368 1469 8862
intro 14292
dne 14293
mp 360 14291 14294
mp 14166 1469 14295
intro 14296
gen 14297
mp 371 1469 14298
intro 14299
dne 14300
intro 14301
gen 14302
mp 14110 14155 14303
gen 14304
mp 374 14098 14305
intro 14306
= 8 356
imp 14308 89
all 14309
imp 14310 89
imp 14311 341
imp 302 14312
all 14313
imp 14314 345
imp 14315 89
imp 14316 89
imp 302 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 353 14322
all 14323
imp 1415 341
imp 302 14325
all 14326
imp 14327 200
imp 14328 89
imp 14329 89
imp 302 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
ind 353
= 59 168
imp 14337 89
all 14338
imp 14339 89
imp 1415 14340
imp 302 14341
all 14342
imp 102 89
imp 14343 14344
imp 14345 89
imp 14346 89
imp 293 14347
imp 14348 89
spec 14333 193 1469
spec 181 0 1469
spec 3009 0 3759
mp 302 14352 1469
mp 1415 14353 1469
mp 1442 14351 14354
intro 14355
dne 14356
intro 14357
intro 14358
gen 14359
mp 14343 1469 14360
mp 102 14361 8478
intro 14362
mp 14346 14136 14363
intro 14364
mp 14349 14350 14365
intro 14366
mp 14335 14336 14367
= 8 618
imp 14369 89
all 14370
imp 14371 89
imp 14372 341
imp 302 14373
all 14374
imp 692 89
imp 14375 14376
imp 14377 89
imp 14378 89
imp 302 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
* 5 168
= 289 14385
imp 14386 89
all 14387
imp 14388 89
* 17 356
= 59 14390
imp 14391 89
all 14392
imp 14393 89
imp 14311 14394
imp 302 14395
all 14396
= 113 14385
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14397 14402
imp 14403 89
imp 14404 89
imp 14389 14405
imp 14406 89
spec 14382 13677 1469
= 289 168
imp 14409 89
all 14410
imp 14411 89
spec 308 6 4251
mp 302 14413 1469
spec 293 5 1469
mp 14412 14414 14415
mp 14389 1469 14416
imp 14256 89
= 70 112
imp 14419 89
all 14420
imp 14421 89
= 70 148
imp 14423 89
all 14424
imp 14425 89
imp 14422 14426
spec 322 1 1469
spec 321 5 14428
spec 14427 168 14429
imp 421 473
imp 302 14431
spec 14432 1 1469
mp 302 14433 1469
spec 324 17 11720
spec 209 168 9220
mp 14311 14436 1469
mp 14418 14437 1469
mp 360 14435 14438
mp 337 14434 14439
mp 341 14430 14440
mp 14394 1469 14441
intro 14442
= 64 14385
spec 14392 5 1469
= 6166 14390
subst 2688 1 168 1469 2806
* 1 356
= 361 14448
spec 66 168 1469
spec 14449 5 14450
subst 14446 168 1 14447 14451
mp 14444 14445 14452
intro 14453
mp 14394 1469 14454
intro 14455
mp 14418 14443 14456
intro 14457
dne 14458
intro 14459
intro 14460
gen 14461
mp 14397 1469 14462
= 8 14385
imp 14464 89
all 14465
imp 14466 89
spec 6063 1 6064
spec 2000 13677 14468
mp 121 14469 1469
spec 332 1 1469
spec 331 6 14471
mp 14412 14472 14415
mp 14467 14470 14473
mp 14401 14463 14474
intro 14475
mp 14404 14417 14476
intro 14477
mp 14407 14408 14478
intro 14479
intro 14480
mp 121 1469 1469
intro 14482
intro 14483
mp 346 1469 14484
intro 14485
dne 14486
mp 121 14481 14487
intro 14488
mp 344 1469 1469
intro 14490
intro 14491
mp 346 1469 14492
intro 14493
dne 14494
mp 344 14489 14495
intro 14496
mp 347 1469 1469
intro 14498
intro 14499
mp 349 1469 14500
intro 14501
dne 14502
mp 347 14497 14503
intro 14504
mp 349 1469 7802
intro 14506
dne 14507
mp 302 14505 14508
intro 14509
mp 350 14510 1469
mp 14384 1469 14511
intro 14512
gen 14513
mp 352 1469 14514
intro 14515
dne 14516
intro 14517
gen 14518
mp 14324 14368 14519
gen 14520
mp 355 14307 14521
intro 14522
+ 9896 1
= 14524 69
imp 14525 89
all 14526
imp 14527 89
= 25 9896
imp 14529 89
all 14530
imp 14531 89
= 113 10716
imp 14533 89
all 14534
imp 14535 89
+ 10716 1
= 14537 5
imp 14538 89
all 14539
imp 14540 89
imp 14541 121
imp 14536 14542
spec 2001 9893 2002
spec 14543 59 14544
= 5 9893
spec 3190 9893 3191
= 1 9896
refl 9893
law 14549
subst 14548 9893 5 4734 14550
mp 14546 14547 14551
mp 14532 14545 14552
= 14537 148
imp 14554 89
all 14555
imp 14556 89
imp 302 14557
imp 11532 14558
= 147 4347
imp 14560 89
all 14561
imp 14562 89
imp 108 14563
imp 2129 14564
all 14565
spec 3526 5 3527
spec 14566 51 14567
spec 14559 1 14568
mp 7837 14569 7839
mp 302 14570 1469
mp 14528 14553 14571
intro 14572
gen 14573
gen 14574
mp 333 14523 14575
intro 14576
+ 4992 1
= 14578 12447
imp 14579 89
all 14580
imp 14581 89
= 5047 18
imp 14583 89
all 14584
imp 14585 89
imp 14586 1998
all 14587
spec 166 5 1469
spec 14588 1 14589
spec 164 51 14590
= 169 12447
imp 14592 89
all 14593
imp 14594 89
= 14578 168
imp 14596 89
all 14597
imp 14598 89
+ 4997 1
= 14600 356
imp 14601 89
all 14602
imp 14603 89
= 14600 5
imp 14605 89
all 14606
imp 14607 89
imp 5639 14608
imp 14604 14609
+ 5034 1
= 14611 17
imp 14612 89
all 14613
imp 14614 89
= 14611 5
imp 14616 89
all 14617
imp 14618 89
imp 108 14619
imp 14615 14620
all 14621
spec 125 12447 1469
spec 14622 6 14623
spec 14610 12476 14624
= 12447 6
imp 12450 14608
spec 110 12447 1469
spec 14627 6 14628
subst 14256 6 10057 12465 14258
subst 12450 10057 6 14630 12448
mp 14626 14629 14631
mp 14599 14625 14632
= 7 12447
imp 14634 89
all 14635
imp 14636 89
= 722 168
imp 14638 89
all 14639
imp 14640 89
imp 186 5639
imp 14641 14642
spec 5648 193 5649
spec 14643 12476 14644
mp 173 14645 1469
= 193 12476
imp 12475 186
spec 110 193 1469
spec 14648 12476 14649
subst 12479 12476 289 12478 12493
subst 12475 289 12476 14651 12495
mp 14647 14650 14652
mp 14637 14646 14653
mp 14595 14633 14654
mp 14582 14591 14655
intro 14656
gen 14657
gen 14658
mp 326 14577 14659
intro 14660
= 4283 406
imp 14662 89
all 14663
imp 14664 89
* 112 64
= 14666 69
spec 14663 64 1469
* 127 10535
= 14669 1
* 311 5
* 4347 17
= 14672 6166
refl 14671
law 14674
subst 14673 311 17 1469 14675
= 1 14672
spec 4908 5 4915
subst 14677 14671 14666 14678 14675
subst 14670 14671 69 14676 14679
mp 14667 14668 14680
intro 14681
mp 14665 1469 14682
intro 14683
gen 14684
mp 314 1469 14685
intro 14686
dne 14687
intro 14688
gen 14689
gen 14690
gen 14691
mp 323 14661 14692
intro 14693
+ 12012 1
= 14695 69
imp 14696 89
all 14697
imp 14698 89
= 289 12012
imp 14700 89
all 14701
imp 14702 89
= 14695 5
imp 14704 89
all 14705
imp 14706 89
imp 14707 302
imp 14703 14708
spec 3010 12012 3011
spec 14709 59 14710
= 51 12012
imp 3198 302
spec 110 51 1469
spec 14713 12012 14714
= 1 12012
refl 12012
law 14717
subst 14716 12012 51 12027 14718
mp 14712 14715 14719
mp 14703 14711 14720
= 14695 148
imp 14722 89
all 14723
imp 14724 89
imp 302 14725
imp 550 14726
= 9432 4347
imp 14728 89
all 14729
imp 14730 89
imp 108 14731
imp 417 14732
all 14733
spec 9447 5 9448
spec 14734 51 14735
spec 14727 1 14736
mp 298 14737 1469
mp 302 14738 1469
mp 14699 14721 14739
intro 14740
intro 14741
gen 14742
gen 14743
mp 310 14694 14744
intro 14745
imp 97 293
spec 175 0 1469
spec 14747 1 14748
mp 97 14749 2508
gen 14750
mp 294 14746 14751
intro 14752
= 51 225
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 223 14758
imp 14759 89
= 51 244
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 242 14765
imp 14766 89
s 939
+ 14768 1
= 14769 258
imp 14770 89
all 14771
imp 14772 89
+ 263 939
= 51 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14773 14779
imp 14780 89
imp 14767 14781
imp 236 14782
all 14783
all 14784
imp 14760 89
imp 14785 14786
imp 14787 89
imp 14788 89
imp 14760 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
spec 285 51 1469
s 12012
= 217 14796
imp 14797 89
all 14798
imp 14799 89
* 1 14796
+ 14801 51
= 51 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14800 14807
imp 14808 89
* 168 51
s 14810
= 7 14811
imp 14812 89
all 14813
imp 14814 89
* 1 14811
+ 14816 5
= 51 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14815 14822
imp 14823 89
s 1443
+ 14825 1
* 256 51
s 14827
= 14826 14828
imp 14829 89
all 14830
imp 14831 89
* 1 14828
+ 14833 1443
= 51 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 14832 14839
imp 14840 89
imp 14824 14841
imp 236 14842
all 14843
all 14844
imp 14809 89
imp 14845 14846
imp 14847 89
imp 14848 89
imp 14809 14849
imp 14850 89
spec 14792 51 1469
+ 216 0
= 14853 14796
spec 14798 0 1469
= 14853 1
+ 51 51
= 1 14796
= 14796 1
= 1 14857
= 14857 1
+ 51 0
s 14862
= 14863 193
add0 51
law 14865
refl 14863
law 14867
subst 14864 14862 51 14866 14868
addS 51 0
law 14870
subst 14861 14863 216 14869 14871
refl 14857
law 14873
subst 14860 14857 216 14872 14874
= 14796 193
refl 14796
law 14877
subst 14876 12012 51 12027 14878
subst 14859 216 14857 14875 14879
subst 14858 14796 14857 14880 14878
+ 14857 0
add0 14857
law 14883
= 14853 12481
refl 14853
law 14886
subst 14885 216 14857 14875 14887
subst 14856 14882 14857 14884 14888
subst 14856 14857 14796 14881 14889
mp 14854 14855 14890
intro 14891
mp 14800 1469 14892
* 0 14796
+ 14894 51
= 51 14895
spec 14804 0 1469
= 1 14895
= 14895 1
+ 0 51
spec 3 51 1469
= 14895 12476
= 14894 1
* 0 14857
spec 49 14857 1469
= 14894 48
refl 14894
law 14907
subst 14906 14796 14857 14880 14908
subst 14903 14904 0 14905 14909
refl 14895
law 14911
subst 14902 14894 0 14910 14912
subst 14899 14900 51 14901 14913
subst 14898 14895 51 14914 14912
mp 14896 14897 14915
intro 14916
mp 14806 14893 14917
intro 14918
mp 14809 1469 14919
mp 14845 1469 7901
mp 14809 14921 14919
intro 14922
mp 14848 14920 14923
intro 14924
mp 14851 14852 14925
intro 14926
mp 14794 14795 14927
intro 14928
gen 14929
mp 288 14753 14930
intro 14931
spec 5648 1 5649
spec 11487 5 14933
spec 6799 1 6800
mp 108 14935 1469
mp 187 14936 1469
mp 186 14934 14937
mp 204 14938 1469
mp 7882 7883 14939
intro 14940
dne 14941
intro 14942
intro 14943
gen 14944
gen 14945
mp 215 14932 14946
intro 14947
mp 192 13992 1469
spec 3720 1 1469
+ 618 5
= 14951 1
= 1 133
refl 135
law 14954
subst 14953 135 17 1469 14955
subst 3624 17 135 14956 3626
= 14951 128
+ 51 4993
+ 112 193
+ 127 6
= 1 14961
= 14961 1
+ 127 10057
= 14964 1
+ 51 5046
= 14966 289
spec 10287 1 10288
refl 5025
law 14969
subst 14967 113 4993 14968 14970
+ 127 289
+ 51 128
= 14972 14973
spec 10299 51 10300
spec 14974 1 14975
subst 14965 5025 14959 14971 14976
= 14961 128
refl 14960
law 14979
subst 14978 193 289 12495 14980
subst 14963 5024 14959 14977 14981
subst 14962 14960 14959 14982 14980
+ 4966 1
+ 5022 5
= 14985 1
+ 5022 1
= 14987 14973
spec 11887 112 11888
spec 14988 1 14989
subst 14986 5025 14959 14971 14990
= 14951 13
refl 722
law 14993
subst 14992 356 4966 10890 14994
subst 14952 14984 14959 14991 14995
subst 14952 14959 14960 14983 14996
subst 14958 193 5 13231 14997
subst 14952 135 17 14957 14998
mp 1356 14950 14999
intro 15000
mp 3722 1469 15001
intro 15002
gen 15003
mp 196 14949 15004
intro 15005
dne 15006
mp 1359 1469 15007
intro 15008
= 112 113
subst 15010 0 1 4165 4773
subst 5931 25 5 1469 15011
mp 37 1469 15012
intro 15013
dne 15014
mp 1359 1469 15015
intro 15016
mp 192 15009 15017
intro 15018
dne 15019
mp 1359 1469 15020
intro 15021
gen 15022
mp 107 1469 15023
intro 15024
dne 15025
intro 15026
intro 15027
gen 15028
gen 15029
mp 211 14948 15030
intro 15031
= 8 168
imp 15033 89
all 15034
imp 15035 89
imp 894 15036
all 15037
imp 206 15038
all 15039
imp 97 89
imp 15041 1415
all 15042
ind 206
mp 97 1469 2508
intro 15045
dne 15046
intro 15047
gen 15048
mp 15043 15044 15049
= 25 356
imp 15051 89
all 15052
imp 15053 89
spec 175 1 1469
spec 174 17 15055
imp 14376 421
spec 15057 1 1469
= 619 6
imp 15059 89
all 15060
imp 15061 89
imp 692 15062
spec 175 17 1469
spec 15063 1 15064
mp 121 15065 1469
subst 1363 193 5 13231 15066
mp 1359 1469 15067
intro 15068
mp 345 15058 15069
mp 337 15056 15070
subst 14372 193 5 13231 15071
mp 15054 1469 15072
intro 15073
gen 15074
mp 196 14949 15075
intro 15076
dne 15077
mp 15036 1469 15078
intro 15079
spec 97 6 1469
subst 14311 0 1 4165 15081
mp 15036 1469 15082
intro 15083
mp 192 15080 15084
intro 15085
dne 15086
intro 15087
gen 15088
intro 15089
gen 15090
mp 15040 15050 15091
mp 207 15032 15092
intro 15093
= 193 0
imp 15095 89
= 6 193
imp 15097 89
all 15098
imp 15099 89
imp 15096 15100
imp 198 15101
all 15102
imp 1433 89
= 0 193
imp 15105 89
all 15106
imp 15107 89
imp 15104 15108
ind 198
mp 1433 1469 2378
intro 15111
dne 15112
intro 15113
mp 15109 15110 15114
= 193 193
spec 15098 1 1469
refl 193
law 15118
mp 15116 15117 15119
intro 15120
intro 15121
intro 15122
gen 15123
mp 15103 15115 15124
mp 199 15094 15125
intro 15126
mp 186 14934 1469
spec 110 1 1469
spec 109 5 15129
subst 2404 5 1 1469 2506
mp 2688 15130 15131
mp 204 15128 15132
mp 7882 7883 15133
intro 15134
intro 15135
gen 15136
gen 15137
mp 190 15127 15138
intro 15139
nz 1
law 15141
+ 5 193
= 15143 12451
+ 1 6
= 15145 12481
= 6 0
imp 15146 15147
+ 1 168
= 15149 13
= 168 5
imp 15150 15151
all 15152
spec 46 193 1469
spec 15153 0 15154
spec 15148 5 15155
+ 17 6
= 15157 1
= 1 4766
refl 12451
law 15160
subst 15159 12451 5 12455 15161
subst 12431 5 12451 15162 1469
+ 17 10057
= 15164 1
+ 17 289
= 15166 12440
spec 10141 51 10142
spec 15167 1 15168
subst 15165 11346 12428 12438 15169
= 15157 25
refl 15143
law 15172
subst 15171 193 289 12495 15173
subst 15158 11345 12428 15170 15174
subst 15158 12428 7 12470 15175
subst 15158 7 12451 15163 15176
mp 15144 15156 15177
mp 15095 15142 15178
mp 89 1469 15179
intro 15180
gen 15181
mp 179 1469 15182
intro 15183
dne 15184
intro 15185
gen 15186
mp 182 15140 15187
intro 15188
spec 14639 1 1469
+ 356 5
= 15191 193
= 1 135
refl 25
law 15194
subst 15193 25 5 1469 15195
subst 2404 5 25 15196 2506
= 15191 1
+ 51 42
s 25
s 135
= 1 15201
= 15201 1
+ 42 51
+ 5 112
+ 15205 51
= 15206 1
+ 1 4964
spec 11347 17 11349
+ 1 4992
+ 5 4997
= 15211 8
refl 15210
law 15213
subst 15212 4992 4964 4996 15214
+ 15205 1
= 15216 10139
spec 22 17 9842
spec 15217 51 15218
subst 15207 15210 15208 15215 15219
subst 15207 15208 15199 15209 15220
s 42
= 1 15206
+ 42 0
s 15224
+ 15205 0
s 15226
= 15227 193
add0 42
law 15229
refl 15225
law 15231
subst 15228 15224 42 15230 15232
addS 42 0
law 15234
subst 15207 15225 15222 15233 15235
refl 15204
law 15237
subst 15223 15204 15222 15236 15238
= 15201 193
spec 4994 1 4995
refl 15200
law 15242
subst 15240 25 42 15241 15243
subst 15203 15222 15204 15239 15244
subst 15203 15204 15199 15221 15245
subst 15202 15200 15199 15246 15243
+ 4966 5
= 15248 1
+ 51 135
= 15250 289
refl 12440
law 15252
subst 15251 25 42 15241 15253
= 14984 5025
spec 11887 17 11888
spec 15255 1 15256
subst 15249 12440 15199 15254 15257
= 15191 13
refl 169
law 15260
subst 15259 168 4964 5012 15261
subst 15198 12439 15199 15258 15262
subst 15198 15199 15200 15247 15263
subst 15192 25 5 15197 15264
mp 170 15190 15265
intro 15266
mp 14641 1469 15267
intro 15268
gen 15269
mp 107 1469 15270
intro 15271
dne 15272
intro 15273
gen 15274
gen 15275
mp 176 15189 15276
intro 15277
spec 130 1 1469
+ 113 5
= 15280 18
= 5047 113
= 5046 112
imp 15282 15283
= 7353 8
= 7352 5
imp 15285 15286
all 15287
spec 40 113 1469
spec 15288 17 15289
spec 15284 5 15290
+ 5046 17
= 15292 1
+ 1 15205
+ 133 5
= 1 15295
= 15295 1
+ 4959 5
= 15298 1
+ 5 4993
spec 32 112 10157
+ 17 5046
= 15302 25
refl 10139
law 15304
subst 15303 113 4993 14968 15305
+ 4959 1
+ 17 128
= 15307 15308
spec 9800 112 9801
spec 15309 1 15310
subst 15299 10139 15300 15306 15311
subst 15299 15300 15294 15301 15312
= 15295 13
spec 10287 5 10288
refl 159
law 15316
subst 15314 135 15205 15315 15317
subst 15297 15216 15294 15313 15318
subst 15296 159 15294 15319 15317
+ 4993 5
+ 5 127
+ 15322 17
= 15323 1
+ 1 135
+ 5 133
= 15326 8
refl 15325
law 15328
subst 15327 135 15205 15315 15329
+ 15322 1
= 15331 5028
spec 22 112 9842
spec 15332 5 15333
subst 15324 15325 15294 15330 15334
= 15292 42
refl 15280
law 15337
subst 15336 113 4993 14968 15338
subst 15293 15321 15294 15335 15339
subst 15293 15294 159 15320 15340
subst 15293 159 18 1469 15341
mp 15281 15291 15342
mp 114 15279 15343
intro 15344
mp 132 1469 15345
intro 15346
gen 15347
mp 162 1469 15348
intro 15349
dne 15350
intro 15351
gen 15352
gen 15353
gen 15354
mp 167 15278 15355
intro 15356
+ 1160 1
= 15358 146
imp 15359 89
all 15360
imp 15361 89
+ 4810 1
= 15363 1160
imp 15364 89
all 15365
imp 15366 89
+ 1443 4283
+ 1160 15368
= 15369 146
spec 15365 15368 1469
+ 6335 64
+ 4810 15372
= 15373 1080
= 1 9688
refl 532
law 15376
subst 15375 532 127 1469 15377
subst 8657 127 532 15378 8659
* 9688 5
+ 6335 15380
+ 4810 15381
* 9688 1
= 15382 15383
= 1 5046
refl 113
law 15386
subst 15385 113 17 1469 15387
subst 3624 17 113 15388 3626
= 15382 1
+ 1443 854
+ 3225 15391
+ 64 15392
* 532 113
* 9688 5046
= 1 15395
= 15395 1
+ 5 252
* 15398 4993
+ 17 569
* 15400 15322
= 15401 1
+ 64 1443
+ 3225 854
+ 15403 15404
+ 10535 6335
+ 975 6243
+ 15406 15407
= 15408 1
+ 1443 15404
+ 64 15410
+ 6335 15407
+ 10535 15412
= 15413 10553
+ 6335 3464
+ 975 11872
= 15415 15416
spec 12902 3225 12903
spec 15417 854 15418
refl 15411
law 15420
subst 15414 15410 15392 15419 15421
+ 15406 1
+ 10535 11872
= 15423 15424
spec 10663 1443 10664
spec 15425 15404 15426
subst 15409 15411 15393 15422 15427
* 5 4993
* 252 4993
+ 15429 15430
* 17 15322
* 569 15322
+ 15432 15433
= 15434 1
+ 15403 15430
+ 15406 15433
= 15437 15423
= 15433 1
+ 4288 1160
+ 10364 4810
= 15441 1
+ 3225 1160
+ 975 4810
= 15444 3464
spec 10371 112 10372
refl 15443
law 15447
subst 15445 1160 854 15446 15448
+ 1 4810
= 15441 15450
refl 15440
law 15452
subst 15451 4288 3225 10373 15453
subst 15442 15443 15404 15449 15454
* 569 8
+ 10364 10370
= 15456 15457
* 576 8
* 576 5
+ 15460 13046
= 15459 15461
all 15462
spec 74 252 1469
spec 15463 1 15464
spec 15458 112 15465
subst 15439 15440 15404 15455 15466
refl 15436
law 15468
subst 15438 15430 15404 15467 15469
+ 1 15433
= 15434 15471
= 15432 1
+ 59 1443
+ 69 6335
= 15475 12739
refl 15474
law 15477
subst 15476 59 64 11932 15478
spec 9910 1 9911
spec 72 112 15480
subst 15473 15474 15403 15479 15481
refl 15431
law 15483
subst 15472 15429 15403 15482 15484
subst 15435 15436 15405 15470 15485
* 15400 1
+ 70 10370
= 15487 15488
* 135 1
+ 311 59
= 15490 15491
all 15492
spec 80 5 1469
spec 15493 252 15494
spec 15489 4993 15495
subst 15402 15431 15405 15486 15496
subst 15402 15405 15393 15428 15497
* 15398 113
* 15400 5046
= 15500 15487
refl 15499
law 15502
subst 15501 113 4993 14968 15503
* 1 5046
= 15395 15505
spec 10002 5 10003
refl 15394
law 15508
subst 15506 532 15398 15507 15509
subst 15397 15499 15399 15504 15510
subst 15397 15399 15393 15498 15511
subst 15396 15394 15393 15512 15509
+ 3225 1443
+ 64 15514
+ 854 15515
+ 975 6335
+ 10535 15517
+ 6243 15518
= 15519 1
+ 854 15514
+ 64 15521
+ 6243 15517
+ 10535 15523
= 15524 10553
= 15523 1
+ 854 1443
+ 3225 15527
+ 6243 6335
+ 975 15529
= 15530 3464
+ 6243 1
+ 1 6243
= 15532 15533
spec 15 854 1469
spec 15534 1443 15535
refl 15528
law 15537
subst 15531 15527 15391 15536 15538
+ 6243 3464
+ 975 15532
= 15540 15541
+ 6270 8
+ 6270 1
+ 5 15544
= 15543 15545
all 15546
spec 34 854 1469
spec 15547 3225 15548
spec 15542 1443 15549
subst 15526 15528 15392 15539 15550
refl 15522
law 15552
subst 15525 15521 15392 15551 15553
+ 6243 10553
+ 10535 15532
= 15555 15556
spec 15547 64 15548
spec 15557 15514 15558
subst 15520 15522 15393 15554 15559
* 532 1
+ 1443 15561
+ 854 15562
+ 6243 15381
= 15564 15532
= 15381 1
+ 64 3225
+ 1443 15567
+ 10535 975
+ 6335 15569
= 15570 1
+ 1443 3225
+ 64 15572
+ 6335 975
+ 10535 15574
= 15575 10553
spec 12740 3225 12741
refl 15573
law 15578
subst 15576 15572 15514 15577 15579
+ 6335 10553
= 15581 15424
spec 12902 64 12903
spec 15582 3225 15583
subst 15571 15573 15515 15580 15584
= 15381 11872
= 15380 1
* 15398 1
* 15400 5
= 15589 1
+ 59 4288
+ 69 10364
= 15592 1
+ 64 4288
+ 10535 10364
= 15595 10553
refl 15594
law 15597
subst 15596 4288 3225 10373 15598
= 15592 10377
refl 15591
law 15601
subst 15600 59 64 11932 15602
subst 15593 15594 15567 15599 15603
spec 15489 1 15495
subst 15590 15591 15567 15604 15605
= 15380 64
refl 15561
law 15608
subst 15607 532 15398 15507 15609
subst 15587 15588 15567 15606 15610
refl 15562
law 15612
subst 15586 15561 15567 15611 15613
subst 15566 15568 15515 15585 15614
refl 15563
law 15616
subst 15565 15562 15515 15615 15617
+ 1 15381
= 15382 15619
+ 1160 15562
refl 15621
law 15622
subst 15620 1160 854 15446 15623
subst 15390 15563 15516 15618 15624
subst 15390 15516 15393 15560 15625
subst 15390 15393 15394 15513 15626
subst 15384 113 17 15389 15627
subst 15374 532 127 15379 15628
mp 15370 15371 15629
intro 15630
mp 15367 1469 15631
intro 15632
gen 15633
mp 116 1469 15634
intro 15635
dne 15636
mp 15362 1469 15637
intro 15638
gen 15639
mp 131 1469 15640
intro 15641
dne 15642
intro 15643
intro 15644
gen 15645
gen 15646
gen 15647
gen 15648
mp 158 15357 15649
intro 15650
+ 4956 1
= 15652 133
imp 15653 89
all 15654
imp 15655 89
+ 1163 1
= 15657 4956
imp 15658 89
all 15659
imp 15660 89
+ 4956 8
= 15662 133
spec 15659 8 1469
+ 1163 18
= 15665 4993
+ 9688 1
= 15665 15667
= 15665 1
+ 5 5019
+ 1 15670
+ 532 113
+ 9688 5046
= 1 15673
= 15673 1
+ 15398 4993
+ 15400 15322
= 15677 1
+ 1 5019
+ 5 15679
spec 32 5019 10157
+ 252 4993
+ 5 15682
+ 569 15322
+ 17 15684
= 15685 25
= 15684 1
+ 1 4956
+ 5 1163
= 15689 8
spec 10002 112 10003
refl 15688
law 15692
subst 15690 4956 5019 15691 15693
+ 576 8
+ 5 1617
= 15695 15696
all 15697
spec 34 252 1469
spec 15698 1 15699
spec 4984 112 15700
subst 15687 15688 15679 15694 15701
refl 15683
law 15703
subst 15686 15682 15679 15702 15704
+ 15400 1
+ 17 1575
= 15706 15707
spec 9800 252 9801
spec 15708 4993 15709
subst 15678 15683 15680 15705 15710
subst 15678 15680 15671 15681 15711
+ 15398 113
+ 15400 5046
= 15714 15706
refl 15713
law 15716
subst 15715 113 4993 14968 15717
+ 1 5046
= 15673 15719
refl 15672
law 15721
subst 15720 532 15398 15507 15722
subst 15675 15713 15676 15718 15723
subst 15675 15676 15671 15712 15724
subst 15674 15672 15671 15725 15722
+ 5019 13
+ 127 569
+ 15728 9851
= 15729 1
+ 1 15398
+ 112 15731
+ 5 15400
+ 127 15733
= 15734 1
+ 112 15398
+ 1 15736
+ 127 15400
+ 5 15738
= 15739 8
+ 127 25
= 15741 15308
spec 10299 5 10300
spec 15742 252 15743
refl 15737
law 15745
subst 15740 15736 15670 15744 15746
spec 5029 15398 10307
subst 15735 15737 15671 15747 15748
+ 252 13
+ 112 15750
+ 569 9851
+ 127 15752
= 15753 128
= 15752 1
+ 1 532
+ 5 9688
= 15757 8
refl 15756
law 15759
subst 15758 532 15398 15507 15760
spec 4984 5 15700
subst 15755 15756 15731 15761 15762
refl 15751
law 15764
subst 15754 15750 15731 15763 15765
+ 15728 1
+ 127 1575
= 15767 15768
+ 532 1
= 15770 10296
all 15771
spec 23 112 1469
spec 15772 252 15773
spec 15769 13 15774
subst 15730 15751 15732 15766 15775
subst 15730 15732 15671 15749 15776
+ 5019 8
+ 15728 18
= 15779 15767
refl 15778
law 15781
subst 15780 8 13 10099 15782
+ 1 18
= 15665 15784
refl 15662
law 15786
subst 15785 4956 5019 15691 15787
subst 15669 15778 15727 15783 15788
subst 15669 15727 15671 15777 15789
subst 15669 15671 15672 15726 15790
subst 15668 113 17 15389 15791
subst 15666 532 127 15379 15792
mp 15663 15664 15793
intro 15794
mp 15661 1469 15795
intro 15796
gen 15797
mp 116 1469 15798
intro 15799
dne 15800
mp 15656 1469 15801
intro 15802
gen 15803
mp 131 1469 15804
intro 15805
dne 15806
intro 15807
intro 15808
gen 15809
gen 15810
gen 15811
gen 15812
mp 145 15651 15813
intro 15814
= 5027 17
spec 3514 8 1469
+ 252 18
= 15818 1
= 15818 13
= 1 7352
subst 15821 5046 112 1469 7474
refl 112
law 15823
subst 11675 112 5046 15822 15824
+ 1 15322
+ 7352 5
= 1 15827
= 15827 1
+ 7638 5
= 15830 1
+ 5 8690
spec 32 127 10157
+ 17 532
= 15834 25
spec 4973 1 4974
refl 5028
law 15837
subst 15835 128 8690 15836 15838
+ 7638 1
+ 17 1277
= 15840 15841
spec 9800 127 9801
spec 15842 1 15843
subst 15831 5028 15832 15839 15844
subst 15831 15832 15826 15833 15845
= 15827 13
spec 4973 5 4974
refl 5047
law 15849
subst 15847 5046 15322 15848 15850
subst 15829 15331 15826 15846 15851
subst 15828 5047 15826 15852 15850
+ 127 13
+ 252 9851
= 15855 1
+ 5 7352
= 15857 8
refl 15719
law 15859
subst 15858 5046 15322 15848 15860
spec 4985 1 4986
spec 10298 5 15862
subst 15856 15719 15826 15861 15863
= 15818 1277
refl 5027
law 15866
subst 15865 8 13 10099 15867
subst 15819 15854 15826 15864 15868
subst 15819 15826 5047 15853 15869
subst 15820 5046 112 15825 15870
subst 15819 113 17 15389 15871
mp 15816 15817 15872
intro 15873
mp 3516 1469 15874
intro 15875
gen 15876
mp 116 1469 15877
intro 15878
dne 15879
mp 1998 1469 15880
intro 15881
gen 15882
mp 116 1469 15883
intro 15884
dne 15885
intro 15886
intro 15887
gen 15888
gen 15889
gen 15890
mp 126 15815 15891
intro 15892
= 12451 1
spec 106 0 1469
= 4766 1
subst 15896 5 1 1469 12455
mp 15894 15895 15897
intro 15898
intro 15899
gen 15900
gen 15901
mp 111 15893 15902
intro 15903
= 12476 193
spec 100 51 1469
= 1 6
subst 15907 193 289 12495 15119
subst 12480 289 193 15908 12478
mp 15905 15906 15909
intro 15910
gen 15911
mp 103 15904 15912
intro 15913
spec 95 1 1469
spec 3 1 1469
mp 3 15915 15916
intro 15917
gen 15918
mp 98 15914 15919
intro 15920
= 12481 1
spec 90 0 1469
mp 15922 15923 12485
intro 15924
gen 15925
mp 93 15921 15926
intro 15927
* 69 193
* 5 193
* 17 15930
= 15929 15931
imp 84 15932
all 15933
* 59 0
* 1 0
* 5 15936
= 15935 15937
ind 84
* 69 0
= 15940 1
* 5 0
= 6089 70
= 1 15942
mul0 1
law 15945
refl 15936
law 15947
subst 15944 15936 0 15946 15948
refl 15942
law 15950
subst 15943 0 15936 15949 15951
= 1 6089
mul0 5
law 15954
subst 15953 15942 0 15955 15951
subst 2369 15942 15937 15952 15956
mul0 59
law 15958
subst 15941 0 15937 15957 15959
mp 15938 15939 15960
* 406 6
= 15962 1
+ 82 69
* 406 5
+ 15965 406
= 15966 1
+ 83 69
+ 13153 406
= 15969 1
+ 59 5
* 17 15971
+ 69 17
* 112 15973
= 15974 311
* 17 6
= 1 15976
mulS 5 1
law 15978
refl 15930
law 15980
subst 15977 15930 15971 15979 15981
refl 15972
law 15983
subst 15975 15971 15930 15982 15984
= 1 15974
+ 69 1
* 112 15987
+ 13153 311
= 15988 15989
spec 10729 59 10730
spec 15990 5 15991
subst 15986 15972 15968 15992 15984
subst 15970 15972 15931 15985 15993
= 15966 12237
refl 15964
law 15996
subst 15995 82 83 1469 15997
subst 15967 15968 15931 15994 15998
mulS 69 1
law 16000
subst 15963 15964 15931 15999 16001
intro 16002
gen 16003
mp 15934 15961 16004
gen 16005
gen 16006
mp 87 15928 16007
intro 16008
+ 112 17
* 16010 5
= 16011 1
* 1 18
* 5 16010
= 16014 1
+ 6166 64
+ 1443 10535
= 16017 1
+ 70 64
+ 148 10535
= 16020 6038
spec 66 1 1469
spec 65 5 16022
refl 16019
law 16024
subst 16021 64 59 16023 16025
+ 1 10535
= 16017 16027
spec 65 17 16022
refl 16016
law 16030
subst 16028 6166 70 16029 16031
subst 16018 16019 77 16026 16032
* 5 113
+ 1443 59
= 16034 16035
spec 73 17 9946
spec 16036 5 16037
subst 16015 16016 77 16033 16038
* 16010 1
* 1 16010
= 16040 16041
spec 66 18 1469
spec 16042 1 16043
subst 16012 16013 77 16039 16044
gen 16045
gen 16046
gen 16047
mp 81 16009 16048
intro 16049
* 17 15143
* 17 193
+ 69 16052
= 16051 16053
imp 72 16054
all 16055
* 5 12481
+ 59 15942
= 16057 16058
ind 72
* 17 12451
= 16061 1
= 69 1
+ 59 0
+ 69 0
= 16065 15987
refl 16064
law 16067
subst 16066 0 15942 15956 16068
= 1 16065
add0 59
law 16071
subst 16070 16064 59 16072 16068
subst 16063 16064 16058 16069 16073
= 16061 70
refl 16057
law 16076
subst 16075 12481 1 12485 16077
subst 16062 59 16058 16074 16078
mp 16059 16060 16079
* 112 15157
= 16081 1
* 17 9
s 18
* 112 16084
= 16085 1
+ 68 17
* 112 18
+ 16088 112
= 16089 1
+ 71 17
+ 406 148
+ 16092 112
= 16093 1
+ 70 17
+ 69 16095
+ 148 112
+ 406 16097
+ 406 1
= 16098 16099
* 112 6
= 1 16101
mulS 17 1
law 16103
refl 16052
law 16105
subst 16102 16052 16095 16104 16106
refl 16096
law 16108
subst 16100 16095 16052 16107 16109
+ 16092 1
+ 406 6038
= 16111 16112
+ 4657 5
+ 16114 1
+ 4657 8
= 16115 16116
all 16117
spec 23 69 1469
spec 16118 70 16119
spec 16113 17 16120
subst 16094 16096 16053 16110 16121
= 16089 4993
refl 16087
law 16124
subst 16123 68 71 1469 16125
subst 16090 16091 16053 16122 16126
mulS 17 8
law 16128
subst 16086 16087 16053 16127 16129
= 16081 311
addS 5 1
law 16132
refl 16051
law 16134
subst 16131 15143 9 16133 16135
subst 16082 16083 16053 16130 16136
intro 16137
gen 16138
mp 16056 16080 16139
gen 16140
gen 16141
mp 75 16050 16142
intro 16143
= 15930 14013
imp 65 16145
all 16146
= 15936 48
ind 65
= 15942 1
* 0 5
= 1 16151
spec 49 1 1469
refl 48
law 16154
subst 16152 48 0 16153 16155
subst 16150 0 48 16156 15946
mp 16148 16149 16157
= 15976 1
= 15973 1
+ 64 5
* 6 17
= 1 16162
spec 62 1 1469
spec 61 5 16164
refl 14013
law 16166
subst 16163 14013 16161 16165 16167
= 15973 42
refl 15971
law 16170
subst 16169 59 64 1469 16171
subst 16160 16161 14013 16168 16172
subst 16159 15971 14013 16173 15979
intro 16174
gen 16175
mp 16147 16158 16176
gen 16177
mp 67 16144 16178
intro 16179
* 6 193
+ 15930 193
= 16181 16182
imp 61 16183
all 16184
+ 15936 0
= 14137 16186
ind 61
= 14141 1
+ 15942 0
= 1 16190
add0 15936
law 16192
refl 16186
law 16194
subst 16191 16186 15936 16193 16195
subst 2369 15936 16186 16196 15949
subst 16189 0 16186 16197 14145
mp 16187 16188 16198
* 168 6
= 16200 1
+ 12704 168
= 16202 1
+ 60 6
+ 69 5
+ 16205 168
= 16206 1
+ 60 5
s 16208
+ 16205 17
s 16210
= 16211 1
+ 15971 1
s 16213
+ 15973 5
s 16215
= 16216 1
+ 15971 193
+ 15973 6
= 16219 15145
refl 16218
law 16221
subst 16220 15971 15930 15982 16222
= 1 16219
addS 15971 1
law 16225
subst 16224 16218 16214 16226 16222
subst 16217 16218 16182 16223 16227
= 16211 193
+ 16205 1
+ 15987 5
= 16230 16231
+ 502 1
+ 16099 5
= 16233 16234
all 16235
spec 29 59 1469
spec 16236 1 16237
spec 16232 5 16238
refl 16209
law 16240
subst 16229 16208 16213 16239 16241
subst 16212 16214 16182 16228 16242
addS 60 5
law 16244
subst 16207 16209 16182 16243 16245
= 16202 15149
subst 16247 58 60 1469 14265
subst 16203 16204 16182 16246 16248
mulS 6 1
law 16250
subst 16201 14263 16182 16249 16251
intro 16252
gen 16253
mp 16185 16199 16254
gen 16255
mp 63 16180 16256
intro 16257
* 51 193
= 16259 193
imp 56 16260
all 16261
* 51 0
= 16263 0
ind 56
mul0 51
law 16266
mp 16264 16265 16267
* 51 6
= 16269 1
+ 55 51
+ 218 51
= 16272 1
+ 55 0
s 16274
+ 218 0
s 16276
= 16277 1
s 55
= 219 193
refl 16279
law 16281
subst 16280 55 1 1469 16282
= 16277 193
add0 55
law 16285
refl 16275
law 16287
subst 16284 16274 55 16286 16288
subst 16278 16279 193 16283 16289
addS 55 0
law 16291
subst 16273 16275 193 16290 16292
mulS 51 1
law 16294
subst 16270 16271 193 16293 16295
intro 16296
gen 16297
mp 16262 16268 16298
mp 57 16258 16299
intro 16300
= 9893 1
+ 15936 1
+ 15942 5
= 16304 1
= 16304 13
refl 16303
law 16307
subst 16306 15936 0 15946 16308
subst 16305 2 1 15916 16309
mulS 1 0
law 16311
subst 16302 16303 1 16310 16312
gen 16313
mp 54 16301 16314
intro 16315
* 0 193
= 16317 0
imp 49 16318
all 16319
* 0 0
= 16321 0
ind 49
mul0 0
law 16324
mp 16322 16323 16325
* 0 6
= 16327 1
+ 48 0
+ 16151 0
= 16330 1
add0 48
law 16332
subst 16331 48 0 1469 16333
mulS 0 1
law 16335
subst 16328 16329 0 16334 16336
intro 16337
gen 16338
mp 16320 16326 16339
mp 50 16316 16340
intro 16341
= 113 25
imp 16343 5360
= 128 8
= 127 5
imp 16345 16346
all 16347
spec 40 17 1469
spec 16348 5 16349
spec 16344 1 16350
= 135 1
= 15205 1
spec 14 5 12477
subst 16353 13 8 16354 1469
subst 16352 42 8 16355 15241
mp 36 16351 16356
intro 16357
gen 16358
gen 16359
gen 16360
mp 47 16342 16361
intro 16362
+ 17 193
= 16364 15143
imp 16365 37
imp 38 16366
all 16367
= 12451 12481
imp 16369 104
ind 38
subst 15896 12481 1 12485 1469
subst 3189 12451 1 16372 15162
intro 16373
mp 16370 16371 16374
= 15200 9
inj 25 8
law 16377
+ 112 6
= 16379 1
subst 16380 15143 9 16133 1469
= 1 16379
addS 17 1
law 16383
refl 16364
law 16385
subst 16382 16364 15200 16384 16386
subst 15203 16364 9 16381 16387
mp 16376 16378 16388
mp 36 1469 16389
intro 16390
intro 16391
gen 16392
mp 16368 16375 16393
gen 16394
gen 16395
mp 41 16363 16396
intro 16397
+ 112 18
= 16399 1
+ 16010 5
= 16401 1
+ 9851 1
+ 17 112
+ 16404 1
= 16405 10580
spec 9800 17 9801
spec 16406 1 16407
= 16401 13
spec 4994 5 4995
refl 19
law 16411
subst 16409 18 9851 16410 16412
subst 16402 16403 31 16408 16413
= 1 16401
+ 16010 1
= 16416 10579
spec 5049 5 5050
spec 16417 1 16418
subst 16415 19 20 16419 16412
subst 16400 19 31 16414 16420
gen 16421
gen 16422
gen 16423
mp 35 16398 16424
intro 16425
+ 17 13
+ 135 17
= 1 16428
spec 5049 1 5050
spec 9799 5 16430
refl 26
law 16432
subst 16429 26 16427 16431 16433
= 16399 113
refl 20
law 16436
subst 16435 8 13 10099 16437
subst 16400 16427 26 16434 16438
subst 16402 20 26 16439 16419
gen 16440
gen 16441
gen 16442
mp 30 16426 16443
intro 16444
+ 18 193
+ 17 15143
= 16446 16447
imp 21 16448
all 16449
+ 8 0
+ 5 12481
= 16451 16452
ind 21
+ 18 0
= 16455 1
= 18 25
= 1 12451
refl 12481
law 16459
subst 16458 12481 1 12485 16460
refl 8
law 16462
subst 16457 1 12481 16461 16463
add0 8
law 16465
subst 16456 8 16452 16464 16466
mp 16453 16454 16467
+ 16010 6
= 16469 1
s 19
s 16401
= 16472 1
s 20
s 16399
= 16475 1
+ 17 9
+ 112 16084
= 16478 113
= 1 15157
subst 16480 15143 9 16133 15173
refl 16477
law 16482
subst 16479 9 15143 16481 16483
= 1 16478
addS 17 8
law 16486
subst 16485 16477 16474 16487 16483
subst 16476 16477 16447 16484 16488
= 16472 193
refl 16471
law 16491
subst 16490 19 20 1469 16492
subst 16473 16474 16447 16489 16493
addS 18 1
law 16495
subst 16470 16471 16447 16494 16496
intro 16497
gen 16498
mp 16450 16468 16499
gen 16500
gen 16501
mp 24 16445 16502
intro 16503
= 15143 12423
imp 14 16505
all 16506
= 12481 2
ind 14
+ 0 5
= 1 16510
refl 2
law 16512
subst 16511 2 1 15916 16513
subst 15894 1 2 16514 12485
mp 16508 16509 16515
= 16084 1
s 13
= 1 12426
spec 11 1 1469
spec 10 5 16520
subst 16519 12423 16518 16521 12497
= 16084 193
refl 9
law 16524
subst 16523 8 13 1469 16525
subst 16517 16518 12423 16522 16526
subst 15158 9 12423 16527 16133
intro 16528
gen 16529
mp 16507 16516 16530
gen 16531
mp 16 16504 16532
intro 16533
+ 6 193
s 15143
= 16535 16536
imp 10 16537
all 16538
+ 193 0
= 16540 12482
ind 10
+ 6 0
= 16543 1
subst 15097 1 12481 16461 15119
add0 193
law 16546
subst 16544 193 12482 16545 16547
mp 16541 16542 16548
+ 168 6
= 16550 1
s 7
s 12429
= 16553 1
s 9
s 16084
= 16556 193
refl 16555
law 16558
subst 16557 9 15143 16481 16559
= 16553 193
refl 16552
law 16562
subst 16561 7 9 1469 16563
subst 16554 16555 16536 16560 16564
addS 6 1
law 16566
subst 16551 16552 16536 16565 16567
intro 16568
gen 16569
mp 16539 16549 16570
gen 16571
mp 12 16534 16572
intro 16573
+ 0 193
= 16575 193
imp 3 16576
all 16577
+ 0 0
= 16579 0
ind 3
add0 0
law 16582
mp 16580 16581 16583
+ 0 6
= 16585 1
s 2
s 16510
= 16588 193
refl 16587
law 16590
subst 16589 2 1 1469 16591
addS 0 1
law 16593
subst 16586 16587 193 16592 16594
intro 16595
gen 16596
mp 16578 16584 16597
mp 4 16574 16598"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, ((n1 + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n1)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
