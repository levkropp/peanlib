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
v n4
= 11 12
imp 13 7
all 14
imp 15 7
= 12 0
v n2
= 18 0
imp 17 19
+ 1 3
= 21 5
imp 22 7
all 23
imp 24 7
v n1
s 26
+ 27 3
v n6
= 28 29
imp 30 7
all 31
imp 32 7
v n3
* 5 34
+ 35 3
= 36 12
imp 37 7
imp 33 38
imp 39 7
imp 40 7
all 41
imp 42 7
imp 25 43
imp 44 7
imp 20 45
imp 46 7
= 11 1
imp 48 7
all 49
imp 50 7
= 26 0
imp 51 52
= 34 0
imp 54 52
= 21 12
imp 56 7
all 57
imp 58 7
* 1 26
s 60
= 4 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 1
= 18 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
s 18
+ 75 3
v n7
= 76 77
imp 78 7
all 79
imp 80 7
* 75 34
s 82
= 28 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 26
= 12 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
v n10
* 26 97
s 98
+ 99 3
s 75
* 101 34
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 98
= 12 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 96 116
imp 81 117
all 118
all 119
s 34
+ 121 3
s 5
* 123 26
s 124
= 122 125
imp 126 7
all 127
imp 128 7
* 3 125
+ 130 34
= 18 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 120 139
imp 140 7
imp 141 7
imp 74 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
+ 26 3
= 151 5
imp 152 7
all 153
imp 154 7
+ 123 3
* 26 29
= 156 157
imp 158 7
all 159
imp 160 7
imp 161 7
imp 155 162
imp 163 7
imp 164 7
imp 150 165
imp 166 7
imp 167 7
all 168
imp 169 7
imp 59 170
imp 10 171
imp 172 7
imp 55 173
imp 174 7
imp 175 7
imp 53 176
imp 177 7
= 3 0
imp 51 179
imp 19 179
= 21 34
imp 182 7
all 183
imp 184 7
= 76 29
imp 186 7
all 187
imp 188 7
imp 189 117
all 190
all 191
s 12
* 193 26
s 194
= 122 195
imp 196 7
all 197
imp 198 7
* 3 195
+ 200 34
= 18 201
imp 202 7
all 203
imp 204 7
imp 205 7
imp 199 206
imp 207 7
imp 208 7
imp 192 209
imp 210 7
imp 211 7
imp 74 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
= 151 12
imp 221 7
all 222
imp 223 7
+ 193 3
= 225 157
imp 226 7
all 227
imp 228 7
imp 229 7
imp 224 230
imp 231 7
imp 232 7
imp 220 233
imp 234 7
imp 235 7
all 236
imp 237 7
imp 185 238
imp 10 239
imp 240 7
imp 181 241
imp 242 7
imp 243 7
imp 180 244
imp 245 7
+ 3 1
= 26 247
imp 246 248
imp 178 249
imp 47 250
imp 16 251
imp 10 252
all 253
all 254
all 255
all 256
all 257"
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
= 25 112
imp 216 89
all 217
imp 218 89
imp 219 201
imp 117 191
imp 221 89
imp 220 222
imp 223 89
imp 224 89
all 225
imp 226 89
all 227
all 228
= 7 17
imp 230 89
all 231
imp 232 89
imp 200 233
all 234
all 235
s 51
+ 237 1
= 238 112
imp 239 89
all 240
imp 241 89
+ 51 1
= 243 17
imp 244 89
all 245
imp 246 89
= 113 51
imp 248 89
all 249
imp 250 89
imp 251 191
= 5 0
imp 253 191
* 51 5
s 255
= 238 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n6
= 169 270
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
v n8
* 5 290
s 291
+ 292 1
s 168
* 294 112
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 291
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 289 309
imp 274 310
all 311
all 312
s 112
+ 314 1
s 127
* 316 5
s 317
= 315 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 112
= 17 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
imp 313 332
imp 333 89
imp 334 89
imp 269 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 8 112
imp 344 89
all 345
imp 346 89
* 5 127
= 315 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 89
imp 343 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 247 361
imp 242 362
imp 363 89
imp 254 364
imp 365 89
imp 366 89
imp 252 367
imp 368 89
imp 369 361
imp 247 370
imp 242 371
all 372
all 373
all 374
= 243 5
imp 376 89
all 377
imp 378 89
= 25 69
imp 380 89
all 381
imp 382 89
imp 379 383
all 384
all 385
= 70 5
imp 387 89
all 388
imp 389 89
imp 192 108
imp 390 391
all 392
all 393
= 169 0
imp 395 89
all 396
imp 397 89
v n5
* 5 399
s 400
+ 401 1
= 402 296
imp 403 89
all 404
imp 405 89
+ 301 400
= 127 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 289 414
imp 398 415
all 416
all 417
imp 269 89
imp 418 419
imp 420 89
imp 421 89
imp 269 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
= 243 6
imp 432 89
all 433
imp 434 89
all 435
= 243 69
imp 437 89
all 438
imp 439 89
imp 379 440
imp 247 441
all 442
all 443
* 112 1
= 445 17
imp 446 89
all 447
imp 448 89
= 445 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
all 456
imp 173 108
all 458
all 459
= 59 17
imp 461 89
all 462
imp 463 89
imp 347 464
imp 379 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 379 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
= 7 314
imp 479 89
all 480
imp 481 89
* 314 1
+ 483 5
= 484 17
imp 485 89
all 486
imp 487 89
imp 488 89
imp 482 489
imp 490 89
imp 491 89
all 492
imp 493 89
all 494
all 495
* 276 1
+ 497 5
= 498 127
imp 499 89
all 500
imp 501 89
imp 502 89
imp 280 503
imp 504 89
imp 505 289
all 506
all 507
all 508
all 509
imp 289 89
all 511
imp 512 89
all 513
all 514
all 515
imp 379 197
all 517
* 5 5
* 5 519
s 520
= 58 521
imp 522 89
all 523
imp 524 89
imp 379 525
all 526
* 112 17
* 528 59
* 148 70
= 529 530
all 531
all 532
all 533
all 534
= 243 127
imp 536 89
all 537
imp 538 89
= 8 127
imp 540 89
all 541
imp 542 89
= 59 399
imp 544 89
all 545
imp 546 89
imp 543 547
imp 379 548
all 549
* 168 399
s 551
* 552 5
* 314 399
s 554
* 555 1
s 556
= 553 557
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 233 564
imp 219 565
imp 550 566
imp 539 567
all 568
all 569
all 570
all 571
s 70
* 5 573
+ 574 1
* 17 575
s 576
s 69
* 578 573
= 577 579
all 580
all 581
all 582
= 59 112
imp 584 89
all 585
imp 586 89
imp 204 587
imp 379 588
all 589
= 7 112
imp 591 89
all 592
imp 593 89
* 6 127
s 595
* 596 1
* 314 127
s 598
* 599 17
s 600
= 597 601
imp 602 89
all 603
imp 604 89
imp 594 605
all 606
imp 607 89
all 608
imp 609 89
imp 590 610
imp 247 611
all 612
all 613
s 483
+ 528 5
* 615 616
+ 17 617
* 1 616
+ 619 17
* 620 314
+ 621 5
= 618 622
all 623
all 624
all 625
all 626
= 169 599
imp 628 89
all 629
imp 630 89
* 1 599
+ 632 17
= 399 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
* 599 1
= 641 5
imp 642 89
all 643
imp 644 89
+ 399 5
= 646 633
imp 647 89
all 648
imp 649 89
imp 650 89
imp 631 651
imp 652 89
imp 645 653
imp 640 654
all 655
all 656
all 657
all 658
all 659
= 243 112
imp 661 89
all 662
imp 663 89
= 59 127
imp 665 89
all 666
imp 667 89
imp 347 668
imp 379 669
all 670
= 5 633
imp 672 89
all 673
imp 674 89
imp 675 89
imp 631 676
imp 677 89
= 169 399
imp 679 89
all 680
imp 681 89
* 168 270
s 683
= 7 684
imp 685 89
all 686
imp 687 89
v n7
* 1 684
+ 690 5
= 689 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 688 696
imp 697 89
= 112 691
imp 699 89
all 700
imp 701 89
imp 702 89
imp 688 703
imp 704 89
imp 698 705
imp 682 706
all 707
all 708
imp 709 89
imp 678 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 347 715
imp 671 716
imp 664 717
all 718
all 719
all 720
all 721
imp 289 543
all 723
all 724
all 725
all 726
+ 316 1
s 399
= 728 729
imp 730 89
all 731
imp 732 89
+ 317 112
= 734 399
* 316 1
+ 736 17
= 737 399
imp 738 204
imp 735 739
imp 733 740
all 741
all 742
all 743
all 744
all 745
all 746
= 169 314
imp 748 89
all 749
imp 750 89
+ 483 17
= 752 127
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
= 484 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 482 764
imp 765 89
imp 766 104
imp 759 767
all 768
all 769
all 770
all 771
imp 289 505
all 773
all 774
all 775
all 776
= 7 599
imp 778 89
all 779
imp 780 89
+ 632 5
= 399 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 781 787
imp 788 89
imp 789 104
imp 640 790
all 791
all 792
all 793
all 794
all 795
= 128 5
imp 797 89
all 798
imp 799 89
* 168 127
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 112 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 698 815
imp 682 816
all 817
all 818
imp 819 89
all 820
imp 821 89
imp 800 822
imp 467 823
imp 379 824
all 825
all 826
all 827
all 828
* 168 689
s 830
= 7 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 5
= 290 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 844 289
imp 274 845
all 846
all 847
imp 848 89
imp 331 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 168 290
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 698
imp 682 878
all 879
all 880
= 169 112
imp 882 89
all 883
imp 884 89
= 399 808
imp 886 89
all 887
imp 888 89
imp 889 89
imp 806 890
imp 891 89
imp 892 698
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
* 5 689
s 903
+ 904 1
= 905 296
imp 906 89
all 907
imp 908 89
+ 301 903
= 127 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 289 917
imp 274 918
all 919
all 920
imp 921 332
imp 922 89
imp 923 89
imp 269 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
s 270
= 169 933
imp 934 89
all 935
imp 936 89
imp 937 918
all 938
all 939
* 112 399
s 941
+ 942 1
s 316
* 944 5
s 945
= 943 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 941
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 940 960
imp 961 89
imp 962 89
imp 269 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 932 971
all 972
all 973
all 974
imp 932 89
all 976
imp 977 89
all 978
all 979
* 5 270
s 981
+ 982 1
= 983 296
imp 984 89
all 985
imp 986 89
+ 301 981
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 289 995
imp 398 996
all 997
all 998
= 315 256
imp 1000 89
all 1001
imp 1002 89
+ 261 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 1011 89
imp 999 1012
imp 1013 89
imp 1014 89
imp 269 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 1 51
imp 1023 1024
all 1025
all 1026
= 315 946
imp 1028 89
all 1029
imp 1030 89
+ 951 112
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 940 1040
imp 1041 89
imp 1042 89
imp 269 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
= 169 689
imp 1052 89
all 1053
imp 1054 89
imp 1055 310
all 1056
all 1057
* 729 5
s 1059
= 315 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 269 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
* 1 112
= 5 1086
imp 1087 89
imp 1085 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1051 1093
all 1094
all 1095
all 1096
= 728 1060
imp 1098 89
all 1099
imp 1100 89
+ 1065 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 1058 1110
imp 1111 89
imp 1112 89
imp 269 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1085 104
imp 1121 1122
all 1123
all 1124
all 1125
all 1126
* 5 868
s 1128
+ 1129 1
= 1130 296
imp 1131 89
all 1132
imp 1133 89
+ 301 1128
= 127 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 289 1142
imp 274 1143
all 1144
all 1145
imp 1146 332
imp 1147 89
imp 1148 89
imp 269 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
+ 290 270
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 1143
all 1163
all 1164
* 399 112
s 1166
+ 1167 1
+ 270 127
s 1169
* 1170 5
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1166
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1165 1186
imp 1187 89
imp 1188 89
imp 269 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1157 1197
all 1198
all 1199
imp 932 1200
all 1201
all 1202
all 1203
= 169 290
imp 1205 89
all 1206
imp 1207 89
imp 1208 1143
all 1209
all 1210
* 933 5
s 1212
= 728 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 269 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1055 1143
all 1239
all 1240
imp 1241 1074
imp 1242 89
imp 1243 89
imp 269 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 390
imp 1238 1253
imp 132 1254
all 1255
all 1256
all 1257
all 1258
all 1259
imp 932 379
all 1261
all 1262
imp 379 1263
all 1264
= 243 399
imp 1266 89
all 1267
imp 1268 89
imp 1252 108
imp 1238 1270
imp 132 1271
imp 1269 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 238 399
imp 1279 89
all 1280
imp 1281 89
+ 399 1
= 1283 51
imp 1284 89
all 1285
imp 1286 89
= 17 0
imp 1287 1288
= 112 0
imp 1290 1288
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 296
imp 1296 89
all 1297
imp 1298 89
+ 301 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 289 1307
imp 1208 1308
all 1309
all 1310
= 315 1213
imp 1312 89
all 1313
imp 1314 89
+ 1218 112
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1311 1324
imp 1325 89
imp 1326 89
imp 269 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 8 399
imp 1336 89
all 1337
imp 1338 89
+ 729 1
= 1340 981
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 539 1353
imp 1282 1354
imp 1355 89
imp 1291 1356
imp 1357 89
imp 1358 89
imp 1289 1359
imp 1360 89
= 315 17
imp 1362 89
all 1363
imp 1364 89
= 728 5
imp 1366 89
all 1367
imp 1368 89
imp 1157 1369
imp 1365 1370
imp 1361 1371
imp 539 1372
imp 1282 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 169 51
imp 1380 89
all 1381
imp 1382 89
imp 1383 415
all 1384
all 1385
* 237 5
s 1387
= 315 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1386 1402
imp 1403 89
imp 1404 89
imp 269 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
imp 369 379
imp 117 1415
imp 242 1416
all 1417
all 1418
all 1419
= 113 127
imp 1421 89
all 1422
imp 1423 89
= 18 112
imp 1424 1425
imp 132 253
imp 1427 89
imp 1426 1428
imp 1429 89
= 159 127
imp 1431 89
all 1432
imp 1433 89
imp 1434 204
imp 1430 1435
all 1436
all 1437
all 1438
all 1439
imp 186 89
imp 1441 204
all 1442
all 1443
imp 543 219
imp 1157 1445
imp 1361 1446
imp 1282 1447
all 1448
all 1449
all 1450
all 1451
all 1452
+ 69 1
= 1454 112
imp 1455 89
imp 594 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 379 1464
all 1465
all 1466
= 1 112
imp 1288 1468
+ 445 5
= 1470 127
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 594 1475
imp 1476 89
imp 664 1477
imp 1478 89
imp 1469 1479
imp 1480 89
imp 1458 1481
all 1482
all 1483
all 1484
all 1485
= 1 17
imp 253 1487
+ 70 5
= 1489 112
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 233 1494
imp 1495 89
imp 247 1496
imp 1497 89
imp 1488 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
all 1504
= 315 399
imp 1506 89
all 1507
imp 1508 89
* 127 112
+ 1510 17
= 1511 399
imp 1512 89
imp 1509 1513
imp 1514 89
= 7 399
imp 1516 89
all 1517
imp 1518 89
* 127 5
+ 1520 1
= 1521 399
imp 1522 89
imp 1519 1523
imp 1524 89
= 112 5
= 17 1
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1525 1530
imp 1515 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
imp 1288 253
= 7 127
imp 1540 89
all 1541
imp 1542 89
+ 528 1
= 1544 127
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 664 1551
imp 1552 89
imp 1539 1553
imp 1554 89
imp 1481 1458
imp 1555 1556
imp 664 1557
all 1558
all 1559
all 1560
all 1561
imp 1481 1455
imp 1555 1563
all 1564
all 1565
all 1566
all 1567
imp 247 1461
imp 1569 89
imp 254 1570
imp 1571 89
all 1456
imp 1573 89
imp 1572 1574
all 1575
all 1576
all 1577
= 728 112
imp 1579 89
all 1580
imp 1581 89
s 133
+ 1583 1
= 1584 135
imp 1585 89
all 1586
imp 1587 89
imp 108 1588
imp 1582 1589
all 1590
all 1591
all 1592
all 1593
* 17 6
= 315 1595
imp 1596 89
all 1597
imp 1598 89
imp 1572 1599
imp 247 1600
all 1601
all 1602
all 1603
+ 148 1
= 1605 127
imp 1606 89
all 1607
imp 1608 89
imp 204 1609
imp 1609 204
imp 1611 89
imp 1610 1612
imp 1613 89
imp 1555 1614
imp 664 1615
all 1616
all 1617
all 1618
all 1619
imp 1157 543
imp 219 1621
imp 1361 1622
imp 539 1623
imp 1282 1624
all 1625
all 1626
all 1627
all 1628
all 1629
= 8 0
imp 1631 89
all 1632
imp 1633 89
imp 1634 191
all 1635
imp 369 191
imp 251 1637
all 1638
all 1639
all 1640
all 1624
all 1642
all 1643
all 1644
all 1645
= 25 51
imp 1647 89
all 1648
imp 1649 89
imp 1650 191
= 0 0
imp 1652 191
= 238 17
imp 1654 89
all 1655
imp 1656 89
= 243 0
imp 1658 89
all 1659
imp 1660 89
* 5 112
= 243 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1634 1667
imp 1668 89
imp 1669 89
imp 932 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1661 1675
imp 1657 1676
imp 1677 89
imp 1653 1678
imp 1679 89
imp 1680 89
imp 1651 1681
imp 1682 89
imp 1683 191
all 1684
all 1685
imp 1288 191
imp 1543 1607
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 664 1692
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 104
imp 1555 1697
all 1698
all 1699
all 1700
all 1701
= 1454 0
imp 1703 89
imp 594 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 247 1709
imp 1710 89
imp 254 1711
imp 1712 89
imp 1713 191
all 1714
all 1715
= 169 1292
imp 1717 89
all 1718
imp 1719 89
v n12
* 5 1721
s 1722
+ 1723 1
= 1724 296
imp 1725 89
all 1726
imp 1727 89
+ 301 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 289 1736
imp 1720 1737
all 1738
all 1739
s 689
+ 1741 1
s 290
* 1743 5
s 1744
= 1742 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 689
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1740 1759
imp 1760 89
imp 1761 89
imp 269 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 127 0
imp 1771 1290
= 7 270
imp 1773 89
all 1774
imp 1775 89
* 399 127
+ 1777 1
= 1778 689
imp 1779 89
imp 1776 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1269 1785
imp 1786 89
imp 1772 1787
imp 1788 89
+ 290 1
= 1790 51
imp 1791 89
all 1792
imp 1793 89
imp 1794 1288
= 238 290
imp 1796 89
all 1797
imp 1798 89
v n13
* 5 1800
s 1801
+ 1802 1
= 1803 296
imp 1804 89
all 1805
imp 1806 89
+ 301 1801
= 127 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 289 1815
imp 1208 1816
all 1817
all 1818
imp 1819 1324
imp 1820 89
imp 1821 89
imp 269 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 1340 1128
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1339 1835
imp 1836 89
imp 1837 89
imp 1830 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 539 1843
imp 1799 1844
imp 1845 89
imp 1291 1846
imp 1847 89
imp 1848 89
imp 1795 1849
imp 1850 89
imp 1794 253
= 270 0
imp 1853 253
= 243 689
imp 1855 89
all 1856
imp 1857 89
imp 1055 1816
all 1859
all 1860
imp 1861 1074
imp 1862 89
imp 1863 89
imp 269 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 8 290
imp 1873 89
all 1874
imp 1875 89
+ 1743 1
= 1877 1128
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1858 1890
imp 1799 1891
imp 1892 89
imp 1854 1893
imp 1894 89
imp 1895 89
imp 1852 1896
imp 1897 89
+ 270 1
= 1899 17
imp 1900 89
all 1901
imp 1902 89
= 1283 5
imp 1903 1904
= 25 270
imp 1906 89
all 1907
imp 1908 89
imp 1909 191
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 1527
imp 1898 1914
imp 1851 1915
imp 1789 1916
imp 1770 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
= 399 0
imp 1927 1290
= 243 270
imp 1929 89
all 1930
imp 1931 89
= 7 689
imp 1933 89
all 1934
imp 1935 89
* 270 127
+ 1937 1
= 1938 399
imp 1939 89
imp 1936 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1932 1945
imp 1946 89
imp 1928 1947
imp 1948 89
= 1899 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 1288
= 238 270
imp 1955 89
all 1956
imp 1957 89
v n11
* 5 1959
s 1960
+ 1961 1
= 1962 296
imp 1963 89
all 1964
imp 1965 89
+ 301 1960
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 289 1974
imp 1208 1975
all 1976
all 1977
imp 1978 1324
imp 1979 89
imp 1980 89
imp 269 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 1340 903
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1339 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 539 2002
imp 1958 2003
imp 2004 89
imp 1291 2005
imp 2006 89
imp 2007 89
imp 1954 2008
imp 2009 89
imp 1953 253
imp 1771 253
imp 1055 1975
all 2013
all 2014
imp 2015 1074
imp 2016 89
imp 2017 89
imp 269 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 8 270
imp 2027 89
all 2028
imp 2029 89
+ 933 1
= 2031 903
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 2026 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1269 2044
imp 1958 2045
imp 2046 89
imp 2012 2047
imp 2048 89
imp 2049 89
imp 2011 2050
imp 2051 89
imp 247 376
imp 1651 89
imp 2053 2054
imp 2055 89
imp 2056 1527
imp 2052 2057
imp 2010 2058
imp 1949 2059
all 2060
all 2061
all 2062
all 2063
all 2064
all 2065
imp 664 244
imp 252 89
imp 2067 2068
imp 2069 89
imp 2070 89
all 2071
= 25 127
imp 2073 89
all 2074
imp 2075 89
imp 2076 344
= 128 17
imp 2078 89
all 2079
imp 2080 89
imp 2081 191
imp 2082 89
imp 2077 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
hyp
spec 228 5 2089
spec 2088 51 2090
+ 5 51
= 17 2092
= 112 1
+ 51 5
= 2095 1
+ 17 51
= 1 2097
= 25 42
spec 15 5 2089
spec 2099 51 2100
refl 2092
law 2102
subst 2098 2092 2095 2101 2103
= 2095 243
imp 1771 1288
imp 1989 2039
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 1269 2111
imp 1958 2112
imp 2113 89
imp 2106 2114
imp 2115 89
imp 2116 89
imp 1954 2117
imp 2118 89
imp 1290 253
imp 2026 1997
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 539 2125
imp 1958 2126
imp 2127 89
imp 2120 2128
imp 2129 89
imp 2130 89
imp 2011 2131
imp 2132 89
imp 1853 1771
= 7 290
imp 2135 89
all 2136
imp 2137 89
* 689 399
+ 2139 1
= 2140 270
imp 2141 89
imp 2138 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 1858 2147
imp 2148 89
imp 2134 2149
imp 2150 89
+ 689 1
= 2152 51
imp 2153 89
all 2154
imp 2155 89
imp 2156 1288
= 238 689
imp 2158 89
all 2159
imp 2160 89
imp 1208 1737
all 2162
all 2163
imp 2164 1324
imp 2165 89
imp 2166 89
imp 269 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 2031 291
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2030 2180
imp 2181 89
imp 2182 89
imp 2175 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 1269 2188
imp 2161 2189
imp 2190 89
imp 2106 2191
imp 2192 89
imp 2193 89
imp 2157 2194
imp 2195 89
imp 2156 1290
= 169 868
imp 2198 89
all 2199
imp 2200 89
imp 2201 1737
all 2202
all 2203
* 1741 5
s 2205
= 315 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 89
imp 2204 2220
imp 2221 89
imp 2222 89
imp 269 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 8 689
imp 2232 89
all 2233
imp 2234 89
= 1742 291
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2235 2240
imp 2241 89
imp 2242 89
imp 2231 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 1932 2248
imp 2161 2249
imp 2250 89
imp 1928 2251
imp 2252 89
imp 2253 89
imp 2197 2254
imp 2255 89
imp 539 661
= 128 51
imp 2258 89
all 2259
imp 2260 89
imp 2261 191
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 1527
imp 2256 2266
imp 2196 2267
imp 2151 2268
= 689 0
imp 2270 1927
= 243 290
imp 2272 89
all 2273
imp 2274 89
= 7 868
imp 2276 89
all 2277
imp 2278 89
* 290 270
+ 2280 1
= 2281 689
imp 2282 89
imp 2279 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2275 2288
imp 2289 89
imp 2271 2290
imp 2291 89
imp 1794 1290
imp 2201 1816
all 2294
all 2295
imp 2296 2220
imp 2297 89
imp 2298 89
imp 269 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
= 1742 1128
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2235 2312
imp 2313 89
imp 2314 89
imp 2307 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1932 2320
imp 1799 2321
imp 2322 89
imp 1928 2323
imp 2324 89
imp 2325 89
imp 2293 2326
imp 2327 89
imp 2056 2094
imp 1898 2329
imp 2328 2330
imp 2292 2331
all 2332
= 290 0
imp 2334 1853
= 243 868
imp 2336 89
all 2337
imp 2338 89
= 7 1292
imp 2340 89
all 2341
imp 2342 89
* 868 689
+ 2344 1
= 2345 290
imp 2346 89
imp 2343 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2339 2352
imp 2353 89
imp 2335 2354
imp 2355 89
+ 868 1
= 2357 51
imp 2358 89
all 2359
imp 2360 89
imp 2361 1288
imp 1853 1288
= 238 868
imp 2364 89
all 2365
imp 2366 89
v n14
* 5 2368
s 2369
+ 2370 1
= 2371 296
imp 2372 89
all 2373
imp 2374 89
+ 301 2369
= 127 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 289 2383
imp 1208 2384
all 2385
all 2386
imp 2387 1324
imp 2388 89
imp 2389 89
imp 269 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 1877 1293
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 1876 2403
imp 2404 89
imp 2405 89
imp 2398 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 1858 2411
imp 2367 2412
imp 2413 89
imp 2363 2414
imp 2415 89
imp 2416 89
imp 2362 2417
imp 2418 89
imp 2361 253
imp 2270 253
imp 1055 2384
all 2422
all 2423
imp 2424 1074
imp 2425 89
imp 2426 89
imp 269 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 8 868
imp 2436 89
all 2437
imp 2438 89
s 868
+ 2440 1
= 2441 1293
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 89
imp 2435 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2275 2454
imp 2367 2455
imp 2456 89
imp 2421 2457
imp 2458 89
imp 2459 89
imp 2420 2460
imp 2461 89
imp 2462 2057
imp 2419 2463
imp 2356 2464
all 2465
all 2466
= 868 0
imp 2468 1290
= 243 1292
imp 2470 89
all 2471
imp 2472 89
= 7 1959
imp 2474 89
all 2475
imp 2476 89
* 1292 127
+ 2478 1
= 2479 868
imp 2480 89
imp 2477 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2473 2486
imp 2487 89
imp 2469 2488
imp 2489 89
+ 1292 1
= 2491 51
imp 2492 89
all 2493
imp 2494 89
imp 2495 1288
= 238 1292
imp 2497 89
all 2498
imp 2499 89
v n15
* 5 2501
s 2502
+ 2503 1
= 2504 296
imp 2505 89
all 2506
imp 2507 89
+ 301 2502
= 127 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 289 2516
imp 1208 2517
all 2518
all 2519
imp 2520 1324
imp 2521 89
imp 2522 89
imp 269 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
= 1340 1960
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 1339 2536
imp 2537 89
imp 2538 89
imp 2531 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 539 2544
imp 2500 2545
imp 2546 89
imp 1291 2547
imp 2548 89
imp 2549 89
imp 2496 2550
imp 2551 89
imp 2495 253
imp 2334 253
imp 1055 2517
all 2555
all 2556
imp 2557 1074
imp 2558 89
imp 2559 89
imp 269 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
= 8 1292
imp 2569 89
all 2570
imp 2571 89
s 1292
+ 2573 1
= 2574 1960
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2568 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2339 2587
imp 2500 2588
imp 2589 89
imp 2554 2590
imp 2591 89
imp 2592 89
imp 2553 2593
imp 2594 89
imp 2595 2057
imp 2552 2596
imp 2490 2597
all 2598
all 2599
all 2600
= 1292 0
imp 2602 1290
= 243 1959
imp 2604 89
all 2605
imp 2606 89
= 7 1721
imp 2608 89
all 2609
imp 2610 89
* 1959 127
+ 2612 1
= 2613 399
imp 2614 89
imp 2611 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2607 2620
imp 2621 89
imp 2603 2622
imp 2623 89
+ 1959 1
= 2625 51
imp 2626 89
all 2627
imp 2628 89
imp 2629 1288
= 238 1959
imp 2631 89
all 2632
imp 2633 89
v n16
* 5 2635
s 2636
+ 2637 1
= 2638 296
imp 2639 89
all 2640
imp 2641 89
+ 301 2636
= 127 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 289 2650
imp 1208 2651
all 2652
all 2653
imp 2654 1324
imp 2655 89
imp 2656 89
imp 269 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 1340 1722
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 1339 2670
imp 2671 89
imp 2672 89
imp 2665 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 539 2678
imp 2634 2679
imp 2680 89
imp 1291 2681
imp 2682 89
imp 2683 89
imp 2630 2684
imp 2685 89
imp 2629 253
imp 1055 2651
all 2688
all 2689
imp 2690 1074
imp 2691 89
imp 2692 89
imp 269 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 2031 1722
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2030 2706
imp 2707 89
imp 2708 89
imp 2701 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 1269 2714
imp 2634 2715
imp 2716 89
imp 2012 2717
imp 2718 89
imp 2719 89
imp 2687 2720
imp 2721 89
imp 2722 2057
imp 2686 2723
imp 2624 2724
all 2725
all 2726
all 2727
all 2728
spec 2065 399 2089
spec 2729 127 2730
spec 2601 112 2731
spec 2467 5 2732
spec 2333 17 2733
spec 2269 1 2734
mp 1949 2735 2089
mp 2133 2736 2089
mp 2119 2737 2089
mp 2070 2738 2089
refl 5
law 2740
subst 1487 5 1 2739 2741
refl 243
law 2743
subst 2105 1 5 2742 2744
subst 2096 2095 2092 2104 2745
= 1 2095
mp 2067 2089 2089
intro 2748
intro 2749
mp 2069 2089 2750
intro 2751
dne 2752
= 1899 399
imp 2754 89
all 2755
imp 2756 89
= 2152 270
imp 2758 89
all 2759
imp 2760 89
imp 2156 191
imp 1927 191
imp 274 1737
all 2764
all 2765
imp 2766 332
imp 2767 89
imp 2768 89
imp 269 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 2243
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 1932 2782
imp 2161 2783
imp 2784 89
imp 2763 2785
imp 2786 89
imp 2787 89
imp 2762 2788
imp 2789 89
imp 2790 379
imp 2761 2791
imp 2161 2792
= 1790 17
imp 2794 89
all 2795
imp 2796 89
imp 1794 191
imp 274 1816
all 2799
all 2800
imp 2801 332
imp 2802 89
imp 2803 89
imp 269 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 315 1128
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 347 2817
imp 2818 89
imp 2819 89
imp 2812 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 247 2825
imp 1799 2826
imp 2827 89
imp 254 2828
imp 2829 89
imp 2830 89
imp 2798 2831
imp 2832 89
imp 2833 379
imp 2797 2834
imp 1799 2835
all 2836
spec 1419 399 2089
spec 2837 127 2838
spec 2793 17 2839
mp 1958 2840 2089
mp 2757 2841 2089
mp 2119 2842 2089
mp 664 2753 2843
subst 2747 243 17 2844 2744
subst 2094 243 2092 2746 2845
mp 2093 2089 2846
intro 2847
gen 2848
mp 2072 2091 2849
intro 2850
dne 2851
intro 2852
intro 2853
intro 2854
intro 2855
intro 2856
gen 2857
gen 2858
gen 2859
gen 2860
gen 2861
intro 2862
imp 1383 1308
all 2864
all 2865
= 1877 1388
imp 2867 89
all 2868
imp 2869 89
+ 1393 290
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 2878 89
imp 2866 2879
imp 2880 89
imp 2881 89
imp 269 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 1383 1975
all 2891
all 2892
= 2441 1388
imp 2894 89
all 2895
imp 2896 89
+ 1393 868
= 17 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 2905 89
imp 2893 2906
imp 2907 89
imp 2908 89
imp 269 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2231 2183
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 1269 2922
imp 2161 2923
imp 2924 89
imp 1772 2925
imp 2926 89
imp 2927 89
imp 2197 2928
imp 2929 89
imp 1927 1288
imp 2175 2243
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 1932 2936
imp 2161 2937
imp 2938 89
imp 2931 2939
imp 2940 89
imp 2941 89
imp 2157 2942
imp 2943 89
imp 2070 2094
imp 2944 2945
imp 2930 2946
imp 2151 2947
imp 2917 2948
imp 1383 1737
all 2950
all 2951
= 2574 1388
imp 2953 89
all 2954
imp 2955 89
+ 1393 1292
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2956 2962
imp 2963 89
imp 2964 89
imp 2952 2965
imp 2966 89
imp 2967 89
imp 269 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 1794 1771
imp 1927 1771
imp 1720 1816
all 2979
all 2980
= 315 1745
imp 2982 89
all 2983
imp 2984 89
+ 1750 112
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 2981 2994
imp 2995 89
imp 2996 89
imp 269 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 2315
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 1932 3010
imp 1799 3011
imp 3012 89
imp 2978 3013
imp 3014 89
imp 3015 89
imp 2977 3016
imp 3017 89
= 127 1
imp 2056 3019
imp 1898 3020
imp 3018 3021
imp 2292 3022
imp 2976 3023
all 3024
imp 1383 1816
all 3026
all 3027
s 1959
+ 3029 1
= 3030 1388
imp 3031 89
all 3032
imp 3033 89
+ 1393 1959
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 3028 3043
imp 3044 89
imp 3045 89
imp 269 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 2465
all 3055
all 3056
imp 1383 2384
all 3058
all 3059
s 1721
+ 3061 1
= 3062 1388
imp 3063 89
all 3064
imp 3065 89
+ 1393 1721
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3060 3075
imp 3076 89
imp 3077 89
imp 269 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 2598
all 3087
all 3088
all 3089
imp 1383 2517
all 3091
all 3092
= 1742 1388
imp 3094 89
all 3095
imp 3096 89
+ 1393 689
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
imp 3093 3106
imp 3107 89
imp 3108 89
imp 269 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
= 1778 1292
imp 3118 89
imp 1776 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 1269 3124
imp 3125 89
imp 1772 3126
imp 3127 89
imp 2468 253
= 8 1959
imp 3130 89
all 3131
imp 3132 89
= 3030 1722
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3133 3138
imp 3139 89
imp 3140 89
imp 2701 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 2473 3146
imp 2634 3147
imp 3148 89
imp 3129 3149
imp 3150 89
imp 3151 89
imp 2687 3152
imp 3153 89
imp 3154 2057
imp 2686 3155
imp 3128 3156
imp 3117 3157
all 3158
all 3159
all 3160
all 3161
imp 1720 2651
all 3163
all 3164
imp 3165 1759
imp 3166 89
imp 3167 89
imp 269 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 1778 1959
imp 3177 89
imp 1776 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1269 3183
imp 3184 89
imp 1772 3185
imp 3186 89
+ 1721 1
= 3188 51
imp 3189 89
all 3190
imp 3191 89
imp 3192 1288
= 238 1721
imp 3194 89
all 3195
imp 3196 89
v n17
* 5 3198
s 3199
+ 3200 1
= 3201 296
imp 3202 89
all 3203
imp 3204 89
+ 301 3199
= 127 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 289 3213
imp 1208 3214
all 3215
all 3216
imp 3217 1324
imp 3218 89
imp 3219 89
imp 269 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 1340 1801
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1339 3233
imp 3234 89
imp 3235 89
imp 3228 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 539 3241
imp 3197 3242
imp 3243 89
imp 1291 3244
imp 3245 89
imp 3246 89
imp 3193 3247
imp 3248 89
imp 3192 253
imp 2602 253
imp 1055 3214
all 3252
all 3253
imp 3254 1074
imp 3255 89
imp 3256 89
imp 269 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 8 1721
imp 3266 89
all 3267
imp 3268 89
= 3062 1801
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3269 3274
imp 3275 89
imp 3276 89
imp 3265 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 2607 3282
imp 3197 3283
imp 3284 89
imp 3251 3285
imp 3286 89
imp 3287 89
imp 3250 3288
imp 3289 89
imp 3290 1914
imp 3249 3291
imp 3187 3292
imp 3176 3293
all 3294
all 3295
all 3296
all 3297
all 3298
imp 1720 3214
all 3300
all 3301
imp 3302 1759
imp 3303 89
imp 3304 89
imp 269 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
+ 1800 1
= 3314 51
imp 3315 89
all 3316
imp 3317 89
imp 3318 1288
= 238 1800
imp 3320 89
all 3321
imp 3322 89
v n18
* 5 3324
s 3325
+ 3326 1
= 3327 296
imp 3328 89
all 3329
imp 3330 89
+ 301 3325
= 127 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
imp 289 3339
imp 1208 3340
all 3341
all 3342
imp 3343 1324
imp 3344 89
imp 3345 89
imp 269 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 1340 2369
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 1339 3359
imp 3360 89
imp 3361 89
imp 3354 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 539 3367
imp 3323 3368
imp 3369 89
imp 1291 3370
imp 3371 89
imp 3372 89
imp 3319 3373
imp 3374 89
imp 3318 253
imp 1055 3340
all 3377
all 3378
imp 3379 1074
imp 3380 89
imp 3381 89
imp 269 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
= 1877 2369
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 1876 3395
imp 3396 89
imp 3397 89
imp 3390 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 1858 3403
imp 3323 3404
imp 3405 89
imp 1854 3406
imp 3407 89
imp 3408 89
imp 3376 3409
imp 3410 89
imp 3411 1914
imp 3375 3412
imp 1789 3413
imp 3313 3414
all 3415
all 3416
all 3417
all 3418
all 3419
all 3420
spec 1925 399 2089
spec 3421 127 3422
spec 3299 51 3423
spec 3162 399 3424
spec 3090 112 3425
spec 3057 17 3426
spec 3025 5 3427
spec 2949 1 3428
spec 1413 399 2089
mp 2890 3429 3430
mp 1949 3431 2089
mp 2010 3432 2089
mp 2052 3433 2089
mp 2056 3434 2089
intro 3435
intro 3436
intro 3437
intro 3438
gen 3439
gen 3440
gen 3441
gen 3442
gen 3443
gen 3444
mp 2066 2863 3445
intro 3446
imp 1794 89
imp 1853 89
imp 543 2094
imp 800 3450
spec 214 17 2089
spec 3451 1 3452
imp 1288 89
imp 1830 89
all 3455
imp 274 2384
all 3457
all 3458
imp 3459 332
imp 3460 89
imp 3461 89
imp 269 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
spec 979 689 2089
spec 3473 17 3474
+ 689 127
+ 3476 1
= 3477 112
imp 3478 89
all 3479
imp 3480 89
= 2152 112
imp 3482 89
all 3483
imp 3484 89
+ 270 5
= 3486 17
imp 3485 3487
= 113 689
imp 3489 89
all 3490
imp 3491 89
imp 3492 253
imp 3493 89
imp 3488 3494
imp 3495 89
= 1790 127
imp 3497 89
all 3498
imp 3499 89
+ 689 17
= 3501 112
imp 3500 3502
= 128 290
imp 3504 89
all 3505
imp 3506 89
imp 3507 1288
imp 3508 89
imp 3503 3509
imp 3510 89
+ 290 5
+ 3512 1
= 3513 127
imp 3514 89
all 3515
imp 3516 89
imp 3517 347
imp 3511 3518
= 2357 399
imp 3520 89
all 3521
imp 3522 89
= 3512 127
imp 3523 3524
= 1283 868
imp 3526 89
all 3527
imp 3528 89
imp 3529 253
imp 3530 89
imp 3525 3531
imp 3532 89
+ 868 5
+ 3534 1
= 3535 399
imp 3536 89
all 3537
imp 3538 89
imp 3539 204
imp 3533 3540
all 3541
= 113 270
imp 3543 89
all 3544
imp 3545 89
= 18 399
imp 3546 3547
= 1899 112
imp 3549 89
all 3550
imp 3551 89
imp 3552 253
imp 3553 89
imp 3548 3554
imp 3555 89
= 159 270
imp 3557 89
all 3558
imp 3559 89
imp 3560 204
imp 3556 3561
all 3562
all 3563
spec 1439 17 2089
spec 3564 270 3565
spec 3542 5 3566
spec 3519 112 3567
mp 3496 3568 2089
* 270 5
+ 3570 1
= 3571 290
imp 3572 89
all 3573
imp 3574 89
+ 1959 290
= 169 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 1816
all 3581
all 3582
* 290 112
s 3584
+ 3585 1
+ 868 270
s 3587
* 3588 5
s 3589
= 3586 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 3584
= 17 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
imp 3603 89
imp 3583 3604
imp 3605 89
imp 3606 89
imp 269 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 2270 1288
imp 2398 2449
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 2275 3621
imp 2367 3622
imp 3623 89
imp 3616 3624
imp 3625 89
imp 3626 89
imp 2362 3627
imp 3628 89
imp 2495 1290
imp 2334 1290
imp 2201 2517
all 3632
all 3633
imp 3634 2220
imp 3635 89
imp 3636 89
imp 269 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 2582
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 2339 3650
imp 2500 3651
imp 3652 89
imp 3631 3653
imp 3654 89
imp 3655 89
imp 3630 3656
imp 3657 89
+ 1721 868
= 169 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 2384
all 3664
all 3665
+ 1292 689
s 3667
* 3668 5
s 3669
= 315 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 112
= 17 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 89
imp 3666 3684
imp 3685 89
imp 3686 89
imp 269 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
+ 290 399
+ 3696 1
= 3697 127
imp 3698 89
all 3699
imp 3700 89
imp 2439 3701
imp 3695 3702
imp 3658 3703
imp 2500 3704
* 399 1
imp 2629 1771
imp 2468 1771
imp 3165 2994
imp 3709 89
imp 3710 89
imp 269 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 3141
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 2473 3724
imp 2634 3725
imp 3726 89
imp 3708 3727
imp 3728 89
imp 3729 89
imp 3707 3730
imp 3731 89
imp 274 2517
all 3733
all 3734
imp 3735 332
imp 3736 89
imp 3737 89
imp 269 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
= 25 399
imp 3747 89
all 3748
imp 3749 89
imp 2572 3750
imp 3746 3751
imp 3732 3752
imp 2634 3753
all 3754
+ 270 112
imp 2602 1288
imp 3228 3277
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 2607 3762
imp 3197 3763
imp 3764 89
imp 3757 3765
imp 3766 89
imp 3767 89
imp 3193 3768
imp 3769 89
imp 274 2651
all 3771
all 3772
imp 3773 332
imp 3774 89
imp 3775 89
imp 269 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3133 219
imp 3784 3785
imp 3770 3786
imp 3197 3787
all 3788
all 3789
imp 274 3214
all 3791
all 3792
imp 3793 332
imp 3794 89
imp 3795 89
imp 269 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 1445
imp 3375 3805
imp 3323 3806
all 3807
all 3808
all 3809
spec 1452 290 2089
spec 3810 689 3811
spec 3790 17 3812
spec 3755 3756 3813
spec 3705 3706 3814
mp 2367 3815 2089
mp 3629 3816 2089
imp 2201 2384
all 3818
all 3819
imp 3820 2220
imp 3821 89
imp 3822 89
imp 269 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 868 112
s 3832
+ 3833 1
= 3834 3670
imp 3835 89
all 3836
imp 3837 89
+ 3675 3832
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3666 3847
imp 3848 89
imp 3849 89
imp 269 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3831 3858
+ 1800 270
= 169 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 2517
all 3865
all 3866
* 1292 112
s 3868
+ 3869 1
+ 1959 127
s 3871
* 3872 5
s 3873
= 3870 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 3868
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3867 3888
imp 3889 89
imp 3890 89
imp 269 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3746 3899
all 3900
= 169 1959
imp 3902 89
all 3903
imp 3904 89
imp 3905 1816
all 3906
all 3907
* 2440 5
s 3909
= 1877 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 290
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
imp 3923 89
imp 3908 3924
imp 3925 89
imp 3926 89
imp 269 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
= 169 1721
imp 3936 89
all 3937
imp 3938 89
imp 3939 2384
all 3940
all 3941
* 2573 5
s 3943
= 315 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 112
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
imp 3957 89
imp 3942 3958
imp 3959 89
imp 3960 89
imp 269 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
+ 2368 270
= 169 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 2651
all 3975
all 3976
+ 1721 127
s 3978
* 3979 5
s 3980
= 1168 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 1166
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3977 3995
imp 3996 89
imp 3997 89
imp 269 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3784 4006
all 4007
all 4008
imp 3969 4009
imp 1162 3214
all 4011
all 4012
imp 4013 1186
imp 4014 89
imp 4015 89
imp 269 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3804 4024
all 4025
all 4026
imp 3746 4027
all 4028
spec 1203 290 2089
spec 4029 270 4030
spec 4010 399 4031
mp 3935 4032 2089
spec 3901 112 4033
spec 3859 1 4034
mp 1830 4035 2089
mp 3615 3817 4036
imp 1339 3575
imp 3575 1339
imp 4039 89
imp 4038 4040
* 270 399
+ 4042 1
= 4043 290
imp 4044 89
imp 1936 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 1932 4050
imp 4051 89
imp 2978 4052
imp 4053 89
imp 1853 1927
* 689 270
+ 4056 1
= 4057 868
imp 4058 89
imp 2138 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 1858 4064
imp 4065 89
imp 4055 4066
imp 4067 89
* 689 5
+ 4069 1
= 4070 868
imp 4071 89
all 4072
imp 4073 89
imp 2030 4074
imp 4074 2030
imp 4076 89
imp 4075 4077
imp 4078 89
imp 4068 4079
imp 1858 4080
* 290 17
+ 4082 1
= 4083 1292
imp 4084 89
imp 2279 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 2275 4090
imp 4091 89
imp 2421 4092
imp 4093 89
* 290 5
+ 4095 1
= 4096 1292
imp 4097 89
all 4098
imp 4099 89
imp 204 4100
imp 4100 204
imp 4102 89
imp 4101 4103
imp 4104 89
imp 4094 4105
imp 2275 4106
all 4107
= 1544 1959
imp 4109 89
imp 1543 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 664 4115
imp 4116 89
imp 1539 4117
imp 4118 89
= 1605 1959
imp 4120 89
all 4121
imp 4122 89
imp 204 4123
imp 4123 204
imp 4125 89
imp 4124 4126
imp 4127 89
imp 4119 4128
imp 664 4129
all 4130
all 4131
spec 1619 689 2089
spec 4132 399 4133
spec 4108 127 4134
spec 4081 1 4135
imp 3969 379
imp 3746 379
all 4138
spec 1264 290 2089
= 243 237
imp 4141 89
all 4142
imp 4143 89
= 238 5
imp 4145 89
all 4146
imp 4147 89
imp 4148 379
imp 4144 4149
imp 108 379
imp 247 4151
all 4152
spec 125 51 2089
spec 4153 237 4154
spec 4150 290 4155
spec 102 51 2089
mp 4144 4156 4157
mp 2367 4158 2089
mp 2339 4140 4159
spec 4139 270 4160
spec 4137 399 4161
mp 3935 4162 2089
mp 1932 4136 4163
mp 4054 4164 2089
mp 4038 2089 2089
intro 4166
intro 4167
mp 4041 4165 4168
intro 4169
dne 4170
= 128 127
imp 4172 89
all 4173
imp 4174 89
imp 2361 1290
= 2031 1293
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 2030 4181
imp 4182 89
imp 4183 89
imp 3831 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 1269 4189
imp 2367 4190
imp 4191 89
imp 1772 4192
imp 4193 89
imp 4194 89
imp 4176 4195
imp 4196 89
imp 2495 1771
imp 1720 2517
all 4199
all 4200
imp 4201 2994
imp 4202 89
imp 4203 89
imp 269 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 1742 1960
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 2235 4217
imp 4218 89
imp 4219 89
imp 4212 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 1932 4225
imp 2500 4226
imp 4227 89
imp 2978 4228
imp 4229 89
imp 4230 89
imp 4198 4231
imp 4232 89
= 1283 399
imp 4234 89
all 4235
imp 4236 89
imp 3831 2030
imp 4237 4238
imp 4233 4239
imp 1932 4240
imp 2629 1927
imp 3905 2651
all 4243
all 4244
= 315 3910
imp 4246 89
all 4247
imp 4248 89
+ 3915 112
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
imp 4257 89
imp 4245 4258
imp 4259 89
imp 4260 89
imp 269 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
= 1877 1722
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 1876 4274
imp 4275 89
imp 4276 89
imp 4269 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 1858 4282
imp 2634 4283
imp 4284 89
imp 4055 4285
imp 4286 89
imp 4287 89
imp 4242 4288
imp 4289 89
imp 3746 2235
imp 1909 4291
imp 4290 4292
imp 1858 4293
all 4294
= 2441 1801
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 2439 4300
imp 4301 89
imp 4302 89
imp 3228 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 2275 4308
imp 3197 4309
imp 4310 89
imp 3616 4311
imp 4312 89
imp 4313 89
imp 3193 4314
imp 4315 89
imp 3784 1876
imp 219 4317
imp 4316 4318
imp 2275 4319
all 4320
all 4321
imp 3804 543
imp 219 4323
imp 3375 4324
imp 539 4325
all 4326
all 4327
all 4328
spec 1645 290 2089
spec 4329 127 4330
spec 4322 112 4331
spec 4295 112 4332
spec 4241 1 4333
= 0 127
imp 4335 89
= 2 399
imp 4337 89
all 4338
imp 4339 89
= 0 1
imp 4341 89
imp 4342 379
imp 97 4343
spec 210 0 2089
spec 4344 127 4345
spec 97 127 2089
mp 4340 4346 4347
imp 1652 1290
= 243 1293
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 1634 4354
imp 4355 89
imp 4356 89
imp 3831 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 1661 4362
imp 2367 4363
imp 4364 89
imp 4349 4365
imp 4366 89
imp 4367 89
imp 4176 4368
imp 4369 89
imp 2495 191
= 243 1960
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 1634 4376
imp 4377 89
imp 4378 89
imp 3746 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 1661 4384
imp 2500 4385
imp 4386 89
imp 1653 4387
imp 4388 89
imp 4389 89
imp 4371 4390
imp 4391 89
imp 4392 191
spec 1685 290 2089
spec 4393 112 4394
imp 191 1771
= 169 1960
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 204 4401
imp 4402 89
imp 4403 89
imp 4212 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 379 4409
imp 2500 4410
imp 4411 89
imp 4396 4412
imp 4413 89
imp 4414 89
imp 4198 4415
imp 4416 89
subst 4417 127 0 2089 2089
mp 4370 4395 4418
mp 1290 2089 4419
intro 4420
refl 0
law 4422
subst 191 0 127 2089 4423
mp 1771 4421 4424
intro 4425
mp 4336 4348 4426
mp 1269 4334 4427
mp 4197 4428 2089
spec 92 112 2089
mp 4175 4429 4430
mp 1830 4431 2089
mp 1339 4171 4432
mp 3575 4037 4433
mp 3481 3569 4434
mp 2081 2089 4435
intro 4436
gen 4437
mp 3456 3475 4438
intro 4439
dne 4440
mp 121 2089 4441
intro 4442
refl 17
law 4444
subst 1468 17 0 2089 4445
spec 97 1 2089
subst 204 0 17 4446 4447
mp 121 2089 4448
intro 4449
mp 3454 4443 4450
intro 4451
dne 4452
mp 121 3453 4453
imp 2812 89
all 4455
spec 3473 1 3474
= 113 399
imp 4458 89
all 4459
imp 4460 89
imp 2030 4461
imp 2435 4462
imp 4233 4463
imp 2500 4464
imp 2235 1909
imp 3746 4466
imp 4290 4467
imp 2634 4468
all 4469
imp 1876 219
imp 3784 4471
imp 4316 4472
imp 3197 4473
all 4474
all 4475
spec 3810 127 3811
spec 4476 112 4477
spec 4470 5 4478
spec 4465 1 4479
mp 2367 4480 2089
mp 4197 4481 2089
mp 2812 4482 2089
mp 4039 2089 2089
intro 4484
intro 4485
mp 4041 4165 4486
intro 4487
dne 4488
= 3586 1060
imp 4490 89
all 4491
imp 4492 89
+ 1065 3584
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 1861 4502
imp 4503 89
imp 4504 89
imp 269 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
= 113 112
imp 4514 89
all 4515
imp 4516 89
imp 2398 2439
imp 4175 4518
imp 3658 4519
imp 2339 4520
imp 3746 2572
imp 3750 4522
imp 3732 4523
imp 2473 4524
all 4525
imp 3784 3133
imp 219 4527
imp 3770 4528
imp 2607 4529
all 4530
all 4531
spec 4329 689 4330
spec 4532 17 4533
spec 4526 17 4534
spec 4521 3706 4535
= 0 689
imp 4537 89
= 2 290
imp 4539 89
all 4540
imp 4541 89
spec 4344 689 4345
spec 97 689 2089
mp 4542 4543 4544
subst 191 0 689 2089 4423
mp 2270 2089 4546
intro 4547
mp 4538 4545 4548
mp 2275 4536 4549
mp 3629 4550 2089
spec 92 17 2089
mp 4517 4551 4552
imp 682 2384
all 4554
all 4555
* 868 127
s 4557
+ 4558 1
* 314 5
s 4560
= 4559 4561
imp 4562 89
all 4563
imp 4564 89
* 1 4561
+ 4566 4557
= 17 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4565 4572
imp 4573 89
imp 4574 89
imp 4556 4575
imp 4576 89
imp 4577 89
imp 269 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
mp 3488 2089 2089
intro 4587
intro 4588
mp 3495 2089 4589
intro 4590
dne 4591
imp 3492 89
imp 800 89
imp 4594 543
spec 206 17 2089
spec 4595 270 4596
mp 3493 2089 2089
intro 4598
intro 4599
mp 3495 2089 4600
intro 4601
dne 4602
mp 3492 4603 2089
mp 253 2089 4604
intro 4605
mp 4593 4597 4606
mp 3485 4592 4607
+ 1721 689
= 169 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 2384
all 4614
all 4615
+ 1292 399
s 4617
* 4618 5
s 4619
= 3834 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 3832
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 89
imp 4616 4634
imp 4635 89
imp 4636 89
imp 269 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 2435 4645
spec 3901 5 4033
spec 4646 1 4647
mp 2812 4648 2089
subst 4586 3486 17 4608 4649
mp 4513 4553 4650
mp 3575 4489 4651
mp 1339 4483 4652
mp 2076 2089 4653
intro 4654
gen 4655
mp 4456 4457 4656
intro 4657
dne 4658
mp 347 2089 4659
intro 4660
= 1 5
refl 1
law 4663
subst 4662 1 0 2089 4664
spec 97 17 2089
subst 543 0 1 4665 4666
mp 347 2089 4667
intro 4668
mp 192 4661 4669
intro 4670
dne 4671
mp 347 4454 4672
intro 4673
= 2357 5
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4679 2279
spec 235 689 2089
spec 4680 51 4681
mp 3448 4682 2089
mp 1799 4674 4683
mp 1527 2089 4684
intro 4685
mp 1910 2089 2089
intro 4687
intro 4688
mp 1912 2089 4689
intro 4690
dne 4691
imp 1652 253
= 243 1128
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 1634 4698
imp 4699 89
imp 4700 89
imp 1872 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 1661 4706
imp 1799 4707
imp 4708 89
imp 4693 4709
imp 4710 89
imp 4711 89
imp 1852 4712
imp 4713 89
imp 2361 191
imp 3470 4357
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 1661 4720
imp 2367 4721
imp 4722 89
imp 1653 4723
imp 4724 89
imp 4725 89
imp 4715 4726
imp 4727 89
imp 4728 191
spec 1685 689 2089
spec 4729 5 4730
imp 191 1288
= 169 1293
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 204 4737
imp 4738 89
imp 4739 89
imp 2398 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 379 4745
imp 2367 4746
imp 4747 89
imp 4732 4748
imp 4749 89
imp 4750 89
imp 2362 4751
imp 4752 89
subst 4753 270 0 2089 2089
mp 4714 4731 4754
subst 1487 5 0 4755 2741
spec 97 399 2089
subst 2235 0 5 4756 4757
mp 1909 4692 4758
subst 4662 1 0 4759 4664
imp 1652 1288
imp 1830 4701
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 1661 4766
imp 1799 4767
imp 4768 89
imp 4761 4769
imp 4770 89
imp 4771 89
imp 1795 4772
imp 4773 89
spec 4729 17 4730
imp 191 1290
imp 3831 4740
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 379 4781
imp 2367 4782
imp 4783 89
imp 4776 4784
imp 4785 89
imp 4786 89
imp 4176 4787
imp 4788 89
= 1778 0
imp 4790 89
imp 1776 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 1269 4796
imp 4797 89
imp 1772 4798
imp 4799 89
= 3571 0
imp 4801 89
imp 1936 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 1932 4807
imp 4808 89
imp 2763 4809
imp 4810 89
imp 4811 191
spec 1715 127 2089
spec 4812 112 4813
= 4043 5
imp 4815 89
imp 1936 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 1932 4821
imp 4822 89
imp 2978 4823
imp 4824 89
subst 4825 270 0 2089 2089
mp 4800 4814 4826
subst 4789 112 0 4827 2089
mp 4774 4775 4828
subst 2094 0 1 4760 4829
mp 1527 2089 4830
intro 4831
mp 3449 4686 4832
intro 4833
dne 4834
mp 1527 2089 4835
intro 4836
imp 2270 191
imp 3470 2449
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 2275 4843
imp 2367 4844
imp 4845 89
imp 4838 4846
imp 4847 89
imp 4848 89
imp 4715 4849
imp 4850 89
imp 4851 191
imp 2361 4852
= 315 1960
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 347 4858
imp 4859 89
imp 4860 89
imp 3746 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 247 4866
imp 2500 4867
imp 4868 89
imp 254 4869
imp 4870 89
imp 4871 89
imp 4371 4872
imp 4873 89
imp 4874 191
imp 2495 4875
all 4876
spec 1640 689 2089
spec 4877 270 4878
spec 4853 5 4879
mp 1794 4880 2089
mp 1898 4881 2089
subst 1487 5 0 4882 2741
subst 2235 0 5 4883 4757
mp 1909 4692 4884
subst 4662 1 0 4885 4664
imp 1771 191
imp 3470 4184
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 1269 4892
imp 2367 4893
imp 4894 89
imp 4887 4895
imp 4896 89
imp 4897 89
imp 4715 4898
imp 4899 89
imp 4900 191
imp 2361 4901
spec 4877 112 4878
spec 4902 17 4903
mp 1794 4904 2089
mp 1851 4905 2089
subst 2094 0 1 4886 4906
mp 1527 2089 4907
intro 4908
mp 3448 4837 4909
intro 4910
dne 4911
intro 4912
intro 4913
intro 4914
intro 4915
intro 4916
gen 4917
gen 4918
gen 4919
gen 4920
gen 4921
gen 4922
gen 4923
gen 4924
mp 1926 3447 4925
intro 4926
imp 253 1652
* 17 0
+ 4929 1
= 4930 0
imp 4931 89
imp 594 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 247 4937
imp 4938 89
imp 4928 4939
imp 4940 89
= 1544 0
imp 4942 89
imp 1543 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 664 4948
imp 4949 89
imp 1539 4950
imp 4951 89
= 1605 0
imp 4953 89
imp 1543 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 664 4959
imp 4960 89
imp 1687 4961
imp 4962 89
imp 4963 104
imp 4952 4964
= 147 0
imp 4966 89
imp 1519 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 539 4972
imp 4973 89
imp 2120 4974
imp 4975 89
imp 1290 191
= 1521 0
imp 4978 89
imp 1519 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 539 4984
imp 4985 89
imp 4977 4986
imp 4987 89
imp 4988 104
imp 4976 4989
all 4990
all 4965
all 4992
spec 1701 0 2089
spec 4993 5 4994
spec 4991 1 4995
spec 4965 0 4996
mp 1713 4997 2089
intro 4423
mp 4928 2089 4999
* 5 0
+ 5001 0
= 5002 0
imp 5003 89
imp 247 5004
imp 5005 89
spec 4935 0 2089
mp 247 2089 2089
+ 4929 0
= 5009 1
+ 0 0
add0 0
law 5012
+ 1 0
= 5009 5014
mul0 5
law 5016
refl 5002
law 5018
subst 5015 5001 0 5017 5019
subst 5010 5011 0 5013 5020
mp 5003 5008 5021
intro 5022
mp 5006 5007 5023
intro 5024
intro 5025
mp 4938 5000 5026
intro 5027
mp 4941 4998 5028
intro 5029
gen 5030
gen 5031
mp 1716 4927 5032
intro 5033
mp 1552 2089 2089
intro 5035
intro 5036
mp 1554 2089 5037
intro 5038
dne 5039
= 0 17
imp 5041 89
= 2 112
imp 5043 89
all 5044
imp 5045 89
spec 4344 17 4345
mp 5046 5047 4666
subst 191 0 17 2089 4423
mp 1288 2089 5049
intro 5050
mp 5042 5048 5051
mp 664 5040 5052
= 147 399
imp 5054 89
imp 1519 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 539 5060
imp 5061 89
imp 2120 5062
mp 5061 2089 2089
intro 5064
intro 5065
mp 5063 2089 5066
intro 5067
dne 5068
= 0 112
imp 5070 89
= 2 127
imp 5072 89
all 5073
imp 5074 89
spec 4344 112 4345
spec 97 112 2089
mp 5075 5076 5077
subst 191 0 112 2089 4423
mp 1290 2089 5079
intro 5080
mp 5071 5078 5081
mp 539 5069 5082
= 112 17
imp 5084 187
+ 1510 5
= 5086 399
imp 5087 89
imp 682 5088
imp 5089 89
= 315 270
imp 5091 89
all 5092
imp 5093 89
+ 1777 17
= 5095 270
imp 5096 89
imp 5094 5097
imp 5098 89
+ 1166 1
= 5100 270
imp 5101 89
imp 1776 5102
imp 5103 89
= 127 112
imp 5105 1528
imp 5106 89
imp 5104 5107
imp 5099 5108
= 728 689
imp 5110 89
all 5111
imp 5112 89
+ 4042 112
= 5114 689
imp 5115 89
imp 5113 5116
imp 5117 89
= 3571 689
imp 5119 89
imp 1936 5120
imp 5121 89
= 399 5
imp 2094 89
imp 5123 5124
imp 5125 89
imp 5122 5126
imp 5118 5127
all 5128
= 315 290
imp 5130 89
all 5131
imp 5132 89
+ 4056 17
= 5134 290
imp 5135 89
imp 5133 5136
imp 5137 89
= 4070 290
imp 5139 89
imp 2138 5140
imp 5141 89
= 270 5
imp 5143 1528
imp 5144 89
imp 5142 5145
imp 5138 5146
all 5147
all 5148
= 315 868
imp 5150 89
all 5151
imp 5152 89
+ 3584 17
= 5154 868
imp 5155 89
imp 5153 5156
imp 5157 89
= 4096 868
imp 5159 89
imp 2279 5160
imp 5161 89
imp 5162 1530
imp 5158 5163
all 5164
all 5165
all 5166
= 1511 1292
imp 5168 89
imp 1509 5169
imp 5170 89
= 1521 1292
imp 5172 89
imp 1519 5173
imp 5174 89
imp 5175 1530
imp 5171 5176
all 5177
all 5178
all 5179
all 5180
spec 1537 399 2089
spec 5181 127 5182
spec 5167 112 5183
spec 5149 5 5184
spec 5129 17 5185
spec 5109 1 5186
mp 5090 5187 2089
mp 5057 5188 2089
mp 5084 2089 2089
intro 5190
intro 5191
mp 5085 5189 5192
intro 5193
dne 5194
intro 5195
mp 5054 2089 2089
intro 5197
intro 5198
mp 5056 2089 5199
intro 5200
dne 5201
mp 5054 5196 5202
intro 5203
mp 1519 2089 2089
intro 5205
intro 5206
mp 5056 2089 5207
intro 5208
dne 5209
mp 1519 5204 5210
intro 5211
mp 5057 5212 2089
mp 5084 2089 5213
intro 5214
gen 5215
mp 5059 5083 5216
intro 5217
dne 5218
intro 5219
mp 1545 2089 2089
intro 5221
intro 5222
mp 1547 2089 5223
intro 5224
dne 5225
mp 1545 5220 5226
intro 5227
mp 1543 2089 2089
intro 5229
intro 5230
mp 1547 2089 5231
intro 5232
dne 5233
mp 1543 5228 5234
intro 5235
mp 1548 5236 2089
mp 37 2089 5237
intro 5238
gen 5239
mp 1550 5053 5240
intro 5241
dne 5242
mp 104 2089 5243
intro 5244
mp 1687 2089 2089
intro 5246
intro 5247
mp 1695 2089 5248
intro 5249
dne 5250
mp 1288 5251 2089
subst 4662 1 0 5252 4664
mp 1539 2089 2089
intro 5254
intro 5255
mp 1554 2089 5256
intro 5257
dne 5258
mp 1288 5259 2089
subst 1527 0 1 5253 5260
mp 104 2089 5261
intro 5262
mp 3454 5245 5263
intro 5264
dne 5265
intro 5266
intro 5267
gen 5268
gen 5269
gen 5270
gen 5271
mp 1702 5034 5272
intro 5273
mp 1680 2089 2089
intro 5275
intro 5276
mp 1682 2089 5277
intro 5278
dne 5279
mp 1653 2089 2089
intro 5281
intro 5282
mp 1679 5280 5283
intro 5284
dne 5285
mp 1652 5286 4423
intro 5287
gen 5288
gen 5289
mp 1686 5274 5290
intro 5291
imp 1287 89
imp 1953 1290
imp 2201 1975
all 5295
all 5296
imp 5297 2220
imp 5298 89
imp 5299 89
imp 269 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 2039
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 1269 5313
imp 1958 5314
imp 5315 89
imp 1772 5316
imp 5317 89
imp 5318 89
imp 5294 5319
imp 5320 89
imp 1055 1308
all 5322
all 5323
imp 5324 1074
imp 5325 89
imp 5326 89
imp 269 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 1339
imp 1424 5336
imp 5321 5337
imp 1269 5338
imp 1958 5339
imp 2156 1771
imp 1740 2994
imp 5342 89
imp 5343 89
imp 269 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 2243
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 1932 5357
imp 2161 5358
imp 5359 89
imp 2978 5360
imp 5361 89
imp 5362 89
imp 5341 5363
imp 5364 89
imp 274 1975
all 5366
all 5367
imp 5368 332
imp 5369 89
imp 5370 89
imp 269 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 2030
imp 3750 5380
imp 5365 5381
imp 1932 5382
imp 2161 5383
all 5384
imp 1830 1885
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 1858 5390
imp 1799 5391
imp 5392 89
imp 2363 5393
imp 5394 89
imp 5395 89
imp 1795 5396
imp 5397 89
imp 2777 2235
imp 219 5399
imp 5398 5400
imp 1858 5401
imp 1799 5402
all 5403
all 5404
= 1340 1293
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 1339 5410
imp 5411 89
imp 5412 89
imp 2398 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 539 5418
imp 2367 5419
imp 5420 89
imp 1291 5421
imp 5422 89
imp 5423 89
imp 2362 5424
imp 5425 89
imp 2812 543
imp 219 5427
imp 5426 5428
imp 539 5429
imp 2367 5430
all 5431
all 5432
all 5433
spec 1629 127 2089
spec 5434 112 5435
spec 5405 17 5436
spec 5385 5 5437
spec 5340 1 5438
= 1899 5
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5444 1776
spec 235 127 2089
spec 5445 51 5446
mp 5293 5447 2089
mp 1282 5439 5448
mp 539 5449 2089
mp 1361 5450 2089
mp 219 5451 2089
mp 1157 5452 2089
mp 543 2089 5453
intro 5454
imp 398 1143
all 5456
all 5457
imp 5458 1012
imp 5459 89
imp 5460 89
imp 269 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 398 1308
all 5470
all 5471
imp 5472 1012
imp 5473 89
imp 5474 89
imp 269 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 1024
spec 1026 127 2089
spec 5484 1 5485
imp 682 1308
all 5487
all 5488
= 728 4561
imp 5490 89
all 5491
imp 5492 89
+ 4566 127
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 5489 5502
imp 5503 89
imp 5504 89
imp 269 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
= 25 0
imp 5514 89
all 5515
imp 5516 89
spec 1635 5 2089
imp 1953 191
imp 5379 2039
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 1269 5524
imp 1958 5525
imp 5526 89
imp 4887 5527
imp 5528 89
imp 5529 89
imp 5519 5530
imp 5531 89
imp 5532 191
imp 1953 5533
= 315 291
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 347 5539
imp 5540 89
imp 5541 89
imp 2777 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 247 5547
imp 2161 5548
imp 5549 89
imp 254 5550
imp 5551 89
imp 5552 89
imp 2762 5553
imp 5554 89
imp 5555 191
imp 2156 5556
all 5557
spec 1640 127 2089
spec 5558 112 5559
spec 5534 17 5560
mp 1287 5561 2089
mp 1361 5562 2089
subst 121 17 0 5563 2089
mp 5517 5518 5564
subst 5513 5 0 5565 2089
mp 5469 5486 5566
subst 4662 1 51 5567 4664
subst 1339 51 1 5568 2089
mp 543 2089 5569
intro 5570
mp 5293 5455 5571
intro 5572
dne 5573
intro 5574
intro 5575
intro 5576
intro 5577
gen 5578
gen 5579
gen 5580
gen 5581
gen 5582
mp 1646 5292 5583
intro 5584
mp 252 2089 2089
intro 5586
intro 5587
mp 368 2089 5588
intro 5589
dne 5590
mp 251 5591 2089
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
mp 1641 5585 5597
intro 5598
spec 214 1 2089
spec 213 0 5600
mp 1634 5601 2089
mp 97 5602 4447
intro 5603
gen 5604
mp 1636 5599 5605
intro 5606
imp 5532 5524
imp 1269 5608
imp 1958 5609
imp 5555 5547
imp 247 5611
imp 2161 5612
all 5613
spec 374 127 2089
spec 5614 112 5615
spec 5610 17 5616
mp 1282 5617 2089
mp 539 5618 2089
mp 1361 5619 2089
imp 108 800
imp 2081 5621
all 5622
spec 125 5 2089
spec 5623 1 5624
spec 123 127 5625
imp 5324 1110
imp 5627 89
imp 5628 89
imp 269 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
= 128 399
imp 5638 89
all 5639
imp 5640 89
= 1340 1213
imp 5642 89
all 5643
imp 5644 89
+ 1218 399
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5653 89
imp 1978 5654
imp 5655 89
imp 5656 89
imp 269 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5308 121
imp 5665 5666
imp 5641 5667
imp 1858 5668
= 1283 270
imp 5670 89
all 5671
imp 5672 89
= 728 2206
imp 5674 89
all 5675
imp 5676 89
+ 2211 127
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
imp 2204 5686
imp 5687 89
imp 5688 89
imp 269 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5352 108
imp 5697 5698
imp 5673 5699
imp 2275 5700
all 5701
= 728 1745
imp 5703 89
all 5704
imp 5705 89
+ 1750 127
= 17 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5706 5712
imp 5713 89
imp 5714 89
imp 2981 5715
imp 5716 89
imp 5717 89
imp 269 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 1872 108
imp 5726 5727
imp 3552 5728
imp 2339 5729
all 5730
all 5731
imp 2387 1227
imp 5733 89
imp 5734 89
imp 269 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 2435 108
imp 5743 5744
imp 132 5745
imp 2473 5746
all 5747
all 5748
all 5749
spec 1277 399 2089
spec 5750 17 5751
spec 5732 112 5752
spec 5702 5 5753
spec 5669 1 5754
spec 4150 399 4155
mp 4144 5756 4157
mp 1958 5757 2089
mp 1932 5755 5758
mp 1424 5759 2089
mp 5637 5760 2089
mp 1335 5761 2089
mp 108 5626 5762
mp 1339 5763 2089
intro 5764
mp 1344 2089 2089
intro 5766
intro 5767
mp 1346 2089 5768
intro 5769
dne 5770
mp 1344 5765 5771
intro 5772
mp 1339 2089 2089
intro 5774
intro 5775
mp 1346 2089 5776
intro 5777
dne 5778
mp 1339 5773 5779
intro 5780
mp 1347 2089 2089
intro 5782
intro 5783
mp 1349 2089 5784
intro 5785
dne 5786
mp 1347 5781 5787
intro 5788
mp 1335 2089 2089
intro 5790
intro 5791
mp 1349 2089 5792
intro 5793
dne 5794
mp 1335 5789 5795
intro 5796
mp 1350 5797 2089
mp 3750 2089 5798
intro 5799
gen 5800
mp 1352 5620 5801
intro 5802
dne 5803
intro 5804
intro 5805
intro 5806
intro 5807
intro 5808
gen 5809
gen 5810
gen 5811
gen 5812
gen 5813
mp 1630 5607 5814
intro 5815
all 1546
imp 5817 89
= 1605 528
imp 5819 89
all 5820
imp 5821 89
= 147 1510
imp 5823 89
all 5824
imp 5825 89
+ 1510 1
= 5827 5
imp 5828 89
all 5829
imp 5830 89
= 147 5
imp 5832 89
all 5833
imp 5834 89
imp 5831 5835
imp 5826 5836
= 5100 17
imp 5838 89
all 5839
imp 5840 89
= 5100 5
imp 5842 89
all 5843
imp 5844 89
imp 108 5845
imp 5841 5846
all 5847
spec 125 70 2089
spec 5848 69 5849
spec 5837 112 5850
= 147 1520
imp 5852 89
all 5853
imp 5854 89
imp 108 5855
imp 4175 5856
* 399 17
+ 5858 1
* 399 5
= 5859 5860
imp 5861 89
all 5862
imp 5863 89
imp 108 5864
imp 4237 5865
all 5866
* 270 17
+ 5868 1
= 5869 148
imp 5870 89
all 5871
imp 5872 89
imp 108 5873
imp 3552 5874
all 5875
all 5876
spec 157 17 2089
spec 5877 17 5878
spec 5867 1 5879
spec 5857 5 5880
mp 4517 5881 4552
mp 204 5882 2089
mp 5822 5851 5883
imp 1525 89
all 5885
imp 5886 89
imp 539 5887
imp 5888 89
imp 4977 5889
imp 5890 89
all 1523
imp 5892 89
imp 5891 5893
= 1454 270
imp 5895 89
imp 594 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 247 5901
imp 5902 89
imp 254 5903
imp 5904 89
all 5896
imp 5906 89
imp 5905 5907
all 5908
spec 1577 112 2089
spec 5909 17 5910
spec 5894 5 5911
mp 1555 5912 2089
mp 5818 5884 5913
intro 5914
mp 1610 2089 5915
= 728 127
imp 5917 89
all 5918
imp 5919 89
spec 181 112 2089
= 728 148
imp 5922 89
all 5923
imp 5924 89
= 1340 146
imp 5926 89
all 5927
imp 5928 89
= 1340 5
imp 5930 89
all 5931
imp 5932 89
imp 5835 5933
imp 5929 5934
= 2031 17
imp 5936 89
all 5937
imp 5938 89
= 2031 5
imp 5940 89
all 5941
imp 5942 89
imp 108 5943
imp 5939 5944
all 5945
spec 125 314 2089
spec 5946 70 5947
spec 5935 112 5948
* 112 168
+ 5950 1
= 5951 148
imp 5952 89
all 5953
imp 5954 89
= 728 5950
imp 5956 89
all 5957
imp 5958 89
* 127 314
= 1340 5960
imp 5961 89
all 5962
imp 5963 89
+ 5960 1
= 5965 5
imp 5966 89
all 5967
imp 5968 89
imp 5969 5933
imp 5964 5970
spec 5946 1595 5947
spec 5971 70 5972
* 127 6
= 1340 5974
imp 5975 89
all 5976
imp 5977 89
imp 5891 5978
imp 539 5979
= 2031 1595
imp 5981 89
all 5982
imp 5983 89
imp 5905 5984
imp 247 5985
all 5986
spec 1603 112 2089
spec 5987 17 5988
spec 5980 5 5989
mp 664 5990 2089
mp 1555 5991 2089
mp 5959 5973 5992
= 315 5
imp 5994 89
all 5995
imp 5996 89
= 5965 1520
imp 5998 89
all 5999
imp 6000 89
imp 5997 6001
imp 4175 6002
spec 5867 6 5879
spec 6003 1 6004
mp 4517 6005 4552
imp 204 89
spec 235 1 2089
spec 234 5 6008
mp 6007 6009 2089
mp 186 6006 6010
mp 5955 5993 6011
mp 5925 5949 6012
mp 1609 6013 2089
mp 5920 5921 6014
intro 6015
dne 6016
intro 6017
mp 1611 5916 6018
intro 6019
intro 6020
intro 6021
gen 6022
gen 6023
gen 6024
gen 6025
mp 1620 5816 6026
intro 6027
mp 1569 2089 2089
intro 6029
intro 6030
mp 1571 2089 6031
intro 6032
dne 6033
mp 247 6034 2089
+ 5 528
s 6036
+ 6037 1
= 6038 5950
imp 6039 89
all 6040
imp 6041 89
= 728 6037
imp 6043 89
all 6044
imp 6045 89
+ 17 1510
s 6047
= 1340 6048
imp 6049 89
all 6050
imp 6051 89
+ 6048 1
= 6053 5
imp 6054 89
all 6055
imp 6056 89
imp 6057 5933
imp 6052 6058
+ 1 69
s 6060
spec 5946 6061 5947
spec 6059 1595 6062
= 314 6061
= 316 1
imp 6065 5933
spec 110 314 2089
spec 6066 6061 6067
= 316 193
= 616 1
* 5 17
+ 1 6071
= 1 6036
= 6036 8
= 445 1086
spec 66 17 2089
spec 6075 5 6076
refl 6060
law 6078
subst 6074 69 6071 6077 6079
subst 6073 6060 6072 6080 6079
+ 6071 1
* 17 112
+ 6083 1
+ 1 6083
= 6084 6085
spec 15 6071 2089
spec 6086 1 6087
= 616 13
refl 1454
law 6090
subst 6089 69 6071 6077 6091
subst 6070 6082 6072 6088 6092
subst 6070 6072 6060 6081 6093
= 1 616
subst 6095 1454 112 2089 6091
subst 3019 1454 6060 6094 6096
refl 314
law 6098
subst 6069 112 6060 6097 6099
mp 6064 6068 6100
mp 6046 6063 6101
+ 112 528
+ 6103 1
= 6104 5950
imp 6105 89
all 6106
imp 6107 89
= 6038 6103
imp 6109 89
all 6110
imp 6111 89
+ 127 1510
= 6053 6113
imp 6114 89
all 6115
imp 6116 89
+ 6113 1
= 6118 5
imp 6119 89
all 6120
imp 6121 89
imp 6122 6057
imp 6117 6123
+ 112 1777
s 6125
+ 6126 1
= 6127 17
imp 6128 89
all 6129
imp 6130 89
= 6127 5
imp 6132 89
all 6133
imp 6134 89
imp 108 6135
imp 6131 6136
all 6137
+ 17 69
spec 125 6061 2089
spec 6138 6139 6140
spec 6124 1595 6141
= 1544 528
imp 6143 89
all 6144
imp 6145 89
= 169 127
imp 6147 89
all 6148
imp 6149 89
+ 127 5
= 6053 6151
imp 6152 89
all 6153
imp 6154 89
imp 5831 6155
imp 6150 6156
+ 112 17
s 6158
+ 6159 1
= 6160 646
imp 6161 89
all 6162
imp 6163 89
imp 108 6164
imp 1509 6165
all 6166
spec 1593 1 2089
spec 1592 17 6168
spec 6167 69 6169
spec 6157 69 6170
mp 594 6171 2089
spec 92 69 2089
mp 6146 6172 6173
mp 6112 6142 6174
= 6139 1595
= 6103 1
imp 6177 6122
spec 110 6139 2089
spec 6178 1595 6179
+ 6071 17
= 1 5950
= 5950 1
* 17 2095
+ 51 17
* 112 6185
= 6186 1
+ 17 6071
+ 1 112
= 113 6189
spec 15 17 2089
spec 6190 6071 6191
* 17 51
+ 6193 69
* 112 51
+ 6195 528
= 6196 1
= 6103 113
refl 6139
law 6199
subst 6198 69 6071 6077 6200
+ 1 528
= 6196 6202
spec 53 17 2089
refl 6194
law 6205
subst 6203 6193 17 6204 6206
subst 6197 6139 6188 6201 6207
* 112 243
+ 6195 445
= 6209 6210
* 127 8
* 127 1
+ 1520 6213
= 6212 6214
all 6215
spec 74 17 2089
spec 6216 51 6217
spec 6211 5 6218
subst 6187 6194 6188 6208 6219
subst 6187 6188 6181 6192 6220
= 5950 445
= 168 1
= 2097 1
+ 5 0
s 6225
+ 17 0
s 6227
= 6228 193
add0 5
law 6230
refl 6226
law 6232
subst 6229 6225 5 6231 6233
addS 5 0
law 6235
subst 6224 6226 6 6234 6236
subst 2098 2092 6 6237 2103
subst 6223 2092 2095 2101 6238
refl 1595
law 6240
subst 6222 6 2095 6239 6241
subst 6183 6184 6181 6221 6242
subst 6182 1595 6181 6243 6241
subst 6177 6188 6181 6192 6201
subst 6177 6181 1595 6244 6245
mp 6176 6180 6246
mp 6108 6175 6247
mp 6042 6102 6248
intro 6249
mp 1455 2089 2089
intro 6251
intro 6252
mp 1457 2089 6253
intro 6254
dne 6255
mp 1455 6250 6256
intro 6257
mp 594 2089 2089
intro 6259
intro 6260
mp 1457 2089 6261
intro 6262
dne 6263
mp 594 6258 6264
intro 6265
mp 1458 6266 2089
mp 5959 2089 6267
intro 6268
gen 6269
mp 1460 6035 6270
intro 6271
dne 6272
intro 6273
intro 6274
gen 6275
gen 6276
gen 6277
mp 1604 6028 6278
intro 6279
+ 316 17
+ 6281 1
= 6282 135
imp 6283 89
all 6284
imp 6285 89
= 1584 6281
imp 6287 89
all 6288
imp 6289 89
+ 399 112
s 6291
+ 6292 1
+ 729 112
= 6293 6294
imp 6295 89
all 6296
imp 6297 89
+ 6294 1
= 6299 5
imp 6300 89
all 6301
imp 6302 89
= 6293 5
imp 6304 89
all 6305
imp 6306 89
imp 6303 6307
imp 6298 6308
+ 1170 1
= 6310 17
imp 6311 89
all 6312
imp 6313 89
= 6310 5
imp 6315 89
all 6316
imp 6317 89
imp 108 6318
imp 6314 6319
all 6320
+ 314 5
s 135
spec 125 6323 2089
spec 6321 6322 6324
spec 6309 25 6325
= 6323 6322
= 1583 1
imp 6328 6307
spec 110 6323 2089
spec 6329 6322 6330
= 1 6281
s 128
= 728 6333
spec 11 112 2089
spec 6334 5 6335
refl 6322
law 6337
subst 6332 6322 6323 6336 6338
mp 6327 6331 6339
mp 6290 6326 6340
= 1340 127
imp 6342 89
all 6343
imp 6344 89
= 6299 6151
imp 6346 89
all 6347
imp 6348 89
imp 121 6349
imp 6345 6350
= 2031 399
imp 6352 89
all 6353
imp 6354 89
+ 933 17
+ 6356 1
= 6357 646
imp 6358 89
all 6359
imp 6360 89
imp 108 6361
imp 6355 6362
all 6363
= 1742 112
imp 6365 89
all 6366
imp 6367 89
+ 1741 17
+ 6369 1
= 6370 135
imp 6371 89
all 6372
imp 6373 89
imp 108 6374
imp 6368 6375
all 6376
all 6377
spec 144 314 2089
spec 6378 17 6379
spec 6364 5 6380
spec 6351 1 6381
mp 1582 6382 2089
mp 108 6383 2089
mp 6286 6341 6384
intro 6385
intro 6386
gen 6387
gen 6388
gen 6389
gen 6390
mp 1594 6280 6391
intro 6392
imp 1481 89
all 6394
= 1 127
imp 253 6396
= 1489 399
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 233 6402
imp 6403 89
imp 247 6404
imp 6405 89
imp 6397 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
spec 1504 17 2089
spec 6411 5 6412
spec 1546 1 2089
= 5827 399
imp 6415 89
imp 1519 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 539 6421
imp 6422 89
imp 1291 6423
imp 6424 89
imp 1290 6396
+ 6213 5
= 6427 399
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 1543 6432
imp 6433 89
imp 539 6434
imp 6435 89
imp 6426 6436
imp 6437 89
imp 6438 1545
imp 6425 6439
= 5859 270
imp 6441 89
imp 1776 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 1269 6447
imp 6448 89
imp 2012 6449
imp 6450 89
= 1 399
imp 1771 6452
+ 3706 5
= 6454 270
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 1519 6459
imp 6460 89
imp 1269 6461
imp 6462 89
imp 6453 6463
imp 6464 89
imp 6465 1522
imp 6451 6466
all 6467
= 1544 689
imp 6469 89
imp 1543 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 664 6475
imp 6476 89
imp 1539 6477
imp 6478 89
= 1 270
imp 1288 6480
= 1470 689
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 594 6486
imp 6487 89
imp 664 6488
imp 6489 89
imp 6481 6490
imp 6491 89
imp 6492 5895
imp 6479 6493
all 6494
all 6495
spec 1567 112 2089
spec 6496 17 6497
spec 6468 5 6498
spec 6440 1 6499
mp 1555 6500 2089
mp 1481 6501 2089
mp 1455 6414 6502
intro 6503
mp 5818 2089 6504
intro 6505
gen 6506
mp 6395 6413 6507
intro 6508
dne 6509
intro 6510
gen 6511
gen 6512
gen 6513
mp 1578 6393 6514
intro 6515
imp 6438 1548
imp 6425 6517
imp 539 6518
imp 6465 1525
imp 6451 6520
imp 1269 6521
all 6522
imp 6492 5898
imp 6479 6524
imp 664 6525
all 6526
all 6527
spec 1561 112 2089
spec 6528 17 6529
spec 6523 5 6530
spec 6519 1 6531
mp 664 6532 5052
mp 1555 6533 2089
mp 1481 6534 2089
mp 1457 6535 6253
intro 6536
dne 6537
mp 1455 2089 6538
intro 6539
mp 1469 2089 2089
intro 6541
intro 6542
mp 1480 2089 6543
intro 6544
dne 6545
mp 1288 6546 2089
spec 3 1 2089
= 528 1
* 0 5
spec 49 5 2089
* 1 17
= 528 6552
refl 69
law 6554
subst 6553 17 0 2089 6555
subst 6549 6550 0 6551 6556
subst 6089 69 0 6557 6091
subst 6070 2 1 6548 6558
subst 6070 1 112 6547 6559
mp 1455 2089 6560
intro 6561
mp 3454 6540 6562
intro 6563
dne 6564
intro 6565
intro 6566
gen 6567
gen 6568
gen 6569
gen 6570
mp 1568 6516 6571
intro 6572
mp 664 5040 2089
= 616 127
imp 6575 89
imp 6150 6576
imp 6577 89
+ 6213 17
= 6579 399
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6150 6584
imp 6585 89
imp 1509 6581
imp 6587 89
= 1778 270
imp 6589 89
imp 1776 6590
imp 6591 89
= 5 17
imp 6593 89
imp 2094 6594
+ 5860 1
= 6596 270
imp 6597 89
imp 1776 6598
imp 6599 89
= 127 5
imp 6601 1528
imp 6602 89
imp 6600 6603
imp 5099 6604
spec 5129 1 5185
spec 6605 17 6606
mp 5090 6607 2089
mp 6588 6608 2089
mp 6593 2089 2089
intro 6610
intro 6611
mp 6595 6609 6612
intro 6613
dne 6614
subst 6592 5 17 6615 2089
intro 6616
mp 1509 2089 2089
mp 6580 6618 2089
intro 6619
mp 6588 6617 6620
mp 1515 2089 6621
intro 6622
gen 6623
mp 6582 2089 6624
intro 6625
dne 6626
intro 6627
mp 6583 2089 2089
intro 6629
intro 6630
mp 6585 2089 6631
intro 6632
dne 6633
mp 6583 6628 6634
intro 6635
mp 6150 2089 2089
intro 6637
intro 6638
mp 6585 2089 6639
intro 6640
dne 6641
mp 6150 6636 6642
intro 6643
= 5 127
imp 1290 6645
imp 539 6586
imp 6647 89
imp 6646 6648
mp 6647 2089 2089
intro 6650
intro 6651
mp 6649 2089 6652
intro 6653
dne 6654
mp 539 6655 2089
mp 6586 6644 6656
intro 6657
mp 1545 6658 5226
intro 6659
mp 1543 6660 5234
intro 6661
mp 1548 6662 2089
mp 6578 2089 6663
intro 6664
gen 6665
mp 1550 6574 6666
intro 6667
dne 6668
intro 6669
intro 6670
intro 6671
gen 6672
gen 6673
gen 6674
gen 6675
mp 1562 6573 6676
intro 6677
= 399 193
imp 6679 89
all 6680
spec 517 127 2089
= 243 314
imp 6683 89
all 6684
imp 6685 89
= 243 316
imp 6687 89
all 6688
imp 6689 89
imp 1369 379
imp 6690 6691
spec 4153 168 4154
spec 6692 127 6693
imp 97 435
spec 175 0 2089
spec 6695 17 6696
mp 5046 6697 4666
mp 6686 6694 6698
intro 6618
intro 6700
mp 1514 2089 6701
intro 6702
dne 6703
mp 1509 6699 6704
mp 1269 6682 6705
= 127 17
imp 1526 89
imp 6707 6708
imp 6709 89
= 728 6
imp 6711 89
all 6712
imp 6713 89
* 193 127
+ 6715 112
= 6716 270
imp 6717 89
imp 6714 6718
imp 6719 89
* 193 17
+ 6721 5
= 6722 270
imp 6723 89
imp 173 6724
imp 6725 89
= 1283 112
imp 6727 89
all 6728
imp 6729 89
= 399 1
imp 2030 6731
imp 5443 6732
spec 214 127 2089
spec 6733 17 6734
= 315 168
imp 6736 89
all 6737
imp 6738 89
* 6 112
+ 6740 17
= 6741 689
+ 58 127
= 6743 689
imp 6744 543
imp 6742 6745
imp 6739 6746
= 728 314
imp 6748 89
all 6749
imp 6750 89
* 168 5
+ 6752 112
= 6753 290
* 168 1
+ 6755 399
= 6756 290
imp 6757 204
imp 6754 6758
imp 6751 6759
all 6760
= 1340 316
imp 6762 89
all 6763
imp 6764 89
+ 4560 127
= 6766 868
= 752 868
imp 6768 204
imp 6767 6769
imp 6765 6770
all 6771
all 6772
= 734 1292
= 737 1292
imp 6775 204
imp 6774 6776
imp 733 6777
all 6778
all 6779
all 6780
= 734 1959
= 737 1959
imp 6783 204
imp 6782 6784
imp 733 6785
all 6786
all 6787
all 6788
all 6789
spec 746 270 2089
spec 6790 1 6791
spec 6781 5 6792
spec 6773 112 6793
spec 6761 17 6794
spec 6747 127 6795
mp 173 6796 2089
mp 6723 6797 2089
mp 6717 6798 2089
mp 6730 6735 6799
= 1340 168
imp 6801 89
all 6802
imp 6803 89
* 6 399
+ 6805 127
= 6806 689
+ 58 17
= 6808 689
imp 6809 2030
imp 6807 6810
imp 6804 6811
= 2031 314
imp 6813 89
all 6814
imp 6815 89
+ 6752 399
= 6817 290
+ 6755 112
= 6819 290
imp 6820 204
imp 6818 6821
imp 6816 6822
all 6823
= 1742 316
imp 6825 89
all 6826
imp 6827 89
+ 4560 270
= 6829 868
imp 6830 6769
imp 6828 6831
all 6832
all 6833
spec 6781 112 6792
spec 6834 5 6835
spec 6824 127 6836
spec 6812 17 6837
mp 6714 6838 2089
mp 6717 6839 2089
mp 6723 6840 2089
mp 4461 6800 6841
mp 6707 2089 6842
+ 6715 5
= 6716 6844
+ 1 127
= 6846 42
imp 6847 6707
+ 1 399
= 6849 13
imp 6850 5123
all 6851
spec 46 112 2089
spec 6852 5 6853
spec 6848 6715 6854
= 6806 1
= 689 1
= 6741 6808
refl 127
law 6859
subst 6452 127 17 6842 6860
refl 6722
law 6862
subst 6858 17 127 6861 6863
= 1 6741
subst 6865 6722 270 2089 6863
subst 6857 6722 6844 6864 6866
subst 6856 270 6844 6867 2089
mp 6845 6855 6868
mp 1526 6843 6869
intro 6870
intro 6871
mp 6723 2089 2089
intro 6873
intro 6874
mp 6725 2089 6875
intro 6876
dne 6877
mp 6723 6872 6878
intro 6879
mp 173 2089 2089
intro 6881
intro 6882
mp 6725 2089 6883
intro 6884
dne 6885
mp 173 6880 6886
intro 6887
+ 1086 17
= 6889 689
imp 6890 89
imp 5997 6891
imp 6892 89
subst 6893 399 193 2089 2089
mp 6726 6888 6894
intro 6895
mp 6717 2089 2089
intro 6897
intro 6898
mp 6719 2089 6899
intro 6900
dne 6901
mp 6717 6896 6902
intro 6903
mp 6714 2089 2089
intro 6905
intro 6906
mp 6719 2089 6907
intro 6908
dne 6909
mp 6714 6904 6910
intro 6911
* 1 399
+ 6913 127
= 6914 689
imp 6915 89
imp 5933 6916
imp 6917 89
subst 6918 399 193 2089 2089
mp 6720 6912 6919
mp 6710 2089 6920
intro 6921
gen 6922
mp 6681 6706 6923
intro 6924
dne 6925
intro 6926
intro 6927
gen 6928
gen 6929
gen 6930
gen 6931
gen 6932
gen 6933
mp 1538 6678 6934
intro 6935
= 1454 127
imp 6937 89
imp 594 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 379 6946
spec 1466 5 2089
spec 6947 1 6948
spec 4344 1 4345
mp 97 6950 4447
subst 191 0 1 2089 4423
mp 191 2089 6952
intro 6953
mp 4342 6951 6954
mp 379 6949 6955
imp 6395 89
imp 6438 89
all 6958
imp 6959 89
spec 6958 1 2089
imp 1548 6438
imp 1525 6465
all 6963
imp 5898 6492
all 6965
all 6966
spec 1485 112 2089
spec 6967 17 6968
spec 6964 5 6969
spec 6962 1 6970
mp 1458 6971 2089
mp 1481 6961 6972
intro 6973
mp 6960 2089 6974
intro 6975
gen 6976
mp 1460 2089 6977
intro 6978
dne 6979
mp 6957 2089 6980
intro 6981
gen 6982
mp 1463 6956 6983
intro 6984
dne 6985
mp 1503 2089 6986
intro 6987
= 5 5
imp 191 6989
+ 59 17
= 6991 17
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 186 6996
imp 6997 89
imp 379 6998
imp 6999 89
imp 6990 7000
imp 7001 89
spec 1501 5 2089
intro 2741
mp 6990 2089 7004
imp 379 4342
spec 189 0 2089
spec 7006 1 7007
mp 379 7008 2089
mp 4341 7009 4665
intro 7010
dne 7011
intro 7012
mp 6999 7005 7013
intro 7014
mp 7002 7003 7015
intro 7016
mp 1503 2089 7017
intro 7018
mp 192 6988 7019
intro 7020
dne 7021
gen 7022
gen 7023
mp 1505 6936 7024
intro 7025
spec 7006 17 7007
= 243 168
imp 7028 89
all 7029
imp 7030 89
imp 186 379
imp 7031 7032
spec 4153 193 4154
spec 7033 17 7034
spec 6695 1 6696
mp 97 7036 4447
mp 435 7035 7037
mp 594 7038 6264
mp 664 7027 7039
mp 5041 7040 4446
intro 7041
dne 7042
intro 7043
mp 1469 2089 7044
mp 594 2089 6264
spec 1472 5 2089
mp 1455 7047 6256
intro 7048
mp 1474 7046 7049
intro 7050
intro 7051
mp 1478 7045 7052
intro 7053
intro 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 1486 7026 7059
intro 7060
spec 517 1 2089
mp 379 7062 2089
imp 1692 89
all 7064
imp 7065 89
= 1454 399
imp 7067 89
imp 594 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
subst 1487 5 193 2089 2741
= 7 168
imp 7078 89
all 7079
imp 7080 89
+ 6755 5
= 7082 127
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 89
all 7090
spec 495 1 2089
spec 494 17 7092
= 7 316
imp 7094 89
all 7095
imp 7096 89
+ 4560 1
= 7098 399
imp 7099 89
imp 7097 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
= 7 729
imp 7109 89
all 7110
imp 7111 89
+ 317 1
= 7113 270
imp 7114 89
imp 7112 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
spec 7121 1 2089
imp 751 7084
imp 7125 89
spec 7103 5 2089
mp 751 2089 2089
mp 7083 7128 2089
intro 7129
mp 7126 7127 7130
intro 7131
mp 7105 7124 7132
intro 7133
mp 7123 2089 7134
intro 7135
gen 7136
mp 7085 2089 7137
intro 7138
dne 7139
intro 7140
mp 7086 2089 2089
intro 7142
intro 7143
mp 7088 2089 7144
intro 7145
dne 7146
mp 7086 7141 7147
intro 7148
mp 7081 2089 2089
intro 7150
intro 7151
mp 7088 2089 7152
intro 7153
dne 7154
mp 7081 7149 7155
intro 7156
mp 7089 7157 2089
mp 7108 2089 7158
intro 7159
gen 7160
mp 7091 7093 7161
intro 7162
dne 7163
subst 7076 193 5 7077 7164
mp 7066 2089 7165
intro 7166
gen 7167
mp 196 7063 7168
intro 7169
dne 7170
intro 7171
gen 7172
gen 7173
mp 1467 7061 7174
intro 7175
imp 1365 89
imp 1369 89
imp 7178 543
spec 1443 17 2089
spec 7179 5 7180
= 1340 17
imp 7182 89
all 7183
imp 7184 89
imp 108 5933
imp 7185 7186
spec 5946 1 5947
spec 7187 112 7188
imp 5335 5933
imp 1582 7190
imp 5321 7191
imp 1269 7192
imp 1958 7193
imp 5379 5943
imp 7185 7195
imp 5365 7196
imp 1932 7197
imp 2161 7198
all 7199
= 1742 5
imp 7201 89
all 7202
imp 7203 89
imp 2777 7204
imp 1365 7205
imp 5398 7206
imp 1858 7207
imp 1799 7208
all 7209
all 7210
imp 2812 1369
imp 1365 7212
imp 5426 7213
imp 539 7214
imp 2367 7215
all 7216
all 7217
all 7218
spec 1378 127 2089
spec 7219 112 7220
spec 7211 17 7221
spec 7200 5 7222
spec 7194 1 7223
mp 1282 7224 2089
spec 4153 1 4154
spec 4152 112 7226
imp 5335 379
imp 5379 379
all 7229
spec 1264 127 2089
spec 4150 127 4155
mp 4144 7232 4157
mp 1282 7233 2089
mp 1269 7231 7234
spec 7230 5 7235
spec 7228 1 7236
mp 1157 7237 2089
mp 379 7227 7238
mp 543 7239 2089
mp 539 7225 7240
mp 1361 7241 2089
mp 1365 7242 2089
mp 1157 7243 2089
mp 1369 7189 7244
mp 543 7245 2089
mp 5920 5921 7246
intro 7247
mp 7177 7181 7248
intro 7249
intro 7250
intro 7251
intro 7252
gen 7253
gen 7254
gen 7255
gen 7256
gen 7257
mp 1453 7176 7258
intro 7259
mp 186 2089 6010
intro 7261
dne 7262
intro 7263
gen 7264
gen 7265
mp 1444 7260 7266
intro 7267
+ 5 112
+ 7269 1
+ 17 112
= 7270 7271
imp 7272 89
all 7273
imp 7274 89
= 19 135
imp 7276 89
all 7277
imp 7278 89
imp 7279 219
spec 166 1 2089
spec 165 5 7281
spec 7280 17 7282
= 159 7271
imp 7284 89
all 7285
imp 7286 89
= 7270 135
imp 7288 89
all 7289
imp 7290 89
+ 17 127
+ 7292 1
= 7293 133
imp 7294 89
all 7295
imp 7296 89
= 134 5
imp 7298 89
all 7299
imp 7300 89
= 7293 5
imp 7302 89
all 7303
imp 7304 89
imp 7301 7305
imp 7297 7306
+ 5 17
+ 112 399
+ 7309 1
= 7310 17
imp 7311 89
all 7312
imp 7313 89
= 7310 5
imp 7315 89
all 7316
imp 7317 89
imp 108 7318
imp 7314 7319
all 7320
spec 125 42 2089
spec 7321 25 7322
spec 7307 7308 7323
= 42 25
= 7269 1
imp 7326 7305
spec 110 42 2089
spec 7327 25 7328
= 1 135
spec 6190 1 6191
refl 25
law 7332
subst 7330 25 42 7331 7333
mp 7325 7329 7334
mp 7291 7324 7335
= 128 7271
imp 7337 89
all 7338
imp 7339 89
= 134 399
imp 7341 89
all 7342
imp 7343 89
imp 1904 89
all 7345
imp 7346 89
imp 7347 7301
imp 7344 7348
+ 6291 1
= 7350 17
imp 7351 89
all 7352
imp 7353 89
= 7350 5
imp 7355 89
all 7356
imp 7357 89
imp 108 7358
imp 7354 7359
all 7360
spec 125 25 2089
spec 7361 112 7362
spec 7349 7308 7363
mp 1434 7364 2089
= 112 7308
imp 3019 7347
spec 110 112 2089
spec 7367 7308 7368
spec 6190 5 6191
= 1 6158
mp 1426 2089 2089
intro 7372
intro 7373
mp 1429 2089 7374
intro 7375
dne 7376
= 113 135
imp 7378 89
all 7379
imp 7380 89
= 128 133
imp 7382 89
all 7383
imp 7384 89
imp 7301 800
imp 7385 7386
= 1283 17
imp 7388 89
all 7389
imp 7390 89
imp 108 7347
imp 7391 7392
all 7393
spec 125 17 2089
spec 7394 25 7395
spec 7387 112 7396
= 25 25
spec 7379 1 2089
mp 7398 7399 7333
intro 7400
mp 7381 7397 7401
mp 1434 7402 2089
mp 1424 7377 7403
refl 18
law 7405
subst 7371 18 112 7404 7406
subst 3019 18 7308 7370 7407
mp 7366 7369 7408
mp 7340 7365 7409
mp 7287 7336 7410
mp 7275 7283 7411
intro 7412
intro 7413
gen 7414
gen 7415
gen 7416
gen 7417
mp 1440 7268 7418
intro 7419
imp 1634 89
spec 234 0 6008
= 169 17
imp 7423 89
all 7424
imp 7425 89
spec 181 5 2089
= 315 127
imp 7428 89
all 7429
imp 7430 89
imp 800 5997
imp 7431 7432
= 728 17
imp 7434 89
all 7435
imp 7436 89
imp 108 1369
imp 7437 7438
all 7439
spec 125 6 2089
spec 7440 17 7441
spec 7433 5 7442
imp 1383 918
all 7444
all 7445
= 1340 1388
imp 7447 89
all 7448
imp 7449 89
+ 1393 399
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 89
imp 7446 7459
imp 7460 89
imp 7461 89
imp 269 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
= 7 51
imp 7471 89
all 7472
imp 7473 89
= 238 127
imp 7475 89
all 7476
imp 7477 89
imp 2261 253
= 728 400
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 543 7484
imp 7485 89
imp 7486 89
imp 1252 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 664 7492
imp 7478 7493
imp 7494 89
imp 1539 7495
imp 7496 89
imp 7497 89
imp 7479 7498
imp 7499 89
imp 1383 310
all 7501
all 7502
imp 7503 1402
imp 7504 89
imp 7505 89
imp 269 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 5997
imp 1383 7515
imp 7500 7516
imp 664 7517
imp 7478 7518
imp 274 1308
all 7520
all 7521
imp 7522 332
imp 7523 89
imp 7524 89
imp 269 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 5933
imp 1365 7534
imp 2119 7535
imp 1269 7536
imp 1958 7537
all 7538
all 7539
= 1340 291
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 1339 7545
imp 7546 89
imp 7547 89
imp 2175 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 539 7553
imp 2161 7554
imp 7555 89
imp 1291 7556
imp 7557 89
imp 7558 89
imp 2157 7559
imp 7560 89
imp 5379 1369
imp 1365 7562
imp 7561 7563
imp 539 7564
imp 2161 7565
all 7566
all 7567
all 7568
spec 1378 17 2089
spec 7569 5 7570
spec 7540 1 7571
spec 1375 51 7572
spec 7519 17 7573
mp 242 7574 2089
imp 800 379
imp 539 7576
spec 4153 17 4154
spec 7577 5 7578
spec 4150 17 4155
mp 4144 7580 4157
mp 242 7581 2089
mp 664 7579 7582
mp 117 7583 2089
mp 247 7575 7584
mp 369 7585 2089
spec 175 1 2089
spec 174 0 7587
mp 1634 7588 2089
mp 7474 7586 7589
spec 1413 17 2089
mp 7470 7590 7591
mp 885 7443 7592
mp 117 7593 2089
mp 7426 7427 7594
intro 7595
mp 7421 7422 7596
intro 7597
intro 7598
intro 7599
gen 7600
gen 7601
gen 7602
mp 1420 7420 7603
intro 7604
imp 1383 996
all 7606
all 7607
imp 7608 1402
imp 7609 89
imp 7610 89
imp 269 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
spec 56 1 2089
* 112 127
s 7621
+ 7622 1
= 7623 1388
imp 7624 89
all 7625
imp 7626 89
+ 1393 7621
= 17 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7627 7633
imp 7634 89
imp 7635 89
imp 7608 7636
imp 7637 89
imp 7638 89
imp 269 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 1023 7647
spec 974 1 2089
spec 973 0 7649
spec 7648 51 7650
spec 430 1 2089
mp 430 7651 7652
subst 7619 55 1 7620 7653
gen 7654
mp 1414 7605 7655
intro 7656
+ 981 1
= 7658 17
imp 7659 89
all 7660
imp 7661 89
* 17 689
= 2031 7663
imp 7664 89
all 7665
imp 7666 89
+ 7663 1
= 7668 5
imp 7669 89
all 7670
imp 7671 89
imp 7672 5943
imp 7667 7673
= 1742 17
imp 7675 89
all 7676
imp 7677 89
imp 108 7204
imp 7678 7679
all 7680
spec 125 316 2089
spec 7681 6913 7682
spec 7674 5 7683
mp 1344 7684 2089
= 169 1743
imp 7686 89
all 7687
imp 7688 89
imp 7689 1308
all 7690
all 7691
* 112 290
s 7693
+ 7694 1
s 933
* 7696 5
s 7697
= 7695 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 7693
= 17 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
imp 7711 89
imp 7692 7712
imp 7713 89
imp 7714 89
imp 269 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
= 169 2440
imp 7724 89
all 7725
imp 7726 89
imp 7727 1975
all 7728
all 7729
* 127 868
s 7731
+ 7732 1
s 1741
* 7734 5
s 7735
= 7733 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 7731
= 17 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
imp 7749 89
imp 7730 7750
imp 7751 89
imp 7752 89
imp 269 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 1989 7672
imp 7761 7762
imp 6345 7763
imp 1858 7764
= 169 2573
imp 7766 89
all 7767
imp 7768 89
imp 7769 1737
all 7770
all 7771
s 1743
* 7773 5
s 7774
= 728 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 127
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
imp 7788 89
imp 7772 7789
imp 7790 89
imp 7791 89
imp 269 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 2231 108
imp 7800 7801
imp 6355 7802
imp 2275 7803
all 7804
= 169 3029
imp 7806 89
all 7807
imp 7808 89
imp 7809 1816
all 7810
all 7811
s 2440
* 7813 5
s 7814
= 728 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 127
= 17 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
imp 7828 89
imp 7812 7829
imp 7830 89
imp 7831 89
imp 269 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 5727
imp 6368 7841
imp 2339 7842
all 7843
all 7844
spec 5750 314 5751
spec 7845 17 7846
spec 7805 6913 7847
spec 7765 5 7848
mp 1932 7849 5758
mp 1582 7850 2089
* 112 868
s 7852
+ 7853 1
= 7854 7736
imp 7855 89
all 7856
imp 7857 89
+ 7741 7852
= 17 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7858 7864
imp 7865 89
imp 7866 89
imp 7730 7867
imp 7868 89
imp 7869 89
imp 269 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 5308 7878
imp 937 1737
all 7880
all 7881
* 112 1292
s 7883
+ 7884 1
= 7885 946
imp 7886 89
all 7887
imp 7888 89
+ 951 7883
= 17 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
imp 7897 89
imp 7882 7898
imp 7899 89
imp 7900 89
imp 269 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 2777 7909
all 7910
spec 974 399 2089
spec 7911 112 7912
spec 7879 1 7913
mp 1335 7914 2089
mp 7723 7851 7915
mp 5637 7916 2089
mp 7662 7685 7917
intro 7918
mp 1344 7919 5771
intro 7920
mp 1339 7921 5779
intro 7922
mp 1347 7923 5787
intro 7924
mp 1335 7925 5795
intro 7926
mp 1350 7927 2089
mp 7185 2089 7928
intro 7929
gen 7930
mp 1352 5620 7931
intro 7932
dne 7933
intro 7934
intro 7935
intro 7936
intro 7937
intro 7938
gen 7939
gen 7940
gen 7941
gen 7942
gen 7943
mp 1379 7657 7944
intro 7945
= 445 5
imp 7947 89
all 7948
imp 7949 89
imp 192 121
imp 7950 7951
spec 393 5 2089
spec 7952 1 7953
= 1283 127
imp 7955 89
all 7956
imp 7957 89
imp 2201 1308
all 7959
all 7960
= 1340 2206
imp 7962 89
all 7963
imp 7964 89
+ 2211 399
= 17 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 7973 89
imp 7961 7974
imp 7975 89
imp 7976 89
imp 269 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 1335 7950
imp 7985 7986
imp 7958 7987
imp 1720 1975
all 7989
all 7990
imp 7991 5715
imp 7992 89
imp 7993 89
imp 269 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 5308 390
imp 8002 8003
imp 2757 8004
all 8005
imp 3905 1737
all 8007
all 8008
= 728 3910
imp 8010 89
all 8011
imp 8012 89
+ 3915 127
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 8009 8022
imp 8023 89
imp 8024 89
imp 269 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 1055 1737
all 8034
all 8035
imp 8036 1074
imp 8037 89
imp 8038 89
imp 269 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 390
imp 8033 8048
imp 3485 8049
all 8050
all 8051
imp 1819 1227
imp 8053 89
imp 8054 89
imp 269 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 1872 390
imp 8063 8064
imp 132 8065
all 8066
all 8067
all 8068
spec 1259 127 2089
spec 8069 112 8070
spec 8052 17 8071
spec 8006 5 8072
spec 7988 1 8073
mp 132 8074 2089
mp 1238 8075 2089
mp 1252 8076 2089
mp 390 7954 8077
imp 1335 379
mp 1269 7231 2089
spec 7230 17 8080
spec 8079 1 8081
mp 1252 8082 2089
mp 379 7008 8083
mp 4341 8084 4665
intro 8085
mp 192 8078 8086
intro 8087
intro 8088
intro 8089
intro 8090
gen 8091
gen 8092
gen 8093
gen 8094
gen 8095
mp 1278 7946 8096
intro 8097
imp 1051 379
all 8099
imp 1262 8100
all 8101
imp 1023 379
all 8103
ind 1262
imp 398 918
all 8106
all 8107
imp 8108 1012
imp 8109 89
imp 8110 89
imp 269 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 1024
spec 1026 5 2089
spec 8120 1 8121
mp 1023 8122 2089
subst 4662 1 51 8123 4664
spec 92 51 2089
subst 379 51 1 8124 8125
intro 8126
gen 8127
mp 8104 8105 8128
= 169 1741
imp 8130 89
all 8131
imp 8132 89
imp 8133 310
all 8134
all 8135
s 729
* 8137 5
s 8138
= 315 8139
imp 8140 89
all 8141
imp 8142 89
* 1 8139
+ 8144 112
= 17 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
imp 8152 89
imp 8136 8153
imp 8154 89
imp 8155 89
imp 269 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 1211 1324
imp 8165 89
imp 8166 89
imp 269 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
* 1 127
= 5 8176
imp 8177 89
imp 8175 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8164 8183
imp 937 1143
all 8185
all 8186
imp 8187 1040
imp 8188 89
imp 8189 89
imp 269 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
= 5 6913
imp 8199 89
imp 5335 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8198 8205
all 8206
spec 1096 17 2089
spec 8207 5 8208
spec 8184 1 8209
mp 1051 8210 2089
mp 1087 2089 2089
intro 8212
intro 8213
mp 1089 2089 8214
intro 8215
dne 8216
subst 1487 5 1086 8217 2741
spec 443 1 2089
spec 442 112 8219
imp 8175 379
spec 8221 1 2089
mp 1085 2089 2089
intro 8223
intro 8224
mp 1089 2089 8225
intro 8226
dne 8227
mp 1085 8222 8228
mp 379 8220 8229
mp 539 8230 2089
subst 379 1086 5 8218 8231
mp 247 2089 8232
intro 8233
gen 8234
mp 1092 8211 8235
intro 8236
dne 8237
intro 8238
gen 8239
intro 8240
gen 8241
mp 8102 8129 8242
intro 8243
gen 8244
mp 1265 8098 8245
intro 8246
imp 5379 89
all 8248
imp 2777 89
all 8250
imp 8251 89
spec 979 399 2089
spec 8252 1 8253
= 6213 112
imp 8255 89
all 8256
imp 8257 89
= 3706 5
imp 8259 89
all 8260
imp 8261 89
imp 5297 7974
imp 8263 89
imp 8264 89
imp 269 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
* 270 112
s 8274
+ 8275 1
= 8276 2206
imp 8277 89
all 8278
imp 8279 89
+ 2211 8274
= 17 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
imp 8288 89
imp 5297 8289
imp 8290 89
imp 8291 89
imp 269 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
* 689 127
s 8301
+ 8302 1
= 8303 1745
imp 8304 89
all 8305
imp 8306 89
+ 1750 8301
= 17 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 89
imp 1740 8316
imp 8317 89
imp 8318 89
imp 269 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
= 1520 1
imp 5352 8328
imp 8327 8329
imp 3908 8022
imp 8331 89
imp 8332 89
imp 269 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 3908 4258
imp 8342 89
imp 8343 89
imp 269 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 104
imp 8341 8353
all 8354
imp 2424 1110
imp 8356 89
imp 8357 89
imp 269 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 2435 104
imp 8366 8367
all 8368
all 8369
spec 1126 270 2089
spec 8370 127 8371
spec 8355 445 8372
spec 8330 17 8373
imp 682 1737
all 8375
all 8376
= 8303 4561
imp 8378 89
all 8379
imp 8380 89
+ 4566 8301
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 8377 8390
imp 8391 89
imp 8392 89
imp 269 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
+ 1959 689
= 169 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 1737
all 8407
all 8408
* 689 112
s 8410
+ 8411 1
+ 868 399
s 8413
* 8414 5
s 8415
= 8412 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 8410
= 17 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
imp 8429 89
imp 8409 8430
imp 8431 89
imp 8432 89
imp 269 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8047 8441
+ 1721 270
= 169 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 1816
all 8448
all 8449
+ 1292 127
s 8451
* 8452 5
s 8453
= 3586 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 3584
= 17 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
imp 8467 89
imp 8450 8468
imp 8469 89
imp 8470 89
imp 269 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 2812 8479
all 8480
= 2031 1745
imp 8482 89
all 8483
imp 8484 89
+ 1750 270
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 89
imp 7991 8494
imp 8495 89
imp 8496 89
imp 269 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8009 4258
imp 8506 89
imp 8507 89
imp 269 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 3864 2384
all 8517
all 8518
= 1168 3874
imp 8520 89
all 8521
imp 8522 89
+ 3879 1166
= 17 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8523 8529
imp 8530 89
imp 8531 89
imp 8519 8532
imp 8533 89
imp 8534 89
imp 269 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 3470 8543
all 8544
all 8545
imp 8516 8546
imp 1162 2517
all 8548
all 8549
imp 8550 1186
imp 8551 89
imp 8552 89
imp 269 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 3746 8561
all 8562
all 8563
imp 2812 8564
all 8565
spec 1203 270 2089
spec 8566 399 8567
spec 8547 112 8568
mp 8505 8569 2089
spec 8481 5 8570
spec 8442 1 8571
mp 5379 8572 2089
subst 8401 646 127 2089 8573
mp 8300 8374 8574
mp 8273 8575 2089
= 445 445
= 6213 1520
imp 8578 89
spec 8579 1 2089
refl 445
law 8581
mp 8577 8580 8582
intro 8583
subst 8262 445 17 8576 8584
mp 8258 2089 8585
intro 8586
gen 8587
mp 8249 8254 8588
intro 8589
dne 8590
mp 449 2089 8591
intro 8592
gen 8593
mp 131 2089 8594
intro 8595
dne 8596
intro 8597
intro 8598
intro 8599
gen 8600
gen 8601
gen 8602
gen 8603
gen 8604
mp 1260 8247 8605
intro 8606
+ 290 933
= 169 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 1143
all 8613
all 8614
+ 270 316
s 8616
* 8617 5
s 8618
= 1168 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 1166
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
imp 8615 8633
imp 8634 89
imp 8635 89
imp 269 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8198 8644
all 8645
imp 1199 8646
all 8647
imp 398 310
all 8649
all 8650
imp 8651 1012
imp 8652 89
imp 8653 89
imp 269 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
+ 689 0
= 169 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 310
all 8668
all 8669
s 1510
+ 8671 1
+ 399 0
s 8673
* 8674 5
s 8675
= 8672 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 1510
= 17 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
imp 8689 89
imp 8670 8690
imp 8691 89
imp 8692 89
imp 269 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8662 8701
all 8702
ind 1199
+ 290 0
= 169 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 1143
all 8710
all 8711
+ 270 0
s 8713
* 8714 5
s 8715
= 315 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 112
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
imp 8729 89
imp 8712 8730
imp 8731 89
imp 8732 89
imp 269 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
= 1 69
= 70 17
imp 5469 1024
spec 1026 112 2089
spec 8744 1 8745
mp 8662 8746 2089
subst 4662 1 51 8747 4664
spec 53 5 2089
subst 8743 51 1 8748 8749
refl 59
law 8751
subst 8742 59 5 8750 8752
imp 682 1143
all 8754
all 8755
= 1340 4561
imp 8757 89
all 8758
imp 8759 89
+ 4566 399
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 89
imp 8756 8769
imp 8770 89
imp 8771 89
imp 269 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
+ 112 0
= 1 8781
add0 17
law 8783
refl 6227
law 8785
subst 8782 6227 17 8784 8786
subst 8780 17 6227 8787 2089
subst 8741 5 59 8753 8788
intro 8789
gen 8790
mp 8703 8704 8791
imp 8133 1308
all 8793
all 8794
imp 8795 8153
imp 8796 89
imp 8797 89
imp 269 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
* 1 270
= 5 8807
imp 8808 89
imp 1989 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8806 8814
imp 937 1975
all 8816
all 8817
imp 8818 1040
imp 8819 89
imp 8820 89
imp 269 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
* 1 689
= 5 8830
imp 8831 89
imp 8047 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8829 8837
all 8838
spec 1096 127 2089
spec 8839 5 8840
spec 8815 1 8841
mp 8198 8842 2089
+ 868 1741
= 169 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 1308
all 8849
all 8850
s 1937
+ 8852 1
+ 689 729
s 8854
* 8855 5
s 8856
= 8853 8857
imp 8858 89
all 8859
imp 8860 89
* 1 8857
+ 8862 1937
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8861 8868
imp 8869 89
imp 8870 89
imp 8851 8871
imp 8872 89
imp 8873 89
imp 269 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
+ 1292 1743
= 169 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 1975
all 8888
all 8889
s 8608
* 8891 5
s 8892
= 315 8893
imp 8894 89
all 8895
imp 8896 89
* 1 8893
+ 8898 112
= 17 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8897 8904
imp 8905 89
imp 8906 89
imp 8890 8907
imp 8908 89
imp 8909 89
imp 269 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
* 445 399
* 1520 270
= 8920 1
* 112 6913
* 127 981
= 8923 6213
subst 1487 5 6913 2089 2741
refl 8922
law 8926
subst 8924 6913 5 8925 8927
* 1 941
= 1 8923
= 8923 1
* 1086 399
* 348 1
* 5 6213
= 8933 8934
spec 86 1 2089
spec 85 112 8936
spec 8935 399 8937
= 8920 8807
= 6213 8176
spec 66 112 2089
spec 8940 1 8941
refl 8919
law 8943
subst 8939 445 1086 8942 8944
= 1 8920
* 1520 1
* 127 59
= 8947 8948
* 5860 1
* 399 59
= 8950 8951
all 8952
spec 86 112 2089
spec 8953 1 8954
spec 8949 399 8955
subst 8946 8919 8922 8956 8944
subst 8931 8919 8932 8945 8957
subst 8931 8932 8929 8938 8958
subst 8930 8922 8929 8959 8927
subst 8921 8932 8929 8938 8945
subst 8921 8929 8922 8960 8961
subst 8921 8922 148 8928 8962
imp 682 1975
all 8964
all 8965
* 8301 868
s 8967
+ 8968 1
= 8969 4561
imp 8970 89
all 8971
imp 8972 89
+ 4566 8967
= 17 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 89
imp 8966 8982
imp 8983 89
imp 8984 89
imp 269 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
+ 127 168
= 6292 1
+ 51 7292
+ 399 314
= 1 8997
= 8997 1
+ 127 6185
+ 51 112
+ 399 9001
= 9002 1
+ 51 133
+ 51 6291
= 9005 243
= 1283 6849
spec 15 127 2089
spec 9007 17 9008
refl 9004
law 9010
subst 9006 133 7292 9009 9011
+ 399 243
+ 51 1283
= 9013 9014
+ 270 8
+ 5 1899
= 9016 9017
all 9018
spec 34 127 2089
spec 9019 51 9020
spec 9015 17 9021
subst 9003 9004 8996 9012 9022
= 8997 1283
= 314 1
spec 6190 51 6191
+ 112 51
= 1 9027
= 9027 1
s 8781
= 9030 193
refl 6228
law 9032
subst 9031 6227 17 8784 9033
addS 17 0
law 9035
subst 9029 6228 168 9034 9036
refl 2097
law 9038
subst 9028 2097 168 9037 9039
subst 9025 2097 6185 9026 9040
refl 8994
law 9042
subst 9024 168 6185 9041 9043
subst 8999 9000 8996 9023 9044
subst 8998 8994 8996 9045 9043
+ 7292 51
+ 7309 51
= 9048 1
+ 51 127
+ 17 9050
+ 112 243
+ 51 113
= 9052 9053
+ 127 8
+ 5 128
= 9055 9056
all 9057
spec 34 17 2089
spec 9058 51 9059
spec 9054 127 9060
+ 127 51
+ 17 9062
+ 399 51
+ 112 9064
= 9065 113
spec 9007 51 9008
refl 9063
law 9068
subst 9066 9062 9050 9067 9069
+ 112 1283
= 7310 9071
+ 6151 1
= 9073 9055
all 9074
spec 23 17 2089
spec 9075 127 9076
spec 9072 51 9077
subst 9049 9063 9051 9070 9078
subst 9049 9051 8996 9061 9079
s 7292
= 1 9048
+ 7292 0
s 9083
+ 7309 0
s 9085
= 9086 193
add0 7292
law 9088
refl 9084
law 9090
subst 9087 9083 7292 9089 9091
addS 7292 0
law 9093
subst 9049 9084 9081 9092 9094
refl 9047
law 9096
subst 9082 9047 9081 9095 9097
= 6292 193
refl 1583
law 9100
subst 9099 133 7292 9009 9101
subst 8995 9081 9047 9098 9102
subst 8995 9047 8996 9080 9103
subst 8995 8996 8994 9046 9104
+ 868 689
= 169 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 1308
all 9111
all 9112
+ 689 399
s 9114
* 9115 5
s 9116
= 8276 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 8274
= 17 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
imp 9130 89
imp 9113 9131
imp 9132 89
imp 9133 89
imp 269 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
+ 1292 290
= 169 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 1975
all 9148
all 9149
s 1158
* 9151 5
s 9152
= 315 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 112
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 89
imp 9150 9167
imp 9168 89
imp 9169 89
imp 269 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
s 9143
= 169 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 1975
all 9184
all 9185
s 9151
* 9187 5
s 9188
= 7854 9189
imp 9190 89
all 9191
imp 9192 89
* 1 9189
+ 9194 7852
= 17 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9193 9200
imp 9201 89
imp 9202 89
imp 9186 9203
imp 9204 89
imp 9205 89
imp 269 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9178 9214
spec 7911 133 7912
spec 9215 445 9216
= 8412 9153
imp 9218 89
all 9219
imp 9220 89
+ 9158 8410
= 17 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 9229 89
imp 9150 9230
imp 9231 89
imp 9232 89
imp 269 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 1989 9241
spec 9242 1 2089
mp 5335 9243 2089
mp 9142 9217 9244
subst 8993 1583 8994 9105 9245
subst 8918 8919 148 8963 9246
intro 9247
mp 8199 2089 2089
intro 9249
intro 9250
mp 8201 2089 9251
intro 9252
dne 9253
mp 8199 9248 9254
intro 9255
mp 5335 2089 2089
intro 9257
intro 9258
mp 8201 2089 9259
intro 9260
dne 9261
mp 5335 9256 9262
intro 9263
mp 8202 9264 2089
mp 8882 2089 9265
intro 9266
gen 9267
mp 8204 8843 9268
intro 9269
dne 9270
intro 9271
gen 9272
intro 9273
gen 9274
mp 8648 8792 9275
intro 9276
gen 9277
gen 9278
gen 9279
mp 1204 8607 9280
intro 9281
= 728 8139
imp 9283 89
all 9284
imp 9285 89
+ 8144 127
= 17 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9294 89
imp 8136 9295
imp 9296 89
imp 9297 89
imp 269 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 8164 104
imp 9306 9307
all 9308
all 9309
imp 1125 9310
all 9311
= 728 256
imp 9313 89
all 9314
imp 9315 89
+ 261 127
= 17 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9324 89
imp 8108 9325
imp 9326 89
imp 9327 89
imp 269 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 8119 104
imp 9336 9337
all 9338
all 9339
ind 1125
imp 8662 1024
spec 1026 17 2089
spec 9342 1 9343
mp 8119 9344 2089
subst 4662 1 51 9345 4664
spec 9342 5 9343
mp 9336 9347 2089
subst 1527 51 1 9346 9348
intro 9349
intro 9350
gen 9351
gen 9352
mp 9340 9341 9353
= 17 8176
imp 9355 89
imp 8175 9356
imp 9357 89
imp 9358 89
all 9359
imp 7689 1143
all 9361
all 9362
= 315 7698
imp 9364 89
all 9365
imp 9366 89
+ 7703 112
= 17 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 9375 89
imp 9363 9376
imp 9377 89
imp 9378 89
imp 269 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 7961 2220
imp 9388 89
imp 9389 89
imp 269 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 8200
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9387 9403
imp 937 1308
all 9405
all 9406
imp 9407 1040
imp 9408 89
imp 9409 89
imp 269 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 2026 8809
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9418 9423
all 9424
spec 1096 112 2089
spec 9425 17 9426
spec 9404 5 9427
mp 9306 9428 2089
= 17 6913
imp 9430 89
imp 9398 9431
imp 9432 89
imp 9433 89
all 9434
= 728 7698
imp 9436 89
all 9437
imp 9438 89
+ 7703 127
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9439 9445
imp 9446 89
imp 9447 89
imp 9363 9448
imp 9449 89
imp 9450 89
imp 269 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 7727 1308
all 9460
all 9461
= 315 7736
imp 9463 89
all 9464
imp 9465 89
+ 7741 112
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 89
imp 9462 9475
imp 9476 89
imp 9477 89
imp 269 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 7991 2994
imp 9487 89
imp 9488 89
imp 269 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 8809
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9486 9502
spec 8839 112 8840
spec 9503 5 9504
mp 9459 9505 2089
* 17 270
= 9507 1
mp 9430 2089 2089
intro 9509
intro 9510
mp 9432 2089 9511
intro 9512
dne 9513
subst 1468 17 6913 9514 4445
= 9507 8807
imp 7961 5686
imp 9517 89
imp 9518 89
imp 269 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
= 1340 1745
imp 9528 89
all 9529
imp 9530 89
+ 1750 399
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 89
imp 7991 9540
imp 9541 89
imp 9542 89
imp 269 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9497 1527
imp 9551 9552
imp 8516 104
imp 8033 9554
all 9555
spec 9556 5 2089
spec 9553 1 9557
= 112 400
imp 9559 89
imp 9527 9560
mp 9527 2089 2089
intro 9562
intro 9563
mp 9561 2089 9564
intro 9565
dne 9566
mp 9527 9558 9567
mp 9398 2089 2089
intro 9569
intro 9570
mp 9432 2089 9571
intro 9572
dne 9573
mp 9398 9568 9574
refl 400
law 9576
subst 9516 5 1 9575 9577
subst 9508 6913 17 9515 9578
mp 9559 2089 2089
intro 9580
intro 9581
mp 9561 2089 9582
intro 9583
dne 9584
subst 3019 400 17 9579 9585
mp 5084 2089 9586
intro 9587
gen 9588
mp 9435 9506 9589
intro 9590
dne 9591
mp 37 2089 9592
intro 9593
gen 9594
mp 9360 9429 9595
intro 9596
dne 9597
intro 9598
intro 9599
gen 9600
gen 9601
intro 9602
gen 9603
mp 9312 9354 9604
gen 9605
mp 1127 9282 9606
intro 9607
imp 9360 89
= 112 6913
imp 9610 89
imp 9398 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
* 729 17
s 9617
= 7 9618
imp 9619 89
all 9620
imp 9621 89
* 1 9618
+ 9623 5
= 112 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
imp 9631 89
all 9632
= 399 282
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 280 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
all 9643
spec 515 5 2089
spec 9644 1 9645
spec 513 112 9646
= 127 8807
imp 9648 89
imp 9497 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
spec 9652 1 2089
= 127 262
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 260 9660
imp 9661 89
= 270 282
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 280 9667
imp 9668 89
= 270 1135
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 1134 9674
imp 9675 89
imp 9669 9676
imp 1208 9677
all 9678
all 9679
= 169 1213
imp 9681 89
all 9682
imp 9683 89
+ 1218 17
= 127 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
imp 9692 89
imp 9680 9693
imp 9694 89
imp 9695 89
imp 9662 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
spec 9396 17 2089
* 51 17
s 9703
= 238 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 51
= 112 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
* 294 127
s 9718
= 293 9719
imp 9720 89
all 9721
imp 9722 89
* 1 9719
+ 9724 291
= 399 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9723 9730
imp 9731 89
imp 892 9732
imp 1055 9733
all 9734
all 9735
imp 9736 9632
imp 9737 89
imp 9738 89
imp 9717 9739
imp 9740 89
spec 9699 5 2089
mp 9717 2089 2089
= 315 1743
imp 9744 89
all 9745
imp 9746 89
= 7 555
imp 9748 89
all 9749
imp 9750 89
* 1 555
+ 9752 5
= 270 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9751 9758
imp 9759 89
s 314
* 9761 399
s 9762
= 1130 9763
imp 9764 89
all 9765
imp 9766 89
* 1 9763
+ 9768 1128
= 270 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9767 9774
imp 9775 89
imp 9760 9776
imp 9747 9777
* 294 270
s 9779
= 1295 9780
imp 9781 89
all 9782
imp 9783 89
* 1 9780
+ 9785 1293
= 689 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9784 9791
imp 9792 89
imp 698 9793
imp 7727 9794
all 9795
spec 9796 5 2089
spec 9778 1 9797
= 2152 1741
imp 9799 89
all 9800
imp 9801 89
= 1790 5
imp 9803 89
all 9804
imp 9805 89
imp 9806 5997
imp 5133 9807
spec 7440 270 7441
spec 9808 933 9809
mp 1055 9810 2089
spec 102 270 2089
mp 9802 9811 9812
mp 8133 9798 9813
mp 892 9814 2089
intro 9815
intro 9816
gen 9817
gen 9818
mp 9736 2089 9819
mp 9631 9820 2089
intro 9821
mp 9738 9743 9822
intro 9823
mp 9741 9742 9824
intro 9825
mp 9701 9702 9826
intro 9827
mp 9398 2089 9828
* 8137 17
s 9830
= 983 9831
imp 9832 89
all 9833
imp 9834 89
* 1 9831
+ 9836 981
= 112 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9835 9842
imp 9843 89
= 728 9831
imp 9845 89
all 9846
imp 9847 89
+ 9836 127
= 112 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9848 9854
imp 9855 89
* 7696 112
s 9857
= 1340 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 399
= 127 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
= 7 9858
imp 9872 89
all 9873
imp 9874 89
+ 9863 5
= 127 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 9875 9881
imp 9882 89
imp 9883 3019
imp 9871 9884
* 7734 127
s 9886
= 169 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 17
= 399 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
= 7 9887
imp 9901 89
all 9902
imp 9903 89
+ 9892 5
= 399 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
imp 9912 104
imp 9900 9913
all 9914
= 169 555
imp 9916 89
all 9917
imp 9918 89
+ 9752 17
= 270 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9919 9925
imp 9926 89
imp 9760 104
imp 9927 9928
all 9929
all 9930
= 689 633
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 631 9936
imp 9937 89
= 689 782
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 781 9943
imp 9944 89
imp 9945 104
imp 9938 9946
all 9947
all 9948
all 9949
spec 795 17 2089
spec 9950 5 9951
spec 9931 316 9952
spec 9915 112 9953
spec 9885 6913 9954
mp 9856 9955 2089
= 1340 729
imp 9957 89
all 9958
imp 9959 89
= 2031 933
imp 9961 89
all 9962
imp 9963 89
* 933 112
s 9965
= 7 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 5
= 127 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
= 905 9858
imp 9980 89
all 9981
imp 9982 89
+ 9863 903
= 127 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9979 9991
imp 9964 9992
imp 8133 9733
all 9994
spec 9995 127 2089
spec 9993 1 9996
spec 92 316 2089
mp 9960 9997 9998
mp 9631 9999 2089
mp 9844 9956 10000
mp 9610 9829 10001
intro 10002
mp 9613 9655 10003
intro 10004
mp 9654 2089 10005
intro 10006
gen 10007
mp 9633 9647 10008
intro 10009
dne 10010
intro 10011
mp 1039 2089 2089
intro 10013
intro 10014
mp 1041 2089 10015
intro 10016
dne 10017
mp 1039 10012 10018
intro 10019
mp 940 2089 2089
intro 10021
intro 10022
mp 1041 2089 10023
intro 10024
dne 10025
mp 940 10020 10026
intro 10027
mp 1042 2089 2089
intro 10029
intro 10030
mp 1044 2089 10031
intro 10032
dne 10033
mp 1042 10028 10034
intro 10035
mp 269 2089 2089
intro 10037
intro 10038
mp 1044 2089 10039
intro 10040
dne 10041
mp 269 10036 10042
intro 10043
mp 1045 10044 2089
mp 9616 2089 10045
intro 10046
gen 10047
mp 1047 2089 10048
intro 10049
dne 10050
mp 9609 2089 10051
intro 10052
gen 10053
mp 1050 2089 10054
intro 10055
dne 10056
intro 10057
gen 10058
gen 10059
gen 10060
mp 1097 9608 10061
intro 10062
= 5 51
= 17 51
= 728 9704
imp 10066 89
all 10067
imp 10068 89
+ 9709 127
= 112 10070
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 10069 10075
imp 10076 89
= 7 9704
imp 10078 89
all 10079
imp 10080 89
+ 9709 5
= 112 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10081 10087
imp 10088 89
imp 10089 2094
imp 10077 10090
* 51 112
s 10092
= 169 10093
imp 10094 89
all 10095
imp 10096 89
* 1 10093
+ 10098 17
= 127 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10097 10104
imp 10105 89
= 7 10093
imp 10107 89
all 10108
imp 10109 89
+ 10098 5
= 127 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10110 10116
imp 10117 89
imp 10118 104
imp 10106 10119
all 10120
= 270 633
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 631 10126
imp 10127 89
= 270 782
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 781 10133
imp 10134 89
imp 10135 104
imp 10128 10136
all 10137
all 10138
all 10139
spec 795 5 2089
spec 10140 1 10141
spec 793 0 10142
spec 10121 17 10143
spec 10091 51 10144
mp 1011 10145 2089
mp 269 10146 2089
intro 10147
mp 1011 2089 2089
intro 10149
intro 10150
mp 1013 2089 10151
intro 10152
dne 10153
mp 1011 10148 10154
intro 10155
mp 999 2089 2089
intro 10157
intro 10158
mp 1013 2089 10159
intro 10160
dne 10161
mp 999 10156 10162
intro 10163
mp 1014 2089 2089
intro 10165
intro 10166
mp 1016 2089 10167
intro 10168
dne 10169
mp 1014 10164 10170
intro 10171
mp 1016 2089 10039
intro 10173
dne 10174
mp 269 10172 10175
intro 10176
mp 1017 10177 2089
mp 10065 2089 10178
intro 10179
gen 10180
mp 1019 2089 10181
intro 10182
dne 10183
mp 10064 2089 10184
intro 10185
gen 10186
mp 1022 2089 10187
intro 10188
dne 10189
intro 10190
gen 10191
gen 10192
mp 1027 10063 10193
intro 10194
imp 1051 89
all 10196
imp 10197 89
imp 978 10198
all 10199
imp 1023 89
all 10201
imp 10202 89
ind 978
spec 10201 51 2089
mp 430 10205 7652
intro 10206
mp 10203 10204 10207
imp 8164 89
all 10209
imp 10210 89
spec 10209 6552 2089
* 112 270
s 10213
+ 10214 1
= 10215 8139
imp 10216 89
all 10217
imp 10218 89
+ 8144 10213
= 17 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10219 10225
imp 10226 89
imp 10227 89
imp 8136 10228
imp 10229 89
imp 10230 89
imp 269 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 1085 10239
* 112 689
s 10241
+ 10242 1
= 10243 946
imp 10244 89
all 10245
imp 10246 89
+ 951 10241
= 17 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10255 89
imp 8187 10256
imp 10257 89
imp 10258 89
imp 269 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 1157 10267
all 10268
spec 974 17 2089
spec 10269 5 10270
spec 10240 1 10271
mp 932 10272 2089
mp 971 10212 10273
intro 10274
mp 10211 2089 10275
intro 10276
gen 10277
mp 977 2089 10278
intro 10279
dne 10280
intro 10281
gen 10282
mp 10200 10208 10283
gen 10284
mp 980 10195 10285
intro 10286
* 127 270
s 10288
+ 10289 1
= 10290 8139
imp 10291 89
all 10292
imp 10293 89
+ 8144 10288
= 17 10295
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 10294 10300
imp 10301 89
imp 10302 89
imp 8136 10303
imp 10304 89
imp 10305 89
imp 269 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
* 399 689
s 10315
+ 10316 1
= 10317 7698
imp 10318 89
all 10319
imp 10320 89
+ 7703 10315
= 17 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10321 10327
imp 10328 89
imp 10329 89
imp 9363 10330
imp 10331 89
imp 10332 89
imp 269 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
= 7 552
imp 10342 89
all 10343
imp 10344 89
* 1 552
+ 10346 5
= 270 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10345 10352
imp 10353 89
imp 10354 289
imp 7689 10355
all 10356
all 10357
imp 10358 89
imp 10329 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 698 289
imp 7727 10367
all 10368
all 10369
imp 10370 89
imp 9474 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
* 17 127
= 868 837
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 835 10385
imp 10386 89
imp 10387 289
imp 274 10388
all 10389
all 10390
imp 10391 89
imp 331 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
all 10400
all 10401
spec 860 5 2089
spec 10402 1 10403
spec 858 314 10404
spec 10379 10380 10405
* 270 290
s 10407
+ 10408 1
= 10409 7736
imp 10410 89
all 10411
imp 10412 89
+ 7741 10407
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10413 10419
imp 10420 89
imp 10421 89
imp 9462 10422
imp 10423 89
imp 10424 89
imp 269 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 7769 1975
all 10434
all 10435
* 689 868
s 10437
+ 10438 1
= 10439 7775
imp 10440 89
all 10441
imp 10442 89
+ 7780 10437
= 17 10444
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 10443 10449
imp 10450 89
imp 10451 89
imp 10436 10452
imp 10453 89
imp 10454 89
imp 269 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
= 112 262
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 260 10468
imp 10469 89
= 399 1300
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 1299 10475
imp 10476 89
imp 9640 10477
imp 7727 10478
all 10479
all 10480
= 112 10414
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10413 10486
imp 10487 89
imp 10488 89
imp 10481 10489
imp 10490 89
imp 10491 89
imp 10470 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
spec 10461 5 2089
spec 10495 1 2089
= 238 10093
imp 10500 89
all 10501
imp 10502 89
+ 10098 51
= 127 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
= 243 933
imp 10512 89
all 10513
imp 10514 89
= 243 1741
imp 10516 89
all 10517
imp 10518 89
* 51 127
s 10520
= 7 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 5
= 399 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 10089
imp 10519 10535
spec 10357 0 2089
spec 10536 51 10537
spec 435 399 2089
mp 10515 10538 10539
mp 10511 10540 2089
mp 269 2089 10541
= 5 689
imp 10543 89
* 294 399
s 10545
= 1130 10546
imp 10547 89
all 10548
imp 10549 89
* 1 10546
+ 10551 1128
= 270 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10550 10557
imp 10558 89
+ 294 1
= 10560 1743
imp 10561 89
all 10562
imp 10563 89
+ 9761 1
= 10565 2440
imp 10566 89
all 10567
imp 10568 89
* 9761 270
s 10570
= 7 10571
imp 10572 89
all 10573
imp 10574 89
* 1 10571
+ 10576 5
= 689 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10575 10582
imp 10583 89
* 9761 127
s 10585
= 7 10586
imp 10587 89
all 10588
imp 10589 89
* 1 10586
+ 10591 5
= 399 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10590 10597
imp 10598 89
imp 10584 10599
imp 10569 10600
* 1 290
imp 844 10354
imp 7769 10603
all 10604
spec 10605 6 2089
spec 10601 10602 10606
= 10565 6
imp 10608 89
all 10609
imp 10610 89
imp 5997 10611
spec 175 6 2089
spec 10612 689 10613
mp 1208 10614 2089
mp 10564 10607 10615
* 314 270
s 10617
= 7 10618
imp 10619 89
all 10620
imp 10621 89
* 1 10618
+ 10623 5
= 689 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10622 10629
imp 10630 89
= 1295 10571
imp 10632 89
all 10633
imp 10634 89
+ 10576 1293
= 689 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10635 10641
imp 10642 89
imp 10631 10643
imp 5153 10644
* 294 689
s 10646
= 1962 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 1960
= 290 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
imp 844 10660
imp 1720 10661
all 10662
spec 10663 5 2089
spec 10645 1 10664
mp 1208 10665 2089
all 10605
imp 7809 878
all 10668
all 10669
= 315 2440
imp 10671 89
all 10672
imp 10673 89
imp 789 10631
imp 10674 10675
imp 10670 10676
= 169 3061
imp 10678 89
all 10679
imp 10680 89
* 168 868
s 10682
= 7 10683
imp 10684 89
all 10685
imp 10686 89
* 1 10683
+ 10688 5
= 1292 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10687 10694
imp 10695 89
imp 10696 844
imp 10681 10697
all 10698
all 10699
imp 10354 844
imp 7769 10701
imp 10700 10702
all 10703
* 168 1292
s 10705
= 7 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 5
= 1959 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
imp 10719 877
imp 682 10720
all 10721
all 10722
imp 698 877
imp 885 10724
imp 10723 10725
all 10726
all 10727
* 168 1959
s 10729
= 7 10730
imp 10731 89
all 10732
imp 10733 89
* 1 10730
+ 10735 5
= 1721 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10734 10741
imp 10742 89
= 1292 691
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 688 10748
imp 10749 89
imp 10743 10750
imp 682 10751
all 10752
all 10753
= 290 808
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 806 10759
imp 10760 89
imp 10761 10696
imp 885 10762
imp 10754 10763
all 10764
all 10765
all 10766
* 168 1721
s 10768
= 7 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 5
= 1800 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
imp 10782 698
imp 682 10783
all 10784
all 10785
imp 892 10719
imp 885 10787
imp 10786 10788
all 10789
all 10790
all 10791
all 10792
= 2368 870
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 867 10798
imp 10799 89
imp 10800 698
imp 682 10801
all 10802
all 10803
= 1721 691
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 688 10809
imp 10810 89
imp 892 10811
imp 885 10812
imp 10804 10813
all 10814
all 10815
all 10816
all 10817
all 10818
spec 901 399 2089
spec 10819 127 10820
spec 10793 112 10821
spec 10767 17 10822
spec 10728 1741 10823
spec 10704 5 10824
spec 10677 1 10825
mp 10667 10826 2089
mp 7689 10827 2089
mp 289 10828 2089
mp 10354 10666 10829
mp 10559 10616 10830
intro 10831
= 25 290
imp 10833 89
all 10834
imp 10835 89
imp 1528 5997
imp 121 10837
spec 210 5 2089
spec 10838 689 10839
= 315 6
imp 10841 89
all 10842
imp 10843 89
imp 10844 121
spec 459 5 2089
spec 10845 689 10846
mp 7689 10847 2089
mp 10836 10840 10848
mp 10544 10849 2089
mp 1208 10832 10850
mp 1142 2089 10851
intro 10852
* 17 1292
s 10854
+ 10855 1
s 6
* 10857 127
s 10858
= 10856 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 10854
= 399 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
subst 1487 5 689 2089 2741
* 7813 127
s 10874
= 1295 10875
imp 10876 89
all 10877
imp 10878 89
* 1 10875
+ 10880 1293
= 399 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10879 10886
imp 10887 89
* 1743 112
s 10889
= 7 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 5
= 127 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
= 1742 10890
imp 10904 89
all 10905
imp 10906 89
+ 10895 689
= 127 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10907 10913
imp 10914 89
* 2440 127
s 10916
= 1877 10917
imp 10918 89
all 10919
imp 10920 89
* 1 10917
+ 10922 290
= 399 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10921 10928
imp 10929 89
= 7 10917
imp 10931 89
all 10932
imp 10933 89
+ 10922 5
= 399 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 6857
imp 10930 10943
* 2573 399
s 10945
= 169 10946
imp 10947 89
all 10948
imp 10949 89
* 1 10946
+ 10951 17
= 270 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10950 10957
imp 10958 89
= 7 10946
imp 10960 89
all 10961
imp 10962 89
+ 10951 5
= 270 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 104
imp 10959 10972
all 10973
= 169 10618
imp 10975 89
all 10976
imp 10977 89
+ 10623 17
= 689 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 10978 10984
imp 10985 89
imp 10631 104
imp 10986 10987
all 10988
all 10989
= 290 633
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
imp 631 10995
imp 10996 89
= 290 782
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 781 11002
imp 11003 89
imp 11004 104
imp 10997 11005
all 11006
all 11007
all 11008
spec 795 112 2089
spec 11009 17 11010
spec 10990 689 11011
spec 10974 270 11012
spec 10944 1 11013
* 1743 399
s 11015
= 1742 11016
imp 11017 89
all 11018
imp 11019 89
* 1 11016
+ 11021 689
= 270 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11020 11027
imp 11028 89
= 1877 1743
imp 11030 89
all 11031
imp 11032 89
= 2441 2440
imp 11034 89
all 11035
imp 11036 89
* 2440 270
s 11038
= 7 11039
imp 11040 89
all 11041
imp 11042 89
* 1 11039
+ 11044 5
= 689 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11043 11050
imp 11051 89
imp 11052 10942
imp 11037 11053
spec 10605 689 2089
spec 11054 270 11055
spec 92 1741 2089
mp 11033 11056 11057
mp 11029 11058 2089
mp 10915 11014 11059
= 169 596
imp 11061 89
all 11062
imp 11063 89
* 1 596
+ 11065 17
= 399 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11064 11071
imp 11072 89
subst 11073 5 689 2089 2089
mp 10903 11060 11074
subst 10888 270 1 11075 2089
subst 10872 689 5 10873 11076
mp 1142 2089 11077
intro 11078
mp 10544 10853 11079
intro 11080
dne 11081
intro 11082
intro 11083
gen 11084
gen 11085
mp 9363 2089 11086
mp 10329 11087 2089
intro 11088
mp 10332 10542 11089
intro 11090
mp 10335 10499 11091
intro 11092
mp 10497 10498 11093
intro 11094
intro 11095
mp 10358 2089 2089
intro 11097
intro 11098
mp 10360 2089 11099
intro 11100
dne 11101
mp 10358 11096 11102
intro 11103
mp 10329 2089 2089
intro 11105
intro 11106
mp 10360 2089 11107
intro 11108
dne 11109
mp 10329 11104 11110
intro 11111
mp 10361 11112 2089
mp 10463 2089 11113
intro 11114
gen 11115
mp 10363 2089 11116
intro 11117
dne 11118
mp 10433 2089 11119
intro 11120
gen 11121
mp 10366 10406 11122
intro 11123
dne 11124
intro 11125
mp 331 2089 2089
intro 11127
intro 11128
mp 922 2089 11129
intro 11130
dne 11131
mp 331 11126 11132
intro 11133
mp 921 2089 2089
intro 11135
intro 11136
mp 922 2089 11137
intro 11138
dne 11139
mp 921 11134 11140
intro 11141
mp 923 2089 2089
intro 11143
intro 11144
mp 925 2089 11145
intro 11146
dne 11147
mp 923 11142 11148
intro 11149
mp 925 2089 10039
intro 11151
dne 11152
mp 269 11150 11153
intro 11154
mp 926 11155 2089
mp 10341 2089 11156
intro 11157
gen 11158
mp 928 2089 11159
intro 11160
dne 11161
mp 10314 2089 11162
intro 11163
gen 11164
mp 931 2089 11165
intro 11166
dne 11167
intro 11168
gen 11169
gen 11170
gen 11171
mp 975 10287 11172
intro 11173
* 314 689
s 11175
= 7 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 5
= 290 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
imp 11189 89
all 11190
imp 877 89
all 11192
imp 11193 89
= 1292 282
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 280 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
all 11204
spec 515 270 2089
spec 11205 399 11206
spec 11194 5 11207
= 169 11176
imp 11209 89
all 11210
imp 11211 89
+ 11181 17
= 290 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
* 316 290
s 11221
= 7 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 5
= 868 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
* 316 270
s 11236
= 169 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 17
= 689 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
= 7 11237
imp 11251 89
all 11252
imp 11253 89
+ 11242 5
= 689 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11254 11260
imp 11261 89
imp 11262 104
imp 11250 11263
* 729 689
s 11265
= 169 11266
imp 11267 89
all 11268
imp 11269 89
* 1 11266
+ 11271 17
= 290 11272
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 11270 11277
imp 11278 89
= 7 11266
imp 11280 89
all 11281
imp 11282 89
+ 11271 5
= 290 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11283 11289
imp 11290 89
imp 11291 104
imp 11279 11292
all 11293
* 314 290
s 11295
= 169 11296
imp 11297 89
all 11298
imp 11299 89
* 1 11296
+ 11301 17
= 868 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11300 11307
imp 11308 89
= 7 11296
imp 11310 89
all 11311
imp 11312 89
+ 11301 5
= 868 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 11313 11319
imp 11320 89
imp 11321 104
imp 11309 11322
all 11323
all 11324
= 1292 633
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 631 11330
imp 11331 89
= 1292 782
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 781 11337
imp 11338 89
imp 11339 104
imp 11332 11340
all 11341
all 11342
all 11343
spec 795 399 2089
spec 11344 127 11345
spec 11325 17 11346
spec 11294 1 11347
spec 11264 5 11348
= 728 399
imp 11350 89
all 11351
imp 11352 89
imp 11235 11262
imp 11353 11354
imp 274 10697
all 11356
spec 11357 17 2089
spec 11355 1 11358
mp 7431 11359 2089
mp 11189 11360 2089
mp 9760 11349 11361
mp 9927 11362 2089
subst 11235 1 5 11363 2089
mp 11220 2089 11364
intro 11365
gen 11366
mp 11191 11208 11367
intro 11368
dne 11369
intro 11370
intro 11371
intro 11372
gen 11373
gen 11374
gen 11375
gen 11376
gen 11377
gen 11378
gen 11379
mp 902 11174 11380
intro 11381
imp 543 464
imp 379 11383
all 11384
+ 399 17
+ 11386 1
= 11387 5
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11385 11392
imp 11393 89
imp 11394 89
imp 379 11395
imp 11396 89
imp 11397 89
all 11398
+ 3756 1
= 11400 5
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 467 11405
imp 11406 89
imp 11407 89
imp 379 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
spec 477 113 2089
spec 11413 5 11414
imp 877 289
imp 1055 11416
all 11417
all 11418
imp 11419 89
imp 1109 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 844 815
imp 274 11429
all 11430
all 11431
imp 11432 89
all 11433
imp 1339 464
imp 379 11435
all 11436
imp 877 815
imp 1055 11438
all 11439
all 11440
imp 11441 89
all 11442
imp 11443 89
imp 5443 11444
imp 11437 11445
imp 379 11446
= 2152 5
imp 11448 89
all 11449
imp 11450 89
imp 10696 815
imp 682 11452
all 11453
all 11454
imp 11455 89
all 11456
imp 11457 89
imp 11451 11458
imp 467 11459
imp 379 11460
all 11461
= 1959 691
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 688 11467
imp 11468 89
imp 11469 815
imp 682 11470
all 11471
all 11472
imp 11473 89
all 11474
imp 11475 89
imp 9806 11476
imp 467 11477
imp 379 11478
all 11479
all 11480
spec 828 127 2089
spec 11481 112 11482
spec 11462 17 11483
spec 11447 1 11484
mp 379 11485 2089
mp 11385 11486 2089
= 1283 11386
imp 11488 89
all 11489
imp 11490 89
= 1899 3756
imp 11492 89
all 11493
imp 11494 89
imp 11404 5443
imp 11495 11496
= 2152 17
imp 11498 89
all 11499
imp 11500 89
imp 108 11451
imp 11501 11502
all 11503
spec 125 127 2089
spec 11504 6151 11505
spec 11497 1 11506
= 6151 6151
spec 11489 5 2089
refl 6151
law 11510
mp 11508 11509 11511
intro 11512
mp 11491 11507 11513
mp 11391 11514 2089
mp 7347 11487 11515
imp 10696 289
imp 1208 11517
all 11518
all 11519
imp 11520 89
imp 5653 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
* 729 112
s 11530
= 728 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 127
= 5 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
= 127 10347
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 10345 11549
imp 11550 89
= 112 10347
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 10345 11556
imp 11557 89
imp 11551 11558
imp 1055 11559
all 11560
all 11561
imp 11562 89
imp 11544 11563
imp 11564 89
imp 11565 89
all 11566
imp 1339 587
imp 379 11568
all 11569
imp 2030 668
imp 379 11571
all 11572
* 933 127
s 11574
= 169 11575
imp 11576 89
all 11577
imp 11578 89
* 1 11575
+ 11580 17
= 5 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11579 11586
imp 11587 89
= 399 691
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 688 11593
imp 11594 89
imp 11595 705
imp 1208 11596
all 11597
all 11598
imp 11599 89
imp 11588 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 347 11605
imp 11573 11606
imp 664 11607
imp 347 547
imp 379 11609
all 11610
= 5 9920
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 9919 11616
imp 11617 89
= 270 837
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 835 11623
imp 11624 89
= 112 837
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 835 11630
imp 11631 89
imp 11625 11632
imp 682 11633
all 11634
all 11635
imp 11636 89
imp 11618 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 543 11642
imp 11611 11643
imp 539 11644
all 11645
spec 721 1 2089
spec 720 5 11647
spec 11646 112 11648
spec 11608 17 11649
mp 247 11650 2089
mp 11570 11651 2089
= 11400 17
imp 11653 89
all 11654
imp 11655 89
= 113 3756
imp 11657 89
all 11658
imp 11659 89
= 128 3476
imp 11661 89
all 11662
imp 11663 89
= 3477 5
imp 11665 89
all 11666
imp 11667 89
imp 11668 800
imp 11664 11669
spec 7394 11386 7395
spec 11670 5 11671
+ 17 399
= 11673 11386
spec 11658 399 2089
spec 6190 399 6191
mp 11674 11675 11676
intro 11677
mp 11660 11672 11678
mp 11656 11679 2089
mp 117 11652 11680
= 2031 2206
imp 11682 89
all 11683
imp 11684 89
+ 2211 270
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 10719 289
imp 2201 11694
all 11695
all 11696
imp 11697 89
imp 11693 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
spec 11704 1 2089
imp 877 11558
imp 1055 11708
all 11709
all 11710
imp 11711 89
imp 11544 11712
imp 11713 89
spec 11524 17 2089
mp 11544 2089 2089
= 399 10624
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 10622 11721
imp 11722 89
= 127 10624
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 10622 11728
imp 11729 89
imp 11723 11730
imp 5133 11731
= 399 837
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 835 11737
imp 11738 89
imp 11625 11739
imp 2201 11740
all 11741
spec 11742 5 2089
spec 11732 1 11743
mp 1055 11744 2089
* 314 868
s 11746
= 7 11747
imp 11748 89
all 11749
imp 11750 89
* 1 11747
+ 11752 5
= 1292 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11751 11758
imp 11759 89
imp 11760 11723
imp 5133 11761
imp 10719 11625
imp 2201 11763
all 11764
spec 11765 5 2089
spec 11762 1 11766
mp 1055 11767 2089
mp 877 11768 2089
mp 11551 11745 11769
intro 11770
intro 11771
gen 11772
gen 11773
mp 11711 11716 11774
intro 11775
mp 11714 11715 11776
intro 11777
mp 11526 11707 11778
intro 11779
intro 11780
mp 11562 2089 2089
intro 11782
intro 11783
mp 11564 2089 11784
intro 11785
dne 11786
mp 11562 11781 11787
intro 11788
intro 11716
intro 11790
mp 11564 2089 11791
intro 11792
dne 11793
mp 11544 11789 11794
intro 11795
mp 11565 11796 2089
mp 11706 2089 11797
intro 11798
gen 11799
mp 11567 11681 11800
intro 11801
dne 11802
mp 11529 2089 11803
intro 11804
gen 11805
mp 11434 11516 11806
intro 11807
dne 11808
intro 11809
mp 11391 2089 2089
intro 11811
intro 11812
mp 11393 2089 11813
intro 11814
dne 11815
mp 11391 11810 11816
intro 11817
mp 11385 2089 2089
intro 11819
intro 11820
mp 11393 2089 11821
intro 11822
dne 11823
mp 11385 11818 11824
intro 11825
mp 11394 2089 2089
intro 11827
intro 11828
mp 11396 2089 11829
intro 11830
dne 11831
mp 11394 11826 11832
intro 11833
mp 379 2089 2089
intro 11835
intro 11836
mp 11396 2089 11837
intro 11838
dne 11839
mp 379 11834 11840
intro 11841
mp 11397 11842 2089
mp 11428 2089 11843
intro 11844
gen 11845
mp 11399 11415 11846
intro 11847
dne 11848
gen 11849
gen 11850
gen 11851
gen 11852
mp 861 11382 11853
intro 11854
imp 844 11558
imp 6150 11856
all 11857
all 11858
imp 11859 89
all 11860
imp 11861 89
imp 347 11862
all 11863
= 25 17
imp 11865 89
all 11866
imp 11867 89
spec 11863 5 2089
spec 92 5 2089
mp 11868 11869 11870
intro 11871
= 169 316
imp 11873 89
all 11874
imp 11875 89
imp 11876 11856
all 11877
all 11878
imp 11879 89
all 11880
imp 11881 89
imp 594 11882
imp 11863 11883
all 11884
= 2 17
imp 11886 89
all 11887
imp 11888 89
imp 398 816
all 11890
all 11891
imp 11892 89
all 11893
imp 11894 89
imp 11889 11895
ind 11863
= 0 282
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 280 11902
imp 11903 89
imp 10354 11904
imp 398 11905
all 11906
all 11907
spec 11893 0 2089
= 315 0
imp 11910 89
all 11911
imp 11912 89
imp 97 5997
imp 11913 11914
spec 7440 0 7441
spec 11915 5 11916
mp 398 11917 2089
spec 97 5 2089
mp 11889 11918 11919
mp 7426 7427 11920
intro 11921
dne 11922
intro 11923
intro 11924
gen 11925
gen 11926
mp 11908 11909 11927
intro 11928
intro 11929
mp 11896 11897 11930
mp 347 2089 2089
= 169 729
imp 11933 89
all 11934
imp 11935 89
imp 877 705
imp 11936 11937
all 11938
all 11939
imp 11940 89
all 11941
imp 11942 89
imp 10631 89
all 11944
imp 844 89
all 11946
imp 11947 89
= 868 282
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 280 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
all 11958
spec 515 399 2089
spec 11959 127 11960
spec 11948 5 11961
imp 10696 11632
imp 937 11963
all 11964
all 11965
imp 11966 89
all 11967
imp 11968 89
* 316 399
s 11970
= 169 11971
imp 11972 89
all 11973
imp 11974 89
* 1 11971
+ 11976 17
= 5 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11975 11982
imp 11983 89
imp 11739 11632
imp 274 11985
all 11986
all 11987
imp 11988 89
imp 11984 11989
imp 11990 89
imp 11991 89
all 11992
= 59 270
imp 11994 89
all 11995
imp 11996 89
imp 1339 11997
imp 379 11998
all 11999
* 729 270
s 12001
= 169 12002
imp 12003 89
all 12004
imp 12005 89
* 1 12002
+ 12007 17
= 5 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12006 12013
imp 12014 89
= 270 870
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 867 12020
imp 12021 89
= 112 870
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 867 12027
imp 12028 89
imp 12022 12029
imp 1055 12030
all 12031
all 12032
imp 12033 89
imp 12015 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 1339 12039
imp 12000 12040
imp 1269 12041
= 59 689
imp 12043 89
all 12044
imp 12045 89
imp 347 12046
imp 379 12047
all 12048
= 5 11213
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 11212 12054
imp 12055 89
= 689 10689
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 10687 12061
imp 12062 89
= 112 10689
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 10687 12068
imp 12069 89
imp 12063 12070
imp 682 12071
all 12072
all 12073
imp 12074 89
imp 12056 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 2030 12080
imp 12049 12081
imp 1932 12082
all 12083
= 290 691
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 688 12089
imp 12090 89
imp 12091 705
imp 682 12092
all 12093
all 12094
imp 12095 89
imp 678 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 347 12101
imp 671 12102
imp 664 12103
all 12104
all 12105
spec 721 5 2089
spec 12106 112 12107
spec 12084 17 12108
spec 12042 1 12109
mp 539 12110 2089
imp 2235 11997
imp 379 12112
spec 12113 1 2089
mp 379 12114 2089
= 128 270
imp 12116 89
all 12117
imp 12118 89
imp 7347 108
imp 3750 12120
spec 125 1 2089
spec 124 112 12122
spec 12121 399 12123
mp 543 12124 2089
mp 12119 12125 2089
mp 2030 12115 12126
intro 12127
intro 12128
gen 12129
mp 550 12111 12130
= 2152 127
imp 12132 89
all 12133
imp 12134 89
imp 9806 108
imp 10836 12136
spec 124 270 12122
spec 12137 112 12138
* 316 689
s 12140
= 7 12141
imp 12142 89
all 12143
imp 12144 89
* 1 12141
+ 12146 5
= 290 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12145 12152
imp 12153 89
imp 12154 1876
imp 877 2439
all 12156
imp 11201 2572
all 12158
all 12159
spec 726 270 2089
spec 12160 399 12161
spec 12157 17 12162
spec 12155 1 12163
mp 10631 12164 2089
mp 2235 12139 12165
mp 12135 12166 2089
mp 543 12131 12167
imp 10719 12029
imp 8133 12169
all 12170
all 12171
imp 12172 89
all 12173
imp 12174 89
spec 12173 1 2089
= 5 399
imp 12177 89
= 315 689
imp 12179 89
all 12180
imp 12181 89
= 270 11314
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 11313 12187
imp 12188 89
= 127 11314
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 11313 12194
imp 12195 89
imp 12189 12196
imp 12182 12197
= 399 10689
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 10687 12203
imp 12204 89
imp 12063 12205
imp 1208 12206
all 12207
spec 12208 5 2089
spec 12198 1 12209
mp 274 12210 2089
* 314 1292
s 12212
= 7 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 5
= 1959 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12226 12189
imp 12182 12227
imp 10743 12063
imp 1208 12229
all 12230
spec 12231 5 2089
spec 12228 1 12232
mp 274 12233 2089
mp 10696 12234 2089
mp 11739 12211 12235
intro 12236
spec 10838 399 10839
spec 10845 399 10846
mp 937 12239 2089
mp 1909 12238 12240
mp 12178 12241 2089
mp 274 12237 12242
mp 11632 2089 12243
intro 12244
* 6 290
s 12246
= 169 12247
imp 12248 89
all 12249
imp 12250 89
* 1 12247
+ 12252 17
= 127 12253
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12251 12258
imp 12259 89
subst 1487 5 399 2089 2741
* 933 868
s 12262
= 7 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 5
= 1292 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
* 1741 290
s 12277
= 7 12278
imp 12279 89
all 12280
imp 12281 89
* 1 12278
+ 12283 5
= 127 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12282 12289
imp 12290 89
= 728 12263
imp 12292 89
all 12293
imp 12294 89
+ 12268 127
= 1292 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12295 12301
imp 12302 89
* 1741 1292
s 12304
= 1340 12305
imp 12306 89
all 12307
imp 12308 89
* 1 12305
+ 12310 399
= 1959 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 12309 12316
imp 12317 89
= 7 12305
imp 12319 89
all 12320
imp 12321 89
+ 12310 5
= 1959 12323
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 12322 12328
imp 12329 89
imp 12330 3019
imp 12318 12331
* 1743 1959
s 12333
= 169 12334
imp 12335 89
all 12336
imp 12337 89
* 1 12334
+ 12339 17
= 1721 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12338 12345
imp 12346 89
= 7 12334
imp 12348 89
all 12349
imp 12350 89
+ 12339 5
= 1721 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 12351 12357
imp 12358 89
imp 12359 104
imp 12347 12360
all 12361
* 314 1721
s 12363
= 169 12364
imp 12365 89
all 12366
imp 12367 89
* 1 12364
+ 12369 17
= 1800 12370
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 12368 12375
imp 12376 89
= 7 12364
imp 12378 89
all 12379
imp 12380 89
+ 12369 5
= 1800 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12381 12387
imp 12388 89
imp 12389 104
imp 12377 12390
all 12391
all 12392
= 2368 633
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 631 12398
imp 12399 89
= 2368 782
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 781 12405
imp 12406 89
imp 12407 104
imp 12400 12408
all 12409
all 12410
all 12411
spec 795 868 2089
spec 12412 290 12413
spec 12393 399 12414
spec 12362 112 12415
spec 12332 1 12416
mp 12303 12417 2089
mp 12276 12418 2089
subst 12291 112 1 12419 2089
intro 12420
* 6 1292
s 12422
= 169 12423
imp 12424 89
all 12425
imp 12426 89
* 1 12423
+ 12428 17
= 1959 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12427 12434
imp 12435 89
refl 399
law 12437
subst 6480 399 5 12261 12438
subst 12436 5 399 12439 2089
mp 12276 12421 12440
subst 12260 399 5 12261 12441
mp 11632 2089 12442
intro 12443
mp 12178 12245 12444
intro 12445
dne 12446
intro 12447
intro 12448
gen 12449
gen 12450
mp 11966 12176 12451
intro 12452
intro 12453
mp 11988 2089 2089
intro 12455
intro 12456
mp 11990 2089 12457
intro 12458
dne 12459
mp 11988 12454 12460
intro 12461
mp 11984 2089 2089
intro 12463
intro 12464
mp 11990 2089 12465
intro 12466
dne 12467
mp 11984 12462 12468
intro 12469
mp 11991 12470 2089
mp 12175 2089 12471
intro 12472
gen 12473
mp 11993 12168 12474
intro 12475
dne 12476
mp 11969 2089 12477
intro 12478
gen 12479
mp 11945 11962 12480
intro 12481
dne 12482
mp 11943 2089 12483
intro 12484
gen 12485
mp 11861 11932 12486
intro 12487
dne 12488
intro 12489
= 25 168
imp 12491 89
all 12492
imp 12493 89
imp 186 108
imp 12494 12495
spec 124 193 12122
spec 12496 17 12497
spec 102 1 2089
mp 102 12498 12499
mp 594 12500 2089
mp 347 12490 12501
intro 12502
intro 12503
gen 12504
mp 11885 11931 12505
mp 11864 11872 12506
intro 12507
intro 12508
intro 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 829 11855 12514
intro 12515
+ 641 5
= 12517 399
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 781 12522
imp 12523 89
+ 641 17
= 12525 399
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 631 12530
imp 12531 89
= 315 11971
imp 12533 89
all 12534
imp 12535 89
* 11971 1
+ 12537 112
= 12538 270
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12536 12543
imp 12544 89
= 7 11971
imp 12546 89
all 12547
imp 12548 89
+ 12537 5
= 12550 270
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
imp 12557 1527
imp 12545 12558
* 12002 1
+ 12560 17
= 12561 689
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12006 12566
imp 12567 89
= 7 12002
imp 12569 89
all 12570
imp 12571 89
+ 12560 5
= 12573 689
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12572 12578
imp 12579 89
imp 12580 104
imp 12568 12581
all 12582
= 752 290
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 751 12588
imp 12589 89
= 484 290
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 482 12595
imp 12596 89
imp 12597 104
imp 12590 12598
all 12599
all 12600
spec 771 127 2089
spec 12601 275 12602
spec 12583 5 12603
spec 12559 1 12604
+ 11976 5
= 270 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12549 12611
imp 12612 89
imp 12613 12557
* 684 1
+ 12615 5
= 12616 689
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 688 12621
imp 12622 89
imp 698 12623
all 12624
= 290 282
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 280 12630
imp 12631 89
= 498 290
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 280 12637
imp 12638 89
imp 12632 12639
all 12640
all 12641
spec 776 127 2089
spec 12642 112 12643
spec 12625 17 12644
spec 12614 5 12645
mp 640 12646 2089
mp 12532 12605 12647
spec 12614 1 12645
mp 789 12649 2089
mp 12524 12648 12650
intro 12651
intro 12652
gen 12653
gen 12654
gen 12655
gen 12656
gen 12657
mp 796 12516 12658
intro 12659
mp 280 2089 2089
intro 12661
intro 12662
mp 288 2089 12663
intro 12664
dne 12665
mp 280 2089 12666
mp 286 2089 2089
intro 12668
intro 12669
mp 288 2089 12670
intro 12671
dne 12672
spec 12527 1 2089
* 599 5
+ 12675 17
= 12676 1
subst 6452 127 282 2089 6860
= 12676 42
= 641 632
spec 66 276 2089
spec 12680 1 12681
refl 498
law 12683
subst 12679 497 281 12682 12684
subst 12677 282 127 12678 12685
mp 499 12674 12686
intro 12687
mp 12529 2089 12688
intro 12689
gen 12690
mp 285 12673 12691
intro 12692
dne 12693
mp 502 12667 12694
intro 12695
intro 12696
gen 12697
gen 12698
gen 12699
gen 12700
mp 777 12660 12701
intro 12702
imp 738 89
all 12704
+ 317 17
= 734 12706
= 6846 6189
imp 12708 5105
spec 6852 17 6853
spec 12709 317 12710
+ 9617 127
= 12712 1
= 270 1
* 729 1
+ 12715 112
+ 9617 112
= 12716 12717
imp 347 1527
imp 121 12719
spec 214 5 2089
spec 12720 1 12721
= 315 729
imp 12723 89
all 12724
imp 12725 89
= 728 933
imp 12727 89
all 12728
imp 12729 89
+ 1059 112
= 12731 270
+ 12715 127
= 12733 270
imp 12734 204
imp 12732 12735
imp 12730 12736
= 1340 1741
imp 12738 89
all 12739
imp 12740 89
+ 1212 127
= 12742 689
* 933 1
+ 12744 399
= 12745 689
imp 12746 204
imp 12743 12747
imp 12741 12748
all 12749
= 2031 1743
imp 12751 89
all 12752
imp 12753 89
+ 2205 399
= 12755 290
* 1741 1
+ 12757 17
= 12758 290
imp 12759 204
imp 12756 12760
imp 12754 12761
all 12762
all 12763
= 728 2440
imp 12765 89
all 12766
imp 12767 89
+ 1744 112
= 12769 868
* 1743 1
+ 12771 17
= 12772 868
imp 12773 204
imp 12770 12774
imp 12768 12775
all 12776
all 12777
all 12778
all 6781
spec 746 399 2089
spec 12780 127 12781
spec 12779 17 12782
spec 12764 112 12783
spec 12750 1 12784
spec 12737 5 12785
mp 12726 12786 2089
mp 738 12787 2089
mp 735 12788 2089
mp 108 12722 12789
= 1340 933
imp 12791 89
all 12792
imp 12793 89
= 12712 270
= 12716 270
imp 12796 347
imp 12795 12797
imp 12794 12798
= 2031 1741
imp 12800 89
all 12801
imp 12802 89
+ 1212 399
= 12804 689
+ 12744 127
= 12806 689
imp 12807 204
imp 12805 12808
imp 12803 12809
all 12810
= 1742 1743
imp 12812 89
all 12813
imp 12814 89
+ 2205 270
= 12816 290
imp 12817 12760
imp 12815 12818
all 12819
all 12820
spec 12779 112 12782
spec 12821 17 12822
spec 12811 5 12823
spec 12799 1 12824
mp 733 12825 2089
mp 735 12826 2089
mp 738 12827 2089
mp 204 12790 12828
subst 1487 5 1 12829 2741
subst 4662 1 5 12830 4664
refl 12706
law 12832
subst 12718 5 1 12831 12833
= 1 12731
refl 737
law 12836
subst 12835 737 399 2089 12837
subst 12714 737 12706 12834 12838
subst 12713 399 12706 12839 2089
mp 12707 12711 12840
mp 5084 2089 12841
intro 12842
gen 12843
mp 12705 2089 12844
intro 12845
dne 12846
mp 37 2089 12847
intro 12848
gen 12849
mp 755 2089 12850
intro 12851
dne 12852
intro 12853
mp 763 2089 2089
intro 12855
intro 12856
mp 765 2089 12857
intro 12858
dne 12859
mp 763 12854 12860
intro 12861
mp 482 2089 2089
intro 12863
intro 12864
mp 765 2089 12865
intro 12866
dne 12867
mp 482 12862 12868
intro 12869
mp 766 12870 2089
intro 12871
mp 756 2089 2089
intro 12873
intro 12874
mp 758 2089 12875
intro 12876
dne 12877
mp 756 12872 12878
intro 12879
intro 7128
intro 12881
mp 758 2089 12882
intro 12883
dne 12884
mp 751 12880 12885
intro 12886
mp 759 12887 2089
intro 12888
intro 12889
gen 12890
gen 12891
gen 12892
gen 12893
mp 772 12703 12894
intro 12895
s 12712
+ 12897 1
= 12898 12712
imp 12899 89
all 12900
imp 12901 89
spec 181 734 2089
+ 12731 1
= 12904 12712
imp 12905 89
all 12906
imp 12907 89
= 12898 12731
imp 12909 89
all 12910
imp 12911 89
+ 9965 399
s 12913
+ 12914 1
* 933 17
+ 12916 127
= 12915 12917
imp 12918 89
all 12919
imp 12920 89
+ 12917 1
= 12922 5
imp 12923 89
all 12924
imp 12925 89
= 12915 5
imp 12927 89
all 12928
imp 12929 89
imp 12926 12930
imp 12921 12931
* 1741 127
+ 12933 270
s 12934
+ 12935 1
= 12936 17
imp 12937 89
all 12938
imp 12939 89
= 12936 5
imp 12941 89
all 12942
imp 12943 89
imp 108 12944
imp 12940 12945
all 12946
s 734
spec 125 12948 2089
spec 12947 737 12949
spec 12932 734 12950
+ 9617 729
+ 12952 1
= 12953 12731
imp 12954 89
all 12955
imp 12956 89
= 12898 12952
imp 12958 89
all 12959
imp 12960 89
+ 9965 933
= 12915 12962
imp 12963 89
all 12964
imp 12965 89
+ 12962 1
= 12967 5
imp 12968 89
all 12969
imp 12970 89
imp 12971 12930
imp 12966 12972
+ 317 316
spec 12947 12974 12949
spec 12973 737 12975
+ 9617 316
+ 12977 1
= 12978 12952
imp 12979 89
all 12980
imp 12981 89
= 12898 12977
imp 12983 89
all 12984
imp 12985 89
+ 9965 729
= 12915 12987
imp 12988 89
all 12989
imp 12990 89
+ 12987 1
= 12992 5
imp 12993 89
all 12994
imp 12995 89
imp 12996 12930
imp 12991 12997
+ 317 314
spec 12947 12999 12949
spec 12998 12974 13000
= 12948 12999
= 12897 1
imp 13003 12930
spec 110 12948 2089
spec 13004 12999 13005
= 1 12977
addS 317 112
law 13008
refl 12999
law 13010
subst 13007 12999 12948 13009 13011
mp 13002 13006 13012
mp 12986 13001 13013
+ 9617 1
= 13015 9617
imp 13016 89
all 13017
imp 13018 89
+ 9965 1
= 13020 9965
imp 13021 89
all 13022
imp 13023 89
+ 9965 5
= 12992 13025
imp 13026 89
all 13027
imp 13028 89
imp 5933 13029
imp 13024 13030
+ 12933 1
= 13032 12933
imp 13033 89
all 13034
imp 13035 89
+ 12933 17
+ 13037 1
+ 12933 5
= 13038 13039
imp 13040 89
all 13041
imp 13042 89
imp 108 13043
imp 13036 13044
all 13045
+ 11015 1
= 13047 112
imp 13048 89
all 13049
imp 13050 89
+ 11015 17
+ 13052 1
= 13053 135
imp 13054 89
all 13055
imp 13056 89
imp 108 13057
imp 13051 13058
all 13059
all 13060
spec 144 317 2089
spec 13061 317 13062
spec 13046 314 13063
spec 13031 316 13064
spec 92 317 2089
mp 13019 13065 13066
mp 733 13067 2089
mp 12982 13014 13068
mp 12961 12976 13069
+ 1059 1
= 13071 12731
imp 13072 89
all 13073
imp 13074 89
= 12953 1059
imp 13076 89
all 13077
imp 13078 89
= 12967 12916
imp 13080 89
all 13081
imp 13082 89
+ 12916 1
= 13084 5
imp 13085 89
all 13086
imp 13087 89
imp 13088 12971
imp 13083 13089
+ 12933 1741
+ 13091 1
= 13092 17
imp 13093 89
all 13094
imp 13095 89
= 13092 5
imp 13097 89
all 13098
imp 13099 89
imp 108 13100
imp 13096 13101
all 13102
spec 125 12974 2089
spec 13103 736 13104
spec 13090 737 13105
* 729 168
+ 13107 1
= 13108 1059
imp 13109 89
all 13110
imp 13111 89
= 12953 13107
imp 13113 89
all 13114
imp 13115 89
* 933 314
= 12967 13117
imp 13118 89
all 13119
imp 13120 89
+ 13117 1
= 13122 5
imp 13123 89
all 13124
imp 13125 89
imp 13126 12971
imp 13121 13127
* 316 6
spec 13103 13129 13104
spec 13128 736 13130
= 12974 13129
= 12952 1
imp 13133 12971
spec 110 12974 2089
spec 13134 13129 13135
= 1 13107
mulS 316 5
law 13138
refl 13129
law 13140
subst 13137 13129 12974 13139 13141
mp 13132 13136 13142
mp 13116 13131 13143
= 13122 1212
imp 13145 89
all 13146
imp 13147 89
imp 5997 13148
imp 9964 13149
= 1742 1741
imp 13151 89
all 13152
imp 13153 89
* 1741 17
+ 13155 1
= 13156 2205
imp 13157 89
all 13158
imp 13159 89
imp 108 13160
imp 13154 13161
all 13162
= 1877 112
imp 13164 89
all 13165
imp 13166 89
* 1743 17
+ 13168 1
= 13169 148
imp 13170 89
all 13171
imp 13172 89
imp 108 13173
imp 13167 13174
all 13175
all 13176
spec 157 316 2089
spec 13177 316 13178
spec 13163 6 13179
spec 13150 1 13180
mp 9960 13181 9998
mp 186 13182 2089
mp 13112 13144 13183
mp 13079 13106 13184
= 737 737
spec 13073 17 2089
mp 13186 13187 12837
intro 13188
mp 13075 13185 13189
mp 12957 13070 13190
mp 12912 12951 13191
= 737 734
= 12731 1
imp 13194 12926
spec 110 737 2089
spec 13195 734 13196
= 1 12712
refl 734
law 13199
subst 13198 734 399 2089 13200
subst 13194 399 734 13201 2089
mp 13193 13197 13202
mp 12908 13192 13203
mp 12902 12903 13204
intro 13205
mp 186 13206 6010
intro 13207
dne 13208
intro 13209
intro 13210
intro 13211
gen 13212
gen 13213
gen 13214
gen 13215
gen 13216
gen 13217
mp 747 12896 13218
intro 13219
+ 5 281
= 13221 127
spec 3748 281 2089
* 5 599
+ 17 13224
= 13225 1
spec 2099 281 2100
subst 13226 282 127 12678 13227
mp 13222 13223 13228
intro 13229
mp 3750 2089 13230
intro 13231
gen 13232
mp 285 12673 13233
intro 13234
dne 13235
intro 13236
gen 13237
gen 13238
gen 13239
gen 13240
mp 727 13220 13241
intro 13242
s 6805
* 13244 1
* 11971 17
s 13246
= 13245 13247
imp 13248 89
all 13249
imp 13250 89
imp 1543 13251
all 13252
imp 13253 89
all 13254
imp 204 547
imp 379 13256
all 13257
* 6 270
s 13259
* 13260 1
* 10618 17
s 13262
= 13261 13263
imp 13264 89
all 13265
imp 13266 89
imp 594 13267
all 13268
imp 13269 89
all 13270
imp 13271 89
imp 13258 13272
imp 539 13273
spec 613 17 2089
spec 13274 5 13275
mp 664 13276 2089
mp 671 13277 2089
+ 11976 112
= 5 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 12536 13284
imp 13285 89
imp 844 11632
imp 274 13287
all 13288
all 13289
imp 13290 89
imp 13286 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
s 12675
* 598 399
+ 13298 17
* 13297 13299
+ 399 13300
= 13301 633
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 631 13306
imp 13307 89
* 12002 112
s 13309
* 12001 689
+ 13311 127
* 13310 13312
+ 689 13313
= 13314 691
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 688 13319
imp 13320 89
imp 698 13321
imp 682 13322
all 13323
all 13324
imp 13325 89
imp 13308 13326
imp 13327 89
s 497
* 275 127
+ 13330 5
* 13329 13331
+ 127 13332
spec 13294 13333 2089
= 25 598
imp 13335 89
all 13336
imp 13337 89
imp 121 10844
spec 175 5 2089
spec 13339 275 13340
= 128 598
imp 13342 89
all 13343
imp 13344 89
imp 7347 121
imp 4461 13346
spec 5623 112 5624
spec 13347 275 13348
mp 2076 13349 2089
+ 10520 1
= 13351 598
imp 13352 89
all 13353
imp 13354 89
= 128 10520
imp 13356 89
all 13357
imp 13358 89
* 51 399
= 1283 13360
imp 13361 89
all 13362
imp 13363 89
+ 13360 1
= 13365 5
imp 13366 89
all 13367
imp 13368 89
imp 13369 7347
imp 13364 13370
imp 108 5443
imp 1903 13372
all 13373
spec 125 112 2089
spec 13374 10092 13375
spec 13371 275 13376
= 112 10092
spec 7367 10092 7368
= 1 10520
spec 56 112 2089
refl 10092
law 13382
subst 13380 10092 112 13381 13383
mp 13378 13379 13384
mp 13359 13377 13385
= 13365 317
imp 13387 89
all 13388
imp 13389 89
imp 7347 13390
imp 6690 13391
= 243 729
imp 13393 89
all 13394
imp 13395 89
+ 9703 1
= 13397 1059
imp 13398 89
all 13399
imp 13400 89
imp 108 13401
imp 13396 13402
all 13403
= 13397 148
imp 13405 89
all 13406
imp 13407 89
imp 108 13408
imp 664 13409
all 13410
all 13411
spec 157 51 2089
spec 13412 168 13413
spec 13404 112 13414
spec 13392 112 13415
spec 435 17 2089
mp 6686 13416 13417
mp 4175 13418 4430
mp 13355 13386 13419
mp 13345 13350 13420
mp 13338 13341 13421
mp 631 2089 13422
* 1 13331
+ 13424 127
* 13425 276
+ 13426 5
= 13333 13427
spec 13303 13425 2089
s 641
* 13430 13299
+ 399 13431
* 1 13299
+ 13433 399
* 13434 599
+ 13435 17
= 13432 13436
s 12537
* 11970 270
+ 13439 5
* 13438 13440
+ 270 13441
* 1 13440
+ 13443 270
* 13444 11971
+ 13445 5
= 13442 13446
all 13447
s 12560
* 12001 17
+ 13450 5
* 13449 13451
+ 17 13452
* 1 13451
+ 13454 17
* 13455 12002
+ 13456 5
= 13453 13457
all 13458
all 13459
spec 626 275 2089
spec 13460 127 13461
spec 13448 5 13462
spec 13437 1 13463
mp 13428 13429 13464
intro 13465
mp 13305 13423 13466
intro 13467
mp 13308 2089 13468
= 12615 13313
imp 13470 89
all 13471
imp 13472 89
* 11176 1
= 13474 5
imp 13475 89
all 13476
imp 13477 89
= 3512 11213
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 11212 13483
imp 13484 89
imp 13478 13485
imp 11220 13486
+ 13439 112
* 13247 13488
= 169 11222
imp 13490 89
all 13491
imp 13492 89
+ 11227 17
= 868 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
* 11222 1
= 13502 5
imp 13503 89
all 13504
imp 13505 89
= 3534 13494
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13493 13511
imp 13512 89
imp 13506 13513
imp 13501 13514
all 13515
= 169 11747
imp 13517 89
all 13518
imp 13519 89
+ 11752 17
= 1292 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
* 11747 1
= 13529 5
imp 13530 89
all 13531
imp 13532 89
+ 1292 5
= 13534 13521
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13520 13539
imp 13540 89
imp 13533 13541
imp 13528 13542
all 13543
all 13544
= 1959 633
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 631 13550
imp 13551 89
+ 1959 5
= 13553 633
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 631 13558
imp 13559 89
imp 645 13560
imp 13552 13561
all 13562
all 13563
all 13564
spec 659 270 2089
spec 13565 399 13566
spec 13545 5 13567
spec 13516 1 13568
spec 13487 13489 13569
mp 698 13570 2089
= 12615 13310
imp 13572 89
all 13573
imp 13574 89
* 933 689
s 13576
* 13577 127
s 13578
= 13474 13579
imp 13580 89
all 13581
imp 13582 89
* 13579 5
= 13474 13584
imp 13585 89
all 13586
imp 13587 89
imp 13583 13588
= 13502 17
imp 13590 89
all 13591
imp 13592 89
= 13502 69
imp 13594 89
all 13595
imp 13596 89
imp 13593 13597
all 13598
spec 456 13244 2089
spec 13599 13247 13600
spec 13589 13488 13601
* 6 689
s 13603
* 13604 1
= 13605 13579
imp 13606 89
all 13607
imp 13608 89
imp 1776 13609
spec 13610 5 2089
mp 682 13611 2089
mp 13575 13602 13612
mp 13473 13571 13613
intro 13614
intro 13615
gen 13616
gen 13617
mp 13325 13469 13618
intro 13619
mp 13328 13334 13620
intro 13621
mp 13296 2089 13622
intro 13623
gen 13624
mp 13255 13278 13625
intro 13626
dne 13627
intro 13628
intro 13629
intro 13630
gen 13631
gen 13632
gen 13633
gen 13634
mp 722 13243 13635
intro 13636
mp 631 2089 2089
intro 13638
intro 13639
mp 639 2089 13640
intro 13641
dne 13642
mp 631 2089 13643
mp 637 2089 2089
intro 13645
intro 13646
mp 639 2089 13647
intro 13648
dne 13649
+ 270 17
= 13651 13279
imp 13652 89
all 13653
imp 13654 89
= 12537 17
imp 13656 89
all 13657
+ 689 112
+ 12007 127
= 13659 13660
imp 13661 89
all 13662
imp 13663 89
* 8 11971
+ 13665 112
= 13651 13666
spec 13662 8 2089
* 18 12002
+ 13669 127
= 6189 13670
* 5 11971
+ 13672 112
= 1 689
refl 270
law 13675
subst 13674 270 13673 2089 13676
* 17 12002
+ 13678 127
+ 13679 1
= 13680 13670
* 12002 5
= 1 13682
refl 12537
law 13684
subst 13683 12537 17 2089 13685
subst 1468 17 12537 13686 4445
+ 13679 13682
= 13688 1
* 127 399
* 1 13690
* 5 13690
+ 400 112
+ 13692 13693
+ 5 13694
+ 6913 13695
+ 13691 13696
+ 1 13697
= 1 13670
= 13670 1
+ 13692 400
+ 5 13701
+ 6913 13702
+ 13691 13703
+ 1 13704
+ 13705 112
* 399 270
* 5 13707
* 17 13707
+ 13709 9507
+ 17 13710
+ 981 13711
+ 13708 13712
+ 5 13713
+ 13714 127
= 13715 1
+ 13704 112
+ 1 13717
+ 13713 127
+ 5 13719
= 13720 8
= 13719 1
+ 13703 112
+ 13691 13723
+ 13712 127
+ 13708 13725
+ 13708 1
= 13726 13727
= 13725 1
+ 13702 112
+ 6913 13730
+ 13711 127
+ 981 13732
= 13733 7658
= 13732 1
+ 13701 112
+ 5 13736
+ 13710 127
+ 17 13738
= 13739 25
+ 13710 1
+ 9507 1
+ 13709 13742
= 13741 13743
* 270 689
* 112 13745
+ 13746 5
+ 13747 1
+ 13746 8
= 13748 13749
all 13750
spec 23 13692 2089
spec 13751 400 13752
spec 13744 112 13753
refl 13737
law 13755
subst 13740 13736 13694 13754 13756
+ 13711 1
+ 17 13741
= 13758 13759
+ 112 8
= 159 13761
all 13762
spec 23 5 2089
spec 13763 13701 13764
spec 13760 112 13765
subst 13735 13737 13695 13757 13766
refl 13731
law 13768
subst 13734 13730 13695 13767 13769
+ 13712 1
+ 981 13758
= 13771 13772
+ 7663 5
+ 13774 1
+ 7663 8
= 13775 13776
all 13777
spec 23 6913 2089
spec 13778 13702 13779
spec 13773 112 13780
subst 13729 13731 13696 13770 13781
refl 13724
law 13783
subst 13728 13723 13696 13782 13784
+ 13713 1
+ 13708 13771
= 13786 13787
* 17 13745
+ 13789 5
+ 13790 1
+ 13789 8
= 13791 13792
all 13793
spec 23 13691 2089
spec 13794 13703 13795
spec 13788 112 13796
subst 13722 13724 13697 13785 13797
refl 13718
law 13799
subst 13721 13717 13697 13798 13800
+ 13714 1
+ 5 13786
= 13802 13803
spec 23 1 2089
spec 22 13704 13805
spec 13804 112 13806
subst 13716 13718 13698 13801 13807
= 13670 6846
= 13669 1
+ 13690 399
+ 51 13811
* 13 13812
+ 13707 270
+ 51 13814
* 7308 13815
= 13816 1
+ 13691 6913
+ 1 13818
+ 13819 13702
+ 13708 981
+ 5 13821
+ 13822 13711
= 13823 1
+ 13818 13702
+ 1 13825
+ 13821 13711
+ 5 13827
= 13828 8
+ 13821 1
+ 13708 7658
= 13830 13831
spec 13794 6913 13795
spec 13832 13702 13833
refl 13826
law 13835
subst 13829 13825 13704 13834 13836
+ 13822 1
+ 5 13830
= 13838 13839
spec 22 13818 13805
spec 13840 13702 13841
subst 13824 13826 13705 13837 13842
* 1 13812
* 5 13812
+ 13844 13845
* 5 13815
* 17 13815
+ 13847 13848
= 13849 1
+ 13819 13845
+ 13822 13848
= 13852 13838
= 13848 1
* 5 51
* 5 13811
+ 13855 13856
* 17 13814
+ 6193 13858
= 13859 1
+ 5 13856
+ 17 13858
= 13862 25
+ 13707 1
* 17 13864
+ 13709 70
= 13865 13866
* 112 8
+ 148 445
= 13868 13869
all 13870
spec 74 5 2089
spec 13871 13690 13872
spec 13867 399 13873
refl 13861
law 13875
subst 13863 13856 13701 13874 13876
+ 1 13858
= 13859 13878
refl 13857
law 13880
subst 13879 13855 5 8749 13881
subst 13860 13861 13702 13877 13882
* 17 243
+ 6193 70
= 13884 13885
spec 13871 51 13872
spec 13886 13811 13887
subst 13854 13857 13702 13883 13888
refl 13851
law 13890
subst 13853 13845 13702 13889 13891
+ 1 13848
= 13849 13893
= 13847 1
* 1 13811
+ 52 13896
* 5 13814
+ 13855 13898
= 13899 1
+ 1 13896
+ 5 13898
= 13902 8
* 5 13864
+ 13708 59
= 13904 13905
spec 74 1 2089
spec 73 13690 13907
spec 13906 399 13908
refl 13901
law 13910
subst 13903 13896 13818 13909 13911
+ 1 13898
= 13899 13913
spec 53 1 2089
refl 13897
law 13916
subst 13914 52 1 13915 13917
subst 13900 13901 13819 13912 13918
* 5 243
+ 13855 59
= 13920 13921
spec 73 51 13907
spec 13922 13811 13923
subst 13895 13897 13819 13919 13924
refl 13846
law 13926
subst 13894 13844 13819 13925 13927
subst 13850 13851 13820 13892 13928
* 7308 1
+ 59 70
= 13930 13931
spec 80 1 2089
spec 79 5 13933
spec 13932 13812 13934
subst 13817 13846 13820 13929 13935
subst 13817 13820 13705 13843 13936
* 13 11971
* 7308 12002
= 13939 13930
= 12002 1
+ 13811 51
+ 13814 51
= 13943 1
+ 51 399
+ 13690 13945
+ 13707 243
+ 51 13864
= 13947 13948
+ 13745 8
+ 13745 1
+ 5 13951
= 13950 13952
all 13953
spec 34 13690 2089
spec 13954 51 13955
spec 13949 399 13956
+ 13690 9064
+ 270 51
+ 13707 13959
= 13960 13864
+ 1 270
= 1899 13962
spec 15 399 2089
spec 13963 51 13964
refl 13958
law 13966
subst 13961 9064 13945 13965 13967
+ 13814 1
+ 13707 1899
= 13969 13970
+ 13745 5
+ 13972 1
= 13973 13950
all 13974
spec 23 13690 2089
spec 13975 399 13976
spec 13971 51 13977
subst 13944 13958 13946 13968 13978
subst 13944 13946 13812 13957 13979
s 13811
= 1 13943
+ 13811 0
s 13983
+ 13814 0
s 13985
= 13986 193
add0 13811
law 13988
refl 13984
law 13990
subst 13987 13983 13811 13989 13991
addS 13811 0
law 13993
subst 13944 13984 13981 13992 13994
refl 13942
law 13996
subst 13982 13942 13981 13995 13997
= 12002 193
= 12001 1
* 9050 399
* 13945 270
= 14002 1
+ 399 13690
spec 13963 13690 13964
+ 13360 13690
* 51 270
+ 14007 13707
+ 1 13707
= 14008 14009
spec 56 399 2089
refl 14006
law 14012
subst 14010 13360 399 14011 14013
* 13945 1
+ 55 3706
= 14015 14016
* 2095 1
+ 55 59
= 14018 14019
all 14020
spec 80 51 2089
spec 14021 127 14022
spec 14017 399 14023
subst 14003 14006 14004 14014 14024
subst 14003 14004 13811 14005 14025
= 12001 8807
= 729 1
= 1 9064
= 9064 1
+ 127 0
s 14031
= 8674 193
add0 127
law 14034
refl 14032
law 14036
subst 14033 14031 127 14035 14037
addS 127 0
law 14039
subst 14030 14032 316 14038 14040
refl 9062
law 14042
subst 14029 9062 316 14041 14043
subst 14028 9062 9050 9067 14044
refl 11970
law 14046
subst 14027 316 9050 14045 14047
subst 14000 14001 13811 14026 14048
refl 11971
law 14050
subst 13999 11970 13811 14049 14051
subst 13941 13981 13942 13998 14052
subst 13941 13942 13812 13980 14053
refl 13938
law 14055
subst 13940 11971 13812 14054 14056
= 13669 12007
spec 2099 1 2100
refl 13665
law 14060
subst 14058 8 13 14059 14061
subst 13810 13938 13813 14057 14062
subst 13810 13813 13705 13937 14063
refl 13666
law 14065
subst 13809 13665 13705 14064 14066
subst 13700 13706 13698 13808 14067
subst 13699 13666 13698 14068 14066
+ 13695 13819
+ 9507 127
+ 13709 14071
+ 17 14072
+ 14073 13822
= 14074 1
+ 6913 13694
+ 13691 14076
+ 1 14077
+ 5 14078
+ 981 14072
+ 13708 14080
+ 5 14081
+ 17 14082
= 14083 1
+ 5 14077
+ 1 14085
+ 17 14081
+ 5 14087
= 14088 8
= 14087 1
+ 5 14076
+ 13691 14091
+ 17 14080
+ 13708 14093
= 14094 13727
+ 17 7658
+ 981 25
= 14096 14097
+ 5 113
= 13761 14099
all 14100
spec 34 5 2089
spec 14101 6913 14102
spec 14098 13694 14103
refl 14092
law 14105
subst 14095 14091 13696 14104 14106
+ 17 13727
+ 13708 25
= 14108 14109
spec 14101 13691 14102
spec 14110 14076 14111
subst 14090 14092 13697 14107 14112
refl 14086
law 14114
subst 14089 14085 13697 14113 14115
spec 14101 1 14102
spec 32 14077 14117
subst 14084 14086 13698 14116 14118
+ 13694 13819
+ 5 14120
+ 14072 13822
+ 17 14122
= 14123 25
= 14122 1
+ 6913 13693
+ 13691 14126
+ 1 14127
+ 13692 14128
+ 981 14071
+ 13708 14130
+ 5 14131
+ 13709 14132
= 14133 1
+ 13692 14127
+ 1 14135
+ 13709 14131
+ 5 14137
= 14138 8
= 14137 1
+ 13692 14126
+ 13691 14141
+ 13709 14130
+ 13708 14143
= 14144 13727
+ 13709 7658
+ 13709 1
+ 981 14147
= 14146 14148
+ 13746 1
+ 5 14150
= 13749 14151
all 14152
spec 34 13692 2089
spec 14153 6913 14154
spec 14149 13693 14155
refl 14142
law 14157
subst 14145 14141 14076 14156 14158
+ 13709 13727
+ 13708 14147
= 14160 14161
spec 14153 13691 14154
spec 14162 14126 14163
subst 14140 14142 14077 14159 14164
refl 14136
law 14166
subst 14139 14135 14077 14165 14167
+ 13709 8
+ 5 14147
= 14169 14170
spec 14153 1 14154
spec 14171 14127 14172
subst 14134 14136 14078 14168 14173
+ 13693 13819
+ 13692 14175
+ 14071 13822
+ 13709 14177
= 14178 14147
= 14177 1
+ 6913 112
+ 13691 14181
+ 1 14182
+ 400 14183
+ 981 127
+ 13708 14185
+ 5 14186
+ 9507 14187
= 14188 1
+ 400 14182
+ 1 14190
+ 9507 14186
+ 5 14192
= 14193 8
= 14192 1
+ 400 14181
+ 13691 14196
+ 9507 14185
+ 13708 14198
= 14199 13727
+ 9507 7658
+ 981 13742
= 14201 14202
+ 10241 8
+ 10241 1
+ 5 14205
= 14204 14206
all 14207
spec 34 400 2089
spec 14208 6913 14209
spec 14203 112 14210
refl 14197
law 14212
subst 14200 14196 14126 14211 14213
+ 9507 13727
+ 13708 13742
= 14215 14216
spec 14208 13691 14209
spec 14217 14181 14218
subst 14195 14197 14127 14214 14219
refl 14191
law 14221
subst 14194 14190 14127 14220 14222
+ 9507 8
+ 5 13742
= 14224 14225
spec 14208 1 14209
spec 14226 14182 14227
subst 14189 14191 14128 14223 14228
+ 112 13819
+ 400 14230
+ 127 13822
+ 9507 14232
= 14233 13742
= 14232 1
+ 112 13818
+ 1 14236
+ 127 13821
+ 5 14238
= 14239 8
= 14238 1
+ 112 6913
+ 13691 14242
+ 127 981
+ 13708 14244
= 14245 13727
= 128 6846
spec 15 112 2089
spec 14247 6913 14248
refl 14243
law 14250
subst 14246 14242 14181 14249 14251
+ 127 13727
+ 13708 128
= 14253 14254
+ 399 8
+ 5 1283
= 14256 14257
all 14258
spec 34 112 2089
spec 14259 13691 14260
spec 14255 6913 14261
subst 14241 14243 14182 14252 14262
refl 14237
law 14264
subst 14240 14236 14182 14263 14265
spec 14259 1 14260
spec 9057 13818 14267
subst 14235 14237 14183 14266 14268
refl 14231
law 14270
subst 14234 14230 14183 14269 14271
+ 14071 1
+ 9507 128
= 14273 14274
+ 10241 5
+ 14276 1
= 14277 14204
all 14278
spec 23 400 2089
spec 14279 112 14280
spec 14275 13819 14281
subst 14180 14231 14184 14272 14282
subst 14180 14184 14128 14229 14283
refl 14176
law 14285
subst 14179 14175 14128 14284 14286
+ 14072 1
+ 13709 14273
= 14288 14289
spec 13751 13693 13752
spec 14290 13819 14291
subst 14125 14176 14129 14287 14292
subst 14125 14129 14078 14174 14293
refl 14121
law 14295
subst 14124 14120 14078 14294 14296
+ 14073 1
+ 17 14288
= 14298 14299
spec 13763 13694 13764
spec 14300 13819 14301
subst 14075 14121 14079 14297 14302
subst 14075 14079 13698 14119 14303
+ 13695 12537
+ 14073 13682
= 14306 14298
= 13682 1
* 13812 1
* 13815 5
= 14310 1
* 13811 1
+ 55 14312
* 13814 5
+ 255 14314
= 14315 1
+ 1 14312
+ 5 14314
= 14318 8
= 14314 1
* 13690 1
+ 14321 3706
* 13707 5
+ 14323 3570
= 14324 1
+ 13691 3706
+ 13708 3570
= 14327 13727
* 270 1
= 14329 8807
spec 66 399 2089
spec 14330 1 14331
refl 14326
law 14333
subst 14328 3706 6913 14332 14334
+ 1 3570
= 14324 14336
= 14323 1
* 127 6913
* 399 981
= 14340 1
* 8176 399
* 400 1
* 5 3706
= 14343 14344
spec 85 127 8936
spec 14345 399 14346
* 6213 399
* 5860 270
= 14349 8807
= 3706 6913
spec 66 127 2089
spec 14351 1 14352
refl 14348
law 14354
subst 14350 6213 8176 14353 14355
= 1 14349
* 3570 1
* 270 59
= 14358 14359
all 14360
spec 86 127 2089
spec 14361 1 14362
spec 8952 399 14363
subst 14357 14348 14339 14364 14355
subst 14341 14348 14342 14356 14365
subst 14341 14342 13691 14347 14366
* 127 3706
* 399 3570
= 14369 3706
refl 14368
law 14371
subst 14370 3706 6913 14332 14372
* 13707 1
* 399 14329
= 14374 14375
spec 14361 399 14362
spec 14376 1 14377
subst 14338 14368 14339 14373 14378
subst 14338 14339 13691 14367 14379
refl 14322
law 14381
subst 14337 14321 13691 14380 14382
subst 14325 14326 13818 14335 14383
* 13814 1
+ 14374 14329
= 14385 14386
* 13972 1
* 13745 1
+ 14389 59
= 14388 14390
all 14391
spec 80 13690 2089
spec 14392 399 14393
spec 14387 1 14394
subst 14320 14322 13818 14384 14395
refl 14317
law 14397
subst 14319 14312 13818 14396 14398
+ 1 14314
= 14315 14400
refl 14313
law 14402
subst 14401 55 1 7620 14403
subst 14316 14317 13819 14399 14404
* 13815 1
+ 55 14385
= 14406 14407
spec 14021 13811 14022
spec 14408 1 14409
subst 14311 14313 13819 14405 14410
= 13682 64
subst 14412 11971 13812 14054 13685
subst 14308 14309 13819 14411 14413
refl 14305
law 14415
subst 14307 12537 13819 14414 14416
+ 1 13682
= 13688 14418
= 13679 1
= 13679 6846
= 13678 1
= 13678 70
refl 13672
law 14424
subst 14423 11971 13812 14054 14425
subst 14422 13845 13702 13889 14426
refl 13673
law 14428
subst 14421 13672 13702 14427 14429
subst 14420 13730 13695 13767 14430
+ 13673 12537
refl 14432
law 14433
subst 14419 13673 13695 14431 14434
subst 13689 14305 14070 14417 14435
subst 13689 14070 13698 14304 14436
subst 13689 13698 13666 14069 14437
subst 13681 12537 17 13687 14438
subst 13671 13673 270 13677 14439
mp 13667 13668 14440
intro 14441
mp 13664 2089 14442
intro 14443
gen 14444
mp 13658 2089 14445
intro 14446
dne 14447
mp 13655 2089 14448
intro 14449
gen 14450
mp 636 13650 14451
intro 14452
dne 14453
mp 650 13644 14454
intro 14455
intro 14456
intro 14457
gen 14458
gen 14459
gen 14460
gen 14461
gen 14462
mp 660 13637 14463
intro 14464
* 318 1511
+ 112 14466
= 14467 1
* 1 1662
* 1 6083
* 112 112
* 17 14471
* 1 14472
+ 17 6083
+ 5 14474
+ 14473 14475
+ 14470 14476
+ 14469 14477
+ 64 14478
* 5 1511
+ 14480 112
* 14481 316
+ 14482 17
= 1 14483
= 14483 1
+ 14473 14474
+ 14470 14486
+ 14469 14487
+ 64 14488
+ 14489 5
* 5 10380
* 5 7621
* 127 127
* 112 14493
* 5 14494
+ 112 7621
+ 14495 14496
+ 14492 14497
+ 14491 14498
+ 6071 14499
+ 14500 17
= 14501 1
+ 14488 5
+ 64 14503
+ 14499 17
+ 6071 14505
= 14506 6082
= 14505 1
+ 14487 5
+ 14469 14509
+ 14498 17
+ 14491 14511
+ 14491 1
= 14512 14513
= 14511 1
+ 14486 5
+ 14470 14516
+ 14497 17
+ 14492 14518
+ 14492 1
= 14519 14520
= 14518 1
+ 14474 5
+ 14473 14523
+ 14496 17
+ 14495 14525
+ 14495 1
= 14526 14527
= 14525 1
+ 5 6083
+ 17 14530
+ 112 25
+ 17 113
= 14532 14533
spec 9058 5 9059
spec 14534 6083 14535
+ 6083 5
+ 17 14537
+ 7621 17
+ 112 14539
= 14540 113
+ 7621 1
+ 1 7621
= 14542 14543
spec 15 6083 2089
spec 14544 5 14545
refl 14538
law 14547
subst 14541 14537 14530 14546 14548
+ 14496 1
+ 112 14542
= 14550 14551
spec 9075 6083 9076
spec 14552 5 14553
subst 14529 14538 14531 14549 14554
subst 14529 14531 14475 14536 14555
refl 14524
law 14557
subst 14528 14523 14475 14556 14558
+ 14497 1
+ 14495 14550
= 14560 14561
* 399 399
* 127 14563
* 17 14564
+ 14565 5
+ 14566 1
+ 14565 8
= 14567 14568
all 14569
spec 23 14473 2089
spec 14570 14474 14571
spec 14562 5 14572
subst 14522 14524 14476 14559 14573
refl 14517
law 14575
subst 14521 14516 14476 14574 14576
+ 14498 1
+ 14492 14560
= 14578 14579
* 17 13690
+ 14581 5
+ 14582 1
+ 14581 8
= 14583 14584
all 14585
spec 23 14470 2089
spec 14586 14486 14587
spec 14580 5 14588
subst 14515 14517 14477 14577 14589
refl 14510
law 14591
subst 14514 14509 14477 14590 14592
+ 14499 1
+ 14491 14578
= 14594 14595
* 17 941
+ 14597 5
+ 14598 1
+ 14597 8
= 14599 14600
all 14601
spec 23 14469 2089
spec 14602 14487 14603
spec 14596 5 14604
subst 14508 14510 14478 14593 14605
refl 14504
law 14607
subst 14507 14503 14478 14606 14608
+ 14500 1
+ 6071 14594
= 14610 14611
+ 14537 1
+ 6083 8
= 14613 14614
all 14615
spec 23 64 2089
spec 14616 14488 14617
spec 14612 5 14618
subst 14502 14504 14479 14609 14619
= 14483 42
= 14482 1
+ 14470 17
+ 64 14623
* 14624 9001
+ 14492 112
+ 6071 14626
* 14627 9050
= 14628 1
+ 64 14469
+ 14630 14487
+ 6071 14491
+ 14632 1
+ 6071 14513
= 14633 14634
spec 14616 14469 14617
spec 14635 14487 14636
* 64 9001
* 14623 9001
+ 14638 14639
* 6071 9050
* 14626 9050
+ 14641 14642
= 14643 1
+ 14630 14639
+ 14632 14642
= 14646 14633
= 14642 1
+ 14470 14473
+ 14649 14474
+ 14492 14495
+ 14651 1
+ 14492 14527
= 14652 14653
spec 14586 14473 14587
spec 14654 14474 14655
* 14470 9001
* 17 9001
+ 14657 14658
* 14492 9050
* 112 9050
+ 14660 14661
= 14662 1
+ 14649 14658
+ 14651 14661
= 14665 14652
= 14661 1
+ 6193 6083
+ 6195 7621
= 14669 14543
refl 14668
law 14671
subst 14670 6193 17 6204 14672
spec 6211 112 6218
subst 14667 14668 14474 14673 14674
refl 14664
law 14676
subst 14666 14658 14474 14675 14677
+ 1 14661
= 14662 14679
= 14660 1
* 14470 51
* 14470 112
+ 14682 14683
* 14492 51
* 14492 127
+ 14685 14686
= 14687 1
+ 14470 14683
+ 14492 14686
= 14690 14520
= 14686 1
* 6083 112
* 1 14693
* 7621 127
* 5 14695
= 14696 59
* 7621 1
* 112 6213
= 14698 14699
all 8949
spec 86 17 2089
spec 14701 112 14702
spec 14700 112 14703
refl 14694
law 14705
subst 14697 14693 14472 14704 14706
* 14492 1
* 5 14698
= 14708 14709
spec 85 6083 8936
spec 14710 112 14711
subst 14692 14694 14473 14707 14712
refl 14689
law 14714
subst 14691 14683 14473 14713 14715
+ 1 14686
= 14687 14717
spec 53 14470 2089
refl 14684
law 14720
subst 14718 14682 14470 14719 14721
subst 14688 14689 14649 14716 14722
* 14492 243
+ 14685 14708
= 14724 14725
* 14581 8
* 14581 5
* 14581 1
+ 14728 14729
= 14727 14730
all 14731
spec 74 14470 2089
spec 14732 51 14733
spec 14726 112 14734
subst 14681 14684 14649 14723 14735
refl 14659
law 14737
subst 14680 14657 14649 14736 14738
subst 14663 14664 14650 14678 14739
* 14626 1
+ 14708 445
= 14741 14742
* 14582 1
+ 14729 59
= 14744 14745
all 14746
spec 80 14470 2089
spec 14747 17 14748
spec 14743 9001 14749
subst 14648 14659 14650 14740 14750
subst 14648 14650 14487 14656 14751
refl 14645
law 14753
subst 14647 14639 14487 14752 14754
+ 1 14642
= 14643 14756
= 14641 1
* 64 51
* 64 112
+ 14759 14760
* 6071 51
* 6071 127
+ 14762 14763
= 14764 1
+ 64 14760
+ 6071 14763
= 14767 6082
* 6071 1
* 5 70
= 14769 14770
spec 85 5 8936
spec 14771 112 14772
refl 14766
law 14774
subst 14768 14760 14469 14773 14775
+ 1 14763
= 14764 14777
spec 53 64 2089
refl 14761
law 14780
subst 14778 14759 64 14779 14781
subst 14765 14766 14630 14776 14782
* 6071 243
+ 14762 14769
= 14784 14785
* 6083 8
* 6083 5
* 6083 1
+ 14788 14789
= 14787 14790
all 14791
spec 74 64 2089
spec 14792 51 14793
spec 14786 112 14794
subst 14758 14761 14630 14783 14795
refl 14640
law 14797
subst 14757 14638 14630 14796 14798
subst 14644 14645 14631 14755 14799
* 14627 1
+ 14769 14741
= 14801 14802
* 14537 1
+ 14789 59
= 14804 14805
all 14806
spec 80 64 2089
spec 14807 14623 14808
spec 14803 9001 14809
subst 14629 14640 14631 14800 14810
subst 14629 14631 14489 14637 14811
* 14624 314
* 14627 316
= 14814 14801
spec 14247 51 14248
= 1 9062
= 9062 1
= 14032 193
add0 112
law 14820
refl 9030
law 14822
subst 14819 8781 112 14821 14823
addS 112 0
law 14825
subst 14818 9030 314 14824 14826
refl 9027
law 14828
subst 14817 9027 314 14827 14829
subst 6065 9027 9001 14816 14830
refl 14813
law 14832
subst 14815 314 9001 14831 14833
* 1 316
= 14482 14835
= 14481 1
+ 64 14470
+ 14838 17
+ 6071 14492
+ 14840 1
+ 6071 14520
= 14841 14842
spec 14616 14470 14617
spec 14843 17 14844
= 14481 6189
= 14480 1
* 1 14530
* 5 25
+ 6071 59
= 14849 14850
spec 73 5 13907
spec 14851 6083 14852
= 14480 59
= 1511 1
= 1511 42
spec 8940 17 8941
refl 616
law 14858
subst 14856 528 6083 14857 14859
subst 14855 14537 14530 14546 14860
refl 619
law 14862
subst 14854 616 14530 14861 14863
subst 14847 14848 14838 14853 14864
refl 620
law 14866
subst 14846 619 14838 14865 14867
subst 14837 14839 14624 14845 14868
refl 621
law 14870
subst 14836 620 14624 14869 14871
subst 14622 14813 14625 14834 14872
subst 14622 14625 14489 14812 14873
refl 622
law 14875
subst 14621 621 14489 14874 14876
subst 14485 14490 14479 14620 14877
subst 14484 622 14479 14878 14876
+ 14473 14530
+ 14470 14880
+ 14469 14881
+ 64 14882
+ 17 14883
+ 17 7621
+ 14495 14885
+ 14492 14886
+ 14491 14887
+ 6071 14888
+ 112 14889
= 14890 1
+ 17 14882
+ 64 14892
+ 112 14888
+ 6071 14894
= 14895 6082
= 14894 1
+ 17 14881
+ 14469 14898
+ 112 14887
+ 14491 14900
= 14901 14513
= 14900 1
+ 17 14880
+ 14470 14904
+ 112 14886
+ 14492 14906
= 14907 14520
= 14906 1
+ 14473 14531
+ 112 14885
+ 14495 14911
= 14912 14527
refl 14910
law 14914
subst 14913 14531 14475 14536 14915
+ 112 14527
+ 14495 113
= 14917 14918
spec 9058 14473 9059
spec 14919 14530 14920
subst 14909 14910 14476 14916 14921
refl 14905
law 14923
subst 14908 14904 14476 14922 14924
+ 112 14520
+ 14492 113
= 14926 14927
spec 9058 14470 9059
spec 14928 14880 14929
subst 14903 14905 14477 14925 14930
refl 14899
law 14932
subst 14902 14898 14477 14931 14933
+ 112 14513
+ 14491 113
= 14935 14936
spec 9058 14469 9059
spec 14937 14881 14938
subst 14897 14899 14478 14934 14939
refl 14893
law 14941
subst 14896 14892 14478 14940 14942
+ 112 6082
+ 6071 113
= 14944 14945
spec 9058 64 9059
spec 14946 14882 14947
subst 14891 14893 14479 14943 14948
= 14467 113
= 14466 1
+ 1 1086
+ 51 14952
* 14953 14530
+ 5 348
+ 51 14955
* 14956 14885
= 14957 1
+ 14469 14649
+ 64 14959
+ 14530 14960
+ 14491 14651
+ 6071 14962
+ 14885 14963
= 14964 1
+ 14473 6083
+ 14470 14966
+ 14469 14967
+ 64 14968
+ 5 14969
+ 14495 7621
+ 14492 14971
+ 14491 14972
+ 6071 14973
+ 17 14974
= 14975 1
+ 5 14968
+ 64 14977
+ 17 14973
+ 6071 14979
= 14980 6082
= 14979 1
+ 5 14967
+ 14469 14983
+ 17 14972
+ 14491 14985
= 14986 14513
= 14985 1
+ 5 14966
+ 14470 14989
+ 17 14971
+ 14492 14991
= 14992 14520
+ 17 14527
+ 14495 25
= 14994 14995
spec 14101 14473 14102
spec 14996 6083 14997
refl 14990
law 14999
subst 14993 14989 14880 14998 15000
+ 17 14520
+ 14492 25
= 15002 15003
spec 14101 14470 14102
spec 15004 14966 15005
subst 14988 14990 14881 15001 15006
refl 14984
law 15008
subst 14987 14983 14881 15007 15009
+ 17 14513
+ 14491 25
= 15011 15012
spec 14101 14469 14102
spec 15013 14967 15014
subst 14982 14984 14882 15010 15015
refl 14978
law 15017
subst 14981 14977 14882 15016 15018
+ 17 6082
+ 6071 25
= 15020 15021
spec 14101 64 14102
spec 15022 14968 15023
subst 14976 14978 14883 15019 15024
+ 6083 14960
+ 5 15026
+ 7621 14963
+ 17 15028
= 15029 25
= 15028 1
+ 6083 14959
+ 64 15032
+ 7621 14962
+ 6071 15034
= 15035 6082
= 15034 1
+ 6083 14649
+ 14469 15038
+ 7621 14651
+ 14491 15040
= 15041 14513
= 15040 1
+ 6083 14473
+ 14470 15044
+ 7621 14495
+ 14492 15046
= 15047 14520
spec 14544 14473 14545
refl 15045
law 15050
subst 15048 15044 14966 15049 15051
+ 7621 14520
+ 14492 14542
= 15053 15054
+ 13690 8
+ 13690 1
+ 5 15057
= 15056 15058
all 15059
spec 34 6083 2089
spec 15060 14470 15061
spec 15055 14473 15062
subst 15043 15045 14967 15052 15063
refl 15039
law 15065
subst 15042 15038 14967 15064 15066
+ 7621 14513
+ 14491 14542
= 15068 15069
spec 15060 14469 15061
spec 15070 14649 15071
subst 15037 15039 14968 15067 15072
refl 15033
law 15074
subst 15036 15032 14968 15073 15075
+ 7621 6082
+ 6071 14542
= 15077 15078
spec 15060 64 15061
spec 15079 14959 15080
subst 15031 15033 14969 15076 15081
refl 15027
law 15083
subst 15030 15026 14969 15082 15084
+ 14885 1
+ 17 14542
= 15086 15087
spec 13763 6083 13764
spec 15088 14960 15089
subst 14965 15027 14970 15085 15090
subst 14965 14970 14883 15025 15091
* 51 14530
* 14952 14530
+ 15093 15094
* 51 14885
* 14955 14885
+ 15096 15097
= 15098 1
+ 14530 15094
+ 14885 15097
= 15101 15086
= 15097 1
+ 14469 14473
+ 14838 15104
+ 14491 14495
+ 14840 15106
= 15107 1
+ 14470 15104
+ 64 15109
+ 14492 15106
+ 6071 15111
= 15112 6082
+ 14492 14513
+ 14491 14520
= 15114 15115
+ 14581 1
+ 5 15117
= 14584 15118
all 15119
spec 34 14470 2089
spec 15120 14469 15121
spec 15116 14473 15122
refl 15110
law 15124
subst 15113 15109 14959 15123 15125
spec 14843 15104 14844
subst 15108 15110 14960 15126 15127
* 1086 14530
+ 14848 15129
* 5 14885
* 348 14885
+ 15131 15132
= 15133 1
+ 14838 15129
+ 14840 15132
= 15136 14841
= 15132 1
* 1086 5
* 1086 6083
+ 15139 15140
* 348 17
* 348 7621
+ 15142 15143
= 15144 1
+ 14469 15140
+ 14491 15143
= 15147 14513
= 15143 1
* 112 6083
* 1 15150
* 127 7621
* 5 15152
= 15153 59
= 15152 1
* 528 112
* 1510 127
= 15157 8176
refl 15156
law 15159
subst 15158 528 6083 14857 15160
= 1 15157
* 1510 1
* 127 445
= 15163 15164
spec 8953 17 8954
spec 15165 112 15166
subst 15162 15156 15150 15167 15160
subst 15155 15156 14693 15161 15168
subst 15155 14693 14472 14704 15169
refl 15151
law 15171
subst 15154 15150 14472 15170 15172
spec 8935 6083 8937
subst 15149 15151 14473 15173 15174
refl 15146
law 15176
subst 15148 15140 14473 15175 15177
+ 1 15143
= 15144 15179
= 15142 1
* 1 148
* 5 146
= 15183 59
spec 8940 5 8941
refl 15182
law 15186
subst 15184 148 1662 15185 15187
spec 8935 5 8937
subst 15181 15182 14469 15188 15189
refl 15141
law 15191
subst 15180 15139 14469 15190 15192
subst 15145 15146 15104 15178 15193
* 348 25
+ 15142 8933
= 15195 15196
* 17 399
* 15198 8
* 15198 5
* 15198 1
+ 15200 15201
= 15199 15202
all 15203
spec 74 1086 2089
spec 15204 5 15205
spec 15197 6083 15206
subst 15138 15141 15104 15194 15207
refl 15135
law 15209
subst 15137 15129 15104 15208 15210
+ 1 15132
= 15133 15212
refl 15130
law 15214
subst 15213 14848 14838 14853 15215
subst 15134 15135 15105 15211 15216
* 14955 1
+ 59 8933
= 15218 15219
spec 79 1086 13933
spec 15220 14530 15221
subst 15103 15130 15105 15217 15222
subst 15103 15105 14960 15128 15223
refl 15100
law 15225
subst 15102 15094 14960 15224 15226
+ 1 15097
= 15098 15228
= 15096 1
* 51 6083
+ 255 15231
* 51 7621
+ 9703 15233
= 15234 1
+ 5 15231
+ 17 15233
= 15237 25
spec 56 6083 2089
refl 15236
law 15240
subst 15238 15231 6083 15239 15241
+ 1 15233
= 15234 15243
spec 56 5 2089
refl 15232
law 15246
subst 15244 255 5 15245 15247
subst 15235 15236 14530 15242 15248
* 51 25
+ 9703 55
= 15250 15251
* 51 8
+ 255 55
= 15253 15254
all 15255
spec 74 51 2089
spec 15256 5 15257
spec 15252 6083 15258
subst 15230 15232 14530 15249 15259
refl 15095
law 15261
subst 15229 15093 14530 15260 15262
subst 15099 15100 14961 15227 15263
* 14956 1
+ 55 15218
= 15265 15266
spec 14021 14952 14022
spec 15267 14530 15268
subst 14958 15095 14961 15264 15269
subst 14958 14961 14883 15092 15270
* 14953 616
* 14956 1511
= 15273 15265
refl 15272
law 15275
subst 15274 616 14530 14861 15276
* 1 1511
= 14466 15278
= 318 1
+ 14952 51
+ 14955 51
= 15282 1
+ 51 1086
+ 1 15284
+ 5 243
+ 51 8
= 15286 15287
spec 34 1 2089
spec 33 51 15289
spec 15288 1086 15290
+ 1086 51
+ 1 15292
+ 348 51
+ 5 15294
= 15295 8
+ 348 1
+ 1 348
= 15297 15298
spec 15 1086 2089
spec 15299 51 15300
refl 15293
law 15302
subst 15296 15292 15284 15301 15303
+ 14955 1
+ 5 15297
= 15305 15306
spec 22 1086 13805
spec 15307 51 15308
subst 15283 15293 15285 15304 15309
subst 15283 15285 14953 15291 15310
s 14952
= 1 15282
+ 14952 0
s 15314
+ 14955 0
s 15316
= 15317 193
add0 14952
law 15319
refl 15315
law 15321
subst 15318 15314 14952 15320 15322
addS 14952 0
law 15324
subst 15283 15315 15312 15323 15325
refl 15281
law 15327
subst 15313 15281 15312 15326 15328
= 318 193
= 317 1
* 9001 1
* 9050 5
= 15333 1
+ 55 445
+ 255 1520
= 15336 1
+ 1 445
+ 5 1520
= 15339 8
refl 15338
law 15341
subst 15340 445 1086 8942 15342
+ 1 1520
= 15336 15344
refl 15335
law 15346
subst 15345 55 1 7620 15347
subst 15337 15338 14952 15343 15348
* 9050 1
+ 55 6213
= 15350 15351
spec 14021 112 14022
spec 15352 1 15353
subst 15334 15335 14952 15349 15354
= 317 64
refl 483
law 15357
subst 15356 314 9001 14831 15358
subst 15331 15332 14952 15355 15359
refl 615
law 15361
subst 15330 483 14952 15360 15362
subst 15280 15312 15281 15329 15363
subst 15280 15281 14953 15311 15364
refl 617
law 15366
subst 15279 615 14953 15365 15367
subst 14951 15272 14954 15277 15368
subst 14951 14954 14883 15271 15369
refl 618
law 15371
subst 14950 617 14883 15370 15372
subst 14468 14884 14479 14949 15373
subst 14468 14479 622 14879 15374
gen 15375
gen 15376
gen 15377
gen 15378
mp 627 14465 15379
intro 15380
imp 594 13251
all 15382
imp 15383 89
all 15384
imp 15385 89
imp 204 15386
all 15387
spec 15387 1 2089
spec 92 1 2089
mp 92 15389 15390
intro 15391
imp 482 13251
all 15393
imp 15394 89
all 15395
imp 15396 89
imp 233 15397
imp 15387 15398
all 15399
= 7 0
imp 15401 89
all 15402
imp 15403 89
imp 15404 605
all 15405
imp 15406 89
all 15407
imp 15408 89
imp 97 15409
ind 15387
s 6740
* 15412 1
* 276 0
s 15414
= 15413 15415
imp 15416 89
all 15417
imp 15418 89
imp 15404 15419
all 15420
spec 15407 0 2089
spec 181 1 2089
imp 97 186
imp 398 15424
imp 108 5997
imp 1365 15426
all 15427
spec 125 193 2089
spec 15428 0 15429
spec 15425 1 15430
mp 15404 15431 2089
mp 97 15432 4447
mp 180 15423 15433
intro 15434
dne 15435
intro 15436
gen 15437
mp 15421 15422 15438
intro 15439
intro 15440
mp 15410 15411 15441
spec 12496 5 12497
mp 102 15443 12499
mp 233 15444 2089
mp 204 2089 15445
* 12002 17
s 15447
= 13261 15448
imp 15449 89
all 15450
imp 15451 89
imp 7097 15452
all 15453
imp 15454 89
all 15455
imp 15456 89
* 555 5
= 15458 13438
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
* 684 5
= 15465 13449
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 1543 15472
imp 4175 15473
imp 12000 15474
imp 1269 15475
imp 2030 12046
imp 379 15477
all 15478
* 831 5
s 13474
= 15480 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 233 15488
imp 3750 15489
imp 15479 15490
imp 1932 15491
all 15492
= 59 290
imp 15494 89
all 15495
imp 15496 89
imp 543 15497
imp 379 15498
all 15499
* 863 5
* 11296 1
s 15502
= 15501 15503
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 233 15510
imp 219 15511
imp 15500 15512
imp 1858 15513
all 15514
all 15515
spec 571 112 2089
spec 15516 17 15517
spec 15493 17 15518
spec 15476 5 15519
mp 539 15520 2089
mp 550 15521 2089
mp 4517 15522 4552
mp 885 15523 2089
* 13577 17
s 15525
= 13605 15526
imp 15527 89
all 15528
imp 15529 89
imp 7112 15530
all 15531
imp 15532 89
all 15533
imp 15534 89
= 7 933
imp 15536 89
all 15537
imp 15538 89
* 12247 1
* 12278 17
s 15541
= 15540 15542
imp 15543 89
all 15544
imp 15545 89
imp 15539 15546
all 15547
imp 15548 89
all 15549
imp 15550 89
* 127 15526
+ 15552 17
* 13577 15553
s 15554
= 13605 15555
imp 15556 89
all 15557
imp 15558 89
imp 7112 15559
all 15560
* 17 13438
+ 15562 1
spec 15549 15563 2089
* 863 1
= 15565 5
imp 15566 89
all 15567
imp 15568 89
s 13682
* 13310 15570
* 112 15570
+ 15572 5
* 12002 15573
s 15574
= 1 15555
* 13577 1
s 15577
* 127 15578
+ 15579 1
* 13577 15580
s 15581
* 13579 15578
= 15582 15583
* 12278 1
s 15585
* 5 15586
+ 15587 1
* 12278 15588
s 15589
* 12278 5
s 15591
* 15592 15586
= 15590 15593
all 15594
spec 582 12002 2089
spec 15595 112 15596
spec 15584 5 15597
refl 15575
law 15599
subst 15576 15575 15571 15598 15600
imp 6396 89
* 13579 15526
= 13605 15603
imp 15604 89
all 15605
imp 15606 89
* 12278 399
s 15608
= 15565 15609
imp 15610 89
all 15611
imp 15612 89
* 15609 5
= 15565 15614
imp 15615 89
all 15616
imp 15617 89
imp 15613 15618
= 13529 17
imp 15620 89
all 15621
imp 15622 89
= 13529 69
imp 15624 89
all 15625
imp 15626 89
imp 15623 15627
all 15628
* 193 270
s 15630
spec 456 15631 2089
spec 15629 13310 15632
spec 15619 15570 15633
= 15540 15609
imp 15635 89
all 15636
imp 15637 89
imp 1776 15638
spec 15639 1 2089
spec 210 1 2089
spec 209 127 15641
spec 459 1 2089
spec 458 127 15643
mp 7112 15644 2089
mp 1339 15642 15645
mp 15602 15646 2089
mp 1519 15640 15647
mp 13609 15634 15648
mp 15607 2089 15649
intro 15650
* 12278 112
s 15652
* 15609 15653
= 15540 15654
imp 15655 89
all 15656
imp 15657 89
subst 4662 1 127 2089 4664
* 933 290
s 15660
* 15661 1
= 15662 5
imp 15663 89
all 15664
imp 15665 89
* 15570 13310
= 1 15603
* 13579 1
* 1 13579
= 15669 15670
spec 66 13310 2089
spec 15671 15570 15672
refl 15571
law 15674
subst 15668 15571 15667 15673 15675
* 11266 1
= 15677 15526
imp 15678 89
all 15679
imp 15680 89
= 15662 15653
imp 15682 89
all 15683
imp 15684 89
* 15653 5
= 15662 15686
imp 15687 89
all 15688
imp 15689 89
imp 15685 15690
* 1741 868
s 15692
* 15693 1
= 15694 17
imp 15695 89
all 15696
imp 15697 89
= 15694 69
imp 15699 89
all 15700
imp 15701 89
imp 15698 15702
all 15703
spec 456 11237 2089
spec 15704 15570 15705
spec 15691 13310 15706
* 11237 17
= 15708 15570
spec 15679 17 2089
mp 15709 15710 2089
intro 15711
mp 15681 15707 15712
subst 15666 15667 15571 15676 15713
subst 15658 127 1 15659 15714
mp 15607 2089 15715
intro 15716
mp 15602 15651 15717
intro 15718
dne 15719
subst 15569 15571 15575 15601 15720
intro 15721
gen 15722
mp 15561 15564 15723
intro 15724
mp 15551 2089 15725
intro 15726
gen 15727
mp 15461 2089 15728
intro 15729
dne 15730
mp 15535 2089 15731
intro 15732
gen 15733
mp 15464 15524 15734
intro 15735
dne 15736
mp 15457 2089 15737
intro 15738
gen 15739
mp 15385 15446 15740
intro 15741
dne 15742
intro 15743
intro 15744
gen 15745
mp 15400 15442 15746
mp 15388 15392 15747
intro 15748
intro 15749
gen 15750
gen 15751
mp 614 15381 15752
intro 15753
s 148
* 17 15755
+ 15756 5
* 112 15757
s 15758
= 15759 1
* 17 17
* 5 15761
* 1 15762
+ 6552 6071
+ 15763 15764
+ 51 15765
s 528
* 15767 15755
= 1 15768
= 15768 1
+ 51 6071
+ 51 6552
* 15771 15772
+ 51 6083
+ 51 1662
* 15774 15775
= 15776 1
+ 15763 6071
+ 15772 15778
* 5 14472
+ 15780 6083
+ 15775 15781
= 15782 1
+ 6552 15778
+ 51 15784
+ 1662 15781
+ 51 15786
= 15787 243
+ 15780 1
+ 1662 15789
+ 1662 1
+ 15780 15791
= 15790 15792
+ 10380 8
+ 10380 1
+ 5 15795
= 15794 15796
all 15797
spec 34 6552 2089
spec 15798 15763 15799
spec 15793 6071 15800
refl 15785
law 15802
subst 15788 15784 15765 15801 15803
+ 15775 1
+ 51 15791
= 15805 15806
+ 2095 1
= 15808 15287
all 15809
spec 23 51 2089
spec 15810 6552 15811
spec 15807 15778 15812
subst 15783 15785 15766 15804 15813
* 51 15772
* 6071 15772
+ 15815 15816
* 51 15775
* 6083 15775
+ 15818 15819
= 15820 1
+ 15772 15816
+ 15775 15819
= 15823 15805
= 15819 1
+ 6071 15763
spec 6086 15763 6087
* 6071 6552
+ 14762 15828
* 6083 51
* 6083 1662
+ 15830 15831
= 15832 1
+ 6071 15828
+ 6083 15831
= 15835 6084
= 15831 1
* 1 15761
* 5 15838
* 5 14471
* 17 15840
= 15841 1
* 64 15761
spec 14771 15761 14772
* 59 15761
* 69 14471
* 1 14471
= 15846 15847
= 70 6552
spec 66 5 2089
spec 15849 1 15850
refl 15845
law 15852
subst 15848 59 64 15851 15853
= 1 15846
* 148 1
* 112 59
= 15856 15857
all 15858
spec 86 5 2089
spec 15859 1 15860
spec 84 15761 15861
subst 15855 15845 15839 15862 15853
subst 15842 15845 15843 15854 15863
subst 15842 15843 15763 15844 15864
* 17 6552
* 5 15866
* 112 1662
* 17 15868
= 15869 70
= 15868 1
* 6552 17
* 1662 1
* 5 445
= 15873 15874
spec 85 17 8936
spec 15875 17 15876
* 70 17
* 148 112
= 15879 1086
spec 6075 1 6076
refl 15878
law 15882
subst 15880 70 6552 15881 15883
= 1 15879
spec 14701 1 14702
spec 15858 17 15886
subst 15885 15878 15866 15887 15883
subst 15871 15878 15872 15884 15888
subst 15871 15872 15838 15877 15889
refl 15867
law 15891
subst 15870 15866 15838 15890 15892
* 17 445
= 14789 15894
spec 15859 17 15860
spec 15895 6552 15896
subst 15837 15867 15839 15893 15897
subst 15837 15839 15763 15865 15898
refl 15834
law 15900
subst 15836 15828 15763 15899 15901
+ 1 15831
= 15832 15903
spec 53 6071 2089
refl 15829
law 15906
subst 15904 14762 6071 15905 15907
subst 15833 15834 15826 15902 15908
* 6083 243
+ 15830 14789
= 15910 15911
* 7621 8
* 7621 5
+ 15914 14698
= 15913 15915
all 15916
spec 74 6071 2089
spec 15917 51 15918
spec 15912 6552 15919
subst 15825 15829 15826 15909 15920
subst 15825 15826 15778 15827 15921
refl 15822
law 15923
subst 15824 15816 15778 15922 15924
+ 1 15819
= 15820 15926
= 15818 1
* 51 51
* 51 6552
+ 15929 15930
* 51 1662
+ 15929 15932
= 15933 1
+ 51 15930
+ 51 15932
= 15936 243
spec 56 6552 2089
refl 15935
law 15939
subst 15937 15930 6552 15938 15940
+ 1 15932
= 15933 15942
spec 56 51 2089
refl 15931
law 15945
subst 15943 15929 51 15944 15946
subst 15934 15935 15772 15941 15947
* 51 243
+ 15929 55
= 15949 15950
spec 15256 51 15257
spec 15951 6552 15952
subst 15928 15931 15772 15948 15953
refl 15817
law 15955
subst 15927 15815 15772 15954 15956
subst 15821 15822 15779 15925 15957
* 15774 1
+ 55 14789
= 15959 15960
spec 14021 6071 14022
spec 15961 15772 15962
subst 15777 15817 15779 15958 15963
subst 15777 15779 15766 15814 15964
* 15771 573
* 15774 15755
= 15967 15959
= 15755 1
+ 6552 51
+ 1 1662
= 15791 15971
spec 15 6552 2089
spec 15972 51 15973
s 6552
+ 1662 51
= 1 15976
= 15976 1
+ 6552 0
s 15979
+ 1662 0
s 15981
= 15982 193
add0 6552
law 15984
refl 15980
law 15986
subst 15983 15979 6552 15985 15987
addS 6552 0
law 15989
subst 15978 15980 15975 15988 15990
refl 15970
law 15992
subst 15977 15970 15975 15991 15993
= 15755 193
refl 573
law 15996
subst 15995 70 6552 15881 15997
subst 15969 15975 15970 15994 15998
subst 15969 15970 15772 15974 15999
refl 15966
law 16001
subst 15968 573 15772 16000 16002
* 1 15755
= 15768 16004
= 15767 1
+ 6071 51
spec 6086 51 6087
s 6071
+ 6083 51
= 1 16010
= 16010 1
+ 6071 0
s 16013
+ 6083 0
s 16015
= 16016 193
add0 6071
law 16018
refl 16014
law 16020
subst 16017 16013 6071 16019 16021
addS 6071 0
law 16023
subst 16012 16014 16009 16022 16024
refl 16007
law 16026
subst 16011 16007 16009 16025 16027
= 15767 193
refl 578
law 16030
subst 16029 69 6071 6077 16031
subst 16006 16009 16007 16028 16032
subst 16006 16007 15771 16008 16033
refl 579
law 16035
subst 16005 578 15771 16034 16036
subst 15770 15966 15773 16003 16037
subst 15770 15773 15766 15965 16038
subst 15769 579 15766 16039 16036
+ 15765 51
+ 1662 6083
+ 15780 16042
+ 16043 51
= 16044 1
+ 51 15764
+ 15763 16046
+ 15780 243
+ 51 15789
= 16048 16049
* 17 14494
+ 16051 8
+ 16051 1
+ 5 16053
= 16052 16054
all 16055
spec 34 15763 2089
spec 16056 51 16057
spec 16050 15764 16058
+ 15764 51
+ 15763 16060
+ 16042 51
+ 15780 16062
= 16063 15789
= 16062 1
+ 6552 15771
+ 1662 243
= 16067 15806
spec 15798 51 15799
spec 16068 6071 16069
+ 6552 16007
+ 1662 16010
= 16072 15791
refl 16071
law 16074
subst 16073 16007 15771 16008 16075
+ 16042 1
+ 1662 6084
= 16077 16078
+ 10380 5
+ 16080 1
= 16081 15794
all 16082
spec 23 6552 2089
spec 16083 6071 16084
spec 16079 51 16085
subst 16065 16071 16066 16076 16086
subst 16065 16066 16046 16070 16087
refl 16061
law 16089
subst 16064 16060 16046 16088 16090
+ 16043 1
+ 15780 16077
= 16092 16093
+ 16051 5
+ 16095 1
= 16096 16052
all 16097
spec 23 15763 2089
spec 16098 15764 16099
spec 16094 51 16100
subst 16045 16061 16047 16091 16101
subst 16045 16047 15766 16059 16102
s 15765
= 1 16044
+ 15765 0
s 16106
+ 16043 0
s 16108
= 16109 193
add0 15765
law 16111
refl 16107
law 16113
subst 16110 16106 15765 16112 16114
addS 15765 0
law 16116
subst 16045 16107 16104 16115 16117
refl 16041
law 16119
subst 16105 16041 16104 16118 16120
= 15759 193
= 15758 1
* 1 6071
+ 16124 5
+ 1 16125
* 17 16126
* 5 6083
+ 16128 17
+ 5 16129
* 112 16130
= 16131 1
* 17 16125
+ 70 16133
* 112 16129
+ 148 16135
= 16136 1
+ 6552 16133
+ 1662 16135
= 16139 15791
= 16135 1
* 17 16124
+ 16142 69
* 112 16128
+ 16144 528
= 16145 1
+ 15763 69
+ 15780 528
= 16148 15789
refl 16147
law 16150
subst 16149 69 6071 6077 16151
= 16145 6202
= 16144 1
* 17 6071
* 1 16155
* 5 15150
= 16157 59
= 15150 1
* 6071 17
spec 15895 17 15896
* 69 17
= 15156 1086
refl 16162
law 16164
subst 16163 69 6071 6077 16165
= 1 15156
* 528 1
* 112 70
= 16168 16169
spec 14701 5 14702
spec 16170 17 16171
subst 16167 16162 16155 16172 16165
subst 16159 16162 16160 16166 16173
subst 16159 16160 15762 16161 16174
refl 16156
law 16176
subst 16158 16155 15762 16175 16177
* 6552 6071
spec 15875 6071 15876
* 70 6071
* 148 6083
= 16182 14470
refl 16181
law 16184
subst 16183 70 6552 15881 16185
= 1 16182
spec 15858 6071 15886
subst 16187 16181 16142 16188 16185
subst 16154 16181 16179 16186 16189
subst 16154 16179 16156 16180 16190
subst 16154 16156 15763 16178 16191
refl 16143
law 16193
subst 16153 16142 15763 16192 16194
subst 16146 16147 15778 16152 16195
+ 16128 1
* 112 16197
+ 16144 445
= 16198 16199
spec 6216 16124 6217
spec 16200 5 16201
subst 16141 16143 15778 16196 16202
refl 16138
law 16204
subst 16140 16133 15778 16203 16205
+ 1 16135
= 16136 16207
refl 16134
law 16209
subst 16208 70 6552 15881 16210
subst 16137 16138 15784 16206 16211
spec 6216 1 6217
spec 13870 16125 16213
subst 16132 16134 15784 16212 16214
subst 16132 15784 15765 15801 16215
= 15758 445
= 15757 1
+ 16125 1
+ 16129 5
= 16220 1
+ 16124 13
+ 16128 8
+ 5 16197
= 16223 16224
* 17 7621
+ 16226 8
+ 16226 1
+ 5 16228
= 16227 16229
all 16230
spec 34 16124 2089
spec 16231 1 16232
spec 16225 5 16233
+ 16124 8
+ 16128 18
= 16236 16197
refl 16235
law 16238
subst 16237 8 13 14059 16239
+ 16129 1
+ 16128 25
= 16241 16242
+ 16226 5
+ 16244 1
= 16245 16227
all 16246
spec 23 16124 2089
spec 16247 5 16248
spec 16243 1 16249
subst 16221 16235 16222 16240 16250
subst 16221 16222 16126 16234 16251
= 15757 13
= 15756 1
* 5 15772
* 17 15775
= 16256 1
+ 5 16124
spec 2099 16124 2100
* 5 6552
+ 13855 16260
* 17 1662
+ 6193 16262
= 16263 1
+ 5 16260
+ 17 16262
= 16266 25
= 16262 1
* 64 17
spec 14771 17 14772
* 59 17
* 69 112
= 16272 1086
refl 16271
law 16274
subst 16273 59 64 15851 16275
= 1 16272
spec 84 17 15861
subst 16277 16271 16260 16278 16275
subst 16268 16271 16269 16276 16279
subst 16268 16269 16124 16270 16280
refl 16265
law 16282
subst 16267 16260 16124 16281 16283
+ 1 16262
= 16263 16285
refl 16261
law 16287
subst 16286 13855 5 8749 16288
subst 16264 16265 16258 16284 16289
spec 13886 6552 13887
subst 16257 16261 16258 16290 16291
subst 16257 16258 16125 16259 16292
= 15756 70
refl 574
law 16295
subst 16294 573 15772 16000 16296
subst 16254 16255 16125 16293 16297
refl 575
law 16299
subst 16253 574 16125 16298 16300
subst 16218 16219 16126 16252 16301
refl 576
law 16303
subst 16217 575 16126 16302 16304
subst 16123 16127 15765 16216 16305
refl 577
law 16307
subst 16122 576 15765 16306 16308
subst 15760 16104 16041 16121 16309
subst 15760 16041 15766 16103 16310
subst 15760 15766 579 16040 16311
gen 16312
gen 16313
gen 16314
mp 583 15754 16315
intro 16316
* 10618 5
* 11237 1
s 16319
= 16318 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
= 58 399
imp 16328 89
all 16329
spec 11999 193 2089
spec 435 1 2089
mp 435 16331 16332
imp 800 186
imp 6150 16334
spec 15428 17 15429
spec 16335 112 16336
+ 193 5
= 16338 17
spec 592 5 2089
+ 6 17
= 16341 1
+ 51 13
+ 168 5
= 1 16344
= 16344 1
+ 6185 5
= 16347 1
+ 51 18
= 16349 243
refl 15287
law 16351
subst 16350 8 13 14059 16352
+ 6185 1
+ 51 25
= 16354 16355
spec 15810 5 15811
spec 16356 1 16357
subst 16348 15287 16343 16353 16358
= 16344 13
refl 7
law 16361
subst 16360 6 2095 6239 16362
subst 16346 15808 16343 16359 16363
subst 16345 7 16343 16364 16362
+ 243 5
spec 15810 1 15811
spec 15809 5 16367
= 16341 42
= 6 1
+ 1 51
spec 15 1 2089
spec 14 51 16372
= 1 2092
= 2092 1
s 5014
= 6226 193
add0 1
law 16378
refl 16376
law 16380
subst 16377 5014 1 16379 16381
addS 1 0
law 16383
subst 16375 16376 193 16382 16384
refl 16371
law 16386
subst 16374 16371 193 16385 16387
subst 16370 16371 243 16373 16388
refl 16338
law 16390
subst 16369 193 243 16389 16391
subst 16342 16366 16343 16368 16392
subst 16342 16343 7 16365 16393
subst 16342 7 17 2089 16394
mp 16339 16340 16395
intro 16396
mp 594 16337 16397
mp 1424 16398 2089
mp 1543 16333 16399
* 12141 5
s 15677
= 16401 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
* 10618 1
* 10617 10617
* 10617 16411
s 16412
= 16410 16413
imp 16414 89
all 16415
= 243 10617
imp 16417 89
all 16418
imp 16419 89
spec 526 551 2089
= 243 317
imp 16422 89
all 16423
imp 16424 89
imp 379 16425
imp 6690 16426
spec 443 168 2089
spec 16427 399 16428
mp 6686 16429 13417
mp 1932 16430 2089
mp 16420 16421 16431
* 729 290
s 16433
* 16434 5
s 15662
= 16435 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
* 316 17
* 316 12140
* 16444 16445
+ 16446 5
* 12141 16447
= 16448 16402
imp 16449 89
all 16450
imp 16451 89
* 314 10617
* 4560 16453
+ 16454 1
spec 16441 16455 2089
* 10618 16455
* 11237 16454
s 16458
= 16457 16459
spec 16450 16454 2089
= 16448 1
* 10618 16454
+ 16463 16410
* 12141 16446
+ 16465 16401
= 16466 1
+ 16463 16413
* 12140 12140
* 12140 16469
s 16470
+ 16465 16471
= 16472 1
* 683 16454
s 16474
+ 16463 16475
* 11175 16446
s 16477
+ 16465 16478
= 16479 1
+ 10618 683
* 16481 16454
s 16482
+ 12141 11175
* 16484 16446
s 16485
* 1 16446
s 16487
= 16486 16488
= 1 11266
= 11266 1
+ 314 168
* 16492 270
s 16493
+ 316 314
* 16495 689
s 16496
= 16497 1
+ 10617 683
s 16499
= 1 16484
+ 12141 1
+ 12140 1
s 16503
= 16502 16504
spec 11 10617 2089
spec 16505 683 16506
refl 16481
law 16508
subst 16501 16481 16500 16507 16509
= 16497 193
* 16495 1
+ 736 483
= 16512 16513
+ 729 5
* 16515 1
+ 12715 59
= 16516 16517
all 16518
spec 80 314 2089
spec 16519 168 16520
spec 16514 270 16521
refl 16494
law 16523
subst 16511 16493 16499 16522 16524
subst 16498 16500 16481 16510 16525
s 8830
= 11266 16527
+ 314 17
s 16529
= 1 16495
addS 314 17
law 16532
refl 16492
law 16534
subst 16531 16492 16530 16533 16535
= 729 193
+ 316 112
= 1 16538
refl 16529
law 16540
subst 16539 16529 127 2089 16541
refl 316
law 16543
subst 16537 127 16529 16542 16544
subst 14028 16530 16492 16536 16545
refl 11237
law 16547
subst 16528 316 16492 16546 16548
subst 16491 16494 16481 16526 16549
subst 16490 11237 16481 16550 16548
refl 16483
law 16552
subst 16489 16481 11237 16551 16553
+ 16463 16474
s 16555
+ 16465 16477
s 16557
= 16558 193
= 1 16485
* 16484 1
* 12141 1
* 11175 1
+ 16562 16563
= 16561 16564
+ 16434 5
* 16566 1
* 16434 1
+ 16568 59
= 16567 16569
all 16570
spec 80 10618 2089
spec 16571 683 16572
spec 16565 16454 16573
refl 16482
law 16575
subst 16560 16482 16555 16574 16576
refl 16556
law 16578
subst 16559 16555 16482 16577 16579
addS 16463 16474
law 16581
subst 16480 16556 16483 16580 16582
subst 16480 16483 16459 16554 16583
+ 16465 193
= 16472 16585
= 1 16477
= 16477 1
* 168 4560
* 270 16453
* 16589 16590
* 689 16445
* 1 16592
= 16593 16470
* 314 16444
= 1 16595
= 16595 1
* 314 6752
* 314 17
* 316 16599
= 16600 736
refl 16598
law 16602
subst 16601 6752 270 2089 16603
+ 16128 1662
+ 6071 16605
+ 5 16606
= 1 16600
= 16600 1
+ 5 6071
* 9001 16610
* 9050 14474
= 16612 1
+ 16610 16605
+ 14474 1
+ 17 6084
= 16615 16616
spec 13763 6071 13764
spec 16617 16605 16618
* 51 16610
* 112 16610
+ 16620 16621
* 51 14474
* 127 14474
+ 16623 16624
= 16625 1
+ 16610 16621
+ 14474 16624
= 16628 16615
= 16624 1
+ 1662 16128
+ 1 10380
= 15795 16632
spec 15 1662 2089
spec 16633 16128 16634
* 112 6071
+ 148 16636
* 127 6083
+ 146 16638
= 16639 1
+ 1662 16636
+ 10380 16638
= 16642 15795
= 16638 1
* 5 528
* 17 1510
= 16646 70
refl 16645
law 16648
subst 16647 528 6083 14857 16649
* 1662 17
* 10380 1
* 17 6213
= 16652 16653
spec 15859 112 15860
spec 16654 17 16655
* 148 17
* 146 112
= 16658 1086
refl 16657
law 16660
subst 16659 148 1662 15185 16661
= 1 16658
* 146 1
* 127 70
= 16664 16665
spec 8953 5 8954
spec 16666 17 16667
subst 16663 16657 16636 16668 16661
subst 16644 16657 16651 16662 16669
subst 16644 16651 16645 16656 16670
subst 16644 16645 16128 16650 16671
refl 16641
law 16673
subst 16643 16636 16128 16672 16674
+ 1 16638
= 16639 16676
refl 16637
law 16678
subst 16677 148 1662 15185 16679
subst 16640 16641 16631 16675 16680
* 127 25
+ 146 6213
= 16682 16683
* 399 8
+ 5860 3706
= 16685 16686
all 16687
spec 74 112 2089
spec 16688 5 16689
spec 16684 6071 16690
subst 16630 16637 16631 16681 16691
subst 16630 16631 16605 16635 16692
refl 16627
law 16694
subst 16629 16621 16605 16693 16695
+ 1 16624
= 16625 16697
= 16623 1
* 51 6071
+ 255 16700
+ 9703 15231
= 16702 1
+ 5 16700
+ 17 15231
= 16705 25
spec 56 6071 2089
refl 16704
law 16708
subst 16706 16700 6071 16707 16709
+ 1 15231
= 16702 16711
refl 16701
law 16713
subst 16712 255 5 15245 16714
subst 16703 16704 16610 16710 16715
spec 15252 6071 15258
subst 16699 16701 16610 16716 16717
refl 16622
law 16719
subst 16698 16620 16610 16718 16720
subst 16626 16627 16614 16696 16721
spec 15352 16610 15353
subst 16613 16622 16614 16722 16723
subst 16613 16614 16607 16619 16724
* 9001 6752
* 9050 16599
= 16727 15350
= 16599 1
* 6185 5
* 9001 17
= 16731 1
+ 255 69
+ 9703 528
= 16734 1
+ 5 69
+ 17 528
= 16737 25
refl 16736
law 16739
subst 16738 69 6071 6077 16740
= 16734 6202
refl 16733
law 16743
subst 16742 255 5 15245 16744
subst 16735 16736 16610 16741 16745
= 15332 15335
spec 14021 17 14022
spec 16747 5 16748
subst 16732 16733 16610 16746 16749
= 16599 6552
refl 6752
law 16752
subst 16751 168 6185 9041 16753
subst 16729 16730 16610 16750 16754
refl 16726
law 16756
subst 16728 6752 16610 16755 16757
* 1 16599
= 16600 16759
subst 16760 314 9001 14831 16603
subst 16609 16726 16611 16758 16761
subst 16609 16611 16607 16725 16762
subst 16608 16598 16607 16763 16603
+ 5 1662
* 6185 16765
+ 17 10380
* 9001 16767
= 16768 1
+ 6071 16128
+ 16765 16770
+ 6083 16226
+ 16767 16772
= 16773 1
+ 1662 16770
+ 5 16775
+ 10380 16772
+ 17 16777
= 16778 25
= 16777 1
+ 6071 16631
+ 10380 16226
+ 6083 16782
= 16783 6084
refl 16781
law 16785
subst 16784 16631 16605 16635 16786
+ 10380 6084
+ 6083 15795
= 16788 16789
+ 941 8
+ 941 1
+ 5 16792
= 16791 16793
all 16794
spec 34 1662 2089
spec 16795 6071 16796
spec 16790 16128 16797
subst 16780 16781 16606 16787 16798
refl 16776
law 16800
subst 16779 16775 16606 16799 16801
+ 16767 1
+ 17 15795
= 16803 16804
spec 13763 1662 13764
spec 16805 16770 16806
subst 16774 16776 16607 16802 16807
* 51 16765
* 17 16765
+ 16809 16810
* 51 16767
* 112 16767
+ 16812 16813
= 16814 1
+ 16765 16810
+ 16767 16813
= 16817 16803
= 16813 1
+ 69 16262
* 112 10380
+ 528 16821
= 16822 1
+ 6071 16262
+ 6083 16821
= 16825 6084
= 16821 1
* 6071 112
spec 15895 112 15896
* 528 127
= 16830 8176
refl 16272
law 16832
subst 16831 69 6071 6077 16833
= 1 16830
spec 16170 112 16171
subst 16835 16272 16262 16836 16833
subst 16827 16272 16828 16834 16837
subst 16827 16828 16128 16829 16838
refl 16824
law 16840
subst 16826 16262 16128 16839 16841
+ 1 16821
= 16822 16843
refl 16820
law 16845
subst 16844 69 6071 6077 16846
subst 16823 16824 16770 16842 16847
* 112 25
+ 528 445
= 16849 16850
spec 6216 5 6217
spec 16851 1662 16852
subst 16819 16820 16770 16848 16853
refl 16816
law 16855
subst 16818 16810 16770 16854 16856
+ 1 16813
= 16814 16858
= 16812 1
+ 255 15932
* 51 10380
+ 9703 16862
= 16863 1
+ 5 15932
+ 17 16862
= 16866 25
spec 56 1662 2089
refl 16865
law 16869
subst 16867 15932 1662 16868 16870
+ 1 16862
= 16863 16872
refl 16861
law 16874
subst 16873 255 5 15245 16875
subst 16864 16865 16765 16871 16876
spec 15252 1662 15258
subst 16860 16861 16765 16877 16878
refl 16811
law 16880
subst 16859 16809 16765 16879 16881
subst 16815 16816 16771 16857 16882
spec 16747 16765 16748
subst 16769 16811 16771 16883 16884
subst 16769 16771 16607 16808 16885
* 6185 4560
* 9001 16444
= 16888 15332
= 16444 1
* 9001 5
* 9050 17
= 16892 1
+ 255 148
+ 9703 146
= 16895 1
+ 5 148
+ 17 146
= 16898 25
refl 16897
law 16900
subst 16899 148 1662 15185 16901
+ 1 146
= 16895 16903
refl 16894
law 16905
subst 16904 255 5 15245 16906
subst 16896 16897 16765 16902 16907
spec 15352 5 15353
subst 16893 16894 16765 16908 16909
= 16444 6552
refl 4560
law 16912
subst 16911 314 9001 14831 16913
subst 16890 16891 16765 16910 16914
refl 16887
law 16916
subst 16889 4560 16765 16915 16917
* 1 16444
= 16595 16919
refl 16589
law 16921
subst 16920 168 6185 9041 16922
subst 16597 16887 16766 16918 16923
subst 16597 16766 16607 16886 16924
subst 16597 16607 16598 16764 16925
subst 16597 16598 10617 16604 16926
subst 16596 16589 10617 16927 16922
* 12140 1
= 16929 16470
= 1 16592
= 16592 1
* 270 314
* 16933 10617
* 689 316
* 16935 12140
* 1 12140
= 16936 16937
* 689 1
= 16939 8830
spec 66 270 2089
spec 16940 314 16941
refl 16934
law 16943
subst 16938 16933 10617 16942 16944
= 1 16936
* 16935 1
* 689 736
= 16947 16948
* 4095 1
* 290 59
= 16950 16951
all 16952
spec 86 270 2089
spec 16953 314 16954
spec 16949 10617 16955
subst 16946 16934 16590 16956 16944
subst 16932 16934 16411 16945 16957
refl 16590
law 16959
subst 16931 16590 16411 16958 16960
refl 16412
law 16962
subst 16930 16411 16590 16961 16963
subst 16594 10617 16589 16928 16964
* 16444 1
* 11175 16966
* 16595 16939
= 16967 16968
* 11221 59
* 290 1
* 317 16971
= 16970 16972
all 16973
* 9617 59
* 1059 70
= 16975 16976
all 16977
all 16978
spec 534 168 2089
spec 16979 270 16980
spec 16974 4560 16981
spec 16969 16453 16982
subst 16588 16591 16412 16965 16983
refl 16474
law 16985
subst 16587 16474 16412 16984 16986
refl 16468
law 16988
subst 16586 16412 16474 16987 16989
subst 16473 16476 16459 16584 16990
+ 16465 1
= 16466 16992
refl 16464
law 16994
subst 16993 16410 16413 2089 16995
subst 16467 16468 16459 16991 16996
+ 16446 1
* 12141 16998
+ 16465 16562
= 16999 17000
* 16434 8
+ 16435 16568
= 17002 17003
all 17004
spec 74 10618 2089
spec 17005 16454 17006
spec 17001 1 17007
subst 16462 16464 16459 16997 17008
mp 16460 16461 17009
intro 17010
mp 16452 16456 17011
intro 17012
mp 16443 2089 17013
intro 17014
gen 17015
mp 16416 16432 17016
intro 17017
dne 17018
mp 16409 2089 17019
intro 17020
gen 17021
mp 16330 16400 17022
intro 17023
dne 17024
mp 16327 2089 17025
intro 17026
gen 17027
mp 232 2089 17028
intro 17029
dne 17030
intro 17031
intro 17032
intro 17033
intro 17034
gen 17035
gen 17036
gen 17037
gen 17038
mp 572 16317 17039
intro 17040
* 1510 69
= 17042 1
* 112 83
* 112 69
* 127 17045
= 17046 1
* 112 14770
* 146 148
= 1 17049
spec 16666 70 16667
refl 530
law 17052
subst 17050 530 17048 17051 17053
= 17046 6213
= 17045 1
* 17 148
= 1 17057
= 17057 1
= 17057 70
refl 14770
law 17061
subst 17060 70 6552 15881 17062
subst 17059 16260 16124 16281 17063
subst 17058 14770 16124 17064 17062
* 17 64
= 16636 1
* 1 69
= 16645 59
refl 17068
law 17070
subst 17069 69 6071 6077 17071
* 6552 5
spec 15875 5 15876
* 70 5
= 16657 6552
refl 17075
law 17077
subst 17076 70 6552 15881 17078
= 1 16657
spec 15858 5 15886
subst 17080 17075 17066 17081 17078
subst 17067 17075 17073 17079 17082
subst 17067 17073 17068 17074 17083
subst 17067 17068 16124 17072 17084
= 17045 445
refl 83
law 17087
subst 17086 59 64 15851 17088
subst 17056 17066 16124 17085 17089
subst 17056 16124 14770 17065 17090
refl 17044
law 17092
subst 17055 83 14770 17091 17093
subst 17047 17048 530 17054 17094
spec 15165 59 15166
subst 17043 17044 530 17095 17096
gen 17097
gen 17098
gen 17099
gen 17100
mp 535 17041 17101
intro 17102
* 17 15761
s 17104
= 6755 17105
imp 17106 89
all 17107
imp 17108 89
s 59
* 6 17110
= 17111 521
spec 17107 17110 2089
s 64
* 193 17114
* 1 1
* 1 17116
s 17117
= 17115 17118
* 6 5
s 17120
* 10857 17121
= 17122 1
+ 17116 17117
+ 17116 17124
+ 17116 17125
+ 1 17126
+ 1 17127
+ 1 17128
+ 51 17129
+ 51 17130
* 193 193
* 193 17132
s 17133
* 6 6
* 6 17135
s 17136
= 1 17137
= 17137 1
+ 17130 51
+ 519 520
+ 519 17141
+ 519 17142
+ 5 17143
+ 5 17144
+ 5 17145
+ 51 17146
+ 17147 51
= 17148 1
+ 17129 51
+ 51 17150
+ 17146 51
+ 51 17152
= 17153 243
= 17152 1
+ 51 17128
+ 1 17156
spec 15288 17128 15290
+ 17128 51
+ 1 17159
+ 17145 51
+ 5 17161
= 17162 8
= 17161 1
+ 51 17127
+ 1 17165
spec 15288 17127 15290
+ 17127 51
+ 1 17168
+ 17144 51
+ 5 17170
= 17171 8
= 17170 1
+ 51 17126
+ 1 17174
spec 15288 17126 15290
+ 17126 51
+ 1 17177
+ 17143 51
+ 5 17179
= 17180 8
= 17179 1
+ 51 17125
+ 17116 17183
+ 519 243
+ 519 1
+ 51 17186
= 17185 17187
+ 15761 8
+ 15761 1
+ 5 17190
= 17189 17191
all 17192
spec 34 17116 2089
spec 17193 51 17194
spec 17188 17125 17195
+ 17125 51
+ 17116 17197
+ 17142 51
+ 519 17199
= 17200 17186
= 17199 1
+ 51 17124
+ 17116 17203
spec 17188 17124 17195
+ 17124 51
+ 17116 17206
+ 17141 51
+ 519 17208
= 17209 17186
= 17208 1
+ 51 17117
+ 17116 17212
spec 17188 17117 17195
+ 17117 51
+ 17116 17215
+ 520 51
+ 519 17217
= 17218 17186
+ 520 1
+ 1 520
= 17220 17221
spec 15 17117 2089
spec 17222 51 17223
refl 17216
law 17225
subst 17219 17215 17212 17224 17226
+ 17141 1
+ 519 17220
= 17228 17229
+ 15761 5
+ 17231 1
= 17232 17189
all 17233
spec 23 17116 2089
spec 17234 17117 17235
spec 17230 51 17236
subst 17211 17216 17213 17227 17237
subst 17211 17213 17203 17214 17238
refl 17207
law 17240
subst 17210 17206 17203 17239 17241
+ 17142 1
+ 519 17228
= 17243 17244
spec 17234 17124 17235
spec 17245 51 17246
subst 17202 17207 17204 17242 17247
subst 17202 17204 17183 17205 17248
refl 17198
law 17250
subst 17201 17197 17183 17249 17251
+ 17143 1
+ 519 17243
= 17253 17254
spec 17234 17125 17235
spec 17255 51 17256
subst 17182 17198 17184 17252 17257
subst 17182 17184 17174 17196 17258
refl 17178
law 17260
subst 17181 17177 17174 17259 17261
+ 17144 1
+ 5 17253
= 17263 17264
spec 22 17126 13805
spec 17265 51 17266
subst 17173 17178 17175 17262 17267
subst 17173 17175 17165 17176 17268
refl 17169
law 17270
subst 17172 17168 17165 17269 17271
+ 17145 1
+ 5 17263
= 17273 17274
spec 22 17127 13805
spec 17275 51 17276
subst 17164 17169 17166 17272 17277
subst 17164 17166 17156 17167 17278
refl 17160
law 17280
subst 17163 17159 17156 17279 17281
+ 17146 1
+ 5 17273
= 17283 17284
spec 22 17128 13805
spec 17285 51 17286
subst 17155 17160 17157 17282 17287
subst 17155 17157 17130 17158 17288
refl 17151
law 17290
subst 17154 17150 17130 17289 17291
+ 17147 1
+ 51 17283
= 17293 17294
spec 15810 17129 15811
spec 17295 51 17296
subst 17149 17151 17131 17292 17297
s 17130
= 1 17148
+ 17130 0
s 17301
+ 17147 0
s 17303
= 17304 193
add0 17130
law 17306
refl 17302
law 17308
subst 17305 17301 17130 17307 17309
addS 17130 0
law 17311
subst 17149 17302 17299 17310 17312
refl 17140
law 17314
subst 17300 17140 17299 17313 17315
= 17137 193
= 17136 1
+ 1 17116
+ 1 17319
+ 51 17320
* 243 17321
+ 5 519
+ 5 17323
+ 51 17324
* 2095 17325
= 17326 1
+ 1 17125
+ 17321 17328
+ 5 17142
+ 17325 17330
= 17331 1
+ 17320 17328
+ 51 17333
+ 17324 17330
+ 51 17335
= 17336 243
= 17335 1
+ 17319 17328
+ 1 17339
+ 17323 17330
+ 5 17341
= 17342 8
= 17341 1
+ 17116 17328
+ 1 17345
+ 519 17330
+ 5 17347
= 17348 8
+ 519 8
+ 5 17186
= 17350 17351
spec 17193 1 17194
spec 17352 17125 17353
refl 17346
law 17355
subst 17349 17345 17127 17354 17356
+ 17323 1
= 17358 17351
spec 22 17116 13805
spec 17359 17328 17360
subst 17344 17346 17128 17357 17361
refl 17340
law 17363
subst 17343 17339 17128 17362 17364
+ 17324 1
+ 5 17358
= 17366 17367
spec 22 17319 13805
spec 17368 17328 17369
subst 17338 17340 17129 17365 17370
refl 17334
law 17372
subst 17337 17333 17129 17371 17373
+ 17325 1
+ 51 17366
= 17375 17376
spec 15810 17320 15811
spec 17377 17328 17378
subst 17332 17334 17130 17374 17379
* 51 17321
* 1 17321
+ 17381 17382
* 51 17325
* 5 17325
+ 17384 17385
= 17386 1
+ 17321 17382
+ 17325 17385
= 17389 17375
= 17385 1
* 1 17320
+ 52 17392
* 5 17324
+ 13855 17394
= 17395 1
+ 1 17392
+ 5 17394
= 17398 8
= 17394 1
* 1 17319
+ 17116 17401
* 5 17323
+ 519 17403
= 17404 17186
* 5 8
+ 519 59
= 17406 17407
spec 73 1 13907
spec 17408 17116 17409
refl 17402
law 17411
subst 17405 17401 17124 17410 17412
spec 17408 17319 17409
subst 17400 17402 17125 17413 17414
refl 17397
law 17416
subst 17399 17392 17125 17415 17417
+ 1 17394
= 17395 17419
refl 17393
law 17421
subst 17420 52 1 13915 17422
subst 17396 17397 17328 17418 17423
spec 13922 17320 13923
subst 17391 17393 17328 17424 17425
refl 17388
law 17427
subst 17390 17382 17328 17426 17428
+ 1 17385
= 17386 17430
= 17384 1
* 51 17320
+ 15929 17433
* 51 17324
+ 15929 17435
= 17436 1
+ 51 17433
+ 51 17435
= 17439 243
= 17435 1
* 51 17319
+ 55 17442
* 51 17323
+ 255 17444
= 17445 1
+ 1 17442
+ 5 17444
= 17448 8
= 17444 1
* 51 17116
+ 55 17451
* 51 519
+ 255 17453
= 17454 1
+ 1 17451
+ 5 17453
= 17457 8
spec 56 17116 2089
refl 17456
law 17460
subst 17458 17451 17116 17459 17461
+ 1 17453
= 17454 17463
refl 17452
law 17465
subst 17464 55 1 7620 17466
subst 17455 17456 17319 17462 17467
spec 15256 1 15257
spec 15255 17116 17469
subst 17450 17452 17319 17468 17470
refl 17447
law 17472
subst 17449 17442 17319 17471 17473
+ 1 17444
= 17445 17475
refl 17443
law 17477
subst 17476 55 1 7620 17478
subst 17446 17447 17320 17474 17479
spec 15255 17319 17469
subst 17441 17443 17320 17480 17481
refl 17438
law 17483
subst 17440 17433 17320 17482 17484
+ 1 17435
= 17436 17486
refl 17434
law 17488
subst 17487 15929 51 15944 17489
subst 17437 17438 17321 17485 17490
spec 15951 17320 15952
subst 17432 17434 17321 17491 17492
refl 17383
law 17494
subst 17431 17381 17321 17493 17495
subst 17387 17388 17329 17429 17496
spec 14021 1 14022
spec 14020 17321 17498
subst 17327 17383 17329 17497 17499
subst 17327 17329 17130 17380 17500
* 243 17132
* 2095 17135
= 17503 14018
= 17135 1
* 243 243
* 2095 2095
= 17507 1
+ 243 17319
spec 15809 17319 16367
* 1 243
+ 15949 17511
* 51 2095
* 5 2095
+ 17513 17514
= 17515 1
+ 243 17511
+ 2095 17514
= 17518 15808
= 17514 1
+ 52 17116
+ 13855 519
+ 1 519
= 17522 17523
refl 17521
law 17525
subst 17524 52 1 13915 17526
spec 13922 1 13923
subst 17520 17521 17319 17527 17528
refl 17517
law 17530
subst 17519 17511 17319 17529 17531
+ 1 17514
= 17515 17533
= 17513 1
+ 15929 255
= 17536 1
+ 51 55
+ 51 255
= 17539 243
refl 17538
law 17541
subst 17540 55 1 7620 17542
+ 1 255
= 17536 17544
refl 15950
law 17546
subst 17545 15929 51 15944 17547
subst 17537 17538 243 17543 17548
spec 15951 1 15952
subst 17535 15950 243 17549 17550
refl 17512
law 17552
subst 17534 15949 243 17551 17553
subst 17516 17517 17509 17532 17554
spec 14020 243 17498
subst 17508 17512 17509 17555 17556
subst 17508 17509 17321 17510 17557
* 243 193
* 2095 6
= 17560 14018
refl 17559
law 17562
subst 17561 193 243 16389 17563
* 1 6
= 17135 17565
refl 17132
law 17567
subst 17566 193 243 16389 17568
subst 17505 17559 17506 17564 17569
subst 17505 17506 17321 17558 17570
refl 17502
law 17572
subst 17504 17132 17321 17571 17573
* 1 17135
= 17136 17575
refl 17133
law 17577
subst 17576 193 243 16389 17578
subst 17318 17502 17322 17574 17579
subst 17318 17322 17130 17501 17580
refl 17134
law 17582
subst 17317 17133 17130 17581 17583
subst 17139 17299 17140 17316 17584
subst 17139 17140 17131 17298 17585
subst 17138 17134 17131 17586 17583
+ 51 243
+ 51 17319
* 17588 17589
+ 51 2095
+ 51 17323
* 17591 17592
= 17593 1
+ 1 17328
+ 51 17595
+ 17589 17596
+ 5 17330
+ 51 17598
+ 17592 17599
= 17600 1
+ 17319 17596
+ 51 17602
+ 17323 17599
+ 51 17604
= 17605 243
= 17604 1
+ 17116 17596
+ 1 17608
+ 519 17599
+ 5 17610
= 17611 8
= 17610 1
+ 17116 17595
+ 51 17614
+ 519 17598
+ 51 17616
= 17617 243
= 17616 1
spec 17352 17328 17353
subst 17619 17346 17128 17357 17620
refl 17615
law 17622
subst 17618 17614 17128 17621 17623
spec 17188 17595 17195
subst 17613 17615 17156 17624 17625
refl 17609
law 17627
subst 17612 17608 17156 17626 17628
spec 17359 17596 17360
subst 17607 17609 17157 17629 17630
subst 17607 17157 17130 17158 17631
refl 17603
law 17633
subst 17606 17602 17130 17632 17634
+ 17592 1
+ 51 17358
= 17636 17637
spec 15810 17319 15811
spec 17638 17596 17639
subst 17601 17603 17131 17635 17640
* 51 17589
* 243 17589
+ 17642 17643
* 51 17592
* 2095 17592
+ 17645 17646
= 17647 1
+ 17589 17643
+ 17592 17646
= 17650 17636
= 17646 1
+ 1 17124
+ 17589 17653
+ 5 17141
+ 17592 17655
= 17656 1
+ 17319 17653
+ 51 17658
+ 17323 17655
+ 51 17660
= 17661 243
= 17660 1
+ 17116 17653
+ 1 17664
+ 519 17655
+ 5 17666
= 17667 8
spec 17352 17124 17353
refl 17665
law 17670
subst 17668 17664 17328 17669 17671
spec 17359 17653 17360
subst 17663 17665 17595 17672 17673
refl 17659
law 17675
subst 17662 17658 17595 17674 17676
spec 17638 17653 17639
subst 17657 17659 17596 17677 17678
* 1 17589
+ 17642 17680
* 5 17592
+ 17645 17682
= 17683 1
+ 17589 17680
+ 17592 17682
= 17686 17636
= 17682 1
+ 52 17401
+ 13855 17403
= 17690 1
+ 1 17401
+ 5 17403
= 17693 8
refl 17692
law 17695
subst 17694 17401 17124 17410 17696
+ 1 17403
= 17690 17698
refl 17689
law 17700
subst 17699 52 1 13915 17701
subst 17691 17692 17653 17697 17702
spec 13922 17319 13923
subst 17688 17689 17653 17703 17704
refl 17685
law 17706
subst 17687 17680 17653 17705 17707
+ 1 17682
= 17683 17709
= 17645 1
+ 15929 17442
+ 15929 17444
= 17713 1
+ 51 17442
+ 51 17444
= 17716 243
refl 17715
law 17718
subst 17717 17442 17319 17471 17719
= 17713 17475
refl 17712
law 17722
subst 17721 15929 51 15944 17723
subst 17714 17715 17589 17720 17724
spec 15951 17319 15952
subst 17711 17712 17589 17725 17726
refl 17681
law 17728
subst 17710 17642 17589 17727 17729
subst 17684 17685 17654 17708 17730
spec 14020 17589 17498
subst 17652 17681 17654 17731 17732
subst 17652 17654 17596 17679 17733
refl 17649
law 17735
subst 17651 17643 17596 17734 17736
+ 1 17646
= 17647 17738
refl 17644
law 17740
subst 17739 17642 17589 17727 17741
subst 17648 17649 17597 17737 17742
* 17591 1
+ 55 14018
= 17744 17745
spec 14021 243 14022
spec 17746 17589 17747
subst 17594 17644 17597 17743 17748
subst 17594 17597 17131 17641 17749
* 193 1
s 17751
* 17588 17752
* 17591 17121
= 17754 17744
= 17121 1
+ 17319 51
+ 17323 51
= 17758 1
+ 51 17116
+ 1 17760
spec 15288 17116 15290
+ 17116 51
+ 1 17763
+ 519 51
+ 5 17765
= 17766 8
= 17186 17523
spec 15 17116 2089
spec 17768 51 17769
refl 17764
law 17771
subst 17767 17763 17760 17770 17772
spec 17359 51 17360
subst 17759 17764 17761 17773 17774
subst 17759 17761 17589 17762 17775
s 17319
= 1 17758
+ 17319 0
s 17779
+ 17323 0
s 17781
= 17782 193
add0 17319
law 17784
refl 17780
law 17786
subst 17783 17779 17319 17785 17787
addS 17319 0
law 17789
subst 17759 17780 17777 17788 17790
refl 17757
law 17792
subst 17778 17757 17777 17791 17793
= 17121 193
= 17120 1
* 243 1
* 2095 5
= 17798 1
+ 55 17116
+ 255 519
= 17801 17523
refl 17800
law 17803
subst 17802 55 1 7620 17804
spec 14020 1 17498
subst 17799 17800 17319 17805 17806
= 17120 64
refl 17751
law 17809
subst 17808 193 243 16389 17810
subst 17796 17797 17319 17807 17811
refl 17752
law 17813
subst 17795 17751 17319 17812 17814
subst 17756 17777 17757 17794 17815
subst 17756 17757 17589 17776 17816
refl 17753
law 17818
subst 17755 17752 17589 17817 17819
* 1 17121
= 17122 17821
s 193
= 10857 1
+ 243 51
+ 2095 51
= 17826 1
+ 51 16371
+ 51 2092
= 17829 243
refl 17828
law 17831
subst 17830 16371 243 16373 17832
spec 15809 51 16367
subst 17827 17828 17588 17833 17834
s 243
= 1 17826
+ 243 0
s 17838
+ 2095 0
s 17840
= 17841 193
add0 243
law 17843
refl 17839
law 17845
subst 17842 17838 243 17844 17846
addS 243 0
law 17848
subst 17827 17839 17836 17847 17849
refl 17825
law 17851
subst 17837 17825 17836 17850 17852
= 10857 193
refl 17823
law 17855
subst 17854 193 243 16389 17856
subst 17824 17836 17825 17853 17857
subst 17824 17825 17588 17835 17858
* 17823 17752
refl 17860
law 17861
subst 17822 17823 17588 17859 17862
subst 17123 17753 17590 17820 17863
subst 17123 17590 17131 17750 17864
subst 17123 17131 17134 17587 17865
subst 17119 193 5 7077 17866
mp 17112 17113 17867
intro 17868
mp 17109 2089 17869
intro 17870
gen 17871
mp 196 7063 17872
intro 17873
dne 17874
intro 17875
gen 17876
mp 527 17103 17877
intro 17878
spec 198 1 2089
mp 192 17880 7011
intro 17881
gen 17882
mp 518 17879 17883
intro 17884
imp 505 89
all 17886
= 12517 17
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 781 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
* 193 5
spec 495 17898 2089
spec 17897 17 17899
imp 789 89
all 17901
imp 17902 89
spec 17901 1 2089
imp 12524 789
* 552 1
+ 17906 5
= 17907 270
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 10345 17912
imp 17913 89
imp 17914 10354
all 17915
= 498 689
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 280 17921
imp 17922 89
= 689 282
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 280 17928
imp 17929 89
imp 17923 17930
all 17931
all 17932
spec 509 112 2089
spec 17933 17 17934
spec 17916 5 17935
spec 17905 1 17936
mp 505 17937 2089
mp 289 17904 17938
intro 17939
mp 17903 2089 17940
intro 17941
gen 17942
mp 17887 17900 17943
intro 17944
dne 17945
gen 17946
gen 17947
gen 17948
mp 516 17885 17949
intro 17950
mp 504 2089 12663
intro 17952
dne 17953
mp 280 2089 17954
mp 502 2089 2089
intro 17956
intro 17957
mp 504 2089 17958
intro 17959
dne 17960
spec 635 1 2089
= 1 12676
subst 17963 498 127 2089 12684
subst 6731 498 282 12685 17964
mp 283 17962 17965
intro 17966
mp 637 2089 17967
intro 17968
gen 17969
mp 501 17961 17970
intro 17971
dne 17972
mp 286 17955 17973
intro 17974
intro 17975
gen 17976
gen 17977
gen 17978
gen 17979
mp 510 17951 17980
intro 17981
= 484 168
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 482 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 494 17992
all 17993
= 7082 0
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 7081 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
ind 494
+ 58 0
= 18006 0
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 435 18011
imp 18012 89
spec 18002 0 2089
mp 435 2089 16332
* 193 0
+ 18016 0
= 18017 0
spec 18008 0 2089
* 6 0
+ 18020 0
= 18021 1
mul0 193
law 18023
add0 18016
law 18025
subst 18022 18016 0 18024 18026
mp 18018 18019 18027
intro 18028
mp 18010 18015 18029
intro 18030
mp 18013 18014 18031
intro 18032
mp 18004 18005 18033
+ 736 5
= 18035 314
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
imp 7097 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
mp 488 2089 2089
intro 18046
intro 18047
mp 490 2089 18048
intro 18049
dne 18050
+ 12715 5
= 18052 316
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 7112 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
= 6 314
imp 18063 89
= 10560 316
imp 18065 89
all 18066
imp 18067 89
+ 736 168
= 18069 314
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 18068 18074
imp 18075 89
spec 18060 6 2089
imp 6223 89
= 10565 5
imp 18079 89
all 18080
imp 18081 89
imp 18078 18082
imp 5997 18083
spec 210 6 2089
spec 18084 314 18085
mp 11876 18086 2089
mp 18064 18087 2089
mp 18068 2089 18088
+ 483 6
= 18090 168
spec 18071 1 2089
+ 317 168
= 18093 1
s 484
s 12706
= 18096 193
refl 18095
law 18098
subst 18097 484 17 2089 18099
addS 483 5
law 18101
subst 18094 18095 168 18100 18102
mp 18091 18092 18103
intro 18104
mp 18073 18089 18105
intro 18106
mp 18076 18077 18107
intro 18108
mp 18062 2089 18109
intro 18110
+ 736 0
= 18112 314
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 6690 18117
imp 18118 89
spec 18060 0 2089
spec 435 112 2089
mp 6690 2089 18121
* 314 193
+ 18123 0
= 18124 168
spec 18114 193 2089
+ 13129 0
= 18127 1
+ 483 314
= 12974 1
+ 64 1
+ 64 168
= 18131 18132
= 1 316
= 1 168
refl 6
law 18136
subst 18135 6 314 2089 18137
subst 18134 314 6 18138 6099
+ 58 6
refl 18140
law 18141
subst 18133 6 314 18139 18142
subst 18130 18090 168 18103 18143
mulS 314 1
law 18145
add0 18123
law 18147
subst 18128 18123 18129 18146 18148
subst 18128 18129 168 18144 18149
mp 18125 18126 18150
intro 18151
mp 18116 18122 18152
intro 18153
mp 18119 18120 18154
intro 18155
mp 18062 2089 18156
intro 18157
mp 18064 18111 18158
intro 18159
dne 18160
mp 18062 2089 18161
intro 18162
gen 18163
mp 487 18051 18164
intro 18165
dne 18166
intro 18167
mp 490 2089 12865
intro 18169
dne 18170
mp 482 18168 18171
mp 18045 2089 18172
intro 18173
gen 18174
mp 493 2089 18175
intro 18176
dne 18177
intro 18178
gen 18179
mp 17994 18034 18180
gen 18181
mp 496 17982 18182
intro 18183
= 8 314
imp 18185 89
all 18186
imp 18187 89
imp 18188 464
imp 379 18189
all 18190
imp 18191 468
imp 18192 89
imp 18193 89
imp 379 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 476 18199
all 18200
imp 1634 464
imp 379 18202
all 18203
imp 18204 200
imp 18205 89
imp 18206 89
imp 379 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
ind 476
= 59 168
imp 18214 89
all 18215
imp 18216 89
imp 1634 18217
imp 379 18218
all 18219
imp 102 89
imp 18220 18221
imp 18222 89
imp 18223 89
imp 435 18224
imp 18225 89
spec 18210 193 2089
spec 181 0 2089
spec 4152 0 7226
mp 379 18229 2089
mp 1634 18230 2089
mp 1661 18228 18231
intro 18232
dne 18233
intro 18234
intro 18235
gen 18236
mp 18220 2089 18237
mp 102 18238 12499
intro 18239
mp 18223 18015 18240
intro 18241
mp 18226 18227 18242
intro 18243
mp 18212 18213 18244
= 8 316
imp 18246 89
all 18247
imp 18248 89
imp 18249 464
imp 379 18250
all 18251
imp 18252 4594
imp 18253 89
imp 18254 89
imp 379 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
* 5 168
= 243 18261
imp 18262 89
all 18263
imp 18264 89
* 17 314
= 59 18266
imp 18267 89
all 18268
imp 18269 89
imp 18188 18270
imp 379 18271
all 18272
= 113 18261
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 18273 18278
imp 18279 89
imp 18280 89
imp 18265 18281
imp 18282 89
spec 18258 17565 2089
spec 442 6 8219
mp 379 18285 2089
spec 435 5 2089
mp 7031 18286 18287
mp 18265 2089 18288
imp 18135 89
= 70 112
imp 18291 89
all 18292
imp 18293 89
= 70 148
imp 18295 89
all 18296
imp 18297 89
imp 18294 18298
spec 456 1 2089
spec 455 5 18300
spec 18299 168 18301
imp 543 587
imp 379 18303
spec 18304 1 2089
mp 379 18305 2089
spec 458 17 15643
spec 209 168 15641
mp 18188 18308 2089
mp 18290 18309 2089
mp 482 18307 18310
mp 347 18306 18311
mp 464 18302 18312
mp 18270 2089 18313
intro 18314
= 64 18261
spec 18268 5 2089
= 6552 18266
subst 4662 1 168 2089 4664
* 1 314
= 483 18320
spec 66 168 2089
spec 18321 5 18322
subst 18318 168 1 18319 18323
mp 18316 18317 18324
intro 18325
mp 18270 2089 18326
intro 18327
mp 18290 18315 18328
intro 18329
dne 18330
intro 18331
intro 18332
gen 18333
mp 18273 2089 18334
= 8 18261
imp 18336 89
all 18337
imp 18338 89
spec 7394 1 7395
spec 5622 17565 18340
mp 121 18341 2089
spec 385 1 2089
spec 384 6 18343
mp 7031 18344 18287
mp 18339 18342 18345
mp 18277 18335 18346
intro 18347
mp 18280 18289 18348
intro 18349
mp 18283 18284 18350
intro 18351
intro 18352
mp 121 2089 2089
intro 18354
intro 18355
mp 469 2089 18356
intro 18357
dne 18358
mp 121 18353 18359
intro 18360
mp 467 2089 2089
intro 18362
intro 18363
mp 469 2089 18364
intro 18365
dne 18366
mp 467 18361 18367
intro 18368
mp 470 2089 2089
intro 18370
intro 18371
mp 472 2089 18372
intro 18373
dne 18374
mp 470 18369 18375
intro 18376
mp 472 2089 11837
intro 18378
dne 18379
mp 379 18377 18380
intro 18381
mp 473 18382 2089
mp 18260 2089 18383
intro 18384
gen 18385
mp 475 2089 18386
intro 18387
dne 18388
intro 18389
gen 18390
mp 18201 18245 18391
gen 18392
mp 478 18184 18393
intro 18394
+ 2097 1
= 18396 2092
imp 18397 89
all 18398
imp 18399 89
= 9073 18
imp 18401 89
all 18402
imp 18403 89
imp 18404 2081
all 18405
spec 166 5 2089
spec 18406 1 18407
spec 164 51 18408
= 169 2092
imp 18410 89
all 18411
imp 18412 89
= 18396 168
imp 18414 89
all 18415
imp 18416 89
+ 9027 1
= 18418 314
imp 18419 89
all 18420
imp 18421 89
= 18418 5
imp 18423 89
all 18424
imp 18425 89
imp 5997 18426
imp 18422 18427
+ 9062 1
= 18429 17
imp 18430 89
all 18431
imp 18432 89
= 18429 5
imp 18434 89
all 18435
imp 18436 89
imp 108 18437
imp 18433 18438
all 18439
spec 125 2092 2089
spec 18440 6 18441
spec 18428 16371 18442
= 2092 6
imp 6224 18426
spec 110 2092 2089
spec 18445 6 18446
subst 18135 6 2095 6239 18137
subst 6224 2095 6 18448 2101
mp 18444 18447 18449
mp 18417 18443 18450
= 7 2092
imp 18452 89
all 18453
imp 18454 89
imp 186 5997
imp 6739 18456
spec 7440 193 7441
spec 18457 16371 18458
mp 173 18459 2089
= 193 16371
imp 16370 186
spec 110 193 2089
spec 18462 16371 18463
subst 16374 16371 243 16373 16387
subst 16370 243 16371 18465 16389
mp 18461 18464 18466
mp 18455 18460 18467
mp 18413 18451 18468
mp 18400 18409 18469
intro 18470
gen 18471
gen 18472
mp 460 18395 18473
intro 18474
= 6213 528
imp 18476 89
all 18477
imp 18478 89
* 112 64
= 18480 69
spec 18477 64 2089
* 127 6071
= 18483 1
* 445 5
* 1520 17
= 18486 6552
refl 18485
law 18488
subst 18487 445 17 2089 18489
= 1 18486
spec 8949 5 8955
subst 18491 18485 18480 18492 18489
subst 18484 18485 69 18490 18493
mp 18481 18482 18494
intro 18495
mp 18479 2089 18496
intro 18497
gen 18498
mp 448 2089 18499
intro 18500
dne 18501
intro 18502
gen 18503
gen 18504
gen 18505
mp 457 18475 18506
intro 18507
+ 15929 1
= 18509 69
imp 18510 89
all 18511
imp 18512 89
= 243 15929
imp 18514 89
all 18515
imp 18516 89
= 18509 5
imp 18518 89
all 18519
imp 18520 89
imp 18521 379
imp 18517 18522
spec 4153 15929 4154
spec 18523 59 18524
= 51 15929
= 51 1
imp 18527 379
spec 110 51 2089
spec 18528 15929 18529
= 1 15929
refl 15929
law 18532
subst 18531 15929 51 15944 18533
mp 18526 18530 18534
mp 18517 18525 18535
= 18509 148
imp 18537 89
all 18538
imp 18539 89
imp 379 18540
imp 664 18541
= 13397 1520
imp 18543 89
all 18544
imp 18545 89
imp 108 18546
imp 539 18547
all 18548
spec 13412 5 13413
spec 18549 51 18550
spec 18542 1 18551
mp 247 18552 2089
mp 379 18553 2089
mp 18513 18536 18554
intro 18555
intro 18556
gen 18557
gen 18558
mp 444 18508 18559
intro 18560
gen 7037
mp 436 18561 18562
intro 18563
= 51 262
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 260 18569
imp 18570 89
= 51 282
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 280 18576
imp 18577 89
s 348
+ 18579 1
= 18580 296
imp 18581 89
all 18582
imp 18583 89
+ 301 348
= 51 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 18584 18590
imp 18591 89
imp 18578 18592
imp 398 18593
all 18594
all 18595
imp 18571 89
imp 18596 18597
imp 18598 89
imp 18599 89
imp 18571 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
spec 428 51 2089
s 15929
= 238 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 51
= 51 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
* 168 51
s 18621
= 7 18622
imp 18623 89
all 18624
imp 18625 89
* 1 18622
+ 18627 5
= 51 18628
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
imp 18626 18633
imp 18634 89
s 1662
+ 18636 1
* 294 51
s 18638
= 18637 18639
imp 18640 89
all 18641
imp 18642 89
* 1 18639
+ 18644 1662
= 51 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
imp 18643 18650
imp 18651 89
imp 18635 18652
imp 398 18653
all 18654
all 18655
imp 18620 89
imp 18656 18657
imp 18658 89
imp 18659 89
imp 18620 18660
imp 18661 89
spec 18603 51 2089
+ 237 0
= 18664 18607
spec 18609 0 2089
= 18664 1
+ 51 51
= 1 18607
= 18607 1
= 1 18668
= 18668 1
+ 51 0
s 18673
= 18674 193
add0 51
law 18676
refl 18674
law 18678
subst 18675 18673 51 18677 18679
addS 51 0
law 18681
subst 18672 18674 237 18680 18682
refl 18668
law 18684
subst 18671 18668 237 18683 18685
= 18607 193
refl 18607
law 18688
subst 18687 15929 51 15944 18689
subst 18670 237 18668 18686 18690
subst 18669 18607 18668 18691 18689
+ 18668 0
add0 18668
law 18694
= 18664 5014
refl 18664
law 18697
subst 18696 237 18668 18686 18698
subst 18667 18693 18668 18695 18699
subst 18667 18668 18607 18692 18700
mp 18665 18666 18701
intro 18702
mp 18611 2089 18703
* 0 18607
+ 18705 51
= 51 18706
spec 18615 0 2089
= 1 18706
= 18706 1
+ 0 51
spec 3 51 2089
= 18706 16371
= 18705 1
* 0 18668
spec 49 18668 2089
= 18705 48
refl 18705
law 18718
subst 18717 18607 18668 18691 18719
subst 18714 18715 0 18716 18720
refl 18706
law 18722
subst 18713 18705 0 18721 18723
subst 18710 18711 51 18712 18724
subst 18709 18706 51 18725 18723
mp 18707 18708 18726
intro 18727
mp 18617 18704 18728
intro 18729
mp 18620 2089 18730
mp 18656 2089 11927
mp 18620 18732 18730
intro 18733
mp 18659 18731 18734
intro 18735
mp 18662 18663 18736
intro 18737
mp 18605 18606 18738
intro 18739
gen 18740
mp 431 18564 18741
intro 18742
= 1605 17
imp 18744 89
all 18745
imp 18746 89
= 113 148
imp 18748 89
all 18749
imp 18750 89
= 128 146
imp 18752 89
all 18753
imp 18754 89
imp 5835 800
imp 18755 18756
spec 7394 70 7395
spec 18757 5 18758
= 128 1520
imp 18760 89
all 18761
imp 18762 89
imp 379 18763
spec 385 17 2089
spec 18764 1 18765
mp 379 18766 6955
mp 18751 18759 18767
= 148 1
imp 18769 5835
spec 110 70 2089
spec 18770 5 18771
mp 387 18772 2089
mp 18747 18768 18773
intro 18774
mul0 17
law 18776
= 148 445
refl 70
law 18779
subst 18778 1 0 2089 18780
subst 18769 4929 0 18777 18781
= 1 148
subst 18783 70 5 2089 18780
subst 1527 70 0 18782 18784
mp 253 2089 18785
intro 18786
mp 192 18775 18787
mp 117 2089 18788
intro 18789
gen 18790
mp 389 2089 18791
intro 18792
dne 18793
intro 18794
intro 18795
gen 18796
gen 18797
mp 394 18743 18798
intro 18799
+ 6193 1
= 18801 69
imp 18802 89
all 18803
imp 18804 89
= 25 6193
imp 18806 89
all 18807
imp 18808 89
= 113 6195
imp 18810 89
all 18811
imp 18812 89
+ 6195 1
= 18814 5
imp 18815 89
all 18816
imp 18817 89
imp 18818 121
imp 18813 18819
spec 5623 13855 5624
spec 18820 59 18821
= 5 13855
imp 1527 121
spec 110 5 2089
spec 18824 13855 18825
= 1 6193
refl 13855
law 18828
subst 18827 13855 5 8749 18829
mp 18823 18826 18830
mp 18809 18822 18831
= 18814 148
imp 18833 89
all 18834
imp 18835 89
imp 379 18836
imp 4517 18837
all 5857
= 5859 148
imp 18840 89
all 18841
imp 18842 89
imp 108 18843
imp 6730 18844
all 18845
all 18846
spec 157 5 2089
spec 18847 5 18848
spec 18839 51 18849
spec 18838 1 18850
mp 11868 18851 11870
mp 379 18852 2089
mp 18805 18832 18853
intro 18854
gen 18855
gen 18856
mp 386 18800 18857
intro 18858
mp 366 2089 2089
intro 18860
intro 18861
mp 368 2089 18862
intro 18863
dne 18864
mp 363 2089 2089
intro 18866
intro 18867
mp 365 18865 18868
intro 18869
dne 18870
mp 242 18871 2089
mp 247 18872 2089
intro 18873
intro 18874
intro 18875
gen 18876
gen 18877
gen 18878
mp 375 18859 18879
intro 18880
imp 4662 89
spec 209 5 15641
imp 468 347
spec 206 5 2089
spec 18884 1 18885
mp 200 18886 2089
mp 204 18883 18887
spec 18824 1 18825
subst 4662 1 5 2089 4664
mp 104 18889 18890
mp 108 2089 18891
intro 18892
mp 18882 18888 18893
intro 18894
gen 18895
gen 18896
mp 236 18881 18897
intro 18898
imp 1424 216
imp 132 191
imp 18901 89
imp 18900 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
spec 18905 1 2089
intro 2089
mp 220 2089 18909
mp 117 2089 2089
intro 18911
dne 18912
intro 18913
mp 221 18910 18914
intro 18915
mp 224 18908 18916
intro 18917
mp 18907 2089 18918
intro 18919
gen 18920
mp 203 18887 18921
intro 18922
dne 18923
mp 227 2089 18924
intro 18925
= 5014 5
imp 204 18927
imp 108 1652
imp 18929 89
imp 18928 18930
imp 18931 89
spec 225 0 2089
= 6225 1
spec 213 5 5600
mp 204 18935 2089
mp 108 18936 2089
subst 18934 1 5 18937 16379
intro 18938
mp 18928 2089 18939
mp 18929 18940 4999
intro 18941
mp 18932 18933 18942
intro 18943
mp 227 2089 18944
intro 18945
mp 200 18926 18946
intro 18947
dne 18948
gen 18949
gen 18950
mp 229 18899 18951
intro 18952
spec 7440 1 7441
spec 15427 5 18954
spec 10838 1 10839
mp 108 18956 2089
mp 187 18957 2089
mp 186 18955 18958
mp 204 18959 2089
mp 7426 7427 18960
intro 18961
dne 18962
intro 18963
intro 18964
gen 18965
gen 18966
mp 215 18953 18967
intro 18968
mp 192 17880 2089
spec 1580 1 2089
+ 316 5
= 18972 1
= 1 133
refl 135
law 18975
subst 18974 135 17 2089 18976
subst 1468 17 135 18977 4445
= 18972 128
+ 51 6189
+ 112 193
+ 127 6
= 1 18982
= 18982 1
+ 127 2095
= 18985 1
+ 51 6151
= 18987 243
spec 14247 1 14248
refl 9053
law 18990
subst 18988 113 6189 18989 18991
+ 127 243
+ 51 128
= 18993 18994
spec 14259 51 14260
spec 18995 1 18996
subst 18986 9053 18980 18992 18997
= 18982 128
refl 18981
law 19000
subst 18999 193 243 16389 19001
subst 18984 9052 18980 18998 19002
subst 18983 18981 18980 19003 19001
+ 9001 1
+ 9050 5
= 19006 1
+ 9050 1
= 19008 18994
spec 15810 112 15811
spec 19009 1 19010
subst 19007 9053 18980 18992 19011
= 18972 13
refl 315
law 19014
subst 19013 314 9001 14831 19015
subst 18973 19005 18980 19012 19016
subst 18973 18980 18981 19004 19017
subst 18979 193 5 7077 19018
subst 18973 135 17 18978 19019
mp 1362 18971 19020
intro 19021
mp 1582 2089 19022
intro 19023
gen 19024
mp 196 18970 19025
intro 19026
dne 19027
mp 1365 2089 19028
intro 19029
= 112 113
subst 19031 0 1 4665 8787
subst 2094 25 5 2089 19032
mp 37 2089 19033
intro 19034
dne 19035
mp 1365 2089 19036
intro 19037
mp 192 19030 19038
intro 19039
dne 19040
mp 1365 2089 19041
intro 19042
gen 19043
mp 107 2089 19044
intro 19045
dne 19046
intro 19047
intro 19048
gen 19049
gen 19050
mp 211 18969 19051
intro 19052
= 8 168
imp 19054 89
all 19055
imp 19056 89
imp 1441 19057
all 19058
imp 206 19059
all 19060
imp 97 89
imp 19062 1634
all 19063
ind 206
mp 97 2089 4447
intro 19066
dne 19067
intro 19068
gen 19069
mp 19064 19065 19070
= 25 314
imp 19072 89
all 19073
imp 19074 89
spec 174 17 7587
spec 4595 1 2089
imp 800 6714
spec 175 17 2089
spec 19078 1 19079
mp 121 19080 2089
subst 1369 193 5 7077 19081
mp 1365 2089 19082
intro 19083
mp 468 19077 19084
mp 347 19076 19085
subst 18249 193 5 7077 19086
mp 19075 2089 19087
intro 19088
gen 19089
mp 196 18970 19090
intro 19091
dne 19092
mp 19057 2089 19093
intro 19094
spec 97 6 2089
subst 18188 0 1 4665 19096
mp 19057 2089 19097
intro 19098
mp 192 19095 19099
intro 19100
dne 19101
intro 19102
gen 19103
intro 19104
gen 19105
mp 19061 19071 19106
mp 207 19053 19107
intro 19108
= 193 0
imp 19110 89
= 6 193
imp 19112 89
all 19113
imp 19114 89
imp 19111 19115
imp 198 19116
all 19117
imp 1652 89
= 0 193
imp 19120 89
all 19121
imp 19122 89
imp 19119 19123
ind 198
mp 1652 2089 4423
intro 19126
dne 19127
intro 19128
mp 19124 19125 19129
= 193 193
spec 19113 1 2089
refl 193
law 19133
mp 19131 19132 19134
intro 19135
intro 19136
intro 19137
gen 19138
mp 19118 19130 19139
mp 199 19109 19140
intro 19141
mp 186 18955 2089
spec 110 1 2089
spec 109 5 19144
subst 1487 5 1 2089 2741
mp 4662 19145 19146
mp 204 19143 19147
mp 7426 7427 19148
intro 19149
intro 19150
gen 19151
gen 19152
mp 190 19142 19153
intro 19154
nz 1
law 19156
+ 5 193
= 19158 6225
+ 1 6
= 19160 5014
= 6 0
imp 19161 19162
+ 1 168
= 19164 13
= 168 5
imp 19165 19166
all 19167
spec 46 193 2089
spec 19168 0 19169
spec 19163 5 19170
+ 17 6
= 19172 1
= 1 6227
refl 6225
law 19175
subst 19174 6225 5 6231 19176
subst 16346 5 6225 19177 2089
+ 17 2095
= 19179 1
+ 17 243
= 19181 16355
spec 14101 51 14102
spec 19182 1 19183
subst 19180 15287 16343 16353 19184
= 19172 25
refl 19158
law 19187
subst 19186 193 243 16389 19188
subst 19173 15286 16343 19185 19189
subst 19173 16343 7 16365 19190
subst 19173 7 6225 19178 19191
mp 19159 19171 19192
mp 19110 19157 19193
mp 89 2089 19194
intro 19195
gen 19196
mp 179 2089 19197
intro 19198
dne 19199
intro 19200
gen 19201
mp 182 19155 19202
intro 19203
spec 6737 1 2089
= 6322 193
subst 7330 25 5 2089 7333
subst 1487 5 25 19207 2741
= 6322 1
+ 51 42
s 25
= 1 6323
= 6323 1
+ 42 51
+ 7269 51
= 19215 1
+ 1 6185
spec 15288 17 15290
+ 1 2097
+ 5 9027
= 19220 8
refl 19219
law 19222
subst 19221 2097 6185 9026 19223
= 7270 14099
spec 22 17 13805
spec 19225 51 19226
subst 19216 19219 19217 19224 19227
subst 19216 19217 19210 19218 19228
s 42
= 1 19215
+ 42 0
s 19232
+ 7269 0
s 19234
= 19235 193
add0 42
law 19237
refl 19233
law 19239
subst 19236 19232 42 19238 19240
addS 42 0
law 19242
subst 19216 19233 19230 19241 19243
refl 19214
law 19245
subst 19231 19214 19230 19244 19246
= 6323 193
refl 19211
law 19249
subst 19248 25 42 7331 19250
subst 19213 19230 19214 19247 19251
subst 19213 19214 19210 19229 19252
subst 19212 19211 19210 19253 19250
+ 9001 5
= 19255 1
+ 51 135
= 19257 243
refl 16355
law 19259
subst 19258 25 42 7331 19260
= 19005 9053
spec 15810 17 15811
spec 19262 1 19263
subst 19256 16355 19210 19261 19264
= 6322 13
refl 169
law 19267
subst 19266 168 6185 9041 19268
subst 19209 16354 19210 19265 19269
subst 19209 19210 19211 19254 19270
subst 19206 25 5 19208 19271
mp 170 19205 19272
intro 19273
mp 6739 2089 19274
intro 19275
gen 19276
mp 107 2089 19277
intro 19278
dne 19279
intro 19280
gen 19281
gen 19282
mp 176 19204 19283
intro 19284
spec 130 1 2089
+ 113 5
= 19287 18
= 9073 113
= 6151 112
imp 19289 19290
= 11387 8
= 11386 5
imp 19292 19293
all 19294
spec 40 113 2089
spec 19295 17 19296
spec 19291 5 19297
+ 6151 17
= 19299 1
+ 1 7269
+ 133 5
= 1 19302
= 19302 1
+ 7292 5
= 19305 1
+ 5 6189
spec 32 112 14117
+ 17 6151
= 19309 25
refl 14099
law 19311
subst 19310 113 6189 18989 19312
+ 17 128
= 7293 19314
spec 13763 112 13764
spec 19315 1 19316
subst 19306 14099 19307 19313 19317
subst 19306 19307 19301 19308 19318
= 19302 13
spec 14247 5 14248
refl 159
law 19322
subst 19320 135 7269 19321 19323
subst 19304 7270 19301 19319 19324
subst 19303 159 19301 19325 19323
+ 6189 5
+ 5 127
+ 19328 17
= 19329 1
+ 1 135
+ 5 133
= 19332 8
refl 19331
law 19334
subst 19333 135 7269 19321 19335
+ 19328 1
= 19337 9056
spec 22 112 13805
spec 19338 5 19339
subst 19330 19331 19301 19336 19340
= 19299 42
refl 19287
law 19343
subst 19342 113 6189 18989 19344
subst 19300 19327 19301 19341 19345
subst 19300 19301 159 19326 19346
subst 19300 159 18 2089 19347
mp 19288 19298 19348
mp 114 19286 19349
intro 19350
mp 132 2089 19351
intro 19352
gen 19353
mp 162 2089 19354
intro 19355
dne 19356
intro 19357
gen 19358
gen 19359
gen 19360
mp 167 19285 19361
intro 19362
= 5100 146
imp 19364 89
all 19365
imp 19366 89
= 1938 1166
imp 19368 89
all 19369
imp 19370 89
+ 1662 6213
+ 1166 19372
= 19373 146
spec 19369 19372 2089
+ 10380 64
+ 1937 19376
= 19377 1086
= 1 13651
refl 646
law 19380
subst 19379 646 127 2089 19381
subst 6452 127 646 19382 6860
* 13651 5
+ 10380 19384
+ 1937 19385
* 13651 1
= 19386 19387
= 1 6151
refl 113
law 19390
subst 19389 113 17 2089 19391
subst 1468 17 113 19392 4445
= 19386 1
+ 1662 941
+ 6913 19395
+ 64 19396
* 646 113
* 13651 6151
= 1 19399
= 19399 1
+ 5 399
* 19402 6189
+ 17 270
* 19404 19328
= 19405 1
+ 64 1662
+ 6913 941
+ 19407 19408
+ 6071 10380
+ 981 10288
+ 19410 19411
= 19412 1
+ 1662 19408
+ 64 19414
+ 10380 19411
+ 6071 19416
= 19417 6082
+ 10380 7658
+ 981 15795
= 19419 19420
spec 16795 6913 16796
spec 19421 941 19422
refl 19415
law 19424
subst 19418 19414 19396 19423 19425
+ 19410 1
+ 6071 15795
= 19427 19428
spec 14616 1662 14617
spec 19429 19408 19430
subst 19413 19415 19397 19426 19431
* 5 6189
* 399 6189
+ 19433 19434
* 17 19328
* 270 19328
+ 19436 19437
= 19438 1
+ 19407 19434
+ 19410 19437
= 19441 19427
= 19437 1
+ 3706 1166
+ 3570 1937
= 19445 1
+ 6913 1166
+ 981 1937
= 19448 7658
spec 14330 112 14331
refl 19447
law 19451
subst 19449 1166 941 19450 19452
+ 1 1937
= 19445 19454
refl 19444
law 19456
subst 19455 3706 6913 14332 19457
subst 19446 19447 19408 19453 19458
* 270 8
+ 3570 14329
= 19460 19461
* 689 8
+ 4069 16939
= 19463 19464
all 19465
spec 74 399 2089
spec 19466 1 19467
spec 19462 112 19468
subst 19443 19444 19408 19459 19469
refl 19440
law 19471
subst 19442 19434 19408 19470 19472
+ 1 19437
= 19438 19474
= 19436 1
+ 59 1662
+ 69 10380
= 19478 16632
refl 19477
law 19480
subst 19479 59 64 15851 19481
spec 13871 1 13872
spec 72 112 19483
subst 19476 19477 19407 19482 19484
refl 19435
law 19486
subst 19475 19433 19407 19485 19487
subst 19439 19440 19409 19473 19488
* 19404 1
+ 70 14329
= 19490 19491
* 135 1
+ 445 59
= 19493 19494
all 19495
spec 80 5 2089
spec 19496 399 19497
spec 19492 6189 19498
subst 19406 19435 19409 19489 19499
subst 19406 19409 19397 19432 19500
* 19402 113
* 19404 6151
= 19503 19490
refl 19502
law 19505
subst 19504 113 6189 18989 19506
* 1 6151
= 19399 19508
spec 13963 5 13964
refl 19398
law 19511
subst 19509 646 19402 19510 19512
subst 19401 19502 19403 19507 19513
subst 19401 19403 19397 19501 19514
subst 19400 19398 19397 19515 19512
+ 6913 1662
+ 64 19517
+ 941 19518
+ 981 10380
+ 6071 19520
+ 10288 19521
= 19522 1
+ 941 19517
+ 64 19524
+ 10288 19520
+ 6071 19526
= 19527 6082
= 19526 1
+ 941 1662
+ 6913 19530
+ 10288 10380
+ 981 19532
= 19533 7658
+ 10288 1
+ 1 10288
= 19535 19536
spec 15 941 2089
spec 19537 1662 19538
refl 19531
law 19540
subst 19534 19530 19395 19539 19541
+ 10288 7658
+ 981 19535
= 19543 19544
+ 10315 8
+ 10315 1
+ 5 19547
= 19546 19548
all 19549
spec 34 941 2089
spec 19550 6913 19551
spec 19545 1662 19552
subst 19529 19531 19396 19542 19553
refl 19525
law 19555
subst 19528 19524 19396 19554 19556
+ 10288 6082
+ 6071 19535
= 19558 19559
spec 19550 64 19551
spec 19560 19517 19561
subst 19523 19525 19397 19557 19562
* 646 1
+ 1662 19564
+ 941 19565
+ 10288 19385
= 19567 19535
= 19385 1
+ 64 6913
+ 1662 19570
+ 6071 981
+ 10380 19572
= 19573 1
+ 1662 6913
+ 64 19575
+ 10380 981
+ 6071 19577
= 19578 6082
spec 16633 6913 16634
refl 19576
law 19581
subst 19579 19575 19517 19580 19582
+ 10380 6082
= 19584 19428
spec 16795 64 16796
spec 19585 6913 19586
subst 19574 19576 19518 19583 19587
= 19385 15795
= 19384 1
* 19402 1
* 19404 5
= 19592 1
+ 59 3706
+ 69 3570
= 19595 1
+ 64 3706
+ 6071 3570
= 19598 6082
refl 19597
law 19600
subst 19599 3706 6913 14332 19601
= 19595 14336
refl 19594
law 19604
subst 19603 59 64 15851 19605
subst 19596 19597 19570 19602 19606
spec 19492 1 19498
subst 19593 19594 19570 19607 19608
= 19384 64
refl 19564
law 19611
subst 19610 646 19402 19510 19612
subst 19590 19591 19570 19609 19613
refl 19565
law 19615
subst 19589 19564 19570 19614 19616
subst 19569 19571 19518 19588 19617
refl 19566
law 19619
subst 19568 19565 19518 19618 19620
+ 1 19385
= 19386 19622
+ 1166 19565
refl 19624
law 19625
subst 19623 1166 941 19450 19626
subst 19394 19566 19519 19621 19627
subst 19394 19519 19397 19563 19628
subst 19394 19397 19398 19516 19629
subst 19388 113 17 19393 19630
subst 19378 646 127 19383 19631
mp 19374 19375 19632
intro 19633
mp 19371 2089 19634
intro 19635
gen 19636
mp 116 2089 19637
intro 19638
dne 19639
mp 19367 2089 19640
intro 19641
gen 19642
mp 131 2089 19643
intro 19644
dne 19645
intro 19646
intro 19647
gen 19648
gen 19649
gen 19650
gen 19651
mp 158 19363 19652
intro 19653
= 7350 133
imp 19655 89
all 19656
imp 19657 89
+ 1169 1
= 19659 6291
imp 19660 89
all 19661
imp 19662 89
+ 6291 8
= 19664 133
spec 19661 8 2089
+ 1169 18
= 19667 6189
+ 13651 1
= 19667 19669
= 19667 1
+ 5 7309
+ 1 19672
+ 646 113
+ 13651 6151
= 1 19675
= 19675 1
+ 19402 6189
+ 19404 19328
= 19679 1
+ 1 7309
+ 5 19681
spec 32 7309 14117
+ 399 6189
+ 5 19684
+ 270 19328
+ 17 19686
= 19687 25
= 19686 1
+ 1 6291
+ 5 1169
= 19691 8
spec 13963 112 13964
refl 19690
law 19694
subst 19692 6291 7309 19693 19695
+ 689 8
+ 5 2152
= 19697 19698
all 19699
spec 34 399 2089
spec 19700 1 19701
spec 9018 112 19702
subst 19689 19690 19681 19696 19703
refl 19685
law 19705
subst 19688 19684 19681 19704 19706
+ 19404 1
+ 17 1899
= 19708 19709
spec 13763 399 13764
spec 19710 6189 19711
subst 19680 19685 19682 19707 19712
subst 19680 19682 19673 19683 19713
+ 19402 113
+ 19404 6151
= 19716 19708
refl 19715
law 19718
subst 19717 113 6189 18989 19719
+ 1 6151
= 19675 19721
refl 19674
law 19723
subst 19722 646 19402 19510 19724
subst 19677 19715 19678 19720 19725
subst 19677 19678 19673 19714 19726
subst 19676 19674 19673 19727 19724
+ 7309 13
+ 127 270
+ 19730 7308
= 19731 1
+ 1 19402
+ 112 19733
+ 5 19404
+ 127 19735
= 19736 1
+ 112 19402
+ 1 19738
+ 127 19404
+ 5 19740
= 19741 8
+ 127 25
= 19743 19314
spec 14259 5 14260
spec 19744 399 19745
refl 19739
law 19747
subst 19742 19738 19672 19746 19748
spec 9057 19402 14267
subst 19737 19739 19673 19749 19750
+ 399 13
+ 112 19752
+ 270 7308
+ 127 19754
= 19755 128
= 19754 1
+ 1 646
+ 5 13651
= 19759 8
refl 19758
law 19761
subst 19760 646 19402 19510 19762
spec 9018 5 19702
subst 19757 19758 19733 19763 19764
refl 19753
law 19766
subst 19756 19752 19733 19765 19767
+ 19730 1
+ 127 1899
= 19769 19770
+ 646 1
= 19772 14256
all 19773
spec 23 112 2089
spec 19774 399 19775
spec 19771 13 19776
subst 19732 19753 19734 19768 19777
subst 19732 19734 19673 19751 19778
+ 7309 8
+ 19730 18
= 19781 19769
refl 19780
law 19783
subst 19782 8 13 14059 19784
+ 1 18
= 19667 19786
refl 19664
law 19788
subst 19787 6291 7309 19693 19789
subst 19671 19780 19729 19785 19790
subst 19671 19729 19673 19779 19791
subst 19671 19673 19674 19728 19792
subst 19670 113 17 19393 19793
subst 19668 646 127 19383 19794
mp 19665 19666 19795
intro 19796
mp 19663 2089 19797
intro 19798
gen 19799
mp 116 2089 19800
intro 19801
dne 19802
mp 19658 2089 19803
intro 19804
gen 19805
mp 131 2089 19806
intro 19807
dne 19808
intro 19809
intro 19810
gen 19811
gen 19812
gen 19813
gen 19814
mp 145 19654 19815
intro 19816
= 9055 17
spec 6728 8 2089
+ 399 18
= 19820 1
= 19820 13
= 1 11386
subst 19823 6151 112 2089 11511
refl 112
law 19825
subst 6396 112 6151 19824 19826
+ 1 19328
+ 11386 5
= 1 19829
= 19829 1
+ 11673 5
= 19832 1
+ 5 6846
spec 32 127 14117
+ 17 646
= 19836 25
spec 9007 1 9008
refl 9056
law 19839
subst 19837 128 6846 19838 19840
+ 11673 1
+ 17 1283
= 19842 19843
spec 13763 127 13764
spec 19844 1 19845
subst 19833 9056 19834 19841 19846
subst 19833 19834 19828 19835 19847
= 19829 13
spec 9007 5 9008
refl 9073
law 19851
subst 19849 6151 19328 19850 19852
subst 19831 19337 19828 19848 19853
subst 19830 9073 19828 19854 19852
+ 127 13
+ 399 7308
= 19857 1
+ 5 11386
= 19859 8
refl 19721
law 19861
subst 19860 6151 19328 19850 19862
spec 9019 1 9020
spec 14258 5 19864
subst 19858 19721 19828 19863 19865
= 19820 1283
refl 9055
law 19868
subst 19867 8 13 14059 19869
subst 19821 19856 19828 19866 19870
subst 19821 19828 9073 19855 19871
subst 19822 6151 112 19827 19872
subst 19821 113 17 19393 19873
mp 19818 19819 19874
intro 19875
mp 6730 2089 19876
intro 19877
gen 19878
mp 116 2089 19879
intro 19880
dne 19881
mp 2081 2089 19882
intro 19883
gen 19884
mp 116 2089 19885
intro 19886
dne 19887
intro 19888
intro 19889
gen 19890
gen 19891
gen 19892
mp 126 19817 19893
intro 19894
spec 106 0 2089
= 6227 1
subst 19897 5 1 2089 6231
mp 18934 19896 19898
intro 19899
intro 19900
gen 19901
gen 19902
mp 111 19895 19903
intro 19904
= 16371 193
spec 100 51 2089
= 1 6
subst 19908 193 243 16389 19134
subst 16375 243 193 19909 16373
mp 19906 19907 19910
intro 19911
gen 19912
mp 103 19905 19913
intro 19914
spec 95 1 2089
mp 3 19916 6548
intro 19917
gen 19918
mp 98 19915 19919
intro 19920
= 5014 1
spec 90 0 2089
mp 19922 19923 16379
intro 19924
gen 19925
mp 93 19921 19926
intro 19927
* 69 193
* 5 193
* 17 19930
= 19929 19931
imp 84 19932
all 19933
* 59 0
* 1 0
* 5 19936
= 19935 19937
ind 84
* 69 0
= 19940 1
= 4929 70
= 1 5001
mul0 1
law 19944
refl 19936
law 19946
subst 19943 19936 0 19945 19947
refl 5001
law 19949
subst 19942 0 19936 19948 19950
= 1 4929
subst 19952 5001 0 5017 19950
subst 4341 5001 19937 19951 19953
mul0 59
law 19955
subst 19941 0 19937 19954 19956
mp 19938 19939 19957
* 528 6
= 19959 1
+ 82 69
* 528 5
+ 19962 528
= 19963 1
+ 83 69
+ 17045 528
= 19966 1
+ 59 5
* 17 19968
+ 69 17
* 112 19970
= 19971 445
= 1 1595
mulS 5 1
law 19974
refl 19930
law 19976
subst 19973 19930 19968 19975 19977
refl 19969
law 19979
subst 19972 19968 19930 19978 19980
= 1 19971
* 112 1454
+ 17045 445
= 19983 19984
spec 6216 59 6217
spec 19985 5 19986
subst 19982 19969 19965 19987 19980
subst 19967 19969 19931 19981 19988
= 19963 6202
refl 19961
law 19991
subst 19990 82 83 2089 19992
subst 19964 19965 19931 19989 19993
mulS 69 1
law 19995
subst 19960 19961 19931 19994 19996
intro 19997
gen 19998
mp 19934 19958 19999
gen 20000
gen 20001
mp 87 19928 20002
intro 20003
* 6158 5
= 20005 1
* 1 18
* 5 6158
= 20008 1
+ 6552 64
+ 1662 6071
= 20011 1
+ 70 64
+ 148 6071
= 20014 1605
spec 66 1 2089
spec 65 5 20016
refl 20013
law 20018
subst 20015 64 59 20017 20019
= 20011 6072
spec 65 17 20016
refl 20010
law 20023
subst 20021 6552 70 20022 20024
subst 20012 20013 77 20020 20025
* 5 113
+ 1662 59
= 20027 20028
spec 73 17 13907
spec 20029 5 20030
subst 20009 20010 77 20026 20031
* 6158 1
* 1 6158
= 20033 20034
spec 66 18 2089
spec 20035 1 20036
subst 20006 20007 77 20032 20037
gen 20038
gen 20039
gen 20040
mp 81 20004 20041
intro 20042
* 17 19158
* 17 193
+ 69 20045
= 20044 20046
imp 72 20047
all 20048
* 5 5014
+ 59 5001
= 20050 20051
ind 72
* 17 6225
= 20054 1
= 69 1
+ 59 0
+ 69 0
= 20058 1454
refl 20057
law 20060
subst 20059 0 5001 19953 20061
= 1 20058
add0 59
law 20064
subst 20063 20057 59 20065 20061
subst 20056 20057 20051 20062 20066
= 20054 70
refl 20050
law 20069
subst 20068 5014 1 16379 20070
subst 20055 59 20051 20067 20071
mp 20052 20053 20072
* 112 19172
= 20074 1
* 17 9
s 18
* 112 20077
= 20078 1
+ 68 17
* 112 18
+ 20081 112
= 20082 1
+ 71 17
+ 528 148
+ 20085 112
= 20086 1
+ 70 17
+ 69 20088
+ 148 112
+ 528 20090
= 20091 1544
* 112 6
= 1 20093
mulS 17 1
law 20095
refl 20045
law 20097
subst 20094 20045 20088 20096 20098
refl 20089
law 20100
subst 20092 20088 20045 20099 20101
+ 20085 1
+ 528 1605
= 20103 20104
+ 5086 1
+ 1510 8
= 20106 20107
all 20108
spec 23 69 2089
spec 20109 70 20110
spec 20105 17 20111
subst 20087 20089 20046 20102 20112
= 20082 6189
refl 20080
law 20115
subst 20114 68 71 2089 20116
subst 20083 20084 20046 20113 20117
mulS 17 8
law 20119
subst 20079 20080 20046 20118 20120
= 20074 445
addS 5 1
law 20123
refl 20044
law 20125
subst 20122 19158 9 20124 20126
subst 20075 20076 20046 20121 20127
intro 20128
gen 20129
mp 20049 20073 20130
gen 20131
gen 20132
mp 75 20043 20133
intro 20134
= 19930 17898
imp 65 20136
all 20137
= 19936 48
ind 65
= 5001 1
= 1 6550
spec 49 1 2089
refl 48
law 20144
subst 20142 48 0 20143 20145
subst 20141 0 48 20146 19945
mp 20139 20140 20147
= 1595 1
= 19970 1
+ 64 5
* 6 17
= 1 20152
spec 62 1 2089
spec 61 5 20154
refl 17898
law 20156
subst 20153 17898 20151 20155 20157
= 19970 42
refl 19968
law 20160
subst 20159 59 64 2089 20161
subst 20150 20151 17898 20158 20162
subst 20149 19968 17898 20163 19975
intro 20164
gen 20165
mp 20138 20148 20166
gen 20167
mp 67 20135 20168
intro 20169
* 6 193
+ 19930 193
= 20171 20172
imp 61 20173
all 20174
+ 19936 0
= 18016 20176
ind 61
= 18020 1
= 1 5002
add0 19936
law 20181
refl 20176
law 20183
subst 20180 20176 19936 20182 20184
subst 4341 19936 20176 20185 19948
subst 20179 0 20176 20186 18024
mp 20177 20178 20187
* 168 6
= 20189 1
+ 6752 168
= 20191 1
+ 60 6
+ 69 5
+ 20194 168
= 20195 1
+ 60 5
s 20197
+ 20194 17
s 20199
= 20200 1
+ 19968 1
s 20202
+ 19970 5
s 20204
= 20205 1
+ 19968 193
+ 19970 6
= 20208 19160
refl 20207
law 20210
subst 20209 19968 19930 19978 20211
= 1 20208
addS 19968 1
law 20214
subst 20213 20207 20203 20215 20211
subst 20206 20207 20172 20212 20216
= 20200 193
+ 20194 1
+ 1454 5
= 20219 20220
+ 616 1
+ 1544 5
= 20222 20223
all 20224
spec 29 59 2089
spec 20225 1 20226
spec 20221 5 20227
refl 20198
law 20229
subst 20218 20197 20202 20228 20230
subst 20201 20203 20172 20217 20231
addS 60 5
law 20233
subst 20196 20198 20172 20232 20234
= 20191 19164
subst 20236 58 60 2089 18142
subst 20192 20193 20172 20235 20237
mulS 6 1
law 20239
subst 20190 18140 20172 20238 20240
intro 20241
gen 20242
mp 20175 20188 20243
gen 20244
mp 63 20170 20245
intro 20246
* 51 193
= 20248 193
imp 56 20249
all 20250
* 51 0
= 20252 0
ind 56
mul0 51
law 20255
mp 20253 20254 20256
* 51 6
= 20258 1
+ 55 51
+ 255 51
= 20261 1
+ 55 0
s 20263
+ 255 0
s 20265
= 20266 1
s 55
= 256 193
refl 20268
law 20270
subst 20269 55 1 2089 20271
= 20266 193
add0 55
law 20274
refl 20264
law 20276
subst 20273 20263 55 20275 20277
subst 20267 20268 193 20272 20278
addS 55 0
law 20280
subst 20262 20264 193 20279 20281
mulS 51 1
law 20283
subst 20259 20260 193 20282 20284
intro 20285
gen 20286
mp 20251 20257 20287
mp 57 20247 20288
intro 20289
= 13855 1
+ 19936 1
+ 5001 5
= 20293 1
= 20293 13
refl 20292
law 20296
subst 20295 19936 0 19945 20297
subst 20294 2 1 6548 20298
mulS 1 0
law 20300
subst 20291 20292 1 20299 20301
gen 20302
mp 54 20290 20303
intro 20304
* 0 193
= 20306 0
imp 49 20307
all 20308
* 0 0
= 20310 0
ind 49
mul0 0
law 20313
mp 20311 20312 20314
* 0 6
= 20316 1
+ 48 0
+ 6550 0
= 20319 1
add0 48
law 20321
subst 20320 48 0 2089 20322
mulS 0 1
law 20324
subst 20317 20318 0 20323 20325
intro 20326
gen 20327
mp 20309 20315 20328
mp 50 20305 20329
intro 20330
= 113 25
imp 20332 5084
= 128 8
imp 20334 6601
all 20335
spec 40 17 2089
spec 20336 5 20337
spec 20333 1 20338
= 135 1
spec 14 5 16372
subst 7326 13 8 20341 2089
subst 20340 42 8 20342 7331
mp 36 20339 20343
intro 20344
gen 20345
gen 20346
gen 20347
mp 47 20331 20348
intro 20349
+ 17 193
= 20351 19158
imp 20352 37
imp 38 20353
all 20354
= 6225 5014
imp 20356 104
ind 38
subst 19897 5014 1 16379 2089
subst 1527 6225 1 20359 19177
intro 20360
mp 20357 20358 20361
= 19211 9
inj 25 8
law 20364
+ 112 6
= 20366 1
subst 20367 19158 9 20124 2089
= 1 20366
addS 17 1
law 20370
refl 20351
law 20372
subst 20369 20351 19211 20371 20373
subst 19213 20351 9 20368 20374
mp 20363 20365 20375
mp 36 2089 20376
intro 20377
intro 20378
gen 20379
mp 20355 20362 20380
gen 20381
gen 20382
mp 41 20350 20383
intro 20384
+ 112 18
= 20386 1
+ 6158 5
= 20388 1
+ 7308 1
+ 7271 1
= 20391 14533
spec 13763 17 13764
spec 20392 1 20393
= 20388 13
refl 19
law 20396
subst 20395 18 7308 7370 20397
subst 20389 20390 31 20394 20398
= 1 20388
+ 6158 1
= 20401 14532
spec 9075 5 9076
spec 20402 1 20403
subst 20400 19 20 20404 20397
subst 20387 19 31 20399 20405
gen 20406
gen 20407
gen 20408
mp 35 20385 20409
intro 20410
+ 17 13
+ 135 17
= 1 20413
spec 9075 1 9076
spec 13762 5 20415
refl 26
law 20417
subst 20414 26 20412 20416 20418
= 20386 113
refl 20
law 20421
subst 20420 8 13 14059 20422
subst 20387 20412 26 20419 20423
subst 20389 20 26 20424 20404
gen 20425
gen 20426
gen 20427
mp 30 20411 20428
intro 20429
+ 18 193
+ 17 19158
= 20431 20432
imp 21 20433
all 20434
+ 8 0
+ 5 5014
= 20436 20437
ind 21
+ 18 0
= 20440 1
= 18 25
= 1 6225
refl 5014
law 20444
subst 20443 5014 1 16379 20445
refl 8
law 20447
subst 20442 1 5014 20446 20448
add0 8
law 20450
subst 20441 8 20437 20449 20451
mp 20438 20439 20452
+ 6158 6
= 20454 1
s 19
s 20388
= 20457 1
s 20
s 20386
= 20460 1
+ 17 9
+ 112 20077
= 20463 113
= 1 19172
subst 20465 19158 9 20124 19188
refl 20462
law 20467
subst 20464 9 19158 20466 20468
= 1 20463
addS 17 8
law 20471
subst 20470 20462 20459 20472 20468
subst 20461 20462 20432 20469 20473
= 20457 193
refl 20456
law 20476
subst 20475 19 20 2089 20477
subst 20458 20459 20432 20474 20478
addS 18 1
law 20480
subst 20455 20456 20432 20479 20481
intro 20482
gen 20483
mp 20435 20453 20484
gen 20485
gen 20486
mp 24 20430 20487
intro 20488
= 19158 16338
imp 14 20490
all 20491
= 5014 2
ind 14
+ 0 5
= 1 20495
refl 2
law 20497
subst 20496 2 1 6548 20498
subst 18934 1 2 20499 16379
mp 20493 20494 20500
= 20077 1
s 13
= 1 16341
spec 11 1 2089
spec 10 5 20505
subst 20504 16338 20503 20506 16391
= 20077 193
refl 9
law 20509
subst 20508 8 13 2089 20510
subst 20502 20503 16338 20507 20511
subst 19173 9 16338 20512 20124
intro 20513
gen 20514
mp 20492 20501 20515
gen 20516
mp 16 20489 20517
intro 20518
+ 6 193
s 19158
= 20520 20521
imp 10 20522
all 20523
+ 193 0
= 20525 16376
ind 10
+ 6 0
= 20528 1
subst 19112 1 5014 20446 19134
add0 193
law 20531
subst 20529 193 16376 20530 20532
mp 20526 20527 20533
+ 168 6
= 20535 1
s 7
s 16344
= 20538 1
s 9
s 20077
= 20541 193
refl 20540
law 20543
subst 20542 9 19158 20466 20544
= 20538 193
refl 20537
law 20547
subst 20546 7 9 2089 20548
subst 20539 20540 20521 20545 20549
addS 6 1
law 20551
subst 20536 20537 20521 20550 20552
intro 20553
gen 20554
mp 20524 20534 20555
gen 20556
mp 12 20519 20557
intro 20558
+ 0 193
= 20560 193
imp 3 20561
all 20562
= 5011 0
ind 3
mp 20564 20565 5013
+ 0 6
= 20567 1
s 2
s 20495
= 20570 193
refl 20569
law 20572
subst 20571 2 1 2089 20573
addS 0 1
law 20575
subst 20568 20569 193 20574 20576
intro 20577
gen 20578
mp 20563 20566 20579
mp 4 20559 20580"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n2) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = (n4 + (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, ((n0 + n5) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n2) + n5) = n1))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n0)))))))))) → (n3 = (n4 + (Nat.succ 0))))))))))))) :=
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
