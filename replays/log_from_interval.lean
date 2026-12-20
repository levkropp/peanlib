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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n8
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 5 3
= 103 32
imp 104 9
all 105
imp 106 9
* 5 39
= 74 108
imp 109 9
all 110
imp 111 9
+ 39 3
= 113 1
imp 114 9
all 115
imp 116 9
= 5 0
imp 117 118
= 13 0
imp 120 118
= 4 39
imp 122 9
all 123
imp 124 9
+ 1 3
= 126 32
imp 127 9
all 128
imp 129 9
v n7
= 24 131
imp 132 9
all 133
imp 134 9
v n9
* 5 136
s 137
+ 138 3
= 139 55
imp 140 9
all 141
imp 142 9
+ 60 137
= 39 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 143 149
imp 150 9
imp 48 151
imp 135 152
all 153
all 154
v n5
s 156
* 157 5
s 158
= 74 159
imp 160 9
all 161
imp 162 9
* 3 159
+ 164 32
= 13 165
imp 166 9
all 167
imp 168 9
imp 169 9
imp 163 170
imp 171 9
imp 172 9
imp 155 173
imp 174 9
imp 175 9
imp 22 176
imp 177 9
imp 178 9
all 179
imp 180 9
imp 181 9
all 182
imp 183 9
= 103 39
imp 185 9
all 186
imp 187 9
+ 75 3
* 5 156
= 189 190
imp 191 9
all 192
imp 193 9
imp 194 9
imp 188 195
imp 196 9
imp 197 9
imp 184 198
imp 199 9
imp 200 9
all 201
imp 202 9
imp 130 203
imp 125 204
imp 205 9
imp 121 206
imp 207 9
imp 208 9
imp 119 209
imp 210 9
imp 112 211
imp 107 212
imp 102 213
all 214
all 215
all 216
all 217"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 7 17
imp 198 83
all 199
imp 200 83
imp 177 201
all 202
all 203
* 5 106
= 154 205
imp 206 83
all 207
imp 208 83
s 51
+ 210 1
= 211 106
imp 212 83
all 213
imp 214 83
imp 209 215
imp 181 216
all 217
all 218
all 219
= 211 121
imp 221 83
all 222
imp 223 83
+ 51 1
= 225 106
imp 226 83
all 227
imp 228 83
* 51 5
s 230
= 211 231
imp 232 83
all 233
imp 234 83
* 1 231
+ 236 51
= 17 237
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
v n6
= 154 245
imp 246 83
all 247
imp 248 83
* 153 106
s 250
= 7 251
imp 252 83
all 253
imp 254 83
* 1 251
+ 256 5
= 121 257
imp 258 83
all 259
imp 260 83
imp 261 83
imp 255 262
imp 263 83
v n8
* 5 265
s 266
+ 267 1
s 153
* 269 106
s 270
= 268 271
imp 272 83
all 273
imp 274 83
* 1 271
+ 276 266
= 121 277
imp 278 83
all 279
imp 280 83
imp 281 83
imp 275 282
imp 283 83
imp 264 284
imp 249 285
all 286
all 287
s 106
+ 289 1
s 121
* 291 5
s 292
= 290 293
imp 294 83
all 295
imp 296 83
* 1 293
+ 298 106
= 17 299
imp 300 83
all 301
imp 302 83
imp 303 83
imp 297 304
imp 305 83
imp 306 83
imp 288 307
imp 308 83
imp 309 83
imp 244 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 315 83
all 316
imp 317 83
= 8 106
imp 319 83
all 320
imp 321 83
* 5 121
= 290 323
imp 324 83
all 325
imp 326 83
= 122 51
imp 328 83
all 329
imp 330 83
= 5 0
imp 331 332
= 17 0
imp 334 332
v n7
= 154 336
imp 337 83
all 338
imp 339 83
v n9
* 5 341
s 342
+ 343 1
= 344 271
imp 345 83
all 346
imp 347 83
+ 276 342
= 121 349
imp 350 83
all 351
imp 352 83
imp 353 83
imp 348 354
imp 355 83
imp 264 356
imp 340 357
all 358
all 359
v n5
s 361
* 362 5
s 363
= 290 364
imp 365 83
all 366
imp 367 83
* 1 364
+ 369 106
= 17 370
imp 371 83
all 372
imp 373 83
imp 374 83
imp 368 375
imp 376 83
imp 377 83
imp 360 378
imp 379 83
imp 380 83
imp 244 381
imp 382 83
imp 383 83
all 384
imp 385 83
imp 386 83
all 387
imp 388 83
= 8 121
imp 390 83
all 391
imp 392 83
+ 291 1
* 5 361
= 394 395
imp 396 83
all 397
imp 398 83
imp 399 83
imp 393 400
imp 401 83
imp 402 83
imp 389 403
imp 404 83
imp 405 83
all 406
imp 407 83
imp 229 408
imp 224 409
imp 410 83
imp 335 411
imp 412 83
imp 413 83
imp 333 414
imp 415 83
imp 327 416
imp 322 417
imp 318 418
imp 229 419
imp 224 420
all 421
all 422
all 423
all 424
= 394 362
imp 426 83
all 427
imp 428 83
+ 292 106
= 430 361
* 291 1
+ 432 17
= 433 361
imp 434 181
imp 431 435
imp 429 436
all 437
all 438
all 439
all 440
all 441
all 442
= 154 289
imp 444 83
all 445
imp 446 83
* 289 1
+ 448 17
= 449 121
imp 450 83
all 451
imp 452 83
imp 453 83
imp 447 454
imp 455 83
= 7 289
imp 457 83
all 458
imp 459 83
+ 448 5
= 461 121
imp 462 83
all 463
imp 464 83
imp 465 83
imp 460 466
imp 467 83
imp 468 98
imp 456 469
all 470
all 471
all 472
all 473
* 251 1
+ 475 5
= 476 121
imp 477 83
all 478
imp 479 83
imp 480 83
imp 255 481
imp 482 83
imp 264 483
all 484
all 485
all 486
all 487
* 289 121
s 489
= 154 490
imp 491 83
all 492
imp 493 83
* 1 490
+ 495 17
= 361 496
imp 497 83
all 498
imp 499 83
imp 500 83
imp 494 501
imp 502 83
= 7 490
imp 504 83
all 505
imp 506 83
+ 495 5
= 361 508
imp 509 83
all 510
imp 511 83
imp 512 83
imp 507 513
imp 514 83
imp 515 98
imp 503 516
all 517
all 518
all 519
all 520
all 521
= 154 0
imp 523 83
all 524
imp 525 83
* 5 245
s 527
+ 528 1
= 529 271
imp 530 83
all 531
imp 532 83
+ 276 527
= 121 534
imp 535 83
all 536
imp 537 83
imp 538 83
imp 533 539
imp 540 83
imp 264 541
imp 526 542
all 543
all 544
= 290 231
imp 546 83
all 547
imp 548 83
+ 236 106
= 17 550
imp 551 83
all 552
imp 553 83
imp 554 83
imp 549 555
imp 556 83
imp 557 83
imp 545 558
imp 559 83
imp 560 83
imp 244 561
imp 562 83
imp 563 83
all 564
imp 565 83
imp 566 83
all 567
imp 568 83
= 1 51
imp 569 570
all 571
all 572
= 225 6
imp 574 83
all 575
imp 576 83
all 577
= 461 17
imp 579 83
all 580
imp 581 83
imp 582 83
imp 460 583
imp 584 83
imp 585 83
all 586
imp 587 83
all 588
all 589
imp 483 264
all 591
all 592
all 593
all 594
imp 264 83
all 596
imp 597 83
all 598
all 599
all 600
s 245
= 154 602
imp 603 83
all 604
imp 605 83
* 5 336
s 607
+ 608 1
= 609 271
imp 610 83
all 611
imp 612 83
+ 276 607
= 121 614
imp 615 83
all 616
imp 617 83
imp 618 83
imp 613 619
imp 620 83
imp 264 621
imp 606 622
all 623
all 624
s 291
* 626 5
s 627
= 290 628
imp 629 83
all 630
imp 631 83
* 1 628
+ 633 106
= 17 634
imp 635 83
all 636
imp 637 83
imp 638 83
imp 632 639
imp 640 83
imp 641 83
imp 625 642
imp 643 83
imp 644 83
imp 244 645
imp 646 83
imp 647 83
all 648
imp 649 83
imp 650 83
all 651
imp 652 83
imp 340 285
all 654
all 655
imp 656 378
imp 657 83
imp 658 83
imp 244 659
imp 660 83
imp 661 83
all 662
imp 663 83
imp 664 83
all 665
imp 666 83
* 1 106
= 5 668
imp 669 83
imp 667 670
imp 671 83
imp 672 83
all 673
imp 674 83
imp 653 675
all 676
all 677
all 678
= 225 17
imp 680 83
all 681
imp 682 83
= 225 5
imp 684 83
all 685
imp 686 83
= 225 69
imp 688 83
all 689
imp 690 83
imp 687 691
imp 683 692
all 693
all 694
imp 249 622
all 696
all 697
imp 698 307
imp 699 83
imp 700 83
imp 244 701
imp 702 83
imp 703 83
all 704
imp 705 83
imp 706 83
all 707
imp 708 83
imp 709 687
all 710
all 711
imp 687 712
all 713
= 211 361
imp 715 83
all 716
imp 717 83
= 225 121
imp 719 83
all 720
imp 721 83
+ 361 1
= 723 51
imp 724 83
all 725
imp 726 83
imp 727 334
= 106 0
imp 729 334
= 154 265
imp 731 83
all 732
imp 733 83
v n10
* 5 735
s 736
+ 737 1
= 738 271
imp 739 83
all 740
imp 741 83
+ 276 736
= 121 743
imp 744 83
all 745
imp 746 83
imp 747 83
imp 742 748
imp 749 83
imp 264 750
imp 734 751
all 752
all 753
* 602 5
s 755
= 290 756
imp 757 83
all 758
imp 759 83
* 1 756
+ 761 106
= 17 762
imp 763 83
all 764
imp 765 83
imp 766 83
imp 760 767
imp 768 83
imp 769 83
imp 754 770
imp 771 83
imp 772 83
imp 244 773
imp 774 83
imp 775 83
all 776
imp 777 83
imp 778 83
all 779
imp 780 83
= 8 361
imp 782 83
all 783
imp 784 83
+ 362 1
= 786 527
imp 787 83
all 788
imp 789 83
imp 790 83
imp 785 791
imp 792 83
imp 793 83
imp 781 794
imp 795 83
imp 796 83
all 797
imp 798 83
imp 722 799
imp 718 800
imp 801 83
imp 730 802
imp 803 83
imp 804 83
imp 728 805
imp 806 83
imp 399 807
imp 393 808
imp 389 809
imp 722 810
imp 718 811
= 211 245
imp 813 83
all 814
imp 815 83
= 225 361
imp 817 83
all 818
imp 819 83
imp 249 751
all 821
all 822
imp 823 307
imp 824 83
imp 825 83
imp 244 826
imp 827 83
imp 828 83
all 829
imp 830 83
imp 831 83
all 832
imp 833 83
+ 245 1
= 835 51
imp 836 83
all 837
imp 838 83
imp 839 332
= 121 0
imp 841 332
v n11
* 5 843
s 844
+ 845 1
= 846 271
imp 847 83
all 848
imp 849 83
+ 276 844
= 121 851
imp 852 83
all 853
imp 854 83
imp 855 83
imp 850 856
imp 857 83
imp 264 858
imp 340 859
all 860
all 861
imp 862 378
imp 863 83
imp 864 83
imp 244 865
imp 866 83
imp 867 83
all 868
imp 869 83
imp 870 83
all 871
imp 872 83
= 8 245
imp 874 83
all 875
imp 876 83
+ 602 1
= 878 607
imp 879 83
all 880
imp 881 83
imp 882 83
imp 877 883
imp 884 83
imp 885 83
imp 873 886
imp 887 83
imp 888 83
all 889
imp 890 83
imp 820 891
imp 816 892
imp 893 83
imp 842 894
imp 895 83
imp 896 83
imp 840 897
imp 898 83
imp 790 899
imp 785 900
imp 834 901
imp 820 902
imp 816 903
all 904
= 211 336
imp 906 83
all 907
imp 908 83
imp 249 859
all 910
all 911
imp 912 307
imp 913 83
imp 914 83
imp 244 915
imp 916 83
imp 917 83
all 918
imp 919 83
imp 920 83
all 921
imp 922 83
= 290 607
imp 924 83
all 925
imp 926 83
+ 336 1
= 928 51
imp 929 83
all 930
imp 931 83
imp 932 332
v n12
* 5 934
s 935
+ 936 1
= 937 271
imp 938 83
all 939
imp 940 83
+ 276 935
= 121 942
imp 943 83
all 944
imp 945 83
imp 946 83
imp 941 947
imp 948 83
imp 264 949
imp 340 950
all 951
all 952
imp 953 378
imp 954 83
imp 955 83
imp 244 956
imp 957 83
imp 958 83
all 959
imp 960 83
imp 961 83
all 962
imp 963 83
= 394 266
imp 965 83
all 966
imp 967 83
imp 968 83
imp 393 969
imp 970 83
imp 971 83
imp 964 972
imp 973 83
imp 974 83
all 975
imp 976 83
imp 229 977
imp 909 978
imp 979 83
imp 335 980
imp 981 83
imp 982 83
imp 933 983
imp 984 83
imp 927 985
imp 322 986
imp 923 987
imp 229 988
imp 909 989
all 990
all 991
hyp
spec 424 106 993
spec 992 17 994
spec 905 5 995
spec 812 1 996
mp 224 997 993
imp 102 687
imp 683 999
all 1000
spec 119 51 993
spec 1001 1 1002
spec 1000 17 1003
imp 389 687
imp 834 687
all 1006
spec 713 106 993
= 225 210
imp 1009 83
all 1010
imp 1011 83
= 211 5
imp 1013 83
all 1014
imp 1015 83
imp 1016 687
imp 1012 1017
spec 1001 210 1002
spec 1018 106 1019
spec 96 51 993
mp 1012 1020 1021
mp 224 1022 993
mp 722 1008 1023
spec 1007 5 1024
spec 1005 1 1025
mp 318 1026 993
mp 687 1004 1027
mp 322 1028 993
mp 229 998 1029
mp 318 1030 993
mp 322 1031 993
mp 327 1032 993
intro 1033
imp 399 718
imp 393 1035
= 154 527
imp 1037 83
all 1038
imp 1039 83
imp 1040 816
imp 181 1041
all 1042
spec 219 106 993
spec 1043 17 1044
spec 1036 1 1045
mp 322 1046 993
mp 327 1047 993
mp 224 1034 1048
intro 1049
intro 1050
intro 1051
gen 1052
gen 1053
gen 1054
gen 1055
intro 1056
imp 653 687
all 1058
imp 711 1059
all 1060
imp 569 687
all 1062
ind 711
= 1 5
imp 526 622
all 1066
all 1067
imp 1068 558
imp 1069 83
imp 1070 83
imp 244 1071
imp 1072 83
imp 1073 83
all 1074
imp 1075 83
imp 1076 83
all 1077
imp 1078 83
imp 1079 570
spec 572 5 993
spec 1080 1 1081
mp 569 1082 993
refl 1
law 1084
subst 1065 1 51 1083 1085
spec 86 51 993
subst 687 51 1 1086 1087
intro 1088
gen 1089
mp 1063 1064 1090
s 336
= 154 1092
imp 1093 83
all 1094
imp 1095 83
imp 1096 285
all 1097
all 1098
s 362
* 1100 5
s 1101
= 290 1102
imp 1103 83
all 1104
imp 1105 83
* 1 1102
+ 1107 106
= 17 1108
imp 1109 83
all 1110
imp 1111 83
imp 1112 83
imp 1106 1113
imp 1114 83
imp 1115 83
imp 1099 1116
imp 1117 83
imp 1118 83
imp 244 1119
imp 1120 83
imp 1121 83
all 1122
imp 1123 83
imp 1124 83
all 1125
imp 1126 83
imp 734 357
all 1128
all 1129
imp 1130 770
imp 1131 83
imp 1132 83
imp 244 1133
imp 1134 83
imp 1135 83
all 1136
imp 1137 83
imp 1138 83
all 1139
imp 1140 83
* 1 121
= 5 1142
imp 1143 83
imp 1141 1144
imp 1145 83
imp 1146 83
all 1147
imp 1148 83
imp 1127 1149
imp 606 357
all 1151
all 1152
imp 1153 642
imp 1154 83
imp 1155 83
imp 244 1156
imp 1157 83
imp 1158 83
all 1159
imp 1160 83
imp 1161 83
all 1162
imp 1163 83
imp 340 751
all 1165
all 1166
imp 1167 378
imp 1168 83
imp 1169 83
imp 244 1170
imp 1171 83
imp 1172 83
all 1173
imp 1174 83
imp 1175 83
all 1176
imp 1177 83
* 1 361
= 5 1179
imp 1180 83
imp 1178 1181
imp 1182 83
imp 1183 83
all 1184
imp 1185 83
imp 1164 1186
all 1187
spec 678 17 993
spec 1188 5 1189
spec 1150 1 1190
mp 653 1191 993
= 1 17
mp 669 993 993
intro 1194
intro 1195
mp 671 993 1196
intro 1197
dne 1198
refl 5
law 1200
subst 1193 5 668 1199 1201
spec 694 1 993
spec 693 106 1203
imp 1141 687
spec 1205 1 993
mp 667 993 993
intro 1207
intro 1208
mp 671 993 1209
intro 1210
dne 1211
mp 667 1206 1212
mp 687 1204 1213
mp 722 1214 993
subst 687 668 5 1202 1215
mp 683 993 1216
intro 1217
gen 1218
mp 674 1192 1219
intro 1220
dne 1221
intro 1222
gen 1223
intro 1224
gen 1225
mp 1061 1091 1226
intro 1227
gen 1228
mp 714 1057 1229
intro 1230
* 51 51
+ 1232 1
= 1233 69
imp 1234 83
all 1235
imp 1236 83
= 225 1232
imp 1238 83
all 1239
imp 1240 83
= 1233 5
imp 1242 83
all 1243
imp 1244 83
imp 1245 687
imp 1241 1246
spec 1001 1232 1002
spec 1247 59 1248
= 51 1232
= 51 1
imp 1251 687
spec 104 51 993
spec 1252 1232 1253
= 1 1232
spec 56 51 993
refl 1232
law 1257
subst 1255 1232 51 1256 1258
mp 1250 1254 1259
mp 1241 1249 1260
= 1233 142
imp 1262 83
all 1263
imp 1264 83
imp 687 1265
imp 229 1266
* 51 17
+ 1268 1
* 121 5
= 1269 1270
imp 1271 83
all 1272
imp 1273 83
imp 102 1274
imp 722 1275
all 1276
= 1269 142
imp 1278 83
all 1279
imp 1280 83
imp 102 1281
imp 229 1282
all 1283
all 1284
spec 151 51 993
spec 1285 5 1286
spec 1277 51 1287
spec 1267 1 1288
mp 683 1289 993
mp 687 1290 993
mp 1237 1261 1291
intro 1292
intro 1293
gen 1294
gen 1295
mp 695 1231 1296
intro 1297
= 17 1142
imp 1299 83
imp 1141 1300
imp 1301 83
imp 1302 83
all 1303
imp 1304 83
= 154 341
imp 1306 83
all 1307
imp 1308 83
imp 1309 751
all 1310
all 1311
* 1092 5
s 1313
= 290 1314
imp 1315 83
all 1316
imp 1317 83
* 1 1314
+ 1319 106
= 17 1320
imp 1321 83
all 1322
imp 1323 83
imp 1324 83
imp 1318 1325
imp 1326 83
imp 1327 83
imp 1312 1328
imp 1329 83
imp 1330 83
imp 244 1331
imp 1332 83
imp 1333 83
all 1334
imp 1335 83
imp 1336 83
all 1337
imp 1338 83
= 106 1179
imp 1340 83
imp 1339 1341
imp 1342 83
imp 1343 83
all 1344
imp 1345 83
* 362 17
s 1347
= 7 1348
imp 1349 83
all 1350
imp 1351 83
* 1 1348
+ 1353 5
= 106 1354
imp 1355 83
all 1356
imp 1357 83
imp 1358 83
imp 1352 1359
imp 1360 83
imp 1361 83
all 1362
= 361 257
imp 1364 83
all 1365
imp 1366 83
imp 1367 83
imp 255 1368
imp 1369 83
imp 1370 83
all 1371
imp 1372 83
all 1373
spec 600 5 993
spec 1374 1 1375
spec 598 106 1376
= 154 735
imp 1378 83
all 1379
imp 1380 83
imp 1381 859
all 1382
all 1383
s 265
* 1385 5
s 1386
= 290 1387
imp 1388 83
all 1389
imp 1390 83
* 1 1387
+ 1392 106
= 17 1393
imp 1394 83
all 1395
imp 1396 83
imp 1397 83
imp 1391 1398
imp 1399 83
imp 1400 83
imp 1384 1401
imp 1402 83
imp 1403 83
imp 244 1404
imp 1405 83
imp 1406 83
all 1407
imp 1408 83
imp 1409 83
all 1410
imp 1411 83
* 1 245
= 121 1413
imp 1414 83
imp 1412 1415
imp 1416 83
imp 1417 83
all 1418
imp 1419 83
spec 1418 1 993
= 121 237
imp 1422 83
all 1423
imp 1424 83
imp 1425 83
imp 235 1426
imp 1427 83
= 245 257
imp 1429 83
all 1430
imp 1431 83
imp 1432 83
imp 255 1433
imp 1434 83
= 245 349
imp 1436 83
all 1437
imp 1438 83
imp 1439 83
imp 348 1440
imp 1441 83
imp 1435 1442
imp 734 1443
all 1444
all 1445
= 154 756
imp 1447 83
all 1448
imp 1449 83
+ 761 17
= 121 1451
imp 1452 83
all 1453
imp 1454 83
imp 1455 83
imp 1450 1456
imp 1457 83
imp 1458 83
imp 1446 1459
imp 1460 83
imp 1461 83
imp 1428 1462
imp 1463 83
imp 1464 83
all 1465
imp 1466 83
spec 1337 17 993
s 1268
= 211 1469
imp 1470 83
all 1471
imp 1472 83
* 1 1469
+ 1474 51
= 106 1475
imp 1476 83
all 1477
imp 1478 83
imp 1479 83
imp 1473 1480
imp 1481 83
* 153 121
s 1483
= 7 1484
imp 1485 83
all 1486
imp 1487 83
* 1 1484
+ 1489 5
= 361 1490
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
imp 1488 1495
imp 1496 83
* 269 121
s 1498
= 268 1499
imp 1500 83
all 1501
imp 1502 83
* 1 1499
+ 1504 266
= 361 1505
imp 1506 83
all 1507
imp 1508 83
imp 1509 83
imp 1503 1510
imp 1511 83
imp 1497 1512
imp 340 1513
all 1514
all 1515
imp 1516 1362
imp 1517 83
imp 1518 83
imp 1482 1519
imp 1520 83
spec 1465 5 993
mp 1482 993 993
= 290 1385
imp 1524 83
all 1525
imp 1526 83
* 289 361
s 1528
= 7 1529
imp 1530 83
all 1531
imp 1532 83
* 1 1529
+ 1534 5
= 245 1535
imp 1536 83
all 1537
imp 1538 83
imp 1539 83
imp 1533 1540
imp 1541 83
s 289
* 1543 361
s 1544
= 344 1545
imp 1546 83
all 1547
imp 1548 83
* 1 1545
+ 1550 342
= 245 1551
imp 1552 83
all 1553
imp 1554 83
imp 1555 83
imp 1549 1556
imp 1557 83
imp 1542 1558
imp 1527 1559
s 341
= 154 1561
imp 1562 83
all 1563
imp 1564 83
* 153 245
s 1566
= 7 1567
imp 1568 83
all 1569
imp 1570 83
* 1 1567
+ 1572 5
= 336 1573
imp 1574 83
all 1575
imp 1576 83
imp 1577 83
imp 1571 1578
imp 1579 83
* 269 245
s 1581
= 738 1582
imp 1583 83
all 1584
imp 1585 83
* 1 1582
+ 1587 736
= 336 1588
imp 1589 83
all 1590
imp 1591 83
imp 1592 83
imp 1586 1593
imp 1594 83
imp 1580 1595
imp 1565 1596
all 1597
spec 1598 5 993
spec 1560 1 1599
= 928 1092
imp 1601 83
all 1602
imp 1603 83
= 290 265
imp 1605 83
all 1606
imp 1607 83
+ 265 1
= 1609 5
imp 1610 83
all 1611
imp 1612 83
= 290 5
imp 1614 83
all 1615
imp 1616 83
imp 1613 1617
imp 1608 1618
= 394 17
imp 1620 83
all 1621
imp 1622 83
= 394 5
imp 1624 83
all 1625
imp 1626 83
imp 102 1627
imp 1623 1628
all 1629
spec 119 6 993
spec 1630 245 1631
spec 1619 602 1632
mp 340 1633 993
spec 96 245 993
mp 1604 1634 1635
mp 1096 1600 1636
mp 1497 1637 993
intro 1638
intro 1639
gen 1640
gen 1641
mp 1516 993 1642
mp 1361 1643 993
intro 1644
mp 1518 1523 1645
intro 1646
mp 1521 1522 1647
intro 1648
mp 1467 1468 1649
intro 1650
mp 1339 993 1651
* 1100 17
s 1653
= 529 1654
imp 1655 83
all 1656
imp 1657 83
* 1 1654
+ 1659 527
= 106 1660
imp 1661 83
all 1662
imp 1663 83
imp 1664 83
imp 1658 1665
imp 1666 83
= 394 1654
imp 1668 83
all 1669
imp 1670 83
+ 1659 121
= 106 1672
imp 1673 83
all 1674
imp 1675 83
imp 1676 83
imp 1671 1677
imp 1678 83
s 602
* 1680 106
s 1681
= 786 1682
imp 1683 83
all 1684
imp 1685 83
* 1 1682
+ 1687 361
= 121 1688
imp 1689 83
all 1690
imp 1691 83
imp 1692 83
imp 1686 1693
imp 1694 83
= 7 1682
imp 1696 83
all 1697
imp 1698 83
+ 1687 5
= 121 1700
imp 1701 83
all 1702
imp 1703 83
imp 1704 83
imp 1699 1705
imp 1706 83
= 121 1
imp 1707 1708
imp 1695 1709
s 1092
* 1711 121
s 1712
= 154 1713
imp 1714 83
all 1715
imp 1716 83
* 1 1713
+ 1718 17
= 361 1719
imp 1720 83
all 1721
imp 1722 83
imp 1723 83
imp 1717 1724
imp 1725 83
= 7 1713
imp 1727 83
all 1728
imp 1729 83
+ 1718 5
= 361 1731
imp 1732 83
all 1733
imp 1734 83
imp 1735 83
imp 1730 1736
imp 1737 83
imp 1738 98
imp 1726 1739
all 1740
= 154 1529
imp 1742 83
all 1743
imp 1744 83
+ 1534 17
= 245 1746
imp 1747 83
all 1748
imp 1749 83
imp 1750 83
imp 1745 1751
imp 1752 83
imp 1542 98
imp 1753 1754
all 1755
all 1756
= 336 496
imp 1758 83
all 1759
imp 1760 83
imp 1761 83
imp 494 1762
imp 1763 83
= 336 508
imp 1765 83
all 1766
imp 1767 83
imp 1768 83
imp 507 1769
imp 1770 83
imp 1771 98
imp 1764 1772
all 1773
all 1774
all 1775
spec 521 17 993
spec 1776 5 1777
spec 1757 291 1778
spec 1741 106 1779
spec 1710 1179 1780
mp 1679 1781 993
= 786 362
imp 1783 83
all 1784
imp 1785 83
= 878 602
imp 1787 83
all 1788
imp 1789 83
* 602 106
s 1791
= 7 1792
imp 1793 83
all 1794
imp 1795 83
* 1 1792
+ 1797 5
= 121 1798
imp 1799 83
all 1800
imp 1801 83
imp 1802 83
imp 1796 1803
imp 1804 83
= 609 1682
imp 1806 83
all 1807
imp 1808 83
+ 1687 607
= 121 1810
imp 1811 83
all 1812
imp 1813 83
imp 1814 83
imp 1809 1815
imp 1816 83
imp 1805 1817
imp 1790 1818
imp 1096 1513
all 1820
spec 1821 121 993
spec 1819 1 1822
spec 86 291 993
mp 1786 1823 1824
mp 1361 1825 993
mp 1667 1782 1826
mp 1340 1652 1827
intro 1828
mp 1343 1421 1829
intro 1830
mp 1420 993 1831
intro 1832
gen 1833
mp 1363 1377 1834
intro 1835
dne 1836
intro 1837
mp 641 993 993
intro 1839
intro 1840
mp 643 993 1841
intro 1842
dne 1843
mp 641 1838 1844
intro 1845
mp 625 993 993
intro 1847
intro 1848
mp 643 993 1849
intro 1850
dne 1851
mp 625 1846 1852
intro 1853
mp 644 993 993
intro 1855
intro 1856
mp 646 993 1857
intro 1858
dne 1859
mp 644 1854 1860
intro 1861
mp 244 993 993
intro 1863
intro 1864
mp 646 993 1865
intro 1866
dne 1867
mp 244 1862 1868
intro 1869
mp 647 1870 993
mp 1346 993 1871
intro 1872
gen 1873
mp 649 993 1874
intro 1875
dne 1876
mp 1305 993 1877
intro 1878
gen 1879
mp 652 993 1880
intro 1881
dne 1882
intro 1883
gen 1884
gen 1885
gen 1886
mp 679 1298 1887
intro 1888
imp 483 83
all 1890
* 490 1
+ 1892 5
= 1893 17
imp 1894 83
all 1895
imp 1896 83
imp 1897 83
imp 507 1898
imp 1899 83
imp 1900 83
all 1901
imp 1902 83
* 170 5
spec 589 1904 993
spec 1903 17 1905
imp 515 83
all 1907
imp 1908 83
spec 1907 1 993
= 1893 361
imp 1911 83
all 1912
imp 1913 83
imp 1914 83
imp 507 1915
imp 1916 83
imp 1917 515
* 153 361
s 1919
= 7 1920
imp 1921 83
all 1922
imp 1923 83
* 1920 1
+ 1925 5
= 1926 245
imp 1927 83
all 1928
imp 1929 83
imp 1930 83
imp 1924 1931
imp 1932 83
* 1 1920
+ 1934 5
= 245 1935
imp 1936 83
all 1937
imp 1938 83
imp 1939 83
imp 1924 1940
imp 1941 83
imp 1933 1942
all 1943
= 476 336
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
imp 255 1949
imp 1950 83
= 336 257
imp 1952 83
all 1953
imp 1954 83
imp 1955 83
imp 255 1956
imp 1957 83
imp 1951 1958
all 1959
all 1960
spec 594 106 993
spec 1961 17 1962
spec 1944 5 1963
spec 1918 1 1964
mp 483 1965 993
mp 264 1910 1966
intro 1967
mp 1909 993 1968
intro 1969
gen 1970
mp 1891 1906 1971
intro 1972
dne 1973
gen 1974
gen 1975
gen 1976
mp 601 1889 1977
intro 1978
mp 255 993 993
intro 1980
intro 1981
mp 482 993 1982
intro 1983
dne 1984
mp 255 993 1985
mp 480 993 993
intro 1987
intro 1988
mp 482 993 1989
intro 1990
dne 1991
spec 498 1 993
= 361 1
* 490 5
+ 1995 17
= 1996 42
= 1892 495
spec 66 251 993
spec 1998 1 1999
refl 476
law 2001
subst 1997 475 256 2000 2002
= 1 1996
subst 2004 476 121 993 2002
subst 1994 476 257 2003 2005
mp 258 1993 2006
intro 2007
mp 500 993 2008
intro 2009
gen 2010
mp 479 1992 2011
intro 2012
dne 2013
mp 261 1986 2014
intro 2015
intro 2016
gen 2017
gen 2018
gen 2019
gen 2020
mp 595 1979 2021
intro 2022
= 461 153
imp 2024 83
all 2025
imp 2026 83
imp 2027 83
imp 460 2028
imp 2029 83
imp 2030 83
all 2031
imp 2032 83
imp 588 2033
all 2034
= 7 153
imp 2036 83
all 2037
imp 2038 83
* 153 1
+ 2040 5
= 2041 0
imp 2042 83
all 2043
imp 2044 83
imp 2045 83
imp 2039 2046
imp 2047 83
imp 2048 83
all 2049
imp 2050 83
ind 588
+ 58 0
= 2053 0
imp 2054 83
all 2055
imp 2056 83
imp 2057 83
imp 577 2058
imp 2059 83
spec 2049 0 993
spec 577 1 993
mp 577 993 2062
* 170 0
+ 2064 0
= 2065 0
spec 2055 0 993
* 6 0
+ 2068 0
= 2069 1
mul0 170
law 2071
add0 2064
law 2073
subst 2070 2064 0 2072 2074
mp 2066 2067 2075
intro 2076
mp 2057 2063 2077
intro 2078
mp 2060 2061 2079
intro 2080
mp 2051 2052 2081
= 7 291
imp 2083 83
all 2084
imp 2085 83
+ 432 5
= 2087 289
imp 2088 83
all 2089
imp 2090 83
imp 2091 83
imp 2086 2092
imp 2093 83
imp 2094 83
all 2095
imp 2096 83
mp 582 993 993
intro 2098
intro 2099
mp 584 993 2100
intro 2101
dne 2102
= 7 362
imp 2104 83
all 2105
imp 2106 83
* 362 1
+ 2108 5
= 2109 291
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
imp 2107 2114
imp 2115 83
imp 2116 83
all 2117
imp 2118 83
= 6 289
imp 2120 83
+ 269 1
= 2122 291
imp 2123 83
all 2124
imp 2125 83
+ 432 153
= 2127 289
imp 2128 83
all 2129
imp 2130 83
imp 2131 83
imp 2126 2132
imp 2133 83
spec 2117 6 993
= 154 291
imp 2136 83
all 2137
imp 2138 83
= 153 1
imp 2140 83
+ 1543 1
= 2142 5
imp 2143 83
all 2144
imp 2145 83
imp 2141 2146
imp 1617 2147
spec 192 6 993
spec 2148 289 2149
mp 2139 2150 993
mp 2121 2151 993
mp 2126 993 2152
+ 448 6
= 2154 153
spec 2129 1 993
+ 292 153
= 2157 1
s 461
+ 292 17
s 2160
= 2161 170
refl 2159
law 2163
subst 2162 461 17 993 2164
addS 448 5
law 2166
subst 2158 2159 153 2165 2167
mp 2155 2156 2168
intro 2169
mp 2131 2153 2170
intro 2171
mp 2134 2135 2172
intro 2173
mp 2119 993 2174
intro 2175
= 225 291
imp 2177 83
all 2178
imp 2179 83
+ 432 0
= 2181 289
imp 2182 83
all 2183
imp 2184 83
imp 2185 83
imp 2180 2186
imp 2187 83
spec 2117 0 993
spec 577 106 993
mp 2180 993 2190
* 289 170
+ 2192 0
= 2193 153
spec 2183 170 993
* 291 6
+ 2196 0
= 2197 1
+ 448 289
+ 292 291
= 2200 1
+ 64 1
+ 64 153
= 2202 2203
= 1 291
= 1 153
refl 6
law 2207
subst 2206 6 289 993 2208
refl 289
law 2210
subst 2205 289 6 2209 2211
+ 58 6
refl 2213
law 2214
subst 2204 6 289 2212 2215
subst 2201 2154 153 2168 2216
mulS 289 1
law 2218
add0 2192
law 2220
subst 2198 2192 2199 2219 2221
subst 2198 2199 153 2217 2222
mp 2194 2195 2223
intro 2224
mp 2185 2191 2225
intro 2226
mp 2188 2189 2227
intro 2228
mp 2119 993 2229
intro 2230
mp 2121 2176 2231
intro 2232
dne 2233
mp 2119 993 2234
intro 2235
gen 2236
mp 581 2103 2237
intro 2238
dne 2239
intro 2240
mp 460 993 993
intro 2242
intro 2243
mp 584 993 2244
intro 2245
dne 2246
mp 460 2241 2247
mp 2097 993 2248
intro 2249
gen 2250
mp 587 993 2251
intro 2252
dne 2253
intro 2254
gen 2255
mp 2035 2082 2256
gen 2257
mp 590 2023 2258
intro 2259
imp 91 577
spec 160 0 993
spec 2261 1 2262
spec 91 1 993
mp 91 2263 2264
gen 2265
mp 578 2260 2266
intro 2267
= 5 51
= 17 51
= 394 1469
imp 2271 83
all 2272
imp 2273 83
+ 1474 121
= 106 2275
imp 2276 83
all 2277
imp 2278 83
imp 2279 83
imp 2274 2280
imp 2281 83
= 7 1469
imp 2283 83
all 2284
imp 2285 83
+ 1474 5
= 106 2287
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
imp 2286 2292
imp 2293 83
= 106 1
imp 2294 2295
imp 2282 2296
* 51 106
s 2298
= 154 2299
imp 2300 83
all 2301
imp 2302 83
* 1 2299
+ 2304 17
= 121 2305
imp 2306 83
all 2307
imp 2308 83
imp 2309 83
imp 2303 2310
imp 2311 83
= 7 2299
imp 2313 83
all 2314
imp 2315 83
+ 2304 5
= 121 2317
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
imp 2316 2322
imp 2323 83
imp 2324 98
imp 2312 2325
all 2326
= 245 496
imp 2328 83
all 2329
imp 2330 83
imp 2331 83
imp 494 2332
imp 2333 83
= 245 508
imp 2335 83
all 2336
imp 2337 83
imp 2338 83
imp 507 2339
imp 2340 83
imp 2341 98
imp 2334 2342
all 2343
all 2344
all 2345
spec 521 5 993
spec 2346 1 2347
spec 519 0 2348
spec 2327 17 2349
spec 2297 51 2350
mp 557 2351 993
mp 244 2352 993
intro 2353
mp 557 993 993
intro 2355
intro 2356
mp 559 993 2357
intro 2358
dne 2359
mp 557 2354 2360
intro 2361
mp 545 993 993
intro 2363
intro 2364
mp 559 993 2365
intro 2366
dne 2367
mp 545 2362 2368
intro 2369
mp 560 993 993
intro 2371
intro 2372
mp 562 993 2373
intro 2374
dne 2375
mp 560 2370 2376
intro 2377
mp 562 993 1865
intro 2379
dne 2380
mp 244 2378 2381
intro 2382
mp 563 2383 993
mp 2270 993 2384
intro 2385
gen 2386
mp 565 993 2387
intro 2388
dne 2389
mp 2269 993 2390
intro 2391
gen 2392
mp 568 993 2393
intro 2394
dne 2395
intro 2396
gen 2397
gen 2398
mp 573 2268 2399
intro 2400
+ 1892 17
= 2402 361
imp 2403 83
all 2404
imp 2405 83
imp 2406 83
imp 494 2407
imp 2408 83
* 291 361
s 2410
= 290 2411
imp 2412 83
all 2413
imp 2414 83
* 2411 1
+ 2416 106
= 2417 245
imp 2418 83
all 2419
imp 2420 83
imp 2421 83
imp 2415 2422
imp 2423 83
= 7 2411
imp 2425 83
all 2426
imp 2427 83
+ 2416 5
= 2429 245
imp 2430 83
all 2431
imp 2432 83
imp 2433 83
imp 2428 2434
imp 2435 83
= 17 1
imp 2436 2437
imp 2424 2438
* 362 245
s 2440
= 154 2441
imp 2442 83
all 2443
imp 2444 83
* 2441 1
+ 2446 17
= 2447 336
imp 2448 83
all 2449
imp 2450 83
imp 2451 83
imp 2445 2452
imp 2453 83
= 7 2441
imp 2455 83
all 2456
imp 2457 83
+ 2446 5
= 2459 336
imp 2460 83
all 2461
imp 2462 83
imp 2463 83
imp 2458 2464
imp 2465 83
imp 2466 98
imp 2454 2467
all 2468
= 449 265
imp 2470 83
all 2471
imp 2472 83
imp 2473 83
imp 447 2474
imp 2475 83
= 461 265
imp 2477 83
all 2478
imp 2479 83
imp 2480 83
imp 460 2481
imp 2482 83
imp 2483 98
imp 2476 2484
all 2485
all 2486
spec 473 121 993
spec 2487 250 2488
spec 2469 5 2489
spec 2439 1 2490
* 1 2411
+ 2492 5
= 245 2493
imp 2494 83
all 2495
imp 2496 83
imp 2497 83
imp 2428 2498
imp 2499 83
imp 2500 2436
* 1567 1
+ 2502 5
= 2503 336
imp 2504 83
all 2505
imp 2506 83
imp 2507 83
imp 1571 2508
imp 2509 83
imp 1580 2510
all 2511
= 265 257
imp 2513 83
all 2514
imp 2515 83
imp 2516 83
imp 255 2517
imp 2518 83
= 476 265
imp 2520 83
all 2521
imp 2522 83
imp 2523 83
imp 255 2524
imp 2525 83
imp 2519 2526
all 2527
all 2528
spec 487 121 993
spec 2529 106 2530
spec 2512 17 2531
spec 2501 5 2532
mp 503 2533 993
mp 2409 2491 2534
spec 2501 1 2532
mp 515 2536 993
mp 1917 2535 2537
intro 2538
intro 2539
gen 2540
gen 2541
gen 2542
gen 2543
gen 2544
mp 522 2401 2545
intro 2546
mp 263 993 1982
intro 2548
dne 2549
mp 255 993 2550
mp 261 993 993
intro 2552
intro 2553
mp 263 993 2554
intro 2555
dne 2556
spec 2404 1 993
= 1996 1
= 1 361
refl 121
law 2561
subst 2560 121 257 993 2562
subst 2559 257 121 2563 2003
mp 477 2558 2564
intro 2565
mp 2406 993 2566
intro 2567
gen 2568
mp 260 2557 2569
intro 2570
dne 2571
mp 480 2551 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
gen 2578
mp 488 2547 2579
intro 2580
imp 434 83
all 2582
= 106 17
= 430 2160
+ 1 121
+ 1 106
= 2586 2587
= 121 106
imp 2588 2589
+ 1 361
= 2591 13
= 361 5
imp 2592 2593
all 2594
spec 46 106 993
spec 2595 17 2596
spec 2590 292 2597
+ 1347 121
= 2599 1
= 245 1
+ 2108 106
+ 1347 106
= 2602 2603
imp 322 2437
imp 115 2605
spec 196 5 993
spec 2606 1 2607
= 290 362
imp 2609 83
all 2610
imp 2611 83
= 394 602
imp 2613 83
all 2614
imp 2615 83
+ 363 106
= 2617 245
+ 2108 121
= 2619 245
imp 2620 181
imp 2618 2621
imp 2616 2622
= 786 1092
imp 2624 83
all 2625
imp 2626 83
+ 755 121
= 2628 336
* 602 1
+ 2630 361
= 2631 336
imp 2632 181
imp 2629 2633
imp 2627 2634
all 2635
= 878 1385
imp 2637 83
all 2638
imp 2639 83
+ 1313 361
= 2641 265
* 1092 1
+ 2643 17
= 2644 265
imp 2645 181
imp 2642 2646
imp 2640 2647
all 2648
all 2649
= 394 1561
imp 2651 83
all 2652
imp 2653 83
+ 1386 106
= 2655 341
* 1385 1
+ 2657 17
= 2658 341
imp 2659 181
imp 2656 2660
imp 2654 2661
all 2662
all 2663
all 2664
= 430 735
= 433 735
imp 2667 181
imp 2666 2668
imp 429 2669
all 2670
all 2671
all 2672
all 2673
spec 442 361 993
spec 2674 121 2675
spec 2665 17 2676
spec 2650 106 2677
spec 2636 1 2678
spec 2623 5 2679
mp 2612 2680 993
mp 434 2681 993
mp 431 2682 993
mp 102 2608 2683
= 786 602
imp 2685 83
all 2686
imp 2687 83
= 2599 245
= 2602 245
imp 2690 322
imp 2689 2691
imp 2688 2692
= 878 1092
imp 2694 83
all 2695
imp 2696 83
+ 755 361
= 2698 336
+ 2630 121
= 2700 336
imp 2701 181
imp 2699 2702
imp 2697 2703
all 2704
+ 1092 1
= 2706 1385
imp 2707 83
all 2708
imp 2709 83
+ 1313 245
= 2711 265
imp 2712 2646
imp 2710 2713
all 2714
all 2715
spec 2665 106 2676
spec 2716 17 2717
spec 2705 5 2718
spec 2693 1 2719
mp 429 2720 993
mp 431 2721 993
mp 434 2722 993
mp 181 2684 2723
subst 1193 5 1 2724 1201
subst 1065 1 5 2725 1085
refl 2160
law 2727
subst 2604 5 1 2726 2728
= 1 2617
refl 433
law 2731
subst 2730 433 361 993 2732
subst 2601 433 2160 2729 2733
subst 2600 361 2160 2734 993
mp 2585 2598 2735
mp 2584 993 2736
intro 2737
gen 2738
mp 2583 993 2739
intro 2740
dne 2741
mp 37 993 2742
intro 2743
gen 2744
mp 452 993 2745
intro 2746
dne 2747
intro 2748
mp 465 993 993
intro 2750
intro 2751
mp 467 993 2752
intro 2753
dne 2754
mp 465 2749 2755
intro 2756
mp 467 993 2244
intro 2758
dne 2759
mp 460 2757 2760
intro 2761
mp 468 2762 993
intro 2763
mp 453 993 993
intro 2765
intro 2766
mp 455 993 2767
intro 2768
dne 2769
mp 453 2764 2770
intro 2771
mp 447 993 993
intro 2773
intro 2774
mp 455 993 2775
intro 2776
dne 2777
mp 447 2772 2778
intro 2779
mp 456 2780 993
intro 2781
intro 2782
gen 2783
gen 2784
gen 2785
gen 2786
mp 474 2581 2787
intro 2788
s 2599
+ 2790 1
= 2791 2599
imp 2792 83
all 2793
imp 2794 83
spec 166 430 993
+ 2617 1
= 2797 2599
imp 2798 83
all 2799
imp 2800 83
= 2791 2617
imp 2802 83
all 2803
imp 2804 83
+ 1791 361
s 2806
+ 2807 1
* 602 17
+ 2809 121
= 2808 2810
imp 2811 83
all 2812
imp 2813 83
+ 2810 1
= 2815 5
imp 2816 83
all 2817
imp 2818 83
= 2808 5
imp 2820 83
all 2821
imp 2822 83
imp 2819 2823
imp 2814 2824
* 1092 121
+ 2826 245
s 2827
+ 2828 1
= 2829 17
imp 2830 83
all 2831
imp 2832 83
= 2829 5
imp 2834 83
all 2835
imp 2836 83
imp 102 2837
imp 2833 2838
all 2839
s 430
spec 119 2841 993
spec 2840 433 2842
spec 2825 430 2843
+ 1347 362
+ 2845 1
= 2846 2617
imp 2847 83
all 2848
imp 2849 83
= 2791 2845
imp 2851 83
all 2852
imp 2853 83
+ 1791 602
= 2808 2855
imp 2856 83
all 2857
imp 2858 83
+ 2855 1
= 2860 5
imp 2861 83
all 2862
imp 2863 83
imp 2864 2823
imp 2859 2865
spec 2840 2200 2842
spec 2866 433 2867
+ 1347 291
+ 2869 1
= 2870 2845
imp 2871 83
all 2872
imp 2873 83
= 2791 2869
imp 2875 83
all 2876
imp 2877 83
+ 1791 362
= 2808 2879
imp 2880 83
all 2881
imp 2882 83
+ 2879 1
= 2884 5
imp 2885 83
all 2886
imp 2887 83
imp 2888 2823
imp 2883 2889
+ 292 289
spec 2840 2891 2842
spec 2890 2200 2892
= 2841 2891
= 2790 1
imp 2895 2823
spec 104 2841 993
spec 2896 2891 2897
= 1 2869
addS 292 106
law 2900
refl 2891
law 2902
subst 2899 2891 2841 2901 2903
mp 2894 2898 2904
mp 2878 2893 2905
+ 1347 1
= 2907 1347
imp 2908 83
all 2909
imp 2910 83
+ 1791 1
= 2912 1791
imp 2913 83
all 2914
imp 2915 83
= 786 5
imp 2917 83
all 2918
imp 2919 83
+ 1791 5
= 2884 2921
imp 2922 83
all 2923
imp 2924 83
imp 2920 2925
imp 2916 2926
+ 2826 1
= 2928 2826
imp 2929 83
all 2930
imp 2931 83
+ 2826 17
+ 2933 1
+ 2826 5
= 2934 2935
imp 2936 83
all 2937
imp 2938 83
imp 102 2939
imp 2932 2940
all 2941
* 1385 361
+ 2943 1
= 2944 106
imp 2945 83
all 2946
imp 2947 83
+ 2943 17
+ 2949 1
= 2950 129
imp 2951 83
all 2952
imp 2953 83
imp 102 2954
imp 2948 2955
all 2956
all 2957
spec 138 292 993
spec 2958 292 2959
spec 2942 289 2960
spec 2927 291 2961
spec 86 292 993
mp 2911 2962 2963
mp 429 2964 993
mp 2874 2906 2965
mp 2854 2868 2966
+ 363 1
= 2968 2617
imp 2969 83
all 2970
imp 2971 83
= 2846 363
imp 2973 83
all 2974
imp 2975 83
= 2860 2809
imp 2977 83
all 2978
imp 2979 83
+ 2809 1
= 2981 5
imp 2982 83
all 2983
imp 2984 83
imp 2985 2864
imp 2980 2986
+ 2826 1092
+ 2988 1
= 2989 17
imp 2990 83
all 2991
imp 2992 83
= 2989 5
imp 2994 83
all 2995
imp 2996 83
imp 102 2997
imp 2993 2998
all 2999
spec 119 2200 993
spec 3000 432 3001
spec 2987 433 3002
* 362 153
+ 3004 1
= 3005 363
imp 3006 83
all 3007
imp 3008 83
= 2846 3004
imp 3010 83
all 3011
imp 3012 83
* 602 289
= 2860 3014
imp 3015 83
all 3016
imp 3017 83
+ 3014 1
= 3019 5
imp 3020 83
all 3021
imp 3022 83
imp 3023 2864
imp 3018 3024
spec 3000 2196 3001
spec 3025 432 3026
= 2200 2196
= 2845 1
imp 3029 2864
spec 104 2200 993
spec 3030 2196 3031
= 1 3004
mulS 291 5
law 3034
refl 2196
law 3036
subst 3033 2196 2200 3035 3037
mp 3028 3032 3038
mp 3013 3027 3039
= 3019 755
imp 3041 83
all 3042
imp 3043 83
imp 1617 3044
imp 1790 3045
= 2706 1092
imp 3047 83
all 3048
imp 3049 83
* 1092 17
+ 3051 1
= 3052 1313
imp 3053 83
all 3054
imp 3055 83
imp 102 3056
imp 3050 3057
all 3058
+ 1385 1
= 3060 106
imp 3061 83
all 3062
imp 3063 83
* 1385 17
+ 3065 1
= 3066 142
imp 3067 83
all 3068
imp 3069 83
imp 102 3070
imp 3064 3071
all 3072
all 3073
spec 151 291 993
spec 3074 291 3075
spec 3059 6 3076
spec 3046 1 3077
mp 1786 3078 1824
mp 189 3079 993
mp 3009 3040 3080
mp 2976 3003 3081
= 433 433
spec 2970 17 993
mp 3083 3084 2732
intro 3085
mp 2972 3082 3086
mp 2850 2967 3087
mp 2805 2844 3088
= 433 430
= 2617 1
imp 3091 2819
spec 104 433 993
spec 3092 430 3093
= 1 2599
refl 430
law 3096
subst 3095 430 361 993 3097
subst 3091 361 430 3098 993
mp 3090 3094 3099
mp 2801 3089 3100
mp 2795 2796 3101
intro 3102
imp 181 83
spec 203 1 993
spec 202 5 3105
mp 3104 3106 993
mp 189 3103 3107
intro 3108
dne 3109
intro 3110
intro 3111
intro 3112
gen 3113
gen 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 443 2789 3119
intro 3120
= 211 51
imp 3122 83
all 3123
imp 3124 83
spec 166 51 993
= 723 5
imp 3127 83
all 3128
imp 3129 83
imp 3130 1016
imp 718 3131
= 211 17
imp 3133 83
all 3134
imp 3135 83
imp 102 1016
imp 3136 3137
all 3138
spec 119 210 993
spec 3139 106 3140
spec 3132 51 3141
mp 224 3142 993
mp 331 3143 993
mp 3125 3126 3144
intro 3145
dne 3146
intro 3147
mp 333 993 3148
= 225 0
imp 3150 83
all 3151
imp 3152 83
spec 166 0 993
= 107 0
imp 3155 83
all 3156
imp 3157 83
= 122 5
imp 3159 83
all 3160
imp 3161 83
imp 3162 687
imp 722 3163
spec 1001 17 1002
spec 3164 0 3165
mp 229 3166 993
imp 2295 3162
spec 104 17 993
spec 3168 0 3169
mp 334 3170 993
mp 3158 3167 3171
mp 3153 3154 3172
intro 3173
dne 3174
intro 3175
mp 335 993 3176
imp 327 83
imp 322 3178
imp 3179 83
imp 3180 83
imp 318 3181
imp 3182 83
spec 406 1 993
mp 318 993 993
mp 322 993 993
mp 327 3186 993
intro 3187
mp 3180 3185 3188
intro 3189
mp 3183 3184 3190
intro 3191
intro 3192
intro 3193
mp 410 3177 3194
intro 3195
mp 413 3149 3196
intro 3197
intro 3198
intro 3199
intro 3200
intro 3201
intro 3202
gen 3203
gen 3204
gen 3205
gen 3206
mp 425 3121 3207
intro 3208
= 107 51
imp 3210 83
all 3211
imp 3212 83
imp 3213 83
imp 3162 83
= 7 121
imp 3216 83
all 3217
imp 3218 83
imp 3215 3219
spec 203 17 993
spec 3220 51 3221
= 154 17
imp 3223 83
all 3224
imp 3225 83
spec 166 5 993
+ 205 1
= 3228 17
imp 3229 83
all 3230
imp 3231 83
* 17 121
= 290 3233
imp 3234 83
all 3235
imp 3236 83
+ 3233 1
= 3238 5
imp 3239 83
all 3240
imp 3241 83
imp 3242 1617
imp 3237 3243
* 1 17
spec 1630 3245 1631
spec 3244 5 3246
mp 209 3247 993
= 3228 5
imp 3249 83
all 3250
imp 3251 83
= 3238 17
imp 3253 83
all 3254
imp 3255 83
imp 102 3242
imp 3256 3257
* 106 361
+ 3259 1
= 3260 17
imp 3261 83
all 3262
imp 3263 83
= 3260 5
imp 3265 83
all 3266
imp 3267 83
imp 102 3268
imp 3264 3269
all 3270
spec 119 3245 993
spec 3271 1 3272
spec 3258 5 3273
= 3228 205
imp 3275 83
all 3276
imp 3277 83
= 3238 3233
imp 3279 83
all 3280
imp 3281 83
imp 3242 3242
imp 3282 3283
spec 3271 3245 3272
spec 3284 1 3285
= 3245 3245
= 205 1
imp 3288 3242
spec 104 3245 993
spec 3289 3245 3290
refl 3245
law 3292
mp 3287 3291 3293
mp 3278 3286 3294
* 5 51
+ 3296 1
= 3297 5
imp 3298 83
all 3299
imp 3300 83
= 3228 3296
imp 3302 83
all 3303
imp 3304 83
* 17 51
= 3238 3306
imp 3307 83
all 3308
imp 3309 83
+ 3306 1
= 3311 5
imp 3312 83
all 3313
imp 3314 83
imp 3315 3242
imp 3310 3316
spec 3271 52 3272
spec 3317 1 3318
= 25 17
imp 3320 83
all 3321
imp 3322 83
= 3238 69
imp 3324 83
all 3325
imp 3326 83
imp 3162 3327
imp 3323 3328
= 107 106
imp 3330 83
all 3331
imp 3332 83
* 106 17
+ 3334 1
= 3335 142
imp 3336 83
all 3337
imp 3338 83
imp 102 3339
imp 3333 3340
all 3341
spec 151 1 993
spec 150 1 3343
spec 3342 17 3344
spec 3329 51 3345
spec 86 1 993
mp 86 3346 3347
mp 3213 3348 993
mp 3305 3319 3349
= 3296 1
imp 3351 3315
spec 104 52 993
spec 3352 1 3353
spec 53 1 993
mp 53 3354 3355
mp 3301 3350 3356
mp 3252 3295 3357
mp 3252 3274 3358
mp 181 3359 993
mp 3232 3248 3360
mp 3226 3227 3361
intro 3362
mp 3214 3222 3363
intro 3364
intro 3365
gen 3366
gen 3367
gen 3368
mp 220 3209 3369
intro 3370
imp 1065 83
spec 192 1 993
spec 191 5 3373
imp 115 83
imp 3375 322
spec 183 5 993
spec 3376 1 3377
mp 177 3378 993
mp 181 3374 3379
imp 2437 115
spec 104 5 993
spec 3381 1 3382
subst 1065 1 5 993 1085
mp 98 3383 3384
mp 102 993 3385
intro 3386
mp 3372 3380 3387
intro 3388
gen 3389
gen 3390
mp 204 3371 3391
intro 3392
= 290 17
imp 3394 83
all 3395
imp 3396 83
imp 102 1617
imp 3397 3398
spec 1630 1 1631
spec 3399 5 3400
imp 2437 83
imp 3402 1617
imp 115 3403
spec 192 5 993
spec 3404 1 3405
mp 102 3406 993
mp 185 3407 993
mp 189 3401 3408
mp 181 3409 993
mp 3226 3227 3410
intro 3411
dne 3412
intro 3413
intro 3414
gen 3415
gen 3416
mp 197 3393 3417
intro 3418
spec 175 1 993
mp 169 3420 993
= 394 106
imp 3422 83
all 3423
imp 3424 83
spec 3423 1 993
+ 291 5
= 3427 1
= 1 106
= 1 127
refl 129
law 3431
subst 3430 129 17 993 3432
refl 17
law 3434
subst 3429 17 129 3433 3435
= 3427 122
subst 1193 5 170 993 1201
+ 51 2587
+ 106 170
+ 121 6
= 1 3441
= 3441 1
+ 106 225
+ 51 5
+ 121 3445
= 3446 1
+ 51 107
+ 121 5
+ 51 3449
= 3450 225
= 122 2586
spec 15 106 993
spec 3452 1 3453
refl 3448
law 3455
subst 3451 107 2587 3454 3456
+ 121 225
+ 51 122
= 3458 3459
+ 361 8
+ 5 723
= 3461 3462
all 3463
spec 34 106 993
spec 3464 51 3465
spec 3460 1 3466
subst 3447 3448 3439 3457 3467
= 3441 122
= 6 1
+ 1 51
spec 15 1 993
spec 14 51 3472
+ 5 51
= 1 3474
= 3474 1
+ 1 0
s 3477
+ 5 0
s 3479
= 3480 170
add0 1
law 3482
refl 3478
law 3484
subst 3481 3477 1 3483 3485
addS 1 0
law 3487
subst 3476 3478 170 3486 3488
refl 3471
law 3490
subst 3475 3471 170 3489 3491
subst 3470 3471 225 3473 3492
refl 3440
law 3494
subst 3469 170 225 3493 3495
subst 3443 3444 3439 3468 3496
subst 3442 3440 3439 3497 3495
+ 51 106
+ 3499 1
+ 51 121
+ 3501 5
= 3502 1
+ 3501 1
= 3504 3459
+ 3445 1
+ 51 8
= 3506 3507
all 3508
spec 23 51 993
spec 3509 106 3510
spec 3505 1 3511
subst 3503 3448 3439 3457 3512
= 3427 13
= 291 1
+ 106 51
spec 3452 51 3453
+ 121 51
= 1 3518
= 3518 1
+ 106 0
s 3521
+ 121 0
s 3523
= 3524 170
add0 106
law 3526
refl 3522
law 3528
subst 3525 3521 106 3527 3529
addS 106 0
law 3531
subst 3520 3522 289 3530 3532
refl 3516
law 3534
subst 3519 3516 289 3533 3535
subst 3515 3516 3499 3517 3536
refl 290
law 3538
subst 3514 289 3499 3537 3539
subst 3428 3500 3439 3513 3540
subst 3428 3439 3440 3498 3541
subst 3437 170 5 3438 3542
subst 3428 129 17 3436 3543
mp 3394 3426 3544
intro 3545
mp 3425 993 3546
intro 3547
gen 3548
mp 173 3421 3549
intro 3550
dne 3551
mp 3397 993 3552
intro 3553
= 106 107
subst 1065 1 0 993 1085
= 1 3521
+ 17 0
add0 17
law 3559
refl 3558
law 3561
subst 3557 3558 17 3560 3562
subst 3555 0 1 3556 3563
subst 2295 25 5 993 3564
mp 37 993 3565
intro 3566
dne 3567
mp 3397 993 3568
intro 3569
mp 169 3554 3570
intro 3571
dne 3572
mp 3397 993 3573
intro 3574
gen 3575
mp 101 993 3576
intro 3577
dne 3578
intro 3579
intro 3580
gen 3581
gen 3582
mp 193 3419 3583
intro 3584
imp 189 83
= 8 153
imp 3587 83
all 3588
imp 3589 83
imp 3586 3590
all 3591
imp 183 3592
all 3593
imp 91 83
= 8 0
imp 3596 83
all 3597
imp 3598 83
imp 3595 3599
all 3600
ind 183
mp 91 993 2264
intro 3603
dne 3604
intro 3605
gen 3606
mp 3601 3602 3607
= 25 289
imp 3609 83
all 3610
imp 3611 83
= 8 291
imp 3613 83
all 3614
imp 3615 83
spec 160 1 993
spec 159 17 3617
imp 3215 393
spec 3619 1 993
= 394 6
imp 3621 83
all 3622
imp 3623 83
imp 3162 3624
spec 160 17 993
spec 3625 1 3626
mp 115 3627 993
subst 1627 170 5 3438 3628
mp 3397 993 3629
intro 3630
mp 3375 3620 3631
mp 322 3618 3632
subst 3616 170 5 3438 3633
mp 3612 993 3634
intro 3635
gen 3636
mp 173 3421 3637
intro 3638
dne 3639
mp 3590 993 3640
intro 3641
= 8 289
imp 3643 83
all 3644
imp 3645 83
spec 91 6 993
subst 3646 0 1 3556 3647
mp 3590 993 3648
intro 3649
mp 169 3642 3650
intro 3651
dne 3652
intro 3653
gen 3654
intro 3655
gen 3656
mp 3594 3608 3657
mp 184 3585 3658
intro 3659
= 170 0
imp 3661 83
= 6 170
imp 3663 83
all 3664
imp 3665 83
imp 3662 3666
imp 175 3667
all 3668
= 0 0
imp 3670 83
= 0 170
imp 3672 83
all 3673
imp 3674 83
imp 3671 3675
ind 175
refl 0
law 3678
mp 3670 993 3679
intro 3680
dne 3681
intro 3682
mp 3676 3677 3683
= 170 170
spec 3664 1 993
refl 170
law 3687
mp 3685 3686 3688
intro 3689
intro 3690
intro 3691
gen 3692
mp 3669 3684 3693
mp 176 3660 3694
intro 3695
nz 1
law 3697
+ 5 170
= 3699 3479
+ 1 6
= 3701 3477
= 6 0
imp 3702 3703
+ 1 153
= 3705 13
= 153 5
imp 3706 3707
all 3708
spec 46 170 993
spec 3709 0 3710
spec 3704 5 3711
+ 17 6
= 3713 1
+ 153 5
= 3715 1
= 1 3558
add0 5
law 3718
refl 3479
law 3720
subst 3717 3479 5 3719 3721
subst 3716 5 3479 3722 993
+ 51 13
= 1 3715
+ 51 17
+ 3726 5
= 3727 1
+ 51 18
= 3729 225
= 25 42
spec 15 5 993
spec 3731 1 3732
refl 3507
law 3734
subst 3730 8 13 3733 3735
+ 3726 1
+ 51 25
= 3737 3738
spec 3509 5 3510
spec 3739 1 3740
subst 3728 3507 3724 3736 3741
= 3715 13
spec 3731 51 3732
+ 17 51
= 1 3745
= 3745 1
s 3558
= 3748 170
refl 3480
law 3750
subst 3749 3479 5 3719 3751
addS 5 0
law 3753
subst 3747 3480 6 3752 3754
refl 3474
law 3756
subst 3746 3474 6 3755 3757
subst 2140 3474 3445 3744 3758
refl 7
law 3760
subst 3743 6 3445 3759 3761
subst 3716 3506 3724 3742 3762
subst 3725 7 3724 3763 3761
+ 5 225
+ 17 3445
= 3766 1
+ 17 225
= 3768 3738
+ 106 8
+ 5 107
= 3770 3771
all 3772
spec 34 5 993
spec 3773 51 3774
spec 3769 1 3775
subst 3767 3507 3724 3736 3776
= 3713 25
refl 3699
law 3779
subst 3778 170 225 3493 3780
subst 3714 3765 3724 3777 3781
subst 3714 3724 7 3764 3782
subst 3714 7 3479 3723 3783
mp 3700 3712 3784
mp 3661 3698 3785
mp 83 993 3786
intro 3787
gen 3788
mp 164 993 3789
intro 3790
dne 3791
intro 3792
gen 3793
mp 167 3696 3794
intro 3795
= 290 153
imp 3797 83
all 3798
imp 3799 83
spec 3798 1 993
+ 289 5
= 3802 170
= 1 129
refl 25
law 3805
subst 3804 25 5 993 3806
subst 1193 5 25 3807 1201
= 3802 1
+ 51 42
s 25
s 129
= 1 3812
= 3812 1
+ 42 51
+ 5 106
+ 3816 51
= 3817 1
+ 1 3726
= 3765 3507
spec 34 1 993
spec 33 51 3821
spec 3820 17 3822
+ 1 3745
+ 5 3516
= 3825 8
= 107 2587
spec 15 17 993
spec 3827 51 3828
refl 3824
law 3830
subst 3826 3745 3726 3829 3831
+ 3816 1
= 3833 3771
spec 23 1 993
spec 22 17 3835
spec 3834 51 3836
subst 3818 3824 3819 3832 3837
subst 3818 3819 3810 3823 3838
s 42
= 1 3817
+ 42 0
s 3842
+ 3816 0
s 3844
= 3845 170
add0 42
law 3847
refl 3843
law 3849
subst 3846 3842 42 3848 3850
addS 42 0
law 3852
subst 3818 3843 3840 3851 3853
refl 3815
law 3855
subst 3841 3815 3840 3854 3856
= 3812 170
spec 3827 1 3828
refl 3811
law 3860
subst 3858 25 42 3859 3861
subst 3814 3840 3815 3857 3862
subst 3814 3815 3810 3839 3863
subst 3813 3811 3810 3864 3861
+ 3499 5
= 3866 1
+ 51 129
= 3868 225
refl 3738
law 3870
subst 3869 25 42 3859 3871
= 3500 3448
spec 3509 17 3510
spec 3873 1 3874
subst 3867 3738 3810 3872 3875
= 3802 13
= 289 1
= 1 3516
= 3516 1
= 3522 170
refl 3748
law 3882
subst 3881 3558 17 3560 3883
addS 17 0
law 3885
subst 3880 3748 153 3884 3886
refl 3745
law 3888
subst 3879 3745 153 3887 3889
subst 3878 3745 3726 3829 3890
refl 154
law 3892
subst 3877 153 3726 3891 3893
subst 3809 3737 3810 3876 3894
subst 3809 3810 3811 3865 3895
subst 3803 25 5 3808 3896
mp 155 3801 3897
intro 3898
mp 3800 993 3899
intro 3900
gen 3901
mp 101 993 3902
intro 3903
dne 3904
intro 3905
gen 3906
gen 3907
mp 161 3796 3908
intro 3909
* 361 106
+ 3911 1
= 3912 140
imp 3913 83
all 3914
imp 3915 83
* 245 121
+ 3917 1
= 3918 3911
imp 3919 83
all 3920
imp 3921 83
* 121 1
+ 205 3923
+ 3911 3924
= 3925 140
spec 3920 3924 993
+ 3233 64
+ 3917 3928
= 3929 668
+ 361 5
+ 245 17
= 1 3932
refl 3931
law 3934
subst 3933 3931 121 993 3935
subst 2560 121 3931 3936 2562
* 3932 5
+ 3233 3938
+ 3917 3939
* 3932 1
= 3940 3941
= 1 3449
refl 107
law 3944
subst 3943 107 17 993 3945
subst 3429 17 107 3946 3435
= 3940 1
+ 205 3259
+ 1179 3949
+ 64 3950
* 3931 107
* 3932 3449
= 1 3953
= 3953 1
+ 5 361
* 3956 2587
+ 17 245
+ 5 121
* 3958 3959
= 3960 1
+ 64 205
+ 1179 3259
+ 3962 3963
* 5 17
+ 3965 3233
* 121 245
+ 527 3967
+ 3966 3968
= 3969 1
+ 205 3963
+ 64 3971
+ 3233 3968
+ 3965 3973
+ 3965 1
= 3974 3975
+ 527 1
+ 3233 3977
+ 527 3238
= 3978 3979
+ 3259 8
+ 5 3260
= 3981 3982
all 3983
spec 34 205 993
spec 3984 1179 3985
spec 3980 3259 3986
refl 3972
law 3988
subst 3976 3971 3950 3987 3989
+ 3966 1
+ 3965 3238
= 3991 3992
* 17 106
+ 3994 5
+ 3995 1
+ 3994 8
= 3996 3997
all 3998
spec 23 64 993
spec 3999 205 4000
spec 3993 3963 4001
subst 3970 3972 3951 3990 4002
* 5 2587
* 361 2587
+ 4004 4005
* 17 3959
* 245 3959
+ 4007 4008
= 4009 1
+ 3962 4005
+ 3966 4008
= 4012 3991
= 4008 1
* 361 1
+ 4015 3911
* 245 5
+ 4017 3917
= 4018 1
+ 1179 3911
+ 527 3917
= 4021 3977
* 245 1
= 4023 1413
spec 66 361 993
spec 4024 106 4025
refl 4020
law 4027
subst 4022 3911 3259 4026 4028
+ 1 3917
= 4018 4030
spec 4024 1 4025
refl 4016
law 4033
subst 4031 4015 1179 4032 4034
subst 4019 4020 3963 4029 4035
* 245 8
+ 4017 4023
= 4037 4038
* 336 8
* 336 5
* 336 1
+ 4041 4042
= 4040 4043
all 4044
spec 74 361 993
spec 4045 1 4046
spec 4039 106 4047
subst 4014 4016 3963 4036 4048
refl 4011
law 4050
subst 4013 4005 3963 4049 4051
+ 1 4008
= 4009 4053
= 4007 1
+ 59 205
+ 69 3233
+ 1 3233
= 4057 4058
= 70 3245
spec 66 5 993
spec 4060 1 4061
refl 4056
law 4063
subst 4059 59 64 4062 4064
* 106 8
* 106 1
+ 142 4067
= 4066 4068
all 4069
spec 74 5 993
spec 4070 1 4071
spec 72 106 4072
subst 4055 4056 3962 4065 4073
refl 4006
law 4075
subst 4054 4004 3962 4074 4076
subst 4010 4011 3964 4052 4077
* 3958 1
+ 70 4023
= 4079 4080
* 129 1
+ 4067 59
= 4082 4083
all 4084
spec 80 5 993
spec 4085 361 4086
spec 4081 2587 4087
subst 3961 4006 3964 4078 4088
subst 3961 3964 3951 4003 4089
* 3956 107
* 3958 3449
= 4092 4079
refl 4091
law 4094
subst 4093 107 2587 3454 4095
* 1 3449
= 3953 4097
+ 1 245
= 835 4099
spec 15 361 993
spec 4100 5 4101
refl 3952
law 4103
subst 4098 3931 3956 4102 4104
subst 3955 4091 3957 4096 4105
subst 3955 3957 3951 4090 4106
subst 3954 3952 3951 4107 4104
+ 1179 205
+ 64 4109
+ 3259 4110
+ 527 3233
+ 3965 4112
+ 3967 4113
= 4114 1
+ 3259 4109
+ 64 4116
+ 3967 4112
+ 3965 4118
= 4119 3975
= 4118 1
+ 3259 205
+ 1179 4122
+ 3967 3233
+ 527 4124
= 4125 3977
+ 3967 1
+ 1 3967
= 4127 4128
spec 15 3259 993
spec 4129 205 4130
refl 4123
law 4132
subst 4126 4122 3949 4131 4133
+ 3967 3977
+ 527 4127
= 4135 4136
* 361 336
+ 4138 8
+ 4138 1
+ 5 4140
= 4139 4141
all 4142
spec 34 3259 993
spec 4143 1179 4144
spec 4137 205 4145
subst 4121 4123 3950 4134 4146
refl 4117
law 4148
subst 4120 4116 3950 4147 4149
+ 3967 3975
+ 3965 4127
= 4151 4152
spec 4143 64 4144
spec 4153 4109 4154
subst 4115 4117 3951 4150 4155
* 3931 1
+ 205 4157
+ 3259 4158
+ 3967 3939
= 4160 4127
= 3939 1
+ 64 1179
+ 205 4163
+ 3965 527
+ 3233 4165
= 4166 1
+ 205 1179
+ 64 4168
+ 3233 527
+ 3965 4170
= 4171 3975
= 3238 4058
spec 15 205 993
spec 4173 1179 4174
refl 4169
law 4176
subst 4172 4168 4109 4175 4177
+ 3233 3975
= 4179 3992
spec 3984 64 3985
spec 4180 1179 4181
subst 4167 4169 4110 4178 4182
= 3939 3238
= 3938 1
* 3956 1
* 3958 5
= 4187 1
+ 59 4015
+ 69 4017
= 4190 1
+ 64 4015
+ 3965 4017
= 4193 3975
refl 4192
law 4195
subst 4194 4015 1179 4032 4196
+ 1 4017
= 4190 4198
refl 4189
law 4200
subst 4199 59 64 4062 4201
subst 4191 4192 4163 4197 4202
spec 4081 1 4087
subst 4188 4189 4163 4203 4204
= 3938 64
refl 4157
law 4207
subst 4206 3931 3956 4102 4208
subst 4185 4186 4163 4205 4209
refl 4158
law 4211
subst 4184 4157 4163 4210 4212
subst 4162 4164 4110 4183 4213
refl 4159
law 4215
subst 4161 4158 4110 4214 4216
+ 1 3939
= 3940 4218
+ 3911 4158
refl 4220
law 4221
subst 4219 3911 3259 4026 4222
subst 3948 4159 4111 4217 4223
subst 3948 4111 3951 4156 4224
subst 3948 3951 3952 4108 4225
subst 3942 107 17 3947 4226
subst 3930 3931 121 3937 4227
mp 3926 3927 4228
intro 4229
mp 3922 993 4230
intro 4231
gen 4232
mp 110 993 4233
intro 4234
dne 4235
mp 3916 993 4236
intro 4237
gen 4238
mp 125 993 4239
intro 4240
dne 4241
intro 4242
intro 4243
gen 4244
gen 4245
gen 4246
gen 4247
mp 152 3910 4248
intro 4249
+ 361 106
+ 4251 1
= 4252 127
imp 4253 83
all 4254
imp 4255 83
+ 245 121
+ 4257 1
= 4258 4251
imp 4259 83
all 4260
imp 4261 83
+ 4251 8
= 4263 127
spec 4260 8 993
+ 4257 18
= 4266 2587
+ 3932 1
= 4266 4268
= 4266 1
+ 106 361
+ 5 4271
+ 1 4272
+ 3931 107
+ 3932 3449
= 1 4275
= 4275 1
+ 3956 2587
+ 3958 3959
= 4279 1
+ 1 4271
+ 5 4281
spec 3773 1 3774
spec 32 4271 4283
+ 361 2587
+ 5 4285
+ 245 3959
+ 17 4287
= 4288 25
= 4287 1
+ 1 4251
+ 5 4257
= 4292 8
spec 4100 106 4101
refl 4291
law 4295
subst 4293 4251 4271 4294 4296
+ 245 8
+ 5 835
= 4298 4299
+ 336 8
+ 5 928
= 4301 4302
all 4303
spec 34 361 993
spec 4304 1 4305
spec 4300 106 4306
subst 4290 4291 4281 4297 4307
refl 4286
law 4309
subst 4289 4285 4281 4308 4310
+ 3958 1
+ 17 835
= 4312 4313
+ 129 1
= 4315 3770
all 4316
spec 23 5 993
spec 4317 361 4318
spec 4314 2587 4319
subst 4280 4286 4282 4311 4320
subst 4280 4282 4273 4284 4321
+ 3956 107
+ 3958 3449
= 4324 4312
refl 4323
law 4326
subst 4325 107 2587 3454 4327
+ 1 3449
= 4275 4329
refl 4274
law 4331
subst 4330 3931 3956 4102 4332
subst 4277 4323 4278 4328 4333
subst 4277 4278 4273 4322 4334
subst 4276 4274 4273 4335 4332
+ 4271 13
+ 121 245
+ 5 17
+ 4338 4339
= 4340 1
+ 1 3956
+ 106 4342
+ 5 3958
+ 121 4344
= 4345 1
+ 106 3956
+ 1 4347
+ 121 3958
+ 5 4349
= 4350 8
+ 121 25
+ 17 122
= 4352 4353
spec 3464 5 3465
spec 4354 361 4355
refl 4348
law 4357
subst 4351 4347 4272 4356 4358
+ 121 8
+ 5 122
= 4360 4361
spec 3464 1 3465
spec 4362 3956 4363
subst 4346 4348 4273 4359 4364
+ 361 13
+ 106 4366
+ 245 4339
+ 121 4368
= 4369 122
= 4368 1
+ 1 3931
+ 5 3932
= 4373 8
refl 4372
law 4375
subst 4374 3931 3956 4102 4376
spec 4300 5 4306
subst 4371 4372 4342 4377 4378
refl 4367
law 4380
subst 4370 4366 4342 4379 4381
+ 4338 1
+ 121 835
= 4383 4384
+ 3931 1
= 4386 3461
all 4387
spec 23 106 993
spec 4388 361 4389
spec 4385 13 4390
subst 4341 4367 4343 4382 4391
subst 4341 4343 4273 4365 4392
+ 4271 8
+ 4338 18
= 4395 4383
refl 4394
law 4397
subst 4396 8 13 3733 4398
+ 1 18
= 4266 4400
refl 4263
law 4402
subst 4401 4251 4271 4294 4403
subst 4270 4394 4337 4399 4404
subst 4270 4337 4273 4393 4405
subst 4270 4273 4274 4336 4406
subst 4269 107 17 3947 4407
subst 4267 3931 121 3937 4408
mp 4264 4265 4409
intro 4410
mp 4262 993 4411
intro 4412
gen 4413
mp 110 993 4414
intro 4415
dne 4416
mp 4256 993 4417
intro 4418
gen 4419
mp 125 993 4420
intro 4421
dne 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 139 4250 4429
intro 4430
= 122 17
imp 4432 83
all 4433
imp 4434 83
= 723 106
imp 4436 83
all 4437
imp 4438 83
= 4360 17
spec 4437 8 993
+ 361 18
= 4442 1
= 4442 13
= 1 121
+ 361 17
= 1 4446
refl 3449
law 4448
subst 4447 3449 106 993 4449
refl 106
law 4451
subst 4445 106 3449 4450 4452
+ 1 3959
+ 3449 1
+ 4446 5
= 1 4456
= 4456 1
+ 3959 1
+ 17 361
+ 4460 5
= 4461 1
+ 5 2586
spec 32 121 4283
+ 17 3931
= 4465 25
= 723 2591
spec 15 121 993
spec 4467 1 4468
refl 4361
law 4470
subst 4466 122 2586 4469 4471
+ 4460 1
+ 17 723
= 4473 4474
spec 4317 121 4318
spec 4475 1 4476
subst 4462 4361 4463 4472 4477
subst 4462 4463 4454 4464 4478
= 4456 13
spec 4467 5 4468
refl 4455
law 4482
subst 4480 3449 3959 4481 4483
subst 4458 4459 4454 4479 4484
subst 4457 4455 4454 4485 4483
+ 121 13
+ 361 4339
= 4488 1
+ 5 4446
= 4490 8
refl 4329
law 4492
subst 4491 3449 3959 4481 4493
all 4300
spec 34 121 993
spec 4495 1 4496
spec 3463 5 4497
subst 4489 4329 4454 4494 4498
= 4442 723
refl 4360
law 4501
subst 4500 8 13 3733 4502
subst 4443 4487 4454 4499 4503
subst 4443 4454 4455 4486 4504
subst 4444 3449 106 4453 4505
subst 4443 107 17 3947 4506
mp 4440 4441 4507
intro 4508
mp 4439 993 4509
intro 4510
gen 4511
mp 110 993 4512
intro 4513
dne 4514
mp 4435 993 4515
intro 4516
gen 4517
mp 110 993 4518
intro 4519
dne 4520
intro 4521
intro 4522
gen 4523
gen 4524
gen 4525
mp 120 4431 4526
intro 4527
= 3479 1
spec 100 0 993
= 3558 1
subst 4531 5 1 993 3719
mp 4529 4530 4532
intro 4533
intro 4534
gen 4535
gen 4536
mp 105 4528 4537
intro 4538
= 3471 170
spec 94 51 993
= 1 6
subst 4542 170 225 3493 3688
subst 3476 225 170 4543 3473
mp 4540 4541 4544
intro 4545
gen 4546
mp 97 4539 4547
intro 4548
spec 89 1 993
spec 3 1 993
mp 3 4550 4551
intro 4552
gen 4553
mp 92 4549 4554
intro 4555
= 3477 1
spec 84 0 993
mp 4557 4558 3483
intro 4559
gen 4560
mp 87 4556 4561
intro 4562
+ 106 17
* 4564 5
= 4565 1
* 1 18
* 5 4564
= 4568 1
+ 3245 64
+ 205 3965
= 4571 1
+ 70 64
+ 142 3965
+ 142 1
= 4574 4575
spec 66 1 993
spec 65 5 4577
refl 4573
law 4579
subst 4576 64 59 4578 4580
+ 1 3965
= 4571 4582
spec 65 17 4577
refl 4570
law 4585
subst 4583 3245 70 4584 4586
subst 4572 4573 77 4581 4587
* 5 107
+ 205 59
= 4589 4590
spec 74 1 993
spec 73 17 4592
spec 4591 5 4593
subst 4569 4570 77 4588 4594
* 4564 1
* 1 4564
= 4596 4597
spec 66 18 993
spec 4598 1 4599
subst 4566 4567 77 4595 4600
gen 4601
gen 4602
gen 4603
mp 81 4563 4604
intro 4605
* 17 3699
* 17 170
+ 69 4608
= 4607 4609
imp 72 4610
all 4611
* 5 3477
* 5 0
+ 59 4614
= 4613 4615
ind 72
* 17 3479
= 4618 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4622 4623
* 17 0
= 1 4625
mul0 5
law 4627
refl 4614
law 4629
subst 4626 4614 0 4628 4630
refl 4621
law 4632
subst 4624 0 4614 4631 4633
= 1 4622
add0 59
law 4636
subst 4635 4621 59 4637 4633
subst 4620 4621 4615 4634 4638
= 4618 70
refl 4613
law 4641
subst 4640 3477 1 3483 4642
subst 4619 59 4615 4639 4643
mp 4616 4617 4644
* 106 3713
= 4646 1
* 17 9
s 18
* 106 4649
= 4650 1
+ 68 17
* 106 18
+ 4653 106
= 4654 1
+ 71 17
+ 3334 142
+ 4657 106
= 4658 1
+ 70 17
+ 69 4660
+ 142 106
+ 3334 4662
= 4663 3335
* 106 6
= 1 4665
mulS 17 1
law 4667
refl 4608
law 4669
subst 4666 4608 4660 4668 4670
refl 4661
law 4672
subst 4664 4660 4608 4671 4673
+ 4657 1
+ 3334 4575
= 4675 4676
* 121 106
+ 4678 5
+ 4679 1
+ 4678 8
= 4680 4681
all 4682
spec 23 69 993
spec 4683 70 4684
spec 4677 17 4685
subst 4659 4661 4609 4674 4686
= 4654 2587
refl 4652
law 4689
subst 4688 68 71 993 4690
subst 4655 4656 4609 4687 4691
mulS 17 8
law 4693
subst 4651 4652 4609 4692 4694
= 4646 4067
addS 5 1
law 4697
refl 4607
law 4699
subst 4696 3699 9 4698 4700
subst 4647 4648 4609 4695 4701
intro 4702
gen 4703
mp 4612 4645 4704
gen 4705
gen 4706
mp 75 4606 4707
intro 4708
* 5 170
= 4710 1904
imp 65 4711
all 4712
* 1 0
= 4714 48
ind 65
= 4614 1
* 0 5
= 1 4718
spec 49 1 993
refl 48
law 4721
subst 4719 48 0 4720 4722
mul0 1
law 4724
subst 4717 0 48 4723 4725
mp 4715 4716 4726
* 17 6
= 4728 1
+ 59 5
+ 69 17
= 4731 1
+ 64 5
* 6 17
= 1 4734
spec 62 1 993
spec 61 5 4736
refl 1904
law 4738
subst 4735 1904 4733 4737 4739
= 4731 42
refl 4730
law 4742
subst 4741 59 64 993 4743
subst 4732 4733 1904 4740 4744
mulS 5 1
law 4746
subst 4729 4730 1904 4745 4747
intro 4748
gen 4749
mp 4713 4727 4750
gen 4751
mp 67 4709 4752
intro 4753
* 6 170
+ 4710 170
= 4755 4756
imp 61 4757
all 4758
+ 4714 0
= 2064 4760
ind 61
= 2068 1
= 0 1
+ 4614 0
= 1 4765
add0 4714
law 4767
refl 4760
law 4769
subst 4766 4760 4714 4768 4770
= 1 4614
refl 4714
law 4773
subst 4772 4714 0 4725 4774
subst 4764 4714 4760 4771 4775
subst 4763 0 4760 4776 2072
mp 4761 4762 4777
* 153 6
= 4779 1
* 153 5
+ 4781 153
= 4782 1
+ 60 6
+ 69 5
+ 4785 153
= 4786 1
+ 60 5
s 4788
+ 4785 17
s 4790
= 4791 1
+ 4730 1
s 4793
+ 4731 5
s 4795
= 4796 1
+ 4730 170
+ 4731 6
= 4799 3701
= 1 4728
refl 4710
law 4802
subst 4801 4710 4730 4747 4803
refl 4798
law 4805
subst 4800 4730 4710 4804 4806
= 1 4799
addS 4730 1
law 4809
subst 4808 4798 4794 4810 4806
subst 4797 4798 4756 4807 4811
= 4791 170
+ 4785 1
+ 4623 5
= 4814 4815
+ 3334 5
+ 4817 1
+ 3335 5
= 4818 4819
all 4820
spec 29 59 993
spec 4821 1 4822
spec 4816 5 4823
refl 4789
law 4825
subst 4813 4788 4793 4824 4826
subst 4792 4794 4756 4812 4827
addS 60 5
law 4829
subst 4787 4789 4756 4828 4830
= 4782 3705
subst 4832 58 60 993 2215
subst 4783 4784 4756 4831 4833
mulS 6 1
law 4835
subst 4780 2213 4756 4834 4836
intro 4837
gen 4838
mp 4759 4778 4839
gen 4840
mp 63 4754 4841
intro 4842
* 51 170
= 4844 170
imp 56 4845
all 4846
* 51 0
= 4848 0
ind 56
mul0 51
law 4851
mp 4849 4850 4852
* 51 6
= 4854 1
+ 55 51
+ 230 51
= 4857 1
+ 55 0
s 4859
+ 230 0
s 4861
= 4862 1
s 55
= 231 170
refl 4864
law 4866
subst 4865 55 1 993 4867
= 4862 170
add0 55
law 4870
refl 4860
law 4872
subst 4869 4859 55 4871 4873
subst 4863 4864 170 4868 4874
addS 55 0
law 4876
subst 4858 4860 170 4875 4877
mulS 51 1
law 4879
subst 4855 4856 170 4878 4880
intro 4881
gen 4882
mp 4847 4853 4883
mp 57 4843 4884
intro 4885
+ 4714 1
+ 4614 5
= 4888 1
= 4888 13
refl 4887
law 4891
subst 4890 4714 0 4725 4892
subst 4889 2 1 4551 4893
mulS 1 0
law 4895
subst 3351 4887 1 4894 4896
gen 4897
mp 54 4886 4898
intro 4899
* 0 170
= 4901 0
imp 49 4902
all 4903
* 0 0
= 4905 0
ind 49
mul0 0
law 4908
mp 4906 4907 4909
* 0 6
= 4911 1
+ 48 0
+ 4718 0
= 4914 1
add0 48
law 4916
subst 4915 48 0 993 4917
mulS 0 1
law 4919
subst 4912 4913 0 4918 4920
intro 4921
gen 4922
mp 4904 4910 4923
mp 50 4900 4924
intro 4925
= 107 25
imp 4927 2584
= 122 8
= 121 5
imp 4929 4930
all 4931
spec 40 17 993
spec 4932 5 4933
spec 4928 1 4934
= 129 1
= 3816 1
spec 14 5 3472
subst 4937 13 8 4938 993
subst 4936 42 8 4939 3859
mp 36 4935 4940
intro 4941
gen 4942
gen 4943
gen 4944
mp 47 4926 4945
intro 4946
+ 17 170
= 4948 3699
imp 4949 37
imp 38 4950
all 4951
= 3479 3477
imp 4953 98
ind 38
subst 4531 3477 1 3483 993
subst 2437 3479 1 4956 3722
intro 4957
mp 4954 4955 4958
= 3811 9
inj 25 8
law 4961
+ 106 6
= 4963 1
subst 4964 3699 9 4698 993
= 1 4963
addS 17 1
law 4967
refl 4948
law 4969
subst 4966 4948 3811 4968 4970
subst 3814 4948 9 4965 4971
mp 4960 4962 4972
mp 36 993 4973
intro 4974
intro 4975
gen 4976
mp 4952 4959 4977
gen 4978
gen 4979
mp 41 4947 4980
intro 4981
+ 106 18
= 4983 1
+ 4564 5
= 4985 1
+ 4339 1
+ 17 106
+ 4988 1
+ 17 107
= 4989 4990
spec 4317 17 4318
spec 4991 1 4992
= 4985 13
spec 3827 5 3828
refl 19
law 4996
subst 4994 18 4339 4995 4997
subst 4986 4987 31 4993 4998
= 1 4985
+ 4564 1
+ 106 25
= 5001 5002
= 4455 4360
all 5004
spec 23 17 993
spec 5005 5 5006
spec 5003 1 5007
subst 5000 19 20 5008 4997
subst 4984 19 31 4999 5009
gen 5010
gen 5011
gen 5012
mp 35 4982 5013
intro 5014
+ 17 13
+ 129 17
= 1 5017
spec 5005 1 5006
spec 4316 5 5019
refl 26
law 5021
subst 5018 26 5016 5020 5022
= 4983 107
refl 20
law 5025
subst 5024 8 13 3733 5026
subst 4984 5016 26 5023 5027
subst 4986 20 26 5028 5008
gen 5029
gen 5030
gen 5031
mp 30 5015 5032
intro 5033
+ 18 170
+ 17 3699
= 5035 5036
imp 21 5037
all 5038
+ 8 0
+ 5 3477
= 5040 5041
ind 21
+ 18 0
= 5044 1
= 18 25
= 1 3479
refl 3477
law 5048
subst 5047 3477 1 3483 5049
refl 8
law 5051
subst 5046 1 3477 5050 5052
add0 8
law 5054
subst 5045 8 5041 5053 5055
mp 5042 5043 5056
+ 4564 6
= 5058 1
s 19
s 4985
= 5061 1
s 20
s 4983
= 5064 1
+ 17 9
+ 106 4649
= 5067 107
= 1 3713
subst 5069 3699 9 4698 3780
refl 5066
law 5071
subst 5068 9 3699 5070 5072
= 1 5067
addS 17 8
law 5075
subst 5074 5066 5063 5076 5072
subst 5065 5066 5036 5073 5077
= 5061 170
refl 5060
law 5080
subst 5079 19 20 993 5081
subst 5062 5063 5036 5078 5082
addS 18 1
law 5084
subst 5059 5060 5036 5083 5085
intro 5086
gen 5087
mp 5039 5057 5088
gen 5089
gen 5090
mp 24 5034 5091
intro 5092
+ 170 5
= 3699 5094
imp 14 5095
all 5096
= 3477 2
ind 14
+ 0 5
= 1 5100
refl 2
law 5102
subst 5101 2 1 4551 5103
subst 4529 1 2 5104 3483
mp 5098 5099 5105
= 4649 1
s 13
+ 6 17
= 1 5109
spec 11 1 993
spec 10 5 5111
refl 5094
law 5113
subst 5110 5094 5108 5112 5114
= 4649 170
refl 9
law 5117
subst 5116 8 13 993 5118
subst 5107 5108 5094 5115 5119
subst 3714 9 5094 5120 4698
intro 5121
gen 5122
mp 5097 5106 5123
gen 5124
mp 16 5093 5125
intro 5126
+ 6 170
s 3699
= 5128 5129
imp 10 5130
all 5131
+ 170 0
= 5133 3478
ind 10
+ 6 0
= 5136 1
subst 3663 1 3477 5050 3688
add0 170
law 5139
subst 5137 170 3478 5138 5140
mp 5134 5135 5141
+ 153 6
= 5143 1
s 7
s 3715
= 5146 1
s 9
s 4649
= 5149 170
refl 5148
law 5151
subst 5150 9 3699 5070 5152
= 5146 170
refl 5145
law 5155
subst 5154 7 9 993 5156
subst 5147 5148 5129 5153 5157
addS 6 1
law 5159
subst 5144 5145 5129 5158 5160
intro 5161
gen 5162
mp 5132 5142 5163
gen 5164
mp 12 5127 5165
intro 5166
+ 0 170
= 5168 170
imp 3 5169
all 5170
+ 0 0
= 5172 0
ind 3
add0 0
law 5175
mp 5173 5174 5176
+ 0 6
= 5178 1
s 2
s 5100
= 5181 170
refl 5180
law 5183
subst 5182 2 1 993 5184
addS 0 1
law 5186
subst 5179 5180 170 5185 5187
intro 5188
gen 5189
mp 5171 5177 5190
mp 4 5167 5191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → (((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0))) → (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0))))))))))))))))) :=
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
