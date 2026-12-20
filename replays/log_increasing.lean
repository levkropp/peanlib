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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
z
s 11
= 10 12
imp 13 5
all 14
imp 15 5
v n1
= 17 11
imp 16 18
= 3 11
imp 20 18
s 12
+ 22 1
= 23 9
imp 24 5
all 25
imp 26 5
+ 12 1
= 28 0
imp 29 5
all 30
imp 31 5
* 12 17
s 33
= 23 34
imp 35 5
all 36
imp 37 5
v n2
* 1 34
+ 40 12
= 39 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 38 46
imp 47 5
s 39
+ 49 1
v n7
= 50 51
imp 52 5
all 53
imp 54 5
s 17
+ 56 1
* 49 3
s 58
= 57 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 17
= 0 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n10
* 17 73
s 74
+ 75 1
s 49
* 77 3
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 0 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 72 92
imp 55 93
all 94
all 95
s 3
+ 97 1
s 9
* 99 17
s 100
= 98 101
imp 102 5
all 103
imp 104 5
* 1 101
+ 106 3
= 39 107
imp 108 5
all 109
imp 110 5
imp 111 5
imp 105 112
imp 113 5
imp 114 5
imp 96 115
imp 116 5
imp 117 5
imp 48 118
imp 119 5
imp 120 5
all 121
imp 122 5
imp 123 5
all 124
imp 125 5
+ 17 1
= 127 9
imp 128 5
all 129
imp 130 5
+ 99 1
v n6
* 17 133
= 132 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 131 139
imp 140 5
imp 141 5
imp 126 142
imp 143 5
imp 144 5
all 145
imp 146 5
imp 32 147
imp 27 148
imp 149 5
imp 21 150
imp 151 5
imp 152 5
imp 19 153
imp 154 5
= 1 11
imp 16 156
= 39 11
imp 158 156
= 28 3
imp 160 5
all 161
imp 162 5
= 50 133
imp 164 5
all 165
imp 166 5
imp 167 93
all 168
all 169
s 0
* 171 17
s 172
= 98 173
imp 174 5
all 175
imp 176 5
* 1 173
+ 178 3
= 39 179
imp 180 5
all 181
imp 182 5
imp 183 5
imp 177 184
imp 185 5
imp 186 5
imp 170 187
imp 188 5
imp 189 5
imp 48 190
imp 191 5
imp 192 5
all 193
imp 194 5
imp 195 5
all 196
imp 197 5
= 127 0
imp 199 5
all 200
imp 201 5
+ 171 1
= 203 134
imp 204 5
all 205
imp 206 5
imp 207 5
imp 202 208
imp 209 5
imp 210 5
imp 198 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 163 216
imp 27 217
imp 218 5
imp 159 219
imp 220 5
imp 221 5
imp 157 222
imp 223 5
+ 39 1
= 225 17
imp 226 5
all 227
imp 228 5
imp 224 229
imp 155 230
imp 8 231
all 232
all 233
all 234
all 235
all 236"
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
imp 1151 421
imp 432 1383
imp 1355 1384
imp 417 1385
imp 1276 1386
all 1387
all 1388
all 1389
all 1390
all 1391
= 8 0
imp 1393 89
all 1394
imp 1395 89
imp 1396 191
all 1397
imp 960 191
imp 905 1399
all 1400
all 1401
all 1402
all 1386
all 1404
all 1405
all 1406
all 1407
= 25 51
imp 1409 89
all 1410
imp 1411 89
imp 1412 191
= 0 0
imp 1414 191
= 217 17
imp 1416 89
all 1417
imp 1418 89
= 289 0
imp 1420 89
all 1421
imp 1422 89
* 5 112
= 289 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1396 1429
imp 1430 89
imp 1431 89
imp 845 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1423 1437
imp 1419 1438
imp 1439 89
imp 1415 1440
imp 1441 89
imp 1442 89
imp 1413 1443
imp 1444 89
imp 1445 191
all 1446
all 1447
imp 1284 89
hyp
imp 1281 89
imp 1049 1302
all 1452
all 1453
imp 1454 1068
imp 1455 89
imp 1456 89
imp 232 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
v n11
* 5 1468
s 1469
+ 1470 1
= 1471 258
imp 1472 89
all 1473
imp 1474 89
+ 263 1469
= 127 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 251 1483
imp 740 1484
all 1485
all 1486
imp 1487 834
imp 1488 89
imp 1489 89
imp 232 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
spec 892 127 1450
spec 1501 5 1502
+ 569 1
= 1504 51
imp 1505 89
all 1506
imp 1507 89
imp 1508 907
imp 1284 907
= 217 569
imp 1511 89
all 1512
imp 1513 89
imp 1049 1484
all 1515
all 1516
imp 1517 1068
imp 1518 89
imp 1519 89
imp 232 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 1334 815
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1333 1533
imp 1534 89
imp 1535 89
imp 1528 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 417 1541
imp 1514 1542
imp 1543 89
imp 1510 1544
imp 1545 89
imp 1546 89
imp 1509 1547
imp 1548 89
= 217 576
imp 1550 89
all 1551
imp 1552 89
+ 576 1
= 1554 51
imp 1555 89
all 1556
imp 1557 89
imp 1558 1282
= 127 0
imp 1560 1282
v n12
* 5 1562
s 1563
+ 1564 1
= 1565 258
imp 1566 89
all 1567
imp 1568 89
+ 263 1563
= 127 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1569 1575
imp 1576 89
imp 251 1577
imp 1202 1578
all 1579
all 1580
imp 1581 1318
imp 1582 89
imp 1583 89
imp 232 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
= 8 569
imp 1593 89
all 1594
imp 1595 89
+ 846 1
= 1597 909
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1592 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1263 1610
imp 1553 1611
imp 1612 89
imp 1561 1613
imp 1614 89
imp 1615 89
imp 1559 1616
imp 1617 89
imp 1202 1484
all 1619
all 1620
imp 1621 1318
imp 1622 89
imp 1623 89
imp 232 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1333 132
imp 1632 1633
imp 1618 1634
imp 1553 1635
= 217 747
imp 1637 89
all 1638
imp 1639 89
+ 747 1
= 1641 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 1284
= 252 0
imp 1647 1284
= 289 569
imp 1649 89
all 1650
imp 1651 89
= 169 780
imp 1653 89
all 1654
imp 1655 89
v n13
* 5 1657
s 1658
+ 1659 1
= 1660 258
imp 1661 89
all 1662
imp 1663 89
+ 263 1658
= 127 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 251 1672
imp 1656 1673
all 1674
all 1675
s 576
* 1677 5
s 1678
= 722 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 112
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1676 1693
imp 1694 89
imp 1695 89
imp 232 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
= 8 576
imp 1705 89
all 1706
imp 1707 89
+ 1677 1
= 1709 1122
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 1716 89
imp 1704 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1652 1722
imp 1640 1723
imp 1724 89
imp 1648 1725
imp 1726 89
imp 1727 89
imp 1646 1728
imp 1729 89
imp 740 1578
all 1731
all 1732
imp 1733 834
imp 1734 89
imp 1735 89
imp 232 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
= 25 127
imp 1745 89
all 1746
imp 1747 89
imp 1596 1748
imp 1744 1749
imp 1730 1750
imp 1640 1751
all 1752
= 217 780
imp 1754 89
all 1755
imp 1756 89
+ 780 1
= 1758 51
imp 1759 89
all 1760
imp 1761 89
imp 1762 1282
= 569 0
imp 1764 1282
= 289 576
imp 1766 89
all 1767
imp 1768 89
v n14
* 5 1770
s 1771
+ 1772 1
= 1773 258
imp 1774 89
all 1775
imp 1776 89
+ 263 1771
= 127 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1784 89
imp 251 1785
imp 1202 1786
all 1787
all 1788
imp 1789 1318
imp 1790 89
imp 1791 89
imp 232 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 8 747
imp 1801 89
all 1802
imp 1803 89
s 747
+ 1805 1
= 1806 1287
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
imp 1800 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1769 1819
imp 1757 1820
imp 1821 89
imp 1765 1822
imp 1823 89
imp 1824 89
imp 1763 1825
imp 1826 89
imp 740 1673
all 1828
all 1829
imp 1830 834
imp 1831 89
imp 1832 89
imp 232 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1708 432
imp 1841 1842
imp 1827 1843
imp 1757 1844
all 1845
all 1846
= 217 1286
imp 1848 89
all 1849
imp 1850 89
+ 1286 1
= 1852 51
imp 1853 89
all 1854
imp 1855 89
imp 1856 1282
v n15
* 5 1858
s 1859
+ 1860 1
= 1861 258
imp 1862 89
all 1863
imp 1864 89
+ 263 1859
= 127 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 251 1873
imp 1202 1874
all 1875
all 1876
imp 1877 1318
imp 1878 89
imp 1879 89
imp 232 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 1334 1469
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1333 1893
imp 1894 89
imp 1895 89
imp 1888 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 417 1901
imp 1851 1902
imp 1903 89
imp 1285 1904
imp 1905 89
imp 1906 89
imp 1857 1907
imp 1908 89
imp 740 1786
all 1910
all 1911
imp 1912 834
imp 1913 89
imp 1914 89
imp 232 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 1374
imp 1909 1924
imp 1851 1925
all 1926
all 1927
all 1928
spec 1381 252 1450
spec 1929 112 1930
spec 1847 5 1931
spec 1753 17 1932
spec 1636 1 1933
imp 1508 89
= 1554 5
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
= 7 576
imp 1941 89
all 1942
imp 1943 89
imp 1940 1944
spec 616 252 1450
spec 1945 51 1946
mp 1935 1947 1450
mp 1514 1934 1948
mp 1549 1949 1450
mp 1465 1950 1450
= 1277 127
imp 1952 89
all 1953
imp 1954 89
= 25 569
imp 1956 89
all 1957
imp 1958 89
= 1504 5
imp 1960 89
all 1961
imp 1962 89
imp 1963 108
imp 1959 1964
spec 125 1 1450
spec 124 127 1966
spec 1965 112 1967
= 113 112
imp 1969 89
all 1970
imp 1971 89
imp 1508 1282
= 1597 815
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1596 1978
imp 1979 89
imp 1980 89
imp 1632 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1263 1986
imp 1514 1987
imp 1988 89
imp 1561 1989
imp 1990 89
imp 1991 89
imp 1973 1992
imp 1993 89
imp 1558 1284
imp 1656 1578
all 1996
all 1997
imp 1998 1693
imp 1999 89
imp 2000 89
imp 232 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 1709 909
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 1708 2014
imp 2015 89
imp 2016 89
imp 2009 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1652 2022
imp 1553 2023
imp 2024 89
imp 1648 2025
imp 2026 89
imp 2027 89
imp 1995 2028
imp 2029 89
= 128 127
imp 2031 89
all 2032
imp 2033 89
imp 1632 1596
imp 2034 2035
imp 2030 2036
imp 1652 2037
imp 1645 1560
imp 1764 1560
= 169 1286
imp 2041 89
all 2042
imp 2043 89
imp 2044 1673
all 2045
all 2046
* 1805 5
s 2048
= 722 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 112
= 17 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
imp 2062 89
imp 2047 2063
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
= 1806 1122
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 1804 2079
imp 2080 89
imp 2081 89
imp 2074 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1769 2087
imp 1640 2088
imp 2089 89
imp 2040 2090
imp 2091 89
imp 2092 89
imp 2039 2093
imp 2094 89
= 25 252
imp 2096 89
all 2097
imp 2098 89
imp 1744 1708
imp 2099 2100
imp 2095 2101
imp 1769 2102
all 2103
= 289 747
imp 2105 89
all 2106
imp 2107 89
= 576 0
imp 2109 1282
= 8 780
imp 2111 89
all 2112
imp 2113 89
s 780
+ 2115 1
= 2116 1287
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 1800 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2108 2129
imp 1757 2130
imp 2131 89
imp 2110 2132
imp 2133 89
imp 2134 89
imp 1763 2135
imp 2136 89
imp 1841 1804
imp 432 2138
imp 2137 2139
imp 2108 2140
all 2141
all 2142
imp 1923 421
imp 432 2144
imp 1909 2145
imp 417 2146
all 2147
all 2148
all 2149
spec 1407 252 1450
spec 2150 127 2151
spec 2143 17 2152
spec 2104 17 2153
spec 2038 1 2154
= 0 127
imp 2156 89
= 2 252
imp 2158 89
all 2159
imp 2160 89
= 0 1
imp 2162 89
imp 2163 302
imp 97 2164
spec 210 0 1450
spec 2165 127 2166
spec 97 127 1450
mp 2161 2167 2168
refl 0
law 2170
subst 191 0 127 1450 2171
mp 1560 1450 2172
intro 2173
mp 2157 2169 2174
mp 1263 2155 2175
mp 1994 2176 1450
spec 92 17 1450
mp 1972 2177 2178
mp 1465 2179 1450
mp 1333 1968 2180
mp 1955 2181 1450
mp 421 1951 2182
mp 117 1450 2183
intro 2184
gen 2185
mp 1467 1503 2186
intro 2187
dne 2188
mp 108 1450 2189
intro 2190
= 1 17
imp 1281 907
imp 1465 1342
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 417 2198
imp 1276 2199
imp 2200 89
imp 1510 2201
imp 2202 89
imp 2203 89
imp 2193 2204
imp 2205 89
imp 1508 191
imp 1560 191
imp 1498 1981
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 1263 2213
imp 1514 2214
imp 2215 89
imp 2208 2216
imp 2217 89
imp 2218 89
imp 2207 2219
imp 2220 89
imp 2221 191
imp 1508 2222
imp 1558 191
= 722 909
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 337 2229
imp 2230 89
imp 2231 89
imp 1744 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 298 2237
imp 1553 2238
imp 2239 89
imp 908 2240
imp 2241 89
imp 2242 89
imp 2224 2243
imp 2244 89
imp 2245 191
imp 1558 2246
all 2247
spec 1402 127 1450
spec 2248 112 2249
spec 2223 5 2250
mp 1281 2251 1450
mp 2206 2252 1450
refl 5
law 2254
subst 2192 5 0 2253 2255
spec 97 1 1450
subst 204 0 5 2256 2257
mp 108 1450 2258
intro 2259
mp 1451 2191 2260
intro 2261
dne 2262
mp 108 1450 2263
intro 2264
imp 1414 907
= 289 975
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 1396 2271
imp 2272 89
imp 2273 89
imp 1465 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 1423 2279
imp 1276 2280
imp 2281 89
imp 2266 2282
imp 2283 89
imp 2284 89
imp 2193 2285
imp 2286 89
= 289 815
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 1396 2292
imp 2293 89
imp 2294 89
imp 1498 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 1423 2300
imp 1514 2301
imp 2302 89
imp 1415 2303
imp 2304 89
imp 2305 89
imp 2207 2306
imp 2307 89
imp 2308 191
spec 1447 127 1450
spec 2309 5 2310
imp 191 1282
= 169 815
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 204 2317
imp 2318 89
imp 2319 89
imp 1632 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 302 2325
imp 1514 2326
imp 2327 89
imp 2312 2328
imp 2329 89
imp 2330 89
imp 1973 2331
imp 2332 89
subst 2333 112 0 1450 1450
mp 2287 2311 2334
subst 2192 5 0 2335 2255
subst 204 0 5 2336 2257
mp 108 1450 2337
intro 2338
mp 1449 2265 2339
intro 2340
dne 2341
intro 2342
intro 2343
intro 2344
gen 2345
gen 2346
gen 2347
gen 2348
gen 2349
intro 2350
mp 1442 1450 1450
intro 2352
intro 2353
mp 1444 1450 2354
intro 2355
dne 2356
mp 1415 1450 1450
intro 2358
intro 2359
mp 1441 2357 2360
intro 2361
dne 2362
mp 1414 2363 2171
intro 2364
gen 2365
gen 2366
mp 1448 2351 2367
intro 2368
imp 1508 1284
imp 1560 1284
imp 1656 1484
all 2372
all 2373
imp 2374 1693
imp 2375 89
imp 2376 89
imp 232 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 1981
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 1263 2390
imp 1514 2391
imp 2392 89
imp 2371 2393
imp 2394 89
imp 2395 89
imp 2370 2396
imp 2397 89
= 113 127
imp 2399 89
all 2400
imp 2401 89
imp 1465 1333
imp 2402 2403
imp 2398 2404
imp 1263 2405
imp 1514 2406
imp 1558 1560
imp 1647 1560
imp 2044 1578
all 2410
all 2411
imp 2412 2063
imp 2413 89
imp 2414 89
imp 232 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 2017
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 1652 2428
imp 1553 2429
imp 2430 89
imp 2409 2431
imp 2432 89
imp 2433 89
imp 2408 2434
imp 2435 89
imp 1498 1596
imp 2099 2437
imp 2436 2438
imp 1652 2439
imp 1553 2440
all 2441
imp 1645 1282
imp 1202 1673
all 2444
all 2445
imp 2446 1318
imp 2447 89
imp 2448 89
imp 232 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 2082
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 1769 2462
imp 1640 2463
imp 2464 89
imp 1765 2465
imp 2466 89
imp 2467 89
imp 2443 2468
imp 2469 89
imp 432 2100
imp 2470 2471
imp 1769 2472
imp 1640 2473
all 2474
all 2475
= 1334 1287
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 1333 2481
imp 2482 89
imp 2483 89
imp 1800 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 417 2489
imp 1757 2490
imp 2491 89
imp 1285 2492
imp 2493 89
imp 2494 89
imp 1763 2495
imp 2496 89
imp 1841 421
imp 432 2498
imp 2497 2499
imp 417 2500
imp 1757 2501
all 2502
all 2503
all 2504
spec 1391 127 1450
spec 2505 112 2506
spec 2476 17 2507
spec 2442 5 2508
spec 2407 1 2509
imp 1963 89
= 7 569
imp 2512 89
all 2513
imp 2514 89
imp 2511 2515
spec 616 127 1450
spec 2516 51 2517
mp 1451 2518 1450
mp 1276 2510 2519
mp 417 2520 1450
mp 1355 2521 1450
mp 432 2522 1450
mp 1151 2523 1450
mp 421 1450 2524
intro 2525
= 1 5
imp 236 1137
all 2528
all 2529
imp 2530 1006
imp 2531 89
imp 2532 89
imp 232 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 236 1302
all 2542
all 2543
imp 2544 1006
imp 2545 89
imp 2546 89
imp 232 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 1018
spec 1020 127 1450
spec 2556 1 2557
imp 568 1302
all 2559
all 2560
* 356 5
s 2562
= 619 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 127
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
imp 2561 2577
imp 2578 89
imp 2579 89
imp 232 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 25 0
imp 2589 89
all 2590
imp 2591 89
spec 1397 5 1450
spec 2223 17 2250
mp 1281 2594 1450
mp 1355 2595 1450
subst 121 17 0 2596 1450
mp 2592 2593 2597
subst 2588 5 0 2598 1450
mp 2541 2558 2599
refl 1
law 2601
subst 2527 1 51 2600 2602
subst 1333 51 1 2603 1450
mp 421 1450 2604
intro 2605
mp 1451 2526 2606
intro 2607
dne 2608
intro 2609
intro 2610
intro 2611
intro 2612
gen 2613
gen 2614
gen 2615
gen 2616
gen 2617
mp 1408 2369 2618
intro 2619
mp 906 1450 1450
intro 2621
intro 2622
mp 959 1450 2623
intro 2624
dne 2625
mp 905 2626 1450
intro 2627
intro 2628
gen 2629
gen 2630
gen 2631
mp 1403 2620 2632
intro 2633
spec 214 1 1450
spec 213 0 2635
mp 1396 2636 1450
mp 97 2637 2257
intro 2638
gen 2639
mp 1398 2634 2640
intro 2641
imp 2221 2213
imp 1263 2643
imp 1514 2644
imp 2245 2237
imp 298 2646
imp 1553 2647
all 2648
spec 965 127 1450
spec 2649 112 2650
spec 2645 17 2651
mp 1276 2652 1450
mp 417 2653 1450
mp 1355 2654 1450
= 128 17
imp 2656 89
all 2657
imp 2658 89
imp 108 692
imp 2659 2660
all 2661
spec 125 5 1450
spec 2662 1 2663
spec 123 127 2664
imp 1454 1104
imp 2666 89
imp 2667 89
imp 232 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
= 128 252
imp 2677 89
all 2678
imp 2679 89
= 1334 1207
imp 2681 89
all 2682
imp 2683 89
+ 1212 252
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 1621 2693
imp 2694 89
imp 2695 89
imp 232 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2385 121
imp 2704 2705
imp 2680 2706
imp 1769 2707
= 1277 569
imp 2709 89
all 2710
imp 2711 89
= 619 1679
imp 2713 89
all 2714
imp 2715 89
+ 1684 127
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 2724 89
imp 1998 2725
imp 2726 89
imp 2727 89
imp 232 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2423 108
imp 2736 2737
imp 2712 2738
imp 2108 2739
all 2740
= 289 780
imp 2742 89
all 2743
imp 2744 89
= 1504 112
imp 2746 89
all 2747
imp 2748 89
= 619 2049
imp 2750 89
all 2751
imp 2752 89
+ 2054 127
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 89
imp 2047 2762
imp 2763 89
imp 2764 89
imp 232 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 1049 1673
all 2774
all 2775
imp 2776 1068
imp 2777 89
imp 2778 89
imp 232 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 108
imp 2773 2788
imp 2749 2789
imp 2745 2790
all 2791
all 2792
= 289 1286
imp 2794 89
all 2795
imp 2796 89
imp 1789 1221
imp 2798 89
imp 2799 89
imp 232 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 1049 1786
all 2809
all 2810
imp 2811 1068
imp 2812 89
imp 2813 89
imp 232 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 108
imp 2808 2823
imp 132 2824
imp 2797 2825
all 2826
all 2827
all 2828
spec 1271 252 1450
spec 2829 17 2830
spec 2793 112 2831
spec 2741 5 2832
spec 2708 1 2833
= 289 216
imp 2835 89
all 2836
imp 2837 89
= 217 5
imp 2839 89
all 2840
imp 2841 89
imp 2842 302
imp 2838 2843
imp 108 302
imp 298 2845
all 2846
spec 125 51 1450
spec 2847 216 2848
spec 2844 252 2849
spec 102 51 1450
mp 2838 2850 2851
mp 1514 2852 1450
mp 1652 2834 2853
mp 2402 2854 1450
mp 2676 2855 1450
mp 1329 2856 1450
mp 108 2665 2857
mp 1333 2858 1450
intro 2859
mp 1338 1450 1450
intro 2861
intro 2862
mp 1340 1450 2863
intro 2864
dne 2865
mp 1338 2860 2866
intro 2867
mp 1333 1450 1450
intro 2869
intro 2870
mp 1340 1450 2871
intro 2872
dne 2873
mp 1333 2868 2874
intro 2875
mp 1341 1450 1450
intro 2877
intro 2878
mp 1343 1450 2879
intro 2880
dne 2881
mp 1341 2876 2882
intro 2883
mp 1329 1450 1450
intro 2885
intro 2886
mp 1343 1450 2887
intro 2888
dne 2889
mp 1329 2884 2890
intro 2891
mp 1344 2892 1450
mp 2099 1450 2893
intro 2894
gen 2895
mp 1346 2655 2896
intro 2897
dne 2898
intro 2899
intro 2900
intro 2901
intro 2902
intro 2903
gen 2904
gen 2905
gen 2906
gen 2907
gen 2908
mp 1392 2642 2909
intro 2910
imp 1359 89
imp 1363 89
imp 2913 421
spec 896 17 1450
spec 2914 5 2915
= 619 127
imp 2917 89
all 2918
imp 2919 89
spec 181 112 1450
= 1334 17
imp 2922 89
all 2923
imp 2924 89
= 1334 5
imp 2926 89
all 2927
imp 2928 89
imp 108 2929
imp 2925 2930
= 1597 17
imp 2932 89
all 2933
imp 2934 89
= 1597 5
imp 2936 89
all 2937
imp 2938 89
imp 108 2939
imp 2935 2940
all 2941
spec 125 356 1450
spec 2942 1 2943
spec 2931 112 2944
= 619 112
imp 2946 89
all 2947
imp 2948 89
imp 1465 2929
imp 2949 2950
imp 2398 2951
imp 1263 2952
imp 1514 2953
imp 1498 2939
imp 2925 2955
imp 2436 2956
imp 1652 2957
imp 1553 2958
all 2959
= 1709 5
imp 2961 89
all 2962
imp 2963 89
imp 1744 2964
imp 1359 2965
imp 2470 2966
imp 1769 2967
imp 1640 2968
all 2969
all 2970
imp 1841 1363
imp 1359 2972
imp 2497 2973
imp 417 2974
imp 1757 2975
all 2976
all 2977
all 2978
spec 1372 127 1450
spec 2979 112 2980
spec 2971 17 2981
spec 2960 5 2982
spec 2954 1 2983
mp 1276 2984 1450
spec 2847 1 2848
spec 2846 112 2986
imp 1465 302
imp 1498 302
all 2989
spec 1258 127 1450
spec 2844 127 2849
mp 2838 2992 2851
mp 1276 2993 1450
mp 1263 2991 2994
spec 2990 5 2995
spec 2988 1 2996
mp 1151 2997 1450
mp 302 2987 2998
mp 421 2999 1450
mp 417 2985 3000
mp 1355 3001 1450
mp 1359 3002 1450
mp 1151 3003 1450
mp 1363 2945 3004
mp 421 3005 1450
mp 2920 2921 3006
intro 3007
mp 2912 2916 3008
intro 3009
intro 3010
intro 3011
intro 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 1382 2911 3018
intro 3019
+ 975 1
= 3021 17
imp 3022 89
all 3023
imp 3024 89
* 17 576
= 1597 3026
imp 3027 89
all 3028
imp 3029 89
+ 3026 1
= 3031 5
imp 3032 89
all 3033
imp 3034 89
imp 3035 2939
imp 3030 3036
= 1709 17
imp 3038 89
all 3039
imp 3040 89
imp 108 2964
imp 3041 3042
all 3043
* 1 252
spec 125 618 1450
spec 3044 3045 3046
spec 3037 5 3047
mp 1338 3048 1450
= 169 1805
imp 3050 89
all 3051
imp 3052 89
imp 3053 1302
all 3054
all 3055
* 112 747
s 3057
+ 3058 1
s 846
* 3060 5
s 3061
= 3059 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 3057
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3075 89
imp 3056 3076
imp 3077 89
imp 3078 89
imp 232 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 1334 127
imp 3088 89
all 3089
imp 3090 89
= 169 2115
imp 3092 89
all 3093
imp 3094 89
imp 3095 1484
all 3096
all 3097
* 127 780
s 3099
+ 3100 1
s 1677
* 3102 5
s 3103
= 3101 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 3099
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3098 3118
imp 3119 89
imp 3120 89
imp 232 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 1632 3035
imp 3129 3130
imp 3091 3131
imp 1769 3132
= 1597 252
imp 3134 89
all 3135
imp 3136 89
s 1286
= 169 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 1578
all 3143
all 3144
s 1805
* 3146 5
s 3147
= 619 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 127
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3145 3162
imp 3163 89
imp 3164 89
imp 232 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 2009 108
imp 3173 3174
imp 3137 3175
imp 2108 3176
all 3177
= 1709 112
imp 3179 89
all 3180
imp 3181 89
s 1468
= 169 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 1673
all 3188
all 3189
s 2115
* 3191 5
s 3192
= 619 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3190 3207
imp 3208 89
imp 3209 89
imp 232 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 2788
imp 3182 3219
imp 2745 3220
all 3221
all 3222
spec 2829 356 2830
spec 3223 17 3224
spec 3178 3045 3225
spec 3133 5 3226
mp 1652 3227 2853
mp 2949 3228 1450
* 112 780
s 3230
+ 3231 1
= 3232 3104
imp 3233 89
all 3234
imp 3235 89
+ 3109 3230
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3236 3242
imp 3243 89
imp 3244 89
imp 3098 3245
imp 3246 89
imp 3247 89
imp 232 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 2385 3256
imp 850 1578
all 3258
all 3259
* 112 1286
s 3261
+ 3262 1
= 3263 859
imp 3264 89
all 3265
imp 3266 89
+ 864 3261
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
imp 3275 89
imp 3260 3276
imp 3277 89
imp 3278 89
imp 232 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1744 3287
all 3288
spec 887 252 1450
spec 3289 112 3290
spec 3257 1 3291
mp 1329 3292 1450
mp 3087 3229 3293
mp 2676 3294 1450
mp 3025 3049 3295
intro 3296
mp 1338 3297 2866
intro 3298
mp 1333 3299 2874
intro 3300
mp 1341 3301 2882
intro 3302
mp 1329 3303 2890
intro 3304
mp 1344 3305 1450
mp 2925 1450 3306
intro 3307
gen 3308
mp 1346 2655 3309
intro 3310
dne 3311
intro 3312
intro 3313
intro 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
gen 3321
mp 1373 3020 3322
intro 3323
= 311 5
imp 3325 89
all 3326
imp 3327 89
imp 192 121
imp 3328 3329
spec 973 5 1450
spec 3330 1 3331
imp 1656 1302
all 3333
all 3334
= 1334 1679
imp 3336 89
all 3337
imp 3338 89
+ 1684 252
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 3347 89
imp 3335 3348
imp 3349 89
imp 3350 89
imp 232 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 1329 3328
imp 3359 3360
imp 1955 3361
= 1504 252
imp 3363 89
all 3364
imp 3365 89
imp 2044 1484
all 3367
all 3368
imp 3369 2762
imp 3370 89
imp 3371 89
imp 232 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 2385 970
imp 3380 3381
imp 3366 3382
all 3383
= 1554 112
imp 3385 89
all 3386
imp 3387 89
= 169 1468
imp 3389 89
all 3390
imp 3391 89
imp 3392 1578
all 3393
all 3394
* 2115 5
s 3396
= 619 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 127
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 89
imp 3395 3411
imp 3412 89
imp 3413 89
imp 232 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 1049 1578
all 3423
all 3424
imp 3425 1068
imp 3426 89
imp 3427 89
imp 232 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 970
imp 3422 3437
imp 3388 3438
all 3439
all 3440
imp 2446 1221
imp 3442 89
imp 3443 89
imp 232 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 2787 970
imp 3452 3453
imp 132 3454
all 3455
all 3456
all 3457
spec 1253 127 1450
spec 3458 112 3459
spec 3441 17 3460
spec 3384 5 3461
spec 3362 1 3462
mp 132 3463 1450
mp 1232 3464 1450
mp 1246 3465 1450
mp 970 3332 3466
imp 302 2163
spec 189 0 1450
spec 3468 1 3469
imp 1329 302
mp 1263 2991 1450
spec 2990 17 3472
spec 3471 1 3473
mp 1246 3474 1450
mp 302 3470 3475
subst 2527 1 0 1450 2602
mp 2162 3476 3477
intro 3478
mp 192 3467 3479
intro 3480
intro 3481
intro 3482
intro 3483
gen 3484
gen 3485
gen 3486
gen 3487
gen 3488
mp 1272 3324 3489
intro 3490
imp 1045 302
all 3492
imp 1256 3493
all 3494
imp 1017 302
all 3496
ind 1256
imp 236 830
all 3499
all 3500
imp 3501 1006
imp 3502 89
imp 3503 89
imp 232 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 1018
spec 1020 5 1450
spec 3513 1 3514
mp 1017 3515 1450
subst 2527 1 51 3516 2602
spec 92 51 1450
subst 302 51 1 3517 3518
intro 3519
gen 3520
mp 3497 3498 3521
= 169 1677
imp 3523 89
all 3524
imp 3525 89
imp 3526 924
all 3527
all 3528
s 620
* 3530 5
s 3531
= 722 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 112
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3529 3546
imp 3547 89
imp 3548 89
imp 232 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 1205 1318
imp 3558 89
imp 3559 89
imp 232 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
* 1 127
= 5 3569
imp 3570 89
imp 3568 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3557 3576
imp 850 1137
all 3578
all 3579
imp 3580 1034
imp 3581 89
imp 3582 89
imp 232 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
= 5 3045
imp 3592 89
imp 1465 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3591 3598
all 3599
spec 1090 17 1450
spec 3600 5 3601
spec 3577 1 3602
mp 1045 3603 1450
mp 1081 1450 1450
intro 3605
intro 3606
mp 1083 1450 3607
intro 3608
dne 3609
subst 2192 5 1080 3610 2255
spec 309 1 1450
spec 308 112 3612
imp 3568 302
spec 3614 1 1450
mp 1079 1450 1450
intro 3616
intro 3617
mp 1083 1450 3618
intro 3619
dne 3620
mp 1079 3615 3621
mp 302 3613 3622
mp 417 3623 1450
subst 302 1080 5 3611 3624
mp 298 1450 3625
intro 3626
gen 3627
mp 1086 3604 3628
intro 3629
dne 3630
intro 3631
gen 3632
intro 3633
gen 3634
mp 3495 3522 3635
intro 3636
gen 3637
mp 1259 3491 3638
intro 3639
imp 1744 89
all 3641
imp 3642 89
spec 892 252 1450
spec 3643 1 3644
* 127 1
= 3646 112
imp 3647 89
all 3648
imp 3649 89
* 252 1
= 3651 5
imp 3652 89
all 3653
imp 3654 89
imp 2374 3348
imp 3656 89
imp 3657 89
imp 232 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
* 569 112
s 3667
+ 3668 1
= 3669 1679
imp 3670 89
all 3671
imp 3672 89
+ 1684 3667
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 2374 3682
imp 3683 89
imp 3684 89
imp 232 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
* 576 127
s 3694
+ 3695 1
= 3696 2049
imp 3697 89
all 3698
imp 3699 89
+ 2054 3694
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 89
imp 2412 3709
imp 3710 89
imp 3711 89
imp 232 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
* 127 5
= 3721 1
imp 2423 3722
imp 3720 3723
imp 3392 1673
all 3725
all 3726
imp 3727 3411
imp 3728 89
imp 3729 89
imp 232 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
= 722 3397
imp 3739 89
all 3740
imp 3741 89
+ 3402 112
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 3727 3751
imp 3752 89
imp 3753 89
imp 232 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 104
imp 3738 3763
all 3764
imp 2811 1104
imp 3766 89
imp 3767 89
imp 232 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 2822 104
imp 3776 3777
all 3778
all 3779
spec 1120 569 1450
spec 3780 127 3781
spec 3765 311 3782
spec 3724 17 3783
imp 568 1578
all 3785
all 3786
= 3696 2563
imp 3788 89
all 3789
imp 3790 89
+ 2568 3694
= 17 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 3799 89
imp 3787 3800
imp 3801 89
imp 3802 89
imp 232 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 1468 576
= 169 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 1578
all 3817
all 3818
* 576 112
s 3820
+ 3821 1
+ 780 252
s 3823
* 3824 5
s 3825
= 3822 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 3820
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3819 3840
imp 3841 89
imp 3842 89
imp 232 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3436 3851
+ 1562 569
= 169 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 1673
all 3858
all 3859
* 747 112
s 3861
+ 3862 1
+ 1286 127
s 3864
* 3865 5
s 3866
= 3863 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 3861
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3860 3881
imp 3882 89
imp 3883 89
imp 232 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 1841 3892
all 3893
= 1597 2049
imp 3895 89
all 3896
imp 3897 89
+ 2054 569
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3906 89
imp 3369 3907
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3395 3751
imp 3919 89
imp 3920 89
imp 232 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
+ 1657 569
= 169 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 1786
all 3935
all 3936
+ 1468 127
s 3938
* 3939 5
s 3940
= 1162 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 1160
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3954 89
imp 3937 3955
imp 3956 89
imp 3957 89
imp 232 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 1923 3966
all 3967
all 3968
imp 3929 3969
imp 740 1874
all 3971
all 3972
imp 3973 834
imp 3974 89
imp 3975 89
imp 232 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 1156 1874
all 3985
all 3986
imp 3987 1180
imp 3988 89
imp 3989 89
imp 232 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3984 3998
all 3999
all 4000
imp 1841 4001
all 4002
spec 1197 569 1450
spec 4003 252 4004
spec 3970 112 4005
mp 3918 4006 1450
spec 3894 5 4007
spec 3852 1 4008
mp 1498 4009 1450
subst 3811 532 127 1450 4010
mp 3693 3784 4011
mp 3666 4012 1450
= 311 311
= 3646 3721
imp 4015 89
spec 4016 1 1450
refl 311
law 4018
mp 4014 4017 4019
intro 4020
subst 3655 311 17 4013 4021
mp 3650 1450 4022
intro 4023
gen 4024
mp 1500 3645 4025
intro 4026
dne 4027
mp 315 1450 4028
intro 4029
gen 4030
mp 131 1450 4031
intro 4032
dne 4033
intro 4034
intro 4035
intro 4036
gen 4037
gen 4038
gen 4039
gen 4040
gen 4041
mp 1254 3640 4042
intro 4043
+ 747 846
= 169 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 1137
all 4050
all 4051
+ 569 618
s 4053
* 4054 5
s 4055
= 1162 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 1160
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 89
imp 4052 4070
imp 4071 89
imp 4072 89
imp 232 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 3591 4081
all 4082
imp 1193 4083
all 4084
imp 236 924
all 4086
all 4087
imp 4088 1006
imp 4089 89
imp 4090 89
imp 232 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
+ 576 0
= 169 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 924
all 4105
all 4106
* 127 112
s 4108
+ 4109 1
+ 252 0
s 4111
* 4112 5
s 4113
= 4110 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 4108
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4107 4128
imp 4129 89
imp 4130 89
imp 232 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4099 4139
all 4140
ind 1193
+ 747 0
= 169 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 1137
all 4148
all 4149
+ 569 0
s 4151
* 4152 5
s 4153
= 722 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 112
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4150 4168
imp 4169 89
imp 4170 89
imp 232 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
= 1 69
= 70 17
imp 2541 1018
spec 1020 112 1450
spec 4182 1 4183
mp 4099 4184 1450
subst 2527 1 51 4185 2602
spec 53 5 1450
subst 4181 51 1 4186 4187
refl 59
law 4189
subst 4180 59 5 4188 4190
imp 568 1137
all 4192
all 4193
= 1334 2563
imp 4195 89
all 4196
imp 4197 89
+ 2568 252
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
imp 4194 4207
imp 4208 89
imp 4209 89
imp 232 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
+ 17 0
+ 112 0
= 1 4220
add0 17
law 4222
refl 4219
law 4224
subst 4221 4219 17 4223 4225
subst 4218 17 4219 4226 1450
subst 4179 5 59 4191 4227
intro 4228
gen 4229
mp 4141 4142 4230
imp 3526 1302
all 4232
all 4233
imp 4234 3546
imp 4235 89
imp 4236 89
imp 232 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
* 1 569
= 5 4246
imp 4247 89
imp 1632 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4245 4253
imp 850 1484
all 4255
all 4256
imp 4257 1034
imp 4258 89
imp 4259 89
imp 232 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
* 1 576
= 5 4269
imp 4270 89
imp 3436 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4268 4276
all 4277
spec 1090 127 1450
spec 4278 5 4279
spec 4254 1 4280
mp 3591 4281 1450
+ 780 1677
= 169 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 1302
all 4288
all 4289
* 569 127
s 4291
+ 4292 1
+ 576 620
s 4294
* 4295 5
s 4296
= 4293 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 4291
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 4290 4311
imp 4312 89
imp 4313 89
imp 232 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
+ 1286 1805
= 169 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 1484
all 4328
all 4329
s 4045
* 4331 5
s 4332
= 722 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 112
= 17 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
imp 4346 89
imp 4330 4347
imp 4348 89
imp 4349 89
imp 232 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
* 311 252
* 3721 569
= 4360 1
* 112 3045
* 127 975
= 4363 3646
subst 2192 5 3045 1450 2255
refl 4362
law 4366
subst 4364 3045 5 4365 4367
* 1 854
= 1 4363
= 4363 1
* 1080 252
* 939 1
* 5 3646
= 4373 4374
spec 86 1 1450
spec 85 112 4376
spec 4375 252 4377
= 4360 4246
= 3646 3569
spec 66 112 1450
spec 4380 1 4381
refl 4359
law 4383
subst 4379 311 1080 4382 4384
= 1 4360
* 3721 1
* 127 59
= 4387 4388
* 252 5
* 4390 1
* 252 59
= 4391 4392
all 4393
spec 86 112 1450
spec 4394 1 4395
spec 4389 252 4396
subst 4386 4359 4362 4397 4384
subst 4371 4359 4372 4385 4398
subst 4371 4372 4369 4378 4399
subst 4370 4362 4369 4400 4367
subst 4361 4372 4369 4378 4385
subst 4361 4369 4362 4401 4402
subst 4361 4362 148 4368 4403
imp 568 1484
all 4405
all 4406
* 3694 780
s 4408
+ 4409 1
= 4410 2563
imp 4411 89
all 4412
imp 4413 89
+ 2568 4408
= 17 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 89
imp 4407 4423
imp 4424 89
imp 4425 89
imp 232 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
s 133
+ 127 168
+ 252 112
s 4437
= 4438 1
+ 17 127
+ 51 4440
+ 252 356
= 1 4442
= 4442 1
+ 51 17
+ 127 4445
+ 51 112
+ 252 4447
= 4448 1
+ 51 133
+ 51 4437
= 4451 289
+ 1 252
= 1277 4453
spec 15 127 1450
spec 4454 17 4455
refl 4450
law 4457
subst 4452 133 4440 4456 4458
+ 252 289
+ 51 1277
= 4460 4461
+ 569 8
+ 5 1504
= 4463 4464
all 4465
spec 34 127 1450
spec 4466 51 4467
spec 4462 17 4468
subst 4449 4450 4441 4459 4469
= 4442 1277
= 356 1
+ 17 51
+ 1 112
= 113 4474
spec 15 17 1450
spec 4475 51 4476
+ 112 51
= 1 4478
= 4478 1
s 4219
s 4220
= 4482 193
refl 4481
law 4484
subst 4483 4219 17 4223 4485
addS 17 0
law 4487
subst 4480 4481 168 4486 4488
refl 4473
law 4490
subst 4479 4473 168 4489 4491
subst 4472 4473 4445 4477 4492
refl 4436
law 4494
subst 4471 168 4445 4493 4495
subst 4444 4446 4441 4470 4496
subst 4443 4436 4441 4497 4495
+ 4440 51
+ 112 252
+ 4500 51
= 4501 1
+ 51 127
+ 17 4503
+ 112 289
+ 51 113
= 4505 4506
+ 127 8
+ 5 128
= 4508 4509
all 4510
spec 34 17 1450
spec 4511 51 4512
spec 4507 127 4513
+ 127 51
+ 17 4515
+ 252 51
+ 112 4517
= 4518 113
spec 4454 51 4455
refl 4516
law 4521
subst 4519 4515 4503 4520 4522
+ 4500 1
+ 112 1277
= 4524 4525
+ 127 5
+ 4527 1
= 4528 4508
all 4529
spec 23 17 1450
spec 4530 127 4531
spec 4526 51 4532
subst 4502 4516 4504 4523 4533
subst 4502 4504 4441 4514 4534
s 4440
= 1 4501
+ 4440 0
s 4538
+ 4500 0
s 4540
= 4541 193
add0 4440
law 4543
refl 4539
law 4545
subst 4542 4538 4440 4544 4546
addS 4440 0
law 4548
subst 4502 4539 4536 4547 4549
refl 4499
law 4551
subst 4537 4499 4536 4550 4552
= 4438 193
refl 4435
law 4555
subst 4554 133 4440 4456 4556
subst 4439 4536 4499 4553 4557
subst 4439 4499 4441 4535 4558
subst 4439 4441 4436 4498 4559
+ 780 576
= 169 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 1302
all 4566
all 4567
+ 576 252
s 4569
* 4570 5
s 4571
= 3669 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 3667
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4568 4586
imp 4587 89
imp 4588 89
imp 232 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
+ 1286 747
= 169 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 1484
all 4603
all 4604
s 1152
* 4606 5
s 4607
= 722 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 112
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4605 4622
imp 4623 89
imp 4624 89
imp 232 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
s 4598
= 169 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 1484
all 4639
all 4640
s 4606
* 4642 5
s 4643
= 3232 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 3230
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 89
imp 4641 4658
imp 4659 89
imp 4660 89
imp 232 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4633 4669
spec 3289 133 3290
spec 4670 311 4671
= 3822 4608
imp 4673 89
all 4674
imp 4675 89
+ 4613 3820
= 17 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4676 4682
imp 4683 89
imp 4684 89
imp 4605 4685
imp 4686 89
imp 4687 89
imp 232 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 1632 4696
spec 4697 1 1450
mp 1465 4698 1450
mp 4597 4672 4699
subst 4434 4435 4436 4560 4700
subst 4358 4359 148 4404 4701
intro 4702
mp 3592 1450 1450
intro 4704
intro 4705
mp 3594 1450 4706
intro 4707
dne 4708
mp 3592 4703 4709
intro 4710
mp 1465 1450 1450
intro 4712
intro 4713
mp 3594 1450 4714
intro 4715
dne 4716
mp 1465 4711 4717
intro 4718
mp 3595 4719 1450
mp 4322 1450 4720
intro 4721
gen 4722
mp 3597 4282 4723
intro 4724
dne 4725
intro 4726
gen 4727
intro 4728
gen 4729
mp 4085 4231 4730
intro 4731
gen 4732
gen 4733
gen 4734
mp 1198 4044 4735
intro 4736
= 619 3532
imp 4738 89
all 4739
imp 4740 89
+ 3537 127
= 17 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4749 89
imp 3529 4750
imp 4751 89
imp 4752 89
imp 232 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 3557 104
imp 4761 4762
all 4763
all 4764
imp 1119 4765
all 4766
= 619 219
imp 4768 89
all 4769
imp 4770 89
+ 224 127
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 3501 4780
imp 4781 89
imp 4782 89
imp 232 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 3512 104
imp 4791 4792
all 4793
all 4794
ind 1119
= 17 1
imp 4099 1018
spec 1020 17 1450
spec 4798 1 4799
mp 3512 4800 1450
subst 2527 1 51 4801 2602
spec 4798 5 4799
mp 4791 4803 1450
subst 4797 51 1 4802 4804
intro 4805
intro 4806
gen 4807
gen 4808
mp 4795 4796 4809
= 17 3569
imp 4811 89
imp 3568 4812
imp 4813 89
imp 4814 89
all 4815
imp 3053 1137
all 4817
all 4818
= 722 3062
imp 4820 89
all 4821
imp 4822 89
+ 3067 112
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
imp 4819 4832
imp 4833 89
imp 4834 89
imp 232 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 3335 1693
imp 4844 89
imp 4845 89
imp 232 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 3593
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4843 4859
imp 850 1302
all 4861
all 4862
imp 4863 1034
imp 4864 89
imp 4865 89
imp 232 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 1528 4248
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4874 4879
all 4880
spec 1090 112 1450
spec 4881 17 4882
spec 4860 5 4883
mp 4761 4884 1450
= 17 3045
imp 4886 89
imp 4854 4887
imp 4888 89
imp 4889 89
all 4890
= 619 3062
imp 4892 89
all 4893
imp 4894 89
+ 3067 127
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 4819 4904
imp 4905 89
imp 4906 89
imp 232 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 3095 1302
all 4916
all 4917
= 722 3104
imp 4919 89
all 4920
imp 4921 89
+ 3109 112
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 89
imp 4918 4931
imp 4932 89
imp 4933 89
imp 232 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 3369 2063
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
imp 4953 4248
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4942 4958
spec 4278 112 4279
spec 4959 5 4960
mp 4915 4961 1450
= 112 17
= 127 1
* 17 569
= 4965 1
= 1 112
mp 4886 1450 1450
intro 4968
intro 4969
mp 4888 1450 4970
intro 4971
dne 4972
refl 17
law 4974
subst 4967 17 3045 4973 4975
= 4965 4246
imp 3335 2725
imp 4978 89
imp 4979 89
imp 232 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
= 1334 2049
imp 4989 89
all 4990
imp 4991 89
+ 2054 252
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 89
imp 3369 5001
imp 5002 89
imp 5003 89
imp 232 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 4953 4797
imp 5012 5013
imp 3929 104
imp 3422 5015
all 5016
spec 5017 5 1450
spec 5014 1 5018
= 112 253
imp 5020 89
imp 4988 5021
mp 4988 1450 1450
intro 5023
intro 5024
mp 5022 1450 5025
intro 5026
dne 5027
mp 4988 5019 5028
mp 4854 1450 1450
intro 5030
intro 5031
mp 4888 1450 5032
intro 5033
dne 5034
mp 4854 5029 5035
refl 253
law 5037
subst 4977 5 1 5036 5038
subst 4966 3045 17 4976 5039
mp 5020 1450 1450
intro 5041
intro 5042
mp 5022 1450 5043
intro 5044
dne 5045
subst 4964 253 17 5040 5046
mp 4963 1450 5047
intro 5048
gen 5049
mp 4891 4962 5050
intro 5051
dne 5052
mp 37 1450 5053
intro 5054
gen 5055
mp 4816 4885 5056
intro 5057
dne 5058
intro 5059
intro 5060
gen 5061
gen 5062
intro 5063
gen 5064
mp 4767 4810 5065
gen 5066
mp 1121 4737 5067
intro 5068
imp 4816 89
= 112 3045
imp 5071 89
imp 4854 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
* 620 17
s 5078
= 7 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 5
= 112 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
imp 5092 89
all 5093
= 252 244
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 242 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
all 5104
spec 393 5 1450
spec 5105 1 5106
spec 391 112 5107
= 127 4246
imp 5109 89
imp 4953 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
spec 5113 1 1450
= 127 225
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 223 5121
imp 5122 89
= 569 244
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 242 5128
imp 5129 89
= 569 1129
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 1128 5135
imp 5136 89
imp 5130 5137
imp 1202 5138
all 5139
all 5140
= 169 1207
imp 5142 89
all 5143
imp 5144 89
+ 1212 17
= 127 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 5141 5154
imp 5155 89
imp 5156 89
imp 5123 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
spec 4852 17 1450
* 51 17
s 5164
= 217 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 51
= 112 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
* 256 127
s 5179
= 911 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 909
= 252 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 804 5193
imp 1049 5194
all 5195
all 5196
imp 5197 5093
imp 5198 89
imp 5199 89
imp 5178 5200
imp 5201 89
spec 5160 5 1450
mp 5178 1450 1450
= 722 1805
imp 5205 89
all 5206
imp 5207 89
= 7 441
imp 5209 89
all 5210
imp 5211 89
* 1 441
+ 5213 5
= 569 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
s 356
* 5222 252
s 5223
= 1124 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 1122
= 569 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
imp 5221 5237
imp 5208 5238
* 256 569
s 5240
= 1289 5241
imp 5242 89
all 5243
imp 5244 89
* 1 5241
+ 5246 1287
= 576 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
imp 585 5254
imp 3095 5255
all 5256
spec 5257 5 1450
spec 5239 1 5258
= 1554 1677
imp 5260 89
all 5261
imp 5262 89
= 722 747
imp 5264 89
all 5265
imp 5266 89
= 1641 5
imp 5268 89
all 5269
imp 5270 89
= 722 5
imp 5272 89
all 5273
imp 5274 89
imp 5271 5275
imp 5267 5276
= 619 17
imp 5278 89
all 5279
imp 5280 89
imp 108 1363
imp 5281 5282
all 5283
spec 125 6 1450
spec 5284 569 5285
spec 5277 846 5286
mp 1049 5287 1450
spec 102 569 1450
mp 5263 5288 5289
mp 3526 5259 5290
mp 804 5291 1450
intro 5292
intro 5293
gen 5294
gen 5295
mp 5197 1450 5296
mp 5092 5297 1450
intro 5298
mp 5199 5204 5299
intro 5300
mp 5202 5203 5301
intro 5302
mp 5162 5163 5303
intro 5304
mp 4854 1450 5305
* 3530 17
s 5307
= 977 5308
imp 5309 89
all 5310
imp 5311 89
* 1 5308
+ 5313 975
= 112 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5312 5319
imp 5320 89
= 619 5308
imp 5322 89
all 5323
imp 5324 89
+ 5313 127
= 112 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
* 3060 112
s 5334
= 1334 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 252
= 127 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
= 7 5335
imp 5349 89
all 5350
imp 5351 89
+ 5340 5
= 127 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 4964
imp 5348 5361
* 3102 127
s 5363
= 169 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 17
= 252 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
= 7 5364
imp 5378 89
all 5379
imp 5380 89
+ 5369 5
= 252 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 104
imp 5377 5390
all 5391
= 169 441
imp 5393 89
all 5394
imp 5395 89
+ 5213 17
= 569 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5221 104
imp 5404 5405
all 5406
all 5407
= 576 519
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 517 5413
imp 5414 89
= 576 674
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 673 5420
imp 5421 89
imp 5422 104
imp 5415 5423
all 5424
all 5425
all 5426
spec 687 17 1450
spec 5427 5 5428
spec 5408 618 5429
spec 5392 112 5430
spec 5362 3045 5431
mp 5333 5432 1450
= 1334 620
imp 5434 89
all 5435
imp 5436 89
= 1597 846
imp 5438 89
all 5439
imp 5440 89
* 846 112
s 5442
= 7 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 5
= 127 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
= 817 5335
imp 5457 89
all 5458
imp 5459 89
+ 5340 815
= 127 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5456 5468
imp 5441 5469
imp 3526 5194
all 5471
spec 5472 127 1450
spec 5470 1 5473
spec 92 618 1450
mp 5437 5474 5475
mp 5092 5476 1450
mp 5321 5433 5477
mp 5071 5306 5478
intro 5479
mp 5074 5116 5480
intro 5481
mp 5115 1450 5482
intro 5483
gen 5484
mp 5094 5108 5485
intro 5486
dne 5487
intro 5488
mp 1033 1450 1450
intro 5490
intro 5491
mp 1035 1450 5492
intro 5493
dne 5494
mp 1033 5489 5495
intro 5496
mp 853 1450 1450
intro 5498
intro 5499
mp 1035 1450 5500
intro 5501
dne 5502
mp 853 5497 5503
intro 5504
mp 1036 1450 1450
intro 5506
intro 5507
mp 1038 1450 5508
intro 5509
dne 5510
mp 1036 5505 5511
intro 5512
mp 232 1450 1450
intro 5514
intro 5515
mp 1038 1450 5516
intro 5517
dne 5518
mp 232 5513 5519
intro 5520
mp 1039 5521 1450
mp 5077 1450 5522
intro 5523
gen 5524
mp 1041 1450 5525
intro 5526
dne 5527
mp 5070 1450 5528
intro 5529
gen 5530
mp 1044 1450 5531
intro 5532
dne 5533
intro 5534
gen 5535
gen 5536
gen 5537
mp 1091 5069 5538
intro 5539
= 5 51
= 17 51
= 619 5165
imp 5543 89
all 5544
imp 5545 89
+ 5170 127
= 112 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5546 5552
imp 5553 89
= 7 5165
imp 5555 89
all 5556
imp 5557 89
+ 5170 5
= 112 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
= 112 1
imp 5566 5567
imp 5554 5568
* 51 112
s 5570
= 169 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 17
= 127 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
= 7 5571
imp 5585 89
all 5586
imp 5587 89
+ 5576 5
= 127 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 104
imp 5584 5597
all 5598
= 569 519
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 517 5604
imp 5605 89
= 569 674
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 673 5611
imp 5612 89
imp 5613 104
imp 5606 5614
all 5615
all 5616
all 5617
spec 687 5 1450
spec 5618 1 5619
spec 685 0 5620
spec 5599 17 5621
spec 5569 51 5622
mp 1005 5623 1450
mp 232 5624 1450
intro 5625
mp 1005 1450 1450
intro 5627
intro 5628
mp 1007 1450 5629
intro 5630
dne 5631
mp 1005 5626 5632
intro 5633
mp 993 1450 1450
intro 5635
intro 5636
mp 1007 1450 5637
intro 5638
dne 5639
mp 993 5634 5640
intro 5641
mp 1008 1450 1450
intro 5643
intro 5644
mp 1010 1450 5645
intro 5646
dne 5647
mp 1008 5642 5648
intro 5649
mp 1010 1450 5516
intro 5651
dne 5652
mp 232 5650 5653
intro 5654
mp 1011 5655 1450
mp 5542 1450 5656
intro 5657
gen 5658
mp 1013 1450 5659
intro 5660
dne 5661
mp 5541 1450 5662
intro 5663
gen 5664
mp 1016 1450 5665
intro 5666
dne 5667
intro 5668
gen 5669
gen 5670
mp 1021 5540 5671
intro 5672
+ 148 1
= 5674 17
imp 5675 89
all 5676
imp 5677 89
= 113 148
imp 5679 89
all 5680
imp 5681 89
= 128 146
imp 5683 89
all 5684
imp 5685 89
= 147 5
imp 5687 89
all 5688
imp 5689 89
imp 5690 692
imp 5686 5691
= 1277 17
imp 5693 89
all 5694
imp 5695 89
= 1277 5
imp 5697 89
all 5698
imp 5699 89
imp 108 5700
imp 5696 5701
all 5702
spec 125 17 1450
spec 5703 70 5704
spec 5692 5 5705
= 128 3721
imp 5707 89
all 5708
imp 5709 89
imp 302 5710
spec 332 17 1450
spec 5711 1 5712
spec 2165 1 2166
mp 97 5714 2257
subst 191 0 1 1450 2171
mp 191 1450 5716
intro 5717
mp 2163 5715 5718
mp 302 5713 5719
mp 5682 5706 5720
= 148 1
imp 5722 5690
spec 110 70 1450
spec 5723 5 5724
mp 967 5725 1450
mp 5678 5721 5726
intro 5727
* 17 0
mul0 17
law 5730
= 148 311
refl 70
law 5733
subst 5732 1 0 1450 5734
subst 5722 5729 0 5731 5735
= 1 148
subst 5737 70 5 1450 5734
subst 4797 70 0 5736 5738
mp 907 1450 5739
intro 5740
mp 192 5728 5741
mp 117 1450 5742
intro 5743
gen 5744
mp 969 1450 5745
intro 5746
dne 5747
intro 5748
intro 5749
gen 5750
gen 5751
mp 974 5673 5752
intro 5753
mp 957 1450 1450
intro 5755
intro 5756
mp 959 1450 5757
intro 5758
dne 5759
mp 954 1450 1450
intro 5761
intro 5762
mp 956 5760 5763
intro 5764
dne 5765
mp 901 5766 1450
mp 298 5767 1450
intro 5768
intro 5769
intro 5770
gen 5771
gen 5772
gen 5773
mp 966 5754 5774
intro 5775
imp 204 89
spec 616 1 1450
spec 615 5 5778
mp 5777 5779 1450
mp 186 1450 5780
intro 5781
dne 5782
intro 5783
gen 5784
gen 5785
mp 897 5776 5786
intro 5787
imp 1045 89
all 5789
imp 5790 89
imp 891 5791
all 5792
imp 1017 89
all 5794
imp 5795 89
ind 891
spec 5794 51 1450
spec 287 1 1450
mp 287 5798 5799
intro 5800
mp 5796 5797 5801
imp 3557 89
all 5803
imp 5804 89
* 1 17
spec 5803 5806 1450
* 112 569
s 5808
+ 5809 1
= 5810 3532
imp 5811 89
all 5812
imp 5813 89
+ 3537 5808
= 17 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5822 89
imp 3529 5823
imp 5824 89
imp 5825 89
imp 232 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 1079 5834
* 112 576
s 5836
+ 5837 1
= 5838 859
imp 5839 89
all 5840
imp 5841 89
+ 864 5836
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 5850 89
imp 3580 5851
imp 5852 89
imp 5853 89
imp 232 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 1151 5862
all 5863
spec 887 17 1450
spec 5864 5 5865
spec 5835 1 5866
mp 845 5867 1450
mp 884 5807 5868
intro 5869
mp 5805 1450 5870
intro 5871
gen 5872
mp 890 1450 5873
intro 5874
dne 5875
intro 5876
gen 5877
mp 5793 5802 5878
gen 5879
mp 893 5788 5880
intro 5881
* 127 569
s 5883
+ 5884 1
= 5885 3532
imp 5886 89
all 5887
imp 5888 89
+ 3537 5883
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 89
imp 3529 5898
imp 5899 89
imp 5900 89
imp 232 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
* 252 576
s 5910
+ 5911 1
= 5912 3062
imp 5913 89
all 5914
imp 5915 89
+ 3067 5910
= 17 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 89
imp 4819 5925
imp 5926 89
imp 5927 89
imp 232 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
= 7 438
imp 5937 89
all 5938
imp 5939 89
* 1 438
+ 5941 5
= 569 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
imp 5949 251
imp 3053 5950
all 5951
all 5952
imp 5953 89
imp 5924 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 585 251
imp 3095 5962
all 5963
all 5964
imp 5965 89
imp 4930 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
* 17 127
= 780 749
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 746 5980
imp 5981 89
imp 5982 251
imp 740 5983
all 5984
all 5985
imp 5986 89
imp 736 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
all 5995
all 5996
spec 772 5 1450
spec 5997 1 5998
spec 770 356 5999
spec 5974 5975 6000
* 569 747
s 6002
+ 6003 1
= 6004 3104
imp 6005 89
all 6006
imp 6007 89
+ 3109 6002
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 89
imp 4918 6017
imp 6018 89
imp 6019 89
imp 232 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 3142 1484
all 6029
all 6030
* 576 780
s 6032
+ 6033 1
= 6034 3148
imp 6035 89
all 6036
imp 6037 89
+ 3153 6032
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 6031 6047
imp 6048 89
imp 6049 89
imp 232 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
= 112 225
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 223 6063
imp 6064 89
= 252 1294
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 1293 6070
imp 6071 89
imp 5101 6072
imp 3095 6073
all 6074
all 6075
= 112 6009
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6008 6081
imp 6082 89
imp 6083 89
imp 6076 6084
imp 6085 89
imp 6086 89
imp 6065 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
spec 6056 5 1450
spec 6090 1 1450
= 217 5571
imp 6095 89
all 6096
imp 6097 89
+ 5576 51
= 127 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
= 289 846
imp 6107 89
all 6108
imp 6109 89
= 289 1677
imp 6111 89
all 6112
imp 6113 89
* 51 127
s 6115
= 7 6116
imp 6117 89
all 6118
imp 6119 89
* 1 6116
+ 6121 5
= 252 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6120 6127
imp 6128 89
imp 6129 5566
imp 6114 6130
spec 5952 0 1450
spec 6131 51 6132
spec 293 252 1450
mp 6110 6133 6134
mp 6106 6135 1450
mp 232 1450 6136
= 5 576
imp 6138 89
* 256 252
s 6140
= 1124 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 1122
= 569 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
+ 256 1
= 6155 1805
imp 6156 89
all 6157
imp 6158 89
+ 5222 1
= 6160 2115
imp 6161 89
all 6162
imp 6163 89
* 5222 569
s 6165
= 7 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 5
= 576 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
* 5222 127
s 6180
= 7 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 5
= 252 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6179 6194
imp 6164 6195
* 1 747
imp 756 5949
imp 3142 6198
all 6199
spec 6200 6 1450
spec 6196 6197 6201
= 6160 6
imp 6203 89
all 6204
imp 6205 89
imp 5275 6206
spec 175 6 1450
spec 6207 576 6208
mp 1202 6209 1450
mp 6159 6202 6210
= 722 780
imp 6212 89
all 6213
imp 6214 89
* 356 569
s 6216
= 7 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 5
= 576 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
= 1289 6166
imp 6231 89
all 6232
imp 6233 89
+ 6171 1287
= 576 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6230 6242
imp 6215 6243
* 256 576
s 6245
= 1471 6246
imp 6247 89
all 6248
imp 6249 89
* 1 6246
+ 6251 1469
= 747 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6250 6257
imp 6258 89
imp 756 6259
imp 2044 6260
all 6261
spec 6262 5 1450
spec 6244 1 6263
mp 1202 6264 1450
all 6200
imp 3187 790
all 6267
all 6268
= 722 2115
imp 6270 89
all 6271
imp 6272 89
imp 681 6230
imp 6273 6274
imp 6269 6275
s 1562
= 169 6277
imp 6278 89
all 6279
imp 6280 89
* 168 780
s 6282
= 7 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 5
= 1286 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 6296 756
imp 6281 6297
all 6298
all 6299
imp 5949 756
imp 3142 6301
imp 6300 6302
all 6303
* 168 1286
s 6305
= 7 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 5
= 1468 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 789
imp 568 6320
all 6321
all 6322
imp 585 789
imp 797 6324
imp 6323 6325
all 6326
all 6327
* 168 1468
s 6329
= 7 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 5
= 1562 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
= 1286 578
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 575 6348
imp 6349 89
imp 6343 6350
imp 568 6351
all 6352
all 6353
= 747 700
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 698 6359
imp 6360 89
imp 6361 6296
imp 797 6362
imp 6354 6363
all 6364
all 6365
all 6366
* 168 1562
s 6368
= 7 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 5
= 1657 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 585
imp 568 6383
all 6384
all 6385
imp 804 6319
imp 797 6387
imp 6386 6388
all 6389
all 6390
all 6391
all 6392
= 1770 782
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 779 6398
imp 6399 89
imp 6400 585
imp 568 6401
all 6402
all 6403
= 1562 578
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 575 6409
imp 6410 89
imp 804 6411
imp 797 6412
imp 6404 6413
all 6414
all 6415
all 6416
all 6417
all 6418
spec 813 252 1450
spec 6419 127 6420
spec 6393 112 6421
spec 6367 17 6422
spec 6328 1677 6423
spec 6304 5 6424
spec 6276 1 6425
mp 6266 6426 1450
mp 3053 6427 1450
mp 251 6428 1450
mp 5949 6265 6429
mp 6154 6211 6430
intro 6431
= 25 747
imp 6433 89
all 6434
imp 6435 89
imp 4797 89
imp 6437 5275
imp 121 6438
spec 210 5 1450
spec 6439 576 6440
= 722 6
imp 6442 89
all 6443
imp 6444 89
imp 6445 121
spec 325 5 1450
spec 6446 576 6447
mp 3053 6448 1450
mp 6436 6441 6449
mp 6139 6450 1450
mp 1202 6432 6451
mp 1136 1450 6452
intro 6453
* 17 1286
s 6455
+ 6456 1
s 6
* 6458 127
s 6459
= 6457 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 6455
= 252 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
subst 2192 5 576 1450 2255
* 3191 127
s 6475
= 1289 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 1287
= 252 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
* 1805 112
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 127 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
= 1709 6491
imp 6505 89
all 6506
imp 6507 89
+ 6496 576
= 127 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
* 2115 127
s 6517
= 1806 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 747
= 252 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
= 7 6518
imp 6532 89
all 6533
imp 6534 89
+ 6523 5
= 252 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
= 576 1
imp 6543 6544
imp 6531 6545
* 3138 252
s 6547
= 169 6548
imp 6549 89
all 6550
imp 6551 89
* 1 6548
+ 6553 17
= 569 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6552 6559
imp 6560 89
= 7 6548
imp 6562 89
all 6563
imp 6564 89
+ 6553 5
= 569 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6565 6571
imp 6572 89
imp 6573 104
imp 6561 6574
all 6575
= 169 6217
imp 6577 89
all 6578
imp 6579 89
+ 6222 17
= 576 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6230 104
imp 6588 6589
all 6590
all 6591
= 747 519
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 517 6597
imp 6598 89
= 747 674
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 673 6604
imp 6605 89
imp 6606 104
imp 6599 6607
all 6608
all 6609
all 6610
spec 687 112 1450
spec 6611 17 6612
spec 6592 576 6613
spec 6576 569 6614
spec 6546 1 6615
* 1805 252
s 6617
= 1709 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 576
= 569 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
= 1806 1805
imp 6632 89
all 6633
imp 6634 89
= 2116 2115
imp 6636 89
all 6637
imp 6638 89
* 2115 569
s 6640
= 7 6641
imp 6642 89
all 6643
imp 6644 89
* 1 6641
+ 6646 5
= 576 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6645 6652
imp 6653 89
imp 6654 6543
imp 6639 6655
spec 6200 576 1450
spec 6656 569 6657
spec 92 1677 1450
mp 6635 6658 6659
mp 6631 6660 1450
mp 6516 6616 6661
= 169 482
imp 6663 89
all 6664
imp 6665 89
* 1 482
+ 6667 17
= 252 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
subst 6675 5 576 1450 1450
mp 6504 6662 6676
subst 6489 569 1 6677 1450
subst 6473 576 5 6474 6678
mp 1136 1450 6679
intro 6680
mp 6139 6454 6681
intro 6682
dne 6683
intro 6684
intro 6685
gen 6686
gen 6687
mp 4819 1450 6688
mp 5924 6689 1450
intro 6690
mp 5927 6137 6691
intro 6692
mp 5930 6094 6693
intro 6694
mp 6092 6093 6695
intro 6696
intro 6697
mp 5953 1450 1450
intro 6699
intro 6700
mp 5955 1450 6701
intro 6702
dne 6703
mp 5953 6698 6704
intro 6705
mp 5924 1450 1450
intro 6707
intro 6708
mp 5955 1450 6709
intro 6710
dne 6711
mp 5924 6706 6712
intro 6713
mp 5956 6714 1450
mp 6058 1450 6715
intro 6716
gen 6717
mp 5958 1450 6718
intro 6719
dne 6720
mp 6028 1450 6721
intro 6722
gen 6723
mp 5961 6001 6724
intro 6725
dne 6726
intro 6727
mp 736 1450 1450
intro 6729
intro 6730
mp 835 1450 6731
intro 6732
dne 6733
mp 736 6728 6734
intro 6735
mp 833 1450 1450
intro 6737
intro 6738
mp 835 1450 6739
intro 6740
dne 6741
mp 833 6736 6742
intro 6743
mp 836 1450 1450
intro 6745
intro 6746
mp 838 1450 6747
intro 6748
dne 6749
mp 836 6744 6750
intro 6751
mp 838 1450 5516
intro 6753
dne 6754
mp 232 6752 6755
intro 6756
mp 839 6757 1450
mp 5936 1450 6758
intro 6759
gen 6760
mp 841 1450 6761
intro 6762
dne 6763
mp 5909 1450 6764
intro 6765
gen 6766
mp 844 1450 6767
intro 6768
dne 6769
intro 6770
gen 6771
gen 6772
gen 6773
mp 888 5882 6774
intro 6775
* 356 576
s 6777
= 7 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 5
= 747 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6791 89
all 6792
imp 789 89
all 6794
imp 6795 89
= 1286 244
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 242 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
all 6806
spec 393 569 1450
spec 6807 252 6808
spec 6796 5 6809
= 169 6778
imp 6811 89
all 6812
imp 6813 89
+ 6783 17
= 747 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
* 618 747
s 6823
= 7 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 5
= 780 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
* 618 569
s 6838
= 169 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 17
= 576 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
= 7 6839
imp 6853 89
all 6854
imp 6855 89
+ 6844 5
= 576 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 104
imp 6852 6865
* 620 576
s 6867
= 169 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 17
= 747 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
= 7 6868
imp 6882 89
all 6883
imp 6884 89
+ 6873 5
= 747 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6885 6891
imp 6892 89
imp 6893 104
imp 6881 6894
all 6895
* 356 747
s 6897
= 169 6898
imp 6899 89
all 6900
imp 6901 89
* 1 6898
+ 6903 17
= 780 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6902 6909
imp 6910 89
= 7 6898
imp 6912 89
all 6913
imp 6914 89
+ 6903 5
= 780 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 104
imp 6911 6924
all 6925
all 6926
= 1286 519
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 517 6932
imp 6933 89
= 1286 674
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 673 6939
imp 6940 89
imp 6941 104
imp 6934 6942
all 6943
all 6944
all 6945
spec 687 252 1450
spec 6946 127 6947
spec 6927 17 6948
spec 6896 1 6949
spec 6866 5 6950
= 722 127
imp 6952 89
all 6953
imp 6954 89
= 619 252
imp 6956 89
all 6957
imp 6958 89
imp 6837 6864
imp 6959 6960
imp 740 6297
all 6962
spec 6963 17 1450
spec 6961 1 6964
mp 6955 6965 1450
mp 6791 6966 1450
mp 5221 6951 6967
mp 5404 6968 1450
subst 6837 1 5 6969 1450
mp 6822 1450 6970
intro 6971
gen 6972
mp 6793 6810 6973
intro 6974
dne 6975
intro 6976
intro 6977
intro 6978
gen 6979
gen 6980
gen 6981
gen 6982
gen 6983
gen 6984
gen 6985
mp 814 6776 6986
intro 6987
imp 421 341
imp 302 6989
all 6990
+ 252 17
+ 6992 1
= 6993 5
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6991 6998
imp 6999 89
imp 7000 89
imp 302 7001
imp 7002 89
imp 7003 89
all 7004
+ 569 112
+ 7006 1
= 7007 5
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 344 7012
imp 7013 89
imp 7014 89
imp 302 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
spec 354 113 1450
spec 7020 5 7021
imp 789 251
imp 1049 7023
all 7024
all 7025
imp 7026 89
imp 1103 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 756 707
imp 740 7036
all 7037
all 7038
imp 7039 89
all 7040
imp 1333 341
imp 302 7042
all 7043
imp 789 707
imp 1049 7045
all 7046
all 7047
imp 7048 89
all 7049
imp 7050 89
imp 1963 7051
imp 7044 7052
imp 302 7053
imp 6296 707
imp 568 7055
all 7056
all 7057
imp 7058 89
all 7059
imp 7060 89
imp 1939 7061
imp 344 7062
imp 302 7063
all 7064
= 1468 578
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 575 7070
imp 7071 89
imp 7072 707
imp 568 7073
all 7074
all 7075
imp 7076 89
all 7077
imp 7078 89
imp 5271 7079
imp 344 7080
imp 302 7081
all 7082
all 7083
spec 720 127 1450
spec 7084 112 7085
spec 7065 17 7086
spec 7054 1 7087
mp 302 7088 1450
mp 6991 7089 1450
= 1277 6992
imp 7091 89
all 7092
imp 7093 89
= 1504 7006
imp 7095 89
all 7096
imp 7097 89
imp 7011 1963
imp 7098 7099
= 1554 17
imp 7101 89
all 7102
imp 7103 89
imp 108 1939
imp 7104 7105
all 7106
spec 125 127 1450
spec 7107 4527 7108
spec 7100 1 7109
= 4527 4527
spec 7092 5 1450
refl 4527
law 7113
mp 7111 7112 7114
intro 7115
mp 7094 7110 7116
mp 6997 7117 1450
mp 5700 7090 7118
imp 6296 251
imp 1202 7120
all 7121
all 7122
imp 7123 89
imp 2692 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
* 620 112
s 7133
= 619 7134
imp 7135 89
all 7136
imp 7137 89
* 1 7134
+ 7139 127
= 5 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7138 7145
imp 7146 89
= 127 5942
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 5940 7152
imp 7153 89
= 112 5942
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 5940 7159
imp 7160 89
imp 7154 7161
imp 1049 7162
all 7163
all 7164
imp 7165 89
imp 7147 7166
imp 7167 89
imp 7168 89
all 7169
imp 1333 473
imp 302 7171
all 7172
imp 1596 554
imp 302 7174
all 7175
* 846 127
s 7177
= 169 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 17
= 5 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
= 252 578
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 575 7196
imp 7197 89
imp 7198 592
imp 1202 7199
all 7200
all 7201
imp 7202 89
imp 7191 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 337 7208
imp 7176 7209
imp 550 7210
imp 337 425
imp 302 7212
all 7213
= 5 5397
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 5396 7219
imp 7220 89
= 569 749
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 746 7226
imp 7227 89
= 112 749
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 746 7233
imp 7234 89
imp 7228 7235
imp 568 7236
all 7237
all 7238
imp 7239 89
imp 7221 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 421 7245
imp 7214 7246
imp 417 7247
all 7248
spec 608 1 1450
spec 607 5 7250
spec 7249 112 7251
spec 7211 17 7252
mp 298 7253 1450
mp 7173 7254 1450
= 7007 17
imp 7256 89
all 7257
imp 7258 89
= 113 7006
imp 7260 89
all 7261
imp 7262 89
+ 576 127
= 128 7264
imp 7265 89
all 7266
imp 7267 89
+ 7264 1
= 7269 5
imp 7270 89
all 7271
imp 7272 89
imp 7273 692
imp 7268 7274
spec 5703 6992 5704
spec 7275 5 7276
+ 17 252
= 7278 6992
spec 7261 252 1450
spec 4475 252 4476
mp 7279 7280 7281
intro 7282
mp 7263 7277 7283
mp 7259 7284 1450
mp 117 7255 7285
= 1597 1679
imp 7287 89
all 7288
imp 7289 89
+ 1684 569
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7290 7296
imp 7297 89
imp 6319 251
imp 1656 7299
all 7300
all 7301
imp 7302 89
imp 7298 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
spec 7309 1 1450
imp 789 7161
imp 1049 7313
all 7314
all 7315
imp 7316 89
imp 7147 7317
imp 7318 89
spec 7127 17 1450
mp 7147 1450 1450
= 252 6223
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 6221 7326
imp 7327 89
= 127 6223
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 6221 7333
imp 7334 89
imp 7328 7335
imp 5267 7336
= 252 749
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 746 7342
imp 7343 89
imp 7228 7344
imp 1656 7345
all 7346
spec 7347 5 1450
spec 7337 1 7348
mp 1049 7349 1450
* 356 780
s 7351
= 7 7352
imp 7353 89
all 7354
imp 7355 89
* 1 7352
+ 7357 5
= 1286 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 7356 7363
imp 7364 89
imp 7365 7328
imp 5267 7366
imp 6319 7228
imp 1656 7368
all 7369
spec 7370 5 1450
spec 7367 1 7371
mp 1049 7372 1450
mp 789 7373 1450
mp 7154 7350 7374
intro 7375
intro 7376
gen 7377
gen 7378
mp 7316 7321 7379
intro 7380
mp 7319 7320 7381
intro 7382
mp 7129 7312 7383
intro 7384
intro 7385
mp 7165 1450 1450
intro 7387
intro 7388
mp 7167 1450 7389
intro 7390
dne 7391
mp 7165 7386 7392
intro 7393
intro 7321
intro 7395
mp 7167 1450 7396
intro 7397
dne 7398
mp 7147 7394 7399
intro 7400
mp 7168 7401 1450
mp 7311 1450 7402
intro 7403
gen 7404
mp 7170 7286 7405
intro 7406
dne 7407
mp 7132 1450 7408
intro 7409
gen 7410
mp 7041 7119 7411
intro 7412
dne 7413
intro 7414
mp 6997 1450 1450
intro 7416
intro 7417
mp 6999 1450 7418
intro 7419
dne 7420
mp 6997 7415 7421
intro 7422
mp 6991 1450 1450
intro 7424
intro 7425
mp 6999 1450 7426
intro 7427
dne 7428
mp 6991 7423 7429
intro 7430
mp 7000 1450 1450
intro 7432
intro 7433
mp 7002 1450 7434
intro 7435
dne 7436
mp 7000 7431 7437
intro 7438
mp 302 1450 1450
intro 7440
intro 7441
mp 7002 1450 7442
intro 7443
dne 7444
mp 302 7439 7445
intro 7446
mp 7003 7447 1450
mp 7035 1450 7448
intro 7449
gen 7450
mp 7005 7022 7451
intro 7452
dne 7453
gen 7454
gen 7455
gen 7456
gen 7457
mp 773 6988 7458
intro 7459
= 169 127
imp 7461 89
all 7462
imp 7463 89
imp 756 7161
imp 7464 7465
all 7466
all 7467
imp 7468 89
all 7469
imp 7470 89
imp 337 7471
all 7472
= 25 17
imp 7474 89
all 7475
imp 7476 89
spec 7472 5 1450
spec 92 5 1450
mp 7477 7478 7479
intro 7480
= 169 618
imp 7482 89
all 7483
imp 7484 89
imp 7485 7465
all 7486
all 7487
imp 7488 89
all 7489
imp 7490 89
imp 480 7491
imp 7472 7492
all 7493
= 2 17
imp 7495 89
all 7496
imp 7497 89
imp 236 708
all 7499
all 7500
imp 7501 89
all 7502
imp 7503 89
imp 7498 7504
ind 7472
= 0 244
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 242 7511
imp 7512 89
imp 5949 7513
imp 236 7514
all 7515
all 7516
spec 7502 0 1450
= 169 17
imp 7519 89
all 7520
imp 7521 89
spec 181 5 1450
= 722 0
imp 7524 89
all 7525
imp 7526 89
imp 97 5275
imp 7527 7528
spec 5284 0 5285
spec 7529 5 7530
mp 236 7531 1450
spec 97 5 1450
mp 7498 7532 7533
mp 7522 7523 7534
intro 7535
dne 7536
intro 7537
intro 7538
gen 7539
gen 7540
mp 7517 7518 7541
intro 7542
intro 7543
mp 7505 7506 7544
mp 337 1450 1450
= 169 620
imp 7547 89
all 7548
imp 7549 89
imp 789 592
imp 7550 7551
all 7552
all 7553
imp 7554 89
all 7555
imp 7556 89
imp 6230 89
all 7558
imp 756 89
all 7560
imp 7561 89
= 780 244
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 242 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
all 7572
spec 393 252 1450
spec 7573 127 7574
spec 7562 5 7575
imp 6296 7235
imp 850 7577
all 7578
all 7579
imp 7580 89
all 7581
imp 7582 89
* 618 252
s 7584
= 169 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 17
= 5 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
imp 7344 7235
imp 740 7599
all 7600
all 7601
imp 7602 89
imp 7598 7603
imp 7604 89
imp 7605 89
all 7606
= 59 569
imp 7608 89
all 7609
imp 7610 89
imp 1333 7611
imp 302 7612
all 7613
* 620 569
s 7615
= 169 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 17
= 5 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
= 569 782
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 779 7634
imp 7635 89
= 112 782
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 779 7641
imp 7642 89
imp 7636 7643
imp 1049 7644
all 7645
all 7646
imp 7647 89
imp 7629 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 1333 7653
imp 7614 7654
imp 1263 7655
= 59 576
imp 7657 89
all 7658
imp 7659 89
imp 337 7660
imp 302 7661
all 7662
= 5 6815
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 6814 7668
imp 7669 89
= 576 6289
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 6287 7675
imp 7676 89
= 112 6289
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 6287 7682
imp 7683 89
imp 7677 7684
imp 568 7685
all 7686
all 7687
imp 7688 89
imp 7670 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 1596 7694
imp 7663 7695
imp 1652 7696
all 7697
= 747 578
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 575 7703
imp 7704 89
imp 7705 592
imp 568 7706
all 7707
all 7708
imp 7709 89
imp 564 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 337 7715
imp 557 7716
imp 550 7717
all 7718
all 7719
spec 608 5 1450
spec 7720 112 7721
spec 7698 17 7722
spec 7656 1 7723
mp 417 7724 1450
imp 1708 7611
imp 302 7726
spec 7727 1 1450
mp 302 7728 1450
= 128 569
imp 7730 89
all 7731
imp 7732 89
imp 5700 108
imp 2099 7734
spec 124 112 1966
spec 7735 252 7736
mp 421 7737 1450
mp 7733 7738 1450
mp 1596 7729 7739
intro 7740
intro 7741
gen 7742
mp 428 7725 7743
= 1554 127
imp 7745 89
all 7746
imp 7747 89
imp 5271 108
imp 6436 7749
spec 124 569 1966
spec 7750 112 7751
* 618 576
s 7753
= 7 7754
imp 7755 89
all 7756
imp 7757 89
* 1 7754
+ 7759 5
= 747 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7758 7765
imp 7766 89
imp 7767 1804
imp 789 2114
all 7769
= 8 1286
imp 7771 89
all 7772
imp 7773 89
imp 6803 7774
all 7775
all 7776
spec 613 569 1450
spec 7777 252 7778
spec 7770 17 7779
spec 7768 1 7780
mp 6230 7781 1450
mp 1708 7752 7782
mp 7748 7783 1450
mp 421 7744 7784
imp 6319 7643
imp 3526 7786
all 7787
all 7788
imp 7789 89
all 7790
imp 7791 89
spec 7790 1 1450
= 5 252
imp 7794 89
= 722 576
imp 7796 89
all 7797
imp 7798 89
= 569 6916
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 6915 7804
imp 7805 89
= 127 6916
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 6915 7811
imp 7812 89
imp 7806 7813
imp 7799 7814
= 252 6289
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 6287 7820
imp 7821 89
imp 7677 7822
imp 1202 7823
all 7824
spec 7825 5 1450
spec 7815 1 7826
mp 740 7827 1450
* 356 1286
s 7829
= 7 7830
imp 7831 89
all 7832
imp 7833 89
* 1 7830
+ 7835 5
= 1468 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7834 7841
imp 7842 89
imp 7843 7806
imp 7799 7844
imp 6343 7677
imp 1202 7846
all 7847
spec 7848 5 1450
spec 7845 1 7849
mp 740 7850 1450
mp 6296 7851 1450
mp 7344 7828 7852
intro 7853
spec 6439 252 6440
spec 6446 252 6447
mp 850 7856 1450
mp 1959 7855 7857
mp 7795 7858 1450
mp 740 7854 7859
mp 7235 1450 7860
intro 7861
* 6 747
s 7863
= 169 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 17
= 127 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
subst 2192 5 252 1450 2255
* 846 780
s 7879
= 7 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 5
= 1286 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
* 1677 747
s 7894
= 7 7895
imp 7896 89
all 7897
imp 7898 89
* 1 7895
+ 7900 5
= 127 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
= 619 7880
imp 7909 89
all 7910
imp 7911 89
+ 7885 127
= 1286 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
* 1677 1286
s 7921
= 1334 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 252
= 1468 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
= 7 7922
imp 7936 89
all 7937
imp 7938 89
+ 7927 5
= 1468 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7939 7945
imp 7946 89
imp 7947 4964
imp 7935 7948
* 1805 1468
s 7950
= 169 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 17
= 1562 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
= 7 7951
imp 7965 89
all 7966
imp 7967 89
+ 7956 5
= 1562 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 104
imp 7964 7977
all 7978
* 356 1562
s 7980
= 169 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 17
= 1657 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
= 7 7981
imp 7995 89
all 7996
imp 7997 89
+ 7986 5
= 1657 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 104
imp 7994 8007
all 8008
all 8009
= 1770 519
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 517 8015
imp 8016 89
= 1770 674
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 673 8022
imp 8023 89
imp 8024 104
imp 8017 8025
all 8026
all 8027
all 8028
spec 687 780 1450
spec 8029 747 8030
spec 8010 252 8031
spec 7979 112 8032
spec 7949 1 8033
mp 7920 8034 1450
mp 7893 8035 1450
subst 7908 112 1 8036 1450
intro 8037
* 6 1286
s 8039
= 169 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 17
= 1468 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
= 1 569
refl 252
law 8055
subst 8054 252 5 7878 8056
subst 8053 5 252 8057 1450
mp 7893 8038 8058
subst 7877 252 5 7878 8059
mp 7235 1450 8060
intro 8061
mp 7795 7862 8062
intro 8063
dne 8064
intro 8065
intro 8066
gen 8067
gen 8068
mp 7580 7793 8069
intro 8070
intro 8071
mp 7602 1450 1450
intro 8073
intro 8074
mp 7604 1450 8075
intro 8076
dne 8077
mp 7602 8072 8078
intro 8079
mp 7598 1450 1450
intro 8081
intro 8082
mp 7604 1450 8083
intro 8084
dne 8085
mp 7598 8080 8086
intro 8087
mp 7605 8088 1450
mp 7792 1450 8089
intro 8090
gen 8091
mp 7607 7785 8092
intro 8093
dne 8094
mp 7583 1450 8095
intro 8096
gen 8097
mp 7559 7576 8098
intro 8099
dne 8100
mp 7557 1450 8101
intro 8102
gen 8103
mp 7470 7546 8104
intro 8105
dne 8106
intro 8107
= 25 168
imp 8109 89
all 8110
imp 8111 89
imp 186 108
imp 8112 8113
spec 124 193 1966
spec 8114 17 8115
spec 102 1 1450
mp 102 8116 8117
mp 480 8118 1450
mp 337 8108 8119
intro 8120
intro 8121
gen 8122
mp 7494 7545 8123
mp 7473 7481 8124
intro 8125
intro 8126
intro 8127
gen 8128
gen 8129
gen 8130
gen 8131
mp 721 7460 8132
intro 8133
+ 527 5
= 8135 252
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 673 8140
imp 8141 89
+ 527 17
= 8143 252
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 517 8148
imp 8149 89
= 722 7585
imp 8151 89
all 8152
imp 8153 89
* 7585 1
+ 8155 112
= 8156 569
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
= 7 7585
imp 8164 89
all 8165
imp 8166 89
+ 8155 5
= 8168 569
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 4797
imp 8163 8176
* 7616 1
+ 8178 17
= 8179 576
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 7620 8184
imp 8185 89
= 7 7616
imp 8187 89
all 8188
imp 8189 89
+ 8178 5
= 8191 576
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8190 8196
imp 8197 89
imp 8198 104
imp 8186 8199
all 8200
= 644 747
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 643 8206
imp 8207 89
= 362 747
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 360 8213
imp 8214 89
imp 8215 104
imp 8208 8216
all 8217
all 8218
spec 663 127 1450
spec 8219 237 8220
spec 8201 5 8221
spec 8177 1 8222
+ 7590 5
= 569 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8167 8229
imp 8230 89
imp 8231 8175
* 571 1
+ 8233 5
= 8234 576
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 575 8239
imp 8240 89
imp 585 8241
all 8242
= 747 244
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 242 8248
imp 8249 89
= 376 747
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 242 8255
imp 8256 89
imp 8250 8257
all 8258
all 8259
spec 668 127 1450
spec 8260 112 8261
spec 8243 17 8262
spec 8232 5 8263
mp 526 8264 1450
mp 8150 8223 8265
spec 8232 1 8263
mp 681 8267 1450
mp 8142 8266 8268
intro 8269
intro 8270
gen 8271
gen 8272
gen 8273
gen 8274
gen 8275
mp 688 8134 8276
intro 8277
mp 242 1450 1450
intro 8279
intro 8280
mp 250 1450 8281
intro 8282
dne 8283
mp 242 1450 8284
mp 248 1450 1450
intro 8286
intro 8287
mp 250 1450 8288
intro 8289
dne 8290
spec 8145 1 1450
* 485 5
+ 8293 17
= 8294 1
= 1 252
refl 127
law 8297
subst 8296 127 244 1450 8298
= 8294 42
= 527 518
spec 66 238 1450
spec 8301 1 8302
refl 376
law 8304
subst 8300 375 243 8303 8305
subst 8295 244 127 8299 8306
mp 377 8292 8307
intro 8308
mp 8147 1450 8309
intro 8310
gen 8311
mp 247 8291 8312
intro 8313
dne 8314
mp 380 8285 8315
intro 8316
intro 8317
gen 8318
gen 8319
gen 8320
gen 8321
mp 669 8278 8322
intro 8323
imp 630 89
all 8325
+ 625 17
= 626 8327
+ 1 127
= 8329 4474
= 127 112
imp 8330 8331
= 4453 13
= 252 5
imp 8333 8334
all 8335
spec 46 112 1450
spec 8336 17 8337
spec 8332 625 8338
+ 5078 127
= 8340 1
= 569 1
* 620 1
+ 8343 112
+ 5078 112
= 8344 8345
imp 337 4797
imp 121 8347
spec 214 5 1450
spec 8348 1 8349
= 722 620
imp 8351 89
all 8352
imp 8353 89
= 619 846
imp 8355 89
all 8356
imp 8357 89
+ 1053 112
= 8359 569
+ 8343 127
= 8361 569
imp 8362 204
imp 8360 8363
imp 8358 8364
= 1334 1677
imp 8366 89
all 8367
imp 8368 89
+ 1206 127
= 8370 576
* 846 1
+ 8372 252
= 8373 576
imp 8374 204
imp 8371 8375
imp 8369 8376
all 8377
= 1597 1805
imp 8379 89
all 8380
imp 8381 89
+ 1678 252
= 8383 747
* 1677 1
+ 8385 17
= 8386 747
imp 8387 204
imp 8384 8388
imp 8382 8389
all 8390
all 8391
= 619 2115
imp 8393 89
all 8394
imp 8395 89
+ 2048 112
= 8397 780
* 1805 1
+ 8399 17
= 8400 780
imp 8401 204
imp 8398 8402
imp 8396 8403
all 8404
all 8405
all 8406
= 626 1286
= 629 1286
imp 8409 204
imp 8408 8410
imp 624 8411
all 8412
all 8413
all 8414
all 8415
spec 638 252 1450
spec 8416 127 8417
spec 8407 17 8418
spec 8392 112 8419
spec 8378 1 8420
spec 8365 5 8421
mp 8354 8422 1450
mp 630 8423 1450
mp 627 8424 1450
mp 108 8350 8425
= 1334 846
imp 8427 89
all 8428
imp 8429 89
= 8340 569
= 8344 569
imp 8432 337
imp 8431 8433
imp 8430 8434
= 1597 1677
imp 8436 89
all 8437
imp 8438 89
+ 1206 252
= 8440 576
+ 8372 127
= 8442 576
imp 8443 204
imp 8441 8444
imp 8439 8445
all 8446
= 1709 1805
imp 8448 89
all 8449
imp 8450 89
+ 1678 569
= 8452 747
imp 8453 8388
imp 8451 8454
all 8455
all 8456
spec 8407 112 8418
spec 8457 17 8458
spec 8447 5 8459
spec 8435 1 8460
mp 624 8461 1450
mp 627 8462 1450
mp 630 8463 1450
mp 204 8426 8464
subst 2192 5 1 8465 2255
subst 2527 1 5 8466 2602
refl 8327
law 8468
subst 8346 5 1 8467 8469
= 1 8359
refl 629
law 8472
subst 8471 629 252 1450 8473
subst 8342 629 8327 8470 8474
subst 8341 252 8327 8475 1450
mp 8328 8339 8476
mp 4963 1450 8477
intro 8478
gen 8479
mp 8326 1450 8480
intro 8481
dne 8482
mp 37 1450 8483
intro 8484
gen 8485
mp 647 1450 8486
intro 8487
dne 8488
intro 8489
mp 655 1450 1450
intro 8491
intro 8492
mp 657 1450 8493
intro 8494
dne 8495
mp 655 8490 8496
intro 8497
mp 360 1450 1450
intro 8499
intro 8500
mp 657 1450 8501
intro 8502
dne 8503
mp 360 8498 8504
intro 8505
mp 658 8506 1450
intro 8507
mp 648 1450 1450
intro 8509
intro 8510
mp 650 1450 8511
intro 8512
dne 8513
mp 648 8508 8514
intro 8515
mp 643 1450 1450
intro 8517
intro 8518
mp 650 1450 8519
intro 8520
dne 8521
mp 643 8516 8522
intro 8523
mp 651 8524 1450
intro 8525
intro 8526
gen 8527
gen 8528
gen 8529
gen 8530
mp 664 8324 8531
intro 8532
s 8340
+ 8534 1
= 8535 8340
imp 8536 89
all 8537
imp 8538 89
spec 181 626 1450
+ 8359 1
= 8541 8340
imp 8542 89
all 8543
imp 8544 89
= 8535 8359
imp 8546 89
all 8547
imp 8548 89
+ 5442 252
s 8550
+ 8551 1
* 846 17
+ 8553 127
= 8552 8554
imp 8555 89
all 8556
imp 8557 89
+ 8554 1
= 8559 5
imp 8560 89
all 8561
imp 8562 89
= 8552 5
imp 8564 89
all 8565
imp 8566 89
imp 8563 8567
imp 8558 8568
* 1677 127
+ 8570 569
s 8571
+ 8572 1
= 8573 17
imp 8574 89
all 8575
imp 8576 89
= 8573 5
imp 8578 89
all 8579
imp 8580 89
imp 108 8581
imp 8577 8582
all 8583
s 626
spec 125 8585 1450
spec 8584 629 8586
spec 8569 626 8587
+ 5078 620
+ 8589 1
= 8590 8359
imp 8591 89
all 8592
imp 8593 89
= 8535 8589
imp 8595 89
all 8596
imp 8597 89
+ 5442 846
= 8552 8599
imp 8600 89
all 8601
imp 8602 89
+ 8599 1
= 8604 5
imp 8605 89
all 8606
imp 8607 89
imp 8608 8567
imp 8603 8609
+ 625 618
spec 8584 8611 8586
spec 8610 629 8612
+ 5078 618
+ 8614 1
= 8615 8589
imp 8616 89
all 8617
imp 8618 89
= 8535 8614
imp 8620 89
all 8621
imp 8622 89
+ 5442 620
= 8552 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 8567
imp 8628 8634
+ 625 356
spec 8584 8636 8586
spec 8635 8611 8637
= 8585 8636
= 8534 1
imp 8640 8567
spec 110 8585 1450
spec 8641 8636 8642
= 1 8614
addS 625 112
law 8645
refl 8636
law 8647
subst 8644 8636 8585 8646 8648
mp 8639 8643 8649
mp 8623 8638 8650
+ 5078 1
= 8652 5078
imp 8653 89
all 8654
imp 8655 89
+ 5442 1
= 8657 5442
imp 8658 89
all 8659
imp 8660 89
+ 5442 5
= 8629 8662
imp 8663 89
all 8664
imp 8665 89
imp 2929 8666
imp 8661 8667
+ 8570 1
= 8669 8570
imp 8670 89
all 8671
imp 8672 89
+ 8570 17
+ 8674 1
+ 8570 5
= 8675 8676
imp 8677 89
all 8678
imp 8679 89
imp 108 8680
imp 8673 8681
all 8682
+ 6617 1
= 8684 112
imp 8685 89
all 8686
imp 8687 89
+ 6617 17
+ 8689 1
= 8690 135
imp 8691 89
all 8692
imp 8693 89
imp 108 8694
imp 8688 8695
all 8696
all 8697
spec 144 625 1450
spec 8698 625 8699
spec 8683 356 8700
spec 8668 618 8701
spec 92 625 1450
mp 8656 8702 8703
mp 624 8704 1450
mp 8619 8651 8705
mp 8598 8613 8706
+ 1053 1
= 8708 8359
imp 8709 89
all 8710
imp 8711 89
= 8590 1053
imp 8713 89
all 8714
imp 8715 89
= 8604 8553
imp 8717 89
all 8718
imp 8719 89
+ 8553 1
= 8721 5
imp 8722 89
all 8723
imp 8724 89
imp 8725 8608
imp 8720 8726
+ 8570 1677
+ 8728 1
= 8729 17
imp 8730 89
all 8731
imp 8732 89
= 8729 5
imp 8734 89
all 8735
imp 8736 89
imp 108 8737
imp 8733 8738
all 8739
spec 125 8611 1450
spec 8740 628 8741
spec 8727 629 8742
* 620 168
+ 8744 1
= 8745 1053
imp 8746 89
all 8747
imp 8748 89
= 8590 8744
imp 8750 89
all 8751
imp 8752 89
* 846 356
= 8604 8754
imp 8755 89
all 8756
imp 8757 89
+ 8754 1
= 8759 5
imp 8760 89
all 8761
imp 8762 89
imp 8763 8608
imp 8758 8764
* 618 6
spec 8740 8766 8741
spec 8765 628 8767
= 8611 8766
= 8589 1
imp 8770 8608
spec 110 8611 1450
spec 8771 8766 8772
= 1 8744
mulS 618 5
law 8775
refl 8766
law 8777
subst 8774 8766 8611 8776 8778
mp 8769 8773 8779
mp 8753 8768 8780
= 8759 1206
imp 8782 89
all 8783
imp 8784 89
imp 5275 8785
imp 5441 8786
= 1709 1677
imp 8788 89
all 8789
imp 8790 89
* 1677 17
+ 8792 1
= 8793 1678
imp 8794 89
all 8795
imp 8796 89
imp 108 8797
imp 8791 8798
all 8799
= 1806 112
imp 8801 89
all 8802
imp 8803 89
* 1805 17
+ 8805 1
= 8806 148
imp 8807 89
all 8808
imp 8809 89
imp 108 8810
imp 8804 8811
all 8812
all 8813
spec 157 618 1450
spec 8814 618 8815
spec 8800 6 8816
spec 8787 1 8817
mp 5437 8818 5475
mp 186 8819 1450
mp 8749 8781 8820
mp 8716 8743 8821
= 629 629
spec 8710 17 1450
mp 8823 8824 8473
intro 8825
mp 8712 8822 8826
mp 8594 8707 8827
mp 8549 8588 8828
= 629 626
= 8359 1
imp 8831 8563
spec 110 629 1450
spec 8832 626 8833
= 1 8340
refl 626
law 8836
subst 8835 626 252 1450 8837
subst 8831 252 626 8838 1450
mp 8830 8834 8839
mp 8545 8829 8840
mp 8539 8540 8841
intro 8842
mp 186 8843 5780
intro 8844
dne 8845
intro 8846
intro 8847
intro 8848
gen 8849
gen 8850
gen 8851
gen 8852
gen 8853
gen 8854
mp 639 8533 8855
intro 8856
imp 2527 89
spec 210 1 1450
spec 209 5 8859
imp 345 337
spec 206 5 1450
spec 8861 1 8862
mp 200 8863 1450
mp 204 8860 8864
imp 4797 121
spec 110 5 1450
spec 8866 1 8867
subst 2527 1 5 1450 2602
mp 104 8868 8869
mp 108 1450 8870
intro 8871
mp 8858 8865 8872
intro 8873
gen 8874
gen 8875
mp 617 8857 8876
intro 8877
+ 5 243
= 8879 127
spec 2097 243 1450
* 5 485
+ 17 8882
= 8883 1
= 25 42
spec 15 5 1450
spec 8885 243 8886
subst 8884 244 127 8299 8887
mp 8880 8881 8888
intro 8889
mp 2099 1450 8890
intro 8891
gen 8892
mp 247 8291 8893
intro 8894
dne 8895
intro 8896
gen 8897
gen 8898
gen 8899
gen 8900
mp 614 8878 8901
intro 8902
= 7 127
imp 8904 89
all 8905
imp 8906 89
* 6 252
s 8908
* 8909 1
* 7585 17
s 8911
= 8910 8912
imp 8913 89
all 8914
imp 8915 89
imp 8907 8916
all 8917
imp 8918 89
all 8919
imp 204 425
imp 302 8921
all 8922
* 6 569
s 8924
* 8925 1
* 6217 17
s 8927
= 8926 8928
imp 8929 89
all 8930
imp 8931 89
imp 480 8932
all 8933
imp 8934 89
all 8935
imp 8936 89
imp 8923 8937
imp 417 8938
spec 499 17 1450
spec 8939 5 8940
mp 550 8941 1450
mp 557 8942 1450
+ 7590 112
= 5 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8154 8949
imp 8950 89
imp 756 7235
imp 740 8952
all 8953
all 8954
imp 8955 89
imp 8951 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
s 8293
* 484 252
+ 8963 17
* 8962 8964
+ 252 8965
= 8966 519
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 517 8971
imp 8972 89
* 7616 112
s 8974
* 7615 576
+ 8976 127
* 8975 8977
+ 576 8978
= 8979 578
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 575 8984
imp 8985 89
imp 585 8986
imp 568 8987
all 8988
all 8989
imp 8990 89
imp 8973 8991
imp 8992 89
s 375
* 237 127
+ 8995 5
* 8994 8996
+ 127 8997
spec 8959 8998 1450
= 25 484
imp 9000 89
all 9001
imp 9002 89
imp 121 6445
spec 175 5 1450
spec 9004 237 9005
= 128 484
imp 9007 89
all 9008
imp 9009 89
= 113 252
imp 9011 89
all 9012
imp 9013 89
imp 5700 121
imp 9014 9015
spec 2662 112 2663
spec 9016 237 9017
mp 1748 9018 1450
+ 6115 1
= 9020 484
imp 9021 89
all 9022
imp 9023 89
= 128 6115
imp 9025 89
all 9026
imp 9027 89
* 51 252
= 1277 9029
imp 9030 89
all 9031
imp 9032 89
+ 9029 1
= 9034 5
imp 9035 89
all 9036
imp 9037 89
imp 9038 5700
imp 9033 9039
= 1504 17
imp 9041 89
all 9042
imp 9043 89
imp 108 1963
imp 9044 9045
all 9046
spec 125 112 1450
spec 9047 5570 9048
spec 9040 237 9049
= 112 5570
imp 4964 5700
spec 110 112 1450
spec 9052 5570 9053
= 1 6115
spec 56 112 1450
refl 5570
law 9057
subst 9055 5570 112 9056 9058
mp 9051 9054 9059
mp 9028 9050 9060
= 289 356
imp 9062 89
all 9063
imp 9064 89
= 289 618
imp 9066 89
all 9067
imp 9068 89
= 9034 625
imp 9070 89
all 9071
imp 9072 89
imp 5700 9073
imp 9069 9074
= 289 620
imp 9076 89
all 9077
imp 9078 89
+ 5164 1
= 9080 1053
imp 9081 89
all 9082
imp 9083 89
imp 108 9084
imp 9079 9085
all 9086
= 9080 148
imp 9088 89
all 9089
imp 9090 89
imp 108 9091
imp 550 9092
all 9093
all 9094
spec 157 51 1450
spec 9095 168 9096
spec 9087 112 9097
spec 9075 112 9098
spec 293 17 1450
mp 9065 9099 9100
spec 92 112 1450
mp 2034 9101 9102
mp 9024 9061 9103
mp 9010 9019 9104
mp 9003 9006 9105
mp 517 1450 9106
* 1 8996
+ 9108 127
* 9109 238
+ 9110 5
= 8998 9111
spec 8968 9109 1450
s 527
* 9114 8964
+ 252 9115
* 1 8964
+ 9117 252
* 9118 485
+ 9119 17
= 9116 9120
s 8155
* 7584 569
+ 9123 5
* 9122 9124
+ 569 9125
* 1 9124
+ 9127 569
* 9128 7585
+ 9129 5
= 9126 9130
all 9131
s 8178
* 7615 17
+ 9134 5
* 9133 9135
+ 17 9136
* 1 9135
+ 9138 17
* 9139 7616
+ 9140 5
= 9137 9141
all 9142
all 9143
spec 512 237 1450
spec 9144 127 9145
spec 9132 5 9146
spec 9121 1 9147
mp 9112 9113 9148
intro 9149
mp 8970 9107 9150
intro 9151
mp 8973 1450 9152
= 8233 8978
imp 9154 89
all 9155
imp 9156 89
* 6778 1
= 9158 5
imp 9159 89
all 9160
imp 9161 89
+ 747 5
= 9163 6815
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 6814 9168
imp 9169 89
imp 9162 9170
imp 6822 9171
+ 9123 112
* 8912 9173
= 169 6824
imp 9175 89
all 9176
imp 9177 89
+ 6829 17
= 780 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9178 9184
imp 9185 89
* 6824 1
= 9187 5
imp 9188 89
all 9189
imp 9190 89
+ 780 5
= 9192 9179
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9178 9197
imp 9198 89
imp 9191 9199
imp 9186 9200
all 9201
= 169 7352
imp 9203 89
all 9204
imp 9205 89
+ 7357 17
= 1286 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 9206 9212
imp 9213 89
* 7352 1
= 9215 5
imp 9216 89
all 9217
imp 9218 89
+ 1286 5
= 9220 9207
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9206 9225
imp 9226 89
imp 9219 9227
imp 9214 9228
all 9229
all 9230
= 1468 519
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 517 9236
imp 9237 89
+ 1468 5
= 9239 519
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 517 9244
imp 9245 89
imp 531 9246
imp 9238 9247
all 9248
all 9249
all 9250
spec 545 569 1450
spec 9251 252 9252
spec 9231 5 9253
spec 9202 1 9254
spec 9172 9174 9255
mp 585 9256 1450
= 8233 8975
imp 9258 89
all 9259
imp 9260 89
* 846 576
s 9262
* 9263 127
s 9264
= 9158 9265
imp 9266 89
all 9267
imp 9268 89
* 9265 5
= 9158 9270
imp 9271 89
all 9272
imp 9273 89
imp 9269 9274
= 9187 17
imp 9276 89
all 9277
imp 9278 89
= 9187 69
imp 9280 89
all 9281
imp 9282 89
imp 9279 9283
all 9284
spec 322 8909 1450
spec 9285 8912 9286
spec 9275 9173 9287
* 6 576
s 9289
* 9290 1
= 9291 9265
imp 9292 89
all 9293
imp 9294 89
imp 2515 9295
spec 9296 5 1450
mp 568 9297 1450
mp 9261 9288 9298
mp 9157 9257 9299
intro 9300
intro 9301
gen 9302
gen 9303
mp 8990 9153 9304
intro 9305
mp 8993 8999 9306
intro 9307
mp 8961 1450 9308
intro 9309
gen 9310
mp 8920 8943 9311
intro 9312
dne 9313
intro 9314
intro 9315
intro 9316
gen 9317
gen 9318
gen 9319
gen 9320
mp 609 8903 9321
intro 9322
mp 517 1450 1450
intro 9324
intro 9325
mp 525 1450 9326
intro 9327
dne 9328
mp 517 1450 9329
mp 523 1450 1450
intro 9331
intro 9332
mp 525 1450 9333
intro 9334
dne 9335
+ 569 17
= 9337 8944
imp 9338 89
all 9339
imp 9340 89
= 8155 17
imp 9342 89
all 9343
+ 576 112
+ 7621 127
= 9345 9346
imp 9347 89
all 9348
imp 9349 89
* 8 7585
+ 9351 112
= 9337 9352
spec 9348 8 1450
* 18 7616
+ 9355 127
= 4474 9356
* 5 7585
+ 9358 112
= 1 576
refl 569
law 9361
subst 9360 569 9359 1450 9362
* 17 7616
+ 9364 127
+ 9365 1
= 9366 9356
* 7616 5
= 1 9368
refl 8155
law 9370
subst 9369 8155 17 1450 9371
subst 4967 17 8155 9372 4975
+ 9365 9368
= 9374 1
* 127 252
* 1 9376
* 5 9376
+ 253 112
+ 9378 9379
+ 5 9380
+ 3045 9381
+ 9377 9382
+ 1 9383
= 1 9356
= 9356 1
+ 9378 253
+ 5 9387
+ 3045 9388
+ 9377 9389
+ 1 9390
+ 9391 112
* 252 569
* 5 9393
* 17 9393
+ 9395 4965
+ 17 9396
+ 975 9397
+ 9394 9398
+ 5 9399
+ 9400 127
= 9401 1
+ 9390 112
+ 1 9403
+ 9399 127
+ 5 9405
= 9406 8
= 9405 1
+ 9389 112
+ 9377 9409
+ 9398 127
+ 9394 9411
+ 9394 1
= 9412 9413
= 9411 1
+ 9388 112
+ 3045 9416
+ 9397 127
+ 975 9418
= 9419 3021
= 9418 1
+ 9387 112
+ 5 9422
+ 9396 127
+ 17 9424
= 9425 25
+ 9396 1
+ 4965 1
+ 9395 9428
= 9427 9429
* 569 576
* 112 9431
+ 9432 5
+ 9433 1
+ 9432 8
= 9434 9435
all 9436
spec 23 9378 1450
spec 9437 253 9438
spec 9430 112 9439
refl 9423
law 9441
subst 9426 9422 9380 9440 9442
+ 9397 1
+ 17 9427
= 9444 9445
+ 112 8
= 159 9447
all 9448
spec 23 5 1450
spec 9449 9387 9450
spec 9446 112 9451
subst 9421 9423 9381 9443 9452
refl 9417
law 9454
subst 9420 9416 9381 9453 9455
+ 9398 1
+ 975 9444
= 9457 9458
+ 3026 5
+ 9460 1
+ 3026 8
= 9461 9462
all 9463
spec 23 3045 1450
spec 9464 9388 9465
spec 9459 112 9466
subst 9415 9417 9382 9456 9467
refl 9410
law 9469
subst 9414 9409 9382 9468 9470
+ 9399 1
+ 9394 9457
= 9472 9473
* 17 9431
+ 9475 5
+ 9476 1
+ 9475 8
= 9477 9478
all 9479
spec 23 9377 1450
spec 9480 9389 9481
spec 9474 112 9482
subst 9408 9410 9383 9471 9483
refl 9404
law 9485
subst 9407 9403 9383 9484 9486
+ 9400 1
+ 5 9472
= 9488 9489
spec 23 1 1450
spec 22 9390 9491
spec 9490 112 9492
subst 9402 9404 9384 9487 9493
= 9356 8329
= 9355 1
+ 9376 252
+ 51 9497
* 13 9498
+ 5 17
+ 9393 569
+ 51 9501
* 9500 9502
= 9503 1
+ 9377 3045
+ 1 9505
+ 9506 9388
+ 9394 975
+ 5 9508
+ 9509 9397
= 9510 1
+ 9505 9388
+ 1 9512
+ 9508 9397
+ 5 9514
= 9515 8
+ 9508 1
+ 9394 3021
= 9517 9518
spec 9480 3045 9481
spec 9519 9388 9520
refl 9513
law 9522
subst 9516 9512 9390 9521 9523
+ 9509 1
+ 5 9517
= 9525 9526
spec 22 9505 9491
spec 9527 9388 9528
subst 9511 9513 9391 9524 9529
* 1 9498
* 5 9498
+ 9531 9532
* 5 9502
* 17 9502
+ 9534 9535
= 9536 1
+ 9506 9532
+ 9509 9535
= 9539 9525
= 9535 1
* 5 51
* 5 9497
+ 9542 9543
* 17 51
* 17 9501
+ 9545 9546
= 9547 1
+ 5 9543
+ 17 9546
= 9550 25
+ 9393 1
* 17 9552
+ 9395 70
= 9553 9554
* 112 8
+ 148 311
= 9556 9557
all 9558
spec 74 5 1450
spec 9559 9376 9560
spec 9555 252 9561
refl 9549
law 9563
subst 9551 9543 9387 9562 9564
+ 1 9546
= 9547 9566
refl 9544
law 9568
subst 9567 9542 5 4187 9569
subst 9548 9549 9388 9565 9570
* 17 289
+ 9545 70
= 9572 9573
spec 9559 51 9560
spec 9574 9497 9575
subst 9541 9544 9388 9571 9576
refl 9538
law 9578
subst 9540 9532 9388 9577 9579
+ 1 9535
= 9536 9581
= 9534 1
* 1 9497
+ 52 9584
* 5 9501
+ 9542 9586
= 9587 1
+ 1 9584
+ 5 9586
= 9590 8
* 5 9552
+ 9394 59
= 9592 9593
spec 74 1 1450
spec 73 9376 9595
spec 9594 252 9596
refl 9589
law 9598
subst 9591 9584 9505 9597 9599
+ 1 9586
= 9587 9601
spec 53 1 1450
refl 9585
law 9604
subst 9602 52 1 9603 9605
subst 9588 9589 9506 9600 9606
* 5 289
+ 9542 59
= 9608 9609
spec 73 51 9595
spec 9610 9497 9611
subst 9583 9585 9506 9607 9612
refl 9533
law 9614
subst 9582 9531 9506 9613 9615
subst 9537 9538 9507 9580 9616
* 9500 1
+ 59 70
= 9618 9619
spec 80 1 1450
spec 79 5 9621
spec 9620 9498 9622
subst 9504 9533 9507 9617 9623
subst 9504 9507 9391 9530 9624
* 13 7585
* 9500 7616
= 9627 9618
= 7616 1
+ 9497 51
+ 9501 51
= 9631 1
+ 51 252
+ 9376 9633
+ 9393 289
+ 51 9552
= 9635 9636
+ 9431 8
+ 9431 1
+ 5 9639
= 9638 9640
all 9641
spec 34 9376 1450
spec 9642 51 9643
spec 9637 252 9644
+ 9376 4517
+ 569 51
+ 9393 9647
= 9648 9552
+ 1 569
= 1504 9650
spec 15 252 1450
spec 9651 51 9652
refl 9646
law 9654
subst 9649 4517 9633 9653 9655
+ 9501 1
+ 9393 1504
= 9657 9658
+ 9431 5
+ 9660 1
= 9661 9638
all 9662
spec 23 9376 1450
spec 9663 252 9664
spec 9659 51 9665
subst 9632 9646 9634 9656 9666
subst 9632 9634 9498 9645 9667
s 9497
= 1 9631
+ 9497 0
s 9671
+ 9501 0
s 9673
= 9674 193
add0 9497
law 9676
refl 9672
law 9678
subst 9675 9671 9497 9677 9679
addS 9497 0
law 9681
subst 9632 9672 9669 9680 9682
refl 9630
law 9684
subst 9670 9630 9669 9683 9685
= 7616 193
= 7615 1
* 4503 252
* 9633 569
= 9690 1
+ 252 9376
spec 9651 9376 9652
+ 9029 9376
* 51 569
+ 9695 9393
+ 1 9393
= 9696 9697
spec 56 252 1450
refl 9694
law 9700
subst 9698 9029 252 9699 9701
* 9633 1
+ 55 3651
= 9703 9704
+ 51 5
* 9706 1
+ 55 59
= 9707 9708
all 9709
spec 80 51 1450
spec 9710 127 9711
spec 9705 252 9712
subst 9691 9694 9692 9702 9713
subst 9691 9692 9497 9693 9714
= 7615 4246
= 620 1
= 1 4517
= 4517 1
+ 127 0
s 9720
= 4112 193
add0 127
law 9723
refl 9721
law 9725
subst 9722 9720 127 9724 9726
addS 127 0
law 9728
subst 9719 9721 618 9727 9729
refl 4515
law 9731
subst 9718 4515 618 9730 9732
subst 9717 4515 4503 4520 9733
refl 7584
law 9735
subst 9716 618 4503 9734 9736
subst 9688 9689 9497 9715 9737
refl 7585
law 9739
subst 9687 7584 9497 9738 9740
subst 9629 9669 9630 9686 9741
subst 9629 9630 9498 9668 9742
refl 9626
law 9744
subst 9628 7585 9498 9743 9745
= 9355 7621
spec 8885 1 8886
refl 9351
law 9749
subst 9747 8 13 9748 9750
subst 9496 9626 9499 9746 9751
subst 9496 9499 9391 9625 9752
refl 9352
law 9754
subst 9495 9351 9391 9753 9755
subst 9386 9392 9384 9494 9756
subst 9385 9352 9384 9757 9755
+ 9381 9506
+ 4965 127
+ 9395 9760
+ 17 9761
+ 9762 9509
= 9763 1
+ 3045 9380
+ 9377 9765
+ 1 9766
+ 5 9767
+ 975 9761
+ 9394 9769
+ 5 9770
+ 17 9771
= 9772 1
+ 5 9766
+ 1 9774
+ 17 9770
+ 5 9776
= 9777 8
= 9776 1
+ 5 9765
+ 9377 9780
+ 17 9769
+ 9394 9782
= 9783 9413
+ 17 3021
+ 975 25
= 9785 9786
+ 5 113
= 9447 9788
all 9789
spec 34 5 1450
spec 9790 3045 9791
spec 9787 9380 9792
refl 9781
law 9794
subst 9784 9780 9382 9793 9795
+ 17 9413
+ 9394 25
= 9797 9798
spec 9790 9377 9791
spec 9799 9765 9800
subst 9779 9781 9383 9796 9801
refl 9775
law 9803
subst 9778 9774 9383 9802 9804
spec 9790 1 9791
spec 32 9766 9806
subst 9773 9775 9384 9805 9807
+ 9380 9506
+ 5 9809
+ 9761 9509
+ 17 9811
= 9812 25
= 9811 1
+ 3045 9379
+ 9377 9815
+ 1 9816
+ 9378 9817
+ 975 9760
+ 9394 9819
+ 5 9820
+ 9395 9821
= 9822 1
+ 9378 9816
+ 1 9824
+ 9395 9820
+ 5 9826
= 9827 8
= 9826 1
+ 9378 9815
+ 9377 9830
+ 9395 9819
+ 9394 9832
= 9833 9413
+ 9395 3021
+ 9395 1
+ 975 9836
= 9835 9837
+ 9432 1
+ 5 9839
= 9435 9840
all 9841
spec 34 9378 1450
spec 9842 3045 9843
spec 9838 9379 9844
refl 9831
law 9846
subst 9834 9830 9765 9845 9847
+ 9395 9413
+ 9394 9836
= 9849 9850
spec 9842 9377 9843
spec 9851 9815 9852
subst 9829 9831 9766 9848 9853
refl 9825
law 9855
subst 9828 9824 9766 9854 9856
+ 9395 8
+ 5 9836
= 9858 9859
spec 9842 1 9843
spec 9860 9816 9861
subst 9823 9825 9767 9857 9862
+ 9379 9506
+ 9378 9864
+ 9760 9509
+ 9395 9866
= 9867 9836
= 9866 1
+ 3045 112
+ 9377 9870
+ 1 9871
+ 253 9872
+ 975 127
+ 9394 9874
+ 5 9875
+ 4965 9876
= 9877 1
+ 253 9871
+ 1 9879
+ 4965 9875
+ 5 9881
= 9882 8
= 9881 1
+ 253 9870
+ 9377 9885
+ 4965 9874
+ 9394 9887
= 9888 9413
+ 4965 3021
+ 975 9428
= 9890 9891
+ 5836 8
+ 5836 1
+ 5 9894
= 9893 9895
all 9896
spec 34 253 1450
spec 9897 3045 9898
spec 9892 112 9899
refl 9886
law 9901
subst 9889 9885 9815 9900 9902
+ 4965 9413
+ 9394 9428
= 9904 9905
spec 9897 9377 9898
spec 9906 9870 9907
subst 9884 9886 9816 9903 9908
refl 9880
law 9910
subst 9883 9879 9816 9909 9911
+ 4965 8
+ 5 9428
= 9913 9914
spec 9897 1 9898
spec 9915 9871 9916
subst 9878 9880 9817 9912 9917
+ 112 9506
+ 253 9919
+ 127 9509
+ 4965 9921
= 9922 9428
= 9921 1
+ 112 9505
+ 1 9925
+ 127 9508
+ 5 9927
= 9928 8
= 9927 1
+ 112 3045
+ 9377 9931
+ 127 975
+ 9394 9933
= 9934 9413
= 128 8329
spec 15 112 1450
spec 9936 3045 9937
refl 9932
law 9939
subst 9935 9931 9870 9938 9940
+ 127 9413
+ 9394 128
= 9942 9943
+ 252 8
+ 5 1277
= 9945 9946
all 9947
spec 34 112 1450
spec 9948 9377 9949
spec 9944 3045 9950
subst 9930 9932 9871 9941 9951
refl 9926
law 9953
subst 9929 9925 9871 9952 9954
spec 9948 1 9949
spec 4510 9505 9956
subst 9924 9926 9872 9955 9957
refl 9920
law 9959
subst 9923 9919 9872 9958 9960
+ 9760 1
+ 4965 128
= 9962 9963
+ 5836 5
+ 9965 1
= 9966 9893
all 9967
spec 23 253 1450
spec 9968 112 9969
spec 9964 9506 9970
subst 9869 9920 9873 9961 9971
subst 9869 9873 9817 9918 9972
refl 9865
law 9974
subst 9868 9864 9817 9973 9975
+ 9761 1
+ 9395 9962
= 9977 9978
spec 9437 9379 9438
spec 9979 9506 9980
subst 9814 9865 9818 9976 9981
subst 9814 9818 9767 9863 9982
refl 9810
law 9984
subst 9813 9809 9767 9983 9985
+ 9762 1
+ 17 9977
= 9987 9988
spec 9449 9380 9450
spec 9989 9506 9990
subst 9764 9810 9768 9986 9991
subst 9764 9768 9384 9808 9992
+ 9381 8155
+ 9762 9368
= 9995 9987
= 9368 1
* 9498 1
* 9502 5
= 9999 1
* 9497 1
+ 55 10001
* 9501 5
+ 218 10003
= 10004 1
+ 1 10001
+ 5 10003
= 10007 8
= 10003 1
* 9376 1
+ 10010 3651
* 9393 5
* 569 5
+ 10012 10013
= 10014 1
+ 9377 3651
+ 9394 10013
= 10017 9413
* 569 1
= 10019 4246
spec 66 252 1450
spec 10020 1 10021
refl 10016
law 10023
subst 10018 3651 3045 10022 10024
+ 1 10013
= 10014 10026
= 10012 1
* 127 3045
* 252 975
= 10030 1
* 3569 252
* 253 1
* 5 3651
= 10033 10034
spec 85 127 4376
spec 10035 252 10036
* 3646 252
* 4390 569
= 10039 4246
= 3651 3045
spec 66 127 1450
spec 10041 1 10042
refl 10038
law 10044
subst 10040 3646 3569 10043 10045
= 1 10039
* 10013 1
* 569 59
= 10048 10049
all 10050
spec 86 127 1450
spec 10051 1 10052
spec 4393 252 10053
subst 10047 10038 10029 10054 10045
subst 10031 10038 10032 10046 10055
subst 10031 10032 9377 10037 10056
* 127 3651
* 252 10013
= 10059 3651
refl 10058
law 10061
subst 10060 3651 3045 10022 10062
* 9393 1
* 252 10019
= 10064 10065
spec 10051 252 10052
spec 10066 1 10067
subst 10028 10058 10029 10063 10068
subst 10028 10029 9377 10057 10069
refl 10011
law 10071
subst 10027 10010 9377 10070 10072
subst 10015 10016 9505 10025 10073
* 9501 1
+ 10064 10019
= 10075 10076
* 9660 1
* 9431 1
+ 10079 59
= 10078 10080
all 10081
spec 80 9376 1450
spec 10082 252 10083
spec 10077 1 10084
subst 10009 10011 9505 10074 10085
refl 10006
law 10087
subst 10008 10001 9505 10086 10088
+ 1 10003
= 10004 10090
spec 56 1 1450
refl 10002
law 10093
subst 10091 55 1 10092 10094
subst 10005 10006 9506 10089 10095
* 9502 1
+ 55 10075
= 10097 10098
spec 9710 9497 9711
spec 10099 1 10100
subst 10000 10002 9506 10096 10101
= 9368 64
subst 10103 7585 9498 9743 9371
subst 9997 9998 9506 10102 10104
refl 9994
law 10106
subst 9996 8155 9506 10105 10107
+ 1 9368
= 9374 10109
= 9365 1
= 9365 8329
= 9364 1
= 9364 70
refl 9358
law 10115
subst 10114 7585 9498 9743 10116
subst 10113 9532 9388 9577 10117
refl 9359
law 10119
subst 10112 9358 9388 10118 10120
subst 10111 9416 9381 9453 10121
+ 9359 8155
refl 10123
law 10124
subst 10110 9359 9381 10122 10125
subst 9375 9994 9759 10108 10126
subst 9375 9759 9384 9993 10127
subst 9375 9384 9352 9758 10128
subst 9367 8155 17 9373 10129
subst 9357 9359 569 9363 10130
mp 9353 9354 10131
intro 10132
mp 9350 1450 10133
intro 10134
gen 10135
mp 9344 1450 10136
intro 10137
dne 10138
mp 9341 1450 10139
intro 10140
gen 10141
mp 522 9336 10142
intro 10143
dne 10144
mp 536 9330 10145
intro 10146
intro 10147
intro 10148
gen 10149
gen 10150
gen 10151
gen 10152
gen 10153
mp 546 9323 10154
intro 10155
+ 4108 17
* 723 10157
+ 112 10158
= 10159 1
* 1 1424
* 17 112
* 1 10162
* 112 112
* 17 10164
* 1 10165
+ 17 10162
+ 5 10167
+ 10166 10168
+ 10163 10169
+ 10161 10170
+ 64 10171
* 5 10157
+ 10173 112
* 10174 618
+ 10175 17
= 1 10176
= 10176 1
+ 10166 10167
+ 10163 10179
+ 10161 10180
+ 64 10181
+ 10182 5
* 5 17
* 5 5975
* 112 127
* 5 10186
* 127 127
* 112 10188
* 5 10189
+ 112 10186
+ 10190 10191
+ 10187 10192
+ 10185 10193
+ 10184 10194
+ 10195 17
= 10196 1
+ 10181 5
+ 64 10198
+ 10194 17
+ 10184 10200
+ 10184 1
= 10201 10202
= 10200 1
+ 10180 5
+ 10161 10205
+ 10193 17
+ 10185 10207
+ 10185 1
= 10208 10209
= 10207 1
+ 10179 5
+ 10163 10212
+ 10192 17
+ 10187 10214
+ 10187 1
= 10215 10216
= 10214 1
+ 10167 5
+ 10166 10219
+ 10191 17
+ 10190 10221
+ 10190 1
= 10222 10223
= 10221 1
+ 5 10162
+ 17 10226
+ 112 25
+ 17 113
= 10228 10229
spec 4511 5 4512
spec 10230 10162 10231
+ 10162 5
+ 17 10233
+ 10186 17
+ 112 10235
= 10236 113
+ 10186 1
+ 1 10186
= 10238 10239
spec 15 10162 1450
spec 10240 5 10241
refl 10234
law 10243
subst 10237 10233 10226 10242 10244
+ 10191 1
+ 112 10238
= 10246 10247
spec 4530 10162 4531
spec 10248 5 10249
subst 10225 10234 10227 10245 10250
subst 10225 10227 10168 10232 10251
refl 10220
law 10253
subst 10224 10219 10168 10252 10254
+ 10192 1
+ 10190 10246
= 10256 10257
* 252 252
* 127 10259
* 17 10260
+ 10261 5
+ 10262 1
+ 10261 8
= 10263 10264
all 10265
spec 23 10166 1450
spec 10266 10167 10267
spec 10258 5 10268
subst 10218 10220 10169 10255 10269
refl 10213
law 10271
subst 10217 10212 10169 10270 10272
+ 10193 1
+ 10187 10256
= 10274 10275
* 17 9376
+ 10277 5
+ 10278 1
+ 10277 8
= 10279 10280
all 10281
spec 23 10163 1450
spec 10282 10179 10283
spec 10276 5 10284
subst 10211 10213 10170 10273 10285
refl 10206
law 10287
subst 10210 10205 10170 10286 10288
+ 10194 1
+ 10185 10274
= 10290 10291
* 17 854
+ 10293 5
+ 10294 1
+ 10293 8
= 10295 10296
all 10297
spec 23 10161 1450
spec 10298 10180 10299
spec 10292 5 10300
subst 10204 10206 10171 10289 10301
refl 10199
law 10303
subst 10203 10198 10171 10302 10304
+ 10195 1
+ 10184 10290
= 10306 10307
+ 10233 1
+ 10162 8
= 10309 10310
all 10311
spec 23 64 1450
spec 10312 10181 10313
spec 10308 5 10314
subst 10197 10199 10172 10305 10315
= 10176 42
= 10175 1
+ 10163 17
+ 64 10319
* 10320 4447
+ 10187 112
+ 10184 10322
* 10323 4503
= 10324 1
+ 64 10161
+ 10326 10180
+ 10184 10185
+ 10328 1
+ 10184 10209
= 10329 10330
spec 10312 10161 10313
spec 10331 10180 10332
* 64 4447
* 10319 4447
+ 10334 10335
* 10184 4503
* 10322 4503
+ 10337 10338
= 10339 1
+ 10326 10335
+ 10328 10338
= 10342 10329
= 10338 1
+ 10163 10166
+ 10345 10167
+ 10187 10190
+ 10347 1
+ 10187 10223
= 10348 10349
spec 10282 10166 10283
spec 10350 10167 10351
* 10163 4447
* 17 4447
+ 10353 10354
* 10187 4503
* 112 4503
+ 10356 10357
= 10358 1
+ 10345 10354
+ 10347 10357
= 10361 10348
= 10357 1
+ 9545 10162
* 112 51
+ 10365 10186
= 10366 10239
spec 53 17 1450
refl 10364
law 10369
subst 10367 9545 17 10368 10370
* 112 289
+ 10365 311
= 10372 10373
* 127 8
+ 3721 3646
= 10375 10376
all 10377
spec 74 17 1450
spec 10378 51 10379
spec 10374 112 10380
subst 10363 10364 10167 10371 10381
refl 10360
law 10383
subst 10362 10354 10167 10382 10384
+ 1 10357
= 10358 10386
= 10356 1
* 10163 51
* 10163 112
+ 10389 10390
* 10187 51
* 10187 127
+ 10392 10393
= 10394 1
+ 10163 10390
+ 10187 10393
= 10397 10216
= 10393 1
* 10162 112
* 1 10400
* 10186 127
* 5 10402
= 10403 59
* 10186 1
* 112 3646
= 10405 10406
all 4389
spec 86 17 1450
spec 10408 112 10409
spec 10407 112 10410
refl 10401
law 10412
subst 10404 10400 10165 10411 10413
* 10187 1
* 5 10405
= 10415 10416
spec 85 10162 4376
spec 10417 112 10418
subst 10399 10401 10166 10414 10419
refl 10396
law 10421
subst 10398 10390 10166 10420 10422
+ 1 10393
= 10394 10424
spec 53 10163 1450
refl 10391
law 10427
subst 10425 10389 10163 10426 10428
subst 10395 10396 10345 10423 10429
* 10187 289
+ 10392 10415
= 10431 10432
* 10277 8
* 10277 5
* 10277 1
+ 10435 10436
= 10434 10437
all 10438
spec 74 10163 1450
spec 10439 51 10440
spec 10433 112 10441
subst 10388 10391 10345 10430 10442
refl 10355
law 10444
subst 10387 10353 10345 10443 10445
subst 10359 10360 10346 10385 10446
* 10322 1
+ 10415 311
= 10448 10449
* 10278 1
+ 10436 59
= 10451 10452
all 10453
spec 80 10163 1450
spec 10454 17 10455
spec 10450 4447 10456
subst 10344 10355 10346 10447 10457
subst 10344 10346 10180 10352 10458
refl 10341
law 10460
subst 10343 10335 10180 10459 10461
+ 1 10338
= 10339 10463
= 10337 1
* 64 51
* 64 112
+ 10466 10467
* 10184 51
* 10184 127
+ 10469 10470
= 10471 1
+ 64 10467
+ 10184 10470
= 10474 10202
* 10184 1
* 5 70
= 10476 10477
spec 85 5 4376
spec 10478 112 10479
refl 10473
law 10481
subst 10475 10467 10161 10480 10482
+ 1 10470
= 10471 10484
spec 53 64 1450
refl 10468
law 10487
subst 10485 10466 64 10486 10488
subst 10472 10473 10326 10483 10489
* 10184 289
+ 10469 10476
= 10491 10492
* 10162 8
* 10162 5
* 10162 1
+ 10495 10496
= 10494 10497
all 10498
spec 74 64 1450
spec 10499 51 10500
spec 10493 112 10501
subst 10465 10468 10326 10490 10502
refl 10336
law 10504
subst 10464 10334 10326 10503 10505
subst 10340 10341 10327 10462 10506
* 10323 1
+ 10476 10448
= 10508 10509
* 10233 1
+ 10496 59
= 10511 10512
all 10513
spec 80 64 1450
spec 10514 10319 10515
spec 10510 4447 10516
subst 10325 10336 10327 10507 10517
subst 10325 10327 10182 10333 10518
* 10320 356
* 10323 618
= 10521 10508
= 618 1
spec 9936 51 9937
= 1 4515
= 4515 1
= 9721 193
add0 112
law 10528
refl 4482
law 10530
subst 10527 4220 112 10529 10531
addS 112 0
law 10533
subst 10526 4482 356 10532 10534
refl 4478
law 10536
subst 10525 4478 356 10535 10537
subst 10523 4478 4447 10524 10538
refl 10520
law 10540
subst 10522 356 4447 10539 10541
* 1 618
= 10175 10543
= 10174 1
+ 64 10163
+ 10546 17
+ 10184 10187
+ 10548 1
+ 10184 10216
= 10549 10550
spec 10312 10163 10313
spec 10551 17 10552
= 10174 4474
= 10173 1
* 1 10226
* 5 25
+ 10184 59
= 10557 10558
spec 73 5 9595
spec 10559 10162 10560
= 10173 59
= 10157 1
= 10157 42
spec 4380 17 4381
refl 502
law 10566
subst 10564 406 10162 10565 10567
subst 10563 10233 10226 10242 10568
refl 505
law 10570
subst 10562 502 10226 10569 10571
subst 10555 10556 10546 10561 10572
refl 506
law 10574
subst 10554 505 10546 10573 10575
subst 10545 10547 10320 10553 10576
refl 507
law 10578
subst 10544 506 10320 10577 10579
subst 10318 10520 10321 10542 10580
subst 10318 10321 10182 10519 10581
refl 508
law 10583
subst 10317 507 10182 10582 10584
subst 10178 10183 10172 10316 10585
subst 10177 508 10172 10586 10584
+ 10166 10226
+ 10163 10588
+ 10161 10589
+ 64 10590
+ 17 10591
+ 17 10186
+ 10190 10593
+ 10187 10594
+ 10185 10595
+ 10184 10596
+ 112 10597
= 10598 1
+ 17 10590
+ 64 10600
+ 112 10596
+ 10184 10602
= 10603 10202
= 10602 1
+ 17 10589
+ 10161 10606
+ 112 10595
+ 10185 10608
= 10609 10209
= 10608 1
+ 17 10588
+ 10163 10612
+ 112 10594
+ 10187 10614
= 10615 10216
= 10614 1
+ 10166 10227
+ 112 10593
+ 10190 10619
= 10620 10223
refl 10618
law 10622
subst 10621 10227 10168 10232 10623
+ 112 10223
+ 10190 113
= 10625 10626
spec 4511 10166 4512
spec 10627 10226 10628
subst 10617 10618 10169 10624 10629
refl 10613
law 10631
subst 10616 10612 10169 10630 10632
+ 112 10216
+ 10187 113
= 10634 10635
spec 4511 10163 4512
spec 10636 10588 10637
subst 10611 10613 10170 10633 10638
refl 10607
law 10640
subst 10610 10606 10170 10639 10641
+ 112 10209
+ 10185 113
= 10643 10644
spec 4511 10161 4512
spec 10645 10589 10646
subst 10605 10607 10171 10642 10647
refl 10601
law 10649
subst 10604 10600 10171 10648 10650
+ 112 10202
+ 10184 113
= 10652 10653
spec 4511 64 4512
spec 10654 10590 10655
subst 10599 10601 10172 10651 10656
= 10159 113
= 10158 1
+ 1 1080
+ 51 10660
* 10661 10226
+ 5 939
+ 51 10663
* 10664 10593
= 10665 1
+ 10161 10345
+ 64 10667
+ 10226 10668
+ 10185 10347
+ 10184 10670
+ 10593 10671
= 10672 1
+ 10166 10162
+ 10163 10674
+ 10161 10675
+ 64 10676
+ 5 10677
+ 10190 10186
+ 10187 10679
+ 10185 10680
+ 10184 10681
+ 17 10682
= 10683 1
+ 5 10676
+ 64 10685
+ 17 10681
+ 10184 10687
= 10688 10202
= 10687 1
+ 5 10675
+ 10161 10691
+ 17 10680
+ 10185 10693
= 10694 10209
= 10693 1
+ 5 10674
+ 10163 10697
+ 17 10679
+ 10187 10699
= 10700 10216
+ 17 10223
+ 10190 25
= 10702 10703
spec 9790 10166 9791
spec 10704 10162 10705
refl 10698
law 10707
subst 10701 10697 10588 10706 10708
+ 17 10216
+ 10187 25
= 10710 10711
spec 9790 10163 9791
spec 10712 10674 10713
subst 10696 10698 10589 10709 10714
refl 10692
law 10716
subst 10695 10691 10589 10715 10717
+ 17 10209
+ 10185 25
= 10719 10720
spec 9790 10161 9791
spec 10721 10675 10722
subst 10690 10692 10590 10718 10723
refl 10686
law 10725
subst 10689 10685 10590 10724 10726
+ 17 10202
+ 10184 25
= 10728 10729
spec 9790 64 9791
spec 10730 10676 10731
subst 10684 10686 10591 10727 10732
+ 10162 10668
+ 5 10734
+ 10186 10671
+ 17 10736
= 10737 25
= 10736 1
+ 10162 10667
+ 64 10740
+ 10186 10670
+ 10184 10742
= 10743 10202
= 10742 1
+ 10162 10345
+ 10161 10746
+ 10186 10347
+ 10185 10748
= 10749 10209
= 10748 1
+ 10162 10166
+ 10163 10752
+ 10186 10190
+ 10187 10754
= 10755 10216
spec 10240 10166 10241
refl 10753
law 10758
subst 10756 10752 10674 10757 10759
+ 10186 10216
+ 10187 10238
= 10761 10762
+ 9376 8
+ 9376 1
+ 5 10765
= 10764 10766
all 10767
spec 34 10162 1450
spec 10768 10163 10769
spec 10763 10166 10770
subst 10751 10753 10675 10760 10771
refl 10747
law 10773
subst 10750 10746 10675 10772 10774
+ 10186 10209
+ 10185 10238
= 10776 10777
spec 10768 10161 10769
spec 10778 10345 10779
subst 10745 10747 10676 10775 10780
refl 10741
law 10782
subst 10744 10740 10676 10781 10783
+ 10186 10202
+ 10184 10238
= 10785 10786
spec 10768 64 10769
spec 10787 10667 10788
subst 10739 10741 10677 10784 10789
refl 10735
law 10791
subst 10738 10734 10677 10790 10792
+ 10593 1
+ 17 10238
= 10794 10795
spec 9449 10162 9450
spec 10796 10668 10797
subst 10673 10735 10678 10793 10798
subst 10673 10678 10591 10733 10799
* 51 10226
* 10660 10226
+ 10801 10802
* 51 10593
* 10663 10593
+ 10804 10805
= 10806 1
+ 10226 10802
+ 10593 10805
= 10809 10794
= 10805 1
+ 10161 10166
+ 10546 10812
+ 10185 10190
+ 10548 10814
= 10815 1
+ 10163 10812
+ 64 10817
+ 10187 10814
+ 10184 10819
= 10820 10202
+ 10187 10209
+ 10185 10216
= 10822 10823
+ 10277 1
+ 5 10825
= 10280 10826
all 10827
spec 34 10163 1450
spec 10828 10161 10829
spec 10824 10166 10830
refl 10818
law 10832
subst 10821 10817 10667 10831 10833
spec 10551 10812 10552
subst 10816 10818 10668 10834 10835
* 1080 10226
+ 10556 10837
* 5 10593
* 939 10593
+ 10839 10840
= 10841 1
+ 10546 10837
+ 10548 10840
= 10844 10549
= 10840 1
* 1080 5
* 1080 10162
+ 10847 10848
* 939 17
* 939 10186
+ 10850 10851
= 10852 1
+ 10161 10848
+ 10185 10851
= 10855 10209
= 10851 1
* 112 10162
* 1 10858
* 127 10186
* 5 10860
= 10861 59
= 10860 1
* 406 112
* 4108 127
= 10865 3569
refl 10864
law 10867
subst 10866 406 10162 10565 10868
= 1 10865
* 4108 1
* 127 311
= 10871 10872
spec 4394 17 4395
spec 10873 112 10874
subst 10870 10864 10858 10875 10868
subst 10863 10864 10400 10869 10876
subst 10863 10400 10165 10411 10877
refl 10859
law 10879
subst 10862 10858 10165 10878 10880
spec 4375 10162 4377
subst 10857 10859 10166 10881 10882
refl 10854
law 10884
subst 10856 10848 10166 10883 10885
+ 1 10851
= 10852 10887
= 10850 1
* 1 148
* 5 146
= 10891 59
spec 4380 5 4381
refl 10890
law 10894
subst 10892 148 1424 10893 10895
spec 4375 5 4377
subst 10889 10890 10161 10896 10897
refl 10849
law 10899
subst 10888 10847 10161 10898 10900
subst 10853 10854 10812 10886 10901
* 939 25
+ 10850 4373
= 10903 10904
* 17 252
* 10906 8
* 10906 5
* 10906 1
+ 10908 10909
= 10907 10910
all 10911
spec 74 1080 1450
spec 10912 5 10913
spec 10905 10162 10914
subst 10846 10849 10812 10902 10915
refl 10843
law 10917
subst 10845 10837 10812 10916 10918
+ 1 10840
= 10841 10920
refl 10838
law 10922
subst 10921 10556 10546 10561 10923
subst 10842 10843 10813 10919 10924
* 10663 1
+ 59 4373
= 10926 10927
spec 79 1080 9621
spec 10928 10226 10929
subst 10811 10838 10813 10925 10930
subst 10811 10813 10668 10836 10931
refl 10808
law 10933
subst 10810 10802 10668 10932 10934
+ 1 10805
= 10806 10936
= 10804 1
* 51 10162
+ 218 10939
* 51 10186
+ 5164 10941
= 10942 1
+ 5 10939
+ 17 10941
= 10945 25
spec 56 10162 1450
refl 10944
law 10948
subst 10946 10939 10162 10947 10949
+ 1 10941
= 10942 10951
spec 56 5 1450
refl 10940
law 10954
subst 10952 218 5 10953 10955
subst 10943 10944 10226 10950 10956
* 51 25
+ 5164 55
= 10958 10959
* 51 8
+ 218 55
= 10961 10962
all 10963
spec 74 51 1450
spec 10964 5 10965
spec 10960 10162 10966
subst 10938 10940 10226 10957 10967
refl 10803
law 10969
subst 10937 10801 10226 10968 10970
subst 10807 10808 10669 10935 10971
* 10664 1
+ 55 10926
= 10973 10974
spec 9710 10660 9711
spec 10975 10226 10976
subst 10666 10803 10669 10972 10977
subst 10666 10669 10591 10800 10978
* 10661 502
* 10664 10157
= 10981 10973
refl 10980
law 10983
subst 10982 502 10226 10569 10984
* 1 10157
= 10158 10986
= 723 1
+ 10660 51
+ 10663 51
= 10990 1
+ 51 1080
+ 1 10992
+ 5 289
+ 51 8
= 10994 10995
spec 34 1 1450
spec 33 51 10997
spec 10996 1080 10998
+ 1080 51
+ 1 11000
+ 939 51
+ 5 11002
= 11003 8
+ 939 1
+ 1 939
= 11005 11006
spec 15 1080 1450
spec 11007 51 11008
refl 11001
law 11010
subst 11004 11000 10992 11009 11011
+ 10663 1
+ 5 11005
= 11013 11014
spec 22 1080 9491
spec 11015 51 11016
subst 10991 11001 10993 11012 11017
subst 10991 10993 10661 10999 11018
s 10660
= 1 10990
+ 10660 0
s 11022
+ 10663 0
s 11024
= 11025 193
add0 10660
law 11027
refl 11023
law 11029
subst 11026 11022 10660 11028 11030
addS 10660 0
law 11032
subst 10991 11023 11020 11031 11033
refl 10989
law 11035
subst 11021 10989 11020 11034 11036
= 723 193
= 625 1
* 4447 1
* 4503 5
= 11041 1
+ 55 311
+ 218 3721
= 11044 1
+ 1 311
+ 5 3721
= 11047 8
refl 11046
law 11049
subst 11048 311 1080 4382 11050
+ 1 3721
= 11044 11052
refl 11043
law 11054
subst 11053 55 1 10092 11055
subst 11045 11046 10660 11051 11056
* 4503 1
+ 55 3646
= 11058 11059
spec 9710 112 9711
spec 11060 1 11061
subst 11042 11043 10660 11057 11062
= 625 64
refl 361
law 11065
subst 11064 356 4447 10539 11066
subst 11039 11040 10660 11063 11067
refl 501
law 11069
subst 11038 361 10660 11068 11070
subst 10988 11020 10989 11037 11071
subst 10988 10989 10661 11019 11072
refl 503
law 11074
subst 10987 501 10661 11073 11075
subst 10659 10980 10662 10985 11076
subst 10659 10662 10591 10979 11077
refl 504
law 11079
subst 10658 503 10591 11078 11080
subst 10160 10592 10172 10657 11081
subst 10160 10172 508 10587 11082
gen 11083
gen 11084
gen 11085
gen 11086
mp 513 10156 11087
intro 11088
imp 480 8916
all 11090
imp 11091 89
all 11092
imp 11093 89
imp 204 11094
all 11095
spec 11095 1 1450
spec 92 1 1450
mp 92 11097 11098
intro 11099
imp 360 8916
all 11101
imp 11102 89
all 11103
imp 11104 89
imp 436 11105
imp 11095 11106
all 11107
= 7 0
imp 11109 89
all 11110
imp 11111 89
imp 11112 491
all 11113
imp 11114 89
all 11115
imp 11116 89
imp 97 11117
ind 11095
* 6 112
s 11120
* 11121 1
* 238 0
s 11123
= 11122 11124
imp 11125 89
all 11126
imp 11127 89
imp 11112 11128
all 11129
spec 11115 0 1450
spec 181 1 1450
imp 97 186
imp 236 11133
imp 108 5275
imp 1359 11135
all 11136
spec 125 193 1450
spec 11137 0 11138
spec 11134 1 11139
mp 11112 11140 1450
mp 97 11141 2257
mp 180 11132 11142
intro 11143
dne 11144
intro 11145
gen 11146
mp 11130 11131 11147
intro 11148
intro 11149
mp 11118 11119 11150
spec 8114 5 8115
mp 102 11152 8117
mp 436 11153 1450
mp 204 1450 11154
= 7 618
imp 11156 89
all 11157
imp 11158 89
* 7616 17
s 11160
= 8926 11161
imp 11162 89
all 11163
imp 11164 89
imp 11159 11165
all 11166
imp 11167 89
all 11168
imp 11169 89
* 441 5
= 11171 9122
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
* 571 5
= 11178 9133
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 8907 11185
imp 2034 11186
imp 7614 11187
imp 1263 11188
imp 1596 7660
imp 302 11190
all 11191
* 742 5
s 9158
= 11193 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 436 11201
imp 2099 11202
imp 11192 11203
imp 1652 11204
all 11205
= 59 747
imp 11207 89
all 11208
imp 11209 89
imp 421 11210
imp 302 11211
all 11212
* 775 5
* 6898 1
s 11215
= 11214 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 436 11223
imp 432 11224
imp 11213 11225
imp 1769 11226
all 11227
all 11228
spec 457 112 1450
spec 11229 17 11230
spec 11206 17 11231
spec 11189 5 11232
mp 417 11233 1450
mp 428 11234 1450
mp 1972 11235 2178
mp 797 11236 1450
= 7 620
imp 11238 89
all 11239
imp 11240 89
* 9263 17
s 11242
= 9291 11243
imp 11244 89
all 11245
imp 11246 89
imp 11241 11247
all 11248
imp 11249 89
all 11250
imp 11251 89
= 7 846
imp 11253 89
all 11254
imp 11255 89
* 7864 1
* 7895 17
s 11258
= 11257 11259
imp 11260 89
all 11261
imp 11262 89
imp 11256 11263
all 11264
imp 11265 89
all 11266
imp 11267 89
* 127 11243
+ 11269 17
* 9263 11270
s 11271
= 9291 11272
imp 11273 89
all 11274
imp 11275 89
imp 11241 11276
all 11277
* 17 9122
+ 11279 1
spec 11266 11280 1450
* 775 1
= 11282 5
imp 11283 89
all 11284
imp 11285 89
s 9368
* 8975 11287
* 112 11287
+ 11289 5
* 7616 11290
s 11291
= 1 11272
* 9263 1
s 11294
* 127 11295
+ 11296 1
* 9263 11297
s 11298
* 9265 11295
= 11299 11300
* 7895 1
s 11302
* 5 11303
+ 11304 1
* 7895 11305
s 11306
* 7895 5
s 11308
* 11309 11303
= 11307 11310
all 11311
spec 468 7616 1450
spec 11312 112 11313
spec 11301 5 11314
refl 11292
law 11316
subst 11293 11292 11288 11315 11317
= 1 127
imp 11319 89
* 9265 11243
= 9291 11321
imp 11322 89
all 11323
imp 11324 89
* 7895 252
s 11326
= 11282 11327
imp 11328 89
all 11329
imp 11330 89
* 11327 5
= 11282 11332
imp 11333 89
all 11334
imp 11335 89
imp 11331 11336
= 9215 17
imp 11338 89
all 11339
imp 11340 89
= 9215 69
imp 11342 89
all 11343
imp 11344 89
imp 11341 11345
all 11346
* 193 569
s 11348
spec 322 11349 1450
spec 11347 8975 11350
spec 11337 11287 11351
= 7 252
imp 11353 89
all 11354
imp 11355 89
= 11257 11327
imp 11357 89
all 11358
imp 11359 89
imp 2515 11360
spec 11361 1 1450
spec 209 127 8859
spec 325 1 1450
spec 324 127 11364
mp 11241 11365 1450
mp 1333 11363 11366
mp 11320 11367 1450
mp 11356 11362 11368
mp 9295 11352 11369
mp 11325 1450 11370
intro 11371
* 7895 112
s 11373
* 11327 11374
= 11257 11375
imp 11376 89
all 11377
imp 11378 89
subst 2527 1 127 1450 2602
* 846 747
s 11381
* 11382 1
= 11383 5
imp 11384 89
all 11385
imp 11386 89
* 11287 8975
= 1 11321
* 9265 1
* 1 9265
= 11390 11391
spec 66 8975 1450
spec 11392 11287 11393
refl 11288
law 11395
subst 11389 11288 11388 11394 11396
* 6868 1
= 11398 11243
imp 11399 89
all 11400
imp 11401 89
= 11383 11374
imp 11403 89
all 11404
imp 11405 89
* 11374 5
= 11383 11407
imp 11408 89
all 11409
imp 11410 89
imp 11406 11411
* 1677 780
s 11413
* 11414 1
= 11415 17
imp 11416 89
all 11417
imp 11418 89
= 11415 69
imp 11420 89
all 11421
imp 11422 89
imp 11419 11423
all 11424
spec 322 6839 1450
spec 11425 11287 11426
spec 11412 8975 11427
* 6839 17
= 11429 11287
spec 11400 17 1450
mp 11430 11431 1450
intro 11432
mp 11402 11428 11433
subst 11387 11388 11288 11397 11434
subst 11379 127 1 11380 11435
mp 11325 1450 11436
intro 11437
mp 11320 11372 11438
intro 11439
dne 11440
subst 11286 11288 11292 11318 11441
intro 11442
gen 11443
mp 11278 11281 11444
intro 11445
mp 11268 1450 11446
intro 11447
gen 11448
mp 11174 1450 11449
intro 11450
dne 11451
mp 11252 1450 11452
intro 11453
gen 11454
mp 11177 11237 11455
intro 11456
dne 11457
mp 11170 1450 11458
intro 11459
gen 11460
mp 11093 11155 11461
intro 11462
dne 11463
intro 11464
intro 11465
gen 11466
mp 11108 11151 11467
mp 11096 11100 11468
intro 11469
intro 11470
gen 11471
gen 11472
mp 500 11089 11473
intro 11474
s 148
* 17 11476
+ 11477 5
* 112 11478
s 11479
= 11480 1
* 17 17
* 5 11482
* 1 11483
+ 5806 10184
+ 11484 11485
+ 51 11486
s 406
* 11488 11476
= 1 11489
= 11489 1
+ 51 10184
+ 51 5806
* 11492 11493
+ 51 10162
+ 51 1424
* 11495 11496
= 11497 1
+ 11484 10184
+ 11493 11499
* 5 10165
+ 11501 10162
+ 11496 11502
= 11503 1
+ 5806 11499
+ 51 11505
+ 1424 11502
+ 51 11507
= 11508 289
+ 11501 1
+ 1424 11510
+ 1424 1
+ 11501 11512
= 11511 11513
+ 5975 8
+ 5975 1
+ 5 11516
= 11515 11517
all 11518
spec 34 5806 1450
spec 11519 11484 11520
spec 11514 10184 11521
refl 11506
law 11523
subst 11509 11505 11486 11522 11524
+ 11496 1
+ 51 11512
= 11526 11527
+ 9706 1
= 11529 10995
all 11530
spec 23 51 1450
spec 11531 5806 11532
spec 11528 11499 11533
subst 11504 11506 11487 11525 11534
* 51 11493
* 10184 11493
+ 11536 11537
* 51 11496
* 10162 11496
+ 11539 11540
= 11541 1
+ 11493 11537
+ 11496 11540
= 11544 11526
= 11540 1
+ 10184 11484
+ 10162 1
+ 1 10162
= 11548 11549
spec 15 10184 1450
spec 11550 11484 11551
* 10184 5806
+ 10469 11553
* 10162 51
* 10162 1424
+ 11555 11556
= 11557 1
+ 10184 11553
+ 10162 11556
= 11560 11548
= 11556 1
* 1 11482
* 5 11563
* 5 10164
* 17 11565
= 11566 1
* 64 11482
spec 10478 11482 10479
* 59 11482
* 69 10164
* 1 10164
= 11571 11572
= 70 5806
spec 66 5 1450
spec 11574 1 11575
refl 11570
law 11577
subst 11573 59 64 11576 11578
= 1 11571
* 148 1
* 112 59
= 11581 11582
all 11583
spec 86 5 1450
spec 11584 1 11585
spec 84 11482 11586
subst 11580 11570 11564 11587 11578
subst 11567 11570 11568 11579 11588
subst 11567 11568 11484 11569 11589
* 17 5806
* 5 11591
* 112 1424
* 17 11593
= 11594 70
= 11593 1
* 5806 17
* 1424 1
* 5 311
= 11598 11599
spec 85 17 4376
spec 11600 17 11601
* 70 17
* 148 112
= 11604 1080
= 311 1080
spec 66 17 1450
spec 11606 1 11607
refl 11603
law 11609
subst 11605 70 5806 11608 11610
= 1 11604
spec 10408 1 10409
spec 11583 17 11613
subst 11612 11603 11591 11614 11610
subst 11596 11603 11597 11611 11615
subst 11596 11597 11563 11602 11616
refl 11592
law 11618
subst 11595 11591 11563 11617 11619
* 17 311
= 10496 11621
spec 11584 17 11585
spec 11622 5806 11623
subst 11562 11592 11564 11620 11624
subst 11562 11564 11484 11590 11625
refl 11559
law 11627
subst 11561 11553 11484 11626 11628
+ 1 11556
= 11557 11630
spec 53 10184 1450
refl 11554
law 11633
subst 11631 10469 10184 11632 11634
subst 11558 11559 11547 11629 11635
* 10162 289
+ 11555 10496
= 11637 11638
* 10186 8
* 10186 5
+ 11641 10405
= 11640 11642
all 11643
spec 74 10184 1450
spec 11644 51 11645
spec 11639 5806 11646
subst 11546 11554 11547 11636 11647
subst 11546 11547 11499 11552 11648
refl 11543
law 11650
subst 11545 11537 11499 11649 11651
+ 1 11540
= 11541 11653
= 11539 1
* 51 51
* 51 5806
+ 11656 11657
* 51 1424
+ 11656 11659
= 11660 1
+ 51 11657
+ 51 11659
= 11663 289
spec 56 5806 1450
refl 11662
law 11666
subst 11664 11657 5806 11665 11667
+ 1 11659
= 11660 11669
spec 56 51 1450
refl 11658
law 11672
subst 11670 11656 51 11671 11673
subst 11661 11662 11493 11668 11674
* 51 289
+ 11656 55
= 11676 11677
spec 10964 51 10965
spec 11678 5806 11679
subst 11655 11658 11493 11675 11680
refl 11538
law 11682
subst 11654 11536 11493 11681 11683
subst 11542 11543 11500 11652 11684
* 11495 1
+ 55 10496
= 11686 11687
spec 9710 10184 9711
spec 11688 11493 11689
subst 11498 11538 11500 11685 11690
subst 11498 11500 11487 11535 11691
* 11492 459
* 11495 11476
= 11694 11686
= 11476 1
+ 5806 51
+ 1 1424
= 11512 11698
spec 15 5806 1450
spec 11699 51 11700
s 5806
+ 1424 51
= 1 11703
= 11703 1
+ 5806 0
s 11706
+ 1424 0
s 11708
= 11709 193
add0 5806
law 11711
refl 11707
law 11713
subst 11710 11706 5806 11712 11714
addS 5806 0
law 11716
subst 11705 11707 11702 11715 11717
refl 11697
law 11719
subst 11704 11697 11702 11718 11720
= 11476 193
refl 459
law 11723
subst 11722 70 5806 11608 11724
subst 11696 11702 11697 11721 11725
subst 11696 11697 11493 11701 11726
refl 11693
law 11728
subst 11695 459 11493 11727 11729
* 1 11476
= 11489 11731
= 11488 1
+ 10184 51
spec 11550 51 11551
s 10184
+ 10162 51
= 1 11737
= 11737 1
+ 10184 0
s 11740
+ 10162 0
s 11742
= 11743 193
add0 10184
law 11745
refl 11741
law 11747
subst 11744 11740 10184 11746 11748
addS 10184 0
law 11750
subst 11739 11741 11736 11749 11751
refl 11734
law 11753
subst 11738 11734 11736 11752 11754
= 11488 193
spec 11606 5 11607
refl 464
law 11758
subst 11756 69 10184 11757 11759
subst 11733 11736 11734 11755 11760
subst 11733 11734 11492 11735 11761
refl 465
law 11763
subst 11732 464 11492 11762 11764
subst 11491 11693 11494 11730 11765
subst 11491 11494 11487 11692 11766
subst 11490 465 11487 11767 11764
+ 11486 51
+ 1424 10162
+ 11501 11770
+ 11771 51
= 11772 1
+ 51 11485
+ 11484 11774
+ 11501 289
+ 51 11510
= 11776 11777
* 17 10189
+ 11779 8
+ 11779 1
+ 5 11781
= 11780 11782
all 11783
spec 34 11484 1450
spec 11784 51 11785
spec 11778 11485 11786
+ 11485 51
+ 11484 11788
+ 11770 51
+ 11501 11790
= 11791 11510
= 11790 1
+ 5806 11492
+ 1424 289
= 11795 11527
spec 11519 51 11520
spec 11796 10184 11797
+ 5806 11734
+ 1424 11737
= 11800 11512
refl 11799
law 11802
subst 11801 11734 11492 11735 11803
+ 11770 1
+ 1424 11548
= 11805 11806
+ 5975 5
+ 11808 1
= 11809 11515
all 11810
spec 23 5806 1450
spec 11811 10184 11812
spec 11807 51 11813
subst 11793 11799 11794 11804 11814
subst 11793 11794 11774 11798 11815
refl 11789
law 11817
subst 11792 11788 11774 11816 11818
+ 11771 1
+ 11501 11805
= 11820 11821
+ 11779 5
+ 11823 1
= 11824 11780
all 11825
spec 23 11484 1450
spec 11826 11485 11827
spec 11822 51 11828
subst 11773 11789 11775 11819 11829
subst 11773 11775 11487 11787 11830
s 11486
= 1 11772
+ 11486 0
s 11834
+ 11771 0
s 11836
= 11837 193
add0 11486
law 11839
refl 11835
law 11841
subst 11838 11834 11486 11840 11842
addS 11486 0
law 11844
subst 11773 11835 11832 11843 11845
refl 11769
law 11847
subst 11833 11769 11832 11846 11848
= 11480 193
= 11479 1
* 1 10184
+ 11852 5
+ 1 11853
* 17 11854
* 5 10162
+ 11856 17
+ 5 11857
* 112 11858
= 11859 1
* 17 11853
+ 70 11861
* 112 11857
+ 148 11863
= 11864 1
+ 5806 11861
+ 1424 11863
= 11867 11512
= 11863 1
* 17 11852
+ 11870 69
* 112 11856
+ 11872 406
= 11873 1
+ 11484 69
+ 11501 406
= 11876 11510
refl 11875
law 11878
subst 11877 69 10184 11757 11879
+ 1 406
= 11873 11881
= 11872 1
* 17 10184
* 1 11884
* 5 10858
= 11886 59
= 10858 1
* 10184 17
spec 11622 17 11623
* 69 17
= 10864 1080
refl 11891
law 11893
subst 11892 69 10184 11757 11894
= 1 10864
* 406 1
* 112 70
= 11897 11898
spec 10408 5 10409
spec 11899 17 11900
subst 11896 11891 11884 11901 11894
subst 11888 11891 11889 11895 11902
subst 11888 11889 11483 11890 11903
refl 11885
law 11905
subst 11887 11884 11483 11904 11906
* 5806 10184
spec 11600 10184 11601
* 70 10184
* 148 10162
= 11911 10163
refl 11910
law 11913
subst 11912 70 5806 11608 11914
= 1 11911
spec 11583 10184 11613
subst 11916 11910 11870 11917 11914
subst 11883 11910 11908 11915 11918
subst 11883 11908 11885 11909 11919
subst 11883 11885 11484 11907 11920
refl 11871
law 11922
subst 11882 11870 11484 11921 11923
subst 11874 11875 11499 11880 11924
+ 11856 1
* 112 11926
+ 11872 311
= 11927 11928
spec 10378 11852 10379
spec 11929 5 11930
subst 11869 11871 11499 11925 11931
refl 11866
law 11933
subst 11868 11861 11499 11932 11934
+ 1 11863
= 11864 11936
refl 11862
law 11938
subst 11937 70 5806 11608 11939
subst 11865 11866 11505 11935 11940
spec 10378 1 10379
spec 9558 11853 11942
subst 11860 11862 11505 11941 11943
subst 11860 11505 11486 11522 11944
= 11479 311
= 11478 1
+ 11853 1
+ 11857 5
= 11949 1
+ 11852 13
+ 11856 8
+ 5 11926
= 11952 11953
* 17 10186
+ 11955 8
+ 11955 1
+ 5 11957
= 11956 11958
all 11959
spec 34 11852 1450
spec 11960 1 11961
spec 11954 5 11962
+ 11852 8
+ 11856 18
= 11965 11926
refl 11964
law 11967
subst 11966 8 13 9748 11968
+ 11857 1
+ 11856 25
= 11970 11971
+ 11955 5
+ 11973 1
= 11974 11956
all 11975
spec 23 11852 1450
spec 11976 5 11977
spec 11972 1 11978
subst 11950 11964 11951 11969 11979
subst 11950 11951 11854 11963 11980
= 11478 13
= 11477 1
* 5 11493
* 17 11496
= 11985 1
+ 5 11852
spec 8885 11852 8886
* 5 5806
+ 9542 11989
* 17 1424
+ 9545 11991
= 11992 1
+ 5 11989
+ 17 11991
= 11995 25
= 11991 1
* 64 17
spec 10478 17 10479
* 59 17
* 69 112
= 12001 1080
refl 12000
law 12003
subst 12002 59 64 11576 12004
= 1 12001
spec 84 17 11586
subst 12006 12000 11989 12007 12004
subst 11997 12000 11998 12005 12008
subst 11997 11998 11852 11999 12009
refl 11994
law 12011
subst 11996 11989 11852 12010 12012
+ 1 11991
= 11992 12014
refl 11990
law 12016
subst 12015 9542 5 4187 12017
subst 11993 11994 11987 12013 12018
spec 9574 5806 9575
subst 11986 11990 11987 12019 12020
subst 11986 11987 11853 11988 12021
= 11477 70
refl 460
law 12024
subst 12023 459 11493 11727 12025
subst 11983 11984 11853 12022 12026
refl 461
law 12028
subst 11982 460 11853 12027 12029
subst 11947 11948 11854 11981 12030
refl 462
law 12032
subst 11946 461 11854 12031 12033
subst 11851 11855 11486 11945 12034
refl 463
law 12036
subst 11850 462 11486 12035 12037
subst 11481 11832 11769 11849 12038
subst 11481 11769 11487 11831 12039
subst 11481 11487 465 11768 12040
gen 12041
gen 12042
gen 12043
mp 469 11475 12044
intro 12045
* 6217 5
* 6839 1
s 12048
= 12047 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
= 58 252
imp 12057 89
all 12058
spec 7613 193 1450
spec 293 1 1450
mp 293 12060 12061
imp 692 186
imp 7464 12063
spec 11137 17 11138
spec 12064 112 12065
+ 193 5
= 12067 17
spec 478 5 1450
+ 6 17
= 12070 1
+ 51 13
+ 168 5
= 1 12073
= 12073 1
+ 4445 5
= 12076 1
+ 51 18
= 12078 289
refl 10995
law 12080
subst 12079 8 13 9748 12081
+ 4445 1
+ 51 25
= 12083 12084
spec 11531 5 11532
spec 12085 1 12086
subst 12077 10995 12072 12082 12087
= 12073 13
= 168 1
+ 5 51
spec 8885 51 8886
= 1 4473
= 4473 1
+ 5 0
s 12095
= 4481 193
add0 5
law 12098
refl 12096
law 12100
subst 12097 12095 5 12099 12101
addS 5 0
law 12103
subst 12094 12096 6 12102 12104
refl 12091
law 12106
subst 12093 12091 6 12105 12107
subst 12090 12091 9706 12092 12108
refl 7
law 12110
subst 12089 6 9706 12109 12111
subst 12075 11529 12072 12088 12112
subst 12074 7 12072 12113 12111
+ 289 5
spec 11531 1 11532
spec 11530 5 12116
= 12070 42
= 6 1
+ 1 51
spec 15 1 1450
spec 14 51 12121
= 1 12091
= 12091 1
+ 1 0
s 12125
= 12096 193
add0 1
law 12128
refl 12126
law 12130
subst 12127 12125 1 12129 12131
addS 1 0
law 12133
subst 12124 12126 193 12132 12134
refl 12120
law 12136
subst 12123 12120 193 12135 12137
subst 12119 12120 289 12122 12138
refl 12067
law 12140
subst 12118 193 289 12139 12141
subst 12071 12115 12072 12117 12142
subst 12071 12072 7 12114 12143
subst 12071 7 17 1450 12144
mp 12068 12069 12145
intro 12146
mp 480 12066 12147
mp 2402 12148 1450
mp 8907 12062 12149
* 7754 5
s 11398
= 12151 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
* 6217 1
* 6216 6216
* 6216 12161
s 12162
= 12160 12163
imp 12164 89
all 12165
= 289 6216
imp 12167 89
all 12168
imp 12169 89
spec 404 437 1450
= 289 625
imp 12172 89
all 12173
imp 12174 89
imp 302 12175
imp 9069 12176
spec 309 168 1450
spec 12177 252 12178
mp 9065 12179 9100
mp 1652 12180 1450
mp 12170 12171 12181
* 620 747
s 12183
* 12184 5
s 11383
= 12185 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
* 618 17
* 618 7753
* 12194 12195
+ 12196 5
* 7754 12197
= 12198 12152
imp 12199 89
all 12200
imp 12201 89
* 356 6216
* 2562 12203
+ 12204 1
spec 12191 12205 1450
* 6217 12205
* 6839 12204
s 12208
= 12207 12209
spec 12200 12204 1450
= 12198 1
* 6217 12204
+ 12213 12160
* 7754 12196
+ 12215 12151
= 12216 1
+ 12213 12163
* 7753 7753
* 7753 12219
s 12220
+ 12215 12221
= 12222 1
* 570 12204
s 12224
+ 12213 12225
* 6777 12196
s 12227
+ 12215 12228
= 12229 1
+ 6217 570
* 12231 12204
s 12232
+ 7754 6777
* 12234 12196
s 12235
* 1 12196
s 12237
= 12236 12238
= 1 6868
= 6868 1
+ 356 168
* 12242 569
s 12243
+ 618 356
* 12245 576
s 12246
= 12247 1
+ 6216 570
s 12249
= 1 12234
+ 7754 1
+ 7753 1
s 12253
= 12252 12254
spec 11 6216 1450
spec 12255 570 12256
refl 12231
law 12258
subst 12251 12231 12250 12257 12259
= 12247 193
* 12245 1
+ 628 361
= 12262 12263
+ 620 5
* 12265 1
+ 8343 59
= 12266 12267
all 12268
spec 80 356 1450
spec 12269 168 12270
spec 12264 569 12271
refl 12244
law 12273
subst 12261 12243 12249 12272 12274
subst 12248 12250 12231 12260 12275
s 4269
= 6868 12277
+ 356 17
s 12279
= 1 12245
addS 356 17
law 12282
refl 12242
law 12284
subst 12281 12242 12280 12283 12285
= 620 193
+ 618 112
= 1 12288
refl 12279
law 12290
subst 12289 12279 127 1450 12291
refl 618
law 12293
subst 12287 127 12279 12292 12294
subst 9717 12280 12242 12286 12295
refl 6839
law 12297
subst 12278 618 12242 12296 12298
subst 12241 12244 12231 12276 12299
subst 12240 6839 12231 12300 12298
refl 12233
law 12302
subst 12239 12231 6839 12301 12303
+ 12213 12224
s 12305
+ 12215 12227
s 12307
= 12308 193
= 1 12235
* 12234 1
* 7754 1
* 6777 1
+ 12312 12313
= 12311 12314
+ 12184 5
* 12316 1
* 12184 1
+ 12318 59
= 12317 12319
all 12320
spec 80 6217 1450
spec 12321 570 12322
spec 12315 12204 12323
refl 12232
law 12325
subst 12310 12232 12305 12324 12326
refl 12306
law 12328
subst 12309 12305 12232 12327 12329
addS 12213 12224
law 12331
subst 12230 12306 12233 12330 12332
subst 12230 12233 12209 12304 12333
+ 12215 193
= 12222 12335
= 1 12227
= 12227 1
* 168 2562
* 569 12203
* 12339 12340
* 576 12195
* 1 12342
= 12343 12220
* 356 12194
= 1 12345
= 12345 1
* 168 5
* 356 12348
* 356 17
* 618 12350
= 12351 628
refl 12349
law 12353
subst 12352 12348 569 1450 12354
+ 11856 1424
+ 10184 12356
+ 5 12357
= 1 12351
= 12351 1
+ 5 10184
* 4447 12361
* 4503 10167
= 12363 1
+ 12361 12356
+ 10167 1
+ 17 11548
= 12366 12367
spec 9449 10184 9450
spec 12368 12356 12369
* 51 12361
* 112 12361
+ 12371 12372
* 51 10167
* 127 10167
+ 12374 12375
= 12376 1
+ 12361 12372
+ 10167 12375
= 12379 12366
= 12375 1
+ 1424 11856
+ 1 5975
= 11516 12383
spec 15 1424 1450
spec 12384 11856 12385
* 112 10184
+ 148 12387
* 127 10162
+ 146 12389
= 12390 1
+ 1424 12387
+ 5975 12389
= 12393 11516
= 12389 1
* 5 406
* 17 4108
= 12397 70
refl 12396
law 12399
subst 12398 406 10162 10565 12400
* 1424 17
* 5975 1
* 17 3646
= 12403 12404
spec 11584 112 11585
spec 12405 17 12406
* 148 17
* 146 112
= 12409 1080
refl 12408
law 12411
subst 12410 148 1424 10893 12412
= 1 12409
* 146 1
* 127 70
= 12415 12416
spec 4394 5 4395
spec 12417 17 12418
subst 12414 12408 12387 12419 12412
subst 12395 12408 12402 12413 12420
subst 12395 12402 12396 12407 12421
subst 12395 12396 11856 12401 12422
refl 12392
law 12424
subst 12394 12387 11856 12423 12425
+ 1 12389
= 12390 12427
refl 12388
law 12429
subst 12428 148 1424 10893 12430
subst 12391 12392 12382 12426 12431
* 127 25
+ 146 3646
= 12433 12434
* 252 8
+ 4390 3651
= 12436 12437
all 12438
spec 74 112 1450
spec 12439 5 12440
spec 12435 10184 12441
subst 12381 12388 12382 12432 12442
subst 12381 12382 12356 12386 12443
refl 12378
law 12445
subst 12380 12372 12356 12444 12446
+ 1 12375
= 12376 12448
= 12374 1
* 51 10184
+ 218 12451
+ 5164 10939
= 12453 1
+ 5 12451
+ 17 10939
= 12456 25
spec 56 10184 1450
refl 12455
law 12459
subst 12457 12451 10184 12458 12460
+ 1 10939
= 12453 12462
refl 12452
law 12464
subst 12463 218 5 10953 12465
subst 12454 12455 12361 12461 12466
spec 10960 10184 10966
subst 12450 12452 12361 12467 12468
refl 12373
law 12470
subst 12449 12371 12361 12469 12471
subst 12377 12378 12365 12447 12472
spec 11060 12361 11061
subst 12364 12373 12365 12473 12474
subst 12364 12365 12358 12370 12475
* 4447 12348
* 4503 12350
= 12478 11058
= 12350 1
* 4445 5
* 4447 17
= 12482 1
+ 218 69
+ 5164 406
= 12485 1
+ 5 69
+ 17 406
= 12488 25
refl 12487
law 12490
subst 12489 69 10184 11757 12491
= 12485 11881
refl 12484
law 12494
subst 12493 218 5 10953 12495
subst 12486 12487 12361 12492 12496
= 11040 11043
spec 9710 17 9711
spec 12498 5 12499
subst 12483 12484 12361 12497 12500
= 12350 5806
refl 12348
law 12503
subst 12502 168 4445 4493 12504
subst 12480 12481 12361 12501 12505
refl 12477
law 12507
subst 12479 12348 12361 12506 12508
* 1 12350
= 12351 12510
subst 12511 356 4447 10539 12354
subst 12360 12477 12362 12509 12512
subst 12360 12362 12358 12476 12513
subst 12359 12349 12358 12514 12354
+ 5 1424
* 4445 12516
+ 17 5975
* 4447 12518
= 12519 1
+ 10184 11856
+ 12516 12521
+ 10162 11955
+ 12518 12523
= 12524 1
+ 1424 12521
+ 5 12526
+ 5975 12523
+ 17 12528
= 12529 25
= 12528 1
+ 10184 12382
+ 5975 11955
+ 10162 12533
= 12534 11548
refl 12532
law 12536
subst 12535 12382 12356 12386 12537
+ 5975 11548
+ 10162 11516
= 12539 12540
+ 854 8
+ 854 1
+ 5 12543
= 12542 12544
all 12545
spec 34 1424 1450
spec 12546 10184 12547
spec 12541 11856 12548
subst 12531 12532 12357 12538 12549
refl 12527
law 12551
subst 12530 12526 12357 12550 12552
+ 12518 1
+ 17 11516
= 12554 12555
spec 9449 1424 9450
spec 12556 12521 12557
subst 12525 12527 12358 12553 12558
* 51 12516
* 17 12516
+ 12560 12561
* 51 12518
* 112 12518
+ 12563 12564
= 12565 1
+ 12516 12561
+ 12518 12564
= 12568 12554
= 12564 1
+ 69 11991
* 112 5975
+ 406 12572
= 12573 1
+ 10184 11991
+ 10162 12572
= 12576 11548
= 12572 1
* 10184 112
spec 11622 112 11623
* 406 127
= 12581 3569
refl 12001
law 12583
subst 12582 69 10184 11757 12584
= 1 12581
spec 11899 112 11900
subst 12586 12001 11991 12587 12584
subst 12578 12001 12579 12585 12588
subst 12578 12579 11856 12580 12589
refl 12575
law 12591
subst 12577 11991 11856 12590 12592
+ 1 12572
= 12573 12594
refl 12571
law 12596
subst 12595 69 10184 11757 12597
subst 12574 12575 12521 12593 12598
* 112 25
+ 406 311
= 12600 12601
spec 10378 5 10379
spec 12602 1424 12603
subst 12570 12571 12521 12599 12604
refl 12567
law 12606
subst 12569 12561 12521 12605 12607
+ 1 12564
= 12565 12609
= 12563 1
+ 218 11659
* 51 5975
+ 5164 12613
= 12614 1
+ 5 11659
+ 17 12613
= 12617 25
spec 56 1424 1450
refl 12616
law 12620
subst 12618 11659 1424 12619 12621
+ 1 12613
= 12614 12623
refl 12612
law 12625
subst 12624 218 5 10953 12626
subst 12615 12616 12516 12622 12627
spec 10960 1424 10966
subst 12611 12612 12516 12628 12629
refl 12562
law 12631
subst 12610 12560 12516 12630 12632
subst 12566 12567 12522 12608 12633
spec 12498 12516 12499
subst 12520 12562 12522 12634 12635
subst 12520 12522 12358 12559 12636
* 4445 2562
* 4447 12194
= 12639 11040
= 12194 1
* 4447 5
* 4503 17
= 12643 1
+ 218 148
+ 5164 146
= 12646 1
+ 5 148
+ 17 146
= 12649 25
refl 12648
law 12651
subst 12650 148 1424 10893 12652
+ 1 146
= 12646 12654
refl 12645
law 12656
subst 12655 218 5 10953 12657
subst 12647 12648 12516 12653 12658
spec 11060 5 11061
subst 12644 12645 12516 12659 12660
= 12194 5806
refl 2562
law 12663
subst 12662 356 4447 10539 12664
subst 12641 12642 12516 12661 12665
refl 12638
law 12667
subst 12640 2562 12516 12666 12668
* 1 12194
= 12345 12670
refl 12339
law 12672
subst 12671 168 4445 4493 12673
subst 12347 12638 12517 12669 12674
subst 12347 12517 12358 12637 12675
subst 12347 12358 12349 12515 12676
subst 12347 12349 6216 12355 12677
subst 12346 12339 6216 12678 12673
* 7753 1
= 12680 12220
= 1 12342
= 12342 1
* 569 356
* 12684 6216
* 576 618
* 12686 7753
* 1 7753
= 12687 12688
* 576 1
= 12690 4269
spec 66 569 1450
spec 12691 356 12692
refl 12685
law 12694
subst 12689 12684 6216 12693 12695
= 1 12687
* 12686 1
* 576 628
= 12698 12699
* 747 5
* 12701 1
* 747 59
= 12702 12703
all 12704
spec 86 569 1450
spec 12705 356 12706
spec 12700 6216 12707
subst 12697 12685 12340 12708 12695
subst 12683 12685 12161 12696 12709
refl 12340
law 12711
subst 12682 12340 12161 12710 12712
refl 12162
law 12714
subst 12681 12161 12340 12713 12715
subst 12344 6216 12339 12679 12716
* 12194 1
* 6777 12718
* 12345 12690
= 12719 12720
* 6823 59
* 747 1
* 625 12723
= 12722 12724
all 12725
* 5078 59
* 1053 70
= 12727 12728
all 12729
all 12730
spec 412 168 1450
spec 12731 569 12732
spec 12726 2562 12733
spec 12721 12203 12734
subst 12338 12341 12162 12717 12735
refl 12224
law 12737
subst 12337 12224 12162 12736 12738
refl 12218
law 12740
subst 12336 12162 12224 12739 12741
subst 12223 12226 12209 12334 12742
+ 12215 1
= 12216 12744
refl 12214
law 12746
subst 12745 12160 12163 1450 12747
subst 12217 12218 12209 12743 12748
+ 12196 1
* 7754 12750
+ 12215 12312
= 12751 12752
* 12184 8
+ 12185 12318
= 12754 12755
all 12756
spec 74 6217 1450
spec 12757 12204 12758
spec 12753 1 12759
subst 12212 12214 12209 12749 12760
mp 12210 12211 12761
intro 12762
mp 12202 12206 12763
intro 12764
mp 12193 1450 12765
intro 12766
gen 12767
mp 12166 12182 12768
intro 12769
dne 12770
mp 12159 1450 12771
intro 12772
gen 12773
mp 12059 12150 12774
intro 12775
dne 12776
mp 12056 1450 12777
intro 12778
gen 12779
mp 435 1450 12780
intro 12781
dne 12782
intro 12783
intro 12784
intro 12785
intro 12786
gen 12787
gen 12788
gen 12789
gen 12790
mp 458 12046 12791
intro 12792
* 4108 69
= 12794 1
* 112 83
* 112 69
* 127 12797
= 12798 1
* 112 10477
* 146 148
= 1 12801
spec 12417 70 12418
refl 408
law 12804
subst 12802 408 12800 12803 12805
= 12798 3646
= 12797 1
* 17 148
= 1 12809
= 12809 1
= 12809 70
refl 10477
law 12813
subst 12812 70 5806 11608 12814
subst 12811 11989 11852 12010 12815
subst 12810 10477 11852 12816 12814
* 17 64
= 12387 1
* 1 69
= 12396 59
refl 12820
law 12822
subst 12821 69 10184 11757 12823
* 5806 5
spec 11600 5 11601
* 70 5
= 12408 5806
refl 12827
law 12829
subst 12828 70 5806 11608 12830
= 1 12408
spec 11583 5 11613
subst 12832 12827 12818 12833 12830
subst 12819 12827 12825 12831 12834
subst 12819 12825 12820 12826 12835
subst 12819 12820 11852 12824 12836
= 12797 311
refl 83
law 12839
subst 12838 59 64 11576 12840
subst 12808 12818 11852 12837 12841
subst 12808 11852 10477 12817 12842
refl 12796
law 12844
subst 12807 83 10477 12843 12845
subst 12799 12800 408 12806 12846
spec 10873 59 10874
subst 12795 12796 408 12847 12848
gen 12849
gen 12850
gen 12851
gen 12852
mp 413 12793 12853
intro 12854
spec 395 1 1450
mp 302 12856 1450
* 168 1
* 17 11482
s 12859
= 12858 12860
imp 12861 89
all 12862
imp 12863 89
s 59
* 6 12865
= 12866 399
spec 12862 12865 1450
s 64
* 193 12869
* 1 1
* 1 12871
s 12872
= 12870 12873
subst 2192 5 193 1450 2255
* 6 5
s 12876
* 6458 12877
= 12878 1
+ 12871 12872
+ 12871 12880
+ 12871 12881
+ 1 12882
+ 1 12883
+ 1 12884
+ 51 12885
+ 51 12886
* 193 193
* 193 12888
s 12889
* 6 6
* 6 12891
s 12892
= 1 12893
= 12893 1
+ 12886 51
+ 397 398
+ 397 12897
+ 397 12898
+ 5 12899
+ 5 12900
+ 5 12901
+ 51 12902
+ 12903 51
= 12904 1
+ 12885 51
+ 51 12906
+ 12902 51
+ 51 12908
= 12909 289
= 12908 1
+ 51 12884
+ 1 12912
spec 10996 12884 10998
+ 12884 51
+ 1 12915
+ 12901 51
+ 5 12917
= 12918 8
= 12917 1
+ 51 12883
+ 1 12921
spec 10996 12883 10998
+ 12883 51
+ 1 12924
+ 12900 51
+ 5 12926
= 12927 8
= 12926 1
+ 51 12882
+ 1 12930
spec 10996 12882 10998
+ 12882 51
+ 1 12933
+ 12899 51
+ 5 12935
= 12936 8
= 12935 1
+ 51 12881
+ 12871 12939
+ 397 289
+ 397 1
+ 51 12942
= 12941 12943
+ 11482 8
+ 11482 1
+ 5 12946
= 12945 12947
all 12948
spec 34 12871 1450
spec 12949 51 12950
spec 12944 12881 12951
+ 12881 51
+ 12871 12953
+ 12898 51
+ 397 12955
= 12956 12942
= 12955 1
+ 51 12880
+ 12871 12959
spec 12944 12880 12951
+ 12880 51
+ 12871 12962
+ 12897 51
+ 397 12964
= 12965 12942
= 12964 1
+ 51 12872
+ 12871 12968
spec 12944 12872 12951
+ 12872 51
+ 12871 12971
+ 398 51
+ 397 12973
= 12974 12942
+ 398 1
+ 1 398
= 12976 12977
spec 15 12872 1450
spec 12978 51 12979
refl 12972
law 12981
subst 12975 12971 12968 12980 12982
+ 12897 1
+ 397 12976
= 12984 12985
+ 11482 5
+ 12987 1
= 12988 12945
all 12989
spec 23 12871 1450
spec 12990 12872 12991
spec 12986 51 12992
subst 12967 12972 12969 12983 12993
subst 12967 12969 12959 12970 12994
refl 12963
law 12996
subst 12966 12962 12959 12995 12997
+ 12898 1
+ 397 12984
= 12999 13000
spec 12990 12880 12991
spec 13001 51 13002
subst 12958 12963 12960 12998 13003
subst 12958 12960 12939 12961 13004
refl 12954
law 13006
subst 12957 12953 12939 13005 13007
+ 12899 1
+ 397 12999
= 13009 13010
spec 12990 12881 12991
spec 13011 51 13012
subst 12938 12954 12940 13008 13013
subst 12938 12940 12930 12952 13014
refl 12934
law 13016
subst 12937 12933 12930 13015 13017
+ 12900 1
+ 5 13009
= 13019 13020
spec 22 12882 9491
spec 13021 51 13022
subst 12929 12934 12931 13018 13023
subst 12929 12931 12921 12932 13024
refl 12925
law 13026
subst 12928 12924 12921 13025 13027
+ 12901 1
+ 5 13019
= 13029 13030
spec 22 12883 9491
spec 13031 51 13032
subst 12920 12925 12922 13028 13033
subst 12920 12922 12912 12923 13034
refl 12916
law 13036
subst 12919 12915 12912 13035 13037
+ 12902 1
+ 5 13029
= 13039 13040
spec 22 12884 9491
spec 13041 51 13042
subst 12911 12916 12913 13038 13043
subst 12911 12913 12886 12914 13044
refl 12907
law 13046
subst 12910 12906 12886 13045 13047
+ 12903 1
+ 51 13039
= 13049 13050
spec 11531 12885 11532
spec 13051 51 13052
subst 12905 12907 12887 13048 13053
s 12886
= 1 12904
+ 12886 0
s 13057
+ 12903 0
s 13059
= 13060 193
add0 12886
law 13062
refl 13058
law 13064
subst 13061 13057 12886 13063 13065
addS 12886 0
law 13067
subst 12905 13058 13055 13066 13068
refl 12896
law 13070
subst 13056 12896 13055 13069 13071
= 12893 193
= 12892 1
+ 1 12871
+ 1 13075
+ 51 13076
* 289 13077
+ 5 397
+ 5 13079
+ 51 13080
* 9706 13081
= 13082 1
+ 1 12881
+ 13077 13084
+ 5 12898
+ 13081 13086
= 13087 1
+ 13076 13084
+ 51 13089
+ 13080 13086
+ 51 13091
= 13092 289
= 13091 1
+ 13075 13084
+ 1 13095
+ 13079 13086
+ 5 13097
= 13098 8
= 13097 1
+ 12871 13084
+ 1 13101
+ 397 13086
+ 5 13103
= 13104 8
+ 397 8
+ 5 12942
= 13106 13107
spec 12949 1 12950
spec 13108 12881 13109
refl 13102
law 13111
subst 13105 13101 12883 13110 13112
+ 13079 1
= 13114 13107
spec 22 12871 9491
spec 13115 13084 13116
subst 13100 13102 12884 13113 13117
refl 13096
law 13119
subst 13099 13095 12884 13118 13120
+ 13080 1
+ 5 13114
= 13122 13123
spec 22 13075 9491
spec 13124 13084 13125
subst 13094 13096 12885 13121 13126
refl 13090
law 13128
subst 13093 13089 12885 13127 13129
+ 13081 1
+ 51 13122
= 13131 13132
spec 11531 13076 11532
spec 13133 13084 13134
subst 13088 13090 12886 13130 13135
* 51 13077
* 1 13077
+ 13137 13138
* 51 13081
* 5 13081
+ 13140 13141
= 13142 1
+ 13077 13138
+ 13081 13141
= 13145 13131
= 13141 1
* 1 13076
+ 52 13148
* 5 13080
+ 9542 13150
= 13151 1
+ 1 13148
+ 5 13150
= 13154 8
= 13150 1
* 1 13075
+ 12871 13157
* 5 13079
+ 397 13159
= 13160 12942
* 5 8
+ 397 59
= 13162 13163
spec 73 1 9595
spec 13164 12871 13165
refl 13158
law 13167
subst 13161 13157 12880 13166 13168
spec 13164 13075 13165
subst 13156 13158 12881 13169 13170
refl 13153
law 13172
subst 13155 13148 12881 13171 13173
+ 1 13150
= 13151 13175
refl 13149
law 13177
subst 13176 52 1 9603 13178
subst 13152 13153 13084 13174 13179
spec 9610 13076 9611
subst 13147 13149 13084 13180 13181
refl 13144
law 13183
subst 13146 13138 13084 13182 13184
+ 1 13141
= 13142 13186
= 13140 1
* 51 13076
+ 11656 13189
* 51 13080
+ 11656 13191
= 13192 1
+ 51 13189
+ 51 13191
= 13195 289
= 13191 1
* 51 13075
+ 55 13198
* 51 13079
+ 218 13200
= 13201 1
+ 1 13198
+ 5 13200
= 13204 8
= 13200 1
* 51 12871
+ 55 13207
* 51 397
+ 218 13209
= 13210 1
+ 1 13207
+ 5 13209
= 13213 8
spec 56 12871 1450
refl 13212
law 13216
subst 13214 13207 12871 13215 13217
+ 1 13209
= 13210 13219
refl 13208
law 13221
subst 13220 55 1 10092 13222
subst 13211 13212 13075 13218 13223
spec 10964 1 10965
spec 10963 12871 13225
subst 13206 13208 13075 13224 13226
refl 13203
law 13228
subst 13205 13198 13075 13227 13229
+ 1 13200
= 13201 13231
refl 13199
law 13233
subst 13232 55 1 10092 13234
subst 13202 13203 13076 13230 13235
spec 10963 13075 13225
subst 13197 13199 13076 13236 13237
refl 13194
law 13239
subst 13196 13189 13076 13238 13240
+ 1 13191
= 13192 13242
refl 13190
law 13244
subst 13243 11656 51 11671 13245
subst 13193 13194 13077 13241 13246
spec 11678 13076 11679
subst 13188 13190 13077 13247 13248
refl 13139
law 13250
subst 13187 13137 13077 13249 13251
subst 13143 13144 13085 13185 13252
spec 9710 1 9711
spec 9709 13077 13254
subst 13083 13139 13085 13253 13255
subst 13083 13085 12886 13136 13256
* 289 12888
* 9706 12891
= 13259 9707
= 12891 1
* 289 289
* 9706 9706
= 13263 1
+ 289 13075
spec 11530 13075 12116
* 1 289
+ 11676 13267
* 51 9706
* 5 9706
+ 13269 13270
= 13271 1
+ 289 13267
+ 9706 13270
= 13274 11529
= 13270 1
+ 52 12871
+ 9542 397
+ 1 397
= 13278 13279
refl 13277
law 13281
subst 13280 52 1 9603 13282
spec 9610 1 9611
subst 13276 13277 13075 13283 13284
refl 13273
law 13286
subst 13275 13267 13075 13285 13287
+ 1 13270
= 13271 13289
= 13269 1
+ 11656 218
= 13292 1
+ 51 55
+ 51 218
= 13295 289
refl 13294
law 13297
subst 13296 55 1 10092 13298
+ 1 218
= 13292 13300
refl 11677
law 13302
subst 13301 11656 51 11671 13303
subst 13293 13294 289 13299 13304
spec 11678 1 11679
subst 13291 11677 289 13305 13306
refl 13268
law 13308
subst 13290 11676 289 13307 13309
subst 13272 13273 13265 13288 13310
spec 9709 289 13254
subst 13264 13268 13265 13311 13312
subst 13264 13265 13077 13266 13313
* 289 193
* 9706 6
= 13316 9707
refl 13315
law 13318
subst 13317 193 289 12139 13319
* 1 6
= 12891 13321
refl 12888
law 13323
subst 13322 193 289 12139 13324
subst 13261 13315 13262 13320 13325
subst 13261 13262 13077 13314 13326
refl 13258
law 13328
subst 13260 12888 13077 13327 13329
* 1 12891
= 12892 13331
refl 12889
law 13333
subst 13332 193 289 12139 13334
subst 13074 13258 13078 13330 13335
subst 13074 13078 12886 13257 13336
refl 12890
law 13338
subst 13073 12889 12886 13337 13339
subst 12895 13055 12896 13072 13340
subst 12895 12896 12887 13054 13341
subst 12894 12890 12887 13342 13339
+ 51 289
+ 51 13075
* 13344 13345
+ 51 9706
+ 51 13079
* 13347 13348
= 13349 1
+ 1 13084
+ 51 13351
+ 13345 13352
+ 5 13086
+ 51 13354
+ 13348 13355
= 13356 1
+ 13075 13352
+ 51 13358
+ 13079 13355
+ 51 13360
= 13361 289
= 13360 1
+ 12871 13352
+ 1 13364
+ 397 13355
+ 5 13366
= 13367 8
= 13366 1
+ 12871 13351
+ 51 13370
+ 397 13354
+ 51 13372
= 13373 289
= 13372 1
spec 13108 13084 13109
subst 13375 13102 12884 13113 13376
refl 13371
law 13378
subst 13374 13370 12884 13377 13379
spec 12944 13351 12951
subst 13369 13371 12912 13380 13381
refl 13365
law 13383
subst 13368 13364 12912 13382 13384
spec 13115 13352 13116
subst 13363 13365 12913 13385 13386
subst 13363 12913 12886 12914 13387
refl 13359
law 13389
subst 13362 13358 12886 13388 13390
+ 13348 1
+ 51 13114
= 13392 13393
spec 11531 13075 11532
spec 13394 13352 13395
subst 13357 13359 12887 13391 13396
* 51 13345
* 289 13345
+ 13398 13399
* 51 13348
* 9706 13348
+ 13401 13402
= 13403 1
+ 13345 13399
+ 13348 13402
= 13406 13392
= 13402 1
+ 1 12880
+ 13345 13409
+ 5 12897
+ 13348 13411
= 13412 1
+ 13075 13409
+ 51 13414
+ 13079 13411
+ 51 13416
= 13417 289
= 13416 1
+ 12871 13409
+ 1 13420
+ 397 13411
+ 5 13422
= 13423 8
spec 13108 12880 13109
refl 13421
law 13426
subst 13424 13420 13084 13425 13427
spec 13115 13409 13116
subst 13419 13421 13351 13428 13429
refl 13415
law 13431
subst 13418 13414 13351 13430 13432
spec 13394 13409 13395
subst 13413 13415 13352 13433 13434
* 1 13345
+ 13398 13436
* 5 13348
+ 13401 13438
= 13439 1
+ 13345 13436
+ 13348 13438
= 13442 13392
= 13438 1
+ 52 13157
+ 9542 13159
= 13446 1
+ 1 13157
+ 5 13159
= 13449 8
refl 13448
law 13451
subst 13450 13157 12880 13166 13452
+ 1 13159
= 13446 13454
refl 13445
law 13456
subst 13455 52 1 9603 13457
subst 13447 13448 13409 13453 13458
spec 9610 13075 9611
subst 13444 13445 13409 13459 13460
refl 13441
law 13462
subst 13443 13436 13409 13461 13463
+ 1 13438
= 13439 13465
= 13401 1
+ 11656 13198
+ 11656 13200
= 13469 1
+ 51 13198
+ 51 13200
= 13472 289
refl 13471
law 13474
subst 13473 13198 13075 13227 13475
= 13469 13231
refl 13468
law 13478
subst 13477 11656 51 11671 13479
subst 13470 13471 13345 13476 13480
spec 11678 13075 11679
subst 13467 13468 13345 13481 13482
refl 13437
law 13484
subst 13466 13398 13345 13483 13485
subst 13440 13441 13410 13464 13486
spec 9709 13345 13254
subst 13408 13437 13410 13487 13488
subst 13408 13410 13352 13435 13489
refl 13405
law 13491
subst 13407 13399 13352 13490 13492
+ 1 13402
= 13403 13494
refl 13400
law 13496
subst 13495 13398 13345 13483 13497
subst 13404 13405 13353 13493 13498
* 13347 1
+ 55 9707
= 13500 13501
spec 9710 289 9711
spec 13502 13345 13503
subst 13350 13400 13353 13499 13504
subst 13350 13353 12887 13397 13505
* 193 1
s 13507
* 13344 13508
* 13347 12877
= 13510 13500
= 12877 1
+ 13075 51
+ 13079 51
= 13514 1
+ 51 12871
+ 1 13516
spec 10996 12871 10998
+ 12871 51
+ 1 13519
+ 397 51
+ 5 13521
= 13522 8
= 12942 13279
spec 15 12871 1450
spec 13524 51 13525
refl 13520
law 13527
subst 13523 13519 13516 13526 13528
spec 13115 51 13116
subst 13515 13520 13517 13529 13530
subst 13515 13517 13345 13518 13531
s 13075
= 1 13514
+ 13075 0
s 13535
+ 13079 0
s 13537
= 13538 193
add0 13075
law 13540
refl 13536
law 13542
subst 13539 13535 13075 13541 13543
addS 13075 0
law 13545
subst 13515 13536 13533 13544 13546
refl 13513
law 13548
subst 13534 13513 13533 13547 13549
= 12877 193
= 12876 1
* 289 1
* 9706 5
= 13554 1
+ 55 12871
+ 218 397
= 13557 13279
refl 13556
law 13559
subst 13558 55 1 10092 13560
spec 9709 1 13254
subst 13555 13556 13075 13561 13562
= 12876 64
refl 13507
law 13565
subst 13564 193 289 12139 13566
subst 13552 13553 13075 13563 13567
refl 13508
law 13569
subst 13551 13507 13075 13568 13570
subst 13512 13533 13513 13550 13571
subst 13512 13513 13345 13532 13572
refl 13509
law 13574
subst 13511 13508 13345 13573 13575
* 1 12877
= 12878 13577
s 193
= 6458 1
+ 289 51
+ 9706 51
= 13582 1
+ 51 12120
+ 51 12091
= 13585 289
refl 13584
law 13587
subst 13586 12120 289 12122 13588
spec 11530 51 12116
subst 13583 13584 13344 13589 13590
s 289
= 1 13582
+ 289 0
s 13594
+ 9706 0
s 13596
= 13597 193
add0 289
law 13599
refl 13595
law 13601
subst 13598 13594 289 13600 13602
addS 289 0
law 13604
subst 13583 13595 13592 13603 13605
refl 13581
law 13607
subst 13593 13581 13592 13606 13608
= 6458 193
refl 13579
law 13611
subst 13610 193 289 12139 13612
subst 13580 13592 13581 13609 13613
subst 13580 13581 13344 13591 13614
* 13579 13508
refl 13616
law 13617
subst 13578 13579 13344 13615 13618
subst 12879 13509 13346 13576 13619
subst 12879 13346 12887 13506 13620
subst 12879 12887 12890 13343 13621
subst 12874 193 5 12875 13622
mp 12867 12868 13623
intro 13624
mp 12864 1450 13625
intro 13626
gen 13627
mp 196 12857 13628
intro 13629
dne 13630
intro 13631
gen 13632
mp 405 12855 13633
intro 13634
spec 198 1 1450
mp 302 3470 1450
mp 2162 13637 3477
intro 13638
mp 192 13636 13639
intro 13640
gen 13641
mp 396 13635 13642
intro 13643
imp 383 89
all 13645
= 8135 17
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 673 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
* 193 5
spec 373 13657 1450
spec 13656 17 13658
imp 681 89
all 13660
imp 13661 89
spec 13660 1 1450
imp 8142 681
* 438 1
+ 13665 5
= 13666 569
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 5940 13671
imp 13672 89
imp 13673 5949
all 13674
= 376 576
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 242 13680
imp 13681 89
= 576 244
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 242 13687
imp 13688 89
imp 13682 13689
all 13690
all 13691
spec 387 112 1450
spec 13692 17 13693
spec 13675 5 13694
spec 13664 1 13695
mp 383 13696 1450
mp 251 13663 13697
intro 13698
mp 13662 1450 13699
intro 13700
gen 13701
mp 13646 13659 13702
intro 13703
dne 13704
gen 13705
gen 13706
gen 13707
mp 394 13644 13708
intro 13709
mp 382 1450 8281
intro 13711
dne 13712
mp 242 1450 13713
mp 380 1450 1450
intro 13715
intro 13716
mp 382 1450 13717
intro 13718
dne 13719
spec 521 1 1450
= 252 1
= 1 8294
subst 13723 376 127 1450 8305
subst 13722 376 244 8306 13724
mp 245 13721 13725
intro 13726
mp 523 1450 13727
intro 13728
gen 13729
mp 379 13720 13730
intro 13731
dne 13732
mp 248 13714 13733
intro 13734
intro 13735
gen 13736
gen 13737
gen 13738
gen 13739
mp 388 13710 13740
intro 13741
= 362 168
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 360 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 372 13752
all 13753
= 7 168
imp 13755 89
all 13756
imp 13757 89
+ 12858 5
= 13759 0
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
ind 372
+ 58 0
= 13771 0
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 293 13776
imp 13777 89
spec 13767 0 1450
mp 293 1450 12061
* 193 0
+ 13781 0
= 13782 0
spec 13773 0 1450
* 6 0
+ 13785 0
= 13786 1
mul0 193
law 13788
add0 13781
law 13790
subst 13787 13781 0 13789 13791
mp 13783 13784 13792
intro 13793
mp 13775 13780 13794
intro 13795
mp 13778 13779 13796
intro 13797
mp 13769 13770 13798
+ 628 5
= 13800 356
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 11159 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
mp 366 1450 1450
intro 13811
intro 13812
mp 368 1450 13813
intro 13814
dne 13815
+ 8343 5
= 13817 618
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 11241 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
= 6 356
imp 13828 89
= 6155 618
imp 13830 89
all 13831
imp 13832 89
+ 628 168
= 13834 356
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13833 13839
imp 13840 89
spec 13825 6 1450
imp 12090 89
= 6160 5
imp 13844 89
all 13845
imp 13846 89
imp 13843 13847
imp 5275 13848
spec 210 6 1450
spec 13849 356 13850
mp 7485 13851 1450
mp 13829 13852 1450
mp 13833 1450 13853
+ 361 6
= 13855 168
spec 13836 1 1450
+ 625 168
= 13858 1
s 362
s 8327
= 13861 193
refl 13860
law 13863
subst 13862 362 17 1450 13864
addS 361 5
law 13866
subst 13859 13860 168 13865 13867
mp 13856 13857 13868
intro 13869
mp 13838 13854 13870
intro 13871
mp 13841 13842 13872
intro 13873
mp 13827 1450 13874
intro 13875
+ 628 0
= 13877 356
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 9069 13882
imp 13883 89
spec 13825 0 1450
spec 293 112 1450
mp 9069 1450 13886
* 356 193
+ 13888 0
= 13889 168
spec 13879 193 1450
+ 8766 0
= 13892 1
+ 361 356
= 8611 1
+ 64 1
+ 64 168
= 13896 13897
= 1 618
= 1 168
refl 6
law 13901
subst 13900 6 356 1450 13902
refl 356
law 13904
subst 13899 356 6 13903 13905
+ 58 6
refl 13907
law 13908
subst 13898 6 356 13906 13909
subst 13895 13855 168 13868 13910
mulS 356 1
law 13912
add0 13888
law 13914
subst 13893 13888 13894 13913 13915
subst 13893 13894 168 13911 13916
mp 13890 13891 13917
intro 13918
mp 13881 13887 13919
intro 13920
mp 13884 13885 13921
intro 13922
mp 13827 1450 13923
intro 13924
mp 13829 13876 13925
intro 13926
dne 13927
mp 13827 1450 13928
intro 13929
gen 13930
mp 365 13816 13931
intro 13932
dne 13933
intro 13934
mp 368 1450 8501
intro 13936
dne 13937
mp 360 13935 13938
mp 13810 1450 13939
intro 13940
gen 13941
mp 371 1450 13942
intro 13943
dne 13944
intro 13945
gen 13946
mp 13754 13799 13947
gen 13948
mp 374 13742 13949
intro 13950
= 8 356
imp 13952 89
all 13953
imp 13954 89
imp 13955 341
imp 302 13956
all 13957
imp 13958 345
imp 13959 89
imp 13960 89
imp 302 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 353 13966
all 13967
imp 1396 341
imp 302 13969
all 13970
imp 13971 200
imp 13972 89
imp 13973 89
imp 302 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
ind 353
= 59 168
imp 13981 89
all 13982
imp 13983 89
imp 1396 13984
imp 302 13985
all 13986
imp 102 89
imp 13987 13988
imp 13989 89
imp 13990 89
imp 293 13991
imp 13992 89
spec 13977 193 1450
spec 181 0 1450
spec 2846 0 2986
mp 302 13996 1450
mp 1396 13997 1450
mp 1423 13995 13998
intro 13999
dne 14000
intro 14001
intro 14002
gen 14003
mp 13987 1450 14004
mp 102 14005 8117
intro 14006
mp 13990 13780 14007
intro 14008
mp 13993 13994 14009
intro 14010
mp 13979 13980 14011
= 8 618
imp 14013 89
all 14014
imp 14015 89
imp 14016 341
imp 302 14017
all 14018
imp 692 89
imp 14019 14020
imp 14021 89
imp 14022 89
imp 302 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
* 5 168
= 289 14029
imp 14030 89
all 14031
imp 14032 89
* 17 356
= 59 14034
imp 14035 89
all 14036
imp 14037 89
imp 13955 14038
imp 302 14039
all 14040
= 113 14029
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14041 14046
imp 14047 89
imp 14048 89
imp 14033 14049
imp 14050 89
spec 14026 13321 1450
= 289 168
imp 14053 89
all 14054
imp 14055 89
spec 308 6 3612
mp 302 14057 1450
spec 293 5 1450
mp 14056 14058 14059
mp 14033 1450 14060
imp 13900 89
= 70 112
imp 14063 89
all 14064
imp 14065 89
= 70 148
imp 14067 89
all 14068
imp 14069 89
imp 14066 14070
spec 322 1 1450
spec 321 5 14072
spec 14071 168 14073
imp 421 473
imp 302 14075
spec 14076 1 1450
mp 302 14077 1450
spec 324 17 11364
spec 209 168 8859
mp 13955 14080 1450
mp 14062 14081 1450
mp 360 14079 14082
mp 337 14078 14083
mp 341 14074 14084
mp 14038 1450 14085
intro 14086
= 64 14029
spec 14036 5 1450
= 5806 14034
subst 2527 1 168 1450 2602
* 1 356
= 361 14092
spec 66 168 1450
spec 14093 5 14094
subst 14090 168 1 14091 14095
mp 14088 14089 14096
intro 14097
mp 14038 1450 14098
intro 14099
mp 14062 14087 14100
intro 14101
dne 14102
intro 14103
intro 14104
gen 14105
mp 14041 1450 14106
= 8 14029
imp 14108 89
all 14109
imp 14110 89
spec 5703 1 5704
spec 2661 13321 14112
mp 121 14113 1450
spec 332 1 1450
spec 331 6 14115
mp 14056 14116 14059
mp 14111 14114 14117
mp 14045 14107 14118
intro 14119
mp 14048 14061 14120
intro 14121
mp 14051 14052 14122
intro 14123
intro 14124
mp 121 1450 1450
intro 14126
intro 14127
mp 346 1450 14128
intro 14129
dne 14130
mp 121 14125 14131
intro 14132
mp 344 1450 1450
intro 14134
intro 14135
mp 346 1450 14136
intro 14137
dne 14138
mp 344 14133 14139
intro 14140
mp 347 1450 1450
intro 14142
intro 14143
mp 349 1450 14144
intro 14145
dne 14146
mp 347 14141 14147
intro 14148
mp 349 1450 7442
intro 14150
dne 14151
mp 302 14149 14152
intro 14153
mp 350 14154 1450
mp 14028 1450 14155
intro 14156
gen 14157
mp 352 1450 14158
intro 14159
dne 14160
intro 14161
gen 14162
mp 13968 14012 14163
gen 14164
mp 355 13951 14165
intro 14166
+ 9545 1
= 14168 69
imp 14169 89
all 14170
imp 14171 89
= 25 9545
imp 14173 89
all 14174
imp 14175 89
= 113 10365
imp 14177 89
all 14178
imp 14179 89
+ 10365 1
= 14181 5
imp 14182 89
all 14183
imp 14184 89
imp 14185 121
imp 14180 14186
spec 2662 9542 2663
spec 14187 59 14188
= 5 9542
spec 8866 9542 8867
= 1 9545
refl 9542
law 14193
subst 14192 9542 5 4187 14194
mp 14190 14191 14195
mp 14176 14189 14196
= 14181 148
imp 14198 89
all 14199
imp 14200 89
imp 302 14201
imp 1972 14202
= 147 3721
imp 14204 89
all 14205
imp 14206 89
imp 108 14207
imp 2034 14208
all 14209
= 1277 112
imp 14211 89
all 14212
imp 14213 89
* 252 17
+ 14215 1
= 14216 148
imp 14217 89
all 14218
imp 14219 89
imp 108 14220
imp 14214 14221
all 14222
all 14223
spec 157 5 1450
spec 14224 5 14225
spec 14210 51 14226
spec 14203 1 14227
mp 7477 14228 7479
mp 302 14229 1450
mp 14172 14197 14230
intro 14231
gen 14232
gen 14233
mp 333 14167 14234
intro 14235
+ 4473 1
= 14237 12091
imp 14238 89
all 14239
imp 14240 89
= 4528 18
imp 14242 89
all 14243
imp 14244 89
imp 14245 2659
all 14246
spec 166 5 1450
spec 14247 1 14248
spec 164 51 14249
= 169 12091
imp 14251 89
all 14252
imp 14253 89
= 14237 168
imp 14255 89
all 14256
imp 14257 89
+ 4478 1
= 14259 356
imp 14260 89
all 14261
imp 14262 89
= 14259 5
imp 14264 89
all 14265
imp 14266 89
imp 5275 14267
imp 14263 14268
+ 4515 1
= 14270 17
imp 14271 89
all 14272
imp 14273 89
= 14270 5
imp 14275 89
all 14276
imp 14277 89
imp 108 14278
imp 14274 14279
all 14280
spec 125 12091 1450
spec 14281 6 14282
spec 14269 12120 14283
= 12091 6
imp 12094 14267
spec 110 12091 1450
spec 14286 6 14287
subst 13900 6 9706 12109 13902
subst 12094 9706 6 14289 12092
mp 14285 14288 14290
mp 14258 14284 14291
= 7 12091
imp 14293 89
all 14294
imp 14295 89
= 722 168
imp 14297 89
all 14298
imp 14299 89
imp 186 5275
imp 14300 14301
spec 5284 193 5285
spec 14302 12120 14303
mp 173 14304 1450
= 193 12120
imp 12119 186
spec 110 193 1450
spec 14307 12120 14308
subst 12123 12120 289 12122 12137
subst 12119 289 12120 14310 12139
mp 14306 14309 14311
mp 14296 14305 14312
mp 14254 14292 14313
mp 14241 14250 14314
intro 14315
gen 14316
gen 14317
mp 326 14236 14318
intro 14319
= 3646 406
imp 14321 89
all 14322
imp 14323 89
* 112 64
= 14325 69
spec 14322 64 1450
* 127 10184
= 14328 1
* 311 5
* 3721 17
= 14331 5806
refl 14330
law 14333
subst 14332 311 17 1450 14334
= 1 14331
spec 4389 5 4396
subst 14336 14330 14325 14337 14334
subst 14329 14330 69 14335 14338
mp 14326 14327 14339
intro 14340
mp 14324 1450 14341
intro 14342
gen 14343
mp 314 1450 14344
intro 14345
dne 14346
intro 14347
gen 14348
gen 14349
gen 14350
mp 323 14320 14351
intro 14352
+ 11656 1
= 14354 69
imp 14355 89
all 14356
imp 14357 89
= 289 11656
imp 14359 89
all 14360
imp 14361 89
= 14354 5
imp 14363 89
all 14364
imp 14365 89
imp 14366 302
imp 14362 14367
spec 2847 11656 2848
spec 14368 59 14369
= 51 11656
= 51 1
imp 14372 302
spec 110 51 1450
spec 14373 11656 14374
= 1 11656
refl 11656
law 14377
subst 14376 11656 51 11671 14378
mp 14371 14375 14379
mp 14362 14370 14380
= 14354 148
imp 14382 89
all 14383
imp 14384 89
imp 302 14385
imp 550 14386
= 9080 3721
imp 14388 89
all 14389
imp 14390 89
imp 108 14391
imp 417 14392
all 14393
spec 9095 5 9096
spec 14394 51 14395
spec 14387 1 14396
mp 298 14397 1450
mp 302 14398 1450
mp 14358 14381 14399
intro 14400
intro 14401
gen 14402
gen 14403
mp 310 14353 14404
intro 14405
imp 97 293
spec 175 0 1450
spec 14407 1 14408
mp 97 14409 2257
gen 14410
mp 294 14406 14411
intro 14412
= 51 225
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 223 14418
imp 14419 89
= 51 244
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 242 14425
imp 14426 89
s 939
+ 14428 1
= 14429 258
imp 14430 89
all 14431
imp 14432 89
+ 263 939
= 51 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
imp 14427 14441
imp 236 14442
all 14443
all 14444
imp 14420 89
imp 14445 14446
imp 14447 89
imp 14448 89
imp 14420 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
spec 285 51 1450
s 11656
= 217 14456
imp 14457 89
all 14458
imp 14459 89
* 1 14456
+ 14461 51
= 51 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14460 14467
imp 14468 89
* 168 51
s 14470
= 7 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 5
= 51 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
s 1424
+ 14485 1
* 256 51
s 14487
= 14486 14488
imp 14489 89
all 14490
imp 14491 89
* 1 14488
+ 14493 1424
= 51 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14492 14499
imp 14500 89
imp 14484 14501
imp 236 14502
all 14503
all 14504
imp 14469 89
imp 14505 14506
imp 14507 89
imp 14508 89
imp 14469 14509
imp 14510 89
spec 14452 51 1450
+ 216 0
= 14513 14456
spec 14458 0 1450
= 14513 1
+ 51 51
= 1 14456
= 14456 1
= 1 14517
= 14517 1
+ 51 0
s 14522
= 14523 193
add0 51
law 14525
refl 14523
law 14527
subst 14524 14522 51 14526 14528
addS 51 0
law 14530
subst 14521 14523 216 14529 14531
refl 14517
law 14533
subst 14520 14517 216 14532 14534
= 14456 193
refl 14456
law 14537
subst 14536 11656 51 11671 14538
subst 14519 216 14517 14535 14539
subst 14518 14456 14517 14540 14538
+ 14517 0
add0 14517
law 14543
= 14513 12125
refl 14513
law 14546
subst 14545 216 14517 14535 14547
subst 14516 14542 14517 14544 14548
subst 14516 14517 14456 14541 14549
mp 14514 14515 14550
intro 14551
mp 14460 1450 14552
* 0 14456
+ 14554 51
= 51 14555
spec 14464 0 1450
= 1 14555
= 14555 1
+ 0 51
spec 3 51 1450
= 14555 12120
= 14554 1
* 0 14517
spec 49 14517 1450
= 14554 48
refl 14554
law 14567
subst 14566 14456 14517 14540 14568
subst 14563 14564 0 14565 14569
refl 14555
law 14571
subst 14562 14554 0 14570 14572
subst 14559 14560 51 14561 14573
subst 14558 14555 51 14574 14572
mp 14556 14557 14575
intro 14576
mp 14466 14553 14577
intro 14578
mp 14469 1450 14579
mp 14505 1450 7541
mp 14469 14581 14579
intro 14582
mp 14508 14580 14583
intro 14584
mp 14511 14512 14585
intro 14586
mp 14454 14455 14587
intro 14588
gen 14589
mp 288 14413 14590
intro 14591
spec 5284 1 5285
spec 11136 5 14593
spec 6439 1 6440
mp 108 14595 1450
mp 187 14596 1450
mp 186 14594 14597
mp 204 14598 1450
mp 7522 7523 14599
intro 14600
dne 14601
intro 14602
intro 14603
gen 14604
gen 14605
mp 215 14592 14606
intro 14607
mp 192 13636 1450
spec 2947 1 1450
+ 618 5
= 14611 1
= 1 133
refl 135
law 14614
subst 14613 135 17 1450 14615
subst 4967 17 135 14616 4975
= 14611 128
+ 51 4474
+ 112 193
+ 127 6
= 1 14621
= 14621 1
+ 127 9706
= 14624 1
+ 51 4527
= 14626 289
spec 9936 1 9937
refl 4506
law 14629
subst 14627 113 4474 14628 14630
+ 127 289
+ 51 128
= 14632 14633
spec 9948 51 9949
spec 14634 1 14635
subst 14625 4506 14619 14631 14636
= 14621 128
refl 14620
law 14639
subst 14638 193 289 12139 14640
subst 14623 4505 14619 14637 14641
subst 14622 14620 14619 14642 14640
+ 4447 1
+ 4503 5
= 14645 1
+ 4503 1
= 14647 14633
spec 11531 112 11532
spec 14648 1 14649
subst 14646 4506 14619 14631 14650
= 14611 13
refl 722
law 14653
subst 14652 356 4447 10539 14654
subst 14612 14644 14619 14651 14655
subst 14612 14619 14620 14643 14656
subst 14618 193 5 12875 14657
subst 14612 135 17 14617 14658
mp 1356 14610 14659
intro 14660
mp 2949 1450 14661
intro 14662
gen 14663
mp 196 14609 14664
intro 14665
dne 14666
mp 1359 1450 14667
intro 14668
= 112 113
subst 14670 0 1 3477 4226
subst 5567 25 5 1450 14671
mp 37 1450 14672
intro 14673
dne 14674
mp 1359 1450 14675
intro 14676
mp 192 14669 14677
intro 14678
dne 14679
mp 1359 1450 14680
intro 14681
gen 14682
mp 107 1450 14683
intro 14684
dne 14685
intro 14686
intro 14687
gen 14688
gen 14689
mp 211 14608 14690
intro 14691
= 8 168
imp 14693 89
all 14694
imp 14695 89
imp 894 14696
all 14697
imp 206 14698
all 14699
imp 97 89
imp 14701 1396
all 14702
ind 206
mp 97 1450 2257
intro 14705
dne 14706
intro 14707
gen 14708
mp 14703 14704 14709
= 25 356
imp 14711 89
all 14712
imp 14713 89
spec 175 1 1450
spec 174 17 14715
imp 14020 421
spec 14717 1 1450
= 619 6
imp 14719 89
all 14720
imp 14721 89
imp 692 14722
spec 175 17 1450
spec 14723 1 14724
mp 121 14725 1450
subst 1363 193 5 12875 14726
mp 1359 1450 14727
intro 14728
mp 345 14718 14729
mp 337 14716 14730
subst 14016 193 5 12875 14731
mp 14714 1450 14732
intro 14733
gen 14734
mp 196 14609 14735
intro 14736
dne 14737
mp 14696 1450 14738
intro 14739
spec 97 6 1450
subst 13955 0 1 3477 14741
mp 14696 1450 14742
intro 14743
mp 192 14740 14744
intro 14745
dne 14746
intro 14747
gen 14748
intro 14749
gen 14750
mp 14700 14710 14751
mp 207 14692 14752
intro 14753
= 193 0
imp 14755 89
= 6 193
imp 14757 89
all 14758
imp 14759 89
imp 14756 14760
imp 198 14761
all 14762
imp 1414 89
= 0 193
imp 14765 89
all 14766
imp 14767 89
imp 14764 14768
ind 198
mp 1414 1450 2171
intro 14771
dne 14772
intro 14773
mp 14769 14770 14774
= 193 193
spec 14758 1 1450
refl 193
law 14778
mp 14776 14777 14779
intro 14780
intro 14781
intro 14782
gen 14783
mp 14763 14775 14784
mp 199 14754 14785
intro 14786
mp 186 14594 1450
spec 110 1 1450
spec 109 5 14789
subst 2192 5 1 1450 2255
mp 2527 14790 14791
mp 204 14788 14792
mp 7522 7523 14793
intro 14794
intro 14795
gen 14796
gen 14797
mp 190 14787 14798
intro 14799
nz 1
law 14801
+ 5 193
= 14803 12095
+ 1 6
= 14805 12125
= 6 0
imp 14806 14807
+ 1 168
= 14809 13
= 168 5
imp 14810 14811
all 14812
spec 46 193 1450
spec 14813 0 14814
spec 14808 5 14815
+ 17 6
= 14817 1
= 1 4219
refl 12095
law 14820
subst 14819 12095 5 12099 14821
subst 12075 5 12095 14822 1450
+ 17 9706
= 14824 1
+ 17 289
= 14826 12084
spec 9790 51 9791
spec 14827 1 14828
subst 14825 10995 12072 12082 14829
= 14817 25
refl 14803
law 14832
subst 14831 193 289 12139 14833
subst 14818 10994 12072 14830 14834
subst 14818 12072 7 12114 14835
subst 14818 7 12095 14823 14836
mp 14804 14816 14837
mp 14755 14802 14838
mp 89 1450 14839
intro 14840
gen 14841
mp 179 1450 14842
intro 14843
dne 14844
intro 14845
gen 14846
mp 182 14800 14847
intro 14848
spec 14298 1 1450
+ 356 5
= 14851 193
= 1 135
refl 25
law 14854
subst 14853 25 5 1450 14855
subst 2192 5 25 14856 2255
= 14851 1
+ 51 42
s 25
s 135
= 1 14861
= 14861 1
+ 42 51
+ 5 112
+ 14865 51
= 14866 1
+ 1 4445
spec 10996 17 10998
+ 1 4473
+ 5 4478
= 14871 8
refl 14870
law 14873
subst 14872 4473 4445 4477 14874
+ 14865 1
= 14876 9788
spec 22 17 9491
spec 14877 51 14878
subst 14867 14870 14868 14875 14879
subst 14867 14868 14859 14869 14880
s 42
= 1 14866
+ 42 0
s 14884
+ 14865 0
s 14886
= 14887 193
add0 42
law 14889
refl 14885
law 14891
subst 14888 14884 42 14890 14892
addS 42 0
law 14894
subst 14867 14885 14882 14893 14895
refl 14864
law 14897
subst 14883 14864 14882 14896 14898
= 14861 193
spec 4475 1 4476
refl 14860
law 14902
subst 14900 25 42 14901 14903
subst 14863 14882 14864 14899 14904
subst 14863 14864 14859 14881 14905
subst 14862 14860 14859 14906 14903
+ 4447 5
= 14908 1
+ 51 135
= 14910 289
refl 12084
law 14912
subst 14911 25 42 14901 14913
= 14644 4506
spec 11531 17 11532
spec 14915 1 14916
subst 14909 12084 14859 14914 14917
= 14851 13
refl 169
law 14920
subst 14919 168 4445 4493 14921
subst 14858 12083 14859 14918 14922
subst 14858 14859 14860 14907 14923
subst 14852 25 5 14857 14924
mp 170 14850 14925
intro 14926
mp 14300 1450 14927
intro 14928
gen 14929
mp 107 1450 14930
intro 14931
dne 14932
intro 14933
gen 14934
gen 14935
mp 176 14849 14936
intro 14937
spec 130 1 1450
+ 113 5
= 14940 18
= 4528 113
= 4527 112
imp 14942 14943
= 6993 8
= 6992 5
imp 14945 14946
all 14947
spec 40 113 1450
spec 14948 17 14949
spec 14944 5 14950
+ 4527 17
= 14952 1
+ 1 14865
+ 133 5
= 1 14955
= 14955 1
+ 4440 5
= 14958 1
+ 5 4474
spec 32 112 9806
+ 17 4527
= 14962 25
refl 9788
law 14964
subst 14963 113 4474 14628 14965
+ 4440 1
+ 17 128
= 14967 14968
spec 9449 112 9450
spec 14969 1 14970
subst 14959 9788 14960 14966 14971
subst 14959 14960 14954 14961 14972
= 14955 13
spec 9936 5 9937
refl 159
law 14976
subst 14974 135 14865 14975 14977
subst 14957 14876 14954 14973 14978
subst 14956 159 14954 14979 14977
+ 4474 5
+ 5 127
+ 14982 17
= 14983 1
+ 1 135
+ 5 133
= 14986 8
refl 14985
law 14988
subst 14987 135 14865 14975 14989
+ 14982 1
= 14991 4509
spec 22 112 9491
spec 14992 5 14993
subst 14984 14985 14954 14990 14994
= 14952 42
refl 14940
law 14997
subst 14996 113 4474 14628 14998
subst 14953 14981 14954 14995 14999
subst 14953 14954 159 14980 15000
subst 14953 159 18 1450 15001
mp 14941 14951 15002
mp 114 14939 15003
intro 15004
mp 132 1450 15005
intro 15006
gen 15007
mp 162 1450 15008
intro 15009
dne 15010
intro 15011
gen 15012
gen 15013
gen 15014
mp 167 14938 15015
intro 15016
+ 1160 1
= 15018 146
imp 15019 89
all 15020
imp 15021 89
+ 4291 1
= 15023 1160
imp 15024 89
all 15025
imp 15026 89
+ 1424 3646
+ 1160 15028
= 15029 146
spec 15025 15028 1450
+ 5975 64
+ 4291 15032
= 15033 1080
= 1 9337
refl 532
law 15036
subst 15035 532 127 1450 15037
subst 8296 127 532 15038 8298
* 9337 5
+ 5975 15040
+ 4291 15041
* 9337 1
= 15042 15043
= 1 4527
refl 113
law 15046
subst 15045 113 17 1450 15047
subst 4967 17 113 15048 4975
= 15042 1
+ 1424 854
+ 3045 15051
+ 64 15052
* 532 113
* 9337 4527
= 1 15055
= 15055 1
+ 5 252
* 15058 4474
+ 17 569
* 15060 14982
= 15061 1
+ 64 1424
+ 3045 854
+ 15063 15064
+ 10184 5975
+ 975 5883
+ 15066 15067
= 15068 1
+ 1424 15064
+ 64 15070
+ 5975 15067
+ 10184 15072
= 15073 10202
+ 5975 3021
+ 975 11516
= 15075 15076
spec 12546 3045 12547
spec 15077 854 15078
refl 15071
law 15080
subst 15074 15070 15052 15079 15081
+ 15066 1
+ 10184 11516
= 15083 15084
spec 10312 1424 10313
spec 15085 15064 15086
subst 15069 15071 15053 15082 15087
* 5 4474
* 252 4474
+ 15089 15090
* 17 14982
* 569 14982
+ 15092 15093
= 15094 1
+ 15063 15090
+ 15066 15093
= 15097 15083
= 15093 1
+ 3651 1160
+ 10013 4291
= 15101 1
+ 3045 1160
+ 975 4291
= 15104 3021
spec 10020 112 10021
refl 15103
law 15107
subst 15105 1160 854 15106 15108
+ 1 4291
= 15101 15110
refl 15100
law 15112
subst 15111 3651 3045 10022 15113
subst 15102 15103 15064 15109 15114
* 569 8
+ 10013 10019
= 15116 15117
* 576 8
* 576 5
+ 15120 12690
= 15119 15121
all 15122
spec 74 252 1450
spec 15123 1 15124
spec 15118 112 15125
subst 15099 15100 15064 15115 15126
refl 15096
law 15128
subst 15098 15090 15064 15127 15129
+ 1 15093
= 15094 15131
= 15092 1
+ 59 1424
+ 69 5975
= 15135 12383
refl 15134
law 15137
subst 15136 59 64 11576 15138
spec 9559 1 9560
spec 72 112 15140
subst 15133 15134 15063 15139 15141
refl 15091
law 15143
subst 15132 15089 15063 15142 15144
subst 15095 15096 15065 15130 15145
* 15060 1
+ 70 10019
= 15147 15148
* 135 1
+ 311 59
= 15150 15151
all 15152
spec 80 5 1450
spec 15153 252 15154
spec 15149 4474 15155
subst 15062 15091 15065 15146 15156
subst 15062 15065 15053 15088 15157
* 15058 113
* 15060 4527
= 15160 15147
refl 15159
law 15162
subst 15161 113 4474 14628 15163
* 1 4527
= 15055 15165
spec 9651 5 9652
refl 15054
law 15168
subst 15166 532 15058 15167 15169
subst 15057 15159 15059 15164 15170
subst 15057 15059 15053 15158 15171
subst 15056 15054 15053 15172 15169
+ 3045 1424
+ 64 15174
+ 854 15175
+ 975 5975
+ 10184 15177
+ 5883 15178
= 15179 1
+ 854 15174
+ 64 15181
+ 5883 15177
+ 10184 15183
= 15184 10202
= 15183 1
+ 854 1424
+ 3045 15187
+ 5883 5975
+ 975 15189
= 15190 3021
+ 5883 1
+ 1 5883
= 15192 15193
spec 15 854 1450
spec 15194 1424 15195
refl 15188
law 15197
subst 15191 15187 15051 15196 15198
+ 5883 3021
+ 975 15192
= 15200 15201
+ 5910 8
+ 5910 1
+ 5 15204
= 15203 15205
all 15206
spec 34 854 1450
spec 15207 3045 15208
spec 15202 1424 15209
subst 15186 15188 15052 15199 15210
refl 15182
law 15212
subst 15185 15181 15052 15211 15213
+ 5883 10202
+ 10184 15192
= 15215 15216
spec 15207 64 15208
spec 15217 15174 15218
subst 15180 15182 15053 15214 15219
* 532 1
+ 1424 15221
+ 854 15222
+ 5883 15041
= 15224 15192
= 15041 1
+ 64 3045
+ 1424 15227
+ 10184 975
+ 5975 15229
= 15230 1
+ 1424 3045
+ 64 15232
+ 5975 975
+ 10184 15234
= 15235 10202
spec 12384 3045 12385
refl 15233
law 15238
subst 15236 15232 15174 15237 15239
+ 5975 10202
= 15241 15084
spec 12546 64 12547
spec 15242 3045 15243
subst 15231 15233 15175 15240 15244
= 15041 11516
= 15040 1
* 15058 1
* 15060 5
= 15249 1
+ 59 3651
+ 69 10013
= 15252 1
+ 64 3651
+ 10184 10013
= 15255 10202
refl 15254
law 15257
subst 15256 3651 3045 10022 15258
= 15252 10026
refl 15251
law 15261
subst 15260 59 64 11576 15262
subst 15253 15254 15227 15259 15263
spec 15149 1 15155
subst 15250 15251 15227 15264 15265
= 15040 64
refl 15221
law 15268
subst 15267 532 15058 15167 15269
subst 15247 15248 15227 15266 15270
refl 15222
law 15272
subst 15246 15221 15227 15271 15273
subst 15226 15228 15175 15245 15274
refl 15223
law 15276
subst 15225 15222 15175 15275 15277
+ 1 15041
= 15042 15279
+ 1160 15222
refl 15281
law 15282
subst 15280 1160 854 15106 15283
subst 15050 15223 15176 15278 15284
subst 15050 15176 15053 15220 15285
subst 15050 15053 15054 15173 15286
subst 15044 113 17 15049 15287
subst 15034 532 127 15039 15288
mp 15030 15031 15289
intro 15290
mp 15027 1450 15291
intro 15292
gen 15293
mp 116 1450 15294
intro 15295
dne 15296
mp 15022 1450 15297
intro 15298
gen 15299
mp 131 1450 15300
intro 15301
dne 15302
intro 15303
intro 15304
gen 15305
gen 15306
gen 15307
gen 15308
mp 158 15017 15309
intro 15310
+ 4437 1
= 15312 133
imp 15313 89
all 15314
imp 15315 89
+ 1163 1
= 15317 4437
imp 15318 89
all 15319
imp 15320 89
+ 4437 8
= 15322 133
spec 15319 8 1450
+ 1163 18
= 15325 4474
+ 9337 1
= 15325 15327
= 15325 1
+ 5 4500
+ 1 15330
+ 532 113
+ 9337 4527
= 1 15333
= 15333 1
+ 15058 4474
+ 15060 14982
= 15337 1
+ 1 4500
+ 5 15339
spec 32 4500 9806
+ 252 4474
+ 5 15342
+ 569 14982
+ 17 15344
= 15345 25
= 15344 1
+ 1 4437
+ 5 1163
= 15349 8
spec 9651 112 9652
refl 15348
law 15352
subst 15350 4437 4500 15351 15353
+ 576 8
+ 5 1554
= 15355 15356
all 15357
spec 34 252 1450
spec 15358 1 15359
spec 4465 112 15360
subst 15347 15348 15339 15354 15361
refl 15343
law 15363
subst 15346 15342 15339 15362 15364
+ 15060 1
+ 17 1504
= 15366 15367
spec 9449 252 9450
spec 15368 4474 15369
subst 15338 15343 15340 15365 15370
subst 15338 15340 15331 15341 15371
+ 15058 113
+ 15060 4527
= 15374 15366
refl 15373
law 15376
subst 15375 113 4474 14628 15377
+ 1 4527
= 15333 15379
refl 15332
law 15381
subst 15380 532 15058 15167 15382
subst 15335 15373 15336 15378 15383
subst 15335 15336 15331 15372 15384
subst 15334 15332 15331 15385 15382
+ 4500 13
+ 127 569
+ 15388 9500
= 15389 1
+ 1 15058
+ 112 15391
+ 5 15060
+ 127 15393
= 15394 1
+ 112 15058
+ 1 15396
+ 127 15060
+ 5 15398
= 15399 8
+ 127 25
= 15401 14968
spec 9948 5 9949
spec 15402 252 15403
refl 15397
law 15405
subst 15400 15396 15330 15404 15406
spec 4510 15058 9956
subst 15395 15397 15331 15407 15408
+ 252 13
+ 112 15410
+ 569 9500
+ 127 15412
= 15413 128
= 15412 1
+ 1 532
+ 5 9337
= 15417 8
refl 15416
law 15419
subst 15418 532 15058 15167 15420
spec 4465 5 15360
subst 15415 15416 15391 15421 15422
refl 15411
law 15424
subst 15414 15410 15391 15423 15425
+ 15388 1
+ 127 1504
= 15427 15428
+ 532 1
= 15430 9945
all 15431
spec 23 112 1450
spec 15432 252 15433
spec 15429 13 15434
subst 15390 15411 15392 15426 15435
subst 15390 15392 15331 15409 15436
+ 4500 8
+ 15388 18
= 15439 15427
refl 15438
law 15441
subst 15440 8 13 9748 15442
+ 1 18
= 15325 15444
refl 15322
law 15446
subst 15445 4437 4500 15351 15447
subst 15329 15438 15387 15443 15448
subst 15329 15387 15331 15437 15449
subst 15329 15331 15332 15386 15450
subst 15328 113 17 15049 15451
subst 15326 532 127 15039 15452
mp 15323 15324 15453
intro 15454
mp 15321 1450 15455
intro 15456
gen 15457
mp 116 1450 15458
intro 15459
dne 15460
mp 15316 1450 15461
intro 15462
gen 15463
mp 131 1450 15464
intro 15465
dne 15466
intro 15467
intro 15468
gen 15469
gen 15470
gen 15471
gen 15472
mp 145 15311 15473
intro 15474
= 4508 17
spec 14212 8 1450
+ 252 18
= 15478 1
= 15478 13
= 1 6992
subst 15481 4527 112 1450 7114
refl 112
law 15483
subst 11319 112 4527 15482 15484
+ 1 14982
+ 6992 5
= 1 15487
= 15487 1
+ 7278 5
= 15490 1
+ 5 8329
spec 32 127 9806
+ 17 532
= 15494 25
spec 4454 1 4455
refl 4509
law 15497
subst 15495 128 8329 15496 15498
+ 7278 1
+ 17 1277
= 15500 15501
spec 9449 127 9450
spec 15502 1 15503
subst 15491 4509 15492 15499 15504
subst 15491 15492 15486 15493 15505
= 15487 13
spec 4454 5 4455
refl 4528
law 15509
subst 15507 4527 14982 15508 15510
subst 15489 14991 15486 15506 15511
subst 15488 4528 15486 15512 15510
+ 127 13
+ 252 9500
= 15515 1
+ 5 6992
= 15517 8
refl 15379
law 15519
subst 15518 4527 14982 15508 15520
spec 4466 1 4467
spec 9947 5 15522
subst 15516 15379 15486 15521 15523
= 15478 1277
refl 4508
law 15526
subst 15525 8 13 9748 15527
subst 15479 15514 15486 15524 15528
subst 15479 15486 4528 15513 15529
subst 15480 4527 112 15485 15530
subst 15479 113 17 15049 15531
mp 15476 15477 15532
intro 15533
mp 14214 1450 15534
intro 15535
gen 15536
mp 116 1450 15537
intro 15538
dne 15539
mp 2659 1450 15540
intro 15541
gen 15542
mp 116 1450 15543
intro 15544
dne 15545
intro 15546
intro 15547
gen 15548
gen 15549
gen 15550
mp 126 15475 15551
intro 15552
= 12095 1
spec 106 0 1450
= 4219 1
subst 15556 5 1 1450 12099
mp 15554 15555 15557
intro 15558
intro 15559
gen 15560
gen 15561
mp 111 15553 15562
intro 15563
= 12120 193
spec 100 51 1450
= 1 6
subst 15567 193 289 12139 14779
subst 12124 289 193 15568 12122
mp 15565 15566 15569
intro 15570
gen 15571
mp 103 15564 15572
intro 15573
spec 95 1 1450
spec 3 1 1450
mp 3 15575 15576
intro 15577
gen 15578
mp 98 15574 15579
intro 15580
= 12125 1
spec 90 0 1450
mp 15582 15583 12129
intro 15584
gen 15585
mp 93 15581 15586
intro 15587
* 69 193
* 5 193
* 17 15590
= 15589 15591
imp 84 15592
all 15593
* 59 0
* 1 0
* 5 15596
= 15595 15597
ind 84
* 69 0
= 15600 1
* 5 0
= 5729 70
= 1 15602
mul0 1
law 15605
refl 15596
law 15607
subst 15604 15596 0 15606 15608
refl 15602
law 15610
subst 15603 0 15596 15609 15611
= 1 5729
mul0 5
law 15614
subst 15613 15602 0 15615 15611
subst 2162 15602 15597 15612 15616
mul0 59
law 15618
subst 15601 0 15597 15617 15619
mp 15598 15599 15620
* 406 6
= 15622 1
+ 82 69
* 406 5
+ 15625 406
= 15626 1
+ 83 69
+ 12797 406
= 15629 1
+ 59 5
* 17 15631
+ 69 17
* 112 15633
= 15634 311
* 17 6
= 1 15636
mulS 5 1
law 15638
refl 15590
law 15640
subst 15637 15590 15631 15639 15641
refl 15632
law 15643
subst 15635 15631 15590 15642 15644
= 1 15634
+ 69 1
* 112 15647
+ 12797 311
= 15648 15649
spec 10378 59 10379
spec 15650 5 15651
subst 15646 15632 15628 15652 15644
subst 15630 15632 15591 15645 15653
= 15626 11881
refl 15624
law 15656
subst 15655 82 83 1450 15657
subst 15627 15628 15591 15654 15658
mulS 69 1
law 15660
subst 15623 15624 15591 15659 15661
intro 15662
gen 15663
mp 15594 15621 15664
gen 15665
gen 15666
mp 87 15588 15667
intro 15668
+ 112 17
* 15670 5
= 15671 1
* 1 18
* 5 15670
= 15674 1
+ 5806 64
+ 1424 10184
= 15677 1
+ 70 64
+ 148 10184
= 15680 5674
spec 66 1 1450
spec 65 5 15682
refl 15679
law 15684
subst 15681 64 59 15683 15685
+ 1 10184
= 15677 15687
spec 65 17 15682
refl 15676
law 15690
subst 15688 5806 70 15689 15691
subst 15678 15679 77 15686 15692
* 5 113
+ 1424 59
= 15694 15695
spec 73 17 9595
spec 15696 5 15697
subst 15675 15676 77 15693 15698
* 15670 1
* 1 15670
= 15700 15701
spec 66 18 1450
spec 15702 1 15703
subst 15672 15673 77 15699 15704
gen 15705
gen 15706
gen 15707
mp 81 15669 15708
intro 15709
* 17 14803
* 17 193
+ 69 15712
= 15711 15713
imp 72 15714
all 15715
* 5 12125
+ 59 15602
= 15717 15718
ind 72
* 17 12095
= 15721 1
= 69 1
+ 59 0
+ 69 0
= 15725 15647
refl 15724
law 15727
subst 15726 0 15602 15616 15728
= 1 15725
add0 59
law 15731
subst 15730 15724 59 15732 15728
subst 15723 15724 15718 15729 15733
= 15721 70
refl 15717
law 15736
subst 15735 12125 1 12129 15737
subst 15722 59 15718 15734 15738
mp 15719 15720 15739
* 112 14817
= 15741 1
* 17 9
s 18
* 112 15744
= 15745 1
+ 68 17
* 112 18
+ 15748 112
= 15749 1
+ 71 17
+ 406 148
+ 15752 112
= 15753 1
+ 70 17
+ 69 15755
+ 148 112
+ 406 15757
+ 406 1
= 15758 15759
* 112 6
= 1 15761
mulS 17 1
law 15763
refl 15712
law 15765
subst 15762 15712 15755 15764 15766
refl 15756
law 15768
subst 15760 15755 15712 15767 15769
+ 15752 1
+ 406 5674
= 15771 15772
+ 4108 5
+ 15774 1
+ 4108 8
= 15775 15776
all 15777
spec 23 69 1450
spec 15778 70 15779
spec 15773 17 15780
subst 15754 15756 15713 15770 15781
= 15749 4474
refl 15747
law 15784
subst 15783 68 71 1450 15785
subst 15750 15751 15713 15782 15786
mulS 17 8
law 15788
subst 15746 15747 15713 15787 15789
= 15741 311
addS 5 1
law 15792
refl 15711
law 15794
subst 15791 14803 9 15793 15795
subst 15742 15743 15713 15790 15796
intro 15797
gen 15798
mp 15716 15740 15799
gen 15800
gen 15801
mp 75 15710 15802
intro 15803
= 15590 13657
imp 65 15805
all 15806
= 15596 48
ind 65
= 15602 1
* 0 5
= 1 15811
spec 49 1 1450
refl 48
law 15814
subst 15812 48 0 15813 15815
subst 15810 0 48 15816 15606
mp 15808 15809 15817
= 15636 1
= 15633 1
+ 64 5
* 6 17
= 1 15822
spec 62 1 1450
spec 61 5 15824
refl 13657
law 15826
subst 15823 13657 15821 15825 15827
= 15633 42
refl 15631
law 15830
subst 15829 59 64 1450 15831
subst 15820 15821 13657 15828 15832
subst 15819 15631 13657 15833 15639
intro 15834
gen 15835
mp 15807 15818 15836
gen 15837
mp 67 15804 15838
intro 15839
* 6 193
+ 15590 193
= 15841 15842
imp 61 15843
all 15844
+ 15596 0
= 13781 15846
ind 61
= 13785 1
+ 15602 0
= 1 15850
add0 15596
law 15852
refl 15846
law 15854
subst 15851 15846 15596 15853 15855
subst 2162 15596 15846 15856 15609
subst 15849 0 15846 15857 13789
mp 15847 15848 15858
* 168 6
= 15860 1
+ 12348 168
= 15862 1
+ 60 6
+ 69 5
+ 15865 168
= 15866 1
+ 60 5
s 15868
+ 15865 17
s 15870
= 15871 1
+ 15631 1
s 15873
+ 15633 5
s 15875
= 15876 1
+ 15631 193
+ 15633 6
= 15879 14805
refl 15878
law 15881
subst 15880 15631 15590 15642 15882
= 1 15879
addS 15631 1
law 15885
subst 15884 15878 15874 15886 15882
subst 15877 15878 15842 15883 15887
= 15871 193
+ 15865 1
+ 15647 5
= 15890 15891
+ 502 1
+ 15759 5
= 15893 15894
all 15895
spec 29 59 1450
spec 15896 1 15897
spec 15892 5 15898
refl 15869
law 15900
subst 15889 15868 15873 15899 15901
subst 15872 15874 15842 15888 15902
addS 60 5
law 15904
subst 15867 15869 15842 15903 15905
= 15862 14809
subst 15907 58 60 1450 13909
subst 15863 15864 15842 15906 15908
mulS 6 1
law 15910
subst 15861 13907 15842 15909 15911
intro 15912
gen 15913
mp 15845 15859 15914
gen 15915
mp 63 15840 15916
intro 15917
* 51 193
= 15919 193
imp 56 15920
all 15921
* 51 0
= 15923 0
ind 56
mul0 51
law 15926
mp 15924 15925 15927
* 51 6
= 15929 1
+ 55 51
+ 218 51
= 15932 1
+ 55 0
s 15934
+ 218 0
s 15936
= 15937 1
s 55
= 219 193
refl 15939
law 15941
subst 15940 55 1 1450 15942
= 15937 193
add0 55
law 15945
refl 15935
law 15947
subst 15944 15934 55 15946 15948
subst 15938 15939 193 15943 15949
addS 55 0
law 15951
subst 15933 15935 193 15950 15952
mulS 51 1
law 15954
subst 15930 15931 193 15953 15955
intro 15956
gen 15957
mp 15922 15928 15958
mp 57 15918 15959
intro 15960
= 9542 1
+ 15596 1
+ 15602 5
= 15964 1
= 15964 13
refl 15963
law 15967
subst 15966 15596 0 15606 15968
subst 15965 2 1 15576 15969
mulS 1 0
law 15971
subst 15962 15963 1 15970 15972
gen 15973
mp 54 15961 15974
intro 15975
* 0 193
= 15977 0
imp 49 15978
all 15979
* 0 0
= 15981 0
ind 49
mul0 0
law 15984
mp 15982 15983 15985
* 0 6
= 15987 1
+ 48 0
+ 15811 0
= 15990 1
add0 48
law 15992
subst 15991 48 0 1450 15993
mulS 0 1
law 15995
subst 15988 15989 0 15994 15996
intro 15997
gen 15998
mp 15980 15986 15999
mp 50 15976 16000
intro 16001
= 113 25
imp 16003 4963
= 128 8
= 127 5
imp 16005 16006
all 16007
spec 40 17 1450
spec 16008 5 16009
spec 16004 1 16010
= 135 1
= 14865 1
spec 14 5 12121
subst 16013 13 8 16014 1450
subst 16012 42 8 16015 14901
mp 36 16011 16016
intro 16017
gen 16018
gen 16019
gen 16020
mp 47 16002 16021
intro 16022
+ 17 193
= 16024 14803
imp 16025 37
imp 38 16026
all 16027
= 12095 12125
imp 16029 104
ind 38
subst 15556 12125 1 12129 1450
subst 4797 12095 1 16032 14822
intro 16033
mp 16030 16031 16034
= 14860 9
inj 25 8
law 16037
+ 112 6
= 16039 1
subst 16040 14803 9 15793 1450
= 1 16039
addS 17 1
law 16043
refl 16024
law 16045
subst 16042 16024 14860 16044 16046
subst 14863 16024 9 16041 16047
mp 16036 16038 16048
mp 36 1450 16049
intro 16050
intro 16051
gen 16052
mp 16028 16035 16053
gen 16054
gen 16055
mp 41 16023 16056
intro 16057
+ 112 18
= 16059 1
+ 15670 5
= 16061 1
+ 9500 1
+ 17 112
+ 16064 1
= 16065 10229
spec 9449 17 9450
spec 16066 1 16067
= 16061 13
spec 4475 5 4476
refl 19
law 16071
subst 16069 18 9500 16070 16072
subst 16062 16063 31 16068 16073
= 1 16061
+ 15670 1
= 16076 10228
spec 4530 5 4531
spec 16077 1 16078
subst 16075 19 20 16079 16072
subst 16060 19 31 16074 16080
gen 16081
gen 16082
gen 16083
mp 35 16058 16084
intro 16085
+ 17 13
+ 135 17
= 1 16088
spec 4530 1 4531
spec 9448 5 16090
refl 26
law 16092
subst 16089 26 16087 16091 16093
= 16059 113
refl 20
law 16096
subst 16095 8 13 9748 16097
subst 16060 16087 26 16094 16098
subst 16062 20 26 16099 16079
gen 16100
gen 16101
gen 16102
mp 30 16086 16103
intro 16104
+ 18 193
+ 17 14803
= 16106 16107
imp 21 16108
all 16109
+ 8 0
+ 5 12125
= 16111 16112
ind 21
+ 18 0
= 16115 1
= 18 25
= 1 12095
refl 12125
law 16119
subst 16118 12125 1 12129 16120
refl 8
law 16122
subst 16117 1 12125 16121 16123
add0 8
law 16125
subst 16116 8 16112 16124 16126
mp 16113 16114 16127
+ 15670 6
= 16129 1
s 19
s 16061
= 16132 1
s 20
s 16059
= 16135 1
+ 17 9
+ 112 15744
= 16138 113
= 1 14817
subst 16140 14803 9 15793 14833
refl 16137
law 16142
subst 16139 9 14803 16141 16143
= 1 16138
addS 17 8
law 16146
subst 16145 16137 16134 16147 16143
subst 16136 16137 16107 16144 16148
= 16132 193
refl 16131
law 16151
subst 16150 19 20 1450 16152
subst 16133 16134 16107 16149 16153
addS 18 1
law 16155
subst 16130 16131 16107 16154 16156
intro 16157
gen 16158
mp 16110 16128 16159
gen 16160
gen 16161
mp 24 16105 16162
intro 16163
= 14803 12067
imp 14 16165
all 16166
= 12125 2
ind 14
+ 0 5
= 1 16170
refl 2
law 16172
subst 16171 2 1 15576 16173
subst 15554 1 2 16174 12129
mp 16168 16169 16175
= 15744 1
s 13
= 1 12070
spec 11 1 1450
spec 10 5 16180
subst 16179 12067 16178 16181 12141
= 15744 193
refl 9
law 16184
subst 16183 8 13 1450 16185
subst 16177 16178 12067 16182 16186
subst 14818 9 12067 16187 15793
intro 16188
gen 16189
mp 16167 16176 16190
gen 16191
mp 16 16164 16192
intro 16193
+ 6 193
s 14803
= 16195 16196
imp 10 16197
all 16198
+ 193 0
= 16200 12126
ind 10
+ 6 0
= 16203 1
subst 14757 1 12125 16121 14779
add0 193
law 16206
subst 16204 193 12126 16205 16207
mp 16201 16202 16208
+ 168 6
= 16210 1
s 7
s 12073
= 16213 1
s 9
s 15744
= 16216 193
refl 16215
law 16218
subst 16217 9 14803 16141 16219
= 16213 193
refl 16212
law 16222
subst 16221 7 9 1450 16223
subst 16214 16215 16196 16220 16224
addS 6 1
law 16226
subst 16211 16212 16196 16225 16227
intro 16228
gen 16229
mp 16199 16209 16230
gen 16231
mp 12 16194 16232
intro 16233
+ 0 193
= 16235 193
imp 3 16236
all 16237
+ 0 0
= 16239 0
ind 3
add0 0
law 16242
mp 16240 16241 16243
+ 0 6
= 16245 1
s 2
s 16170
= 16248 193
refl 16247
law 16250
subst 16249 2 1 1450 16251
addS 0 1
law 16253
subst 16246 16247 193 16252 16254
intro 16255
gen 16256
mp 16238 16244 16257
mp 4 16234 16258"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 11 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n0)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
