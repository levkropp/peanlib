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
+ 1 3
v n4
= 11 12
imp 13 7
all 14
imp 15 7
+ 5 3
= 17 1
imp 18 7
all 19
imp 20 7
v n2
= 22 0
imp 21 23
v n3
= 25 0
imp 26 23
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 22 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 22
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 25
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 12 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 28 68
s 69
+ 70 3
s 44
* 72 25
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 12 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 50 88
all 89
all 90
s 25
+ 92 3
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 25
= 22 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
+ 28 3
= 123 5
imp 124 7
all 125
imp 126 7
s 5
+ 128 3
* 28 94
= 129 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 127 135
imp 136 7
imp 137 7
imp 122 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 16 143
imp 10 144
imp 145 7
imp 27 146
imp 147 7
imp 148 7
imp 24 149
imp 150 7
+ 22 3
= 152 25
imp 153 7
all 154
imp 155 7
= 45 94
imp 157 7
all 158
imp 159 7
v n9
* 28 161
s 162
+ 163 3
= 164 74
imp 165 7
all 166
imp 167 7
+ 79 162
= 12 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 168 174
imp 175 7
imp 67 176
imp 160 177
all 178
all 179
s 12
* 181 28
s 182
= 93 183
imp 184 7
all 185
imp 186 7
* 3 183
+ 188 25
= 22 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
imp 196 7
imp 180 197
imp 198 7
imp 199 7
imp 43 200
imp 201 7
imp 202 7
all 203
imp 204 7
imp 205 7
all 206
imp 207 7
= 123 12
imp 209 7
all 210
imp 211 7
imp 208 212
imp 156 213
imp 151 214
imp 16 215
imp 10 216
all 217
all 218
all 219
all 220
all 221"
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
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
= 113 51
imp 227 89
all 228
imp 229 89
imp 230 191
= 5 0
imp 232 191
* 51 5
s 234
= 217 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
v n6
= 169 249
imp 250 89
all 251
imp 252 89
* 168 112
s 254
= 7 255
imp 256 89
all 257
imp 258 89
* 1 255
+ 260 5
= 127 261
imp 262 89
all 263
imp 264 89
imp 265 89
imp 259 266
imp 267 89
v n8
* 5 269
s 270
+ 271 1
s 168
* 273 112
s 274
= 272 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 270
= 127 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 268 288
imp 253 289
all 290
all 291
s 112
+ 293 1
s 127
* 295 5
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 112
= 17 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
imp 292 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
= 8 112
imp 323 89
all 324
imp 325 89
* 5 127
= 294 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 326 332
imp 333 89
imp 334 89
imp 322 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 226 340
imp 221 341
imp 342 89
imp 233 343
imp 344 89
imp 345 89
imp 231 346
imp 347 89
imp 348 340
imp 226 349
imp 221 350
all 351
all 352
all 353
= 222 5
imp 355 89
all 356
imp 357 89
= 25 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
= 70 5
imp 366 89
all 367
imp 368 89
imp 192 108
imp 369 370
all 371
all 372
= 169 0
imp 374 89
all 375
imp 376 89
v n5
* 5 378
s 379
+ 380 1
= 381 275
imp 382 89
all 383
imp 384 89
+ 280 379
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 268 393
imp 377 394
all 395
all 396
imp 248 89
imp 397 398
imp 399 89
imp 400 89
imp 248 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 222 6
imp 411 89
all 412
imp 413 89
all 414
= 222 69
imp 416 89
all 417
imp 418 89
imp 358 419
imp 226 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 59 17
imp 440 89
all 441
imp 442 89
imp 326 443
imp 358 444
all 445
imp 121 89
imp 446 447
imp 448 89
imp 449 89
imp 358 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
= 7 293
imp 458 89
all 459
imp 460 89
* 293 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 255 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 259 482
imp 483 89
imp 484 268
all 485
all 486
all 487
all 488
imp 268 89
all 490
imp 491 89
all 492
all 493
all 494
imp 358 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 358 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 222 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
= 59 378
imp 523 89
all 524
imp 525 89
imp 522 526
imp 358 527
all 528
= 25 112
imp 530 89
all 531
imp 532 89
= 7 17
imp 534 89
all 535
imp 536 89
* 168 378
s 538
* 539 5
* 293 378
s 541
* 542 1
s 543
= 540 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 537 551
imp 533 552
imp 529 553
imp 518 554
all 555
all 556
all 557
all 558
s 70
* 5 560
+ 561 1
* 17 562
s 563
s 69
* 565 560
= 564 566
all 567
all 568
all 569
= 59 112
imp 571 89
all 572
imp 573 89
imp 204 574
imp 358 575
all 576
= 7 112
imp 578 89
all 579
imp 580 89
* 6 127
s 582
* 583 1
* 293 127
s 585
* 586 17
s 587
= 584 588
imp 589 89
all 590
imp 591 89
imp 581 592
all 593
imp 594 89
all 595
imp 596 89
imp 577 597
imp 226 598
all 599
all 600
s 462
+ 507 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 293
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
= 169 586
imp 615 89
all 616
imp 617 89
* 1 586
+ 619 17
= 378 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
* 586 1
= 628 5
imp 629 89
all 630
imp 631 89
+ 378 5
= 633 620
imp 634 89
all 635
imp 636 89
imp 637 89
imp 618 638
imp 639 89
imp 632 640
imp 627 641
all 642
all 643
all 644
all 645
all 646
= 222 112
imp 648 89
all 649
imp 650 89
= 59 127
imp 652 89
all 653
imp 654 89
imp 326 655
imp 358 656
all 657
= 5 620
imp 659 89
all 660
imp 661 89
imp 662 89
imp 618 663
imp 664 89
= 169 378
imp 666 89
all 667
imp 668 89
* 168 249
s 670
= 7 671
imp 672 89
all 673
imp 674 89
v n7
* 1 671
+ 677 5
= 676 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
= 112 678
imp 686 89
all 687
imp 688 89
imp 689 89
imp 675 690
imp 691 89
imp 685 692
imp 669 693
all 694
all 695
imp 696 89
imp 665 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 326 702
imp 658 703
imp 651 704
all 705
all 706
all 707
all 708
imp 268 522
all 710
all 711
all 712
all 713
imp 200 537
all 715
all 716
+ 295 1
s 378
= 718 719
imp 720 89
all 721
imp 722 89
+ 296 112
= 724 378
* 295 1
+ 726 17
= 727 378
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 293
imp 738 89
all 739
imp 740 89
+ 462 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 463 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 461 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 268 484
all 763
all 764
all 765
all 766
= 7 586
imp 768 89
all 769
imp 770 89
+ 619 5
= 378 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 627 780
all 781
all 782
all 783
all 784
all 785
= 128 5
imp 787 89
all 788
imp 789 89
* 168 127
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 112 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 685 805
imp 669 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 446 813
imp 358 814
all 815
all 816
all 817
all 818
* 168 676
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 269 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 268
imp 253 835
all 836
all 837
imp 838 89
imp 310 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
all 849
all 850
* 168 269
s 852
= 7 853
imp 854 89
all 855
imp 856 89
v n9
* 1 853
+ 859 5
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 857 865
imp 866 89
imp 867 685
imp 669 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 378 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 685
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 676
s 893
+ 894 1
= 895 275
imp 896 89
all 897
imp 898 89
+ 280 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 268 907
imp 253 908
all 909
all 910
imp 911 311
imp 912 89
imp 913 89
imp 248 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 249
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 378
s 931
+ 932 1
s 295
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 248 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
all 964
imp 922 89
all 966
imp 967 89
all 968
all 969
* 5 249
s 971
+ 972 1
= 973 275
imp 974 89
all 975
imp 976 89
+ 280 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 268 985
imp 377 986
all 987
all 988
= 294 235
imp 990 89
all 991
imp 992 89
+ 240 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 248 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 294 936
imp 1018 89
all 1019
imp 1020 89
+ 941 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 930 1030
imp 1031 89
imp 1032 89
imp 248 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 676
imp 1042 89
all 1043
imp 1044 89
imp 1045 289
all 1046
all 1047
* 719 5
s 1049
= 294 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 718 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 248 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 858
s 1118
+ 1119 1
= 1120 275
imp 1121 89
all 1122
imp 1123 89
+ 280 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 268 1132
imp 253 1133
all 1134
all 1135
imp 1136 311
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 269 249
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 378 112
s 1156
+ 1157 1
+ 249 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 248 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 922 1190
all 1191
all 1192
all 1193
= 169 269
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 923 5
s 1202
= 718 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 248 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 248 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 369
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 358
all 1251
all 1252
imp 358 1253
all 1254
= 222 378
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
v n10
* 5 1269
s 1270
+ 1271 1
= 1272 275
imp 1273 89
all 1274
imp 1275 89
+ 280 1270
= 127 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 268 1284
imp 1198 1285
all 1286
all 1287
= 294 1203
imp 1289 89
all 1290
imp 1291 89
+ 1208 112
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1288 1301
imp 1302 89
imp 1303 89
imp 248 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 8 378
imp 1313 89
all 1314
imp 1315 89
+ 719 1
= 1317 971
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 1324 89
imp 1312 1325
imp 1326 89
imp 1327 89
all 1328
+ 378 1
= 1330 51
imp 1331 89
all 1332
imp 1333 89
= 17 0
imp 1334 1335
= 112 0
imp 1337 1335
= 217 378
imp 1339 89
all 1340
imp 1341 89
imp 1329 89
imp 518 1343
imp 1342 1344
imp 1345 89
imp 1338 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
= 217 249
imp 1352 89
all 1353
imp 1354 89
+ 249 1
= 1356 51
imp 1357 89
all 1358
imp 1359 89
imp 1360 191
= 127 0
imp 1362 191
v n11
* 5 1364
s 1365
+ 1366 1
= 1367 275
imp 1368 89
all 1369
imp 1370 89
+ 280 1365
= 127 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 268 1379
imp 253 1380
all 1381
all 1382
imp 1383 311
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
= 8 249
imp 1395 89
all 1396
imp 1397 89
+ 923 1
= 1399 893
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 1406 89
imp 1394 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1259 1412
imp 1355 1413
imp 1414 89
imp 1363 1415
imp 1416 89
imp 1417 89
imp 1361 1418
imp 1419 89
imp 1420 1412
imp 1259 1421
imp 1355 1422
= 217 676
imp 1424 89
all 1425
imp 1426 89
+ 676 1
= 1428 51
imp 1429 89
all 1430
imp 1431 89
imp 1432 191
v n12
* 5 1434
s 1435
+ 1436 1
= 1437 275
imp 1438 89
all 1439
imp 1440 89
+ 280 1435
= 127 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 268 1449
imp 253 1450
all 1451
all 1452
imp 1453 311
imp 1454 89
imp 1455 89
imp 248 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 294 270
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 326 1469
imp 1470 89
imp 1471 89
imp 1464 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 226 1477
imp 1427 1478
imp 1479 89
imp 233 1480
imp 1481 89
imp 1482 89
imp 1433 1483
imp 1484 89
imp 1485 1477
imp 226 1486
imp 1427 1487
all 1488
hyp
spec 353 127 1490
spec 1489 112 1491
spec 1423 17 1492
mp 1342 1493 1490
mp 518 1494 1490
mp 1351 1495 1490
= 25 378
imp 1497 89
all 1498
imp 1499 89
= 128 17
imp 1501 89
all 1502
imp 1503 89
imp 108 790
imp 1504 1505
all 1506
spec 125 5 1490
spec 1507 1 1508
spec 123 127 1509
imp 1045 1285
all 1511
all 1512
imp 1513 1100
imp 1514 89
imp 1515 89
imp 248 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 113 127
imp 1525 89
all 1526
imp 1527 89
= 222 249
imp 1529 89
all 1530
imp 1531 89
= 222 676
imp 1533 89
all 1534
imp 1535 89
= 128 378
imp 1537 89
all 1538
imp 1539 89
imp 1198 1380
all 1541
all 1542
= 1317 1203
imp 1544 89
all 1545
imp 1546 89
+ 1208 378
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1543 1556
imp 1557 89
imp 1558 89
imp 248 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 169 858
imp 1568 89
all 1569
imp 1570 89
imp 1571 1380
all 1572
all 1573
s 676
* 1575 5
s 1576
= 294 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 112
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 1574 1591
imp 1592 89
imp 1593 89
imp 248 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 121
imp 1567 1603
imp 1540 1604
imp 1536 1605
= 222 269
imp 1607 89
all 1608
imp 1609 89
= 1330 249
imp 1611 89
all 1612
imp 1613 89
imp 1571 1450
all 1615
all 1616
= 718 1577
imp 1618 89
all 1619
imp 1620 89
+ 1582 127
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1617 1630
imp 1631 89
imp 1632 89
imp 248 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
= 169 1269
imp 1642 89
all 1643
imp 1644 89
imp 1645 1450
all 1646
all 1647
s 269
* 1649 5
s 1650
= 294 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 112
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1648 1665
imp 1666 89
imp 1667 89
imp 248 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 108
imp 1641 1677
imp 1614 1678
imp 1610 1679
all 1680
= 222 858
imp 1682 89
all 1683
imp 1684 89
= 1356 112
imp 1686 89
all 1687
imp 1688 89
v n13
* 5 1690
s 1691
+ 1692 1
= 1693 275
imp 1694 89
all 1695
imp 1696 89
+ 280 1691
= 127 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 268 1705
imp 1645 1706
all 1707
all 1708
= 718 1651
imp 1710 89
all 1711
imp 1712 89
+ 1656 127
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
imp 1709 1722
imp 1723 89
imp 1724 89
imp 248 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1045 1706
all 1734
all 1735
imp 1736 1064
imp 1737 89
imp 1738 89
imp 248 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 108
imp 1733 1748
imp 1689 1749
imp 1685 1750
all 1751
all 1752
= 222 1269
imp 1754 89
all 1755
imp 1756 89
v n14
* 5 1758
s 1759
+ 1760 1
= 1761 275
imp 1762 89
all 1763
imp 1764 89
+ 280 1759
= 127 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1765 1771
imp 1772 89
imp 268 1773
imp 1198 1774
all 1775
all 1776
imp 1777 1217
imp 1778 89
imp 1779 89
imp 248 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1045 1774
all 1789
all 1790
imp 1791 1064
imp 1792 89
imp 1793 89
imp 248 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 108
imp 1788 1803
imp 132 1804
imp 1757 1805
all 1806
all 1807
all 1808
spec 1267 378 1490
spec 1809 17 1810
spec 1753 112 1811
spec 1681 5 1812
spec 1606 1 1813
= 222 216
imp 1815 89
all 1816
imp 1817 89
= 217 5
imp 1819 89
all 1820
imp 1821 89
imp 1822 358
imp 1818 1823
imp 108 358
imp 226 1825
all 1826
spec 125 51 1490
spec 1827 216 1828
spec 1824 378 1829
spec 102 51 1490
mp 1818 1830 1831
mp 1355 1832 1490
mp 1532 1814 1833
mp 1528 1834 1490
mp 1524 1835 1490
mp 1312 1836 1490
mp 108 1510 1837
mp 1316 1838 1490
intro 1839
mp 1321 1490 1490
intro 1841
intro 1842
mp 1323 1490 1843
intro 1844
dne 1845
mp 1321 1840 1846
intro 1847
mp 1316 1490 1490
intro 1849
intro 1850
mp 1323 1490 1851
intro 1852
dne 1853
mp 1316 1848 1854
intro 1855
mp 1324 1490 1490
intro 1857
intro 1858
mp 1326 1490 1859
intro 1860
dne 1861
mp 1324 1856 1862
intro 1863
mp 1312 1490 1490
intro 1865
intro 1866
mp 1326 1490 1867
intro 1868
dne 1869
mp 1312 1864 1870
intro 1871
mp 1327 1872 1490
mp 1500 1490 1873
intro 1874
gen 1875
mp 1329 1496 1876
intro 1877
dne 1878
intro 1879
intro 1880
intro 1881
intro 1882
intro 1883
gen 1884
gen 1885
gen 1886
gen 1887
gen 1888
intro 1889
= 424 5
imp 1891 89
all 1892
imp 1893 89
imp 192 121
imp 1894 1895
spec 372 5 1490
spec 1896 1 1897
= 1330 127
imp 1899 89
all 1900
imp 1901 89
imp 1571 1285
all 1903
all 1904
= 1317 1577
imp 1906 89
all 1907
imp 1908 89
+ 1582 378
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 248 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1312 1894
imp 1929 1930
imp 1902 1931
= 1356 378
imp 1933 89
all 1934
imp 1935 89
imp 1645 1380
all 1937
all 1938
imp 1939 1722
imp 1940 89
imp 1941 89
imp 248 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1602 369
imp 1950 1951
imp 1936 1952
all 1953
= 1428 112
imp 1955 89
all 1956
imp 1957 89
= 169 1364
imp 1959 89
all 1960
imp 1961 89
imp 1962 1450
all 1963
all 1964
s 858
* 1966 5
s 1967
= 718 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 127
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1965 1982
imp 1983 89
imp 1984 89
imp 248 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1045 1450
all 1994
all 1995
imp 1996 1064
imp 1997 89
imp 1998 89
imp 248 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 369
imp 1993 2008
imp 1958 2009
all 2010
all 2011
imp 1198 1706
all 2013
all 2014
imp 2015 1217
imp 2016 89
imp 2017 89
imp 248 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1747 369
imp 2026 2027
imp 132 2028
all 2029
all 2030
all 2031
spec 1249 127 1490
spec 2032 112 2033
spec 2012 17 2034
spec 1954 5 2035
spec 1932 1 2036
mp 132 2037 1490
mp 1228 2038 1490
mp 1242 2039 1490
mp 369 1898 2040
= 0 1
imp 2042 89
imp 358 2043
spec 189 0 1490
spec 2044 1 2045
imp 1312 358
imp 1394 358
all 2048
spec 1254 127 1490
mp 1259 2050 1490
spec 2049 17 2051
spec 2047 1 2052
mp 1242 2053 1490
mp 358 2046 2054
= 1 5
refl 1
law 2057
subst 2056 1 0 1490 2058
mp 2042 2055 2059
intro 2060
mp 192 2041 2061
intro 2062
intro 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
mp 1268 1890 2071
intro 2072
imp 1041 358
all 2074
imp 1252 2075
all 2076
imp 1013 358
all 2078
ind 1252
imp 377 908
all 2081
all 2082
imp 2083 1002
imp 2084 89
imp 2085 89
imp 248 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 1014
spec 1016 5 1490
spec 2095 1 2096
mp 1013 2097 1490
subst 2056 1 51 2098 2058
spec 92 51 1490
subst 358 51 1 2099 2100
intro 2101
gen 2102
mp 2079 2080 2103
= 169 1575
imp 2105 89
all 2106
imp 2107 89
imp 2108 289
all 2109
all 2110
s 719
* 2112 5
s 2113
= 294 2114
imp 2115 89
all 2116
imp 2117 89
* 1 2114
+ 2119 112
= 17 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2118 2125
imp 2126 89
imp 2127 89
imp 2111 2128
imp 2129 89
imp 2130 89
imp 248 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 1201 1301
imp 2140 89
imp 2141 89
imp 248 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
* 1 127
= 5 2151
imp 2152 89
imp 2150 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2139 2158
imp 927 1133
all 2160
all 2161
imp 2162 1030
imp 2163 89
imp 2164 89
imp 248 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 1513 1064
imp 2174 89
imp 2175 89
imp 248 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
* 1 378
= 5 2185
imp 2186 89
imp 2184 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2173 2192
all 2193
spec 1086 17 1490
spec 2194 5 2195
spec 2159 1 2196
mp 1041 2197 1490
= 1 17
mp 1077 1490 1490
intro 2200
intro 2201
mp 1079 1490 2202
intro 2203
dne 2204
refl 5
law 2206
subst 2199 5 1076 2205 2207
spec 422 1 1490
spec 421 112 2209
imp 2150 358
spec 2211 1 1490
mp 1075 1490 1490
intro 2213
intro 2214
mp 1079 1490 2215
intro 2216
dne 2217
mp 1075 2212 2218
mp 358 2210 2219
mp 518 2220 1490
subst 358 1076 5 2208 2221
mp 226 1490 2222
intro 2223
gen 2224
mp 1082 2198 2225
intro 2226
dne 2227
intro 2228
gen 2229
intro 2230
gen 2231
mp 2077 2104 2232
intro 2233
gen 2234
mp 1255 2073 2235
intro 2236
imp 1394 89
all 2238
imp 1464 89
all 2240
imp 2241 89
spec 969 378 1490
spec 2242 1 2243
* 127 1
= 2245 112
imp 2246 89
all 2247
imp 2248 89
* 378 1
= 2250 5
imp 2251 89
all 2252
imp 2253 89
imp 1574 1918
imp 2255 89
imp 2256 89
imp 248 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
* 249 112
s 2266
+ 2267 1
= 2268 1577
imp 2269 89
all 2270
imp 2271 89
+ 1582 2266
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 1574 2281
imp 2282 89
imp 2283 89
imp 248 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 676 127
s 2293
+ 2294 1
= 2295 1651
imp 2296 89
all 2297
imp 2298 89
+ 1656 2293
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 2307 89
imp 1648 2308
imp 2309 89
imp 2310 89
imp 248 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 127 5
= 2320 1
imp 1676 2321
imp 2319 2322
imp 1962 1706
all 2324
all 2325
imp 2326 1982
imp 2327 89
imp 2328 89
imp 248 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
= 294 1968
imp 2338 89
all 2339
imp 2340 89
+ 1973 112
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 2349 89
imp 2326 2350
imp 2351 89
imp 2352 89
imp 248 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 104
imp 2337 2362
all 2363
imp 1791 1100
imp 2365 89
imp 2366 89
imp 248 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 1802 104
imp 2375 2376
all 2377
all 2378
spec 1116 249 1490
spec 2379 127 2380
spec 2364 424 2381
spec 2323 17 2382
imp 669 1450
all 2384
all 2385
* 293 5
s 2387
= 2295 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 2293
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2386 2402
imp 2403 89
imp 2404 89
imp 248 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
+ 1364 676
= 169 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 1450
all 2419
all 2420
* 676 112
s 2422
+ 2423 1
+ 858 378
s 2425
* 2426 5
s 2427
= 2424 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 2422
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2421 2442
imp 2443 89
imp 2444 89
imp 248 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2007 2453
imp 253 1706
all 2455
all 2456
imp 2457 311
imp 2458 89
imp 2459 89
imp 248 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
+ 1434 249
= 169 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 1706
all 2474
all 2475
* 269 112
s 2477
+ 2478 1
+ 1269 127
s 2480
* 2481 5
s 2482
= 2479 2483
imp 2484 89
all 2485
imp 2486 89
* 1 2483
+ 2488 2477
= 17 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2487 2494
imp 2495 89
imp 2496 89
imp 2476 2497
imp 2498 89
imp 2499 89
imp 248 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2468 2508
all 2509
= 1399 1651
imp 2511 89
all 2512
imp 2513 89
+ 1656 249
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 1939 2523
imp 2524 89
imp 2525 89
imp 248 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1965 2350
imp 2535 89
imp 2536 89
imp 248 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 253 1774
all 2546
all 2547
imp 2548 311
imp 2549 89
imp 2550 89
imp 248 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
+ 1690 249
= 169 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 1774
all 2565
all 2566
+ 1364 127
s 2568
* 2569 5
s 2570
= 1158 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 1156
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 89
imp 2567 2585
imp 2586 89
imp 2587 89
imp 248 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2559 2596
all 2597
all 2598
imp 2545 2599
v n15
* 5 2601
s 2602
+ 2603 1
= 2604 275
imp 2605 89
all 2606
imp 2607 89
+ 280 2602
= 127 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 268 2616
imp 253 2617
all 2618
all 2619
imp 2620 311
imp 2621 89
imp 2622 89
imp 248 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 1152 2617
all 2632
all 2633
imp 2634 1176
imp 2635 89
imp 2636 89
imp 248 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2631 2645
all 2646
all 2647
imp 2468 2648
all 2649
spec 1193 249 1490
spec 2650 378 2651
spec 2600 112 2652
mp 2534 2653 1490
spec 2510 5 2654
spec 2454 1 2655
mp 1394 2656 1490
subst 2413 633 127 1490 2657
mp 2292 2383 2658
mp 2265 2659 1490
= 424 424
= 2245 2320
imp 2662 89
spec 2663 1 1490
refl 424
law 2665
mp 2661 2664 2666
intro 2667
subst 2254 424 17 2660 2668
mp 2249 1490 2669
intro 2670
gen 2671
mp 2239 2244 2672
intro 2673
dne 2674
mp 428 1490 2675
intro 2676
gen 2677
mp 131 1490 2678
intro 2679
dne 2680
intro 2681
intro 2682
intro 2683
gen 2684
gen 2685
gen 2686
gen 2687
gen 2688
mp 1250 2237 2689
intro 2690
+ 269 923
= 169 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 1133
all 2697
all 2698
+ 249 295
s 2700
* 2701 5
s 2702
= 1158 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 1156
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 89
imp 2699 2717
imp 2718 89
imp 2719 89
imp 248 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2173 2728
all 2729
imp 1189 2730
all 2731
imp 377 289
all 2733
all 2734
imp 2735 1002
imp 2736 89
imp 2737 89
imp 248 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
+ 676 0
= 169 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 289
all 2752
all 2753
* 127 112
s 2755
+ 2756 1
+ 378 0
s 2758
* 2759 5
s 2760
= 2757 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 2755
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2754 2775
imp 2776 89
imp 2777 89
imp 248 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2746 2786
all 2787
ind 1189
+ 269 0
= 169 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 1133
all 2795
all 2796
+ 249 0
s 2798
* 2799 5
s 2800
= 294 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 112
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2797 2815
imp 2816 89
imp 2817 89
imp 248 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 1 69
= 70 17
imp 377 1133
all 2829
all 2830
imp 2831 1002
imp 2832 89
imp 2833 89
imp 248 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 1014
spec 1016 112 1490
spec 2843 1 2844
mp 2746 2845 1490
subst 2056 1 51 2846 2058
spec 53 5 1490
subst 2828 51 1 2847 2848
refl 59
law 2850
subst 2827 59 5 2849 2851
imp 669 1133
all 2853
all 2854
= 1317 2388
imp 2856 89
all 2857
imp 2858 89
+ 2393 378
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
imp 2855 2868
imp 2869 89
imp 2870 89
imp 248 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
+ 17 0
+ 112 0
= 1 2881
add0 17
law 2883
refl 2880
law 2885
subst 2882 2880 17 2884 2886
subst 2879 17 2880 2887 1490
subst 2826 5 59 2852 2888
intro 2889
gen 2890
mp 2788 2789 2891
imp 2108 1285
all 2893
all 2894
imp 2895 2128
imp 2896 89
imp 2897 89
imp 248 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 1543 1301
imp 2907 89
imp 2908 89
imp 248 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
* 1 249
= 5 2918
imp 2919 89
imp 2917 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2906 2925
imp 927 1380
all 2927
all 2928
imp 2929 1030
imp 2930 89
imp 2931 89
imp 248 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
* 1 676
= 5 2941
imp 2942 89
imp 2007 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2940 2948
all 2949
spec 1086 127 1490
spec 2950 5 2951
spec 2926 1 2952
mp 2173 2953 1490
+ 858 1575
= 169 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 1285
all 2960
all 2961
* 249 127
s 2963
+ 2964 1
+ 676 719
s 2966
* 2967 5
s 2968
= 2965 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 2963
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2962 2983
imp 2984 89
imp 2985 89
imp 248 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 1269 1649
= 169 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 1380
all 3000
all 3001
s 2692
* 3003 5
s 3004
= 294 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 112
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 89
imp 3002 3019
imp 3020 89
imp 3021 89
imp 248 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
* 424 378
* 2320 249
= 3032 1
* 112 2185
* 127 971
= 3035 2245
subst 2199 5 2185 1490 2207
refl 3034
law 3038
subst 3036 2185 5 3037 3039
* 1 931
= 1 3035
= 3035 1
* 1076 378
* 327 1
* 5 2245
= 3045 3046
spec 86 1 1490
spec 85 112 3048
spec 3047 378 3049
= 3032 2918
= 2245 2151
spec 66 112 1490
spec 3052 1 3053
refl 3031
law 3055
subst 3051 424 1076 3054 3056
= 1 3032
* 2320 1
* 127 59
= 3059 3060
* 378 5
* 3062 1
* 378 59
= 3063 3064
all 3065
spec 86 112 1490
spec 3066 1 3067
spec 3061 378 3068
subst 3058 3031 3034 3069 3056
subst 3043 3031 3044 3057 3070
subst 3043 3044 3041 3050 3071
subst 3042 3034 3041 3072 3039
subst 3033 3044 3041 3050 3057
subst 3033 3041 3034 3073 3074
subst 3033 3034 148 3040 3075
imp 669 1380
all 3077
all 3078
* 2293 858
s 3080
+ 3081 1
= 3082 2388
imp 3083 89
all 3084
imp 3085 89
+ 2393 3080
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 3079 3095
imp 3096 89
imp 3097 89
imp 248 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
s 133
+ 127 168
+ 378 112
s 3109
= 3110 1
+ 17 127
+ 51 3112
+ 378 293
= 1 3114
= 3114 1
+ 51 17
+ 127 3117
+ 51 112
+ 378 3119
= 3120 1
+ 51 133
+ 51 3109
= 3123 222
+ 1 378
= 1330 3125
spec 15 127 1490
spec 3126 17 3127
refl 3122
law 3129
subst 3124 133 3112 3128 3130
+ 378 222
+ 51 1330
= 3132 3133
+ 249 8
+ 5 1356
= 3135 3136
all 3137
spec 34 127 1490
spec 3138 51 3139
spec 3134 17 3140
subst 3121 3122 3113 3131 3141
= 3114 1330
= 293 1
+ 17 51
+ 1 112
= 113 3146
spec 15 17 1490
spec 3147 51 3148
+ 112 51
= 1 3150
= 3150 1
s 2880
s 2881
= 3154 193
refl 3153
law 3156
subst 3155 2880 17 2884 3157
addS 17 0
law 3159
subst 3152 3153 168 3158 3160
refl 3145
law 3162
subst 3151 3145 168 3161 3163
subst 3144 3145 3117 3149 3164
refl 3108
law 3166
subst 3143 168 3117 3165 3167
subst 3116 3118 3113 3142 3168
subst 3115 3108 3113 3169 3167
+ 3112 51
+ 112 378
+ 3172 51
= 3173 1
+ 51 127
+ 17 3175
+ 112 222
+ 51 113
= 3177 3178
+ 127 8
+ 5 128
= 3180 3181
all 3182
spec 34 17 1490
spec 3183 51 3184
spec 3179 127 3185
+ 127 51
+ 17 3187
+ 378 51
+ 112 3189
= 3190 113
spec 3126 51 3127
refl 3188
law 3193
subst 3191 3187 3175 3192 3194
+ 3172 1
+ 112 1330
= 3196 3197
+ 127 5
+ 3199 1
= 3200 3180
all 3201
spec 23 17 1490
spec 3202 127 3203
spec 3198 51 3204
subst 3174 3188 3176 3195 3205
subst 3174 3176 3113 3186 3206
s 3112
= 1 3173
+ 3112 0
s 3210
+ 3172 0
s 3212
= 3213 193
add0 3112
law 3215
refl 3211
law 3217
subst 3214 3210 3112 3216 3218
addS 3112 0
law 3220
subst 3174 3211 3208 3219 3221
refl 3171
law 3223
subst 3209 3171 3208 3222 3224
= 3110 193
refl 3107
law 3227
subst 3226 133 3112 3128 3228
subst 3111 3208 3171 3225 3229
subst 3111 3171 3113 3207 3230
subst 3111 3113 3108 3170 3231
+ 858 676
= 169 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 1285
all 3238
all 3239
+ 676 378
s 3241
* 3242 5
s 3243
= 2268 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 2266
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3260 89
imp 248 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
+ 1269 269
= 169 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 1380
all 3275
all 3276
s 1148
* 3278 5
s 3279
= 294 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 112
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3277 3294
imp 3295 89
imp 3296 89
imp 248 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
s 3270
= 169 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 1380
all 3311
all 3312
* 112 858
s 3314
+ 3315 1
s 3278
* 3317 5
s 3318
= 3316 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 3314
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 89
imp 3313 3333
imp 3334 89
imp 3335 89
imp 248 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3305 3344
imp 927 1450
all 3346
all 3347
* 112 1269
s 3349
+ 3350 1
= 3351 936
imp 3352 89
all 3353
imp 3354 89
+ 941 3349
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 3348 3364
imp 3365 89
imp 3366 89
imp 248 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 1464 3375
all 3376
spec 964 378 1490
spec 3377 133 3378
spec 3345 424 3379
= 2424 3280
imp 3381 89
all 3382
imp 3383 89
+ 3285 2422
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3384 3390
imp 3391 89
imp 3392 89
imp 3277 3393
imp 3394 89
imp 3395 89
imp 248 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 2917 3404
spec 3405 1 1490
mp 2184 3406 1490
mp 3269 3380 3407
subst 3106 3107 3108 3232 3408
subst 3030 3031 148 3076 3409
intro 3410
mp 2186 1490 1490
intro 3412
intro 3413
mp 2188 1490 3414
intro 3415
dne 3416
mp 2186 3411 3417
intro 3418
mp 2184 1490 1490
intro 3420
intro 3421
mp 2188 1490 3422
intro 3423
dne 3424
mp 2184 3419 3425
intro 3426
mp 2189 3427 1490
mp 2994 1490 3428
intro 3429
gen 3430
mp 2191 2954 3431
intro 3432
dne 3433
intro 3434
gen 3435
intro 3436
gen 3437
mp 2732 2892 3438
intro 3439
gen 3440
gen 3441
gen 3442
mp 1194 2691 3443
intro 3444
= 718 2114
imp 3446 89
all 3447
imp 3448 89
+ 2119 127
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 2111 3458
imp 3459 89
imp 3460 89
imp 248 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 2139 104
imp 3469 3470
all 3471
all 3472
imp 1115 3473
all 3474
= 718 235
imp 3476 89
all 3477
imp 3478 89
+ 240 127
= 17 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
imp 3487 89
imp 2083 3488
imp 3489 89
imp 3490 89
imp 248 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 2094 104
imp 3499 3500
all 3501
all 3502
ind 1115
= 17 1
imp 2746 1014
spec 1016 17 1490
spec 3506 1 3507
mp 2094 3508 1490
subst 2056 1 51 3509 2058
spec 3506 5 3507
mp 3499 3511 1490
subst 3505 51 1 3510 3512
intro 3513
intro 3514
gen 3515
gen 3516
mp 3503 3504 3517
= 17 2151
imp 3519 89
imp 2150 3520
imp 3521 89
imp 3522 89
all 3523
= 169 1649
imp 3525 89
all 3526
imp 3527 89
imp 3528 1133
all 3529
all 3530
s 923
* 3532 5
s 3533
= 294 3534
imp 3535 89
all 3536
imp 3537 89
* 1 3534
+ 3539 112
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
imp 3547 89
imp 3531 3548
imp 3549 89
imp 3550 89
imp 248 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 1905 1591
imp 3560 89
imp 3561 89
imp 248 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 2187
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3559 3575
imp 927 1285
all 3577
all 3578
imp 3579 1030
imp 3580 89
imp 3581 89
imp 248 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 1045 1380
all 3591
all 3592
imp 3593 1064
imp 3594 89
imp 3595 89
imp 248 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 2920
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3590 3609
all 3610
spec 1086 112 1490
spec 3611 17 3612
spec 3576 5 3613
mp 3469 3614 1490
= 17 2185
imp 3616 89
imp 3570 3617
imp 3618 89
imp 3619 89
all 3620
= 718 3534
imp 3622 89
all 3623
imp 3624 89
+ 3539 127
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 3633 89
imp 3531 3634
imp 3635 89
imp 3636 89
imp 248 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
= 169 1966
imp 3646 89
all 3647
imp 3648 89
imp 3649 1285
all 3650
all 3651
s 1575
* 3653 5
s 3654
= 294 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 112
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
imp 3668 89
imp 3652 3669
imp 3670 89
imp 3671 89
imp 248 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 1939 1665
imp 3681 89
imp 3682 89
imp 248 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 2920
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3680 3696
spec 2950 112 2951
spec 3697 5 3698
mp 3645 3699 1490
= 112 17
= 127 1
* 17 249
= 3703 1
= 1 112
mp 3616 1490 1490
intro 3706
intro 3707
mp 3618 1490 3708
intro 3709
dne 3710
refl 17
law 3712
subst 3705 17 2185 3711 3713
= 3703 2918
imp 1905 1630
imp 3716 89
imp 3717 89
imp 248 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
= 1317 1651
imp 3727 89
all 3728
imp 3729 89
+ 1656 378
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 89
imp 1939 3739
imp 3740 89
imp 3741 89
imp 248 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3691 3505
imp 3750 3751
imp 2545 104
imp 1993 3753
all 3754
spec 3755 5 1490
spec 3752 1 3756
= 112 379
imp 3758 89
imp 3726 3759
mp 3726 1490 1490
intro 3761
intro 3762
mp 3760 1490 3763
intro 3764
dne 3765
mp 3726 3757 3766
mp 3570 1490 1490
intro 3768
intro 3769
mp 3618 1490 3770
intro 3771
dne 3772
mp 3570 3767 3773
refl 379
law 3775
subst 3715 5 1 3774 3776
subst 3704 2185 17 3714 3777
mp 3758 1490 1490
intro 3779
intro 3780
mp 3760 1490 3781
intro 3782
dne 3783
subst 3702 379 17 3778 3784
mp 3701 1490 3785
intro 3786
gen 3787
mp 3621 3700 3788
intro 3789
dne 3790
mp 37 1490 3791
intro 3792
gen 3793
mp 3524 3615 3794
intro 3795
dne 3796
intro 3797
intro 3798
gen 3799
gen 3800
intro 3801
gen 3802
mp 3475 3518 3803
gen 3804
mp 1117 3445 3805
intro 3806
imp 3524 89
= 112 2185
imp 3809 89
imp 3570 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
* 719 17
s 3816
= 7 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 5
= 112 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 89
all 3831
= 378 261
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 259 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
all 3842
spec 494 5 1490
spec 3843 1 3844
spec 492 112 3845
= 127 2918
imp 3847 89
imp 3691 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
spec 3851 1 1490
= 127 241
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 239 3859
imp 3860 89
= 249 261
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 259 3866
imp 3867 89
= 249 1125
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 1124 3873
imp 3874 89
imp 3868 3875
imp 1198 3876
all 3877
all 3878
= 169 1203
imp 3880 89
all 3881
imp 3882 89
+ 1208 17
= 127 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 3879 3892
imp 3893 89
imp 3894 89
imp 3861 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
spec 3568 17 1490
* 51 17
s 3902
= 217 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 51
= 112 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
* 273 127
s 3917
= 272 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 270
= 378 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 882 3931
imp 1045 3932
all 3933
all 3934
imp 3935 3831
imp 3936 89
imp 3937 89
imp 3916 3938
imp 3939 89
spec 3898 5 1490
mp 3916 1490 1490
= 294 1649
imp 3943 89
all 3944
imp 3945 89
= 7 542
imp 3947 89
all 3948
imp 3949 89
* 1 542
+ 3951 5
= 249 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
s 293
* 3960 378
s 3961
= 1120 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 1118
= 249 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3959 3975
imp 3946 3976
* 273 249
s 3978
= 1272 3979
imp 3980 89
all 3981
imp 3982 89
* 1 3979
+ 3984 1270
= 676 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3983 3990
imp 3991 89
imp 685 3992
imp 3649 3993
all 3994
spec 3995 5 1490
spec 3977 1 3996
= 1428 1575
imp 3998 89
all 3999
imp 4000 89
= 294 269
imp 4002 89
all 4003
imp 4004 89
+ 269 1
= 4006 5
imp 4007 89
all 4008
imp 4009 89
= 294 5
imp 4011 89
all 4012
imp 4013 89
imp 4010 4014
imp 4005 4015
= 718 17
imp 4017 89
all 4018
imp 4019 89
= 718 5
imp 4021 89
all 4022
imp 4023 89
imp 108 4024
imp 4020 4025
all 4026
spec 125 6 1490
spec 4027 249 4028
spec 4016 923 4029
mp 1045 4030 1490
spec 102 249 1490
mp 4001 4031 4032
mp 2108 3997 4033
mp 882 4034 1490
intro 4035
intro 4036
gen 4037
gen 4038
mp 3935 1490 4039
mp 3830 4040 1490
intro 4041
mp 3937 3942 4042
intro 4043
mp 3940 3941 4044
intro 4045
mp 3900 3901 4046
intro 4047
mp 3570 1490 4048
* 2112 17
s 4050
= 973 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 971
= 112 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
= 718 4051
imp 4065 89
all 4066
imp 4067 89
+ 4056 127
= 112 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
* 3532 112
s 4077
= 1317 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 378
= 127 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 7 4078
imp 4092 89
all 4093
imp 4094 89
+ 4083 5
= 127 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
imp 4103 3702
imp 4091 4104
* 3653 127
s 4106
= 169 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 17
= 378 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
= 7 4107
imp 4121 89
all 4122
imp 4123 89
+ 4112 5
= 378 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 104
imp 4120 4133
all 4134
= 169 542
imp 4136 89
all 4137
imp 4138 89
+ 3951 17
= 249 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4139 4145
imp 4146 89
imp 3959 104
imp 4147 4148
all 4149
all 4150
= 676 620
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 618 4156
imp 4157 89
= 676 772
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 771 4163
imp 4164 89
imp 4165 104
imp 4158 4166
all 4167
all 4168
all 4169
spec 785 17 1490
spec 4170 5 4171
spec 4151 295 4172
spec 4135 112 4173
spec 4105 2185 4174
mp 4076 4175 1490
= 1317 719
imp 4177 89
all 4178
imp 4179 89
= 1399 923
imp 4181 89
all 4182
imp 4183 89
* 923 112
s 4185
= 7 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 5
= 127 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
= 895 4078
imp 4200 89
all 4201
imp 4202 89
+ 4083 893
= 127 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4199 4211
imp 4184 4212
imp 2108 3932
all 4214
spec 4215 127 1490
spec 4213 1 4216
spec 92 295 1490
mp 4180 4217 4218
mp 3830 4219 1490
mp 4064 4176 4220
mp 3809 4049 4221
intro 4222
mp 3812 3854 4223
intro 4224
mp 3853 1490 4225
intro 4226
gen 4227
mp 3832 3846 4228
intro 4229
dne 4230
intro 4231
mp 1029 1490 1490
intro 4233
intro 4234
mp 1031 1490 4235
intro 4236
dne 4237
mp 1029 4232 4238
intro 4239
mp 930 1490 1490
intro 4241
intro 4242
mp 1031 1490 4243
intro 4244
dne 4245
mp 930 4240 4246
intro 4247
mp 1032 1490 1490
intro 4249
intro 4250
mp 1034 1490 4251
intro 4252
dne 4253
mp 1032 4248 4254
intro 4255
mp 248 1490 1490
intro 4257
intro 4258
mp 1034 1490 4259
intro 4260
dne 4261
mp 248 4256 4262
intro 4263
mp 1035 4264 1490
mp 3815 1490 4265
intro 4266
gen 4267
mp 1037 1490 4268
intro 4269
dne 4270
mp 3808 1490 4271
intro 4272
gen 4273
mp 1040 1490 4274
intro 4275
dne 4276
intro 4277
gen 4278
gen 4279
gen 4280
mp 1087 3807 4281
intro 4282
= 5 51
= 17 51
= 718 3903
imp 4286 89
all 4287
imp 4288 89
+ 3908 127
= 112 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
= 7 3903
imp 4298 89
all 4299
imp 4300 89
+ 3908 5
= 112 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
= 112 1
imp 4309 4310
imp 4297 4311
* 51 112
s 4313
= 169 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 17
= 127 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
= 7 4314
imp 4328 89
all 4329
imp 4330 89
+ 4319 5
= 127 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 104
imp 4327 4340
all 4341
= 249 620
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 618 4347
imp 4348 89
= 249 772
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 771 4354
imp 4355 89
imp 4356 104
imp 4349 4357
all 4358
all 4359
all 4360
spec 785 5 1490
spec 4361 1 4362
spec 783 0 4363
spec 4342 17 4364
spec 4312 51 4365
mp 1001 4366 1490
mp 248 4367 1490
intro 4368
mp 1001 1490 1490
intro 4370
intro 4371
mp 1003 1490 4372
intro 4373
dne 4374
mp 1001 4369 4375
intro 4376
mp 989 1490 1490
intro 4378
intro 4379
mp 1003 1490 4380
intro 4381
dne 4382
mp 989 4377 4383
intro 4384
mp 1004 1490 1490
intro 4386
intro 4387
mp 1006 1490 4388
intro 4389
dne 4390
mp 1004 4385 4391
intro 4392
mp 1006 1490 4259
intro 4394
dne 4395
mp 248 4393 4396
intro 4397
mp 1007 4398 1490
mp 4285 1490 4399
intro 4400
gen 4401
mp 1009 1490 4402
intro 4403
dne 4404
mp 4284 1490 4405
intro 4406
gen 4407
mp 1012 1490 4408
intro 4409
dne 4410
intro 4411
gen 4412
gen 4413
mp 1017 4283 4414
intro 4415
imp 1041 89
all 4417
imp 4418 89
imp 968 4419
all 4420
imp 1013 89
all 4422
imp 4423 89
ind 968
spec 4422 51 1490
spec 409 1 1490
mp 409 4426 4427
intro 4428
mp 4424 4425 4429
imp 2139 89
all 4431
imp 4432 89
* 1 17
spec 4431 4434 1490
* 112 249
s 4436
+ 4437 1
= 4438 2114
imp 4439 89
all 4440
imp 4441 89
+ 2119 4436
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4450 89
imp 2111 4451
imp 4452 89
imp 4453 89
imp 248 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 1075 4462
* 112 676
s 4464
+ 4465 1
= 4466 936
imp 4467 89
all 4468
imp 4469 89
+ 941 4464
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
imp 4478 89
imp 2162 4479
imp 4480 89
imp 4481 89
imp 248 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 1147 4490
all 4491
spec 964 17 1490
spec 4492 5 4493
spec 4463 1 4494
mp 922 4495 1490
mp 961 4435 4496
intro 4497
mp 4433 1490 4498
intro 4499
gen 4500
mp 967 1490 4501
intro 4502
dne 4503
intro 4504
gen 4505
mp 4421 4430 4506
gen 4507
mp 970 4416 4508
intro 4509
* 127 249
s 4511
+ 4512 1
= 4513 2114
imp 4514 89
all 4515
imp 4516 89
+ 2119 4511
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
imp 2111 4526
imp 4527 89
imp 4528 89
imp 248 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
* 378 676
s 4538
+ 4539 1
= 4540 3534
imp 4541 89
all 4542
imp 4543 89
+ 3539 4538
= 17 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4552 89
imp 3531 4553
imp 4554 89
imp 4555 89
imp 248 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
= 7 539
imp 4565 89
all 4566
imp 4567 89
* 1 539
+ 4569 5
= 249 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 268
imp 3528 4578
all 4579
all 4580
imp 4581 89
imp 4552 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 685 268
imp 3649 4590
all 4591
all 4592
imp 4593 89
imp 3668 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
* 17 127
= 858 827
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 825 4608
imp 4609 89
imp 4610 268
imp 253 4611
all 4612
all 4613
imp 4614 89
imp 310 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
all 4623
all 4624
spec 850 5 1490
spec 4625 1 4626
spec 848 293 4627
spec 4602 4603 4628
* 249 269
s 4630
+ 4631 1
= 4632 3655
imp 4633 89
all 4634
imp 4635 89
+ 3660 4630
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4644 89
imp 3652 4645
imp 4646 89
imp 4647 89
imp 248 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
s 1269
= 169 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 1380
all 4662
all 4663
* 676 858
s 4665
+ 4666 1
s 1649
* 4668 5
s 4669
= 4667 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 4665
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
imp 4683 89
imp 4664 4684
imp 4685 89
imp 4686 89
imp 248 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
= 112 241
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 239 4700
imp 4701 89
= 378 1277
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 1276 4707
imp 4708 89
imp 3839 4709
imp 3649 4710
all 4711
all 4712
= 112 4637
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4636 4718
imp 4719 89
imp 4720 89
imp 4713 4721
imp 4722 89
imp 4723 89
imp 4702 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
spec 4693 5 1490
spec 4727 1 1490
= 217 4314
imp 4732 89
all 4733
imp 4734 89
+ 4319 51
= 127 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
= 222 923
imp 4744 89
all 4745
imp 4746 89
= 222 1575
imp 4748 89
all 4749
imp 4750 89
* 51 127
s 4752
= 7 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 5
= 378 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 4309
imp 4751 4767
spec 4580 0 1490
spec 4768 51 4769
spec 414 378 1490
mp 4747 4770 4771
mp 4743 4772 1490
mp 248 1490 4773
= 5 676
imp 4775 89
* 273 378
s 4777
= 1120 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 1118
= 249 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
+ 273 1
= 4792 1649
imp 4793 89
all 4794
imp 4795 89
+ 3960 1
= 4797 1966
imp 4798 89
all 4799
imp 4800 89
* 3960 249
s 4802
= 7 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 5
= 676 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
* 3960 127
s 4817
= 7 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 5
= 378 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 4816 4831
imp 4801 4832
* 1 269
imp 834 4577
imp 4661 4835
all 4836
spec 4837 6 1490
spec 4833 4834 4838
= 4797 6
imp 4840 89
all 4841
imp 4842 89
imp 4014 4843
spec 175 6 1490
spec 4844 676 4845
mp 1198 4846 1490
mp 4796 4839 4847
= 294 858
imp 4849 89
all 4850
imp 4851 89
* 293 249
s 4853
= 7 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 5
= 676 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
= 1272 4803
imp 4868 89
all 4869
imp 4870 89
+ 4808 1270
= 676 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4867 4879
imp 4852 4880
* 273 676
s 4882
= 1367 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 1365
= 269 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 834 4896
imp 1645 4897
all 4898
spec 4899 5 1490
spec 4881 1 4900
mp 1198 4901 1490
all 4837
s 1364
= 169 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 868
all 4909
all 4910
= 294 1966
imp 4912 89
all 4913
imp 4914 89
imp 779 4867
imp 4915 4916
imp 4911 4917
s 1434
= 169 4919
imp 4920 89
all 4921
imp 4922 89
* 168 858
s 4924
= 7 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 5
= 1269 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
imp 4938 834
imp 4923 4939
all 4940
all 4941
imp 4577 834
imp 4661 4943
imp 4942 4944
all 4945
* 168 1269
s 4947
= 7 4948
imp 4949 89
all 4950
imp 4951 89
* 1 4948
+ 4953 5
= 1364 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4952 4959
imp 4960 89
imp 4961 867
imp 669 4962
all 4963
all 4964
imp 685 867
imp 875 4966
imp 4965 4967
all 4968
all 4969
* 168 1364
s 4971
= 7 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 5
= 1434 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
= 1269 678
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 675 4990
imp 4991 89
imp 4985 4992
imp 669 4993
all 4994
all 4995
= 269 798
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 796 5001
imp 5002 89
imp 5003 4938
imp 875 5004
imp 4996 5005
all 5006
all 5007
all 5008
* 168 1434
s 5010
= 7 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 5
= 1690 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
imp 5024 685
imp 669 5025
all 5026
all 5027
imp 882 4961
imp 875 5029
imp 5028 5030
all 5031
all 5032
all 5033
all 5034
= 1758 860
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 857 5040
imp 5041 89
imp 5042 685
imp 669 5043
all 5044
all 5045
= 1434 678
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 675 5051
imp 5052 89
imp 882 5053
imp 875 5054
imp 5046 5055
all 5056
all 5057
all 5058
all 5059
all 5060
spec 891 378 1490
spec 5061 127 5062
spec 5035 112 5063
spec 5009 17 5064
spec 4970 1575 5065
spec 4946 5 5066
spec 4918 1 5067
mp 4903 5068 1490
mp 3528 5069 1490
mp 268 5070 1490
mp 4577 4902 5071
mp 4791 4848 5072
intro 5073
= 25 269
imp 5075 89
all 5076
imp 5077 89
imp 3505 89
imp 5079 4014
imp 121 5080
spec 210 5 1490
spec 5081 676 5082
= 294 6
imp 5084 89
all 5085
imp 5086 89
imp 5087 121
spec 438 5 1490
spec 5088 676 5089
mp 3528 5090 1490
mp 5078 5083 5091
mp 4776 5092 1490
mp 1198 5074 5093
mp 1132 1490 5094
intro 5095
* 17 1269
s 5097
+ 5098 1
s 6
* 5100 127
s 5101
= 5099 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 5097
= 378 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
subst 2199 5 676 1490 2207
s 1966
* 5117 127
s 5118
= 1272 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 1270
= 378 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
* 1649 112
s 5133
= 7 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 5
= 127 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
+ 1575 1
= 5148 5134
imp 5149 89
all 5150
imp 5151 89
+ 5139 676
= 127 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
+ 1649 1
* 1966 127
s 5162
= 5161 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 269
= 378 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
= 7 5163
imp 5177 89
all 5178
imp 5179 89
+ 5168 5
= 378 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
= 676 1
imp 5188 5189
imp 5176 5190
* 4657 378
s 5192
= 169 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 17
= 249 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
= 7 5193
imp 5207 89
all 5208
imp 5209 89
+ 5198 5
= 249 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 104
imp 5206 5219
all 5220
= 169 4854
imp 5222 89
all 5223
imp 5224 89
+ 4859 17
= 676 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
imp 4867 104
imp 5233 5234
all 5235
all 5236
= 269 620
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 618 5242
imp 5243 89
= 269 772
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 771 5249
imp 5250 89
imp 5251 104
imp 5244 5252
all 5253
all 5254
all 5255
spec 785 112 1490
spec 5256 17 5257
spec 5237 676 5258
spec 5221 249 5259
spec 5191 1 5260
* 1649 378
s 5262
= 5148 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 676
= 249 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
= 5161 1649
imp 5277 89
all 5278
imp 5279 89
+ 1966 1
= 5281 1966
imp 5282 89
all 5283
imp 5284 89
* 1966 249
s 5286
= 7 5287
imp 5288 89
all 5289
imp 5290 89
* 1 5287
+ 5292 5
= 676 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5291 5298
imp 5299 89
imp 5300 5188
imp 5285 5301
spec 4837 676 1490
spec 5302 249 5303
spec 92 1575 1490
mp 5280 5304 5305
mp 5276 5306 1490
mp 5160 5261 5307
= 169 583
imp 5309 89
all 5310
imp 5311 89
* 1 583
+ 5313 17
= 378 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5312 5319
imp 5320 89
subst 5321 5 676 1490 1490
mp 5147 5308 5322
subst 5132 249 1 5323 1490
subst 5115 676 5 5116 5324
mp 1132 1490 5325
intro 5326
mp 4776 5096 5327
intro 5328
dne 5329
intro 5330
intro 5331
gen 5332
gen 5333
mp 3531 1490 5334
mp 4552 5335 1490
intro 5336
mp 4555 4774 5337
intro 5338
mp 4558 4731 5339
intro 5340
mp 4729 4730 5341
intro 5342
intro 5343
mp 4581 1490 1490
intro 5345
intro 5346
mp 4583 1490 5347
intro 5348
dne 5349
mp 4581 5344 5350
intro 5351
mp 4552 1490 1490
intro 5353
intro 5354
mp 4583 1490 5355
intro 5356
dne 5357
mp 4552 5352 5358
intro 5359
mp 4584 5360 1490
mp 4695 1490 5361
intro 5362
gen 5363
mp 4586 1490 5364
intro 5365
dne 5366
mp 4656 1490 5367
intro 5368
gen 5369
mp 4589 4629 5370
intro 5371
dne 5372
intro 5373
mp 310 1490 1490
intro 5375
intro 5376
mp 912 1490 5377
intro 5378
dne 5379
mp 310 5374 5380
intro 5381
mp 911 1490 1490
intro 5383
intro 5384
mp 912 1490 5385
intro 5386
dne 5387
mp 911 5382 5388
intro 5389
mp 913 1490 1490
intro 5391
intro 5392
mp 915 1490 5393
intro 5394
dne 5395
mp 913 5390 5396
intro 5397
mp 915 1490 4259
intro 5399
dne 5400
mp 248 5398 5401
intro 5402
mp 916 5403 1490
mp 4564 1490 5404
intro 5405
gen 5406
mp 918 1490 5407
intro 5408
dne 5409
mp 4537 1490 5410
intro 5411
gen 5412
mp 921 1490 5413
intro 5414
dne 5415
intro 5416
gen 5417
gen 5418
gen 5419
mp 965 4510 5420
intro 5421
* 293 676
s 5423
= 7 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 5
= 269 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
all 5438
imp 867 89
all 5440
imp 5441 89
= 1269 261
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 259 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
all 5452
spec 494 249 1490
spec 5453 378 5454
spec 5442 5 5455
= 169 5424
imp 5457 89
all 5458
imp 5459 89
+ 5429 17
= 269 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
* 295 269
s 5469
= 7 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 5
= 858 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
* 295 249
s 5484
= 169 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 17
= 676 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
= 7 5485
imp 5499 89
all 5500
imp 5501 89
+ 5490 5
= 676 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 104
imp 5498 5511
* 719 676
s 5513
= 169 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 17
= 269 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
= 7 5514
imp 5528 89
all 5529
imp 5530 89
+ 5519 5
= 269 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 104
imp 5527 5540
all 5541
* 293 269
s 5543
= 169 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 17
= 858 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
= 7 5544
imp 5558 89
all 5559
imp 5560 89
+ 5549 5
= 858 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
imp 5569 104
imp 5557 5570
all 5571
all 5572
= 1269 620
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 618 5578
imp 5579 89
= 1269 772
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 771 5585
imp 5586 89
imp 5587 104
imp 5580 5588
all 5589
all 5590
all 5591
spec 785 378 1490
spec 5592 127 5593
spec 5573 17 5594
spec 5542 1 5595
spec 5512 5 5596
= 294 127
imp 5598 89
all 5599
imp 5600 89
= 718 378
imp 5602 89
all 5603
imp 5604 89
imp 5483 5510
imp 5605 5606
imp 253 4939
all 5608
spec 5609 17 1490
spec 5607 1 5610
mp 5601 5611 1490
mp 5437 5612 1490
mp 3959 5597 5613
mp 4147 5614 1490
subst 5483 1 5 5615 1490
mp 5468 1490 5616
intro 5617
gen 5618
mp 5439 5456 5619
intro 5620
dne 5621
intro 5622
intro 5623
intro 5624
gen 5625
gen 5626
gen 5627
gen 5628
gen 5629
gen 5630
gen 5631
mp 892 5422 5632
intro 5633
imp 522 443
imp 358 5635
all 5636
+ 378 17
+ 5638 1
= 5639 5
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
imp 5646 89
imp 358 5647
imp 5648 89
imp 5649 89
all 5650
+ 249 112
+ 5652 1
= 5653 5
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 446 5658
imp 5659 89
imp 5660 89
imp 358 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
spec 456 113 1490
spec 5666 5 5667
imp 867 268
imp 1045 5669
all 5670
all 5671
imp 5672 89
imp 1099 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 834 805
imp 253 5682
all 5683
all 5684
imp 5685 89
all 5686
= 1330 5
imp 5688 89
all 5689
imp 5690 89
imp 1316 443
imp 358 5692
all 5693
= 1356 5
imp 5695 89
all 5696
imp 5697 89
imp 867 805
imp 1045 5699
all 5700
all 5701
imp 5702 89
all 5703
imp 5704 89
imp 5698 5705
imp 5694 5706
imp 358 5707
= 1428 5
imp 5709 89
all 5710
imp 5711 89
imp 4938 805
imp 669 5713
all 5714
all 5715
imp 5716 89
all 5717
imp 5718 89
imp 5712 5719
imp 446 5720
imp 358 5721
all 5722
= 1364 678
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 675 5728
imp 5729 89
imp 5730 805
imp 669 5731
all 5732
all 5733
imp 5734 89
all 5735
imp 5736 89
imp 4010 5737
imp 446 5738
imp 358 5739
all 5740
all 5741
spec 818 127 1490
spec 5742 112 5743
spec 5723 17 5744
spec 5708 1 5745
mp 358 5746 1490
mp 5637 5747 1490
= 1330 5638
imp 5749 89
all 5750
imp 5751 89
= 1356 5652
imp 5753 89
all 5754
imp 5755 89
imp 5657 5698
imp 5756 5757
= 1428 17
imp 5759 89
all 5760
imp 5761 89
imp 108 5712
imp 5762 5763
all 5764
spec 125 127 1490
spec 5765 3199 5766
spec 5758 1 5767
= 3199 3199
spec 5750 5 1490
refl 3199
law 5771
mp 5769 5770 5772
intro 5773
mp 5752 5768 5774
mp 5643 5775 1490
mp 5691 5748 5776
imp 4938 268
imp 1198 5778
all 5779
all 5780
imp 5781 89
imp 1555 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
* 719 112
s 5791
= 718 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 127
= 5 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
= 127 4570
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 4568 5810
imp 5811 89
= 112 4570
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 4568 5817
imp 5818 89
imp 5812 5819
imp 1045 5820
all 5821
all 5822
imp 5823 89
imp 5805 5824
imp 5825 89
imp 5826 89
all 5827
imp 1316 574
imp 358 5829
all 5830
imp 1398 655
imp 358 5832
all 5833
* 923 127
s 5835
= 169 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 17
= 5 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
= 378 678
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 675 5854
imp 5855 89
imp 5856 692
imp 1198 5857
all 5858
all 5859
imp 5860 89
imp 5849 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 326 5866
imp 5834 5867
imp 651 5868
imp 326 526
imp 358 5870
all 5871
= 5 4140
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 4139 5877
imp 5878 89
= 249 827
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 825 5884
imp 5885 89
= 112 827
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 825 5891
imp 5892 89
imp 5886 5893
imp 669 5894
all 5895
all 5896
imp 5897 89
imp 5879 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 522 5903
imp 5872 5904
imp 518 5905
all 5906
spec 708 1 1490
spec 707 5 5908
spec 5907 112 5909
spec 5869 17 5910
mp 226 5911 1490
mp 5831 5912 1490
= 5653 17
imp 5914 89
all 5915
imp 5916 89
= 113 5652
imp 5918 89
all 5919
imp 5920 89
+ 676 127
= 128 5922
imp 5923 89
all 5924
imp 5925 89
+ 5922 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
imp 5931 790
imp 5926 5932
= 1330 17
imp 5934 89
all 5935
imp 5936 89
imp 108 5691
imp 5937 5938
all 5939
spec 125 17 1490
spec 5940 5638 5941
spec 5933 5 5942
+ 17 378
= 5944 5638
spec 5919 378 1490
spec 3147 378 3148
mp 5945 5946 5947
intro 5948
mp 5921 5943 5949
mp 5917 5950 1490
mp 117 5913 5951
= 1399 1577
imp 5953 89
all 5954
imp 5955 89
+ 1582 249
= 17 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5956 5962
imp 5963 89
imp 4961 268
imp 1571 5965
all 5966
all 5967
imp 5968 89
imp 5964 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
spec 5975 1 1490
imp 867 5819
imp 1045 5979
all 5980
all 5981
imp 5982 89
imp 5805 5983
imp 5984 89
spec 5785 17 1490
mp 5805 1490 1490
= 378 4860
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 4858 5992
imp 5993 89
= 127 4860
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 4858 5999
imp 6000 89
imp 5994 6001
imp 4005 6002
= 378 827
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 825 6008
imp 6009 89
imp 5886 6010
imp 1571 6011
all 6012
spec 6013 5 1490
spec 6003 1 6014
mp 1045 6015 1490
* 293 858
s 6017
= 7 6018
imp 6019 89
all 6020
imp 6021 89
* 1 6018
+ 6023 5
= 1269 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6022 6029
imp 6030 89
imp 6031 5994
imp 4005 6032
imp 4961 5886
imp 1571 6034
all 6035
spec 6036 5 1490
spec 6033 1 6037
mp 1045 6038 1490
mp 867 6039 1490
mp 5812 6016 6040
intro 6041
intro 6042
gen 6043
gen 6044
mp 5982 5987 6045
intro 6046
mp 5985 5986 6047
intro 6048
mp 5787 5978 6049
intro 6050
intro 6051
mp 5823 1490 1490
intro 6053
intro 6054
mp 5825 1490 6055
intro 6056
dne 6057
mp 5823 6052 6058
intro 6059
intro 5987
intro 6061
mp 5825 1490 6062
intro 6063
dne 6064
mp 5805 6060 6065
intro 6066
mp 5826 6067 1490
mp 5977 1490 6068
intro 6069
gen 6070
mp 5828 5952 6071
intro 6072
dne 6073
mp 5790 1490 6074
intro 6075
gen 6076
mp 5687 5777 6077
intro 6078
dne 6079
intro 6080
mp 5643 1490 1490
intro 6082
intro 6083
mp 5645 1490 6084
intro 6085
dne 6086
mp 5643 6081 6087
intro 6088
mp 5637 1490 1490
intro 6090
intro 6091
mp 5645 1490 6092
intro 6093
dne 6094
mp 5637 6089 6095
intro 6096
mp 5646 1490 1490
intro 6098
intro 6099
mp 5648 1490 6100
intro 6101
dne 6102
mp 5646 6097 6103
intro 6104
mp 358 1490 1490
intro 6106
intro 6107
mp 5648 1490 6108
intro 6109
dne 6110
mp 358 6105 6111
intro 6112
mp 5649 6113 1490
mp 5681 1490 6114
intro 6115
gen 6116
mp 5651 5668 6117
intro 6118
dne 6119
gen 6120
gen 6121
gen 6122
gen 6123
mp 851 5634 6124
intro 6125
= 169 127
imp 6127 89
all 6128
imp 6129 89
imp 834 5819
imp 6130 6131
all 6132
all 6133
imp 6134 89
all 6135
imp 6136 89
imp 326 6137
all 6138
= 25 17
imp 6140 89
all 6141
imp 6142 89
spec 6138 5 1490
spec 92 5 1490
mp 6143 6144 6145
intro 6146
= 169 295
imp 6148 89
all 6149
imp 6150 89
imp 6151 6131
all 6152
all 6153
imp 6154 89
all 6155
imp 6156 89
imp 581 6157
imp 6138 6158
all 6159
= 2 17
imp 6161 89
all 6162
imp 6163 89
imp 377 806
all 6165
all 6166
imp 6167 89
all 6168
imp 6169 89
imp 6164 6170
ind 6138
= 0 261
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 259 6177
imp 6178 89
imp 4577 6179
imp 377 6180
all 6181
all 6182
spec 6168 0 1490
= 169 17
imp 6185 89
all 6186
imp 6187 89
spec 181 5 1490
= 294 0
imp 6190 89
all 6191
imp 6192 89
imp 97 4014
imp 6193 6194
spec 4027 0 4028
spec 6195 5 6196
mp 377 6197 1490
spec 97 5 1490
mp 6164 6198 6199
mp 6188 6189 6200
intro 6201
dne 6202
intro 6203
intro 6204
gen 6205
gen 6206
mp 6183 6184 6207
intro 6208
intro 6209
mp 6171 6172 6210
mp 326 1490 1490
= 169 719
imp 6213 89
all 6214
imp 6215 89
imp 867 692
imp 6216 6217
all 6218
all 6219
imp 6220 89
all 6221
imp 6222 89
imp 4867 89
all 6224
imp 834 89
all 6226
imp 6227 89
= 858 261
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 259 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
all 6238
spec 494 378 1490
spec 6239 127 6240
spec 6228 5 6241
imp 4938 5893
imp 927 6243
all 6244
all 6245
imp 6246 89
all 6247
imp 6248 89
* 295 378
s 6250
= 169 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 17
= 5 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
imp 6010 5893
imp 253 6265
all 6266
all 6267
imp 6268 89
imp 6264 6269
imp 6270 89
imp 6271 89
all 6272
= 59 249
imp 6274 89
all 6275
imp 6276 89
imp 1316 6277
imp 358 6278
all 6279
* 719 249
s 6281
= 169 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 17
= 5 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
= 249 860
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 857 6300
imp 6301 89
= 112 860
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 857 6307
imp 6308 89
imp 6302 6309
imp 1045 6310
all 6311
all 6312
imp 6313 89
imp 6295 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 1316 6319
imp 6280 6320
imp 1259 6321
= 59 676
imp 6323 89
all 6324
imp 6325 89
imp 326 6326
imp 358 6327
all 6328
= 5 5461
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 5460 6334
imp 6335 89
= 676 4931
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 4929 6341
imp 6342 89
= 112 4931
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 4929 6348
imp 6349 89
imp 6343 6350
imp 669 6351
all 6352
all 6353
imp 6354 89
imp 6336 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 1398 6360
imp 6329 6361
imp 1532 6362
all 6363
= 269 678
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 675 6369
imp 6370 89
imp 6371 692
imp 669 6372
all 6373
all 6374
imp 6375 89
imp 665 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 326 6381
imp 658 6382
imp 651 6383
all 6384
all 6385
spec 708 5 1490
spec 6386 112 6387
spec 6364 17 6388
spec 6322 1 6389
mp 518 6390 1490
= 8 676
imp 6392 89
all 6393
imp 6394 89
imp 6395 6277
imp 358 6396
spec 6397 1 1490
mp 358 6398 1490
= 128 249
imp 6400 89
all 6401
imp 6402 89
imp 5691 108
imp 1500 6404
spec 125 1 1490
spec 124 112 6406
spec 6405 378 6407
mp 522 6408 1490
mp 6403 6409 1490
mp 1398 6399 6410
intro 6411
intro 6412
gen 6413
mp 529 6391 6414
= 1428 127
imp 6416 89
all 6417
imp 6418 89
imp 4010 108
imp 5078 6420
spec 124 249 6406
spec 6421 112 6422
* 295 676
s 6424
= 7 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 5
= 269 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
= 8 269
imp 6439 89
all 6440
imp 6441 89
imp 6438 6442
= 8 858
imp 6444 89
all 6445
imp 6446 89
imp 867 6447
all 6448
= 8 1269
imp 6450 89
all 6451
imp 6452 89
imp 5449 6453
all 6454
all 6455
spec 713 249 1490
spec 6456 378 6457
spec 6449 17 6458
spec 6443 1 6459
mp 4867 6460 1490
mp 6395 6423 6461
mp 6419 6462 1490
mp 522 6415 6463
imp 4961 6309
imp 2108 6465
all 6466
all 6467
imp 6468 89
all 6469
imp 6470 89
spec 6469 1 1490
= 5 378
imp 6473 89
= 294 676
imp 6475 89
all 6476
imp 6477 89
= 249 5562
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 5561 6483
imp 6484 89
= 127 5562
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 5561 6490
imp 6491 89
imp 6485 6492
imp 6478 6493
= 378 4931
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 4929 6499
imp 6500 89
imp 6343 6501
imp 1198 6502
all 6503
spec 6504 5 1490
spec 6494 1 6505
mp 253 6506 1490
* 293 1269
s 6508
= 7 6509
imp 6510 89
all 6511
imp 6512 89
* 1 6509
+ 6514 5
= 1364 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6513 6520
imp 6521 89
imp 6522 6485
imp 6478 6523
imp 4985 6343
imp 1198 6525
all 6526
spec 6527 5 1490
spec 6524 1 6528
mp 253 6529 1490
mp 4938 6530 1490
mp 6010 6507 6531
intro 6532
= 25 249
imp 6534 89
all 6535
imp 6536 89
spec 5081 378 5082
spec 5088 378 5089
mp 927 6539 1490
mp 6537 6538 6540
mp 6474 6541 1490
mp 253 6533 6542
mp 5893 1490 6543
intro 6544
* 6 269
s 6546
= 169 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 17
= 127 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
subst 2199 5 378 1490 2207
* 923 858
s 6562
= 7 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 5
= 1269 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
* 1575 269
s 6577
= 7 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 5
= 127 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
= 718 6563
imp 6592 89
all 6593
imp 6594 89
+ 6568 127
= 1269 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
* 1575 1269
s 6604
= 1317 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 378
= 1364 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
= 7 6605
imp 6619 89
all 6620
imp 6621 89
+ 6610 5
= 1364 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 3702
imp 6618 6631
* 1649 1364
s 6633
= 169 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 1434 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 7 6634
imp 6648 89
all 6649
imp 6650 89
+ 6639 5
= 1434 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6651 6657
imp 6658 89
imp 6659 104
imp 6647 6660
all 6661
* 293 1434
s 6663
= 169 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 17
= 1690 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
= 7 6664
imp 6678 89
all 6679
imp 6680 89
+ 6669 5
= 1690 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 6689 104
imp 6677 6690
all 6691
all 6692
= 1758 620
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 618 6698
imp 6699 89
= 1758 772
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 771 6705
imp 6706 89
imp 6707 104
imp 6700 6708
all 6709
all 6710
all 6711
spec 785 858 1490
spec 6712 269 6713
spec 6693 378 6714
spec 6662 112 6715
spec 6632 1 6716
mp 6603 6717 1490
mp 6576 6718 1490
subst 6591 112 1 6719 1490
intro 6720
* 6 1269
s 6722
= 169 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 17
= 1364 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
= 1 249
refl 378
law 6738
subst 6737 378 5 6561 6739
subst 6736 5 378 6740 1490
mp 6576 6721 6741
subst 6560 378 5 6561 6742
mp 5893 1490 6743
intro 6744
mp 6474 6545 6745
intro 6746
dne 6747
intro 6748
intro 6749
gen 6750
gen 6751
mp 6246 6472 6752
intro 6753
intro 6754
mp 6268 1490 1490
intro 6756
intro 6757
mp 6270 1490 6758
intro 6759
dne 6760
mp 6268 6755 6761
intro 6762
mp 6264 1490 1490
intro 6764
intro 6765
mp 6270 1490 6766
intro 6767
dne 6768
mp 6264 6763 6769
intro 6770
mp 6271 6771 1490
mp 6471 1490 6772
intro 6773
gen 6774
mp 6273 6464 6775
intro 6776
dne 6777
mp 6249 1490 6778
intro 6779
gen 6780
mp 6225 6242 6781
intro 6782
dne 6783
mp 6223 1490 6784
intro 6785
gen 6786
mp 6136 6212 6787
intro 6788
dne 6789
intro 6790
= 25 168
imp 6792 89
all 6793
imp 6794 89
imp 186 108
imp 6795 6796
spec 124 193 6406
spec 6797 17 6798
spec 102 1 1490
mp 102 6799 6800
mp 581 6801 1490
mp 326 6791 6802
intro 6803
intro 6804
gen 6805
mp 6160 6211 6806
mp 6139 6147 6807
intro 6808
intro 6809
intro 6810
gen 6811
gen 6812
gen 6813
gen 6814
mp 819 6126 6815
intro 6816
+ 628 5
= 6818 378
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 771 6823
imp 6824 89
+ 628 17
= 6826 378
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 618 6831
imp 6832 89
= 294 6251
imp 6834 89
all 6835
imp 6836 89
* 6251 1
+ 6838 112
= 6839 249
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
= 7 6251
imp 6847 89
all 6848
imp 6849 89
+ 6838 5
= 6851 249
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 3505
imp 6846 6859
* 6282 1
+ 6861 17
= 6862 676
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6286 6867
imp 6868 89
= 7 6282
imp 6870 89
all 6871
imp 6872 89
+ 6861 5
= 6874 676
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 104
imp 6869 6882
all 6883
= 742 269
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 741 6889
imp 6890 89
= 463 269
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 461 6896
imp 6897 89
imp 6898 104
imp 6891 6899
all 6900
all 6901
spec 761 127 1490
spec 6902 254 6903
spec 6884 5 6904
spec 6860 1 6905
+ 6256 5
= 249 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6850 6912
imp 6913 89
imp 6914 6858
* 671 1
+ 6916 5
= 6917 676
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 675 6922
imp 6923 89
imp 685 6924
all 6925
= 269 261
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 259 6931
imp 6932 89
= 477 269
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 259 6938
imp 6939 89
imp 6933 6940
all 6941
all 6942
spec 766 127 1490
spec 6943 112 6944
spec 6926 17 6945
spec 6915 5 6946
mp 627 6947 1490
mp 6833 6906 6948
spec 6915 1 6946
mp 779 6950 1490
mp 6825 6949 6951
intro 6952
intro 6953
gen 6954
gen 6955
gen 6956
gen 6957
gen 6958
mp 786 6817 6959
intro 6960
mp 259 1490 1490
intro 6962
intro 6963
mp 267 1490 6964
intro 6965
dne 6966
mp 259 1490 6967
mp 265 1490 1490
intro 6969
intro 6970
mp 267 1490 6971
intro 6972
dne 6973
spec 6828 1 1490
* 586 5
+ 6976 17
= 6977 1
= 1 378
refl 127
law 6980
subst 6979 127 261 1490 6981
= 6977 42
= 628 619
spec 66 255 1490
spec 6984 1 6985
refl 477
law 6987
subst 6983 476 260 6986 6988
subst 6978 261 127 6982 6989
mp 478 6975 6990
intro 6991
mp 6830 1490 6992
intro 6993
gen 6994
mp 264 6974 6995
intro 6996
dne 6997
mp 481 6968 6998
intro 6999
intro 7000
gen 7001
gen 7002
gen 7003
gen 7004
mp 767 6961 7005
intro 7006
imp 728 89
all 7008
+ 296 17
= 724 7010
+ 1 127
= 7012 3146
= 127 112
imp 7013 7014
= 3125 13
= 378 5
imp 7016 7017
all 7018
spec 46 112 1490
spec 7019 17 7020
spec 7015 296 7021
+ 3816 127
= 7023 1
= 249 1
* 719 1
+ 7026 112
+ 3816 112
= 7027 7028
imp 326 3505
imp 121 7030
spec 214 5 1490
spec 7031 1 7032
= 294 719
imp 7034 89
all 7035
imp 7036 89
= 718 923
imp 7038 89
all 7039
imp 7040 89
+ 1049 112
= 7042 249
+ 7026 127
= 7044 249
imp 7045 204
imp 7043 7046
imp 7041 7047
= 1317 1575
imp 7049 89
all 7050
imp 7051 89
+ 1202 127
= 7053 676
* 923 1
+ 7055 378
= 7056 676
imp 7057 204
imp 7054 7058
imp 7052 7059
all 7060
= 1399 1649
imp 7062 89
all 7063
imp 7064 89
+ 1576 378
= 7066 269
* 1575 1
+ 7068 17
= 7069 269
imp 7070 204
imp 7067 7071
imp 7065 7072
all 7073
all 7074
= 718 1966
imp 7076 89
all 7077
imp 7078 89
+ 1650 112
= 7080 858
* 1649 1
+ 7082 17
= 7083 858
imp 7084 204
imp 7081 7085
imp 7079 7086
all 7087
all 7088
all 7089
= 724 1269
= 727 1269
imp 7092 204
imp 7091 7093
imp 723 7094
all 7095
all 7096
all 7097
all 7098
spec 736 378 1490
spec 7099 127 7100
spec 7090 17 7101
spec 7075 112 7102
spec 7061 1 7103
spec 7048 5 7104
mp 7037 7105 1490
mp 728 7106 1490
mp 725 7107 1490
mp 108 7033 7108
= 1317 923
imp 7110 89
all 7111
imp 7112 89
= 7023 249
= 7027 249
imp 7115 326
imp 7114 7116
imp 7113 7117
= 1399 1575
imp 7119 89
all 7120
imp 7121 89
+ 1202 378
= 7123 676
+ 7055 127
= 7125 676
imp 7126 204
imp 7124 7127
imp 7122 7128
all 7129
= 5148 1649
imp 7131 89
all 7132
imp 7133 89
+ 1576 249
= 7135 269
imp 7136 7071
imp 7134 7137
all 7138
all 7139
spec 7090 112 7101
spec 7140 17 7141
spec 7130 5 7142
spec 7118 1 7143
mp 723 7144 1490
mp 725 7145 1490
mp 728 7146 1490
mp 204 7109 7147
subst 2199 5 1 7148 2207
subst 2056 1 5 7149 2058
refl 7010
law 7151
subst 7029 5 1 7150 7152
= 1 7042
refl 727
law 7155
subst 7154 727 378 1490 7156
subst 7025 727 7010 7153 7157
subst 7024 378 7010 7158 1490
mp 7011 7022 7159
mp 3701 1490 7160
intro 7161
gen 7162
mp 7009 1490 7163
intro 7164
dne 7165
mp 37 1490 7166
intro 7167
gen 7168
mp 745 1490 7169
intro 7170
dne 7171
intro 7172
mp 753 1490 1490
intro 7174
intro 7175
mp 755 1490 7176
intro 7177
dne 7178
mp 753 7173 7179
intro 7180
mp 461 1490 1490
intro 7182
intro 7183
mp 755 1490 7184
intro 7185
dne 7186
mp 461 7181 7187
intro 7188
mp 756 7189 1490
intro 7190
mp 746 1490 1490
intro 7192
intro 7193
mp 748 1490 7194
intro 7195
dne 7196
mp 746 7191 7197
intro 7198
mp 741 1490 1490
intro 7200
intro 7201
mp 748 1490 7202
intro 7203
dne 7204
mp 741 7199 7205
intro 7206
mp 749 7207 1490
intro 7208
intro 7209
gen 7210
gen 7211
gen 7212
gen 7213
mp 762 7007 7214
intro 7215
s 7023
+ 7217 1
= 7218 7023
imp 7219 89
all 7220
imp 7221 89
spec 181 724 1490
+ 7042 1
= 7224 7023
imp 7225 89
all 7226
imp 7227 89
= 7218 7042
imp 7229 89
all 7230
imp 7231 89
+ 4185 378
s 7233
+ 7234 1
* 923 17
+ 7236 127
= 7235 7237
imp 7238 89
all 7239
imp 7240 89
+ 7237 1
= 7242 5
imp 7243 89
all 7244
imp 7245 89
= 7235 5
imp 7247 89
all 7248
imp 7249 89
imp 7246 7250
imp 7241 7251
* 1575 127
+ 7253 249
s 7254
+ 7255 1
= 7256 17
imp 7257 89
all 7258
imp 7259 89
= 7256 5
imp 7261 89
all 7262
imp 7263 89
imp 108 7264
imp 7260 7265
all 7266
s 724
spec 125 7268 1490
spec 7267 727 7269
spec 7252 724 7270
+ 3816 719
+ 7272 1
= 7273 7042
imp 7274 89
all 7275
imp 7276 89
= 7218 7272
imp 7278 89
all 7279
imp 7280 89
+ 4185 923
= 7235 7282
imp 7283 89
all 7284
imp 7285 89
+ 7282 1
= 7287 5
imp 7288 89
all 7289
imp 7290 89
imp 7291 7250
imp 7286 7292
+ 296 295
spec 7267 7294 7269
spec 7293 727 7295
+ 3816 295
+ 7297 1
= 7298 7272
imp 7299 89
all 7300
imp 7301 89
= 7218 7297
imp 7303 89
all 7304
imp 7305 89
+ 4185 719
= 7235 7307
imp 7308 89
all 7309
imp 7310 89
+ 7307 1
= 7312 5
imp 7313 89
all 7314
imp 7315 89
imp 7316 7250
imp 7311 7317
+ 296 293
spec 7267 7319 7269
spec 7318 7294 7320
= 7268 7319
= 7217 1
imp 7323 7250
spec 110 7268 1490
spec 7324 7319 7325
= 1 7297
addS 296 112
law 7328
refl 7319
law 7330
subst 7327 7319 7268 7329 7331
mp 7322 7326 7332
mp 7306 7321 7333
+ 3816 1
= 7335 3816
imp 7336 89
all 7337
imp 7338 89
+ 4185 1
= 7340 4185
imp 7341 89
all 7342
imp 7343 89
= 1317 5
imp 7345 89
all 7346
imp 7347 89
+ 4185 5
= 7312 7349
imp 7350 89
all 7351
imp 7352 89
imp 7348 7353
imp 7344 7354
+ 7253 1
= 7356 7253
imp 7357 89
all 7358
imp 7359 89
+ 7253 17
+ 7361 1
+ 7253 5
= 7362 7363
imp 7364 89
all 7365
imp 7366 89
imp 108 7367
imp 7360 7368
all 7369
+ 5262 1
= 7371 112
imp 7372 89
all 7373
imp 7374 89
+ 5262 17
+ 7376 1
= 7377 135
imp 7378 89
all 7379
imp 7380 89
imp 108 7381
imp 7375 7382
all 7383
all 7384
spec 144 296 1490
spec 7385 296 7386
spec 7370 293 7387
spec 7355 295 7388
spec 92 296 1490
mp 7339 7389 7390
mp 723 7391 1490
mp 7302 7334 7392
mp 7281 7296 7393
+ 1049 1
= 7395 7042
imp 7396 89
all 7397
imp 7398 89
= 7273 1049
imp 7400 89
all 7401
imp 7402 89
= 7287 7236
imp 7404 89
all 7405
imp 7406 89
+ 7236 1
= 7408 5
imp 7409 89
all 7410
imp 7411 89
imp 7412 7291
imp 7407 7413
+ 7253 1575
+ 7415 1
= 7416 17
imp 7417 89
all 7418
imp 7419 89
= 7416 5
imp 7421 89
all 7422
imp 7423 89
imp 108 7424
imp 7420 7425
all 7426
spec 125 7294 1490
spec 7427 726 7428
spec 7414 727 7429
* 719 168
+ 7431 1
= 7432 1049
imp 7433 89
all 7434
imp 7435 89
= 7273 7431
imp 7437 89
all 7438
imp 7439 89
* 923 293
= 7287 7441
imp 7442 89
all 7443
imp 7444 89
+ 7441 1
= 7446 5
imp 7447 89
all 7448
imp 7449 89
imp 7450 7291
imp 7445 7451
* 295 6
spec 7427 7453 7428
spec 7452 726 7454
= 7294 7453
= 7272 1
imp 7457 7291
spec 110 7294 1490
spec 7458 7453 7459
= 1 7431
mulS 295 5
law 7462
refl 7453
law 7464
subst 7461 7453 7294 7463 7465
mp 7456 7460 7466
mp 7440 7455 7467
= 7446 1202
imp 7469 89
all 7470
imp 7471 89
imp 4014 7472
imp 4184 7473
= 5148 1575
imp 7475 89
all 7476
imp 7477 89
* 1575 17
+ 7479 1
= 7480 1576
imp 7481 89
all 7482
imp 7483 89
imp 108 7484
imp 7478 7485
all 7486
= 5161 112
imp 7488 89
all 7489
imp 7490 89
* 1649 17
+ 7492 1
= 7493 148
imp 7494 89
all 7495
imp 7496 89
imp 108 7497
imp 7491 7498
all 7499
all 7500
spec 157 295 1490
spec 7501 295 7502
spec 7487 6 7503
spec 7474 1 7504
mp 4180 7505 4218
mp 186 7506 1490
mp 7436 7468 7507
mp 7403 7430 7508
= 727 727
spec 7397 17 1490
mp 7510 7511 7156
intro 7512
mp 7399 7509 7513
mp 7277 7394 7514
mp 7232 7271 7515
= 727 724
= 7042 1
imp 7518 7246
spec 110 727 1490
spec 7519 724 7520
= 1 7023
refl 724
law 7523
subst 7522 724 378 1490 7524
subst 7518 378 724 7525 1490
mp 7517 7521 7526
mp 7228 7516 7527
mp 7222 7223 7528
intro 7529
imp 204 89
spec 716 1 1490
spec 715 5 7532
mp 7531 7533 1490
mp 186 7530 7534
intro 7535
dne 7536
intro 7537
intro 7538
intro 7539
gen 7540
gen 7541
gen 7542
gen 7543
gen 7544
gen 7545
mp 737 7216 7546
intro 7547
imp 2056 89
spec 210 1 1490
spec 209 5 7550
imp 447 326
spec 206 5 1490
spec 7552 1 7553
mp 200 7554 1490
mp 204 7551 7555
imp 3505 121
spec 110 5 1490
spec 7557 1 7558
subst 2056 1 5 1490 2058
mp 104 7559 7560
mp 108 1490 7561
intro 7562
mp 7549 7556 7563
intro 7564
gen 7565
gen 7566
mp 717 7548 7567
intro 7568
+ 5 260
= 7570 127
spec 1498 260 1490
* 5 586
+ 17 7573
= 7574 1
= 25 42
spec 15 5 1490
spec 7576 260 7577
subst 7575 261 127 6982 7578
mp 7571 7572 7579
intro 7580
mp 1500 1490 7581
intro 7582
gen 7583
mp 264 6974 7584
intro 7585
dne 7586
intro 7587
gen 7588
gen 7589
gen 7590
gen 7591
mp 714 7569 7592
intro 7593
= 7 127
imp 7595 89
all 7596
imp 7597 89
* 6 378
s 7599
* 7600 1
* 6251 17
s 7602
= 7601 7603
imp 7604 89
all 7605
imp 7606 89
imp 7598 7607
all 7608
imp 7609 89
all 7610
imp 204 526
imp 358 7612
all 7613
* 6 249
s 7615
* 7616 1
* 4854 17
s 7618
= 7617 7619
imp 7620 89
all 7621
imp 7622 89
imp 581 7623
all 7624
imp 7625 89
all 7626
imp 7627 89
imp 7614 7628
imp 518 7629
spec 600 17 1490
spec 7630 5 7631
mp 651 7632 1490
mp 658 7633 1490
+ 6256 112
= 5 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 6837 7640
imp 7641 89
imp 834 5893
imp 253 7643
all 7644
all 7645
imp 7646 89
imp 7642 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
s 6976
* 585 378
+ 7654 17
* 7653 7655
+ 378 7656
= 7657 620
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 618 7662
imp 7663 89
* 6282 112
s 7665
* 6281 676
+ 7667 127
* 7666 7668
+ 676 7669
= 7670 678
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 675 7675
imp 7676 89
imp 685 7677
imp 669 7678
all 7679
all 7680
imp 7681 89
imp 7664 7682
imp 7683 89
s 476
* 254 127
+ 7686 5
* 7685 7687
+ 127 7688
spec 7650 7689 1490
= 25 585
imp 7691 89
all 7692
imp 7693 89
imp 121 5087
spec 175 5 1490
spec 7695 254 7696
= 128 585
imp 7698 89
all 7699
imp 7700 89
= 25 127
imp 7702 89
all 7703
imp 7704 89
= 113 378
imp 7706 89
all 7707
imp 7708 89
imp 5691 121
imp 7709 7710
spec 1507 112 1508
spec 7711 254 7712
mp 7705 7713 1490
+ 4752 1
= 7715 585
imp 7716 89
all 7717
imp 7718 89
= 128 4752
imp 7720 89
all 7721
imp 7722 89
* 51 378
= 1330 7724
imp 7725 89
all 7726
imp 7727 89
+ 7724 1
= 7729 5
imp 7730 89
all 7731
imp 7732 89
imp 7733 5691
imp 7728 7734
= 1356 17
imp 7736 89
all 7737
imp 7738 89
imp 108 5698
imp 7739 7740
all 7741
spec 125 112 1490
spec 7742 4313 7743
spec 7735 254 7744
= 112 4313
imp 3702 5691
spec 110 112 1490
spec 7747 4313 7748
= 1 4752
spec 56 112 1490
refl 4313
law 7752
subst 7750 4313 112 7751 7753
mp 7746 7749 7754
mp 7723 7745 7755
= 128 127
imp 7757 89
all 7758
imp 7759 89
= 222 293
imp 7761 89
all 7762
imp 7763 89
= 222 295
imp 7765 89
all 7766
imp 7767 89
= 7729 296
imp 7769 89
all 7770
imp 7771 89
imp 5691 7772
imp 7768 7773
= 222 719
imp 7775 89
all 7776
imp 7777 89
+ 3902 1
= 7779 1049
imp 7780 89
all 7781
imp 7782 89
imp 108 7783
imp 7778 7784
all 7785
= 7779 148
imp 7787 89
all 7788
imp 7789 89
imp 108 7790
imp 651 7791
all 7792
all 7793
spec 157 51 1490
spec 7794 168 7795
spec 7786 112 7796
spec 7774 112 7797
spec 414 17 1490
mp 7764 7798 7799
spec 92 112 1490
mp 7760 7800 7801
mp 7719 7756 7802
mp 7701 7714 7803
mp 7694 7697 7804
mp 618 1490 7805
* 1 7687
+ 7807 127
* 7808 255
+ 7809 5
= 7689 7810
spec 7659 7808 1490
s 628
* 7813 7655
+ 378 7814
* 1 7655
+ 7816 378
* 7817 586
+ 7818 17
= 7815 7819
s 6838
* 6250 249
+ 7822 5
* 7821 7823
+ 249 7824
* 1 7823
+ 7826 249
* 7827 6251
+ 7828 5
= 7825 7829
all 7830
s 6861
* 6281 17
+ 7833 5
* 7832 7834
+ 17 7835
* 1 7834
+ 7837 17
* 7838 6282
+ 7839 5
= 7836 7840
all 7841
all 7842
spec 613 254 1490
spec 7843 127 7844
spec 7831 5 7845
spec 7820 1 7846
mp 7811 7812 7847
intro 7848
mp 7661 7806 7849
intro 7850
mp 7664 1490 7851
= 6916 7669
imp 7853 89
all 7854
imp 7855 89
* 5424 1
= 7857 5
imp 7858 89
all 7859
imp 7860 89
+ 269 5
= 7862 5461
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 5460 7867
imp 7868 89
imp 7861 7869
imp 5468 7870
+ 7822 112
* 7603 7872
= 169 5470
imp 7874 89
all 7875
imp 7876 89
+ 5475 17
= 858 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
* 5470 1
= 7886 5
imp 7887 89
all 7888
imp 7889 89
+ 858 5
= 7891 7878
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7877 7896
imp 7897 89
imp 7890 7898
imp 7885 7899
all 7900
= 169 6018
imp 7902 89
all 7903
imp 7904 89
+ 6023 17
= 1269 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
* 6018 1
= 7914 5
imp 7915 89
all 7916
imp 7917 89
+ 1269 5
= 7919 7906
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7905 7924
imp 7925 89
imp 7918 7926
imp 7913 7927
all 7928
all 7929
= 1364 620
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 618 7935
imp 7936 89
+ 1364 5
= 7938 620
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 618 7943
imp 7944 89
imp 632 7945
imp 7937 7946
all 7947
all 7948
all 7949
spec 646 249 1490
spec 7950 378 7951
spec 7930 5 7952
spec 7901 1 7953
spec 7871 7873 7954
mp 685 7955 1490
= 6916 7666
imp 7957 89
all 7958
imp 7959 89
* 923 676
s 7961
* 7962 127
s 7963
= 7857 7964
imp 7965 89
all 7966
imp 7967 89
* 7964 5
= 7857 7969
imp 7970 89
all 7971
imp 7972 89
imp 7968 7973
= 7886 17
imp 7975 89
all 7976
imp 7977 89
= 7886 69
imp 7979 89
all 7980
imp 7981 89
imp 7978 7982
all 7983
spec 435 7600 1490
spec 7984 7603 7985
spec 7974 7872 7986
= 7 249
imp 7988 89
all 7989
imp 7990 89
* 6 676
s 7992
* 7993 1
= 7994 7964
imp 7995 89
all 7996
imp 7997 89
imp 7991 7998
spec 7999 5 1490
mp 669 8000 1490
mp 7960 7987 8001
mp 7856 7956 8002
intro 8003
intro 8004
gen 8005
gen 8006
mp 7681 7852 8007
intro 8008
mp 7684 7690 8009
intro 8010
mp 7652 1490 8011
intro 8012
gen 8013
mp 7611 7634 8014
intro 8015
dne 8016
intro 8017
intro 8018
intro 8019
gen 8020
gen 8021
gen 8022
gen 8023
mp 709 7594 8024
intro 8025
mp 618 1490 1490
intro 8027
intro 8028
mp 626 1490 8029
intro 8030
dne 8031
mp 618 1490 8032
mp 624 1490 1490
intro 8034
intro 8035
mp 626 1490 8036
intro 8037
dne 8038
+ 249 17
= 8040 7635
imp 8041 89
all 8042
imp 8043 89
= 6838 17
imp 8045 89
all 8046
+ 676 112
+ 6287 127
= 8048 8049
imp 8050 89
all 8051
imp 8052 89
* 8 6251
+ 8054 112
= 8040 8055
spec 8051 8 1490
* 18 6282
+ 8058 127
= 3146 8059
* 5 6251
+ 8061 112
= 1 676
refl 249
law 8064
subst 8063 249 8062 1490 8065
* 17 6282
+ 8067 127
+ 8068 1
= 8069 8059
* 6282 5
= 1 8071
refl 6838
law 8073
subst 8072 6838 17 1490 8074
subst 3705 17 6838 8075 3713
+ 8068 8071
= 8077 1
* 127 378
* 1 8079
* 5 8079
+ 379 112
+ 8081 8082
+ 5 8083
+ 2185 8084
+ 8080 8085
+ 1 8086
= 1 8059
= 8059 1
+ 8081 379
+ 5 8090
+ 2185 8091
+ 8080 8092
+ 1 8093
+ 8094 112
* 378 249
* 5 8096
* 17 8096
+ 8098 3703
+ 17 8099
+ 971 8100
+ 8097 8101
+ 5 8102
+ 8103 127
= 8104 1
+ 8093 112
+ 1 8106
+ 8102 127
+ 5 8108
= 8109 8
= 8108 1
+ 8092 112
+ 8080 8112
+ 8101 127
+ 8097 8114
+ 8097 1
= 8115 8116
= 8114 1
+ 8091 112
+ 2185 8119
+ 8100 127
+ 971 8121
+ 971 1
= 8122 8123
= 8121 1
+ 8090 112
+ 5 8126
+ 8099 127
+ 17 8128
= 8129 25
+ 8099 1
+ 3703 1
+ 8098 8132
= 8131 8133
* 249 676
* 112 8135
+ 8136 5
+ 8137 1
+ 8136 8
= 8138 8139
all 8140
spec 23 8081 1490
spec 8141 379 8142
spec 8134 112 8143
refl 8127
law 8145
subst 8130 8126 8083 8144 8146
+ 8100 1
+ 17 8131
= 8148 8149
+ 112 8
= 159 8151
all 8152
spec 23 5 1490
spec 8153 8090 8154
spec 8150 112 8155
subst 8125 8127 8084 8147 8156
refl 8120
law 8158
subst 8124 8119 8084 8157 8159
+ 8101 1
+ 971 8148
= 8161 8162
* 17 676
+ 8164 5
+ 8165 1
+ 8164 8
= 8166 8167
all 8168
spec 23 2185 1490
spec 8169 8091 8170
spec 8163 112 8171
subst 8118 8120 8085 8160 8172
refl 8113
law 8174
subst 8117 8112 8085 8173 8175
+ 8102 1
+ 8097 8161
= 8177 8178
* 17 8135
+ 8180 5
+ 8181 1
+ 8180 8
= 8182 8183
all 8184
spec 23 8080 1490
spec 8185 8092 8186
spec 8179 112 8187
subst 8111 8113 8086 8176 8188
refl 8107
law 8190
subst 8110 8106 8086 8189 8191
+ 8103 1
+ 5 8177
= 8193 8194
spec 23 1 1490
spec 22 8093 8196
spec 8195 112 8197
subst 8105 8107 8087 8192 8198
= 8059 7012
= 8058 1
+ 8079 378
+ 51 8202
* 13 8203
+ 5 17
+ 8096 249
+ 51 8206
* 8205 8207
= 8208 1
+ 8080 2185
+ 1 8210
+ 8211 8091
+ 8097 971
+ 5 8213
+ 8214 8100
= 8215 1
+ 8210 8091
+ 1 8217
+ 8213 8100
+ 5 8219
= 8220 8
+ 8213 1
+ 8097 8123
= 8222 8223
spec 8185 2185 8186
spec 8224 8091 8225
refl 8218
law 8227
subst 8221 8217 8093 8226 8228
+ 8214 1
+ 5 8222
= 8230 8231
spec 22 8210 8196
spec 8232 8091 8233
subst 8216 8218 8094 8229 8234
* 1 8203
* 5 8203
+ 8236 8237
* 5 8207
* 17 8207
+ 8239 8240
= 8241 1
+ 8211 8237
+ 8214 8240
= 8244 8230
= 8240 1
* 5 51
* 5 8202
+ 8247 8248
* 17 51
* 17 8206
+ 8250 8251
= 8252 1
+ 5 8248
+ 17 8251
= 8255 25
+ 8096 1
* 17 8257
+ 8098 70
= 8258 8259
* 112 8
+ 148 424
= 8261 8262
all 8263
spec 74 5 1490
spec 8264 8079 8265
spec 8260 378 8266
refl 8254
law 8268
subst 8256 8248 8090 8267 8269
+ 1 8251
= 8252 8271
refl 8249
law 8273
subst 8272 8247 5 2848 8274
subst 8253 8254 8091 8270 8275
* 17 222
+ 8250 70
= 8277 8278
spec 8264 51 8265
spec 8279 8202 8280
subst 8246 8249 8091 8276 8281
refl 8243
law 8283
subst 8245 8237 8091 8282 8284
+ 1 8240
= 8241 8286
= 8239 1
* 1 8202
+ 52 8289
* 5 8206
+ 8247 8291
= 8292 1
+ 1 8289
+ 5 8291
= 8295 8
* 5 8257
+ 8097 59
= 8297 8298
spec 74 1 1490
spec 73 8079 8300
spec 8299 378 8301
refl 8294
law 8303
subst 8296 8289 8210 8302 8304
+ 1 8291
= 8292 8306
spec 53 1 1490
refl 8290
law 8309
subst 8307 52 1 8308 8310
subst 8293 8294 8211 8305 8311
* 5 222
+ 8247 59
= 8313 8314
spec 73 51 8300
spec 8315 8202 8316
subst 8288 8290 8211 8312 8317
refl 8238
law 8319
subst 8287 8236 8211 8318 8320
subst 8242 8243 8212 8285 8321
* 8205 1
+ 59 70
= 8323 8324
spec 80 1 1490
spec 79 5 8326
spec 8325 8203 8327
subst 8209 8238 8212 8322 8328
subst 8209 8212 8094 8235 8329
* 13 6251
* 8205 6282
= 8332 8323
= 6282 1
+ 8202 51
+ 8206 51
= 8336 1
+ 51 378
+ 8079 8338
+ 8096 222
+ 51 8257
= 8340 8341
+ 8135 8
+ 8135 1
+ 5 8344
= 8343 8345
all 8346
spec 34 8079 1490
spec 8347 51 8348
spec 8342 378 8349
+ 8079 3189
+ 249 51
+ 8096 8352
= 8353 8257
+ 1 249
= 1356 8355
spec 15 378 1490
spec 8356 51 8357
refl 8351
law 8359
subst 8354 3189 8338 8358 8360
+ 8206 1
+ 8096 1356
= 8362 8363
+ 8135 5
+ 8365 1
= 8366 8343
all 8367
spec 23 8079 1490
spec 8368 378 8369
spec 8364 51 8370
subst 8337 8351 8339 8361 8371
subst 8337 8339 8203 8350 8372
s 8202
= 1 8336
+ 8202 0
s 8376
+ 8206 0
s 8378
= 8379 193
add0 8202
law 8381
refl 8377
law 8383
subst 8380 8376 8202 8382 8384
addS 8202 0
law 8386
subst 8337 8377 8374 8385 8387
refl 8335
law 8389
subst 8375 8335 8374 8388 8390
= 6282 193
= 6281 1
* 3175 378
* 8338 249
= 8395 1
+ 378 8079
spec 8356 8079 8357
+ 7724 8079
* 51 249
+ 8400 8096
+ 1 8096
= 8401 8402
spec 56 378 1490
refl 8399
law 8405
subst 8403 7724 378 8404 8406
* 8338 1
+ 55 2250
= 8408 8409
+ 51 5
* 8411 1
+ 55 59
= 8412 8413
all 8414
spec 80 51 1490
spec 8415 127 8416
spec 8410 378 8417
subst 8396 8399 8397 8407 8418
subst 8396 8397 8202 8398 8419
= 6281 2918
= 719 1
= 1 3189
= 3189 1
+ 127 0
s 8425
= 2759 193
add0 127
law 8428
refl 8426
law 8430
subst 8427 8425 127 8429 8431
addS 127 0
law 8433
subst 8424 8426 295 8432 8434
refl 3187
law 8436
subst 8423 3187 295 8435 8437
subst 8422 3187 3175 3192 8438
refl 6250
law 8440
subst 8421 295 3175 8439 8441
subst 8393 8394 8202 8420 8442
refl 6251
law 8444
subst 8392 6250 8202 8443 8445
subst 8334 8374 8335 8391 8446
subst 8334 8335 8203 8373 8447
refl 8331
law 8449
subst 8333 6251 8203 8448 8450
= 8058 6287
spec 7576 1 7577
refl 8054
law 8454
subst 8452 8 13 8453 8455
subst 8201 8331 8204 8451 8456
subst 8201 8204 8094 8330 8457
refl 8055
law 8459
subst 8200 8054 8094 8458 8460
subst 8089 8095 8087 8199 8461
subst 8088 8055 8087 8462 8460
+ 8084 8211
+ 3703 127
+ 8098 8465
+ 17 8466
+ 8467 8214
= 8468 1
+ 2185 8083
+ 8080 8470
+ 1 8471
+ 5 8472
+ 971 8466
+ 8097 8474
+ 5 8475
+ 17 8476
= 8477 1
+ 5 8471
+ 1 8479
+ 17 8475
+ 5 8481
= 8482 8
= 8481 1
+ 5 8470
+ 8080 8485
+ 17 8474
+ 8097 8487
= 8488 8116
+ 17 8123
+ 971 25
= 8490 8491
+ 5 113
= 8151 8493
all 8494
spec 34 5 1490
spec 8495 2185 8496
spec 8492 8083 8497
refl 8486
law 8499
subst 8489 8485 8085 8498 8500
+ 17 8116
+ 8097 25
= 8502 8503
spec 8495 8080 8496
spec 8504 8470 8505
subst 8484 8486 8086 8501 8506
refl 8480
law 8508
subst 8483 8479 8086 8507 8509
spec 8495 1 8496
spec 32 8471 8511
subst 8478 8480 8087 8510 8512
+ 8083 8211
+ 5 8514
+ 8466 8214
+ 17 8516
= 8517 25
= 8516 1
+ 2185 8082
+ 8080 8520
+ 1 8521
+ 8081 8522
+ 971 8465
+ 8097 8524
+ 5 8525
+ 8098 8526
= 8527 1
+ 8081 8521
+ 1 8529
+ 8098 8525
+ 5 8531
= 8532 8
= 8531 1
+ 8081 8520
+ 8080 8535
+ 8098 8524
+ 8097 8537
= 8538 8116
+ 8098 8123
+ 8098 1
+ 971 8541
= 8540 8542
+ 8136 1
+ 5 8544
= 8139 8545
all 8546
spec 34 8081 1490
spec 8547 2185 8548
spec 8543 8082 8549
refl 8536
law 8551
subst 8539 8535 8470 8550 8552
+ 8098 8116
+ 8097 8541
= 8554 8555
spec 8547 8080 8548
spec 8556 8520 8557
subst 8534 8536 8471 8553 8558
refl 8530
law 8560
subst 8533 8529 8471 8559 8561
+ 8098 8
+ 5 8541
= 8563 8564
spec 8547 1 8548
spec 8565 8521 8566
subst 8528 8530 8472 8562 8567
+ 8082 8211
+ 8081 8569
+ 8465 8214
+ 8098 8571
= 8572 8541
= 8571 1
+ 2185 112
+ 8080 8575
+ 1 8576
+ 379 8577
+ 971 127
+ 8097 8579
+ 5 8580
+ 3703 8581
= 8582 1
+ 379 8576
+ 1 8584
+ 3703 8580
+ 5 8586
= 8587 8
= 8586 1
+ 379 8575
+ 8080 8590
+ 3703 8579
+ 8097 8592
= 8593 8116
+ 3703 8123
+ 971 8132
= 8595 8596
+ 4464 8
+ 4464 1
+ 5 8599
= 8598 8600
all 8601
spec 34 379 1490
spec 8602 2185 8603
spec 8597 112 8604
refl 8591
law 8606
subst 8594 8590 8520 8605 8607
+ 3703 8116
+ 8097 8132
= 8609 8610
spec 8602 8080 8603
spec 8611 8575 8612
subst 8589 8591 8521 8608 8613
refl 8585
law 8615
subst 8588 8584 8521 8614 8616
+ 3703 8
+ 5 8132
= 8618 8619
spec 8602 1 8603
spec 8620 8576 8621
subst 8583 8585 8522 8617 8622
+ 112 8211
+ 379 8624
+ 127 8214
+ 3703 8626
= 8627 8132
= 8626 1
+ 112 8210
+ 1 8630
+ 127 8213
+ 5 8632
= 8633 8
= 8632 1
+ 112 2185
+ 8080 8636
+ 127 971
+ 8097 8638
= 8639 8116
= 128 7012
spec 15 112 1490
spec 8641 2185 8642
refl 8637
law 8644
subst 8640 8636 8575 8643 8645
+ 127 8116
+ 8097 128
= 8647 8648
+ 378 8
+ 5 1330
= 8650 8651
all 8652
spec 34 112 1490
spec 8653 8080 8654
spec 8649 2185 8655
subst 8635 8637 8576 8646 8656
refl 8631
law 8658
subst 8634 8630 8576 8657 8659
spec 8653 1 8654
spec 3182 8210 8661
subst 8629 8631 8577 8660 8662
refl 8625
law 8664
subst 8628 8624 8577 8663 8665
+ 8465 1
+ 3703 128
= 8667 8668
+ 4464 5
+ 8670 1
= 8671 8598
all 8672
spec 23 379 1490
spec 8673 112 8674
spec 8669 8211 8675
subst 8574 8625 8578 8666 8676
subst 8574 8578 8522 8623 8677
refl 8570
law 8679
subst 8573 8569 8522 8678 8680
+ 8466 1
+ 8098 8667
= 8682 8683
spec 8141 8082 8142
spec 8684 8211 8685
subst 8519 8570 8523 8681 8686
subst 8519 8523 8472 8568 8687
refl 8515
law 8689
subst 8518 8514 8472 8688 8690
+ 8467 1
+ 17 8682
= 8692 8693
spec 8153 8083 8154
spec 8694 8211 8695
subst 8469 8515 8473 8691 8696
subst 8469 8473 8087 8513 8697
+ 8084 6838
+ 8467 8071
= 8700 8692
= 8071 1
* 8203 1
* 8207 5
= 8704 1
* 8202 1
+ 55 8706
* 8206 5
+ 234 8708
= 8709 1
+ 1 8706
+ 5 8708
= 8712 8
= 8708 1
* 8079 1
+ 8715 2250
* 8096 5
* 249 5
+ 8717 8718
= 8719 1
+ 8080 2250
+ 8097 8718
= 8722 8116
* 249 1
= 8724 2918
spec 66 378 1490
spec 8725 1 8726
refl 8721
law 8728
subst 8723 2250 2185 8727 8729
+ 1 8718
= 8719 8731
= 8717 1
* 127 2185
* 378 971
= 8735 1
* 2151 378
* 379 1
* 5 2250
= 8738 8739
spec 85 127 3048
spec 8740 378 8741
* 2245 378
* 3062 249
= 8744 2918
= 2250 2185
spec 66 127 1490
spec 8746 1 8747
refl 8743
law 8749
subst 8745 2245 2151 8748 8750
= 1 8744
* 8718 1
* 249 59
= 8753 8754
all 8755
spec 86 127 1490
spec 8756 1 8757
spec 3065 378 8758
subst 8752 8743 8734 8759 8750
subst 8736 8743 8737 8751 8760
subst 8736 8737 8080 8742 8761
* 127 2250
* 378 8718
= 8764 2250
refl 8763
law 8766
subst 8765 2250 2185 8727 8767
* 8096 1
* 378 8724
= 8769 8770
spec 8756 378 8757
spec 8771 1 8772
subst 8733 8763 8734 8768 8773
subst 8733 8734 8080 8762 8774
refl 8716
law 8776
subst 8732 8715 8080 8775 8777
subst 8720 8721 8210 8730 8778
* 8206 1
+ 8769 8724
= 8780 8781
* 8365 1
* 8135 1
+ 8784 59
= 8783 8785
all 8786
spec 80 8079 1490
spec 8787 378 8788
spec 8782 1 8789
subst 8714 8716 8210 8779 8790
refl 8711
law 8792
subst 8713 8706 8210 8791 8793
+ 1 8708
= 8709 8795
spec 56 1 1490
refl 8707
law 8798
subst 8796 55 1 8797 8799
subst 8710 8711 8211 8794 8800
* 8207 1
+ 55 8780
= 8802 8803
spec 8415 8202 8416
spec 8804 1 8805
subst 8705 8707 8211 8801 8806
= 8071 64
subst 8808 6251 8203 8448 8074
subst 8702 8703 8211 8807 8809
refl 8699
law 8811
subst 8701 6838 8211 8810 8812
+ 1 8071
= 8077 8814
= 8068 1
= 8068 7012
= 8067 1
= 8067 70
refl 8061
law 8820
subst 8819 6251 8203 8448 8821
subst 8818 8237 8091 8282 8822
refl 8062
law 8824
subst 8817 8061 8091 8823 8825
subst 8816 8119 8084 8157 8826
+ 8062 6838
refl 8828
law 8829
subst 8815 8062 8084 8827 8830
subst 8078 8699 8464 8813 8831
subst 8078 8464 8087 8698 8832
subst 8078 8087 8055 8463 8833
subst 8070 6838 17 8076 8834
subst 8060 8062 249 8066 8835
mp 8056 8057 8836
intro 8837
mp 8053 1490 8838
intro 8839
gen 8840
mp 8047 1490 8841
intro 8842
dne 8843
mp 8044 1490 8844
intro 8845
gen 8846
mp 623 8039 8847
intro 8848
dne 8849
mp 637 8033 8850
intro 8851
intro 8852
intro 8853
gen 8854
gen 8855
gen 8856
gen 8857
gen 8858
mp 647 8026 8859
intro 8860
+ 2755 17
* 297 8862
+ 112 8863
= 8864 1
* 5 112
* 1 8866
* 17 112
* 1 8868
* 112 112
* 17 8870
* 1 8871
+ 17 8868
+ 5 8873
+ 8872 8874
+ 8869 8875
+ 8867 8876
+ 64 8877
* 5 8862
+ 8879 112
* 8880 295
+ 8881 17
= 1 8882
= 8882 1
+ 8872 8873
+ 8869 8885
+ 8867 8886
+ 64 8887
+ 8888 5
* 5 17
* 5 4603
* 112 127
* 5 8892
* 127 127
* 112 8894
* 5 8895
+ 112 8892
+ 8896 8897
+ 8893 8898
+ 8891 8899
+ 8890 8900
+ 8901 17
= 8902 1
+ 8887 5
+ 64 8904
+ 8900 17
+ 8890 8906
+ 8890 1
= 8907 8908
= 8906 1
+ 8886 5
+ 8867 8911
+ 8899 17
+ 8891 8913
+ 8891 1
= 8914 8915
= 8913 1
+ 8885 5
+ 8869 8918
+ 8898 17
+ 8893 8920
+ 8893 1
= 8921 8922
= 8920 1
+ 8873 5
+ 8872 8925
+ 8897 17
+ 8896 8927
+ 8896 1
= 8928 8929
= 8927 1
+ 5 8868
+ 17 8932
+ 112 25
+ 17 113
= 8934 8935
spec 3183 5 3184
spec 8936 8868 8937
+ 8868 5
+ 17 8939
+ 8892 17
+ 112 8941
= 8942 113
+ 8892 1
+ 1 8892
= 8944 8945
spec 15 8868 1490
spec 8946 5 8947
refl 8940
law 8949
subst 8943 8939 8932 8948 8950
+ 8897 1
+ 112 8944
= 8952 8953
spec 3202 8868 3203
spec 8954 5 8955
subst 8931 8940 8933 8951 8956
subst 8931 8933 8874 8938 8957
refl 8926
law 8959
subst 8930 8925 8874 8958 8960
+ 8898 1
+ 8896 8952
= 8962 8963
* 378 378
* 127 8965
* 17 8966
+ 8967 5
+ 8968 1
+ 8967 8
= 8969 8970
all 8971
spec 23 8872 1490
spec 8972 8873 8973
spec 8964 5 8974
subst 8924 8926 8875 8961 8975
refl 8919
law 8977
subst 8923 8918 8875 8976 8978
+ 8899 1
+ 8893 8962
= 8980 8981
* 17 8079
+ 8983 5
+ 8984 1
+ 8983 8
= 8985 8986
all 8987
spec 23 8869 1490
spec 8988 8885 8989
spec 8982 5 8990
subst 8917 8919 8876 8979 8991
refl 8912
law 8993
subst 8916 8911 8876 8992 8994
+ 8900 1
+ 8891 8980
= 8996 8997
* 17 931
+ 8999 5
+ 9000 1
+ 8999 8
= 9001 9002
all 9003
spec 23 8867 1490
spec 9004 8886 9005
spec 8998 5 9006
subst 8910 8912 8877 8995 9007
refl 8905
law 9009
subst 8909 8904 8877 9008 9010
+ 8901 1
+ 8890 8996
= 9012 9013
+ 8939 1
+ 8868 8
= 9015 9016
all 9017
spec 23 64 1490
spec 9018 8887 9019
spec 9014 5 9020
subst 8903 8905 8878 9011 9021
= 8882 42
= 8881 1
+ 8869 17
+ 64 9025
* 9026 3119
+ 8893 112
+ 8890 9028
* 9029 3175
= 9030 1
+ 64 8867
+ 9032 8886
+ 8890 8891
+ 9034 1
+ 8890 8915
= 9035 9036
spec 9018 8867 9019
spec 9037 8886 9038
* 64 3119
* 9025 3119
+ 9040 9041
* 8890 3175
* 9028 3175
+ 9043 9044
= 9045 1
+ 9032 9041
+ 9034 9044
= 9048 9035
= 9044 1
+ 8869 8872
+ 9051 8873
+ 8893 8896
+ 9053 1
+ 8893 8929
= 9054 9055
spec 8988 8872 8989
spec 9056 8873 9057
* 8869 3119
* 17 3119
+ 9059 9060
* 8893 3175
* 112 3175
+ 9062 9063
= 9064 1
+ 9051 9060
+ 9053 9063
= 9067 9054
= 9063 1
+ 8250 8868
* 112 51
+ 9071 8892
= 9072 8945
spec 53 17 1490
refl 9070
law 9075
subst 9073 8250 17 9074 9076
* 112 222
+ 9071 424
= 9078 9079
* 127 8
+ 2320 2245
= 9081 9082
all 9083
spec 74 17 1490
spec 9084 51 9085
spec 9080 112 9086
subst 9069 9070 8873 9077 9087
refl 9066
law 9089
subst 9068 9060 8873 9088 9090
+ 1 9063
= 9064 9092
= 9062 1
* 8869 51
* 8869 112
+ 9095 9096
* 8893 51
* 8893 127
+ 9098 9099
= 9100 1
+ 8869 9096
+ 8893 9099
= 9103 8922
= 9099 1
* 8868 112
* 1 9106
* 8892 127
* 5 9108
= 9109 59
* 8892 1
* 112 2245
= 9111 9112
all 3061
spec 86 17 1490
spec 9114 112 9115
spec 9113 112 9116
refl 9107
law 9118
subst 9110 9106 8871 9117 9119
* 8893 1
* 5 9111
= 9121 9122
spec 85 8868 3048
spec 9123 112 9124
subst 9105 9107 8872 9120 9125
refl 9102
law 9127
subst 9104 9096 8872 9126 9128
+ 1 9099
= 9100 9130
spec 53 8869 1490
refl 9097
law 9133
subst 9131 9095 8869 9132 9134
subst 9101 9102 9051 9129 9135
* 8893 222
+ 9098 9121
= 9137 9138
* 8983 8
* 8983 5
* 8983 1
+ 9141 9142
= 9140 9143
all 9144
spec 74 8869 1490
spec 9145 51 9146
spec 9139 112 9147
subst 9094 9097 9051 9136 9148
refl 9061
law 9150
subst 9093 9059 9051 9149 9151
subst 9065 9066 9052 9091 9152
* 9028 1
+ 9121 424
= 9154 9155
* 8984 1
+ 9142 59
= 9157 9158
all 9159
spec 80 8869 1490
spec 9160 17 9161
spec 9156 3119 9162
subst 9050 9061 9052 9153 9163
subst 9050 9052 8886 9058 9164
refl 9047
law 9166
subst 9049 9041 8886 9165 9167
+ 1 9044
= 9045 9169
= 9043 1
* 64 51
* 64 112
+ 9172 9173
* 8890 51
* 8890 127
+ 9175 9176
= 9177 1
+ 64 9173
+ 8890 9176
= 9180 8908
* 8890 1
* 5 70
= 9182 9183
spec 85 5 3048
spec 9184 112 9185
refl 9179
law 9187
subst 9181 9173 8867 9186 9188
+ 1 9176
= 9177 9190
spec 53 64 1490
refl 9174
law 9193
subst 9191 9172 64 9192 9194
subst 9178 9179 9032 9189 9195
* 8890 222
+ 9175 9182
= 9197 9198
* 8868 8
* 8868 5
* 8868 1
+ 9201 9202
= 9200 9203
all 9204
spec 74 64 1490
spec 9205 51 9206
spec 9199 112 9207
subst 9171 9174 9032 9196 9208
refl 9042
law 9210
subst 9170 9040 9032 9209 9211
subst 9046 9047 9033 9168 9212
* 9029 1
+ 9182 9154
= 9214 9215
* 8939 1
+ 9202 59
= 9217 9218
all 9219
spec 80 64 1490
spec 9220 9025 9221
spec 9216 3119 9222
subst 9031 9042 9033 9213 9223
subst 9031 9033 8888 9039 9224
* 9026 293
* 9029 295
= 9227 9214
= 295 1
spec 8641 51 8642
= 1 3187
= 3187 1
= 8426 193
add0 112
law 9234
refl 3154
law 9236
subst 9233 2881 112 9235 9237
addS 112 0
law 9239
subst 9232 3154 293 9238 9240
refl 3150
law 9242
subst 9231 3150 293 9241 9243
subst 9229 3150 3119 9230 9244
refl 9226
law 9246
subst 9228 293 3119 9245 9247
* 1 295
= 8881 9249
= 8880 1
+ 64 8869
+ 9252 17
+ 8890 8893
+ 9254 1
+ 8890 8922
= 9255 9256
spec 9018 8869 9019
spec 9257 17 9258
= 8880 3146
= 8879 1
* 1 8932
* 5 25
+ 8890 59
= 9263 9264
spec 73 5 8300
spec 9265 8868 9266
= 8879 59
= 8862 1
= 8862 42
spec 3052 17 3053
refl 603
law 9272
subst 9270 507 8868 9271 9273
subst 9269 8939 8932 8948 9274
refl 606
law 9276
subst 9268 603 8932 9275 9277
subst 9261 9262 9252 9267 9278
refl 607
law 9280
subst 9260 606 9252 9279 9281
subst 9251 9253 9026 9259 9282
refl 608
law 9284
subst 9250 607 9026 9283 9285
subst 9024 9226 9027 9248 9286
subst 9024 9027 8888 9225 9287
refl 609
law 9289
subst 9023 608 8888 9288 9290
subst 8884 8889 8878 9022 9291
subst 8883 609 8878 9292 9290
+ 8872 8932
+ 8869 9294
+ 8867 9295
+ 64 9296
+ 17 9297
+ 17 8892
+ 8896 9299
+ 8893 9300
+ 8891 9301
+ 8890 9302
+ 112 9303
= 9304 1
+ 17 9296
+ 64 9306
+ 112 9302
+ 8890 9308
= 9309 8908
= 9308 1
+ 17 9295
+ 8867 9312
+ 112 9301
+ 8891 9314
= 9315 8915
= 9314 1
+ 17 9294
+ 8869 9318
+ 112 9300
+ 8893 9320
= 9321 8922
= 9320 1
+ 8872 8933
+ 112 9299
+ 8896 9325
= 9326 8929
refl 9324
law 9328
subst 9327 8933 8874 8938 9329
+ 112 8929
+ 8896 113
= 9331 9332
spec 3183 8872 3184
spec 9333 8932 9334
subst 9323 9324 8875 9330 9335
refl 9319
law 9337
subst 9322 9318 8875 9336 9338
+ 112 8922
+ 8893 113
= 9340 9341
spec 3183 8869 3184
spec 9342 9294 9343
subst 9317 9319 8876 9339 9344
refl 9313
law 9346
subst 9316 9312 8876 9345 9347
+ 112 8915
+ 8891 113
= 9349 9350
spec 3183 8867 3184
spec 9351 9295 9352
subst 9311 9313 8877 9348 9353
refl 9307
law 9355
subst 9310 9306 8877 9354 9356
+ 112 8908
+ 8890 113
= 9358 9359
spec 3183 64 3184
spec 9360 9296 9361
subst 9305 9307 8878 9357 9362
= 8864 113
= 8863 1
+ 1 1076
+ 51 9366
* 9367 8932
+ 5 327
+ 51 9369
* 9370 9299
= 9371 1
+ 8867 9051
+ 64 9373
+ 8932 9374
+ 8891 9053
+ 8890 9376
+ 9299 9377
= 9378 1
+ 8872 8868
+ 8869 9380
+ 8867 9381
+ 64 9382
+ 5 9383
+ 8896 8892
+ 8893 9385
+ 8891 9386
+ 8890 9387
+ 17 9388
= 9389 1
+ 5 9382
+ 64 9391
+ 17 9387
+ 8890 9393
= 9394 8908
= 9393 1
+ 5 9381
+ 8867 9397
+ 17 9386
+ 8891 9399
= 9400 8915
= 9399 1
+ 5 9380
+ 8869 9403
+ 17 9385
+ 8893 9405
= 9406 8922
+ 17 8929
+ 8896 25
= 9408 9409
spec 8495 8872 8496
spec 9410 8868 9411
refl 9404
law 9413
subst 9407 9403 9294 9412 9414
+ 17 8922
+ 8893 25
= 9416 9417
spec 8495 8869 8496
spec 9418 9380 9419
subst 9402 9404 9295 9415 9420
refl 9398
law 9422
subst 9401 9397 9295 9421 9423
+ 17 8915
+ 8891 25
= 9425 9426
spec 8495 8867 8496
spec 9427 9381 9428
subst 9396 9398 9296 9424 9429
refl 9392
law 9431
subst 9395 9391 9296 9430 9432
+ 17 8908
+ 8890 25
= 9434 9435
spec 8495 64 8496
spec 9436 9382 9437
subst 9390 9392 9297 9433 9438
+ 8868 9374
+ 5 9440
+ 8892 9377
+ 17 9442
= 9443 25
= 9442 1
+ 8868 9373
+ 64 9446
+ 8892 9376
+ 8890 9448
= 9449 8908
= 9448 1
+ 8868 9051
+ 8867 9452
+ 8892 9053
+ 8891 9454
= 9455 8915
= 9454 1
+ 8868 8872
+ 8869 9458
+ 8892 8896
+ 8893 9460
= 9461 8922
spec 8946 8872 8947
refl 9459
law 9464
subst 9462 9458 9380 9463 9465
+ 8892 8922
+ 8893 8944
= 9467 9468
+ 8079 8
+ 8079 1
+ 5 9471
= 9470 9472
all 9473
spec 34 8868 1490
spec 9474 8869 9475
spec 9469 8872 9476
subst 9457 9459 9381 9466 9477
refl 9453
law 9479
subst 9456 9452 9381 9478 9480
+ 8892 8915
+ 8891 8944
= 9482 9483
spec 9474 8867 9475
spec 9484 9051 9485
subst 9451 9453 9382 9481 9486
refl 9447
law 9488
subst 9450 9446 9382 9487 9489
+ 8892 8908
+ 8890 8944
= 9491 9492
spec 9474 64 9475
spec 9493 9373 9494
subst 9445 9447 9383 9490 9495
refl 9441
law 9497
subst 9444 9440 9383 9496 9498
+ 9299 1
+ 17 8944
= 9500 9501
spec 8153 8868 8154
spec 9502 9374 9503
subst 9379 9441 9384 9499 9504
subst 9379 9384 9297 9439 9505
* 51 8932
* 9366 8932
+ 9507 9508
* 51 9299
* 9369 9299
+ 9510 9511
= 9512 1
+ 8932 9508
+ 9299 9511
= 9515 9500
= 9511 1
+ 8867 8872
+ 9252 9518
+ 8891 8896
+ 9254 9520
= 9521 1
+ 8869 9518
+ 64 9523
+ 8893 9520
+ 8890 9525
= 9526 8908
+ 8893 8915
+ 8891 8922
= 9528 9529
+ 8983 1
+ 5 9531
= 8986 9532
all 9533
spec 34 8869 1490
spec 9534 8867 9535
spec 9530 8872 9536
refl 9524
law 9538
subst 9527 9523 9373 9537 9539
spec 9257 9518 9258
subst 9522 9524 9374 9540 9541
* 1076 8932
+ 9262 9543
* 5 9299
* 327 9299
+ 9545 9546
= 9547 1
+ 9252 9543
+ 9254 9546
= 9550 9255
= 9546 1
* 1076 5
* 1076 8868
+ 9553 9554
* 327 17
* 327 8892
+ 9556 9557
= 9558 1
+ 8867 9554
+ 8891 9557
= 9561 8915
= 9557 1
* 112 8868
* 1 9564
* 127 8892
* 5 9566
= 9567 59
= 9566 1
* 507 112
* 2755 127
= 9571 2151
refl 9570
law 9573
subst 9572 507 8868 9271 9574
= 1 9571
* 2755 1
* 127 424
= 9577 9578
spec 3066 17 3067
spec 9579 112 9580
subst 9576 9570 9564 9581 9574
subst 9569 9570 9106 9575 9582
subst 9569 9106 8871 9117 9583
refl 9565
law 9585
subst 9568 9564 8871 9584 9586
spec 3047 8868 3049
subst 9563 9565 8872 9587 9588
refl 9560
law 9590
subst 9562 9554 8872 9589 9591
+ 1 9557
= 9558 9593
= 9556 1
* 1 148
* 5 146
= 9597 59
spec 3052 5 3053
refl 9596
law 9600
subst 9598 148 8866 9599 9601
spec 3047 5 3049
subst 9595 9596 8867 9602 9603
refl 9555
law 9605
subst 9594 9553 8867 9604 9606
subst 9559 9560 9518 9592 9607
* 327 25
+ 9556 3045
= 9609 9610
* 17 378
* 9612 8
* 9612 5
* 9612 1
+ 9614 9615
= 9613 9616
all 9617
spec 74 1076 1490
spec 9618 5 9619
spec 9611 8868 9620
subst 9552 9555 9518 9608 9621
refl 9549
law 9623
subst 9551 9543 9518 9622 9624
+ 1 9546
= 9547 9626
refl 9544
law 9628
subst 9627 9262 9252 9267 9629
subst 9548 9549 9519 9625 9630
* 9369 1
+ 59 3045
= 9632 9633
spec 79 1076 8326
spec 9634 8932 9635
subst 9517 9544 9519 9631 9636
subst 9517 9519 9374 9542 9637
refl 9514
law 9639
subst 9516 9508 9374 9638 9640
+ 1 9511
= 9512 9642
= 9510 1
* 51 8868
+ 234 9645
* 51 8892
+ 3902 9647
= 9648 1
+ 5 9645
+ 17 9647
= 9651 25
spec 56 8868 1490
refl 9650
law 9654
subst 9652 9645 8868 9653 9655
+ 1 9647
= 9648 9657
spec 56 5 1490
refl 9646
law 9660
subst 9658 234 5 9659 9661
subst 9649 9650 8932 9656 9662
* 51 25
+ 3902 55
= 9664 9665
* 51 8
+ 234 55
= 9667 9668
all 9669
spec 74 51 1490
spec 9670 5 9671
spec 9666 8868 9672
subst 9644 9646 8932 9663 9673
refl 9509
law 9675
subst 9643 9507 8932 9674 9676
subst 9513 9514 9375 9641 9677
* 9370 1
+ 55 9632
= 9679 9680
spec 8415 9366 8416
spec 9681 8932 9682
subst 9372 9509 9375 9678 9683
subst 9372 9375 9297 9506 9684
* 9367 603
* 9370 8862
= 9687 9679
refl 9686
law 9689
subst 9688 603 8932 9275 9690
* 1 8862
= 8863 9692
= 297 1
+ 9366 51
+ 9369 51
= 9696 1
+ 51 1076
+ 1 9698
+ 5 222
+ 51 8
= 9700 9701
spec 34 1 1490
spec 33 51 9703
spec 9702 1076 9704
+ 1076 51
+ 1 9706
+ 327 51
+ 5 9708
= 9709 8
+ 327 1
+ 1 327
= 9711 9712
spec 15 1076 1490
spec 9713 51 9714
refl 9707
law 9716
subst 9710 9706 9698 9715 9717
+ 9369 1
+ 5 9711
= 9719 9720
spec 22 1076 8196
spec 9721 51 9722
subst 9697 9707 9699 9718 9723
subst 9697 9699 9367 9705 9724
s 9366
= 1 9696
+ 9366 0
s 9728
+ 9369 0
s 9730
= 9731 193
add0 9366
law 9733
refl 9729
law 9735
subst 9732 9728 9366 9734 9736
addS 9366 0
law 9738
subst 9697 9729 9726 9737 9739
refl 9695
law 9741
subst 9727 9695 9726 9740 9742
= 297 193
= 296 1
* 3119 1
* 3175 5
= 9747 1
+ 55 424
+ 234 2320
= 9750 1
+ 1 424
+ 5 2320
= 9753 8
refl 9752
law 9755
subst 9754 424 1076 3054 9756
+ 1 2320
= 9750 9758
refl 9749
law 9760
subst 9759 55 1 8797 9761
subst 9751 9752 9366 9757 9762
* 3175 1
+ 55 2245
= 9764 9765
spec 8415 112 8416
spec 9766 1 9767
subst 9748 9749 9366 9763 9768
= 296 64
refl 462
law 9771
subst 9770 293 3119 9245 9772
subst 9745 9746 9366 9769 9773
refl 602
law 9775
subst 9744 462 9366 9774 9776
subst 9694 9726 9695 9743 9777
subst 9694 9695 9367 9725 9778
refl 604
law 9780
subst 9693 602 9367 9779 9781
subst 9365 9686 9368 9691 9782
subst 9365 9368 9297 9685 9783
refl 605
law 9785
subst 9364 604 9297 9784 9786
subst 8865 9298 8878 9363 9787
subst 8865 8878 609 9293 9788
gen 9789
gen 9790
gen 9791
gen 9792
mp 614 8861 9793
intro 9794
imp 581 7607
all 9796
imp 9797 89
all 9798
imp 9799 89
imp 204 9800
all 9801
spec 9801 1 1490
spec 92 1 1490
mp 92 9803 9804
intro 9805
imp 461 7607
all 9807
imp 9808 89
all 9809
imp 9810 89
imp 537 9811
imp 9801 9812
all 9813
= 7 0
imp 9815 89
all 9816
imp 9817 89
imp 9818 592
all 9819
imp 9820 89
all 9821
imp 9822 89
imp 97 9823
ind 9801
* 6 112
s 9826
* 9827 1
* 255 0
s 9829
= 9828 9830
imp 9831 89
all 9832
imp 9833 89
imp 9818 9834
all 9835
spec 9821 0 1490
spec 181 1 1490
imp 97 186
imp 377 9839
= 294 17
imp 9841 89
all 9842
imp 9843 89
imp 108 4014
imp 9844 9845
all 9846
spec 125 193 1490
spec 9847 0 9848
spec 9840 1 9849
mp 9818 9850 1490
spec 97 1 1490
mp 97 9851 9852
mp 180 9838 9853
intro 9854
dne 9855
intro 9856
gen 9857
mp 9836 9837 9858
intro 9859
intro 9860
mp 9824 9825 9861
spec 6797 5 6798
mp 102 9863 6800
mp 537 9864 1490
mp 204 1490 9865
= 7 295
imp 9867 89
all 9868
imp 9869 89
* 6282 17
s 9871
= 7617 9872
imp 9873 89
all 9874
imp 9875 89
imp 9870 9876
all 9877
imp 9878 89
all 9879
imp 9880 89
* 542 5
= 9882 7821
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
= 113 112
imp 9889 89
all 9890
imp 9891 89
* 671 5
= 9893 7832
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 7598 9900
imp 7760 9901
imp 6280 9902
imp 1259 9903
imp 1398 6326
imp 358 9905
all 9906
* 821 5
s 7857
= 9908 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 537 9916
imp 1500 9917
imp 9907 9918
imp 1532 9919
all 9920
= 59 269
imp 9922 89
all 9923
imp 9924 89
imp 522 9925
imp 358 9926
all 9927
* 853 5
* 5544 1
s 9930
= 9929 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 537 9938
imp 533 9939
imp 9928 9940
imp 1536 9941
all 9942
all 9943
spec 558 112 1490
spec 9944 17 9945
spec 9921 17 9946
spec 9904 5 9947
mp 518 9948 1490
mp 529 9949 1490
spec 92 17 1490
mp 9892 9950 9951
mp 875 9952 1490
= 7 719
imp 9954 89
all 9955
imp 9956 89
* 7962 17
s 9958
= 7994 9959
imp 9960 89
all 9961
imp 9962 89
imp 9957 9963
all 9964
imp 9965 89
all 9966
imp 9967 89
= 7 923
imp 9969 89
all 9970
imp 9971 89
* 6547 1
* 6578 17
s 9974
= 9973 9975
imp 9976 89
all 9977
imp 9978 89
imp 9972 9979
all 9980
imp 9981 89
all 9982
imp 9983 89
* 127 9959
+ 9985 17
* 7962 9986
s 9987
= 7994 9988
imp 9989 89
all 9990
imp 9991 89
imp 9957 9992
all 9993
* 17 7821
+ 9995 1
spec 9982 9996 1490
* 853 1
= 9998 5
imp 9999 89
all 10000
imp 10001 89
s 8071
* 7666 10003
* 112 10003
+ 10005 5
* 6282 10006
s 10007
= 1 9988
* 7962 1
s 10010
* 127 10011
+ 10012 1
* 7962 10013
s 10014
* 7964 10011
= 10015 10016
* 6578 1
s 10018
* 5 10019
+ 10020 1
* 6578 10021
s 10022
* 6578 5
s 10024
* 10025 10019
= 10023 10026
all 10027
spec 569 6282 1490
spec 10028 112 10029
spec 10017 5 10030
refl 10008
law 10032
subst 10009 10008 10004 10031 10033
= 1 127
imp 10035 89
* 7964 9959
= 7994 10037
imp 10038 89
all 10039
imp 10040 89
* 6578 378
s 10042
= 9998 10043
imp 10044 89
all 10045
imp 10046 89
* 10043 5
= 9998 10048
imp 10049 89
all 10050
imp 10051 89
imp 10047 10052
= 7914 17
imp 10054 89
all 10055
imp 10056 89
= 7914 69
imp 10058 89
all 10059
imp 10060 89
imp 10057 10061
all 10062
* 193 249
s 10064
spec 435 10065 1490
spec 10063 7666 10066
spec 10053 10003 10067
= 7 378
imp 10069 89
all 10070
imp 10071 89
= 9973 10043
imp 10073 89
all 10074
imp 10075 89
imp 7991 10076
spec 10077 1 1490
spec 209 127 7550
spec 438 1 1490
spec 437 127 10080
mp 9957 10081 1490
mp 1316 10079 10082
mp 10036 10083 1490
mp 10072 10078 10084
mp 7998 10068 10085
mp 10041 1490 10086
intro 10087
* 6578 112
s 10089
* 10043 10090
= 9973 10091
imp 10092 89
all 10093
imp 10094 89
subst 2056 1 127 1490 2058
* 923 269
s 10097
* 10098 1
= 10099 5
imp 10100 89
all 10101
imp 10102 89
* 10003 7666
= 1 10037
* 7964 1
* 1 7964
= 10106 10107
spec 66 7666 1490
spec 10108 10003 10109
refl 10004
law 10111
subst 10105 10004 10104 10110 10112
* 5514 1
= 10114 9959
imp 10115 89
all 10116
imp 10117 89
= 10099 10090
imp 10119 89
all 10120
imp 10121 89
* 10090 5
= 10099 10123
imp 10124 89
all 10125
imp 10126 89
imp 10122 10127
* 1575 858
s 10129
* 10130 1
= 10131 17
imp 10132 89
all 10133
imp 10134 89
= 10131 69
imp 10136 89
all 10137
imp 10138 89
imp 10135 10139
all 10140
spec 435 5485 1490
spec 10141 10003 10142
spec 10128 7666 10143
* 5485 17
= 10145 10003
spec 10116 17 1490
mp 10146 10147 1490
intro 10148
mp 10118 10144 10149
subst 10103 10104 10004 10113 10150
subst 10095 127 1 10096 10151
mp 10041 1490 10152
intro 10153
mp 10036 10088 10154
intro 10155
dne 10156
subst 10002 10004 10008 10034 10157
intro 10158
gen 10159
mp 9994 9997 10160
intro 10161
mp 9984 1490 10162
intro 10163
gen 10164
mp 9885 1490 10165
intro 10166
dne 10167
mp 9968 1490 10168
intro 10169
gen 10170
mp 9888 9953 10171
intro 10172
dne 10173
mp 9881 1490 10174
intro 10175
gen 10176
mp 9799 9866 10177
intro 10178
dne 10179
intro 10180
intro 10181
gen 10182
mp 9814 9862 10183
mp 9802 9806 10184
intro 10185
intro 10186
gen 10187
gen 10188
mp 601 9795 10189
intro 10190
s 148
* 17 10192
+ 10193 5
* 112 10194
s 10195
= 10196 1
* 17 17
* 5 10198
* 1 10199
+ 4434 8890
+ 10200 10201
+ 51 10202
s 507
* 10204 10192
= 1 10205
= 10205 1
+ 51 8890
+ 51 4434
* 10208 10209
+ 51 8868
+ 51 8866
* 10211 10212
= 10213 1
+ 10200 8890
+ 10209 10215
* 5 8871
+ 10217 8868
+ 10212 10218
= 10219 1
+ 4434 10215
+ 51 10221
+ 8866 10218
+ 51 10223
= 10224 222
+ 10217 1
+ 8866 10226
+ 8866 1
+ 10217 10228
= 10227 10229
+ 4603 8
+ 4603 1
+ 5 10232
= 10231 10233
all 10234
spec 34 4434 1490
spec 10235 10200 10236
spec 10230 8890 10237
refl 10222
law 10239
subst 10225 10221 10202 10238 10240
+ 10212 1
+ 51 10228
= 10242 10243
+ 8411 1
= 10245 9701
all 10246
spec 23 51 1490
spec 10247 4434 10248
spec 10244 10215 10249
subst 10220 10222 10203 10241 10250
* 51 10209
* 8890 10209
+ 10252 10253
* 51 10212
* 8868 10212
+ 10255 10256
= 10257 1
+ 10209 10253
+ 10212 10256
= 10260 10242
= 10256 1
+ 8890 10200
+ 8868 1
+ 1 8868
= 10264 10265
spec 15 8890 1490
spec 10266 10200 10267
* 8890 4434
+ 9175 10269
* 8868 51
* 8868 8866
+ 10271 10272
= 10273 1
+ 8890 10269
+ 8868 10272
= 10276 10264
= 10272 1
* 1 10198
* 5 10279
* 5 8870
* 17 10281
= 10282 1
* 64 10198
spec 9184 10198 9185
* 59 10198
* 69 8870
* 1 8870
= 10287 10288
= 70 4434
spec 66 5 1490
spec 10290 1 10291
refl 10286
law 10293
subst 10289 59 64 10292 10294
= 1 10287
* 148 1
* 112 59
= 10297 10298
all 10299
spec 86 5 1490
spec 10300 1 10301
spec 84 10198 10302
subst 10296 10286 10280 10303 10294
subst 10283 10286 10284 10295 10304
subst 10283 10284 10200 10285 10305
* 17 4434
* 5 10307
* 112 8866
* 17 10309
= 10310 70
= 10309 1
* 4434 17
* 8866 1
* 5 424
= 10314 10315
spec 85 17 3048
spec 10316 17 10317
* 70 17
* 148 112
= 10320 1076
= 424 1076
spec 66 17 1490
spec 10322 1 10323
refl 10319
law 10325
subst 10321 70 4434 10324 10326
= 1 10320
spec 9114 1 9115
spec 10299 17 10329
subst 10328 10319 10307 10330 10326
subst 10312 10319 10313 10327 10331
subst 10312 10313 10279 10318 10332
refl 10308
law 10334
subst 10311 10307 10279 10333 10335
* 17 424
= 9202 10337
spec 10300 17 10301
spec 10338 4434 10339
subst 10278 10308 10280 10336 10340
subst 10278 10280 10200 10306 10341
refl 10275
law 10343
subst 10277 10269 10200 10342 10344
+ 1 10272
= 10273 10346
spec 53 8890 1490
refl 10270
law 10349
subst 10347 9175 8890 10348 10350
subst 10274 10275 10263 10345 10351
* 8868 222
+ 10271 9202
= 10353 10354
* 8892 8
* 8892 5
+ 10357 9111
= 10356 10358
all 10359
spec 74 8890 1490
spec 10360 51 10361
spec 10355 4434 10362
subst 10262 10270 10263 10352 10363
subst 10262 10263 10215 10268 10364
refl 10259
law 10366
subst 10261 10253 10215 10365 10367
+ 1 10256
= 10257 10369
= 10255 1
* 51 51
* 51 4434
+ 10372 10373
* 51 8866
+ 10372 10375
= 10376 1
+ 51 10373
+ 51 10375
= 10379 222
spec 56 4434 1490
refl 10378
law 10382
subst 10380 10373 4434 10381 10383
+ 1 10375
= 10376 10385
spec 56 51 1490
refl 10374
law 10388
subst 10386 10372 51 10387 10389
subst 10377 10378 10209 10384 10390
* 51 222
+ 10372 55
= 10392 10393
spec 9670 51 9671
spec 10394 4434 10395
subst 10371 10374 10209 10391 10396
refl 10254
law 10398
subst 10370 10252 10209 10397 10399
subst 10258 10259 10216 10368 10400
* 10211 1
+ 55 9202
= 10402 10403
spec 8415 8890 8416
spec 10404 10209 10405
subst 10214 10254 10216 10401 10406
subst 10214 10216 10203 10251 10407
* 10208 560
* 10211 10192
= 10410 10402
= 10192 1
+ 4434 51
+ 1 8866
= 10228 10414
spec 15 4434 1490
spec 10415 51 10416
s 4434
+ 8866 51
= 1 10419
= 10419 1
+ 4434 0
s 10422
+ 8866 0
s 10424
= 10425 193
add0 4434
law 10427
refl 10423
law 10429
subst 10426 10422 4434 10428 10430
addS 4434 0
law 10432
subst 10421 10423 10418 10431 10433
refl 10413
law 10435
subst 10420 10413 10418 10434 10436
= 10192 193
refl 560
law 10439
subst 10438 70 4434 10324 10440
subst 10412 10418 10413 10437 10441
subst 10412 10413 10209 10417 10442
refl 10409
law 10444
subst 10411 560 10209 10443 10445
* 1 10192
= 10205 10447
= 10204 1
+ 8890 51
spec 10266 51 10267
s 8890
+ 8868 51
= 1 10453
= 10453 1
+ 8890 0
s 10456
+ 8868 0
s 10458
= 10459 193
add0 8890
law 10461
refl 10457
law 10463
subst 10460 10456 8890 10462 10464
addS 8890 0
law 10466
subst 10455 10457 10452 10465 10467
refl 10450
law 10469
subst 10454 10450 10452 10468 10470
= 10204 193
spec 10322 5 10323
refl 565
law 10474
subst 10472 69 8890 10473 10475
subst 10449 10452 10450 10471 10476
subst 10449 10450 10208 10451 10477
refl 566
law 10479
subst 10448 565 10208 10478 10480
subst 10207 10409 10210 10446 10481
subst 10207 10210 10203 10408 10482
subst 10206 566 10203 10483 10480
+ 10202 51
+ 8866 8868
+ 10217 10486
+ 10487 51
= 10488 1
+ 51 10201
+ 10200 10490
+ 10217 222
+ 51 10226
= 10492 10493
* 17 8895
+ 10495 8
+ 10495 1
+ 5 10497
= 10496 10498
all 10499
spec 34 10200 1490
spec 10500 51 10501
spec 10494 10201 10502
+ 10201 51
+ 10200 10504
+ 10486 51
+ 10217 10506
= 10507 10226
= 10506 1
+ 4434 10208
+ 8866 222
= 10511 10243
spec 10235 51 10236
spec 10512 8890 10513
+ 4434 10450
+ 8866 10453
= 10516 10228
refl 10515
law 10518
subst 10517 10450 10208 10451 10519
+ 10486 1
+ 8866 10264
= 10521 10522
+ 4603 5
+ 10524 1
= 10525 10231
all 10526
spec 23 4434 1490
spec 10527 8890 10528
spec 10523 51 10529
subst 10509 10515 10510 10520 10530
subst 10509 10510 10490 10514 10531
refl 10505
law 10533
subst 10508 10504 10490 10532 10534
+ 10487 1
+ 10217 10521
= 10536 10537
+ 10495 5
+ 10539 1
= 10540 10496
all 10541
spec 23 10200 1490
spec 10542 10201 10543
spec 10538 51 10544
subst 10489 10505 10491 10535 10545
subst 10489 10491 10203 10503 10546
s 10202
= 1 10488
+ 10202 0
s 10550
+ 10487 0
s 10552
= 10553 193
add0 10202
law 10555
refl 10551
law 10557
subst 10554 10550 10202 10556 10558
addS 10202 0
law 10560
subst 10489 10551 10548 10559 10561
refl 10485
law 10563
subst 10549 10485 10548 10562 10564
= 10196 193
= 10195 1
* 1 8890
+ 10568 5
+ 1 10569
* 17 10570
* 5 8868
+ 10572 17
+ 5 10573
* 112 10574
= 10575 1
* 17 10569
+ 70 10577
* 112 10573
+ 148 10579
= 10580 1
+ 4434 10577
+ 8866 10579
= 10583 10228
= 10579 1
* 17 10568
+ 10586 69
* 112 10572
+ 10588 507
= 10589 1
+ 10200 69
+ 10217 507
= 10592 10226
refl 10591
law 10594
subst 10593 69 8890 10473 10595
+ 1 507
= 10589 10597
= 10588 1
* 17 8890
* 1 10600
* 5 9564
= 10602 59
= 9564 1
* 8890 17
spec 10338 17 10339
* 69 17
= 9570 1076
refl 10607
law 10609
subst 10608 69 8890 10473 10610
= 1 9570
* 507 1
* 112 70
= 10613 10614
spec 9114 5 9115
spec 10615 17 10616
subst 10612 10607 10600 10617 10610
subst 10604 10607 10605 10611 10618
subst 10604 10605 10199 10606 10619
refl 10601
law 10621
subst 10603 10600 10199 10620 10622
* 4434 8890
spec 10316 8890 10317
* 70 8890
* 148 8868
= 10627 8869
refl 10626
law 10629
subst 10628 70 4434 10324 10630
= 1 10627
spec 10299 8890 10329
subst 10632 10626 10586 10633 10630
subst 10599 10626 10624 10631 10634
subst 10599 10624 10601 10625 10635
subst 10599 10601 10200 10623 10636
refl 10587
law 10638
subst 10598 10586 10200 10637 10639
subst 10590 10591 10215 10596 10640
+ 10572 1
* 112 10642
+ 10588 424
= 10643 10644
spec 9084 10568 9085
spec 10645 5 10646
subst 10585 10587 10215 10641 10647
refl 10582
law 10649
subst 10584 10577 10215 10648 10650
+ 1 10579
= 10580 10652
refl 10578
law 10654
subst 10653 70 4434 10324 10655
subst 10581 10582 10221 10651 10656
spec 9084 1 9085
spec 8263 10569 10658
subst 10576 10578 10221 10657 10659
subst 10576 10221 10202 10238 10660
= 10195 424
= 10194 1
+ 10569 1
+ 10573 5
= 10665 1
+ 10568 13
+ 10572 8
+ 5 10642
= 10668 10669
* 17 8892
+ 10671 8
+ 10671 1
+ 5 10673
= 10672 10674
all 10675
spec 34 10568 1490
spec 10676 1 10677
spec 10670 5 10678
+ 10568 8
+ 10572 18
= 10681 10642
refl 10680
law 10683
subst 10682 8 13 8453 10684
+ 10573 1
+ 10572 25
= 10686 10687
+ 10671 5
+ 10689 1
= 10690 10672
all 10691
spec 23 10568 1490
spec 10692 5 10693
spec 10688 1 10694
subst 10666 10680 10667 10685 10695
subst 10666 10667 10570 10679 10696
= 10194 13
= 10193 1
* 5 10209
* 17 10212
= 10701 1
+ 5 10568
spec 7576 10568 7577
* 5 4434
+ 8247 10705
* 17 8866
+ 8250 10707
= 10708 1
+ 5 10705
+ 17 10707
= 10711 25
= 10707 1
* 64 17
spec 9184 17 9185
* 59 17
* 69 112
= 10717 1076
refl 10716
law 10719
subst 10718 59 64 10292 10720
= 1 10717
spec 84 17 10302
subst 10722 10716 10705 10723 10720
subst 10713 10716 10714 10721 10724
subst 10713 10714 10568 10715 10725
refl 10710
law 10727
subst 10712 10705 10568 10726 10728
+ 1 10707
= 10708 10730
refl 10706
law 10732
subst 10731 8247 5 2848 10733
subst 10709 10710 10703 10729 10734
spec 8279 4434 8280
subst 10702 10706 10703 10735 10736
subst 10702 10703 10569 10704 10737
= 10193 70
refl 561
law 10740
subst 10739 560 10209 10443 10741
subst 10699 10700 10569 10738 10742
refl 562
law 10744
subst 10698 561 10569 10743 10745
subst 10663 10664 10570 10697 10746
refl 563
law 10748
subst 10662 562 10570 10747 10749
subst 10567 10571 10202 10661 10750
refl 564
law 10752
subst 10566 563 10202 10751 10753
subst 10197 10548 10485 10565 10754
subst 10197 10485 10203 10547 10755
subst 10197 10203 566 10484 10756
gen 10757
gen 10758
gen 10759
mp 570 10191 10760
intro 10761
* 4854 5
* 5485 1
s 10764
= 10763 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
= 58 378
imp 10773 89
all 10774
spec 6279 193 1490
spec 414 1 1490
mp 414 10776 10777
imp 790 186
imp 6130 10779
spec 9847 17 9848
spec 10780 112 10781
+ 193 5
= 10783 17
spec 579 5 1490
+ 6 17
= 10786 1
+ 51 13
+ 168 5
= 1 10789
= 10789 1
+ 3117 5
= 10792 1
+ 51 18
= 10794 222
refl 9701
law 10796
subst 10795 8 13 8453 10797
+ 3117 1
+ 51 25
= 10799 10800
spec 10247 5 10248
spec 10801 1 10802
subst 10793 9701 10788 10798 10803
= 10789 13
= 168 1
+ 5 51
spec 7576 51 7577
= 1 3145
= 3145 1
+ 5 0
s 10811
= 3153 193
add0 5
law 10814
refl 10812
law 10816
subst 10813 10811 5 10815 10817
addS 5 0
law 10819
subst 10810 10812 6 10818 10820
refl 10807
law 10822
subst 10809 10807 6 10821 10823
subst 10806 10807 8411 10808 10824
refl 7
law 10826
subst 10805 6 8411 10825 10827
subst 10791 10245 10788 10804 10828
subst 10790 7 10788 10829 10827
+ 222 5
spec 10247 1 10248
spec 10246 5 10832
= 10786 42
= 6 1
+ 1 51
spec 15 1 1490
spec 14 51 10837
= 1 10807
= 10807 1
+ 1 0
s 10841
= 10812 193
add0 1
law 10844
refl 10842
law 10846
subst 10843 10841 1 10845 10847
addS 1 0
law 10849
subst 10840 10842 193 10848 10850
refl 10836
law 10852
subst 10839 10836 193 10851 10853
subst 10835 10836 222 10838 10854
refl 10783
law 10856
subst 10834 193 222 10855 10857
subst 10787 10831 10788 10833 10858
subst 10787 10788 7 10830 10859
subst 10787 7 17 1490 10860
mp 10784 10785 10861
intro 10862
mp 581 10782 10863
mp 1528 10864 1490
mp 7598 10778 10865
* 6425 5
s 10114
= 10867 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
* 4854 1
* 4853 4853
* 4853 10877
s 10878
= 10876 10879
imp 10880 89
all 10881
= 222 4853
imp 10883 89
all 10884
imp 10885 89
spec 505 538 1490
= 222 296
imp 10888 89
all 10889
imp 10890 89
imp 358 10891
imp 7768 10892
spec 422 168 1490
spec 10893 378 10894
mp 7764 10895 7799
mp 1532 10896 1490
mp 10886 10887 10897
* 719 269
s 10899
* 10900 5
s 10099
= 10901 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
* 295 17
* 295 6424
* 10910 10911
+ 10912 5
* 6425 10913
= 10914 10868
imp 10915 89
all 10916
imp 10917 89
* 293 4853
* 2387 10919
+ 10920 1
spec 10907 10921 1490
* 4854 10921
* 5485 10920
s 10924
= 10923 10925
spec 10916 10920 1490
= 10914 1
* 4854 10920
+ 10929 10876
* 6425 10912
+ 10931 10867
= 10932 1
+ 10929 10879
* 6424 6424
* 6424 10935
s 10936
+ 10931 10937
= 10938 1
* 670 10920
s 10940
+ 10929 10941
* 5423 10912
s 10943
+ 10931 10944
= 10945 1
+ 4854 670
* 10947 10920
s 10948
+ 6425 5423
* 10950 10912
s 10951
* 1 10912
s 10953
= 10952 10954
= 1 5514
= 5514 1
+ 293 168
* 10958 249
s 10959
+ 295 293
* 10961 676
s 10962
= 10963 1
+ 4853 670
s 10965
= 1 10950
+ 6425 1
+ 6424 1
s 10969
= 10968 10970
spec 11 4853 1490
spec 10971 670 10972
refl 10947
law 10974
subst 10967 10947 10966 10973 10975
= 10963 193
* 10961 1
+ 726 462
= 10978 10979
+ 719 5
* 10981 1
+ 7026 59
= 10982 10983
all 10984
spec 80 293 1490
spec 10985 168 10986
spec 10980 249 10987
refl 10960
law 10989
subst 10977 10959 10965 10988 10990
subst 10964 10966 10947 10976 10991
s 2941
= 5514 10993
+ 293 17
s 10995
= 1 10961
addS 293 17
law 10998
refl 10958
law 11000
subst 10997 10958 10996 10999 11001
= 719 193
+ 295 112
= 1 11004
refl 10995
law 11006
subst 11005 10995 127 1490 11007
refl 295
law 11009
subst 11003 127 10995 11008 11010
subst 8422 10996 10958 11002 11011
refl 5485
law 11013
subst 10994 295 10958 11012 11014
subst 10957 10960 10947 10992 11015
subst 10956 5485 10947 11016 11014
refl 10949
law 11018
subst 10955 10947 5485 11017 11019
+ 10929 10940
s 11021
+ 10931 10943
s 11023
= 11024 193
= 1 10951
* 10950 1
* 6425 1
* 5423 1
+ 11028 11029
= 11027 11030
+ 10900 5
* 11032 1
* 10900 1
+ 11034 59
= 11033 11035
all 11036
spec 80 4854 1490
spec 11037 670 11038
spec 11031 10920 11039
refl 10948
law 11041
subst 11026 10948 11021 11040 11042
refl 11022
law 11044
subst 11025 11021 10948 11043 11045
addS 10929 10940
law 11047
subst 10946 11022 10949 11046 11048
subst 10946 10949 10925 11020 11049
+ 10931 193
= 10938 11051
= 1 10943
= 10943 1
* 168 2387
* 249 10919
* 11055 11056
* 676 10911
* 1 11058
= 11059 10936
* 293 10910
= 1 11061
= 11061 1
* 168 5
* 293 11064
* 293 17
* 295 11066
= 11067 726
refl 11065
law 11069
subst 11068 11064 249 1490 11070
+ 10572 8866
+ 8890 11072
+ 5 11073
= 1 11067
= 11067 1
+ 5 8890
* 3119 11077
* 3175 8873
= 11079 1
+ 11077 11072
+ 8873 1
+ 17 10264
= 11082 11083
spec 8153 8890 8154
spec 11084 11072 11085
* 51 11077
* 112 11077
+ 11087 11088
* 51 8873
* 127 8873
+ 11090 11091
= 11092 1
+ 11077 11088
+ 8873 11091
= 11095 11082
= 11091 1
+ 8866 10572
+ 1 4603
= 10232 11099
spec 15 8866 1490
spec 11100 10572 11101
* 112 8890
+ 148 11103
* 127 8868
+ 146 11105
= 11106 1
+ 8866 11103
+ 4603 11105
= 11109 10232
= 11105 1
* 5 507
* 17 2755
= 11113 70
refl 11112
law 11115
subst 11114 507 8868 9271 11116
* 8866 17
* 4603 1
* 17 2245
= 11119 11120
spec 10300 112 10301
spec 11121 17 11122
* 148 17
* 146 112
= 11125 1076
refl 11124
law 11127
subst 11126 148 8866 9599 11128
= 1 11125
* 146 1
* 127 70
= 11131 11132
spec 3066 5 3067
spec 11133 17 11134
subst 11130 11124 11103 11135 11128
subst 11111 11124 11118 11129 11136
subst 11111 11118 11112 11123 11137
subst 11111 11112 10572 11117 11138
refl 11108
law 11140
subst 11110 11103 10572 11139 11141
+ 1 11105
= 11106 11143
refl 11104
law 11145
subst 11144 148 8866 9599 11146
subst 11107 11108 11098 11142 11147
* 127 25
+ 146 2245
= 11149 11150
* 378 8
+ 3062 2250
= 11152 11153
all 11154
spec 74 112 1490
spec 11155 5 11156
spec 11151 8890 11157
subst 11097 11104 11098 11148 11158
subst 11097 11098 11072 11102 11159
refl 11094
law 11161
subst 11096 11088 11072 11160 11162
+ 1 11091
= 11092 11164
= 11090 1
* 51 8890
+ 234 11167
+ 3902 9645
= 11169 1
+ 5 11167
+ 17 9645
= 11172 25
spec 56 8890 1490
refl 11171
law 11175
subst 11173 11167 8890 11174 11176
+ 1 9645
= 11169 11178
refl 11168
law 11180
subst 11179 234 5 9659 11181
subst 11170 11171 11077 11177 11182
spec 9666 8890 9672
subst 11166 11168 11077 11183 11184
refl 11089
law 11186
subst 11165 11087 11077 11185 11187
subst 11093 11094 11081 11163 11188
spec 9766 11077 9767
subst 11080 11089 11081 11189 11190
subst 11080 11081 11074 11086 11191
* 3119 11064
* 3175 11066
= 11194 9764
= 11066 1
* 3117 5
* 3119 17
= 11198 1
+ 234 69
+ 3902 507
= 11201 1
+ 5 69
+ 17 507
= 11204 25
refl 11203
law 11206
subst 11205 69 8890 10473 11207
= 11201 10597
refl 11200
law 11210
subst 11209 234 5 9659 11211
subst 11202 11203 11077 11208 11212
= 9746 9749
spec 8415 17 8416
spec 11214 5 11215
subst 11199 11200 11077 11213 11216
= 11066 4434
refl 11064
law 11219
subst 11218 168 3117 3165 11220
subst 11196 11197 11077 11217 11221
refl 11193
law 11223
subst 11195 11064 11077 11222 11224
* 1 11066
= 11067 11226
subst 11227 293 3119 9245 11070
subst 11076 11193 11078 11225 11228
subst 11076 11078 11074 11192 11229
subst 11075 11065 11074 11230 11070
+ 5 8866
* 3117 11232
+ 17 4603
* 3119 11234
= 11235 1
+ 8890 10572
+ 11232 11237
+ 8868 10671
+ 11234 11239
= 11240 1
+ 8866 11237
+ 5 11242
+ 4603 11239
+ 17 11244
= 11245 25
= 11244 1
+ 8890 11098
+ 4603 10671
+ 8868 11249
= 11250 10264
refl 11248
law 11252
subst 11251 11098 11072 11102 11253
+ 4603 10264
+ 8868 10232
= 11255 11256
+ 931 8
+ 931 1
+ 5 11259
= 11258 11260
all 11261
spec 34 8866 1490
spec 11262 8890 11263
spec 11257 10572 11264
subst 11247 11248 11073 11254 11265
refl 11243
law 11267
subst 11246 11242 11073 11266 11268
+ 11234 1
+ 17 10232
= 11270 11271
spec 8153 8866 8154
spec 11272 11237 11273
subst 11241 11243 11074 11269 11274
* 51 11232
* 17 11232
+ 11276 11277
* 51 11234
* 112 11234
+ 11279 11280
= 11281 1
+ 11232 11277
+ 11234 11280
= 11284 11270
= 11280 1
+ 69 10707
* 112 4603
+ 507 11288
= 11289 1
+ 8890 10707
+ 8868 11288
= 11292 10264
= 11288 1
* 8890 112
spec 10338 112 10339
* 507 127
= 11297 2151
refl 10717
law 11299
subst 11298 69 8890 10473 11300
= 1 11297
spec 10615 112 10616
subst 11302 10717 10707 11303 11300
subst 11294 10717 11295 11301 11304
subst 11294 11295 10572 11296 11305
refl 11291
law 11307
subst 11293 10707 10572 11306 11308
+ 1 11288
= 11289 11310
refl 11287
law 11312
subst 11311 69 8890 10473 11313
subst 11290 11291 11237 11309 11314
* 112 25
+ 507 424
= 11316 11317
spec 9084 5 9085
spec 11318 8866 11319
subst 11286 11287 11237 11315 11320
refl 11283
law 11322
subst 11285 11277 11237 11321 11323
+ 1 11280
= 11281 11325
= 11279 1
+ 234 10375
* 51 4603
+ 3902 11329
= 11330 1
+ 5 10375
+ 17 11329
= 11333 25
spec 56 8866 1490
refl 11332
law 11336
subst 11334 10375 8866 11335 11337
+ 1 11329
= 11330 11339
refl 11328
law 11341
subst 11340 234 5 9659 11342
subst 11331 11332 11232 11338 11343
spec 9666 8866 9672
subst 11327 11328 11232 11344 11345
refl 11278
law 11347
subst 11326 11276 11232 11346 11348
subst 11282 11283 11238 11324 11349
spec 11214 11232 11215
subst 11236 11278 11238 11350 11351
subst 11236 11238 11074 11275 11352
* 3117 2387
* 3119 10910
= 11355 9746
= 10910 1
* 3119 5
* 3175 17
= 11359 1
+ 234 148
+ 3902 146
= 11362 1
+ 5 148
+ 17 146
= 11365 25
refl 11364
law 11367
subst 11366 148 8866 9599 11368
+ 1 146
= 11362 11370
refl 11361
law 11372
subst 11371 234 5 9659 11373
subst 11363 11364 11232 11369 11374
spec 9766 5 9767
subst 11360 11361 11232 11375 11376
= 10910 4434
refl 2387
law 11379
subst 11378 293 3119 9245 11380
subst 11357 11358 11232 11377 11381
refl 11354
law 11383
subst 11356 2387 11232 11382 11384
* 1 10910
= 11061 11386
refl 11055
law 11388
subst 11387 168 3117 3165 11389
subst 11063 11354 11233 11385 11390
subst 11063 11233 11074 11353 11391
subst 11063 11074 11065 11231 11392
subst 11063 11065 4853 11071 11393
subst 11062 11055 4853 11394 11389
* 6424 1
= 11396 10936
= 1 11058
= 11058 1
* 249 293
* 11400 4853
* 676 295
* 11402 6424
* 1 6424
= 11403 11404
* 676 1
= 11406 2941
spec 66 249 1490
spec 11407 293 11408
refl 11401
law 11410
subst 11405 11400 4853 11409 11411
= 1 11403
* 11402 1
* 676 726
= 11414 11415
* 269 5
* 11417 1
* 269 59
= 11418 11419
all 11420
spec 86 249 1490
spec 11421 293 11422
spec 11416 4853 11423
subst 11413 11401 11056 11424 11411
subst 11399 11401 10877 11412 11425
refl 11056
law 11427
subst 11398 11056 10877 11426 11428
refl 10878
law 11430
subst 11397 10877 11056 11429 11431
subst 11060 4853 11055 11395 11432
* 10910 1
* 5423 11434
* 11061 11406
= 11435 11436
* 5469 59
* 269 1
* 296 11439
= 11438 11440
all 11441
* 3816 59
* 1049 70
= 11443 11444
all 11445
all 11446
spec 513 168 1490
spec 11447 249 11448
spec 11442 2387 11449
spec 11437 10919 11450
subst 11054 11057 10878 11433 11451
refl 10940
law 11453
subst 11053 10940 10878 11452 11454
refl 10934
law 11456
subst 11052 10878 10940 11455 11457
subst 10939 10942 10925 11050 11458
+ 10931 1
= 10932 11460
refl 10930
law 11462
subst 11461 10876 10879 1490 11463
subst 10933 10934 10925 11459 11464
+ 10912 1
* 6425 11466
+ 10931 11028
= 11467 11468
* 10900 8
+ 10901 11034
= 11470 11471
all 11472
spec 74 4854 1490
spec 11473 10920 11474
spec 11469 1 11475
subst 10928 10930 10925 11465 11476
mp 10926 10927 11477
intro 11478
mp 10918 10922 11479
intro 11480
mp 10909 1490 11481
intro 11482
gen 11483
mp 10882 10898 11484
intro 11485
dne 11486
mp 10875 1490 11487
intro 11488
gen 11489
mp 10775 10866 11490
intro 11491
dne 11492
mp 10772 1490 11493
intro 11494
gen 11495
mp 536 1490 11496
intro 11497
dne 11498
intro 11499
intro 11500
intro 11501
intro 11502
gen 11503
gen 11504
gen 11505
gen 11506
mp 559 10762 11507
intro 11508
* 2755 69
= 11510 1
* 112 83
* 112 69
* 127 11513
= 11514 1
* 112 9183
* 146 148
= 1 11517
spec 11133 70 11134
refl 509
law 11520
subst 11518 509 11516 11519 11521
= 11514 2245
= 11513 1
* 17 148
= 1 11525
= 11525 1
= 11525 70
refl 9183
law 11529
subst 11528 70 4434 10324 11530
subst 11527 10705 10568 10726 11531
subst 11526 9183 10568 11532 11530
* 17 64
= 11103 1
* 1 69
= 11112 59
refl 11536
law 11538
subst 11537 69 8890 10473 11539
* 4434 5
spec 10316 5 10317
* 70 5
= 11124 4434
refl 11543
law 11545
subst 11544 70 4434 10324 11546
= 1 11124
spec 10299 5 10329
subst 11548 11543 11534 11549 11546
subst 11535 11543 11541 11547 11550
subst 11535 11541 11536 11542 11551
subst 11535 11536 10568 11540 11552
= 11513 424
refl 83
law 11555
subst 11554 59 64 10292 11556
subst 11524 11534 10568 11553 11557
subst 11524 10568 9183 11533 11558
refl 11512
law 11560
subst 11523 83 9183 11559 11561
subst 11515 11516 509 11522 11562
spec 9579 59 9580
subst 11511 11512 509 11563 11564
gen 11565
gen 11566
gen 11567
gen 11568
mp 514 11509 11569
intro 11570
spec 496 1 1490
mp 358 11572 1490
* 168 1
* 17 10198
s 11575
= 11574 11576
imp 11577 89
all 11578
imp 11579 89
s 59
* 6 11581
= 11582 500
spec 11578 11581 1490
s 64
* 193 11585
* 1 1
* 1 11587
s 11588
= 11586 11589
subst 2199 5 193 1490 2207
* 6 5
s 11592
* 5100 11593
= 11594 1
+ 11587 11588
+ 11587 11596
+ 11587 11597
+ 1 11598
+ 1 11599
+ 1 11600
+ 51 11601
+ 51 11602
* 193 193
* 193 11604
s 11605
* 6 6
* 6 11607
s 11608
= 1 11609
= 11609 1
+ 11602 51
+ 498 499
+ 498 11613
+ 498 11614
+ 5 11615
+ 5 11616
+ 5 11617
+ 51 11618
+ 11619 51
= 11620 1
+ 11601 51
+ 51 11622
+ 11618 51
+ 51 11624
= 11625 222
= 11624 1
+ 51 11600
+ 1 11628
spec 9702 11600 9704
+ 11600 51
+ 1 11631
+ 11617 51
+ 5 11633
= 11634 8
= 11633 1
+ 51 11599
+ 1 11637
spec 9702 11599 9704
+ 11599 51
+ 1 11640
+ 11616 51
+ 5 11642
= 11643 8
= 11642 1
+ 51 11598
+ 1 11646
spec 9702 11598 9704
+ 11598 51
+ 1 11649
+ 11615 51
+ 5 11651
= 11652 8
= 11651 1
+ 51 11597
+ 11587 11655
+ 498 222
+ 498 1
+ 51 11658
= 11657 11659
+ 10198 8
+ 10198 1
+ 5 11662
= 11661 11663
all 11664
spec 34 11587 1490
spec 11665 51 11666
spec 11660 11597 11667
+ 11597 51
+ 11587 11669
+ 11614 51
+ 498 11671
= 11672 11658
= 11671 1
+ 51 11596
+ 11587 11675
spec 11660 11596 11667
+ 11596 51
+ 11587 11678
+ 11613 51
+ 498 11680
= 11681 11658
= 11680 1
+ 51 11588
+ 11587 11684
spec 11660 11588 11667
+ 11588 51
+ 11587 11687
+ 499 51
+ 498 11689
= 11690 11658
+ 499 1
+ 1 499
= 11692 11693
spec 15 11588 1490
spec 11694 51 11695
refl 11688
law 11697
subst 11691 11687 11684 11696 11698
+ 11613 1
+ 498 11692
= 11700 11701
+ 10198 5
+ 11703 1
= 11704 11661
all 11705
spec 23 11587 1490
spec 11706 11588 11707
spec 11702 51 11708
subst 11683 11688 11685 11699 11709
subst 11683 11685 11675 11686 11710
refl 11679
law 11712
subst 11682 11678 11675 11711 11713
+ 11614 1
+ 498 11700
= 11715 11716
spec 11706 11596 11707
spec 11717 51 11718
subst 11674 11679 11676 11714 11719
subst 11674 11676 11655 11677 11720
refl 11670
law 11722
subst 11673 11669 11655 11721 11723
+ 11615 1
+ 498 11715
= 11725 11726
spec 11706 11597 11707
spec 11727 51 11728
subst 11654 11670 11656 11724 11729
subst 11654 11656 11646 11668 11730
refl 11650
law 11732
subst 11653 11649 11646 11731 11733
+ 11616 1
+ 5 11725
= 11735 11736
spec 22 11598 8196
spec 11737 51 11738
subst 11645 11650 11647 11734 11739
subst 11645 11647 11637 11648 11740
refl 11641
law 11742
subst 11644 11640 11637 11741 11743
+ 11617 1
+ 5 11735
= 11745 11746
spec 22 11599 8196
spec 11747 51 11748
subst 11636 11641 11638 11744 11749
subst 11636 11638 11628 11639 11750
refl 11632
law 11752
subst 11635 11631 11628 11751 11753
+ 11618 1
+ 5 11745
= 11755 11756
spec 22 11600 8196
spec 11757 51 11758
subst 11627 11632 11629 11754 11759
subst 11627 11629 11602 11630 11760
refl 11623
law 11762
subst 11626 11622 11602 11761 11763
+ 11619 1
+ 51 11755
= 11765 11766
spec 10247 11601 10248
spec 11767 51 11768
subst 11621 11623 11603 11764 11769
s 11602
= 1 11620
+ 11602 0
s 11773
+ 11619 0
s 11775
= 11776 193
add0 11602
law 11778
refl 11774
law 11780
subst 11777 11773 11602 11779 11781
addS 11602 0
law 11783
subst 11621 11774 11771 11782 11784
refl 11612
law 11786
subst 11772 11612 11771 11785 11787
= 11609 193
= 11608 1
+ 1 11587
+ 1 11791
+ 51 11792
* 222 11793
+ 5 498
+ 5 11795
+ 51 11796
* 8411 11797
= 11798 1
+ 1 11597
+ 11793 11800
+ 5 11614
+ 11797 11802
= 11803 1
+ 11792 11800
+ 51 11805
+ 11796 11802
+ 51 11807
= 11808 222
= 11807 1
+ 11791 11800
+ 1 11811
+ 11795 11802
+ 5 11813
= 11814 8
= 11813 1
+ 11587 11800
+ 1 11817
+ 498 11802
+ 5 11819
= 11820 8
+ 498 8
+ 5 11658
= 11822 11823
spec 11665 1 11666
spec 11824 11597 11825
refl 11818
law 11827
subst 11821 11817 11599 11826 11828
+ 11795 1
= 11830 11823
spec 22 11587 8196
spec 11831 11800 11832
subst 11816 11818 11600 11829 11833
refl 11812
law 11835
subst 11815 11811 11600 11834 11836
+ 11796 1
+ 5 11830
= 11838 11839
spec 22 11791 8196
spec 11840 11800 11841
subst 11810 11812 11601 11837 11842
refl 11806
law 11844
subst 11809 11805 11601 11843 11845
+ 11797 1
+ 51 11838
= 11847 11848
spec 10247 11792 10248
spec 11849 11800 11850
subst 11804 11806 11602 11846 11851
* 51 11793
* 1 11793
+ 11853 11854
* 51 11797
* 5 11797
+ 11856 11857
= 11858 1
+ 11793 11854
+ 11797 11857
= 11861 11847
= 11857 1
* 1 11792
+ 52 11864
* 5 11796
+ 8247 11866
= 11867 1
+ 1 11864
+ 5 11866
= 11870 8
= 11866 1
* 1 11791
+ 11587 11873
* 5 11795
+ 498 11875
= 11876 11658
* 5 8
+ 498 59
= 11878 11879
spec 73 1 8300
spec 11880 11587 11881
refl 11874
law 11883
subst 11877 11873 11596 11882 11884
spec 11880 11791 11881
subst 11872 11874 11597 11885 11886
refl 11869
law 11888
subst 11871 11864 11597 11887 11889
+ 1 11866
= 11867 11891
refl 11865
law 11893
subst 11892 52 1 8308 11894
subst 11868 11869 11800 11890 11895
spec 8315 11792 8316
subst 11863 11865 11800 11896 11897
refl 11860
law 11899
subst 11862 11854 11800 11898 11900
+ 1 11857
= 11858 11902
= 11856 1
* 51 11792
+ 10372 11905
* 51 11796
+ 10372 11907
= 11908 1
+ 51 11905
+ 51 11907
= 11911 222
= 11907 1
* 51 11791
+ 55 11914
* 51 11795
+ 234 11916
= 11917 1
+ 1 11914
+ 5 11916
= 11920 8
= 11916 1
* 51 11587
+ 55 11923
* 51 498
+ 234 11925
= 11926 1
+ 1 11923
+ 5 11925
= 11929 8
spec 56 11587 1490
refl 11928
law 11932
subst 11930 11923 11587 11931 11933
+ 1 11925
= 11926 11935
refl 11924
law 11937
subst 11936 55 1 8797 11938
subst 11927 11928 11791 11934 11939
spec 9670 1 9671
spec 9669 11587 11941
subst 11922 11924 11791 11940 11942
refl 11919
law 11944
subst 11921 11914 11791 11943 11945
+ 1 11916
= 11917 11947
refl 11915
law 11949
subst 11948 55 1 8797 11950
subst 11918 11919 11792 11946 11951
spec 9669 11791 11941
subst 11913 11915 11792 11952 11953
refl 11910
law 11955
subst 11912 11905 11792 11954 11956
+ 1 11907
= 11908 11958
refl 11906
law 11960
subst 11959 10372 51 10387 11961
subst 11909 11910 11793 11957 11962
spec 10394 11792 10395
subst 11904 11906 11793 11963 11964
refl 11855
law 11966
subst 11903 11853 11793 11965 11967
subst 11859 11860 11801 11901 11968
spec 8415 1 8416
spec 8414 11793 11970
subst 11799 11855 11801 11969 11971
subst 11799 11801 11602 11852 11972
* 222 11604
* 8411 11607
= 11975 8412
= 11607 1
* 222 222
* 8411 8411
= 11979 1
+ 222 11791
spec 10246 11791 10832
* 1 222
+ 10392 11983
* 51 8411
* 5 8411
+ 11985 11986
= 11987 1
+ 222 11983
+ 8411 11986
= 11990 10245
= 11986 1
+ 52 11587
+ 8247 498
+ 1 498
= 11994 11995
refl 11993
law 11997
subst 11996 52 1 8308 11998
spec 8315 1 8316
subst 11992 11993 11791 11999 12000
refl 11989
law 12002
subst 11991 11983 11791 12001 12003
+ 1 11986
= 11987 12005
= 11985 1
+ 10372 234
= 12008 1
+ 51 55
+ 51 234
= 12011 222
refl 12010
law 12013
subst 12012 55 1 8797 12014
+ 1 234
= 12008 12016
refl 10393
law 12018
subst 12017 10372 51 10387 12019
subst 12009 12010 222 12015 12020
spec 10394 1 10395
subst 12007 10393 222 12021 12022
refl 11984
law 12024
subst 12006 10392 222 12023 12025
subst 11988 11989 11981 12004 12026
spec 8414 222 11970
subst 11980 11984 11981 12027 12028
subst 11980 11981 11793 11982 12029
* 222 193
* 8411 6
= 12032 8412
refl 12031
law 12034
subst 12033 193 222 10855 12035
* 1 6
= 11607 12037
refl 11604
law 12039
subst 12038 193 222 10855 12040
subst 11977 12031 11978 12036 12041
subst 11977 11978 11793 12030 12042
refl 11974
law 12044
subst 11976 11604 11793 12043 12045
* 1 11607
= 11608 12047
refl 11605
law 12049
subst 12048 193 222 10855 12050
subst 11790 11974 11794 12046 12051
subst 11790 11794 11602 11973 12052
refl 11606
law 12054
subst 11789 11605 11602 12053 12055
subst 11611 11771 11612 11788 12056
subst 11611 11612 11603 11770 12057
subst 11610 11606 11603 12058 12055
+ 51 222
+ 51 11791
* 12060 12061
+ 51 8411
+ 51 11795
* 12063 12064
= 12065 1
+ 1 11800
+ 51 12067
+ 12061 12068
+ 5 11802
+ 51 12070
+ 12064 12071
= 12072 1
+ 11791 12068
+ 51 12074
+ 11795 12071
+ 51 12076
= 12077 222
= 12076 1
+ 11587 12068
+ 1 12080
+ 498 12071
+ 5 12082
= 12083 8
= 12082 1
+ 11587 12067
+ 51 12086
+ 498 12070
+ 51 12088
= 12089 222
= 12088 1
spec 11824 11800 11825
subst 12091 11818 11600 11829 12092
refl 12087
law 12094
subst 12090 12086 11600 12093 12095
spec 11660 12067 11667
subst 12085 12087 11628 12096 12097
refl 12081
law 12099
subst 12084 12080 11628 12098 12100
spec 11831 12068 11832
subst 12079 12081 11629 12101 12102
subst 12079 11629 11602 11630 12103
refl 12075
law 12105
subst 12078 12074 11602 12104 12106
+ 12064 1
+ 51 11830
= 12108 12109
spec 10247 11791 10248
spec 12110 12068 12111
subst 12073 12075 11603 12107 12112
* 51 12061
* 222 12061
+ 12114 12115
* 51 12064
* 8411 12064
+ 12117 12118
= 12119 1
+ 12061 12115
+ 12064 12118
= 12122 12108
= 12118 1
+ 1 11596
+ 12061 12125
+ 5 11613
+ 12064 12127
= 12128 1
+ 11791 12125
+ 51 12130
+ 11795 12127
+ 51 12132
= 12133 222
= 12132 1
+ 11587 12125
+ 1 12136
+ 498 12127
+ 5 12138
= 12139 8
spec 11824 11596 11825
refl 12137
law 12142
subst 12140 12136 11800 12141 12143
spec 11831 12125 11832
subst 12135 12137 12067 12144 12145
refl 12131
law 12147
subst 12134 12130 12067 12146 12148
spec 12110 12125 12111
subst 12129 12131 12068 12149 12150
* 1 12061
+ 12114 12152
* 5 12064
+ 12117 12154
= 12155 1
+ 12061 12152
+ 12064 12154
= 12158 12108
= 12154 1
+ 52 11873
+ 8247 11875
= 12162 1
+ 1 11873
+ 5 11875
= 12165 8
refl 12164
law 12167
subst 12166 11873 11596 11882 12168
+ 1 11875
= 12162 12170
refl 12161
law 12172
subst 12171 52 1 8308 12173
subst 12163 12164 12125 12169 12174
spec 8315 11791 8316
subst 12160 12161 12125 12175 12176
refl 12157
law 12178
subst 12159 12152 12125 12177 12179
+ 1 12154
= 12155 12181
= 12117 1
+ 10372 11914
+ 10372 11916
= 12185 1
+ 51 11914
+ 51 11916
= 12188 222
refl 12187
law 12190
subst 12189 11914 11791 11943 12191
= 12185 11947
refl 12184
law 12194
subst 12193 10372 51 10387 12195
subst 12186 12187 12061 12192 12196
spec 10394 11791 10395
subst 12183 12184 12061 12197 12198
refl 12153
law 12200
subst 12182 12114 12061 12199 12201
subst 12156 12157 12126 12180 12202
spec 8414 12061 11970
subst 12124 12153 12126 12203 12204
subst 12124 12126 12068 12151 12205
refl 12121
law 12207
subst 12123 12115 12068 12206 12208
+ 1 12118
= 12119 12210
refl 12116
law 12212
subst 12211 12114 12061 12199 12213
subst 12120 12121 12069 12209 12214
* 12063 1
+ 55 8412
= 12216 12217
spec 8415 222 8416
spec 12218 12061 12219
subst 12066 12116 12069 12215 12220
subst 12066 12069 11603 12113 12221
* 193 1
s 12223
* 12060 12224
* 12063 11593
= 12226 12216
= 11593 1
+ 11791 51
+ 11795 51
= 12230 1
+ 51 11587
+ 1 12232
spec 9702 11587 9704
+ 11587 51
+ 1 12235
+ 498 51
+ 5 12237
= 12238 8
= 11658 11995
spec 15 11587 1490
spec 12240 51 12241
refl 12236
law 12243
subst 12239 12235 12232 12242 12244
spec 11831 51 11832
subst 12231 12236 12233 12245 12246
subst 12231 12233 12061 12234 12247
s 11791
= 1 12230
+ 11791 0
s 12251
+ 11795 0
s 12253
= 12254 193
add0 11791
law 12256
refl 12252
law 12258
subst 12255 12251 11791 12257 12259
addS 11791 0
law 12261
subst 12231 12252 12249 12260 12262
refl 12229
law 12264
subst 12250 12229 12249 12263 12265
= 11593 193
= 11592 1
* 222 1
* 8411 5
= 12270 1
+ 55 11587
+ 234 498
= 12273 11995
refl 12272
law 12275
subst 12274 55 1 8797 12276
spec 8414 1 11970
subst 12271 12272 11791 12277 12278
= 11592 64
refl 12223
law 12281
subst 12280 193 222 10855 12282
subst 12268 12269 11791 12279 12283
refl 12224
law 12285
subst 12267 12223 11791 12284 12286
subst 12228 12249 12229 12266 12287
subst 12228 12229 12061 12248 12288
refl 12225
law 12290
subst 12227 12224 12061 12289 12291
* 1 11593
= 11594 12293
s 193
= 5100 1
+ 222 51
+ 8411 51
= 12298 1
+ 51 10836
+ 51 10807
= 12301 222
refl 12300
law 12303
subst 12302 10836 222 10838 12304
spec 10246 51 10832
subst 12299 12300 12060 12305 12306
s 222
= 1 12298
+ 222 0
s 12310
+ 8411 0
s 12312
= 12313 193
add0 222
law 12315
refl 12311
law 12317
subst 12314 12310 222 12316 12318
addS 222 0
law 12320
subst 12299 12311 12308 12319 12321
refl 12297
law 12323
subst 12309 12297 12308 12322 12324
= 5100 193
refl 12295
law 12327
subst 12326 193 222 10855 12328
subst 12296 12308 12297 12325 12329
subst 12296 12297 12060 12307 12330
* 12295 12224
refl 12332
law 12333
subst 12294 12295 12060 12331 12334
subst 11595 12225 12062 12292 12335
subst 11595 12062 11603 12222 12336
subst 11595 11603 11606 12059 12337
subst 11590 193 5 11591 12338
mp 11583 11584 12339
intro 12340
mp 11580 1490 12341
intro 12342
gen 12343
mp 196 11573 12344
intro 12345
dne 12346
intro 12347
gen 12348
mp 506 11571 12349
intro 12350
spec 198 1 1490
mp 358 2046 1490
mp 2042 12353 2059
intro 12354
mp 192 12352 12355
intro 12356
gen 12357
mp 497 12351 12358
intro 12359
imp 484 89
all 12361
= 6818 17
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 771 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
* 193 5
spec 474 12373 1490
spec 12372 17 12374
imp 779 89
all 12376
imp 12377 89
spec 12376 1 1490
imp 6825 779
* 539 1
+ 12381 5
= 12382 249
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 4568 12387
imp 12388 89
imp 12389 4577
all 12390
= 477 676
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 259 12396
imp 12397 89
= 676 261
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 259 12403
imp 12404 89
imp 12398 12405
all 12406
all 12407
spec 488 112 1490
spec 12408 17 12409
spec 12391 5 12410
spec 12380 1 12411
mp 484 12412 1490
mp 268 12379 12413
intro 12414
mp 12378 1490 12415
intro 12416
gen 12417
mp 12362 12375 12418
intro 12419
dne 12420
gen 12421
gen 12422
gen 12423
mp 495 12360 12424
intro 12425
mp 483 1490 6964
intro 12427
dne 12428
mp 259 1490 12429
mp 481 1490 1490
intro 12431
intro 12432
mp 483 1490 12433
intro 12434
dne 12435
spec 622 1 1490
= 378 1
= 1 6977
subst 12439 477 127 1490 6988
subst 12438 477 261 6989 12440
mp 262 12437 12441
intro 12442
mp 624 1490 12443
intro 12444
gen 12445
mp 480 12436 12446
intro 12447
dne 12448
mp 265 12430 12449
intro 12450
intro 12451
gen 12452
gen 12453
gen 12454
gen 12455
mp 489 12426 12456
intro 12457
= 463 168
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 461 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 473 12468
all 12469
= 7 168
imp 12471 89
all 12472
imp 12473 89
+ 11574 5
= 12475 0
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
ind 473
+ 58 0
= 12487 0
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 414 12492
imp 12493 89
spec 12483 0 1490
mp 414 1490 10777
* 193 0
+ 12497 0
= 12498 0
spec 12489 0 1490
* 6 0
+ 12501 0
= 12502 1
mul0 193
law 12504
add0 12497
law 12506
subst 12503 12497 0 12505 12507
mp 12499 12500 12508
intro 12509
mp 12491 12496 12510
intro 12511
mp 12494 12495 12512
intro 12513
mp 12485 12486 12514
+ 726 5
= 12516 293
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 9870 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
mp 467 1490 1490
intro 12527
intro 12528
mp 469 1490 12529
intro 12530
dne 12531
+ 7026 5
= 12533 295
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 9957 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
= 6 293
imp 12544 89
= 4792 295
imp 12546 89
all 12547
imp 12548 89
+ 726 168
= 12550 293
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
spec 12541 6 1490
imp 10806 89
= 4797 5
imp 12560 89
all 12561
imp 12562 89
imp 12559 12563
imp 4014 12564
spec 210 6 1490
spec 12565 293 12566
mp 6151 12567 1490
mp 12545 12568 1490
mp 12549 1490 12569
+ 462 6
= 12571 168
spec 12552 1 1490
+ 296 168
= 12574 1
s 463
s 7010
= 12577 193
refl 12576
law 12579
subst 12578 463 17 1490 12580
addS 462 5
law 12582
subst 12575 12576 168 12581 12583
mp 12572 12573 12584
intro 12585
mp 12554 12570 12586
intro 12587
mp 12557 12558 12588
intro 12589
mp 12543 1490 12590
intro 12591
+ 726 0
= 12593 293
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 7768 12598
imp 12599 89
spec 12541 0 1490
spec 414 112 1490
mp 7768 1490 12602
* 293 193
+ 12604 0
= 12605 168
spec 12595 193 1490
+ 7453 0
= 12608 1
+ 462 293
= 7294 1
+ 64 1
+ 64 168
= 12612 12613
= 1 295
= 1 168
refl 6
law 12617
subst 12616 6 293 1490 12618
refl 293
law 12620
subst 12615 293 6 12619 12621
+ 58 6
refl 12623
law 12624
subst 12614 6 293 12622 12625
subst 12611 12571 168 12584 12626
mulS 293 1
law 12628
add0 12604
law 12630
subst 12609 12604 12610 12629 12631
subst 12609 12610 168 12627 12632
mp 12606 12607 12633
intro 12634
mp 12597 12603 12635
intro 12636
mp 12600 12601 12637
intro 12638
mp 12543 1490 12639
intro 12640
mp 12545 12592 12641
intro 12642
dne 12643
mp 12543 1490 12644
intro 12645
gen 12646
mp 466 12532 12647
intro 12648
dne 12649
intro 12650
mp 469 1490 7184
intro 12652
dne 12653
mp 461 12651 12654
mp 12526 1490 12655
intro 12656
gen 12657
mp 472 1490 12658
intro 12659
dne 12660
intro 12661
gen 12662
mp 12470 12515 12663
gen 12664
mp 475 12458 12665
intro 12666
= 8 293
imp 12668 89
all 12669
imp 12670 89
imp 12671 443
imp 358 12672
all 12673
imp 12674 447
imp 12675 89
imp 12676 89
imp 358 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 455 12682
all 12683
= 8 0
imp 12685 89
all 12686
imp 12687 89
imp 12688 443
imp 358 12689
all 12690
imp 12691 200
imp 12692 89
imp 12693 89
imp 358 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
ind 455
= 59 168
imp 12701 89
all 12702
imp 12703 89
imp 12688 12704
imp 358 12705
all 12706
imp 102 89
imp 12707 12708
imp 12709 89
imp 12710 89
imp 414 12711
imp 12712 89
spec 12697 193 1490
= 222 0
imp 12715 89
all 12716
imp 12717 89
spec 181 0 1490
spec 1827 1 1828
spec 1826 0 12720
mp 358 12721 1490
mp 12688 12722 1490
mp 12718 12719 12723
intro 12724
dne 12725
intro 12726
intro 12727
gen 12728
mp 12707 1490 12729
mp 102 12730 6800
intro 12731
mp 12710 12496 12732
intro 12733
mp 12713 12714 12734
intro 12735
mp 12699 12700 12736
= 8 295
imp 12738 89
all 12739
imp 12740 89
imp 12741 443
imp 358 12742
all 12743
imp 790 89
imp 12744 12745
imp 12746 89
imp 12747 89
imp 358 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
* 5 168
= 222 12754
imp 12755 89
all 12756
imp 12757 89
* 17 293
= 59 12759
imp 12760 89
all 12761
imp 12762 89
imp 12671 12763
imp 358 12764
all 12765
= 113 12754
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12766 12771
imp 12772 89
imp 12773 89
imp 12758 12774
imp 12775 89
spec 12751 12037 1490
= 222 168
imp 12778 89
all 12779
imp 12780 89
spec 421 6 2209
mp 358 12782 1490
spec 414 5 1490
mp 12781 12783 12784
mp 12758 1490 12785
imp 12616 89
= 70 112
imp 12788 89
all 12789
imp 12790 89
= 70 148
imp 12792 89
all 12793
imp 12794 89
imp 12791 12795
spec 435 1 1490
spec 434 5 12797
spec 12796 168 12798
imp 522 574
imp 358 12800
spec 12801 1 1490
mp 358 12802 1490
spec 437 17 10080
spec 209 168 7550
mp 12671 12805 1490
mp 12787 12806 1490
mp 461 12804 12807
mp 326 12803 12808
mp 443 12799 12809
mp 12763 1490 12810
intro 12811
= 64 12754
spec 12761 5 1490
= 4434 12759
subst 2056 1 168 1490 2058
* 1 293
= 462 12817
spec 66 168 1490
spec 12818 5 12819
subst 12815 168 1 12816 12820
mp 12813 12814 12821
intro 12822
mp 12763 1490 12823
intro 12824
mp 12787 12812 12825
intro 12826
dne 12827
intro 12828
intro 12829
gen 12830
mp 12766 1490 12831
= 8 12754
imp 12833 89
all 12834
imp 12835 89
spec 5940 1 5941
spec 1506 12037 12837
mp 121 12838 1490
spec 364 1 1490
spec 363 6 12840
mp 12781 12841 12784
mp 12836 12839 12842
mp 12770 12832 12843
intro 12844
mp 12773 12786 12845
intro 12846
mp 12776 12777 12847
intro 12848
intro 12849
mp 121 1490 1490
intro 12851
intro 12852
mp 448 1490 12853
intro 12854
dne 12855
mp 121 12850 12856
intro 12857
mp 446 1490 1490
intro 12859
intro 12860
mp 448 1490 12861
intro 12862
dne 12863
mp 446 12858 12864
intro 12865
mp 449 1490 1490
intro 12867
intro 12868
mp 451 1490 12869
intro 12870
dne 12871
mp 449 12866 12872
intro 12873
mp 451 1490 6108
intro 12875
dne 12876
mp 358 12874 12877
intro 12878
mp 452 12879 1490
mp 12753 1490 12880
intro 12881
gen 12882
mp 454 1490 12883
intro 12884
dne 12885
intro 12886
gen 12887
mp 12684 12737 12888
gen 12889
mp 457 12667 12890
intro 12891
+ 3145 1
= 12893 10807
imp 12894 89
all 12895
imp 12896 89
= 3200 18
imp 12898 89
all 12899
imp 12900 89
imp 12901 1504
all 12902
spec 166 5 1490
spec 12903 1 12904
spec 164 51 12905
= 169 10807
imp 12907 89
all 12908
imp 12909 89
= 12893 168
imp 12911 89
all 12912
imp 12913 89
+ 3150 1
= 12915 293
imp 12916 89
all 12917
imp 12918 89
= 12915 5
imp 12920 89
all 12921
imp 12922 89
imp 4014 12923
imp 12919 12924
+ 3187 1
= 12926 17
imp 12927 89
all 12928
imp 12929 89
= 12926 5
imp 12931 89
all 12932
imp 12933 89
imp 108 12934
imp 12930 12935
all 12936
spec 125 10807 1490
spec 12937 6 12938
spec 12925 10836 12939
= 10807 6
imp 10810 12923
spec 110 10807 1490
spec 12942 6 12943
subst 12616 6 8411 10825 12618
subst 10810 8411 6 12945 10808
mp 12941 12944 12946
mp 12914 12940 12947
= 7 10807
imp 12949 89
all 12950
imp 12951 89
= 294 168
imp 12953 89
all 12954
imp 12955 89
imp 186 4014
imp 12956 12957
spec 4027 193 4028
spec 12958 10836 12959
mp 173 12960 1490
= 193 10836
imp 10835 186
spec 110 193 1490
spec 12963 10836 12964
subst 10839 10836 222 10838 10853
subst 10835 222 10836 12966 10855
mp 12962 12965 12967
mp 12952 12961 12968
mp 12910 12948 12969
mp 12897 12906 12970
intro 12971
gen 12972
gen 12973
mp 439 12892 12974
intro 12975
= 2245 507
imp 12977 89
all 12978
imp 12979 89
* 112 64
= 12981 69
spec 12978 64 1490
* 127 8890
= 12984 1
* 424 5
* 2320 17
= 12987 4434
refl 12986
law 12989
subst 12988 424 17 1490 12990
= 1 12987
spec 3061 5 3068
subst 12992 12986 12981 12993 12990
subst 12985 12986 69 12991 12994
mp 12982 12983 12995
intro 12996
mp 12980 1490 12997
intro 12998
gen 12999
mp 427 1490 13000
intro 13001
dne 13002
intro 13003
gen 13004
gen 13005
gen 13006
mp 436 12976 13007
intro 13008
+ 10372 1
= 13010 69
imp 13011 89
all 13012
imp 13013 89
= 222 10372
imp 13015 89
all 13016
imp 13017 89
= 13010 5
imp 13019 89
all 13020
imp 13021 89
imp 13022 358
imp 13018 13023
spec 1827 10372 1828
spec 13024 59 13025
= 51 10372
= 51 1
imp 13028 358
spec 110 51 1490
spec 13029 10372 13030
= 1 10372
refl 10372
law 13033
subst 13032 10372 51 10387 13034
mp 13027 13031 13035
mp 13018 13026 13036
= 13010 148
imp 13038 89
all 13039
imp 13040 89
imp 358 13041
imp 651 13042
= 7779 2320
imp 13044 89
all 13045
imp 13046 89
imp 108 13047
imp 518 13048
all 13049
spec 7794 5 7795
spec 13050 51 13051
spec 13043 1 13052
mp 226 13053 1490
mp 358 13054 1490
mp 13014 13037 13055
intro 13056
intro 13057
gen 13058
gen 13059
mp 423 13009 13060
intro 13061
imp 97 414
spec 175 0 1490
spec 13063 1 13064
mp 97 13065 9852
gen 13066
mp 415 13062 13067
intro 13068
= 51 241
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 239 13074
imp 13075 89
= 51 261
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 259 13081
imp 13082 89
s 327
+ 13084 1
= 13085 275
imp 13086 89
all 13087
imp 13088 89
+ 280 327
= 51 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13089 13095
imp 13096 89
imp 13083 13097
imp 377 13098
all 13099
all 13100
imp 13076 89
imp 13101 13102
imp 13103 89
imp 13104 89
imp 13076 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
spec 407 51 1490
s 10372
= 217 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 51
= 51 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
* 168 51
s 13126
= 7 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 5
= 51 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
s 8866
+ 13141 1
* 273 51
s 13143
= 13142 13144
imp 13145 89
all 13146
imp 13147 89
* 1 13144
+ 13149 8866
= 51 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13148 13155
imp 13156 89
imp 13140 13157
imp 377 13158
all 13159
all 13160
imp 13125 89
imp 13161 13162
imp 13163 89
imp 13164 89
imp 13125 13165
imp 13166 89
spec 13108 51 1490
+ 216 0
= 13169 13112
spec 13114 0 1490
= 13169 1
+ 51 51
= 1 13112
= 13112 1
= 1 13173
= 13173 1
+ 51 0
s 13178
= 13179 193
add0 51
law 13181
refl 13179
law 13183
subst 13180 13178 51 13182 13184
addS 51 0
law 13186
subst 13177 13179 216 13185 13187
refl 13173
law 13189
subst 13176 13173 216 13188 13190
= 13112 193
refl 13112
law 13193
subst 13192 10372 51 10387 13194
subst 13175 216 13173 13191 13195
subst 13174 13112 13173 13196 13194
+ 13173 0
add0 13173
law 13199
= 13169 10841
refl 13169
law 13202
subst 13201 216 13173 13191 13203
subst 13172 13198 13173 13200 13204
subst 13172 13173 13112 13197 13205
mp 13170 13171 13206
intro 13207
mp 13116 1490 13208
* 0 13112
+ 13210 51
= 51 13211
spec 13120 0 1490
= 1 13211
= 13211 1
+ 0 51
spec 3 51 1490
= 13211 10836
= 13210 1
* 0 13173
spec 49 13173 1490
= 13210 48
refl 13210
law 13223
subst 13222 13112 13173 13196 13224
subst 13219 13220 0 13221 13225
refl 13211
law 13227
subst 13218 13210 0 13226 13228
subst 13215 13216 51 13217 13229
subst 13214 13211 51 13230 13228
mp 13212 13213 13231
intro 13232
mp 13122 13209 13233
intro 13234
mp 13125 1490 13235
mp 13161 1490 6207
mp 13125 13237 13235
intro 13238
mp 13164 13236 13239
intro 13240
mp 13167 13168 13241
intro 13242
mp 13110 13111 13243
intro 13244
gen 13245
mp 410 13069 13246
intro 13247
+ 148 1
= 13249 17
imp 13250 89
all 13251
imp 13252 89
= 113 148
imp 13254 89
all 13255
imp 13256 89
= 128 146
imp 13258 89
all 13259
imp 13260 89
= 147 5
imp 13262 89
all 13263
imp 13264 89
imp 13265 790
imp 13261 13266
spec 5940 70 5941
spec 13267 5 13268
= 128 2320
imp 13270 89
all 13271
imp 13272 89
imp 358 13273
spec 364 17 1490
spec 13274 1 13275
imp 2043 358
imp 97 13277
spec 210 0 1490
spec 13278 1 13279
mp 97 13280 9852
refl 0
law 13282
subst 191 0 1 1490 13283
mp 191 1490 13284
intro 13285
mp 2043 13281 13286
mp 358 13276 13287
mp 13257 13269 13288
= 148 1
imp 13290 13265
spec 110 70 1490
spec 13291 5 13292
mp 366 13293 1490
mp 13253 13289 13294
intro 13295
* 17 0
mul0 17
law 13298
= 148 424
refl 70
law 13301
subst 13300 1 0 1490 13302
subst 13290 13297 0 13299 13303
= 1 148
subst 13305 70 5 1490 13302
subst 3505 70 0 13304 13306
mp 232 1490 13307
intro 13308
mp 192 13296 13309
mp 117 1490 13310
intro 13311
gen 13312
mp 368 1490 13313
intro 13314
dne 13315
intro 13316
intro 13317
gen 13318
gen 13319
mp 373 13248 13320
intro 13321
+ 8250 1
= 13323 69
imp 13324 89
all 13325
imp 13326 89
= 25 8250
imp 13328 89
all 13329
imp 13330 89
= 113 9071
imp 13332 89
all 13333
imp 13334 89
+ 9071 1
= 13336 5
imp 13337 89
all 13338
imp 13339 89
imp 13340 121
imp 13335 13341
spec 1507 8247 1508
spec 13342 59 13343
= 5 8247
spec 7557 8247 7558
= 1 8250
refl 8247
law 13348
subst 13347 8247 5 2848 13349
mp 13345 13346 13350
mp 13331 13344 13351
= 13336 148
imp 13353 89
all 13354
imp 13355 89
imp 358 13356
imp 9892 13357
= 147 2320
imp 13359 89
all 13360
imp 13361 89
imp 108 13362
imp 7760 13363
all 13364
= 1330 112
imp 13366 89
all 13367
imp 13368 89
* 378 17
+ 13370 1
= 13371 148
imp 13372 89
all 13373
imp 13374 89
imp 108 13375
imp 13369 13376
all 13377
all 13378
spec 157 5 1490
spec 13379 5 13380
spec 13365 51 13381
spec 13358 1 13382
mp 6143 13383 6145
mp 358 13384 1490
mp 13327 13352 13385
intro 13386
gen 13387
gen 13388
mp 365 13322 13389
intro 13390
mp 345 1490 1490
intro 13392
intro 13393
mp 347 1490 13394
intro 13395
dne 13396
mp 342 1490 1490
intro 13398
intro 13399
mp 344 13397 13400
intro 13401
dne 13402
mp 221 13403 1490
mp 226 13404 1490
intro 13405
intro 13406
intro 13407
gen 13408
gen 13409
gen 13410
mp 354 13391 13411
intro 13412
spec 4027 1 4028
spec 9846 5 13414
spec 5081 1 5082
mp 108 13416 1490
mp 187 13417 1490
mp 186 13415 13418
mp 204 13419 1490
mp 6188 6189 13420
intro 13421
dne 13422
intro 13423
intro 13424
gen 13425
gen 13426
mp 215 13413 13427
intro 13428
mp 192 12352 1490
= 718 112
imp 13431 89
all 13432
imp 13433 89
spec 13432 1 1490
+ 295 5
= 13436 1
= 1 133
refl 135
law 13439
subst 13438 135 17 1490 13440
subst 3705 17 135 13441 3713
= 13436 128
+ 51 3146
+ 112 193
+ 127 6
= 1 13446
= 13446 1
+ 127 8411
= 13449 1
+ 51 3199
= 13451 222
spec 8641 1 8642
refl 3178
law 13454
subst 13452 113 3146 13453 13455
+ 127 222
+ 51 128
= 13457 13458
spec 8653 51 8654
spec 13459 1 13460
subst 13450 3178 13444 13456 13461
= 13446 128
refl 13445
law 13464
subst 13463 193 222 10855 13465
subst 13448 3177 13444 13462 13466
subst 13447 13445 13444 13467 13465
+ 3119 1
+ 3175 5
= 13470 1
+ 3175 1
= 13472 13458
spec 10247 112 10248
spec 13473 1 13474
subst 13471 3178 13444 13456 13475
= 13436 13
refl 294
law 13478
subst 13477 293 3119 9245 13479
subst 13437 13469 13444 13476 13480
subst 13437 13444 13445 13468 13481
subst 13443 193 5 11591 13482
subst 13437 135 17 13442 13483
mp 9841 13435 13484
intro 13485
mp 13434 1490 13486
intro 13487
gen 13488
mp 196 13430 13489
intro 13490
dne 13491
mp 9844 1490 13492
intro 13493
= 112 113
subst 13495 0 1 2059 2887
subst 4310 25 5 1490 13496
mp 37 1490 13497
intro 13498
dne 13499
mp 9844 1490 13500
intro 13501
mp 192 13494 13502
intro 13503
dne 13504
mp 9844 1490 13505
intro 13506
gen 13507
mp 107 1490 13508
intro 13509
dne 13510
intro 13511
intro 13512
gen 13513
gen 13514
mp 211 13429 13515
intro 13516
imp 186 89
= 8 168
imp 13519 89
all 13520
imp 13521 89
imp 13518 13522
all 13523
imp 206 13524
all 13525
imp 97 89
imp 13527 12688
all 13528
ind 206
mp 97 1490 9852
intro 13531
dne 13532
intro 13533
gen 13534
mp 13529 13530 13535
= 25 293
imp 13537 89
all 13538
imp 13539 89
spec 175 1 1490
spec 174 17 13541
imp 12745 522
spec 13543 1 1490
= 718 6
imp 13545 89
all 13546
imp 13547 89
imp 790 13548
spec 175 17 1490
spec 13549 1 13550
mp 121 13551 1490
subst 4024 193 5 11591 13552
mp 9844 1490 13553
intro 13554
mp 447 13544 13555
mp 326 13542 13556
subst 12741 193 5 11591 13557
mp 13540 1490 13558
intro 13559
gen 13560
mp 196 13430 13561
intro 13562
dne 13563
mp 13522 1490 13564
intro 13565
spec 97 6 1490
subst 12671 0 1 2059 13567
mp 13522 1490 13568
intro 13569
mp 192 13566 13570
intro 13571
dne 13572
intro 13573
gen 13574
intro 13575
gen 13576
mp 13526 13536 13577
mp 207 13517 13578
intro 13579
= 193 0
imp 13581 89
= 6 193
imp 13583 89
all 13584
imp 13585 89
imp 13582 13586
imp 198 13587
all 13588
= 0 0
imp 13590 89
= 0 193
imp 13592 89
all 13593
imp 13594 89
imp 13591 13595
ind 198
mp 13590 1490 13283
intro 13598
dne 13599
intro 13600
mp 13596 13597 13601
= 193 193
spec 13584 1 1490
refl 193
law 13605
mp 13603 13604 13606
intro 13607
intro 13608
intro 13609
gen 13610
mp 13589 13602 13611
mp 199 13580 13612
intro 13613
mp 186 13415 1490
spec 110 1 1490
spec 109 5 13616
subst 2199 5 1 1490 2207
mp 2056 13617 13618
mp 204 13615 13619
mp 6188 6189 13620
intro 13621
intro 13622
gen 13623
gen 13624
mp 190 13614 13625
intro 13626
nz 1
law 13628
+ 5 193
= 13630 10811
+ 1 6
= 13632 10841
= 6 0
imp 13633 13634
+ 1 168
= 13636 13
= 168 5
imp 13637 13638
all 13639
spec 46 193 1490
spec 13640 0 13641
spec 13635 5 13642
+ 17 6
= 13644 1
= 1 2880
refl 10811
law 13647
subst 13646 10811 5 10815 13648
subst 10791 5 10811 13649 1490
+ 17 8411
= 13651 1
+ 17 222
= 13653 10800
spec 8495 51 8496
spec 13654 1 13655
subst 13652 9701 10788 10798 13656
= 13644 25
refl 13630
law 13659
subst 13658 193 222 10855 13660
subst 13645 9700 10788 13657 13661
subst 13645 10788 7 10830 13662
subst 13645 7 10811 13650 13663
mp 13631 13643 13664
mp 13581 13629 13665
mp 89 1490 13666
intro 13667
gen 13668
mp 179 1490 13669
intro 13670
dne 13671
intro 13672
gen 13673
mp 182 13627 13674
intro 13675
spec 12954 1 1490
+ 293 5
= 13678 193
= 1 135
refl 25
law 13681
subst 13680 25 5 1490 13682
subst 2199 5 25 13683 2207
= 13678 1
+ 51 42
s 25
s 135
= 1 13688
= 13688 1
+ 42 51
+ 5 112
+ 13692 51
= 13693 1
+ 1 3117
spec 9702 17 9704
+ 1 3145
+ 5 3150
= 13698 8
refl 13697
law 13700
subst 13699 3145 3117 3149 13701
+ 13692 1
= 13703 8493
spec 22 17 8196
spec 13704 51 13705
subst 13694 13697 13695 13702 13706
subst 13694 13695 13686 13696 13707
s 42
= 1 13693
+ 42 0
s 13711
+ 13692 0
s 13713
= 13714 193
add0 42
law 13716
refl 13712
law 13718
subst 13715 13711 42 13717 13719
addS 42 0
law 13721
subst 13694 13712 13709 13720 13722
refl 13691
law 13724
subst 13710 13691 13709 13723 13725
= 13688 193
spec 3147 1 3148
refl 13687
law 13729
subst 13727 25 42 13728 13730
subst 13690 13709 13691 13726 13731
subst 13690 13691 13686 13708 13732
subst 13689 13687 13686 13733 13730
+ 3119 5
= 13735 1
+ 51 135
= 13737 222
refl 10800
law 13739
subst 13738 25 42 13728 13740
= 13469 3178
spec 10247 17 10248
spec 13742 1 13743
subst 13736 10800 13686 13741 13744
= 13678 13
refl 169
law 13747
subst 13746 168 3117 3165 13748
subst 13685 10799 13686 13745 13749
subst 13685 13686 13687 13734 13750
subst 13679 25 5 13684 13751
mp 170 13677 13752
intro 13753
mp 12956 1490 13754
intro 13755
gen 13756
mp 107 1490 13757
intro 13758
dne 13759
intro 13760
gen 13761
gen 13762
mp 176 13676 13763
intro 13764
spec 130 1 1490
+ 113 5
= 13767 18
= 3200 113
= 3199 112
imp 13769 13770
= 5639 8
= 5638 5
imp 13772 13773
all 13774
spec 40 113 1490
spec 13775 17 13776
spec 13771 5 13777
+ 3199 17
= 13779 1
+ 1 13692
+ 133 5
= 1 13782
= 13782 1
+ 3112 5
= 13785 1
+ 5 3146
spec 32 112 8511
+ 17 3199
= 13789 25
refl 8493
law 13791
subst 13790 113 3146 13453 13792
+ 3112 1
+ 17 128
= 13794 13795
spec 8153 112 8154
spec 13796 1 13797
subst 13786 8493 13787 13793 13798
subst 13786 13787 13781 13788 13799
= 13782 13
spec 8641 5 8642
refl 159
law 13803
subst 13801 135 13692 13802 13804
subst 13784 13703 13781 13800 13805
subst 13783 159 13781 13806 13804
+ 3146 5
+ 5 127
+ 13809 17
= 13810 1
+ 1 135
+ 5 133
= 13813 8
refl 13812
law 13815
subst 13814 135 13692 13802 13816
+ 13809 1
= 13818 3181
spec 22 112 8196
spec 13819 5 13820
subst 13811 13812 13781 13817 13821
= 13779 42
refl 13767
law 13824
subst 13823 113 3146 13453 13825
subst 13780 13808 13781 13822 13826
subst 13780 13781 159 13807 13827
subst 13780 159 18 1490 13828
mp 13768 13778 13829
mp 114 13766 13830
intro 13831
mp 132 1490 13832
intro 13833
gen 13834
mp 162 1490 13835
intro 13836
dne 13837
intro 13838
gen 13839
gen 13840
gen 13841
mp 167 13765 13842
intro 13843
+ 1156 1
= 13845 146
imp 13846 89
all 13847
imp 13848 89
+ 2963 1
= 13850 1156
imp 13851 89
all 13852
imp 13853 89
+ 8866 2245
+ 1156 13855
= 13856 146
spec 13852 13855 1490
+ 4603 64
+ 2963 13859
= 13860 1076
= 1 8040
refl 633
law 13863
subst 13862 633 127 1490 13864
subst 6979 127 633 13865 6981
* 8040 5
+ 4603 13867
+ 2963 13868
* 8040 1
= 13869 13870
= 1 3199
refl 113
law 13873
subst 13872 113 17 1490 13874
subst 3705 17 113 13875 3713
= 13869 1
+ 8866 931
+ 2185 13878
+ 64 13879
* 633 113
* 8040 3199
= 1 13882
= 13882 1
+ 5 378
* 13885 3146
+ 17 249
* 13887 13809
= 13888 1
+ 64 8866
+ 2185 931
+ 13890 13891
+ 8890 4603
+ 971 4511
+ 13893 13894
= 13895 1
+ 8866 13891
+ 64 13897
+ 4603 13894
+ 8890 13899
= 13900 8908
+ 4603 8123
+ 971 10232
= 13902 13903
spec 11262 2185 11263
spec 13904 931 13905
refl 13898
law 13907
subst 13901 13897 13879 13906 13908
+ 13893 1
+ 8890 10232
= 13910 13911
spec 9018 8866 9019
spec 13912 13891 13913
subst 13896 13898 13880 13909 13914
* 5 3146
* 378 3146
+ 13916 13917
* 17 13809
* 249 13809
+ 13919 13920
= 13921 1
+ 13890 13917
+ 13893 13920
= 13924 13910
= 13920 1
+ 2250 1156
+ 8718 2963
= 13928 1
+ 2185 1156
+ 971 2963
= 13931 8123
spec 8725 112 8726
refl 13930
law 13934
subst 13932 1156 931 13933 13935
+ 1 2963
= 13928 13937
refl 13927
law 13939
subst 13938 2250 2185 8727 13940
subst 13929 13930 13891 13936 13941
* 249 8
+ 8718 8724
= 13943 13944
* 676 8
* 676 5
+ 13947 11406
= 13946 13948
all 13949
spec 74 378 1490
spec 13950 1 13951
spec 13945 112 13952
subst 13926 13927 13891 13942 13953
refl 13923
law 13955
subst 13925 13917 13891 13954 13956
+ 1 13920
= 13921 13958
= 13919 1
+ 59 8866
+ 69 4603
= 13962 11099
refl 13961
law 13964
subst 13963 59 64 10292 13965
spec 8264 1 8265
spec 72 112 13967
subst 13960 13961 13890 13966 13968
refl 13918
law 13970
subst 13959 13916 13890 13969 13971
subst 13922 13923 13892 13957 13972
* 13887 1
+ 70 8724
= 13974 13975
* 135 1
+ 424 59
= 13977 13978
all 13979
spec 80 5 1490
spec 13980 378 13981
spec 13976 3146 13982
subst 13889 13918 13892 13973 13983
subst 13889 13892 13880 13915 13984
* 13885 113
* 13887 3199
= 13987 13974
refl 13986
law 13989
subst 13988 113 3146 13453 13990
* 1 3199
= 13882 13992
spec 8356 5 8357
refl 13881
law 13995
subst 13993 633 13885 13994 13996
subst 13884 13986 13886 13991 13997
subst 13884 13886 13880 13985 13998
subst 13883 13881 13880 13999 13996
+ 2185 8866
+ 64 14001
+ 931 14002
+ 971 4603
+ 8890 14004
+ 4511 14005
= 14006 1
+ 931 14001
+ 64 14008
+ 4511 14004
+ 8890 14010
= 14011 8908
= 14010 1
+ 931 8866
+ 2185 14014
+ 4511 4603
+ 971 14016
= 14017 8123
+ 4511 1
+ 1 4511
= 14019 14020
spec 15 931 1490
spec 14021 8866 14022
refl 14015
law 14024
subst 14018 14014 13878 14023 14025
+ 4511 8123
+ 971 14019
= 14027 14028
+ 4538 8
+ 4538 1
+ 5 14031
= 14030 14032
all 14033
spec 34 931 1490
spec 14034 2185 14035
spec 14029 8866 14036
subst 14013 14015 13879 14026 14037
refl 14009
law 14039
subst 14012 14008 13879 14038 14040
+ 4511 8908
+ 8890 14019
= 14042 14043
spec 14034 64 14035
spec 14044 14001 14045
subst 14007 14009 13880 14041 14046
* 633 1
+ 8866 14048
+ 931 14049
+ 4511 13868
= 14051 14019
= 13868 1
+ 64 2185
+ 8866 14054
+ 8890 971
+ 4603 14056
= 14057 1
+ 8866 2185
+ 64 14059
+ 4603 971
+ 8890 14061
= 14062 8908
spec 11100 2185 11101
refl 14060
law 14065
subst 14063 14059 14001 14064 14066
+ 4603 8908
= 14068 13911
spec 11262 64 11263
spec 14069 2185 14070
subst 14058 14060 14002 14067 14071
= 13868 10232
= 13867 1
* 13885 1
* 13887 5
= 14076 1
+ 59 2250
+ 69 8718
= 14079 1
+ 64 2250
+ 8890 8718
= 14082 8908
refl 14081
law 14084
subst 14083 2250 2185 8727 14085
= 14079 8731
refl 14078
law 14088
subst 14087 59 64 10292 14089
subst 14080 14081 14054 14086 14090
spec 13976 1 13982
subst 14077 14078 14054 14091 14092
= 13867 64
refl 14048
law 14095
subst 14094 633 13885 13994 14096
subst 14074 14075 14054 14093 14097
refl 14049
law 14099
subst 14073 14048 14054 14098 14100
subst 14053 14055 14002 14072 14101
refl 14050
law 14103
subst 14052 14049 14002 14102 14104
+ 1 13868
= 13869 14106
+ 1156 14049
refl 14108
law 14109
subst 14107 1156 931 13933 14110
subst 13877 14050 14003 14105 14111
subst 13877 14003 13880 14047 14112
subst 13877 13880 13881 14000 14113
subst 13871 113 17 13876 14114
subst 13861 633 127 13866 14115
mp 13857 13858 14116
intro 14117
mp 13854 1490 14118
intro 14119
gen 14120
mp 116 1490 14121
intro 14122
dne 14123
mp 13849 1490 14124
intro 14125
gen 14126
mp 131 1490 14127
intro 14128
dne 14129
intro 14130
intro 14131
gen 14132
gen 14133
gen 14134
gen 14135
mp 158 13844 14136
intro 14137
+ 3109 1
= 14139 133
imp 14140 89
all 14141
imp 14142 89
+ 1159 1
= 14144 3109
imp 14145 89
all 14146
imp 14147 89
+ 3109 8
= 14149 133
spec 14146 8 1490
+ 1159 18
= 14152 3146
+ 8040 1
= 14152 14154
= 14152 1
+ 5 3172
+ 1 14157
+ 633 113
+ 8040 3199
= 1 14160
= 14160 1
+ 13885 3146
+ 13887 13809
= 14164 1
+ 1 3172
+ 5 14166
spec 32 3172 8511
+ 378 3146
+ 5 14169
+ 249 13809
+ 17 14171
= 14172 25
= 14171 1
+ 1 3109
+ 5 1159
= 14176 8
spec 8356 112 8357
refl 14175
law 14179
subst 14177 3109 3172 14178 14180
+ 676 8
+ 5 1428
= 14182 14183
all 14184
spec 34 378 1490
spec 14185 1 14186
spec 3137 112 14187
subst 14174 14175 14166 14181 14188
refl 14170
law 14190
subst 14173 14169 14166 14189 14191
+ 13887 1
+ 17 1356
= 14193 14194
spec 8153 378 8154
spec 14195 3146 14196
subst 14165 14170 14167 14192 14197
subst 14165 14167 14158 14168 14198
+ 13885 113
+ 13887 3199
= 14201 14193
refl 14200
law 14203
subst 14202 113 3146 13453 14204
+ 1 3199
= 14160 14206
refl 14159
law 14208
subst 14207 633 13885 13994 14209
subst 14162 14200 14163 14205 14210
subst 14162 14163 14158 14199 14211
subst 14161 14159 14158 14212 14209
+ 3172 13
+ 127 249
+ 14215 8205
= 14216 1
+ 1 13885
+ 112 14218
+ 5 13887
+ 127 14220
= 14221 1
+ 112 13885
+ 1 14223
+ 127 13887
+ 5 14225
= 14226 8
+ 127 25
= 14228 13795
spec 8653 5 8654
spec 14229 378 14230
refl 14224
law 14232
subst 14227 14223 14157 14231 14233
spec 3182 13885 8661
subst 14222 14224 14158 14234 14235
+ 378 13
+ 112 14237
+ 249 8205
+ 127 14239
= 14240 128
= 14239 1
+ 1 633
+ 5 8040
= 14244 8
refl 14243
law 14246
subst 14245 633 13885 13994 14247
spec 3137 5 14187
subst 14242 14243 14218 14248 14249
refl 14238
law 14251
subst 14241 14237 14218 14250 14252
+ 14215 1
+ 127 1356
= 14254 14255
+ 633 1
= 14257 8650
all 14258
spec 23 112 1490
spec 14259 378 14260
spec 14256 13 14261
subst 14217 14238 14219 14253 14262
subst 14217 14219 14158 14236 14263
+ 3172 8
+ 14215 18
= 14266 14254
refl 14265
law 14268
subst 14267 8 13 8453 14269
+ 1 18
= 14152 14271
refl 14149
law 14273
subst 14272 3109 3172 14178 14274
subst 14156 14265 14214 14270 14275
subst 14156 14214 14158 14264 14276
subst 14156 14158 14159 14213 14277
subst 14155 113 17 13876 14278
subst 14153 633 127 13866 14279
mp 14150 14151 14280
intro 14281
mp 14148 1490 14282
intro 14283
gen 14284
mp 116 1490 14285
intro 14286
dne 14287
mp 14143 1490 14288
intro 14289
gen 14290
mp 131 1490 14291
intro 14292
dne 14293
intro 14294
intro 14295
gen 14296
gen 14297
gen 14298
gen 14299
mp 145 14138 14300
intro 14301
= 3180 17
spec 13367 8 1490
+ 378 18
= 14305 1
= 14305 13
= 1 5638
subst 14308 3199 112 1490 5772
refl 112
law 14310
subst 10035 112 3199 14309 14311
+ 1 13809
+ 5638 5
= 1 14314
= 14314 1
+ 5944 5
= 14317 1
+ 5 7012
spec 32 127 8511
+ 17 633
= 14321 25
spec 3126 1 3127
refl 3181
law 14324
subst 14322 128 7012 14323 14325
+ 5944 1
+ 17 1330
= 14327 14328
spec 8153 127 8154
spec 14329 1 14330
subst 14318 3181 14319 14326 14331
subst 14318 14319 14313 14320 14332
= 14314 13
spec 3126 5 3127
refl 3200
law 14336
subst 14334 3199 13809 14335 14337
subst 14316 13818 14313 14333 14338
subst 14315 3200 14313 14339 14337
+ 127 13
+ 378 8205
= 14342 1
+ 5 5638
= 14344 8
refl 14206
law 14346
subst 14345 3199 13809 14335 14347
spec 3138 1 3139
spec 8652 5 14349
subst 14343 14206 14313 14348 14350
= 14305 1330
refl 3180
law 14353
subst 14352 8 13 8453 14354
subst 14306 14341 14313 14351 14355
subst 14306 14313 3200 14340 14356
subst 14307 3199 112 14312 14357
subst 14306 113 17 13876 14358
mp 14303 14304 14359
intro 14360
mp 13369 1490 14361
intro 14362
gen 14363
mp 116 1490 14364
intro 14365
dne 14366
mp 1504 1490 14367
intro 14368
gen 14369
mp 116 1490 14370
intro 14371
dne 14372
intro 14373
intro 14374
gen 14375
gen 14376
gen 14377
mp 126 14302 14378
intro 14379
= 10811 1
spec 106 0 1490
= 2880 1
subst 14383 5 1 1490 10815
mp 14381 14382 14384
intro 14385
intro 14386
gen 14387
gen 14388
mp 111 14380 14389
intro 14390
= 10836 193
spec 100 51 1490
= 1 6
subst 14394 193 222 10855 13606
subst 10840 222 193 14395 10838
mp 14392 14393 14396
intro 14397
gen 14398
mp 103 14391 14399
intro 14400
spec 95 1 1490
spec 3 1 1490
mp 3 14402 14403
intro 14404
gen 14405
mp 98 14401 14406
intro 14407
= 10841 1
spec 90 0 1490
mp 14409 14410 10845
intro 14411
gen 14412
mp 93 14408 14413
intro 14414
* 69 193
* 5 193
* 17 14417
= 14416 14418
imp 84 14419
all 14420
* 59 0
* 1 0
* 5 14423
= 14422 14424
ind 84
* 69 0
= 14427 1
* 5 0
= 13297 70
= 1 14429
mul0 1
law 14432
refl 14423
law 14434
subst 14431 14423 0 14433 14435
refl 14429
law 14437
subst 14430 0 14423 14436 14438
= 1 13297
mul0 5
law 14441
subst 14440 14429 0 14442 14438
subst 2042 14429 14424 14439 14443
mul0 59
law 14445
subst 14428 0 14424 14444 14446
mp 14425 14426 14447
* 507 6
= 14449 1
+ 82 69
* 507 5
+ 14452 507
= 14453 1
+ 83 69
+ 11513 507
= 14456 1
+ 59 5
* 17 14458
+ 69 17
* 112 14460
= 14461 424
* 17 6
= 1 14463
mulS 5 1
law 14465
refl 14417
law 14467
subst 14464 14417 14458 14466 14468
refl 14459
law 14470
subst 14462 14458 14417 14469 14471
= 1 14461
+ 69 1
* 112 14474
+ 11513 424
= 14475 14476
spec 9084 59 9085
spec 14477 5 14478
subst 14473 14459 14455 14479 14471
subst 14457 14459 14418 14472 14480
= 14453 10597
refl 14451
law 14483
subst 14482 82 83 1490 14484
subst 14454 14455 14418 14481 14485
mulS 69 1
law 14487
subst 14450 14451 14418 14486 14488
intro 14489
gen 14490
mp 14421 14448 14491
gen 14492
gen 14493
mp 87 14415 14494
intro 14495
+ 112 17
* 14497 5
= 14498 1
* 1 18
* 5 14497
= 14501 1
+ 4434 64
+ 8866 8890
= 14504 1
+ 70 64
+ 148 8890
= 14507 13249
spec 66 1 1490
spec 65 5 14509
refl 14506
law 14511
subst 14508 64 59 14510 14512
+ 1 8890
= 14504 14514
spec 65 17 14509
refl 14503
law 14517
subst 14515 4434 70 14516 14518
subst 14505 14506 77 14513 14519
* 5 113
+ 8866 59
= 14521 14522
spec 73 17 8300
spec 14523 5 14524
subst 14502 14503 77 14520 14525
* 14497 1
* 1 14497
= 14527 14528
spec 66 18 1490
spec 14529 1 14530
subst 14499 14500 77 14526 14531
gen 14532
gen 14533
gen 14534
mp 81 14496 14535
intro 14536
* 17 13630
* 17 193
+ 69 14539
= 14538 14540
imp 72 14541
all 14542
* 5 10841
+ 59 14429
= 14544 14545
ind 72
* 17 10811
= 14548 1
= 69 1
+ 59 0
+ 69 0
= 14552 14474
refl 14551
law 14554
subst 14553 0 14429 14443 14555
= 1 14552
add0 59
law 14558
subst 14557 14551 59 14559 14555
subst 14550 14551 14545 14556 14560
= 14548 70
refl 14544
law 14563
subst 14562 10841 1 10845 14564
subst 14549 59 14545 14561 14565
mp 14546 14547 14566
* 112 13644
= 14568 1
* 17 9
s 18
* 112 14571
= 14572 1
+ 68 17
* 112 18
+ 14575 112
= 14576 1
+ 71 17
+ 507 148
+ 14579 112
= 14580 1
+ 70 17
+ 69 14582
+ 148 112
+ 507 14584
+ 507 1
= 14585 14586
* 112 6
= 1 14588
mulS 17 1
law 14590
refl 14539
law 14592
subst 14589 14539 14582 14591 14593
refl 14583
law 14595
subst 14587 14582 14539 14594 14596
+ 14579 1
+ 507 13249
= 14598 14599
+ 2755 5
+ 14601 1
+ 2755 8
= 14602 14603
all 14604
spec 23 69 1490
spec 14605 70 14606
spec 14600 17 14607
subst 14581 14583 14540 14597 14608
= 14576 3146
refl 14574
law 14611
subst 14610 68 71 1490 14612
subst 14577 14578 14540 14609 14613
mulS 17 8
law 14615
subst 14573 14574 14540 14614 14616
= 14568 424
addS 5 1
law 14619
refl 14538
law 14621
subst 14618 13630 9 14620 14622
subst 14569 14570 14540 14617 14623
intro 14624
gen 14625
mp 14543 14567 14626
gen 14627
gen 14628
mp 75 14537 14629
intro 14630
= 14417 12373
imp 65 14632
all 14633
= 14423 48
ind 65
= 14429 1
* 0 5
= 1 14638
spec 49 1 1490
refl 48
law 14641
subst 14639 48 0 14640 14642
subst 14637 0 48 14643 14433
mp 14635 14636 14644
= 14463 1
= 14460 1
+ 64 5
* 6 17
= 1 14649
spec 62 1 1490
spec 61 5 14651
refl 12373
law 14653
subst 14650 12373 14648 14652 14654
= 14460 42
refl 14458
law 14657
subst 14656 59 64 1490 14658
subst 14647 14648 12373 14655 14659
subst 14646 14458 12373 14660 14466
intro 14661
gen 14662
mp 14634 14645 14663
gen 14664
mp 67 14631 14665
intro 14666
* 6 193
+ 14417 193
= 14668 14669
imp 61 14670
all 14671
+ 14423 0
= 12497 14673
ind 61
= 12501 1
+ 14429 0
= 1 14677
add0 14423
law 14679
refl 14673
law 14681
subst 14678 14673 14423 14680 14682
subst 2042 14423 14673 14683 14436
subst 14676 0 14673 14684 12505
mp 14674 14675 14685
* 168 6
= 14687 1
+ 11064 168
= 14689 1
+ 60 6
+ 69 5
+ 14692 168
= 14693 1
+ 60 5
s 14695
+ 14692 17
s 14697
= 14698 1
+ 14458 1
s 14700
+ 14460 5
s 14702
= 14703 1
+ 14458 193
+ 14460 6
= 14706 13632
refl 14705
law 14708
subst 14707 14458 14417 14469 14709
= 1 14706
addS 14458 1
law 14712
subst 14711 14705 14701 14713 14709
subst 14704 14705 14669 14710 14714
= 14698 193
+ 14692 1
+ 14474 5
= 14717 14718
+ 603 1
+ 14586 5
= 14720 14721
all 14722
spec 29 59 1490
spec 14723 1 14724
spec 14719 5 14725
refl 14696
law 14727
subst 14716 14695 14700 14726 14728
subst 14699 14701 14669 14715 14729
addS 60 5
law 14731
subst 14694 14696 14669 14730 14732
= 14689 13636
subst 14734 58 60 1490 12625
subst 14690 14691 14669 14733 14735
mulS 6 1
law 14737
subst 14688 12623 14669 14736 14738
intro 14739
gen 14740
mp 14672 14686 14741
gen 14742
mp 63 14667 14743
intro 14744
* 51 193
= 14746 193
imp 56 14747
all 14748
* 51 0
= 14750 0
ind 56
mul0 51
law 14753
mp 14751 14752 14754
* 51 6
= 14756 1
+ 55 51
+ 234 51
= 14759 1
+ 55 0
s 14761
+ 234 0
s 14763
= 14764 1
s 55
= 235 193
refl 14766
law 14768
subst 14767 55 1 1490 14769
= 14764 193
add0 55
law 14772
refl 14762
law 14774
subst 14771 14761 55 14773 14775
subst 14765 14766 193 14770 14776
addS 55 0
law 14778
subst 14760 14762 193 14777 14779
mulS 51 1
law 14781
subst 14757 14758 193 14780 14782
intro 14783
gen 14784
mp 14749 14755 14785
mp 57 14745 14786
intro 14787
= 8247 1
+ 14423 1
+ 14429 5
= 14791 1
= 14791 13
refl 14790
law 14794
subst 14793 14423 0 14433 14795
subst 14792 2 1 14403 14796
mulS 1 0
law 14798
subst 14789 14790 1 14797 14799
gen 14800
mp 54 14788 14801
intro 14802
* 0 193
= 14804 0
imp 49 14805
all 14806
* 0 0
= 14808 0
ind 49
mul0 0
law 14811
mp 14809 14810 14812
* 0 6
= 14814 1
+ 48 0
+ 14638 0
= 14817 1
add0 48
law 14819
subst 14818 48 0 1490 14820
mulS 0 1
law 14822
subst 14815 14816 0 14821 14823
intro 14824
gen 14825
mp 14807 14813 14826
mp 50 14803 14827
intro 14828
= 113 25
imp 14830 3701
= 128 8
= 127 5
imp 14832 14833
all 14834
spec 40 17 1490
spec 14835 5 14836
spec 14831 1 14837
= 135 1
= 13692 1
spec 14 5 10837
subst 14840 13 8 14841 1490
subst 14839 42 8 14842 13728
mp 36 14838 14843
intro 14844
gen 14845
gen 14846
gen 14847
mp 47 14829 14848
intro 14849
+ 17 193
= 14851 13630
imp 14852 37
imp 38 14853
all 14854
= 10811 10841
imp 14856 104
ind 38
subst 14383 10841 1 10845 1490
subst 3505 10811 1 14859 13649
intro 14860
mp 14857 14858 14861
= 13687 9
inj 25 8
law 14864
+ 112 6
= 14866 1
subst 14867 13630 9 14620 1490
= 1 14866
addS 17 1
law 14870
refl 14851
law 14872
subst 14869 14851 13687 14871 14873
subst 13690 14851 9 14868 14874
mp 14863 14865 14875
mp 36 1490 14876
intro 14877
intro 14878
gen 14879
mp 14855 14862 14880
gen 14881
gen 14882
mp 41 14850 14883
intro 14884
+ 112 18
= 14886 1
+ 14497 5
= 14888 1
+ 8205 1
+ 17 112
+ 14891 1
= 14892 8935
spec 8153 17 8154
spec 14893 1 14894
= 14888 13
spec 3147 5 3148
refl 19
law 14898
subst 14896 18 8205 14897 14899
subst 14889 14890 31 14895 14900
= 1 14888
+ 14497 1
= 14903 8934
spec 3202 5 3203
spec 14904 1 14905
subst 14902 19 20 14906 14899
subst 14887 19 31 14901 14907
gen 14908
gen 14909
gen 14910
mp 35 14885 14911
intro 14912
+ 17 13
+ 135 17
= 1 14915
spec 3202 1 3203
spec 8152 5 14917
refl 26
law 14919
subst 14916 26 14914 14918 14920
= 14886 113
refl 20
law 14923
subst 14922 8 13 8453 14924
subst 14887 14914 26 14921 14925
subst 14889 20 26 14926 14906
gen 14927
gen 14928
gen 14929
mp 30 14913 14930
intro 14931
+ 18 193
+ 17 13630
= 14933 14934
imp 21 14935
all 14936
+ 8 0
+ 5 10841
= 14938 14939
ind 21
+ 18 0
= 14942 1
= 18 25
= 1 10811
refl 10841
law 14946
subst 14945 10841 1 10845 14947
refl 8
law 14949
subst 14944 1 10841 14948 14950
add0 8
law 14952
subst 14943 8 14939 14951 14953
mp 14940 14941 14954
+ 14497 6
= 14956 1
s 19
s 14888
= 14959 1
s 20
s 14886
= 14962 1
+ 17 9
+ 112 14571
= 14965 113
= 1 13644
subst 14967 13630 9 14620 13660
refl 14964
law 14969
subst 14966 9 13630 14968 14970
= 1 14965
addS 17 8
law 14973
subst 14972 14964 14961 14974 14970
subst 14963 14964 14934 14971 14975
= 14959 193
refl 14958
law 14978
subst 14977 19 20 1490 14979
subst 14960 14961 14934 14976 14980
addS 18 1
law 14982
subst 14957 14958 14934 14981 14983
intro 14984
gen 14985
mp 14937 14955 14986
gen 14987
gen 14988
mp 24 14932 14989
intro 14990
= 13630 10783
imp 14 14992
all 14993
= 10841 2
ind 14
+ 0 5
= 1 14997
refl 2
law 14999
subst 14998 2 1 14403 15000
subst 14381 1 2 15001 10845
mp 14995 14996 15002
= 14571 1
s 13
= 1 10786
spec 11 1 1490
spec 10 5 15007
subst 15006 10783 15005 15008 10857
= 14571 193
refl 9
law 15011
subst 15010 8 13 1490 15012
subst 15004 15005 10783 15009 15013
subst 13645 9 10783 15014 14620
intro 15015
gen 15016
mp 14994 15003 15017
gen 15018
mp 16 14991 15019
intro 15020
+ 6 193
s 13630
= 15022 15023
imp 10 15024
all 15025
+ 193 0
= 15027 10842
ind 10
+ 6 0
= 15030 1
subst 13583 1 10841 14948 13606
add0 193
law 15033
subst 15031 193 10842 15032 15034
mp 15028 15029 15035
+ 168 6
= 15037 1
s 7
s 10789
= 15040 1
s 9
s 14571
= 15043 193
refl 15042
law 15045
subst 15044 9 13630 14968 15046
= 15040 193
refl 15039
law 15049
subst 15048 7 9 1490 15050
subst 15041 15042 15023 15047 15051
addS 6 1
law 15053
subst 15038 15039 15023 15052 15054
intro 15055
gen 15056
mp 15026 15036 15057
gen 15058
mp 12 15021 15059
intro 15060
+ 0 193
= 15062 193
imp 3 15063
all 15064
+ 0 0
= 15066 0
ind 3
add0 0
law 15069
mp 15067 15068 15070
+ 0 6
= 15072 1
s 2
s 14997
= 15075 193
refl 15074
law 15077
subst 15076 2 1 1490 15078
addS 0 1
law 15080
subst 15073 15074 193 15079 15081
intro 15082
gen 15083
mp 15065 15071 15084
mp 4 15061 15085"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 + n5) = n1)))))))))))) :=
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
