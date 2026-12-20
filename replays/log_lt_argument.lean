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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
+ 10 2
= 11 1
imp 12 6
all 13
imp 14 6
= 2 0
imp 15 16
v n1
= 18 0
imp 19 16
s 1
+ 21 2
= 22 10
imp 23 6
all 24
imp 25 6
* 1 18
s 27
= 22 28
imp 29 6
all 30
imp 31 6
* 2 28
+ 33 1
= 4 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 32 39
imp 40 6
s 4
+ 42 2
v n6
= 43 44
imp 45 6
all 46
imp 47 6
s 18
+ 49 2
* 42 10
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 2 52
+ 58 18
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n8
* 18 67
s 68
+ 69 2
s 42
* 71 10
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 57 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 48 87
all 88
all 89
s 10
+ 91 2
s 57
* 93 18
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 10
= 4 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 90 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
+ 18 2
= 121 10
imp 122 6
all 123
imp 124 6
* 18 57
= 92 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 132 6
imp 133 6
imp 120 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 9 139
imp 26 140
imp 141 6
imp 20 142
imp 143 6
imp 144 6
imp 17 145
imp 146 6
= 50 4
imp 148 6
all 149
imp 150 6
imp 147 151
imp 9 152
all 153
all 154
all 155"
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
= 217 112
imp 894 89
all 895
imp 896 89
= 113 51
imp 898 89
all 899
imp 900 89
imp 901 191
= 5 0
imp 903 191
* 5 747
s 905
+ 906 1
= 907 258
imp 908 89
all 909
imp 910 89
+ 263 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 251 919
imp 740 920
all 921
all 922
imp 923 834
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 5 127
= 722 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 337 940
imp 941 89
imp 942 89
imp 934 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 298 948
imp 897 949
imp 950 89
imp 904 951
imp 952 89
imp 953 89
imp 902 954
imp 955 89
imp 956 948
imp 298 957
imp 897 958
all 959
all 960
all 961
= 70 5
imp 963 89
all 964
imp 965 89
imp 192 108
imp 966 967
all 968
all 969
* 5 569
s 971
+ 972 1
= 973 258
imp 974 89
all 975
imp 976 89
+ 263 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 251 985
imp 236 986
all 987
all 988
= 722 219
imp 990 89
all 991
imp 992 89
+ 224 112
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
imp 232 1005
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
= 722 859
imp 1018 89
all 1019
imp 1020 89
+ 864 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 853 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 576
imp 1042 89
all 1043
imp 1044 89
imp 1045 920
all 1046
all 1047
* 620 5
s 1049
= 722 1050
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
imp 232 1067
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
= 619 1050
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
imp 232 1103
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
* 5 780
s 1118
+ 1119 1
= 1120 258
imp 1121 89
all 1122
imp 1123 89
+ 263 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 251 1132
imp 740 1133
all 1134
all 1135
imp 1136 834
imp 1137 89
imp 1138 89
imp 232 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 747 569
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 252 112
s 1156
+ 1157 1
+ 569 127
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
imp 232 1179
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
imp 845 1190
all 1191
all 1192
all 1193
= 169 747
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 846 5
s 1202
= 619 1203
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
imp 232 1220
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
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 966
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 845 302
all 1251
all 1252
imp 302 1253
all 1254
= 289 252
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
= 217 252
imp 1269 89
all 1270
imp 1271 89
+ 252 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
+ 263 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 251 1297
imp 1198 1298
all 1299
all 1300
= 722 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 232 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 252
imp 1326 89
all 1327
imp 1328 89
+ 620 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 417 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 421
imp 432 1352
imp 1351 1353
imp 417 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 956 191
imp 901 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 619 5
imp 1378 89
all 1379
imp 1380 89
= 722 17
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
imp 1147 1386
imp 1351 1387
imp 417 1388
all 1389
all 1390
all 1391
all 1392
all 1393
= 619 112
imp 1395 89
all 1396
imp 1397 89
s 146
+ 1399 1
= 1400 148
imp 1401 89
all 1402
imp 1403 89
imp 108 1404
imp 298 1405
imp 1398 1406
all 1407
all 1408
all 1409
all 1410
imp 1242 186
imp 1228 1412
imp 1398 1413
imp 1272 1414
all 1415
all 1416
all 1417
all 1418
all 1419
= 217 5
imp 1421 89
all 1422
imp 1423 89
imp 845 186
all 1425
all 1426
imp 1424 1427
all 1428
imp 901 89
hyp
imp 1075 89
all 1432
imp 1147 89
all 1434
imp 1435 89
spec 892 17 1431
spec 1436 5 1437
= 722 5
imp 1439 89
all 1440
imp 1441 89
= 128 51
imp 1443 89
all 1444
imp 1445 89
imp 1446 903
imp 1278 903
= 217 127
imp 1449 89
all 1450
imp 1451 89
= 619 253
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 421 1457
imp 1458 89
imp 1459 89
imp 1242 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 550 1465
imp 1452 1466
imp 1467 89
imp 1448 1468
imp 1469 89
imp 1470 89
imp 1447 1471
imp 1472 89
imp 1201 1314
imp 1474 89
imp 1475 89
imp 232 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
= 722 127
imp 1485 89
all 1486
imp 1487 89
imp 1381 1488
imp 1484 1489
imp 1351 1490
imp 417 1491
+ 569 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1280
= 127 0
imp 1499 1280
= 217 569
imp 1501 89
all 1502
imp 1503 89
= 169 780
imp 1505 89
all 1506
imp 1507 89
v n11
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1508 1525
all 1526
all 1527
s 576
* 1529 5
s 1530
= 722 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 112
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 89
imp 1528 1545
imp 1546 89
imp 1547 89
imp 232 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 8 569
imp 1557 89
all 1558
imp 1559 89
+ 846 1
= 1561 815
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1556 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1259 1574
imp 1504 1575
imp 1576 89
imp 1500 1577
imp 1578 89
imp 1579 89
imp 1498 1580
imp 1581 89
imp 740 1298
all 1583
all 1584
imp 1585 834
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 1330 5
imp 1597 89
all 1598
imp 1599 89
= 619 17
imp 1601 89
all 1602
imp 1603 89
imp 1600 1604
imp 1596 1605
imp 1582 1606
imp 1259 1607
all 1608
= 289 569
imp 1610 89
all 1611
imp 1612 89
+ 576 1
= 1614 51
imp 1615 89
all 1616
imp 1617 89
imp 1618 1278
= 252 0
imp 1620 1278
= 217 576
imp 1622 89
all 1623
imp 1624 89
v n12
* 5 1626
s 1627
+ 1628 1
= 1629 258
imp 1630 89
all 1631
imp 1632 89
+ 263 1627
= 127 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 251 1641
imp 1198 1642
all 1643
all 1644
imp 1645 1314
imp 1646 89
imp 1647 89
imp 232 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 8 576
imp 1657 89
all 1658
imp 1659 89
+ 1529 1
= 1661 905
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1656 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1613 1674
imp 1625 1675
imp 1676 89
imp 1621 1677
imp 1678 89
imp 1679 89
imp 1619 1680
imp 1681 89
imp 740 1525
all 1683
all 1684
imp 1685 834
imp 1686 89
imp 1687 89
imp 232 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
= 1561 5
imp 1697 89
all 1698
imp 1699 89
imp 1700 1385
imp 1696 1701
imp 1682 1702
imp 1613 1703
all 1704
all 1705
+ 747 1
= 1707 51
imp 1708 89
all 1709
imp 1710 89
imp 1711 1278
= 217 747
imp 1713 89
all 1714
imp 1715 89
v n13
* 5 1717
s 1718
+ 1719 1
= 1720 258
imp 1721 89
all 1722
imp 1723 89
+ 263 1718
= 127 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 251 1732
imp 1198 1733
all 1734
all 1735
imp 1736 1314
imp 1737 89
imp 1738 89
imp 232 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
= 1330 1118
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1329 1752
imp 1753 89
imp 1754 89
imp 1747 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 417 1760
imp 1716 1761
imp 1762 89
imp 1281 1763
imp 1764 89
imp 1765 89
imp 1712 1766
imp 1767 89
imp 740 1642
all 1769
all 1770
imp 1771 834
imp 1772 89
imp 1773 89
imp 232 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 1386
imp 1768 1783
imp 417 1784
all 1785
all 1786
all 1787
spec 1393 112 1431
spec 1788 17 1789
spec 1706 5 1790
spec 1609 17 1791
spec 1492 1 1792
mp 550 1793 1431
mp 1473 1794 1431
mp 1075 1795 1431
imp 1484 1381
imp 1596 186
all 1798
spec 1428 112 1431
imp 1446 89
= 1273 5
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
= 7 252
imp 1807 89
all 1808
imp 1809 89
imp 1806 1810
spec 616 112 1431
spec 1811 51 1812
mp 1801 1813 1431
mp 1452 1800 1814
spec 1799 17 1815
spec 1797 1 1816
mp 1075 1817 1431
mp 1442 1796 1818
mp 797 1431 1819
intro 1820
gen 1821
mp 1433 1438 1822
intro 1823
dne 1824
mp 436 1431 1825
intro 1826
= 1 5
imp 1446 191
imp 1278 191
imp 1147 1460
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 550 1835
imp 1452 1836
imp 1837 89
imp 1830 1838
imp 1839 89
imp 1840 89
imp 1829 1841
imp 1842 89
imp 1843 191
imp 1446 1844
imp 1277 191
= 722 971
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 337 1851
imp 1852 89
imp 1853 89
imp 1596 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 298 1859
imp 1272 1860
imp 1861 89
imp 904 1862
imp 1863 89
imp 1864 89
imp 1846 1865
imp 1866 89
imp 1867 191
imp 1277 1868
all 1869
spec 1371 17 1431
spec 1870 5 1871
spec 1845 1 1872
mp 901 1873 1431
mp 956 1874 1431
refl 1
law 1876
subst 1828 1 0 1875 1877
subst 480 0 1 1878 1431
mp 436 1431 1879
intro 1880
mp 1430 1827 1881
intro 1882
dne 1883
intro 1884
intro 1885
gen 1886
gen 1887
gen 1888
intro 1889
+ 256 1
= 1891 5
imp 1892 89
all 1893
imp 1894 89
imp 1041 1895
all 1896
imp 1426 1897
all 1898
imp 1013 302
all 1900
ind 1426
imp 236 830
all 1903
all 1904
imp 1905 1002
imp 1906 89
imp 1907 89
imp 232 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 1014
spec 1016 5 1431
spec 1917 1 1918
mp 1013 1919 1431
subst 1828 1 51 1920 1877
spec 92 51 1431
subst 302 51 1 1921 1922
intro 1923
gen 1924
mp 1901 1902 1925
s 356
+ 1927 1
= 1928 17
imp 1929 89
all 1930
imp 1931 89
= 1928 6
imp 1933 89
all 1934
imp 1935 89
+ 857 1
= 1937 168
imp 1938 89
all 1939
imp 1940 89
= 1937 5
imp 1942 89
all 1943
imp 1944 89
imp 186 1945
imp 1941 1946
s 620
+ 1948 1
= 1949 17
imp 1950 89
all 1951
imp 1952 89
= 1949 5
imp 1954 89
all 1955
imp 1956 89
imp 108 1957
imp 1953 1958
all 1959
spec 125 256 1431
spec 1960 193 1961
spec 1947 5 1962
= 1937 6
imp 1964 89
all 1965
imp 1966 89
imp 1381 1967
spec 175 168 1431
spec 1968 1 1969
spec 1797 1 1431
mp 1075 1971 1431
mp 1442 1970 1972
mp 1936 1963 1973
= 169 1529
imp 1975 89
all 1976
imp 1977 89
imp 1978 920
all 1979
all 1980
* 1948 5
s 1982
= 619 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 232 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
= 722 356
imp 2009 89
all 2010
imp 2011 89
= 619 618
imp 2013 89
all 2014
imp 2015 89
s 747
= 169 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 1133
all 2022
all 2023
s 846
* 2025 5
s 2026
= 722 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 112
= 17 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2040 89
imp 2024 2041
imp 2042 89
imp 2043 89
imp 232 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 186
imp 1228 2053
imp 2016 2054
imp 1272 2055
= 1330 620
imp 2057 89
all 2058
imp 2059 89
imp 1508 1298
all 2061
all 2062
= 619 1531
imp 2064 89
all 2065
imp 2066 89
+ 1536 127
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 2063 2076
imp 2077 89
imp 2078 89
imp 232 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
s 780
= 169 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 1298
all 2093
all 2094
s 1529
* 2096 5
s 2097
= 722 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 112
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2095 2112
imp 2113 89
imp 2114 89
imp 232 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 186
imp 2087 2124
imp 2060 2125
imp 1504 2126
all 2127
= 1561 112
imp 2129 89
all 2130
imp 2131 89
= 169 1282
imp 2133 89
all 2134
imp 2135 89
imp 2136 1525
all 2137
all 2138
* 2017 5
s 2140
= 619 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 2154 89
imp 2139 2155
imp 2156 89
imp 2157 89
imp 232 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1045 1525
all 2167
all 2168
imp 2169 1064
imp 2170 89
imp 2171 89
imp 232 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 186
imp 2166 2181
imp 2132 2182
imp 1625 2183
all 2184
all 2185
imp 1645 1217
imp 2187 89
imp 2188 89
imp 232 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 1045 1642
all 2198
all 2199
imp 2200 1064
imp 2201 89
imp 2202 89
imp 232 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 186
imp 2197 2212
imp 1398 2213
imp 1716 2214
all 2215
all 2216
all 2217
spec 1419 112 1431
spec 2218 17 2219
spec 2186 168 2220
spec 2128 1 2221
spec 2056 5 2222
mp 1452 2223 1431
spec 92 168 1431
mp 2012 2224 2225
mp 1075 2226 1431
mp 2008 2227 1431
mp 436 1974 2228
mp 1932 1431 2229
intro 2230
gen 2231
mp 1433 1438 2232
intro 2233
dne 2234
intro 2235
gen 2236
intro 2237
gen 2238
mp 1899 1926 2239
intro 2240
gen 2241
mp 1429 1890 2242
intro 2243
* 17 252
+ 2245 1
= 2246 5
imp 2247 89
all 2248
imp 2249 89
= 169 2245
imp 2251 89
all 2252
imp 2253 89
* 112 569
= 722 2255
imp 2256 89
all 2257
imp 2258 89
+ 2255 1
= 2260 5
imp 2261 89
all 2262
imp 2263 89
imp 2264 1442
imp 2259 2265
imp 108 1381
imp 1604 2267
all 2268
spec 125 6 1431
spec 2269 935 2270
spec 2266 1 2271
* 51 17
s 2273
+ 2274 1
= 2275 2245
imp 2276 89
all 2277
imp 2278 89
= 169 2274
imp 2280 89
all 2281
imp 2282 89
* 51 112
s 2284
= 722 2285
imp 2286 89
all 2287
imp 2288 89
+ 2285 1
= 2290 5
imp 2291 89
all 2292
imp 2293 89
imp 2294 1442
imp 2289 2295
spec 2269 219 2270
spec 2296 935 2297
= 6 219
= 168 1
imp 2300 1442
spec 110 6 1431
spec 2301 219 2302
+ 51 5
= 1 2274
= 2274 1
+ 5 51
= 25 42
spec 15 5 1431
spec 2308 51 2309
+ 17 51
= 1 2311
= 2311 1
+ 5 0
s 2314
+ 17 0
s 2316
= 2317 193
add0 5
law 2319
refl 2315
law 2321
subst 2318 2314 5 2320 2322
addS 5 0
law 2324
subst 2313 2315 6 2323 2325
refl 2307
law 2327
subst 2312 2307 6 2326 2328
= 2274 193
spec 56 5 1431
refl 219
law 2332
subst 2330 218 5 2331 2333
subst 2306 6 2307 2329 2334
subst 2306 2307 2304 2310 2335
subst 2305 219 2304 2336 2333
subst 2300 2307 2304 2310 2329
subst 2300 2304 219 2337 2338
mp 2299 2303 2339
mp 2283 2298 2340
* 252 17
+ 2342 1
= 2343 2245
imp 2344 89
all 2345
imp 2346 89
= 2275 2342
imp 2348 89
all 2349
imp 2350 89
* 569 112
= 2290 2352
imp 2353 89
all 2354
imp 2355 89
+ 2352 1
= 2357 5
imp 2358 89
all 2359
imp 2360 89
imp 2361 2294
imp 2356 2362
* 51 127
s 2364
+ 2365 1
= 2366 17
imp 2367 89
all 2368
imp 2369 89
= 2366 5
imp 2371 89
all 2372
imp 2373 89
imp 108 2374
imp 2370 2375
all 2376
* 127 5
spec 125 219 1431
spec 2377 2378 2379
spec 2363 935 2380
= 25 17
imp 2382 89
all 2383
imp 2384 89
* 569 5
= 2290 2386
imp 2387 89
all 2388
imp 2389 89
imp 121 2390
imp 550 2391
imp 1504 2392
* 576 5
= 2275 2394
imp 2395 89
all 2396
imp 2397 89
imp 108 2398
imp 298 2399
imp 1625 2400
all 2401
= 2275 148
imp 2403 89
all 2404
imp 2405 89
imp 108 2406
imp 298 2407
imp 897 2408
all 2409
all 2410
spec 1410 51 1431
spec 2411 127 2412
spec 2402 5 2413
spec 2393 5 2414
mp 1272 2415 1431
imp 2063 1545
imp 2417 89
imp 2418 89
imp 232 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 302
imp 1696 302
all 2429
spec 1254 127 1431
= 289 216
imp 2432 89
all 2433
imp 2434 89
imp 1424 302
imp 2435 2436
imp 108 302
imp 298 2438
all 2439
spec 125 51 1431
spec 2440 216 2441
spec 2437 127 2442
spec 102 51 1431
mp 2435 2443 2444
mp 1272 2445 1431
mp 1259 2431 2446
spec 2430 112 2447
spec 2428 5 2448
mp 1228 2449 1431
mp 298 2416 2450
spec 92 5 1431
mp 2385 2451 2452
mp 2351 2381 2453
= 2378 935
= 2342 1
imp 2456 2361
spec 110 2378 1431
spec 2457 935 2458
* 252 1
* 1 252
= 2460 2461
spec 66 127 1431
spec 2462 5 2463
mp 2455 2459 2464
mp 2347 2454 2465
mp 2279 2341 2466
mp 2254 2272 2467
* 127 576
s 2469
+ 2470 1
= 2471 2027
imp 2472 89
all 2473
imp 2474 89
+ 2032 2469
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 89
imp 2024 2484
imp 2485 89
imp 2486 89
imp 232 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
= 1330 127
imp 2496 89
all 2497
imp 2498 89
* 252 747
s 2500
+ 2501 1
= 2502 2098
imp 2503 89
all 2504
imp 2505 89
+ 2103 2500
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 89
imp 2095 2515
imp 2516 89
imp 2517 89
imp 232 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 1325 2264
imp 2526 2527
imp 2499 2528
imp 1613 2529
= 289 576
imp 2531 89
all 2532
imp 2533 89
= 1561 252
imp 2535 89
all 2536
imp 2537 89
s 1282
= 169 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 1525
all 2544
all 2545
s 2017
* 2547 5
s 2548
= 619 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 2546 2563
imp 2564 89
imp 2565 89
imp 232 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 1556 108
imp 2574 2575
imp 2538 2576
imp 2534 2577
all 2578
= 289 747
imp 2580 89
all 2581
imp 2582 89
= 1661 112
imp 2584 89
all 2585
imp 2586 89
s 1509
= 169 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 1642
all 2593
all 2594
s 2088
* 2596 5
s 2597
= 619 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 127
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2595 2612
imp 2613 89
imp 2614 89
imp 232 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2211 108
imp 2623 2624
imp 2587 2625
imp 2583 2626
all 2627
all 2628
= 289 780
imp 2630 89
all 2631
imp 2632 89
imp 1736 1217
imp 2634 89
imp 2635 89
imp 232 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 1045 1733
all 2645
all 2646
imp 2647 1064
imp 2648 89
imp 2649 89
imp 232 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 108
imp 2644 2659
imp 132 2660
imp 2633 2661
all 2662
all 2663
all 2664
spec 1267 127 1431
spec 2665 356 2666
spec 2629 17 2667
spec 2579 935 2668
spec 2530 1 2669
mp 1259 2670 2446
mp 1398 2671 1431
* 112 747
s 2673
+ 2674 1
= 2675 2098
imp 2676 89
all 2677
imp 2678 89
+ 2103 2673
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 2687 89
imp 2095 2688
imp 2689 89
imp 2690 89
imp 232 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2427 2699
imp 850 1525
all 2701
all 2702
* 112 780
s 2704
+ 2705 1
= 2706 859
imp 2707 89
all 2708
imp 2709 89
+ 864 2704
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 2718 89
imp 2703 2719
imp 2720 89
imp 2721 89
imp 232 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 1696 2730
all 2731
spec 887 127 1431
spec 2732 112 2733
spec 2700 5 2734
mp 1228 2735 1431
mp 2495 2672 2736
mp 1242 2737 1431
mp 2250 2468 2738
intro 2739
intro 2740
intro 2741
intro 2742
gen 2743
gen 2744
gen 2745
gen 2746
gen 2747
mp 1420 2244 2748
intro 2749
* 618 17
+ 2751 1
= 2752 148
imp 2753 89
all 2754
imp 2755 89
= 1400 2751
imp 2757 89
all 2758
imp 2759 89
* 620 112
= 1158 2761
imp 2762 89
all 2763
imp 2764 89
+ 2761 1
= 2766 5
imp 2767 89
all 2768
imp 2769 89
= 1158 5
imp 2771 89
all 2772
imp 2773 89
imp 2770 2774
imp 2765 2775
* 569 127
s 2777
+ 2778 1
= 2779 17
imp 2780 89
all 2781
imp 2782 89
= 2779 5
imp 2784 89
all 2785
imp 2786 89
imp 108 2787
imp 2783 2788
all 2789
* 356 5
s 148
spec 125 2792 1431
spec 2790 2791 2793
spec 2776 70 2794
+ 146 51
+ 2796 1
= 2797 2751
imp 2798 89
all 2799
imp 2800 89
= 1400 2796
imp 2802 89
all 2803
imp 2804 89
+ 1156 51
= 1158 2806
imp 2807 89
all 2808
imp 2809 89
+ 2806 1
= 2811 5
imp 2812 89
all 2813
imp 2814 89
imp 2815 2774
imp 2810 2816
+ 148 51
spec 2790 2818 2793
spec 2817 2791 2819
= 2792 2818
= 1399 1
imp 2822 2774
spec 110 2792 1431
spec 2823 2818 2824
* 5 112
+ 51 2826
= 1 2796
= 2796 1
+ 2826 51
* 17 127
+ 2831 1
+ 1 2831
= 2832 2833
spec 15 2826 1431
spec 2834 51 2835
+ 1 51
= 2796 2837
* 127 1
* 1 127
= 2839 2840
spec 66 112 1431
spec 2841 5 2842
refl 2818
law 2844
subst 2838 148 2826 2843 2845
subst 2829 2830 2827 2836 2846
subst 2828 2818 2827 2847 2845
s 2826
+ 2831 51
= 1 2850
= 2850 1
+ 2826 0
s 2853
+ 2831 0
s 2855
= 2856 193
add0 2826
law 2858
refl 2854
law 2860
subst 2857 2853 2826 2859 2861
addS 2826 0
law 2863
subst 2852 2854 2849 2862 2864
refl 2830
law 2866
subst 2851 2830 2849 2865 2867
= 1399 193
refl 2792
law 2870
subst 2869 148 2826 2843 2871
subst 2822 2849 2830 2868 2872
subst 2822 2830 2827 2836 2873
subst 2822 2827 2818 2848 2874
mp 2821 2825 2875
mp 2805 2820 2876
+ 146 17
+ 2878 1
= 2879 2751
imp 2880 89
all 2881
imp 2882 89
= 2797 2878
imp 2884 89
all 2885
imp 2886 89
+ 1156 112
= 2811 2888
imp 2889 89
all 2890
imp 2891 89
+ 2888 1
= 2893 5
imp 2894 89
all 2895
imp 2896 89
imp 2897 2815
imp 2892 2898
+ 2777 51
+ 2900 1
= 2901 17
imp 2902 89
all 2903
imp 2904 89
= 2901 5
imp 2906 89
all 2907
imp 2908 89
imp 108 2909
imp 2905 2910
all 2911
+ 148 5
spec 125 2818 1431
spec 2912 2913 2914
spec 2899 2791 2915
= 147 146
imp 2917 89
all 2918
imp 2919 89
+ 1156 1
= 2921 1156
imp 2922 89
all 2923
imp 2924 89
+ 1156 5
= 2811 2926
imp 2927 89
all 2928
imp 2929 89
imp 302 2930
imp 2925 2931
+ 2777 1
= 2933 2777
imp 2934 89
all 2935
imp 2936 89
+ 2777 17
+ 2938 1
+ 2777 5
= 2939 2940
imp 2941 89
all 2942
imp 2943 89
imp 108 2944
imp 2937 2945
all 2946
* 576 252
+ 2948 1
= 2949 112
imp 2950 89
all 2951
imp 2952 89
+ 2948 17
+ 2954 1
= 2955 135
imp 2956 89
all 2957
imp 2958 89
imp 108 2959
imp 2953 2960
all 2961
all 2962
spec 144 148 1431
spec 2963 148 2964
spec 2947 51 2965
spec 2932 5 2966
spec 92 148 1431
mp 2920 2967 2968
mp 298 2969 1431
mp 2887 2916 2970
= 2913 2791
= 2878 1
imp 2973 2897
spec 110 2913 1431
spec 2974 2791 2975
+ 5 2826
= 1 2751
= 2751 1
+ 51 112
* 2980 5
+ 51 127
* 2982 17
= 2983 1
+ 218 148
+ 2273 146
= 2986 1
+ 5 148
+ 17 146
= 2989 25
refl 2988
law 2991
subst 2990 148 2826 2843 2992
+ 1 146
= 2986 2994
refl 2985
law 2996
subst 2995 218 5 2331 2997
subst 2987 2988 2977 2993 2998
* 2982 1
+ 55 2839
= 3000 3001
* 2304 1
+ 55 59
= 3003 3004
all 3005
spec 80 51 1431
spec 3006 112 3007
spec 3002 5 3008
subst 2984 2985 2977 2999 3009
* 1 17
= 2751 3011
= 618 1
+ 112 51
+ 1 127
= 128 3015
spec 15 112 1431
spec 3016 51 3017
+ 127 51
= 1 3019
= 3019 1
+ 112 0
s 3022
+ 127 0
s 3024
= 3025 193
add0 112
law 3027
refl 3023
law 3029
subst 3026 3022 112 3028 3030
addS 112 0
law 3032
subst 3021 3023 356 3031 3033
refl 3014
law 3035
subst 3020 3014 356 3034 3036
subst 3013 3014 2980 3018 3037
refl 2791
law 3039
subst 3012 356 2980 3038 3040
subst 2979 2981 2977 3010 3041
subst 2978 2791 2977 3042 3040
+ 2826 5
spec 2834 5 2835
= 2878 42
refl 2913
law 3047
subst 3046 148 2826 2843 3048
subst 2973 3044 2977 3045 3049
subst 2973 2977 2791 3043 3050
mp 2972 2976 3051
mp 2883 2971 3052
mp 2801 2877 3053
mp 2760 2795 3054
= 2766 2378
imp 3056 89
all 3057
imp 3058 89
imp 121 3059
imp 2499 3060
* 846 17
+ 3062 1
* 252 5
= 3063 3064
imp 3065 89
all 3066
imp 3067 89
imp 108 3068
imp 2538 3069
all 3070
* 1529 17
+ 3072 1
= 3073 148
imp 3074 89
all 3075
imp 3076 89
imp 108 3077
imp 2587 3078
all 3079
all 3080
spec 157 356 1431
spec 3081 17 3082
spec 3071 5 3083
spec 3061 1 3084
mp 1398 3085 1431
mp 108 3086 1431
mp 2756 3055 3087
intro 3088
intro 3089
intro 3090
gen 3091
gen 3092
gen 3093
gen 3094
mp 1411 2750 3095
intro 3096
imp 432 89
imp 345 480
spec 616 5 1431
spec 3099 17 3100
= 619 127
imp 3102 89
all 3103
imp 3104 89
spec 181 112 1431
= 1330 17
imp 3107 89
all 3108
imp 3109 89
imp 108 1600
imp 3110 3111
= 1561 17
imp 3113 89
all 3114
imp 3115 89
imp 108 1700
imp 3116 3117
all 3118
spec 125 356 1431
spec 3119 1 3120
spec 3112 112 3121
mp 1381 3122 1431
= 113 127
imp 3124 89
all 3125
imp 3126 89
imp 1045 1298
all 3128
all 3129
imp 3130 1064
imp 3131 89
imp 3132 89
imp 232 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 1329
imp 3127 3142
imp 1582 3143
imp 1259 3144
imp 1618 1499
imp 1620 1499
imp 2136 1642
all 3148
all 3149
= 722 2141
imp 3151 89
all 3152
imp 3153 89
+ 2146 112
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 3150 3163
imp 3164 89
imp 3165 89
imp 232 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 1669
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 1613 3179
imp 1625 3180
imp 3181 89
imp 3147 3182
imp 3183 89
imp 3184 89
imp 3146 3185
imp 3186 89
= 25 252
imp 3188 89
all 3189
imp 3190 89
imp 1696 1560
imp 3191 3192
imp 3187 3193
imp 1613 3194
all 3195
= 569 0
imp 3197 1278
= 8 747
imp 3199 89
all 3200
imp 3201 89
+ 2017 1
= 3203 1118
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3209 89
imp 3210 89
imp 1747 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 2534 3216
imp 1716 3217
imp 3218 89
imp 3198 3219
imp 3220 89
imp 3221 89
imp 1712 3222
imp 3223 89
imp 1782 1660
imp 432 3225
imp 3224 3226
imp 2534 3227
all 3228
all 3229
+ 780 1
= 3231 51
imp 3232 89
all 3233
imp 3234 89
imp 3235 1278
= 217 780
imp 3237 89
all 3238
imp 3239 89
v n14
* 5 3241
s 3242
+ 3243 1
= 3244 258
imp 3245 89
all 3246
imp 3247 89
+ 263 3242
= 127 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 251 3256
imp 1198 3257
all 3258
all 3259
imp 3260 1314
imp 3261 89
imp 3262 89
imp 232 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
= 1330 1283
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 1329 3276
imp 3277 89
imp 3278 89
imp 3271 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 417 3284
imp 3240 3285
imp 3286 89
imp 1281 3287
imp 3288 89
imp 3289 89
imp 3236 3290
imp 3291 89
imp 740 1733
all 3293
all 3294
imp 3295 834
imp 3296 89
imp 3297 89
imp 232 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 421
imp 432 3307
imp 3292 3308
imp 417 3309
all 3310
all 3311
all 3312
spec 1376 127 1431
spec 3313 112 3314
spec 3230 17 3315
spec 3196 5 3316
spec 3145 1 3317
mp 417 3318 1431
mp 1351 3319 1431
mp 432 3320 1431
mp 1147 3321 1431
mp 421 3123 3322
mp 3105 3106 3323
intro 3324
mp 3098 3101 3325
intro 3326
intro 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
gen 3333
gen 3334
mp 1394 3097 3335
intro 3336
imp 1277 89
imp 1504 3145
imp 1625 3195
all 3340
imp 1716 3228
all 3342
all 3343
imp 3240 3310
all 3345
all 3346
all 3347
spec 1360 127 1431
spec 3348 112 3349
spec 3344 17 3350
spec 3341 5 3351
spec 3339 1 3352
= 1493 5
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
= 7 569
imp 3359 89
all 3360
imp 3361 89
imp 3358 3362
spec 616 127 1431
spec 3363 51 3364
mp 3338 3365 1431
mp 1272 3353 3366
mp 417 3367 1431
mp 1351 3368 1431
mp 432 3369 1431
mp 1147 3370 1431
mp 421 1431 3371
intro 3372
imp 236 1133
all 3374
all 3375
imp 3376 1002
imp 3377 89
imp 3378 89
imp 232 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 236 1298
all 3388
all 3389
imp 3390 1002
imp 3391 89
imp 3392 89
imp 232 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 1014
spec 1016 127 1431
spec 3402 1 3403
imp 568 1298
all 3405
all 3406
s 2791
= 619 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 127
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 89
imp 3407 3422
imp 3423 89
imp 3424 89
imp 232 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
= 25 0
imp 3434 89
all 3435
imp 3436 89
spec 1366 5 1431
imp 1497 191
imp 1499 191
imp 1696 1569
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 1259 3445
imp 1504 3446
imp 3447 89
imp 3440 3448
imp 3449 89
imp 3450 89
imp 3439 3451
imp 3452 89
imp 3453 191
imp 1497 3454
imp 1618 191
= 722 905
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 337 3461
imp 3462 89
imp 3463 89
imp 1782 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 298 3469
imp 1625 3470
imp 3471 89
imp 904 3472
imp 3473 89
imp 3474 89
imp 3456 3475
imp 3476 89
imp 3477 191
imp 1618 3478
all 3479
spec 1371 127 1431
spec 3480 112 3481
spec 3455 17 3482
mp 1277 3483 1431
mp 1351 3484 1431
subst 121 17 0 3485 1431
mp 3437 3438 3486
subst 3433 5 0 3487 1431
mp 3387 3404 3488
subst 1828 1 51 3489 1877
subst 1329 51 1 3490 1431
mp 421 1431 3491
intro 3492
mp 3338 3373 3493
intro 3494
dne 3495
intro 3496
intro 3497
intro 3498
intro 3499
gen 3500
gen 3501
gen 3502
gen 3503
gen 3504
mp 1377 3337 3505
intro 3506
mp 902 1431 1431
intro 3508
intro 3509
mp 955 1431 3510
intro 3511
dne 3512
mp 901 3513 1431
intro 3514
intro 3515
gen 3516
gen 3517
gen 3518
mp 1372 3507 3519
intro 3520
spec 214 1 1431
spec 213 0 3522
mp 1365 3523 1431
spec 97 1 1431
mp 97 3524 3525
intro 3526
gen 3527
mp 1367 3521 3528
intro 3529
imp 3453 3445
imp 1259 3531
imp 1504 3532
imp 3477 3469
imp 298 3534
imp 1625 3535
all 3536
spec 961 127 1431
spec 3537 112 3538
spec 3533 17 3539
mp 1272 3540 1431
mp 417 3541 1431
mp 1351 3542 1431
= 128 17
imp 3544 89
all 3545
imp 3546 89
imp 108 692
imp 3547 3548
all 3549
spec 125 5 1431
spec 3550 1 3551
spec 123 127 3552
imp 3130 1100
imp 3554 89
imp 3555 89
imp 232 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
= 128 252
imp 3565 89
all 3566
imp 3567 89
imp 1198 1525
all 3569
all 3570
= 1330 1203
imp 3572 89
all 3573
imp 3574 89
+ 1208 252
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 3571 3584
imp 3585 89
imp 3586 89
imp 232 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 1556 121
imp 3595 3596
imp 3568 3597
imp 2534 3598
= 1273 569
imp 3600 89
all 3601
imp 3602 89
imp 1508 1642
all 3604
all 3605
imp 3606 2076
imp 3607 89
imp 3608 89
imp 232 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3174 108
imp 3617 3618
imp 3603 3619
imp 2583 3620
all 3621
= 1493 112
imp 3623 89
all 3624
imp 3625 89
imp 2136 1733
all 3627
all 3628
imp 3629 2155
imp 3630 89
imp 3631 89
imp 232 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 2659
imp 3626 3641
imp 2633 3642
all 3643
all 3644
= 289 1282
imp 3646 89
all 3647
imp 3648 89
imp 3260 1217
imp 3650 89
imp 3651 89
imp 232 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 1045 3257
all 3661
all 3662
imp 3663 1064
imp 3664 89
imp 3665 89
imp 232 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 108
imp 3660 3675
imp 132 3676
imp 3649 3677
all 3678
all 3679
all 3680
spec 1267 252 1431
spec 3681 17 3682
spec 3645 112 3683
spec 3622 5 3684
spec 3599 1 3685
spec 2437 252 2442
mp 2435 3687 2444
mp 1504 3688 1431
mp 1613 3686 3689
mp 3127 3690 1431
mp 3564 3691 1431
mp 1325 3692 1431
mp 108 3553 3693
mp 1329 3694 1431
intro 3695
mp 1334 1431 1431
intro 3697
intro 3698
mp 1336 1431 3699
intro 3700
dne 3701
mp 1334 3696 3702
intro 3703
mp 1329 1431 1431
intro 3705
intro 3706
mp 1336 1431 3707
intro 3708
dne 3709
mp 1329 3704 3710
intro 3711
mp 1337 1431 1431
intro 3713
intro 3714
mp 1339 1431 3715
intro 3716
dne 3717
mp 1337 3712 3718
intro 3719
mp 1325 1431 1431
intro 3721
intro 3722
mp 1339 1431 3723
intro 3724
dne 3725
mp 1325 3720 3726
intro 3727
mp 1340 3728 1431
mp 3191 1431 3729
intro 3730
gen 3731
mp 1342 3543 3732
intro 3733
dne 3734
intro 3735
intro 3736
intro 3737
intro 3738
intro 3739
gen 3740
gen 3741
gen 3742
gen 3743
gen 3744
mp 1361 3530 3745
intro 3746
= 311 5
imp 3748 89
all 3749
imp 3750 89
imp 192 121
imp 3751 3752
spec 969 5 1431
spec 3753 1 3754
= 1273 127
imp 3756 89
all 3757
imp 3758 89
= 1330 1531
imp 3760 89
all 3761
imp 3762 89
+ 1536 252
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 2063 3772
imp 3773 89
imp 3774 89
imp 232 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 1325 3751
imp 3783 3784
imp 3759 3785
= 1493 252
imp 3787 89
all 3788
imp 3789 89
imp 1556 966
imp 2166 3791
imp 3790 3792
all 3793
= 1614 112
imp 3795 89
all 3796
imp 3797 89
= 169 1509
imp 3799 89
all 3800
imp 3801 89
imp 3802 1642
all 3803
all 3804
* 2088 5
s 3806
= 619 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 127
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3820 89
imp 3805 3821
imp 3822 89
imp 3823 89
imp 232 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 2211 966
imp 3832 3833
imp 3798 3834
all 3835
all 3836
imp 2658 966
imp 2644 3838
imp 132 3839
all 3840
all 3841
all 3842
spec 1249 127 1431
spec 3843 112 3844
spec 3837 17 3845
spec 3794 5 3846
spec 3786 1 3847
mp 132 3848 1431
mp 1228 3849 1431
mp 1242 3850 1431
mp 966 3755 3851
= 0 1
imp 3853 89
imp 302 3854
spec 189 0 1431
spec 3855 1 3856
imp 1325 302
mp 1259 2431 1431
spec 2430 17 3859
spec 3858 1 3860
mp 1242 3861 1431
mp 302 3857 3862
subst 1828 1 0 1431 1877
mp 3853 3863 3864
intro 3865
mp 192 3852 3866
intro 3867
intro 3868
intro 3869
intro 3870
gen 3871
gen 3872
gen 3873
gen 3874
gen 3875
mp 1268 3747 3876
intro 3877
imp 1041 302
all 3879
imp 1252 3880
all 3881
ind 1252
mp 1901 3883 1925
= 722 1983
imp 3885 89
all 3886
imp 3887 89
+ 1988 112
= 17 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3896 89
imp 1981 3897
imp 3898 89
imp 3899 89
imp 232 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
= 5 2840
imp 3909 89
imp 1484 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3908 3915
imp 850 1133
all 3917
all 3918
imp 3919 1030
imp 3920 89
imp 3921 89
imp 232 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 5 2461
imp 3931 89
imp 3141 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3930 3937
all 3938
spec 1086 17 1431
spec 3939 5 3940
spec 3916 1 3941
mp 1041 3942 1431
= 1 17
mp 1077 1431 1431
intro 3945
intro 3946
mp 1079 1431 3947
intro 3948
dne 3949
refl 5
law 3951
subst 3944 5 1076 3950 3952
spec 309 1 1431
spec 308 112 3954
imp 1484 302
spec 3956 1 1431
mp 1075 1431 1431
intro 3958
intro 3959
mp 1079 1431 3960
intro 3961
dne 3962
mp 1075 3957 3963
mp 302 3955 3964
mp 417 3965 1431
subst 302 1076 5 3953 3966
mp 298 1431 3967
intro 3968
gen 3969
mp 1082 3943 3970
intro 3971
dne 3972
intro 3973
gen 3974
intro 3975
gen 3976
mp 3882 3884 3977
intro 3978
gen 3979
mp 1255 3878 3980
intro 3981
imp 1696 89
all 3983
imp 1782 89
all 3985
imp 3986 89
spec 892 252 1431
spec 3987 1 3988
= 2839 112
imp 3990 89
all 3991
imp 3992 89
= 2460 5
imp 3994 89
all 3995
imp 3996 89
imp 1528 3772
imp 3998 89
imp 3999 89
imp 232 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
s 2352
+ 4009 1
= 4010 1531
imp 4011 89
all 4012
imp 4013 89
+ 1536 2352
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 1528 4023
imp 4024 89
imp 4025 89
imp 232 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
* 576 127
s 4035
+ 4036 1
= 4037 2141
imp 4038 89
all 4039
imp 4040 89
+ 2146 4035
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
imp 3150 4050
imp 4051 89
imp 4052 89
imp 232 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
= 2378 1
imp 3174 4062
imp 4061 4063
imp 3802 1733
all 4065
all 4066
imp 4067 3821
imp 4068 89
imp 4069 89
imp 232 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 722 3807
imp 4079 89
all 4080
imp 4081 89
+ 3812 112
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 4067 4091
imp 4092 89
imp 4093 89
imp 232 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 104
imp 4078 4103
all 4104
imp 3663 1100
imp 4106 89
imp 4107 89
imp 232 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3674 104
imp 4116 4117
all 4118
all 4119
spec 1116 569 1431
spec 4120 127 4121
spec 4105 311 4122
spec 4064 17 4123
imp 568 1642
all 4125
all 4126
= 4037 3408
imp 4128 89
all 4129
imp 4130 89
+ 3413 4035
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4131 4137
imp 4138 89
imp 4139 89
imp 4127 4140
imp 4141 89
imp 4142 89
imp 232 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
+ 1509 576
= 169 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 1642
all 4157
all 4158
* 576 112
s 4160
+ 4161 1
+ 780 252
s 4163
* 4164 5
s 4165
= 4162 4166
imp 4167 89
all 4168
imp 4169 89
* 1 4166
+ 4171 4160
= 17 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4170 4177
imp 4178 89
imp 4179 89
imp 4159 4180
imp 4181 89
imp 4182 89
imp 232 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 2211 4191
+ 1626 569
= 169 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 1733
all 4198
all 4199
* 747 112
s 4201
+ 4202 1
+ 1282 127
s 4204
* 4205 5
s 4206
= 4203 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 4201
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
imp 4200 4221
imp 4222 89
imp 4223 89
imp 232 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 3306 4232
all 4233
= 1561 2141
imp 4235 89
all 4236
imp 4237 89
+ 2146 569
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 2139 4247
imp 4248 89
imp 4249 89
imp 232 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 3805 4091
imp 4259 89
imp 4260 89
imp 232 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 740 3257
all 4270
all 4271
imp 4272 834
imp 4273 89
imp 4274 89
imp 232 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
+ 1717 569
= 169 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 3257
all 4289
all 4290
+ 1509 127
s 4292
* 4293 5
s 4294
= 1158 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 1156
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4291 4309
imp 4310 89
imp 4311 89
imp 232 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4283 4320
all 4321
all 4322
imp 4269 4323
v n15
* 5 4325
s 4326
+ 4327 1
= 4328 258
imp 4329 89
all 4330
imp 4331 89
+ 263 4326
= 127 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 251 4340
imp 740 4341
all 4342
all 4343
imp 4344 834
imp 4345 89
imp 4346 89
imp 232 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 1152 4341
all 4356
all 4357
imp 4358 1176
imp 4359 89
imp 4360 89
imp 232 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4355 4369
all 4370
all 4371
imp 3306 4372
all 4373
spec 1193 569 1431
spec 4374 252 4375
spec 4324 112 4376
mp 4258 4377 1431
spec 4234 5 4378
spec 4192 1 4379
mp 1696 4380 1431
subst 4151 532 127 1431 4381
mp 4034 4124 4382
mp 4008 4383 1431
= 311 311
= 2839 2378
imp 4386 89
spec 4387 1 1431
refl 311
law 4389
mp 4385 4388 4390
intro 4391
subst 3997 311 17 4384 4392
mp 3993 1431 4393
intro 4394
gen 4395
mp 3984 3989 4396
intro 4397
dne 4398
mp 315 1431 4399
intro 4400
gen 4401
mp 131 1431 4402
intro 4403
dne 4404
intro 4405
intro 4406
intro 4407
gen 4408
gen 4409
gen 4410
gen 4411
gen 4412
mp 1250 3982 4413
intro 4414
+ 747 846
= 169 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 1133
all 4421
all 4422
+ 569 618
s 4424
* 4425 5
s 4426
= 1158 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 1156
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4423 4441
imp 4442 89
imp 4443 89
imp 232 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 3930 4452
all 4453
imp 1189 4454
all 4455
imp 236 920
all 4457
all 4458
imp 4459 1002
imp 4460 89
imp 4461 89
imp 232 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
+ 576 0
= 169 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 920
all 4476
all 4477
* 127 112
s 4479
+ 4480 1
+ 252 0
s 4482
* 4483 5
s 4484
= 4481 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 4479
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4478 4499
imp 4500 89
imp 4501 89
imp 232 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4470 4510
all 4511
ind 1189
+ 747 0
= 169 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 1133
all 4519
all 4520
+ 569 0
s 4522
* 4523 5
s 4524
= 722 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 112
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4538 89
imp 4521 4539
imp 4540 89
imp 4541 89
imp 232 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
= 1 69
= 70 17
imp 3387 1014
spec 1016 112 1431
spec 4553 1 4554
mp 4470 4555 1431
subst 1828 1 51 4556 1877
spec 53 5 1431
subst 4552 51 1 4557 4558
refl 59
law 4560
subst 4551 59 5 4559 4561
imp 568 1133
all 4563
all 4564
= 1330 3408
imp 4566 89
all 4567
imp 4568 89
+ 3413 252
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 4565 4578
imp 4579 89
imp 4580 89
imp 232 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
= 1 3022
add0 17
law 4591
refl 2316
law 4593
subst 4590 2316 17 4592 4594
subst 4589 17 2316 4595 1431
subst 4550 5 59 4562 4596
intro 4597
gen 4598
mp 4512 4513 4599
imp 1978 1298
all 4601
all 4602
imp 4603 3897
imp 4604 89
imp 4605 89
imp 232 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 3571 1314
imp 4615 89
imp 4616 89
imp 232 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
* 1 569
= 5 4626
imp 4627 89
imp 4625 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4614 4633
imp 2703 1030
imp 4635 89
imp 4636 89
imp 232 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
* 1 576
= 5 4646
imp 4647 89
imp 2211 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4645 4653
all 4654
spec 1086 127 1431
spec 4655 5 4656
spec 4634 1 4657
mp 3930 4658 1431
+ 780 1529
= 169 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 1298
all 4665
all 4666
+ 576 620
s 4668
* 4669 5
s 4670
= 2779 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 2777
= 17 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 89
imp 4667 4685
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
+ 1282 2017
= 169 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 1525
all 4702
all 4703
s 4416
* 4705 5
s 4706
= 722 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 112
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
imp 4720 89
imp 4704 4721
imp 4722 89
imp 4723 89
imp 232 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
* 311 252
* 2378 569
= 4734 1
* 112 2461
* 127 971
= 4737 2839
subst 3944 5 2461 1431 3952
refl 4736
law 4740
subst 4738 2461 5 4739 4741
* 1 854
= 1 4737
= 4737 1
* 1076 252
* 935 1
* 5 2839
= 4747 4748
spec 86 1 1431
spec 85 112 4750
spec 4749 252 4751
= 4734 4626
spec 2841 1 2842
refl 4733
law 4755
subst 4753 311 1076 4754 4756
= 1 4734
* 2378 1
* 127 59
= 4759 4760
* 3064 1
* 252 59
= 4762 4763
all 4764
spec 86 112 1431
spec 4765 1 4766
spec 4761 252 4767
subst 4758 4733 4736 4768 4756
subst 4745 4733 4746 4757 4769
subst 4745 4746 4743 4752 4770
subst 4744 4736 4743 4771 4741
subst 4735 4746 4743 4752 4757
subst 4735 4743 4736 4772 4773
subst 4735 4736 148 4742 4774
imp 568 1525
all 4776
all 4777
* 4035 780
s 4779
+ 4780 1
= 4781 3408
imp 4782 89
all 4783
imp 4784 89
+ 3413 4779
= 17 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
imp 4793 89
imp 4778 4794
imp 4795 89
imp 4796 89
imp 232 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
s 133
+ 127 168
+ 252 112
s 4808
= 4809 1
+ 17 127
+ 51 4811
+ 252 356
= 1 4813
= 4813 1
+ 51 17
+ 127 4816
+ 252 2980
= 4818 1
+ 51 133
+ 51 4808
= 4821 289
+ 1 252
= 1273 4823
spec 15 127 1431
spec 4824 17 4825
refl 4820
law 4827
subst 4822 133 4811 4826 4828
+ 252 289
+ 51 1273
= 4830 4831
+ 569 8
+ 5 1493
= 4833 4834
all 4835
spec 34 127 1431
spec 4836 51 4837
spec 4832 17 4838
subst 4819 4820 4812 4829 4839
= 4813 1273
= 356 1
+ 1 112
= 113 4843
spec 15 17 1431
spec 4844 51 4845
= 1 3014
= 3014 1
= 3023 193
refl 2317
law 4850
subst 4849 2316 17 4592 4851
addS 17 0
law 4853
subst 4848 2317 168 4852 4854
refl 2311
law 4856
subst 4847 2311 168 4855 4857
subst 4842 2311 4816 4846 4858
refl 4807
law 4860
subst 4841 168 4816 4859 4861
subst 4815 4817 4812 4840 4862
subst 4814 4807 4812 4863 4861
+ 4811 51
+ 112 252
+ 4866 51
= 4867 1
+ 17 2982
+ 112 289
+ 51 113
= 4870 4871
+ 127 8
+ 5 128
= 4873 4874
all 4875
spec 34 17 1431
spec 4876 51 4877
spec 4872 127 4878
+ 17 3019
+ 252 51
+ 112 4881
= 4882 113
spec 4824 51 4825
refl 4880
law 4885
subst 4883 3019 2982 4884 4886
+ 4866 1
+ 112 1273
= 4888 4889
+ 127 5
+ 4891 1
= 4892 4873
all 4893
spec 23 17 1431
spec 4894 127 4895
spec 4890 51 4896
subst 4868 4880 4869 4887 4897
subst 4868 4869 4812 4879 4898
s 4811
= 1 4867
+ 4811 0
s 4902
+ 4866 0
s 4904
= 4905 193
add0 4811
law 4907
refl 4903
law 4909
subst 4906 4902 4811 4908 4910
addS 4811 0
law 4912
subst 4868 4903 4900 4911 4913
refl 4865
law 4915
subst 4901 4865 4900 4914 4916
= 4809 193
refl 4806
law 4919
subst 4918 133 4811 4826 4920
subst 4810 4900 4865 4917 4921
subst 4810 4865 4812 4899 4922
subst 4810 4812 4807 4864 4923
+ 780 576
= 169 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 1298
all 4930
all 4931
+ 576 252
s 4933
* 4934 5
s 4935
= 4010 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 2352
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 4949 89
imp 4932 4950
imp 4951 89
imp 4952 89
imp 232 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
+ 1282 747
= 169 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 1525
all 4967
all 4968
s 1148
* 4970 5
s 4971
= 722 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 112
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 89
imp 4969 4986
imp 4987 89
imp 4988 89
imp 232 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
s 4962
= 169 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 1525
all 5003
all 5004
s 4970
* 5006 5
s 5007
= 2706 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 2704
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
imp 5021 89
imp 5005 5022
imp 5023 89
imp 5024 89
imp 232 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4997 5033
imp 850 1642
all 5035
all 5036
* 112 1282
s 5038
+ 5039 1
= 5040 859
imp 5041 89
all 5042
imp 5043 89
+ 864 5038
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 5037 5053
imp 5054 89
imp 5055 89
imp 232 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 1782 5064
all 5065
spec 887 252 1431
spec 5066 133 5067
spec 5034 311 5068
= 4162 4972
imp 5070 89
all 5071
imp 5072 89
+ 4977 4160
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 4969 5082
imp 5083 89
imp 5084 89
imp 232 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 4625 5093
spec 5094 1 1431
mp 3141 5095 1431
mp 4961 5069 5096
subst 4805 4806 4807 4924 5097
subst 4732 4733 148 4775 5098
intro 5099
mp 3931 1431 1431
intro 5101
intro 5102
mp 3933 1431 5103
intro 5104
dne 5105
mp 3931 5100 5106
intro 5107
mp 3141 1431 1431
intro 5109
intro 5110
mp 3933 1431 5111
intro 5112
dne 5113
mp 3141 5108 5114
intro 5115
mp 3934 5116 1431
mp 4696 1431 5117
intro 5118
gen 5119
mp 3936 4659 5120
intro 5121
dne 5122
intro 5123
gen 5124
intro 5125
gen 5126
mp 4456 4600 5127
intro 5128
gen 5129
gen 5130
gen 5131
mp 1194 4415 5132
intro 5133
imp 3908 104
imp 2008 5135
all 5136
all 5137
imp 1115 5138
all 5139
= 619 219
imp 5141 89
all 5142
imp 5143 89
+ 224 127
= 17 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5144 5150
imp 5151 89
imp 5152 89
imp 1905 5153
imp 5154 89
imp 5155 89
imp 232 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 1916 104
imp 5164 5165
all 5166
all 5167
ind 1115
= 17 1
imp 4470 1014
spec 1016 17 1431
spec 5171 1 5172
mp 1916 5173 1431
subst 1828 1 51 5174 1877
spec 5171 5 5172
mp 5164 5176 1431
subst 5170 51 1 5175 5177
intro 5178
intro 5179
gen 5180
gen 5181
mp 5168 5169 5182
= 17 2840
imp 5184 89
imp 1484 5185
imp 5186 89
imp 5187 89
all 5188
imp 2427 3932
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 2052 5194
imp 850 1298
all 5196
all 5197
imp 5198 1030
imp 5199 89
imp 5200 89
imp 232 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 2180 4628
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5209 5214
all 5215
spec 1086 112 1431
spec 5216 17 5217
spec 5195 5 5218
mp 2008 5219 1431
= 17 2461
imp 5221 89
imp 2427 5222
imp 5223 89
imp 5224 89
all 5225
= 619 2027
imp 5227 89
all 5228
imp 5229 89
+ 2032 127
= 17 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5230 5236
imp 5237 89
imp 5238 89
imp 2024 5239
imp 5240 89
imp 5241 89
imp 232 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 2139 3163
imp 5251 89
imp 5252 89
imp 232 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 4628
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 2123 5266
spec 4655 112 4656
spec 5267 5 5268
mp 5250 5269 1431
= 112 17
= 127 1
* 17 569
= 5273 1
= 1 112
mp 5221 1431 1431
intro 5276
intro 5277
mp 5223 1431 5278
intro 5279
dne 5280
refl 17
law 5282
subst 5275 17 2461 5281 5283
= 5273 4626
= 1330 2141
imp 5286 89
all 5287
imp 5288 89
+ 2146 252
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5289 5295
imp 5296 89
imp 5297 89
imp 2139 5298
imp 5299 89
imp 5300 89
imp 232 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5261 5170
imp 5309 5310
imp 4269 104
imp 3832 5312
all 5313
spec 5314 5 1431
spec 5311 1 5315
= 112 253
imp 5317 89
imp 2087 5318
mp 2087 1431 1431
intro 5320
intro 5321
mp 5319 1431 5322
intro 5323
dne 5324
mp 2087 5316 5325
mp 2427 1431 1431
intro 5327
intro 5328
mp 5223 1431 5329
intro 5330
dne 5331
mp 2427 5326 5332
refl 253
law 5334
subst 5285 5 1 5333 5335
subst 5274 2461 17 5284 5336
mp 5317 1431 1431
intro 5338
intro 5339
mp 5319 1431 5340
intro 5341
dne 5342
subst 5272 253 17 5337 5343
mp 5271 1431 5344
intro 5345
gen 5346
mp 5226 5270 5347
intro 5348
dne 5349
mp 37 1431 5350
intro 5351
gen 5352
mp 5189 5220 5353
intro 5354
dne 5355
intro 5356
intro 5357
gen 5358
gen 5359
intro 5360
gen 5361
mp 5140 5183 5362
gen 5363
mp 1117 5134 5364
intro 5365
imp 5189 89
= 112 2461
imp 5368 89
imp 2427 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
* 620 17
s 5375
= 7 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 5
= 112 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
imp 5389 89
all 5390
= 252 244
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 242 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
all 5401
spec 393 5 1431
spec 5402 1 5403
spec 391 112 5404
= 127 4626
imp 5406 89
imp 5261 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
spec 5410 1 1431
= 127 225
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 223 5418
imp 5419 89
= 569 244
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 242 5425
imp 5426 89
= 569 1125
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 1124 5432
imp 5433 89
imp 5427 5434
imp 1198 5435
all 5436
all 5437
= 169 1203
imp 5439 89
all 5440
imp 5441 89
+ 1208 17
= 127 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 5438 5451
imp 5452 89
imp 5453 89
imp 5420 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
spec 2425 17 1431
= 217 2274
imp 5461 89
all 5462
imp 5463 89
* 1 2274
+ 5465 51
= 112 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
* 256 127
s 5474
= 907 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 905
= 252 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 804 5488
imp 1045 5489
all 5490
all 5491
imp 5492 5390
imp 5493 89
imp 5494 89
imp 5473 5495
imp 5496 89
spec 5457 5 1431
mp 5473 1431 1431
= 722 2017
imp 5500 89
all 5501
imp 5502 89
= 7 441
imp 5504 89
all 5505
imp 5506 89
* 1 441
+ 5508 5
= 569 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
* 1927 252
s 5517
= 1120 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 1118
= 569 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
imp 5516 5531
imp 5503 5532
* 256 569
s 5534
= 1285 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 1283
= 576 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 585 5548
imp 2092 5549
all 5550
spec 5551 5 1431
spec 5533 1 5552
= 1614 1529
imp 5554 89
all 5555
imp 5556 89
= 722 747
imp 5558 89
all 5559
imp 5560 89
= 1707 5
imp 5562 89
all 5563
imp 5564 89
imp 5565 1442
imp 5561 5566
spec 2269 569 2270
spec 5567 846 5568
mp 1045 5569 1431
spec 102 569 1431
mp 5557 5570 5571
mp 1978 5553 5572
mp 804 5573 1431
intro 5574
intro 5575
gen 5576
gen 5577
mp 5492 1431 5578
mp 5389 5579 1431
intro 5580
mp 5494 5499 5581
intro 5582
mp 5497 5498 5583
intro 5584
mp 5459 5460 5585
intro 5586
mp 2427 1431 5587
* 1948 17
s 5589
= 973 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 971
= 112 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
= 619 5590
imp 5604 89
all 5605
imp 5606 89
+ 5595 127
= 112 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
* 2025 112
s 5616
= 1330 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 252
= 127 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
= 7 5617
imp 5631 89
all 5632
imp 5633 89
+ 5622 5
= 127 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 5272
imp 5630 5643
* 2096 127
s 5645
= 169 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 17
= 252 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
= 7 5646
imp 5660 89
all 5661
imp 5662 89
+ 5651 5
= 252 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 104
imp 5659 5672
all 5673
= 169 441
imp 5675 89
all 5676
imp 5677 89
+ 5508 17
= 569 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
imp 5516 104
imp 5686 5687
all 5688
all 5689
= 576 519
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 517 5695
imp 5696 89
= 576 674
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 673 5702
imp 5703 89
imp 5704 104
imp 5697 5705
all 5706
all 5707
all 5708
spec 687 17 1431
spec 5709 5 5710
spec 5690 618 5711
spec 5674 112 5712
spec 5644 2461 5713
mp 5615 5714 1431
= 1561 846
imp 5716 89
all 5717
imp 5718 89
* 846 112
s 5720
= 7 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 5
= 127 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
= 817 5617
imp 5735 89
all 5736
imp 5737 89
+ 5622 815
= 127 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 5734 5746
imp 5719 5747
imp 1978 5489
all 5749
spec 5750 127 1431
spec 5748 1 5751
spec 92 618 1431
mp 2060 5752 5753
mp 5389 5754 1431
mp 5603 5715 5755
mp 5368 5588 5756
intro 5757
mp 5371 5413 5758
intro 5759
mp 5412 1431 5760
intro 5761
gen 5762
mp 5391 5405 5763
intro 5764
dne 5765
intro 5766
mp 1029 1431 1431
intro 5768
intro 5769
mp 1031 1431 5770
intro 5771
dne 5772
mp 1029 5767 5773
intro 5774
mp 853 1431 1431
intro 5776
intro 5777
mp 1031 1431 5778
intro 5779
dne 5780
mp 853 5775 5781
intro 5782
mp 1032 1431 1431
intro 5784
intro 5785
mp 1034 1431 5786
intro 5787
dne 5788
mp 1032 5783 5789
intro 5790
mp 232 1431 1431
intro 5792
intro 5793
mp 1034 1431 5794
intro 5795
dne 5796
mp 232 5791 5797
intro 5798
mp 1035 5799 1431
mp 5374 1431 5800
intro 5801
gen 5802
mp 1037 1431 5803
intro 5804
dne 5805
mp 5367 1431 5806
intro 5807
gen 5808
mp 1040 1431 5809
intro 5810
dne 5811
intro 5812
gen 5813
gen 5814
gen 5815
mp 1087 5366 5816
intro 5817
= 5 51
= 17 51
= 619 2274
imp 5821 89
all 5822
imp 5823 89
+ 5465 127
= 112 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
= 7 2274
imp 5833 89
all 5834
imp 5835 89
+ 5465 5
= 112 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
= 112 1
imp 5844 5845
imp 5832 5846
= 169 2285
imp 5848 89
all 5849
imp 5850 89
* 1 2285
+ 5852 17
= 127 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
= 7 2285
imp 5861 89
all 5862
imp 5863 89
+ 5852 5
= 127 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 5872 104
imp 5860 5873
all 5874
= 569 519
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 517 5880
imp 5881 89
= 569 674
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 673 5887
imp 5888 89
imp 5889 104
imp 5882 5890
all 5891
all 5892
all 5893
spec 687 5 1431
spec 5894 1 5895
spec 685 0 5896
spec 5875 17 5897
spec 5847 51 5898
mp 1001 5899 1431
mp 232 5900 1431
intro 5901
mp 1001 1431 1431
intro 5903
intro 5904
mp 1003 1431 5905
intro 5906
dne 5907
mp 1001 5902 5908
intro 5909
mp 989 1431 1431
intro 5911
intro 5912
mp 1003 1431 5913
intro 5914
dne 5915
mp 989 5910 5916
intro 5917
mp 1004 1431 1431
intro 5919
intro 5920
mp 1006 1431 5921
intro 5922
dne 5923
mp 1004 5918 5924
intro 5925
mp 1006 1431 5794
intro 5927
dne 5928
mp 232 5926 5929
intro 5930
mp 1007 5931 1431
mp 5820 1431 5932
intro 5933
gen 5934
mp 1009 1431 5935
intro 5936
dne 5937
mp 5819 1431 5938
intro 5939
gen 5940
mp 1012 1431 5941
intro 5942
dne 5943
intro 5944
gen 5945
gen 5946
mp 1017 5818 5947
intro 5948
+ 148 1
= 5950 17
imp 5951 89
all 5952
imp 5953 89
= 113 148
imp 5955 89
all 5956
imp 5957 89
= 128 146
imp 5959 89
all 5960
imp 5961 89
= 147 5
imp 5963 89
all 5964
imp 5965 89
imp 5966 692
imp 5962 5967
= 1273 17
imp 5969 89
all 5970
imp 5971 89
imp 108 1805
imp 5972 5973
all 5974
spec 125 17 1431
spec 5975 70 5976
spec 5968 5 5977
= 128 2378
imp 5979 89
all 5980
imp 5981 89
imp 302 5982
spec 332 17 1431
spec 5983 1 5984
imp 3854 302
imp 97 5986
spec 210 0 1431
spec 5987 1 5988
mp 97 5989 3525
refl 0
law 5991
subst 191 0 1 1431 5992
mp 191 1431 5993
intro 5994
mp 3854 5990 5995
mp 302 5985 5996
mp 5958 5978 5997
= 148 1
imp 5999 5966
spec 110 70 1431
spec 6000 5 6001
mp 963 6002 1431
mp 5954 5998 6003
intro 6004
* 17 0
mul0 17
law 6007
= 148 311
refl 70
law 6010
subst 6009 1 0 1431 6011
subst 5999 6006 0 6008 6012
= 1 148
subst 6014 70 5 1431 6011
subst 5170 70 0 6013 6015
mp 903 1431 6016
intro 6017
mp 192 6005 6018
mp 117 1431 6019
intro 6020
gen 6021
mp 965 1431 6022
intro 6023
dne 6024
intro 6025
intro 6026
gen 6027
gen 6028
mp 970 5949 6029
intro 6030
mp 953 1431 1431
intro 6032
intro 6033
mp 955 1431 6034
intro 6035
dne 6036
mp 950 1431 1431
intro 6038
intro 6039
mp 952 6037 6040
intro 6041
dne 6042
mp 897 6043 1431
mp 298 6044 1431
intro 6045
intro 6046
intro 6047
gen 6048
gen 6049
gen 6050
mp 962 6031 6051
intro 6052
imp 1041 89
all 6054
imp 6055 89
imp 891 6056
all 6057
imp 1013 89
all 6059
imp 6060 89
ind 891
spec 6059 51 1431
spec 287 1 1431
mp 287 6063 6064
intro 6065
mp 6061 6062 6066
imp 3908 89
all 6068
imp 6069 89
spec 6068 3011 1431
s 2255
+ 6072 1
= 6073 1983
imp 6074 89
all 6075
imp 6076 89
+ 1988 2255
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 1981 6086
imp 6087 89
imp 6088 89
imp 232 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 1075 6097
* 112 576
s 6099
+ 6100 1
= 6101 859
imp 6102 89
all 6103
imp 6104 89
+ 864 6099
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 3919 6114
imp 6115 89
imp 6116 89
imp 232 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 1147 6125
all 6126
spec 887 17 1431
spec 6127 5 6128
spec 6098 1 6129
mp 845 6130 1431
mp 884 6071 6131
intro 6132
mp 6070 1431 6133
intro 6134
gen 6135
mp 890 1431 6136
intro 6137
dne 6138
intro 6139
gen 6140
mp 6058 6067 6141
gen 6142
mp 893 6053 6143
intro 6144
* 127 569
s 6146
+ 6147 1
= 6148 1983
imp 6149 89
all 6150
imp 6151 89
+ 1988 6146
= 17 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
imp 6160 89
imp 1981 6161
imp 6162 89
imp 6163 89
imp 232 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
* 252 576
s 6173
+ 6174 1
= 6175 2027
imp 6176 89
all 6177
imp 6178 89
+ 2032 6173
= 17 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 89
imp 2024 6188
imp 6189 89
imp 6190 89
imp 232 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
= 7 438
imp 6200 89
all 6201
imp 6202 89
* 1 438
+ 6204 5
= 569 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 251
imp 2021 6213
all 6214
all 6215
imp 6216 89
imp 6187 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 585 251
imp 2092 6225
all 6226
all 6227
imp 6228 89
imp 2111 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
= 780 749
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 746 6242
imp 6243 89
imp 6244 251
imp 740 6245
all 6246
all 6247
imp 6248 89
imp 736 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
all 6257
all 6258
spec 772 5 1431
spec 6259 1 6260
spec 770 356 6261
spec 6237 2831 6262
* 569 747
s 6264
+ 6265 1
= 6266 2098
imp 6267 89
all 6268
imp 6269 89
+ 2103 6264
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 6278 89
imp 2095 6279
imp 6280 89
imp 6281 89
imp 232 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
* 576 780
s 6291
+ 6292 1
= 6293 2549
imp 6294 89
all 6295
imp 6296 89
+ 2554 6291
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 2546 6306
imp 6307 89
imp 6308 89
imp 232 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
= 112 225
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 223 6322
imp 6323 89
= 252 1290
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 1289 6329
imp 6330 89
imp 5398 6331
imp 2092 6332
all 6333
all 6334
= 112 6271
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6270 6340
imp 6341 89
imp 6342 89
imp 6335 6343
imp 6344 89
imp 6345 89
imp 6324 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
spec 6315 5 1431
spec 6349 1 1431
= 217 2285
imp 6354 89
all 6355
imp 6356 89
+ 5852 51
= 127 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
= 289 846
imp 6366 89
all 6367
imp 6368 89
= 289 1529
imp 6370 89
all 6371
imp 6372 89
= 7 2365
imp 6374 89
all 6375
imp 6376 89
* 1 2365
+ 6378 5
= 252 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6377 6384
imp 6385 89
imp 6386 5844
imp 6373 6387
spec 6215 0 1431
spec 6388 51 6389
spec 293 252 1431
mp 6369 6390 6391
mp 6365 6392 1431
mp 232 1431 6393
= 5 576
imp 6395 89
* 256 252
s 6397
= 1120 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 1118
= 569 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
= 1891 2017
imp 6412 89
all 6413
imp 6414 89
= 1928 2088
imp 6416 89
all 6417
imp 6418 89
* 1927 569
s 6420
= 7 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 5
= 576 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
* 1927 127
s 6435
= 7 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 5
= 252 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
imp 6434 6449
imp 6419 6450
* 1 747
imp 756 6212
imp 2543 6453
all 6454
spec 6455 6 1431
spec 6451 6452 6456
imp 1442 1936
spec 175 6 1431
spec 6458 576 6459
mp 1198 6460 1431
mp 6415 6457 6461
= 722 780
imp 6463 89
all 6464
imp 6465 89
* 356 569
s 6467
= 7 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 5
= 576 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
= 1285 6421
imp 6482 89
all 6483
imp 6484 89
+ 6426 1283
= 576 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6485 6491
imp 6492 89
imp 6481 6493
imp 6466 6494
* 256 576
s 6496
= 1512 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 1510
= 747 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
imp 756 6510
imp 2136 6511
all 6512
spec 6513 5 1431
spec 6495 1 6514
mp 1198 6515 1431
all 6455
imp 2592 790
all 6518
all 6519
= 722 2088
imp 6521 89
all 6522
imp 6523 89
imp 681 6481
imp 6524 6525
imp 6520 6526
s 1626
= 169 6528
imp 6529 89
all 6530
imp 6531 89
* 168 780
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 1282 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
imp 6547 756
imp 6532 6548
all 6549
all 6550
imp 6212 756
imp 2543 6552
imp 6551 6553
all 6554
* 168 1282
s 6556
= 7 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 5
= 1509 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 789
imp 568 6571
all 6572
all 6573
imp 585 789
imp 797 6575
imp 6574 6576
all 6577
all 6578
* 168 1509
s 6580
= 7 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 5
= 1626 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
= 1282 578
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 575 6599
imp 6600 89
imp 6594 6601
imp 568 6602
all 6603
all 6604
= 747 700
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 698 6610
imp 6611 89
imp 6612 6547
imp 797 6613
imp 6605 6614
all 6615
all 6616
all 6617
* 168 1626
s 6619
= 7 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 5
= 1717 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
imp 6633 585
imp 568 6634
all 6635
all 6636
imp 804 6570
imp 797 6638
imp 6637 6639
all 6640
all 6641
all 6642
all 6643
= 3241 782
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 779 6649
imp 6650 89
imp 6651 585
imp 568 6652
all 6653
all 6654
= 1626 578
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 575 6660
imp 6661 89
imp 804 6662
imp 797 6663
imp 6655 6664
all 6665
all 6666
all 6667
all 6668
all 6669
spec 813 252 1431
spec 6670 127 6671
spec 6644 112 6672
spec 6618 17 6673
spec 6579 1529 6674
spec 6555 5 6675
spec 6527 1 6676
mp 6517 6677 1431
mp 2021 6678 1431
mp 251 6679 1431
mp 6212 6516 6680
mp 6411 6462 6681
intro 6682
= 25 747
imp 6684 89
all 6685
imp 6686 89
imp 5170 89
imp 6688 1442
imp 121 6689
spec 210 5 1431
spec 6690 576 6691
= 722 6
imp 6693 89
all 6694
imp 6695 89
imp 6696 121
spec 325 5 1431
spec 6697 576 6698
mp 2021 6699 1431
mp 6687 6692 6700
mp 6396 6701 1431
mp 1198 6683 6702
mp 1132 1431 6703
intro 6704
* 17 1282
s 6706
+ 6707 1
s 6
* 6709 127
s 6710
= 6708 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 6706
= 252 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
subst 3944 5 576 1431 3952
* 2596 127
s 6726
= 1285 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 1283
= 252 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
* 2017 112
s 6741
= 7 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 5
= 127 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
= 1661 6742
imp 6756 89
all 6757
imp 6758 89
+ 6747 576
= 127 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
* 2088 127
s 6768
= 3203 6769
imp 6770 89
all 6771
imp 6772 89
* 1 6769
+ 6774 747
= 252 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6773 6780
imp 6781 89
= 7 6769
imp 6783 89
all 6784
imp 6785 89
+ 6774 5
= 252 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6786 6792
imp 6793 89
= 576 1
imp 6794 6795
imp 6782 6796
* 2539 252
s 6798
= 169 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 17
= 569 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
= 7 6799
imp 6813 89
all 6814
imp 6815 89
+ 6804 5
= 569 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6824 104
imp 6812 6825
all 6826
= 169 6468
imp 6828 89
all 6829
imp 6830 89
+ 6473 17
= 576 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6831 6837
imp 6838 89
imp 6481 104
imp 6839 6840
all 6841
all 6842
= 747 519
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 517 6848
imp 6849 89
= 747 674
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 673 6855
imp 6856 89
imp 6857 104
imp 6850 6858
all 6859
all 6860
all 6861
spec 687 112 1431
spec 6862 17 6863
spec 6843 576 6864
spec 6827 569 6865
spec 6797 1 6866
* 2017 252
s 6868
= 1661 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 576
= 569 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
= 3203 2017
imp 6883 89
all 6884
imp 6885 89
+ 2088 1
= 6887 2088
imp 6888 89
all 6889
imp 6890 89
* 2088 569
s 6892
= 7 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 5
= 576 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
imp 6906 6794
imp 6891 6907
spec 6455 576 1431
spec 6908 569 6909
spec 92 1529 1431
mp 6886 6910 6911
mp 6882 6912 1431
mp 6767 6867 6913
= 169 482
imp 6915 89
all 6916
imp 6917 89
* 1 482
+ 6919 17
= 252 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
subst 6927 5 576 1431 1431
mp 6755 6914 6928
subst 6740 569 1 6929 1431
subst 6724 576 5 6725 6930
mp 1132 1431 6931
intro 6932
mp 6396 6705 6933
intro 6934
dne 6935
intro 6936
intro 6937
gen 6938
gen 6939
mp 2024 1431 6940
mp 6187 6941 1431
intro 6942
mp 6190 6394 6943
intro 6944
mp 6193 6353 6945
intro 6946
mp 6351 6352 6947
intro 6948
intro 6949
mp 6216 1431 1431
intro 6951
intro 6952
mp 6218 1431 6953
intro 6954
dne 6955
mp 6216 6950 6956
intro 6957
mp 6187 1431 1431
intro 6959
intro 6960
mp 6218 1431 6961
intro 6962
dne 6963
mp 6187 6958 6964
intro 6965
mp 6219 6966 1431
mp 6317 1431 6967
intro 6968
gen 6969
mp 6221 1431 6970
intro 6971
dne 6972
mp 6290 1431 6973
intro 6974
gen 6975
mp 6224 6263 6976
intro 6977
dne 6978
intro 6979
mp 736 1431 1431
intro 6981
intro 6982
mp 835 1431 6983
intro 6984
dne 6985
mp 736 6980 6986
intro 6987
mp 833 1431 1431
intro 6989
intro 6990
mp 835 1431 6991
intro 6992
dne 6993
mp 833 6988 6994
intro 6995
mp 836 1431 1431
intro 6997
intro 6998
mp 838 1431 6999
intro 7000
dne 7001
mp 836 6996 7002
intro 7003
mp 838 1431 5794
intro 7005
dne 7006
mp 232 7004 7007
intro 7008
mp 839 7009 1431
mp 6199 1431 7010
intro 7011
gen 7012
mp 841 1431 7013
intro 7014
dne 7015
mp 6172 1431 7016
intro 7017
gen 7018
mp 844 1431 7019
intro 7020
dne 7021
intro 7022
gen 7023
gen 7024
gen 7025
mp 888 6145 7026
intro 7027
* 356 576
s 7029
= 7 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 5
= 747 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
imp 7043 89
all 7044
imp 789 89
all 7046
imp 7047 89
= 1282 244
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 242 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
all 7058
spec 393 569 1431
spec 7059 252 7060
spec 7048 5 7061
= 169 7030
imp 7063 89
all 7064
imp 7065 89
+ 7035 17
= 747 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
* 618 747
s 7075
= 7 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 5
= 780 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
* 618 569
s 7090
= 169 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 17
= 576 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
= 7 7091
imp 7105 89
all 7106
imp 7107 89
+ 7096 5
= 576 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 104
imp 7104 7117
* 620 576
s 7119
= 169 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 17
= 747 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
= 7 7120
imp 7134 89
all 7135
imp 7136 89
+ 7125 5
= 747 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7145 104
imp 7133 7146
all 7147
* 356 747
s 7149
= 169 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 17
= 780 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
= 7 7150
imp 7164 89
all 7165
imp 7166 89
+ 7155 5
= 780 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 7175 104
imp 7163 7176
all 7177
all 7178
= 1282 519
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 517 7184
imp 7185 89
= 1282 674
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 673 7191
imp 7192 89
imp 7193 104
imp 7186 7194
all 7195
all 7196
all 7197
spec 687 252 1431
spec 7198 127 7199
spec 7179 17 7200
spec 7148 1 7201
spec 7118 5 7202
= 619 252
imp 7204 89
all 7205
imp 7206 89
imp 7089 7116
imp 7207 7208
imp 740 6548
all 7210
spec 7211 17 1431
spec 7209 1 7212
mp 1488 7213 1431
mp 7043 7214 1431
mp 5516 7203 7215
mp 5686 7216 1431
subst 7089 1 5 7217 1431
mp 7074 1431 7218
intro 7219
gen 7220
mp 7045 7062 7221
intro 7222
dne 7223
intro 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
gen 7230
gen 7231
gen 7232
gen 7233
mp 814 7028 7234
intro 7235
imp 421 341
imp 302 7237
all 7238
+ 252 17
+ 7240 1
= 7241 5
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
imp 7248 89
imp 302 7249
imp 7250 89
imp 7251 89
all 7252
+ 569 112
+ 7254 1
= 7255 5
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 344 7260
imp 7261 89
imp 7262 89
imp 302 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
spec 354 113 1431
spec 7268 5 7269
imp 789 251
imp 1045 7271
all 7272
all 7273
imp 7274 89
imp 1099 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 756 707
imp 740 7284
all 7285
all 7286
imp 7287 89
all 7288
imp 1329 341
imp 302 7290
all 7291
imp 789 707
imp 1045 7293
all 7294
all 7295
imp 7296 89
all 7297
imp 7298 89
imp 3357 7299
imp 7292 7300
imp 302 7301
= 1614 5
imp 7303 89
all 7304
imp 7305 89
imp 6547 707
imp 568 7307
all 7308
all 7309
imp 7310 89
all 7311
imp 7312 89
imp 7306 7313
imp 344 7314
imp 302 7315
all 7316
= 1509 578
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 575 7322
imp 7323 89
imp 7324 707
imp 568 7325
all 7326
all 7327
imp 7328 89
all 7329
imp 7330 89
imp 5565 7331
imp 344 7332
imp 302 7333
all 7334
all 7335
spec 720 127 1431
spec 7336 112 7337
spec 7317 17 7338
spec 7302 1 7339
mp 302 7340 1431
mp 7239 7341 1431
= 1273 7240
imp 7343 89
all 7344
imp 7345 89
= 1493 7254
imp 7347 89
all 7348
imp 7349 89
imp 7259 3357
imp 7350 7351
= 1614 17
imp 7353 89
all 7354
imp 7355 89
imp 108 7306
imp 7356 7357
all 7358
spec 125 127 1431
spec 7359 4891 7360
spec 7352 1 7361
= 4891 4891
spec 7344 5 1431
refl 4891
law 7365
mp 7363 7364 7366
intro 7367
mp 7346 7362 7368
mp 7245 7369 1431
mp 1805 7342 7370
imp 6547 251
imp 1198 7372
all 7373
all 7374
imp 7375 89
imp 3583 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
s 2761
= 619 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 127
= 5 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
= 127 6205
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 6203 7403
imp 7404 89
= 112 6205
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 6203 7410
imp 7411 89
imp 7405 7412
imp 1045 7413
all 7414
all 7415
imp 7416 89
imp 7398 7417
imp 7418 89
imp 7419 89
all 7420
imp 1329 473
imp 302 7422
all 7423
imp 1560 554
imp 302 7425
all 7426
* 846 127
s 7428
= 169 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 17
= 5 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
= 252 578
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 575 7447
imp 7448 89
imp 7449 592
imp 1198 7450
all 7451
all 7452
imp 7453 89
imp 7442 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 337 7459
imp 7427 7460
imp 550 7461
imp 337 425
imp 302 7463
all 7464
= 5 5679
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 5678 7470
imp 7471 89
= 569 749
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 746 7477
imp 7478 89
= 112 749
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 746 7484
imp 7485 89
imp 7479 7486
imp 568 7487
all 7488
all 7489
imp 7490 89
imp 7472 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 421 7496
imp 7465 7497
imp 417 7498
all 7499
spec 608 1 1431
spec 607 5 7501
spec 7500 112 7502
spec 7462 17 7503
mp 298 7504 1431
mp 7424 7505 1431
= 7255 17
imp 7507 89
all 7508
imp 7509 89
= 113 7254
imp 7511 89
all 7512
imp 7513 89
+ 576 127
= 128 7515
imp 7516 89
all 7517
imp 7518 89
+ 7515 1
= 7520 5
imp 7521 89
all 7522
imp 7523 89
imp 7524 692
imp 7519 7525
spec 5975 7240 5976
spec 7526 5 7527
+ 17 252
= 7529 7240
spec 7512 252 1431
spec 4844 252 4845
mp 7530 7531 7532
intro 7533
mp 7514 7528 7534
mp 7510 7535 1431
mp 117 7506 7536
= 1561 1531
imp 7538 89
all 7539
imp 7540 89
+ 1536 569
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 6570 251
imp 1508 7550
all 7551
all 7552
imp 7553 89
imp 7549 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
spec 7560 1 1431
imp 789 7412
imp 1045 7564
all 7565
all 7566
imp 7567 89
imp 7398 7568
imp 7569 89
spec 7379 17 1431
mp 7398 1431 1431
= 252 6474
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 6472 7577
imp 7578 89
= 127 6474
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 6472 7584
imp 7585 89
imp 7579 7586
imp 5561 7587
= 252 749
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 746 7593
imp 7594 89
imp 7479 7595
imp 1508 7596
all 7597
spec 7598 5 1431
spec 7588 1 7599
mp 1045 7600 1431
* 356 780
s 7602
= 7 7603
imp 7604 89
all 7605
imp 7606 89
* 1 7603
+ 7608 5
= 1282 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7607 7614
imp 7615 89
imp 7616 7579
imp 5561 7617
imp 6570 7479
imp 1508 7619
all 7620
spec 7621 5 1431
spec 7618 1 7622
mp 1045 7623 1431
mp 789 7624 1431
mp 7405 7601 7625
intro 7626
intro 7627
gen 7628
gen 7629
mp 7567 7572 7630
intro 7631
mp 7570 7571 7632
intro 7633
mp 7381 7563 7634
intro 7635
intro 7636
mp 7416 1431 1431
intro 7638
intro 7639
mp 7418 1431 7640
intro 7641
dne 7642
mp 7416 7637 7643
intro 7644
intro 7572
intro 7646
mp 7418 1431 7647
intro 7648
dne 7649
mp 7398 7645 7650
intro 7651
mp 7419 7652 1431
mp 7562 1431 7653
intro 7654
gen 7655
mp 7421 7537 7656
intro 7657
dne 7658
mp 7384 1431 7659
intro 7660
gen 7661
mp 7289 7371 7662
intro 7663
dne 7664
intro 7665
mp 7245 1431 1431
intro 7667
intro 7668
mp 7247 1431 7669
intro 7670
dne 7671
mp 7245 7666 7672
intro 7673
mp 7239 1431 1431
intro 7675
intro 7676
mp 7247 1431 7677
intro 7678
dne 7679
mp 7239 7674 7680
intro 7681
mp 7248 1431 1431
intro 7683
intro 7684
mp 7250 1431 7685
intro 7686
dne 7687
mp 7248 7682 7688
intro 7689
mp 302 1431 1431
intro 7691
intro 7692
mp 7250 1431 7693
intro 7694
dne 7695
mp 302 7690 7696
intro 7697
mp 7251 7698 1431
mp 7283 1431 7699
intro 7700
gen 7701
mp 7253 7270 7702
intro 7703
dne 7704
gen 7705
gen 7706
gen 7707
gen 7708
mp 773 7236 7709
intro 7710
= 169 127
imp 7712 89
all 7713
imp 7714 89
imp 756 7412
imp 7715 7716
all 7717
all 7718
imp 7719 89
all 7720
imp 7721 89
imp 337 7722
all 7723
spec 7723 5 1431
mp 2385 7725 2452
intro 7726
= 169 618
imp 7728 89
all 7729
imp 7730 89
imp 7731 7716
all 7732
all 7733
imp 7734 89
all 7735
imp 7736 89
imp 480 7737
imp 7723 7738
all 7739
= 2 17
imp 7741 89
all 7742
imp 7743 89
imp 236 708
all 7745
all 7746
imp 7747 89
all 7748
imp 7749 89
imp 7744 7750
ind 7723
= 0 244
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 242 7757
imp 7758 89
imp 6212 7759
imp 236 7760
all 7761
all 7762
spec 7748 0 1431
= 169 17
imp 7765 89
all 7766
imp 7767 89
spec 181 5 1431
= 722 0
imp 7770 89
all 7771
imp 7772 89
imp 97 1442
imp 7773 7774
spec 2269 0 2270
spec 7775 5 7776
mp 236 7777 1431
spec 97 5 1431
mp 7744 7778 7779
mp 7768 7769 7780
intro 7781
dne 7782
intro 7783
intro 7784
gen 7785
gen 7786
mp 7763 7764 7787
intro 7788
intro 7789
mp 7751 7752 7790
mp 337 1431 1431
= 169 620
imp 7793 89
all 7794
imp 7795 89
imp 789 592
imp 7796 7797
all 7798
all 7799
imp 7800 89
all 7801
imp 7802 89
imp 6481 89
all 7804
imp 756 89
all 7806
imp 7807 89
= 780 244
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 242 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
all 7818
spec 393 252 1431
spec 7819 127 7820
spec 7808 5 7821
imp 6547 7486
imp 850 7823
all 7824
all 7825
imp 7826 89
all 7827
imp 7828 89
* 618 252
s 7830
= 169 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 17
= 5 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
imp 7595 7486
imp 740 7845
all 7846
all 7847
imp 7848 89
imp 7844 7849
imp 7850 89
imp 7851 89
all 7852
= 59 569
imp 7854 89
all 7855
imp 7856 89
imp 1329 7857
imp 302 7858
all 7859
* 620 569
s 7861
= 169 7862
imp 7863 89
all 7864
imp 7865 89
* 1 7862
+ 7867 17
= 5 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7866 7873
imp 7874 89
= 569 782
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 779 7880
imp 7881 89
= 112 782
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 779 7887
imp 7888 89
imp 7882 7889
imp 1045 7890
all 7891
all 7892
imp 7893 89
imp 7875 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 1329 7899
imp 7860 7900
imp 1259 7901
= 59 576
imp 7903 89
all 7904
imp 7905 89
imp 337 7906
imp 302 7907
all 7908
= 5 7067
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7066 7914
imp 7915 89
= 576 6540
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 6538 7921
imp 7922 89
= 112 6540
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 6538 7928
imp 7929 89
imp 7923 7930
imp 568 7931
all 7932
all 7933
imp 7934 89
imp 7916 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 1560 7940
imp 7909 7941
imp 1613 7942
all 7943
= 747 578
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 575 7949
imp 7950 89
imp 7951 592
imp 568 7952
all 7953
all 7954
imp 7955 89
imp 564 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 337 7961
imp 557 7962
imp 550 7963
all 7964
all 7965
spec 608 5 1431
spec 7966 112 7967
spec 7944 17 7968
spec 7902 1 7969
mp 417 7970 1431
imp 1660 7857
imp 302 7972
spec 7973 1 1431
mp 302 7974 1431
= 128 569
imp 7976 89
all 7977
imp 7978 89
imp 1805 108
imp 3191 7980
spec 125 1 1431
spec 124 112 7982
spec 7981 252 7983
mp 421 7984 1431
mp 7979 7985 1431
mp 1560 7975 7986
intro 7987
intro 7988
gen 7989
mp 428 7971 7990
= 1614 127
imp 7992 89
all 7993
imp 7994 89
imp 5565 108
imp 6687 7996
spec 124 569 7982
spec 7997 112 7998
* 618 576
s 8000
= 7 8001
imp 8002 89
all 8003
imp 8004 89
* 1 8001
+ 8006 5
= 747 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8005 8012
imp 8013 89
imp 8014 3202
= 8 780
imp 8016 89
all 8017
imp 8018 89
imp 789 8019
all 8020
= 8 1282
imp 8022 89
all 8023
imp 8024 89
imp 7055 8025
all 8026
all 8027
spec 613 569 1431
spec 8028 252 8029
spec 8021 17 8030
spec 8015 1 8031
mp 6481 8032 1431
mp 1660 7999 8033
mp 7995 8034 1431
mp 421 7991 8035
imp 6570 7889
imp 1978 8037
all 8038
all 8039
imp 8040 89
all 8041
imp 8042 89
spec 8041 1 1431
= 5 252
imp 8045 89
= 722 576
imp 8047 89
all 8048
imp 8049 89
= 569 7168
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 7167 8055
imp 8056 89
= 127 7168
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 7167 8062
imp 8063 89
imp 8057 8064
imp 8050 8065
= 252 6540
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 6538 8071
imp 8072 89
imp 7923 8073
imp 1198 8074
all 8075
spec 8076 5 1431
spec 8066 1 8077
mp 740 8078 1431
* 356 1282
s 8080
= 7 8081
imp 8082 89
all 8083
imp 8084 89
* 1 8081
+ 8086 5
= 1509 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8085 8092
imp 8093 89
imp 8094 8057
imp 8050 8095
imp 6594 7923
imp 1198 8097
all 8098
spec 8099 5 1431
spec 8096 1 8100
mp 740 8101 1431
mp 6547 8102 1431
mp 7595 8079 8103
intro 8104
= 25 569
imp 8106 89
all 8107
imp 8108 89
spec 6690 252 6691
spec 6697 252 6698
mp 850 8111 1431
mp 8109 8110 8112
mp 8046 8113 1431
mp 740 8105 8114
mp 7486 1431 8115
intro 8116
* 6 747
s 8118
= 169 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 17
= 127 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
subst 3944 5 252 1431 3952
* 846 780
s 8134
= 7 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 5
= 1282 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
* 1529 747
s 8149
= 7 8150
imp 8151 89
all 8152
imp 8153 89
* 1 8150
+ 8155 5
= 127 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
= 619 8135
imp 8164 89
all 8165
imp 8166 89
+ 8140 127
= 1282 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
* 1529 1282
s 8176
= 1330 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 252
= 1509 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
= 7 8177
imp 8191 89
all 8192
imp 8193 89
+ 8182 5
= 1509 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 5272
imp 8190 8203
* 2017 1509
s 8205
= 169 8206
imp 8207 89
all 8208
imp 8209 89
* 1 8206
+ 8211 17
= 1626 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8210 8217
imp 8218 89
= 7 8206
imp 8220 89
all 8221
imp 8222 89
+ 8211 5
= 1626 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8223 8229
imp 8230 89
imp 8231 104
imp 8219 8232
all 8233
* 356 1626
s 8235
= 169 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 17
= 1717 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
= 7 8236
imp 8250 89
all 8251
imp 8252 89
+ 8241 5
= 1717 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8253 8259
imp 8260 89
imp 8261 104
imp 8249 8262
all 8263
all 8264
= 3241 519
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 517 8270
imp 8271 89
= 3241 674
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 673 8277
imp 8278 89
imp 8279 104
imp 8272 8280
all 8281
all 8282
all 8283
spec 687 780 1431
spec 8284 747 8285
spec 8265 252 8286
spec 8234 112 8287
spec 8204 1 8288
mp 8175 8289 1431
mp 8148 8290 1431
subst 8163 112 1 8291 1431
intro 8292
* 6 1282
s 8294
= 169 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 17
= 1509 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
= 1 569
refl 252
law 8310
subst 8309 252 5 8133 8311
subst 8308 5 252 8312 1431
mp 8148 8293 8313
subst 8132 252 5 8133 8314
mp 7486 1431 8315
intro 8316
mp 8046 8117 8317
intro 8318
dne 8319
intro 8320
intro 8321
gen 8322
gen 8323
mp 7826 8044 8324
intro 8325
intro 8326
mp 7848 1431 1431
intro 8328
intro 8329
mp 7850 1431 8330
intro 8331
dne 8332
mp 7848 8327 8333
intro 8334
mp 7844 1431 1431
intro 8336
intro 8337
mp 7850 1431 8338
intro 8339
dne 8340
mp 7844 8335 8341
intro 8342
mp 7851 8343 1431
mp 8043 1431 8344
intro 8345
gen 8346
mp 7853 8036 8347
intro 8348
dne 8349
mp 7829 1431 8350
intro 8351
gen 8352
mp 7805 7822 8353
intro 8354
dne 8355
mp 7803 1431 8356
intro 8357
gen 8358
mp 7721 7792 8359
intro 8360
dne 8361
intro 8362
= 25 168
imp 8364 89
all 8365
imp 8366 89
imp 186 108
imp 8367 8368
spec 124 193 7982
spec 8369 17 8370
spec 102 1 1431
mp 102 8371 8372
mp 480 8373 1431
mp 337 8363 8374
intro 8375
intro 8376
gen 8377
mp 7740 7791 8378
mp 7724 7727 8379
intro 8380
intro 8381
intro 8382
gen 8383
gen 8384
gen 8385
gen 8386
mp 721 7711 8387
intro 8388
+ 527 5
= 8390 252
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 673 8395
imp 8396 89
+ 527 17
= 8398 252
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 517 8403
imp 8404 89
= 722 7831
imp 8406 89
all 8407
imp 8408 89
* 7831 1
+ 8410 112
= 8411 569
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8409 8416
imp 8417 89
= 7 7831
imp 8419 89
all 8420
imp 8421 89
+ 8410 5
= 8423 569
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8430 5170
imp 8418 8431
* 7862 1
+ 8433 17
= 8434 576
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 7866 8439
imp 8440 89
= 7 7862
imp 8442 89
all 8443
imp 8444 89
+ 8433 5
= 8446 576
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8445 8451
imp 8452 89
imp 8453 104
imp 8441 8454
all 8455
= 644 747
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 643 8461
imp 8462 89
= 362 747
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 360 8468
imp 8469 89
imp 8470 104
imp 8463 8471
all 8472
all 8473
spec 663 127 1431
spec 8474 237 8475
spec 8456 5 8476
spec 8432 1 8477
+ 7836 5
= 569 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8422 8484
imp 8485 89
imp 8486 8430
* 571 1
+ 8488 5
= 8489 576
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 575 8494
imp 8495 89
imp 585 8496
all 8497
= 747 244
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 242 8503
imp 8504 89
= 376 747
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 242 8510
imp 8511 89
imp 8505 8512
all 8513
all 8514
spec 668 127 1431
spec 8515 112 8516
spec 8498 17 8517
spec 8487 5 8518
mp 526 8519 1431
mp 8405 8478 8520
spec 8487 1 8518
mp 681 8522 1431
mp 8397 8521 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
gen 8529
gen 8530
mp 688 8389 8531
intro 8532
mp 242 1431 1431
intro 8534
intro 8535
mp 250 1431 8536
intro 8537
dne 8538
mp 242 1431 8539
mp 248 1431 1431
intro 8541
intro 8542
mp 250 1431 8543
intro 8544
dne 8545
spec 8400 1 1431
* 485 5
+ 8548 17
= 8549 1
= 1 252
refl 127
law 8552
subst 8551 127 244 1431 8553
= 8549 42
= 527 518
spec 66 238 1431
spec 8556 1 8557
refl 376
law 8559
subst 8555 375 243 8558 8560
subst 8550 244 127 8554 8561
mp 377 8547 8562
intro 8563
mp 8402 1431 8564
intro 8565
gen 8566
mp 247 8546 8567
intro 8568
dne 8569
mp 380 8540 8570
intro 8571
intro 8572
gen 8573
gen 8574
gen 8575
gen 8576
mp 669 8533 8577
intro 8578
imp 630 89
all 8580
+ 625 17
= 626 8582
= 3015 4843
= 127 112
imp 8584 8585
= 4823 13
= 252 5
imp 8587 8588
all 8589
spec 46 112 1431
spec 8590 17 8591
spec 8586 625 8592
+ 5375 127
= 8594 1
= 569 1
* 620 1
+ 8597 112
+ 5375 112
= 8598 8599
imp 337 5170
imp 121 8601
spec 214 5 1431
spec 8602 1 8603
= 722 620
imp 8605 89
all 8606
imp 8607 89
= 619 846
imp 8609 89
all 8610
imp 8611 89
+ 1049 112
= 8613 569
+ 8597 127
= 8615 569
imp 8616 204
imp 8614 8617
imp 8612 8618
= 1330 1529
imp 8620 89
all 8621
imp 8622 89
+ 1202 127
= 8624 576
* 846 1
+ 8626 252
= 8627 576
imp 8628 204
imp 8625 8629
imp 8623 8630
all 8631
= 1561 2017
imp 8633 89
all 8634
imp 8635 89
+ 1530 252
= 8637 747
* 1529 1
+ 8639 17
= 8640 747
imp 8641 204
imp 8638 8642
imp 8636 8643
all 8644
all 8645
= 619 2088
imp 8647 89
all 8648
imp 8649 89
+ 2140 112
= 8651 780
* 2017 1
+ 8653 17
= 8654 780
imp 8655 204
imp 8652 8656
imp 8650 8657
all 8658
all 8659
all 8660
= 626 1282
= 629 1282
imp 8663 204
imp 8662 8664
imp 624 8665
all 8666
all 8667
all 8668
all 8669
spec 638 252 1431
spec 8670 127 8671
spec 8661 17 8672
spec 8646 112 8673
spec 8632 1 8674
spec 8619 5 8675
mp 8608 8676 1431
mp 630 8677 1431
mp 627 8678 1431
mp 108 8604 8679
= 1330 846
imp 8681 89
all 8682
imp 8683 89
= 8594 569
= 8598 569
imp 8686 337
imp 8685 8687
imp 8684 8688
= 1561 1529
imp 8690 89
all 8691
imp 8692 89
+ 1202 252
= 8694 576
+ 8626 127
= 8696 576
imp 8697 204
imp 8695 8698
imp 8693 8699
all 8700
= 1661 2017
imp 8702 89
all 8703
imp 8704 89
+ 1530 569
= 8706 747
imp 8707 8642
imp 8705 8708
all 8709
all 8710
spec 8661 112 8672
spec 8711 17 8712
spec 8701 5 8713
spec 8689 1 8714
mp 624 8715 1431
mp 627 8716 1431
mp 630 8717 1431
mp 204 8680 8718
subst 3944 5 1 8719 3952
subst 1828 1 5 8720 1877
refl 8582
law 8722
subst 8600 5 1 8721 8723
= 1 8613
refl 629
law 8726
subst 8725 629 252 1431 8727
subst 8596 629 8582 8724 8728
subst 8595 252 8582 8729 1431
mp 8583 8593 8730
mp 5271 1431 8731
intro 8732
gen 8733
mp 8581 1431 8734
intro 8735
dne 8736
mp 37 1431 8737
intro 8738
gen 8739
mp 647 1431 8740
intro 8741
dne 8742
intro 8743
mp 655 1431 1431
intro 8745
intro 8746
mp 657 1431 8747
intro 8748
dne 8749
mp 655 8744 8750
intro 8751
mp 360 1431 1431
intro 8753
intro 8754
mp 657 1431 8755
intro 8756
dne 8757
mp 360 8752 8758
intro 8759
mp 658 8760 1431
intro 8761
mp 648 1431 1431
intro 8763
intro 8764
mp 650 1431 8765
intro 8766
dne 8767
mp 648 8762 8768
intro 8769
mp 643 1431 1431
intro 8771
intro 8772
mp 650 1431 8773
intro 8774
dne 8775
mp 643 8770 8776
intro 8777
mp 651 8778 1431
intro 8779
intro 8780
gen 8781
gen 8782
gen 8783
gen 8784
mp 664 8579 8785
intro 8786
s 8594
+ 8788 1
= 8789 8594
imp 8790 89
all 8791
imp 8792 89
spec 181 626 1431
+ 8613 1
= 8795 8594
imp 8796 89
all 8797
imp 8798 89
= 8789 8613
imp 8800 89
all 8801
imp 8802 89
+ 5720 252
s 8804
+ 8805 1
+ 3062 127
= 8806 8807
imp 8808 89
all 8809
imp 8810 89
+ 8807 1
= 8812 5
imp 8813 89
all 8814
imp 8815 89
= 8806 5
imp 8817 89
all 8818
imp 8819 89
imp 8816 8820
imp 8811 8821
* 1529 127
+ 8823 569
s 8824
+ 8825 1
= 8826 17
imp 8827 89
all 8828
imp 8829 89
= 8826 5
imp 8831 89
all 8832
imp 8833 89
imp 108 8834
imp 8830 8835
all 8836
s 626
spec 125 8838 1431
spec 8837 629 8839
spec 8822 626 8840
+ 5375 620
+ 8842 1
= 8843 8613
imp 8844 89
all 8845
imp 8846 89
= 8789 8842
imp 8848 89
all 8849
imp 8850 89
+ 5720 846
= 8806 8852
imp 8853 89
all 8854
imp 8855 89
+ 8852 1
= 8857 5
imp 8858 89
all 8859
imp 8860 89
imp 8861 8820
imp 8856 8862
+ 625 618
spec 8837 8864 8839
spec 8863 629 8865
+ 5375 618
+ 8867 1
= 8868 8842
imp 8869 89
all 8870
imp 8871 89
= 8789 8867
imp 8873 89
all 8874
imp 8875 89
+ 5720 620
= 8806 8877
imp 8878 89
all 8879
imp 8880 89
+ 8877 1
= 8882 5
imp 8883 89
all 8884
imp 8885 89
imp 8886 8820
imp 8881 8887
+ 625 356
spec 8837 8889 8839
spec 8888 8864 8890
= 8838 8889
= 8788 1
imp 8893 8820
spec 110 8838 1431
spec 8894 8889 8895
= 1 8867
addS 625 112
law 8898
refl 8889
law 8900
subst 8897 8889 8838 8899 8901
mp 8892 8896 8902
mp 8876 8891 8903
+ 5375 1
= 8905 5375
imp 8906 89
all 8907
imp 8908 89
+ 5720 1
= 8910 5720
imp 8911 89
all 8912
imp 8913 89
+ 5720 5
= 8882 8915
imp 8916 89
all 8917
imp 8918 89
imp 1600 8919
imp 8914 8920
+ 8823 1
= 8922 8823
imp 8923 89
all 8924
imp 8925 89
+ 8823 17
+ 8927 1
+ 8823 5
= 8928 8929
imp 8930 89
all 8931
imp 8932 89
imp 108 8933
imp 8926 8934
all 8935
+ 6868 1
= 8937 112
imp 8938 89
all 8939
imp 8940 89
+ 6868 17
+ 8942 1
= 8943 135
imp 8944 89
all 8945
imp 8946 89
imp 108 8947
imp 8941 8948
all 8949
all 8950
spec 144 625 1431
spec 8951 625 8952
spec 8936 356 8953
spec 8921 618 8954
spec 92 625 1431
mp 8909 8955 8956
mp 624 8957 1431
mp 8872 8904 8958
mp 8851 8866 8959
+ 1049 1
= 8961 8613
imp 8962 89
all 8963
imp 8964 89
= 8843 1049
imp 8966 89
all 8967
imp 8968 89
= 8857 3062
imp 8970 89
all 8971
imp 8972 89
= 3063 5
imp 8974 89
all 8975
imp 8976 89
imp 8977 8861
imp 8973 8978
+ 8823 1529
+ 8980 1
= 8981 17
imp 8982 89
all 8983
imp 8984 89
= 8981 5
imp 8986 89
all 8987
imp 8988 89
imp 108 8989
imp 8985 8990
all 8991
spec 125 8864 1431
spec 8992 628 8993
spec 8979 629 8994
* 620 168
+ 8996 1
= 8997 1049
imp 8998 89
all 8999
imp 9000 89
= 8843 8996
imp 9002 89
all 9003
imp 9004 89
* 846 356
= 8857 9006
imp 9007 89
all 9008
imp 9009 89
+ 9006 1
= 9011 5
imp 9012 89
all 9013
imp 9014 89
imp 9015 8861
imp 9010 9016
* 618 6
spec 8992 9018 8993
spec 9017 628 9019
= 8864 9018
= 8842 1
imp 9022 8861
spec 110 8864 1431
spec 9023 9018 9024
= 1 8996
mulS 618 5
law 9027
refl 9018
law 9029
subst 9026 9018 8864 9028 9030
mp 9021 9025 9031
mp 9005 9020 9032
= 9011 1202
imp 9034 89
all 9035
imp 9036 89
imp 1442 9037
imp 5719 9038
= 1661 1529
imp 9040 89
all 9041
imp 9042 89
= 3073 1530
imp 9044 89
all 9045
imp 9046 89
imp 108 9047
imp 9043 9048
all 9049
= 3203 112
imp 9051 89
all 9052
imp 9053 89
* 2017 17
+ 9055 1
= 9056 148
imp 9057 89
all 9058
imp 9059 89
imp 108 9060
imp 9054 9061
all 9062
all 9063
spec 157 618 1431
spec 9064 618 9065
spec 9050 6 9066
spec 9039 1 9067
mp 2060 9068 5753
mp 186 9069 1431
mp 9001 9033 9070
mp 8969 8995 9071
= 629 629
spec 8963 17 1431
mp 9073 9074 8727
intro 9075
mp 8965 9072 9076
mp 8847 8960 9077
mp 8803 8841 9078
= 629 626
= 8613 1
imp 9081 8816
spec 110 629 1431
spec 9082 626 9083
= 1 8594
refl 626
law 9086
subst 9085 626 252 1431 9087
subst 9081 252 626 9088 1431
mp 9080 9084 9089
mp 8799 9079 9090
mp 8793 8794 9091
intro 9092
imp 204 89
spec 616 1 1431
spec 615 5 9095
mp 9094 9096 1431
mp 186 9093 9097
intro 9098
dne 9099
intro 9100
intro 9101
intro 9102
gen 9103
gen 9104
gen 9105
gen 9106
gen 9107
gen 9108
mp 639 8787 9109
intro 9110
imp 1828 89
spec 210 1 1431
spec 209 5 9113
imp 345 337
spec 206 5 1431
spec 9115 1 9116
mp 200 9117 1431
mp 204 9114 9118
imp 5170 121
spec 110 5 1431
spec 9120 1 9121
subst 1828 1 5 1431 1877
mp 104 9122 9123
mp 108 1431 9124
intro 9125
mp 9112 9119 9126
intro 9127
gen 9128
gen 9129
mp 617 9111 9130
intro 9131
+ 5 243
= 9133 127
spec 3189 243 1431
* 5 485
+ 17 9136
= 9137 1
spec 2308 243 2309
subst 9138 244 127 8554 9139
mp 9134 9135 9140
intro 9141
mp 3191 1431 9142
intro 9143
gen 9144
mp 247 8546 9145
intro 9146
dne 9147
intro 9148
gen 9149
gen 9150
gen 9151
gen 9152
mp 614 9132 9153
intro 9154
= 7 127
imp 9156 89
all 9157
imp 9158 89
* 6 252
s 9160
* 9161 1
* 7831 17
s 9163
= 9162 9164
imp 9165 89
all 9166
imp 9167 89
imp 9159 9168
all 9169
imp 9170 89
all 9171
imp 204 425
imp 302 9173
all 9174
* 6 569
s 9176
* 9177 1
* 6468 17
s 9179
= 9178 9180
imp 9181 89
all 9182
imp 9183 89
imp 480 9184
all 9185
imp 9186 89
all 9187
imp 9188 89
imp 9175 9189
imp 417 9190
spec 499 17 1431
spec 9191 5 9192
mp 550 9193 1431
mp 557 9194 1431
+ 7836 112
= 5 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 8409 9201
imp 9202 89
imp 756 7486
imp 740 9204
all 9205
all 9206
imp 9207 89
imp 9203 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
s 8548
* 484 252
+ 9215 17
* 9214 9216
+ 252 9217
= 9218 519
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 517 9223
imp 9224 89
* 7862 112
s 9226
* 7861 576
+ 9228 127
* 9227 9229
+ 576 9230
= 9231 578
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 575 9236
imp 9237 89
imp 585 9238
imp 568 9239
all 9240
all 9241
imp 9242 89
imp 9225 9243
imp 9244 89
s 375
* 237 127
+ 9247 5
* 9246 9248
+ 127 9249
spec 9211 9250 1431
= 25 484
imp 9252 89
all 9253
imp 9254 89
imp 121 6696
spec 175 5 1431
spec 9256 237 9257
= 128 484
imp 9259 89
all 9260
imp 9261 89
= 25 127
imp 9263 89
all 9264
imp 9265 89
= 113 252
imp 9267 89
all 9268
imp 9269 89
imp 1805 121
imp 9270 9271
spec 3550 112 3551
spec 9272 237 9273
mp 9266 9274 1431
+ 2364 1
= 9276 484
imp 9277 89
all 9278
imp 9279 89
= 128 2364
imp 9281 89
all 9282
imp 9283 89
* 51 252
= 1273 9285
imp 9286 89
all 9287
imp 9288 89
+ 9285 1
= 9290 5
imp 9291 89
all 9292
imp 9293 89
imp 9294 1805
imp 9289 9295
= 1493 17
imp 9297 89
all 9298
imp 9299 89
imp 108 3357
imp 9300 9301
all 9302
spec 125 112 1431
spec 9303 2284 9304
spec 9296 237 9305
= 112 2284
imp 5272 1805
spec 110 112 1431
spec 9308 2284 9309
= 1 2364
spec 56 112 1431
refl 2284
law 9313
subst 9311 2284 112 9312 9314
mp 9307 9310 9315
mp 9284 9306 9316
= 128 127
imp 9318 89
all 9319
imp 9320 89
= 289 356
imp 9322 89
all 9323
imp 9324 89
= 289 618
imp 9326 89
all 9327
imp 9328 89
= 9290 625
imp 9330 89
all 9331
imp 9332 89
imp 1805 9333
imp 9329 9334
= 289 620
imp 9336 89
all 9337
imp 9338 89
+ 2273 1
= 9340 1049
imp 9341 89
all 9342
imp 9343 89
imp 108 9344
imp 9339 9345
all 9346
= 9340 148
imp 9348 89
all 9349
imp 9350 89
imp 108 9351
imp 550 9352
all 9353
all 9354
spec 157 51 1431
spec 9355 168 9356
spec 9347 112 9357
spec 9335 112 9358
spec 293 17 1431
mp 9325 9359 9360
spec 92 112 1431
mp 9321 9361 9362
mp 9280 9317 9363
mp 9262 9275 9364
mp 9255 9258 9365
mp 517 1431 9366
* 1 9248
+ 9368 127
* 9369 238
+ 9370 5
= 9250 9371
spec 9220 9369 1431
s 527
* 9374 9216
+ 252 9375
* 1 9216
+ 9377 252
* 9378 485
+ 9379 17
= 9376 9380
s 8410
* 7830 569
+ 9383 5
* 9382 9384
+ 569 9385
* 1 9384
+ 9387 569
* 9388 7831
+ 9389 5
= 9386 9390
all 9391
s 8433
* 7861 17
+ 9394 5
* 9393 9395
+ 17 9396
* 1 9395
+ 9398 17
* 9399 7862
+ 9400 5
= 9397 9401
all 9402
all 9403
spec 512 237 1431
spec 9404 127 9405
spec 9392 5 9406
spec 9381 1 9407
mp 9372 9373 9408
intro 9409
mp 9222 9367 9410
intro 9411
mp 9225 1431 9412
= 8488 9230
imp 9414 89
all 9415
imp 9416 89
* 7030 1
= 9418 5
imp 9419 89
all 9420
imp 9421 89
+ 747 5
= 9423 7067
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 7066 9428
imp 9429 89
imp 9422 9430
imp 7074 9431
+ 9383 112
* 9164 9433
= 169 7076
imp 9435 89
all 9436
imp 9437 89
+ 7081 17
= 780 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9438 9444
imp 9445 89
* 7076 1
= 9447 5
imp 9448 89
all 9449
imp 9450 89
+ 780 5
= 9452 9439
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9438 9457
imp 9458 89
imp 9451 9459
imp 9446 9460
all 9461
= 169 7603
imp 9463 89
all 9464
imp 9465 89
+ 7608 17
= 1282 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
* 7603 1
= 9475 5
imp 9476 89
all 9477
imp 9478 89
+ 1282 5
= 9480 9467
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9466 9485
imp 9486 89
imp 9479 9487
imp 9474 9488
all 9489
all 9490
= 1509 519
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 517 9496
imp 9497 89
+ 1509 5
= 9499 519
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 517 9504
imp 9505 89
imp 531 9506
imp 9498 9507
all 9508
all 9509
all 9510
spec 545 569 1431
spec 9511 252 9512
spec 9491 5 9513
spec 9462 1 9514
spec 9432 9434 9515
mp 585 9516 1431
= 8488 9227
imp 9518 89
all 9519
imp 9520 89
* 846 576
s 9522
* 9523 127
s 9524
= 9418 9525
imp 9526 89
all 9527
imp 9528 89
* 9525 5
= 9418 9530
imp 9531 89
all 9532
imp 9533 89
imp 9529 9534
= 9447 17
imp 9536 89
all 9537
imp 9538 89
= 9447 69
imp 9540 89
all 9541
imp 9542 89
imp 9539 9543
all 9544
spec 322 9161 1431
spec 9545 9164 9546
spec 9535 9433 9547
* 6 576
s 9549
* 9550 1
= 9551 9525
imp 9552 89
all 9553
imp 9554 89
imp 3362 9555
spec 9556 5 1431
mp 568 9557 1431
mp 9521 9548 9558
mp 9417 9517 9559
intro 9560
intro 9561
gen 9562
gen 9563
mp 9242 9413 9564
intro 9565
mp 9245 9251 9566
intro 9567
mp 9213 1431 9568
intro 9569
gen 9570
mp 9172 9195 9571
intro 9572
dne 9573
intro 9574
intro 9575
intro 9576
gen 9577
gen 9578
gen 9579
gen 9580
mp 609 9155 9581
intro 9582
mp 517 1431 1431
intro 9584
intro 9585
mp 525 1431 9586
intro 9587
dne 9588
mp 517 1431 9589
mp 523 1431 1431
intro 9591
intro 9592
mp 525 1431 9593
intro 9594
dne 9595
+ 569 17
= 9597 9196
imp 9598 89
all 9599
imp 9600 89
= 8410 17
imp 9602 89
all 9603
+ 576 112
+ 7867 127
= 9605 9606
imp 9607 89
all 9608
imp 9609 89
* 8 7831
+ 9611 112
= 9597 9612
spec 9608 8 1431
* 18 7862
+ 9615 127
= 4843 9616
* 5 7831
+ 9618 112
= 1 576
refl 569
law 9621
subst 9620 569 9619 1431 9622
* 17 7862
+ 9624 127
+ 9625 1
= 9626 9616
* 7862 5
= 1 9628
refl 8410
law 9630
subst 9629 8410 17 1431 9631
subst 5275 17 8410 9632 5283
+ 9625 9628
= 9634 1
* 127 252
* 1 9636
* 5 9636
+ 253 112
+ 9638 9639
+ 5 9640
+ 2461 9641
+ 9637 9642
+ 1 9643
= 1 9616
= 9616 1
+ 9638 253
+ 5 9647
+ 2461 9648
+ 9637 9649
+ 1 9650
+ 9651 112
* 252 569
* 5 9653
* 17 9653
+ 9655 5273
+ 17 9656
+ 971 9657
+ 9654 9658
+ 5 9659
+ 9660 127
= 9661 1
+ 9650 112
+ 1 9663
+ 9659 127
+ 5 9665
= 9666 8
= 9665 1
+ 9649 112
+ 9637 9669
+ 9658 127
+ 9654 9671
+ 9654 1
= 9672 9673
= 9671 1
+ 9648 112
+ 2461 9676
+ 9657 127
+ 971 9678
+ 971 1
= 9679 9680
= 9678 1
+ 9647 112
+ 5 9683
+ 9656 127
+ 17 9685
= 9686 25
+ 9656 1
+ 5273 1
+ 9655 9689
= 9688 9690
* 569 576
* 112 9692
+ 9693 5
+ 9694 1
+ 9693 8
= 9695 9696
all 9697
spec 23 9638 1431
spec 9698 253 9699
spec 9691 112 9700
refl 9684
law 9702
subst 9687 9683 9640 9701 9703
+ 9657 1
+ 17 9688
= 9705 9706
+ 112 8
= 159 9708
all 9709
spec 23 5 1431
spec 9710 9647 9711
spec 9707 112 9712
subst 9682 9684 9641 9704 9713
refl 9677
law 9715
subst 9681 9676 9641 9714 9716
+ 9658 1
+ 971 9705
= 9718 9719
* 17 576
+ 9721 5
+ 9722 1
+ 9721 8
= 9723 9724
all 9725
spec 23 2461 1431
spec 9726 9648 9727
spec 9720 112 9728
subst 9675 9677 9642 9717 9729
refl 9670
law 9731
subst 9674 9669 9642 9730 9732
+ 9659 1
+ 9654 9718
= 9734 9735
* 17 9692
+ 9737 5
+ 9738 1
+ 9737 8
= 9739 9740
all 9741
spec 23 9637 1431
spec 9742 9649 9743
spec 9736 112 9744
subst 9668 9670 9643 9733 9745
refl 9664
law 9747
subst 9667 9663 9643 9746 9748
+ 9660 1
+ 5 9734
= 9750 9751
spec 23 1 1431
spec 22 9650 9753
spec 9752 112 9754
subst 9662 9664 9644 9749 9755
= 9616 3015
= 9615 1
+ 9636 252
+ 51 9759
* 13 9760
+ 5 17
+ 9653 569
+ 51 9763
* 9762 9764
= 9765 1
+ 9637 2461
+ 1 9767
+ 9768 9648
+ 9654 971
+ 5 9770
+ 9771 9657
= 9772 1
+ 9767 9648
+ 1 9774
+ 9770 9657
+ 5 9776
= 9777 8
+ 9770 1
+ 9654 9680
= 9779 9780
spec 9742 2461 9743
spec 9781 9648 9782
refl 9775
law 9784
subst 9778 9774 9650 9783 9785
+ 9771 1
+ 5 9779
= 9787 9788
spec 22 9767 9753
spec 9789 9648 9790
subst 9773 9775 9651 9786 9791
* 1 9760
* 5 9760
+ 9793 9794
* 5 9764
* 17 9764
+ 9796 9797
= 9798 1
+ 9768 9794
+ 9771 9797
= 9801 9787
= 9797 1
* 5 51
* 5 9759
+ 9804 9805
* 17 51
* 17 9763
+ 9807 9808
= 9809 1
+ 5 9805
+ 17 9808
= 9812 25
+ 9653 1
* 17 9814
+ 9655 70
= 9815 9816
* 112 8
+ 148 311
= 9818 9819
all 9820
spec 74 5 1431
spec 9821 9636 9822
spec 9817 252 9823
refl 9811
law 9825
subst 9813 9805 9647 9824 9826
+ 1 9808
= 9809 9828
refl 9806
law 9830
subst 9829 9804 5 4558 9831
subst 9810 9811 9648 9827 9832
* 17 289
+ 9807 70
= 9834 9835
spec 9821 51 9822
spec 9836 9759 9837
subst 9803 9806 9648 9833 9838
refl 9800
law 9840
subst 9802 9794 9648 9839 9841
+ 1 9797
= 9798 9843
= 9796 1
* 1 9759
+ 52 9846
* 5 9763
+ 9804 9848
= 9849 1
+ 1 9846
+ 5 9848
= 9852 8
* 5 9814
+ 9654 59
= 9854 9855
spec 74 1 1431
spec 73 9636 9857
spec 9856 252 9858
refl 9851
law 9860
subst 9853 9846 9767 9859 9861
+ 1 9848
= 9849 9863
spec 53 1 1431
refl 9847
law 9866
subst 9864 52 1 9865 9867
subst 9850 9851 9768 9862 9868
* 5 289
+ 9804 59
= 9870 9871
spec 73 51 9857
spec 9872 9759 9873
subst 9845 9847 9768 9869 9874
refl 9795
law 9876
subst 9844 9793 9768 9875 9877
subst 9799 9800 9769 9842 9878
* 9762 1
+ 59 70
= 9880 9881
spec 80 1 1431
spec 79 5 9883
spec 9882 9760 9884
subst 9766 9795 9769 9879 9885
subst 9766 9769 9651 9792 9886
* 13 7831
* 9762 7862
= 9889 9880
= 7862 1
+ 9759 51
+ 9763 51
= 9893 1
+ 51 252
+ 9636 9895
+ 9653 289
+ 51 9814
= 9897 9898
+ 9692 8
+ 9692 1
+ 5 9901
= 9900 9902
all 9903
spec 34 9636 1431
spec 9904 51 9905
spec 9899 252 9906
+ 9636 4881
+ 569 51
+ 9653 9909
= 9910 9814
+ 1 569
= 1493 9912
spec 15 252 1431
spec 9913 51 9914
refl 9908
law 9916
subst 9911 4881 9895 9915 9917
+ 9763 1
+ 9653 1493
= 9919 9920
+ 9692 5
+ 9922 1
= 9923 9900
all 9924
spec 23 9636 1431
spec 9925 252 9926
spec 9921 51 9927
subst 9894 9908 9896 9918 9928
subst 9894 9896 9760 9907 9929
s 9759
= 1 9893
+ 9759 0
s 9933
+ 9763 0
s 9935
= 9936 193
add0 9759
law 9938
refl 9934
law 9940
subst 9937 9933 9759 9939 9941
addS 9759 0
law 9943
subst 9894 9934 9931 9942 9944
refl 9892
law 9946
subst 9932 9892 9931 9945 9947
= 7862 193
= 7861 1
* 2982 252
* 9895 569
= 9952 1
+ 252 9636
spec 9913 9636 9914
+ 9285 9636
* 51 569
+ 9957 9653
+ 1 9653
= 9958 9959
spec 56 252 1431
refl 9956
law 9962
subst 9960 9285 252 9961 9963
* 9895 1
+ 55 2460
= 9965 9966
spec 3006 127 3007
spec 9967 252 9968
subst 9953 9956 9954 9964 9969
subst 9953 9954 9759 9955 9970
= 7861 4626
= 620 1
= 1 4881
= 4881 1
= 4483 193
add0 127
law 9977
refl 3025
law 9979
subst 9976 3024 127 9978 9980
addS 127 0
law 9982
subst 9975 3025 618 9981 9983
refl 3019
law 9985
subst 9974 3019 618 9984 9986
subst 9973 3019 2982 4884 9987
refl 7830
law 9989
subst 9972 618 2982 9988 9990
subst 9950 9951 9759 9971 9991
refl 7831
law 9993
subst 9949 7830 9759 9992 9994
subst 9891 9931 9892 9948 9995
subst 9891 9892 9760 9930 9996
refl 9888
law 9998
subst 9890 7831 9760 9997 9999
= 9615 7867
spec 2308 1 2309
refl 9611
law 10003
subst 10001 8 13 10002 10004
subst 9758 9888 9761 10000 10005
subst 9758 9761 9651 9887 10006
refl 9612
law 10008
subst 9757 9611 9651 10007 10009
subst 9646 9652 9644 9756 10010
subst 9645 9612 9644 10011 10009
+ 9641 9768
+ 5273 127
+ 9655 10014
+ 17 10015
+ 10016 9771
= 10017 1
+ 2461 9640
+ 9637 10019
+ 1 10020
+ 5 10021
+ 971 10015
+ 9654 10023
+ 5 10024
+ 17 10025
= 10026 1
+ 5 10020
+ 1 10028
+ 17 10024
+ 5 10030
= 10031 8
= 10030 1
+ 5 10019
+ 9637 10034
+ 17 10023
+ 9654 10036
= 10037 9673
+ 17 9680
+ 971 25
= 10039 10040
+ 5 113
= 9708 10042
all 10043
spec 34 5 1431
spec 10044 2461 10045
spec 10041 9640 10046
refl 10035
law 10048
subst 10038 10034 9642 10047 10049
+ 17 9673
+ 9654 25
= 10051 10052
spec 10044 9637 10045
spec 10053 10019 10054
subst 10033 10035 9643 10050 10055
refl 10029
law 10057
subst 10032 10028 9643 10056 10058
spec 10044 1 10045
spec 32 10020 10060
subst 10027 10029 9644 10059 10061
+ 9640 9768
+ 5 10063
+ 10015 9771
+ 17 10065
= 10066 25
= 10065 1
+ 2461 9639
+ 9637 10069
+ 1 10070
+ 9638 10071
+ 971 10014
+ 9654 10073
+ 5 10074
+ 9655 10075
= 10076 1
+ 9638 10070
+ 1 10078
+ 9655 10074
+ 5 10080
= 10081 8
= 10080 1
+ 9638 10069
+ 9637 10084
+ 9655 10073
+ 9654 10086
= 10087 9673
+ 9655 9680
+ 9655 1
+ 971 10090
= 10089 10091
+ 9693 1
+ 5 10093
= 9696 10094
all 10095
spec 34 9638 1431
spec 10096 2461 10097
spec 10092 9639 10098
refl 10085
law 10100
subst 10088 10084 10019 10099 10101
+ 9655 9673
+ 9654 10090
= 10103 10104
spec 10096 9637 10097
spec 10105 10069 10106
subst 10083 10085 10020 10102 10107
refl 10079
law 10109
subst 10082 10078 10020 10108 10110
+ 9655 8
+ 5 10090
= 10112 10113
spec 10096 1 10097
spec 10114 10070 10115
subst 10077 10079 10021 10111 10116
+ 9639 9768
+ 9638 10118
+ 10014 9771
+ 9655 10120
= 10121 10090
= 10120 1
+ 2461 112
+ 9637 10124
+ 1 10125
+ 253 10126
+ 971 127
+ 9654 10128
+ 5 10129
+ 5273 10130
= 10131 1
+ 253 10125
+ 1 10133
+ 5273 10129
+ 5 10135
= 10136 8
= 10135 1
+ 253 10124
+ 9637 10139
+ 5273 10128
+ 9654 10141
= 10142 9673
+ 5273 9680
+ 971 9689
= 10144 10145
+ 6099 8
+ 6099 1
+ 5 10148
= 10147 10149
all 10150
spec 34 253 1431
spec 10151 2461 10152
spec 10146 112 10153
refl 10140
law 10155
subst 10143 10139 10069 10154 10156
+ 5273 9673
+ 9654 9689
= 10158 10159
spec 10151 9637 10152
spec 10160 10124 10161
subst 10138 10140 10070 10157 10162
refl 10134
law 10164
subst 10137 10133 10070 10163 10165
+ 5273 8
+ 5 9689
= 10167 10168
spec 10151 1 10152
spec 10169 10125 10170
subst 10132 10134 10071 10166 10171
+ 112 9768
+ 253 10173
+ 127 9771
+ 5273 10175
= 10176 9689
= 10175 1
+ 112 9767
+ 1 10179
+ 127 9770
+ 5 10181
= 10182 8
= 10181 1
+ 112 2461
+ 9637 10185
+ 127 971
+ 9654 10187
= 10188 9673
spec 3016 2461 3017
refl 10186
law 10191
subst 10189 10185 10124 10190 10192
+ 127 9673
+ 9654 128
= 10194 10195
+ 252 8
+ 5 1273
= 10197 10198
all 10199
spec 34 112 1431
spec 10200 9637 10201
spec 10196 2461 10202
subst 10184 10186 10125 10193 10203
refl 10180
law 10205
subst 10183 10179 10125 10204 10206
spec 10200 1 10201
spec 4875 9767 10208
subst 10178 10180 10126 10207 10209
refl 10174
law 10211
subst 10177 10173 10126 10210 10212
+ 10014 1
+ 5273 128
= 10214 10215
+ 6099 5
+ 10217 1
= 10218 10147
all 10219
spec 23 253 1431
spec 10220 112 10221
spec 10216 9768 10222
subst 10123 10174 10127 10213 10223
subst 10123 10127 10071 10172 10224
refl 10119
law 10226
subst 10122 10118 10071 10225 10227
+ 10015 1
+ 9655 10214
= 10229 10230
spec 9698 9639 9699
spec 10231 9768 10232
subst 10068 10119 10072 10228 10233
subst 10068 10072 10021 10117 10234
refl 10064
law 10236
subst 10067 10063 10021 10235 10237
+ 10016 1
+ 17 10229
= 10239 10240
spec 9710 9640 9711
spec 10241 9768 10242
subst 10018 10064 10022 10238 10243
subst 10018 10022 9644 10062 10244
+ 9641 8410
+ 10016 9628
= 10247 10239
= 9628 1
* 9760 1
* 9764 5
= 10251 1
* 9759 1
+ 55 10253
* 9763 5
+ 218 10255
= 10256 1
+ 1 10253
+ 5 10255
= 10259 8
= 10255 1
* 9636 1
+ 10262 2460
* 9653 5
+ 10264 2386
= 10265 1
+ 9637 2460
+ 9654 2386
= 10268 9673
* 569 1
= 10270 4626
spec 66 252 1431
spec 10271 1 10272
refl 10267
law 10274
subst 10269 2460 2461 10273 10275
+ 1 2386
= 10265 10277
= 10264 1
* 127 2461
* 252 971
= 10281 1
* 2840 252
* 253 1
* 5 2460
= 10284 10285
spec 85 127 4750
spec 10286 252 10287
* 2839 252
* 3064 569
= 10290 4626
spec 2462 1 2463
refl 10289
law 10293
subst 10291 2839 2840 10292 10294
= 1 10290
* 2386 1
* 569 59
= 10297 10298
all 10299
spec 86 127 1431
spec 10300 1 10301
spec 4764 252 10302
subst 10296 10289 10280 10303 10294
subst 10282 10289 10283 10295 10304
subst 10282 10283 9637 10288 10305
* 127 2460
* 252 2386
= 10308 2460
refl 10307
law 10310
subst 10309 2460 2461 10273 10311
* 9653 1
* 252 10270
= 10313 10314
spec 10300 252 10301
spec 10315 1 10316
subst 10279 10307 10280 10312 10317
subst 10279 10280 9637 10306 10318
refl 10263
law 10320
subst 10278 10262 9637 10319 10321
subst 10266 10267 9767 10276 10322
* 9763 1
+ 10313 10270
= 10324 10325
* 9922 1
* 9692 1
+ 10328 59
= 10327 10329
all 10330
spec 80 9636 1431
spec 10331 252 10332
spec 10326 1 10333
subst 10261 10263 9767 10323 10334
refl 10258
law 10336
subst 10260 10253 9767 10335 10337
+ 1 10255
= 10256 10339
spec 56 1 1431
refl 10254
law 10342
subst 10340 55 1 10341 10343
subst 10257 10258 9768 10338 10344
* 9764 1
+ 55 10324
= 10346 10347
spec 3006 9759 3007
spec 10348 1 10349
subst 10252 10254 9768 10345 10350
= 9628 64
subst 10352 7831 9760 9997 9631
subst 10249 10250 9768 10351 10353
refl 10246
law 10355
subst 10248 8410 9768 10354 10356
+ 1 9628
= 9634 10358
= 9625 1
= 9625 3015
= 9624 1
= 9624 70
refl 9618
law 10364
subst 10363 7831 9760 9997 10365
subst 10362 9794 9648 9839 10366
refl 9619
law 10368
subst 10361 9618 9648 10367 10369
subst 10360 9676 9641 9714 10370
+ 9619 8410
refl 10372
law 10373
subst 10359 9619 9641 10371 10374
subst 9635 10246 10013 10357 10375
subst 9635 10013 9644 10245 10376
subst 9635 9644 9612 10012 10377
subst 9627 8410 17 9633 10378
subst 9617 9619 569 9623 10379
mp 9613 9614 10380
intro 10381
mp 9610 1431 10382
intro 10383
gen 10384
mp 9604 1431 10385
intro 10386
dne 10387
mp 9601 1431 10388
intro 10389
gen 10390
mp 522 9596 10391
intro 10392
dne 10393
mp 536 9590 10394
intro 10395
intro 10396
intro 10397
gen 10398
gen 10399
gen 10400
gen 10401
gen 10402
mp 546 9583 10403
intro 10404
+ 4479 17
* 723 10406
+ 112 10407
= 10408 1
* 1 2826
* 17 112
* 1 10411
* 112 112
* 17 10413
* 1 10414
+ 17 10411
+ 5 10416
+ 10415 10417
+ 10412 10418
+ 10410 10419
+ 64 10420
* 5 10406
+ 10422 112
* 10423 618
+ 10424 17
= 1 10425
= 10425 1
+ 10415 10416
+ 10412 10428
+ 10410 10429
+ 64 10430
+ 10431 5
* 5 17
* 5 2831
* 112 127
* 5 10435
* 127 127
* 112 10437
* 5 10438
+ 112 10435
+ 10439 10440
+ 10436 10441
+ 10434 10442
+ 10433 10443
+ 10444 17
= 10445 1
+ 10430 5
+ 64 10447
+ 10443 17
+ 10433 10449
+ 10433 1
= 10450 10451
= 10449 1
+ 10429 5
+ 10410 10454
+ 10442 17
+ 10434 10456
+ 10434 1
= 10457 10458
= 10456 1
+ 10428 5
+ 10412 10461
+ 10441 17
+ 10436 10463
+ 10436 1
= 10464 10465
= 10463 1
+ 10416 5
+ 10415 10468
+ 10440 17
+ 10439 10470
+ 10439 1
= 10471 10472
= 10470 1
+ 5 10411
+ 17 10475
+ 112 25
+ 17 113
= 10477 10478
spec 4876 5 4877
spec 10479 10411 10480
+ 10411 5
+ 17 10482
+ 10435 17
+ 112 10484
= 10485 113
+ 10435 1
+ 1 10435
= 10487 10488
spec 15 10411 1431
spec 10489 5 10490
refl 10483
law 10492
subst 10486 10482 10475 10491 10493
+ 10440 1
+ 112 10487
= 10495 10496
spec 4894 10411 4895
spec 10497 5 10498
subst 10474 10483 10476 10494 10499
subst 10474 10476 10417 10481 10500
refl 10469
law 10502
subst 10473 10468 10417 10501 10503
+ 10441 1
+ 10439 10495
= 10505 10506
* 252 252
* 127 10508
* 17 10509
+ 10510 5
+ 10511 1
+ 10510 8
= 10512 10513
all 10514
spec 23 10415 1431
spec 10515 10416 10516
spec 10507 5 10517
subst 10467 10469 10418 10504 10518
refl 10462
law 10520
subst 10466 10461 10418 10519 10521
+ 10442 1
+ 10436 10505
= 10523 10524
* 17 9636
+ 10526 5
+ 10527 1
+ 10526 8
= 10528 10529
all 10530
spec 23 10412 1431
spec 10531 10428 10532
spec 10525 5 10533
subst 10460 10462 10419 10522 10534
refl 10455
law 10536
subst 10459 10454 10419 10535 10537
+ 10443 1
+ 10434 10523
= 10539 10540
* 17 854
+ 10542 5
+ 10543 1
+ 10542 8
= 10544 10545
all 10546
spec 23 10410 1431
spec 10547 10429 10548
spec 10541 5 10549
subst 10453 10455 10420 10538 10550
refl 10448
law 10552
subst 10452 10447 10420 10551 10553
+ 10444 1
+ 10433 10539
= 10555 10556
+ 10482 1
+ 10411 8
= 10558 10559
all 10560
spec 23 64 1431
spec 10561 10430 10562
spec 10557 5 10563
subst 10446 10448 10421 10554 10564
= 10425 42
= 10424 1
+ 10412 17
+ 64 10568
* 10569 2980
+ 10436 112
+ 10433 10571
* 10572 2982
= 10573 1
+ 64 10410
+ 10575 10429
+ 10433 10434
+ 10577 1
+ 10433 10458
= 10578 10579
spec 10561 10410 10562
spec 10580 10429 10581
* 64 2980
* 10568 2980
+ 10583 10584
* 10433 2982
* 10571 2982
+ 10586 10587
= 10588 1
+ 10575 10584
+ 10577 10587
= 10591 10578
= 10587 1
+ 10412 10415
+ 10594 10416
+ 10436 10439
+ 10596 1
+ 10436 10472
= 10597 10598
spec 10531 10415 10532
spec 10599 10416 10600
* 10412 2980
* 17 2980
+ 10602 10603
* 10436 2982
* 112 2982
+ 10605 10606
= 10607 1
+ 10594 10603
+ 10596 10606
= 10610 10597
= 10606 1
+ 9807 10411
* 112 51
+ 10614 10435
= 10615 10488
spec 53 17 1431
refl 10613
law 10618
subst 10616 9807 17 10617 10619
* 112 289
+ 10614 311
= 10621 10622
* 127 8
+ 2378 2839
= 10624 10625
all 10626
spec 74 17 1431
spec 10627 51 10628
spec 10623 112 10629
subst 10612 10613 10416 10620 10630
refl 10609
law 10632
subst 10611 10603 10416 10631 10633
+ 1 10606
= 10607 10635
= 10605 1
* 10412 51
* 10412 112
+ 10638 10639
* 10436 51
* 10436 127
+ 10641 10642
= 10643 1
+ 10412 10639
+ 10436 10642
= 10646 10465
= 10642 1
* 10411 112
* 1 10649
* 10435 127
* 5 10651
= 10652 59
* 10435 1
* 112 2839
= 10654 10655
all 4761
spec 86 17 1431
spec 10657 112 10658
spec 10656 112 10659
refl 10650
law 10661
subst 10653 10649 10414 10660 10662
* 10436 1
* 5 10654
= 10664 10665
spec 85 10411 4750
spec 10666 112 10667
subst 10648 10650 10415 10663 10668
refl 10645
law 10670
subst 10647 10639 10415 10669 10671
+ 1 10642
= 10643 10673
spec 53 10412 1431
refl 10640
law 10676
subst 10674 10638 10412 10675 10677
subst 10644 10645 10594 10672 10678
* 10436 289
+ 10641 10664
= 10680 10681
* 10526 8
* 10526 5
* 10526 1
+ 10684 10685
= 10683 10686
all 10687
spec 74 10412 1431
spec 10688 51 10689
spec 10682 112 10690
subst 10637 10640 10594 10679 10691
refl 10604
law 10693
subst 10636 10602 10594 10692 10694
subst 10608 10609 10595 10634 10695
* 10571 1
+ 10664 311
= 10697 10698
* 10527 1
+ 10685 59
= 10700 10701
all 10702
spec 80 10412 1431
spec 10703 17 10704
spec 10699 2980 10705
subst 10593 10604 10595 10696 10706
subst 10593 10595 10429 10601 10707
refl 10590
law 10709
subst 10592 10584 10429 10708 10710
+ 1 10587
= 10588 10712
= 10586 1
* 64 51
* 64 112
+ 10715 10716
* 10433 51
* 10433 127
+ 10718 10719
= 10720 1
+ 64 10716
+ 10433 10719
= 10723 10451
* 10433 1
* 5 70
= 10725 10726
spec 85 5 4750
spec 10727 112 10728
refl 10722
law 10730
subst 10724 10716 10410 10729 10731
+ 1 10719
= 10720 10733
spec 53 64 1431
refl 10717
law 10736
subst 10734 10715 64 10735 10737
subst 10721 10722 10575 10732 10738
* 10433 289
+ 10718 10725
= 10740 10741
* 10411 8
* 10411 5
* 10411 1
+ 10744 10745
= 10743 10746
all 10747
spec 74 64 1431
spec 10748 51 10749
spec 10742 112 10750
subst 10714 10717 10575 10739 10751
refl 10585
law 10753
subst 10713 10583 10575 10752 10754
subst 10589 10590 10576 10711 10755
* 10572 1
+ 10725 10697
= 10757 10758
* 10482 1
+ 10745 59
= 10760 10761
all 10762
spec 80 64 1431
spec 10763 10568 10764
spec 10759 2980 10765
subst 10574 10585 10576 10756 10766
subst 10574 10576 10431 10582 10767
* 10569 356
* 10572 618
= 10770 10757
refl 10769
law 10772
subst 10771 356 2980 3038 10773
* 1 618
= 10424 10775
= 10423 1
+ 64 10412
+ 10778 17
+ 10433 10436
+ 10780 1
+ 10433 10465
= 10781 10782
spec 10561 10412 10562
spec 10783 17 10784
= 10423 4843
= 10422 1
* 1 10475
* 5 25
+ 10433 59
= 10789 10790
spec 73 5 9857
spec 10791 10411 10792
= 10422 59
= 10406 1
= 10406 42
spec 2841 17 2842
refl 502
law 10798
subst 10796 406 10411 10797 10799
subst 10795 10482 10475 10491 10800
refl 505
law 10802
subst 10794 502 10475 10801 10803
subst 10787 10788 10778 10793 10804
refl 506
law 10806
subst 10786 505 10778 10805 10807
subst 10777 10779 10569 10785 10808
refl 507
law 10810
subst 10776 506 10569 10809 10811
subst 10567 10769 10570 10774 10812
subst 10567 10570 10431 10768 10813
refl 508
law 10815
subst 10566 507 10431 10814 10816
subst 10427 10432 10421 10565 10817
subst 10426 508 10421 10818 10816
+ 10415 10475
+ 10412 10820
+ 10410 10821
+ 64 10822
+ 17 10823
+ 17 10435
+ 10439 10825
+ 10436 10826
+ 10434 10827
+ 10433 10828
+ 112 10829
= 10830 1
+ 17 10822
+ 64 10832
+ 112 10828
+ 10433 10834
= 10835 10451
= 10834 1
+ 17 10821
+ 10410 10838
+ 112 10827
+ 10434 10840
= 10841 10458
= 10840 1
+ 17 10820
+ 10412 10844
+ 112 10826
+ 10436 10846
= 10847 10465
= 10846 1
+ 10415 10476
+ 112 10825
+ 10439 10851
= 10852 10472
refl 10850
law 10854
subst 10853 10476 10417 10481 10855
+ 112 10472
+ 10439 113
= 10857 10858
spec 4876 10415 4877
spec 10859 10475 10860
subst 10849 10850 10418 10856 10861
refl 10845
law 10863
subst 10848 10844 10418 10862 10864
+ 112 10465
+ 10436 113
= 10866 10867
spec 4876 10412 4877
spec 10868 10820 10869
subst 10843 10845 10419 10865 10870
refl 10839
law 10872
subst 10842 10838 10419 10871 10873
+ 112 10458
+ 10434 113
= 10875 10876
spec 4876 10410 4877
spec 10877 10821 10878
subst 10837 10839 10420 10874 10879
refl 10833
law 10881
subst 10836 10832 10420 10880 10882
+ 112 10451
+ 10433 113
= 10884 10885
spec 4876 64 4877
spec 10886 10822 10887
subst 10831 10833 10421 10883 10888
= 10408 113
= 10407 1
+ 1 1076
+ 51 10892
* 10893 10475
+ 5 935
+ 51 10895
* 10896 10825
= 10897 1
+ 10410 10594
+ 64 10899
+ 10475 10900
+ 10434 10596
+ 10433 10902
+ 10825 10903
= 10904 1
+ 10415 10411
+ 10412 10906
+ 10410 10907
+ 64 10908
+ 5 10909
+ 10439 10435
+ 10436 10911
+ 10434 10912
+ 10433 10913
+ 17 10914
= 10915 1
+ 5 10908
+ 64 10917
+ 17 10913
+ 10433 10919
= 10920 10451
= 10919 1
+ 5 10907
+ 10410 10923
+ 17 10912
+ 10434 10925
= 10926 10458
= 10925 1
+ 5 10906
+ 10412 10929
+ 17 10911
+ 10436 10931
= 10932 10465
+ 17 10472
+ 10439 25
= 10934 10935
spec 10044 10415 10045
spec 10936 10411 10937
refl 10930
law 10939
subst 10933 10929 10820 10938 10940
+ 17 10465
+ 10436 25
= 10942 10943
spec 10044 10412 10045
spec 10944 10906 10945
subst 10928 10930 10821 10941 10946
refl 10924
law 10948
subst 10927 10923 10821 10947 10949
+ 17 10458
+ 10434 25
= 10951 10952
spec 10044 10410 10045
spec 10953 10907 10954
subst 10922 10924 10822 10950 10955
refl 10918
law 10957
subst 10921 10917 10822 10956 10958
+ 17 10451
+ 10433 25
= 10960 10961
spec 10044 64 10045
spec 10962 10908 10963
subst 10916 10918 10823 10959 10964
+ 10411 10900
+ 5 10966
+ 10435 10903
+ 17 10968
= 10969 25
= 10968 1
+ 10411 10899
+ 64 10972
+ 10435 10902
+ 10433 10974
= 10975 10451
= 10974 1
+ 10411 10594
+ 10410 10978
+ 10435 10596
+ 10434 10980
= 10981 10458
= 10980 1
+ 10411 10415
+ 10412 10984
+ 10435 10439
+ 10436 10986
= 10987 10465
spec 10489 10415 10490
refl 10985
law 10990
subst 10988 10984 10906 10989 10991
+ 10435 10465
+ 10436 10487
= 10993 10994
+ 9636 8
+ 9636 1
+ 5 10997
= 10996 10998
all 10999
spec 34 10411 1431
spec 11000 10412 11001
spec 10995 10415 11002
subst 10983 10985 10907 10992 11003
refl 10979
law 11005
subst 10982 10978 10907 11004 11006
+ 10435 10458
+ 10434 10487
= 11008 11009
spec 11000 10410 11001
spec 11010 10594 11011
subst 10977 10979 10908 11007 11012
refl 10973
law 11014
subst 10976 10972 10908 11013 11015
+ 10435 10451
+ 10433 10487
= 11017 11018
spec 11000 64 11001
spec 11019 10899 11020
subst 10971 10973 10909 11016 11021
refl 10967
law 11023
subst 10970 10966 10909 11022 11024
+ 10825 1
+ 17 10487
= 11026 11027
spec 9710 10411 9711
spec 11028 10900 11029
subst 10905 10967 10910 11025 11030
subst 10905 10910 10823 10965 11031
* 51 10475
* 10892 10475
+ 11033 11034
* 51 10825
* 10895 10825
+ 11036 11037
= 11038 1
+ 10475 11034
+ 10825 11037
= 11041 11026
= 11037 1
+ 10410 10415
+ 10778 11044
+ 10434 10439
+ 10780 11046
= 11047 1
+ 10412 11044
+ 64 11049
+ 10436 11046
+ 10433 11051
= 11052 10451
+ 10436 10458
+ 10434 10465
= 11054 11055
+ 10526 1
+ 5 11057
= 10529 11058
all 11059
spec 34 10412 1431
spec 11060 10410 11061
spec 11056 10415 11062
refl 11050
law 11064
subst 11053 11049 10899 11063 11065
spec 10783 11044 10784
subst 11048 11050 10900 11066 11067
* 1076 10475
+ 10788 11069
* 5 10825
* 935 10825
+ 11071 11072
= 11073 1
+ 10778 11069
+ 10780 11072
= 11076 10781
= 11072 1
* 1076 5
* 1076 10411
+ 11079 11080
* 935 17
* 935 10435
+ 11082 11083
= 11084 1
+ 10410 11080
+ 10434 11083
= 11087 10458
= 11083 1
* 112 10411
* 1 11090
* 127 10435
* 5 11092
= 11093 59
= 11092 1
* 406 112
* 4479 127
= 11097 2840
refl 11096
law 11099
subst 11098 406 10411 10797 11100
= 1 11097
* 4479 1
* 127 311
= 11103 11104
spec 4765 17 4766
spec 11105 112 11106
subst 11102 11096 11090 11107 11100
subst 11095 11096 10649 11101 11108
subst 11095 10649 10414 10660 11109
refl 11091
law 11111
subst 11094 11090 10414 11110 11112
spec 4749 10411 4751
subst 11089 11091 10415 11113 11114
refl 11086
law 11116
subst 11088 11080 10415 11115 11117
+ 1 11083
= 11084 11119
= 11082 1
* 1 148
* 5 146
= 11123 59
refl 11122
law 11125
subst 11124 148 2826 2843 11126
spec 4749 5 4751
subst 11121 11122 10410 11127 11128
refl 11081
law 11130
subst 11120 11079 10410 11129 11131
subst 11085 11086 11044 11118 11132
* 935 25
+ 11082 4747
= 11134 11135
* 2245 8
* 2245 5
* 2245 1
+ 11138 11139
= 11137 11140
all 11141
spec 74 1076 1431
spec 11142 5 11143
spec 11136 10411 11144
subst 11078 11081 11044 11133 11145
refl 11075
law 11147
subst 11077 11069 11044 11146 11148
+ 1 11072
= 11073 11150
refl 11070
law 11152
subst 11151 10788 10778 10793 11153
subst 11074 11075 11045 11149 11154
* 10895 1
+ 59 4747
= 11156 11157
spec 79 1076 9883
spec 11158 10475 11159
subst 11043 11070 11045 11155 11160
subst 11043 11045 10900 11068 11161
refl 11040
law 11163
subst 11042 11034 10900 11162 11164
+ 1 11037
= 11038 11166
= 11036 1
* 51 10411
+ 218 11169
* 51 10435
+ 2273 11171
= 11172 1
+ 5 11169
+ 17 11171
= 11175 25
spec 56 10411 1431
refl 11174
law 11178
subst 11176 11169 10411 11177 11179
+ 1 11171
= 11172 11181
refl 11170
law 11183
subst 11182 218 5 2331 11184
subst 11173 11174 10475 11180 11185
* 51 25
+ 2273 55
= 11187 11188
* 51 8
+ 218 55
= 11190 11191
all 11192
spec 74 51 1431
spec 11193 5 11194
spec 11189 10411 11195
subst 11168 11170 10475 11186 11196
refl 11035
law 11198
subst 11167 11033 10475 11197 11199
subst 11039 11040 10901 11165 11200
* 10896 1
+ 55 11156
= 11202 11203
spec 3006 10892 3007
spec 11204 10475 11205
subst 10898 11035 10901 11201 11206
subst 10898 10901 10823 11032 11207
* 10893 502
* 10896 10406
= 11210 11202
refl 11209
law 11212
subst 11211 502 10475 10801 11213
* 1 10406
= 10407 11215
= 723 1
+ 10892 51
+ 10895 51
= 11219 1
+ 51 1076
+ 1 11221
+ 5 289
+ 51 8
= 11223 11224
spec 34 1 1431
spec 33 51 11226
spec 11225 1076 11227
+ 1076 51
+ 1 11229
+ 935 51
+ 5 11231
= 11232 8
+ 935 1
+ 1 935
= 11234 11235
spec 15 1076 1431
spec 11236 51 11237
refl 11230
law 11239
subst 11233 11229 11221 11238 11240
+ 10895 1
+ 5 11234
= 11242 11243
spec 22 1076 9753
spec 11244 51 11245
subst 11220 11230 11222 11241 11246
subst 11220 11222 10893 11228 11247
s 10892
= 1 11219
+ 10892 0
s 11251
+ 10895 0
s 11253
= 11254 193
add0 10892
law 11256
refl 11252
law 11258
subst 11255 11251 10892 11257 11259
addS 10892 0
law 11261
subst 11220 11252 11249 11260 11262
refl 11218
law 11264
subst 11250 11218 11249 11263 11265
= 723 193
= 625 1
* 2980 1
* 2982 5
= 11270 1
+ 55 311
+ 218 2378
= 11273 1
+ 1 311
+ 5 2378
= 11276 8
refl 11275
law 11278
subst 11277 311 1076 4754 11279
+ 1 2378
= 11273 11281
refl 11272
law 11283
subst 11282 55 1 10341 11284
subst 11274 11275 10892 11280 11285
spec 3002 1 3008
subst 11271 11272 10892 11286 11287
= 625 64
refl 361
law 11290
subst 11289 356 2980 3038 11291
subst 11268 11269 10892 11288 11292
refl 501
law 11294
subst 11267 361 10892 11293 11295
subst 11217 11249 11218 11266 11296
subst 11217 11218 10893 11248 11297
refl 503
law 11299
subst 11216 501 10893 11298 11300
subst 10891 11209 10894 11214 11301
subst 10891 10894 10823 11208 11302
refl 504
law 11304
subst 10890 503 10823 11303 11305
subst 10409 10824 10421 10889 11306
subst 10409 10421 508 10819 11307
gen 11308
gen 11309
gen 11310
gen 11311
mp 513 10405 11312
intro 11313
imp 480 9168
all 11315
imp 11316 89
all 11317
imp 11318 89
imp 204 11319
all 11320
spec 11320 1 1431
spec 92 1 1431
mp 92 11322 11323
intro 11324
imp 360 9168
all 11326
imp 11327 89
all 11328
imp 11329 89
imp 436 11330
imp 11320 11331
all 11332
= 7 0
imp 11334 89
all 11335
imp 11336 89
imp 11337 491
all 11338
imp 11339 89
all 11340
imp 11341 89
imp 97 11342
ind 11320
* 6 112
s 11345
* 11346 1
* 238 0
s 11348
= 11347 11349
imp 11350 89
all 11351
imp 11352 89
imp 11337 11353
all 11354
spec 11340 0 1431
spec 181 1 1431
imp 97 186
imp 236 11358
imp 108 1442
imp 1385 11360
all 11361
spec 125 193 1431
spec 11362 0 11363
spec 11359 1 11364
mp 11337 11365 1431
mp 97 11366 3525
mp 180 11357 11367
intro 11368
dne 11369
intro 11370
gen 11371
mp 11355 11356 11372
intro 11373
intro 11374
mp 11343 11344 11375
spec 8369 5 8370
mp 102 11377 8372
mp 436 11378 1431
mp 204 1431 11379
= 7 618
imp 11381 89
all 11382
imp 11383 89
* 7862 17
s 11385
= 9178 11386
imp 11387 89
all 11388
imp 11389 89
imp 11384 11390
all 11391
imp 11392 89
all 11393
imp 11394 89
* 441 5
= 11396 9382
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
= 113 112
imp 11403 89
all 11404
imp 11405 89
* 571 5
= 11407 9393
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 9159 11414
imp 9321 11415
imp 7860 11416
imp 1259 11417
imp 1560 7906
imp 302 11419
all 11420
* 742 5
s 9418
= 11422 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 436 11430
imp 3191 11431
imp 11421 11432
imp 1613 11433
all 11434
= 59 747
imp 11436 89
all 11437
imp 11438 89
imp 421 11439
imp 302 11440
all 11441
* 775 5
* 7150 1
s 11444
= 11443 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 436 11452
imp 432 11453
imp 11442 11454
imp 2534 11455
all 11456
all 11457
spec 457 112 1431
spec 11458 17 11459
spec 11435 17 11460
spec 11418 5 11461
mp 417 11462 1431
mp 428 11463 1431
spec 92 17 1431
mp 11406 11464 11465
mp 797 11466 1431
= 7 620
imp 11468 89
all 11469
imp 11470 89
* 9523 17
s 11472
= 9551 11473
imp 11474 89
all 11475
imp 11476 89
imp 11471 11477
all 11478
imp 11479 89
all 11480
imp 11481 89
= 7 846
imp 11483 89
all 11484
imp 11485 89
* 8119 1
* 8150 17
s 11488
= 11487 11489
imp 11490 89
all 11491
imp 11492 89
imp 11486 11493
all 11494
imp 11495 89
all 11496
imp 11497 89
* 127 11473
+ 11499 17
* 9523 11500
s 11501
= 9551 11502
imp 11503 89
all 11504
imp 11505 89
imp 11471 11506
all 11507
* 17 9382
+ 11509 1
spec 11496 11510 1431
* 775 1
= 11512 5
imp 11513 89
all 11514
imp 11515 89
s 9628
* 9227 11517
* 112 11517
+ 11519 5
* 7862 11520
s 11521
= 1 11502
* 9523 1
s 11524
* 127 11525
+ 11526 1
* 9523 11527
s 11528
* 9525 11525
= 11529 11530
* 8150 1
s 11532
* 5 11533
+ 11534 1
* 8150 11535
s 11536
* 8150 5
s 11538
* 11539 11533
= 11537 11540
all 11541
spec 468 7862 1431
spec 11542 112 11543
spec 11531 5 11544
refl 11522
law 11546
subst 11523 11522 11518 11545 11547
= 1 127
imp 11549 89
* 9525 11473
= 9551 11551
imp 11552 89
all 11553
imp 11554 89
* 8150 252
s 11556
= 11512 11557
imp 11558 89
all 11559
imp 11560 89
* 11557 5
= 11512 11562
imp 11563 89
all 11564
imp 11565 89
imp 11561 11566
= 9475 17
imp 11568 89
all 11569
imp 11570 89
= 9475 69
imp 11572 89
all 11573
imp 11574 89
imp 11571 11575
all 11576
* 193 569
s 11578
spec 322 11579 1431
spec 11577 9227 11580
spec 11567 11517 11581
= 11487 11557
imp 11583 89
all 11584
imp 11585 89
imp 3362 11586
spec 11587 1 1431
spec 209 127 9113
spec 325 1 1431
spec 324 127 11590
mp 11471 11591 1431
mp 1329 11589 11592
mp 11550 11593 1431
mp 1810 11588 11594
mp 9555 11582 11595
mp 11555 1431 11596
intro 11597
* 8150 112
s 11599
* 11557 11600
= 11487 11601
imp 11602 89
all 11603
imp 11604 89
subst 1828 1 127 1431 1877
* 846 747
s 11607
* 11608 1
= 11609 5
imp 11610 89
all 11611
imp 11612 89
* 11517 9227
= 1 11551
* 9525 1
* 1 9525
= 11616 11617
spec 66 9227 1431
spec 11618 11517 11619
refl 11518
law 11621
subst 11615 11518 11614 11620 11622
* 7120 1
= 11624 11473
imp 11625 89
all 11626
imp 11627 89
= 11609 11600
imp 11629 89
all 11630
imp 11631 89
* 11600 5
= 11609 11633
imp 11634 89
all 11635
imp 11636 89
imp 11632 11637
* 1529 780
s 11639
* 11640 1
= 11641 17
imp 11642 89
all 11643
imp 11644 89
= 11641 69
imp 11646 89
all 11647
imp 11648 89
imp 11645 11649
all 11650
spec 322 7091 1431
spec 11651 11517 11652
spec 11638 9227 11653
* 7091 17
= 11655 11517
spec 11626 17 1431
mp 11656 11657 1431
intro 11658
mp 11628 11654 11659
subst 11613 11614 11518 11623 11660
subst 11605 127 1 11606 11661
mp 11555 1431 11662
intro 11663
mp 11550 11598 11664
intro 11665
dne 11666
subst 11516 11518 11522 11548 11667
intro 11668
gen 11669
mp 11508 11511 11670
intro 11671
mp 11498 1431 11672
intro 11673
gen 11674
mp 11399 1431 11675
intro 11676
dne 11677
mp 11482 1431 11678
intro 11679
gen 11680
mp 11402 11467 11681
intro 11682
dne 11683
mp 11395 1431 11684
intro 11685
gen 11686
mp 11318 11380 11687
intro 11688
dne 11689
intro 11690
intro 11691
gen 11692
mp 11333 11376 11693
mp 11321 11325 11694
intro 11695
intro 11696
gen 11697
gen 11698
mp 500 11314 11699
intro 11700
* 17 2792
+ 11702 5
* 112 11703
s 11704
= 11705 1
* 17 17
* 5 11707
* 1 11708
+ 3011 10433
+ 11709 11710
+ 51 11711
s 406
* 11713 2792
= 1 11714
= 11714 1
+ 51 10433
+ 51 3011
* 11717 11718
+ 51 10411
* 11720 2827
= 11721 1
+ 11709 10433
+ 11718 11723
* 5 10414
+ 11725 10411
+ 2827 11726
= 11727 1
+ 3011 11723
+ 51 11729
+ 2826 11726
+ 51 11731
= 11732 289
+ 11725 1
+ 2826 11734
+ 2826 1
+ 11725 11736
= 11735 11737
+ 2831 8
+ 5 2832
= 11739 11740
all 11741
spec 34 3011 1431
spec 11742 11709 11743
spec 11738 10433 11744
refl 11730
law 11746
subst 11733 11729 11711 11745 11747
+ 2827 1
+ 51 11736
= 11749 11750
+ 2304 1
= 11752 11224
all 11753
spec 23 51 1431
spec 11754 3011 11755
spec 11751 11723 11756
subst 11728 11730 11712 11748 11757
* 51 11718
* 10433 11718
+ 11759 11760
* 51 2827
* 10411 2827
+ 11762 11763
= 11764 1
+ 11718 11760
+ 2827 11763
= 11767 11749
= 11763 1
+ 10433 11709
+ 10411 1
+ 1 10411
= 11771 11772
spec 15 10433 1431
spec 11773 11709 11774
* 10433 3011
+ 10718 11776
* 10411 51
* 10411 2826
+ 11778 11779
= 11780 1
+ 10433 11776
+ 10411 11779
= 11783 11771
= 11779 1
* 1 11707
* 5 11786
* 5 10413
* 17 11788
= 11789 1
* 64 11707
spec 10727 11707 10728
* 59 11707
* 69 10413
* 1 10413
= 11794 11795
= 70 3011
spec 66 5 1431
spec 11797 1 11798
refl 11793
law 11800
subst 11796 59 64 11799 11801
= 1 11794
* 148 1
* 112 59
= 11804 11805
all 11806
spec 86 5 1431
spec 11807 1 11808
spec 84 11707 11809
subst 11803 11793 11787 11810 11801
subst 11790 11793 11791 11802 11811
subst 11790 11791 11709 11792 11812
* 17 3011
* 5 11814
* 112 2826
* 17 11816
= 11817 70
= 11816 1
* 3011 17
* 2826 1
* 5 311
= 11821 11822
spec 85 17 4750
spec 11823 17 11824
* 70 17
* 148 112
= 11827 1076
= 311 1076
spec 66 17 1431
spec 11829 1 11830
refl 11826
law 11832
subst 11828 70 3011 11831 11833
= 1 11827
spec 10657 1 10658
spec 11806 17 11836
subst 11835 11826 11814 11837 11833
subst 11819 11826 11820 11834 11838
subst 11819 11820 11786 11825 11839
refl 11815
law 11841
subst 11818 11814 11786 11840 11842
* 17 311
= 10745 11844
spec 11807 17 11808
spec 11845 3011 11846
subst 11785 11815 11787 11843 11847
subst 11785 11787 11709 11813 11848
refl 11782
law 11850
subst 11784 11776 11709 11849 11851
+ 1 11779
= 11780 11853
spec 53 10433 1431
refl 11777
law 11856
subst 11854 10718 10433 11855 11857
subst 11781 11782 11770 11852 11858
* 10411 289
+ 11778 10745
= 11860 11861
* 10435 8
* 10435 5
+ 11864 10654
= 11863 11865
all 11866
spec 74 10433 1431
spec 11867 51 11868
spec 11862 3011 11869
subst 11769 11777 11770 11859 11870
subst 11769 11770 11723 11775 11871
refl 11766
law 11873
subst 11768 11760 11723 11872 11874
+ 1 11763
= 11764 11876
= 11762 1
* 51 51
* 51 3011
+ 11879 11880
* 51 2826
+ 11879 11882
= 11883 1
+ 51 11880
+ 51 11882
= 11886 289
spec 56 3011 1431
refl 11885
law 11889
subst 11887 11880 3011 11888 11890
+ 1 11882
= 11883 11892
spec 56 51 1431
refl 11881
law 11895
subst 11893 11879 51 11894 11896
subst 11884 11885 11718 11891 11897
* 51 289
+ 11879 55
= 11899 11900
spec 11193 51 11194
spec 11901 3011 11902
subst 11878 11881 11718 11898 11903
refl 11761
law 11905
subst 11877 11759 11718 11904 11906
subst 11765 11766 11724 11875 11907
* 11720 1
+ 55 10745
= 11909 11910
spec 3006 10433 3007
spec 11911 11718 11912
subst 11722 11761 11724 11908 11913
subst 11722 11724 11712 11758 11914
* 11717 459
* 11720 2792
= 11917 11909
= 2792 1
+ 3011 51
+ 1 2826
= 11736 11921
spec 15 3011 1431
spec 11922 51 11923
s 3011
= 1 2830
= 2830 1
+ 3011 0
s 11928
= 2854 193
add0 3011
law 11931
refl 11929
law 11933
subst 11930 11928 3011 11932 11934
addS 3011 0
law 11936
subst 11927 11929 11925 11935 11937
refl 11920
law 11939
subst 11926 11920 11925 11938 11940
= 2792 193
refl 459
law 11943
subst 11942 70 3011 11831 11944
subst 11919 11925 11920 11941 11945
subst 11919 11920 11718 11924 11946
refl 11916
law 11948
subst 11918 459 11718 11947 11949
* 1 2792
= 11714 11951
= 11713 1
+ 10433 51
spec 11773 51 11774
s 10433
+ 10411 51
= 1 11957
= 11957 1
+ 10433 0
s 11960
+ 10411 0
s 11962
= 11963 193
add0 10433
law 11965
refl 11961
law 11967
subst 11964 11960 10433 11966 11968
addS 10433 0
law 11970
subst 11959 11961 11956 11969 11971
refl 11954
law 11973
subst 11958 11954 11956 11972 11974
= 11713 193
spec 11829 5 11830
refl 464
law 11978
subst 11976 69 10433 11977 11979
subst 11953 11956 11954 11975 11980
subst 11953 11954 11717 11955 11981
refl 465
law 11983
subst 11952 464 11717 11982 11984
subst 11716 11916 11719 11950 11985
subst 11716 11719 11712 11915 11986
subst 11715 465 11712 11987 11984
+ 11711 51
+ 2826 10411
+ 11725 11990
+ 11991 51
= 11992 1
+ 51 11710
+ 11709 11994
+ 11725 289
+ 51 11734
= 11996 11997
* 17 10438
+ 11999 8
+ 11999 1
+ 5 12001
= 12000 12002
all 12003
spec 34 11709 1431
spec 12004 51 12005
spec 11998 11710 12006
+ 11710 51
+ 11709 12008
+ 11990 51
+ 11725 12010
= 12011 11734
= 12010 1
+ 3011 11717
+ 2826 289
= 12015 11750
spec 11742 51 11743
spec 12016 10433 12017
+ 3011 11954
+ 2826 11957
= 12020 11736
refl 12019
law 12022
subst 12021 11954 11717 11955 12023
+ 11990 1
+ 2826 11771
= 12025 12026
+ 2831 5
+ 12028 1
= 12029 11739
all 12030
spec 23 3011 1431
spec 12031 10433 12032
spec 12027 51 12033
subst 12013 12019 12014 12024 12034
subst 12013 12014 11994 12018 12035
refl 12009
law 12037
subst 12012 12008 11994 12036 12038
+ 11991 1
+ 11725 12025
= 12040 12041
+ 11999 5
+ 12043 1
= 12044 12000
all 12045
spec 23 11709 1431
spec 12046 11710 12047
spec 12042 51 12048
subst 11993 12009 11995 12039 12049
subst 11993 11995 11712 12007 12050
s 11711
= 1 11992
+ 11711 0
s 12054
+ 11991 0
s 12056
= 12057 193
add0 11711
law 12059
refl 12055
law 12061
subst 12058 12054 11711 12060 12062
addS 11711 0
law 12064
subst 11993 12055 12052 12063 12065
refl 11989
law 12067
subst 12053 11989 12052 12066 12068
= 11705 193
= 11704 1
* 1 10433
+ 12072 5
+ 1 12073
* 17 12074
* 5 10411
+ 12076 17
+ 5 12077
* 112 12078
= 12079 1
* 17 12073
+ 70 12081
* 112 12077
+ 148 12083
= 12084 1
+ 3011 12081
+ 2826 12083
= 12087 11736
= 12083 1
* 17 12072
+ 12090 69
* 112 12076
+ 12092 406
= 12093 1
+ 11709 69
+ 11725 406
= 12096 11734
refl 12095
law 12098
subst 12097 69 10433 11977 12099
+ 1 406
= 12093 12101
= 12092 1
* 17 10433
* 1 12104
* 5 11090
= 12106 59
= 11090 1
* 10433 17
spec 11845 17 11846
* 69 17
= 11096 1076
refl 12111
law 12113
subst 12112 69 10433 11977 12114
= 1 11096
* 406 1
* 112 70
= 12117 12118
spec 10657 5 10658
spec 12119 17 12120
subst 12116 12111 12104 12121 12114
subst 12108 12111 12109 12115 12122
subst 12108 12109 11708 12110 12123
refl 12105
law 12125
subst 12107 12104 11708 12124 12126
* 3011 10433
spec 11823 10433 11824
* 70 10433
* 148 10411
= 12131 10412
refl 12130
law 12133
subst 12132 70 3011 11831 12134
= 1 12131
spec 11806 10433 11836
subst 12136 12130 12090 12137 12134
subst 12103 12130 12128 12135 12138
subst 12103 12128 12105 12129 12139
subst 12103 12105 11709 12127 12140
refl 12091
law 12142
subst 12102 12090 11709 12141 12143
subst 12094 12095 11723 12100 12144
+ 12076 1
* 112 12146
+ 12092 311
= 12147 12148
spec 10627 12072 10628
spec 12149 5 12150
subst 12089 12091 11723 12145 12151
refl 12086
law 12153
subst 12088 12081 11723 12152 12154
+ 1 12083
= 12084 12156
refl 12082
law 12158
subst 12157 70 3011 11831 12159
subst 12085 12086 11729 12155 12160
spec 10627 1 10628
spec 9820 12073 12162
subst 12080 12082 11729 12161 12163
subst 12080 11729 11711 11745 12164
= 11704 311
= 11703 1
+ 12073 1
+ 12077 5
= 12169 1
+ 12072 13
+ 12076 8
+ 5 12146
= 12172 12173
* 17 10435
+ 12175 8
+ 12175 1
+ 5 12177
= 12176 12178
all 12179
spec 34 12072 1431
spec 12180 1 12181
spec 12174 5 12182
+ 12072 8
+ 12076 18
= 12185 12146
refl 12184
law 12187
subst 12186 8 13 10002 12188
+ 12077 1
+ 12076 25
= 12190 12191
+ 12175 5
+ 12193 1
= 12194 12176
all 12195
spec 23 12072 1431
spec 12196 5 12197
spec 12192 1 12198
subst 12170 12184 12171 12189 12199
subst 12170 12171 12074 12183 12200
= 11703 13
= 11702 1
* 5 11718
* 17 2827
= 12205 1
+ 5 12072
spec 2308 12072 2309
* 5 3011
+ 9804 12209
* 17 2826
+ 9807 12211
= 12212 1
+ 5 12209
+ 17 12211
= 12215 25
= 12211 1
* 64 17
spec 10727 17 10728
* 59 17
* 69 112
= 12221 1076
refl 12220
law 12223
subst 12222 59 64 11799 12224
= 1 12221
spec 84 17 11809
subst 12226 12220 12209 12227 12224
subst 12217 12220 12218 12225 12228
subst 12217 12218 12072 12219 12229
refl 12214
law 12231
subst 12216 12209 12072 12230 12232
+ 1 12211
= 12212 12234
refl 12210
law 12236
subst 12235 9804 5 4558 12237
subst 12213 12214 12207 12233 12238
spec 9836 3011 9837
subst 12206 12210 12207 12239 12240
subst 12206 12207 12073 12208 12241
= 11702 70
refl 460
law 12244
subst 12243 459 11718 11947 12245
subst 12203 12204 12073 12242 12246
refl 461
law 12248
subst 12202 460 12073 12247 12249
subst 12167 12168 12074 12201 12250
refl 462
law 12252
subst 12166 461 12074 12251 12253
subst 12071 12075 11711 12165 12254
refl 463
law 12256
subst 12070 462 11711 12255 12257
subst 11706 12052 11989 12069 12258
subst 11706 11989 11712 12051 12259
subst 11706 11712 465 11988 12260
gen 12261
gen 12262
gen 12263
mp 469 11701 12264
intro 12265
* 6468 5
* 7091 1
s 12268
= 12267 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
= 58 252
imp 12277 89
all 12278
spec 7859 193 1431
spec 293 1 1431
mp 293 12280 12281
imp 692 186
imp 7715 12283
spec 11362 17 11363
spec 12284 112 12285
+ 193 5
= 12287 17
spec 478 5 1431
+ 6 17
= 12290 1
+ 51 13
+ 168 5
= 1 12293
= 12293 1
+ 4816 5
= 12296 1
+ 51 18
= 12298 289
refl 11224
law 12300
subst 12299 8 13 10002 12301
+ 4816 1
+ 51 25
= 12303 12304
spec 11754 5 11755
spec 12305 1 12306
subst 12297 11224 12292 12302 12307
= 12293 13
refl 7
law 12310
subst 12309 6 2304 2338 12311
subst 12295 11752 12292 12308 12312
subst 12294 7 12292 12313 12311
+ 289 5
spec 11754 1 11755
spec 11753 5 12316
= 12290 42
= 6 1
spec 15 1 1431
spec 14 51 12320
= 1 2307
= 2307 1
+ 1 0
s 12324
= 2315 193
add0 1
law 12327
refl 12325
law 12329
subst 12326 12324 1 12328 12330
addS 1 0
law 12332
subst 12323 12325 193 12331 12333
refl 2837
law 12335
subst 12322 2837 193 12334 12336
subst 12319 2837 289 12321 12337
refl 12287
law 12339
subst 12318 193 289 12338 12340
subst 12291 12315 12292 12317 12341
subst 12291 12292 7 12314 12342
subst 12291 7 17 1431 12343
mp 12288 12289 12344
intro 12345
mp 480 12286 12346
mp 3127 12347 1431
mp 9159 12282 12348
* 8001 5
s 11624
= 12350 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
* 6468 1
* 6467 6467
* 6467 12360
s 12361
= 12359 12362
imp 12363 89
all 12364
= 289 6467
imp 12366 89
all 12367
imp 12368 89
spec 404 437 1431
= 289 625
imp 12371 89
all 12372
imp 12373 89
imp 302 12374
imp 9329 12375
spec 309 168 1431
spec 12376 252 12377
mp 9325 12378 9360
mp 1613 12379 1431
mp 12369 12370 12380
* 620 747
s 12382
* 12383 5
s 11609
= 12384 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
* 618 8000
* 2751 12393
+ 12394 5
* 8001 12395
= 12396 12351
imp 12397 89
all 12398
imp 12399 89
* 356 6467
* 2791 12401
+ 12402 1
spec 12390 12403 1431
* 6468 12403
* 7091 12402
s 12406
= 12405 12407
spec 12398 12402 1431
= 12396 1
* 6468 12402
+ 12411 12359
* 8001 12394
+ 12413 12350
= 12414 1
+ 12411 12362
* 8000 8000
* 8000 12417
s 12418
+ 12413 12419
= 12420 1
* 570 12402
s 12422
+ 12411 12423
* 7029 12394
s 12425
+ 12413 12426
= 12427 1
+ 6468 570
* 12429 12402
s 12430
+ 8001 7029
* 12432 12394
s 12433
* 1 12394
s 12435
= 12434 12436
= 1 7120
= 7120 1
+ 356 168
* 12440 569
s 12441
+ 618 356
* 12443 576
s 12444
= 12445 1
+ 6467 570
s 12447
= 1 12432
+ 8001 1
+ 8000 1
s 12451
= 12450 12452
spec 11 6467 1431
spec 12453 570 12454
refl 12429
law 12456
subst 12449 12429 12448 12455 12457
= 12445 193
* 12443 1
+ 628 361
= 12460 12461
+ 620 5
* 12463 1
+ 8597 59
= 12464 12465
all 12466
spec 80 356 1431
spec 12467 168 12468
spec 12462 569 12469
refl 12442
law 12471
subst 12459 12441 12447 12470 12472
subst 12446 12448 12429 12458 12473
s 4646
= 7120 12475
+ 356 17
s 12477
= 1 12443
addS 356 17
law 12480
refl 12440
law 12482
subst 12479 12440 12478 12481 12483
= 620 193
+ 618 112
= 1 12486
refl 12477
law 12488
subst 12487 12477 127 1431 12489
refl 618
law 12491
subst 12485 127 12477 12490 12492
subst 9973 12478 12440 12484 12493
refl 7091
law 12495
subst 12476 618 12440 12494 12496
subst 12439 12442 12429 12474 12497
subst 12438 7091 12429 12498 12496
refl 12431
law 12500
subst 12437 12429 7091 12499 12501
+ 12411 12422
s 12503
+ 12413 12425
s 12505
= 12506 193
= 1 12433
* 12432 1
* 8001 1
* 7029 1
+ 12510 12511
= 12509 12512
+ 12383 5
* 12514 1
* 12383 1
+ 12516 59
= 12515 12517
all 12518
spec 80 6468 1431
spec 12519 570 12520
spec 12513 12402 12521
refl 12430
law 12523
subst 12508 12430 12503 12522 12524
refl 12504
law 12526
subst 12507 12503 12430 12525 12527
addS 12411 12422
law 12529
subst 12428 12504 12431 12528 12530
subst 12428 12431 12407 12502 12531
+ 12413 193
= 12420 12533
= 1 12425
= 12425 1
* 168 2791
* 569 12401
* 12537 12538
* 576 12393
* 1 12540
= 12541 12418
* 356 2751
= 1 12543
= 12543 1
* 168 5
* 356 12546
* 356 17
* 618 12548
= 12549 628
refl 12547
law 12551
subst 12550 12546 569 1431 12552
+ 12076 2826
+ 10433 12554
+ 5 12555
= 1 12549
= 12549 1
+ 5 10433
* 2980 12559
* 2982 10416
= 12561 1
+ 12559 12554
+ 10416 1
+ 17 11771
= 12564 12565
spec 9710 10433 9711
spec 12566 12554 12567
* 51 12559
* 112 12559
+ 12569 12570
* 51 10416
* 127 10416
+ 12572 12573
= 12574 1
+ 12559 12570
+ 10416 12573
= 12577 12564
= 12573 1
+ 2826 12076
spec 2834 12076 2835
* 112 10433
+ 148 12582
* 127 10411
+ 146 12584
= 12585 1
+ 2826 12582
+ 2831 12584
= 12588 2832
= 12584 1
* 5 406
* 17 4479
= 12592 70
refl 12591
law 12594
subst 12593 406 10411 10797 12595
* 2826 17
* 2831 1
* 17 2839
= 12598 12599
spec 11807 112 11808
spec 12600 17 12601
* 148 17
* 146 112
= 12604 1076
refl 12603
law 12606
subst 12605 148 2826 2843 12607
= 1 12604
* 146 1
* 127 70
= 12610 12611
spec 4765 5 4766
spec 12612 17 12613
subst 12609 12603 12582 12614 12607
subst 12590 12603 12597 12608 12615
subst 12590 12597 12591 12602 12616
subst 12590 12591 12076 12596 12617
refl 12587
law 12619
subst 12589 12582 12076 12618 12620
+ 1 12584
= 12585 12622
refl 12583
law 12624
subst 12623 148 2826 2843 12625
subst 12586 12587 12580 12621 12626
* 127 25
+ 146 2839
= 12628 12629
* 252 8
+ 3064 2460
= 12631 12632
all 12633
spec 74 112 1431
spec 12634 5 12635
spec 12630 10433 12636
subst 12579 12583 12580 12627 12637
subst 12579 12580 12554 12581 12638
refl 12576
law 12640
subst 12578 12570 12554 12639 12641
+ 1 12573
= 12574 12643
= 12572 1
* 51 10433
+ 218 12646
+ 2273 11169
= 12648 1
+ 5 12646
+ 17 11169
= 12651 25
spec 56 10433 1431
refl 12650
law 12654
subst 12652 12646 10433 12653 12655
+ 1 11169
= 12648 12657
refl 12647
law 12659
subst 12658 218 5 2331 12660
subst 12649 12650 12559 12656 12661
spec 11189 10433 11195
subst 12645 12647 12559 12662 12663
refl 12571
law 12665
subst 12644 12569 12559 12664 12666
subst 12575 12576 12563 12642 12667
spec 3002 12559 3008
subst 12562 12571 12563 12668 12669
subst 12562 12563 12556 12568 12670
* 2980 12546
* 2982 12548
= 12673 3000
= 12548 1
* 4816 5
* 2980 17
= 12677 1
+ 218 69
+ 2273 406
= 12680 1
+ 5 69
+ 17 406
= 12683 25
refl 12682
law 12685
subst 12684 69 10433 11977 12686
= 12680 12101
refl 12679
law 12689
subst 12688 218 5 2331 12690
subst 12681 12682 12559 12687 12691
= 11269 11272
spec 3006 17 3007
spec 12693 5 12694
subst 12678 12679 12559 12692 12695
= 12548 3011
refl 12546
law 12698
subst 12697 168 4816 4859 12699
subst 12675 12676 12559 12696 12700
refl 12672
law 12702
subst 12674 12546 12559 12701 12703
* 1 12548
= 12549 12705
subst 12706 356 2980 3038 12552
subst 12558 12672 12560 12704 12707
subst 12558 12560 12556 12671 12708
subst 12557 12547 12556 12709 12552
* 4816 2977
+ 17 2831
* 2980 12712
= 12713 1
+ 10433 12076
+ 2977 12715
+ 10411 12175
+ 12712 12717
= 12718 1
+ 2826 12715
+ 5 12720
+ 2831 12717
+ 17 12722
= 12723 25
= 12722 1
+ 10433 12580
+ 2831 12175
+ 10411 12727
= 12728 11771
refl 12726
law 12730
subst 12729 12580 12554 12581 12731
+ 2831 11771
+ 10411 2832
= 12733 12734
+ 854 8
+ 854 1
+ 5 12737
= 12736 12738
all 12739
spec 34 2826 1431
spec 12740 10433 12741
spec 12735 12076 12742
subst 12725 12726 12555 12732 12743
refl 12721
law 12745
subst 12724 12720 12555 12744 12746
+ 12712 1
+ 17 2832
= 12748 12749
spec 9710 2826 9711
spec 12750 12715 12751
subst 12719 12721 12556 12747 12752
* 51 2977
* 17 2977
+ 12754 12755
* 51 12712
* 112 12712
+ 12757 12758
= 12759 1
+ 2977 12755
+ 12712 12758
= 12762 12748
= 12758 1
+ 69 12211
* 112 2831
+ 406 12766
= 12767 1
+ 10433 12211
+ 10411 12766
= 12770 11771
= 12766 1
* 10433 112
spec 11845 112 11846
* 406 127
= 12775 2840
refl 12221
law 12777
subst 12776 69 10433 11977 12778
= 1 12775
spec 12119 112 12120
subst 12780 12221 12211 12781 12778
subst 12772 12221 12773 12779 12782
subst 12772 12773 12076 12774 12783
refl 12769
law 12785
subst 12771 12211 12076 12784 12786
+ 1 12766
= 12767 12788
refl 12765
law 12790
subst 12789 69 10433 11977 12791
subst 12768 12769 12715 12787 12792
* 112 25
+ 406 311
= 12794 12795
spec 10627 5 10628
spec 12796 2826 12797
subst 12764 12765 12715 12793 12798
refl 12761
law 12800
subst 12763 12755 12715 12799 12801
+ 1 12758
= 12759 12803
= 12757 1
+ 218 11882
* 51 2831
+ 2273 12807
= 12808 1
+ 5 11882
+ 17 12807
= 12811 25
spec 56 2826 1431
refl 12810
law 12814
subst 12812 11882 2826 12813 12815
+ 1 12807
= 12808 12817
refl 12806
law 12819
subst 12818 218 5 2331 12820
subst 12809 12810 2977 12816 12821
spec 11189 2826 11195
subst 12805 12806 2977 12822 12823
refl 12756
law 12825
subst 12804 12754 2977 12824 12826
subst 12760 12761 12716 12802 12827
spec 12693 2977 12694
subst 12714 12756 12716 12828 12829
subst 12714 12716 12556 12753 12830
* 4816 2791
* 2980 2751
= 12833 11269
refl 12832
law 12835
subst 12834 2791 2977 3042 12836
* 1 2751
= 12543 12838
refl 12537
law 12840
subst 12839 168 4816 4859 12841
subst 12545 12832 12711 12837 12842
subst 12545 12711 12556 12831 12843
subst 12545 12556 12547 12710 12844
subst 12545 12547 6467 12553 12845
subst 12544 12537 6467 12846 12841
* 8000 1
= 12848 12418
= 1 12540
= 12540 1
* 569 356
* 12852 6467
* 576 618
* 12854 8000
* 1 8000
= 12855 12856
* 576 1
= 12858 4646
spec 66 569 1431
spec 12859 356 12860
refl 12853
law 12862
subst 12857 12852 6467 12861 12863
= 1 12855
* 12854 1
* 576 628
= 12866 12867
* 747 5
* 12869 1
* 747 59
= 12870 12871
all 12872
spec 86 569 1431
spec 12873 356 12874
spec 12868 6467 12875
subst 12865 12853 12538 12876 12863
subst 12851 12853 12360 12864 12877
refl 12538
law 12879
subst 12850 12538 12360 12878 12880
refl 12361
law 12882
subst 12849 12360 12538 12881 12883
subst 12542 6467 12537 12847 12884
* 2751 1
* 7029 12886
* 12543 12858
= 12887 12888
* 7075 59
* 747 1
* 625 12891
= 12890 12892
all 12893
* 5375 59
* 1049 70
= 12895 12896
all 12897
all 12898
spec 412 168 1431
spec 12899 569 12900
spec 12894 2791 12901
spec 12889 12401 12902
subst 12536 12539 12361 12885 12903
refl 12422
law 12905
subst 12535 12422 12361 12904 12906
refl 12416
law 12908
subst 12534 12361 12422 12907 12909
subst 12421 12424 12407 12532 12910
+ 12413 1
= 12414 12912
refl 12412
law 12914
subst 12913 12359 12362 1431 12915
subst 12415 12416 12407 12911 12916
+ 12394 1
* 8001 12918
+ 12413 12510
= 12919 12920
* 12383 8
+ 12384 12516
= 12922 12923
all 12924
spec 74 6468 1431
spec 12925 12402 12926
spec 12921 1 12927
subst 12410 12412 12407 12917 12928
mp 12408 12409 12929
intro 12930
mp 12400 12404 12931
intro 12932
mp 12392 1431 12933
intro 12934
gen 12935
mp 12365 12381 12936
intro 12937
dne 12938
mp 12358 1431 12939
intro 12940
gen 12941
mp 12279 12349 12942
intro 12943
dne 12944
mp 12276 1431 12945
intro 12946
gen 12947
mp 435 1431 12948
intro 12949
dne 12950
intro 12951
intro 12952
intro 12953
intro 12954
gen 12955
gen 12956
gen 12957
gen 12958
mp 458 12266 12959
intro 12960
* 4479 69
= 12962 1
* 112 83
* 112 69
* 127 12965
= 12966 1
* 112 10726
* 146 148
= 1 12969
spec 12612 70 12613
refl 408
law 12972
subst 12970 408 12968 12971 12973
= 12966 2839
= 12965 1
* 17 148
= 1 12977
= 12977 1
= 12977 70
refl 10726
law 12981
subst 12980 70 3011 11831 12982
subst 12979 12209 12072 12230 12983
subst 12978 10726 12072 12984 12982
* 17 64
= 12582 1
* 1 69
= 12591 59
refl 12988
law 12990
subst 12989 69 10433 11977 12991
* 3011 5
spec 11823 5 11824
* 70 5
= 12603 3011
refl 12995
law 12997
subst 12996 70 3011 11831 12998
= 1 12603
spec 11806 5 11836
subst 13000 12995 12986 13001 12998
subst 12987 12995 12993 12999 13002
subst 12987 12993 12988 12994 13003
subst 12987 12988 12072 12992 13004
= 12965 311
refl 83
law 13007
subst 13006 59 64 11799 13008
subst 12976 12986 12072 13005 13009
subst 12976 12072 10726 12985 13010
refl 12964
law 13012
subst 12975 83 10726 13011 13013
subst 12967 12968 408 12974 13014
spec 11105 59 11106
subst 12963 12964 408 13015 13016
gen 13017
gen 13018
gen 13019
gen 13020
mp 413 12961 13021
intro 13022
spec 395 1 1431
mp 302 13024 1431
* 168 1
* 17 11707
s 13027
= 13026 13028
imp 13029 89
all 13030
imp 13031 89
s 59
* 6 13033
= 13034 399
spec 13030 13033 1431
s 64
* 193 13037
* 1 1
* 1 13039
s 13040
= 13038 13041
subst 3944 5 193 1431 3952
* 6 5
s 13044
* 6709 13045
= 13046 1
+ 13039 13040
+ 13039 13048
+ 13039 13049
+ 1 13050
+ 1 13051
+ 1 13052
+ 51 13053
+ 51 13054
* 193 193
* 193 13056
s 13057
* 6 6
* 6 13059
s 13060
= 1 13061
= 13061 1
+ 13054 51
+ 397 398
+ 397 13065
+ 397 13066
+ 5 13067
+ 5 13068
+ 5 13069
+ 51 13070
+ 13071 51
= 13072 1
+ 13053 51
+ 51 13074
+ 13070 51
+ 51 13076
= 13077 289
= 13076 1
+ 51 13052
+ 1 13080
spec 11225 13052 11227
+ 13052 51
+ 1 13083
+ 13069 51
+ 5 13085
= 13086 8
= 13085 1
+ 51 13051
+ 1 13089
spec 11225 13051 11227
+ 13051 51
+ 1 13092
+ 13068 51
+ 5 13094
= 13095 8
= 13094 1
+ 51 13050
+ 1 13098
spec 11225 13050 11227
+ 13050 51
+ 1 13101
+ 13067 51
+ 5 13103
= 13104 8
= 13103 1
+ 51 13049
+ 13039 13107
+ 397 289
+ 397 1
+ 51 13110
= 13109 13111
+ 11707 8
+ 11707 1
+ 5 13114
= 13113 13115
all 13116
spec 34 13039 1431
spec 13117 51 13118
spec 13112 13049 13119
+ 13049 51
+ 13039 13121
+ 13066 51
+ 397 13123
= 13124 13110
= 13123 1
+ 51 13048
+ 13039 13127
spec 13112 13048 13119
+ 13048 51
+ 13039 13130
+ 13065 51
+ 397 13132
= 13133 13110
= 13132 1
+ 51 13040
+ 13039 13136
spec 13112 13040 13119
+ 13040 51
+ 13039 13139
+ 398 51
+ 397 13141
= 13142 13110
+ 398 1
+ 1 398
= 13144 13145
spec 15 13040 1431
spec 13146 51 13147
refl 13140
law 13149
subst 13143 13139 13136 13148 13150
+ 13065 1
+ 397 13144
= 13152 13153
+ 11707 5
+ 13155 1
= 13156 13113
all 13157
spec 23 13039 1431
spec 13158 13040 13159
spec 13154 51 13160
subst 13135 13140 13137 13151 13161
subst 13135 13137 13127 13138 13162
refl 13131
law 13164
subst 13134 13130 13127 13163 13165
+ 13066 1
+ 397 13152
= 13167 13168
spec 13158 13048 13159
spec 13169 51 13170
subst 13126 13131 13128 13166 13171
subst 13126 13128 13107 13129 13172
refl 13122
law 13174
subst 13125 13121 13107 13173 13175
+ 13067 1
+ 397 13167
= 13177 13178
spec 13158 13049 13159
spec 13179 51 13180
subst 13106 13122 13108 13176 13181
subst 13106 13108 13098 13120 13182
refl 13102
law 13184
subst 13105 13101 13098 13183 13185
+ 13068 1
+ 5 13177
= 13187 13188
spec 22 13050 9753
spec 13189 51 13190
subst 13097 13102 13099 13186 13191
subst 13097 13099 13089 13100 13192
refl 13093
law 13194
subst 13096 13092 13089 13193 13195
+ 13069 1
+ 5 13187
= 13197 13198
spec 22 13051 9753
spec 13199 51 13200
subst 13088 13093 13090 13196 13201
subst 13088 13090 13080 13091 13202
refl 13084
law 13204
subst 13087 13083 13080 13203 13205
+ 13070 1
+ 5 13197
= 13207 13208
spec 22 13052 9753
spec 13209 51 13210
subst 13079 13084 13081 13206 13211
subst 13079 13081 13054 13082 13212
refl 13075
law 13214
subst 13078 13074 13054 13213 13215
+ 13071 1
+ 51 13207
= 13217 13218
spec 11754 13053 11755
spec 13219 51 13220
subst 13073 13075 13055 13216 13221
s 13054
= 1 13072
+ 13054 0
s 13225
+ 13071 0
s 13227
= 13228 193
add0 13054
law 13230
refl 13226
law 13232
subst 13229 13225 13054 13231 13233
addS 13054 0
law 13235
subst 13073 13226 13223 13234 13236
refl 13064
law 13238
subst 13224 13064 13223 13237 13239
= 13061 193
= 13060 1
+ 1 13039
+ 1 13243
+ 51 13244
* 289 13245
+ 5 397
+ 5 13247
+ 51 13248
* 2304 13249
= 13250 1
+ 1 13049
+ 13245 13252
+ 5 13066
+ 13249 13254
= 13255 1
+ 13244 13252
+ 51 13257
+ 13248 13254
+ 51 13259
= 13260 289
= 13259 1
+ 13243 13252
+ 1 13263
+ 13247 13254
+ 5 13265
= 13266 8
= 13265 1
+ 13039 13252
+ 1 13269
+ 397 13254
+ 5 13271
= 13272 8
+ 397 8
+ 5 13110
= 13274 13275
spec 13117 1 13118
spec 13276 13049 13277
refl 13270
law 13279
subst 13273 13269 13051 13278 13280
+ 13247 1
= 13282 13275
spec 22 13039 9753
spec 13283 13252 13284
subst 13268 13270 13052 13281 13285
refl 13264
law 13287
subst 13267 13263 13052 13286 13288
+ 13248 1
+ 5 13282
= 13290 13291
spec 22 13243 9753
spec 13292 13252 13293
subst 13262 13264 13053 13289 13294
refl 13258
law 13296
subst 13261 13257 13053 13295 13297
+ 13249 1
+ 51 13290
= 13299 13300
spec 11754 13244 11755
spec 13301 13252 13302
subst 13256 13258 13054 13298 13303
* 51 13245
* 1 13245
+ 13305 13306
* 51 13249
* 5 13249
+ 13308 13309
= 13310 1
+ 13245 13306
+ 13249 13309
= 13313 13299
= 13309 1
* 1 13244
+ 52 13316
* 5 13248
+ 9804 13318
= 13319 1
+ 1 13316
+ 5 13318
= 13322 8
= 13318 1
* 1 13243
+ 13039 13325
* 5 13247
+ 397 13327
= 13328 13110
* 5 8
+ 397 59
= 13330 13331
spec 73 1 9857
spec 13332 13039 13333
refl 13326
law 13335
subst 13329 13325 13048 13334 13336
spec 13332 13243 13333
subst 13324 13326 13049 13337 13338
refl 13321
law 13340
subst 13323 13316 13049 13339 13341
+ 1 13318
= 13319 13343
refl 13317
law 13345
subst 13344 52 1 9865 13346
subst 13320 13321 13252 13342 13347
spec 9872 13244 9873
subst 13315 13317 13252 13348 13349
refl 13312
law 13351
subst 13314 13306 13252 13350 13352
+ 1 13309
= 13310 13354
= 13308 1
* 51 13244
+ 11879 13357
* 51 13248
+ 11879 13359
= 13360 1
+ 51 13357
+ 51 13359
= 13363 289
= 13359 1
* 51 13243
+ 55 13366
* 51 13247
+ 218 13368
= 13369 1
+ 1 13366
+ 5 13368
= 13372 8
= 13368 1
* 51 13039
+ 55 13375
* 51 397
+ 218 13377
= 13378 1
+ 1 13375
+ 5 13377
= 13381 8
spec 56 13039 1431
refl 13380
law 13384
subst 13382 13375 13039 13383 13385
+ 1 13377
= 13378 13387
refl 13376
law 13389
subst 13388 55 1 10341 13390
subst 13379 13380 13243 13386 13391
spec 11193 1 11194
spec 11192 13039 13393
subst 13374 13376 13243 13392 13394
refl 13371
law 13396
subst 13373 13366 13243 13395 13397
+ 1 13368
= 13369 13399
refl 13367
law 13401
subst 13400 55 1 10341 13402
subst 13370 13371 13244 13398 13403
spec 11192 13243 13393
subst 13365 13367 13244 13404 13405
refl 13362
law 13407
subst 13364 13357 13244 13406 13408
+ 1 13359
= 13360 13410
refl 13358
law 13412
subst 13411 11879 51 11894 13413
subst 13361 13362 13245 13409 13414
spec 11901 13244 11902
subst 13356 13358 13245 13415 13416
refl 13307
law 13418
subst 13355 13305 13245 13417 13419
subst 13311 13312 13253 13353 13420
spec 3006 1 3007
spec 3005 13245 13422
subst 13251 13307 13253 13421 13423
subst 13251 13253 13054 13304 13424
* 289 13056
* 2304 13059
= 13427 3003
= 13059 1
* 289 289
* 2304 2304
= 13431 1
+ 289 13243
spec 11753 13243 12316
* 1 289
+ 11899 13435
* 51 2304
* 5 2304
+ 13437 13438
= 13439 1
+ 289 13435
+ 2304 13438
= 13442 11752
= 13438 1
+ 52 13039
+ 9804 397
+ 1 397
= 13446 13447
refl 13445
law 13449
subst 13448 52 1 9865 13450
spec 9872 1 9873
subst 13444 13445 13243 13451 13452
refl 13441
law 13454
subst 13443 13435 13243 13453 13455
+ 1 13438
= 13439 13457
= 13437 1
+ 11879 218
= 13460 1
+ 51 55
+ 51 218
= 13463 289
refl 13462
law 13465
subst 13464 55 1 10341 13466
+ 1 218
= 13460 13468
refl 11900
law 13470
subst 13469 11879 51 11894 13471
subst 13461 13462 289 13467 13472
spec 11901 1 11902
subst 13459 11900 289 13473 13474
refl 13436
law 13476
subst 13458 11899 289 13475 13477
subst 13440 13441 13433 13456 13478
spec 3005 289 13422
subst 13432 13436 13433 13479 13480
subst 13432 13433 13245 13434 13481
* 289 193
* 2304 6
= 13484 3003
refl 13483
law 13486
subst 13485 193 289 12338 13487
* 1 6
= 13059 13489
refl 13056
law 13491
subst 13490 193 289 12338 13492
subst 13429 13483 13430 13488 13493
subst 13429 13430 13245 13482 13494
refl 13426
law 13496
subst 13428 13056 13245 13495 13497
* 1 13059
= 13060 13499
refl 13057
law 13501
subst 13500 193 289 12338 13502
subst 13242 13426 13246 13498 13503
subst 13242 13246 13054 13425 13504
refl 13058
law 13506
subst 13241 13057 13054 13505 13507
subst 13063 13223 13064 13240 13508
subst 13063 13064 13055 13222 13509
subst 13062 13058 13055 13510 13507
+ 51 289
+ 51 13243
* 13512 13513
+ 51 2304
+ 51 13247
* 13515 13516
= 13517 1
+ 1 13252
+ 51 13519
+ 13513 13520
+ 5 13254
+ 51 13522
+ 13516 13523
= 13524 1
+ 13243 13520
+ 51 13526
+ 13247 13523
+ 51 13528
= 13529 289
= 13528 1
+ 13039 13520
+ 1 13532
+ 397 13523
+ 5 13534
= 13535 8
= 13534 1
+ 13039 13519
+ 51 13538
+ 397 13522
+ 51 13540
= 13541 289
= 13540 1
spec 13276 13252 13277
subst 13543 13270 13052 13281 13544
refl 13539
law 13546
subst 13542 13538 13052 13545 13547
spec 13112 13519 13119
subst 13537 13539 13080 13548 13549
refl 13533
law 13551
subst 13536 13532 13080 13550 13552
spec 13283 13520 13284
subst 13531 13533 13081 13553 13554
subst 13531 13081 13054 13082 13555
refl 13527
law 13557
subst 13530 13526 13054 13556 13558
+ 13516 1
+ 51 13282
= 13560 13561
spec 11754 13243 11755
spec 13562 13520 13563
subst 13525 13527 13055 13559 13564
* 51 13513
* 289 13513
+ 13566 13567
* 51 13516
* 2304 13516
+ 13569 13570
= 13571 1
+ 13513 13567
+ 13516 13570
= 13574 13560
= 13570 1
+ 1 13048
+ 13513 13577
+ 5 13065
+ 13516 13579
= 13580 1
+ 13243 13577
+ 51 13582
+ 13247 13579
+ 51 13584
= 13585 289
= 13584 1
+ 13039 13577
+ 1 13588
+ 397 13579
+ 5 13590
= 13591 8
spec 13276 13048 13277
refl 13589
law 13594
subst 13592 13588 13252 13593 13595
spec 13283 13577 13284
subst 13587 13589 13519 13596 13597
refl 13583
law 13599
subst 13586 13582 13519 13598 13600
spec 13562 13577 13563
subst 13581 13583 13520 13601 13602
* 1 13513
+ 13566 13604
* 5 13516
+ 13569 13606
= 13607 1
+ 13513 13604
+ 13516 13606
= 13610 13560
= 13606 1
+ 52 13325
+ 9804 13327
= 13614 1
+ 1 13325
+ 5 13327
= 13617 8
refl 13616
law 13619
subst 13618 13325 13048 13334 13620
+ 1 13327
= 13614 13622
refl 13613
law 13624
subst 13623 52 1 9865 13625
subst 13615 13616 13577 13621 13626
spec 9872 13243 9873
subst 13612 13613 13577 13627 13628
refl 13609
law 13630
subst 13611 13604 13577 13629 13631
+ 1 13606
= 13607 13633
= 13569 1
+ 11879 13366
+ 11879 13368
= 13637 1
+ 51 13366
+ 51 13368
= 13640 289
refl 13639
law 13642
subst 13641 13366 13243 13395 13643
= 13637 13399
refl 13636
law 13646
subst 13645 11879 51 11894 13647
subst 13638 13639 13513 13644 13648
spec 11901 13243 11902
subst 13635 13636 13513 13649 13650
refl 13605
law 13652
subst 13634 13566 13513 13651 13653
subst 13608 13609 13578 13632 13654
spec 3005 13513 13422
subst 13576 13605 13578 13655 13656
subst 13576 13578 13520 13603 13657
refl 13573
law 13659
subst 13575 13567 13520 13658 13660
+ 1 13570
= 13571 13662
refl 13568
law 13664
subst 13663 13566 13513 13651 13665
subst 13572 13573 13521 13661 13666
* 13515 1
+ 55 3003
= 13668 13669
spec 3006 289 3007
spec 13670 13513 13671
subst 13518 13568 13521 13667 13672
subst 13518 13521 13055 13565 13673
* 193 1
s 13675
* 13512 13676
* 13515 13045
= 13678 13668
= 13045 1
+ 13243 51
+ 13247 51
= 13682 1
+ 51 13039
+ 1 13684
spec 11225 13039 11227
+ 13039 51
+ 1 13687
+ 397 51
+ 5 13689
= 13690 8
= 13110 13447
spec 15 13039 1431
spec 13692 51 13693
refl 13688
law 13695
subst 13691 13687 13684 13694 13696
spec 13283 51 13284
subst 13683 13688 13685 13697 13698
subst 13683 13685 13513 13686 13699
s 13243
= 1 13682
+ 13243 0
s 13703
+ 13247 0
s 13705
= 13706 193
add0 13243
law 13708
refl 13704
law 13710
subst 13707 13703 13243 13709 13711
addS 13243 0
law 13713
subst 13683 13704 13701 13712 13714
refl 13681
law 13716
subst 13702 13681 13701 13715 13717
= 13045 193
= 13044 1
* 289 1
* 2304 5
= 13722 1
+ 55 13039
+ 218 397
= 13725 13447
refl 13724
law 13727
subst 13726 55 1 10341 13728
spec 3005 1 13422
subst 13723 13724 13243 13729 13730
= 13044 64
refl 13675
law 13733
subst 13732 193 289 12338 13734
subst 13720 13721 13243 13731 13735
refl 13676
law 13737
subst 13719 13675 13243 13736 13738
subst 13680 13701 13681 13718 13739
subst 13680 13681 13513 13700 13740
refl 13677
law 13742
subst 13679 13676 13513 13741 13743
* 1 13045
= 13046 13745
s 193
= 6709 1
+ 289 51
+ 2304 51
= 13750 1
+ 51 2837
+ 51 2307
= 13753 289
refl 13752
law 13755
subst 13754 2837 289 12321 13756
spec 11753 51 12316
subst 13751 13752 13512 13757 13758
s 289
= 1 13750
+ 289 0
s 13762
+ 2304 0
s 13764
= 13765 193
add0 289
law 13767
refl 13763
law 13769
subst 13766 13762 289 13768 13770
addS 289 0
law 13772
subst 13751 13763 13760 13771 13773
refl 13749
law 13775
subst 13761 13749 13760 13774 13776
= 6709 193
refl 13747
law 13779
subst 13778 193 289 12338 13780
subst 13748 13760 13749 13777 13781
subst 13748 13749 13512 13759 13782
* 13747 13676
refl 13784
law 13785
subst 13746 13747 13512 13783 13786
subst 13047 13677 13514 13744 13787
subst 13047 13514 13055 13674 13788
subst 13047 13055 13058 13511 13789
subst 13042 193 5 13043 13790
mp 13035 13036 13791
intro 13792
mp 13032 1431 13793
intro 13794
gen 13795
mp 196 13025 13796
intro 13797
dne 13798
intro 13799
gen 13800
mp 405 13023 13801
intro 13802
spec 198 1 1431
mp 302 3857 1431
mp 3853 13805 3864
intro 13806
mp 192 13804 13807
intro 13808
gen 13809
mp 396 13803 13810
intro 13811
imp 383 89
all 13813
= 8390 17
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 673 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
* 193 5
spec 373 13825 1431
spec 13824 17 13826
imp 681 89
all 13828
imp 13829 89
spec 13828 1 1431
imp 8397 681
* 438 1
+ 13833 5
= 13834 569
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 6203 13839
imp 13840 89
imp 13841 6212
all 13842
= 376 576
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 242 13848
imp 13849 89
= 576 244
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 242 13855
imp 13856 89
imp 13850 13857
all 13858
all 13859
spec 387 112 1431
spec 13860 17 13861
spec 13843 5 13862
spec 13832 1 13863
mp 383 13864 1431
mp 251 13831 13865
intro 13866
mp 13830 1431 13867
intro 13868
gen 13869
mp 13814 13827 13870
intro 13871
dne 13872
gen 13873
gen 13874
gen 13875
mp 394 13812 13876
intro 13877
mp 382 1431 8536
intro 13879
dne 13880
mp 242 1431 13881
mp 380 1431 1431
intro 13883
intro 13884
mp 382 1431 13885
intro 13886
dne 13887
spec 521 1 1431
= 252 1
= 1 8549
subst 13891 376 127 1431 8560
subst 13890 376 244 8561 13892
mp 245 13889 13893
intro 13894
mp 523 1431 13895
intro 13896
gen 13897
mp 379 13888 13898
intro 13899
dne 13900
mp 248 13882 13901
intro 13902
intro 13903
gen 13904
gen 13905
gen 13906
gen 13907
mp 388 13878 13908
intro 13909
= 362 168
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 360 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 372 13920
all 13921
= 7 168
imp 13923 89
all 13924
imp 13925 89
+ 13026 5
= 13927 0
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
imp 13926 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
ind 372
+ 58 0
= 13939 0
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 293 13944
imp 13945 89
spec 13935 0 1431
mp 293 1431 12281
* 193 0
+ 13949 0
= 13950 0
spec 13941 0 1431
* 6 0
+ 13953 0
= 13954 1
mul0 193
law 13956
add0 13949
law 13958
subst 13955 13949 0 13957 13959
mp 13951 13952 13960
intro 13961
mp 13943 13948 13962
intro 13963
mp 13946 13947 13964
intro 13965
mp 13937 13938 13966
+ 628 5
= 13968 356
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 11384 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
mp 366 1431 1431
intro 13979
intro 13980
mp 368 1431 13981
intro 13982
dne 13983
+ 8597 5
= 13985 618
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 11471 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
= 6 356
imp 13996 89
= 1891 618
imp 13998 89
all 13999
imp 14000 89
+ 628 168
= 14002 356
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14001 14007
imp 14008 89
spec 13993 6 1431
imp 2300 89
= 1928 5
imp 14012 89
all 14013
imp 14014 89
imp 14011 14015
imp 1442 14016
spec 210 6 1431
spec 14017 356 14018
mp 7731 14019 1431
mp 13997 14020 1431
mp 14001 1431 14021
+ 361 6
= 14023 168
spec 14004 1 1431
+ 625 168
= 14026 1
s 362
s 8582
= 14029 193
refl 14028
law 14031
subst 14030 362 17 1431 14032
addS 361 5
law 14034
subst 14027 14028 168 14033 14035
mp 14024 14025 14036
intro 14037
mp 14006 14022 14038
intro 14039
mp 14009 14010 14040
intro 14041
mp 13995 1431 14042
intro 14043
+ 628 0
= 14045 356
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 9329 14050
imp 14051 89
spec 13993 0 1431
spec 293 112 1431
mp 9329 1431 14054
* 356 193
+ 14056 0
= 14057 168
spec 14047 193 1431
+ 9018 0
= 14060 1
+ 361 356
= 8864 1
+ 64 1
+ 64 168
= 14064 14065
= 1 618
= 1 168
refl 6
law 14069
subst 14068 6 356 1431 14070
refl 356
law 14072
subst 14067 356 6 14071 14073
+ 58 6
refl 14075
law 14076
subst 14066 6 356 14074 14077
subst 14063 14023 168 14036 14078
mulS 356 1
law 14080
add0 14056
law 14082
subst 14061 14056 14062 14081 14083
subst 14061 14062 168 14079 14084
mp 14058 14059 14085
intro 14086
mp 14049 14055 14087
intro 14088
mp 14052 14053 14089
intro 14090
mp 13995 1431 14091
intro 14092
mp 13997 14044 14093
intro 14094
dne 14095
mp 13995 1431 14096
intro 14097
gen 14098
mp 365 13984 14099
intro 14100
dne 14101
intro 14102
mp 368 1431 8755
intro 14104
dne 14105
mp 360 14103 14106
mp 13978 1431 14107
intro 14108
gen 14109
mp 371 1431 14110
intro 14111
dne 14112
intro 14113
gen 14114
mp 13922 13967 14115
gen 14116
mp 374 13910 14117
intro 14118
= 8 356
imp 14120 89
all 14121
imp 14122 89
imp 14123 341
imp 302 14124
all 14125
imp 14126 345
imp 14127 89
imp 14128 89
imp 302 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 353 14134
all 14135
imp 1365 341
imp 302 14137
all 14138
imp 14139 200
imp 14140 89
imp 14141 89
imp 302 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
ind 353
= 59 168
imp 14149 89
all 14150
imp 14151 89
imp 1365 14152
imp 302 14153
all 14154
imp 102 89
imp 14155 14156
imp 14157 89
imp 14158 89
imp 293 14159
imp 14160 89
spec 14145 193 1431
= 289 0
imp 14163 89
all 14164
imp 14165 89
spec 181 0 1431
spec 2440 1 2441
spec 2439 0 14168
mp 302 14169 1431
mp 1365 14170 1431
mp 14166 14167 14171
intro 14172
dne 14173
intro 14174
intro 14175
gen 14176
mp 14155 1431 14177
mp 102 14178 8372
intro 14179
mp 14158 13948 14180
intro 14181
mp 14161 14162 14182
intro 14183
mp 14147 14148 14184
= 8 618
imp 14186 89
all 14187
imp 14188 89
imp 14189 341
imp 302 14190
all 14191
imp 692 89
imp 14192 14193
imp 14194 89
imp 14195 89
imp 302 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
* 5 168
= 289 14202
imp 14203 89
all 14204
imp 14205 89
* 17 356
= 59 14207
imp 14208 89
all 14209
imp 14210 89
imp 14123 14211
imp 302 14212
all 14213
= 113 14202
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14214 14219
imp 14220 89
imp 14221 89
imp 14206 14222
imp 14223 89
spec 14199 13489 1431
= 289 168
imp 14226 89
all 14227
imp 14228 89
spec 308 6 3954
mp 302 14230 1431
spec 293 5 1431
mp 14229 14231 14232
mp 14206 1431 14233
imp 14068 89
= 70 112
imp 14236 89
all 14237
imp 14238 89
= 70 148
imp 14240 89
all 14241
imp 14242 89
imp 14239 14243
spec 322 1 1431
spec 321 5 14245
spec 14244 168 14246
imp 421 473
imp 302 14248
spec 14249 1 1431
mp 302 14250 1431
spec 324 17 11590
spec 209 168 9113
mp 14123 14253 1431
mp 14235 14254 1431
mp 360 14252 14255
mp 337 14251 14256
mp 341 14247 14257
mp 14211 1431 14258
intro 14259
= 64 14202
spec 14209 5 1431
= 3011 14207
subst 1828 1 168 1431 1877
* 1 356
= 361 14265
spec 66 168 1431
spec 14266 5 14267
subst 14263 168 1 14264 14268
mp 14261 14262 14269
intro 14270
mp 14211 1431 14271
intro 14272
mp 14235 14260 14273
intro 14274
dne 14275
intro 14276
intro 14277
gen 14278
mp 14214 1431 14279
= 8 14202
imp 14281 89
all 14282
imp 14283 89
spec 5975 1 5976
spec 3549 13489 14285
mp 121 14286 1431
spec 332 1 1431
spec 331 6 14288
mp 14229 14289 14232
mp 14284 14287 14290
mp 14218 14280 14291
intro 14292
mp 14221 14234 14293
intro 14294
mp 14224 14225 14295
intro 14296
intro 14297
mp 121 1431 1431
intro 14299
intro 14300
mp 346 1431 14301
intro 14302
dne 14303
mp 121 14298 14304
intro 14305
mp 344 1431 1431
intro 14307
intro 14308
mp 346 1431 14309
intro 14310
dne 14311
mp 344 14306 14312
intro 14313
mp 347 1431 1431
intro 14315
intro 14316
mp 349 1431 14317
intro 14318
dne 14319
mp 347 14314 14320
intro 14321
mp 349 1431 7693
intro 14323
dne 14324
mp 302 14322 14325
intro 14326
mp 350 14327 1431
mp 14201 1431 14328
intro 14329
gen 14330
mp 352 1431 14331
intro 14332
dne 14333
intro 14334
gen 14335
mp 14136 14185 14336
gen 14337
mp 355 14119 14338
intro 14339
+ 9807 1
= 14341 69
imp 14342 89
all 14343
imp 14344 89
= 25 9807
imp 14346 89
all 14347
imp 14348 89
= 113 10614
imp 14350 89
all 14351
imp 14352 89
+ 10614 1
= 14354 5
imp 14355 89
all 14356
imp 14357 89
imp 14358 121
imp 14353 14359
spec 3550 9804 3551
spec 14360 59 14361
= 5 9804
spec 9120 9804 9121
= 1 9807
refl 9804
law 14366
subst 14365 9804 5 4558 14367
mp 14363 14364 14368
mp 14349 14362 14369
= 14354 148
imp 14371 89
all 14372
imp 14373 89
imp 302 14374
imp 11406 14375
= 147 2378
imp 14377 89
all 14378
imp 14379 89
imp 108 14380
imp 9321 14381
all 14382
= 1273 112
imp 14384 89
all 14385
imp 14386 89
= 2343 148
imp 14388 89
all 14389
imp 14390 89
imp 108 14391
imp 14387 14392
all 14393
all 14394
spec 157 5 1431
spec 14395 5 14396
spec 14383 51 14397
spec 14376 1 14398
mp 2385 14399 2452
mp 302 14400 1431
mp 14345 14370 14401
intro 14402
gen 14403
gen 14404
mp 333 14340 14405
intro 14406
+ 2311 1
= 14408 2307
imp 14409 89
all 14410
imp 14411 89
= 4892 18
imp 14413 89
all 14414
imp 14415 89
imp 14416 3547
all 14417
spec 166 5 1431
spec 14418 1 14419
spec 164 51 14420
= 169 2307
imp 14422 89
all 14423
imp 14424 89
= 14408 168
imp 14426 89
all 14427
imp 14428 89
+ 3014 1
= 14430 356
imp 14431 89
all 14432
imp 14433 89
= 14430 5
imp 14435 89
all 14436
imp 14437 89
imp 1442 14438
imp 14434 14439
+ 3019 1
= 14441 17
imp 14442 89
all 14443
imp 14444 89
= 14441 5
imp 14446 89
all 14447
imp 14448 89
imp 108 14449
imp 14445 14450
all 14451
spec 125 2307 1431
spec 14452 6 14453
spec 14440 2837 14454
= 2307 6
imp 2313 14438
spec 110 2307 1431
spec 14457 6 14458
subst 14068 6 2304 2338 14070
subst 2313 2304 6 14460 2310
mp 14456 14459 14461
mp 14429 14455 14462
= 7 2307
imp 14464 89
all 14465
imp 14466 89
= 722 168
imp 14468 89
all 14469
imp 14470 89
imp 186 1442
imp 14471 14472
spec 2269 193 2270
spec 14473 2837 14474
mp 173 14475 1431
= 193 2837
imp 12319 186
spec 110 193 1431
spec 14478 2837 14479
subst 12322 2837 289 12321 12336
subst 12319 289 2837 14481 12338
mp 14477 14480 14482
mp 14467 14476 14483
mp 14425 14463 14484
mp 14412 14421 14485
intro 14486
gen 14487
gen 14488
mp 326 14407 14489
intro 14490
= 2839 406
imp 14492 89
all 14493
imp 14494 89
* 112 64
= 14496 69
spec 14493 64 1431
* 127 10433
= 14499 1
* 311 5
* 2378 17
= 14502 3011
refl 14501
law 14504
subst 14503 311 17 1431 14505
= 1 14502
spec 4761 5 4767
subst 14507 14501 14496 14508 14505
subst 14500 14501 69 14506 14509
mp 14497 14498 14510
intro 14511
mp 14495 1431 14512
intro 14513
gen 14514
mp 314 1431 14515
intro 14516
dne 14517
intro 14518
gen 14519
gen 14520
gen 14521
mp 323 14491 14522
intro 14523
+ 11879 1
= 14525 69
imp 14526 89
all 14527
imp 14528 89
= 289 11879
imp 14530 89
all 14531
imp 14532 89
= 14525 5
imp 14534 89
all 14535
imp 14536 89
imp 14537 302
imp 14533 14538
spec 2440 11879 2441
spec 14539 59 14540
= 51 11879
= 51 1
imp 14543 302
spec 110 51 1431
spec 14544 11879 14545
= 1 11879
refl 11879
law 14548
subst 14547 11879 51 11894 14549
mp 14542 14546 14550
mp 14533 14541 14551
= 14525 148
imp 14553 89
all 14554
imp 14555 89
imp 302 14556
imp 550 14557
= 9340 2378
imp 14559 89
all 14560
imp 14561 89
imp 108 14562
imp 417 14563
all 14564
spec 9355 5 9356
spec 14565 51 14566
spec 14558 1 14567
mp 298 14568 1431
mp 302 14569 1431
mp 14529 14552 14570
intro 14571
intro 14572
gen 14573
gen 14574
mp 310 14524 14575
intro 14576
imp 97 293
spec 175 0 1431
spec 14578 1 14579
mp 97 14580 3525
gen 14581
mp 294 14577 14582
intro 14583
= 51 225
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 223 14589
imp 14590 89
= 51 244
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 242 14596
imp 14597 89
s 935
+ 14599 1
= 14600 258
imp 14601 89
all 14602
imp 14603 89
+ 263 935
= 51 14605
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 14604 14610
imp 14611 89
imp 14598 14612
imp 236 14613
all 14614
all 14615
imp 14591 89
imp 14616 14617
imp 14618 89
imp 14619 89
imp 14591 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
spec 285 51 1431
s 11879
= 217 14627
imp 14628 89
all 14629
imp 14630 89
* 1 14627
+ 14632 51
= 51 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14631 14638
imp 14639 89
* 168 51
s 14641
= 7 14642
imp 14643 89
all 14644
imp 14645 89
* 1 14642
+ 14647 5
= 51 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14646 14653
imp 14654 89
+ 2849 1
* 256 51
s 14657
= 14656 14658
imp 14659 89
all 14660
imp 14661 89
* 1 14658
+ 14663 2826
= 51 14664
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 14662 14669
imp 14670 89
imp 14655 14671
imp 236 14672
all 14673
all 14674
imp 14640 89
imp 14675 14676
imp 14677 89
imp 14678 89
imp 14640 14679
imp 14680 89
spec 14623 51 1431
+ 216 0
= 14683 14627
spec 14629 0 1431
= 14683 1
+ 51 51
= 1 14627
= 14627 1
= 1 14687
= 14687 1
+ 51 0
s 14692
= 14693 193
add0 51
law 14695
refl 14693
law 14697
subst 14694 14692 51 14696 14698
addS 51 0
law 14700
subst 14691 14693 216 14699 14701
refl 14687
law 14703
subst 14690 14687 216 14702 14704
= 14627 193
refl 14627
law 14707
subst 14706 11879 51 11894 14708
subst 14689 216 14687 14705 14709
subst 14688 14627 14687 14710 14708
+ 14687 0
add0 14687
law 14713
= 14683 12324
refl 14683
law 14716
subst 14715 216 14687 14705 14717
subst 14686 14712 14687 14714 14718
subst 14686 14687 14627 14711 14719
mp 14684 14685 14720
intro 14721
mp 14631 1431 14722
* 0 14627
+ 14724 51
= 51 14725
spec 14635 0 1431
= 1 14725
= 14725 1
+ 0 51
spec 3 51 1431
= 14725 2837
= 14724 1
* 0 14687
spec 49 14687 1431
= 14724 48
refl 14724
law 14737
subst 14736 14627 14687 14710 14738
subst 14733 14734 0 14735 14739
refl 14725
law 14741
subst 14732 14724 0 14740 14742
subst 14729 14730 51 14731 14743
subst 14728 14725 51 14744 14742
mp 14726 14727 14745
intro 14746
mp 14637 14723 14747
intro 14748
mp 14640 1431 14749
mp 14675 1431 7787
mp 14640 14751 14749
intro 14752
mp 14678 14750 14753
intro 14754
mp 14681 14682 14755
intro 14756
mp 14625 14626 14757
intro 14758
gen 14759
mp 288 14584 14760
intro 14761
spec 2269 1 2270
spec 11361 5 14763
spec 6690 1 6691
mp 108 14765 1431
mp 187 14766 1431
mp 186 14764 14767
mp 204 14768 1431
mp 7768 7769 14769
intro 14770
dne 14771
intro 14772
intro 14773
gen 14774
gen 14775
mp 215 14762 14776
intro 14777
mp 192 13804 1431
spec 1396 1 1431
+ 618 5
= 14781 1
= 1 133
refl 135
law 14784
subst 14783 135 17 1431 14785
subst 5275 17 135 14786 5283
= 14781 128
+ 51 4843
+ 112 193
+ 127 6
= 1 14791
= 14791 1
+ 127 2304
= 14794 1
+ 51 4891
= 14796 289
spec 3016 1 3017
refl 4871
law 14799
subst 14797 113 4843 14798 14800
+ 127 289
+ 51 128
= 14802 14803
spec 10200 51 10201
spec 14804 1 14805
subst 14795 4871 14789 14801 14806
= 14791 128
refl 14790
law 14809
subst 14808 193 289 12338 14810
subst 14793 4870 14789 14807 14811
subst 14792 14790 14789 14812 14810
+ 2980 1
+ 2982 5
= 14815 1
+ 2982 1
= 14817 14803
spec 11754 112 11755
spec 14818 1 14819
subst 14816 4871 14789 14801 14820
= 14781 13
refl 722
law 14823
subst 14822 356 2980 3038 14824
subst 14782 14814 14789 14821 14825
subst 14782 14789 14790 14813 14826
subst 14788 193 5 13043 14827
subst 14782 135 17 14787 14828
mp 1382 14780 14829
intro 14830
mp 1398 1431 14831
intro 14832
gen 14833
mp 196 14779 14834
intro 14835
dne 14836
mp 1385 1431 14837
intro 14838
= 112 113
subst 14840 0 1 3864 4595
subst 5845 25 5 1431 14841
mp 37 1431 14842
intro 14843
dne 14844
mp 1385 1431 14845
intro 14846
mp 192 14839 14847
intro 14848
dne 14849
mp 1385 1431 14850
intro 14851
gen 14852
mp 107 1431 14853
intro 14854
dne 14855
intro 14856
intro 14857
gen 14858
gen 14859
mp 211 14778 14860
intro 14861
imp 186 89
= 8 168
imp 14864 89
all 14865
imp 14866 89
imp 14863 14867
all 14868
imp 206 14869
all 14870
imp 97 89
imp 14872 1365
all 14873
ind 206
mp 97 1431 3525
intro 14876
dne 14877
intro 14878
gen 14879
mp 14874 14875 14880
= 25 356
imp 14882 89
all 14883
imp 14884 89
spec 175 1 1431
spec 174 17 14886
imp 14193 421
spec 14888 1 1431
= 619 6
imp 14890 89
all 14891
imp 14892 89
imp 692 14893
spec 175 17 1431
spec 14894 1 14895
mp 121 14896 1431
subst 1381 193 5 13043 14897
mp 1385 1431 14898
intro 14899
mp 345 14889 14900
mp 337 14887 14901
subst 14189 193 5 13043 14902
mp 14885 1431 14903
intro 14904
gen 14905
mp 196 14779 14906
intro 14907
dne 14908
mp 14867 1431 14909
intro 14910
spec 97 6 1431
subst 14123 0 1 3864 14912
mp 14867 1431 14913
intro 14914
mp 192 14911 14915
intro 14916
dne 14917
intro 14918
gen 14919
intro 14920
gen 14921
mp 14871 14881 14922
mp 207 14862 14923
intro 14924
= 193 0
imp 14926 89
= 6 193
imp 14928 89
all 14929
imp 14930 89
imp 14927 14931
imp 198 14932
all 14933
= 0 0
imp 14935 89
= 0 193
imp 14937 89
all 14938
imp 14939 89
imp 14936 14940
ind 198
mp 14935 1431 5992
intro 14943
dne 14944
intro 14945
mp 14941 14942 14946
= 193 193
spec 14929 1 1431
refl 193
law 14950
mp 14948 14949 14951
intro 14952
intro 14953
intro 14954
gen 14955
mp 14934 14947 14956
mp 199 14925 14957
intro 14958
mp 186 14764 1431
spec 110 1 1431
spec 109 5 14961
subst 3944 5 1 1431 3952
mp 1828 14962 14963
mp 204 14960 14964
mp 7768 7769 14965
intro 14966
intro 14967
gen 14968
gen 14969
mp 190 14959 14970
intro 14971
nz 1
law 14973
+ 5 193
= 14975 2314
+ 1 6
= 14977 12324
= 6 0
imp 14978 14979
+ 1 168
= 14981 13
= 168 5
imp 14982 14983
all 14984
spec 46 193 1431
spec 14985 0 14986
spec 14980 5 14987
+ 17 6
= 14989 1
= 1 2316
refl 2314
law 14992
subst 14991 2314 5 2320 14993
subst 12295 5 2314 14994 1431
+ 17 2304
= 14996 1
+ 17 289
= 14998 12304
spec 10044 51 10045
spec 14999 1 15000
subst 14997 11224 12292 12302 15001
= 14989 25
refl 14975
law 15004
subst 15003 193 289 12338 15005
subst 14990 11223 12292 15002 15006
subst 14990 12292 7 12314 15007
subst 14990 7 2314 14995 15008
mp 14976 14988 15009
mp 14926 14974 15010
mp 89 1431 15011
intro 15012
gen 15013
mp 179 1431 15014
intro 15015
dne 15016
intro 15017
gen 15018
mp 182 14972 15019
intro 15020
spec 14469 1 1431
+ 356 5
= 15023 193
= 1 135
refl 25
law 15026
subst 15025 25 5 1431 15027
subst 3944 5 25 15028 3952
= 15023 1
+ 51 42
s 25
s 135
= 1 15033
= 15033 1
+ 42 51
+ 5 112
+ 15037 51
= 15038 1
+ 1 4816
spec 11225 17 11227
+ 1 2311
+ 5 3014
= 15043 8
refl 15042
law 15045
subst 15044 2311 4816 4846 15046
+ 15037 1
= 15048 10042
spec 22 17 9753
spec 15049 51 15050
subst 15039 15042 15040 15047 15051
subst 15039 15040 15031 15041 15052
s 42
= 1 15038
+ 42 0
s 15056
+ 15037 0
s 15058
= 15059 193
add0 42
law 15061
refl 15057
law 15063
subst 15060 15056 42 15062 15064
addS 42 0
law 15066
subst 15039 15057 15054 15065 15067
refl 15036
law 15069
subst 15055 15036 15054 15068 15070
= 15033 193
spec 4844 1 4845
refl 15032
law 15074
subst 15072 25 42 15073 15075
subst 15035 15054 15036 15071 15076
subst 15035 15036 15031 15053 15077
subst 15034 15032 15031 15078 15075
+ 2980 5
= 15080 1
+ 51 135
= 15082 289
refl 12304
law 15084
subst 15083 25 42 15073 15085
= 14814 4871
spec 11754 17 11755
spec 15087 1 15088
subst 15081 12304 15031 15086 15089
= 15023 13
refl 169
law 15092
subst 15091 168 4816 4859 15093
subst 15030 12303 15031 15090 15094
subst 15030 15031 15032 15079 15095
subst 15024 25 5 15029 15096
mp 170 15022 15097
intro 15098
mp 14471 1431 15099
intro 15100
gen 15101
mp 107 1431 15102
intro 15103
dne 15104
intro 15105
gen 15106
gen 15107
mp 176 15021 15108
intro 15109
spec 130 1 1431
+ 113 5
= 15112 18
= 4892 113
= 4891 112
imp 15114 15115
= 7241 8
= 7240 5
imp 15117 15118
all 15119
spec 40 113 1431
spec 15120 17 15121
spec 15116 5 15122
+ 4891 17
= 15124 1
+ 1 15037
+ 133 5
= 1 15127
= 15127 1
+ 4811 5
= 15130 1
+ 5 4843
spec 32 112 10060
+ 17 4891
= 15134 25
refl 10042
law 15136
subst 15135 113 4843 14798 15137
+ 4811 1
+ 17 128
= 15139 15140
spec 9710 112 9711
spec 15141 1 15142
subst 15131 10042 15132 15138 15143
subst 15131 15132 15126 15133 15144
= 15127 13
spec 3016 5 3017
refl 159
law 15148
subst 15146 135 15037 15147 15149
subst 15129 15048 15126 15145 15150
subst 15128 159 15126 15151 15149
+ 4843 5
+ 5 127
+ 15154 17
= 15155 1
+ 1 135
+ 5 133
= 15158 8
refl 15157
law 15160
subst 15159 135 15037 15147 15161
+ 15154 1
= 15163 4874
spec 22 112 9753
spec 15164 5 15165
subst 15156 15157 15126 15162 15166
= 15124 42
refl 15112
law 15169
subst 15168 113 4843 14798 15170
subst 15125 15153 15126 15167 15171
subst 15125 15126 159 15152 15172
subst 15125 159 18 1431 15173
mp 15113 15123 15174
mp 114 15111 15175
intro 15176
mp 132 1431 15177
intro 15178
gen 15179
mp 162 1431 15180
intro 15181
dne 15182
intro 15183
gen 15184
gen 15185
gen 15186
mp 167 15110 15187
intro 15188
= 2921 146
imp 15190 89
all 15191
imp 15192 89
= 2933 1156
imp 15194 89
all 15195
imp 15196 89
+ 2826 2839
+ 1156 15198
= 15199 146
spec 15195 15198 1431
+ 2831 64
+ 2777 15202
= 15203 1076
= 1 9597
refl 532
law 15206
subst 15205 532 127 1431 15207
subst 8551 127 532 15208 8553
* 9597 5
+ 2831 15210
+ 2777 15211
* 9597 1
= 15212 15213
= 1 4891
refl 113
law 15216
subst 15215 113 17 1431 15217
subst 5275 17 113 15218 5283
= 15212 1
+ 2826 854
+ 2461 15221
+ 64 15222
* 532 113
* 9597 4891
= 1 15225
= 15225 1
+ 5 252
* 15228 4843
+ 17 569
* 15230 15154
= 15231 1
+ 64 2826
+ 2461 854
+ 15233 15234
+ 10433 2831
+ 971 6146
+ 15236 15237
= 15238 1
+ 2826 15234
+ 64 15240
+ 2831 15237
+ 10433 15242
= 15243 10451
+ 2831 9680
+ 971 2832
= 15245 15246
spec 12740 2461 12741
spec 15247 854 15248
refl 15241
law 15250
subst 15244 15240 15222 15249 15251
+ 15236 1
+ 10433 2832
= 15253 15254
spec 10561 2826 10562
spec 15255 15234 15256
subst 15239 15241 15223 15252 15257
* 5 4843
* 252 4843
+ 15259 15260
* 17 15154
* 569 15154
+ 15262 15263
= 15264 1
+ 15233 15260
+ 15236 15263
= 15267 15253
= 15263 1
+ 2460 1156
+ 2386 2777
= 15271 1
+ 2461 1156
+ 971 2777
= 15274 9680
spec 10271 112 10272
refl 15273
law 15277
subst 15275 1156 854 15276 15278
+ 1 2777
= 15271 15280
refl 15270
law 15282
subst 15281 2460 2461 10273 15283
subst 15272 15273 15234 15279 15284
* 569 8
+ 2386 10270
= 15286 15287
* 576 8
+ 2394 12858
= 15289 15290
all 15291
spec 74 252 1431
spec 15292 1 15293
spec 15288 112 15294
subst 15269 15270 15234 15285 15295
refl 15266
law 15297
subst 15268 15260 15234 15296 15298
+ 1 15263
= 15264 15300
= 15262 1
+ 59 2826
+ 69 2831
= 15304 2833
refl 15303
law 15306
subst 15305 59 64 11799 15307
spec 9821 1 9822
spec 72 112 15309
subst 15302 15303 15233 15308 15310
refl 15261
law 15312
subst 15301 15259 15233 15311 15313
subst 15265 15266 15235 15299 15314
* 15230 1
+ 70 10270
= 15316 15317
* 135 1
+ 311 59
= 15319 15320
all 15321
spec 80 5 1431
spec 15322 252 15323
spec 15318 4843 15324
subst 15232 15261 15235 15315 15325
subst 15232 15235 15223 15258 15326
* 15228 113
* 15230 4891
= 15329 15316
refl 15328
law 15331
subst 15330 113 4843 14798 15332
* 1 4891
= 15225 15334
spec 9913 5 9914
refl 15224
law 15337
subst 15335 532 15228 15336 15338
subst 15227 15328 15229 15333 15339
subst 15227 15229 15223 15327 15340
subst 15226 15224 15223 15341 15338
+ 2461 2826
+ 64 15343
+ 854 15344
+ 971 2831
+ 10433 15346
+ 6146 15347
= 15348 1
+ 854 15343
+ 64 15350
+ 6146 15346
+ 10433 15352
= 15353 10451
= 15352 1
+ 854 2826
+ 2461 15356
+ 6146 2831
+ 971 15358
= 15359 9680
+ 6146 1
+ 1 6146
= 15361 15362
spec 15 854 1431
spec 15363 2826 15364
refl 15357
law 15366
subst 15360 15356 15221 15365 15367
+ 6146 9680
+ 971 15361
= 15369 15370
+ 6173 8
+ 6173 1
+ 5 15373
= 15372 15374
all 15375
spec 34 854 1431
spec 15376 2461 15377
spec 15371 2826 15378
subst 15355 15357 15222 15368 15379
refl 15351
law 15381
subst 15354 15350 15222 15380 15382
+ 6146 10451
+ 10433 15361
= 15384 15385
spec 15376 64 15377
spec 15386 15343 15387
subst 15349 15351 15223 15383 15388
* 532 1
+ 2826 15390
+ 854 15391
+ 6146 15211
= 15393 15361
= 15211 1
+ 64 2461
+ 2826 15396
+ 10433 971
+ 2831 15398
= 15399 1
+ 2826 2461
+ 64 15401
+ 2831 971
+ 10433 15403
= 15404 10451
spec 2834 2461 2835
refl 15402
law 15407
subst 15405 15401 15343 15406 15408
+ 2831 10451
= 15410 15254
spec 12740 64 12741
spec 15411 2461 15412
subst 15400 15402 15344 15409 15413
= 15211 2832
= 15210 1
* 15228 1
* 15230 5
= 15418 1
+ 59 2460
+ 69 2386
= 15421 1
+ 64 2460
+ 10433 2386
= 15424 10451
refl 15423
law 15426
subst 15425 2460 2461 10273 15427
= 15421 10277
refl 15420
law 15430
subst 15429 59 64 11799 15431
subst 15422 15423 15396 15428 15432
spec 15318 1 15324
subst 15419 15420 15396 15433 15434
= 15210 64
refl 15390
law 15437
subst 15436 532 15228 15336 15438
subst 15416 15417 15396 15435 15439
refl 15391
law 15441
subst 15415 15390 15396 15440 15442
subst 15395 15397 15344 15414 15443
refl 15392
law 15445
subst 15394 15391 15344 15444 15446
+ 1 15211
= 15212 15448
+ 1156 15391
refl 15450
law 15451
subst 15449 1156 854 15276 15452
subst 15220 15392 15345 15447 15453
subst 15220 15345 15223 15389 15454
subst 15220 15223 15224 15342 15455
subst 15214 113 17 15219 15456
subst 15204 532 127 15209 15457
mp 15200 15201 15458
intro 15459
mp 15197 1431 15460
intro 15461
gen 15462
mp 116 1431 15463
intro 15464
dne 15465
mp 15193 1431 15466
intro 15467
gen 15468
mp 131 1431 15469
intro 15470
dne 15471
intro 15472
intro 15473
gen 15474
gen 15475
gen 15476
gen 15477
mp 158 15189 15478
intro 15479
+ 4808 1
= 15481 133
imp 15482 89
all 15483
imp 15484 89
+ 1159 1
= 15486 4808
imp 15487 89
all 15488
imp 15489 89
+ 4808 8
= 15491 133
spec 15488 8 1431
+ 1159 18
= 15494 4843
+ 9597 1
= 15494 15496
= 15494 1
+ 5 4866
+ 1 15499
+ 532 113
+ 9597 4891
= 1 15502
= 15502 1
+ 15228 4843
+ 15230 15154
= 15506 1
+ 1 4866
+ 5 15508
spec 32 4866 10060
+ 252 4843
+ 5 15511
+ 569 15154
+ 17 15513
= 15514 25
= 15513 1
+ 1 4808
+ 5 1159
= 15518 8
spec 9913 112 9914
refl 15517
law 15521
subst 15519 4808 4866 15520 15522
+ 576 8
+ 5 1614
= 15524 15525
all 15526
spec 34 252 1431
spec 15527 1 15528
spec 4835 112 15529
subst 15516 15517 15508 15523 15530
refl 15512
law 15532
subst 15515 15511 15508 15531 15533
+ 15230 1
+ 17 1493
= 15535 15536
spec 9710 252 9711
spec 15537 4843 15538
subst 15507 15512 15509 15534 15539
subst 15507 15509 15500 15510 15540
+ 15228 113
+ 15230 4891
= 15543 15535
refl 15542
law 15545
subst 15544 113 4843 14798 15546
+ 1 4891
= 15502 15548
refl 15501
law 15550
subst 15549 532 15228 15336 15551
subst 15504 15542 15505 15547 15552
subst 15504 15505 15500 15541 15553
subst 15503 15501 15500 15554 15551
+ 4866 13
+ 127 569
+ 15557 9762
= 15558 1
+ 1 15228
+ 112 15560
+ 5 15230
+ 127 15562
= 15563 1
+ 112 15228
+ 1 15565
+ 127 15230
+ 5 15567
= 15568 8
+ 127 25
= 15570 15140
spec 10200 5 10201
spec 15571 252 15572
refl 15566
law 15574
subst 15569 15565 15499 15573 15575
spec 4875 15228 10208
subst 15564 15566 15500 15576 15577
+ 252 13
+ 112 15579
+ 569 9762
+ 127 15581
= 15582 128
= 15581 1
+ 1 532
+ 5 9597
= 15586 8
refl 15585
law 15588
subst 15587 532 15228 15336 15589
spec 4835 5 15529
subst 15584 15585 15560 15590 15591
refl 15580
law 15593
subst 15583 15579 15560 15592 15594
+ 15557 1
+ 127 1493
= 15596 15597
+ 532 1
= 15599 10197
all 15600
spec 23 112 1431
spec 15601 252 15602
spec 15598 13 15603
subst 15559 15580 15561 15595 15604
subst 15559 15561 15500 15578 15605
+ 4866 8
+ 15557 18
= 15608 15596
refl 15607
law 15610
subst 15609 8 13 10002 15611
+ 1 18
= 15494 15613
refl 15491
law 15615
subst 15614 4808 4866 15520 15616
subst 15498 15607 15556 15612 15617
subst 15498 15556 15500 15606 15618
subst 15498 15500 15501 15555 15619
subst 15497 113 17 15219 15620
subst 15495 532 127 15209 15621
mp 15492 15493 15622
intro 15623
mp 15490 1431 15624
intro 15625
gen 15626
mp 116 1431 15627
intro 15628
dne 15629
mp 15485 1431 15630
intro 15631
gen 15632
mp 131 1431 15633
intro 15634
dne 15635
intro 15636
intro 15637
gen 15638
gen 15639
gen 15640
gen 15641
mp 145 15480 15642
intro 15643
= 4873 17
spec 14385 8 1431
+ 252 18
= 15647 1
= 15647 13
= 1 7240
subst 15650 4891 112 1431 7366
refl 112
law 15652
subst 11549 112 4891 15651 15653
+ 1 15154
+ 7240 5
= 1 15656
= 15656 1
+ 7529 5
= 15659 1
+ 5 3015
spec 32 127 10060
+ 17 532
= 15663 25
spec 4824 1 4825
refl 4874
law 15666
subst 15664 128 3015 15665 15667
+ 7529 1
+ 17 1273
= 15669 15670
spec 9710 127 9711
spec 15671 1 15672
subst 15660 4874 15661 15668 15673
subst 15660 15661 15655 15662 15674
= 15656 13
spec 4824 5 4825
refl 4892
law 15678
subst 15676 4891 15154 15677 15679
subst 15658 15163 15655 15675 15680
subst 15657 4892 15655 15681 15679
+ 127 13
+ 252 9762
= 15684 1
+ 5 7240
= 15686 8
refl 15548
law 15688
subst 15687 4891 15154 15677 15689
spec 4836 1 4837
spec 10199 5 15691
subst 15685 15548 15655 15690 15692
= 15647 1273
refl 4873
law 15695
subst 15694 8 13 10002 15696
subst 15648 15683 15655 15693 15697
subst 15648 15655 4892 15682 15698
subst 15649 4891 112 15654 15699
subst 15648 113 17 15219 15700
mp 15645 15646 15701
intro 15702
mp 14387 1431 15703
intro 15704
gen 15705
mp 116 1431 15706
intro 15707
dne 15708
mp 3547 1431 15709
intro 15710
gen 15711
mp 116 1431 15712
intro 15713
dne 15714
intro 15715
intro 15716
gen 15717
gen 15718
gen 15719
mp 126 15644 15720
intro 15721
= 2314 1
spec 106 0 1431
= 2316 1
subst 15725 5 1 1431 2320
mp 15723 15724 15726
intro 15727
intro 15728
gen 15729
gen 15730
mp 111 15722 15731
intro 15732
= 2837 193
spec 100 51 1431
= 1 6
subst 15736 193 289 12338 14951
subst 12323 289 193 15737 12321
mp 15734 15735 15738
intro 15739
gen 15740
mp 103 15733 15741
intro 15742
spec 95 1 1431
spec 3 1 1431
mp 3 15744 15745
intro 15746
gen 15747
mp 98 15743 15748
intro 15749
= 12324 1
spec 90 0 1431
mp 15751 15752 12328
intro 15753
gen 15754
mp 93 15750 15755
intro 15756
* 69 193
* 5 193
* 17 15759
= 15758 15760
imp 84 15761
all 15762
* 59 0
* 1 0
* 5 15765
= 15764 15766
ind 84
* 69 0
= 15769 1
* 5 0
= 6006 70
= 1 15771
mul0 1
law 15774
refl 15765
law 15776
subst 15773 15765 0 15775 15777
refl 15771
law 15779
subst 15772 0 15765 15778 15780
= 1 6006
mul0 5
law 15783
subst 15782 15771 0 15784 15780
subst 3853 15771 15766 15781 15785
mul0 59
law 15787
subst 15770 0 15766 15786 15788
mp 15767 15768 15789
* 406 6
= 15791 1
+ 82 69
* 406 5
+ 15794 406
= 15795 1
+ 83 69
+ 12965 406
= 15798 1
+ 59 5
* 17 15800
+ 69 17
* 112 15802
= 15803 311
* 17 6
= 1 15805
mulS 5 1
law 15807
refl 15759
law 15809
subst 15806 15759 15800 15808 15810
refl 15801
law 15812
subst 15804 15800 15759 15811 15813
= 1 15803
+ 69 1
* 112 15816
+ 12965 311
= 15817 15818
spec 10627 59 10628
spec 15819 5 15820
subst 15815 15801 15797 15821 15813
subst 15799 15801 15760 15814 15822
= 15795 12101
refl 15793
law 15825
subst 15824 82 83 1431 15826
subst 15796 15797 15760 15823 15827
mulS 69 1
law 15829
subst 15792 15793 15760 15828 15830
intro 15831
gen 15832
mp 15763 15790 15833
gen 15834
gen 15835
mp 87 15757 15836
intro 15837
+ 112 17
* 15839 5
= 15840 1
* 1 18
* 5 15839
= 15843 1
+ 3011 64
+ 2826 10433
= 15846 1
+ 70 64
+ 148 10433
= 15849 5950
spec 66 1 1431
spec 65 5 15851
refl 15848
law 15853
subst 15850 64 59 15852 15854
+ 1 10433
= 15846 15856
spec 65 17 15851
refl 15845
law 15859
subst 15857 3011 70 15858 15860
subst 15847 15848 77 15855 15861
* 5 113
+ 2826 59
= 15863 15864
spec 73 17 9857
spec 15865 5 15866
subst 15844 15845 77 15862 15867
* 15839 1
* 1 15839
= 15869 15870
spec 66 18 1431
spec 15871 1 15872
subst 15841 15842 77 15868 15873
gen 15874
gen 15875
gen 15876
mp 81 15838 15877
intro 15878
* 17 14975
* 17 193
+ 69 15881
= 15880 15882
imp 72 15883
all 15884
* 5 12324
+ 59 15771
= 15886 15887
ind 72
* 17 2314
= 15890 1
= 69 1
+ 59 0
+ 69 0
= 15894 15816
refl 15893
law 15896
subst 15895 0 15771 15785 15897
= 1 15894
add0 59
law 15900
subst 15899 15893 59 15901 15897
subst 15892 15893 15887 15898 15902
= 15890 70
refl 15886
law 15905
subst 15904 12324 1 12328 15906
subst 15891 59 15887 15903 15907
mp 15888 15889 15908
* 112 14989
= 15910 1
* 17 9
s 18
* 112 15913
= 15914 1
+ 68 17
* 112 18
+ 15917 112
= 15918 1
+ 71 17
+ 406 148
+ 15921 112
= 15922 1
+ 70 17
+ 69 15924
+ 148 112
+ 406 15926
+ 406 1
= 15927 15928
* 112 6
= 1 15930
mulS 17 1
law 15932
refl 15881
law 15934
subst 15931 15881 15924 15933 15935
refl 15925
law 15937
subst 15929 15924 15881 15936 15938
+ 15921 1
+ 406 5950
= 15940 15941
+ 4479 5
+ 15943 1
+ 4479 8
= 15944 15945
all 15946
spec 23 69 1431
spec 15947 70 15948
spec 15942 17 15949
subst 15923 15925 15882 15939 15950
= 15918 4843
refl 15916
law 15953
subst 15952 68 71 1431 15954
subst 15919 15920 15882 15951 15955
mulS 17 8
law 15957
subst 15915 15916 15882 15956 15958
= 15910 311
addS 5 1
law 15961
refl 15880
law 15963
subst 15960 14975 9 15962 15964
subst 15911 15912 15882 15959 15965
intro 15966
gen 15967
mp 15885 15909 15968
gen 15969
gen 15970
mp 75 15879 15971
intro 15972
= 15759 13825
imp 65 15974
all 15975
= 15765 48
ind 65
= 15771 1
* 0 5
= 1 15980
spec 49 1 1431
refl 48
law 15983
subst 15981 48 0 15982 15984
subst 15979 0 48 15985 15775
mp 15977 15978 15986
= 15805 1
= 15802 1
+ 64 5
* 6 17
= 1 15991
spec 62 1 1431
spec 61 5 15993
refl 13825
law 15995
subst 15992 13825 15990 15994 15996
= 15802 42
refl 15800
law 15999
subst 15998 59 64 1431 16000
subst 15989 15990 13825 15997 16001
subst 15988 15800 13825 16002 15808
intro 16003
gen 16004
mp 15976 15987 16005
gen 16006
mp 67 15973 16007
intro 16008
* 6 193
+ 15759 193
= 16010 16011
imp 61 16012
all 16013
+ 15765 0
= 13949 16015
ind 61
= 13953 1
+ 15771 0
= 1 16019
add0 15765
law 16021
refl 16015
law 16023
subst 16020 16015 15765 16022 16024
subst 3853 15765 16015 16025 15778
subst 16018 0 16015 16026 13957
mp 16016 16017 16027
* 168 6
= 16029 1
+ 12546 168
= 16031 1
+ 60 6
+ 69 5
+ 16034 168
= 16035 1
+ 60 5
s 16037
+ 16034 17
s 16039
= 16040 1
+ 15800 1
s 16042
+ 15802 5
s 16044
= 16045 1
+ 15800 193
+ 15802 6
= 16048 14977
refl 16047
law 16050
subst 16049 15800 15759 15811 16051
= 1 16048
addS 15800 1
law 16054
subst 16053 16047 16043 16055 16051
subst 16046 16047 16011 16052 16056
= 16040 193
+ 16034 1
+ 15816 5
= 16059 16060
+ 502 1
+ 15928 5
= 16062 16063
all 16064
spec 29 59 1431
spec 16065 1 16066
spec 16061 5 16067
refl 16038
law 16069
subst 16058 16037 16042 16068 16070
subst 16041 16043 16011 16057 16071
addS 60 5
law 16073
subst 16036 16038 16011 16072 16074
= 16031 14981
subst 16076 58 60 1431 14077
subst 16032 16033 16011 16075 16077
mulS 6 1
law 16079
subst 16030 14075 16011 16078 16080
intro 16081
gen 16082
mp 16014 16028 16083
gen 16084
mp 63 16009 16085
intro 16086
* 51 193
= 16088 193
imp 56 16089
all 16090
* 51 0
= 16092 0
ind 56
mul0 51
law 16095
mp 16093 16094 16096
* 51 6
= 16098 1
+ 55 51
+ 218 51
= 16101 1
+ 55 0
s 16103
+ 218 0
s 16105
= 16106 1
s 55
= 219 193
refl 16108
law 16110
subst 16109 55 1 1431 16111
= 16106 193
add0 55
law 16114
refl 16104
law 16116
subst 16113 16103 55 16115 16117
subst 16107 16108 193 16112 16118
addS 55 0
law 16120
subst 16102 16104 193 16119 16121
mulS 51 1
law 16123
subst 16099 16100 193 16122 16124
intro 16125
gen 16126
mp 16091 16097 16127
mp 57 16087 16128
intro 16129
= 9804 1
+ 15765 1
+ 15771 5
= 16133 1
= 16133 13
refl 16132
law 16136
subst 16135 15765 0 15775 16137
subst 16134 2 1 15745 16138
mulS 1 0
law 16140
subst 16131 16132 1 16139 16141
gen 16142
mp 54 16130 16143
intro 16144
* 0 193
= 16146 0
imp 49 16147
all 16148
* 0 0
= 16150 0
ind 49
mul0 0
law 16153
mp 16151 16152 16154
* 0 6
= 16156 1
+ 48 0
+ 15980 0
= 16159 1
add0 48
law 16161
subst 16160 48 0 1431 16162
mulS 0 1
law 16164
subst 16157 16158 0 16163 16165
intro 16166
gen 16167
mp 16149 16155 16168
mp 50 16145 16169
intro 16170
= 113 25
imp 16172 5271
= 128 8
= 127 5
imp 16174 16175
all 16176
spec 40 17 1431
spec 16177 5 16178
spec 16173 1 16179
= 135 1
= 15037 1
spec 14 5 12320
subst 16182 13 8 16183 1431
subst 16181 42 8 16184 15073
mp 36 16180 16185
intro 16186
gen 16187
gen 16188
gen 16189
mp 47 16171 16190
intro 16191
+ 17 193
= 16193 14975
imp 16194 37
imp 38 16195
all 16196
= 2314 12324
imp 16198 104
ind 38
subst 15725 12324 1 12328 1431
subst 5170 2314 1 16201 14994
intro 16202
mp 16199 16200 16203
= 15032 9
inj 25 8
law 16206
+ 112 6
= 16208 1
subst 16209 14975 9 15962 1431
= 1 16208
addS 17 1
law 16212
refl 16193
law 16214
subst 16211 16193 15032 16213 16215
subst 15035 16193 9 16210 16216
mp 16205 16207 16217
mp 36 1431 16218
intro 16219
intro 16220
gen 16221
mp 16197 16204 16222
gen 16223
gen 16224
mp 41 16192 16225
intro 16226
+ 112 18
= 16228 1
+ 15839 5
= 16230 1
+ 9762 1
+ 17 112
+ 16233 1
= 16234 10478
spec 9710 17 9711
spec 16235 1 16236
= 16230 13
spec 4844 5 4845
refl 19
law 16240
subst 16238 18 9762 16239 16241
subst 16231 16232 31 16237 16242
= 1 16230
+ 15839 1
= 16245 10477
spec 4894 5 4895
spec 16246 1 16247
subst 16244 19 20 16248 16241
subst 16229 19 31 16243 16249
gen 16250
gen 16251
gen 16252
mp 35 16227 16253
intro 16254
+ 17 13
+ 135 17
= 1 16257
spec 4894 1 4895
spec 9709 5 16259
refl 26
law 16261
subst 16258 26 16256 16260 16262
= 16228 113
refl 20
law 16265
subst 16264 8 13 10002 16266
subst 16229 16256 26 16263 16267
subst 16231 20 26 16268 16248
gen 16269
gen 16270
gen 16271
mp 30 16255 16272
intro 16273
+ 18 193
+ 17 14975
= 16275 16276
imp 21 16277
all 16278
+ 8 0
+ 5 12324
= 16280 16281
ind 21
+ 18 0
= 16284 1
= 18 25
= 1 2314
refl 12324
law 16288
subst 16287 12324 1 12328 16289
refl 8
law 16291
subst 16286 1 12324 16290 16292
add0 8
law 16294
subst 16285 8 16281 16293 16295
mp 16282 16283 16296
+ 15839 6
= 16298 1
s 19
s 16230
= 16301 1
s 20
s 16228
= 16304 1
+ 17 9
+ 112 15913
= 16307 113
= 1 14989
subst 16309 14975 9 15962 15005
refl 16306
law 16311
subst 16308 9 14975 16310 16312
= 1 16307
addS 17 8
law 16315
subst 16314 16306 16303 16316 16312
subst 16305 16306 16276 16313 16317
= 16301 193
refl 16300
law 16320
subst 16319 19 20 1431 16321
subst 16302 16303 16276 16318 16322
addS 18 1
law 16324
subst 16299 16300 16276 16323 16325
intro 16326
gen 16327
mp 16279 16297 16328
gen 16329
gen 16330
mp 24 16274 16331
intro 16332
= 14975 12287
imp 14 16334
all 16335
= 12324 2
ind 14
+ 0 5
= 1 16339
refl 2
law 16341
subst 16340 2 1 15745 16342
subst 15723 1 2 16343 12328
mp 16337 16338 16344
= 15913 1
s 13
= 1 12290
spec 11 1 1431
spec 10 5 16349
subst 16348 12287 16347 16350 12340
= 15913 193
refl 9
law 16353
subst 16352 8 13 1431 16354
subst 16346 16347 12287 16351 16355
subst 14990 9 12287 16356 15962
intro 16357
gen 16358
mp 16336 16345 16359
gen 16360
mp 16 16333 16361
intro 16362
+ 6 193
s 14975
= 16364 16365
imp 10 16366
all 16367
+ 193 0
= 16369 12325
ind 10
+ 6 0
= 16372 1
subst 14928 1 12324 16290 14951
add0 193
law 16375
subst 16373 193 12325 16374 16376
mp 16370 16371 16377
+ 168 6
= 16379 1
s 7
s 12293
= 16382 1
s 9
s 15913
= 16385 193
refl 16384
law 16387
subst 16386 9 14975 16310 16388
= 16382 193
refl 16381
law 16391
subst 16390 7 9 1431 16392
subst 16383 16384 16365 16389 16393
addS 6 1
law 16395
subst 16380 16381 16365 16394 16396
intro 16397
gen 16398
mp 16368 16378 16399
gen 16400
mp 12 16363 16401
intro 16402
+ 0 193
= 16404 193
imp 3 16405
all 16406
+ 0 0
= 16408 0
ind 3
add0 0
law 16411
mp 16409 16410 16412
+ 0 6
= 16414 1
s 2
s 16339
= 16417 193
refl 16416
law 16419
subst 16418 2 1 1431 16420
addS 0 1
law 16422
subst 16415 16416 193 16421 16423
intro 16424
gen 16425
mp 16407 16413 16426
mp 4 16403 16427"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) :=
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
