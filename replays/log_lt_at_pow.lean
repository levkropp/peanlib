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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
+ 10 2
= 11 1
imp 12 6
all 13
imp 14 6
v n2
= 16 0
imp 15 17
v n3
= 19 0
imp 20 17
s 1
+ 22 2
= 23 10
imp 24 6
all 25
imp 26 6
v n1
* 1 28
s 29
= 23 30
imp 31 6
all 32
imp 33 6
* 2 30
+ 35 1
= 16 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 34 41
imp 42 6
s 16
+ 44 2
v n8
= 45 46
imp 47 6
all 48
imp 49 6
s 28
+ 51 2
* 44 19
s 53
= 52 54
imp 55 6
all 56
imp 57 6
* 2 54
+ 59 28
= 4 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 58 65
imp 66 6
v n10
* 28 68
s 69
+ 70 2
s 44
* 72 19
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 2 74
+ 79 69
= 4 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 67 87
imp 50 88
all 89
all 90
s 19
+ 92 2
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 19
= 16 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 91 111
imp 112 6
imp 113 6
imp 43 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
+ 28 2
= 123 10
imp 124 6
all 125
imp 126 6
s 10
+ 128 2
* 28 94
= 129 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 127 135
imp 136 6
imp 137 6
imp 122 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 9 143
imp 27 144
imp 145 6
imp 21 146
imp 147 6
imp 148 6
imp 18 149
imp 150 6
= 45 94
imp 152 6
all 153
imp 154 6
v n9
* 28 156
s 157
+ 158 2
= 159 74
imp 160 6
all 161
imp 162 6
+ 79 157
= 4 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 163 169
imp 170 6
imp 67 171
imp 155 172
all 173
all 174
s 4
* 176 28
s 177
= 93 178
imp 179 6
all 180
imp 181 6
* 2 178
+ 183 19
= 16 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
imp 191 6
imp 175 192
imp 193 6
imp 194 6
imp 43 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 200 6
all 201
imp 202 6
+ 176 2
= 204 28
imp 205 6
all 206
imp 207 6
= 93 16
imp 209 6
all 210
imp 211 6
imp 208 212
imp 203 213
imp 151 214
imp 9 215
all 216
all 217
all 218
all 219
all 220"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 51
+ 223 1
= 224 112
imp 225 89
all 226
imp 227 89
+ 51 1
= 229 17
imp 230 89
all 231
imp 232 89
= 113 51
imp 234 89
all 235
imp 236 89
imp 237 191
= 5 0
imp 239 191
* 51 5
s 241
= 224 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 169 256
imp 257 89
all 258
imp 259 89
* 168 112
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 127 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
v n8
* 5 276
s 277
+ 278 1
s 168
* 280 112
s 281
= 279 282
imp 283 89
all 284
imp 285 89
* 1 282
+ 287 277
= 127 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
imp 275 295
imp 260 296
all 297
all 298
s 112
+ 300 1
s 127
* 302 5
s 303
= 301 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 112
= 17 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
imp 317 89
imp 299 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
= 8 112
imp 330 89
all 331
imp 332 89
* 5 127
= 301 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 333 339
imp 340 89
imp 341 89
imp 329 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 233 347
imp 228 348
imp 349 89
imp 240 350
imp 351 89
imp 352 89
imp 238 353
imp 354 89
imp 355 347
imp 233 356
imp 228 357
all 358
all 359
all 360
= 229 5
imp 362 89
all 363
imp 364 89
= 25 69
imp 366 89
all 367
imp 368 89
imp 365 369
all 370
all 371
= 70 5
imp 373 89
all 374
imp 375 89
imp 192 108
imp 376 377
all 378
all 379
= 169 0
imp 381 89
all 382
imp 383 89
v n5
* 5 385
s 386
+ 387 1
= 388 282
imp 389 89
all 390
imp 391 89
+ 287 386
= 127 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
imp 275 400
imp 384 401
all 402
all 403
imp 255 89
imp 404 405
imp 406 89
imp 407 89
imp 255 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
= 229 6
imp 418 89
all 419
imp 420 89
all 421
= 229 69
imp 423 89
all 424
imp 425 89
imp 365 426
imp 233 427
all 428
all 429
* 112 1
= 431 17
imp 432 89
all 433
imp 434 89
= 431 69
imp 436 89
all 437
imp 438 89
imp 435 439
all 440
all 441
all 442
imp 173 108
all 444
all 445
= 59 17
imp 447 89
all 448
imp 449 89
imp 333 450
imp 365 451
all 452
imp 121 89
imp 453 454
imp 455 89
imp 456 89
imp 365 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
= 7 300
imp 465 89
all 466
imp 467 89
* 300 1
+ 469 5
= 470 17
imp 471 89
all 472
imp 473 89
imp 474 89
imp 468 475
imp 476 89
imp 477 89
all 478
imp 479 89
all 480
all 481
* 262 1
+ 483 5
= 484 127
imp 485 89
all 486
imp 487 89
imp 488 89
imp 266 489
imp 490 89
imp 491 275
all 492
all 493
all 494
all 495
imp 275 89
all 497
imp 498 89
all 499
all 500
all 501
imp 365 197
all 503
* 5 5
* 5 505
s 506
= 58 507
imp 508 89
all 509
imp 510 89
imp 365 511
all 512
* 112 17
* 514 59
* 148 70
= 515 516
all 517
all 518
all 519
all 520
= 229 127
imp 522 89
all 523
imp 524 89
= 8 127
imp 526 89
all 527
imp 528 89
= 59 385
imp 530 89
all 531
imp 532 89
imp 529 533
imp 365 534
all 535
= 25 112
imp 537 89
all 538
imp 539 89
* 168 385
s 541
* 542 5
* 300 385
s 544
* 545 1
s 546
= 543 547
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 219 554
imp 540 555
imp 536 556
imp 525 557
all 558
all 559
all 560
all 561
s 70
* 5 563
+ 564 1
* 17 565
s 566
s 69
* 568 563
= 567 569
all 570
all 571
all 572
= 59 112
imp 574 89
all 575
imp 576 89
imp 204 577
imp 365 578
all 579
= 7 112
imp 581 89
all 582
imp 583 89
* 6 127
s 585
* 586 1
* 300 127
s 588
* 589 17
s 590
= 587 591
imp 592 89
all 593
imp 594 89
imp 584 595
all 596
imp 597 89
all 598
imp 599 89
imp 580 600
imp 233 601
all 602
all 603
s 469
+ 514 5
* 605 606
+ 17 607
* 1 606
+ 609 17
* 610 300
+ 611 5
= 608 612
all 613
all 614
all 615
all 616
= 169 589
imp 618 89
all 619
imp 620 89
* 1 589
+ 622 17
= 385 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 621 628
imp 629 89
* 589 1
= 631 5
imp 632 89
all 633
imp 634 89
+ 385 5
= 636 623
imp 637 89
all 638
imp 639 89
imp 640 89
imp 621 641
imp 642 89
imp 635 643
imp 630 644
all 645
all 646
all 647
all 648
all 649
= 229 112
imp 651 89
all 652
imp 653 89
= 59 127
imp 655 89
all 656
imp 657 89
imp 333 658
imp 365 659
all 660
= 5 623
imp 662 89
all 663
imp 664 89
imp 665 89
imp 621 666
imp 667 89
= 169 385
imp 669 89
all 670
imp 671 89
* 168 256
s 673
= 7 674
imp 675 89
all 676
imp 677 89
v n7
* 1 674
+ 680 5
= 679 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 678 686
imp 687 89
= 112 681
imp 689 89
all 690
imp 691 89
imp 692 89
imp 678 693
imp 694 89
imp 688 695
imp 672 696
all 697
all 698
imp 699 89
imp 668 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 333 705
imp 661 706
imp 654 707
all 708
all 709
all 710
all 711
imp 275 529
all 713
all 714
all 715
all 716
+ 302 1
s 385
= 718 719
imp 720 89
all 721
imp 722 89
+ 303 112
= 724 385
* 302 1
+ 726 17
= 727 385
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 300
imp 738 89
all 739
imp 740 89
+ 469 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 470 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 468 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 275 491
all 763
all 764
all 765
all 766
= 7 589
imp 768 89
all 769
imp 770 89
+ 622 5
= 385 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 630 780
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
imp 688 805
imp 672 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 453 813
imp 365 814
all 815
all 816
all 817
all 818
* 168 679
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 276 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 275
imp 260 835
all 836
all 837
imp 838 89
imp 317 839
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
* 168 276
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
imp 867 688
imp 672 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 385 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 688
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 679
s 893
+ 894 1
= 895 282
imp 896 89
all 897
imp 898 89
+ 287 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 275 907
imp 260 908
all 909
all 910
imp 911 318
imp 912 89
imp 913 89
imp 255 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 256
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 385
s 931
+ 932 1
s 302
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
imp 255 953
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
* 5 256
s 971
+ 972 1
= 973 282
imp 974 89
all 975
imp 976 89
+ 287 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 275 985
imp 384 986
all 987
all 988
= 301 242
imp 990 89
all 991
imp 992 89
+ 247 112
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
imp 255 1005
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
= 301 936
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
imp 255 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 679
imp 1042 89
all 1043
imp 1044 89
imp 1045 296
all 1046
all 1047
* 719 5
s 1049
= 301 1050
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
imp 255 1067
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
imp 255 1103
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
= 1120 282
imp 1121 89
all 1122
imp 1123 89
+ 287 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 275 1132
imp 260 1133
all 1134
all 1135
imp 1136 318
imp 1137 89
imp 1138 89
imp 255 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 276 256
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 385 112
s 1156
+ 1157 1
+ 256 127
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
imp 255 1179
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
= 169 276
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
imp 255 1220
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
imp 255 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 376
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 365
all 1251
all 1252
imp 365 1253
all 1254
= 229 385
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
= 224 385
imp 1269 89
all 1270
imp 1271 89
+ 385 1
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
= 1285 282
imp 1286 89
all 1287
imp 1288 89
+ 287 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 275 1297
imp 1198 1298
all 1299
all 1300
= 301 1203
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
imp 255 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 385
imp 1326 89
all 1327
imp 1328 89
+ 719 1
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
imp 525 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 529
imp 540 1352
imp 1351 1353
imp 525 1354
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
imp 355 191
imp 237 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
imp 540 89
imp 454 584
hyp
spec 221 5 1380
spec 1379 17 1381
= 718 127
imp 1383 89
all 1384
imp 1385 89
spec 181 112 1380
= 718 5
imp 1388 89
all 1389
imp 1390 89
= 1330 17
imp 1392 89
all 1393
imp 1394 89
= 1330 5
imp 1396 89
all 1397
imp 1398 89
imp 108 1399
imp 1395 1400
+ 923 1
= 1402 17
imp 1403 89
all 1404
imp 1405 89
= 1402 5
imp 1407 89
all 1408
imp 1409 89
imp 108 1410
imp 1406 1411
all 1412
spec 125 300 1380
spec 1413 1 1414
spec 1401 112 1415
mp 1391 1416 1380
+ 256 1
= 1418 51
imp 1419 89
all 1420
imp 1421 89
imp 1422 1280
= 127 0
imp 1424 1280
= 224 256
imp 1426 89
all 1427
imp 1428 89
= 169 858
imp 1430 89
all 1431
imp 1432 89
v n11
* 5 1434
s 1435
+ 1436 1
= 1437 282
imp 1438 89
all 1439
imp 1440 89
+ 287 1435
= 127 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 275 1449
imp 1433 1450
all 1451
all 1452
s 679
* 1454 5
s 1455
= 301 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 112
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
imp 1469 89
imp 1453 1470
imp 1471 89
imp 1472 89
imp 255 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 8 256
imp 1482 89
all 1483
imp 1484 89
= 1402 893
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1485 1490
imp 1491 89
imp 1492 89
imp 1481 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1259 1498
imp 1429 1499
imp 1500 89
imp 1425 1501
imp 1502 89
imp 1503 89
imp 1423 1504
imp 1505 89
= 113 127
imp 1507 89
all 1508
imp 1509 89
imp 1045 1298
all 1511
all 1512
imp 1513 1064
imp 1514 89
imp 1515 89
imp 255 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 1329
imp 1510 1525
imp 1506 1526
imp 1259 1527
= 229 256
imp 1529 89
all 1530
imp 1531 89
+ 679 1
= 1533 51
imp 1534 89
all 1535
imp 1536 89
imp 1537 1424
= 385 0
imp 1539 1424
= 224 679
imp 1541 89
all 1542
imp 1543 89
= 169 1282
imp 1545 89
all 1546
imp 1547 89
v n12
* 5 1549
s 1550
+ 1551 1
= 1552 282
imp 1553 89
all 1554
imp 1555 89
+ 287 1550
= 127 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 275 1564
imp 1548 1565
all 1566
all 1567
s 276
* 1569 5
s 1570
= 301 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 112
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1568 1585
imp 1586 89
imp 1587 89
imp 255 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 8 679
imp 1597 89
all 1598
imp 1599 89
+ 1454 1
= 1601 277
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 89
imp 1596 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1532 1614
imp 1544 1615
imp 1616 89
imp 1540 1617
imp 1618 89
imp 1619 89
imp 1538 1620
imp 1621 89
= 25 385
imp 1623 89
all 1624
imp 1625 89
imp 260 1450
all 1627
all 1628
imp 1629 318
imp 1630 89
imp 1631 89
imp 255 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 1485
imp 1626 1641
imp 1622 1642
imp 1532 1643
all 1644
= 229 679
imp 1646 89
all 1647
imp 1648 89
+ 276 1
= 1650 51
imp 1651 89
all 1652
imp 1653 89
imp 1654 1278
= 256 0
imp 1656 1278
= 224 276
imp 1658 89
all 1659
imp 1660 89
v n13
* 5 1662
s 1663
+ 1664 1
= 1665 282
imp 1666 89
all 1667
imp 1668 89
+ 287 1663
= 127 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 275 1677
imp 1198 1678
all 1679
all 1680
imp 1681 1314
imp 1682 89
imp 1683 89
imp 255 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
= 8 276
imp 1693 89
all 1694
imp 1695 89
+ 1569 1
= 1697 1118
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1692 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1649 1710
imp 1661 1711
imp 1712 89
imp 1657 1713
imp 1714 89
imp 1715 89
imp 1655 1716
imp 1717 89
imp 260 1565
all 1719
all 1720
imp 1721 318
imp 1722 89
imp 1723 89
imp 255 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 1600
imp 540 1733
imp 1718 1734
imp 1649 1735
all 1736
all 1737
+ 858 1
= 1739 51
imp 1740 89
all 1741
imp 1742 89
imp 1743 1278
= 224 858
imp 1745 89
all 1746
imp 1747 89
v n14
* 5 1749
s 1750
+ 1751 1
= 1752 282
imp 1753 89
all 1754
imp 1755 89
+ 287 1750
= 127 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 275 1764
imp 1198 1765
all 1766
all 1767
imp 1768 1314
imp 1769 89
imp 1770 89
imp 255 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 1330 1283
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1329 1784
imp 1785 89
imp 1786 89
imp 1779 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 525 1792
imp 1748 1793
imp 1794 89
imp 1281 1795
imp 1796 89
imp 1797 89
imp 1744 1798
imp 1799 89
imp 260 1678
all 1801
all 1802
imp 1803 318
imp 1804 89
imp 1805 89
imp 255 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 529
imp 540 1815
imp 1800 1816
imp 525 1817
all 1818
all 1819
all 1820
spec 1376 127 1380
spec 1821 112 1822
spec 1738 17 1823
spec 1645 5 1824
spec 1528 1 1825
mp 525 1826 1380
mp 1351 1827 1380
mp 540 1828 1380
mp 1147 1829 1380
mp 529 1417 1830
mp 1386 1387 1831
intro 1832
mp 1378 1382 1833
intro 1834
intro 1835
intro 1836
intro 1837
gen 1838
gen 1839
gen 1840
gen 1841
gen 1842
intro 1843
imp 1277 89
imp 1429 1528
imp 1544 1644
all 1847
imp 1661 1736
all 1849
all 1850
imp 1748 1818
all 1852
all 1853
all 1854
spec 1360 127 1380
spec 1855 112 1856
spec 1851 17 1857
spec 1848 5 1858
spec 1846 1 1859
= 1418 5
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
= 7 256
imp 1866 89
all 1867
imp 1868 89
imp 1865 1869
spec 221 127 1380
spec 1870 51 1871
mp 1845 1872 1380
mp 1272 1860 1873
mp 525 1874 1380
mp 1351 1875 1380
mp 540 1876 1380
mp 1147 1877 1380
mp 529 1380 1878
intro 1879
= 1 5
imp 384 1133
all 1882
all 1883
imp 1884 1002
imp 1885 89
imp 1886 89
imp 255 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 384 1298
all 1896
all 1897
imp 1898 1002
imp 1899 89
imp 1900 89
imp 255 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 1014
spec 1016 127 1380
spec 1910 1 1911
imp 672 1298
all 1913
all 1914
* 300 5
s 1916
= 718 1917
imp 1918 89
all 1919
imp 1920 89
* 1 1917
+ 1922 127
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1921 1928
imp 1929 89
imp 1930 89
imp 1915 1931
imp 1932 89
imp 1933 89
imp 255 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
= 25 0
imp 1943 89
all 1944
imp 1945 89
spec 1366 5 1380
imp 1422 191
imp 1424 191
imp 1640 1493
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1259 1954
imp 1429 1955
imp 1956 89
imp 1949 1957
imp 1958 89
imp 1959 89
imp 1948 1960
imp 1961 89
imp 1962 191
imp 1422 1963
imp 1537 191
= 301 277
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 333 1970
imp 1971 89
imp 1972 89
imp 1732 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 233 1978
imp 1544 1979
imp 1980 89
imp 240 1981
imp 1982 89
imp 1983 89
imp 1965 1984
imp 1985 89
imp 1986 191
imp 1537 1987
all 1988
spec 1371 127 1380
spec 1989 112 1990
spec 1964 17 1991
mp 1277 1992 1380
mp 1351 1993 1380
subst 121 17 0 1994 1380
mp 1946 1947 1995
subst 1942 5 0 1996 1380
mp 1895 1912 1997
refl 1
law 1999
subst 1881 1 51 1998 2000
subst 1329 51 1 2001 1380
mp 529 1380 2002
intro 2003
mp 1845 1880 2004
intro 2005
dne 2006
intro 2007
intro 2008
intro 2009
intro 2010
gen 2011
gen 2012
gen 2013
gen 2014
gen 2015
mp 1377 1844 2016
intro 2017
mp 238 1380 1380
intro 2019
intro 2020
mp 354 1380 2021
intro 2022
dne 2023
mp 237 2024 1380
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
mp 1372 2018 2030
intro 2031
spec 214 1 1380
spec 213 0 2033
mp 1365 2034 1380
spec 97 1 1380
mp 97 2035 2036
intro 2037
gen 2038
mp 1367 2032 2039
intro 2040
imp 1962 1954
imp 1259 2042
imp 1429 2043
imp 1986 1978
imp 233 2045
imp 1544 2046
all 2047
spec 360 127 1380
spec 2048 112 2049
spec 2044 17 2050
mp 1272 2051 1380
mp 525 2052 1380
mp 1351 2053 1380
= 128 17
imp 2055 89
all 2056
imp 2057 89
imp 108 790
imp 2058 2059
all 2060
spec 125 5 1380
spec 2061 1 2062
spec 123 127 2063
imp 1513 1100
imp 2065 89
imp 2066 89
imp 255 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 128 385
imp 2076 89
all 2077
imp 2078 89
imp 1198 1450
all 2080
all 2081
= 1330 1203
imp 2083 89
all 2084
imp 2085 89
+ 1208 385
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 89
imp 2082 2095
imp 2096 89
imp 2097 89
imp 255 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1481 121
imp 2106 2107
imp 2079 2108
imp 1649 2109
= 229 276
imp 2111 89
all 2112
imp 2113 89
= 1273 256
imp 2115 89
all 2116
imp 2117 89
imp 1433 1565
all 2119
all 2120
= 718 1456
imp 2122 89
all 2123
imp 2124 89
+ 1461 127
= 17 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 2133 89
imp 2121 2134
imp 2135 89
imp 2136 89
imp 255 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1596 108
imp 2145 2146
imp 2118 2147
imp 2114 2148
all 2149
= 229 858
imp 2151 89
all 2152
imp 2153 89
= 1418 112
imp 2155 89
all 2156
imp 2157 89
imp 1548 1678
all 2159
all 2160
= 718 1571
imp 2162 89
all 2163
imp 2164 89
+ 1576 127
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 89
imp 2161 2174
imp 2175 89
imp 2176 89
imp 255 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 1045 1678
all 2186
all 2187
imp 2188 1064
imp 2189 89
imp 2190 89
imp 255 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 108
imp 2185 2200
imp 2158 2201
imp 2154 2202
all 2203
all 2204
= 229 1282
imp 2206 89
all 2207
imp 2208 89
imp 1768 1217
imp 2210 89
imp 2211 89
imp 255 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1045 1765
all 2221
all 2222
imp 2223 1064
imp 2224 89
imp 2225 89
imp 255 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 108
imp 2220 2235
imp 132 2236
imp 2209 2237
all 2238
all 2239
all 2240
spec 1267 385 1380
spec 2241 17 2242
spec 2205 112 2243
spec 2150 5 2244
spec 2110 1 2245
= 229 223
imp 2247 89
all 2248
imp 2249 89
= 224 5
imp 2251 89
all 2252
imp 2253 89
imp 2254 365
imp 2250 2255
imp 108 365
imp 233 2257
all 2258
spec 125 51 1380
spec 2259 223 2260
spec 2256 385 2261
spec 102 51 1380
mp 2250 2262 2263
mp 1429 2264 1380
mp 1532 2246 2265
mp 1510 2266 1380
mp 2075 2267 1380
mp 1325 2268 1380
mp 108 2064 2269
mp 1329 2270 1380
intro 2271
mp 1334 1380 1380
intro 2273
intro 2274
mp 1336 1380 2275
intro 2276
dne 2277
mp 1334 2272 2278
intro 2279
mp 1329 1380 1380
intro 2281
intro 2282
mp 1336 1380 2283
intro 2284
dne 2285
mp 1329 2280 2286
intro 2287
mp 1337 1380 1380
intro 2289
intro 2290
mp 1339 1380 2291
intro 2292
dne 2293
mp 1337 2288 2294
intro 2295
mp 1325 1380 1380
intro 2297
intro 2298
mp 1339 1380 2299
intro 2300
dne 2301
mp 1325 2296 2302
intro 2303
mp 1340 2304 1380
mp 1626 1380 2305
intro 2306
gen 2307
mp 1342 2054 2308
intro 2309
dne 2310
intro 2311
intro 2312
intro 2313
intro 2314
intro 2315
gen 2316
gen 2317
gen 2318
gen 2319
gen 2320
mp 1361 2041 2321
intro 2322
= 431 5
imp 2324 89
all 2325
imp 2326 89
imp 192 121
imp 2327 2328
spec 379 5 1380
spec 2329 1 2330
= 1273 127
imp 2332 89
all 2333
imp 2334 89
imp 1433 1298
all 2336
all 2337
= 1330 1456
imp 2339 89
all 2340
imp 2341 89
+ 1461 385
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 2338 2351
imp 2352 89
imp 2353 89
imp 255 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1325 2327
imp 2362 2363
imp 2335 2364
= 1418 385
imp 2366 89
all 2367
imp 2368 89
imp 1548 1450
all 2370
all 2371
imp 2372 2174
imp 2373 89
imp 2374 89
imp 255 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 1481 376
imp 2383 2384
imp 2369 2385
all 2386
= 1533 112
imp 2388 89
all 2389
imp 2390 89
= 169 1434
imp 2392 89
all 2393
imp 2394 89
imp 2395 1565
all 2396
all 2397
s 858
* 2399 5
s 2400
= 718 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2398 2415
imp 2416 89
imp 2417 89
imp 255 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 1045 1565
all 2427
all 2428
imp 2429 1064
imp 2430 89
imp 2431 89
imp 255 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 376
imp 2426 2441
imp 2391 2442
all 2443
all 2444
imp 1681 1217
imp 2446 89
imp 2447 89
imp 255 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2199 376
imp 2456 2457
imp 132 2458
all 2459
all 2460
all 2461
spec 1249 127 1380
spec 2462 112 2463
spec 2445 17 2464
spec 2387 5 2465
spec 2365 1 2466
mp 132 2467 1380
mp 1228 2468 1380
mp 1242 2469 1380
mp 376 2331 2470
= 0 1
imp 2472 89
imp 365 2473
spec 189 0 1380
spec 2474 1 2475
imp 1325 365
imp 1640 365
all 2478
spec 1254 127 1380
mp 1259 2480 1380
spec 2479 17 2481
spec 2477 1 2482
mp 1242 2483 1380
mp 365 2476 2484
subst 1881 1 0 1380 2000
mp 2472 2485 2486
intro 2487
mp 192 2471 2488
intro 2489
intro 2490
intro 2491
intro 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
mp 1268 2323 2498
intro 2499
imp 1041 365
all 2501
imp 1252 2502
all 2503
imp 1013 365
all 2505
ind 1252
imp 384 908
all 2508
all 2509
imp 2510 1002
imp 2511 89
imp 2512 89
imp 255 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 1014
spec 1016 5 1380
spec 2522 1 2523
mp 1013 2524 1380
subst 1881 1 51 2525 2000
spec 92 51 1380
subst 365 51 1 2526 2527
intro 2528
gen 2529
mp 2506 2507 2530
= 169 1454
imp 2532 89
all 2533
imp 2534 89
imp 2535 296
all 2536
all 2537
s 719
* 2539 5
s 2540
= 301 2541
imp 2542 89
all 2543
imp 2544 89
* 1 2541
+ 2546 112
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
imp 2554 89
imp 2538 2555
imp 2556 89
imp 2557 89
imp 255 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 1201 1314
imp 2567 89
imp 2568 89
imp 255 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 1 127
= 5 2578
imp 2579 89
imp 2577 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2566 2585
imp 927 1133
all 2587
all 2588
imp 2589 1030
imp 2590 89
imp 2591 89
imp 255 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 1 385
= 5 2601
imp 2602 89
imp 1524 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2600 2608
all 2609
spec 1086 17 1380
spec 2610 5 2611
spec 2586 1 2612
mp 1041 2613 1380
= 1 17
mp 1077 1380 1380
intro 2616
intro 2617
mp 1079 1380 2618
intro 2619
dne 2620
refl 5
law 2622
subst 2615 5 1076 2621 2623
spec 429 1 1380
spec 428 112 2625
imp 2577 365
spec 2627 1 1380
mp 1075 1380 1380
intro 2629
intro 2630
mp 1079 1380 2631
intro 2632
dne 2633
mp 1075 2628 2634
mp 365 2626 2635
mp 525 2636 1380
subst 365 1076 5 2624 2637
mp 233 1380 2638
intro 2639
gen 2640
mp 1082 2614 2641
intro 2642
dne 2643
intro 2644
gen 2645
intro 2646
gen 2647
mp 2504 2531 2648
intro 2649
gen 2650
mp 1255 2500 2651
intro 2652
imp 1640 89
all 2654
imp 1732 89
all 2656
imp 2657 89
spec 969 385 1380
spec 2658 1 2659
* 127 1
= 2661 112
imp 2662 89
all 2663
imp 2664 89
* 385 1
= 2666 5
imp 2667 89
all 2668
imp 2669 89
imp 1453 2351
imp 2671 89
imp 2672 89
imp 255 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
* 256 112
s 2682
+ 2683 1
= 2684 1456
imp 2685 89
all 2686
imp 2687 89
+ 1461 2682
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 1453 2697
imp 2698 89
imp 2699 89
imp 255 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
* 679 127
s 2709
+ 2710 1
= 2711 1571
imp 2712 89
all 2713
imp 2714 89
+ 1576 2709
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
imp 2723 89
imp 1568 2724
imp 2725 89
imp 2726 89
imp 255 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
* 127 5
= 2736 1
imp 1596 2737
imp 2735 2738
imp 2395 1678
all 2740
all 2741
imp 2742 2415
imp 2743 89
imp 2744 89
imp 255 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
= 301 2401
imp 2754 89
all 2755
imp 2756 89
+ 2406 112
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2764 89
imp 2765 89
imp 2742 2766
imp 2767 89
imp 2768 89
imp 255 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 104
imp 2753 2778
all 2779
imp 2223 1100
imp 2781 89
imp 2782 89
imp 255 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2234 104
imp 2791 2792
all 2793
all 2794
spec 1116 256 1380
spec 2795 127 2796
spec 2780 431 2797
spec 2739 17 2798
imp 672 1565
all 2800
all 2801
= 2711 1917
imp 2803 89
all 2804
imp 2805 89
+ 1922 2709
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 2814 89
imp 2802 2815
imp 2816 89
imp 2817 89
imp 255 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
+ 1434 679
= 169 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 1565
all 2832
all 2833
* 679 112
s 2835
+ 2836 1
+ 858 385
s 2838
* 2839 5
s 2840
= 2837 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 2835
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
imp 2854 89
imp 2834 2855
imp 2856 89
imp 2857 89
imp 255 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2440 2866
+ 1549 256
= 169 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 1678
all 2873
all 2874
* 276 112
s 2876
+ 2877 1
+ 1282 127
s 2879
* 2880 5
s 2881
= 2878 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 2876
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2875 2896
imp 2897 89
imp 2898 89
imp 255 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 1814 2907
all 2908
= 1402 1571
imp 2910 89
all 2911
imp 2912 89
+ 1576 256
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 2372 2922
imp 2923 89
imp 2924 89
imp 255 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2398 2766
imp 2934 89
imp 2935 89
imp 255 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 260 1765
all 2945
all 2946
imp 2947 318
imp 2948 89
imp 2949 89
imp 255 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 1662 256
= 169 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 1765
all 2964
all 2965
+ 1434 127
s 2967
* 2968 5
s 2969
= 1158 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 1156
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 89
imp 2966 2984
imp 2985 89
imp 2986 89
imp 255 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2958 2995
all 2996
all 2997
imp 2944 2998
v n15
* 5 3000
s 3001
+ 3002 1
= 3003 282
imp 3004 89
all 3005
imp 3006 89
+ 287 3001
= 127 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 275 3015
imp 260 3016
all 3017
all 3018
imp 3019 318
imp 3020 89
imp 3021 89
imp 255 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1152 3016
all 3031
all 3032
imp 3033 1176
imp 3034 89
imp 3035 89
imp 255 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3030 3044
all 3045
all 3046
imp 1814 3047
all 3048
spec 1193 256 1380
spec 3049 385 3050
spec 2999 112 3051
mp 2933 3052 1380
spec 2909 5 3053
spec 2867 1 3054
mp 1640 3055 1380
subst 2826 636 127 1380 3056
mp 2708 2799 3057
mp 2681 3058 1380
= 431 431
= 2661 2736
imp 3061 89
spec 3062 1 1380
refl 431
law 3064
mp 3060 3063 3065
intro 3066
subst 2670 431 17 3059 3067
mp 2665 1380 3068
intro 3069
gen 3070
mp 2655 2660 3071
intro 3072
dne 3073
mp 435 1380 3074
intro 3075
gen 3076
mp 131 1380 3077
intro 3078
dne 3079
intro 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
gen 3087
mp 1250 2653 3088
intro 3089
+ 276 923
= 169 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 1133
all 3096
all 3097
+ 256 302
s 3099
* 3100 5
s 3101
= 1158 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 1156
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 89
imp 3098 3116
imp 3117 89
imp 3118 89
imp 255 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2600 3127
all 3128
imp 1189 3129
all 3130
imp 384 296
all 3132
all 3133
imp 3134 1002
imp 3135 89
imp 3136 89
imp 255 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
+ 679 0
= 169 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 296
all 3151
all 3152
* 127 112
s 3154
+ 3155 1
+ 385 0
s 3157
* 3158 5
s 3159
= 3156 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 3154
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 89
imp 3153 3174
imp 3175 89
imp 3176 89
imp 255 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3145 3185
all 3186
ind 1189
+ 276 0
= 169 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 1133
all 3194
all 3195
+ 256 0
s 3197
* 3198 5
s 3199
= 301 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 112
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3196 3214
imp 3215 89
imp 3216 89
imp 255 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
= 1 69
= 70 17
imp 1895 1014
spec 1016 112 1380
spec 3228 1 3229
mp 3145 3230 1380
subst 1881 1 51 3231 2000
spec 53 5 1380
subst 3227 51 1 3232 3233
refl 59
law 3235
subst 3226 59 5 3234 3236
imp 672 1133
all 3238
all 3239
= 1330 1917
imp 3241 89
all 3242
imp 3243 89
+ 1922 385
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 3240 3253
imp 3254 89
imp 3255 89
imp 255 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
+ 17 0
+ 112 0
= 1 3266
add0 17
law 3268
refl 3265
law 3270
subst 3267 3265 17 3269 3271
subst 3264 17 3265 3272 1380
subst 3225 5 59 3237 3273
intro 3274
gen 3275
mp 3187 3188 3276
imp 2535 1298
all 3278
all 3279
imp 3280 2555
imp 3281 89
imp 3282 89
imp 255 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 2082 1314
imp 3292 89
imp 3293 89
imp 255 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
* 1 256
= 5 3303
imp 3304 89
imp 3302 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3291 3310
imp 927 1450
all 3312
all 3313
imp 3314 1030
imp 3315 89
imp 3316 89
imp 255 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
* 1 679
= 5 3326
imp 3327 89
imp 2440 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3325 3333
all 3334
spec 1086 127 1380
spec 3335 5 3336
spec 3311 1 3337
mp 2600 3338 1380
+ 858 1454
= 169 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 1298
all 3345
all 3346
* 256 127
s 3348
+ 3349 1
+ 679 719
s 3351
* 3352 5
s 3353
= 3350 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 3348
= 17 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
imp 3367 89
imp 3347 3368
imp 3369 89
imp 3370 89
imp 255 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
+ 1282 1569
= 169 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 1450
all 3385
all 3386
s 3091
* 3388 5
s 3389
= 301 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 112
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3387 3404
imp 3405 89
imp 3406 89
imp 255 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
* 431 385
* 2736 256
= 3417 1
* 112 2601
* 127 971
= 3420 2661
subst 2615 5 2601 1380 2623
refl 3419
law 3423
subst 3421 2601 5 3422 3424
* 1 931
= 1 3420
= 3420 1
* 1076 385
* 334 1
* 5 2661
= 3430 3431
spec 86 1 1380
spec 85 112 3433
spec 3432 385 3434
= 3417 3303
= 2661 2578
spec 66 112 1380
spec 3437 1 3438
refl 3416
law 3440
subst 3436 431 1076 3439 3441
= 1 3417
* 2736 1
* 127 59
= 3444 3445
* 385 5
* 3447 1
* 385 59
= 3448 3449
all 3450
spec 86 112 1380
spec 3451 1 3452
spec 3446 385 3453
subst 3443 3416 3419 3454 3441
subst 3428 3416 3429 3442 3455
subst 3428 3429 3426 3435 3456
subst 3427 3419 3426 3457 3424
subst 3418 3429 3426 3435 3442
subst 3418 3426 3419 3458 3459
subst 3418 3419 148 3425 3460
imp 672 1450
all 3462
all 3463
* 2709 858
s 3465
+ 3466 1
= 3467 1917
imp 3468 89
all 3469
imp 3470 89
+ 1922 3465
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3464 3480
imp 3481 89
imp 3482 89
imp 255 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
s 133
+ 127 168
+ 385 112
s 3494
= 3495 1
+ 17 127
+ 51 3497
+ 385 300
= 1 3499
= 3499 1
+ 51 17
+ 127 3502
+ 51 112
+ 385 3504
= 3505 1
+ 51 133
+ 51 3494
= 3508 229
+ 1 385
= 1273 3510
spec 15 127 1380
spec 3511 17 3512
refl 3507
law 3514
subst 3509 133 3497 3513 3515
+ 385 229
+ 51 1273
= 3517 3518
+ 256 8
+ 5 1418
= 3520 3521
all 3522
spec 34 127 1380
spec 3523 51 3524
spec 3519 17 3525
subst 3506 3507 3498 3516 3526
= 3499 1273
= 300 1
+ 17 51
+ 1 112
= 113 3531
spec 15 17 1380
spec 3532 51 3533
+ 112 51
= 1 3535
= 3535 1
s 3265
s 3266
= 3539 193
refl 3538
law 3541
subst 3540 3265 17 3269 3542
addS 17 0
law 3544
subst 3537 3538 168 3543 3545
refl 3530
law 3547
subst 3536 3530 168 3546 3548
subst 3529 3530 3502 3534 3549
refl 3493
law 3551
subst 3528 168 3502 3550 3552
subst 3501 3503 3498 3527 3553
subst 3500 3493 3498 3554 3552
+ 3497 51
+ 112 385
+ 3557 51
= 3558 1
+ 51 127
+ 17 3560
+ 112 229
+ 51 113
= 3562 3563
+ 127 8
+ 5 128
= 3565 3566
all 3567
spec 34 17 1380
spec 3568 51 3569
spec 3564 127 3570
+ 127 51
+ 17 3572
+ 385 51
+ 112 3574
= 3575 113
spec 3511 51 3512
refl 3573
law 3578
subst 3576 3572 3560 3577 3579
+ 3557 1
+ 112 1273
= 3581 3582
+ 127 5
+ 3584 1
= 3585 3565
all 3586
spec 23 17 1380
spec 3587 127 3588
spec 3583 51 3589
subst 3559 3573 3561 3580 3590
subst 3559 3561 3498 3571 3591
s 3497
= 1 3558
+ 3497 0
s 3595
+ 3557 0
s 3597
= 3598 193
add0 3497
law 3600
refl 3596
law 3602
subst 3599 3595 3497 3601 3603
addS 3497 0
law 3605
subst 3559 3596 3593 3604 3606
refl 3556
law 3608
subst 3594 3556 3593 3607 3609
= 3495 193
refl 3492
law 3612
subst 3611 133 3497 3513 3613
subst 3496 3593 3556 3610 3614
subst 3496 3556 3498 3592 3615
subst 3496 3498 3493 3555 3616
+ 858 679
= 169 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 1298
all 3623
all 3624
+ 679 385
s 3626
* 3627 5
s 3628
= 2684 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 2682
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3645 89
imp 255 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
+ 1282 276
= 169 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 1450
all 3660
all 3661
s 1148
* 3663 5
s 3664
= 301 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 112
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 3662 3679
imp 3680 89
imp 3681 89
imp 255 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
s 3655
= 169 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 1450
all 3696
all 3697
* 112 858
s 3699
+ 3700 1
s 3663
* 3702 5
s 3703
= 3701 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 3699
= 17 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
imp 3717 89
imp 3698 3718
imp 3719 89
imp 3720 89
imp 255 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3690 3729
imp 927 1565
all 3731
all 3732
* 112 1282
s 3734
+ 3735 1
= 3736 936
imp 3737 89
all 3738
imp 3739 89
+ 941 3734
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 3748 89
imp 3733 3749
imp 3750 89
imp 3751 89
imp 255 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 1732 3760
all 3761
spec 964 385 1380
spec 3762 133 3763
spec 3730 431 3764
= 2837 3665
imp 3766 89
all 3767
imp 3768 89
+ 3670 2835
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 3662 3778
imp 3779 89
imp 3780 89
imp 255 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3302 3789
spec 3790 1 1380
mp 1524 3791 1380
mp 3654 3765 3792
subst 3491 3492 3493 3617 3793
subst 3415 3416 148 3461 3794
intro 3795
mp 2602 1380 1380
intro 3797
intro 3798
mp 2604 1380 3799
intro 3800
dne 3801
mp 2602 3796 3802
intro 3803
mp 1524 1380 1380
intro 3805
intro 3806
mp 2604 1380 3807
intro 3808
dne 3809
mp 1524 3804 3810
intro 3811
mp 2605 3812 1380
mp 3379 1380 3813
intro 3814
gen 3815
mp 2607 3339 3816
intro 3817
dne 3818
intro 3819
gen 3820
intro 3821
gen 3822
mp 3131 3277 3823
intro 3824
gen 3825
gen 3826
gen 3827
mp 1194 3090 3828
intro 3829
= 718 2541
imp 3831 89
all 3832
imp 3833 89
+ 2546 127
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
imp 2538 3843
imp 3844 89
imp 3845 89
imp 255 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 2566 104
imp 3854 3855
all 3856
all 3857
imp 1115 3858
all 3859
= 718 242
imp 3861 89
all 3862
imp 3863 89
+ 247 127
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 2510 3873
imp 3874 89
imp 3875 89
imp 255 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 2521 104
imp 3884 3885
all 3886
all 3887
ind 1115
= 17 1
imp 3145 1014
spec 1016 17 1380
spec 3891 1 3892
mp 2521 3893 1380
subst 1881 1 51 3894 2000
spec 3891 5 3892
mp 3884 3896 1380
subst 3890 51 1 3895 3897
intro 3898
intro 3899
gen 3900
gen 3901
mp 3888 3889 3902
= 17 2578
imp 3904 89
imp 2577 3905
imp 3906 89
imp 3907 89
all 3908
= 169 1569
imp 3910 89
all 3911
imp 3912 89
imp 3913 1133
all 3914
all 3915
s 923
* 3917 5
s 3918
= 301 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 112
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
imp 3932 89
imp 3916 3933
imp 3934 89
imp 3935 89
imp 255 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 2338 1470
imp 3945 89
imp 3946 89
imp 255 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 2603
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3944 3960
imp 927 1298
all 3962
all 3963
imp 3964 1030
imp 3965 89
imp 3966 89
imp 255 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 1045 1450
all 3976
all 3977
imp 3978 1064
imp 3979 89
imp 3980 89
imp 255 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 3305
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3975 3994
all 3995
spec 1086 112 1380
spec 3996 17 3997
spec 3961 5 3998
mp 3854 3999 1380
= 17 2601
imp 4001 89
imp 3955 4002
imp 4003 89
imp 4004 89
all 4005
= 718 3919
imp 4007 89
all 4008
imp 4009 89
+ 3924 127
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 3916 4019
imp 4020 89
imp 4021 89
imp 255 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 169 2399
imp 4031 89
all 4032
imp 4033 89
imp 4034 1298
all 4035
all 4036
s 1454
* 4038 5
s 4039
= 301 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 112
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4037 4054
imp 4055 89
imp 4056 89
imp 255 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 2372 1585
imp 4066 89
imp 4067 89
imp 255 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 3305
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4065 4081
spec 3335 112 3336
spec 4082 5 4083
mp 4030 4084 1380
= 112 17
= 127 1
* 17 256
= 4088 1
= 1 112
mp 4001 1380 1380
intro 4091
intro 4092
mp 4003 1380 4093
intro 4094
dne 4095
refl 17
law 4097
subst 4090 17 2601 4096 4098
= 4088 3303
imp 2338 2134
imp 4101 89
imp 4102 89
imp 255 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
= 1330 1571
imp 4112 89
all 4113
imp 4114 89
+ 1576 385
= 17 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4115 4121
imp 4122 89
imp 4123 89
imp 2372 4124
imp 4125 89
imp 4126 89
imp 255 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4076 3890
imp 4135 4136
imp 2944 104
imp 2426 4138
all 4139
spec 4140 5 1380
spec 4137 1 4141
= 112 386
imp 4143 89
imp 4111 4144
mp 4111 1380 1380
intro 4146
intro 4147
mp 4145 1380 4148
intro 4149
dne 4150
mp 4111 4142 4151
mp 3955 1380 1380
intro 4153
intro 4154
mp 4003 1380 4155
intro 4156
dne 4157
mp 3955 4152 4158
refl 386
law 4160
subst 4100 5 1 4159 4161
subst 4089 2601 17 4099 4162
mp 4143 1380 1380
intro 4164
intro 4165
mp 4145 1380 4166
intro 4167
dne 4168
subst 4087 386 17 4163 4169
mp 4086 1380 4170
intro 4171
gen 4172
mp 4006 4085 4173
intro 4174
dne 4175
mp 37 1380 4176
intro 4177
gen 4178
mp 3909 4000 4179
intro 4180
dne 4181
intro 4182
intro 4183
gen 4184
gen 4185
intro 4186
gen 4187
mp 3860 3903 4188
gen 4189
mp 1117 3830 4190
intro 4191
imp 3909 89
= 112 2601
imp 4194 89
imp 3955 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
* 719 17
s 4201
= 7 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 5
= 112 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
all 4216
= 385 268
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 266 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
all 4227
spec 501 5 1380
spec 4228 1 4229
spec 499 112 4230
= 127 3303
imp 4232 89
imp 4076 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
spec 4236 1 1380
= 127 248
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 246 4244
imp 4245 89
= 256 268
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 266 4251
imp 4252 89
= 256 1125
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 1124 4258
imp 4259 89
imp 4253 4260
imp 1198 4261
all 4262
all 4263
= 169 1203
imp 4265 89
all 4266
imp 4267 89
+ 1208 17
= 127 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 4276 89
imp 4264 4277
imp 4278 89
imp 4279 89
imp 4246 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
spec 3953 17 1380
* 51 17
s 4287
= 224 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 51
= 112 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
* 280 127
s 4302
= 279 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 277
= 385 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
imp 882 4316
imp 1045 4317
all 4318
all 4319
imp 4320 4216
imp 4321 89
imp 4322 89
imp 4301 4323
imp 4324 89
spec 4283 5 1380
mp 4301 1380 1380
= 301 1569
imp 4328 89
all 4329
imp 4330 89
= 7 545
imp 4332 89
all 4333
imp 4334 89
* 1 545
+ 4336 5
= 256 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
s 300
* 4345 385
s 4346
= 1120 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 1118
= 256 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 4344 4360
imp 4331 4361
* 280 256
s 4363
= 1285 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 1283
= 679 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 688 4377
imp 4034 4378
all 4379
spec 4380 5 1380
spec 4362 1 4381
= 1533 1454
imp 4383 89
all 4384
imp 4385 89
= 301 276
imp 4387 89
all 4388
imp 4389 89
= 1650 5
imp 4391 89
all 4392
imp 4393 89
= 301 5
imp 4395 89
all 4396
imp 4397 89
imp 4394 4398
imp 4390 4399
= 718 17
imp 4401 89
all 4402
imp 4403 89
imp 108 1391
imp 4404 4405
all 4406
spec 125 6 1380
spec 4407 256 4408
spec 4400 923 4409
mp 1045 4410 1380
spec 102 256 1380
mp 4386 4411 4412
mp 2535 4382 4413
mp 882 4414 1380
intro 4415
intro 4416
gen 4417
gen 4418
mp 4320 1380 4419
mp 4215 4420 1380
intro 4421
mp 4322 4327 4422
intro 4423
mp 4325 4326 4424
intro 4425
mp 4285 4286 4426
intro 4427
mp 3955 1380 4428
* 2539 17
s 4430
= 973 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 971
= 112 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
= 718 4431
imp 4445 89
all 4446
imp 4447 89
+ 4436 127
= 112 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
* 3917 112
s 4457
= 1330 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 385
= 127 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
= 7 4458
imp 4472 89
all 4473
imp 4474 89
+ 4463 5
= 127 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 4087
imp 4471 4484
* 4038 127
s 4486
= 169 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 17
= 385 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
= 7 4487
imp 4501 89
all 4502
imp 4503 89
+ 4492 5
= 385 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 104
imp 4500 4513
all 4514
= 169 545
imp 4516 89
all 4517
imp 4518 89
+ 4336 17
= 256 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4344 104
imp 4527 4528
all 4529
all 4530
= 679 623
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 621 4536
imp 4537 89
= 679 772
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 771 4543
imp 4544 89
imp 4545 104
imp 4538 4546
all 4547
all 4548
all 4549
spec 785 17 1380
spec 4550 5 4551
spec 4531 302 4552
spec 4515 112 4553
spec 4485 2601 4554
mp 4456 4555 1380
= 1330 719
imp 4557 89
all 4558
imp 4559 89
= 1402 923
imp 4561 89
all 4562
imp 4563 89
* 923 112
s 4565
= 7 4566
imp 4567 89
all 4568
imp 4569 89
* 1 4566
+ 4571 5
= 127 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4570 4577
imp 4578 89
= 895 4458
imp 4580 89
all 4581
imp 4582 89
+ 4463 893
= 127 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4583 4589
imp 4590 89
imp 4579 4591
imp 4564 4592
imp 2535 4317
all 4594
spec 4595 127 1380
spec 4593 1 4596
spec 92 302 1380
mp 4560 4597 4598
mp 4215 4599 1380
mp 4444 4556 4600
mp 4194 4429 4601
intro 4602
mp 4197 4239 4603
intro 4604
mp 4238 1380 4605
intro 4606
gen 4607
mp 4217 4231 4608
intro 4609
dne 4610
intro 4611
mp 1029 1380 1380
intro 4613
intro 4614
mp 1031 1380 4615
intro 4616
dne 4617
mp 1029 4612 4618
intro 4619
mp 930 1380 1380
intro 4621
intro 4622
mp 1031 1380 4623
intro 4624
dne 4625
mp 930 4620 4626
intro 4627
mp 1032 1380 1380
intro 4629
intro 4630
mp 1034 1380 4631
intro 4632
dne 4633
mp 1032 4628 4634
intro 4635
mp 255 1380 1380
intro 4637
intro 4638
mp 1034 1380 4639
intro 4640
dne 4641
mp 255 4636 4642
intro 4643
mp 1035 4644 1380
mp 4200 1380 4645
intro 4646
gen 4647
mp 1037 1380 4648
intro 4649
dne 4650
mp 4193 1380 4651
intro 4652
gen 4653
mp 1040 1380 4654
intro 4655
dne 4656
intro 4657
gen 4658
gen 4659
gen 4660
mp 1087 4192 4661
intro 4662
= 5 51
= 17 51
= 718 4288
imp 4666 89
all 4667
imp 4668 89
+ 4293 127
= 112 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
= 7 4288
imp 4678 89
all 4679
imp 4680 89
+ 4293 5
= 112 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
= 112 1
imp 4689 4690
imp 4677 4691
* 51 112
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 17
= 127 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
= 7 4694
imp 4708 89
all 4709
imp 4710 89
+ 4699 5
= 127 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 104
imp 4707 4720
all 4721
= 256 623
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 621 4727
imp 4728 89
= 256 772
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 771 4734
imp 4735 89
imp 4736 104
imp 4729 4737
all 4738
all 4739
all 4740
spec 785 5 1380
spec 4741 1 4742
spec 783 0 4743
spec 4722 17 4744
spec 4692 51 4745
mp 1001 4746 1380
mp 255 4747 1380
intro 4748
mp 1001 1380 1380
intro 4750
intro 4751
mp 1003 1380 4752
intro 4753
dne 4754
mp 1001 4749 4755
intro 4756
mp 989 1380 1380
intro 4758
intro 4759
mp 1003 1380 4760
intro 4761
dne 4762
mp 989 4757 4763
intro 4764
mp 1004 1380 1380
intro 4766
intro 4767
mp 1006 1380 4768
intro 4769
dne 4770
mp 1004 4765 4771
intro 4772
mp 1006 1380 4639
intro 4774
dne 4775
mp 255 4773 4776
intro 4777
mp 1007 4778 1380
mp 4665 1380 4779
intro 4780
gen 4781
mp 1009 1380 4782
intro 4783
dne 4784
mp 4664 1380 4785
intro 4786
gen 4787
mp 1012 1380 4788
intro 4789
dne 4790
intro 4791
gen 4792
gen 4793
mp 1017 4663 4794
intro 4795
imp 1041 89
all 4797
imp 4798 89
imp 968 4799
all 4800
imp 1013 89
all 4802
imp 4803 89
ind 968
spec 4802 51 1380
spec 416 1 1380
mp 416 4806 4807
intro 4808
mp 4804 4805 4809
imp 2566 89
all 4811
imp 4812 89
* 1 17
spec 4811 4814 1380
* 112 256
s 4816
+ 4817 1
= 4818 2541
imp 4819 89
all 4820
imp 4821 89
+ 2546 4816
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
imp 2538 4831
imp 4832 89
imp 4833 89
imp 255 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 1075 4842
* 112 679
s 4844
+ 4845 1
= 4846 936
imp 4847 89
all 4848
imp 4849 89
+ 941 4844
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 2589 4859
imp 4860 89
imp 4861 89
imp 255 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 1147 4870
all 4871
spec 964 17 1380
spec 4872 5 4873
spec 4843 1 4874
mp 922 4875 1380
mp 961 4815 4876
intro 4877
mp 4813 1380 4878
intro 4879
gen 4880
mp 967 1380 4881
intro 4882
dne 4883
intro 4884
gen 4885
mp 4801 4810 4886
gen 4887
mp 970 4796 4888
intro 4889
* 127 256
s 4891
+ 4892 1
= 4893 2541
imp 4894 89
all 4895
imp 4896 89
+ 2546 4891
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 2538 4906
imp 4907 89
imp 4908 89
imp 255 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
* 385 679
s 4918
+ 4919 1
= 4920 3919
imp 4921 89
all 4922
imp 4923 89
+ 3924 4918
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
imp 4932 89
imp 3916 4933
imp 4934 89
imp 4935 89
imp 255 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 7 542
imp 4945 89
all 4946
imp 4947 89
* 1 542
+ 4949 5
= 256 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4957 275
imp 3913 4958
all 4959
all 4960
imp 4961 89
imp 4932 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 688 275
imp 4034 4970
all 4971
all 4972
imp 4973 89
imp 4053 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
* 17 127
= 858 827
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 825 4988
imp 4989 89
imp 4990 275
imp 260 4991
all 4992
all 4993
imp 4994 89
imp 317 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
all 5003
all 5004
spec 850 5 1380
spec 5005 1 5006
spec 848 300 5007
spec 4982 4983 5008
* 256 276
s 5010
+ 5011 1
= 5012 4040
imp 5013 89
all 5014
imp 5015 89
+ 4045 5010
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
imp 5024 89
imp 4037 5025
imp 5026 89
imp 5027 89
imp 255 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
s 1282
= 169 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 1450
all 5042
all 5043
* 679 858
s 5045
+ 5046 1
s 1569
* 5048 5
s 5049
= 5047 5050
imp 5051 89
all 5052
imp 5053 89
* 1 5050
+ 5055 5045
= 17 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5054 5061
imp 5062 89
imp 5063 89
imp 5044 5064
imp 5065 89
imp 5066 89
imp 255 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 112 248
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 246 5080
imp 5081 89
= 385 1290
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 1289 5087
imp 5088 89
imp 4224 5089
imp 4034 5090
all 5091
all 5092
= 112 5017
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5016 5098
imp 5099 89
imp 5100 89
imp 5093 5101
imp 5102 89
imp 5103 89
imp 5082 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
spec 5073 5 1380
spec 5107 1 1380
= 224 4694
imp 5112 89
all 5113
imp 5114 89
+ 4699 51
= 127 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
= 229 923
imp 5124 89
all 5125
imp 5126 89
= 229 1454
imp 5128 89
all 5129
imp 5130 89
* 51 127
s 5132
= 7 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 5
= 385 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 5146 4689
imp 5131 5147
spec 4960 0 1380
spec 5148 51 5149
spec 421 385 1380
mp 5127 5150 5151
mp 5123 5152 1380
mp 255 1380 5153
= 5 679
imp 5155 89
* 280 385
s 5157
= 1120 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 1118
= 256 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
+ 280 1
= 5172 1569
imp 5173 89
all 5174
imp 5175 89
+ 4345 1
= 5177 2399
imp 5178 89
all 5179
imp 5180 89
* 4345 256
s 5182
= 7 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 5
= 679 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
* 4345 127
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 385 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5196 5211
imp 5181 5212
* 1 276
imp 834 4957
imp 5041 5215
all 5216
spec 5217 6 1380
spec 5213 5214 5218
= 5177 6
imp 5220 89
all 5221
imp 5222 89
imp 4398 5223
spec 175 6 1380
spec 5224 679 5225
mp 1198 5226 1380
mp 5176 5219 5227
= 301 858
imp 5229 89
all 5230
imp 5231 89
* 300 256
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 679 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
= 1285 5183
imp 5248 89
all 5249
imp 5250 89
+ 5188 1283
= 679 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5247 5259
imp 5232 5260
* 280 679
s 5262
= 1437 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 1435
= 276 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
imp 834 5276
imp 1548 5277
all 5278
spec 5279 5 1380
spec 5261 1 5280
mp 1198 5281 1380
all 5217
s 1434
= 169 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 868
all 5289
all 5290
= 301 2399
imp 5292 89
all 5293
imp 5294 89
imp 779 5247
imp 5295 5296
imp 5291 5297
s 1549
= 169 5299
imp 5300 89
all 5301
imp 5302 89
* 168 858
s 5304
= 7 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 5
= 1282 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
imp 5318 834
imp 5303 5319
all 5320
all 5321
imp 4957 834
imp 5041 5323
imp 5322 5324
all 5325
* 168 1282
s 5327
= 7 5328
imp 5329 89
all 5330
imp 5331 89
* 1 5328
+ 5333 5
= 1434 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5332 5339
imp 5340 89
imp 5341 867
imp 672 5342
all 5343
all 5344
imp 688 867
imp 875 5346
imp 5345 5347
all 5348
all 5349
* 168 1434
s 5351
= 7 5352
imp 5353 89
all 5354
imp 5355 89
* 1 5352
+ 5357 5
= 1549 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5356 5363
imp 5364 89
= 1282 681
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 678 5370
imp 5371 89
imp 5365 5372
imp 672 5373
all 5374
all 5375
= 276 798
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 796 5381
imp 5382 89
imp 5383 5318
imp 875 5384
imp 5376 5385
all 5386
all 5387
all 5388
* 168 1549
s 5390
= 7 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 5
= 1662 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 5404 688
imp 672 5405
all 5406
all 5407
imp 882 5341
imp 875 5409
imp 5408 5410
all 5411
all 5412
all 5413
all 5414
= 1749 860
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 857 5420
imp 5421 89
imp 5422 688
imp 672 5423
all 5424
all 5425
= 1549 681
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 678 5431
imp 5432 89
imp 882 5433
imp 875 5434
imp 5426 5435
all 5436
all 5437
all 5438
all 5439
all 5440
spec 891 385 1380
spec 5441 127 5442
spec 5415 112 5443
spec 5389 17 5444
spec 5350 1454 5445
spec 5326 5 5446
spec 5298 1 5447
mp 5283 5448 1380
mp 3913 5449 1380
mp 275 5450 1380
mp 4957 5282 5451
mp 5171 5228 5452
intro 5453
= 25 276
imp 5455 89
all 5456
imp 5457 89
imp 3890 89
imp 5459 4398
imp 121 5460
spec 210 5 1380
spec 5461 679 5462
= 301 6
imp 5464 89
all 5465
imp 5466 89
imp 5467 121
spec 445 5 1380
spec 5468 679 5469
mp 3913 5470 1380
mp 5458 5463 5471
mp 5156 5472 1380
mp 1198 5454 5473
mp 1132 1380 5474
intro 5475
* 17 1282
s 5477
+ 5478 1
s 6
* 5480 127
s 5481
= 5479 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 5477
= 385 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
subst 2615 5 679 1380 2623
s 2399
* 5497 127
s 5498
= 1285 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 1283
= 385 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
* 1569 112
s 5513
= 7 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 5
= 127 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
= 1601 5514
imp 5528 89
all 5529
imp 5530 89
+ 5519 679
= 127 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
* 2399 127
s 5540
= 1697 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 276
= 385 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
= 7 5541
imp 5555 89
all 5556
imp 5557 89
+ 5546 5
= 385 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
= 679 1
imp 5566 5567
imp 5554 5568
* 5037 385
s 5570
= 169 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 17
= 256 5577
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
= 256 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 104
imp 5584 5597
all 5598
= 169 5234
imp 5600 89
all 5601
imp 5602 89
+ 5239 17
= 679 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5247 104
imp 5611 5612
all 5613
all 5614
= 276 623
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 621 5620
imp 5621 89
= 276 772
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 771 5627
imp 5628 89
imp 5629 104
imp 5622 5630
all 5631
all 5632
all 5633
spec 785 112 1380
spec 5634 17 5635
spec 5615 679 5636
spec 5599 256 5637
spec 5569 1 5638
* 1569 385
s 5640
= 1601 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 679
= 256 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
= 1697 1569
imp 5655 89
all 5656
imp 5657 89
+ 2399 1
= 5659 2399
imp 5660 89
all 5661
imp 5662 89
* 2399 256
s 5664
= 7 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 5
= 679 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 5566
imp 5663 5679
spec 5217 679 1380
spec 5680 256 5681
spec 92 1454 1380
mp 5658 5682 5683
mp 5654 5684 1380
mp 5539 5639 5685
= 169 586
imp 5687 89
all 5688
imp 5689 89
* 1 586
+ 5691 17
= 385 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
subst 5699 5 679 1380 1380
mp 5527 5686 5700
subst 5512 256 1 5701 1380
subst 5495 679 5 5496 5702
mp 1132 1380 5703
intro 5704
mp 5156 5476 5705
intro 5706
dne 5707
intro 5708
intro 5709
gen 5710
gen 5711
mp 3916 1380 5712
mp 4932 5713 1380
intro 5714
mp 4935 5154 5715
intro 5716
mp 4938 5111 5717
intro 5718
mp 5109 5110 5719
intro 5720
intro 5721
mp 4961 1380 1380
intro 5723
intro 5724
mp 4963 1380 5725
intro 5726
dne 5727
mp 4961 5722 5728
intro 5729
mp 4932 1380 1380
intro 5731
intro 5732
mp 4963 1380 5733
intro 5734
dne 5735
mp 4932 5730 5736
intro 5737
mp 4964 5738 1380
mp 5075 1380 5739
intro 5740
gen 5741
mp 4966 1380 5742
intro 5743
dne 5744
mp 5036 1380 5745
intro 5746
gen 5747
mp 4969 5009 5748
intro 5749
dne 5750
intro 5751
mp 317 1380 1380
intro 5753
intro 5754
mp 912 1380 5755
intro 5756
dne 5757
mp 317 5752 5758
intro 5759
mp 911 1380 1380
intro 5761
intro 5762
mp 912 1380 5763
intro 5764
dne 5765
mp 911 5760 5766
intro 5767
mp 913 1380 1380
intro 5769
intro 5770
mp 915 1380 5771
intro 5772
dne 5773
mp 913 5768 5774
intro 5775
mp 915 1380 4639
intro 5777
dne 5778
mp 255 5776 5779
intro 5780
mp 916 5781 1380
mp 4944 1380 5782
intro 5783
gen 5784
mp 918 1380 5785
intro 5786
dne 5787
mp 4917 1380 5788
intro 5789
gen 5790
mp 921 1380 5791
intro 5792
dne 5793
intro 5794
gen 5795
gen 5796
gen 5797
mp 965 4890 5798
intro 5799
* 300 679
s 5801
= 7 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 5
= 276 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
imp 5815 89
all 5816
imp 867 89
all 5818
imp 5819 89
= 1282 268
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 266 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
all 5830
spec 501 256 1380
spec 5831 385 5832
spec 5820 5 5833
= 169 5802
imp 5835 89
all 5836
imp 5837 89
+ 5807 17
= 276 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
* 302 276
s 5847
= 7 5848
imp 5849 89
all 5850
imp 5851 89
* 1 5848
+ 5853 5
= 858 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5852 5859
imp 5860 89
* 302 256
s 5862
= 169 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 17
= 679 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
= 7 5863
imp 5877 89
all 5878
imp 5879 89
+ 5868 5
= 679 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 104
imp 5876 5889
* 719 679
s 5891
= 169 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 17
= 276 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
= 7 5892
imp 5906 89
all 5907
imp 5908 89
+ 5897 5
= 276 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
imp 5917 104
imp 5905 5918
all 5919
* 300 276
s 5921
= 169 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 17
= 858 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
= 7 5922
imp 5936 89
all 5937
imp 5938 89
+ 5927 5
= 858 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 104
imp 5935 5948
all 5949
all 5950
= 1282 623
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 621 5956
imp 5957 89
= 1282 772
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 771 5963
imp 5964 89
imp 5965 104
imp 5958 5966
all 5967
all 5968
all 5969
spec 785 385 1380
spec 5970 127 5971
spec 5951 17 5972
spec 5920 1 5973
spec 5890 5 5974
= 301 127
imp 5976 89
all 5977
imp 5978 89
= 718 385
imp 5980 89
all 5981
imp 5982 89
imp 5861 5888
imp 5983 5984
imp 260 5319
all 5986
spec 5987 17 1380
spec 5985 1 5988
mp 5979 5989 1380
mp 5815 5990 1380
mp 4344 5975 5991
mp 4527 5992 1380
subst 5861 1 5 5993 1380
mp 5846 1380 5994
intro 5995
gen 5996
mp 5817 5834 5997
intro 5998
dne 5999
intro 6000
intro 6001
intro 6002
gen 6003
gen 6004
gen 6005
gen 6006
gen 6007
gen 6008
gen 6009
mp 892 5800 6010
intro 6011
imp 529 450
imp 365 6013
all 6014
+ 385 17
+ 6016 1
= 6017 5
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
imp 6024 89
imp 365 6025
imp 6026 89
imp 6027 89
all 6028
+ 256 112
+ 6030 1
= 6031 5
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 453 6036
imp 6037 89
imp 6038 89
imp 365 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
spec 463 113 1380
spec 6044 5 6045
imp 867 275
imp 1045 6047
all 6048
all 6049
imp 6050 89
imp 1099 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 834 805
imp 260 6060
all 6061
all 6062
imp 6063 89
all 6064
= 1273 5
imp 6066 89
all 6067
imp 6068 89
imp 1329 450
imp 365 6070
all 6071
imp 867 805
imp 1045 6073
all 6074
all 6075
imp 6076 89
all 6077
imp 6078 89
imp 1864 6079
imp 6072 6080
imp 365 6081
= 1533 5
imp 6083 89
all 6084
imp 6085 89
imp 5318 805
imp 672 6087
all 6088
all 6089
imp 6090 89
all 6091
imp 6092 89
imp 6086 6093
imp 453 6094
imp 365 6095
all 6096
= 1434 681
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 678 6102
imp 6103 89
imp 6104 805
imp 672 6105
all 6106
all 6107
imp 6108 89
all 6109
imp 6110 89
imp 4394 6111
imp 453 6112
imp 365 6113
all 6114
all 6115
spec 818 127 1380
spec 6116 112 6117
spec 6097 17 6118
spec 6082 1 6119
mp 365 6120 1380
mp 6015 6121 1380
= 1273 6016
imp 6123 89
all 6124
imp 6125 89
= 1418 6030
imp 6127 89
all 6128
imp 6129 89
imp 6035 1864
imp 6130 6131
= 1533 17
imp 6133 89
all 6134
imp 6135 89
imp 108 6086
imp 6136 6137
all 6138
spec 125 127 1380
spec 6139 3584 6140
spec 6132 1 6141
= 3584 3584
spec 6124 5 1380
refl 3584
law 6145
mp 6143 6144 6146
intro 6147
mp 6126 6142 6148
mp 6021 6149 1380
mp 6069 6122 6150
imp 5318 275
imp 1198 6152
all 6153
all 6154
imp 6155 89
imp 2094 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
* 719 112
s 6165
= 718 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 127
= 5 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
= 127 4950
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 4948 6184
imp 6185 89
= 112 4950
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 4948 6191
imp 6192 89
imp 6186 6193
imp 1045 6194
all 6195
all 6196
imp 6197 89
imp 6179 6198
imp 6199 89
imp 6200 89
all 6201
imp 1329 577
imp 365 6203
all 6204
imp 1485 658
imp 365 6206
all 6207
* 923 127
s 6209
= 169 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 17
= 5 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
= 385 681
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 678 6228
imp 6229 89
imp 6230 695
imp 1198 6231
all 6232
all 6233
imp 6234 89
imp 6223 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 333 6240
imp 6208 6241
imp 654 6242
imp 333 533
imp 365 6244
all 6245
= 5 4520
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 4519 6251
imp 6252 89
= 256 827
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 825 6258
imp 6259 89
= 112 827
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 825 6265
imp 6266 89
imp 6260 6267
imp 672 6268
all 6269
all 6270
imp 6271 89
imp 6253 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 529 6277
imp 6246 6278
imp 525 6279
all 6280
spec 711 1 1380
spec 710 5 6282
spec 6281 112 6283
spec 6243 17 6284
mp 233 6285 1380
mp 6205 6286 1380
= 6031 17
imp 6288 89
all 6289
imp 6290 89
= 113 6030
imp 6292 89
all 6293
imp 6294 89
+ 679 127
= 128 6296
imp 6297 89
all 6298
imp 6299 89
+ 6296 1
= 6301 5
imp 6302 89
all 6303
imp 6304 89
imp 6305 790
imp 6300 6306
= 1273 17
imp 6308 89
all 6309
imp 6310 89
imp 108 6069
imp 6311 6312
all 6313
spec 125 17 1380
spec 6314 6016 6315
spec 6307 5 6316
+ 17 385
= 6318 6016
spec 6293 385 1380
spec 3532 385 3533
mp 6319 6320 6321
intro 6322
mp 6295 6317 6323
mp 6291 6324 1380
mp 117 6287 6325
= 1402 1456
imp 6327 89
all 6328
imp 6329 89
+ 1461 256
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6330 6336
imp 6337 89
imp 5341 275
imp 1433 6339
all 6340
all 6341
imp 6342 89
imp 6338 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
spec 6349 1 1380
imp 867 6193
imp 1045 6353
all 6354
all 6355
imp 6356 89
imp 6179 6357
imp 6358 89
spec 6159 17 1380
mp 6179 1380 1380
= 385 5240
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 5238 6366
imp 6367 89
= 127 5240
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 5238 6373
imp 6374 89
imp 6368 6375
imp 4390 6376
= 385 827
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 825 6382
imp 6383 89
imp 6260 6384
imp 1433 6385
all 6386
spec 6387 5 1380
spec 6377 1 6388
mp 1045 6389 1380
* 300 858
s 6391
= 7 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 5
= 1282 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
imp 6405 6368
imp 4390 6406
imp 5341 6260
imp 1433 6408
all 6409
spec 6410 5 1380
spec 6407 1 6411
mp 1045 6412 1380
mp 867 6413 1380
mp 6186 6390 6414
intro 6415
intro 6416
gen 6417
gen 6418
mp 6356 6361 6419
intro 6420
mp 6359 6360 6421
intro 6422
mp 6161 6352 6423
intro 6424
intro 6425
mp 6197 1380 1380
intro 6427
intro 6428
mp 6199 1380 6429
intro 6430
dne 6431
mp 6197 6426 6432
intro 6433
intro 6361
intro 6435
mp 6199 1380 6436
intro 6437
dne 6438
mp 6179 6434 6439
intro 6440
mp 6200 6441 1380
mp 6351 1380 6442
intro 6443
gen 6444
mp 6202 6326 6445
intro 6446
dne 6447
mp 6164 1380 6448
intro 6449
gen 6450
mp 6065 6151 6451
intro 6452
dne 6453
intro 6454
mp 6021 1380 1380
intro 6456
intro 6457
mp 6023 1380 6458
intro 6459
dne 6460
mp 6021 6455 6461
intro 6462
mp 6015 1380 1380
intro 6464
intro 6465
mp 6023 1380 6466
intro 6467
dne 6468
mp 6015 6463 6469
intro 6470
mp 6024 1380 1380
intro 6472
intro 6473
mp 6026 1380 6474
intro 6475
dne 6476
mp 6024 6471 6477
intro 6478
mp 365 1380 1380
intro 6480
intro 6481
mp 6026 1380 6482
intro 6483
dne 6484
mp 365 6479 6485
intro 6486
mp 6027 6487 1380
mp 6059 1380 6488
intro 6489
gen 6490
mp 6029 6046 6491
intro 6492
dne 6493
gen 6494
gen 6495
gen 6496
gen 6497
mp 851 6012 6498
intro 6499
= 169 127
imp 6501 89
all 6502
imp 6503 89
imp 834 6193
imp 6504 6505
all 6506
all 6507
imp 6508 89
all 6509
imp 6510 89
imp 333 6511
all 6512
= 25 17
imp 6514 89
all 6515
imp 6516 89
spec 6512 5 1380
spec 92 5 1380
mp 6517 6518 6519
intro 6520
= 169 302
imp 6522 89
all 6523
imp 6524 89
imp 6525 6505
all 6526
all 6527
imp 6528 89
all 6529
imp 6530 89
imp 584 6531
imp 6512 6532
all 6533
= 2 17
imp 6535 89
all 6536
imp 6537 89
imp 384 806
all 6539
all 6540
imp 6541 89
all 6542
imp 6543 89
imp 6538 6544
ind 6512
= 0 268
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 266 6551
imp 6552 89
imp 4957 6553
imp 384 6554
all 6555
all 6556
spec 6542 0 1380
= 169 17
imp 6559 89
all 6560
imp 6561 89
spec 181 5 1380
= 301 0
imp 6564 89
all 6565
imp 6566 89
imp 97 4398
imp 6567 6568
spec 4407 0 4408
spec 6569 5 6570
mp 384 6571 1380
spec 97 5 1380
mp 6538 6572 6573
mp 6562 6563 6574
intro 6575
dne 6576
intro 6577
intro 6578
gen 6579
gen 6580
mp 6557 6558 6581
intro 6582
intro 6583
mp 6545 6546 6584
mp 333 1380 1380
= 169 719
imp 6587 89
all 6588
imp 6589 89
imp 867 695
imp 6590 6591
all 6592
all 6593
imp 6594 89
all 6595
imp 6596 89
imp 5247 89
all 6598
imp 834 89
all 6600
imp 6601 89
= 858 268
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 266 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
all 6612
spec 501 385 1380
spec 6613 127 6614
spec 6602 5 6615
imp 5318 6267
imp 927 6617
all 6618
all 6619
imp 6620 89
all 6621
imp 6622 89
* 302 385
s 6624
= 169 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 17
= 5 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
imp 6384 6267
imp 260 6639
all 6640
all 6641
imp 6642 89
imp 6638 6643
imp 6644 89
imp 6645 89
all 6646
= 59 256
imp 6648 89
all 6649
imp 6650 89
imp 1329 6651
imp 365 6652
all 6653
* 719 256
s 6655
= 169 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 17
= 5 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
= 256 860
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 857 6674
imp 6675 89
= 112 860
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 857 6681
imp 6682 89
imp 6676 6683
imp 1045 6684
all 6685
all 6686
imp 6687 89
imp 6669 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 1329 6693
imp 6654 6694
imp 1259 6695
= 59 679
imp 6697 89
all 6698
imp 6699 89
imp 333 6700
imp 365 6701
all 6702
= 5 5839
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 5838 6708
imp 6709 89
= 679 5311
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 5309 6715
imp 6716 89
= 112 5311
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 5309 6722
imp 6723 89
imp 6717 6724
imp 672 6725
all 6726
all 6727
imp 6728 89
imp 6710 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 1485 6734
imp 6703 6735
imp 1532 6736
all 6737
= 276 681
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 678 6743
imp 6744 89
imp 6745 695
imp 672 6746
all 6747
all 6748
imp 6749 89
imp 668 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 333 6755
imp 661 6756
imp 654 6757
all 6758
all 6759
spec 711 5 1380
spec 6760 112 6761
spec 6738 17 6762
spec 6696 1 6763
mp 525 6764 1380
imp 1600 6651
imp 365 6766
spec 6767 1 1380
mp 365 6768 1380
= 128 256
imp 6770 89
all 6771
imp 6772 89
imp 6069 108
imp 1626 6774
spec 125 1 1380
spec 124 112 6776
spec 6775 385 6777
mp 529 6778 1380
mp 6773 6779 1380
mp 1485 6769 6780
intro 6781
intro 6782
gen 6783
mp 536 6765 6784
= 1533 127
imp 6786 89
all 6787
imp 6788 89
imp 4394 108
imp 5458 6790
spec 124 256 6776
spec 6791 112 6792
* 302 679
s 6794
= 7 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 5
= 276 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
imp 6808 1696
= 8 858
imp 6810 89
all 6811
imp 6812 89
imp 867 6813
all 6814
= 8 1282
imp 6816 89
all 6817
imp 6818 89
imp 5827 6819
all 6820
all 6821
spec 716 256 1380
spec 6822 385 6823
spec 6815 17 6824
spec 6809 1 6825
mp 5247 6826 1380
mp 1600 6793 6827
mp 6789 6828 1380
mp 529 6785 6829
imp 5341 6683
imp 2535 6831
all 6832
all 6833
imp 6834 89
all 6835
imp 6836 89
spec 6835 1 1380
= 5 385
imp 6839 89
= 301 679
imp 6841 89
all 6842
imp 6843 89
= 256 5940
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 5939 6849
imp 6850 89
= 127 5940
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 5939 6856
imp 6857 89
imp 6851 6858
imp 6844 6859
= 385 5311
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 5309 6865
imp 6866 89
imp 6717 6867
imp 1198 6868
all 6869
spec 6870 5 1380
spec 6860 1 6871
mp 260 6872 1380
* 300 1282
s 6874
= 7 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 5
= 1434 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
imp 6888 6851
imp 6844 6889
imp 5365 6717
imp 1198 6891
all 6892
spec 6893 5 1380
spec 6890 1 6894
mp 260 6895 1380
mp 5318 6896 1380
mp 6384 6873 6897
intro 6898
= 25 256
imp 6900 89
all 6901
imp 6902 89
spec 5461 385 5462
spec 5468 385 5469
mp 927 6905 1380
mp 6903 6904 6906
mp 6840 6907 1380
mp 260 6899 6908
mp 6267 1380 6909
intro 6910
* 6 276
s 6912
= 169 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 17
= 127 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
subst 2615 5 385 1380 2623
* 923 858
s 6928
= 7 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 5
= 1282 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
* 1454 276
s 6943
= 7 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 5
= 127 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
= 718 6929
imp 6958 89
all 6959
imp 6960 89
+ 6934 127
= 1282 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
* 1454 1282
s 6970
= 1330 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 385
= 1434 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
= 7 6971
imp 6985 89
all 6986
imp 6987 89
+ 6976 5
= 1434 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6988 6994
imp 6995 89
imp 6996 4087
imp 6984 6997
* 1569 1434
s 6999
= 169 7000
imp 7001 89
all 7002
imp 7003 89
* 1 7000
+ 7005 17
= 1549 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
= 7 7000
imp 7014 89
all 7015
imp 7016 89
+ 7005 5
= 1549 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7017 7023
imp 7024 89
imp 7025 104
imp 7013 7026
all 7027
* 300 1549
s 7029
= 169 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 17
= 1662 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
= 7 7030
imp 7044 89
all 7045
imp 7046 89
+ 7035 5
= 1662 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7047 7053
imp 7054 89
imp 7055 104
imp 7043 7056
all 7057
all 7058
= 1749 623
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 621 7064
imp 7065 89
= 1749 772
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 771 7071
imp 7072 89
imp 7073 104
imp 7066 7074
all 7075
all 7076
all 7077
spec 785 858 1380
spec 7078 276 7079
spec 7059 385 7080
spec 7028 112 7081
spec 6998 1 7082
mp 6969 7083 1380
mp 6942 7084 1380
subst 6957 112 1 7085 1380
intro 7086
* 6 1282
s 7088
= 169 7089
imp 7090 89
all 7091
imp 7092 89
* 1 7089
+ 7094 17
= 1434 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7093 7100
imp 7101 89
= 1 256
refl 385
law 7104
subst 7103 385 5 6927 7105
subst 7102 5 385 7106 1380
mp 6942 7087 7107
subst 6926 385 5 6927 7108
mp 6267 1380 7109
intro 7110
mp 6840 6911 7111
intro 7112
dne 7113
intro 7114
intro 7115
gen 7116
gen 7117
mp 6620 6838 7118
intro 7119
intro 7120
mp 6642 1380 1380
intro 7122
intro 7123
mp 6644 1380 7124
intro 7125
dne 7126
mp 6642 7121 7127
intro 7128
mp 6638 1380 1380
intro 7130
intro 7131
mp 6644 1380 7132
intro 7133
dne 7134
mp 6638 7129 7135
intro 7136
mp 6645 7137 1380
mp 6837 1380 7138
intro 7139
gen 7140
mp 6647 6830 7141
intro 7142
dne 7143
mp 6623 1380 7144
intro 7145
gen 7146
mp 6599 6616 7147
intro 7148
dne 7149
mp 6597 1380 7150
intro 7151
gen 7152
mp 6510 6586 7153
intro 7154
dne 7155
intro 7156
= 25 168
imp 7158 89
all 7159
imp 7160 89
imp 186 108
imp 7161 7162
spec 124 193 6776
spec 7163 17 7164
spec 102 1 1380
mp 102 7165 7166
mp 584 7167 1380
mp 333 7157 7168
intro 7169
intro 7170
gen 7171
mp 6534 6585 7172
mp 6513 6521 7173
intro 7174
intro 7175
intro 7176
gen 7177
gen 7178
gen 7179
gen 7180
mp 819 6500 7181
intro 7182
+ 631 5
= 7184 385
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 771 7189
imp 7190 89
+ 631 17
= 7192 385
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 621 7197
imp 7198 89
= 301 6625
imp 7200 89
all 7201
imp 7202 89
* 6625 1
+ 7204 112
= 7205 256
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 7 6625
imp 7213 89
all 7214
imp 7215 89
+ 7204 5
= 7217 256
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 3890
imp 7212 7225
* 6656 1
+ 7227 17
= 7228 679
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 6660 7233
imp 7234 89
= 7 6656
imp 7236 89
all 7237
imp 7238 89
+ 7227 5
= 7240 679
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 104
imp 7235 7248
all 7249
= 742 276
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 741 7255
imp 7256 89
= 470 276
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 468 7262
imp 7263 89
imp 7264 104
imp 7257 7265
all 7266
all 7267
spec 761 127 1380
spec 7268 261 7269
spec 7250 5 7270
spec 7226 1 7271
+ 6630 5
= 256 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7216 7278
imp 7279 89
imp 7280 7224
* 674 1
+ 7282 5
= 7283 679
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 678 7288
imp 7289 89
imp 688 7290
all 7291
= 276 268
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 266 7297
imp 7298 89
= 484 276
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 266 7304
imp 7305 89
imp 7299 7306
all 7307
all 7308
spec 766 127 1380
spec 7309 112 7310
spec 7292 17 7311
spec 7281 5 7312
mp 630 7313 1380
mp 7199 7272 7314
spec 7281 1 7312
mp 779 7316 1380
mp 7191 7315 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
mp 786 7183 7325
intro 7326
mp 266 1380 1380
intro 7328
intro 7329
mp 274 1380 7330
intro 7331
dne 7332
mp 266 1380 7333
mp 272 1380 1380
intro 7335
intro 7336
mp 274 1380 7337
intro 7338
dne 7339
spec 7194 1 1380
* 589 5
+ 7342 17
= 7343 1
= 1 385
refl 127
law 7346
subst 7345 127 268 1380 7347
= 7343 42
= 631 622
spec 66 262 1380
spec 7350 1 7351
refl 484
law 7353
subst 7349 483 267 7352 7354
subst 7344 268 127 7348 7355
mp 485 7341 7356
intro 7357
mp 7196 1380 7358
intro 7359
gen 7360
mp 271 7340 7361
intro 7362
dne 7363
mp 488 7334 7364
intro 7365
intro 7366
gen 7367
gen 7368
gen 7369
gen 7370
mp 767 7327 7371
intro 7372
imp 728 89
all 7374
+ 303 17
= 724 7376
+ 1 127
= 7378 3531
= 127 112
imp 7379 7380
= 3510 13
= 385 5
imp 7382 7383
all 7384
spec 46 112 1380
spec 7385 17 7386
spec 7381 303 7387
+ 4201 127
= 7389 1
= 256 1
* 719 1
+ 7392 112
+ 4201 112
= 7393 7394
imp 333 3890
imp 121 7396
spec 214 5 1380
spec 7397 1 7398
= 301 719
imp 7400 89
all 7401
imp 7402 89
= 718 923
imp 7404 89
all 7405
imp 7406 89
+ 1049 112
= 7408 256
+ 7392 127
= 7410 256
imp 7411 204
imp 7409 7412
imp 7407 7413
= 1330 1454
imp 7415 89
all 7416
imp 7417 89
+ 1202 127
= 7419 679
* 923 1
+ 7421 385
= 7422 679
imp 7423 204
imp 7420 7424
imp 7418 7425
all 7426
= 1402 1569
imp 7428 89
all 7429
imp 7430 89
+ 1455 385
= 7432 276
* 1454 1
+ 7434 17
= 7435 276
imp 7436 204
imp 7433 7437
imp 7431 7438
all 7439
all 7440
= 718 2399
imp 7442 89
all 7443
imp 7444 89
+ 1570 112
= 7446 858
* 1569 1
+ 7448 17
= 7449 858
imp 7450 204
imp 7447 7451
imp 7445 7452
all 7453
all 7454
all 7455
= 724 1282
= 727 1282
imp 7458 204
imp 7457 7459
imp 723 7460
all 7461
all 7462
all 7463
all 7464
spec 736 385 1380
spec 7465 127 7466
spec 7456 17 7467
spec 7441 112 7468
spec 7427 1 7469
spec 7414 5 7470
mp 7403 7471 1380
mp 728 7472 1380
mp 725 7473 1380
mp 108 7399 7474
= 1330 923
imp 7476 89
all 7477
imp 7478 89
= 7389 256
= 7393 256
imp 7481 333
imp 7480 7482
imp 7479 7483
= 1402 1454
imp 7485 89
all 7486
imp 7487 89
+ 1202 385
= 7489 679
+ 7421 127
= 7491 679
imp 7492 204
imp 7490 7493
imp 7488 7494
all 7495
= 1601 1569
imp 7497 89
all 7498
imp 7499 89
+ 1455 256
= 7501 276
imp 7502 7437
imp 7500 7503
all 7504
all 7505
spec 7456 112 7467
spec 7506 17 7507
spec 7496 5 7508
spec 7484 1 7509
mp 723 7510 1380
mp 725 7511 1380
mp 728 7512 1380
mp 204 7475 7513
subst 2615 5 1 7514 2623
subst 1881 1 5 7515 2000
refl 7376
law 7517
subst 7395 5 1 7516 7518
= 1 7408
refl 727
law 7521
subst 7520 727 385 1380 7522
subst 7391 727 7376 7519 7523
subst 7390 385 7376 7524 1380
mp 7377 7388 7525
mp 4086 1380 7526
intro 7527
gen 7528
mp 7375 1380 7529
intro 7530
dne 7531
mp 37 1380 7532
intro 7533
gen 7534
mp 745 1380 7535
intro 7536
dne 7537
intro 7538
mp 753 1380 1380
intro 7540
intro 7541
mp 755 1380 7542
intro 7543
dne 7544
mp 753 7539 7545
intro 7546
mp 468 1380 1380
intro 7548
intro 7549
mp 755 1380 7550
intro 7551
dne 7552
mp 468 7547 7553
intro 7554
mp 756 7555 1380
intro 7556
mp 746 1380 1380
intro 7558
intro 7559
mp 748 1380 7560
intro 7561
dne 7562
mp 746 7557 7563
intro 7564
mp 741 1380 1380
intro 7566
intro 7567
mp 748 1380 7568
intro 7569
dne 7570
mp 741 7565 7571
intro 7572
mp 749 7573 1380
intro 7574
intro 7575
gen 7576
gen 7577
gen 7578
gen 7579
mp 762 7373 7580
intro 7581
s 7389
+ 7583 1
= 7584 7389
imp 7585 89
all 7586
imp 7587 89
spec 181 724 1380
+ 7408 1
= 7590 7389
imp 7591 89
all 7592
imp 7593 89
= 7584 7408
imp 7595 89
all 7596
imp 7597 89
+ 4565 385
s 7599
+ 7600 1
* 923 17
+ 7602 127
= 7601 7603
imp 7604 89
all 7605
imp 7606 89
+ 7603 1
= 7608 5
imp 7609 89
all 7610
imp 7611 89
= 7601 5
imp 7613 89
all 7614
imp 7615 89
imp 7612 7616
imp 7607 7617
* 1454 127
+ 7619 256
s 7620
+ 7621 1
= 7622 17
imp 7623 89
all 7624
imp 7625 89
= 7622 5
imp 7627 89
all 7628
imp 7629 89
imp 108 7630
imp 7626 7631
all 7632
s 724
spec 125 7634 1380
spec 7633 727 7635
spec 7618 724 7636
+ 4201 719
+ 7638 1
= 7639 7408
imp 7640 89
all 7641
imp 7642 89
= 7584 7638
imp 7644 89
all 7645
imp 7646 89
+ 4565 923
= 7601 7648
imp 7649 89
all 7650
imp 7651 89
+ 7648 1
= 7653 5
imp 7654 89
all 7655
imp 7656 89
imp 7657 7616
imp 7652 7658
+ 303 302
spec 7633 7660 7635
spec 7659 727 7661
+ 4201 302
+ 7663 1
= 7664 7638
imp 7665 89
all 7666
imp 7667 89
= 7584 7663
imp 7669 89
all 7670
imp 7671 89
+ 4565 719
= 7601 7673
imp 7674 89
all 7675
imp 7676 89
+ 7673 1
= 7678 5
imp 7679 89
all 7680
imp 7681 89
imp 7682 7616
imp 7677 7683
+ 303 300
spec 7633 7685 7635
spec 7684 7660 7686
= 7634 7685
= 7583 1
imp 7689 7616
spec 110 7634 1380
spec 7690 7685 7691
= 1 7663
addS 303 112
law 7694
refl 7685
law 7696
subst 7693 7685 7634 7695 7697
mp 7688 7692 7698
mp 7672 7687 7699
+ 4201 1
= 7701 4201
imp 7702 89
all 7703
imp 7704 89
+ 4565 1
= 7706 4565
imp 7707 89
all 7708
imp 7709 89
+ 4565 5
= 7678 7711
imp 7712 89
all 7713
imp 7714 89
imp 1399 7715
imp 7710 7716
+ 7619 1
= 7718 7619
imp 7719 89
all 7720
imp 7721 89
+ 7619 17
+ 7723 1
+ 7619 5
= 7724 7725
imp 7726 89
all 7727
imp 7728 89
imp 108 7729
imp 7722 7730
all 7731
+ 5640 1
= 7733 112
imp 7734 89
all 7735
imp 7736 89
+ 5640 17
+ 7738 1
= 7739 135
imp 7740 89
all 7741
imp 7742 89
imp 108 7743
imp 7737 7744
all 7745
all 7746
spec 144 303 1380
spec 7747 303 7748
spec 7732 300 7749
spec 7717 302 7750
spec 92 303 1380
mp 7705 7751 7752
mp 723 7753 1380
mp 7668 7700 7754
mp 7647 7662 7755
+ 1049 1
= 7757 7408
imp 7758 89
all 7759
imp 7760 89
= 7639 1049
imp 7762 89
all 7763
imp 7764 89
= 7653 7602
imp 7766 89
all 7767
imp 7768 89
+ 7602 1
= 7770 5
imp 7771 89
all 7772
imp 7773 89
imp 7774 7657
imp 7769 7775
+ 7619 1454
+ 7777 1
= 7778 17
imp 7779 89
all 7780
imp 7781 89
= 7778 5
imp 7783 89
all 7784
imp 7785 89
imp 108 7786
imp 7782 7787
all 7788
spec 125 7660 1380
spec 7789 726 7790
spec 7776 727 7791
* 719 168
+ 7793 1
= 7794 1049
imp 7795 89
all 7796
imp 7797 89
= 7639 7793
imp 7799 89
all 7800
imp 7801 89
* 923 300
= 7653 7803
imp 7804 89
all 7805
imp 7806 89
+ 7803 1
= 7808 5
imp 7809 89
all 7810
imp 7811 89
imp 7812 7657
imp 7807 7813
* 302 6
spec 7789 7815 7790
spec 7814 726 7816
= 7660 7815
= 7638 1
imp 7819 7657
spec 110 7660 1380
spec 7820 7815 7821
= 1 7793
mulS 302 5
law 7824
refl 7815
law 7826
subst 7823 7815 7660 7825 7827
mp 7818 7822 7828
mp 7802 7817 7829
= 7808 1202
imp 7831 89
all 7832
imp 7833 89
imp 4398 7834
imp 4564 7835
= 1601 1454
imp 7837 89
all 7838
imp 7839 89
* 1454 17
+ 7841 1
= 7842 1455
imp 7843 89
all 7844
imp 7845 89
imp 108 7846
imp 7840 7847
all 7848
= 1697 112
imp 7850 89
all 7851
imp 7852 89
* 1569 17
+ 7854 1
= 7855 148
imp 7856 89
all 7857
imp 7858 89
imp 108 7859
imp 7853 7860
all 7861
all 7862
spec 157 302 1380
spec 7863 302 7864
spec 7849 6 7865
spec 7836 1 7866
mp 4560 7867 4598
mp 186 7868 1380
mp 7798 7830 7869
mp 7765 7792 7870
= 727 727
spec 7759 17 1380
mp 7872 7873 7522
intro 7874
mp 7761 7871 7875
mp 7643 7756 7876
mp 7598 7637 7877
= 727 724
= 7408 1
imp 7880 7612
spec 110 727 1380
spec 7881 724 7882
= 1 7389
refl 724
law 7885
subst 7884 724 385 1380 7886
subst 7880 385 724 7887 1380
mp 7879 7883 7888
mp 7594 7878 7889
mp 7588 7589 7890
intro 7891
imp 204 89
spec 221 1 1380
spec 220 5 7894
mp 7893 7895 1380
mp 186 7892 7896
intro 7897
dne 7898
intro 7899
intro 7900
intro 7901
gen 7902
gen 7903
gen 7904
gen 7905
gen 7906
gen 7907
mp 737 7582 7908
intro 7909
+ 5 267
= 7911 127
spec 1624 267 1380
* 5 589
+ 17 7914
= 7915 1
= 25 42
spec 15 5 1380
spec 7917 267 7918
subst 7916 268 127 7348 7919
mp 7912 7913 7920
intro 7921
mp 1626 1380 7922
intro 7923
gen 7924
mp 271 7340 7925
intro 7926
dne 7927
intro 7928
gen 7929
gen 7930
gen 7931
gen 7932
mp 717 7910 7933
intro 7934
= 7 127
imp 7936 89
all 7937
imp 7938 89
* 6 385
s 7940
* 7941 1
* 6625 17
s 7943
= 7942 7944
imp 7945 89
all 7946
imp 7947 89
imp 7939 7948
all 7949
imp 7950 89
all 7951
imp 204 533
imp 365 7953
all 7954
* 6 256
s 7956
* 7957 1
* 5234 17
s 7959
= 7958 7960
imp 7961 89
all 7962
imp 7963 89
imp 584 7964
all 7965
imp 7966 89
all 7967
imp 7968 89
imp 7955 7969
imp 525 7970
spec 603 17 1380
spec 7971 5 7972
mp 654 7973 1380
mp 661 7974 1380
+ 6630 112
= 5 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7203 7981
imp 7982 89
imp 834 6267
imp 260 7984
all 7985
all 7986
imp 7987 89
imp 7983 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
s 7342
* 588 385
+ 7995 17
* 7994 7996
+ 385 7997
= 7998 623
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 621 8003
imp 8004 89
* 6656 112
s 8006
* 6655 679
+ 8008 127
* 8007 8009
+ 679 8010
= 8011 681
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 678 8016
imp 8017 89
imp 688 8018
imp 672 8019
all 8020
all 8021
imp 8022 89
imp 8005 8023
imp 8024 89
s 483
* 261 127
+ 8027 5
* 8026 8028
+ 127 8029
spec 7991 8030 1380
= 25 588
imp 8032 89
all 8033
imp 8034 89
imp 121 5467
spec 175 5 1380
spec 8036 261 8037
= 128 588
imp 8039 89
all 8040
imp 8041 89
= 25 127
imp 8043 89
all 8044
imp 8045 89
= 113 385
imp 8047 89
all 8048
imp 8049 89
imp 6069 121
imp 8050 8051
spec 2061 112 2062
spec 8052 261 8053
mp 8046 8054 1380
+ 5132 1
= 8056 588
imp 8057 89
all 8058
imp 8059 89
= 128 5132
imp 8061 89
all 8062
imp 8063 89
* 51 385
= 1273 8065
imp 8066 89
all 8067
imp 8068 89
+ 8065 1
= 8070 5
imp 8071 89
all 8072
imp 8073 89
imp 8074 6069
imp 8069 8075
= 1418 17
imp 8077 89
all 8078
imp 8079 89
imp 108 1864
imp 8080 8081
all 8082
spec 125 112 1380
spec 8083 4693 8084
spec 8076 261 8085
= 112 4693
imp 4087 6069
spec 110 112 1380
spec 8088 4693 8089
= 1 5132
spec 56 112 1380
refl 4693
law 8093
subst 8091 4693 112 8092 8094
mp 8087 8090 8095
mp 8064 8086 8096
= 128 127
imp 8098 89
all 8099
imp 8100 89
= 229 300
imp 8102 89
all 8103
imp 8104 89
= 229 302
imp 8106 89
all 8107
imp 8108 89
= 8070 303
imp 8110 89
all 8111
imp 8112 89
imp 6069 8113
imp 8109 8114
= 229 719
imp 8116 89
all 8117
imp 8118 89
+ 4287 1
= 8120 1049
imp 8121 89
all 8122
imp 8123 89
imp 108 8124
imp 8119 8125
all 8126
= 8120 148
imp 8128 89
all 8129
imp 8130 89
imp 108 8131
imp 654 8132
all 8133
all 8134
spec 157 51 1380
spec 8135 168 8136
spec 8127 112 8137
spec 8115 112 8138
spec 421 17 1380
mp 8105 8139 8140
spec 92 112 1380
mp 8101 8141 8142
mp 8060 8097 8143
mp 8042 8055 8144
mp 8035 8038 8145
mp 621 1380 8146
* 1 8028
+ 8148 127
* 8149 262
+ 8150 5
= 8030 8151
spec 8000 8149 1380
s 631
* 8154 7996
+ 385 8155
* 1 7996
+ 8157 385
* 8158 589
+ 8159 17
= 8156 8160
s 7204
* 6624 256
+ 8163 5
* 8162 8164
+ 256 8165
* 1 8164
+ 8167 256
* 8168 6625
+ 8169 5
= 8166 8170
all 8171
s 7227
* 6655 17
+ 8174 5
* 8173 8175
+ 17 8176
* 1 8175
+ 8178 17
* 8179 6656
+ 8180 5
= 8177 8181
all 8182
all 8183
spec 616 261 1380
spec 8184 127 8185
spec 8172 5 8186
spec 8161 1 8187
mp 8152 8153 8188
intro 8189
mp 8002 8147 8190
intro 8191
mp 8005 1380 8192
= 7282 8010
imp 8194 89
all 8195
imp 8196 89
* 5802 1
= 8198 5
imp 8199 89
all 8200
imp 8201 89
+ 276 5
= 8203 5839
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 5838 8208
imp 8209 89
imp 8202 8210
imp 5846 8211
+ 8163 112
* 7944 8213
= 169 5848
imp 8215 89
all 8216
imp 8217 89
+ 5853 17
= 858 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
* 5848 1
= 8227 5
imp 8228 89
all 8229
imp 8230 89
+ 858 5
= 8232 8219
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8218 8237
imp 8238 89
imp 8231 8239
imp 8226 8240
all 8241
= 169 6392
imp 8243 89
all 8244
imp 8245 89
+ 6397 17
= 1282 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
* 6392 1
= 8255 5
imp 8256 89
all 8257
imp 8258 89
+ 1282 5
= 8260 8247
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8246 8265
imp 8266 89
imp 8259 8267
imp 8254 8268
all 8269
all 8270
= 1434 623
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 621 8276
imp 8277 89
+ 1434 5
= 8279 623
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 621 8284
imp 8285 89
imp 635 8286
imp 8278 8287
all 8288
all 8289
all 8290
spec 649 256 1380
spec 8291 385 8292
spec 8271 5 8293
spec 8242 1 8294
spec 8212 8214 8295
mp 688 8296 1380
= 7282 8007
imp 8298 89
all 8299
imp 8300 89
* 923 679
s 8302
* 8303 127
s 8304
= 8198 8305
imp 8306 89
all 8307
imp 8308 89
* 8305 5
= 8198 8310
imp 8311 89
all 8312
imp 8313 89
imp 8309 8314
= 8227 17
imp 8316 89
all 8317
imp 8318 89
= 8227 69
imp 8320 89
all 8321
imp 8322 89
imp 8319 8323
all 8324
spec 442 7941 1380
spec 8325 7944 8326
spec 8315 8213 8327
* 6 679
s 8329
* 8330 1
= 8331 8305
imp 8332 89
all 8333
imp 8334 89
imp 1869 8335
spec 8336 5 1380
mp 672 8337 1380
mp 8301 8328 8338
mp 8197 8297 8339
intro 8340
intro 8341
gen 8342
gen 8343
mp 8022 8193 8344
intro 8345
mp 8025 8031 8346
intro 8347
mp 7993 1380 8348
intro 8349
gen 8350
mp 7952 7975 8351
intro 8352
dne 8353
intro 8354
intro 8355
intro 8356
gen 8357
gen 8358
gen 8359
gen 8360
mp 712 7935 8361
intro 8362
mp 621 1380 1380
intro 8364
intro 8365
mp 629 1380 8366
intro 8367
dne 8368
mp 621 1380 8369
mp 627 1380 1380
intro 8371
intro 8372
mp 629 1380 8373
intro 8374
dne 8375
+ 256 17
= 8377 7976
imp 8378 89
all 8379
imp 8380 89
= 7204 17
imp 8382 89
all 8383
+ 679 112
+ 6661 127
= 8385 8386
imp 8387 89
all 8388
imp 8389 89
* 8 6625
+ 8391 112
= 8377 8392
spec 8388 8 1380
* 18 6656
+ 8395 127
= 3531 8396
* 5 6625
+ 8398 112
= 1 679
refl 256
law 8401
subst 8400 256 8399 1380 8402
* 17 6656
+ 8404 127
+ 8405 1
= 8406 8396
* 6656 5
= 1 8408
refl 7204
law 8410
subst 8409 7204 17 1380 8411
subst 4090 17 7204 8412 4098
+ 8405 8408
= 8414 1
* 127 385
* 1 8416
* 5 8416
+ 386 112
+ 8418 8419
+ 5 8420
+ 2601 8421
+ 8417 8422
+ 1 8423
= 1 8396
= 8396 1
+ 8418 386
+ 5 8427
+ 2601 8428
+ 8417 8429
+ 1 8430
+ 8431 112
* 385 256
* 5 8433
* 17 8433
+ 8435 4088
+ 17 8436
+ 971 8437
+ 8434 8438
+ 5 8439
+ 8440 127
= 8441 1
+ 8430 112
+ 1 8443
+ 8439 127
+ 5 8445
= 8446 8
= 8445 1
+ 8429 112
+ 8417 8449
+ 8438 127
+ 8434 8451
+ 8434 1
= 8452 8453
= 8451 1
+ 8428 112
+ 2601 8456
+ 8437 127
+ 971 8458
+ 971 1
= 8459 8460
= 8458 1
+ 8427 112
+ 5 8463
+ 8436 127
+ 17 8465
= 8466 25
+ 8436 1
+ 4088 1
+ 8435 8469
= 8468 8470
* 256 679
* 112 8472
+ 8473 5
+ 8474 1
+ 8473 8
= 8475 8476
all 8477
spec 23 8418 1380
spec 8478 386 8479
spec 8471 112 8480
refl 8464
law 8482
subst 8467 8463 8420 8481 8483
+ 8437 1
+ 17 8468
= 8485 8486
+ 112 8
= 159 8488
all 8489
spec 23 5 1380
spec 8490 8427 8491
spec 8487 112 8492
subst 8462 8464 8421 8484 8493
refl 8457
law 8495
subst 8461 8456 8421 8494 8496
+ 8438 1
+ 971 8485
= 8498 8499
* 17 679
+ 8501 5
+ 8502 1
+ 8501 8
= 8503 8504
all 8505
spec 23 2601 1380
spec 8506 8428 8507
spec 8500 112 8508
subst 8455 8457 8422 8497 8509
refl 8450
law 8511
subst 8454 8449 8422 8510 8512
+ 8439 1
+ 8434 8498
= 8514 8515
* 17 8472
+ 8517 5
+ 8518 1
+ 8517 8
= 8519 8520
all 8521
spec 23 8417 1380
spec 8522 8429 8523
spec 8516 112 8524
subst 8448 8450 8423 8513 8525
refl 8444
law 8527
subst 8447 8443 8423 8526 8528
+ 8440 1
+ 5 8514
= 8530 8531
spec 23 1 1380
spec 22 8430 8533
spec 8532 112 8534
subst 8442 8444 8424 8529 8535
= 8396 7378
= 8395 1
+ 8416 385
+ 51 8539
* 13 8540
+ 5 17
+ 8433 256
+ 51 8543
* 8542 8544
= 8545 1
+ 8417 2601
+ 1 8547
+ 8548 8428
+ 8434 971
+ 5 8550
+ 8551 8437
= 8552 1
+ 8547 8428
+ 1 8554
+ 8550 8437
+ 5 8556
= 8557 8
+ 8550 1
+ 8434 8460
= 8559 8560
spec 8522 2601 8523
spec 8561 8428 8562
refl 8555
law 8564
subst 8558 8554 8430 8563 8565
+ 8551 1
+ 5 8559
= 8567 8568
spec 22 8547 8533
spec 8569 8428 8570
subst 8553 8555 8431 8566 8571
* 1 8540
* 5 8540
+ 8573 8574
* 5 8544
* 17 8544
+ 8576 8577
= 8578 1
+ 8548 8574
+ 8551 8577
= 8581 8567
= 8577 1
* 5 51
* 5 8539
+ 8584 8585
* 17 51
* 17 8543
+ 8587 8588
= 8589 1
+ 5 8585
+ 17 8588
= 8592 25
+ 8433 1
* 17 8594
+ 8435 70
= 8595 8596
* 112 8
+ 148 431
= 8598 8599
all 8600
spec 74 5 1380
spec 8601 8416 8602
spec 8597 385 8603
refl 8591
law 8605
subst 8593 8585 8427 8604 8606
+ 1 8588
= 8589 8608
refl 8586
law 8610
subst 8609 8584 5 3233 8611
subst 8590 8591 8428 8607 8612
* 17 229
+ 8587 70
= 8614 8615
spec 8601 51 8602
spec 8616 8539 8617
subst 8583 8586 8428 8613 8618
refl 8580
law 8620
subst 8582 8574 8428 8619 8621
+ 1 8577
= 8578 8623
= 8576 1
* 1 8539
+ 52 8626
* 5 8543
+ 8584 8628
= 8629 1
+ 1 8626
+ 5 8628
= 8632 8
* 5 8594
+ 8434 59
= 8634 8635
spec 74 1 1380
spec 73 8416 8637
spec 8636 385 8638
refl 8631
law 8640
subst 8633 8626 8547 8639 8641
+ 1 8628
= 8629 8643
spec 53 1 1380
refl 8627
law 8646
subst 8644 52 1 8645 8647
subst 8630 8631 8548 8642 8648
* 5 229
+ 8584 59
= 8650 8651
spec 73 51 8637
spec 8652 8539 8653
subst 8625 8627 8548 8649 8654
refl 8575
law 8656
subst 8624 8573 8548 8655 8657
subst 8579 8580 8549 8622 8658
* 8542 1
+ 59 70
= 8660 8661
spec 80 1 1380
spec 79 5 8663
spec 8662 8540 8664
subst 8546 8575 8549 8659 8665
subst 8546 8549 8431 8572 8666
* 13 6625
* 8542 6656
= 8669 8660
= 6656 1
+ 8539 51
+ 8543 51
= 8673 1
+ 51 385
+ 8416 8675
+ 8433 229
+ 51 8594
= 8677 8678
+ 8472 8
+ 8472 1
+ 5 8681
= 8680 8682
all 8683
spec 34 8416 1380
spec 8684 51 8685
spec 8679 385 8686
+ 8416 3574
+ 256 51
+ 8433 8689
= 8690 8594
+ 1 256
= 1418 8692
spec 15 385 1380
spec 8693 51 8694
refl 8688
law 8696
subst 8691 3574 8675 8695 8697
+ 8543 1
+ 8433 1418
= 8699 8700
+ 8472 5
+ 8702 1
= 8703 8680
all 8704
spec 23 8416 1380
spec 8705 385 8706
spec 8701 51 8707
subst 8674 8688 8676 8698 8708
subst 8674 8676 8540 8687 8709
s 8539
= 1 8673
+ 8539 0
s 8713
+ 8543 0
s 8715
= 8716 193
add0 8539
law 8718
refl 8714
law 8720
subst 8717 8713 8539 8719 8721
addS 8539 0
law 8723
subst 8674 8714 8711 8722 8724
refl 8672
law 8726
subst 8712 8672 8711 8725 8727
= 6656 193
= 6655 1
* 3560 385
* 8675 256
= 8732 1
+ 385 8416
spec 8693 8416 8694
+ 8065 8416
* 51 256
+ 8737 8433
+ 1 8433
= 8738 8739
spec 56 385 1380
refl 8736
law 8742
subst 8740 8065 385 8741 8743
* 8675 1
+ 55 2666
= 8745 8746
+ 51 5
* 8748 1
+ 55 59
= 8749 8750
all 8751
spec 80 51 1380
spec 8752 127 8753
spec 8747 385 8754
subst 8733 8736 8734 8744 8755
subst 8733 8734 8539 8735 8756
= 6655 3303
= 719 1
= 1 3574
= 3574 1
+ 127 0
s 8762
= 3158 193
add0 127
law 8765
refl 8763
law 8767
subst 8764 8762 127 8766 8768
addS 127 0
law 8770
subst 8761 8763 302 8769 8771
refl 3572
law 8773
subst 8760 3572 302 8772 8774
subst 8759 3572 3560 3577 8775
refl 6624
law 8777
subst 8758 302 3560 8776 8778
subst 8730 8731 8539 8757 8779
refl 6625
law 8781
subst 8729 6624 8539 8780 8782
subst 8671 8711 8672 8728 8783
subst 8671 8672 8540 8710 8784
refl 8668
law 8786
subst 8670 6625 8540 8785 8787
= 8395 6661
spec 7917 1 7918
refl 8391
law 8791
subst 8789 8 13 8790 8792
subst 8538 8668 8541 8788 8793
subst 8538 8541 8431 8667 8794
refl 8392
law 8796
subst 8537 8391 8431 8795 8797
subst 8426 8432 8424 8536 8798
subst 8425 8392 8424 8799 8797
+ 8421 8548
+ 4088 127
+ 8435 8802
+ 17 8803
+ 8804 8551
= 8805 1
+ 2601 8420
+ 8417 8807
+ 1 8808
+ 5 8809
+ 971 8803
+ 8434 8811
+ 5 8812
+ 17 8813
= 8814 1
+ 5 8808
+ 1 8816
+ 17 8812
+ 5 8818
= 8819 8
= 8818 1
+ 5 8807
+ 8417 8822
+ 17 8811
+ 8434 8824
= 8825 8453
+ 17 8460
+ 971 25
= 8827 8828
+ 5 113
= 8488 8830
all 8831
spec 34 5 1380
spec 8832 2601 8833
spec 8829 8420 8834
refl 8823
law 8836
subst 8826 8822 8422 8835 8837
+ 17 8453
+ 8434 25
= 8839 8840
spec 8832 8417 8833
spec 8841 8807 8842
subst 8821 8823 8423 8838 8843
refl 8817
law 8845
subst 8820 8816 8423 8844 8846
spec 8832 1 8833
spec 32 8808 8848
subst 8815 8817 8424 8847 8849
+ 8420 8548
+ 5 8851
+ 8803 8551
+ 17 8853
= 8854 25
= 8853 1
+ 2601 8419
+ 8417 8857
+ 1 8858
+ 8418 8859
+ 971 8802
+ 8434 8861
+ 5 8862
+ 8435 8863
= 8864 1
+ 8418 8858
+ 1 8866
+ 8435 8862
+ 5 8868
= 8869 8
= 8868 1
+ 8418 8857
+ 8417 8872
+ 8435 8861
+ 8434 8874
= 8875 8453
+ 8435 8460
+ 8435 1
+ 971 8878
= 8877 8879
+ 8473 1
+ 5 8881
= 8476 8882
all 8883
spec 34 8418 1380
spec 8884 2601 8885
spec 8880 8419 8886
refl 8873
law 8888
subst 8876 8872 8807 8887 8889
+ 8435 8453
+ 8434 8878
= 8891 8892
spec 8884 8417 8885
spec 8893 8857 8894
subst 8871 8873 8808 8890 8895
refl 8867
law 8897
subst 8870 8866 8808 8896 8898
+ 8435 8
+ 5 8878
= 8900 8901
spec 8884 1 8885
spec 8902 8858 8903
subst 8865 8867 8809 8899 8904
+ 8419 8548
+ 8418 8906
+ 8802 8551
+ 8435 8908
= 8909 8878
= 8908 1
+ 2601 112
+ 8417 8912
+ 1 8913
+ 386 8914
+ 971 127
+ 8434 8916
+ 5 8917
+ 4088 8918
= 8919 1
+ 386 8913
+ 1 8921
+ 4088 8917
+ 5 8923
= 8924 8
= 8923 1
+ 386 8912
+ 8417 8927
+ 4088 8916
+ 8434 8929
= 8930 8453
+ 4088 8460
+ 971 8469
= 8932 8933
+ 4844 8
+ 4844 1
+ 5 8936
= 8935 8937
all 8938
spec 34 386 1380
spec 8939 2601 8940
spec 8934 112 8941
refl 8928
law 8943
subst 8931 8927 8857 8942 8944
+ 4088 8453
+ 8434 8469
= 8946 8947
spec 8939 8417 8940
spec 8948 8912 8949
subst 8926 8928 8858 8945 8950
refl 8922
law 8952
subst 8925 8921 8858 8951 8953
+ 4088 8
+ 5 8469
= 8955 8956
spec 8939 1 8940
spec 8957 8913 8958
subst 8920 8922 8859 8954 8959
+ 112 8548
+ 386 8961
+ 127 8551
+ 4088 8963
= 8964 8469
= 8963 1
+ 112 8547
+ 1 8967
+ 127 8550
+ 5 8969
= 8970 8
= 8969 1
+ 112 2601
+ 8417 8973
+ 127 971
+ 8434 8975
= 8976 8453
= 128 7378
spec 15 112 1380
spec 8978 2601 8979
refl 8974
law 8981
subst 8977 8973 8912 8980 8982
+ 127 8453
+ 8434 128
= 8984 8985
+ 385 8
+ 5 1273
= 8987 8988
all 8989
spec 34 112 1380
spec 8990 8417 8991
spec 8986 2601 8992
subst 8972 8974 8913 8983 8993
refl 8968
law 8995
subst 8971 8967 8913 8994 8996
spec 8990 1 8991
spec 3567 8547 8998
subst 8966 8968 8914 8997 8999
refl 8962
law 9001
subst 8965 8961 8914 9000 9002
+ 8802 1
+ 4088 128
= 9004 9005
+ 4844 5
+ 9007 1
= 9008 8935
all 9009
spec 23 386 1380
spec 9010 112 9011
spec 9006 8548 9012
subst 8911 8962 8915 9003 9013
subst 8911 8915 8859 8960 9014
refl 8907
law 9016
subst 8910 8906 8859 9015 9017
+ 8803 1
+ 8435 9004
= 9019 9020
spec 8478 8419 8479
spec 9021 8548 9022
subst 8856 8907 8860 9018 9023
subst 8856 8860 8809 8905 9024
refl 8852
law 9026
subst 8855 8851 8809 9025 9027
+ 8804 1
+ 17 9019
= 9029 9030
spec 8490 8420 8491
spec 9031 8548 9032
subst 8806 8852 8810 9028 9033
subst 8806 8810 8424 8850 9034
+ 8421 7204
+ 8804 8408
= 9037 9029
= 8408 1
* 8540 1
* 8544 5
= 9041 1
* 8539 1
+ 55 9043
* 8543 5
+ 241 9045
= 9046 1
+ 1 9043
+ 5 9045
= 9049 8
= 9045 1
* 8416 1
+ 9052 2666
* 8433 5
* 256 5
+ 9054 9055
= 9056 1
+ 8417 2666
+ 8434 9055
= 9059 8453
* 256 1
= 9061 3303
spec 66 385 1380
spec 9062 1 9063
refl 9058
law 9065
subst 9060 2666 2601 9064 9066
+ 1 9055
= 9056 9068
= 9054 1
* 127 2601
* 385 971
= 9072 1
* 2578 385
* 386 1
* 5 2666
= 9075 9076
spec 85 127 3433
spec 9077 385 9078
* 2661 385
* 3447 256
= 9081 3303
= 2666 2601
spec 66 127 1380
spec 9083 1 9084
refl 9080
law 9086
subst 9082 2661 2578 9085 9087
= 1 9081
* 9055 1
* 256 59
= 9090 9091
all 9092
spec 86 127 1380
spec 9093 1 9094
spec 3450 385 9095
subst 9089 9080 9071 9096 9087
subst 9073 9080 9074 9088 9097
subst 9073 9074 8417 9079 9098
* 127 2666
* 385 9055
= 9101 2666
refl 9100
law 9103
subst 9102 2666 2601 9064 9104
* 8433 1
* 385 9061
= 9106 9107
spec 9093 385 9094
spec 9108 1 9109
subst 9070 9100 9071 9105 9110
subst 9070 9071 8417 9099 9111
refl 9053
law 9113
subst 9069 9052 8417 9112 9114
subst 9057 9058 8547 9067 9115
* 8543 1
+ 9106 9061
= 9117 9118
* 8702 1
* 8472 1
+ 9121 59
= 9120 9122
all 9123
spec 80 8416 1380
spec 9124 385 9125
spec 9119 1 9126
subst 9051 9053 8547 9116 9127
refl 9048
law 9129
subst 9050 9043 8547 9128 9130
+ 1 9045
= 9046 9132
spec 56 1 1380
refl 9044
law 9135
subst 9133 55 1 9134 9136
subst 9047 9048 8548 9131 9137
* 8544 1
+ 55 9117
= 9139 9140
spec 8752 8539 8753
spec 9141 1 9142
subst 9042 9044 8548 9138 9143
= 8408 64
subst 9145 6625 8540 8785 8411
subst 9039 9040 8548 9144 9146
refl 9036
law 9148
subst 9038 7204 8548 9147 9149
+ 1 8408
= 8414 9151
= 8405 1
= 8405 7378
= 8404 1
= 8404 70
refl 8398
law 9157
subst 9156 6625 8540 8785 9158
subst 9155 8574 8428 8619 9159
refl 8399
law 9161
subst 9154 8398 8428 9160 9162
subst 9153 8456 8421 8494 9163
+ 8399 7204
refl 9165
law 9166
subst 9152 8399 8421 9164 9167
subst 8415 9036 8801 9150 9168
subst 8415 8801 8424 9035 9169
subst 8415 8424 8392 8800 9170
subst 8407 7204 17 8413 9171
subst 8397 8399 256 8403 9172
mp 8393 8394 9173
intro 9174
mp 8390 1380 9175
intro 9176
gen 9177
mp 8384 1380 9178
intro 9179
dne 9180
mp 8381 1380 9181
intro 9182
gen 9183
mp 626 8376 9184
intro 9185
dne 9186
mp 640 8370 9187
intro 9188
intro 9189
intro 9190
gen 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 650 8363 9196
intro 9197
+ 3154 17
* 304 9199
+ 112 9200
= 9201 1
* 5 112
* 1 9203
* 17 112
* 1 9205
* 112 112
* 17 9207
* 1 9208
+ 17 9205
+ 5 9210
+ 9209 9211
+ 9206 9212
+ 9204 9213
+ 64 9214
* 5 9199
+ 9216 112
* 9217 302
+ 9218 17
= 1 9219
= 9219 1
+ 9209 9210
+ 9206 9222
+ 9204 9223
+ 64 9224
+ 9225 5
* 5 17
* 5 4983
* 112 127
* 5 9229
* 127 127
* 112 9231
* 5 9232
+ 112 9229
+ 9233 9234
+ 9230 9235
+ 9228 9236
+ 9227 9237
+ 9238 17
= 9239 1
+ 9224 5
+ 64 9241
+ 9237 17
+ 9227 9243
+ 9227 1
= 9244 9245
= 9243 1
+ 9223 5
+ 9204 9248
+ 9236 17
+ 9228 9250
+ 9228 1
= 9251 9252
= 9250 1
+ 9222 5
+ 9206 9255
+ 9235 17
+ 9230 9257
+ 9230 1
= 9258 9259
= 9257 1
+ 9210 5
+ 9209 9262
+ 9234 17
+ 9233 9264
+ 9233 1
= 9265 9266
= 9264 1
+ 5 9205
+ 17 9269
+ 112 25
+ 17 113
= 9271 9272
spec 3568 5 3569
spec 9273 9205 9274
+ 9205 5
+ 17 9276
+ 9229 17
+ 112 9278
= 9279 113
+ 9229 1
+ 1 9229
= 9281 9282
spec 15 9205 1380
spec 9283 5 9284
refl 9277
law 9286
subst 9280 9276 9269 9285 9287
+ 9234 1
+ 112 9281
= 9289 9290
spec 3587 9205 3588
spec 9291 5 9292
subst 9268 9277 9270 9288 9293
subst 9268 9270 9211 9275 9294
refl 9263
law 9296
subst 9267 9262 9211 9295 9297
+ 9235 1
+ 9233 9289
= 9299 9300
* 385 385
* 127 9302
* 17 9303
+ 9304 5
+ 9305 1
+ 9304 8
= 9306 9307
all 9308
spec 23 9209 1380
spec 9309 9210 9310
spec 9301 5 9311
subst 9261 9263 9212 9298 9312
refl 9256
law 9314
subst 9260 9255 9212 9313 9315
+ 9236 1
+ 9230 9299
= 9317 9318
* 17 8416
+ 9320 5
+ 9321 1
+ 9320 8
= 9322 9323
all 9324
spec 23 9206 1380
spec 9325 9222 9326
spec 9319 5 9327
subst 9254 9256 9213 9316 9328
refl 9249
law 9330
subst 9253 9248 9213 9329 9331
+ 9237 1
+ 9228 9317
= 9333 9334
* 17 931
+ 9336 5
+ 9337 1
+ 9336 8
= 9338 9339
all 9340
spec 23 9204 1380
spec 9341 9223 9342
spec 9335 5 9343
subst 9247 9249 9214 9332 9344
refl 9242
law 9346
subst 9246 9241 9214 9345 9347
+ 9238 1
+ 9227 9333
= 9349 9350
+ 9276 1
+ 9205 8
= 9352 9353
all 9354
spec 23 64 1380
spec 9355 9224 9356
spec 9351 5 9357
subst 9240 9242 9215 9348 9358
= 9219 42
= 9218 1
+ 9206 17
+ 64 9362
* 9363 3504
+ 9230 112
+ 9227 9365
* 9366 3560
= 9367 1
+ 64 9204
+ 9369 9223
+ 9227 9228
+ 9371 1
+ 9227 9252
= 9372 9373
spec 9355 9204 9356
spec 9374 9223 9375
* 64 3504
* 9362 3504
+ 9377 9378
* 9227 3560
* 9365 3560
+ 9380 9381
= 9382 1
+ 9369 9378
+ 9371 9381
= 9385 9372
= 9381 1
+ 9206 9209
+ 9388 9210
+ 9230 9233
+ 9390 1
+ 9230 9266
= 9391 9392
spec 9325 9209 9326
spec 9393 9210 9394
* 9206 3504
* 17 3504
+ 9396 9397
* 9230 3560
* 112 3560
+ 9399 9400
= 9401 1
+ 9388 9397
+ 9390 9400
= 9404 9391
= 9400 1
+ 8587 9205
* 112 51
+ 9408 9229
= 9409 9282
spec 53 17 1380
refl 9407
law 9412
subst 9410 8587 17 9411 9413
* 112 229
+ 9408 431
= 9415 9416
* 127 8
+ 2736 2661
= 9418 9419
all 9420
spec 74 17 1380
spec 9421 51 9422
spec 9417 112 9423
subst 9406 9407 9210 9414 9424
refl 9403
law 9426
subst 9405 9397 9210 9425 9427
+ 1 9400
= 9401 9429
= 9399 1
* 9206 51
* 9206 112
+ 9432 9433
* 9230 51
* 9230 127
+ 9435 9436
= 9437 1
+ 9206 9433
+ 9230 9436
= 9440 9259
= 9436 1
* 9205 112
* 1 9443
* 9229 127
* 5 9445
= 9446 59
* 9229 1
* 112 2661
= 9448 9449
all 3446
spec 86 17 1380
spec 9451 112 9452
spec 9450 112 9453
refl 9444
law 9455
subst 9447 9443 9208 9454 9456
* 9230 1
* 5 9448
= 9458 9459
spec 85 9205 3433
spec 9460 112 9461
subst 9442 9444 9209 9457 9462
refl 9439
law 9464
subst 9441 9433 9209 9463 9465
+ 1 9436
= 9437 9467
spec 53 9206 1380
refl 9434
law 9470
subst 9468 9432 9206 9469 9471
subst 9438 9439 9388 9466 9472
* 9230 229
+ 9435 9458
= 9474 9475
* 9320 8
* 9320 5
* 9320 1
+ 9478 9479
= 9477 9480
all 9481
spec 74 9206 1380
spec 9482 51 9483
spec 9476 112 9484
subst 9431 9434 9388 9473 9485
refl 9398
law 9487
subst 9430 9396 9388 9486 9488
subst 9402 9403 9389 9428 9489
* 9365 1
+ 9458 431
= 9491 9492
* 9321 1
+ 9479 59
= 9494 9495
all 9496
spec 80 9206 1380
spec 9497 17 9498
spec 9493 3504 9499
subst 9387 9398 9389 9490 9500
subst 9387 9389 9223 9395 9501
refl 9384
law 9503
subst 9386 9378 9223 9502 9504
+ 1 9381
= 9382 9506
= 9380 1
* 64 51
* 64 112
+ 9509 9510
* 9227 51
* 9227 127
+ 9512 9513
= 9514 1
+ 64 9510
+ 9227 9513
= 9517 9245
* 9227 1
* 5 70
= 9519 9520
spec 85 5 3433
spec 9521 112 9522
refl 9516
law 9524
subst 9518 9510 9204 9523 9525
+ 1 9513
= 9514 9527
spec 53 64 1380
refl 9511
law 9530
subst 9528 9509 64 9529 9531
subst 9515 9516 9369 9526 9532
* 9227 229
+ 9512 9519
= 9534 9535
* 9205 8
* 9205 5
* 9205 1
+ 9538 9539
= 9537 9540
all 9541
spec 74 64 1380
spec 9542 51 9543
spec 9536 112 9544
subst 9508 9511 9369 9533 9545
refl 9379
law 9547
subst 9507 9377 9369 9546 9548
subst 9383 9384 9370 9505 9549
* 9366 1
+ 9519 9491
= 9551 9552
* 9276 1
+ 9539 59
= 9554 9555
all 9556
spec 80 64 1380
spec 9557 9362 9558
spec 9553 3504 9559
subst 9368 9379 9370 9550 9560
subst 9368 9370 9225 9376 9561
* 9363 300
* 9366 302
= 9564 9551
= 302 1
spec 8978 51 8979
= 1 3572
= 3572 1
= 8763 193
add0 112
law 9571
refl 3539
law 9573
subst 9570 3266 112 9572 9574
addS 112 0
law 9576
subst 9569 3539 300 9575 9577
refl 3535
law 9579
subst 9568 3535 300 9578 9580
subst 9566 3535 3504 9567 9581
refl 9563
law 9583
subst 9565 300 3504 9582 9584
* 1 302
= 9218 9586
= 9217 1
+ 64 9206
+ 9589 17
+ 9227 9230
+ 9591 1
+ 9227 9259
= 9592 9593
spec 9355 9206 9356
spec 9594 17 9595
= 9217 3531
= 9216 1
* 1 9269
* 5 25
+ 9227 59
= 9600 9601
spec 73 5 8637
spec 9602 9205 9603
= 9216 59
= 9199 1
= 9199 42
spec 3437 17 3438
refl 606
law 9609
subst 9607 514 9205 9608 9610
subst 9606 9276 9269 9285 9611
refl 609
law 9613
subst 9605 606 9269 9612 9614
subst 9598 9599 9589 9604 9615
refl 610
law 9617
subst 9597 609 9589 9616 9618
subst 9588 9590 9363 9596 9619
refl 611
law 9621
subst 9587 610 9363 9620 9622
subst 9361 9563 9364 9585 9623
subst 9361 9364 9225 9562 9624
refl 612
law 9626
subst 9360 611 9225 9625 9627
subst 9221 9226 9215 9359 9628
subst 9220 612 9215 9629 9627
+ 9209 9269
+ 9206 9631
+ 9204 9632
+ 64 9633
+ 17 9634
+ 17 9229
+ 9233 9636
+ 9230 9637
+ 9228 9638
+ 9227 9639
+ 112 9640
= 9641 1
+ 17 9633
+ 64 9643
+ 112 9639
+ 9227 9645
= 9646 9245
= 9645 1
+ 17 9632
+ 9204 9649
+ 112 9638
+ 9228 9651
= 9652 9252
= 9651 1
+ 17 9631
+ 9206 9655
+ 112 9637
+ 9230 9657
= 9658 9259
= 9657 1
+ 9209 9270
+ 112 9636
+ 9233 9662
= 9663 9266
refl 9661
law 9665
subst 9664 9270 9211 9275 9666
+ 112 9266
+ 9233 113
= 9668 9669
spec 3568 9209 3569
spec 9670 9269 9671
subst 9660 9661 9212 9667 9672
refl 9656
law 9674
subst 9659 9655 9212 9673 9675
+ 112 9259
+ 9230 113
= 9677 9678
spec 3568 9206 3569
spec 9679 9631 9680
subst 9654 9656 9213 9676 9681
refl 9650
law 9683
subst 9653 9649 9213 9682 9684
+ 112 9252
+ 9228 113
= 9686 9687
spec 3568 9204 3569
spec 9688 9632 9689
subst 9648 9650 9214 9685 9690
refl 9644
law 9692
subst 9647 9643 9214 9691 9693
+ 112 9245
+ 9227 113
= 9695 9696
spec 3568 64 3569
spec 9697 9633 9698
subst 9642 9644 9215 9694 9699
= 9201 113
= 9200 1
+ 1 1076
+ 51 9703
* 9704 9269
+ 5 334
+ 51 9706
* 9707 9636
= 9708 1
+ 9204 9388
+ 64 9710
+ 9269 9711
+ 9228 9390
+ 9227 9713
+ 9636 9714
= 9715 1
+ 9209 9205
+ 9206 9717
+ 9204 9718
+ 64 9719
+ 5 9720
+ 9233 9229
+ 9230 9722
+ 9228 9723
+ 9227 9724
+ 17 9725
= 9726 1
+ 5 9719
+ 64 9728
+ 17 9724
+ 9227 9730
= 9731 9245
= 9730 1
+ 5 9718
+ 9204 9734
+ 17 9723
+ 9228 9736
= 9737 9252
= 9736 1
+ 5 9717
+ 9206 9740
+ 17 9722
+ 9230 9742
= 9743 9259
+ 17 9266
+ 9233 25
= 9745 9746
spec 8832 9209 8833
spec 9747 9205 9748
refl 9741
law 9750
subst 9744 9740 9631 9749 9751
+ 17 9259
+ 9230 25
= 9753 9754
spec 8832 9206 8833
spec 9755 9717 9756
subst 9739 9741 9632 9752 9757
refl 9735
law 9759
subst 9738 9734 9632 9758 9760
+ 17 9252
+ 9228 25
= 9762 9763
spec 8832 9204 8833
spec 9764 9718 9765
subst 9733 9735 9633 9761 9766
refl 9729
law 9768
subst 9732 9728 9633 9767 9769
+ 17 9245
+ 9227 25
= 9771 9772
spec 8832 64 8833
spec 9773 9719 9774
subst 9727 9729 9634 9770 9775
+ 9205 9711
+ 5 9777
+ 9229 9714
+ 17 9779
= 9780 25
= 9779 1
+ 9205 9710
+ 64 9783
+ 9229 9713
+ 9227 9785
= 9786 9245
= 9785 1
+ 9205 9388
+ 9204 9789
+ 9229 9390
+ 9228 9791
= 9792 9252
= 9791 1
+ 9205 9209
+ 9206 9795
+ 9229 9233
+ 9230 9797
= 9798 9259
spec 9283 9209 9284
refl 9796
law 9801
subst 9799 9795 9717 9800 9802
+ 9229 9259
+ 9230 9281
= 9804 9805
+ 8416 8
+ 8416 1
+ 5 9808
= 9807 9809
all 9810
spec 34 9205 1380
spec 9811 9206 9812
spec 9806 9209 9813
subst 9794 9796 9718 9803 9814
refl 9790
law 9816
subst 9793 9789 9718 9815 9817
+ 9229 9252
+ 9228 9281
= 9819 9820
spec 9811 9204 9812
spec 9821 9388 9822
subst 9788 9790 9719 9818 9823
refl 9784
law 9825
subst 9787 9783 9719 9824 9826
+ 9229 9245
+ 9227 9281
= 9828 9829
spec 9811 64 9812
spec 9830 9710 9831
subst 9782 9784 9720 9827 9832
refl 9778
law 9834
subst 9781 9777 9720 9833 9835
+ 9636 1
+ 17 9281
= 9837 9838
spec 8490 9205 8491
spec 9839 9711 9840
subst 9716 9778 9721 9836 9841
subst 9716 9721 9634 9776 9842
* 51 9269
* 9703 9269
+ 9844 9845
* 51 9636
* 9706 9636
+ 9847 9848
= 9849 1
+ 9269 9845
+ 9636 9848
= 9852 9837
= 9848 1
+ 9204 9209
+ 9589 9855
+ 9228 9233
+ 9591 9857
= 9858 1
+ 9206 9855
+ 64 9860
+ 9230 9857
+ 9227 9862
= 9863 9245
+ 9230 9252
+ 9228 9259
= 9865 9866
+ 9320 1
+ 5 9868
= 9323 9869
all 9870
spec 34 9206 1380
spec 9871 9204 9872
spec 9867 9209 9873
refl 9861
law 9875
subst 9864 9860 9710 9874 9876
spec 9594 9855 9595
subst 9859 9861 9711 9877 9878
* 1076 9269
+ 9599 9880
* 5 9636
* 334 9636
+ 9882 9883
= 9884 1
+ 9589 9880
+ 9591 9883
= 9887 9592
= 9883 1
* 1076 5
* 1076 9205
+ 9890 9891
* 334 17
* 334 9229
+ 9893 9894
= 9895 1
+ 9204 9891
+ 9228 9894
= 9898 9252
= 9894 1
* 112 9205
* 1 9901
* 127 9229
* 5 9903
= 9904 59
= 9903 1
* 514 112
* 3154 127
= 9908 2578
refl 9907
law 9910
subst 9909 514 9205 9608 9911
= 1 9908
* 3154 1
* 127 431
= 9914 9915
spec 3451 17 3452
spec 9916 112 9917
subst 9913 9907 9901 9918 9911
subst 9906 9907 9443 9912 9919
subst 9906 9443 9208 9454 9920
refl 9902
law 9922
subst 9905 9901 9208 9921 9923
spec 3432 9205 3434
subst 9900 9902 9209 9924 9925
refl 9897
law 9927
subst 9899 9891 9209 9926 9928
+ 1 9894
= 9895 9930
= 9893 1
* 1 148
* 5 146
= 9934 59
spec 3437 5 3438
refl 9933
law 9937
subst 9935 148 9203 9936 9938
spec 3432 5 3434
subst 9932 9933 9204 9939 9940
refl 9892
law 9942
subst 9931 9890 9204 9941 9943
subst 9896 9897 9855 9929 9944
* 334 25
+ 9893 3430
= 9946 9947
* 17 385
* 9949 8
* 9949 5
* 9949 1
+ 9951 9952
= 9950 9953
all 9954
spec 74 1076 1380
spec 9955 5 9956
spec 9948 9205 9957
subst 9889 9892 9855 9945 9958
refl 9886
law 9960
subst 9888 9880 9855 9959 9961
+ 1 9883
= 9884 9963
refl 9881
law 9965
subst 9964 9599 9589 9604 9966
subst 9885 9886 9856 9962 9967
* 9706 1
+ 59 3430
= 9969 9970
spec 79 1076 8663
spec 9971 9269 9972
subst 9854 9881 9856 9968 9973
subst 9854 9856 9711 9879 9974
refl 9851
law 9976
subst 9853 9845 9711 9975 9977
+ 1 9848
= 9849 9979
= 9847 1
* 51 9205
+ 241 9982
* 51 9229
+ 4287 9984
= 9985 1
+ 5 9982
+ 17 9984
= 9988 25
spec 56 9205 1380
refl 9987
law 9991
subst 9989 9982 9205 9990 9992
+ 1 9984
= 9985 9994
spec 56 5 1380
refl 9983
law 9997
subst 9995 241 5 9996 9998
subst 9986 9987 9269 9993 9999
* 51 25
+ 4287 55
= 10001 10002
* 51 8
+ 241 55
= 10004 10005
all 10006
spec 74 51 1380
spec 10007 5 10008
spec 10003 9205 10009
subst 9981 9983 9269 10000 10010
refl 9846
law 10012
subst 9980 9844 9269 10011 10013
subst 9850 9851 9712 9978 10014
* 9707 1
+ 55 9969
= 10016 10017
spec 8752 9703 8753
spec 10018 9269 10019
subst 9709 9846 9712 10015 10020
subst 9709 9712 9634 9843 10021
* 9704 606
* 9707 9199
= 10024 10016
refl 10023
law 10026
subst 10025 606 9269 9612 10027
* 1 9199
= 9200 10029
= 304 1
+ 9703 51
+ 9706 51
= 10033 1
+ 51 1076
+ 1 10035
+ 5 229
+ 51 8
= 10037 10038
spec 34 1 1380
spec 33 51 10040
spec 10039 1076 10041
+ 1076 51
+ 1 10043
+ 334 51
+ 5 10045
= 10046 8
+ 334 1
+ 1 334
= 10048 10049
spec 15 1076 1380
spec 10050 51 10051
refl 10044
law 10053
subst 10047 10043 10035 10052 10054
+ 9706 1
+ 5 10048
= 10056 10057
spec 22 1076 8533
spec 10058 51 10059
subst 10034 10044 10036 10055 10060
subst 10034 10036 9704 10042 10061
s 9703
= 1 10033
+ 9703 0
s 10065
+ 9706 0
s 10067
= 10068 193
add0 9703
law 10070
refl 10066
law 10072
subst 10069 10065 9703 10071 10073
addS 9703 0
law 10075
subst 10034 10066 10063 10074 10076
refl 10032
law 10078
subst 10064 10032 10063 10077 10079
= 304 193
= 303 1
* 3504 1
* 3560 5
= 10084 1
+ 55 431
+ 241 2736
= 10087 1
+ 1 431
+ 5 2736
= 10090 8
refl 10089
law 10092
subst 10091 431 1076 3439 10093
+ 1 2736
= 10087 10095
refl 10086
law 10097
subst 10096 55 1 9134 10098
subst 10088 10089 9703 10094 10099
* 3560 1
+ 55 2661
= 10101 10102
spec 8752 112 8753
spec 10103 1 10104
subst 10085 10086 9703 10100 10105
= 303 64
refl 469
law 10108
subst 10107 300 3504 9582 10109
subst 10082 10083 9703 10106 10110
refl 605
law 10112
subst 10081 469 9703 10111 10113
subst 10031 10063 10032 10080 10114
subst 10031 10032 9704 10062 10115
refl 607
law 10117
subst 10030 605 9704 10116 10118
subst 9702 10023 9705 10028 10119
subst 9702 9705 9634 10022 10120
refl 608
law 10122
subst 9701 607 9634 10121 10123
subst 9202 9635 9215 9700 10124
subst 9202 9215 612 9630 10125
gen 10126
gen 10127
gen 10128
gen 10129
mp 617 9198 10130
intro 10131
imp 584 7948
all 10133
imp 10134 89
all 10135
imp 10136 89
imp 204 10137
all 10138
spec 10138 1 1380
spec 92 1 1380
mp 92 10140 10141
intro 10142
imp 468 7948
all 10144
imp 10145 89
all 10146
imp 10147 89
imp 219 10148
imp 10138 10149
all 10150
= 7 0
imp 10152 89
all 10153
imp 10154 89
imp 10155 595
all 10156
imp 10157 89
all 10158
imp 10159 89
imp 97 10160
ind 10138
* 6 112
s 10163
* 10164 1
* 262 0
s 10166
= 10165 10167
imp 10168 89
all 10169
imp 10170 89
imp 10155 10171
all 10172
spec 10158 0 1380
spec 181 1 1380
imp 97 186
imp 384 10176
= 301 17
imp 10178 89
all 10179
imp 10180 89
imp 108 4398
imp 10181 10182
all 10183
spec 125 193 1380
spec 10184 0 10185
spec 10177 1 10186
mp 10155 10187 1380
mp 97 10188 2036
mp 180 10175 10189
intro 10190
dne 10191
intro 10192
gen 10193
mp 10173 10174 10194
intro 10195
intro 10196
mp 10161 10162 10197
spec 7163 5 7164
mp 102 10199 7166
mp 219 10200 1380
mp 204 1380 10201
= 7 302
imp 10203 89
all 10204
imp 10205 89
* 6656 17
s 10207
= 7958 10208
imp 10209 89
all 10210
imp 10211 89
imp 10206 10212
all 10213
imp 10214 89
all 10215
imp 10216 89
* 545 5
= 10218 8162
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
= 113 112
imp 10225 89
all 10226
imp 10227 89
* 674 5
= 10229 8173
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 7939 10236
imp 8101 10237
imp 6654 10238
imp 1259 10239
imp 1485 6700
imp 365 10241
all 10242
* 821 5
s 8198
= 10244 10245
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 219 10252
imp 1626 10253
imp 10243 10254
imp 1532 10255
all 10256
= 59 276
imp 10258 89
all 10259
imp 10260 89
imp 529 10261
imp 365 10262
all 10263
* 853 5
* 5922 1
s 10266
= 10265 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 219 10274
imp 540 10275
imp 10264 10276
imp 1649 10277
all 10278
all 10279
spec 561 112 1380
spec 10280 17 10281
spec 10257 17 10282
spec 10240 5 10283
mp 525 10284 1380
mp 536 10285 1380
spec 92 17 1380
mp 10228 10286 10287
mp 875 10288 1380
= 7 719
imp 10290 89
all 10291
imp 10292 89
* 8303 17
s 10294
= 8331 10295
imp 10296 89
all 10297
imp 10298 89
imp 10293 10299
all 10300
imp 10301 89
all 10302
imp 10303 89
= 7 923
imp 10305 89
all 10306
imp 10307 89
* 6913 1
* 6944 17
s 10310
= 10309 10311
imp 10312 89
all 10313
imp 10314 89
imp 10308 10315
all 10316
imp 10317 89
all 10318
imp 10319 89
* 127 10295
+ 10321 17
* 8303 10322
s 10323
= 8331 10324
imp 10325 89
all 10326
imp 10327 89
imp 10293 10328
all 10329
* 17 8162
+ 10331 1
spec 10318 10332 1380
* 853 1
= 10334 5
imp 10335 89
all 10336
imp 10337 89
s 8408
* 8007 10339
* 112 10339
+ 10341 5
* 6656 10342
s 10343
= 1 10324
* 8303 1
s 10346
* 127 10347
+ 10348 1
* 8303 10349
s 10350
* 8305 10347
= 10351 10352
* 6944 1
s 10354
* 5 10355
+ 10356 1
* 6944 10357
s 10358
* 6944 5
s 10360
* 10361 10355
= 10359 10362
all 10363
spec 572 6656 1380
spec 10364 112 10365
spec 10353 5 10366
refl 10344
law 10368
subst 10345 10344 10340 10367 10369
= 1 127
imp 10371 89
* 8305 10295
= 8331 10373
imp 10374 89
all 10375
imp 10376 89
* 6944 385
s 10378
= 10334 10379
imp 10380 89
all 10381
imp 10382 89
* 10379 5
= 10334 10384
imp 10385 89
all 10386
imp 10387 89
imp 10383 10388
= 8255 17
imp 10390 89
all 10391
imp 10392 89
= 8255 69
imp 10394 89
all 10395
imp 10396 89
imp 10393 10397
all 10398
* 193 256
s 10400
spec 442 10401 1380
spec 10399 8007 10402
spec 10389 10339 10403
= 7 385
imp 10405 89
all 10406
imp 10407 89
= 10309 10379
imp 10409 89
all 10410
imp 10411 89
imp 1869 10412
spec 10413 1 1380
spec 210 1 1380
spec 209 127 10415
spec 445 1 1380
spec 444 127 10417
mp 10293 10418 1380
mp 1329 10416 10419
mp 10372 10420 1380
mp 10408 10414 10421
mp 8335 10404 10422
mp 10377 1380 10423
intro 10424
* 6944 112
s 10426
* 10379 10427
= 10309 10428
imp 10429 89
all 10430
imp 10431 89
subst 1881 1 127 1380 2000
* 923 276
s 10434
* 10435 1
= 10436 5
imp 10437 89
all 10438
imp 10439 89
* 10339 8007
= 1 10373
* 8305 1
* 1 8305
= 10443 10444
spec 66 8007 1380
spec 10445 10339 10446
refl 10340
law 10448
subst 10442 10340 10441 10447 10449
* 5892 1
= 10451 10295
imp 10452 89
all 10453
imp 10454 89
= 10436 10427
imp 10456 89
all 10457
imp 10458 89
* 10427 5
= 10436 10460
imp 10461 89
all 10462
imp 10463 89
imp 10459 10464
* 1454 858
s 10466
* 10467 1
= 10468 17
imp 10469 89
all 10470
imp 10471 89
= 10468 69
imp 10473 89
all 10474
imp 10475 89
imp 10472 10476
all 10477
spec 442 5863 1380
spec 10478 10339 10479
spec 10465 8007 10480
* 5863 17
= 10482 10339
spec 10453 17 1380
mp 10483 10484 1380
intro 10485
mp 10455 10481 10486
subst 10440 10441 10340 10450 10487
subst 10432 127 1 10433 10488
mp 10377 1380 10489
intro 10490
mp 10372 10425 10491
intro 10492
dne 10493
subst 10338 10340 10344 10370 10494
intro 10495
gen 10496
mp 10330 10333 10497
intro 10498
mp 10320 1380 10499
intro 10500
gen 10501
mp 10221 1380 10502
intro 10503
dne 10504
mp 10304 1380 10505
intro 10506
gen 10507
mp 10224 10289 10508
intro 10509
dne 10510
mp 10217 1380 10511
intro 10512
gen 10513
mp 10136 10202 10514
intro 10515
dne 10516
intro 10517
intro 10518
gen 10519
mp 10151 10198 10520
mp 10139 10143 10521
intro 10522
intro 10523
gen 10524
gen 10525
mp 604 10132 10526
intro 10527
s 148
* 17 10529
+ 10530 5
* 112 10531
s 10532
= 10533 1
* 17 17
* 5 10535
* 1 10536
+ 4814 9227
+ 10537 10538
+ 51 10539
s 514
* 10541 10529
= 1 10542
= 10542 1
+ 51 9227
+ 51 4814
* 10545 10546
+ 51 9205
+ 51 9203
* 10548 10549
= 10550 1
+ 10537 9227
+ 10546 10552
* 5 9208
+ 10554 9205
+ 10549 10555
= 10556 1
+ 4814 10552
+ 51 10558
+ 9203 10555
+ 51 10560
= 10561 229
+ 10554 1
+ 9203 10563
+ 9203 1
+ 10554 10565
= 10564 10566
+ 4983 8
+ 4983 1
+ 5 10569
= 10568 10570
all 10571
spec 34 4814 1380
spec 10572 10537 10573
spec 10567 9227 10574
refl 10559
law 10576
subst 10562 10558 10539 10575 10577
+ 10549 1
+ 51 10565
= 10579 10580
+ 8748 1
= 10582 10038
all 10583
spec 23 51 1380
spec 10584 4814 10585
spec 10581 10552 10586
subst 10557 10559 10540 10578 10587
* 51 10546
* 9227 10546
+ 10589 10590
* 51 10549
* 9205 10549
+ 10592 10593
= 10594 1
+ 10546 10590
+ 10549 10593
= 10597 10579
= 10593 1
+ 9227 10537
+ 9205 1
+ 1 9205
= 10601 10602
spec 15 9227 1380
spec 10603 10537 10604
* 9227 4814
+ 9512 10606
* 9205 51
* 9205 9203
+ 10608 10609
= 10610 1
+ 9227 10606
+ 9205 10609
= 10613 10601
= 10609 1
* 1 10535
* 5 10616
* 5 9207
* 17 10618
= 10619 1
* 64 10535
spec 9521 10535 9522
* 59 10535
* 69 9207
* 1 9207
= 10624 10625
= 70 4814
spec 66 5 1380
spec 10627 1 10628
refl 10623
law 10630
subst 10626 59 64 10629 10631
= 1 10624
* 148 1
* 112 59
= 10634 10635
all 10636
spec 86 5 1380
spec 10637 1 10638
spec 84 10535 10639
subst 10633 10623 10617 10640 10631
subst 10620 10623 10621 10632 10641
subst 10620 10621 10537 10622 10642
* 17 4814
* 5 10644
* 112 9203
* 17 10646
= 10647 70
= 10646 1
* 4814 17
* 9203 1
* 5 431
= 10651 10652
spec 85 17 3433
spec 10653 17 10654
* 70 17
* 148 112
= 10657 1076
= 431 1076
spec 66 17 1380
spec 10659 1 10660
refl 10656
law 10662
subst 10658 70 4814 10661 10663
= 1 10657
spec 9451 1 9452
spec 10636 17 10666
subst 10665 10656 10644 10667 10663
subst 10649 10656 10650 10664 10668
subst 10649 10650 10616 10655 10669
refl 10645
law 10671
subst 10648 10644 10616 10670 10672
* 17 431
= 9539 10674
spec 10637 17 10638
spec 10675 4814 10676
subst 10615 10645 10617 10673 10677
subst 10615 10617 10537 10643 10678
refl 10612
law 10680
subst 10614 10606 10537 10679 10681
+ 1 10609
= 10610 10683
spec 53 9227 1380
refl 10607
law 10686
subst 10684 9512 9227 10685 10687
subst 10611 10612 10600 10682 10688
* 9205 229
+ 10608 9539
= 10690 10691
* 9229 8
* 9229 5
+ 10694 9448
= 10693 10695
all 10696
spec 74 9227 1380
spec 10697 51 10698
spec 10692 4814 10699
subst 10599 10607 10600 10689 10700
subst 10599 10600 10552 10605 10701
refl 10596
law 10703
subst 10598 10590 10552 10702 10704
+ 1 10593
= 10594 10706
= 10592 1
* 51 51
* 51 4814
+ 10709 10710
* 51 9203
+ 10709 10712
= 10713 1
+ 51 10710
+ 51 10712
= 10716 229
spec 56 4814 1380
refl 10715
law 10719
subst 10717 10710 4814 10718 10720
+ 1 10712
= 10713 10722
spec 56 51 1380
refl 10711
law 10725
subst 10723 10709 51 10724 10726
subst 10714 10715 10546 10721 10727
* 51 229
+ 10709 55
= 10729 10730
spec 10007 51 10008
spec 10731 4814 10732
subst 10708 10711 10546 10728 10733
refl 10591
law 10735
subst 10707 10589 10546 10734 10736
subst 10595 10596 10553 10705 10737
* 10548 1
+ 55 9539
= 10739 10740
spec 8752 9227 8753
spec 10741 10546 10742
subst 10551 10591 10553 10738 10743
subst 10551 10553 10540 10588 10744
* 10545 563
* 10548 10529
= 10747 10739
= 10529 1
+ 4814 51
+ 1 9203
= 10565 10751
spec 15 4814 1380
spec 10752 51 10753
s 4814
+ 9203 51
= 1 10756
= 10756 1
+ 4814 0
s 10759
+ 9203 0
s 10761
= 10762 193
add0 4814
law 10764
refl 10760
law 10766
subst 10763 10759 4814 10765 10767
addS 4814 0
law 10769
subst 10758 10760 10755 10768 10770
refl 10750
law 10772
subst 10757 10750 10755 10771 10773
= 10529 193
refl 563
law 10776
subst 10775 70 4814 10661 10777
subst 10749 10755 10750 10774 10778
subst 10749 10750 10546 10754 10779
refl 10746
law 10781
subst 10748 563 10546 10780 10782
* 1 10529
= 10542 10784
= 10541 1
+ 9227 51
spec 10603 51 10604
s 9227
+ 9205 51
= 1 10790
= 10790 1
+ 9227 0
s 10793
+ 9205 0
s 10795
= 10796 193
add0 9227
law 10798
refl 10794
law 10800
subst 10797 10793 9227 10799 10801
addS 9227 0
law 10803
subst 10792 10794 10789 10802 10804
refl 10787
law 10806
subst 10791 10787 10789 10805 10807
= 10541 193
spec 10659 5 10660
refl 568
law 10811
subst 10809 69 9227 10810 10812
subst 10786 10789 10787 10808 10813
subst 10786 10787 10545 10788 10814
refl 569
law 10816
subst 10785 568 10545 10815 10817
subst 10544 10746 10547 10783 10818
subst 10544 10547 10540 10745 10819
subst 10543 569 10540 10820 10817
+ 10539 51
+ 9203 9205
+ 10554 10823
+ 10824 51
= 10825 1
+ 51 10538
+ 10537 10827
+ 10554 229
+ 51 10563
= 10829 10830
* 17 9232
+ 10832 8
+ 10832 1
+ 5 10834
= 10833 10835
all 10836
spec 34 10537 1380
spec 10837 51 10838
spec 10831 10538 10839
+ 10538 51
+ 10537 10841
+ 10823 51
+ 10554 10843
= 10844 10563
= 10843 1
+ 4814 10545
+ 9203 229
= 10848 10580
spec 10572 51 10573
spec 10849 9227 10850
+ 4814 10787
+ 9203 10790
= 10853 10565
refl 10852
law 10855
subst 10854 10787 10545 10788 10856
+ 10823 1
+ 9203 10601
= 10858 10859
+ 4983 5
+ 10861 1
= 10862 10568
all 10863
spec 23 4814 1380
spec 10864 9227 10865
spec 10860 51 10866
subst 10846 10852 10847 10857 10867
subst 10846 10847 10827 10851 10868
refl 10842
law 10870
subst 10845 10841 10827 10869 10871
+ 10824 1
+ 10554 10858
= 10873 10874
+ 10832 5
+ 10876 1
= 10877 10833
all 10878
spec 23 10537 1380
spec 10879 10538 10880
spec 10875 51 10881
subst 10826 10842 10828 10872 10882
subst 10826 10828 10540 10840 10883
s 10539
= 1 10825
+ 10539 0
s 10887
+ 10824 0
s 10889
= 10890 193
add0 10539
law 10892
refl 10888
law 10894
subst 10891 10887 10539 10893 10895
addS 10539 0
law 10897
subst 10826 10888 10885 10896 10898
refl 10822
law 10900
subst 10886 10822 10885 10899 10901
= 10533 193
= 10532 1
* 1 9227
+ 10905 5
+ 1 10906
* 17 10907
* 5 9205
+ 10909 17
+ 5 10910
* 112 10911
= 10912 1
* 17 10906
+ 70 10914
* 112 10910
+ 148 10916
= 10917 1
+ 4814 10914
+ 9203 10916
= 10920 10565
= 10916 1
* 17 10905
+ 10923 69
* 112 10909
+ 10925 514
= 10926 1
+ 10537 69
+ 10554 514
= 10929 10563
refl 10928
law 10931
subst 10930 69 9227 10810 10932
+ 1 514
= 10926 10934
= 10925 1
* 17 9227
* 1 10937
* 5 9901
= 10939 59
= 9901 1
* 9227 17
spec 10675 17 10676
* 69 17
= 9907 1076
refl 10944
law 10946
subst 10945 69 9227 10810 10947
= 1 9907
* 514 1
* 112 70
= 10950 10951
spec 9451 5 9452
spec 10952 17 10953
subst 10949 10944 10937 10954 10947
subst 10941 10944 10942 10948 10955
subst 10941 10942 10536 10943 10956
refl 10938
law 10958
subst 10940 10937 10536 10957 10959
* 4814 9227
spec 10653 9227 10654
* 70 9227
* 148 9205
= 10964 9206
refl 10963
law 10966
subst 10965 70 4814 10661 10967
= 1 10964
spec 10636 9227 10666
subst 10969 10963 10923 10970 10967
subst 10936 10963 10961 10968 10971
subst 10936 10961 10938 10962 10972
subst 10936 10938 10537 10960 10973
refl 10924
law 10975
subst 10935 10923 10537 10974 10976
subst 10927 10928 10552 10933 10977
+ 10909 1
* 112 10979
+ 10925 431
= 10980 10981
spec 9421 10905 9422
spec 10982 5 10983
subst 10922 10924 10552 10978 10984
refl 10919
law 10986
subst 10921 10914 10552 10985 10987
+ 1 10916
= 10917 10989
refl 10915
law 10991
subst 10990 70 4814 10661 10992
subst 10918 10919 10558 10988 10993
spec 9421 1 9422
spec 8600 10906 10995
subst 10913 10915 10558 10994 10996
subst 10913 10558 10539 10575 10997
= 10532 431
= 10531 1
+ 10906 1
+ 10910 5
= 11002 1
+ 10905 13
+ 10909 8
+ 5 10979
= 11005 11006
* 17 9229
+ 11008 8
+ 11008 1
+ 5 11010
= 11009 11011
all 11012
spec 34 10905 1380
spec 11013 1 11014
spec 11007 5 11015
+ 10905 8
+ 10909 18
= 11018 10979
refl 11017
law 11020
subst 11019 8 13 8790 11021
+ 10910 1
+ 10909 25
= 11023 11024
+ 11008 5
+ 11026 1
= 11027 11009
all 11028
spec 23 10905 1380
spec 11029 5 11030
spec 11025 1 11031
subst 11003 11017 11004 11022 11032
subst 11003 11004 10907 11016 11033
= 10531 13
= 10530 1
* 5 10546
* 17 10549
= 11038 1
+ 5 10905
spec 7917 10905 7918
* 5 4814
+ 8584 11042
* 17 9203
+ 8587 11044
= 11045 1
+ 5 11042
+ 17 11044
= 11048 25
= 11044 1
* 64 17
spec 9521 17 9522
* 59 17
* 69 112
= 11054 1076
refl 11053
law 11056
subst 11055 59 64 10629 11057
= 1 11054
spec 84 17 10639
subst 11059 11053 11042 11060 11057
subst 11050 11053 11051 11058 11061
subst 11050 11051 10905 11052 11062
refl 11047
law 11064
subst 11049 11042 10905 11063 11065
+ 1 11044
= 11045 11067
refl 11043
law 11069
subst 11068 8584 5 3233 11070
subst 11046 11047 11040 11066 11071
spec 8616 4814 8617
subst 11039 11043 11040 11072 11073
subst 11039 11040 10906 11041 11074
= 10530 70
refl 564
law 11077
subst 11076 563 10546 10780 11078
subst 11036 11037 10906 11075 11079
refl 565
law 11081
subst 11035 564 10906 11080 11082
subst 11000 11001 10907 11034 11083
refl 566
law 11085
subst 10999 565 10907 11084 11086
subst 10904 10908 10539 10998 11087
refl 567
law 11089
subst 10903 566 10539 11088 11090
subst 10534 10885 10822 10902 11091
subst 10534 10822 10540 10884 11092
subst 10534 10540 569 10821 11093
gen 11094
gen 11095
gen 11096
mp 573 10528 11097
intro 11098
* 5234 5
* 5863 1
s 11101
= 11100 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
= 58 385
imp 11110 89
all 11111
spec 6653 193 1380
spec 421 1 1380
mp 421 11113 11114
imp 790 186
imp 6504 11116
spec 10184 17 10185
spec 11117 112 11118
+ 193 5
= 11120 17
spec 582 5 1380
+ 6 17
= 11123 1
+ 51 13
+ 168 5
= 1 11126
= 11126 1
+ 3502 5
= 11129 1
+ 51 18
= 11131 229
refl 10038
law 11133
subst 11132 8 13 8790 11134
+ 3502 1
+ 51 25
= 11136 11137
spec 10584 5 10585
spec 11138 1 11139
subst 11130 10038 11125 11135 11140
= 11126 13
= 168 1
+ 5 51
spec 7917 51 7918
= 1 3530
= 3530 1
+ 5 0
s 11148
= 3538 193
add0 5
law 11151
refl 11149
law 11153
subst 11150 11148 5 11152 11154
addS 5 0
law 11156
subst 11147 11149 6 11155 11157
refl 11144
law 11159
subst 11146 11144 6 11158 11160
subst 11143 11144 8748 11145 11161
refl 7
law 11163
subst 11142 6 8748 11162 11164
subst 11128 10582 11125 11141 11165
subst 11127 7 11125 11166 11164
+ 229 5
spec 10584 1 10585
spec 10583 5 11169
= 11123 42
= 6 1
+ 1 51
spec 15 1 1380
spec 14 51 11174
= 1 11144
= 11144 1
+ 1 0
s 11178
= 11149 193
add0 1
law 11181
refl 11179
law 11183
subst 11180 11178 1 11182 11184
addS 1 0
law 11186
subst 11177 11179 193 11185 11187
refl 11173
law 11189
subst 11176 11173 193 11188 11190
subst 11172 11173 229 11175 11191
refl 11120
law 11193
subst 11171 193 229 11192 11194
subst 11124 11168 11125 11170 11195
subst 11124 11125 7 11167 11196
subst 11124 7 17 1380 11197
mp 11121 11122 11198
intro 11199
mp 584 11119 11200
mp 1510 11201 1380
mp 7939 11115 11202
* 6795 5
s 10451
= 11204 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
* 5234 1
* 5233 5233
* 5233 11214
s 11215
= 11213 11216
imp 11217 89
all 11218
= 229 5233
imp 11220 89
all 11221
imp 11222 89
spec 512 541 1380
= 229 303
imp 11225 89
all 11226
imp 11227 89
imp 365 11228
imp 8109 11229
spec 429 168 1380
spec 11230 385 11231
mp 8105 11232 8140
mp 1532 11233 1380
mp 11223 11224 11234
* 719 276
s 11236
* 11237 5
s 10436
= 11238 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
* 302 17
* 302 6794
* 11247 11248
+ 11249 5
* 6795 11250
= 11251 11205
imp 11252 89
all 11253
imp 11254 89
* 300 5233
* 1916 11256
+ 11257 1
spec 11244 11258 1380
* 5234 11258
* 5863 11257
s 11261
= 11260 11262
spec 11253 11257 1380
= 11251 1
* 5234 11257
+ 11266 11213
* 6795 11249
+ 11268 11204
= 11269 1
+ 11266 11216
* 6794 6794
* 6794 11272
s 11273
+ 11268 11274
= 11275 1
* 673 11257
s 11277
+ 11266 11278
* 5801 11249
s 11280
+ 11268 11281
= 11282 1
+ 5234 673
* 11284 11257
s 11285
+ 6795 5801
* 11287 11249
s 11288
* 1 11249
s 11290
= 11289 11291
= 1 5892
= 5892 1
+ 300 168
* 11295 256
s 11296
+ 302 300
* 11298 679
s 11299
= 11300 1
+ 5233 673
s 11302
= 1 11287
+ 6795 1
+ 6794 1
s 11306
= 11305 11307
spec 11 5233 1380
spec 11308 673 11309
refl 11284
law 11311
subst 11304 11284 11303 11310 11312
= 11300 193
* 11298 1
+ 726 469
= 11315 11316
+ 719 5
* 11318 1
+ 7392 59
= 11319 11320
all 11321
spec 80 300 1380
spec 11322 168 11323
spec 11317 256 11324
refl 11297
law 11326
subst 11314 11296 11302 11325 11327
subst 11301 11303 11284 11313 11328
s 3326
= 5892 11330
+ 300 17
s 11332
= 1 11298
addS 300 17
law 11335
refl 11295
law 11337
subst 11334 11295 11333 11336 11338
= 719 193
+ 302 112
= 1 11341
refl 11332
law 11343
subst 11342 11332 127 1380 11344
refl 302
law 11346
subst 11340 127 11332 11345 11347
subst 8759 11333 11295 11339 11348
refl 5863
law 11350
subst 11331 302 11295 11349 11351
subst 11294 11297 11284 11329 11352
subst 11293 5863 11284 11353 11351
refl 11286
law 11355
subst 11292 11284 5863 11354 11356
+ 11266 11277
s 11358
+ 11268 11280
s 11360
= 11361 193
= 1 11288
* 11287 1
* 6795 1
* 5801 1
+ 11365 11366
= 11364 11367
+ 11237 5
* 11369 1
* 11237 1
+ 11371 59
= 11370 11372
all 11373
spec 80 5234 1380
spec 11374 673 11375
spec 11368 11257 11376
refl 11285
law 11378
subst 11363 11285 11358 11377 11379
refl 11359
law 11381
subst 11362 11358 11285 11380 11382
addS 11266 11277
law 11384
subst 11283 11359 11286 11383 11385
subst 11283 11286 11262 11357 11386
+ 11268 193
= 11275 11388
= 1 11280
= 11280 1
* 168 1916
* 256 11256
* 11392 11393
* 679 11248
* 1 11395
= 11396 11273
* 300 11247
= 1 11398
= 11398 1
* 168 5
* 300 11401
* 300 17
* 302 11403
= 11404 726
refl 11402
law 11406
subst 11405 11401 256 1380 11407
+ 10909 9203
+ 9227 11409
+ 5 11410
= 1 11404
= 11404 1
+ 5 9227
* 3504 11414
* 3560 9210
= 11416 1
+ 11414 11409
+ 9210 1
+ 17 10601
= 11419 11420
spec 8490 9227 8491
spec 11421 11409 11422
* 51 11414
* 112 11414
+ 11424 11425
* 51 9210
* 127 9210
+ 11427 11428
= 11429 1
+ 11414 11425
+ 9210 11428
= 11432 11419
= 11428 1
+ 9203 10909
+ 1 4983
= 10569 11436
spec 15 9203 1380
spec 11437 10909 11438
* 112 9227
+ 148 11440
* 127 9205
+ 146 11442
= 11443 1
+ 9203 11440
+ 4983 11442
= 11446 10569
= 11442 1
* 5 514
* 17 3154
= 11450 70
refl 11449
law 11452
subst 11451 514 9205 9608 11453
* 9203 17
* 4983 1
* 17 2661
= 11456 11457
spec 10637 112 10638
spec 11458 17 11459
* 148 17
* 146 112
= 11462 1076
refl 11461
law 11464
subst 11463 148 9203 9936 11465
= 1 11462
* 146 1
* 127 70
= 11468 11469
spec 3451 5 3452
spec 11470 17 11471
subst 11467 11461 11440 11472 11465
subst 11448 11461 11455 11466 11473
subst 11448 11455 11449 11460 11474
subst 11448 11449 10909 11454 11475
refl 11445
law 11477
subst 11447 11440 10909 11476 11478
+ 1 11442
= 11443 11480
refl 11441
law 11482
subst 11481 148 9203 9936 11483
subst 11444 11445 11435 11479 11484
* 127 25
+ 146 2661
= 11486 11487
* 385 8
+ 3447 2666
= 11489 11490
all 11491
spec 74 112 1380
spec 11492 5 11493
spec 11488 9227 11494
subst 11434 11441 11435 11485 11495
subst 11434 11435 11409 11439 11496
refl 11431
law 11498
subst 11433 11425 11409 11497 11499
+ 1 11428
= 11429 11501
= 11427 1
* 51 9227
+ 241 11504
+ 4287 9982
= 11506 1
+ 5 11504
+ 17 9982
= 11509 25
spec 56 9227 1380
refl 11508
law 11512
subst 11510 11504 9227 11511 11513
+ 1 9982
= 11506 11515
refl 11505
law 11517
subst 11516 241 5 9996 11518
subst 11507 11508 11414 11514 11519
spec 10003 9227 10009
subst 11503 11505 11414 11520 11521
refl 11426
law 11523
subst 11502 11424 11414 11522 11524
subst 11430 11431 11418 11500 11525
spec 10103 11414 10104
subst 11417 11426 11418 11526 11527
subst 11417 11418 11411 11423 11528
* 3504 11401
* 3560 11403
= 11531 10101
= 11403 1
* 3502 5
* 3504 17
= 11535 1
+ 241 69
+ 4287 514
= 11538 1
+ 5 69
+ 17 514
= 11541 25
refl 11540
law 11543
subst 11542 69 9227 10810 11544
= 11538 10934
refl 11537
law 11547
subst 11546 241 5 9996 11548
subst 11539 11540 11414 11545 11549
= 10083 10086
spec 8752 17 8753
spec 11551 5 11552
subst 11536 11537 11414 11550 11553
= 11403 4814
refl 11401
law 11556
subst 11555 168 3502 3550 11557
subst 11533 11534 11414 11554 11558
refl 11530
law 11560
subst 11532 11401 11414 11559 11561
* 1 11403
= 11404 11563
subst 11564 300 3504 9582 11407
subst 11413 11530 11415 11562 11565
subst 11413 11415 11411 11529 11566
subst 11412 11402 11411 11567 11407
+ 5 9203
* 3502 11569
+ 17 4983
* 3504 11571
= 11572 1
+ 9227 10909
+ 11569 11574
+ 9205 11008
+ 11571 11576
= 11577 1
+ 9203 11574
+ 5 11579
+ 4983 11576
+ 17 11581
= 11582 25
= 11581 1
+ 9227 11435
+ 4983 11008
+ 9205 11586
= 11587 10601
refl 11585
law 11589
subst 11588 11435 11409 11439 11590
+ 4983 10601
+ 9205 10569
= 11592 11593
+ 931 8
+ 931 1
+ 5 11596
= 11595 11597
all 11598
spec 34 9203 1380
spec 11599 9227 11600
spec 11594 10909 11601
subst 11584 11585 11410 11591 11602
refl 11580
law 11604
subst 11583 11579 11410 11603 11605
+ 11571 1
+ 17 10569
= 11607 11608
spec 8490 9203 8491
spec 11609 11574 11610
subst 11578 11580 11411 11606 11611
* 51 11569
* 17 11569
+ 11613 11614
* 51 11571
* 112 11571
+ 11616 11617
= 11618 1
+ 11569 11614
+ 11571 11617
= 11621 11607
= 11617 1
+ 69 11044
* 112 4983
+ 514 11625
= 11626 1
+ 9227 11044
+ 9205 11625
= 11629 10601
= 11625 1
* 9227 112
spec 10675 112 10676
* 514 127
= 11634 2578
refl 11054
law 11636
subst 11635 69 9227 10810 11637
= 1 11634
spec 10952 112 10953
subst 11639 11054 11044 11640 11637
subst 11631 11054 11632 11638 11641
subst 11631 11632 10909 11633 11642
refl 11628
law 11644
subst 11630 11044 10909 11643 11645
+ 1 11625
= 11626 11647
refl 11624
law 11649
subst 11648 69 9227 10810 11650
subst 11627 11628 11574 11646 11651
* 112 25
+ 514 431
= 11653 11654
spec 9421 5 9422
spec 11655 9203 11656
subst 11623 11624 11574 11652 11657
refl 11620
law 11659
subst 11622 11614 11574 11658 11660
+ 1 11617
= 11618 11662
= 11616 1
+ 241 10712
* 51 4983
+ 4287 11666
= 11667 1
+ 5 10712
+ 17 11666
= 11670 25
spec 56 9203 1380
refl 11669
law 11673
subst 11671 10712 9203 11672 11674
+ 1 11666
= 11667 11676
refl 11665
law 11678
subst 11677 241 5 9996 11679
subst 11668 11669 11569 11675 11680
spec 10003 9203 10009
subst 11664 11665 11569 11681 11682
refl 11615
law 11684
subst 11663 11613 11569 11683 11685
subst 11619 11620 11575 11661 11686
spec 11551 11569 11552
subst 11573 11615 11575 11687 11688
subst 11573 11575 11411 11612 11689
* 3502 1916
* 3504 11247
= 11692 10083
= 11247 1
* 3504 5
* 3560 17
= 11696 1
+ 241 148
+ 4287 146
= 11699 1
+ 5 148
+ 17 146
= 11702 25
refl 11701
law 11704
subst 11703 148 9203 9936 11705
+ 1 146
= 11699 11707
refl 11698
law 11709
subst 11708 241 5 9996 11710
subst 11700 11701 11569 11706 11711
spec 10103 5 10104
subst 11697 11698 11569 11712 11713
= 11247 4814
refl 1916
law 11716
subst 11715 300 3504 9582 11717
subst 11694 11695 11569 11714 11718
refl 11691
law 11720
subst 11693 1916 11569 11719 11721
* 1 11247
= 11398 11723
refl 11392
law 11725
subst 11724 168 3502 3550 11726
subst 11400 11691 11570 11722 11727
subst 11400 11570 11411 11690 11728
subst 11400 11411 11402 11568 11729
subst 11400 11402 5233 11408 11730
subst 11399 11392 5233 11731 11726
* 6794 1
= 11733 11273
= 1 11395
= 11395 1
* 256 300
* 11737 5233
* 679 302
* 11739 6794
* 1 6794
= 11740 11741
* 679 1
= 11743 3326
spec 66 256 1380
spec 11744 300 11745
refl 11738
law 11747
subst 11742 11737 5233 11746 11748
= 1 11740
* 11739 1
* 679 726
= 11751 11752
* 276 5
* 11754 1
* 276 59
= 11755 11756
all 11757
spec 86 256 1380
spec 11758 300 11759
spec 11753 5233 11760
subst 11750 11738 11393 11761 11748
subst 11736 11738 11214 11749 11762
refl 11393
law 11764
subst 11735 11393 11214 11763 11765
refl 11215
law 11767
subst 11734 11214 11393 11766 11768
subst 11397 5233 11392 11732 11769
* 11247 1
* 5801 11771
* 11398 11743
= 11772 11773
* 5847 59
* 276 1
* 303 11776
= 11775 11777
all 11778
* 4201 59
* 1049 70
= 11780 11781
all 11782
all 11783
spec 520 168 1380
spec 11784 256 11785
spec 11779 1916 11786
spec 11774 11256 11787
subst 11391 11394 11215 11770 11788
refl 11277
law 11790
subst 11390 11277 11215 11789 11791
refl 11271
law 11793
subst 11389 11215 11277 11792 11794
subst 11276 11279 11262 11387 11795
+ 11268 1
= 11269 11797
refl 11267
law 11799
subst 11798 11213 11216 1380 11800
subst 11270 11271 11262 11796 11801
+ 11249 1
* 6795 11803
+ 11268 11365
= 11804 11805
* 11237 8
+ 11238 11371
= 11807 11808
all 11809
spec 74 5234 1380
spec 11810 11257 11811
spec 11806 1 11812
subst 11265 11267 11262 11802 11813
mp 11263 11264 11814
intro 11815
mp 11255 11259 11816
intro 11817
mp 11246 1380 11818
intro 11819
gen 11820
mp 11219 11235 11821
intro 11822
dne 11823
mp 11212 1380 11824
intro 11825
gen 11826
mp 11112 11203 11827
intro 11828
dne 11829
mp 11109 1380 11830
intro 11831
gen 11832
mp 218 1380 11833
intro 11834
dne 11835
intro 11836
intro 11837
intro 11838
intro 11839
gen 11840
gen 11841
gen 11842
gen 11843
mp 562 11099 11844
intro 11845
* 3154 69
= 11847 1
* 112 83
* 112 69
* 127 11850
= 11851 1
* 112 9520
* 146 148
= 1 11854
spec 11470 70 11471
refl 516
law 11857
subst 11855 516 11853 11856 11858
= 11851 2661
= 11850 1
* 17 148
= 1 11862
= 11862 1
= 11862 70
refl 9520
law 11866
subst 11865 70 4814 10661 11867
subst 11864 11042 10905 11063 11868
subst 11863 9520 10905 11869 11867
* 17 64
= 11440 1
* 1 69
= 11449 59
refl 11873
law 11875
subst 11874 69 9227 10810 11876
* 4814 5
spec 10653 5 10654
* 70 5
= 11461 4814
refl 11880
law 11882
subst 11881 70 4814 10661 11883
= 1 11461
spec 10636 5 10666
subst 11885 11880 11871 11886 11883
subst 11872 11880 11878 11884 11887
subst 11872 11878 11873 11879 11888
subst 11872 11873 10905 11877 11889
= 11850 431
refl 83
law 11892
subst 11891 59 64 10629 11893
subst 11861 11871 10905 11890 11894
subst 11861 10905 9520 11870 11895
refl 11849
law 11897
subst 11860 83 9520 11896 11898
subst 11852 11853 516 11859 11899
spec 9916 59 9917
subst 11848 11849 516 11900 11901
gen 11902
gen 11903
gen 11904
gen 11905
mp 521 11846 11906
intro 11907
spec 503 1 1380
mp 365 11909 1380
* 168 1
* 17 10535
s 11912
= 11911 11913
imp 11914 89
all 11915
imp 11916 89
s 59
* 6 11918
= 11919 507
spec 11915 11918 1380
s 64
* 193 11922
* 1 1
* 1 11924
s 11925
= 11923 11926
subst 2615 5 193 1380 2623
* 6 5
s 11929
* 5480 11930
= 11931 1
+ 11924 11925
+ 11924 11933
+ 11924 11934
+ 1 11935
+ 1 11936
+ 1 11937
+ 51 11938
+ 51 11939
* 193 193
* 193 11941
s 11942
* 6 6
* 6 11944
s 11945
= 1 11946
= 11946 1
+ 11939 51
+ 505 506
+ 505 11950
+ 505 11951
+ 5 11952
+ 5 11953
+ 5 11954
+ 51 11955
+ 11956 51
= 11957 1
+ 11938 51
+ 51 11959
+ 11955 51
+ 51 11961
= 11962 229
= 11961 1
+ 51 11937
+ 1 11965
spec 10039 11937 10041
+ 11937 51
+ 1 11968
+ 11954 51
+ 5 11970
= 11971 8
= 11970 1
+ 51 11936
+ 1 11974
spec 10039 11936 10041
+ 11936 51
+ 1 11977
+ 11953 51
+ 5 11979
= 11980 8
= 11979 1
+ 51 11935
+ 1 11983
spec 10039 11935 10041
+ 11935 51
+ 1 11986
+ 11952 51
+ 5 11988
= 11989 8
= 11988 1
+ 51 11934
+ 11924 11992
+ 505 229
+ 505 1
+ 51 11995
= 11994 11996
+ 10535 8
+ 10535 1
+ 5 11999
= 11998 12000
all 12001
spec 34 11924 1380
spec 12002 51 12003
spec 11997 11934 12004
+ 11934 51
+ 11924 12006
+ 11951 51
+ 505 12008
= 12009 11995
= 12008 1
+ 51 11933
+ 11924 12012
spec 11997 11933 12004
+ 11933 51
+ 11924 12015
+ 11950 51
+ 505 12017
= 12018 11995
= 12017 1
+ 51 11925
+ 11924 12021
spec 11997 11925 12004
+ 11925 51
+ 11924 12024
+ 506 51
+ 505 12026
= 12027 11995
+ 506 1
+ 1 506
= 12029 12030
spec 15 11925 1380
spec 12031 51 12032
refl 12025
law 12034
subst 12028 12024 12021 12033 12035
+ 11950 1
+ 505 12029
= 12037 12038
+ 10535 5
+ 12040 1
= 12041 11998
all 12042
spec 23 11924 1380
spec 12043 11925 12044
spec 12039 51 12045
subst 12020 12025 12022 12036 12046
subst 12020 12022 12012 12023 12047
refl 12016
law 12049
subst 12019 12015 12012 12048 12050
+ 11951 1
+ 505 12037
= 12052 12053
spec 12043 11933 12044
spec 12054 51 12055
subst 12011 12016 12013 12051 12056
subst 12011 12013 11992 12014 12057
refl 12007
law 12059
subst 12010 12006 11992 12058 12060
+ 11952 1
+ 505 12052
= 12062 12063
spec 12043 11934 12044
spec 12064 51 12065
subst 11991 12007 11993 12061 12066
subst 11991 11993 11983 12005 12067
refl 11987
law 12069
subst 11990 11986 11983 12068 12070
+ 11953 1
+ 5 12062
= 12072 12073
spec 22 11935 8533
spec 12074 51 12075
subst 11982 11987 11984 12071 12076
subst 11982 11984 11974 11985 12077
refl 11978
law 12079
subst 11981 11977 11974 12078 12080
+ 11954 1
+ 5 12072
= 12082 12083
spec 22 11936 8533
spec 12084 51 12085
subst 11973 11978 11975 12081 12086
subst 11973 11975 11965 11976 12087
refl 11969
law 12089
subst 11972 11968 11965 12088 12090
+ 11955 1
+ 5 12082
= 12092 12093
spec 22 11937 8533
spec 12094 51 12095
subst 11964 11969 11966 12091 12096
subst 11964 11966 11939 11967 12097
refl 11960
law 12099
subst 11963 11959 11939 12098 12100
+ 11956 1
+ 51 12092
= 12102 12103
spec 10584 11938 10585
spec 12104 51 12105
subst 11958 11960 11940 12101 12106
s 11939
= 1 11957
+ 11939 0
s 12110
+ 11956 0
s 12112
= 12113 193
add0 11939
law 12115
refl 12111
law 12117
subst 12114 12110 11939 12116 12118
addS 11939 0
law 12120
subst 11958 12111 12108 12119 12121
refl 11949
law 12123
subst 12109 11949 12108 12122 12124
= 11946 193
= 11945 1
+ 1 11924
+ 1 12128
+ 51 12129
* 229 12130
+ 5 505
+ 5 12132
+ 51 12133
* 8748 12134
= 12135 1
+ 1 11934
+ 12130 12137
+ 5 11951
+ 12134 12139
= 12140 1
+ 12129 12137
+ 51 12142
+ 12133 12139
+ 51 12144
= 12145 229
= 12144 1
+ 12128 12137
+ 1 12148
+ 12132 12139
+ 5 12150
= 12151 8
= 12150 1
+ 11924 12137
+ 1 12154
+ 505 12139
+ 5 12156
= 12157 8
+ 505 8
+ 5 11995
= 12159 12160
spec 12002 1 12003
spec 12161 11934 12162
refl 12155
law 12164
subst 12158 12154 11936 12163 12165
+ 12132 1
= 12167 12160
spec 22 11924 8533
spec 12168 12137 12169
subst 12153 12155 11937 12166 12170
refl 12149
law 12172
subst 12152 12148 11937 12171 12173
+ 12133 1
+ 5 12167
= 12175 12176
spec 22 12128 8533
spec 12177 12137 12178
subst 12147 12149 11938 12174 12179
refl 12143
law 12181
subst 12146 12142 11938 12180 12182
+ 12134 1
+ 51 12175
= 12184 12185
spec 10584 12129 10585
spec 12186 12137 12187
subst 12141 12143 11939 12183 12188
* 51 12130
* 1 12130
+ 12190 12191
* 51 12134
* 5 12134
+ 12193 12194
= 12195 1
+ 12130 12191
+ 12134 12194
= 12198 12184
= 12194 1
* 1 12129
+ 52 12201
* 5 12133
+ 8584 12203
= 12204 1
+ 1 12201
+ 5 12203
= 12207 8
= 12203 1
* 1 12128
+ 11924 12210
* 5 12132
+ 505 12212
= 12213 11995
* 5 8
+ 505 59
= 12215 12216
spec 73 1 8637
spec 12217 11924 12218
refl 12211
law 12220
subst 12214 12210 11933 12219 12221
spec 12217 12128 12218
subst 12209 12211 11934 12222 12223
refl 12206
law 12225
subst 12208 12201 11934 12224 12226
+ 1 12203
= 12204 12228
refl 12202
law 12230
subst 12229 52 1 8645 12231
subst 12205 12206 12137 12227 12232
spec 8652 12129 8653
subst 12200 12202 12137 12233 12234
refl 12197
law 12236
subst 12199 12191 12137 12235 12237
+ 1 12194
= 12195 12239
= 12193 1
* 51 12129
+ 10709 12242
* 51 12133
+ 10709 12244
= 12245 1
+ 51 12242
+ 51 12244
= 12248 229
= 12244 1
* 51 12128
+ 55 12251
* 51 12132
+ 241 12253
= 12254 1
+ 1 12251
+ 5 12253
= 12257 8
= 12253 1
* 51 11924
+ 55 12260
* 51 505
+ 241 12262
= 12263 1
+ 1 12260
+ 5 12262
= 12266 8
spec 56 11924 1380
refl 12265
law 12269
subst 12267 12260 11924 12268 12270
+ 1 12262
= 12263 12272
refl 12261
law 12274
subst 12273 55 1 9134 12275
subst 12264 12265 12128 12271 12276
spec 10007 1 10008
spec 10006 11924 12278
subst 12259 12261 12128 12277 12279
refl 12256
law 12281
subst 12258 12251 12128 12280 12282
+ 1 12253
= 12254 12284
refl 12252
law 12286
subst 12285 55 1 9134 12287
subst 12255 12256 12129 12283 12288
spec 10006 12128 12278
subst 12250 12252 12129 12289 12290
refl 12247
law 12292
subst 12249 12242 12129 12291 12293
+ 1 12244
= 12245 12295
refl 12243
law 12297
subst 12296 10709 51 10724 12298
subst 12246 12247 12130 12294 12299
spec 10731 12129 10732
subst 12241 12243 12130 12300 12301
refl 12192
law 12303
subst 12240 12190 12130 12302 12304
subst 12196 12197 12138 12238 12305
spec 8752 1 8753
spec 8751 12130 12307
subst 12136 12192 12138 12306 12308
subst 12136 12138 11939 12189 12309
* 229 11941
* 8748 11944
= 12312 8749
= 11944 1
* 229 229
* 8748 8748
= 12316 1
+ 229 12128
spec 10583 12128 11169
* 1 229
+ 10729 12320
* 51 8748
* 5 8748
+ 12322 12323
= 12324 1
+ 229 12320
+ 8748 12323
= 12327 10582
= 12323 1
+ 52 11924
+ 8584 505
+ 1 505
= 12331 12332
refl 12330
law 12334
subst 12333 52 1 8645 12335
spec 8652 1 8653
subst 12329 12330 12128 12336 12337
refl 12326
law 12339
subst 12328 12320 12128 12338 12340
+ 1 12323
= 12324 12342
= 12322 1
+ 10709 241
= 12345 1
+ 51 55
+ 51 241
= 12348 229
refl 12347
law 12350
subst 12349 55 1 9134 12351
+ 1 241
= 12345 12353
refl 10730
law 12355
subst 12354 10709 51 10724 12356
subst 12346 12347 229 12352 12357
spec 10731 1 10732
subst 12344 10730 229 12358 12359
refl 12321
law 12361
subst 12343 10729 229 12360 12362
subst 12325 12326 12318 12341 12363
spec 8751 229 12307
subst 12317 12321 12318 12364 12365
subst 12317 12318 12130 12319 12366
* 229 193
* 8748 6
= 12369 8749
refl 12368
law 12371
subst 12370 193 229 11192 12372
* 1 6
= 11944 12374
refl 11941
law 12376
subst 12375 193 229 11192 12377
subst 12314 12368 12315 12373 12378
subst 12314 12315 12130 12367 12379
refl 12311
law 12381
subst 12313 11941 12130 12380 12382
* 1 11944
= 11945 12384
refl 11942
law 12386
subst 12385 193 229 11192 12387
subst 12127 12311 12131 12383 12388
subst 12127 12131 11939 12310 12389
refl 11943
law 12391
subst 12126 11942 11939 12390 12392
subst 11948 12108 11949 12125 12393
subst 11948 11949 11940 12107 12394
subst 11947 11943 11940 12395 12392
+ 51 229
+ 51 12128
* 12397 12398
+ 51 8748
+ 51 12132
* 12400 12401
= 12402 1
+ 1 12137
+ 51 12404
+ 12398 12405
+ 5 12139
+ 51 12407
+ 12401 12408
= 12409 1
+ 12128 12405
+ 51 12411
+ 12132 12408
+ 51 12413
= 12414 229
= 12413 1
+ 11924 12405
+ 1 12417
+ 505 12408
+ 5 12419
= 12420 8
= 12419 1
+ 11924 12404
+ 51 12423
+ 505 12407
+ 51 12425
= 12426 229
= 12425 1
spec 12161 12137 12162
subst 12428 12155 11937 12166 12429
refl 12424
law 12431
subst 12427 12423 11937 12430 12432
spec 11997 12404 12004
subst 12422 12424 11965 12433 12434
refl 12418
law 12436
subst 12421 12417 11965 12435 12437
spec 12168 12405 12169
subst 12416 12418 11966 12438 12439
subst 12416 11966 11939 11967 12440
refl 12412
law 12442
subst 12415 12411 11939 12441 12443
+ 12401 1
+ 51 12167
= 12445 12446
spec 10584 12128 10585
spec 12447 12405 12448
subst 12410 12412 11940 12444 12449
* 51 12398
* 229 12398
+ 12451 12452
* 51 12401
* 8748 12401
+ 12454 12455
= 12456 1
+ 12398 12452
+ 12401 12455
= 12459 12445
= 12455 1
+ 1 11933
+ 12398 12462
+ 5 11950
+ 12401 12464
= 12465 1
+ 12128 12462
+ 51 12467
+ 12132 12464
+ 51 12469
= 12470 229
= 12469 1
+ 11924 12462
+ 1 12473
+ 505 12464
+ 5 12475
= 12476 8
spec 12161 11933 12162
refl 12474
law 12479
subst 12477 12473 12137 12478 12480
spec 12168 12462 12169
subst 12472 12474 12404 12481 12482
refl 12468
law 12484
subst 12471 12467 12404 12483 12485
spec 12447 12462 12448
subst 12466 12468 12405 12486 12487
* 1 12398
+ 12451 12489
* 5 12401
+ 12454 12491
= 12492 1
+ 12398 12489
+ 12401 12491
= 12495 12445
= 12491 1
+ 52 12210
+ 8584 12212
= 12499 1
+ 1 12210
+ 5 12212
= 12502 8
refl 12501
law 12504
subst 12503 12210 11933 12219 12505
+ 1 12212
= 12499 12507
refl 12498
law 12509
subst 12508 52 1 8645 12510
subst 12500 12501 12462 12506 12511
spec 8652 12128 8653
subst 12497 12498 12462 12512 12513
refl 12494
law 12515
subst 12496 12489 12462 12514 12516
+ 1 12491
= 12492 12518
= 12454 1
+ 10709 12251
+ 10709 12253
= 12522 1
+ 51 12251
+ 51 12253
= 12525 229
refl 12524
law 12527
subst 12526 12251 12128 12280 12528
= 12522 12284
refl 12521
law 12531
subst 12530 10709 51 10724 12532
subst 12523 12524 12398 12529 12533
spec 10731 12128 10732
subst 12520 12521 12398 12534 12535
refl 12490
law 12537
subst 12519 12451 12398 12536 12538
subst 12493 12494 12463 12517 12539
spec 8751 12398 12307
subst 12461 12490 12463 12540 12541
subst 12461 12463 12405 12488 12542
refl 12458
law 12544
subst 12460 12452 12405 12543 12545
+ 1 12455
= 12456 12547
refl 12453
law 12549
subst 12548 12451 12398 12536 12550
subst 12457 12458 12406 12546 12551
* 12400 1
+ 55 8749
= 12553 12554
spec 8752 229 8753
spec 12555 12398 12556
subst 12403 12453 12406 12552 12557
subst 12403 12406 11940 12450 12558
* 193 1
s 12560
* 12397 12561
* 12400 11930
= 12563 12553
= 11930 1
+ 12128 51
+ 12132 51
= 12567 1
+ 51 11924
+ 1 12569
spec 10039 11924 10041
+ 11924 51
+ 1 12572
+ 505 51
+ 5 12574
= 12575 8
= 11995 12332
spec 15 11924 1380
spec 12577 51 12578
refl 12573
law 12580
subst 12576 12572 12569 12579 12581
spec 12168 51 12169
subst 12568 12573 12570 12582 12583
subst 12568 12570 12398 12571 12584
s 12128
= 1 12567
+ 12128 0
s 12588
+ 12132 0
s 12590
= 12591 193
add0 12128
law 12593
refl 12589
law 12595
subst 12592 12588 12128 12594 12596
addS 12128 0
law 12598
subst 12568 12589 12586 12597 12599
refl 12566
law 12601
subst 12587 12566 12586 12600 12602
= 11930 193
= 11929 1
* 229 1
* 8748 5
= 12607 1
+ 55 11924
+ 241 505
= 12610 12332
refl 12609
law 12612
subst 12611 55 1 9134 12613
spec 8751 1 12307
subst 12608 12609 12128 12614 12615
= 11929 64
refl 12560
law 12618
subst 12617 193 229 11192 12619
subst 12605 12606 12128 12616 12620
refl 12561
law 12622
subst 12604 12560 12128 12621 12623
subst 12565 12586 12566 12603 12624
subst 12565 12566 12398 12585 12625
refl 12562
law 12627
subst 12564 12561 12398 12626 12628
* 1 11930
= 11931 12630
s 193
= 5480 1
+ 229 51
+ 8748 51
= 12635 1
+ 51 11173
+ 51 11144
= 12638 229
refl 12637
law 12640
subst 12639 11173 229 11175 12641
spec 10583 51 11169
subst 12636 12637 12397 12642 12643
s 229
= 1 12635
+ 229 0
s 12647
+ 8748 0
s 12649
= 12650 193
add0 229
law 12652
refl 12648
law 12654
subst 12651 12647 229 12653 12655
addS 229 0
law 12657
subst 12636 12648 12645 12656 12658
refl 12634
law 12660
subst 12646 12634 12645 12659 12661
= 5480 193
refl 12632
law 12664
subst 12663 193 229 11192 12665
subst 12633 12645 12634 12662 12666
subst 12633 12634 12397 12644 12667
* 12632 12561
refl 12669
law 12670
subst 12631 12632 12397 12668 12671
subst 11932 12562 12399 12629 12672
subst 11932 12399 11940 12559 12673
subst 11932 11940 11943 12396 12674
subst 11927 193 5 11928 12675
mp 11920 11921 12676
intro 12677
mp 11917 1380 12678
intro 12679
gen 12680
mp 196 11910 12681
intro 12682
dne 12683
intro 12684
gen 12685
mp 513 11908 12686
intro 12687
spec 198 1 1380
mp 365 2476 1380
mp 2472 12690 2486
intro 12691
mp 192 12689 12692
intro 12693
gen 12694
mp 504 12688 12695
intro 12696
imp 491 89
all 12698
= 7184 17
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 771 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
* 193 5
spec 481 12710 1380
spec 12709 17 12711
imp 779 89
all 12713
imp 12714 89
spec 12713 1 1380
imp 7191 779
* 542 1
+ 12718 5
= 12719 256
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 4948 12724
imp 12725 89
imp 12726 4957
all 12727
= 484 679
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 266 12733
imp 12734 89
= 679 268
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 266 12740
imp 12741 89
imp 12735 12742
all 12743
all 12744
spec 495 112 1380
spec 12745 17 12746
spec 12728 5 12747
spec 12717 1 12748
mp 491 12749 1380
mp 275 12716 12750
intro 12751
mp 12715 1380 12752
intro 12753
gen 12754
mp 12699 12712 12755
intro 12756
dne 12757
gen 12758
gen 12759
gen 12760
mp 502 12697 12761
intro 12762
mp 490 1380 7330
intro 12764
dne 12765
mp 266 1380 12766
mp 488 1380 1380
intro 12768
intro 12769
mp 490 1380 12770
intro 12771
dne 12772
spec 625 1 1380
= 385 1
= 1 7343
subst 12776 484 127 1380 7354
subst 12775 484 268 7355 12777
mp 269 12774 12778
intro 12779
mp 627 1380 12780
intro 12781
gen 12782
mp 487 12773 12783
intro 12784
dne 12785
mp 272 12767 12786
intro 12787
intro 12788
gen 12789
gen 12790
gen 12791
gen 12792
mp 496 12763 12793
intro 12794
= 470 168
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 468 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 480 12805
all 12806
= 7 168
imp 12808 89
all 12809
imp 12810 89
+ 11911 5
= 12812 0
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12811 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
ind 480
+ 58 0
= 12824 0
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 421 12829
imp 12830 89
spec 12820 0 1380
mp 421 1380 11114
* 193 0
+ 12834 0
= 12835 0
spec 12826 0 1380
* 6 0
+ 12838 0
= 12839 1
mul0 193
law 12841
add0 12834
law 12843
subst 12840 12834 0 12842 12844
mp 12836 12837 12845
intro 12846
mp 12828 12833 12847
intro 12848
mp 12831 12832 12849
intro 12850
mp 12822 12823 12851
+ 726 5
= 12853 300
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 10206 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
mp 474 1380 1380
intro 12864
intro 12865
mp 476 1380 12866
intro 12867
dne 12868
+ 7392 5
= 12870 302
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
imp 10293 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
= 6 300
imp 12881 89
= 5172 302
imp 12883 89
all 12884
imp 12885 89
+ 726 168
= 12887 300
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12886 12892
imp 12893 89
spec 12878 6 1380
imp 11143 89
= 5177 5
imp 12897 89
all 12898
imp 12899 89
imp 12896 12900
imp 4398 12901
spec 210 6 1380
spec 12902 300 12903
mp 6525 12904 1380
mp 12882 12905 1380
mp 12886 1380 12906
+ 469 6
= 12908 168
spec 12889 1 1380
+ 303 168
= 12911 1
s 470
s 7376
= 12914 193
refl 12913
law 12916
subst 12915 470 17 1380 12917
addS 469 5
law 12919
subst 12912 12913 168 12918 12920
mp 12909 12910 12921
intro 12922
mp 12891 12907 12923
intro 12924
mp 12894 12895 12925
intro 12926
mp 12880 1380 12927
intro 12928
+ 726 0
= 12930 300
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 8109 12935
imp 12936 89
spec 12878 0 1380
spec 421 112 1380
mp 8109 1380 12939
* 300 193
+ 12941 0
= 12942 168
spec 12932 193 1380
+ 7815 0
= 12945 1
+ 469 300
= 7660 1
+ 64 1
+ 64 168
= 12949 12950
= 1 302
= 1 168
refl 6
law 12954
subst 12953 6 300 1380 12955
refl 300
law 12957
subst 12952 300 6 12956 12958
+ 58 6
refl 12960
law 12961
subst 12951 6 300 12959 12962
subst 12948 12908 168 12921 12963
mulS 300 1
law 12965
add0 12941
law 12967
subst 12946 12941 12947 12966 12968
subst 12946 12947 168 12964 12969
mp 12943 12944 12970
intro 12971
mp 12934 12940 12972
intro 12973
mp 12937 12938 12974
intro 12975
mp 12880 1380 12976
intro 12977
mp 12882 12929 12978
intro 12979
dne 12980
mp 12880 1380 12981
intro 12982
gen 12983
mp 473 12869 12984
intro 12985
dne 12986
intro 12987
mp 476 1380 7550
intro 12989
dne 12990
mp 468 12988 12991
mp 12863 1380 12992
intro 12993
gen 12994
mp 479 1380 12995
intro 12996
dne 12997
intro 12998
gen 12999
mp 12807 12852 13000
gen 13001
mp 482 12795 13002
intro 13003
= 8 300
imp 13005 89
all 13006
imp 13007 89
imp 13008 450
imp 365 13009
all 13010
imp 13011 454
imp 13012 89
imp 13013 89
imp 365 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 462 13019
all 13020
imp 1365 450
imp 365 13022
all 13023
imp 13024 200
imp 13025 89
imp 13026 89
imp 365 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
ind 462
= 59 168
imp 13034 89
all 13035
imp 13036 89
imp 1365 13037
imp 365 13038
all 13039
imp 102 89
imp 13040 13041
imp 13042 89
imp 13043 89
imp 421 13044
imp 13045 89
spec 13030 193 1380
= 229 0
imp 13048 89
all 13049
imp 13050 89
spec 181 0 1380
spec 2259 1 2260
spec 2258 0 13053
mp 365 13054 1380
mp 1365 13055 1380
mp 13051 13052 13056
intro 13057
dne 13058
intro 13059
intro 13060
gen 13061
mp 13040 1380 13062
mp 102 13063 7166
intro 13064
mp 13043 12833 13065
intro 13066
mp 13046 13047 13067
intro 13068
mp 13032 13033 13069
= 8 302
imp 13071 89
all 13072
imp 13073 89
imp 13074 450
imp 365 13075
all 13076
imp 790 89
imp 13077 13078
imp 13079 89
imp 13080 89
imp 365 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
* 5 168
= 229 13087
imp 13088 89
all 13089
imp 13090 89
* 17 300
= 59 13092
imp 13093 89
all 13094
imp 13095 89
imp 13008 13096
imp 365 13097
all 13098
= 113 13087
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13099 13104
imp 13105 89
imp 13106 89
imp 13091 13107
imp 13108 89
spec 13084 12374 1380
= 229 168
imp 13111 89
all 13112
imp 13113 89
spec 428 6 2625
mp 365 13115 1380
spec 421 5 1380
mp 13114 13116 13117
mp 13091 1380 13118
imp 12953 89
= 70 112
imp 13121 89
all 13122
imp 13123 89
= 70 148
imp 13125 89
all 13126
imp 13127 89
imp 13124 13128
spec 442 1 1380
spec 441 5 13130
spec 13129 168 13131
imp 529 577
imp 365 13133
spec 13134 1 1380
mp 365 13135 1380
spec 444 17 10417
spec 209 168 10415
mp 13008 13138 1380
mp 13120 13139 1380
mp 468 13137 13140
mp 333 13136 13141
mp 450 13132 13142
mp 13096 1380 13143
intro 13144
= 64 13087
spec 13094 5 1380
= 4814 13092
subst 1881 1 168 1380 2000
* 1 300
= 469 13150
spec 66 168 1380
spec 13151 5 13152
subst 13148 168 1 13149 13153
mp 13146 13147 13154
intro 13155
mp 13096 1380 13156
intro 13157
mp 13120 13145 13158
intro 13159
dne 13160
intro 13161
intro 13162
gen 13163
mp 13099 1380 13164
= 8 13087
imp 13166 89
all 13167
imp 13168 89
spec 6314 1 6315
spec 2060 12374 13170
mp 121 13171 1380
spec 371 1 1380
spec 370 6 13173
mp 13114 13174 13117
mp 13169 13172 13175
mp 13103 13165 13176
intro 13177
mp 13106 13119 13178
intro 13179
mp 13109 13110 13180
intro 13181
intro 13182
mp 121 1380 1380
intro 13184
intro 13185
mp 455 1380 13186
intro 13187
dne 13188
mp 121 13183 13189
intro 13190
mp 453 1380 1380
intro 13192
intro 13193
mp 455 1380 13194
intro 13195
dne 13196
mp 453 13191 13197
intro 13198
mp 456 1380 1380
intro 13200
intro 13201
mp 458 1380 13202
intro 13203
dne 13204
mp 456 13199 13205
intro 13206
mp 458 1380 6482
intro 13208
dne 13209
mp 365 13207 13210
intro 13211
mp 459 13212 1380
mp 13086 1380 13213
intro 13214
gen 13215
mp 461 1380 13216
intro 13217
dne 13218
intro 13219
gen 13220
mp 13021 13070 13221
gen 13222
mp 464 13004 13223
intro 13224
+ 3530 1
= 13226 11144
imp 13227 89
all 13228
imp 13229 89
= 3585 18
imp 13231 89
all 13232
imp 13233 89
imp 13234 2058
all 13235
spec 166 5 1380
spec 13236 1 13237
spec 164 51 13238
= 169 11144
imp 13240 89
all 13241
imp 13242 89
= 13226 168
imp 13244 89
all 13245
imp 13246 89
+ 3535 1
= 13248 300
imp 13249 89
all 13250
imp 13251 89
= 13248 5
imp 13253 89
all 13254
imp 13255 89
imp 4398 13256
imp 13252 13257
+ 3572 1
= 13259 17
imp 13260 89
all 13261
imp 13262 89
= 13259 5
imp 13264 89
all 13265
imp 13266 89
imp 108 13267
imp 13263 13268
all 13269
spec 125 11144 1380
spec 13270 6 13271
spec 13258 11173 13272
= 11144 6
imp 11147 13256
spec 110 11144 1380
spec 13275 6 13276
subst 12953 6 8748 11162 12955
subst 11147 8748 6 13278 11145
mp 13274 13277 13279
mp 13247 13273 13280
= 7 11144
imp 13282 89
all 13283
imp 13284 89
= 301 168
imp 13286 89
all 13287
imp 13288 89
imp 186 4398
imp 13289 13290
spec 4407 193 4408
spec 13291 11173 13292
mp 173 13293 1380
= 193 11173
imp 11172 186
spec 110 193 1380
spec 13296 11173 13297
subst 11176 11173 229 11175 11190
subst 11172 229 11173 13299 11192
mp 13295 13298 13300
mp 13285 13294 13301
mp 13243 13281 13302
mp 13230 13239 13303
intro 13304
gen 13305
gen 13306
mp 446 13225 13307
intro 13308
= 2661 514
imp 13310 89
all 13311
imp 13312 89
* 112 64
= 13314 69
spec 13311 64 1380
* 127 9227
= 13317 1
* 431 5
* 2736 17
= 13320 4814
refl 13319
law 13322
subst 13321 431 17 1380 13323
= 1 13320
spec 3446 5 3453
subst 13325 13319 13314 13326 13323
subst 13318 13319 69 13324 13327
mp 13315 13316 13328
intro 13329
mp 13313 1380 13330
intro 13331
gen 13332
mp 434 1380 13333
intro 13334
dne 13335
intro 13336
gen 13337
gen 13338
gen 13339
mp 443 13309 13340
intro 13341
+ 10709 1
= 13343 69
imp 13344 89
all 13345
imp 13346 89
= 229 10709
imp 13348 89
all 13349
imp 13350 89
= 13343 5
imp 13352 89
all 13353
imp 13354 89
imp 13355 365
imp 13351 13356
spec 2259 10709 2260
spec 13357 59 13358
= 51 10709
= 51 1
imp 13361 365
spec 110 51 1380
spec 13362 10709 13363
= 1 10709
refl 10709
law 13366
subst 13365 10709 51 10724 13367
mp 13360 13364 13368
mp 13351 13359 13369
= 13343 148
imp 13371 89
all 13372
imp 13373 89
imp 365 13374
imp 654 13375
= 8120 2736
imp 13377 89
all 13378
imp 13379 89
imp 108 13380
imp 525 13381
all 13382
spec 8135 5 8136
spec 13383 51 13384
spec 13376 1 13385
mp 233 13386 1380
mp 365 13387 1380
mp 13347 13370 13388
intro 13389
intro 13390
gen 13391
gen 13392
mp 430 13342 13393
intro 13394
imp 97 421
spec 175 0 1380
spec 13396 1 13397
mp 97 13398 2036
gen 13399
mp 422 13395 13400
intro 13401
= 51 248
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 246 13407
imp 13408 89
= 51 268
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 266 13414
imp 13415 89
s 334
+ 13417 1
= 13418 282
imp 13419 89
all 13420
imp 13421 89
+ 287 334
= 51 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13422 13428
imp 13429 89
imp 13416 13430
imp 384 13431
all 13432
all 13433
imp 13409 89
imp 13434 13435
imp 13436 89
imp 13437 89
imp 13409 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
spec 414 51 1380
s 10709
= 224 13445
imp 13446 89
all 13447
imp 13448 89
* 1 13445
+ 13450 51
= 51 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13449 13456
imp 13457 89
* 168 51
s 13459
= 7 13460
imp 13461 89
all 13462
imp 13463 89
* 1 13460
+ 13465 5
= 51 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13464 13471
imp 13472 89
s 9203
+ 13474 1
* 280 51
s 13476
= 13475 13477
imp 13478 89
all 13479
imp 13480 89
* 1 13477
+ 13482 9203
= 51 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13481 13488
imp 13489 89
imp 13473 13490
imp 384 13491
all 13492
all 13493
imp 13458 89
imp 13494 13495
imp 13496 89
imp 13497 89
imp 13458 13498
imp 13499 89
spec 13441 51 1380
+ 223 0
= 13502 13445
spec 13447 0 1380
= 13502 1
+ 51 51
= 1 13445
= 13445 1
= 1 13506
= 13506 1
+ 51 0
s 13511
= 13512 193
add0 51
law 13514
refl 13512
law 13516
subst 13513 13511 51 13515 13517
addS 51 0
law 13519
subst 13510 13512 223 13518 13520
refl 13506
law 13522
subst 13509 13506 223 13521 13523
= 13445 193
refl 13445
law 13526
subst 13525 10709 51 10724 13527
subst 13508 223 13506 13524 13528
subst 13507 13445 13506 13529 13527
+ 13506 0
add0 13506
law 13532
= 13502 11178
refl 13502
law 13535
subst 13534 223 13506 13524 13536
subst 13505 13531 13506 13533 13537
subst 13505 13506 13445 13530 13538
mp 13503 13504 13539
intro 13540
mp 13449 1380 13541
* 0 13445
+ 13543 51
= 51 13544
spec 13453 0 1380
= 1 13544
= 13544 1
+ 0 51
spec 3 51 1380
= 13544 11173
= 13543 1
* 0 13506
spec 49 13506 1380
= 13543 48
refl 13543
law 13556
subst 13555 13445 13506 13529 13557
subst 13552 13553 0 13554 13558
refl 13544
law 13560
subst 13551 13543 0 13559 13561
subst 13548 13549 51 13550 13562
subst 13547 13544 51 13563 13561
mp 13545 13546 13564
intro 13565
mp 13455 13542 13566
intro 13567
mp 13458 1380 13568
mp 13494 1380 6581
mp 13458 13570 13568
intro 13571
mp 13497 13569 13572
intro 13573
mp 13500 13501 13574
intro 13575
mp 13443 13444 13576
intro 13577
gen 13578
mp 417 13402 13579
intro 13580
+ 148 1
= 13582 17
imp 13583 89
all 13584
imp 13585 89
= 113 148
imp 13587 89
all 13588
imp 13589 89
= 128 146
imp 13591 89
all 13592
imp 13593 89
= 147 5
imp 13595 89
all 13596
imp 13597 89
imp 13598 790
imp 13594 13599
spec 6314 70 6315
spec 13600 5 13601
= 128 2736
imp 13603 89
all 13604
imp 13605 89
imp 365 13606
spec 371 17 1380
spec 13607 1 13608
imp 2473 365
imp 97 13610
spec 210 0 1380
spec 13611 1 13612
mp 97 13613 2036
refl 0
law 13615
subst 191 0 1 1380 13616
mp 191 1380 13617
intro 13618
mp 2473 13614 13619
mp 365 13609 13620
mp 13590 13602 13621
= 148 1
imp 13623 13598
spec 110 70 1380
spec 13624 5 13625
mp 373 13626 1380
mp 13586 13622 13627
intro 13628
* 17 0
mul0 17
law 13631
= 148 431
refl 70
law 13634
subst 13633 1 0 1380 13635
subst 13623 13630 0 13632 13636
= 1 148
subst 13638 70 5 1380 13635
subst 3890 70 0 13637 13639
mp 239 1380 13640
intro 13641
mp 192 13629 13642
mp 117 1380 13643
intro 13644
gen 13645
mp 375 1380 13646
intro 13647
dne 13648
intro 13649
intro 13650
gen 13651
gen 13652
mp 380 13581 13653
intro 13654
+ 8587 1
= 13656 69
imp 13657 89
all 13658
imp 13659 89
= 25 8587
imp 13661 89
all 13662
imp 13663 89
= 113 9408
imp 13665 89
all 13666
imp 13667 89
+ 9408 1
= 13669 5
imp 13670 89
all 13671
imp 13672 89
imp 13673 121
imp 13668 13674
spec 2061 8584 2062
spec 13675 59 13676
= 5 8584
imp 3890 121
spec 110 5 1380
spec 13679 8584 13680
= 1 8587
refl 8584
law 13683
subst 13682 8584 5 3233 13684
mp 13678 13681 13685
mp 13664 13677 13686
= 13669 148
imp 13688 89
all 13689
imp 13690 89
imp 365 13691
imp 10228 13692
= 147 2736
imp 13694 89
all 13695
imp 13696 89
imp 108 13697
imp 8101 13698
all 13699
= 1273 112
imp 13701 89
all 13702
imp 13703 89
* 385 17
+ 13705 1
= 13706 148
imp 13707 89
all 13708
imp 13709 89
imp 108 13710
imp 13704 13711
all 13712
all 13713
spec 157 5 1380
spec 13714 5 13715
spec 13700 51 13716
spec 13693 1 13717
mp 6517 13718 6519
mp 365 13719 1380
mp 13660 13687 13720
intro 13721
gen 13722
gen 13723
mp 372 13655 13724
intro 13725
mp 352 1380 1380
intro 13727
intro 13728
mp 354 1380 13729
intro 13730
dne 13731
mp 349 1380 1380
intro 13733
intro 13734
mp 351 13732 13735
intro 13736
dne 13737
mp 228 13738 1380
mp 233 13739 1380
intro 13740
intro 13741
intro 13742
gen 13743
gen 13744
gen 13745
mp 361 13726 13746
intro 13747
imp 1881 89
spec 209 5 10415
imp 454 333
spec 206 5 1380
spec 13751 1 13752
mp 200 13753 1380
mp 204 13750 13754
spec 13679 1 13680
subst 1881 1 5 1380 2000
mp 104 13756 13757
mp 108 1380 13758
intro 13759
mp 13749 13755 13760
intro 13761
gen 13762
gen 13763
mp 222 13748 13764
intro 13765
spec 4407 1 4408
spec 10183 5 13767
spec 5461 1 5462
mp 108 13769 1380
mp 187 13770 1380
mp 186 13768 13771
mp 204 13772 1380
mp 6562 6563 13773
intro 13774
dne 13775
intro 13776
intro 13777
gen 13778
gen 13779
mp 215 13766 13780
intro 13781
mp 192 12689 1380
= 718 112
imp 13784 89
all 13785
imp 13786 89
spec 13785 1 1380
+ 302 5
= 13789 1
= 1 133
refl 135
law 13792
subst 13791 135 17 1380 13793
subst 4090 17 135 13794 4098
= 13789 128
+ 51 3531
+ 112 193
+ 127 6
= 1 13799
= 13799 1
+ 127 8748
= 13802 1
+ 51 3584
= 13804 229
spec 8978 1 8979
refl 3563
law 13807
subst 13805 113 3531 13806 13808
+ 127 229
+ 51 128
= 13810 13811
spec 8990 51 8991
spec 13812 1 13813
subst 13803 3563 13797 13809 13814
= 13799 128
refl 13798
law 13817
subst 13816 193 229 11192 13818
subst 13801 3562 13797 13815 13819
subst 13800 13798 13797 13820 13818
+ 3504 1
+ 3560 5
= 13823 1
+ 3560 1
= 13825 13811
spec 10584 112 10585
spec 13826 1 13827
subst 13824 3563 13797 13809 13828
= 13789 13
refl 301
law 13831
subst 13830 300 3504 9582 13832
subst 13790 13822 13797 13829 13833
subst 13790 13797 13798 13821 13834
subst 13796 193 5 11928 13835
subst 13790 135 17 13795 13836
mp 10178 13788 13837
intro 13838
mp 13787 1380 13839
intro 13840
gen 13841
mp 196 13783 13842
intro 13843
dne 13844
mp 10181 1380 13845
intro 13846
= 112 113
subst 13848 0 1 2486 3272
subst 4690 25 5 1380 13849
mp 37 1380 13850
intro 13851
dne 13852
mp 10181 1380 13853
intro 13854
mp 192 13847 13855
intro 13856
dne 13857
mp 10181 1380 13858
intro 13859
gen 13860
mp 107 1380 13861
intro 13862
dne 13863
intro 13864
intro 13865
gen 13866
gen 13867
mp 211 13782 13868
intro 13869
imp 186 89
= 8 168
imp 13872 89
all 13873
imp 13874 89
imp 13871 13875
all 13876
imp 206 13877
all 13878
imp 97 89
imp 13880 1365
all 13881
ind 206
mp 97 1380 2036
intro 13884
dne 13885
intro 13886
gen 13887
mp 13882 13883 13888
= 25 300
imp 13890 89
all 13891
imp 13892 89
spec 175 1 1380
spec 174 17 13894
imp 13078 529
spec 13896 1 1380
= 718 6
imp 13898 89
all 13899
imp 13900 89
imp 790 13901
spec 175 17 1380
spec 13902 1 13903
mp 121 13904 1380
subst 1391 193 5 11928 13905
mp 10181 1380 13906
intro 13907
mp 454 13897 13908
mp 333 13895 13909
subst 13074 193 5 11928 13910
mp 13893 1380 13911
intro 13912
gen 13913
mp 196 13783 13914
intro 13915
dne 13916
mp 13875 1380 13917
intro 13918
spec 97 6 1380
subst 13008 0 1 2486 13920
mp 13875 1380 13921
intro 13922
mp 192 13919 13923
intro 13924
dne 13925
intro 13926
gen 13927
intro 13928
gen 13929
mp 13879 13889 13930
mp 207 13870 13931
intro 13932
= 193 0
imp 13934 89
= 6 193
imp 13936 89
all 13937
imp 13938 89
imp 13935 13939
imp 198 13940
all 13941
= 0 0
imp 13943 89
= 0 193
imp 13945 89
all 13946
imp 13947 89
imp 13944 13948
ind 198
mp 13943 1380 13616
intro 13951
dne 13952
intro 13953
mp 13949 13950 13954
= 193 193
spec 13937 1 1380
refl 193
law 13958
mp 13956 13957 13959
intro 13960
intro 13961
intro 13962
gen 13963
mp 13942 13955 13964
mp 199 13933 13965
intro 13966
mp 186 13768 1380
spec 110 1 1380
spec 109 5 13969
subst 2615 5 1 1380 2623
mp 1881 13970 13971
mp 204 13968 13972
mp 6562 6563 13973
intro 13974
intro 13975
gen 13976
gen 13977
mp 190 13967 13978
intro 13979
nz 1
law 13981
+ 5 193
= 13983 11148
+ 1 6
= 13985 11178
= 6 0
imp 13986 13987
+ 1 168
= 13989 13
= 168 5
imp 13990 13991
all 13992
spec 46 193 1380
spec 13993 0 13994
spec 13988 5 13995
+ 17 6
= 13997 1
= 1 3265
refl 11148
law 14000
subst 13999 11148 5 11152 14001
subst 11128 5 11148 14002 1380
+ 17 8748
= 14004 1
+ 17 229
= 14006 11137
spec 8832 51 8833
spec 14007 1 14008
subst 14005 10038 11125 11135 14009
= 13997 25
refl 13983
law 14012
subst 14011 193 229 11192 14013
subst 13998 10037 11125 14010 14014
subst 13998 11125 7 11167 14015
subst 13998 7 11148 14003 14016
mp 13984 13996 14017
mp 13934 13982 14018
mp 89 1380 14019
intro 14020
gen 14021
mp 179 1380 14022
intro 14023
dne 14024
intro 14025
gen 14026
mp 182 13980 14027
intro 14028
spec 13287 1 1380
+ 300 5
= 14031 193
= 1 135
refl 25
law 14034
subst 14033 25 5 1380 14035
subst 2615 5 25 14036 2623
= 14031 1
+ 51 42
s 25
s 135
= 1 14041
= 14041 1
+ 42 51
+ 5 112
+ 14045 51
= 14046 1
+ 1 3502
spec 10039 17 10041
+ 1 3530
+ 5 3535
= 14051 8
refl 14050
law 14053
subst 14052 3530 3502 3534 14054
+ 14045 1
= 14056 8830
spec 22 17 8533
spec 14057 51 14058
subst 14047 14050 14048 14055 14059
subst 14047 14048 14039 14049 14060
s 42
= 1 14046
+ 42 0
s 14064
+ 14045 0
s 14066
= 14067 193
add0 42
law 14069
refl 14065
law 14071
subst 14068 14064 42 14070 14072
addS 42 0
law 14074
subst 14047 14065 14062 14073 14075
refl 14044
law 14077
subst 14063 14044 14062 14076 14078
= 14041 193
spec 3532 1 3533
refl 14040
law 14082
subst 14080 25 42 14081 14083
subst 14043 14062 14044 14079 14084
subst 14043 14044 14039 14061 14085
subst 14042 14040 14039 14086 14083
+ 3504 5
= 14088 1
+ 51 135
= 14090 229
refl 11137
law 14092
subst 14091 25 42 14081 14093
= 13822 3563
spec 10584 17 10585
spec 14095 1 14096
subst 14089 11137 14039 14094 14097
= 14031 13
refl 169
law 14100
subst 14099 168 3502 3550 14101
subst 14038 11136 14039 14098 14102
subst 14038 14039 14040 14087 14103
subst 14032 25 5 14037 14104
mp 170 14030 14105
intro 14106
mp 13289 1380 14107
intro 14108
gen 14109
mp 107 1380 14110
intro 14111
dne 14112
intro 14113
gen 14114
gen 14115
mp 176 14029 14116
intro 14117
spec 130 1 1380
+ 113 5
= 14120 18
= 3585 113
= 3584 112
imp 14122 14123
= 6017 8
= 6016 5
imp 14125 14126
all 14127
spec 40 113 1380
spec 14128 17 14129
spec 14124 5 14130
+ 3584 17
= 14132 1
+ 1 14045
+ 133 5
= 1 14135
= 14135 1
+ 3497 5
= 14138 1
+ 5 3531
spec 32 112 8848
+ 17 3584
= 14142 25
refl 8830
law 14144
subst 14143 113 3531 13806 14145
+ 3497 1
+ 17 128
= 14147 14148
spec 8490 112 8491
spec 14149 1 14150
subst 14139 8830 14140 14146 14151
subst 14139 14140 14134 14141 14152
= 14135 13
spec 8978 5 8979
refl 159
law 14156
subst 14154 135 14045 14155 14157
subst 14137 14056 14134 14153 14158
subst 14136 159 14134 14159 14157
+ 3531 5
+ 5 127
+ 14162 17
= 14163 1
+ 1 135
+ 5 133
= 14166 8
refl 14165
law 14168
subst 14167 135 14045 14155 14169
+ 14162 1
= 14171 3566
spec 22 112 8533
spec 14172 5 14173
subst 14164 14165 14134 14170 14174
= 14132 42
refl 14120
law 14177
subst 14176 113 3531 13806 14178
subst 14133 14161 14134 14175 14179
subst 14133 14134 159 14160 14180
subst 14133 159 18 1380 14181
mp 14121 14131 14182
mp 114 14119 14183
intro 14184
mp 132 1380 14185
intro 14186
gen 14187
mp 162 1380 14188
intro 14189
dne 14190
intro 14191
gen 14192
gen 14193
gen 14194
mp 167 14118 14195
intro 14196
+ 1156 1
= 14198 146
imp 14199 89
all 14200
imp 14201 89
+ 3348 1
= 14203 1156
imp 14204 89
all 14205
imp 14206 89
+ 9203 2661
+ 1156 14208
= 14209 146
spec 14205 14208 1380
+ 4983 64
+ 3348 14212
= 14213 1076
= 1 8377
refl 636
law 14216
subst 14215 636 127 1380 14217
subst 7345 127 636 14218 7347
* 8377 5
+ 4983 14220
+ 3348 14221
* 8377 1
= 14222 14223
= 1 3584
refl 113
law 14226
subst 14225 113 17 1380 14227
subst 4090 17 113 14228 4098
= 14222 1
+ 9203 931
+ 2601 14231
+ 64 14232
* 636 113
* 8377 3584
= 1 14235
= 14235 1
+ 5 385
* 14238 3531
+ 17 256
* 14240 14162
= 14241 1
+ 64 9203
+ 2601 931
+ 14243 14244
+ 9227 4983
+ 971 4891
+ 14246 14247
= 14248 1
+ 9203 14244
+ 64 14250
+ 4983 14247
+ 9227 14252
= 14253 9245
+ 4983 8460
+ 971 10569
= 14255 14256
spec 11599 2601 11600
spec 14257 931 14258
refl 14251
law 14260
subst 14254 14250 14232 14259 14261
+ 14246 1
+ 9227 10569
= 14263 14264
spec 9355 9203 9356
spec 14265 14244 14266
subst 14249 14251 14233 14262 14267
* 5 3531
* 385 3531
+ 14269 14270
* 17 14162
* 256 14162
+ 14272 14273
= 14274 1
+ 14243 14270
+ 14246 14273
= 14277 14263
= 14273 1
+ 2666 1156
+ 9055 3348
= 14281 1
+ 2601 1156
+ 971 3348
= 14284 8460
spec 9062 112 9063
refl 14283
law 14287
subst 14285 1156 931 14286 14288
+ 1 3348
= 14281 14290
refl 14280
law 14292
subst 14291 2666 2601 9064 14293
subst 14282 14283 14244 14289 14294
* 256 8
+ 9055 9061
= 14296 14297
* 679 8
* 679 5
+ 14300 11743
= 14299 14301
all 14302
spec 74 385 1380
spec 14303 1 14304
spec 14298 112 14305
subst 14279 14280 14244 14295 14306
refl 14276
law 14308
subst 14278 14270 14244 14307 14309
+ 1 14273
= 14274 14311
= 14272 1
+ 59 9203
+ 69 4983
= 14315 11436
refl 14314
law 14317
subst 14316 59 64 10629 14318
spec 8601 1 8602
spec 72 112 14320
subst 14313 14314 14243 14319 14321
refl 14271
law 14323
subst 14312 14269 14243 14322 14324
subst 14275 14276 14245 14310 14325
* 14240 1
+ 70 9061
= 14327 14328
* 135 1
+ 431 59
= 14330 14331
all 14332
spec 80 5 1380
spec 14333 385 14334
spec 14329 3531 14335
subst 14242 14271 14245 14326 14336
subst 14242 14245 14233 14268 14337
* 14238 113
* 14240 3584
= 14340 14327
refl 14339
law 14342
subst 14341 113 3531 13806 14343
* 1 3584
= 14235 14345
spec 8693 5 8694
refl 14234
law 14348
subst 14346 636 14238 14347 14349
subst 14237 14339 14239 14344 14350
subst 14237 14239 14233 14338 14351
subst 14236 14234 14233 14352 14349
+ 2601 9203
+ 64 14354
+ 931 14355
+ 971 4983
+ 9227 14357
+ 4891 14358
= 14359 1
+ 931 14354
+ 64 14361
+ 4891 14357
+ 9227 14363
= 14364 9245
= 14363 1
+ 931 9203
+ 2601 14367
+ 4891 4983
+ 971 14369
= 14370 8460
+ 4891 1
+ 1 4891
= 14372 14373
spec 15 931 1380
spec 14374 9203 14375
refl 14368
law 14377
subst 14371 14367 14231 14376 14378
+ 4891 8460
+ 971 14372
= 14380 14381
+ 4918 8
+ 4918 1
+ 5 14384
= 14383 14385
all 14386
spec 34 931 1380
spec 14387 2601 14388
spec 14382 9203 14389
subst 14366 14368 14232 14379 14390
refl 14362
law 14392
subst 14365 14361 14232 14391 14393
+ 4891 9245
+ 9227 14372
= 14395 14396
spec 14387 64 14388
spec 14397 14354 14398
subst 14360 14362 14233 14394 14399
* 636 1
+ 9203 14401
+ 931 14402
+ 4891 14221
= 14404 14372
= 14221 1
+ 64 2601
+ 9203 14407
+ 9227 971
+ 4983 14409
= 14410 1
+ 9203 2601
+ 64 14412
+ 4983 971
+ 9227 14414
= 14415 9245
spec 11437 2601 11438
refl 14413
law 14418
subst 14416 14412 14354 14417 14419
+ 4983 9245
= 14421 14264
spec 11599 64 11600
spec 14422 2601 14423
subst 14411 14413 14355 14420 14424
= 14221 10569
= 14220 1
* 14238 1
* 14240 5
= 14429 1
+ 59 2666
+ 69 9055
= 14432 1
+ 64 2666
+ 9227 9055
= 14435 9245
refl 14434
law 14437
subst 14436 2666 2601 9064 14438
= 14432 9068
refl 14431
law 14441
subst 14440 59 64 10629 14442
subst 14433 14434 14407 14439 14443
spec 14329 1 14335
subst 14430 14431 14407 14444 14445
= 14220 64
refl 14401
law 14448
subst 14447 636 14238 14347 14449
subst 14427 14428 14407 14446 14450
refl 14402
law 14452
subst 14426 14401 14407 14451 14453
subst 14406 14408 14355 14425 14454
refl 14403
law 14456
subst 14405 14402 14355 14455 14457
+ 1 14221
= 14222 14459
+ 1156 14402
refl 14461
law 14462
subst 14460 1156 931 14286 14463
subst 14230 14403 14356 14458 14464
subst 14230 14356 14233 14400 14465
subst 14230 14233 14234 14353 14466
subst 14224 113 17 14229 14467
subst 14214 636 127 14219 14468
mp 14210 14211 14469
intro 14470
mp 14207 1380 14471
intro 14472
gen 14473
mp 116 1380 14474
intro 14475
dne 14476
mp 14202 1380 14477
intro 14478
gen 14479
mp 131 1380 14480
intro 14481
dne 14482
intro 14483
intro 14484
gen 14485
gen 14486
gen 14487
gen 14488
mp 158 14197 14489
intro 14490
+ 3494 1
= 14492 133
imp 14493 89
all 14494
imp 14495 89
+ 1159 1
= 14497 3494
imp 14498 89
all 14499
imp 14500 89
+ 3494 8
= 14502 133
spec 14499 8 1380
+ 1159 18
= 14505 3531
+ 8377 1
= 14505 14507
= 14505 1
+ 5 3557
+ 1 14510
+ 636 113
+ 8377 3584
= 1 14513
= 14513 1
+ 14238 3531
+ 14240 14162
= 14517 1
+ 1 3557
+ 5 14519
spec 32 3557 8848
+ 385 3531
+ 5 14522
+ 256 14162
+ 17 14524
= 14525 25
= 14524 1
+ 1 3494
+ 5 1159
= 14529 8
spec 8693 112 8694
refl 14528
law 14532
subst 14530 3494 3557 14531 14533
+ 679 8
+ 5 1533
= 14535 14536
all 14537
spec 34 385 1380
spec 14538 1 14539
spec 3522 112 14540
subst 14527 14528 14519 14534 14541
refl 14523
law 14543
subst 14526 14522 14519 14542 14544
+ 14240 1
+ 17 1418
= 14546 14547
spec 8490 385 8491
spec 14548 3531 14549
subst 14518 14523 14520 14545 14550
subst 14518 14520 14511 14521 14551
+ 14238 113
+ 14240 3584
= 14554 14546
refl 14553
law 14556
subst 14555 113 3531 13806 14557
+ 1 3584
= 14513 14559
refl 14512
law 14561
subst 14560 636 14238 14347 14562
subst 14515 14553 14516 14558 14563
subst 14515 14516 14511 14552 14564
subst 14514 14512 14511 14565 14562
+ 3557 13
+ 127 256
+ 14568 8542
= 14569 1
+ 1 14238
+ 112 14571
+ 5 14240
+ 127 14573
= 14574 1
+ 112 14238
+ 1 14576
+ 127 14240
+ 5 14578
= 14579 8
+ 127 25
= 14581 14148
spec 8990 5 8991
spec 14582 385 14583
refl 14577
law 14585
subst 14580 14576 14510 14584 14586
spec 3567 14238 8998
subst 14575 14577 14511 14587 14588
+ 385 13
+ 112 14590
+ 256 8542
+ 127 14592
= 14593 128
= 14592 1
+ 1 636
+ 5 8377
= 14597 8
refl 14596
law 14599
subst 14598 636 14238 14347 14600
spec 3522 5 14540
subst 14595 14596 14571 14601 14602
refl 14591
law 14604
subst 14594 14590 14571 14603 14605
+ 14568 1
+ 127 1418
= 14607 14608
+ 636 1
= 14610 8987
all 14611
spec 23 112 1380
spec 14612 385 14613
spec 14609 13 14614
subst 14570 14591 14572 14606 14615
subst 14570 14572 14511 14589 14616
+ 3557 8
+ 14568 18
= 14619 14607
refl 14618
law 14621
subst 14620 8 13 8790 14622
+ 1 18
= 14505 14624
refl 14502
law 14626
subst 14625 3494 3557 14531 14627
subst 14509 14618 14567 14623 14628
subst 14509 14567 14511 14617 14629
subst 14509 14511 14512 14566 14630
subst 14508 113 17 14229 14631
subst 14506 636 127 14219 14632
mp 14503 14504 14633
intro 14634
mp 14501 1380 14635
intro 14636
gen 14637
mp 116 1380 14638
intro 14639
dne 14640
mp 14496 1380 14641
intro 14642
gen 14643
mp 131 1380 14644
intro 14645
dne 14646
intro 14647
intro 14648
gen 14649
gen 14650
gen 14651
gen 14652
mp 145 14491 14653
intro 14654
= 3565 17
spec 13702 8 1380
+ 385 18
= 14658 1
= 14658 13
= 1 6016
subst 14661 3584 112 1380 6146
refl 112
law 14663
subst 10371 112 3584 14662 14664
+ 1 14162
+ 6016 5
= 1 14667
= 14667 1
+ 6318 5
= 14670 1
+ 5 7378
spec 32 127 8848
+ 17 636
= 14674 25
spec 3511 1 3512
refl 3566
law 14677
subst 14675 128 7378 14676 14678
+ 6318 1
+ 17 1273
= 14680 14681
spec 8490 127 8491
spec 14682 1 14683
subst 14671 3566 14672 14679 14684
subst 14671 14672 14666 14673 14685
= 14667 13
spec 3511 5 3512
refl 3585
law 14689
subst 14687 3584 14162 14688 14690
subst 14669 14171 14666 14686 14691
subst 14668 3585 14666 14692 14690
+ 127 13
+ 385 8542
= 14695 1
+ 5 6016
= 14697 8
refl 14559
law 14699
subst 14698 3584 14162 14688 14700
spec 3523 1 3524
spec 8989 5 14702
subst 14696 14559 14666 14701 14703
= 14658 1273
refl 3565
law 14706
subst 14705 8 13 8790 14707
subst 14659 14694 14666 14704 14708
subst 14659 14666 3585 14693 14709
subst 14660 3584 112 14665 14710
subst 14659 113 17 14229 14711
mp 14656 14657 14712
intro 14713
mp 13704 1380 14714
intro 14715
gen 14716
mp 116 1380 14717
intro 14718
dne 14719
mp 2058 1380 14720
intro 14721
gen 14722
mp 116 1380 14723
intro 14724
dne 14725
intro 14726
intro 14727
gen 14728
gen 14729
gen 14730
mp 126 14655 14731
intro 14732
= 11148 1
spec 106 0 1380
= 3265 1
subst 14736 5 1 1380 11152
mp 14734 14735 14737
intro 14738
intro 14739
gen 14740
gen 14741
mp 111 14733 14742
intro 14743
= 11173 193
spec 100 51 1380
= 1 6
subst 14747 193 229 11192 13959
subst 11177 229 193 14748 11175
mp 14745 14746 14749
intro 14750
gen 14751
mp 103 14744 14752
intro 14753
spec 95 1 1380
spec 3 1 1380
mp 3 14755 14756
intro 14757
gen 14758
mp 98 14754 14759
intro 14760
= 11178 1
spec 90 0 1380
mp 14762 14763 11182
intro 14764
gen 14765
mp 93 14761 14766
intro 14767
* 69 193
* 5 193
* 17 14770
= 14769 14771
imp 84 14772
all 14773
* 59 0
* 1 0
* 5 14776
= 14775 14777
ind 84
* 69 0
= 14780 1
* 5 0
= 13630 70
= 1 14782
mul0 1
law 14785
refl 14776
law 14787
subst 14784 14776 0 14786 14788
refl 14782
law 14790
subst 14783 0 14776 14789 14791
= 1 13630
mul0 5
law 14794
subst 14793 14782 0 14795 14791
subst 2472 14782 14777 14792 14796
mul0 59
law 14798
subst 14781 0 14777 14797 14799
mp 14778 14779 14800
* 514 6
= 14802 1
+ 82 69
* 514 5
+ 14805 514
= 14806 1
+ 83 69
+ 11850 514
= 14809 1
+ 59 5
* 17 14811
+ 69 17
* 112 14813
= 14814 431
* 17 6
= 1 14816
mulS 5 1
law 14818
refl 14770
law 14820
subst 14817 14770 14811 14819 14821
refl 14812
law 14823
subst 14815 14811 14770 14822 14824
= 1 14814
+ 69 1
* 112 14827
+ 11850 431
= 14828 14829
spec 9421 59 9422
spec 14830 5 14831
subst 14826 14812 14808 14832 14824
subst 14810 14812 14771 14825 14833
= 14806 10934
refl 14804
law 14836
subst 14835 82 83 1380 14837
subst 14807 14808 14771 14834 14838
mulS 69 1
law 14840
subst 14803 14804 14771 14839 14841
intro 14842
gen 14843
mp 14774 14801 14844
gen 14845
gen 14846
mp 87 14768 14847
intro 14848
+ 112 17
* 14850 5
= 14851 1
* 1 18
* 5 14850
= 14854 1
+ 4814 64
+ 9203 9227
= 14857 1
+ 70 64
+ 148 9227
= 14860 13582
spec 66 1 1380
spec 65 5 14862
refl 14859
law 14864
subst 14861 64 59 14863 14865
+ 1 9227
= 14857 14867
spec 65 17 14862
refl 14856
law 14870
subst 14868 4814 70 14869 14871
subst 14858 14859 77 14866 14872
* 5 113
+ 9203 59
= 14874 14875
spec 73 17 8637
spec 14876 5 14877
subst 14855 14856 77 14873 14878
* 14850 1
* 1 14850
= 14880 14881
spec 66 18 1380
spec 14882 1 14883
subst 14852 14853 77 14879 14884
gen 14885
gen 14886
gen 14887
mp 81 14849 14888
intro 14889
* 17 13983
* 17 193
+ 69 14892
= 14891 14893
imp 72 14894
all 14895
* 5 11178
+ 59 14782
= 14897 14898
ind 72
* 17 11148
= 14901 1
= 69 1
+ 59 0
+ 69 0
= 14905 14827
refl 14904
law 14907
subst 14906 0 14782 14796 14908
= 1 14905
add0 59
law 14911
subst 14910 14904 59 14912 14908
subst 14903 14904 14898 14909 14913
= 14901 70
refl 14897
law 14916
subst 14915 11178 1 11182 14917
subst 14902 59 14898 14914 14918
mp 14899 14900 14919
* 112 13997
= 14921 1
* 17 9
s 18
* 112 14924
= 14925 1
+ 68 17
* 112 18
+ 14928 112
= 14929 1
+ 71 17
+ 514 148
+ 14932 112
= 14933 1
+ 70 17
+ 69 14935
+ 148 112
+ 514 14937
+ 514 1
= 14938 14939
* 112 6
= 1 14941
mulS 17 1
law 14943
refl 14892
law 14945
subst 14942 14892 14935 14944 14946
refl 14936
law 14948
subst 14940 14935 14892 14947 14949
+ 14932 1
+ 514 13582
= 14951 14952
+ 3154 5
+ 14954 1
+ 3154 8
= 14955 14956
all 14957
spec 23 69 1380
spec 14958 70 14959
spec 14953 17 14960
subst 14934 14936 14893 14950 14961
= 14929 3531
refl 14927
law 14964
subst 14963 68 71 1380 14965
subst 14930 14931 14893 14962 14966
mulS 17 8
law 14968
subst 14926 14927 14893 14967 14969
= 14921 431
addS 5 1
law 14972
refl 14891
law 14974
subst 14971 13983 9 14973 14975
subst 14922 14923 14893 14970 14976
intro 14977
gen 14978
mp 14896 14920 14979
gen 14980
gen 14981
mp 75 14890 14982
intro 14983
= 14770 12710
imp 65 14985
all 14986
= 14776 48
ind 65
= 14782 1
* 0 5
= 1 14991
spec 49 1 1380
refl 48
law 14994
subst 14992 48 0 14993 14995
subst 14990 0 48 14996 14786
mp 14988 14989 14997
= 14816 1
= 14813 1
+ 64 5
* 6 17
= 1 15002
spec 62 1 1380
spec 61 5 15004
refl 12710
law 15006
subst 15003 12710 15001 15005 15007
= 14813 42
refl 14811
law 15010
subst 15009 59 64 1380 15011
subst 15000 15001 12710 15008 15012
subst 14999 14811 12710 15013 14819
intro 15014
gen 15015
mp 14987 14998 15016
gen 15017
mp 67 14984 15018
intro 15019
* 6 193
+ 14770 193
= 15021 15022
imp 61 15023
all 15024
+ 14776 0
= 12834 15026
ind 61
= 12838 1
+ 14782 0
= 1 15030
add0 14776
law 15032
refl 15026
law 15034
subst 15031 15026 14776 15033 15035
subst 2472 14776 15026 15036 14789
subst 15029 0 15026 15037 12842
mp 15027 15028 15038
* 168 6
= 15040 1
+ 11401 168
= 15042 1
+ 60 6
+ 69 5
+ 15045 168
= 15046 1
+ 60 5
s 15048
+ 15045 17
s 15050
= 15051 1
+ 14811 1
s 15053
+ 14813 5
s 15055
= 15056 1
+ 14811 193
+ 14813 6
= 15059 13985
refl 15058
law 15061
subst 15060 14811 14770 14822 15062
= 1 15059
addS 14811 1
law 15065
subst 15064 15058 15054 15066 15062
subst 15057 15058 15022 15063 15067
= 15051 193
+ 15045 1
+ 14827 5
= 15070 15071
+ 606 1
+ 14939 5
= 15073 15074
all 15075
spec 29 59 1380
spec 15076 1 15077
spec 15072 5 15078
refl 15049
law 15080
subst 15069 15048 15053 15079 15081
subst 15052 15054 15022 15068 15082
addS 60 5
law 15084
subst 15047 15049 15022 15083 15085
= 15042 13989
subst 15087 58 60 1380 12962
subst 15043 15044 15022 15086 15088
mulS 6 1
law 15090
subst 15041 12960 15022 15089 15091
intro 15092
gen 15093
mp 15025 15039 15094
gen 15095
mp 63 15020 15096
intro 15097
* 51 193
= 15099 193
imp 56 15100
all 15101
* 51 0
= 15103 0
ind 56
mul0 51
law 15106
mp 15104 15105 15107
* 51 6
= 15109 1
+ 55 51
+ 241 51
= 15112 1
+ 55 0
s 15114
+ 241 0
s 15116
= 15117 1
s 55
= 242 193
refl 15119
law 15121
subst 15120 55 1 1380 15122
= 15117 193
add0 55
law 15125
refl 15115
law 15127
subst 15124 15114 55 15126 15128
subst 15118 15119 193 15123 15129
addS 55 0
law 15131
subst 15113 15115 193 15130 15132
mulS 51 1
law 15134
subst 15110 15111 193 15133 15135
intro 15136
gen 15137
mp 15102 15108 15138
mp 57 15098 15139
intro 15140
= 8584 1
+ 14776 1
+ 14782 5
= 15144 1
= 15144 13
refl 15143
law 15147
subst 15146 14776 0 14786 15148
subst 15145 2 1 14756 15149
mulS 1 0
law 15151
subst 15142 15143 1 15150 15152
gen 15153
mp 54 15141 15154
intro 15155
* 0 193
= 15157 0
imp 49 15158
all 15159
* 0 0
= 15161 0
ind 49
mul0 0
law 15164
mp 15162 15163 15165
* 0 6
= 15167 1
+ 48 0
+ 14991 0
= 15170 1
add0 48
law 15172
subst 15171 48 0 1380 15173
mulS 0 1
law 15175
subst 15168 15169 0 15174 15176
intro 15177
gen 15178
mp 15160 15166 15179
mp 50 15156 15180
intro 15181
= 113 25
imp 15183 4086
= 128 8
= 127 5
imp 15185 15186
all 15187
spec 40 17 1380
spec 15188 5 15189
spec 15184 1 15190
= 135 1
= 14045 1
spec 14 5 11174
subst 15193 13 8 15194 1380
subst 15192 42 8 15195 14081
mp 36 15191 15196
intro 15197
gen 15198
gen 15199
gen 15200
mp 47 15182 15201
intro 15202
+ 17 193
= 15204 13983
imp 15205 37
imp 38 15206
all 15207
= 11148 11178
imp 15209 104
ind 38
subst 14736 11178 1 11182 1380
subst 3890 11148 1 15212 14002
intro 15213
mp 15210 15211 15214
= 14040 9
inj 25 8
law 15217
+ 112 6
= 15219 1
subst 15220 13983 9 14973 1380
= 1 15219
addS 17 1
law 15223
refl 15204
law 15225
subst 15222 15204 14040 15224 15226
subst 14043 15204 9 15221 15227
mp 15216 15218 15228
mp 36 1380 15229
intro 15230
intro 15231
gen 15232
mp 15208 15215 15233
gen 15234
gen 15235
mp 41 15203 15236
intro 15237
+ 112 18
= 15239 1
+ 14850 5
= 15241 1
+ 8542 1
+ 17 112
+ 15244 1
= 15245 9272
spec 8490 17 8491
spec 15246 1 15247
= 15241 13
spec 3532 5 3533
refl 19
law 15251
subst 15249 18 8542 15250 15252
subst 15242 15243 31 15248 15253
= 1 15241
+ 14850 1
= 15256 9271
spec 3587 5 3588
spec 15257 1 15258
subst 15255 19 20 15259 15252
subst 15240 19 31 15254 15260
gen 15261
gen 15262
gen 15263
mp 35 15238 15264
intro 15265
+ 17 13
+ 135 17
= 1 15268
spec 3587 1 3588
spec 8489 5 15270
refl 26
law 15272
subst 15269 26 15267 15271 15273
= 15239 113
refl 20
law 15276
subst 15275 8 13 8790 15277
subst 15240 15267 26 15274 15278
subst 15242 20 26 15279 15259
gen 15280
gen 15281
gen 15282
mp 30 15266 15283
intro 15284
+ 18 193
+ 17 13983
= 15286 15287
imp 21 15288
all 15289
+ 8 0
+ 5 11178
= 15291 15292
ind 21
+ 18 0
= 15295 1
= 18 25
= 1 11148
refl 11178
law 15299
subst 15298 11178 1 11182 15300
refl 8
law 15302
subst 15297 1 11178 15301 15303
add0 8
law 15305
subst 15296 8 15292 15304 15306
mp 15293 15294 15307
+ 14850 6
= 15309 1
s 19
s 15241
= 15312 1
s 20
s 15239
= 15315 1
+ 17 9
+ 112 14924
= 15318 113
= 1 13997
subst 15320 13983 9 14973 14013
refl 15317
law 15322
subst 15319 9 13983 15321 15323
= 1 15318
addS 17 8
law 15326
subst 15325 15317 15314 15327 15323
subst 15316 15317 15287 15324 15328
= 15312 193
refl 15311
law 15331
subst 15330 19 20 1380 15332
subst 15313 15314 15287 15329 15333
addS 18 1
law 15335
subst 15310 15311 15287 15334 15336
intro 15337
gen 15338
mp 15290 15308 15339
gen 15340
gen 15341
mp 24 15285 15342
intro 15343
= 13983 11120
imp 14 15345
all 15346
= 11178 2
ind 14
+ 0 5
= 1 15350
refl 2
law 15352
subst 15351 2 1 14756 15353
subst 14734 1 2 15354 11182
mp 15348 15349 15355
= 14924 1
s 13
= 1 11123
spec 11 1 1380
spec 10 5 15360
subst 15359 11120 15358 15361 11194
= 14924 193
refl 9
law 15364
subst 15363 8 13 1380 15365
subst 15357 15358 11120 15362 15366
subst 13998 9 11120 15367 14973
intro 15368
gen 15369
mp 15347 15356 15370
gen 15371
mp 16 15344 15372
intro 15373
+ 6 193
s 13983
= 15375 15376
imp 10 15377
all 15378
+ 193 0
= 15380 11179
ind 10
+ 6 0
= 15383 1
subst 13936 1 11178 15301 13959
add0 193
law 15386
subst 15384 193 11179 15385 15387
mp 15381 15382 15388
+ 168 6
= 15390 1
s 7
s 11126
= 15393 1
s 9
s 14924
= 15396 193
refl 15395
law 15398
subst 15397 9 13983 15321 15399
= 15393 193
refl 15392
law 15402
subst 15401 7 9 1380 15403
subst 15394 15395 15376 15400 15404
addS 6 1
law 15406
subst 15391 15392 15376 15405 15407
intro 15408
gen 15409
mp 15379 15389 15410
gen 15411
mp 12 15374 15412
intro 15413
+ 0 193
= 15415 193
imp 3 15416
all 15417
+ 0 0
= 15419 0
ind 3
add0 0
law 15422
mp 15420 15421 15423
+ 0 6
= 15425 1
s 2
s 15350
= 15428 193
refl 15427
law 15430
subst 15429 2 1 1380 15431
addS 0 1
law 15433
subst 15426 15427 193 15432 15434
intro 15435
gen 15436
mp 15418 15424 15437
mp 4 15414 15438"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))))) :=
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
