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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
+ 5 3
= 17 1
imp 18 7
all 19
imp 20 7
= 3 0
imp 21 22
v n1
= 24 0
imp 25 22
* 1 24
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 12 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 12
+ 42 3
v n6
= 43 44
imp 45 7
all 46
imp 47 7
s 24
+ 49 3
* 42 5
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 24
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
v n8
* 24 67
s 68
+ 69 3
s 42
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 48 87
all 88
all 89
s 5
+ 91 3
s 57
* 93 24
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 5
= 12 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 90 109
imp 110 7
imp 111 7
imp 41 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
+ 24 3
= 121 5
imp 122 7
all 123
imp 124 7
* 24 57
= 92 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 125 131
imp 132 7
imp 133 7
imp 120 134
imp 135 7
imp 136 7
all 137
imp 138 7
imp 16 139
imp 10 140
imp 141 7
imp 26 142
imp 143 7
imp 144 7
imp 23 145
imp 146 7
s 3
= 148 0
imp 21 149
* 24 12
= 151 0
imp 152 149
* 12 5
= 11 154
imp 155 7
all 156
imp 157 7
s 44
= 43 159
imp 160 7
all 161
imp 162 7
imp 163 87
all 164
all 165
s 93
* 167 24
s 168
= 92 169
imp 170 7
all 171
imp 172 7
* 3 169
+ 174 5
= 12 175
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 182 7
imp 166 183
imp 184 7
imp 185 7
imp 41 186
imp 187 7
imp 188 7
all 189
imp 190 7
imp 191 7
all 192
imp 193 7
* 5 57
= 121 195
imp 196 7
all 197
imp 198 7
s 195
+ 200 3
= 201 126
imp 202 7
all 203
imp 204 7
imp 205 7
imp 199 206
imp 207 7
imp 208 7
imp 194 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 158 214
imp 10 215
imp 216 7
imp 153 217
imp 218 7
imp 219 7
imp 150 220
imp 221 7
imp 147 222
imp 16 223
imp 10 224
all 225
all 226
all 227"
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
= 7 17
imp 355 89
all 356
imp 357 89
imp 200 358
all 359
all 360
* 5 112
= 169 362
imp 363 89
all 364
imp 365 89
imp 366 221
imp 204 367
all 368
all 369
all 370
= 217 127
imp 372 89
all 373
imp 374 89
= 222 112
imp 376 89
all 377
imp 378 89
= 128 51
imp 380 89
all 381
imp 382 89
imp 383 232
= 17 0
imp 385 232
v n7
= 169 387
imp 388 89
all 389
imp 390 89
v n9
* 5 392
s 393
+ 394 1
= 395 275
imp 396 89
all 397
imp 398 89
+ 280 393
= 127 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 399 405
imp 406 89
imp 268 407
imp 391 408
all 409
all 410
v n5
s 412
* 413 5
s 414
= 294 415
imp 416 89
all 417
imp 418 89
* 1 415
+ 420 112
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 419 426
imp 427 89
imp 428 89
imp 411 429
imp 430 89
imp 431 89
imp 248 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 8 127
imp 441 89
all 442
imp 443 89
+ 295 1
* 5 412
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
imp 444 451
imp 452 89
imp 453 89
imp 440 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 379 459
imp 375 460
imp 461 89
imp 386 462
imp 463 89
imp 464 89
imp 384 465
imp 466 89
imp 331 467
imp 326 468
imp 322 469
imp 379 470
imp 375 471
all 472
all 473
all 474
all 475
= 445 413
imp 477 89
all 478
imp 479 89
+ 296 112
= 481 412
* 295 1
+ 483 17
= 484 412
imp 485 204
imp 482 486
imp 480 487
all 488
all 489
all 490
all 491
all 492
all 493
= 169 293
imp 495 89
all 496
imp 497 89
* 293 1
+ 499 17
= 500 127
imp 501 89
all 502
imp 503 89
imp 504 89
imp 498 505
imp 506 89
= 7 293
imp 508 89
all 509
imp 510 89
+ 499 5
= 512 127
imp 513 89
all 514
imp 515 89
imp 516 89
imp 511 517
imp 518 89
imp 519 104
imp 507 520
all 521
all 522
all 523
all 524
* 255 1
+ 526 5
= 527 127
imp 528 89
all 529
imp 530 89
imp 531 89
imp 259 532
imp 533 89
imp 268 534
all 535
all 536
all 537
all 538
* 293 127
s 540
= 169 541
imp 542 89
all 543
imp 544 89
* 1 541
+ 546 17
= 412 547
imp 548 89
all 549
imp 550 89
imp 551 89
imp 545 552
imp 553 89
= 7 541
imp 555 89
all 556
imp 557 89
+ 546 5
= 412 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 558 564
imp 565 89
imp 566 104
imp 554 567
all 568
all 569
all 570
all 571
all 572
= 169 0
imp 574 89
all 575
imp 576 89
* 5 249
s 578
+ 579 1
= 580 275
imp 581 89
all 582
imp 583 89
+ 280 578
= 127 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 584 590
imp 591 89
imp 268 592
imp 577 593
all 594
all 595
= 294 235
imp 597 89
all 598
imp 599 89
+ 240 112
= 17 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 600 606
imp 607 89
imp 608 89
imp 596 609
imp 610 89
imp 611 89
imp 248 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
= 1 51
imp 620 621
all 622
all 623
= 222 6
imp 625 89
all 626
imp 627 89
all 628
= 512 17
imp 630 89
all 631
imp 632 89
imp 633 89
imp 511 634
imp 635 89
imp 636 89
all 637
imp 638 89
all 639
all 640
imp 534 268
all 642
all 643
all 644
all 645
imp 268 89
all 647
imp 648 89
all 649
all 650
all 651
s 249
= 169 653
imp 654 89
all 655
imp 656 89
* 5 387
s 658
+ 659 1
= 660 275
imp 661 89
all 662
imp 663 89
+ 280 658
= 127 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 664 670
imp 671 89
imp 268 672
imp 657 673
all 674
all 675
s 295
* 677 5
s 678
= 294 679
imp 680 89
all 681
imp 682 89
* 1 679
+ 684 112
= 17 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
imp 692 89
imp 676 693
imp 694 89
imp 695 89
imp 248 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 391 289
all 705
all 706
imp 707 429
imp 708 89
imp 709 89
imp 248 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
* 1 112
= 5 719
imp 720 89
imp 718 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 704 726
all 727
all 728
all 729
= 222 5
imp 731 89
all 732
imp 733 89
= 222 69
imp 735 89
all 736
imp 737 89
imp 734 738
imp 226 739
all 740
all 741
imp 253 673
all 743
all 744
imp 745 311
imp 746 89
imp 747 89
imp 248 748
imp 749 89
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 734
all 757
all 758
imp 734 759
all 760
all 470
all 762
all 763
all 764
* 112 1
= 766 17
imp 767 89
all 768
imp 769 89
= 766 69
imp 771 89
all 772
imp 773 89
imp 770 774
all 775
all 776
all 777
imp 173 108
all 779
all 780
= 25 69
imp 782 89
all 783
imp 784 89
imp 734 785
all 786
all 787
= 59 17
imp 789 89
all 790
imp 791 89
imp 326 792
imp 734 793
all 794
imp 121 89
imp 795 796
imp 797 89
imp 798 89
imp 734 799
imp 800 89
imp 801 89
all 802
imp 803 89
all 804
all 805
imp 734 197
all 807
* 5 5
* 5 809
s 810
= 58 811
imp 812 89
all 813
imp 814 89
imp 734 815
all 816
* 112 17
* 818 59
* 148 70
= 819 820
all 821
all 822
all 823
all 824
= 222 127
imp 826 89
all 827
imp 828 89
= 59 412
imp 830 89
all 831
imp 832 89
imp 444 833
imp 734 834
all 835
= 25 112
imp 837 89
all 838
imp 839 89
* 168 412
s 841
* 842 5
* 293 412
s 844
* 845 1
s 846
= 843 847
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 358 854
imp 840 855
imp 836 856
imp 829 857
all 858
all 859
all 860
all 861
s 70
* 5 863
+ 864 1
* 17 865
s 866
s 69
* 868 863
= 867 869
all 870
all 871
all 872
= 59 112
imp 874 89
all 875
imp 876 89
imp 204 877
imp 734 878
all 879
= 7 112
imp 881 89
all 882
imp 883 89
* 6 127
s 885
* 886 1
* 541 17
s 888
= 887 889
imp 890 89
all 891
imp 892 89
imp 884 893
all 894
imp 895 89
all 896
imp 897 89
imp 880 898
imp 226 899
all 900
all 901
s 499
+ 818 5
* 903 904
+ 17 905
* 1 904
+ 907 17
* 908 293
+ 909 5
= 906 910
all 911
all 912
all 913
all 914
* 541 1
= 916 5
imp 917 89
all 918
imp 919 89
+ 412 5
= 921 547
imp 922 89
all 923
imp 924 89
imp 925 89
imp 545 926
imp 927 89
imp 920 928
imp 554 929
all 930
all 931
all 932
all 933
all 934
= 59 127
imp 936 89
all 937
imp 938 89
imp 326 939
imp 734 940
all 941
= 5 547
imp 943 89
all 944
imp 945 89
imp 946 89
imp 545 947
imp 948 89
= 169 412
imp 950 89
all 951
imp 952 89
* 168 249
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 387 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
= 112 961
imp 969 89
all 970
imp 971 89
imp 972 89
imp 959 973
imp 974 89
imp 968 975
imp 953 976
all 977
all 978
imp 979 89
imp 949 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 326 985
imp 942 986
imp 379 987
all 988
all 989
all 990
all 991
imp 268 444
all 993
all 994
all 995
all 996
= 128 5
imp 998 89
all 999
imp 1000 89
* 168 127
s 1002
= 7 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 5
= 112 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 968 1016
imp 953 1017
all 1018
all 1019
imp 1020 89
all 1021
imp 1022 89
imp 1001 1023
imp 795 1024
imp 734 1025
all 1026
all 1027
all 1028
all 1029
* 168 387
s 1031
= 7 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 5
= 269 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 268
imp 253 1046
all 1047
all 1048
imp 1049 89
imp 310 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
all 1058
all 1059
all 1060
all 1061
* 168 269
s 1063
= 7 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 5
= 392 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 968
imp 953 1078
all 1079
all 1080
= 169 112
imp 1082 89
all 1083
imp 1084 89
= 412 1009
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1007 1090
imp 1091 89
imp 1092 968
imp 1085 1093
imp 1081 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
* 112 412
s 1103
+ 1104 1
= 1105 679
imp 1106 89
all 1107
imp 1108 89
+ 684 1103
= 17 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1109 1115
imp 1116 89
imp 1117 89
imp 676 1118
imp 1119 89
imp 1120 89
imp 248 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 756 1129
all 1130
all 1131
all 1132
= 445 112
imp 1134 89
all 1135
imp 1136 89
s 146
+ 1138 1
= 1139 148
imp 1140 89
all 1141
imp 1142 89
imp 108 1143
imp 226 1144
imp 1137 1145
all 1146
all 1147
all 1148
all 1149
imp 383 191
imp 385 191
imp 253 408
all 1153
all 1154
imp 1155 311
imp 1156 89
imp 1157 89
imp 248 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 454
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 379 1171
imp 375 1172
imp 1173 89
imp 1152 1174
imp 1175 89
imp 1176 89
imp 1151 1177
imp 1178 89
imp 1179 1171
imp 379 1180
imp 375 1181
= 217 412
imp 1183 89
all 1184
imp 1185 89
+ 412 1
= 1187 51
imp 1188 89
all 1189
imp 1190 89
imp 1191 191
v n10
* 5 1193
s 1194
+ 1195 1
= 1196 275
imp 1197 89
all 1198
imp 1199 89
+ 280 1194
= 127 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 268 1208
imp 253 1209
all 1210
all 1211
imp 1212 311
imp 1213 89
imp 1214 89
imp 248 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
= 294 578
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 326 1228
imp 1229 89
imp 1230 89
imp 1223 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 226 1236
imp 1186 1237
imp 1238 89
imp 233 1239
imp 1240 89
imp 1241 89
imp 1192 1242
imp 1243 89
imp 1244 1236
imp 226 1245
imp 1186 1246
all 1247
hyp
spec 353 17 1249
spec 1248 5 1250
spec 1182 1 1251
mp 221 1252 1249
mp 226 1253 1249
mp 348 1254 1249
= 6 0
imp 383 1256
* 17 112
= 1258 0
imp 1259 1256
* 112 127
= 222 1261
imp 1262 89
all 1263
imp 1264 89
s 387
= 169 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 408
all 1271
all 1272
s 413
* 1274 5
s 1275
= 294 1276
imp 1277 89
all 1278
imp 1279 89
* 1 1276
+ 1281 112
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1280 1287
imp 1288 89
imp 1289 89
imp 1273 1290
imp 1291 89
imp 1292 89
imp 248 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
* 127 412
= 8 1302
imp 1303 89
all 1304
imp 1305 89
s 1302
+ 1307 1
= 1308 446
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1301 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1265 1321
imp 375 1322
imp 1323 89
imp 1260 1324
imp 1325 89
imp 1326 89
imp 1257 1327
imp 1328 89
s 1261
+ 1330 1
* 327 127
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
+ 327 1
= 1337 1261
imp 1338 89
all 1339
imp 1340 89
imp 657 289
all 1342
all 1343
* 112 249
s 1345
+ 1346 1
= 1347 679
imp 1348 89
all 1349
imp 1350 89
+ 684 1345
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 89
imp 1344 1360
imp 1361 89
imp 1362 89
imp 248 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 168 0
imp 1191 1372
= 1261 0
imp 1374 1372
= 222 1302
imp 1376 89
all 1377
imp 1378 89
s 269
= 169 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 1209
all 1385
all 1386
s 653
* 1388 5
s 1389
= 294 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 112
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1387 1404
imp 1405 89
imp 1406 89
imp 248 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
* 412 249
= 8 1416
imp 1417 89
all 1418
imp 1419 89
s 1416
+ 1421 1
= 1422 578
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1415 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1379 1435
imp 1186 1436
imp 1437 89
imp 1375 1438
imp 1439 89
imp 1440 89
imp 1373 1441
imp 1442 89
imp 1312 1443
imp 1306 1444
imp 1301 1445
+ 249 1
= 1447 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 232
= 1302 0
imp 1453 232
= 217 249
imp 1455 89
all 1456
imp 1457 89
= 222 1416
imp 1459 89
all 1460
imp 1461 89
v n11
* 5 1463
s 1464
+ 1465 1
= 1466 275
imp 1467 89
all 1468
imp 1469 89
+ 280 1464
= 127 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 268 1478
imp 391 1479
all 1480
all 1481
imp 1482 429
imp 1483 89
imp 1484 89
imp 248 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
* 249 387
= 8 1494
imp 1495 89
all 1496
imp 1497 89
s 1494
+ 1499 1
= 1500 658
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 89
imp 1493 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1462 1513
imp 1458 1514
imp 1515 89
imp 1454 1516
imp 1517 89
imp 1518 89
imp 1452 1519
imp 1520 89
imp 1426 1521
imp 1420 1522
imp 1223 1523
all 1524
imp 253 1479
all 1526
all 1527
imp 1528 311
imp 1529 89
imp 1530 89
imp 248 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
= 294 658
imp 1540 89
all 1541
imp 1542 89
+ 387 1
= 1544 51
imp 1545 89
all 1546
imp 1547 89
imp 1548 232
= 217 387
imp 1550 89
all 1551
imp 1552 89
v n12
* 5 1554
s 1555
+ 1556 1
= 1557 275
imp 1558 89
all 1559
imp 1560 89
+ 280 1555
= 127 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 268 1569
imp 391 1570
all 1571
all 1572
imp 1573 429
imp 1574 89
imp 1575 89
imp 248 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 445 270
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 444 1589
imp 1590 89
imp 1591 89
imp 1584 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 379 1597
imp 1553 1598
imp 1599 89
imp 386 1600
imp 1601 89
imp 1602 89
imp 1549 1603
imp 1604 89
imp 1543 1605
imp 326 1606
imp 1539 1607
all 1608
all 1609
spec 764 112 1249
spec 1610 1258 1611
spec 1525 6 1612
spec 1446 719 1613
* 112 387
s 1615
+ 1616 1
= 1617 1276
imp 1618 89
all 1619
imp 1620 89
+ 1281 1615
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1273 1630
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
imp 440 1641
imp 657 1209
all 1643
all 1644
* 112 269
s 1646
+ 1647 1
= 1648 679
imp 1649 89
all 1650
imp 1651 89
+ 684 1646
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 248 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1223 1672
all 1673
spec 1132 112 1249
spec 1674 5 1675
spec 1642 1 1676
mp 322 1677 1249
mp 1371 1614 1678
= 128 127
imp 1680 89
all 1681
imp 1682 89
= 25 127
imp 1684 89
all 1685
imp 1686 89
= 1187 5
imp 1688 89
all 1689
imp 1690 89
* 17 412
+ 1692 1
* 127 5
= 1693 1694
imp 1695 89
all 1696
imp 1697 89
imp 1691 1698
imp 1687 1699
= 113 412
imp 1701 89
all 1702
imp 1703 89
+ 818 1
* 412 5
= 1705 1706
imp 1707 89
all 1708
imp 1709 89
imp 108 1710
imp 1704 1711
all 1712
spec 157 1 1249
spec 156 17 1714
spec 1713 112 1715
spec 1700 112 1716
mp 326 1717 1249
spec 92 112 1249
mp 1683 1718 1719
mp 1341 1679 1720
= 445 1692
imp 1722 89
all 1723
imp 1724 89
= 222 412
imp 1726 89
all 1727
imp 1728 89
* 1692 5
= 1308 1730
imp 1731 89
all 1732
imp 1733 89
imp 1691 1734
imp 1729 1735
imp 1725 1736
+ 413 1
= 1738 1345
imp 1739 89
all 1740
imp 1741 89
* 412 17
s 1743
+ 1744 1
* 1345 5
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 108 1750
imp 226 1751
imp 1742 1752
all 1753
+ 653 1
= 1755 112
imp 1756 89
all 1757
imp 1758 89
* 249 17
s 1760
+ 1761 1
= 1762 148
imp 1763 89
all 1764
imp 1765 89
imp 108 1766
imp 226 1767
imp 1759 1768
all 1769
all 1770
spec 1149 17 1249
spec 1771 719 1772
spec 1754 112 1773
spec 1737 112 1774
mp 331 1775 1249
= 222 216
imp 1777 89
all 1778
imp 1779 89
= 217 5
imp 1781 89
all 1782
imp 1783 89
imp 1784 734
imp 1780 1785
imp 108 734
imp 226 1787
all 1788
spec 125 51 1249
spec 1789 216 1790
spec 1786 112 1791
spec 102 51 1249
mp 1780 1792 1793
mp 375 1794 1249
mp 829 1776 1795
mp 1683 1796 1719
mp 1336 1721 1797
intro 1798
mp 331 1249 1249
intro 1800
intro 1801
mp 333 1249 1802
intro 1803
dne 1804
mp 331 1799 1805
intro 1806
mp 326 1249 1249
intro 1808
intro 1809
mp 333 1249 1810
intro 1811
dne 1812
mp 326 1807 1813
intro 1814
mp 334 1249 1249
intro 1816
intro 1817
mp 336 1249 1818
intro 1819
dne 1820
mp 334 1815 1821
intro 1822
mp 322 1249 1249
intro 1824
intro 1825
mp 336 1249 1826
intro 1827
dne 1828
mp 322 1823 1829
intro 1830
mp 337 1831 1249
mp 1329 1249 1832
intro 1833
gen 1834
mp 339 1255 1835
intro 1836
dne 1837
intro 1838
intro 1839
intro 1840
gen 1841
gen 1842
gen 1843
intro 1844
* 295 17
+ 1846 1
= 1847 148
imp 1848 89
all 1849
imp 1850 89
= 1139 1846
imp 1852 89
all 1853
imp 1854 89
* 412 112
s 1856
+ 1857 1
* 413 112
= 1858 1859
imp 1860 89
all 1861
imp 1862 89
+ 1859 1
= 1864 5
imp 1865 89
all 1866
imp 1867 89
= 1858 5
imp 1869 89
all 1870
imp 1871 89
imp 1868 1872
imp 1863 1873
* 249 127
s 1875
+ 1876 1
= 1877 17
imp 1878 89
all 1879
imp 1880 89
= 1877 5
imp 1882 89
all 1883
imp 1884 89
imp 108 1885
imp 1881 1886
all 1887
* 293 5
s 148
spec 125 1890 1249
spec 1888 1889 1891
spec 1874 70 1892
+ 146 51
+ 1894 1
= 1895 1846
imp 1896 89
all 1897
imp 1898 89
= 1139 1894
imp 1900 89
all 1901
imp 1902 89
+ 1856 51
= 1858 1904
imp 1905 89
all 1906
imp 1907 89
+ 1904 1
= 1909 5
imp 1910 89
all 1911
imp 1912 89
imp 1913 1872
imp 1908 1914
+ 148 51
spec 1888 1916 1891
spec 1915 1889 1917
= 1890 1916
= 1138 1
imp 1920 1872
spec 110 1890 1249
spec 1921 1916 1922
+ 51 362
= 1 1894
= 1894 1
+ 362 51
* 17 127
+ 1928 1
+ 1 1928
= 1929 1930
spec 15 362 1249
spec 1931 51 1932
+ 1 51
= 1894 1934
* 127 1
* 1 127
= 1936 1937
spec 66 112 1249
spec 1938 5 1939
refl 1916
law 1941
subst 1935 148 362 1940 1942
subst 1926 1927 1924 1933 1943
subst 1925 1916 1924 1944 1942
s 362
+ 1928 51
= 1 1947
= 1947 1
+ 362 0
s 1950
+ 1928 0
s 1952
= 1953 193
add0 362
law 1955
refl 1951
law 1957
subst 1954 1950 362 1956 1958
addS 362 0
law 1960
subst 1949 1951 1946 1959 1961
refl 1927
law 1963
subst 1948 1927 1946 1962 1964
= 1138 193
refl 1890
law 1967
subst 1966 148 362 1940 1968
subst 1920 1946 1927 1965 1969
subst 1920 1927 1924 1933 1970
subst 1920 1924 1916 1945 1971
mp 1919 1923 1972
mp 1903 1918 1973
+ 146 17
+ 1975 1
= 1976 1846
imp 1977 89
all 1978
imp 1979 89
= 1895 1975
imp 1981 89
all 1982
imp 1983 89
+ 1856 112
= 1909 1985
imp 1986 89
all 1987
imp 1988 89
+ 1985 1
= 1990 5
imp 1991 89
all 1992
imp 1993 89
imp 1994 1913
imp 1989 1995
+ 1875 51
+ 1997 1
= 1998 17
imp 1999 89
all 2000
imp 2001 89
= 1998 5
imp 2003 89
all 2004
imp 2005 89
imp 108 2006
imp 2002 2007
all 2008
+ 148 5
spec 125 1916 1249
spec 2009 2010 2011
spec 1996 1889 2012
= 147 146
imp 2014 89
all 2015
imp 2016 89
+ 1856 1
= 2018 1856
imp 2019 89
all 2020
imp 2021 89
+ 1856 5
= 1909 2023
imp 2024 89
all 2025
imp 2026 89
imp 734 2027
imp 2022 2028
+ 1875 1
= 2030 1875
imp 2031 89
all 2032
imp 2033 89
+ 1875 17
+ 2035 1
+ 1875 5
= 2036 2037
imp 2038 89
all 2039
imp 2040 89
imp 108 2041
imp 2034 2042
all 2043
* 387 412
+ 2045 1
= 2046 112
imp 2047 89
all 2048
imp 2049 89
+ 2045 17
+ 2051 1
= 2052 135
imp 2053 89
all 2054
imp 2055 89
imp 108 2056
imp 2050 2057
all 2058
all 2059
spec 144 148 1249
spec 2060 148 2061
spec 2044 51 2062
spec 2029 5 2063
spec 92 148 1249
mp 2017 2064 2065
mp 226 2066 1249
mp 1984 2013 2067
= 2010 1889
= 1975 1
imp 2070 1994
spec 110 2010 1249
spec 2071 1889 2072
+ 5 362
= 1 1846
= 1846 1
+ 51 112
* 2077 5
+ 51 127
* 2079 17
= 2080 1
+ 234 148
* 51 17
+ 2083 146
= 2084 1
+ 5 148
+ 17 146
= 2087 25
refl 2086
law 2089
subst 2088 148 362 1940 2090
+ 1 146
= 2084 2092
spec 56 5 1249
refl 2082
law 2095
subst 2093 234 5 2094 2096
subst 2085 2086 2074 2091 2097
* 2079 1
+ 55 1936
= 2099 2100
+ 51 5
* 2102 1
+ 55 59
= 2103 2104
all 2105
spec 80 51 1249
spec 2106 112 2107
spec 2101 5 2108
subst 2081 2082 2074 2098 2109
* 1 17
= 1846 2111
= 295 1
+ 112 51
+ 1 127
= 128 2115
spec 15 112 1249
spec 2116 51 2117
+ 127 51
= 1 2119
= 2119 1
+ 112 0
s 2122
+ 127 0
s 2124
= 2125 193
add0 112
law 2127
refl 2123
law 2129
subst 2126 2122 112 2128 2130
addS 112 0
law 2132
subst 2121 2123 293 2131 2133
refl 2114
law 2135
subst 2120 2114 293 2134 2136
subst 2113 2114 2077 2118 2137
refl 1889
law 2139
subst 2112 293 2077 2138 2140
subst 2076 2078 2074 2110 2141
subst 2075 1889 2074 2142 2140
+ 362 5
spec 1931 5 1932
= 1975 42
refl 2010
law 2147
subst 2146 148 362 1940 2148
subst 2070 2144 2074 2145 2149
subst 2070 2074 1889 2143 2150
mp 2069 2073 2151
mp 1980 2068 2152
mp 1899 1974 2153
mp 1855 1893 2154
= 1738 127
imp 2156 89
all 2157
imp 2158 89
= 1864 1694
imp 2160 89
all 2161
imp 2162 89
imp 121 2163
imp 2159 2164
= 1755 412
imp 2166 89
all 2167
imp 2168 89
* 653 17
+ 2170 1
= 2171 1706
imp 2172 89
all 2173
imp 2174 89
imp 108 2175
imp 2169 2176
all 2177
+ 1266 1
= 2179 112
imp 2180 89
all 2181
imp 2182 89
* 1266 17
+ 2184 1
= 2185 148
imp 2186 89
all 2187
imp 2188 89
imp 108 2189
imp 2183 2190
all 2191
all 2192
spec 157 293 1249
spec 2193 17 2194
spec 2178 5 2195
spec 2165 1 2196
mp 1137 2197 1249
mp 108 2198 1249
mp 1851 2155 2199
intro 2200
intro 2201
intro 2202
gen 2203
gen 2204
gen 2205
gen 2206
mp 1150 1845 2207
intro 2208
imp 1270 289
all 2210
all 2211
* 127 249
s 2213
+ 2214 1
= 2215 1276
imp 2216 89
all 2217
imp 2218 89
+ 1281 2213
= 17 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2219 2225
imp 2226 89
imp 2227 89
imp 2212 2228
imp 2229 89
imp 2230 89
imp 248 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 1384 408
all 2240
all 2241
* 412 387
s 2243
+ 2244 1
= 2245 1390
imp 2246 89
all 2247
imp 2248 89
+ 1395 2243
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 89
imp 2242 2258
imp 2259 89
imp 2260 89
imp 248 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 7 842
imp 2270 89
all 2271
imp 2272 89
* 1 842
+ 2274 5
= 249 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2282 268
imp 1384 2283
all 2284
all 2285
imp 2286 89
imp 2257 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
s 1266
* 2295 5
s 2296
= 294 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 112
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
s 392
= 169 2311
imp 2312 89
all 2313
imp 2314 89
imp 968 268
imp 2315 2316
all 2317
all 2318
imp 2319 89
imp 2310 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
= 392 1038
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 1036 2333
imp 2334 89
imp 2335 268
imp 253 2336
all 2337
all 2338
imp 2339 89
imp 310 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
all 2348
all 2349
spec 1061 5 1249
spec 2350 1 2351
spec 1059 293 2352
spec 2328 1928 2353
imp 2315 1209
all 2355
all 2356
* 249 269
s 2358
+ 2359 1
= 2360 2297
imp 2361 89
all 2362
imp 2363 89
+ 2302 2358
= 17 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2364 2370
imp 2371 89
imp 2372 89
imp 2357 2373
imp 2374 89
imp 2375 89
imp 248 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
s 1193
= 169 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 1479
all 2390
all 2391
* 387 392
s 2393
+ 2394 1
s 1380
* 2396 5
s 2397
= 2395 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 2393
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2392 2412
imp 2413 89
imp 2414 89
imp 248 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 112 241
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 239 2428
imp 2429 89
= 412 261
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 259 2435
imp 2436 89
= 412 1201
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 1200 2442
imp 2443 89
imp 2437 2444
imp 2315 2445
all 2446
all 2447
= 112 2365
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2364 2453
imp 2454 89
imp 2455 89
imp 2448 2456
imp 2457 89
imp 2458 89
imp 2430 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
spec 2421 5 1249
spec 2462 1 1249
* 51 112
s 2467
= 217 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 51
= 127 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
= 222 653
imp 2482 89
all 2483
imp 2484 89
= 222 1266
imp 2486 89
all 2487
imp 2488 89
* 51 127
s 2490
= 7 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 5
= 412 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
s 2083
= 7 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 5
= 112 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
imp 2504 2518
imp 2489 2519
spec 2285 0 1249
spec 2520 51 2521
spec 628 412 1249
mp 2485 2522 2523
mp 2481 2524 1249
mp 248 1249 2525
= 5 387
imp 2527 89
= 169 269
imp 2529 89
all 2530
imp 2531 89
* 273 412
s 2533
= 395 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 393
= 249 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
+ 273 1
= 2548 1380
imp 2549 89
all 2550
imp 2551 89
s 293
+ 2553 1
= 2554 2311
imp 2555 89
all 2556
imp 2557 89
* 2553 249
s 2559
= 7 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 5
= 387 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
* 2553 127
s 2574
= 7 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 5
= 412 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2573 2588
imp 2558 2589
* 1 269
imp 1045 2282
imp 2389 2592
all 2593
spec 2594 6 1249
spec 2590 2591 2595
= 294 5
imp 2597 89
all 2598
imp 2599 89
= 2554 6
imp 2601 89
all 2602
imp 2603 89
imp 2600 2604
spec 175 6 1249
spec 2605 387 2606
mp 2532 2607 1249
mp 2552 2596 2608
= 294 392
imp 2610 89
all 2611
imp 2612 89
* 293 249
s 2614
= 7 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 5
= 387 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
= 1196 2560
imp 2629 89
all 2630
imp 2631 89
+ 2565 1194
= 387 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2632 2638
imp 2639 89
imp 2628 2640
imp 2613 2641
= 169 1193
imp 2643 89
all 2644
imp 2645 89
* 273 387
s 2647
= 1466 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 1464
= 269 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 1045 2661
imp 2646 2662
all 2663
spec 2664 5 1249
spec 2642 1 2665
mp 2532 2666 1249
all 2594
s 1463
= 169 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 1078
all 2674
all 2675
= 294 2311
imp 2677 89
all 2678
imp 2679 89
imp 566 2628
imp 2680 2681
imp 2676 2682
s 1554
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 168 392
s 2689
= 7 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 5
= 1193 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 1045
imp 2688 2704
all 2705
all 2706
imp 2282 1045
imp 2389 2708
imp 2707 2709
all 2710
* 168 1193
s 2712
= 7 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 5
= 1463 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
imp 2726 1077
imp 953 2727
all 2728
all 2729
imp 968 1077
imp 1085 2731
imp 2730 2732
all 2733
all 2734
* 168 1463
s 2736
= 7 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 5
= 1554 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
= 1193 961
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 959 2755
imp 2756 89
imp 2750 2757
imp 953 2758
all 2759
all 2760
= 269 1009
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 1007 2766
imp 2767 89
imp 2768 2703
imp 1085 2769
imp 2761 2770
all 2771
all 2772
all 2773
* 168 1554
s 2775
= 7 2776
imp 2777 89
all 2778
imp 2779 89
v n13
* 1 2776
+ 2782 5
= 2781 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2780 2788
imp 2789 89
imp 2790 968
imp 953 2791
all 2792
all 2793
imp 1092 2726
imp 1085 2795
imp 2794 2796
all 2797
all 2798
all 2799
all 2800
v n14
= 2802 1070
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 1068 2807
imp 2808 89
imp 2809 968
imp 953 2810
all 2811
all 2812
= 1554 961
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 959 2818
imp 2819 89
imp 1092 2820
imp 1085 2821
imp 2813 2822
all 2823
all 2824
all 2825
all 2826
all 2827
spec 1101 412 1249
spec 2828 127 2829
spec 2801 112 2830
spec 2774 17 2831
spec 2735 1266 2832
spec 2711 5 2833
spec 2683 1 2834
mp 2668 2835 1249
mp 1384 2836 1249
mp 268 2837 1249
mp 2282 2667 2838
mp 2547 2609 2839
intro 2840
= 25 269
imp 2842 89
all 2843
imp 2844 89
= 17 1
imp 2846 89
imp 2847 2600
imp 121 2848
spec 210 5 1249
spec 2849 387 2850
= 294 6
imp 2852 89
all 2853
imp 2854 89
imp 2855 121
spec 780 5 1249
spec 2856 387 2857
mp 1384 2858 1249
mp 2845 2851 2859
mp 2528 2860 1249
mp 2532 2841 2861
mp 407 1249 2862
intro 2863
* 17 1193
s 2865
+ 2866 1
s 6
* 2868 127
s 2869
= 2867 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 2865
= 412 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
= 1 17
refl 5
law 2885
subst 2884 5 387 1249 2886
s 2311
* 2888 127
s 2889
= 1196 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 1194
= 412 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
* 1380 112
s 2904
= 7 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 5
= 127 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
= 2179 2905
imp 2919 89
all 2920
imp 2921 89
+ 2910 387
= 127 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
+ 1380 1
* 2311 127
s 2932
= 2931 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 269
= 412 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
= 7 2933
imp 2947 89
all 2948
imp 2949 89
+ 2938 5
= 412 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
= 387 1
imp 2958 2959
imp 2946 2960
* 2385 412
s 2962
= 169 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 17
= 249 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
= 7 2963
imp 2977 89
all 2978
imp 2979 89
+ 2968 5
= 249 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
imp 2988 104
imp 2976 2989
all 2990
= 169 2615
imp 2992 89
all 2993
imp 2994 89
+ 2620 17
= 387 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 2628 104
imp 3003 3004
all 3005
all 3006
= 269 547
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 545 3012
imp 3013 89
= 269 559
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 558 3019
imp 3020 89
imp 3021 104
imp 3014 3022
all 3023
all 3024
all 3025
spec 572 112 1249
spec 3026 17 3027
spec 3007 387 3028
spec 2991 249 3029
spec 2961 1 3030
* 1380 412
s 3032
= 2179 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 387
= 249 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 2931 1380
imp 3047 89
all 3048
imp 3049 89
+ 2311 1
= 3051 2311
imp 3052 89
all 3053
imp 3054 89
* 2311 249
s 3056
= 7 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 5
= 387 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 2958
imp 3055 3071
spec 2594 387 1249
spec 3072 249 3073
spec 92 1266 1249
mp 3050 3074 3075
mp 3046 3076 1249
mp 2930 3031 3077
= 169 886
imp 3079 89
all 3080
imp 3081 89
* 1 886
+ 3083 17
= 412 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
subst 3091 5 387 1249 1249
mp 2918 3078 3092
subst 2903 249 1 3093 1249
subst 2883 387 5 2887 3094
mp 407 1249 3095
intro 3096
mp 2528 2864 3097
intro 3098
dne 3099
intro 3100
intro 3101
gen 3102
gen 3103
mp 2242 1249 3104
mp 2257 3105 1249
intro 3106
mp 2260 2526 3107
intro 3108
mp 2263 2466 3109
intro 3110
mp 2464 2465 3111
intro 3112
intro 3113
mp 2286 1249 1249
intro 3115
intro 3116
mp 2288 1249 3117
intro 3118
dne 3119
mp 2286 3114 3120
intro 3121
mp 2257 1249 1249
intro 3123
intro 3124
mp 2288 1249 3125
intro 3126
dne 3127
mp 2257 3122 3128
intro 3129
mp 2289 3130 1249
mp 2423 1249 3131
intro 3132
gen 3133
mp 2291 1249 3134
intro 3135
dne 3136
mp 2384 1249 3137
intro 3138
gen 3139
mp 2294 2354 3140
intro 3141
dne 3142
intro 3143
mp 310 1249 1249
intro 3145
intro 3146
mp 746 1249 3147
intro 3148
dne 3149
mp 310 3144 3150
intro 3151
mp 745 1249 1249
intro 3153
intro 3154
mp 746 1249 3155
intro 3156
dne 3157
mp 745 3152 3158
intro 3159
mp 747 1249 1249
intro 3161
intro 3162
mp 749 1249 3163
intro 3164
dne 3165
mp 747 3160 3166
intro 3167
mp 248 1249 1249
intro 3169
intro 3170
mp 749 1249 3171
intro 3172
dne 3173
mp 248 3168 3174
intro 3175
mp 750 3176 1249
mp 2269 1249 3177
intro 3178
gen 3179
mp 752 1249 3180
intro 3181
dne 3182
mp 2239 1249 3183
intro 3184
gen 3185
mp 755 1249 3186
intro 3187
dne 3188
intro 3189
gen 3190
gen 3191
gen 3192
mp 1133 2209 3193
intro 3194
* 293 387
s 3196
= 7 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 5
= 269 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
imp 3210 89
all 3211
imp 1077 89
all 3213
imp 3214 89
= 1193 261
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 259 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
all 3225
spec 651 249 1249
spec 3226 412 3227
spec 3215 5 3228
= 169 3197
imp 3230 89
all 3231
imp 3232 89
+ 3202 17
= 269 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
* 295 269
s 3242
= 7 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 5
= 392 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
= 169 845
imp 3257 89
all 3258
imp 3259 89
* 1 845
+ 3261 17
= 249 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
= 7 845
imp 3270 89
all 3271
imp 3272 89
+ 3261 5
= 249 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
* 295 249
s 3282
= 169 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 17
= 387 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
= 7 3283
imp 3297 89
all 3298
imp 3299 89
+ 3288 5
= 387 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 104
imp 3296 3309
* 413 387
s 3311
= 169 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 17
= 269 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
= 7 3312
imp 3326 89
all 3327
imp 3328 89
+ 3317 5
= 269 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 3337 104
imp 3325 3338
all 3339
* 293 269
s 3341
= 169 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 17
= 392 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
= 7 3342
imp 3356 89
all 3357
imp 3358 89
+ 3347 5
= 392 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
imp 3367 104
imp 3355 3368
all 3369
all 3370
= 1193 547
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 545 3376
imp 3377 89
= 1193 559
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 558 3383
imp 3384 89
imp 3385 104
imp 3378 3386
all 3387
all 3388
all 3389
spec 572 412 1249
spec 3390 127 3391
spec 3371 17 3392
spec 3340 1 3393
spec 3310 5 3394
= 294 127
imp 3396 89
all 3397
imp 3398 89
= 445 412
imp 3400 89
all 3401
imp 3402 89
imp 3256 3308
imp 3403 3404
imp 253 2704
all 3406
spec 3407 17 1249
spec 3405 1 3408
mp 3399 3409 1249
mp 3210 3410 1249
mp 3281 3395 3411
mp 3269 3412 1249
subst 3256 1 5 3413 1249
mp 3241 1249 3414
intro 3415
gen 3416
mp 3212 3229 3417
intro 3418
dne 3419
intro 3420
intro 3421
intro 3422
gen 3423
gen 3424
gen 3425
gen 3426
gen 3427
gen 3428
gen 3429
mp 1102 3195 3430
intro 3431
imp 444 792
imp 734 3433
all 3434
+ 412 17
+ 3436 1
= 3437 5
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
imp 3444 89
imp 734 3445
imp 3446 89
imp 3447 89
all 3448
+ 249 112
+ 3450 1
= 3451 5
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 795 3456
imp 3457 89
imp 3458 89
imp 734 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
spec 805 113 1249
spec 3464 5 3465
= 445 415
imp 3467 89
all 3468
imp 3469 89
+ 420 127
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 1077 268
imp 391 3479
all 3480
all 3481
imp 3482 89
imp 3478 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 1045 1016
imp 253 3492
all 3493
all 3494
imp 3495 89
all 3496
= 8 412
imp 3498 89
all 3499
imp 3500 89
imp 3501 792
imp 734 3502
all 3503
= 1447 5
imp 3505 89
all 3506
imp 3507 89
imp 1077 1016
imp 391 3509
all 3510
all 3511
imp 3512 89
all 3513
imp 3514 89
imp 3508 3515
imp 3504 3516
imp 734 3517
= 1544 5
imp 3519 89
all 3520
imp 3521 89
imp 2703 1016
imp 953 3523
all 3524
all 3525
imp 3526 89
all 3527
imp 3528 89
imp 3522 3529
imp 795 3530
imp 734 3531
all 3532
+ 269 1
= 3534 5
imp 3535 89
all 3536
imp 3537 89
= 1463 961
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 959 3543
imp 3544 89
imp 3545 1016
imp 953 3546
all 3547
all 3548
imp 3549 89
all 3550
imp 3551 89
imp 3538 3552
imp 795 3553
imp 734 3554
all 3555
all 3556
spec 1029 127 1249
spec 3557 112 3558
spec 3533 17 3559
spec 3518 1 3560
mp 734 3561 1249
mp 3435 3562 1249
= 1187 3436
imp 3564 89
all 3565
imp 3566 89
= 1447 3450
imp 3568 89
all 3569
imp 3570 89
imp 3455 3508
imp 3571 3572
= 1544 17
imp 3574 89
all 3575
imp 3576 89
imp 108 3522
imp 3577 3578
all 3579
+ 127 5
spec 125 127 1249
spec 3580 3581 3582
spec 3573 1 3583
= 3581 3581
spec 3565 5 1249
refl 3581
law 3587
mp 3585 3586 3588
intro 3589
mp 3567 3584 3590
mp 3441 3591 1249
mp 1691 3563 3592
* 653 5
s 3594
= 1738 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 412
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
imp 2703 268
imp 2532 3609
all 3610
all 3611
imp 3612 89
imp 3608 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
s 1859
= 445 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 127
= 5 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
= 127 2275
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 2273 3640
imp 3641 89
= 112 2275
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 2273 3647
imp 3648 89
imp 3642 3649
imp 391 3650
all 3651
all 3652
imp 3653 89
imp 3635 3654
imp 3655 89
imp 3656 89
all 3657
imp 3501 877
imp 734 3659
all 3660
= 8 249
imp 3662 89
all 3663
imp 3664 89
imp 3665 939
imp 734 3666
all 3667
* 653 127
s 3669
= 169 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 17
= 5 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 412 961
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 959 3688
imp 3689 89
imp 3690 975
imp 2532 3691
all 3692
all 3693
imp 3694 89
imp 3683 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 326 3700
imp 3668 3701
imp 379 3702
imp 326 833
imp 734 3704
all 3705
= 5 3262
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3260 3711
imp 3712 89
= 249 1038
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 1036 3718
imp 3719 89
= 112 1038
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 1036 3725
imp 3726 89
imp 3720 3727
imp 953 3728
all 3729
all 3730
imp 3731 89
imp 3713 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 444 3737
imp 3706 3738
imp 829 3739
all 3740
spec 991 1 1249
spec 990 5 3742
spec 3741 112 3743
spec 3703 17 3744
mp 226 3745 1249
mp 3661 3746 1249
= 3451 17
imp 3748 89
all 3749
imp 3750 89
= 113 3450
imp 3752 89
all 3753
imp 3754 89
+ 387 127
= 128 3756
imp 3757 89
all 3758
imp 3759 89
+ 3756 1
= 3761 5
imp 3762 89
all 3763
imp 3764 89
imp 3765 1001
imp 3760 3766
= 1187 17
imp 3768 89
all 3769
imp 3770 89
imp 108 1691
imp 3771 3772
all 3773
spec 125 17 1249
spec 3774 3436 3775
spec 3767 5 3776
+ 17 412
= 3778 3436
spec 3753 412 1249
+ 1 112
= 113 3781
spec 15 17 1249
spec 3782 412 3783
mp 3779 3780 3784
intro 3785
mp 3755 3777 3786
mp 3751 3787 1249
mp 117 3747 3788
* 1266 5
s 3790
= 1755 3791
imp 3792 89
all 3793
imp 3794 89
* 1 3791
+ 3796 249
= 17 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3795 3802
imp 3803 89
= 169 392
imp 3805 89
all 3806
imp 3807 89
imp 2726 268
imp 3808 3809
all 3810
all 3811
imp 3812 89
imp 3804 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
spec 3819 1 1249
imp 1077 3649
imp 391 3823
all 3824
all 3825
imp 3826 89
imp 3635 3827
imp 3828 89
spec 3616 17 1249
mp 3635 1249 1249
= 294 269
imp 3832 89
all 3833
imp 3834 89
= 412 2621
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 2619 3840
imp 3841 89
= 127 2621
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 2619 3847
imp 3848 89
imp 3842 3849
imp 3835 3850
= 412 1038
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 1036 3856
imp 3857 89
imp 3720 3858
imp 3808 3859
all 3860
spec 3861 5 1249
spec 3851 1 3862
mp 391 3863 1249
* 293 392
s 3865
= 7 3866
imp 3867 89
all 3868
imp 3869 89
* 1 3866
+ 3871 5
= 1193 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
imp 3879 3842
imp 3835 3880
imp 2726 3720
imp 3808 3882
all 3883
spec 3884 5 1249
spec 3881 1 3885
mp 391 3886 1249
mp 1077 3887 1249
mp 3642 3864 3888
intro 3889
intro 3890
gen 3891
gen 3892
mp 3826 3831 3893
intro 3894
mp 3829 3830 3895
intro 3896
mp 3618 3822 3897
intro 3898
intro 3899
mp 3653 1249 1249
intro 3901
intro 3902
mp 3655 1249 3903
intro 3904
dne 3905
mp 3653 3900 3906
intro 3907
intro 3831
intro 3909
mp 3655 1249 3910
intro 3911
dne 3912
mp 3635 3908 3913
intro 3914
mp 3656 3915 1249
mp 3821 1249 3916
intro 3917
gen 3918
mp 3658 3789 3919
intro 3920
dne 3921
mp 3621 1249 3922
intro 3923
gen 3924
mp 3497 3593 3925
intro 3926
dne 3927
intro 3928
mp 3441 1249 1249
intro 3930
intro 3931
mp 3443 1249 3932
intro 3933
dne 3934
mp 3441 3929 3935
intro 3936
mp 3435 1249 1249
intro 3938
intro 3939
mp 3443 1249 3940
intro 3941
dne 3942
mp 3435 3937 3943
intro 3944
mp 3444 1249 1249
intro 3946
intro 3947
mp 3446 1249 3948
intro 3949
dne 3950
mp 3444 3945 3951
intro 3952
mp 734 1249 1249
intro 3954
intro 3955
mp 3446 1249 3956
intro 3957
dne 3958
mp 734 3953 3959
intro 3960
mp 3447 3961 1249
mp 3491 1249 3962
intro 3963
gen 3964
mp 3449 3466 3965
intro 3966
dne 3967
gen 3968
gen 3969
gen 3970
gen 3971
mp 1062 3432 3972
intro 3973
= 169 127
imp 3975 89
all 3976
imp 3977 89
imp 1045 3649
imp 3978 3979
all 3980
all 3981
imp 3982 89
all 3983
imp 3984 89
imp 326 3985
all 3986
= 25 17
imp 3988 89
all 3989
imp 3990 89
spec 3986 5 1249
spec 92 5 1249
mp 3991 3992 3993
intro 3994
= 169 295
imp 3996 89
all 3997
imp 3998 89
imp 3999 3979
all 4000
all 4001
imp 4002 89
all 4003
imp 4004 89
imp 884 4005
imp 3986 4006
all 4007
= 2 17
imp 4009 89
all 4010
imp 4011 89
imp 577 1017
all 4013
all 4014
imp 4015 89
all 4016
imp 4017 89
imp 4012 4018
ind 3986
= 0 261
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 259 4025
imp 4026 89
imp 2282 4027
imp 577 4028
all 4029
all 4030
spec 4016 0 1249
= 169 17
imp 4033 89
all 4034
imp 4035 89
spec 181 5 1249
= 294 0
imp 4038 89
all 4039
imp 4040 89
imp 97 2600
imp 4041 4042
= 445 17
imp 4044 89
all 4045
imp 4046 89
= 445 5
imp 4048 89
all 4049
imp 4050 89
imp 108 4051
imp 4047 4052
all 4053
spec 125 6 1249
spec 4054 0 4055
spec 4043 5 4056
mp 577 4057 1249
spec 97 5 1249
mp 4012 4058 4059
mp 4036 4037 4060
intro 4061
dne 4062
intro 4063
intro 4064
gen 4065
gen 4066
mp 4031 4032 4067
intro 4068
intro 4069
mp 4019 4020 4070
= 169 413
imp 4072 89
all 4073
imp 4074 89
imp 1077 975
imp 4075 4076
all 4077
all 4078
imp 4079 89
all 4080
imp 4081 89
imp 2628 89
all 4083
imp 1045 89
all 4085
imp 4086 89
= 392 261
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 259 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
all 4097
spec 651 412 1249
spec 4098 127 4099
spec 4087 5 4100
imp 2703 3727
imp 657 4102
all 4103
all 4104
imp 4105 89
all 4106
imp 4107 89
* 295 412
s 4109
= 169 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 17
= 5 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 3858 3727
imp 253 4124
all 4125
all 4126
imp 4127 89
imp 4123 4128
imp 4129 89
imp 4130 89
all 4131
= 59 249
imp 4133 89
all 4134
imp 4135 89
imp 3501 4136
imp 734 4137
all 4138
* 413 249
s 4140
= 169 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 17
= 5 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
= 249 1070
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 1068 4159
imp 4160 89
= 112 1070
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 1068 4166
imp 4167 89
imp 4161 4168
imp 391 4169
all 4170
all 4171
imp 4172 89
imp 4154 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 3501 4178
imp 4139 4179
imp 1729 4180
= 222 249
imp 4182 89
all 4183
imp 4184 89
= 59 387
imp 4186 89
all 4187
imp 4188 89
imp 326 4189
imp 734 4190
all 4191
= 5 3234
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 3233 4197
imp 4198 89
= 387 2696
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 2694 4204
imp 4205 89
= 112 2696
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 2694 4211
imp 4212 89
imp 4206 4213
imp 953 4214
all 4215
all 4216
imp 4217 89
imp 4199 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 3665 4223
imp 4192 4224
imp 4185 4225
all 4226
= 269 961
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 959 4232
imp 4233 89
imp 4234 975
imp 953 4235
all 4236
all 4237
imp 4238 89
imp 949 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 326 4244
imp 942 4245
imp 379 4246
all 4247
all 4248
spec 991 5 1249
spec 4249 112 4250
spec 4227 17 4251
spec 4181 1 4252
mp 829 4253 1249
= 8 387
imp 4255 89
all 4256
imp 4257 89
imp 4258 4136
imp 734 4259
spec 4260 1 1249
mp 734 4261 1249
= 128 249
imp 4263 89
all 4264
imp 4265 89
= 25 412
imp 4267 89
all 4268
imp 4269 89
imp 1691 108
imp 4270 4271
spec 125 1 1249
spec 124 112 4273
spec 4272 412 4274
mp 444 4275 1249
mp 4266 4276 1249
mp 3665 4262 4277
intro 4278
intro 4279
gen 4280
mp 836 4254 4281
= 1544 127
imp 4283 89
all 4284
imp 4285 89
imp 3538 108
imp 2845 4287
spec 124 249 4273
spec 4288 112 4289
* 295 387
s 4291
= 7 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 5
= 269 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 8 269
imp 4306 89
all 4307
imp 4308 89
imp 4305 4309
= 8 392
imp 4311 89
all 4312
imp 4313 89
imp 1077 4314
all 4315
= 8 1193
imp 4317 89
all 4318
imp 4319 89
imp 3222 4320
all 4321
all 4322
spec 996 249 1249
spec 4323 412 4324
spec 4316 17 4325
spec 4310 1 4326
mp 2628 4327 1249
mp 4258 4290 4328
mp 4286 4329 1249
mp 444 4282 4330
imp 2726 4168
imp 1270 4332
all 4333
all 4334
imp 4335 89
all 4336
imp 4337 89
spec 4336 1 1249
= 5 412
imp 4340 89
= 294 387
imp 4342 89
all 4343
imp 4344 89
= 249 3360
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 3359 4350
imp 4351 89
= 127 3360
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 3359 4357
imp 4358 89
imp 4352 4359
imp 4345 4360
= 412 2696
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 2694 4366
imp 4367 89
imp 4206 4368
imp 2532 4369
all 4370
spec 4371 5 1249
spec 4361 1 4372
mp 253 4373 1249
* 293 1193
s 4375
= 7 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 5
= 1463 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
imp 4389 4352
imp 4345 4390
imp 2750 4206
imp 2532 4392
all 4393
spec 4394 5 1249
spec 4391 1 4395
mp 253 4396 1249
mp 2703 4397 1249
mp 3858 4374 4398
intro 4399
= 25 249
imp 4401 89
all 4402
imp 4403 89
spec 2849 412 2850
spec 2856 412 2857
mp 657 4406 1249
mp 4404 4405 4407
mp 4341 4408 1249
mp 253 4400 4409
mp 3727 1249 4410
intro 4411
* 6 269
s 4413
= 169 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 17
= 127 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
subst 2884 5 412 1249 2886
* 653 392
s 4429
= 7 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 5
= 1193 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
* 1266 269
s 4444
= 7 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 5
= 127 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
= 445 4430
imp 4459 89
all 4460
imp 4461 89
+ 4435 127
= 1193 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
* 1266 1193
s 4471
= 1738 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 412
= 1463 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
= 7 4472
imp 4486 89
all 4487
imp 4488 89
+ 4477 5
= 1463 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
= 127 1
imp 4497 4498
imp 4485 4499
* 1380 1463
s 4501
= 169 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 17
= 1554 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 7 4502
imp 4516 89
all 4517
imp 4518 89
+ 4507 5
= 1554 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 104
imp 4515 4528
all 4529
* 293 1554
s 4531
= 169 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 17
= 2781 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
= 7 4532
imp 4546 89
all 4547
imp 4548 89
+ 4537 5
= 2781 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 104
imp 4545 4558
all 4559
all 4560
= 2802 547
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 545 4566
imp 4567 89
= 2802 559
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 558 4573
imp 4574 89
imp 4575 104
imp 4568 4576
all 4577
all 4578
all 4579
spec 572 392 1249
spec 4580 269 4581
spec 4561 412 4582
spec 4530 112 4583
spec 4500 1 4584
mp 4470 4585 1249
mp 4443 4586 1249
subst 4458 112 1 4587 1249
intro 4588
* 6 1193
s 4590
= 169 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 17
= 1463 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
= 1 249
refl 412
law 4606
subst 4605 412 5 4428 4607
subst 4604 5 412 4608 1249
mp 4443 4589 4609
subst 4427 412 5 4428 4610
mp 3727 1249 4611
intro 4612
mp 4341 4412 4613
intro 4614
dne 4615
intro 4616
intro 4617
gen 4618
gen 4619
mp 4105 4339 4620
intro 4621
intro 4622
mp 4127 1249 1249
intro 4624
intro 4625
mp 4129 1249 4626
intro 4627
dne 4628
mp 4127 4623 4629
intro 4630
mp 4123 1249 1249
intro 4632
intro 4633
mp 4129 1249 4634
intro 4635
dne 4636
mp 4123 4631 4637
intro 4638
mp 4130 4639 1249
mp 4338 1249 4640
intro 4641
gen 4642
mp 4132 4331 4643
intro 4644
dne 4645
mp 4108 1249 4646
intro 4647
gen 4648
mp 4084 4101 4649
intro 4650
dne 4651
mp 4082 1249 4652
intro 4653
gen 4654
mp 3984 1808 4655
intro 4656
dne 4657
intro 4658
= 25 168
imp 4660 89
all 4661
imp 4662 89
imp 186 108
imp 4663 4664
spec 124 193 4273
spec 4665 17 4666
spec 102 1 1249
mp 102 4667 4668
mp 884 4669 1249
mp 326 4659 4670
intro 4671
intro 4672
gen 4673
mp 4008 4071 4674
mp 3987 3995 4675
intro 4676
intro 4677
intro 4678
gen 4679
gen 4680
gen 4681
gen 4682
mp 1030 3974 4683
intro 4684
mp 265 1249 1249
intro 4686
intro 4687
mp 267 1249 4688
intro 4689
dne 4690
+ 5 260
= 4692 127
spec 4268 260 1249
* 5 541
+ 17 4695
= 4696 1
= 1 412
refl 127
law 4699
subst 4698 127 261 1249 4700
= 25 42
spec 15 5 1249
spec 4702 260 4703
subst 4697 261 127 4701 4704
mp 4693 4694 4705
intro 4706
mp 4270 1249 4707
intro 4708
gen 4709
mp 264 4691 4710
intro 4711
dne 4712
intro 4713
gen 4714
gen 4715
gen 4716
gen 4717
mp 997 4685 4718
intro 4719
= 7 127
imp 4721 89
all 4722
imp 4723 89
* 6 412
s 4725
* 4726 1
* 4110 17
s 4728
= 4727 4729
imp 4730 89
all 4731
imp 4732 89
imp 4724 4733
all 4734
imp 4735 89
all 4736
imp 204 833
imp 734 4738
all 4739
* 6 249
s 4741
* 4742 1
* 2615 17
s 4744
= 4743 4745
imp 4746 89
all 4747
imp 4748 89
imp 884 4749
all 4750
imp 4751 89
all 4752
imp 4753 89
imp 4740 4754
imp 829 4755
spec 901 17 1249
spec 4756 5 4757
mp 379 4758 1249
mp 942 4759 1249
= 294 4110
imp 4761 89
all 4762
imp 4763 89
+ 4115 112
= 5 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 1045 3727
imp 253 4773
all 4774
all 4775
imp 4776 89
imp 4772 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
* 541 5
s 4783
* 540 412
+ 4785 17
* 4784 4786
+ 412 4787
= 4788 547
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 545 4793
imp 4794 89
* 4141 112
s 4796
* 4140 387
+ 4798 127
* 4797 4799
+ 387 4800
= 4801 961
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 959 4806
imp 4807 89
imp 968 4808
imp 953 4809
all 4810
all 4811
imp 4812 89
imp 4795 4813
imp 4814 89
s 526
* 254 127
+ 4817 5
* 4816 4818
+ 127 4819
spec 4780 4820 1249
= 25 540
imp 4822 89
all 4823
imp 4824 89
imp 121 2855
spec 175 5 1249
spec 4826 254 4827
= 128 540
imp 4829 89
all 4830
imp 4831 89
imp 1691 121
imp 1704 4833
= 128 17
imp 4835 89
all 4836
imp 4837 89
imp 108 1001
imp 4838 4839
all 4840
spec 125 5 1249
spec 4841 112 4842
spec 4834 254 4843
mp 1687 4844 1249
+ 2490 1
= 4846 540
imp 4847 89
all 4848
imp 4849 89
= 128 2490
imp 4851 89
all 4852
imp 4853 89
* 51 412
= 1187 4855
imp 4856 89
all 4857
imp 4858 89
+ 4855 1
= 4860 5
imp 4861 89
all 4862
imp 4863 89
imp 4864 1691
imp 4859 4865
= 1447 17
imp 4867 89
all 4868
imp 4869 89
imp 108 3508
imp 4870 4871
all 4872
spec 125 112 1249
spec 4873 2467 4874
spec 4866 254 4875
= 112 2467
imp 4498 1691
spec 110 112 1249
spec 4878 2467 4879
= 1 2490
spec 56 112 1249
refl 2467
law 4883
subst 4881 2467 112 4882 4884
mp 4877 4880 4885
mp 4854 4876 4886
= 222 293
imp 4888 89
all 4889
imp 4890 89
= 222 295
imp 4892 89
all 4893
imp 4894 89
= 4860 296
imp 4896 89
all 4897
imp 4898 89
imp 1691 4899
imp 4895 4900
= 222 413
imp 4902 89
all 4903
imp 4904 89
+ 2083 1
= 4906 414
imp 4907 89
all 4908
imp 4909 89
imp 108 4910
imp 4905 4911
all 4912
= 4906 148
imp 4914 89
all 4915
imp 4916 89
imp 108 4917
imp 379 4918
all 4919
all 4920
spec 157 51 1249
spec 4921 168 4922
spec 4913 112 4923
spec 4901 112 4924
spec 628 17 1249
mp 4891 4925 4926
mp 1683 4927 1719
mp 4850 4887 4928
mp 4832 4845 4929
mp 4825 4828 4930
mp 545 1249 4931
* 1 4818
+ 4933 127
* 4934 255
+ 4935 5
= 4820 4936
spec 4790 4934 1249
s 916
* 4939 4786
+ 412 4940
* 1 4786
+ 4942 412
* 4943 541
+ 4944 17
= 4941 4945
* 4110 1
s 4947
* 4109 249
+ 4949 5
* 4948 4950
+ 249 4951
* 1 4950
+ 4953 249
* 4954 4110
+ 4955 5
= 4952 4956
all 4957
* 4141 1
s 4959
* 4140 17
+ 4961 5
* 4960 4962
+ 17 4963
* 1 4962
+ 4965 17
* 4966 4141
+ 4967 5
= 4964 4968
all 4969
all 4970
spec 914 254 1249
spec 4971 127 4972
spec 4958 5 4973
spec 4946 1 4974
mp 4937 4938 4975
intro 4976
mp 4792 4932 4977
intro 4978
mp 4795 1249 4979
* 955 1
= 4981 4800
imp 4982 89
all 4983
imp 4984 89
* 3197 1
= 4986 5
imp 4987 89
all 4988
imp 4989 89
+ 269 5
= 4991 3234
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 3233 4996
imp 4997 89
imp 4990 4998
imp 3241 4999
+ 4949 112
* 4729 5001
= 169 3243
imp 5003 89
all 5004
imp 5005 89
+ 3248 17
= 392 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
* 3243 1
= 5015 5
imp 5016 89
all 5017
imp 5018 89
+ 392 5
= 5020 5007
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5006 5025
imp 5026 89
imp 5019 5027
imp 5014 5028
all 5029
= 169 3866
imp 5031 89
all 5032
imp 5033 89
+ 3871 17
= 1193 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
* 3866 1
= 5043 5
imp 5044 89
all 5045
imp 5046 89
+ 1193 5
= 5048 5035
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5034 5053
imp 5054 89
imp 5047 5055
imp 5042 5056
all 5057
all 5058
= 1463 547
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 545 5064
imp 5065 89
+ 1463 5
= 5067 547
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 545 5072
imp 5073 89
imp 920 5074
imp 5066 5075
all 5076
all 5077
all 5078
spec 934 249 1249
spec 5079 412 5080
spec 5059 5 5081
spec 5030 1 5082
spec 5000 5002 5083
mp 968 5084 1249
= 4981 4797
imp 5086 89
all 5087
imp 5088 89
* 653 387
s 5090
* 5091 127
s 5092
= 4986 5093
imp 5094 89
all 5095
imp 5096 89
* 5093 5
= 4986 5098
imp 5099 89
all 5100
imp 5101 89
imp 5097 5102
= 5015 17
imp 5104 89
all 5105
imp 5106 89
= 5015 69
imp 5108 89
all 5109
imp 5110 89
imp 5107 5111
all 5112
spec 777 4726 1249
spec 5113 4729 5114
spec 5103 5001 5115
= 7 249
imp 5117 89
all 5118
imp 5119 89
* 6 387
s 5121
* 5122 1
= 5123 5093
imp 5124 89
all 5125
imp 5126 89
imp 5120 5127
spec 5128 5 1249
mp 953 5129 1249
mp 5089 5116 5130
mp 4985 5085 5131
intro 5132
intro 5133
gen 5134
gen 5135
mp 4812 4980 5136
intro 5137
mp 4815 4821 5138
intro 5139
mp 4782 1249 5140
intro 5141
gen 5142
mp 4737 4760 5143
intro 5144
dne 5145
intro 5146
intro 5147
intro 5148
gen 5149
gen 5150
gen 5151
gen 5152
mp 992 4720 5153
intro 5154
mp 545 1249 1249
intro 5156
intro 5157
mp 553 1249 5158
intro 5159
dne 5160
mp 545 1249 5161
mp 551 1249 1249
intro 5163
intro 5164
mp 553 1249 5165
intro 5166
dne 5167
+ 249 17
= 5169 4765
imp 5170 89
all 5171
imp 5172 89
= 4947 17
imp 5174 89
all 5175
+ 387 112
+ 4146 127
= 5177 5178
imp 5179 89
all 5180
imp 5181 89
* 8 4110
+ 5183 112
= 5169 5184
spec 5180 8 1249
* 18 4141
+ 5187 127
= 3781 5188
* 5 4110
+ 5190 112
= 1 387
refl 249
law 5193
subst 5192 249 5191 1249 5194
* 17 4141
+ 5196 127
+ 5197 1
= 5198 5188
= 1 112
* 4141 5
= 1 5201
refl 4947
law 5203
subst 5202 4947 17 1249 5204
refl 17
law 5206
subst 5200 17 4947 5205 5207
+ 5197 5201
= 5209 1
* 1 1302
* 1 412
* 5 1302
+ 446 112
+ 5213 5214
+ 5 5215
+ 5212 5216
+ 5211 5217
+ 1 5218
= 1 5188
= 5188 1
+ 5213 446
+ 5 5222
+ 5212 5223
+ 5211 5224
+ 1 5225
+ 5226 112
* 5 1416
* 17 1416
* 17 249
+ 5229 5230
+ 17 5231
+ 578 5232
+ 5228 5233
+ 5 5234
+ 5235 127
= 5236 1
+ 5225 112
+ 1 5238
+ 5234 127
+ 5 5240
= 5241 8
= 5240 1
+ 5224 112
+ 5211 5244
+ 5233 127
+ 5228 5246
+ 5228 1
= 5247 5248
= 5246 1
+ 5223 112
+ 5212 5251
+ 5232 127
+ 578 5253
+ 578 1
= 5254 5255
= 5253 1
+ 5222 112
+ 5 5258
+ 5231 127
+ 17 5260
= 5261 25
+ 5231 1
+ 5230 1
+ 5229 5264
= 5263 5265
* 112 1494
+ 5267 5
+ 5268 1
+ 5267 8
= 5269 5270
all 5271
spec 23 5213 1249
spec 5272 446 5273
spec 5266 112 5274
refl 5259
law 5276
subst 5262 5258 5215 5275 5277
+ 5232 1
+ 17 5263
= 5279 5280
+ 112 8
= 159 5282
all 5283
spec 23 5 1249
spec 5284 5222 5285
spec 5281 112 5286
subst 5257 5259 5216 5278 5287
refl 5252
law 5289
subst 5256 5251 5216 5288 5290
+ 5233 1
+ 578 5279
= 5292 5293
* 17 387
+ 5295 5
+ 5296 1
+ 5295 8
= 5297 5298
all 5299
spec 23 5212 1249
spec 5300 5223 5301
spec 5294 112 5302
subst 5250 5252 5217 5291 5303
refl 5245
law 5305
subst 5249 5244 5217 5304 5306
+ 5234 1
+ 5228 5292
= 5308 5309
* 17 1494
+ 5311 5
+ 5312 1
+ 5311 8
= 5313 5314
all 5315
spec 23 5211 1249
spec 5316 5224 5317
spec 5310 112 5318
subst 5243 5245 5218 5307 5319
refl 5239
law 5321
subst 5242 5238 5218 5320 5322
+ 5235 1
+ 5 5308
= 5324 5325
spec 23 1 1249
spec 22 5225 5327
spec 5326 112 5328
subst 5237 5239 5219 5323 5329
= 5188 2115
= 5187 1
+ 1302 412
+ 51 5333
* 13 5334
+ 5 17
+ 1416 249
+ 51 5337
* 5336 5338
= 5339 1
+ 5211 5212
+ 1 5341
+ 5342 5223
+ 5228 578
+ 5 5344
+ 5345 5232
= 5346 1
+ 5341 5223
+ 1 5348
+ 5344 5232
+ 5 5350
= 5351 8
+ 5344 1
+ 5228 5255
= 5353 5354
spec 5316 5212 5317
spec 5355 5223 5356
refl 5349
law 5358
subst 5352 5348 5225 5357 5359
+ 5345 1
+ 5 5353
= 5361 5362
spec 22 5341 5327
spec 5363 5223 5364
subst 5347 5349 5226 5360 5365
* 1 5334
* 5 5334
+ 5367 5368
* 5 5338
* 17 5338
+ 5370 5371
= 5372 1
+ 5342 5368
+ 5345 5371
= 5375 5361
= 5371 1
* 5 51
* 5 5333
+ 5378 5379
* 17 51
* 17 5337
+ 5381 5382
= 5383 1
+ 5 5379
+ 17 5382
= 5386 25
+ 1416 1
* 17 5388
+ 5229 70
= 5389 5390
* 112 8
+ 148 766
= 5392 5393
all 5394
spec 74 5 1249
spec 5395 1302 5396
spec 5391 412 5397
refl 5385
law 5399
subst 5387 5379 5222 5398 5400
+ 1 5382
= 5383 5402
spec 53 5 1249
refl 5380
law 5405
subst 5403 5378 5 5404 5406
subst 5384 5385 5223 5401 5407
* 17 222
+ 5381 70
= 5409 5410
spec 5395 51 5396
spec 5411 5333 5412
subst 5377 5380 5223 5408 5413
refl 5374
law 5415
subst 5376 5368 5223 5414 5416
+ 1 5371
= 5372 5418
= 5370 1
* 1 5333
+ 52 5421
* 5 5337
+ 5378 5423
= 5424 1
+ 1 5421
+ 5 5423
= 5427 8
* 5 5388
+ 5228 59
= 5429 5430
spec 74 1 1249
spec 73 1302 5432
spec 5431 412 5433
refl 5426
law 5435
subst 5428 5421 5341 5434 5436
+ 1 5423
= 5424 5438
spec 53 1 1249
refl 5422
law 5441
subst 5439 52 1 5440 5442
subst 5425 5426 5342 5437 5443
* 5 222
+ 5378 59
= 5445 5446
spec 73 51 5432
spec 5447 5333 5448
subst 5420 5422 5342 5444 5449
refl 5369
law 5451
subst 5419 5367 5342 5450 5452
subst 5373 5374 5343 5417 5453
* 5336 1
+ 59 70
= 5455 5456
spec 80 1 1249
spec 79 5 5458
spec 5457 5334 5459
subst 5340 5369 5343 5454 5460
subst 5340 5343 5226 5366 5461
* 13 4110
* 5336 4141
= 5464 5455
= 4141 1
+ 5333 51
+ 5337 51
= 5468 1
+ 51 412
+ 1302 5470
+ 1416 222
+ 51 5388
= 5472 5473
+ 1494 8
+ 1494 1
+ 5 5476
= 5475 5477
all 5478
spec 34 1302 1249
spec 5479 51 5480
spec 5474 412 5481
+ 412 51
+ 1302 5483
+ 249 51
+ 1416 5485
= 5486 5388
+ 1 249
= 1447 5488
spec 15 412 1249
spec 5489 51 5490
refl 5484
law 5492
subst 5487 5483 5470 5491 5493
+ 5337 1
+ 1416 1447
= 5495 5496
+ 1494 5
+ 5498 1
= 5499 5475
all 5500
spec 23 1302 1249
spec 5501 412 5502
spec 5497 51 5503
subst 5469 5484 5471 5494 5504
subst 5469 5471 5334 5482 5505
s 5333
= 1 5468
+ 5333 0
s 5509
+ 5337 0
s 5511
= 5512 193
add0 5333
law 5514
refl 5510
law 5516
subst 5513 5509 5333 5515 5517
addS 5333 0
law 5519
subst 5469 5510 5507 5518 5520
refl 5467
law 5522
subst 5508 5467 5507 5521 5523
= 4141 193
= 4140 1
* 2079 412
* 5470 249
= 5528 1
+ 412 1302
spec 5489 1302 5490
+ 4855 1302
* 51 249
+ 5533 1416
+ 1 1416
= 5534 5535
spec 56 412 1249
refl 5532
law 5538
subst 5536 4855 412 5537 5539
* 5470 1
* 412 1
+ 55 5542
= 5541 5543
spec 2106 127 2107
spec 5544 412 5545
subst 5529 5532 5530 5540 5546
subst 5529 5530 5333 5531 5547
* 1 249
= 4140 5549
= 413 1
+ 1 412
= 1187 5552
spec 15 127 1249
spec 5553 51 5554
= 1 5483
= 5483 1
+ 412 0
s 5558
= 5559 193
add0 127
law 5561
refl 2125
law 5563
subst 5560 2124 127 5562 5564
addS 127 0
law 5566
subst 5557 2125 295 5565 5567
refl 2119
law 5569
subst 5556 2119 295 5568 5570
subst 5551 2119 2079 5555 5571
refl 4109
law 5573
subst 5550 295 2079 5572 5574
subst 5526 5527 5333 5548 5575
refl 4110
law 5577
subst 5525 4109 5333 5576 5578
subst 5466 5507 5467 5524 5579
subst 5466 5467 5334 5506 5580
refl 5463
law 5582
subst 5465 4110 5334 5581 5583
= 5187 4146
spec 4702 1 4703
refl 5183
law 5587
subst 5585 8 13 5586 5588
subst 5332 5463 5335 5584 5589
subst 5332 5335 5226 5462 5590
refl 5184
law 5592
subst 5331 5183 5226 5591 5593
subst 5221 5227 5219 5330 5594
subst 5220 5184 5219 5595 5593
+ 5216 5342
+ 5230 127
+ 5229 5598
+ 17 5599
+ 5600 5345
= 5601 1
+ 5212 5215
+ 5211 5603
+ 1 5604
+ 5 5605
+ 578 5599
+ 5228 5607
+ 5 5608
+ 17 5609
= 5610 1
+ 5 5604
+ 1 5612
+ 17 5608
+ 5 5614
= 5615 8
= 5614 1
+ 5 5603
+ 5211 5618
+ 17 5607
+ 5228 5620
= 5621 5248
+ 17 5255
+ 578 25
= 5623 5624
+ 5 113
= 5282 5626
all 5627
spec 34 5 1249
spec 5628 5212 5629
spec 5625 5215 5630
refl 5619
law 5632
subst 5622 5618 5217 5631 5633
+ 17 5248
+ 5228 25
= 5635 5636
spec 5628 5211 5629
spec 5637 5603 5638
subst 5617 5619 5218 5634 5639
refl 5613
law 5641
subst 5616 5612 5218 5640 5642
spec 5628 1 5629
spec 32 5604 5644
subst 5611 5613 5219 5643 5645
+ 5215 5342
+ 5 5647
+ 5599 5345
+ 17 5649
= 5650 25
= 5649 1
+ 5212 5214
+ 5211 5653
+ 1 5654
+ 5213 5655
+ 578 5598
+ 5228 5657
+ 5 5658
+ 5229 5659
= 5660 1
+ 5213 5654
+ 1 5662
+ 5229 5658
+ 5 5664
= 5665 8
= 5664 1
+ 5213 5653
+ 5211 5668
+ 5229 5657
+ 5228 5670
= 5671 5248
+ 5229 5255
+ 5229 1
+ 578 5674
= 5673 5675
+ 5267 1
+ 5 5677
= 5270 5678
all 5679
spec 34 5213 1249
spec 5680 5212 5681
spec 5676 5214 5682
refl 5669
law 5684
subst 5672 5668 5603 5683 5685
+ 5229 5248
+ 5228 5674
= 5687 5688
spec 5680 5211 5681
spec 5689 5653 5690
subst 5667 5669 5604 5686 5691
refl 5663
law 5693
subst 5666 5662 5604 5692 5694
+ 5229 8
+ 5 5674
= 5696 5697
spec 5680 1 5681
spec 5698 5654 5699
subst 5661 5663 5605 5695 5700
+ 5214 5342
+ 5213 5702
+ 5598 5345
+ 5229 5704
= 5705 5674
= 5704 1
+ 5212 112
+ 5211 5708
+ 1 5709
+ 446 5710
+ 578 127
+ 5228 5712
+ 5 5713
+ 5230 5714
= 5715 1
+ 446 5709
+ 1 5717
+ 5230 5713
+ 5 5719
= 5720 8
= 5719 1
+ 446 5708
+ 5211 5723
+ 5230 5712
+ 5228 5725
= 5726 5248
+ 5230 5255
+ 578 5264
= 5728 5729
+ 1615 8
+ 1615 1
+ 5 5732
= 5731 5733
all 5734
spec 34 446 1249
spec 5735 5212 5736
spec 5730 112 5737
refl 5724
law 5739
subst 5727 5723 5653 5738 5740
+ 5230 5248
+ 5228 5264
= 5742 5743
spec 5735 5211 5736
spec 5744 5708 5745
subst 5722 5724 5654 5741 5746
refl 5718
law 5748
subst 5721 5717 5654 5747 5749
+ 5230 8
+ 5 5264
= 5751 5752
spec 5735 1 5736
spec 5753 5709 5754
subst 5716 5718 5655 5750 5755
+ 112 5342
+ 446 5757
+ 127 5345
+ 5230 5759
= 5760 5264
= 5759 1
+ 112 5341
+ 1 5763
+ 127 5344
+ 5 5765
= 5766 8
= 5765 1
+ 112 5212
+ 5211 5769
+ 127 578
+ 5228 5771
= 5772 5248
spec 2116 5212 2117
refl 5770
law 5775
subst 5773 5769 5708 5774 5776
+ 127 5248
+ 5228 128
= 5778 5779
+ 412 8
+ 5 1187
= 5781 5782
all 5783
spec 34 112 1249
spec 5784 5211 5785
spec 5780 5212 5786
subst 5768 5770 5709 5777 5787
refl 5764
law 5789
subst 5767 5763 5709 5788 5790
+ 127 8
+ 5 128
= 5792 5793
spec 5784 1 5785
spec 5794 5341 5795
subst 5762 5764 5710 5791 5796
refl 5758
law 5798
subst 5761 5757 5710 5797 5799
+ 5598 1
+ 5230 128
= 5801 5802
+ 1615 5
+ 5804 1
= 5805 5731
all 5806
spec 23 446 1249
spec 5807 112 5808
spec 5803 5342 5809
subst 5707 5758 5711 5800 5810
subst 5707 5711 5655 5756 5811
refl 5703
law 5813
subst 5706 5702 5655 5812 5814
+ 5599 1
+ 5229 5801
= 5816 5817
spec 5272 5214 5273
spec 5818 5342 5819
subst 5652 5703 5656 5815 5820
subst 5652 5656 5605 5701 5821
refl 5648
law 5823
subst 5651 5647 5605 5822 5824
+ 5600 1
+ 17 5816
= 5826 5827
spec 5284 5215 5285
spec 5828 5342 5829
subst 5602 5648 5606 5825 5830
subst 5602 5606 5219 5646 5831
+ 5216 4947
+ 5600 5201
= 5834 5826
= 5201 1
* 5334 1
* 5338 5
= 5838 1
* 5333 1
+ 55 5840
* 5337 5
+ 234 5842
= 5843 1
+ 1 5840
+ 5 5842
= 5846 8
= 5842 1
* 1302 1
+ 5849 5542
* 1416 5
* 249 5
+ 5851 5852
= 5853 1
+ 5211 5542
+ 5228 5852
= 5856 5248
* 249 1
= 5858 5549
spec 66 412 1249
spec 5859 1 5860
refl 5855
law 5862
subst 5857 5542 5212 5861 5863
+ 1 5852
= 5853 5865
= 5851 1
* 127 5212
* 412 578
= 5869 1
* 1937 412
* 446 1
* 5 5542
= 5872 5873
spec 86 1 1249
spec 85 127 5875
spec 5874 412 5876
* 1936 412
* 1706 249
= 5879 5549
= 5542 5212
spec 66 127 1249
spec 5881 1 5882
refl 5878
law 5884
subst 5880 1936 1937 5883 5885
= 1 5879
* 1706 1
* 412 59
= 5888 5889
* 5852 1
* 249 59
= 5891 5892
all 5893
spec 86 127 1249
spec 5894 1 5895
spec 5890 412 5896
subst 5887 5878 5868 5897 5885
subst 5870 5878 5871 5886 5898
subst 5870 5871 5211 5877 5899
* 127 5542
* 412 5852
= 5902 5542
refl 5901
law 5904
subst 5903 5542 5212 5861 5905
* 1416 1
* 412 5858
= 5907 5908
spec 5894 412 5895
spec 5909 1 5910
subst 5867 5901 5868 5906 5911
subst 5867 5868 5211 5900 5912
refl 5850
law 5914
subst 5866 5849 5211 5913 5915
subst 5854 5855 5341 5864 5916
* 5337 1
+ 5907 5858
= 5918 5919
* 5498 1
* 1494 1
+ 5922 59
= 5921 5923
all 5924
spec 80 1302 1249
spec 5925 412 5926
spec 5920 1 5927
subst 5848 5850 5341 5917 5928
refl 5845
law 5930
subst 5847 5840 5341 5929 5931
+ 1 5842
= 5843 5933
spec 56 1 1249
refl 5841
law 5936
subst 5934 55 1 5935 5937
subst 5844 5845 5342 5932 5938
* 5338 1
+ 55 5918
= 5940 5941
spec 2106 5333 2107
spec 5942 1 5943
subst 5839 5841 5342 5939 5944
= 5201 64
subst 5946 4110 5334 5581 5204
subst 5836 5837 5342 5945 5947
refl 5833
law 5949
subst 5835 4947 5342 5948 5950
+ 1 5201
= 5209 5952
= 5197 1
= 5197 2115
= 5196 1
= 5196 70
refl 5190
law 5958
subst 5957 4110 5334 5581 5959
subst 5956 5368 5223 5414 5960
refl 5191
law 5962
subst 5955 5190 5223 5961 5963
subst 5954 5251 5216 5288 5964
+ 5191 4947
refl 5966
law 5967
subst 5953 5191 5216 5965 5968
subst 5210 5833 5597 5951 5969
subst 5210 5597 5219 5832 5970
subst 5210 5219 5184 5596 5971
subst 5199 4947 17 5208 5972
subst 5189 5191 249 5195 5973
mp 5185 5186 5974
intro 5975
mp 5182 1249 5976
intro 5977
gen 5978
mp 5176 1249 5979
intro 5980
dne 5981
mp 5173 1249 5982
intro 5983
gen 5984
mp 550 5168 5985
intro 5986
dne 5987
mp 925 5162 5988
intro 5989
intro 5990
intro 5991
gen 5992
gen 5993
gen 5994
gen 5995
gen 5996
mp 935 5155 5997
intro 5998
* 127 112
+ 6000 17
* 297 6001
+ 112 6002
= 6003 1
* 1 362
* 1 1258
* 112 112
* 17 6007
* 1 6008
+ 17 1258
+ 5 6010
+ 6009 6011
+ 6006 6012
+ 6005 6013
+ 64 6014
* 5 6001
+ 6016 112
* 6017 295
+ 6018 17
= 1 6019
= 6019 1
+ 6009 6010
+ 6006 6022
+ 6005 6023
+ 64 6024
+ 6025 5
* 5 17
* 5 1928
* 5 1261
* 127 127
* 112 6030
* 5 6031
+ 112 1261
+ 6032 6033
+ 6029 6034
+ 6028 6035
+ 6027 6036
+ 6037 17
= 6038 1
+ 6024 5
+ 64 6040
+ 6036 17
+ 6027 6042
+ 6027 1
= 6043 6044
= 6042 1
+ 6023 5
+ 6005 6047
+ 6035 17
+ 6028 6049
+ 6028 1
= 6050 6051
= 6049 1
+ 6022 5
+ 6006 6054
+ 6034 17
+ 6029 6056
+ 6029 1
= 6057 6058
= 6056 1
+ 6010 5
+ 6009 6061
+ 6033 17
+ 6032 6063
+ 6032 1
= 6064 6065
= 6063 1
+ 5 1258
+ 17 6068
+ 112 25
+ 17 113
= 6070 6071
all 5794
spec 34 17 1249
spec 6073 5 6074
spec 6072 1258 6075
+ 1258 5
+ 17 6077
+ 1261 17
+ 112 6079
= 6080 113
+ 1261 1
+ 1 1261
= 6082 6083
spec 15 1258 1249
spec 6084 5 6085
refl 6078
law 6087
subst 6081 6077 6068 6086 6088
+ 6033 1
+ 112 6082
= 6090 6091
+ 3581 1
= 6093 5792
all 6094
spec 23 17 1249
spec 6095 1258 6096
spec 6092 5 6097
subst 6067 6078 6069 6089 6098
subst 6067 6069 6011 6076 6099
refl 6062
law 6101
subst 6066 6061 6011 6100 6102
+ 6034 1
+ 6032 6090
= 6104 6105
* 412 412
* 127 6107
* 17 6108
+ 6109 5
+ 6110 1
+ 6109 8
= 6111 6112
all 6113
spec 23 6009 1249
spec 6114 6010 6115
spec 6106 5 6116
subst 6060 6062 6012 6103 6117
refl 6055
law 6119
subst 6059 6054 6012 6118 6120
+ 6035 1
+ 6029 6104
= 6122 6123
* 17 1302
+ 6125 5
+ 6126 1
+ 6125 8
= 6127 6128
all 6129
spec 23 6006 1249
spec 6130 6022 6131
spec 6124 5 6132
subst 6053 6055 6013 6121 6133
refl 6048
law 6135
subst 6052 6047 6013 6134 6136
+ 6036 1
+ 6028 6122
= 6138 6139
* 17 1103
+ 6141 5
+ 6142 1
+ 6141 8
= 6143 6144
all 6145
spec 23 6005 1249
spec 6146 6023 6147
spec 6140 5 6148
subst 6046 6048 6014 6137 6149
refl 6041
law 6151
subst 6045 6040 6014 6150 6152
+ 6037 1
+ 6027 6138
= 6154 6155
+ 6077 1
+ 1258 8
= 6157 6158
all 6159
spec 23 64 1249
spec 6160 6024 6161
spec 6156 5 6162
subst 6039 6041 6015 6153 6163
= 6019 42
= 6018 1
+ 6006 17
+ 64 6167
* 6168 2077
+ 6029 112
+ 6027 6170
* 6171 2079
= 6172 1
+ 64 6005
+ 6174 6023
+ 6027 6028
+ 6176 1
+ 6027 6051
= 6177 6178
spec 6160 6005 6161
spec 6179 6023 6180
* 64 2077
* 6167 2077
+ 6182 6183
* 6027 2079
* 6170 2079
+ 6185 6186
= 6187 1
+ 6174 6183
+ 6176 6186
= 6190 6177
= 6186 1
+ 6006 6009
+ 6193 6010
+ 6029 6032
+ 6195 1
+ 6029 6065
= 6196 6197
spec 6130 6009 6131
spec 6198 6010 6199
* 6006 2077
* 17 2077
+ 6201 6202
* 6029 2079
* 112 2079
+ 6204 6205
= 6206 1
+ 6193 6202
+ 6195 6205
= 6209 6196
= 6205 1
+ 5381 1258
* 112 51
+ 6213 1261
= 6214 6083
spec 53 17 1249
refl 6212
law 6217
subst 6215 5381 17 6216 6218
* 112 222
+ 6213 766
= 6220 6221
* 127 8
+ 1694 1936
= 6223 6224
all 6225
spec 74 17 1249
spec 6226 51 6227
spec 6222 112 6228
subst 6211 6212 6010 6219 6229
refl 6208
law 6231
subst 6210 6202 6010 6230 6232
+ 1 6205
= 6206 6234
= 6204 1
* 6006 51
* 6006 112
+ 6237 6238
* 6029 51
* 6029 127
+ 6240 6241
= 6242 1
+ 6006 6238
+ 6029 6241
= 6245 6058
= 6241 1
* 1258 112
* 1 6248
* 1261 127
* 5 6250
= 6251 59
* 1261 1
* 112 1936
= 6253 6254
* 1694 1
* 127 59
= 6256 6257
all 6258
spec 86 17 1249
spec 6259 112 6260
spec 6255 112 6261
refl 6249
law 6263
subst 6252 6248 6008 6262 6264
* 6029 1
* 5 6253
= 6266 6267
spec 85 1258 5875
spec 6268 112 6269
subst 6247 6249 6009 6265 6270
refl 6244
law 6272
subst 6246 6238 6009 6271 6273
+ 1 6241
= 6242 6275
spec 53 6006 1249
refl 6239
law 6278
subst 6276 6237 6006 6277 6279
subst 6243 6244 6193 6274 6280
* 6029 222
+ 6240 6266
= 6282 6283
* 6125 8
* 6125 5
* 6125 1
+ 6286 6287
= 6285 6288
all 6289
spec 74 6006 1249
spec 6290 51 6291
spec 6284 112 6292
subst 6236 6239 6193 6281 6293
refl 6203
law 6295
subst 6235 6201 6193 6294 6296
subst 6207 6208 6194 6233 6297
* 6170 1
+ 6266 766
= 6299 6300
* 6126 1
+ 6287 59
= 6302 6303
all 6304
spec 80 6006 1249
spec 6305 17 6306
spec 6301 2077 6307
subst 6192 6203 6194 6298 6308
subst 6192 6194 6023 6200 6309
refl 6189
law 6311
subst 6191 6183 6023 6310 6312
+ 1 6186
= 6187 6314
= 6185 1
* 64 51
* 64 112
+ 6317 6318
* 6027 51
* 6027 127
+ 6320 6321
= 6322 1
+ 64 6318
+ 6027 6321
= 6325 6044
* 6027 1
* 5 70
= 6327 6328
spec 85 5 5875
spec 6329 112 6330
refl 6324
law 6332
subst 6326 6318 6005 6331 6333
+ 1 6321
= 6322 6335
spec 53 64 1249
refl 6319
law 6338
subst 6336 6317 64 6337 6339
subst 6323 6324 6174 6334 6340
* 6027 222
+ 6320 6327
= 6342 6343
* 1258 8
* 1258 5
* 1258 1
+ 6346 6347
= 6345 6348
all 6349
spec 74 64 1249
spec 6350 51 6351
spec 6344 112 6352
subst 6316 6319 6174 6341 6353
refl 6184
law 6355
subst 6315 6182 6174 6354 6356
subst 6188 6189 6175 6313 6357
* 6171 1
+ 6327 6299
= 6359 6360
* 6077 1
+ 6347 59
= 6362 6363
all 6364
spec 80 64 1249
spec 6365 6167 6366
spec 6361 2077 6367
subst 6173 6184 6175 6358 6368
subst 6173 6175 6025 6181 6369
* 6168 293
* 6171 295
= 6372 6359
refl 6371
law 6374
subst 6373 293 2077 2138 6375
* 1 295
= 6018 6377
= 6017 1
+ 64 6006
+ 6380 17
+ 6027 6029
+ 6382 1
+ 6027 6058
= 6383 6384
spec 6160 6006 6161
spec 6385 17 6386
= 6017 3781
= 6016 1
* 1 6068
* 5 25
+ 6027 59
= 6391 6392
spec 73 5 5432
spec 6393 1258 6394
= 6016 59
= 6001 1
= 6001 42
spec 1938 17 1939
refl 904
law 6400
subst 6398 818 1258 6399 6401
subst 6397 6077 6068 6086 6402
refl 907
law 6404
subst 6396 904 6068 6403 6405
subst 6389 6390 6380 6395 6406
refl 908
law 6408
subst 6388 907 6380 6407 6409
subst 6379 6381 6168 6387 6410
refl 909
law 6412
subst 6378 908 6168 6411 6413
subst 6166 6371 6169 6376 6414
subst 6166 6169 6025 6370 6415
refl 910
law 6417
subst 6165 909 6025 6416 6418
subst 6021 6026 6015 6164 6419
subst 6020 910 6015 6420 6418
+ 6009 6068
+ 6006 6422
+ 6005 6423
+ 64 6424
+ 17 6425
+ 17 1261
+ 6032 6427
+ 6029 6428
+ 6028 6429
+ 6027 6430
+ 112 6431
= 6432 1
+ 17 6424
+ 64 6434
+ 112 6430
+ 6027 6436
= 6437 6044
= 6436 1
+ 17 6423
+ 6005 6440
+ 112 6429
+ 6028 6442
= 6443 6051
= 6442 1
+ 17 6422
+ 6006 6446
+ 112 6428
+ 6029 6448
= 6449 6058
= 6448 1
+ 6009 6069
+ 112 6427
+ 6032 6453
= 6454 6065
refl 6452
law 6456
subst 6455 6069 6011 6076 6457
+ 112 6065
+ 6032 113
= 6459 6460
spec 6073 6009 6074
spec 6461 6068 6462
subst 6451 6452 6012 6458 6463
refl 6447
law 6465
subst 6450 6446 6012 6464 6466
+ 112 6058
+ 6029 113
= 6468 6469
spec 6073 6006 6074
spec 6470 6422 6471
subst 6445 6447 6013 6467 6472
refl 6441
law 6474
subst 6444 6440 6013 6473 6475
+ 112 6051
+ 6028 113
= 6477 6478
spec 6073 6005 6074
spec 6479 6423 6480
subst 6439 6441 6014 6476 6481
refl 6435
law 6483
subst 6438 6434 6014 6482 6484
+ 112 6044
+ 6027 113
= 6486 6487
spec 6073 64 6074
spec 6488 6424 6489
subst 6433 6435 6015 6485 6490
= 6003 113
= 6002 1
+ 1 719
+ 51 6494
* 6495 6068
+ 5 327
+ 51 6497
* 6498 6427
= 6499 1
+ 6005 6193
+ 64 6501
+ 6068 6502
+ 6028 6195
+ 6027 6504
+ 6427 6505
= 6506 1
+ 6009 1258
+ 6006 6508
+ 6005 6509
+ 64 6510
+ 5 6511
+ 6032 1261
+ 6029 6513
+ 6028 6514
+ 6027 6515
+ 17 6516
= 6517 1
+ 5 6510
+ 64 6519
+ 17 6515
+ 6027 6521
= 6522 6044
= 6521 1
+ 5 6509
+ 6005 6525
+ 17 6514
+ 6028 6527
= 6528 6051
= 6527 1
+ 5 6508
+ 6006 6531
+ 17 6513
+ 6029 6533
= 6534 6058
+ 17 6065
+ 6032 25
= 6536 6537
spec 5628 6009 5629
spec 6538 1258 6539
refl 6532
law 6541
subst 6535 6531 6422 6540 6542
+ 17 6058
+ 6029 25
= 6544 6545
spec 5628 6006 5629
spec 6546 6508 6547
subst 6530 6532 6423 6543 6548
refl 6526
law 6550
subst 6529 6525 6423 6549 6551
+ 17 6051
+ 6028 25
= 6553 6554
spec 5628 6005 5629
spec 6555 6509 6556
subst 6524 6526 6424 6552 6557
refl 6520
law 6559
subst 6523 6519 6424 6558 6560
+ 17 6044
+ 6027 25
= 6562 6563
spec 5628 64 5629
spec 6564 6510 6565
subst 6518 6520 6425 6561 6566
+ 1258 6502
+ 5 6568
+ 1261 6505
+ 17 6570
= 6571 25
= 6570 1
+ 1258 6501
+ 64 6574
+ 1261 6504
+ 6027 6576
= 6577 6044
= 6576 1
+ 1258 6193
+ 6005 6580
+ 1261 6195
+ 6028 6582
= 6583 6051
= 6582 1
+ 1258 6009
+ 6006 6586
+ 1261 6032
+ 6029 6588
= 6589 6058
spec 6084 6009 6085
refl 6587
law 6592
subst 6590 6586 6508 6591 6593
+ 1261 6058
+ 6029 6082
= 6595 6596
+ 1302 8
+ 1302 1
+ 5 6599
= 6598 6600
all 6601
spec 34 1258 1249
spec 6602 6006 6603
spec 6597 6009 6604
subst 6585 6587 6509 6594 6605
refl 6581
law 6607
subst 6584 6580 6509 6606 6608
+ 1261 6051
+ 6028 6082
= 6610 6611
spec 6602 6005 6603
spec 6612 6193 6613
subst 6579 6581 6510 6609 6614
refl 6575
law 6616
subst 6578 6574 6510 6615 6617
+ 1261 6044
+ 6027 6082
= 6619 6620
spec 6602 64 6603
spec 6621 6501 6622
subst 6573 6575 6511 6618 6623
refl 6569
law 6625
subst 6572 6568 6511 6624 6626
+ 6427 1
+ 17 6082
= 6628 6629
spec 5284 1258 5285
spec 6630 6502 6631
subst 6507 6569 6512 6627 6632
subst 6507 6512 6425 6567 6633
* 51 6068
* 6494 6068
+ 6635 6636
* 51 6427
* 6497 6427
+ 6638 6639
= 6640 1
+ 6068 6636
+ 6427 6639
= 6643 6628
= 6639 1
+ 6005 6009
+ 6380 6646
+ 6028 6032
+ 6382 6648
= 6649 1
+ 6006 6646
+ 64 6651
+ 6029 6648
+ 6027 6653
= 6654 6044
+ 6029 6051
+ 6028 6058
= 6656 6657
+ 6125 1
+ 5 6659
= 6128 6660
all 6661
spec 34 6006 1249
spec 6662 6005 6663
spec 6658 6009 6664
refl 6652
law 6666
subst 6655 6651 6501 6665 6667
spec 6385 6646 6386
subst 6650 6652 6502 6668 6669
* 719 6068
+ 6390 6671
* 5 6427
* 327 6427
+ 6673 6674
= 6675 1
+ 6380 6671
+ 6382 6674
= 6678 6383
= 6674 1
* 719 5
* 719 1258
+ 6681 6682
* 327 17
* 327 1261
+ 6684 6685
= 6686 1
+ 6005 6682
+ 6028 6685
= 6689 6051
= 6685 1
* 112 1258
* 1 6692
* 127 1261
* 5 6694
= 6695 59
= 6694 1
* 818 112
* 6000 127
= 6699 1937
refl 6698
law 6701
subst 6700 818 1258 6399 6702
= 1 6699
* 6000 1
* 127 766
= 6705 6706
all 5890
spec 86 112 1249
spec 6708 17 6709
spec 6707 112 6710
subst 6704 6698 6692 6711 6702
subst 6697 6698 6248 6703 6712
subst 6697 6248 6008 6262 6713
refl 6693
law 6715
subst 6696 6692 6008 6714 6716
* 327 1
* 5 1936
= 6718 6719
spec 85 112 5875
spec 6720 1258 6721
subst 6691 6693 6009 6717 6722
refl 6688
law 6724
subst 6690 6682 6009 6723 6725
+ 1 6685
= 6686 6727
= 6684 1
* 1 148
* 5 146
= 6731 59
refl 6730
law 6733
subst 6732 148 362 1940 6734
spec 6720 5 6721
subst 6729 6730 6005 6735 6736
refl 6683
law 6738
subst 6728 6681 6005 6737 6739
subst 6687 6688 6646 6726 6740
* 327 25
+ 6684 6718
= 6742 6743
* 1692 8
* 1692 1
+ 1730 6746
= 6745 6747
all 6748
spec 74 719 1249
spec 6749 5 6750
spec 6744 1258 6751
subst 6680 6683 6646 6741 6752
refl 6677
law 6754
subst 6679 6671 6646 6753 6755
+ 1 6674
= 6675 6757
refl 6672
law 6759
subst 6758 6390 6380 6395 6760
subst 6676 6677 6647 6756 6761
* 6497 1
+ 59 6718
= 6763 6764
spec 79 719 5458
spec 6765 6068 6766
subst 6645 6672 6647 6762 6767
subst 6645 6647 6502 6670 6768
refl 6642
law 6770
subst 6644 6636 6502 6769 6771
+ 1 6639
= 6640 6773
= 6638 1
* 51 1258
+ 234 6776
* 51 1261
+ 2083 6778
= 6779 1
+ 5 6776
+ 17 6778
= 6782 25
spec 56 1258 1249
refl 6781
law 6785
subst 6783 6776 1258 6784 6786
+ 1 6778
= 6779 6788
refl 6777
law 6790
subst 6789 234 5 2094 6791
subst 6780 6781 6068 6787 6792
* 51 25
+ 2083 55
= 6794 6795
* 51 8
+ 234 55
= 6797 6798
all 6799
spec 74 51 1249
spec 6800 5 6801
spec 6796 1258 6802
subst 6775 6777 6068 6793 6803
refl 6637
law 6805
subst 6774 6635 6068 6804 6806
subst 6641 6642 6503 6772 6807
* 6498 1
+ 55 6763
= 6809 6810
spec 2106 6494 2107
spec 6811 6068 6812
subst 6500 6637 6503 6808 6813
subst 6500 6503 6425 6634 6814
* 6495 904
* 6498 6001
= 6817 6809
refl 6816
law 6819
subst 6818 904 6068 6403 6820
* 1 6001
= 6002 6822
= 297 1
+ 6494 51
+ 6497 51
= 6826 1
+ 51 719
+ 1 6828
+ 5 222
+ 51 8
= 6830 6831
spec 34 1 1249
spec 33 51 6833
spec 6832 719 6834
+ 719 51
+ 1 6836
+ 327 51
+ 5 6838
= 6839 8
+ 1 327
= 1337 6841
spec 15 719 1249
spec 6842 51 6843
refl 6837
law 6845
subst 6840 6836 6828 6844 6846
+ 6497 1
+ 5 1337
= 6848 6849
spec 22 719 5327
spec 6850 51 6851
subst 6827 6837 6829 6847 6852
subst 6827 6829 6495 6835 6853
s 6494
= 1 6826
+ 6494 0
s 6857
+ 6497 0
s 6859
= 6860 193
add0 6494
law 6862
refl 6858
law 6864
subst 6861 6857 6494 6863 6865
addS 6494 0
law 6867
subst 6827 6858 6855 6866 6868
refl 6825
law 6870
subst 6856 6825 6855 6869 6871
= 297 193
= 296 1
* 2077 1
* 2079 5
= 6876 1
+ 55 766
+ 234 1694
= 6879 1
+ 1 766
+ 5 1694
= 6882 8
spec 1938 1 1939
refl 6881
law 6885
subst 6883 766 719 6884 6886
+ 1 1694
= 6879 6888
refl 6878
law 6890
subst 6889 55 1 5935 6891
subst 6880 6881 6494 6887 6892
spec 2101 1 2108
subst 6877 6878 6494 6893 6894
= 296 64
refl 499
law 6897
subst 6896 293 2077 2138 6898
subst 6874 6875 6494 6895 6899
refl 903
law 6901
subst 6873 499 6494 6900 6902
subst 6824 6855 6825 6872 6903
subst 6824 6825 6495 6854 6904
refl 905
law 6906
subst 6823 903 6495 6905 6907
subst 6493 6816 6496 6821 6908
subst 6493 6496 6425 6815 6909
refl 906
law 6911
subst 6492 905 6425 6910 6912
subst 6004 6426 6015 6491 6913
subst 6004 6015 910 6421 6914
gen 6915
gen 6916
gen 6917
gen 6918
mp 915 5999 6919
intro 6920
imp 884 4733
all 6922
imp 6923 89
all 6924
imp 6925 89
imp 204 6926
all 6927
spec 6927 1 1249
spec 92 1 1249
mp 92 6929 6930
intro 6931
imp 511 4733
all 6933
imp 6934 89
all 6935
imp 6936 89
imp 358 6937
imp 6927 6938
all 6939
= 7 0
imp 6941 89
all 6942
imp 6943 89
imp 6944 893
all 6945
imp 6946 89
all 6947
imp 6948 89
imp 97 6949
ind 6927
* 6 112
s 6952
* 6953 1
* 255 0
s 6955
= 6954 6956
imp 6957 89
all 6958
imp 6959 89
imp 6944 6960
all 6961
spec 6947 0 1249
spec 181 1 1249
imp 97 186
imp 577 6965
= 294 17
imp 6967 89
all 6968
imp 6969 89
imp 108 2600
imp 6970 6971
all 6972
spec 125 193 1249
spec 6973 0 6974
spec 6966 1 6975
mp 6944 6976 1249
spec 97 1 1249
mp 97 6977 6978
mp 180 6964 6979
intro 6980
dne 6981
intro 6982
gen 6983
mp 6962 6963 6984
intro 6985
intro 6986
mp 6950 6951 6987
spec 4665 5 4666
mp 102 6989 4668
mp 358 6990 1249
mp 204 1249 6991
= 7 295
imp 6993 89
all 6994
imp 6995 89
* 4141 17
s 6997
= 4743 6998
imp 6999 89
all 7000
imp 7001 89
imp 6996 7002
all 7003
imp 7004 89
all 7005
imp 7006 89
* 845 5
= 7008 4948
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
= 113 112
imp 7015 89
all 7016
imp 7017 89
* 955 5
= 7019 4960
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 4724 7026
imp 1683 7027
imp 4139 7028
imp 1729 7029
imp 3665 4189
imp 734 7031
all 7032
* 1032 5
s 4986
= 7034 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 358 7042
imp 4270 7043
imp 7033 7044
imp 4185 7045
all 7046
= 222 387
imp 7048 89
all 7049
imp 7050 89
= 59 269
imp 7052 89
all 7053
imp 7054 89
imp 444 7055
imp 734 7056
all 7057
* 1064 5
* 3342 1
s 7060
= 7059 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 358 7068
imp 840 7069
imp 7058 7070
imp 7051 7071
all 7072
all 7073
spec 861 112 1249
spec 7074 17 7075
spec 7047 17 7076
spec 7030 5 7077
mp 829 7078 1249
mp 836 7079 1249
spec 92 17 1249
mp 7018 7080 7081
mp 1085 7082 1249
= 7 413
imp 7084 89
all 7085
imp 7086 89
* 5091 17
s 7088
= 5123 7089
imp 7090 89
all 7091
imp 7092 89
imp 7087 7093
all 7094
imp 7095 89
all 7096
imp 7097 89
= 7 653
imp 7099 89
all 7100
imp 7101 89
* 4414 1
* 4445 17
s 7104
= 7103 7105
imp 7106 89
all 7107
imp 7108 89
imp 7102 7109
all 7110
imp 7111 89
all 7112
imp 7113 89
* 127 7089
+ 7115 17
* 5091 7116
s 7117
= 5123 7118
imp 7119 89
all 7120
imp 7121 89
imp 7087 7122
all 7123
* 17 4948
+ 7125 1
spec 7112 7126 1249
* 1064 1
= 7128 5
imp 7129 89
all 7130
imp 7131 89
s 5201
* 4797 7133
* 112 7133
+ 7135 5
* 4141 7136
s 7137
= 1 7118
* 5091 1
s 7140
* 127 7141
+ 7142 1
* 5091 7143
s 7144
* 5093 7141
= 7145 7146
* 4445 1
s 7148
* 5 7149
+ 7150 1
* 4445 7151
s 7152
* 4445 5
s 7154
* 7155 7149
= 7153 7156
all 7157
spec 872 4141 1249
spec 7158 112 7159
spec 7147 5 7160
refl 7138
law 7162
subst 7139 7138 7134 7161 7163
= 1 127
imp 7165 89
* 5093 7089
= 5123 7167
imp 7168 89
all 7169
imp 7170 89
* 4445 412
s 7172
= 7128 7173
imp 7174 89
all 7175
imp 7176 89
* 7173 5
= 7128 7178
imp 7179 89
all 7180
imp 7181 89
imp 7177 7182
= 5043 17
imp 7184 89
all 7185
imp 7186 89
= 5043 69
imp 7188 89
all 7189
imp 7190 89
imp 7187 7191
all 7192
* 193 249
s 7194
spec 777 7195 1249
spec 7193 4797 7196
spec 7183 7133 7197
= 7 412
imp 7199 89
all 7200
imp 7201 89
= 7103 7173
imp 7203 89
all 7204
imp 7205 89
imp 5120 7206
spec 7207 1 1249
spec 210 1 1249
spec 209 127 7209
spec 780 1 1249
spec 779 127 7211
mp 7087 7212 1249
mp 3501 7210 7213
mp 7166 7214 1249
mp 7202 7208 7215
mp 5127 7198 7216
mp 7171 1249 7217
intro 7218
* 4445 112
s 7220
* 7173 7221
= 7103 7222
imp 7223 89
all 7224
imp 7225 89
= 1 5
refl 1
law 7228
subst 7227 1 127 1249 7229
* 653 269
s 7231
* 7232 1
= 7233 5
imp 7234 89
all 7235
imp 7236 89
* 7133 4797
= 1 7167
* 5093 1
* 1 5093
= 7240 7241
spec 66 4797 1249
spec 7242 7133 7243
refl 7134
law 7245
subst 7239 7134 7238 7244 7246
* 3312 1
= 7248 7089
imp 7249 89
all 7250
imp 7251 89
= 7233 7221
imp 7253 89
all 7254
imp 7255 89
* 7221 5
= 7233 7257
imp 7258 89
all 7259
imp 7260 89
imp 7256 7261
* 1266 392
s 7263
* 7264 1
= 7265 17
imp 7266 89
all 7267
imp 7268 89
= 7265 69
imp 7270 89
all 7271
imp 7272 89
imp 7269 7273
all 7274
spec 777 3283 1249
spec 7275 7133 7276
spec 7262 4797 7277
* 3283 17
= 7279 7133
spec 7250 17 1249
mp 7280 7281 1249
intro 7282
mp 7252 7278 7283
subst 7237 7238 7134 7247 7284
subst 7226 127 1 7230 7285
mp 7171 1249 7286
intro 7287
mp 7166 7219 7288
intro 7289
dne 7290
subst 7132 7134 7138 7164 7291
intro 7292
gen 7293
mp 7124 7127 7294
intro 7295
mp 7114 1249 7296
intro 7297
gen 7298
mp 7011 1249 7299
intro 7300
dne 7301
mp 7098 1249 7302
intro 7303
gen 7304
mp 7014 7083 7305
intro 7306
dne 7307
mp 7007 1249 7308
intro 7309
gen 7310
mp 6925 6992 7311
intro 7312
dne 7313
intro 7314
intro 7315
gen 7316
mp 6940 6988 7317
mp 6928 6932 7318
intro 7319
intro 7320
gen 7321
gen 7322
mp 902 6921 7323
intro 7324
* 17 1890
+ 7326 5
* 112 7327
s 7328
= 7329 1
* 17 17
* 5 7331
* 1 7332
+ 2111 6027
+ 7333 7334
+ 51 7335
s 818
* 7337 1890
= 1 7338
= 7338 1
+ 51 6027
+ 51 2111
* 7341 7342
+ 51 1258
* 7344 1924
= 7345 1
+ 7333 6027
+ 7342 7347
* 5 6008
+ 7349 1258
+ 1924 7350
= 7351 1
+ 2111 7347
+ 51 7353
+ 362 7350
+ 51 7355
= 7356 222
+ 7349 1
+ 362 7358
+ 362 1
+ 7349 7360
= 7359 7361
+ 1928 8
+ 5 1929
= 7363 7364
all 7365
spec 34 2111 1249
spec 7366 7333 7367
spec 7362 6027 7368
refl 7354
law 7370
subst 7357 7353 7335 7369 7371
+ 1924 1
+ 51 7360
= 7373 7374
+ 2102 1
= 7376 6831
all 7377
spec 23 51 1249
spec 7378 2111 7379
spec 7375 7347 7380
subst 7352 7354 7336 7372 7381
* 51 7342
* 6027 7342
+ 7383 7384
* 51 1924
* 1258 1924
+ 7386 7387
= 7388 1
+ 7342 7384
+ 1924 7387
= 7391 7373
= 7387 1
+ 6027 7333
+ 1258 1
+ 1 1258
= 7395 7396
spec 15 6027 1249
spec 7397 7333 7398
* 6027 2111
+ 6320 7400
* 1258 51
* 1258 362
+ 7402 7403
= 7404 1
+ 6027 7400
+ 1258 7403
= 7407 7395
= 7403 1
* 1 7331
* 5 7410
* 5 6007
* 17 7412
= 7413 1
* 64 7331
spec 6329 7331 6330
* 59 7331
* 69 6007
* 1 6007
= 7418 7419
= 70 2111
spec 66 5 1249
spec 7421 1 7422
refl 7417
law 7424
subst 7420 59 64 7423 7425
= 1 7418
* 148 1
* 112 59
= 7428 7429
all 7430
spec 86 5 1249
spec 7431 1 7432
spec 84 7331 7433
subst 7427 7417 7411 7434 7425
subst 7414 7417 7415 7426 7435
subst 7414 7415 7333 7416 7436
* 17 2111
* 5 7438
* 112 362
* 17 7440
= 7441 70
= 7440 1
* 2111 17
* 362 1
* 5 766
= 7445 7446
spec 85 17 5875
spec 7447 17 7448
* 70 17
* 148 112
= 7451 719
= 766 719
spec 66 17 1249
spec 7453 1 7454
refl 7450
law 7456
subst 7452 70 2111 7455 7457
= 1 7451
spec 6259 1 6260
spec 7430 17 7460
subst 7459 7450 7438 7461 7457
subst 7443 7450 7444 7458 7462
subst 7443 7444 7410 7449 7463
refl 7439
law 7465
subst 7442 7438 7410 7464 7466
* 17 766
= 6347 7468
spec 7431 17 7432
spec 7469 2111 7470
subst 7409 7439 7411 7467 7471
subst 7409 7411 7333 7437 7472
refl 7406
law 7474
subst 7408 7400 7333 7473 7475
+ 1 7403
= 7404 7477
spec 53 6027 1249
refl 7401
law 7480
subst 7478 6320 6027 7479 7481
subst 7405 7406 7394 7476 7482
* 1258 222
+ 7402 6347
= 7484 7485
* 1261 8
* 1261 5
+ 7488 6253
= 7487 7489
all 7490
spec 74 6027 1249
spec 7491 51 7492
spec 7486 2111 7493
subst 7393 7401 7394 7483 7494
subst 7393 7394 7347 7399 7495
refl 7390
law 7497
subst 7392 7384 7347 7496 7498
+ 1 7387
= 7388 7500
= 7386 1
* 51 51
* 51 2111
+ 7503 7504
* 51 362
+ 7503 7506
= 7507 1
+ 51 7504
+ 51 7506
= 7510 222
spec 56 2111 1249
refl 7509
law 7513
subst 7511 7504 2111 7512 7514
+ 1 7506
= 7507 7516
spec 56 51 1249
refl 7505
law 7519
subst 7517 7503 51 7518 7520
subst 7508 7509 7342 7515 7521
* 51 222
+ 7503 55
= 7523 7524
spec 6800 51 6801
spec 7525 2111 7526
subst 7502 7505 7342 7522 7527
refl 7385
law 7529
subst 7501 7383 7342 7528 7530
subst 7389 7390 7348 7499 7531
* 7344 1
+ 55 6347
= 7533 7534
spec 2106 6027 2107
spec 7535 7342 7536
subst 7346 7385 7348 7532 7537
subst 7346 7348 7336 7382 7538
* 7341 863
* 7344 1890
= 7541 7533
= 1890 1
+ 2111 51
+ 1 362
= 7360 7545
spec 15 2111 1249
spec 7546 51 7547
s 2111
= 1 1927
= 1927 1
+ 2111 0
s 7552
= 1951 193
add0 2111
law 7555
refl 7553
law 7557
subst 7554 7552 2111 7556 7558
addS 2111 0
law 7560
subst 7551 7553 7549 7559 7561
refl 7544
law 7563
subst 7550 7544 7549 7562 7564
= 1890 193
refl 863
law 7567
subst 7566 70 2111 7455 7568
subst 7543 7549 7544 7565 7569
subst 7543 7544 7342 7548 7570
refl 7540
law 7572
subst 7542 863 7342 7571 7573
* 1 1890
= 7338 7575
= 7337 1
+ 6027 51
spec 7397 51 7398
s 6027
+ 1258 51
= 1 7581
= 7581 1
+ 6027 0
s 7584
+ 1258 0
s 7586
= 7587 193
add0 6027
law 7589
refl 7585
law 7591
subst 7588 7584 6027 7590 7592
addS 6027 0
law 7594
subst 7583 7585 7580 7593 7595
refl 7578
law 7597
subst 7582 7578 7580 7596 7598
= 7337 193
spec 7453 5 7454
refl 868
law 7602
subst 7600 69 6027 7601 7603
subst 7577 7580 7578 7599 7604
subst 7577 7578 7341 7579 7605
refl 869
law 7607
subst 7576 868 7341 7606 7608
subst 7340 7540 7343 7574 7609
subst 7340 7343 7336 7539 7610
subst 7339 869 7336 7611 7608
+ 7335 51
+ 362 1258
+ 7349 7614
+ 7615 51
= 7616 1
+ 51 7334
+ 7333 7618
+ 7349 222
+ 51 7358
= 7620 7621
* 17 6031
+ 7623 8
+ 7623 1
+ 5 7625
= 7624 7626
all 7627
spec 34 7333 1249
spec 7628 51 7629
spec 7622 7334 7630
+ 7334 51
+ 7333 7632
+ 7614 51
+ 7349 7634
= 7635 7358
= 7634 1
+ 2111 7341
+ 362 222
= 7639 7374
spec 7366 51 7367
spec 7640 6027 7641
+ 2111 7578
+ 362 7581
= 7644 7360
refl 7643
law 7646
subst 7645 7578 7341 7579 7647
+ 7614 1
+ 362 7395
= 7649 7650
+ 1928 5
+ 7652 1
= 7653 7363
all 7654
spec 23 2111 1249
spec 7655 6027 7656
spec 7651 51 7657
subst 7637 7643 7638 7648 7658
subst 7637 7638 7618 7642 7659
refl 7633
law 7661
subst 7636 7632 7618 7660 7662
+ 7615 1
+ 7349 7649
= 7664 7665
+ 7623 5
+ 7667 1
= 7668 7624
all 7669
spec 23 7333 1249
spec 7670 7334 7671
spec 7666 51 7672
subst 7617 7633 7619 7663 7673
subst 7617 7619 7336 7631 7674
s 7335
= 1 7616
+ 7335 0
s 7678
+ 7615 0
s 7680
= 7681 193
add0 7335
law 7683
refl 7679
law 7685
subst 7682 7678 7335 7684 7686
addS 7335 0
law 7688
subst 7617 7679 7676 7687 7689
refl 7613
law 7691
subst 7677 7613 7676 7690 7692
= 7329 193
= 7328 1
* 1 6027
+ 7696 5
+ 1 7697
* 17 7698
* 5 1258
+ 7700 17
+ 5 7701
* 112 7702
= 7703 1
* 17 7697
+ 70 7705
* 112 7701
+ 148 7707
= 7708 1
+ 2111 7705
+ 362 7707
= 7711 7360
= 7707 1
* 17 7696
+ 7714 69
* 112 7700
+ 7716 818
= 7717 1
+ 7333 69
+ 7349 818
= 7720 7358
refl 7719
law 7722
subst 7721 69 6027 7601 7723
+ 1 818
= 7717 7725
= 7716 1
* 17 6027
* 1 7728
* 5 6692
= 7730 59
= 6692 1
* 6027 17
spec 7469 17 7470
* 69 17
= 6698 719
refl 7735
law 7737
subst 7736 69 6027 7601 7738
= 1 6698
* 818 1
* 112 70
= 7741 7742
spec 6259 5 6260
spec 7743 17 7744
subst 7740 7735 7728 7745 7738
subst 7732 7735 7733 7739 7746
subst 7732 7733 7332 7734 7747
refl 7729
law 7749
subst 7731 7728 7332 7748 7750
* 2111 6027
spec 7447 6027 7448
* 70 6027
* 148 1258
= 7755 6006
refl 7754
law 7757
subst 7756 70 2111 7455 7758
= 1 7755
spec 7430 6027 7460
subst 7760 7754 7714 7761 7758
subst 7727 7754 7752 7759 7762
subst 7727 7752 7729 7753 7763
subst 7727 7729 7333 7751 7764
refl 7715
law 7766
subst 7726 7714 7333 7765 7767
subst 7718 7719 7347 7724 7768
+ 7700 1
* 112 7770
+ 7716 766
= 7771 7772
spec 6226 7696 6227
spec 7773 5 7774
subst 7713 7715 7347 7769 7775
refl 7710
law 7777
subst 7712 7705 7347 7776 7778
+ 1 7707
= 7708 7780
refl 7706
law 7782
subst 7781 70 2111 7455 7783
subst 7709 7710 7353 7779 7784
spec 6226 1 6227
spec 5394 7697 7786
subst 7704 7706 7353 7785 7787
subst 7704 7353 7335 7369 7788
= 7328 766
= 7327 1
+ 7697 1
+ 7701 5
= 7793 1
+ 7696 13
+ 7700 8
+ 5 7770
= 7796 7797
* 17 1261
+ 7799 8
+ 7799 1
+ 5 7801
= 7800 7802
all 7803
spec 34 7696 1249
spec 7804 1 7805
spec 7798 5 7806
+ 7696 8
+ 7700 18
= 7809 7770
refl 7808
law 7811
subst 7810 8 13 5586 7812
+ 7701 1
+ 7700 25
= 7814 7815
+ 7799 5
+ 7817 1
= 7818 7800
all 7819
spec 23 7696 1249
spec 7820 5 7821
spec 7816 1 7822
subst 7794 7808 7795 7813 7823
subst 7794 7795 7698 7807 7824
= 7327 13
= 7326 1
* 5 7342
* 17 1924
= 7829 1
+ 5 7696
spec 4702 7696 4703
* 5 2111
+ 5378 7833
* 17 362
+ 5381 7835
= 7836 1
+ 5 7833
+ 17 7835
= 7839 25
= 7835 1
* 64 17
spec 6329 17 6330
* 59 17
* 69 112
= 7845 719
refl 7844
law 7847
subst 7846 59 64 7423 7848
= 1 7845
spec 84 17 7433
subst 7850 7844 7833 7851 7848
subst 7841 7844 7842 7849 7852
subst 7841 7842 7696 7843 7853
refl 7838
law 7855
subst 7840 7833 7696 7854 7856
+ 1 7835
= 7836 7858
refl 7834
law 7860
subst 7859 5378 5 5404 7861
subst 7837 7838 7831 7857 7862
spec 5411 2111 5412
subst 7830 7834 7831 7863 7864
subst 7830 7831 7697 7832 7865
= 7326 70
refl 864
law 7868
subst 7867 863 7342 7571 7869
subst 7827 7828 7697 7866 7870
refl 865
law 7872
subst 7826 864 7697 7871 7873
subst 7791 7792 7698 7825 7874
refl 866
law 7876
subst 7790 865 7698 7875 7877
subst 7695 7699 7335 7789 7878
refl 867
law 7880
subst 7694 866 7335 7879 7881
subst 7330 7676 7613 7693 7882
subst 7330 7613 7336 7675 7883
subst 7330 7336 869 7612 7884
gen 7885
gen 7886
gen 7887
mp 873 7325 7888
intro 7889
* 2615 5
* 3283 1
s 7892
= 7891 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
= 58 412
imp 7901 89
all 7902
spec 4138 193 1249
spec 628 1 1249
mp 628 7904 7905
= 113 127
imp 7907 89
all 7908
imp 7909 89
imp 1001 186
imp 3978 7911
spec 6973 17 6974
spec 7912 112 7913
+ 193 5
= 7915 17
spec 882 5 1249
+ 6 17
= 7918 1
+ 51 13
+ 168 5
= 1 7921
= 7921 1
+ 51 17
+ 7924 5
= 7925 1
+ 51 18
= 7927 222
refl 6831
law 7929
subst 7928 8 13 5586 7930
+ 7924 1
+ 51 25
= 7932 7933
spec 7378 5 7379
spec 7934 1 7935
subst 7926 6831 7920 7931 7936
= 7921 13
= 168 1
+ 5 51
spec 4702 51 4703
+ 17 51
= 1 7942
= 7942 1
+ 5 0
s 7945
+ 17 0
s 7947
= 7948 193
add0 5
law 7950
refl 7946
law 7952
subst 7949 7945 5 7951 7953
addS 5 0
law 7955
subst 7944 7946 6 7954 7956
refl 7940
law 7958
subst 7943 7940 6 7957 7959
subst 7939 7940 2102 7941 7960
refl 7
law 7962
subst 7938 6 2102 7961 7963
subst 7923 7376 7920 7937 7964
subst 7922 7 7920 7965 7963
+ 222 5
spec 7378 1 7379
spec 7377 5 7968
= 7918 42
= 6 1
spec 15 1 1249
spec 14 51 7972
= 1 7940
= 7940 1
+ 1 0
s 7976
= 7946 193
add0 1
law 7979
refl 7977
law 7981
subst 7978 7976 1 7980 7982
addS 1 0
law 7984
subst 7975 7977 193 7983 7985
refl 1934
law 7987
subst 7974 1934 193 7986 7988
subst 7971 1934 222 7973 7989
refl 7915
law 7991
subst 7970 193 222 7990 7992
subst 7919 7967 7920 7969 7993
subst 7919 7920 7 7966 7994
subst 7919 7 17 1249 7995
mp 7916 7917 7996
intro 7997
mp 884 7914 7998
mp 7910 7999 1249
mp 4724 7906 8000
* 4292 5
s 7248
= 8002 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
* 2615 1
* 2614 2614
* 2614 8012
s 8013
= 8011 8014
imp 8015 89
all 8016
= 222 2614
imp 8018 89
all 8019
imp 8020 89
spec 816 841 1249
= 222 296
imp 8023 89
all 8024
imp 8025 89
imp 734 8026
imp 4895 8027
spec 741 168 1249
spec 8028 412 8029
mp 4891 8030 4926
mp 4185 8031 1249
mp 8021 8022 8032
* 413 269
s 8034
* 8035 5
s 7233
= 8036 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
* 295 4291
* 1846 8045
+ 8046 5
* 4292 8047
= 8048 8003
imp 8049 89
all 8050
imp 8051 89
* 293 2614
* 1889 8053
+ 8054 1
spec 8042 8055 1249
* 2615 8055
* 3283 8054
s 8058
= 8057 8059
spec 8050 8054 1249
= 8048 1
* 2615 8054
+ 8063 8011
* 4292 8046
+ 8065 8002
= 8066 1
+ 8063 8014
* 4291 4291
* 4291 8069
s 8070
+ 8065 8071
= 8072 1
* 954 8054
s 8074
+ 8063 8075
* 3196 8046
s 8077
+ 8065 8078
= 8079 1
+ 2615 954
* 8081 8054
s 8082
+ 4292 3196
* 8084 8046
s 8085
* 1 8046
s 8087
= 8086 8088
= 1 3312
= 3312 1
+ 293 168
* 8092 249
s 8093
+ 295 293
* 8095 387
s 8096
= 8097 1
+ 2614 954
s 8099
= 1 8084
+ 4292 1
+ 4291 1
s 8103
= 8102 8104
spec 11 2614 1249
spec 8105 954 8106
refl 8081
law 8108
subst 8101 8081 8100 8107 8109
= 8097 193
* 8095 1
+ 483 499
= 8112 8113
+ 413 5
* 8115 1
* 413 1
+ 8117 59
= 8116 8118
all 8119
spec 80 293 1249
spec 8120 168 8121
spec 8114 249 8122
refl 8094
law 8124
subst 8111 8093 8099 8123 8125
subst 8098 8100 8081 8110 8126
* 1 387
s 8128
= 3312 8129
+ 293 17
s 8131
= 1 8095
addS 293 17
law 8134
refl 8092
law 8136
subst 8133 8092 8132 8135 8137
= 413 193
+ 295 112
= 1 8140
refl 8131
law 8142
subst 8141 8131 127 1249 8143
refl 295
law 8145
subst 8139 127 8131 8144 8146
subst 5551 8132 8092 8138 8147
refl 3283
law 8149
subst 8130 295 8092 8148 8150
subst 8091 8094 8081 8127 8151
subst 8090 3283 8081 8152 8150
refl 8083
law 8154
subst 8089 8081 3283 8153 8155
+ 8063 8074
s 8157
+ 8065 8077
s 8159
= 8160 193
= 1 8085
* 8084 1
* 4292 1
* 3196 1
+ 8164 8165
= 8163 8166
+ 8035 5
* 8168 1
* 8035 1
+ 8170 59
= 8169 8171
all 8172
spec 80 2615 1249
spec 8173 954 8174
spec 8167 8054 8175
refl 8082
law 8177
subst 8162 8082 8157 8176 8178
refl 8158
law 8180
subst 8161 8157 8082 8179 8181
addS 8063 8074
law 8183
subst 8080 8158 8083 8182 8184
subst 8080 8083 8059 8156 8185
+ 8065 193
= 8072 8187
= 1 8077
= 8077 1
* 168 1889
* 249 8053
* 8191 8192
* 387 8045
* 1 8194
= 8195 8070
* 293 1846
= 1 8197
= 8197 1
* 168 5
* 293 8200
* 293 17
* 295 8202
= 8203 483
refl 8201
law 8205
subst 8204 8200 249 1249 8206
+ 7700 362
+ 6027 8208
+ 5 8209
= 1 8203
= 8203 1
+ 5 6027
* 2077 8213
* 2079 6010
= 8215 1
+ 8213 8208
+ 6010 1
+ 17 7395
= 8218 8219
spec 5284 6027 5285
spec 8220 8208 8221
* 51 8213
* 112 8213
+ 8223 8224
* 51 6010
* 127 6010
+ 8226 8227
= 8228 1
+ 8213 8224
+ 6010 8227
= 8231 8218
= 8227 1
+ 362 7700
spec 1931 7700 1932
* 112 6027
+ 148 8236
* 127 1258
+ 146 8238
= 8239 1
+ 362 8236
+ 1928 8238
= 8242 1929
= 8238 1
* 5 818
* 17 6000
= 8246 70
refl 8245
law 8248
subst 8247 818 1258 6399 8249
* 362 17
* 1928 1
* 17 1936
= 8252 8253
spec 7431 112 7432
spec 8254 17 8255
* 148 17
* 146 112
= 8258 719
refl 8257
law 8260
subst 8259 148 362 1940 8261
= 1 8258
* 146 1
* 127 70
= 8264 8265
spec 6708 5 6709
spec 8266 17 8267
subst 8263 8257 8236 8268 8261
subst 8244 8257 8251 8262 8269
subst 8244 8251 8245 8256 8270
subst 8244 8245 7700 8250 8271
refl 8241
law 8273
subst 8243 8236 7700 8272 8274
+ 1 8238
= 8239 8276
refl 8237
law 8278
subst 8277 148 362 1940 8279
subst 8240 8241 8234 8275 8280
* 127 25
+ 146 1936
= 8282 8283
* 412 8
+ 1706 5542
= 8285 8286
all 8287
spec 74 112 1249
spec 8288 5 8289
spec 8284 6027 8290
subst 8233 8237 8234 8281 8291
subst 8233 8234 8208 8235 8292
refl 8230
law 8294
subst 8232 8224 8208 8293 8295
+ 1 8227
= 8228 8297
= 8226 1
* 51 6027
+ 234 8300
+ 2083 6776
= 8302 1
+ 5 8300
+ 17 6776
= 8305 25
spec 56 6027 1249
refl 8304
law 8308
subst 8306 8300 6027 8307 8309
+ 1 6776
= 8302 8311
refl 8301
law 8313
subst 8312 234 5 2094 8314
subst 8303 8304 8213 8310 8315
spec 6796 6027 6802
subst 8299 8301 8213 8316 8317
refl 8225
law 8319
subst 8298 8223 8213 8318 8320
subst 8229 8230 8217 8296 8321
spec 2101 8213 2108
subst 8216 8225 8217 8322 8323
subst 8216 8217 8210 8222 8324
* 2077 8200
* 2079 8202
= 8327 2099
= 8202 1
* 7924 5
* 2077 17
= 8331 1
+ 234 69
+ 2083 818
= 8334 1
+ 5 69
+ 17 818
= 8337 25
refl 8336
law 8339
subst 8338 69 6027 7601 8340
= 8334 7725
refl 8333
law 8343
subst 8342 234 5 2094 8344
subst 8335 8336 8213 8341 8345
= 6875 6878
spec 2106 17 2107
spec 8347 5 8348
subst 8332 8333 8213 8346 8349
= 8202 2111
= 293 1
spec 3782 51 3783
= 1 2114
= 2114 1
= 2123 193
add0 17
law 8357
refl 7948
law 8359
subst 8356 7947 17 8358 8360
addS 17 0
law 8362
subst 8355 7948 168 8361 8363
refl 7942
law 8365
subst 8354 7942 168 8364 8366
subst 8352 7942 7924 8353 8367
refl 8200
law 8369
subst 8351 168 7924 8368 8370
subst 8329 8330 8213 8350 8371
refl 8326
law 8373
subst 8328 8200 8213 8372 8374
* 1 8202
= 8203 8376
subst 8377 293 2077 2138 8206
subst 8212 8326 8214 8375 8378
subst 8212 8214 8210 8325 8379
subst 8211 8201 8210 8380 8206
* 7924 2074
+ 17 1928
* 2077 8383
= 8384 1
+ 6027 7700
+ 2074 8386
+ 1258 7799
+ 8383 8388
= 8389 1
+ 362 8386
+ 5 8391
+ 1928 8388
+ 17 8393
= 8394 25
= 8393 1
+ 6027 8234
+ 1928 7799
+ 1258 8398
= 8399 7395
refl 8397
law 8401
subst 8400 8234 8208 8235 8402
+ 1928 7395
+ 1258 1929
= 8404 8405
+ 1103 8
+ 1103 1
+ 5 8408
= 8407 8409
all 8410
spec 34 362 1249
spec 8411 6027 8412
spec 8406 7700 8413
subst 8396 8397 8209 8403 8414
refl 8392
law 8416
subst 8395 8391 8209 8415 8417
+ 8383 1
+ 17 1929
= 8419 8420
spec 5284 362 5285
spec 8421 8386 8422
subst 8390 8392 8210 8418 8423
* 51 2074
* 17 2074
+ 8425 8426
* 51 8383
* 112 8383
+ 8428 8429
= 8430 1
+ 2074 8426
+ 8383 8429
= 8433 8419
= 8429 1
+ 69 7835
* 112 1928
+ 818 8437
= 8438 1
+ 6027 7835
+ 1258 8437
= 8441 7395
= 8437 1
* 6027 112
spec 7469 112 7470
* 818 127
= 8446 1937
refl 7845
law 8448
subst 8447 69 6027 7601 8449
= 1 8446
spec 7743 112 7744
subst 8451 7845 7835 8452 8449
subst 8443 7845 8444 8450 8453
subst 8443 8444 7700 8445 8454
refl 8440
law 8456
subst 8442 7835 7700 8455 8457
+ 1 8437
= 8438 8459
refl 8436
law 8461
subst 8460 69 6027 7601 8462
subst 8439 8440 8386 8458 8463
* 112 25
+ 818 766
= 8465 8466
spec 6226 5 6227
spec 8467 362 8468
subst 8435 8436 8386 8464 8469
refl 8432
law 8471
subst 8434 8426 8386 8470 8472
+ 1 8429
= 8430 8474
= 8428 1
+ 234 7506
* 51 1928
+ 2083 8478
= 8479 1
+ 5 7506
+ 17 8478
= 8482 25
spec 56 362 1249
refl 8481
law 8485
subst 8483 7506 362 8484 8486
+ 1 8478
= 8479 8488
refl 8477
law 8490
subst 8489 234 5 2094 8491
subst 8480 8481 2074 8487 8492
spec 6796 362 6802
subst 8476 8477 2074 8493 8494
refl 8427
law 8496
subst 8475 8425 2074 8495 8497
subst 8431 8432 8387 8473 8498
spec 8347 2074 8348
subst 8385 8427 8387 8499 8500
subst 8385 8387 8210 8424 8501
* 7924 1889
* 2077 1846
= 8504 6875
refl 8503
law 8506
subst 8505 1889 2074 2142 8507
* 1 1846
= 8197 8509
refl 8191
law 8511
subst 8510 168 7924 8368 8512
subst 8199 8503 8382 8508 8513
subst 8199 8382 8210 8502 8514
subst 8199 8210 8201 8381 8515
subst 8199 8201 2614 8207 8516
subst 8198 8191 2614 8517 8512
* 4291 1
= 8519 8070
= 1 8194
= 8194 1
* 249 293
* 8523 2614
* 387 295
* 8525 4291
* 1 4291
= 8526 8527
* 387 1
= 8529 8128
spec 66 249 1249
spec 8530 293 8531
refl 8524
law 8533
subst 8528 8523 2614 8532 8534
= 1 8526
* 8525 1
* 387 483
= 8537 8538
* 269 5
* 8540 1
* 269 59
= 8541 8542
all 8543
spec 86 249 1249
spec 8544 293 8545
spec 8539 2614 8546
subst 8536 8524 8192 8547 8534
subst 8522 8524 8012 8535 8548
refl 8192
law 8550
subst 8521 8192 8012 8549 8551
refl 8013
law 8553
subst 8520 8012 8192 8552 8554
subst 8196 2614 8191 8518 8555
* 1846 1
* 3196 8557
* 8197 8529
= 8558 8559
* 3242 59
* 269 1
* 296 8562
= 8561 8563
all 8564
* 413 17
* 8566 59
* 414 70
= 8567 8568
all 8569
all 8570
spec 824 168 1249
spec 8571 249 8572
spec 8565 1889 8573
spec 8560 8053 8574
subst 8190 8193 8013 8556 8575
refl 8074
law 8577
subst 8189 8074 8013 8576 8578
refl 8068
law 8580
subst 8188 8013 8074 8579 8581
subst 8073 8076 8059 8186 8582
+ 8065 1
= 8066 8584
refl 8064
law 8586
subst 8585 8011 8014 1249 8587
subst 8067 8068 8059 8583 8588
+ 8046 1
* 4292 8590
+ 8065 8164
= 8591 8592
* 8035 8
+ 8036 8170
= 8594 8595
all 8596
spec 74 2615 1249
spec 8597 8054 8598
spec 8593 1 8599
subst 8062 8064 8059 8589 8600
mp 8060 8061 8601
intro 8602
mp 8052 8056 8603
intro 8604
mp 8044 1249 8605
intro 8606
gen 8607
mp 8017 8033 8608
intro 8609
dne 8610
mp 8010 1249 8611
intro 8612
gen 8613
mp 7903 8001 8614
intro 8615
dne 8616
mp 7900 1249 8617
intro 8618
gen 8619
mp 357 1249 8620
intro 8621
dne 8622
intro 8623
intro 8624
intro 8625
intro 8626
gen 8627
gen 8628
gen 8629
gen 8630
mp 862 7890 8631
intro 8632
* 6000 69
= 8634 1
* 112 83
* 112 69
* 127 8637
= 8638 1
* 112 6328
* 146 148
= 1 8641
spec 8266 70 8267
refl 820
law 8644
subst 8642 820 8640 8643 8645
= 8638 1936
= 8637 1
* 17 148
= 1 8649
= 8649 1
= 8649 70
refl 6328
law 8653
subst 8652 70 2111 7455 8654
subst 8651 7833 7696 7854 8655
subst 8650 6328 7696 8656 8654
* 17 64
= 8236 1
* 1 69
= 8245 59
refl 8660
law 8662
subst 8661 69 6027 7601 8663
* 2111 5
spec 7447 5 7448
* 70 5
= 8257 2111
refl 8667
law 8669
subst 8668 70 2111 7455 8670
= 1 8257
spec 7430 5 7460
subst 8672 8667 8658 8673 8670
subst 8659 8667 8665 8671 8674
subst 8659 8665 8660 8666 8675
subst 8659 8660 7696 8664 8676
= 8637 766
refl 83
law 8679
subst 8678 59 64 7423 8680
subst 8648 8658 7696 8677 8681
subst 8648 7696 6328 8657 8682
refl 8636
law 8684
subst 8647 83 6328 8683 8685
subst 8639 8640 820 8646 8686
spec 6707 59 6710
subst 8635 8636 820 8687 8688
gen 8689
gen 8690
gen 8691
gen 8692
mp 825 8633 8693
intro 8694
spec 807 1 1249
mp 734 8696 1249
* 168 1
* 17 7331
s 8699
= 8698 8700
imp 8701 89
all 8702
imp 8703 89
s 59
* 6 8705
= 8706 811
spec 8702 8705 1249
s 64
* 193 8709
* 1 1
* 1 8711
s 8712
= 8710 8713
subst 2884 5 193 1249 2886
* 6 5
s 8716
* 2868 8717
= 8718 1
+ 8711 8712
+ 8711 8720
+ 8711 8721
+ 1 8722
+ 1 8723
+ 1 8724
+ 51 8725
+ 51 8726
* 193 193
* 193 8728
s 8729
* 6 6
* 6 8731
s 8732
= 1 8733
= 8733 1
+ 8726 51
+ 809 810
+ 809 8737
+ 809 8738
+ 5 8739
+ 5 8740
+ 5 8741
+ 51 8742
+ 8743 51
= 8744 1
+ 8725 51
+ 51 8746
+ 8742 51
+ 51 8748
= 8749 222
= 8748 1
+ 51 8724
+ 1 8752
spec 6832 8724 6834
+ 8724 51
+ 1 8755
+ 8741 51
+ 5 8757
= 8758 8
= 8757 1
+ 51 8723
+ 1 8761
spec 6832 8723 6834
+ 8723 51
+ 1 8764
+ 8740 51
+ 5 8766
= 8767 8
= 8766 1
+ 51 8722
+ 1 8770
spec 6832 8722 6834
+ 8722 51
+ 1 8773
+ 8739 51
+ 5 8775
= 8776 8
= 8775 1
+ 51 8721
+ 8711 8779
+ 809 222
+ 809 1
+ 51 8782
= 8781 8783
+ 7331 8
+ 7331 1
+ 5 8786
= 8785 8787
all 8788
spec 34 8711 1249
spec 8789 51 8790
spec 8784 8721 8791
+ 8721 51
+ 8711 8793
+ 8738 51
+ 809 8795
= 8796 8782
= 8795 1
+ 51 8720
+ 8711 8799
spec 8784 8720 8791
+ 8720 51
+ 8711 8802
+ 8737 51
+ 809 8804
= 8805 8782
= 8804 1
+ 51 8712
+ 8711 8808
spec 8784 8712 8791
+ 8712 51
+ 8711 8811
+ 810 51
+ 809 8813
= 8814 8782
+ 810 1
+ 1 810
= 8816 8817
spec 15 8712 1249
spec 8818 51 8819
refl 8812
law 8821
subst 8815 8811 8808 8820 8822
+ 8737 1
+ 809 8816
= 8824 8825
+ 7331 5
+ 8827 1
= 8828 8785
all 8829
spec 23 8711 1249
spec 8830 8712 8831
spec 8826 51 8832
subst 8807 8812 8809 8823 8833
subst 8807 8809 8799 8810 8834
refl 8803
law 8836
subst 8806 8802 8799 8835 8837
+ 8738 1
+ 809 8824
= 8839 8840
spec 8830 8720 8831
spec 8841 51 8842
subst 8798 8803 8800 8838 8843
subst 8798 8800 8779 8801 8844
refl 8794
law 8846
subst 8797 8793 8779 8845 8847
+ 8739 1
+ 809 8839
= 8849 8850
spec 8830 8721 8831
spec 8851 51 8852
subst 8778 8794 8780 8848 8853
subst 8778 8780 8770 8792 8854
refl 8774
law 8856
subst 8777 8773 8770 8855 8857
+ 8740 1
+ 5 8849
= 8859 8860
spec 22 8722 5327
spec 8861 51 8862
subst 8769 8774 8771 8858 8863
subst 8769 8771 8761 8772 8864
refl 8765
law 8866
subst 8768 8764 8761 8865 8867
+ 8741 1
+ 5 8859
= 8869 8870
spec 22 8723 5327
spec 8871 51 8872
subst 8760 8765 8762 8868 8873
subst 8760 8762 8752 8763 8874
refl 8756
law 8876
subst 8759 8755 8752 8875 8877
+ 8742 1
+ 5 8869
= 8879 8880
spec 22 8724 5327
spec 8881 51 8882
subst 8751 8756 8753 8878 8883
subst 8751 8753 8726 8754 8884
refl 8747
law 8886
subst 8750 8746 8726 8885 8887
+ 8743 1
+ 51 8879
= 8889 8890
spec 7378 8725 7379
spec 8891 51 8892
subst 8745 8747 8727 8888 8893
s 8726
= 1 8744
+ 8726 0
s 8897
+ 8743 0
s 8899
= 8900 193
add0 8726
law 8902
refl 8898
law 8904
subst 8901 8897 8726 8903 8905
addS 8726 0
law 8907
subst 8745 8898 8895 8906 8908
refl 8736
law 8910
subst 8896 8736 8895 8909 8911
= 8733 193
= 8732 1
+ 1 8711
+ 1 8915
+ 51 8916
* 222 8917
+ 5 809
+ 5 8919
+ 51 8920
* 2102 8921
= 8922 1
+ 1 8721
+ 8917 8924
+ 5 8738
+ 8921 8926
= 8927 1
+ 8916 8924
+ 51 8929
+ 8920 8926
+ 51 8931
= 8932 222
= 8931 1
+ 8915 8924
+ 1 8935
+ 8919 8926
+ 5 8937
= 8938 8
= 8937 1
+ 8711 8924
+ 1 8941
+ 809 8926
+ 5 8943
= 8944 8
+ 809 8
+ 5 8782
= 8946 8947
spec 8789 1 8790
spec 8948 8721 8949
refl 8942
law 8951
subst 8945 8941 8723 8950 8952
+ 8919 1
= 8954 8947
spec 22 8711 5327
spec 8955 8924 8956
subst 8940 8942 8724 8953 8957
refl 8936
law 8959
subst 8939 8935 8724 8958 8960
+ 8920 1
+ 5 8954
= 8962 8963
spec 22 8915 5327
spec 8964 8924 8965
subst 8934 8936 8725 8961 8966
refl 8930
law 8968
subst 8933 8929 8725 8967 8969
+ 8921 1
+ 51 8962
= 8971 8972
spec 7378 8916 7379
spec 8973 8924 8974
subst 8928 8930 8726 8970 8975
* 51 8917
* 1 8917
+ 8977 8978
* 51 8921
* 5 8921
+ 8980 8981
= 8982 1
+ 8917 8978
+ 8921 8981
= 8985 8971
= 8981 1
* 1 8916
+ 52 8988
* 5 8920
+ 5378 8990
= 8991 1
+ 1 8988
+ 5 8990
= 8994 8
= 8990 1
* 1 8915
+ 8711 8997
* 5 8919
+ 809 8999
= 9000 8782
* 5 8
+ 809 59
= 9002 9003
spec 73 1 5432
spec 9004 8711 9005
refl 8998
law 9007
subst 9001 8997 8720 9006 9008
spec 9004 8915 9005
subst 8996 8998 8721 9009 9010
refl 8993
law 9012
subst 8995 8988 8721 9011 9013
+ 1 8990
= 8991 9015
refl 8989
law 9017
subst 9016 52 1 5440 9018
subst 8992 8993 8924 9014 9019
spec 5447 8916 5448
subst 8987 8989 8924 9020 9021
refl 8984
law 9023
subst 8986 8978 8924 9022 9024
+ 1 8981
= 8982 9026
= 8980 1
* 51 8916
+ 7503 9029
* 51 8920
+ 7503 9031
= 9032 1
+ 51 9029
+ 51 9031
= 9035 222
= 9031 1
* 51 8915
+ 55 9038
* 51 8919
+ 234 9040
= 9041 1
+ 1 9038
+ 5 9040
= 9044 8
= 9040 1
* 51 8711
+ 55 9047
* 51 809
+ 234 9049
= 9050 1
+ 1 9047
+ 5 9049
= 9053 8
spec 56 8711 1249
refl 9052
law 9056
subst 9054 9047 8711 9055 9057
+ 1 9049
= 9050 9059
refl 9048
law 9061
subst 9060 55 1 5935 9062
subst 9051 9052 8915 9058 9063
spec 6800 1 6801
spec 6799 8711 9065
subst 9046 9048 8915 9064 9066
refl 9043
law 9068
subst 9045 9038 8915 9067 9069
+ 1 9040
= 9041 9071
refl 9039
law 9073
subst 9072 55 1 5935 9074
subst 9042 9043 8916 9070 9075
spec 6799 8915 9065
subst 9037 9039 8916 9076 9077
refl 9034
law 9079
subst 9036 9029 8916 9078 9080
+ 1 9031
= 9032 9082
refl 9030
law 9084
subst 9083 7503 51 7518 9085
subst 9033 9034 8917 9081 9086
spec 7525 8916 7526
subst 9028 9030 8917 9087 9088
refl 8979
law 9090
subst 9027 8977 8917 9089 9091
subst 8983 8984 8925 9025 9092
spec 2106 1 2107
spec 2105 8917 9094
subst 8923 8979 8925 9093 9095
subst 8923 8925 8726 8976 9096
* 222 8728
* 2102 8731
= 9099 2103
= 8731 1
* 222 222
* 2102 2102
= 9103 1
+ 222 8915
spec 7377 8915 7968
* 1 222
+ 7523 9107
* 51 2102
* 5 2102
+ 9109 9110
= 9111 1
+ 222 9107
+ 2102 9110
= 9114 7376
= 9110 1
+ 52 8711
+ 5378 809
+ 1 809
= 9118 9119
refl 9117
law 9121
subst 9120 52 1 5440 9122
spec 5447 1 5448
subst 9116 9117 8915 9123 9124
refl 9113
law 9126
subst 9115 9107 8915 9125 9127
+ 1 9110
= 9111 9129
= 9109 1
+ 7503 234
= 9132 1
+ 51 55
+ 51 234
= 9135 222
refl 9134
law 9137
subst 9136 55 1 5935 9138
+ 1 234
= 9132 9140
refl 7524
law 9142
subst 9141 7503 51 7518 9143
subst 9133 9134 222 9139 9144
spec 7525 1 7526
subst 9131 7524 222 9145 9146
refl 9108
law 9148
subst 9130 7523 222 9147 9149
subst 9112 9113 9105 9128 9150
spec 2105 222 9094
subst 9104 9108 9105 9151 9152
subst 9104 9105 8917 9106 9153
* 222 193
* 2102 6
= 9156 2103
refl 9155
law 9158
subst 9157 193 222 7990 9159
* 1 6
= 8731 9161
refl 8728
law 9163
subst 9162 193 222 7990 9164
subst 9101 9155 9102 9160 9165
subst 9101 9102 8917 9154 9166
refl 9098
law 9168
subst 9100 8728 8917 9167 9169
* 1 8731
= 8732 9171
refl 8729
law 9173
subst 9172 193 222 7990 9174
subst 8914 9098 8918 9170 9175
subst 8914 8918 8726 9097 9176
refl 8730
law 9178
subst 8913 8729 8726 9177 9179
subst 8735 8895 8736 8912 9180
subst 8735 8736 8727 8894 9181
subst 8734 8730 8727 9182 9179
+ 51 222
+ 51 8915
* 9184 9185
+ 51 2102
+ 51 8919
* 9187 9188
= 9189 1
+ 1 8924
+ 51 9191
+ 9185 9192
+ 5 8926
+ 51 9194
+ 9188 9195
= 9196 1
+ 8915 9192
+ 51 9198
+ 8919 9195
+ 51 9200
= 9201 222
= 9200 1
+ 8711 9192
+ 1 9204
+ 809 9195
+ 5 9206
= 9207 8
= 9206 1
+ 8711 9191
+ 51 9210
+ 809 9194
+ 51 9212
= 9213 222
= 9212 1
spec 8948 8924 8949
subst 9215 8942 8724 8953 9216
refl 9211
law 9218
subst 9214 9210 8724 9217 9219
spec 8784 9191 8791
subst 9209 9211 8752 9220 9221
refl 9205
law 9223
subst 9208 9204 8752 9222 9224
spec 8955 9192 8956
subst 9203 9205 8753 9225 9226
subst 9203 8753 8726 8754 9227
refl 9199
law 9229
subst 9202 9198 8726 9228 9230
+ 9188 1
+ 51 8954
= 9232 9233
spec 7378 8915 7379
spec 9234 9192 9235
subst 9197 9199 8727 9231 9236
* 51 9185
* 222 9185
+ 9238 9239
* 51 9188
* 2102 9188
+ 9241 9242
= 9243 1
+ 9185 9239
+ 9188 9242
= 9246 9232
= 9242 1
+ 1 8720
+ 9185 9249
+ 5 8737
+ 9188 9251
= 9252 1
+ 8915 9249
+ 51 9254
+ 8919 9251
+ 51 9256
= 9257 222
= 9256 1
+ 8711 9249
+ 1 9260
+ 809 9251
+ 5 9262
= 9263 8
spec 8948 8720 8949
refl 9261
law 9266
subst 9264 9260 8924 9265 9267
spec 8955 9249 8956
subst 9259 9261 9191 9268 9269
refl 9255
law 9271
subst 9258 9254 9191 9270 9272
spec 9234 9249 9235
subst 9253 9255 9192 9273 9274
* 1 9185
+ 9238 9276
* 5 9188
+ 9241 9278
= 9279 1
+ 9185 9276
+ 9188 9278
= 9282 9232
= 9278 1
+ 52 8997
+ 5378 8999
= 9286 1
+ 1 8997
+ 5 8999
= 9289 8
refl 9288
law 9291
subst 9290 8997 8720 9006 9292
+ 1 8999
= 9286 9294
refl 9285
law 9296
subst 9295 52 1 5440 9297
subst 9287 9288 9249 9293 9298
spec 5447 8915 5448
subst 9284 9285 9249 9299 9300
refl 9281
law 9302
subst 9283 9276 9249 9301 9303
+ 1 9278
= 9279 9305
= 9241 1
+ 7503 9038
+ 7503 9040
= 9309 1
+ 51 9038
+ 51 9040
= 9312 222
refl 9311
law 9314
subst 9313 9038 8915 9067 9315
= 9309 9071
refl 9308
law 9318
subst 9317 7503 51 7518 9319
subst 9310 9311 9185 9316 9320
spec 7525 8915 7526
subst 9307 9308 9185 9321 9322
refl 9277
law 9324
subst 9306 9238 9185 9323 9325
subst 9280 9281 9250 9304 9326
spec 2105 9185 9094
subst 9248 9277 9250 9327 9328
subst 9248 9250 9192 9275 9329
refl 9245
law 9331
subst 9247 9239 9192 9330 9332
+ 1 9242
= 9243 9334
refl 9240
law 9336
subst 9335 9238 9185 9323 9337
subst 9244 9245 9193 9333 9338
* 9187 1
+ 55 2103
= 9340 9341
spec 2106 222 2107
spec 9342 9185 9343
subst 9190 9240 9193 9339 9344
subst 9190 9193 8727 9237 9345
* 193 1
s 9347
* 9184 9348
* 9187 8717
= 9350 9340
= 8717 1
+ 8915 51
+ 8919 51
= 9354 1
+ 51 8711
+ 1 9356
spec 6832 8711 6834
+ 8711 51
+ 1 9359
+ 809 51
+ 5 9361
= 9362 8
= 8782 9119
spec 15 8711 1249
spec 9364 51 9365
refl 9360
law 9367
subst 9363 9359 9356 9366 9368
spec 8955 51 8956
subst 9355 9360 9357 9369 9370
subst 9355 9357 9185 9358 9371
s 8915
= 1 9354
+ 8915 0
s 9375
+ 8919 0
s 9377
= 9378 193
add0 8915
law 9380
refl 9376
law 9382
subst 9379 9375 8915 9381 9383
addS 8915 0
law 9385
subst 9355 9376 9373 9384 9386
refl 9353
law 9388
subst 9374 9353 9373 9387 9389
= 8717 193
= 8716 1
* 222 1
* 2102 5
= 9394 1
+ 55 8711
+ 234 809
= 9397 9119
refl 9396
law 9399
subst 9398 55 1 5935 9400
spec 2105 1 9094
subst 9395 9396 8915 9401 9402
= 8716 64
refl 9347
law 9405
subst 9404 193 222 7990 9406
subst 9392 9393 8915 9403 9407
refl 9348
law 9409
subst 9391 9347 8915 9408 9410
subst 9352 9373 9353 9390 9411
subst 9352 9353 9185 9372 9412
refl 9349
law 9414
subst 9351 9348 9185 9413 9415
* 1 8717
= 8718 9417
s 193
= 2868 1
+ 222 51
+ 2102 51
= 9422 1
+ 51 1934
+ 51 7940
= 9425 222
refl 9424
law 9427
subst 9426 1934 222 7973 9428
spec 7377 51 7968
subst 9423 9424 9184 9429 9430
s 222
= 1 9422
+ 222 0
s 9434
+ 2102 0
s 9436
= 9437 193
add0 222
law 9439
refl 9435
law 9441
subst 9438 9434 222 9440 9442
addS 222 0
law 9444
subst 9423 9435 9432 9443 9445
refl 9421
law 9447
subst 9433 9421 9432 9446 9448
= 2868 193
refl 9419
law 9451
subst 9450 193 222 7990 9452
subst 9420 9432 9421 9449 9453
subst 9420 9421 9184 9431 9454
* 9419 9348
refl 9456
law 9457
subst 9418 9419 9184 9455 9458
subst 8719 9349 9186 9416 9459
subst 8719 9186 8727 9346 9460
subst 8719 8727 8730 9183 9461
subst 8714 193 5 8715 9462
mp 8707 8708 9463
intro 9464
mp 8704 1249 9465
intro 9466
gen 9467
mp 196 8697 9468
intro 9469
dne 9470
intro 9471
gen 9472
mp 817 8695 9473
intro 9474
spec 198 1 1249
= 0 1
imp 9477 89
imp 734 9478
spec 189 0 1249
spec 9479 1 9480
mp 734 9481 1249
subst 7227 1 0 1249 7229
mp 9477 9482 9483
intro 9484
mp 192 9476 9485
intro 9486
gen 9487
mp 808 9475 9488
intro 9489
= 8 293
imp 9491 89
all 9492
imp 9493 89
imp 9494 792
imp 734 9495
all 9496
imp 9497 796
imp 9498 89
imp 9499 89
imp 734 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 804 9505
all 9506
= 8 0
imp 9508 89
all 9509
imp 9510 89
imp 9511 792
imp 734 9512
all 9513
imp 9514 200
imp 9515 89
imp 9516 89
imp 734 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
ind 804
= 59 168
imp 9524 89
all 9525
imp 9526 89
imp 9511 9527
imp 734 9528
all 9529
imp 102 89
imp 9530 9531
imp 9532 89
imp 9533 89
imp 628 9534
imp 9535 89
spec 9520 193 1249
mp 628 1249 7905
= 222 0
imp 9539 89
all 9540
imp 9541 89
spec 181 0 1249
spec 1789 1 1790
spec 1788 0 9544
mp 734 9545 1249
mp 9511 9546 1249
mp 9542 9543 9547
intro 9548
dne 9549
intro 9550
intro 9551
gen 9552
mp 9530 1249 9553
mp 102 9554 4668
intro 9555
mp 9533 9538 9556
intro 9557
mp 9536 9537 9558
intro 9559
mp 9522 9523 9560
= 8 295
imp 9562 89
all 9563
imp 9564 89
imp 9565 792
imp 734 9566
all 9567
imp 1001 89
imp 9568 9569
imp 9570 89
imp 9571 89
imp 734 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
* 5 168
= 222 9578
imp 9579 89
all 9580
imp 9581 89
* 17 293
= 59 9583
imp 9584 89
all 9585
imp 9586 89
imp 9494 9587
imp 734 9588
all 9589
= 113 9578
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9590 9595
imp 9596 89
imp 9597 89
imp 9582 9598
imp 9599 89
spec 9575 9161 1249
= 222 168
imp 9602 89
all 9603
imp 9604 89
spec 741 1 1249
spec 740 6 9606
mp 734 9607 1249
spec 628 5 1249
mp 9605 9608 9609
mp 9582 1249 9610
= 1 168
imp 9612 89
= 70 112
imp 9614 89
all 9615
imp 9616 89
= 70 148
imp 9618 89
all 9619
imp 9620 89
imp 9617 9621
spec 777 1 1249
spec 776 5 9623
spec 9622 168 9624
imp 444 877
imp 734 9626
spec 9627 1 1249
mp 734 9628 1249
spec 779 17 7211
spec 209 168 7209
mp 9494 9631 1249
mp 9613 9632 1249
mp 511 9630 9633
mp 326 9629 9634
mp 792 9625 9635
mp 9587 1249 9636
intro 9637
= 64 9578
spec 9585 5 1249
= 2111 9583
subst 7227 1 168 1249 7229
* 1 293
= 499 9643
spec 66 168 1249
spec 9644 5 9645
subst 9641 168 1 9642 9646
mp 9639 9640 9647
intro 9648
mp 9587 1249 9649
intro 9650
mp 9613 9638 9651
intro 9652
dne 9653
intro 9654
intro 9655
gen 9656
mp 9590 1249 9657
= 8 9578
imp 9659 89
all 9660
imp 9661 89
spec 3774 1 3775
spec 4840 9161 9663
mp 121 9664 1249
spec 787 1 1249
spec 786 6 9666
mp 9605 9667 9609
mp 9662 9665 9668
mp 9594 9658 9669
intro 9670
mp 9597 9611 9671
intro 9672
mp 9600 9601 9673
intro 9674
intro 9675
mp 121 1249 1249
intro 9677
intro 9678
mp 797 1249 9679
intro 9680
dne 9681
mp 121 9676 9682
intro 9683
mp 795 1249 1249
intro 9685
intro 9686
mp 797 1249 9687
intro 9688
dne 9689
mp 795 9684 9690
intro 9691
mp 798 1249 1249
intro 9693
intro 9694
mp 800 1249 9695
intro 9696
dne 9697
mp 798 9692 9698
intro 9699
mp 800 1249 3956
intro 9701
dne 9702
mp 734 9700 9703
intro 9704
mp 801 9705 1249
mp 9577 1249 9706
intro 9707
gen 9708
mp 803 1249 9709
intro 9710
dne 9711
intro 9712
gen 9713
mp 9507 9561 9714
gen 9715
mp 806 9490 9716
intro 9717
+ 5381 1
= 9719 69
imp 9720 89
all 9721
imp 9722 89
= 25 5381
imp 9724 89
all 9725
imp 9726 89
= 113 6213
imp 9728 89
all 9729
imp 9730 89
+ 6213 1
= 9732 5
imp 9733 89
all 9734
imp 9735 89
imp 9736 121
imp 9731 9737
spec 4841 5378 4842
spec 9738 59 9739
= 5 5378
imp 2846 121
spec 110 5 1249
spec 9742 5378 9743
= 1 5381
refl 5378
law 9746
subst 9745 5378 5 5404 9747
mp 9741 9744 9748
mp 9727 9740 9749
= 9732 148
imp 9751 89
all 9752
imp 9753 89
imp 734 9754
imp 7018 9755
= 147 1694
imp 9757 89
all 9758
imp 9759 89
imp 108 9760
imp 1683 9761
all 9762
= 1187 112
imp 9764 89
all 9765
imp 9766 89
+ 1743 1
= 9768 148
imp 9769 89
all 9770
imp 9771 89
imp 108 9772
imp 9767 9773
all 9774
all 9775
spec 157 5 1249
spec 9776 5 9777
spec 9763 51 9778
spec 9756 1 9779
mp 3991 9780 3993
mp 734 9781 1249
mp 9723 9750 9782
intro 9783
gen 9784
gen 9785
mp 788 9718 9786
intro 9787
+ 7942 1
= 9789 7940
imp 9790 89
all 9791
imp 9792 89
= 6093 18
imp 9794 89
all 9795
imp 9796 89
imp 9797 4838
all 9798
spec 166 5 1249
spec 9799 1 9800
spec 164 51 9801
= 169 7940
imp 9803 89
all 9804
imp 9805 89
= 9789 168
imp 9807 89
all 9808
imp 9809 89
+ 2114 1
= 9811 293
imp 9812 89
all 9813
imp 9814 89
= 9811 5
imp 9816 89
all 9817
imp 9818 89
imp 2600 9819
imp 9815 9820
+ 2119 1
= 9822 17
imp 9823 89
all 9824
imp 9825 89
= 9822 5
imp 9827 89
all 9828
imp 9829 89
imp 108 9830
imp 9826 9831
all 9832
spec 125 7940 1249
spec 9833 6 9834
spec 9821 1934 9835
= 7940 6
imp 7944 9819
spec 110 7940 1249
spec 9838 6 9839
refl 6
law 9841
subst 9612 6 2102 7961 9842
subst 7944 2102 6 9843 7941
mp 9837 9840 9844
mp 9810 9836 9845
= 7 7940
imp 9847 89
all 9848
imp 9849 89
= 294 168
imp 9851 89
all 9852
imp 9853 89
imp 186 2600
imp 9854 9855
spec 4054 193 4055
spec 9856 1934 9857
mp 173 9858 1249
= 193 1934
imp 7971 186
spec 110 193 1249
spec 9861 1934 9862
subst 7974 1934 222 7973 7988
subst 7971 222 1934 9864 7990
mp 9860 9863 9865
mp 9850 9859 9866
mp 9806 9846 9867
mp 9793 9802 9868
intro 9869
gen 9870
gen 9871
mp 781 9788 9872
intro 9873
= 1936 818
imp 9875 89
all 9876
imp 9877 89
* 112 64
= 9879 69
spec 9876 64 1249
* 127 6027
= 9882 1
* 766 5
* 1694 17
= 9885 2111
refl 9884
law 9887
subst 9886 766 17 1249 9888
= 1 9885
spec 6708 1 6709
spec 6258 5 9891
subst 9890 9884 9879 9892 9888
subst 9883 9884 69 9889 9893
mp 9880 9881 9894
intro 9895
mp 9878 1249 9896
intro 9897
gen 9898
mp 769 1249 9899
intro 9900
dne 9901
intro 9902
gen 9903
gen 9904
gen 9905
mp 778 9874 9906
intro 9907
imp 1191 385
= 112 0
imp 9910 385
imp 2532 1209
all 9912
all 9913
= 294 3595
imp 9915 89
all 9916
imp 9917 89
+ 3600 112
= 17 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
imp 9926 89
imp 9914 9927
imp 9928 89
imp 9929 89
imp 248 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
= 1738 578
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 3501 9943
imp 9944 89
imp 9945 89
imp 9938 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 829 9951
imp 1186 9952
imp 9953 89
imp 9911 9954
imp 9955 89
imp 9956 89
imp 9909 9957
imp 9958 89
imp 450 9959
imp 444 9960
imp 440 9961
imp 829 9962
imp 1186 9963
= 127 0
imp 9965 232
= 1755 658
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 3665 9971
imp 9972 89
imp 9973 89
imp 1493 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 1729 9979
imp 1458 9980
imp 9981 89
imp 9966 9982
imp 9983 89
imp 9984 89
imp 1452 9985
imp 9986 89
imp 9942 9987
imp 3501 9988
imp 1223 9989
imp 1729 9990
imp 1458 9991
all 9992
imp 379 1608
imp 1553 9994
all 9995
all 9996
spec 475 112 1249
spec 9997 17 9998
spec 9993 5 9999
spec 9964 1 10000
mp 375 10001 1249
spec 1788 17 9544
imp 440 734
imp 1223 734
all 10005
spec 760 112 1249
mp 829 10007 1795
spec 10006 5 10008
spec 10004 1 10009
mp 322 10010 1249
mp 734 10003 10011
mp 326 10012 1249
mp 379 10002 10013
mp 322 10014 1249
mp 326 10015 1249
mp 331 10016 1249
intro 10017
imp 450 1186
imp 444 10019
= 169 578
imp 10021 89
all 10022
imp 10023 89
imp 10024 1458
imp 204 10025
all 10026
spec 370 112 1249
spec 10027 17 10028
spec 10020 1 10029
mp 326 10030 1249
mp 331 10031 1249
mp 375 10018 10032
intro 10033
intro 10034
intro 10035
gen 10036
gen 10037
gen 10038
gen 10039
mp 765 9908 10040
intro 10041
imp 704 734
all 10043
imp 758 10044
all 10045
imp 620 734
all 10047
ind 758
imp 577 673
all 10050
all 10051
imp 10052 609
imp 10053 89
imp 10054 89
imp 248 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 621
spec 623 5 1249
spec 10064 1 10065
mp 620 10066 1249
subst 7227 1 51 10067 7229
spec 92 51 1249
subst 734 51 1 10068 10069
intro 10070
gen 10071
mp 10048 10049 10072
imp 2212 1290
imp 10074 89
imp 10075 89
imp 248 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 2532 408
all 10085
all 10086
imp 10087 9927
imp 10088 89
imp 10089 89
imp 248 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
= 5 1937
imp 10099 89
imp 10098 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10084 10105
imp 657 408
all 10107
all 10108
imp 10109 693
imp 10110 89
imp 10111 89
imp 248 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 391 1209
all 10121
all 10122
imp 10123 429
imp 10124 89
imp 10125 89
imp 248 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
= 5 5212
imp 10135 89
imp 10134 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10120 10141
all 10142
spec 729 17 1249
spec 10143 5 10144
spec 10106 1 10145
mp 704 10146 1249
mp 720 1249 1249
intro 10148
intro 10149
mp 722 1249 10150
intro 10151
dne 10152
subst 2884 5 719 10153 2886
spec 740 112 9606
imp 10098 734
spec 10156 1 1249
mp 718 1249 1249
intro 10158
intro 10159
mp 722 1249 10160
intro 10161
dne 10162
mp 718 10157 10163
mp 734 10155 10164
mp 829 10165 1249
subst 734 719 5 10154 10166
mp 226 1249 10167
intro 10168
gen 10169
mp 725 10147 10170
intro 10171
dne 10172
intro 10173
gen 10174
intro 10175
gen 10176
mp 10046 10073 10177
intro 10178
gen 10179
mp 761 10042 10180
intro 10181
+ 7503 1
= 10183 69
imp 10184 89
all 10185
imp 10186 89
= 222 7503
imp 10188 89
all 10189
imp 10190 89
= 10183 5
imp 10192 89
all 10193
imp 10194 89
imp 10195 734
imp 10191 10196
spec 1789 7503 1790
spec 10197 59 10198
= 51 7503
= 51 1
imp 10201 734
spec 110 51 1249
spec 10202 7503 10203
= 1 7503
refl 7503
law 10206
subst 10205 7503 51 7518 10207
mp 10200 10204 10208
mp 10191 10199 10209
= 10183 148
imp 10211 89
all 10212
imp 10213 89
imp 734 10214
imp 379 10215
= 4906 1694
imp 10217 89
all 10218
imp 10219 89
imp 108 10220
imp 829 10221
all 10222
spec 4921 5 4922
spec 10223 51 10224
spec 10216 1 10225
mp 226 10226 1249
mp 734 10227 1249
mp 10187 10210 10228
intro 10229
intro 10230
gen 10231
gen 10232
mp 742 10182 10233
intro 10234
= 17 1937
imp 10236 89
imp 10098 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 3808 1209
all 10243
all 10244
= 294 3791
imp 10246 89
all 10247
imp 10248 89
+ 3796 112
= 17 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10249 10255
imp 10256 89
imp 10257 89
imp 10245 10258
imp 10259 89
imp 10260 89
imp 248 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
= 112 5212
imp 10270 89
imp 10269 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
s 8566
= 7 10277
imp 10278 89
all 10279
imp 10280 89
* 1 10277
+ 10282 5
= 112 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 10281 10288
imp 10289 89
imp 10290 89
all 10291
imp 2437 89
all 10293
imp 10294 89
all 10295
spec 651 5 1249
spec 10296 1 10297
spec 649 112 10298
imp 2646 1479
all 10300
all 10301
* 1380 5
s 10303
= 294 10304
imp 10305 89
all 10306
imp 10307 89
* 1 10304
+ 10309 112
= 17 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10308 10315
imp 10316 89
imp 10317 89
imp 10302 10318
imp 10319 89
imp 10320 89
imp 248 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
= 127 5549
imp 10330 89
imp 10329 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
spec 10334 1 1249
= 127 241
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 239 10342
imp 10343 89
= 249 261
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 259 10349
imp 10350 89
= 249 400
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 399 10356
imp 10357 89
imp 10351 10358
imp 2532 10359
all 10360
all 10361
= 169 3595
imp 10363 89
all 10364
imp 10365 89
+ 3600 17
= 127 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10366 10372
imp 10373 89
imp 10374 89
imp 10362 10375
imp 10376 89
imp 10377 89
imp 10344 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
spec 10267 17 1249
= 217 2505
imp 10385 89
all 10386
imp 10387 89
+ 2510 51
= 112 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10388 10394
imp 10395 89
* 273 127
s 10397
= 272 10398
imp 10399 89
all 10400
imp 10401 89
* 1 10398
+ 10403 270
= 412 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
imp 10402 10409
imp 10410 89
imp 1092 10411
imp 391 10412
all 10413
all 10414
imp 10415 10291
imp 10416 89
imp 10417 89
imp 10396 10418
imp 10419 89
spec 10381 5 1249
mp 10396 1249 1249
= 294 1380
imp 10423 89
all 10424
imp 10425 89
* 2553 412
s 10427
= 395 10428
imp 10429 89
all 10430
imp 10431 89
* 1 10428
+ 10433 393
= 249 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10432 10439
imp 10440 89
imp 3281 10441
imp 10426 10442
* 273 249
s 10444
= 1196 10445
imp 10446 89
all 10447
imp 10448 89
* 1 10445
+ 10450 1194
= 387 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
imp 968 10458
imp 2315 10459
all 10460
spec 10461 5 1249
spec 10443 1 10462
= 1544 1266
imp 10464 89
all 10465
imp 10466 89
imp 3538 2600
imp 3835 10468
spec 4054 249 4055
spec 10469 653 10470
mp 391 10471 1249
spec 102 249 1249
mp 10467 10472 10473
mp 1270 10463 10474
mp 1092 10475 1249
intro 10476
intro 10477
gen 10478
gen 10479
mp 10415 1249 10480
mp 10290 10481 1249
intro 10482
mp 10417 10422 10483
intro 10484
mp 10420 10421 10485
intro 10486
mp 10383 10384 10487
intro 10488
mp 10269 1249 10489
* 1274 17
s 10491
= 580 10492
imp 10493 89
all 10494
imp 10495 89
* 1 10492
+ 10497 578
= 112 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10496 10503
imp 10504 89
= 445 10492
imp 10506 89
all 10507
imp 10508 89
+ 10497 127
= 112 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
* 1388 112
s 10518
= 1738 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 412
= 127 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
= 7 10519
imp 10533 89
all 10534
imp 10535 89
+ 10524 5
= 127 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 4498
imp 10532 10545
* 2295 127
s 10547
= 169 10548
imp 10549 89
all 10550
imp 10551 89
* 1 10548
+ 10553 17
= 412 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10552 10559
imp 10560 89
= 7 10548
imp 10562 89
all 10563
imp 10564 89
+ 10553 5
= 412 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 10573 104
imp 10561 10574
all 10575
imp 3281 104
imp 3269 10577
all 10578
all 10579
= 387 547
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 545 10585
imp 10586 89
= 387 559
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 558 10592
imp 10593 89
imp 10594 104
imp 10587 10595
all 10596
all 10597
all 10598
spec 572 17 1249
spec 10599 5 10600
spec 10580 295 10601
spec 10576 112 10602
spec 10546 5212 10603
mp 10517 10604 1249
= 1738 413
imp 10606 89
all 10607
imp 10608 89
= 1755 653
imp 10610 89
all 10611
imp 10612 89
* 653 112
s 10614
= 7 10615
imp 10616 89
all 10617
imp 10618 89
* 1 10615
+ 10620 5
= 127 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
= 660 10519
imp 10629 89
all 10630
imp 10631 89
+ 10524 658
= 127 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
imp 10628 10640
imp 10613 10641
imp 1270 10412
all 10643
spec 10644 127 1249
spec 10642 1 10645
spec 92 295 1249
mp 10609 10646 10647
mp 10290 10648 1249
mp 10505 10605 10649
mp 10270 10490 10650
intro 10651
mp 10273 10337 10652
intro 10653
mp 10336 1249 10654
intro 10655
gen 10656
mp 10292 10299 10657
intro 10658
dne 10659
intro 10660
mp 692 1249 1249
intro 10662
intro 10663
mp 694 1249 10664
intro 10665
dne 10666
mp 692 10661 10667
intro 10668
mp 676 1249 1249
intro 10670
intro 10671
mp 694 1249 10672
intro 10673
dne 10674
mp 676 10669 10675
intro 10676
mp 695 1249 1249
intro 10678
intro 10679
mp 697 1249 10680
intro 10681
dne 10682
mp 695 10677 10683
intro 10684
mp 697 1249 3171
intro 10686
dne 10687
mp 248 10685 10688
intro 10689
mp 698 10690 1249
mp 10276 1249 10691
intro 10692
gen 10693
mp 700 1249 10694
intro 10695
dne 10696
mp 10242 1249 10697
intro 10698
gen 10699
mp 703 1249 10700
intro 10701
dne 10702
intro 10703
gen 10704
gen 10705
gen 10706
mp 730 10235 10707
intro 10708
imp 534 89
all 10710
+ 916 5
= 10712 17
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 558 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
* 193 5
spec 640 10723 1249
spec 10722 17 10724
imp 566 89
all 10726
imp 10727 89
spec 10726 1 1249
= 10712 412
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 558 10734
imp 10735 89
imp 10736 566
* 842 1
+ 10738 5
= 10739 249
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 2273 10744
imp 10745 89
imp 10746 2282
all 10747
= 527 387
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 259 10753
imp 10754 89
= 387 261
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 259 10760
imp 10761 89
imp 10755 10762
all 10763
all 10764
spec 645 112 1249
spec 10765 17 10766
spec 10748 5 10767
spec 10737 1 10768
mp 534 10769 1249
mp 268 10729 10770
intro 10771
mp 10728 1249 10772
intro 10773
gen 10774
mp 10711 10725 10775
intro 10776
dne 10777
gen 10778
gen 10779
gen 10780
mp 652 10709 10781
intro 10782
mp 259 1249 1249
intro 10784
intro 10785
mp 533 1249 10786
intro 10787
dne 10788
mp 259 1249 10789
mp 531 1249 1249
intro 10791
intro 10792
mp 533 1249 10793
intro 10794
dne 10795
spec 549 1 1249
= 412 1
+ 4783 17
= 10799 42
= 916 546
spec 66 255 1249
spec 10801 1 10802
refl 527
law 10804
subst 10800 526 260 10803 10805
= 1 10799
subst 10807 527 127 1249 10805
subst 10798 527 261 10806 10808
mp 262 10797 10809
intro 10810
mp 551 1249 10811
intro 10812
gen 10813
mp 530 10796 10814
intro 10815
dne 10816
mp 265 10790 10817
intro 10818
intro 10819
gen 10820
gen 10821
gen 10822
gen 10823
mp 646 10783 10824
intro 10825
= 512 168
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 511 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 639 10836
all 10837
= 7 168
imp 10839 89
all 10840
imp 10841 89
+ 8698 5
= 10843 0
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
ind 639
+ 58 0
= 10855 0
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 628 10860
imp 10861 89
spec 10851 0 1249
* 193 0
+ 10864 0
= 10865 0
spec 10857 0 1249
* 6 0
+ 10868 0
= 10869 1
mul0 193
law 10871
add0 10864
law 10873
subst 10870 10864 0 10872 10874
mp 10866 10867 10875
intro 10876
mp 10859 9538 10877
intro 10878
mp 10862 10863 10879
intro 10880
mp 10853 10854 10881
+ 483 5
= 10883 293
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 6996 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
mp 633 1249 1249
intro 10894
intro 10895
mp 635 1249 10896
intro 10897
dne 10898
+ 8117 5
= 10900 295
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 7087 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
= 6 293
imp 10911 89
= 2548 295
imp 10913 89
all 10914
imp 10915 89
+ 483 168
= 10917 293
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10916 10922
imp 10923 89
spec 10908 6 1249
imp 7939 89
= 2554 5
imp 10927 89
all 10928
imp 10929 89
imp 10926 10930
imp 2600 10931
spec 210 6 1249
spec 10932 293 10933
mp 3999 10934 1249
mp 10912 10935 1249
mp 10916 1249 10936
+ 499 6
= 10938 168
spec 10919 1 1249
+ 296 168
= 10941 1
s 512
+ 296 17
s 10944
= 10945 193
refl 10943
law 10947
subst 10946 512 17 1249 10948
addS 499 5
law 10950
subst 10942 10943 168 10949 10951
mp 10939 10940 10952
intro 10953
mp 10921 10937 10954
intro 10955
mp 10924 10925 10956
intro 10957
mp 10910 1249 10958
intro 10959
+ 483 0
= 10961 293
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 4895 10966
imp 10967 89
spec 10908 0 1249
spec 628 112 1249
mp 4895 1249 10970
* 293 193
+ 10972 0
= 10973 168
spec 10963 193 1249
* 295 6
+ 10976 0
= 10977 1
+ 499 293
+ 296 295
= 10980 1
+ 64 1
+ 64 168
= 10982 10983
= 1 295
subst 9612 6 293 1249 9842
refl 293
law 10987
subst 10985 293 6 10986 10988
+ 58 6
refl 10990
law 10991
subst 10984 6 293 10989 10992
subst 10981 10938 168 10952 10993
mulS 293 1
law 10995
add0 10972
law 10997
subst 10978 10972 10979 10996 10998
subst 10978 10979 168 10994 10999
mp 10974 10975 11000
intro 11001
mp 10965 10971 11002
intro 11003
mp 10968 10969 11004
intro 11005
mp 10910 1249 11006
intro 11007
mp 10912 10960 11008
intro 11009
dne 11010
mp 10910 1249 11011
intro 11012
gen 11013
mp 632 10899 11014
intro 11015
dne 11016
intro 11017
mp 511 1249 1249
intro 11019
intro 11020
mp 635 1249 11021
intro 11022
dne 11023
mp 511 11018 11024
mp 10893 1249 11025
intro 11026
gen 11027
mp 638 1249 11028
intro 11029
dne 11030
intro 11031
gen 11032
mp 10838 10882 11033
gen 11034
mp 641 10826 11035
intro 11036
imp 97 628
spec 175 0 1249
spec 11038 1 11039
mp 97 11040 6978
gen 11041
mp 629 11037 11042
intro 11043
= 5 51
= 17 51
= 445 2505
imp 11047 89
all 11048
imp 11049 89
+ 2510 127
= 112 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11050 11056
imp 11057 89
= 112 1
imp 2518 11059
imp 11058 11060
= 169 2468
imp 11062 89
all 11063
imp 11064 89
+ 2473 17
= 127 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
= 7 2468
imp 11074 89
all 11075
imp 11076 89
+ 2473 5
= 127 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 104
imp 11073 11086
all 11087
= 249 547
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 545 11093
imp 11094 89
= 249 559
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 558 11100
imp 11101 89
imp 11102 104
imp 11095 11103
all 11104
all 11105
all 11106
spec 572 5 1249
spec 11107 1 11108
spec 570 0 11109
spec 11088 17 11110
spec 11061 51 11111
mp 608 11112 1249
mp 248 11113 1249
intro 11114
mp 608 1249 1249
intro 11116
intro 11117
mp 610 1249 11118
intro 11119
dne 11120
mp 608 11115 11121
intro 11122
mp 596 1249 1249
intro 11124
intro 11125
mp 610 1249 11126
intro 11127
dne 11128
mp 596 11123 11129
intro 11130
mp 611 1249 1249
intro 11132
intro 11133
mp 613 1249 11134
intro 11135
dne 11136
mp 611 11131 11137
intro 11138
mp 613 1249 3171
intro 11140
dne 11141
mp 248 11139 11142
intro 11143
mp 614 11144 1249
mp 11046 1249 11145
intro 11146
gen 11147
mp 616 1249 11148
intro 11149
dne 11150
mp 11045 1249 11151
intro 11152
gen 11153
mp 619 1249 11154
intro 11155
dne 11156
intro 11157
gen 11158
gen 11159
mp 624 11044 11160
intro 11161
+ 916 17
= 11163 412
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 545 11168
imp 11169 89
+ 4947 112
= 11171 249
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 4764 11176
imp 11177 89
= 7 4110
imp 11179 89
all 11180
imp 11181 89
+ 4947 5
= 11183 249
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11182 11188
imp 11189 89
imp 11190 2846
imp 11178 11191
+ 4959 17
= 11193 387
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 4145 11198
imp 11199 89
= 7 4141
imp 11201 89
all 11202
imp 11203 89
+ 4959 5
= 11205 387
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 11212 104
imp 11200 11213
all 11214
= 500 269
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 498 11220
imp 11221 89
= 512 269
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 511 11227
imp 11228 89
imp 11229 104
imp 11222 11230
all 11231
all 11232
spec 524 127 1249
spec 11233 254 11234
spec 11215 5 11235
spec 11192 1 11236
+ 4115 5
= 249 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11182 11243
imp 11244 89
imp 11245 11190
+ 4981 5
= 11247 387
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 959 11252
imp 11253 89
imp 968 11254
all 11255
= 269 261
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 259 11261
imp 11262 89
= 527 269
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 259 11268
imp 11269 89
imp 11263 11270
all 11271
all 11272
spec 538 127 1249
spec 11273 112 11274
spec 11256 17 11275
spec 11246 5 11276
mp 554 11277 1249
mp 11170 11237 11278
spec 11246 1 11276
mp 566 11280 1249
mp 10736 11279 11281
intro 11282
intro 11283
gen 11284
gen 11285
gen 11286
gen 11287
gen 11288
mp 573 11162 11289
intro 11290
mp 267 1249 10786
intro 11292
dne 11293
mp 259 1249 11294
spec 11165 1 1249
= 10799 1
subst 11297 261 127 4701 10806
mp 528 11296 11298
intro 11299
mp 11167 1249 11300
intro 11301
gen 11302
mp 264 4691 11303
intro 11304
dne 11305
mp 531 11295 11306
intro 11307
intro 11308
gen 11309
gen 11310
gen 11311
gen 11312
mp 539 11291 11313
intro 11314
imp 485 89
all 11316
= 112 17
= 481 10944
= 2115 3781
= 127 112
imp 11320 11321
= 5552 13
= 412 5
imp 11323 11324
all 11325
spec 46 112 1249
spec 11326 17 11327
spec 11322 296 11328
+ 8566 127
= 11330 1
= 249 1
+ 8117 112
+ 8566 112
= 11333 11334
imp 326 2846
imp 121 11336
spec 214 5 1249
spec 11337 1 11338
= 294 413
imp 11340 89
all 11341
imp 11342 89
= 445 653
imp 11344 89
all 11345
imp 11346 89
+ 414 112
= 11348 249
+ 8117 127
= 11350 249
imp 11351 204
imp 11349 11352
imp 11347 11353
= 1738 1266
imp 11355 89
all 11356
imp 11357 89
+ 3594 127
= 11359 387
* 653 1
+ 11361 412
= 11362 387
imp 11363 204
imp 11360 11364
imp 11358 11365
all 11366
= 1755 1380
imp 11368 89
all 11369
imp 11370 89
+ 3790 412
= 11372 269
* 1266 1
+ 11374 17
= 11375 269
imp 11376 204
imp 11373 11377
imp 11371 11378
all 11379
all 11380
= 445 2311
imp 11382 89
all 11383
imp 11384 89
+ 10303 112
= 11386 392
* 1380 1
+ 11388 17
= 11389 392
imp 11390 204
imp 11387 11391
imp 11385 11392
all 11393
all 11394
all 11395
= 481 1193
= 484 1193
imp 11398 204
imp 11397 11399
imp 480 11400
all 11401
all 11402
all 11403
all 11404
spec 493 412 1249
spec 11405 127 11406
spec 11396 17 11407
spec 11381 112 11408
spec 11367 1 11409
spec 11354 5 11410
mp 11343 11411 1249
mp 485 11412 1249
mp 482 11413 1249
mp 108 11339 11414
= 1738 653
imp 11416 89
all 11417
imp 11418 89
= 11330 249
= 11333 249
imp 11421 326
imp 11420 11422
imp 11419 11423
= 1755 1266
imp 11425 89
all 11426
imp 11427 89
+ 3594 412
= 11429 387
+ 11361 127
= 11431 387
imp 11432 204
imp 11430 11433
imp 11428 11434
all 11435
= 2179 1380
imp 11437 89
all 11438
imp 11439 89
+ 3790 249
= 11441 269
imp 11442 11377
imp 11440 11443
all 11444
all 11445
spec 11396 112 11407
spec 11446 17 11447
spec 11436 5 11448
spec 11424 1 11449
mp 480 11450 1249
mp 482 11451 1249
mp 485 11452 1249
mp 204 11415 11453
subst 2884 5 1 11454 2886
subst 7227 1 5 11455 7229
refl 10944
law 11457
subst 11335 5 1 11456 11458
= 1 11348
refl 484
law 11461
subst 11460 484 412 1249 11462
subst 11332 484 10944 11459 11463
subst 11331 412 10944 11464 1249
mp 11319 11329 11465
mp 11318 1249 11466
intro 11467
gen 11468
mp 11317 1249 11469
intro 11470
dne 11471
mp 37 1249 11472
intro 11473
gen 11474
mp 503 1249 11475
intro 11476
dne 11477
intro 11478
mp 516 1249 1249
intro 11480
intro 11481
mp 518 1249 11482
intro 11483
dne 11484
mp 516 11479 11485
intro 11486
mp 518 1249 11021
intro 11488
dne 11489
mp 511 11487 11490
intro 11491
mp 519 11492 1249
intro 11493
mp 504 1249 1249
intro 11495
intro 11496
mp 506 1249 11497
intro 11498
dne 11499
mp 504 11494 11500
intro 11501
mp 498 1249 1249
intro 11503
intro 11504
mp 506 1249 11505
intro 11506
dne 11507
mp 498 11502 11508
intro 11509
mp 507 11510 1249
intro 11511
intro 11512
gen 11513
gen 11514
gen 11515
gen 11516
mp 525 11315 11517
intro 11518
s 11330
+ 11520 1
= 11521 11330
imp 11522 89
all 11523
imp 11524 89
spec 181 481 1249
+ 11348 1
= 11527 11330
imp 11528 89
all 11529
imp 11530 89
= 11521 11348
imp 11532 89
all 11533
imp 11534 89
+ 10614 412
s 11536
+ 11537 1
+ 2170 127
= 11538 11539
imp 11540 89
all 11541
imp 11542 89
+ 11539 1
= 11544 5
imp 11545 89
all 11546
imp 11547 89
= 11538 5
imp 11549 89
all 11550
imp 11551 89
imp 11548 11552
imp 11543 11553
* 1266 127
+ 11555 249
s 11556
+ 11557 1
= 11558 17
imp 11559 89
all 11560
imp 11561 89
= 11558 5
imp 11563 89
all 11564
imp 11565 89
imp 108 11566
imp 11562 11567
all 11568
s 481
spec 125 11570 1249
spec 11569 484 11571
spec 11554 481 11572
+ 8566 413
+ 11574 1
= 11575 11348
imp 11576 89
all 11577
imp 11578 89
= 11521 11574
imp 11580 89
all 11581
imp 11582 89
+ 10614 653
= 11538 11584
imp 11585 89
all 11586
imp 11587 89
+ 11584 1
= 11589 5
imp 11590 89
all 11591
imp 11592 89
imp 11593 11552
imp 11588 11594
spec 11569 10980 11571
spec 11595 484 11596
+ 8566 295
+ 11598 1
= 11599 11574
imp 11600 89
all 11601
imp 11602 89
= 11521 11598
imp 11604 89
all 11605
imp 11606 89
+ 10614 413
= 11538 11608
imp 11609 89
all 11610
imp 11611 89
+ 11608 1
= 11613 5
imp 11614 89
all 11615
imp 11616 89
imp 11617 11552
imp 11612 11618
+ 296 293
spec 11569 11620 11571
spec 11619 10980 11621
= 11570 11620
= 11520 1
imp 11624 11552
spec 110 11570 1249
spec 11625 11620 11626
= 1 11598
addS 296 112
law 11629
refl 11620
law 11631
subst 11628 11620 11570 11630 11632
mp 11623 11627 11633
mp 11607 11622 11634
+ 8566 1
= 11636 8566
imp 11637 89
all 11638
imp 11639 89
+ 10614 1
= 11641 10614
imp 11642 89
all 11643
imp 11644 89
= 1738 5
imp 11646 89
all 11647
imp 11648 89
+ 10614 5
= 11613 11650
imp 11651 89
all 11652
imp 11653 89
imp 11649 11654
imp 11645 11655
+ 11555 1
= 11657 11555
imp 11658 89
all 11659
imp 11660 89
+ 11555 17
+ 11662 1
+ 11555 5
= 11663 11664
imp 11665 89
all 11666
imp 11667 89
imp 108 11668
imp 11661 11669
all 11670
+ 3032 1
= 11672 112
imp 11673 89
all 11674
imp 11675 89
+ 3032 17
+ 11677 1
= 11678 135
imp 11679 89
all 11680
imp 11681 89
imp 108 11682
imp 11676 11683
all 11684
all 11685
spec 144 296 1249
spec 11686 296 11687
spec 11671 293 11688
spec 11656 295 11689
spec 92 296 1249
mp 11640 11690 11691
mp 480 11692 1249
mp 11603 11635 11693
mp 11583 11597 11694
+ 414 1
= 11696 11348
imp 11697 89
all 11698
imp 11699 89
= 11575 414
imp 11701 89
all 11702
imp 11703 89
= 11589 2170
imp 11705 89
all 11706
imp 11707 89
= 2171 5
imp 11709 89
all 11710
imp 11711 89
imp 11712 11593
imp 11708 11713
+ 11555 1266
+ 11715 1
= 11716 17
imp 11717 89
all 11718
imp 11719 89
= 11716 5
imp 11721 89
all 11722
imp 11723 89
imp 108 11724
imp 11720 11725
all 11726
spec 125 10980 1249
spec 11727 483 11728
spec 11714 484 11729
* 413 168
+ 11731 1
= 11732 414
imp 11733 89
all 11734
imp 11735 89
= 11575 11731
imp 11737 89
all 11738
imp 11739 89
* 653 293
= 11589 11741
imp 11742 89
all 11743
imp 11744 89
+ 11741 1
= 11746 5
imp 11747 89
all 11748
imp 11749 89
imp 11750 11593
imp 11745 11751
spec 11727 10976 11728
spec 11752 483 11753
= 10980 10976
= 11574 1
imp 11756 11593
spec 110 10980 1249
spec 11757 10976 11758
= 1 11731
mulS 295 5
law 11761
refl 10976
law 11763
subst 11760 10976 10980 11762 11764
mp 11755 11759 11765
mp 11740 11754 11766
= 11746 3594
imp 11768 89
all 11769
imp 11770 89
imp 2600 11771
imp 10613 11772
= 2179 1266
imp 11774 89
all 11775
imp 11776 89
= 2185 3790
imp 11778 89
all 11779
imp 11780 89
imp 108 11781
imp 11777 11782
all 11783
= 2931 112
imp 11785 89
all 11786
imp 11787 89
* 1380 17
+ 11789 1
= 11790 148
imp 11791 89
all 11792
imp 11793 89
imp 108 11794
imp 11788 11795
all 11796
all 11797
spec 157 295 1249
spec 11798 295 11799
spec 11784 6 11800
spec 11773 1 11801
mp 10609 11802 10647
mp 186 11803 1249
mp 11736 11767 11804
mp 11704 11730 11805
= 484 484
spec 11698 17 1249
mp 11807 11808 11462
intro 11809
mp 11700 11806 11810
mp 11579 11695 11811
mp 11535 11573 11812
= 484 481
= 11348 1
imp 11815 11548
spec 110 484 1249
spec 11816 481 11817
= 1 11330
refl 481
law 11820
subst 11819 481 412 1249 11821
subst 11815 412 481 11822 1249
mp 11814 11818 11823
mp 11531 11813 11824
mp 11525 11526 11825
intro 11826
imp 204 89
spec 360 1 1249
spec 359 5 11829
mp 11828 11830 1249
mp 186 11827 11831
intro 11832
dne 11833
intro 11834
intro 11835
intro 11836
gen 11837
gen 11838
gen 11839
gen 11840
gen 11841
gen 11842
mp 494 11519 11843
intro 11844
= 217 51
imp 11846 89
all 11847
imp 11848 89
spec 181 51 1249
imp 1691 1784
imp 1186 11851
= 217 17
imp 11853 89
all 11854
imp 11855 89
imp 108 1784
imp 11856 11857
all 11858
spec 125 216 1249
spec 11859 112 11860
spec 11852 51 11861
mp 375 11862 1249
mp 383 11863 1249
mp 11849 11850 11864
intro 11865
dne 11866
intro 11867
mp 384 1249 11868
= 113 0
imp 11870 89
all 11871
imp 11872 89
imp 1001 734
imp 829 11874
spec 1789 17 1790
spec 11875 0 11876
mp 379 11877 1249
imp 11059 1001
spec 110 17 1249
spec 11879 0 11880
mp 385 11881 1249
mp 11873 11878 11882
mp 9542 9543 11883
intro 11884
dne 11885
intro 11886
mp 386 1249 11887
spec 457 1 1249
mp 331 1808 1249
intro 11890
mp 334 1824 11891
intro 11892
mp 337 11889 11893
intro 11894
intro 11895
intro 11896
mp 461 11888 11897
intro 11898
mp 464 11869 11899
intro 11900
intro 11901
intro 11902
intro 11903
intro 11904
intro 11905
gen 11906
gen 11907
gen 11908
gen 11909
mp 476 11845 11910
intro 11911
imp 230 89
imp 9569 4724
spec 360 17 1249
spec 11914 51 11915
= 7360 17
imp 11917 89
all 11918
imp 11919 89
= 294 1928
imp 11921 89
all 11922
imp 11923 89
= 1929 5
imp 11925 89
all 11926
imp 11927 89
imp 11928 2600
imp 11924 11929
spec 4054 2111 4055
spec 11930 5 11931
mp 366 11932 1249
= 7360 5
imp 11934 89
all 11935
imp 11936 89
= 1929 17
imp 11938 89
all 11939
imp 11940 89
imp 108 11928
imp 11941 11942
= 8408 17
imp 11944 89
all 11945
imp 11946 89
= 8408 5
imp 11948 89
all 11949
imp 11950 89
imp 108 11951
imp 11947 11952
all 11953
spec 125 2111 1249
spec 11954 1 11955
spec 11943 5 11956
= 7360 362
imp 11958 89
all 11959
imp 11960 89
= 1929 1928
imp 11962 89
all 11963
imp 11964 89
imp 11928 11928
imp 11965 11966
spec 11954 2111 11955
spec 11967 1 11968
= 2111 2111
= 362 1
imp 11971 11928
spec 110 2111 1249
spec 11972 2111 11973
refl 2111
law 11975
mp 11970 11974 11976
mp 11961 11969 11977
+ 5378 1
= 11979 5
imp 11980 89
all 11981
imp 11982 89
= 7360 5378
imp 11984 89
all 11985
imp 11986 89
= 1929 5381
imp 11988 89
all 11989
imp 11990 89
= 9719 5
imp 11992 89
all 11993
imp 11994 89
imp 11995 11928
imp 11991 11996
spec 11954 52 11955
spec 11997 1 11998
= 1929 69
imp 12000 89
all 12001
imp 12002 89
imp 1001 12003
imp 3991 12004
= 1705 148
imp 12006 89
all 12007
imp 12008 89
imp 108 12009
imp 7018 12010
all 12011
spec 156 1 1714
spec 12012 17 12013
spec 12005 51 12014
mp 92 12015 6930
mp 230 12016 1249
mp 11987 11999 12017
= 5378 1
imp 12019 11995
spec 110 52 1249
spec 12020 1 12021
mp 53 12022 5440
mp 11983 12018 12023
mp 11937 11978 12024
mp 11937 11957 12025
mp 204 12026 1249
mp 11920 11933 12027
mp 4036 4037 12028
intro 12029
mp 11913 11916 12030
intro 12031
intro 12032
gen 12033
gen 12034
gen 12035
mp 371 11912 12036
intro 12037
imp 7227 89
spec 209 5 7209
imp 796 326
spec 206 5 1249
spec 12041 1 12042
mp 200 12043 1249
mp 204 12040 12044
spec 9742 1 9743
subst 7227 1 5 1249 7229
mp 104 12046 12047
mp 108 1249 12048
intro 12049
mp 12039 12045 12050
intro 12051
gen 12052
gen 12053
mp 361 12038 12054
intro 12055
mp 345 1249 1249
intro 12057
intro 12058
mp 347 1249 12059
intro 12060
dne 12061
mp 342 1249 1249
intro 12063
intro 12064
mp 344 12062 12065
intro 12066
dne 12067
mp 221 12068 1249
mp 226 12069 1249
intro 12070
intro 12071
intro 12072
gen 12073
gen 12074
gen 12075
mp 354 12056 12076
intro 12077
spec 4054 1 4055
spec 6972 5 12079
spec 2849 1 2850
mp 108 12081 1249
mp 187 12082 1249
mp 186 12080 12083
mp 204 12084 1249
mp 4036 4037 12085
intro 12086
dne 12087
intro 12088
intro 12089
gen 12090
gen 12091
mp 215 12078 12092
intro 12093
mp 192 9476 1249
spec 1135 1 1249
+ 295 5
= 12097 1
= 1 133
refl 135
law 12100
subst 12099 135 17 1249 12101
subst 5200 17 135 12102 5207
= 12097 128
+ 51 3781
+ 112 193
+ 127 6
= 1 12107
= 12107 1
+ 112 222
+ 127 2102
= 12111 1
+ 51 113
+ 51 3581
= 12114 222
spec 2116 1 2117
refl 12113
law 12117
subst 12115 113 3781 12116 12118
+ 127 222
+ 51 128
= 12120 12121
spec 5784 51 5785
spec 12122 1 12123
subst 12112 12113 12105 12119 12124
= 12107 128
refl 12106
law 12127
subst 12126 193 222 7990 12128
subst 12109 12110 12105 12125 12129
subst 12108 12106 12105 12130 12128
+ 2077 1
+ 2079 5
= 12133 1
+ 2079 1
= 12135 12121
spec 7378 112 7379
spec 12136 1 12137
subst 12134 12113 12105 12119 12138
= 12097 13
refl 294
law 12141
subst 12140 293 2077 2138 12142
subst 12098 12132 12105 12139 12143
subst 12098 12105 12106 12131 12144
subst 12104 193 5 8715 12145
subst 12098 135 17 12103 12146
mp 6967 12096 12147
intro 12148
mp 1137 1249 12149
intro 12150
gen 12151
mp 196 12095 12152
intro 12153
dne 12154
mp 6970 1249 12155
intro 12156
= 112 113
= 1 2122
refl 7947
law 12160
subst 12159 7947 17 8358 12161
subst 12158 0 1 9483 12162
subst 11059 25 5 1249 12163
mp 37 1249 12164
intro 12165
dne 12166
mp 6970 1249 12167
intro 12168
mp 192 12157 12169
intro 12170
dne 12171
mp 6970 1249 12172
intro 12173
gen 12174
mp 107 1249 12175
intro 12176
dne 12177
intro 12178
intro 12179
gen 12180
gen 12181
mp 211 12094 12182
intro 12183
imp 186 89
= 8 168
imp 12186 89
all 12187
imp 12188 89
imp 12185 12189
all 12190
imp 206 12191
all 12192
imp 97 89
imp 12194 9511
all 12195
ind 206
mp 97 1249 6978
intro 12198
dne 12199
intro 12200
gen 12201
mp 12196 12197 12202
= 25 293
imp 12204 89
all 12205
imp 12206 89
spec 175 1 1249
spec 174 17 12208
imp 9569 444
spec 12210 1 1249
= 445 6
imp 12212 89
all 12213
imp 12214 89
imp 1001 12215
spec 175 17 1249
spec 12216 1 12217
mp 121 12218 1249
subst 4051 193 5 8715 12219
mp 6970 1249 12220
intro 12221
mp 796 12211 12222
mp 326 12209 12223
subst 9565 193 5 8715 12224
mp 12207 1249 12225
intro 12226
gen 12227
mp 196 12095 12228
intro 12229
dne 12230
mp 12189 1249 12231
intro 12232
spec 97 6 1249
subst 9494 0 1 9483 12234
mp 12189 1249 12235
intro 12236
mp 192 12233 12237
intro 12238
dne 12239
intro 12240
gen 12241
intro 12242
gen 12243
mp 12193 12203 12244
mp 207 12184 12245
intro 12246
= 193 0
imp 12248 89
= 6 193
imp 12250 89
all 12251
imp 12252 89
imp 12249 12253
imp 198 12254
all 12255
= 0 0
imp 12257 89
= 0 193
imp 12259 89
all 12260
imp 12261 89
imp 12258 12262
ind 198
refl 0
law 12265
mp 12257 1249 12266
intro 12267
dne 12268
intro 12269
mp 12263 12264 12270
= 193 193
spec 12251 1 1249
refl 193
law 12274
mp 12272 12273 12275
intro 12276
intro 12277
intro 12278
gen 12279
mp 12256 12271 12280
mp 199 12247 12281
intro 12282
mp 186 12080 1249
spec 110 1 1249
spec 109 5 12285
subst 2884 5 1 1249 2886
mp 7227 12286 12287
mp 204 12284 12288
mp 4036 4037 12289
intro 12290
intro 12291
gen 12292
gen 12293
mp 190 12283 12294
intro 12295
nz 1
law 12297
+ 5 193
= 12299 7945
+ 1 6
= 12301 7976
imp 12302 1256
+ 1 168
= 12304 13
= 168 5
imp 12305 12306
all 12307
spec 46 193 1249
spec 12308 0 12309
spec 12303 5 12310
+ 17 6
= 12312 1
= 1 7947
refl 7945
law 12315
subst 12314 7945 5 7951 12316
subst 7923 5 7945 12317 1249
+ 17 2102
= 12319 1
+ 17 222
= 12321 7933
spec 5628 51 5629
spec 12322 1 12323
subst 12320 6831 7920 7931 12324
= 12312 25
refl 12299
law 12327
subst 12326 193 222 7990 12328
subst 12313 6830 7920 12325 12329
subst 12313 7920 7 7966 12330
subst 12313 7 7945 12318 12331
mp 12300 12311 12332
mp 12248 12298 12333
mp 89 1249 12334
intro 12335
gen 12336
mp 179 1249 12337
intro 12338
dne 12339
intro 12340
gen 12341
mp 182 12296 12342
intro 12343
spec 9852 1 1249
+ 293 5
= 12346 193
= 1 135
refl 25
law 12349
subst 12348 25 5 1249 12350
subst 2884 5 25 12351 2886
= 12346 1
+ 51 42
s 25
s 135
= 1 12356
= 12356 1
+ 42 51
+ 5 112
+ 12360 51
= 12361 1
+ 1 7924
spec 6832 17 6834
+ 1 7942
+ 5 2114
= 12366 8
refl 12365
law 12368
subst 12367 7942 7924 8353 12369
+ 12360 1
= 12371 5626
spec 22 17 5327
spec 12372 51 12373
subst 12362 12365 12363 12370 12374
subst 12362 12363 12354 12364 12375
s 42
= 1 12361
+ 42 0
s 12379
+ 12360 0
s 12381
= 12382 193
add0 42
law 12384
refl 12380
law 12386
subst 12383 12379 42 12385 12387
addS 42 0
law 12389
subst 12362 12380 12377 12388 12390
refl 12359
law 12392
subst 12378 12359 12377 12391 12393
= 12356 193
spec 3782 1 3783
refl 12355
law 12397
subst 12395 25 42 12396 12398
subst 12358 12377 12359 12394 12399
subst 12358 12359 12354 12376 12400
subst 12357 12355 12354 12401 12398
+ 2077 5
= 12403 1
+ 51 135
= 12405 222
refl 7933
law 12407
subst 12406 25 42 12396 12408
= 12132 12113
spec 7378 17 7379
spec 12410 1 12411
subst 12404 7933 12354 12409 12412
= 12346 13
refl 169
law 12415
subst 12414 168 7924 8368 12416
subst 12353 7932 12354 12413 12417
subst 12353 12354 12355 12402 12418
subst 12347 25 5 12352 12419
mp 170 12345 12420
intro 12421
mp 9854 1249 12422
intro 12423
gen 12424
mp 107 1249 12425
intro 12426
dne 12427
intro 12428
gen 12429
gen 12430
mp 176 12344 12431
intro 12432
spec 130 1 1249
+ 113 5
= 12435 18
= 6093 113
= 3581 112
imp 12437 12438
= 3437 8
= 3436 5
imp 12440 12441
all 12442
spec 40 113 1249
spec 12443 17 12444
spec 12439 5 12445
+ 3581 17
= 12447 1
+ 1 12360
+ 133 5
= 1 12450
= 12450 1
+ 17 127
+ 12453 5
= 12454 1
+ 5 3781
spec 32 112 5644
+ 17 3581
= 12458 25
refl 5626
law 12460
subst 12459 113 3781 12116 12461
+ 12453 1
+ 17 128
= 12463 12464
spec 5284 112 5285
spec 12465 1 12466
subst 12455 5626 12456 12462 12467
subst 12455 12456 12449 12457 12468
= 12450 13
spec 2116 5 2117
refl 159
law 12472
subst 12470 135 12360 12471 12473
subst 12452 12371 12449 12469 12474
subst 12451 159 12449 12475 12473
+ 3781 5
+ 5 127
+ 12478 17
= 12479 1
+ 1 135
+ 5 133
= 12482 8
refl 12481
law 12484
subst 12483 135 12360 12471 12485
+ 12478 1
= 12487 5793
spec 22 112 5327
spec 12488 5 12489
subst 12480 12481 12449 12486 12490
= 12447 42
refl 12435
law 12493
subst 12492 113 3781 12116 12494
subst 12448 12477 12449 12491 12495
subst 12448 12449 159 12476 12496
subst 12448 159 18 1249 12497
mp 12436 12446 12498
mp 114 12434 12499
intro 12500
mp 132 1249 12501
intro 12502
gen 12503
mp 162 1249 12504
intro 12505
dne 12506
intro 12507
gen 12508
gen 12509
gen 12510
mp 167 12433 12511
intro 12512
= 2018 146
imp 12514 89
all 12515
imp 12516 89
= 2030 1856
imp 12518 89
all 12519
imp 12520 89
+ 362 1936
+ 1856 12522
= 12523 146
spec 12519 12522 1249
+ 1928 64
+ 1875 12526
= 12527 719
= 1 5169
refl 921
law 12530
subst 12529 921 127 1249 12531
subst 4698 127 921 12532 4700
* 5169 5
+ 1928 12534
+ 1875 12535
* 5169 1
= 12536 12537
= 1 3581
refl 113
law 12540
subst 12539 113 17 1249 12541
subst 5200 17 113 12542 5207
= 12536 1
+ 362 1103
+ 5212 12545
+ 64 12546
* 921 113
* 5169 3581
= 1 12549
= 12549 1
+ 5 412
* 12552 3781
+ 17 249
* 12554 12478
= 12555 1
+ 64 362
+ 5212 1103
+ 12557 12558
+ 6027 1928
+ 578 2213
+ 12560 12561
= 12562 1
+ 362 12558
+ 64 12564
+ 1928 12561
+ 6027 12566
= 12567 6044
+ 1928 5255
+ 578 1929
= 12569 12570
spec 8411 5212 8412
spec 12571 1103 12572
refl 12565
law 12574
subst 12568 12564 12546 12573 12575
+ 12560 1
+ 6027 1929
= 12577 12578
spec 6160 362 6161
spec 12579 12558 12580
subst 12563 12565 12547 12576 12581
* 5 3781
* 412 3781
+ 12583 12584
* 17 12478
* 249 12478
+ 12586 12587
= 12588 1
+ 12557 12584
+ 12560 12587
= 12591 12577
= 12587 1
+ 5542 1856
+ 5852 1875
= 12595 1
+ 5212 1856
+ 578 1875
= 12598 5255
spec 5859 112 5860
refl 12597
law 12601
subst 12599 1856 1103 12600 12602
+ 1 1875
= 12595 12604
refl 12594
law 12606
subst 12605 5542 5212 5861 12607
subst 12596 12597 12558 12603 12608
* 249 8
+ 5852 5858
= 12610 12611
* 387 8
* 387 5
+ 12614 8529
= 12613 12615
all 12616
spec 74 412 1249
spec 12617 1 12618
spec 12612 112 12619
subst 12593 12594 12558 12609 12620
refl 12590
law 12622
subst 12592 12584 12558 12621 12623
+ 1 12587
= 12588 12625
= 12586 1
+ 59 362
+ 69 1928
= 12629 1930
refl 12628
law 12631
subst 12630 59 64 7423 12632
spec 5395 1 5396
spec 72 112 12634
subst 12627 12628 12557 12633 12635
refl 12585
law 12637
subst 12626 12583 12557 12636 12638
subst 12589 12590 12559 12624 12639
* 12554 1
+ 70 5858
= 12641 12642
* 135 1
+ 766 59
= 12644 12645
all 12646
spec 80 5 1249
spec 12647 412 12648
spec 12643 3781 12649
subst 12556 12585 12559 12640 12650
subst 12556 12559 12547 12582 12651
* 12552 113
* 12554 3581
= 12654 12641
refl 12653
law 12656
subst 12655 113 3781 12116 12657
* 1 3581
= 12549 12659
spec 5489 5 5490
refl 12548
law 12662
subst 12660 921 12552 12661 12663
subst 12551 12653 12553 12658 12664
subst 12551 12553 12547 12652 12665
subst 12550 12548 12547 12666 12663
+ 5212 362
+ 64 12668
+ 1103 12669
+ 578 1928
+ 6027 12671
+ 2213 12672
= 12673 1
+ 1103 12668
+ 64 12675
+ 2213 12671
+ 6027 12677
= 12678 6044
= 12677 1
+ 1103 362
+ 5212 12681
+ 2213 1928
+ 578 12683
= 12684 5255
+ 2213 1
+ 1 2213
= 12686 12687
spec 15 1103 1249
spec 12688 362 12689
refl 12682
law 12691
subst 12685 12681 12545 12690 12692
+ 2213 5255
+ 578 12686
= 12694 12695
+ 2243 8
+ 2243 1
+ 5 12698
= 12697 12699
all 12700
spec 34 1103 1249
spec 12701 5212 12702
spec 12696 362 12703
subst 12680 12682 12546 12693 12704
refl 12676
law 12706
subst 12679 12675 12546 12705 12707
+ 2213 6044
+ 6027 12686
= 12709 12710
spec 12701 64 12702
spec 12711 12668 12712
subst 12674 12676 12547 12708 12713
* 921 1
+ 362 12715
+ 1103 12716
+ 2213 12535
= 12718 12686
= 12535 1
+ 64 5212
+ 362 12721
+ 6027 578
+ 1928 12723
= 12724 1
+ 362 5212
+ 64 12726
+ 1928 578
+ 6027 12728
= 12729 6044
spec 1931 5212 1932
refl 12727
law 12732
subst 12730 12726 12668 12731 12733
+ 1928 6044
= 12735 12578
spec 8411 64 8412
spec 12736 5212 12737
subst 12725 12727 12669 12734 12738
= 12535 1929
= 12534 1
* 12552 1
* 12554 5
= 12743 1
+ 59 5542
+ 69 5852
= 12746 1
+ 64 5542
+ 6027 5852
= 12749 6044
refl 12748
law 12751
subst 12750 5542 5212 5861 12752
= 12746 5865
refl 12745
law 12755
subst 12754 59 64 7423 12756
subst 12747 12748 12721 12753 12757
spec 12643 1 12649
subst 12744 12745 12721 12758 12759
= 12534 64
refl 12715
law 12762
subst 12761 921 12552 12661 12763
subst 12741 12742 12721 12760 12764
refl 12716
law 12766
subst 12740 12715 12721 12765 12767
subst 12720 12722 12669 12739 12768
refl 12717
law 12770
subst 12719 12716 12669 12769 12771
+ 1 12535
= 12536 12773
+ 1856 12716
refl 12775
law 12776
subst 12774 1856 1103 12600 12777
subst 12544 12717 12670 12772 12778
subst 12544 12670 12547 12714 12779
subst 12544 12547 12548 12667 12780
subst 12538 113 17 12543 12781
subst 12528 921 127 12533 12782
mp 12524 12525 12783
intro 12784
mp 12521 1249 12785
intro 12786
gen 12787
mp 116 1249 12788
intro 12789
dne 12790
mp 12517 1249 12791
intro 12792
gen 12793
mp 131 1249 12794
intro 12795
dne 12796
intro 12797
intro 12798
gen 12799
gen 12800
gen 12801
gen 12802
mp 158 12513 12803
intro 12804
+ 412 112
+ 12806 1
= 12807 133
imp 12808 89
all 12809
imp 12810 89
+ 249 127
+ 12812 1
= 12813 12806
imp 12814 89
all 12815
imp 12816 89
+ 12806 8
= 12818 133
spec 12815 8 1249
+ 12812 18
= 12821 3781
+ 5169 1
= 12821 12823
= 12821 1
+ 112 412
+ 5 12826
+ 1 12827
+ 921 113
+ 5169 3581
= 1 12830
= 12830 1
+ 12552 3781
+ 12554 12478
= 12834 1
+ 1 12826
+ 5 12836
spec 32 12826 5644
+ 412 3781
+ 5 12839
+ 249 12478
+ 17 12841
= 12842 25
= 12841 1
+ 1 12806
+ 5 12812
= 12846 8
spec 5489 112 5490
refl 12845
law 12849
subst 12847 12806 12826 12848 12850
+ 249 8
+ 5 1447
= 12852 12853
+ 387 8
+ 5 1544
= 12855 12856
all 12857
spec 34 412 1249
spec 12858 1 12859
spec 12854 112 12860
subst 12844 12845 12836 12851 12861
refl 12840
law 12863
subst 12843 12839 12836 12862 12864
+ 12554 1
+ 17 1447
= 12866 12867
spec 5284 412 5285
spec 12868 3781 12869
subst 12835 12840 12837 12865 12870
subst 12835 12837 12828 12838 12871
+ 12552 113
+ 12554 3581
= 12874 12866
refl 12873
law 12876
subst 12875 113 3781 12116 12877
+ 1 3581
= 12830 12879
refl 12829
law 12881
subst 12880 921 12552 12661 12882
subst 12832 12873 12833 12878 12883
subst 12832 12833 12828 12872 12884
subst 12831 12829 12828 12885 12882
+ 12826 13
+ 127 249
+ 12888 5336
= 12889 1
+ 1 12552
+ 112 12891
+ 5 12554
+ 127 12893
= 12894 1
+ 112 12552
+ 1 12896
+ 127 12554
+ 5 12898
= 12899 8
+ 127 25
= 12901 12464
spec 5784 5 5785
spec 12902 412 12903
refl 12897
law 12905
subst 12900 12896 12827 12904 12906
spec 5794 12552 5795
subst 12895 12897 12828 12907 12908
+ 412 13
+ 112 12910
+ 249 5336
+ 127 12912
= 12913 128
= 12912 1
+ 1 921
+ 5 5169
= 12917 8
refl 12916
law 12919
subst 12918 921 12552 12661 12920
spec 12854 5 12860
subst 12915 12916 12891 12921 12922
refl 12911
law 12924
subst 12914 12910 12891 12923 12925
+ 12888 1
+ 127 1447
= 12927 12928
+ 921 1
= 12930 5781
all 12931
spec 23 112 1249
spec 12932 412 12933
spec 12929 13 12934
subst 12890 12911 12892 12926 12935
subst 12890 12892 12828 12909 12936
+ 12826 8
+ 12888 18
= 12939 12927
refl 12938
law 12941
subst 12940 8 13 5586 12942
+ 1 18
= 12821 12944
refl 12818
law 12946
subst 12945 12806 12826 12848 12947
subst 12825 12938 12887 12943 12948
subst 12825 12887 12828 12937 12949
subst 12825 12828 12829 12886 12950
subst 12824 113 17 12543 12951
subst 12822 921 127 12533 12952
mp 12819 12820 12953
intro 12954
mp 12817 1249 12955
intro 12956
gen 12957
mp 116 1249 12958
intro 12959
dne 12960
mp 12811 1249 12961
intro 12962
gen 12963
mp 131 1249 12964
intro 12965
dne 12966
intro 12967
intro 12968
gen 12969
gen 12970
gen 12971
gen 12972
mp 145 12805 12973
intro 12974
= 5792 17
spec 9765 8 1249
+ 412 18
= 12978 1
= 12978 13
= 1 3436
subst 12981 3581 112 1249 3588
refl 112
law 12983
subst 7165 112 3581 12982 12984
+ 1 12478
+ 3436 5
= 1 12987
= 12987 1
+ 3778 5
= 12990 1
+ 5 2115
spec 32 127 5644
+ 17 921
= 12994 25
spec 5553 1 5554
refl 5793
law 12997
subst 12995 128 2115 12996 12998
+ 3778 1
+ 17 1187
= 13000 13001
spec 5284 127 5285
spec 13002 1 13003
subst 12991 5793 12992 12999 13004
subst 12991 12992 12986 12993 13005
= 12987 13
spec 5553 5 5554
refl 6093
law 13009
subst 13007 3581 12478 13008 13010
subst 12989 12487 12986 13006 13011
subst 12988 6093 12986 13012 13010
+ 127 13
+ 412 5336
= 13015 1
+ 5 3436
= 13017 8
refl 12879
law 13019
subst 13018 3581 12478 13008 13020
all 12854
spec 34 127 1249
spec 13022 1 13023
spec 5783 5 13024
subst 13016 12879 12986 13021 13025
= 12978 1187
refl 5792
law 13028
subst 13027 8 13 5586 13029
subst 12979 13014 12986 13026 13030
subst 12979 12986 6093 13013 13031
subst 12980 3581 112 12985 13032
subst 12979 113 17 12543 13033
mp 12976 12977 13034
intro 13035
mp 9767 1249 13036
intro 13037
gen 13038
mp 116 1249 13039
intro 13040
dne 13041
mp 4838 1249 13042
intro 13043
gen 13044
mp 116 1249 13045
intro 13046
dne 13047
intro 13048
intro 13049
gen 13050
gen 13051
gen 13052
mp 126 12975 13053
intro 13054
= 7945 1
spec 106 0 1249
= 7947 1
subst 13058 5 1 1249 7951
mp 13056 13057 13059
intro 13060
intro 13061
gen 13062
gen 13063
mp 111 13055 13064
intro 13065
= 1934 193
spec 100 51 1249
= 1 6
subst 13069 193 222 7990 12275
subst 7975 222 193 13070 7973
mp 13067 13068 13071
intro 13072
gen 13073
mp 103 13066 13074
intro 13075
spec 95 1 1249
spec 3 1 1249
mp 3 13077 13078
intro 13079
gen 13080
mp 98 13076 13081
intro 13082
= 7976 1
spec 90 0 1249
mp 13084 13085 7980
intro 13086
gen 13087
mp 93 13083 13088
intro 13089
* 69 193
* 5 193
* 17 13092
= 13091 13093
imp 84 13094
all 13095
* 59 0
* 1 0
* 5 13098
= 13097 13099
ind 84
* 69 0
= 13102 1
* 5 0
* 17 0
= 13105 70
= 1 13104
mul0 1
law 13108
refl 13098
law 13110
subst 13107 13098 0 13109 13111
refl 13104
law 13113
subst 13106 0 13098 13112 13114
= 1 13105
mul0 5
law 13117
subst 13116 13104 0 13118 13114
subst 9477 13104 13099 13115 13119
mul0 59
law 13121
subst 13103 0 13099 13120 13122
mp 13100 13101 13123
* 818 6
= 13125 1
+ 82 69
* 818 5
+ 13128 818
= 13129 1
+ 83 69
+ 8637 818
= 13132 1
+ 59 5
* 17 13134
+ 69 17
* 112 13136
= 13137 766
* 17 6
= 1 13139
mulS 5 1
law 13141
refl 13092
law 13143
subst 13140 13092 13134 13142 13144
refl 13135
law 13146
subst 13138 13134 13092 13145 13147
= 1 13137
+ 69 1
* 112 13150
+ 8637 766
= 13151 13152
spec 6226 59 6227
spec 13153 5 13154
subst 13149 13135 13131 13155 13147
subst 13133 13135 13093 13148 13156
= 13129 7725
refl 13127
law 13159
subst 13158 82 83 1249 13160
subst 13130 13131 13093 13157 13161
mulS 69 1
law 13163
subst 13126 13127 13093 13162 13164
intro 13165
gen 13166
mp 13096 13124 13167
gen 13168
gen 13169
mp 87 13090 13170
intro 13171
+ 112 17
* 13173 5
= 13174 1
* 1 18
* 5 13173
= 13177 1
+ 2111 64
+ 362 6027
= 13180 1
+ 70 64
+ 148 6027
+ 148 1
= 13183 13184
spec 66 1 1249
spec 65 5 13186
refl 13182
law 13188
subst 13185 64 59 13187 13189
+ 1 6027
= 13180 13191
spec 65 17 13186
refl 13179
law 13194
subst 13192 2111 70 13193 13195
subst 13181 13182 77 13190 13196
* 5 113
+ 362 59
= 13198 13199
spec 73 17 5432
spec 13200 5 13201
subst 13178 13179 77 13197 13202
* 13173 1
* 1 13173
= 13204 13205
spec 66 18 1249
spec 13206 1 13207
subst 13175 13176 77 13203 13208
gen 13209
gen 13210
gen 13211
mp 81 13172 13212
intro 13213
* 17 12299
* 17 193
+ 69 13216
= 13215 13217
imp 72 13218
all 13219
* 5 7976
+ 59 13104
= 13221 13222
ind 72
* 17 7945
= 13225 1
= 69 1
+ 59 0
+ 69 0
= 13229 13150
refl 13228
law 13231
subst 13230 0 13104 13119 13232
= 1 13229
add0 59
law 13235
subst 13234 13228 59 13236 13232
subst 13227 13228 13222 13233 13237
= 13225 70
refl 13221
law 13240
subst 13239 7976 1 7980 13241
subst 13226 59 13222 13238 13242
mp 13223 13224 13243
* 112 12312
= 13245 1
* 17 9
s 18
* 112 13248
= 13249 1
+ 68 17
* 112 18
+ 13252 112
= 13253 1
+ 71 17
+ 818 148
+ 13256 112
= 13257 1
+ 70 17
+ 69 13259
+ 148 112
+ 818 13261
= 13262 1705
* 112 6
= 1 13264
mulS 17 1
law 13266
refl 13216
law 13268
subst 13265 13216 13259 13267 13269
refl 13260
law 13271
subst 13263 13259 13216 13270 13272
+ 13256 1
+ 818 13184
= 13274 13275
+ 6000 5
+ 13277 1
+ 6000 8
= 13278 13279
all 13280
spec 23 69 1249
spec 13281 70 13282
spec 13276 17 13283
subst 13258 13260 13217 13273 13284
= 13253 3781
refl 13251
law 13287
subst 13286 68 71 1249 13288
subst 13254 13255 13217 13285 13289
mulS 17 8
law 13291
subst 13250 13251 13217 13290 13292
= 13245 766
addS 5 1
law 13295
refl 13215
law 13297
subst 13294 12299 9 13296 13298
subst 13246 13247 13217 13293 13299
intro 13300
gen 13301
mp 13220 13244 13302
gen 13303
gen 13304
mp 75 13214 13305
intro 13306
= 13092 10723
imp 65 13308
all 13309
= 13098 48
ind 65
= 13104 1
* 0 5
= 1 13314
spec 49 1 1249
refl 48
law 13317
subst 13315 48 0 13316 13318
subst 13313 0 48 13319 13109
mp 13311 13312 13320
= 13139 1
= 13136 1
+ 64 5
* 6 17
= 1 13325
spec 62 1 1249
spec 61 5 13327
refl 10723
law 13329
subst 13326 10723 13324 13328 13330
= 13136 42
refl 13134
law 13333
subst 13332 59 64 1249 13334
subst 13323 13324 10723 13331 13335
subst 13322 13134 10723 13336 13142
intro 13337
gen 13338
mp 13310 13321 13339
gen 13340
mp 67 13307 13341
intro 13342
* 6 193
+ 13092 193
= 13344 13345
imp 61 13346
all 13347
+ 13098 0
= 10864 13349
ind 61
= 10868 1
+ 13104 0
= 1 13353
add0 13098
law 13355
refl 13349
law 13357
subst 13354 13349 13098 13356 13358
subst 9477 13098 13349 13359 13112
subst 13352 0 13349 13360 10872
mp 13350 13351 13361
* 168 6
= 13363 1
+ 8200 168
= 13365 1
+ 60 6
+ 69 5
+ 13368 168
= 13369 1
+ 60 5
s 13371
+ 13368 17
s 13373
= 13374 1
+ 13134 1
s 13376
+ 13136 5
s 13378
= 13379 1
+ 13134 193
+ 13136 6
= 13382 12301
refl 13381
law 13384
subst 13383 13134 13092 13145 13385
= 1 13382
addS 13134 1
law 13388
subst 13387 13381 13377 13389 13385
subst 13380 13381 13345 13386 13390
= 13374 193
+ 13368 1
+ 13150 5
= 13393 13394
+ 904 1
+ 1705 5
= 13396 13397
all 13398
spec 29 59 1249
spec 13399 1 13400
spec 13395 5 13401
refl 13372
law 13403
subst 13392 13371 13376 13402 13404
subst 13375 13377 13345 13391 13405
addS 60 5
law 13407
subst 13370 13372 13345 13406 13408
= 13365 12304
subst 13410 58 60 1249 10992
subst 13366 13367 13345 13409 13411
mulS 6 1
law 13413
subst 13364 10990 13345 13412 13414
intro 13415
gen 13416
mp 13348 13362 13417
gen 13418
mp 63 13343 13419
intro 13420
* 51 193
= 13422 193
imp 56 13423
all 13424
* 51 0
= 13426 0
ind 56
mul0 51
law 13429
mp 13427 13428 13430
* 51 6
= 13432 1
+ 55 51
+ 234 51
= 13435 1
+ 55 0
s 13437
+ 234 0
s 13439
= 13440 1
s 55
= 235 193
refl 13442
law 13444
subst 13443 55 1 1249 13445
= 13440 193
add0 55
law 13448
refl 13438
law 13450
subst 13447 13437 55 13449 13451
subst 13441 13442 193 13446 13452
addS 55 0
law 13454
subst 13436 13438 193 13453 13455
mulS 51 1
law 13457
subst 13433 13434 193 13456 13458
intro 13459
gen 13460
mp 13425 13431 13461
mp 57 13421 13462
intro 13463
+ 13098 1
+ 13104 5
= 13466 1
= 13466 13
refl 13465
law 13469
subst 13468 13098 0 13109 13470
subst 13467 2 1 13078 13471
mulS 1 0
law 13473
subst 12019 13465 1 13472 13474
gen 13475
mp 54 13464 13476
intro 13477
* 0 193
= 13479 0
imp 49 13480
all 13481
* 0 0
= 13483 0
ind 49
mul0 0
law 13486
mp 13484 13485 13487
* 0 6
= 13489 1
+ 48 0
+ 13314 0
= 13492 1
add0 48
law 13494
subst 13493 48 0 1249 13495
mulS 0 1
law 13497
subst 13490 13491 0 13496 13498
intro 13499
gen 13500
mp 13482 13488 13501
mp 50 13478 13502
intro 13503
= 113 25
imp 13505 11318
= 128 8
= 127 5
imp 13507 13508
all 13509
spec 40 17 1249
spec 13510 5 13511
spec 13506 1 13512
= 135 1
= 12360 1
spec 14 5 7972
subst 13515 13 8 13516 1249
subst 13514 42 8 13517 12396
mp 36 13513 13518
intro 13519
gen 13520
gen 13521
gen 13522
mp 47 13504 13523
intro 13524
+ 17 193
= 13526 12299
imp 13527 37
imp 38 13528
all 13529
= 7945 7976
imp 13531 104
ind 38
subst 13058 7976 1 7980 1249
subst 2846 7945 1 13534 12317
intro 13535
mp 13532 13533 13536
= 12355 9
inj 25 8
law 13539
+ 112 6
= 13541 1
subst 13542 12299 9 13296 1249
= 1 13541
addS 17 1
law 13545
refl 13526
law 13547
subst 13544 13526 12355 13546 13548
subst 12358 13526 9 13543 13549
mp 13538 13540 13550
mp 36 1249 13551
intro 13552
intro 13553
gen 13554
mp 13530 13537 13555
gen 13556
gen 13557
mp 41 13525 13558
intro 13559
+ 112 18
= 13561 1
+ 13173 5
= 13563 1
+ 5336 1
+ 17 112
+ 13566 1
= 13567 6071
spec 5284 17 5285
spec 13568 1 13569
= 13563 13
spec 3782 5 3783
refl 19
law 13573
subst 13571 18 5336 13572 13574
subst 13564 13565 31 13570 13575
= 1 13563
+ 13173 1
= 13578 6070
spec 6095 5 6096
spec 13579 1 13580
subst 13577 19 20 13581 13574
subst 13562 19 31 13576 13582
gen 13583
gen 13584
gen 13585
mp 35 13560 13586
intro 13587
+ 17 13
+ 135 17
= 1 13590
spec 6095 1 6096
spec 5283 5 13592
refl 26
law 13594
subst 13591 26 13589 13593 13595
= 13561 113
refl 20
law 13598
subst 13597 8 13 5586 13599
subst 13562 13589 26 13596 13600
subst 13564 20 26 13601 13581
gen 13602
gen 13603
gen 13604
mp 30 13588 13605
intro 13606
+ 18 193
+ 17 12299
= 13608 13609
imp 21 13610
all 13611
+ 8 0
+ 5 7976
= 13613 13614
ind 21
+ 18 0
= 13617 1
= 18 25
= 1 7945
refl 7976
law 13621
subst 13620 7976 1 7980 13622
refl 8
law 13624
subst 13619 1 7976 13623 13625
add0 8
law 13627
subst 13618 8 13614 13626 13628
mp 13615 13616 13629
+ 13173 6
= 13631 1
s 19
s 13563
= 13634 1
s 20
s 13561
= 13637 1
+ 17 9
+ 112 13248
= 13640 113
= 1 12312
subst 13642 12299 9 13296 12328
refl 13639
law 13644
subst 13641 9 12299 13643 13645
= 1 13640
addS 17 8
law 13648
subst 13647 13639 13636 13649 13645
subst 13638 13639 13609 13646 13650
= 13634 193
refl 13633
law 13653
subst 13652 19 20 1249 13654
subst 13635 13636 13609 13651 13655
addS 18 1
law 13657
subst 13632 13633 13609 13656 13658
intro 13659
gen 13660
mp 13612 13630 13661
gen 13662
gen 13663
mp 24 13607 13664
intro 13665
= 12299 7915
imp 14 13667
all 13668
= 7976 2
ind 14
+ 0 5
= 1 13672
refl 2
law 13674
subst 13673 2 1 13078 13675
subst 13056 1 2 13676 7980
mp 13670 13671 13677
= 13248 1
s 13
= 1 7918
spec 11 1 1249
spec 10 5 13682
subst 13681 7915 13680 13683 7992
= 13248 193
refl 9
law 13686
subst 13685 8 13 1249 13687
subst 13679 13680 7915 13684 13688
subst 12313 9 7915 13689 13296
intro 13690
gen 13691
mp 13669 13678 13692
gen 13693
mp 16 13666 13694
intro 13695
+ 6 193
s 12299
= 13697 13698
imp 10 13699
all 13700
+ 193 0
= 13702 7977
ind 10
+ 6 0
= 13705 1
subst 12250 1 7976 13623 12275
add0 193
law 13708
subst 13706 193 7977 13707 13709
mp 13703 13704 13710
+ 168 6
= 13712 1
s 7
s 7921
= 13715 1
s 9
s 13248
= 13718 193
refl 13717
law 13720
subst 13719 9 12299 13643 13721
= 13715 193
refl 13714
law 13724
subst 13723 7 9 1249 13725
subst 13716 13717 13698 13722 13726
addS 6 1
law 13728
subst 13713 13714 13698 13727 13729
intro 13730
gen 13731
mp 13701 13711 13732
gen 13733
mp 12 13696 13734
intro 13735
+ 0 193
= 13737 193
imp 3 13738
all 13739
+ 0 0
= 13741 0
ind 3
add0 0
law 13744
mp 13742 13743 13745
+ 0 6
= 13747 1
s 2
s 13672
= 13750 193
refl 13749
law 13752
subst 13751 2 1 1249 13753
addS 0 1
law 13755
subst 13748 13749 193 13754 13756
intro 13757
gen 13758
mp 13740 13746 13759
mp 4 13736 13760"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((Nat.succ n2) = 0)) → ((((((n1 * n0) = 0) → ((Nat.succ n2) = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n1 * n0)) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = (n1 * n0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n1 * n0)) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((Nat.succ n2) = 0)) ∧ ((((n1 * n0) = 0) → ((Nat.succ n2) = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n1 * n0))) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = (n1 * n0))) ∧ (∃ n4 : Nat, (((Nat.succ (n1 * n0)) + n4) = (n3 * n0)))))))))))))))) :=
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
