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
+ 1 3
v n3
= 11 12
imp 13 7
all 14
imp 15 7
v n1
* 1 17
s 18
= 4 19
imp 20 7
all 21
imp 22 7
v n2
* 3 19
+ 25 1
= 24 26
imp 27 7
all 28
imp 29 7
imp 30 7
imp 23 31
imp 32 7
s 24
+ 34 3
v n6
= 35 36
imp 37 7
all 38
imp 39 7
s 17
+ 41 3
* 34 12
s 43
= 42 44
imp 45 7
all 46
imp 47 7
* 3 44
+ 49 17
= 5 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 48 55
imp 56 7
v n8
* 17 58
s 59
+ 60 3
s 34
* 62 12
s 63
= 61 64
imp 65 7
all 66
imp 67 7
* 3 64
+ 69 59
= 5 70
imp 71 7
all 72
imp 73 7
imp 74 7
imp 68 75
imp 76 7
imp 57 77
imp 40 78
all 79
all 80
s 12
+ 82 3
s 5
* 84 17
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 12
= 24 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 99 7
imp 81 100
imp 101 7
imp 102 7
imp 33 103
imp 104 7
imp 105 7
all 106
imp 107 7
imp 108 7
all 109
imp 110 7
+ 17 3
= 112 12
imp 113 7
all 114
imp 115 7
* 17 5
= 83 117
imp 118 7
all 119
imp 120 7
+ 5 3
= 122 1
imp 123 7
all 124
imp 125 7
= 17 0
imp 126 127
= 24 0
imp 129 127
v n7
= 35 131
imp 132 7
all 133
imp 134 7
v n9
* 17 136
s 137
+ 138 3
= 139 64
imp 140 7
all 141
imp 142 7
+ 69 137
= 5 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 150 7
imp 57 151
imp 135 152
all 153
all 154
v n5
s 156
* 157 17
s 158
= 83 159
imp 160 7
all 161
imp 162 7
* 3 159
+ 164 12
= 24 165
imp 166 7
all 167
imp 168 7
imp 169 7
imp 163 170
imp 171 7
imp 172 7
imp 155 173
imp 174 7
imp 175 7
imp 33 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 181 7
all 182
imp 183 7
= 112 5
imp 185 7
all 186
imp 187 7
+ 84 3
* 17 156
= 189 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 188 195
imp 196 7
imp 197 7
imp 184 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 16 203
imp 10 204
imp 205 7
imp 130 206
imp 207 7
imp 208 7
imp 128 209
imp 210 7
imp 121 211
imp 116 212
imp 111 213
imp 16 214
imp 10 215
all 216
all 217
all 218
all 219"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
= 17 0
= 5 0
imp 118 119
s 51
+ 121 1
v n4
= 122 123
imp 124 90
all 125
imp 126 90
+ 51 1
= 128 97
imp 129 90
all 130
imp 131 90
* 51 5
s 133
= 122 134
imp 135 90
all 136
imp 137 90
* 1 134
+ 139 51
= 17 140
imp 141 90
all 142
imp 143 90
imp 144 90
imp 138 145
imp 146 90
s 17
+ 148 1
v n7
= 149 150
imp 151 90
all 152
imp 153 90
* 148 97
s 155
= 7 156
imp 157 90
all 158
imp 159 90
* 1 156
+ 161 5
= 123 162
imp 163 90
all 164
imp 165 90
imp 166 90
imp 160 167
imp 168 90
v n9
* 5 170
s 171
+ 172 1
s 148
* 174 97
s 175
= 173 176
imp 177 90
all 178
imp 179 90
* 1 176
+ 181 171
= 123 182
imp 183 90
all 184
imp 185 90
imp 186 90
imp 180 187
imp 188 90
imp 169 189
imp 154 190
all 191
all 192
s 97
+ 194 1
v n5
s 196
* 197 5
s 198
= 195 199
imp 200 90
all 201
imp 202 90
* 1 199
+ 204 97
= 17 205
imp 206 90
all 207
imp 208 90
imp 209 90
imp 203 210
imp 211 90
imp 212 90
imp 193 213
imp 214 90
imp 215 90
imp 147 216
imp 217 90
imp 218 90
all 219
imp 220 90
imp 221 90
all 222
imp 223 90
= 8 123
imp 225 90
all 226
imp 227 90
s 123
+ 229 1
* 5 196
= 230 231
imp 232 90
all 233
imp 234 90
imp 235 90
imp 228 236
imp 237 90
imp 238 90
imp 224 239
imp 240 90
imp 241 90
all 242
imp 243 90
imp 132 244
imp 127 245
imp 246 90
imp 120 247
imp 248 90
+ 123 1
= 250 51
imp 251 90
all 252
imp 253 90
imp 254 119
hyp
= 122 51
imp 257 90
all 258
imp 259 90
spec 116 51 256
= 122 196
imp 262 90
all 263
imp 264 90
+ 196 1
= 266 5
imp 267 90
all 268
imp 269 90
= 122 5
imp 271 90
all 272
imp 273 90
imp 270 274
imp 265 275
= 122 17
imp 277 90
all 278
imp 279 90
imp 93 274
imp 280 281
all 282
spec 110 121 256
spec 283 97 284
spec 276 51 285
mp 127 286 256
mp 254 287 256
mp 260 261 288
intro 289
dne 290
intro 291
mp 255 256 292
= 128 0
imp 294 90
all 295
imp 296 90
spec 116 0 256
= 98 0
imp 299 90
all 300
imp 301 90
= 128 123
imp 303 90
all 304
imp 305 90
= 250 5
imp 307 90
all 308
imp 309 90
= 128 5
imp 311 90
all 312
imp 313 90
imp 310 314
imp 306 315
= 128 17
imp 317 90
all 318
imp 319 90
imp 93 314
imp 320 321
all 322
spec 110 51 256
spec 323 17 324
spec 316 0 325
mp 132 326 256
= 97 1
imp 328 310
spec 95 17 256
spec 329 0 330
mp 118 331 256
mp 302 327 332
mp 297 298 333
intro 334
dne 335
intro 336
mp 120 256 337
v n6
= 149 339
imp 340 90
all 341
imp 342 90
v n8
* 5 344
s 345
+ 346 1
= 347 176
imp 348 90
all 349
imp 350 90
+ 181 345
= 123 352
imp 353 90
all 354
imp 355 90
imp 356 90
imp 351 357
imp 358 90
imp 169 359
imp 343 360
all 361
all 362
* 229 5
s 364
= 195 365
imp 366 90
all 367
imp 368 90
* 1 365
+ 370 97
= 17 371
imp 372 90
all 373
imp 374 90
imp 375 90
imp 369 376
imp 377 90
imp 378 90
imp 363 379
imp 380 90
imp 381 90
imp 147 382
imp 383 90
imp 384 90
all 385
imp 386 90
imp 387 90
all 388
imp 389 90
= 8 97
imp 391 90
all 392
imp 393 90
* 5 123
= 195 395
imp 396 90
all 397
imp 398 90
imp 399 90
imp 394 400
imp 401 90
imp 402 90
imp 390 403
imp 404 90
spec 242 1 256
mp 390 256 256
mp 394 256 256
mp 399 408 256
intro 409
mp 402 407 410
intro 411
mp 405 406 412
intro 413
intro 414
intro 415
mp 246 338 416
intro 417
mp 249 293 418
intro 419
intro 420
intro 421
intro 422
intro 423
intro 424
gen 425
gen 426
gen 427
gen 428
intro 429
s 1
= 431 0
nz 1
law 433
+ 5 431
+ 5 0
= 435 436
+ 1 6
+ 1 0
= 438 439
= 6 0
imp 440 441
+ 1 148
= 443 13
= 148 5
imp 444 445
all 446
spec 46 431 256
spec 447 0 448
spec 442 5 449
+ 17 6
= 451 1
+ 148 5
= 453 1
+ 17 0
= 1 455
add0 5
law 457
refl 436
law 459
subst 456 436 5 458 460
subst 454 5 436 461 256
+ 51 13
= 1 453
+ 51 5
+ 465 1
+ 51 17
+ 467 5
= 468 1
+ 51 8
+ 51 18
= 471 128
= 25 42
spec 15 5 256
spec 473 1 474
refl 470
law 476
subst 472 8 13 475 477
+ 467 1
+ 51 25
= 479 480
= 466 470
all 482
spec 23 51 256
spec 483 5 484
spec 481 1 485
subst 469 470 463 478 486
= 453 13
= 148 1
+ 5 51
spec 473 51 474
+ 17 51
= 1 492
= 492 1
s 436
s 455
= 496 431
refl 495
law 498
subst 497 436 5 458 499
addS 5 0
law 501
subst 494 495 6 500 502
refl 490
law 504
subst 493 490 6 503 505
subst 489 490 465 491 506
refl 7
law 508
subst 488 6 465 507 509
subst 454 466 463 487 510
subst 464 7 463 511 509
+ 5 128
+ 17 465
= 514 1
+ 17 128
= 516 480
+ 97 8
+ 5 98
= 518 519
all 520
spec 34 5 256
spec 521 51 522
spec 517 1 523
subst 515 470 463 478 524
= 451 25
= 6 1
+ 1 51
spec 15 1 256
spec 14 51 529
= 1 490
= 490 1
s 439
= 495 431
add0 1
law 535
refl 533
law 537
subst 534 439 1 536 538
addS 1 0
law 540
subst 532 533 431 539 541
refl 528
law 543
subst 531 528 431 542 544
subst 527 528 128 530 545
refl 435
law 547
subst 526 431 128 546 548
subst 452 513 463 525 549
subst 452 463 7 512 550
subst 452 7 436 462 551
mp 437 450 552
mp 432 434 553
mp 90 256 554
intro 555
gen 556
mp 114 256 557
intro 558
dne 559
intro 560
gen 561
mp 117 430 562
intro 563
= 250 17
imp 565 90
all 566
imp 567 90
= 266 97
imp 569 90
all 570
imp 571 90
+ 123 8
= 573 17
spec 570 8 256
+ 196 18
= 576 1
= 1 97
+ 123 5
= 1 579
refl 98
law 581
subst 580 98 17 256 582
refl 17
law 584
subst 578 17 98 583 585
= 576 13
= 1 123
+ 196 17
= 1 589
refl 579
law 591
subst 590 579 97 256 592
refl 97
law 594
subst 588 97 579 593 595
+ 5 123
+ 1 597
+ 579 1
+ 589 5
= 1 600
= 600 1
+ 597 1
+ 17 196
+ 604 5
= 605 1
+ 1 123
+ 5 607
spec 521 1 522
spec 32 123 609
+ 5 250
+ 196 5
+ 17 612
= 613 25
+ 1 196
= 266 615
spec 15 123 256
spec 616 1 617
refl 611
law 619
subst 614 250 607 618 620
+ 604 1
+ 17 266
= 622 623
+ 97 5
+ 625 1
= 626 518
all 627
spec 23 5 256
spec 628 123 629
spec 624 1 630
subst 606 611 608 621 631
subst 606 608 598 610 632
= 600 13
spec 616 5 617
refl 599
law 636
subst 634 579 597 635 637
subst 602 603 598 633 638
subst 601 599 598 639 637
+ 123 13
+ 5 17
+ 196 642
= 643 1
+ 1 579
+ 5 589
= 646 8
refl 645
law 648
subst 647 579 597 635 649
+ 196 8
+ 5 266
= 651 652
+ 339 8
+ 339 1
+ 5 655
= 654 656
all 657
spec 34 123 256
spec 658 1 659
spec 653 5 660
subst 644 645 598 650 661
= 576 266
refl 573
law 664
subst 663 8 13 475 665
subst 577 641 598 662 666
subst 577 598 599 640 667
subst 587 579 97 596 668
subst 577 98 17 586 669
mp 574 575 670
intro 671
mp 572 256 672
intro 673
gen 674
mp 101 256 675
intro 676
dne 677
mp 568 256 678
intro 679
gen 680
mp 101 256 681
intro 682
dne 683
intro 684
intro 685
gen 686
gen 687
gen 688
mp 111 564 689
intro 690
= 436 1
spec 91 0 256
= 455 1
subst 694 5 1 256 458
mp 692 693 695
intro 696
intro 697
gen 698
gen 699
mp 96 691 700
intro 701
* 69 431
* 5 431
* 17 704
= 703 705
imp 84 706
all 707
* 59 0
* 1 0
* 5 710
= 709 711
ind 84
* 69 0
= 714 1
= 0 1
* 5 0
* 17 0
= 718 70
= 1 717
mul0 1
law 721
refl 710
law 723
subst 720 710 0 722 724
refl 717
law 726
subst 719 0 710 725 727
= 1 718
mul0 5
law 730
subst 729 717 0 731 727
subst 716 717 711 728 732
mul0 59
law 734
subst 715 0 711 733 735
mp 712 713 736
* 97 17
* 738 6
= 739 1
+ 82 69
* 738 5
+ 742 738
= 743 1
+ 83 69
* 97 69
+ 746 738
= 747 1
+ 59 5
* 17 749
+ 69 17
* 97 751
* 97 1
= 752 753
* 17 6
= 1 755
mulS 5 1
law 757
refl 704
law 759
subst 756 704 749 758 760
refl 750
law 762
subst 754 749 704 761 763
= 1 752
+ 69 1
* 97 766
+ 746 753
= 767 768
* 123 8
* 123 5
* 123 1
+ 771 772
= 770 773
all 774
spec 74 17 256
spec 775 59 776
spec 769 5 777
subst 765 750 745 778 763
subst 748 750 705 764 779
+ 1 738
= 743 781
refl 741
law 783
subst 782 82 83 256 784
subst 744 745 705 780 785
mulS 69 1
law 787
subst 740 741 705 786 788
intro 789
gen 790
mp 708 737 791
gen 792
gen 793
mp 87 702 794
intro 795
+ 97 17
* 797 5
= 798 1
* 1 18
* 5 797
= 801 1
* 1 17
+ 803 64
* 5 97
* 5 17
+ 805 806
= 807 1
+ 70 64
* 97 5
+ 810 806
+ 810 1
= 811 812
spec 66 1 256
spec 65 5 814
refl 809
law 816
subst 813 64 59 815 817
+ 1 806
= 807 819
spec 65 17 814
refl 804
law 822
subst 820 803 70 821 823
subst 808 809 77 818 824
* 5 98
+ 805 59
= 826 827
spec 74 1 256
spec 73 17 829
spec 828 5 830
subst 802 804 77 825 831
* 797 1
* 1 797
= 833 834
spec 66 18 256
spec 835 1 836
subst 799 800 77 832 837
gen 838
gen 839
gen 840
mp 81 796 841
intro 842
* 17 435
* 17 431
+ 69 845
= 844 846
imp 72 847
all 848
* 5 439
+ 59 717
= 850 851
ind 72
* 17 436
= 854 1
= 69 1
+ 59 0
+ 69 0
= 858 766
refl 857
law 860
subst 859 0 717 732 861
= 1 858
add0 59
law 864
subst 863 857 59 865 861
subst 856 857 851 862 866
= 854 70
refl 850
law 869
subst 868 439 1 536 870
subst 855 59 851 867 871
mp 852 853 872
* 97 451
= 874 1
* 17 9
s 18
* 97 877
= 878 1
+ 68 17
* 97 18
+ 881 97
= 882 1
+ 71 17
+ 738 810
+ 885 97
= 886 1
+ 70 17
+ 69 888
+ 810 97
+ 738 890
+ 738 1
= 891 892
* 97 6
= 1 894
mulS 17 1
law 896
refl 845
law 898
subst 895 845 888 897 899
refl 889
law 901
subst 893 888 845 900 902
+ 885 1
+ 738 812
= 904 905
* 123 97
+ 907 5
+ 908 1
+ 907 8
= 909 910
all 911
spec 23 69 256
spec 912 70 913
spec 906 17 914
subst 887 889 846 903 915
+ 1 97
= 882 917
refl 880
law 919
subst 918 68 71 256 920
subst 883 884 846 916 921
mulS 17 8
law 923
subst 879 880 846 922 924
= 874 753
addS 5 1
law 927
refl 844
law 929
subst 926 435 9 928 930
subst 875 876 846 925 931
intro 932
gen 933
mp 849 873 934
gen 935
gen 936
mp 75 843 937
intro 938
* 431 5
= 704 940
imp 65 941
all 942
= 710 48
ind 65
= 717 1
* 0 5
= 1 947
spec 49 1 256
refl 48
law 950
subst 948 48 0 949 951
subst 946 0 48 952 722
mp 944 945 953
= 755 1
= 751 1
+ 64 5
* 6 17
= 1 958
spec 62 1 256
spec 61 5 960
refl 940
law 962
subst 959 940 957 961 963
= 751 42
refl 749
law 966
subst 965 59 64 256 967
subst 956 957 940 964 968
subst 955 749 940 969 758
intro 970
gen 971
mp 943 954 972
gen 973
mp 67 939 974
intro 975
* 6 431
+ 704 431
= 977 978
imp 61 979
all 980
* 431 0
+ 710 0
= 982 983
ind 61
* 6 0
= 986 1
+ 717 0
= 1 988
add0 710
law 990
refl 983
law 992
subst 989 983 710 991 993
subst 716 710 983 994 725
mul0 431
law 996
subst 987 0 983 995 997
mp 984 985 998
* 148 6
= 1000 1
+ 58 6
* 148 5
+ 1003 148
= 1004 1
+ 60 6
+ 69 5
+ 1007 148
= 1008 1
+ 60 5
s 1010
+ 1007 17
s 1012
= 1013 1
+ 749 1
s 1015
+ 751 5
s 1017
= 1018 1
+ 749 431
+ 751 6
= 1021 438
refl 1020
law 1023
subst 1022 749 704 761 1024
= 1 1021
addS 749 1
law 1027
subst 1026 1020 1016 1028 1024
subst 1019 1020 978 1025 1029
= 1013 431
+ 1007 1
+ 766 5
= 1032 1033
+ 738 5
+ 1035 1
+ 892 5
= 1036 1037
all 1038
spec 29 59 256
spec 1039 1 1040
spec 1034 5 1041
refl 1011
law 1043
subst 1031 1010 1015 1042 1044
subst 1014 1016 978 1030 1045
addS 60 5
law 1047
subst 1009 1011 978 1046 1048
= 1004 443
refl 1002
law 1051
subst 1050 58 60 256 1052
subst 1005 1006 978 1049 1053
mulS 6 1
law 1055
subst 1001 1002 978 1054 1056
intro 1057
gen 1058
mp 981 999 1059
gen 1060
mp 63 976 1061
intro 1062
* 51 431
= 1064 431
imp 56 1065
all 1066
* 51 0
= 1068 0
ind 56
mul0 51
law 1071
mp 1069 1070 1072
* 51 6
= 1074 1
+ 55 51
+ 133 51
= 1077 1
+ 55 0
s 1079
+ 133 0
s 1081
= 1082 1
s 55
= 134 431
refl 1084
law 1086
subst 1085 55 1 256 1087
= 1082 431
add0 55
law 1090
refl 1080
law 1092
subst 1089 1079 55 1091 1093
subst 1083 1084 431 1088 1094
addS 55 0
law 1096
subst 1078 1080 431 1095 1097
mulS 51 1
law 1099
subst 1075 1076 431 1098 1100
intro 1101
gen 1102
mp 1067 1073 1103
mp 57 1063 1104
intro 1105
* 5 51
= 1107 1
+ 710 1
+ 717 5
= 1110 1
spec 3 1 256
= 1110 13
refl 1109
law 1114
subst 1113 710 0 722 1115
subst 1111 2 1 1112 1116
mulS 1 0
law 1118
subst 1108 1109 1 1117 1119
gen 1120
mp 54 1106 1121
intro 1122
* 0 431
= 1124 0
imp 49 1125
all 1126
* 0 0
= 1128 0
ind 49
mul0 0
law 1131
mp 1129 1130 1132
* 0 6
= 1134 1
+ 48 0
+ 947 0
= 1137 1
add0 48
law 1139
subst 1138 48 0 256 1140
mulS 0 1
law 1142
subst 1135 1136 0 1141 1143
intro 1144
gen 1145
mp 1127 1133 1146
mp 50 1123 1147
intro 1148
= 98 25
= 97 17
imp 1150 1151
= 250 8
= 123 5
imp 1153 1154
all 1155
spec 40 17 256
spec 1156 5 1157
spec 1152 1 1158
= 625 1
+ 5 97
= 1161 1
spec 14 5 529
subst 1162 13 8 1163 256
= 98 917
spec 15 17 256
spec 1165 1 1166
subst 1160 42 8 1164 1167
mp 36 1159 1168
intro 1169
gen 1170
gen 1171
gen 1172
mp 47 1149 1173
intro 1174
+ 17 431
= 1176 435
imp 1177 37
imp 38 1178
all 1179
= 436 439
imp 1181 88
ind 38
= 17 1
subst 694 439 1 536 256
subst 1184 436 1 1185 461
intro 1186
mp 1182 1183 1187
s 25
= 1189 9
inj 25 8
law 1191
s 625
= 1193 1
+ 97 6
= 1195 1
subst 1196 435 9 928 256
= 1 1195
addS 17 1
law 1199
refl 1176
law 1201
subst 1198 1176 1189 1200 1202
subst 1194 1176 9 1197 1203
mp 1190 1192 1204
mp 36 256 1205
intro 1206
intro 1207
gen 1208
mp 1180 1188 1209
gen 1210
gen 1211
mp 41 1175 1212
intro 1213
+ 97 18
= 1215 1
+ 797 5
= 1217 1
+ 642 1
+ 17 97
+ 1220 1
+ 17 98
= 1221 1222
spec 628 17 629
spec 1223 1 1224
= 1217 13
spec 1165 5 1166
refl 19
law 1228
subst 1226 18 642 1227 1229
subst 1218 1219 31 1225 1230
= 1 1217
+ 797 1
+ 97 25
= 1233 1234
= 599 573
all 1236
spec 23 17 256
spec 1237 5 1238
spec 1235 1 1239
subst 1232 19 20 1240 1229
subst 1216 19 31 1231 1241
gen 1242
gen 1243
gen 1244
mp 35 1214 1245
intro 1246
+ 17 13
+ 625 17
= 1 1249
spec 1237 1 1238
spec 627 5 1251
refl 26
law 1253
subst 1250 26 1248 1252 1254
= 1215 98
refl 20
law 1257
subst 1256 8 13 475 1258
subst 1216 1248 26 1255 1259
subst 1218 20 26 1260 1240
gen 1261
gen 1262
gen 1263
mp 30 1247 1264
intro 1265
+ 18 431
+ 17 435
= 1267 1268
imp 21 1269
all 1270
+ 8 0
+ 5 439
= 1272 1273
ind 21
+ 18 0
= 1276 1
= 18 25
= 1 436
refl 439
law 1280
subst 1279 439 1 536 1281
refl 8
law 1283
subst 1278 1 439 1282 1284
add0 8
law 1286
subst 1277 8 1273 1285 1287
mp 1274 1275 1288
+ 797 6
= 1290 1
s 19
s 1217
= 1293 1
s 20
s 1215
= 1296 1
+ 17 9
+ 97 877
= 1299 98
= 1 451
subst 1301 435 9 928 548
refl 1298
law 1303
subst 1300 9 435 1302 1304
= 1 1299
addS 17 8
law 1307
subst 1306 1298 1295 1308 1304
subst 1297 1298 1268 1305 1309
= 1293 431
refl 1292
law 1312
subst 1311 19 20 256 1313
subst 1294 1295 1268 1310 1314
addS 18 1
law 1316
subst 1291 1292 1268 1315 1317
intro 1318
gen 1319
mp 1271 1289 1320
gen 1321
gen 1322
mp 24 1266 1323
intro 1324
+ 431 5
= 435 1326
imp 14 1327
all 1328
= 439 2
ind 14
+ 0 5
= 1 1332
refl 2
law 1334
subst 1333 2 1 1112 1335
subst 692 1 2 1336 536
mp 1330 1331 1337
= 877 1
s 13
+ 6 17
= 1 1341
spec 11 1 256
spec 10 5 1343
refl 1326
law 1345
subst 1342 1326 1340 1344 1346
= 877 431
refl 9
law 1349
subst 1348 8 13 256 1350
subst 1339 1340 1326 1347 1351
subst 452 9 1326 1352 928
intro 1353
gen 1354
mp 1329 1338 1355
gen 1356
mp 16 1325 1357
intro 1358
+ 6 431
s 435
= 1360 1361
imp 10 1362
all 1363
+ 431 0
= 1365 533
ind 10
+ 6 0
= 1368 1
= 6 431
refl 431
law 1371
subst 1370 1 439 1282 1372
add0 431
law 1374
subst 1369 431 533 1373 1375
mp 1366 1367 1376
+ 148 6
= 1378 1
s 7
s 453
= 1381 1
s 9
s 877
= 1384 431
refl 1383
law 1386
subst 1385 9 435 1302 1387
= 1381 431
refl 1380
law 1390
subst 1389 7 9 256 1391
subst 1382 1383 1361 1388 1392
addS 6 1
law 1394
subst 1379 1380 1361 1393 1395
intro 1396
gen 1397
mp 1364 1377 1398
gen 1399
mp 12 1359 1400
intro 1401
+ 0 431
= 1403 431
imp 3 1404
all 1405
+ 0 0
= 1407 0
ind 3
add0 0
law 1410
mp 1408 1409 1411
+ 0 6
= 1413 1
s 2
s 1332
= 1416 431
refl 1415
law 1418
subst 1417 2 1 256 1419
addS 0 1
law 1421
subst 1414 1415 431 1420 1422
intro 1423
gen 1424
mp 1406 1412 1425
mp 4 1402 1426"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → (((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0))) → (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0))))))))))))))))))) :=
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
