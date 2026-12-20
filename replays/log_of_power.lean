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
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n6
= 29 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
* 28 5
s 37
= 36 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n7
* 11 53
s 54
+ 55 3
s 28
* 57 5
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 34 73
all 74
all 75
s 5
+ 77 3
s 43
* 79 11
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 5
= 18 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 76 95
imp 96 7
imp 97 7
imp 27 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
+ 5 3
= 107 1
imp 108 7
all 109
imp 110 7
= 11 0
imp 111 112
= 3 0
imp 114 112
+ 1 3
= 116 11
imp 117 7
all 118
imp 119 7
= 29 53
imp 121 7
all 122
imp 123 7
v n8
* 11 125
s 126
+ 127 3
= 128 59
imp 129 7
all 130
imp 131 7
+ 64 126
= 43 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 132 138
imp 139 7
imp 52 140
imp 124 141
all 142
all 143
v n5
s 145
* 146 11
s 147
= 78 148
imp 149 7
all 150
imp 151 7
* 3 148
+ 153 5
= 18 154
imp 155 7
all 156
imp 157 7
imp 158 7
imp 152 159
imp 160 7
imp 161 7
imp 144 162
imp 163 7
imp 164 7
imp 27 165
imp 166 7
imp 167 7
all 168
imp 169 7
imp 170 7
all 171
imp 172 7
+ 11 3
= 174 18
imp 175 7
all 176
imp 177 7
* 11 43
= 29 179
imp 180 7
all 181
imp 182 7
imp 183 7
imp 178 184
imp 185 7
imp 186 7
imp 173 187
imp 188 7
imp 189 7
all 190
imp 191 7
imp 120 192
imp 10 193
imp 194 7
imp 115 195
imp 196 7
imp 197 7
imp 113 198
imp 199 7
imp 106 200
imp 10 201
all 202
all 203
all 204"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
s 51
+ 195 1
= 196 118
imp 197 80
all 198
imp 199 80
+ 51 1
= 201 103
imp 202 80
all 203
imp 204 80
* 51 5
s 206
= 196 207
imp 208 80
all 209
imp 210 80
* 1 207
+ 212 51
= 17 213
imp 214 80
all 215
imp 216 80
imp 217 80
imp 211 218
imp 219 80
v n6
= 151 221
imp 222 80
all 223
imp 224 80
* 150 103
s 226
= 7 227
imp 228 80
all 229
imp 230 80
* 1 227
+ 232 5
= 118 233
imp 234 80
all 235
imp 236 80
imp 237 80
imp 231 238
imp 239 80
v n8
* 5 241
s 242
+ 243 1
s 150
* 245 103
s 246
= 244 247
imp 248 80
all 249
imp 250 80
* 1 247
+ 252 242
= 118 253
imp 254 80
all 255
imp 256 80
imp 257 80
imp 251 258
imp 259 80
imp 240 260
imp 225 261
all 262
all 263
s 103
+ 265 1
s 118
* 267 5
s 268
= 266 269
imp 270 80
all 271
imp 272 80
* 1 269
+ 274 103
= 17 275
imp 276 80
all 277
imp 278 80
imp 279 80
imp 273 280
imp 281 80
imp 282 80
imp 264 283
imp 284 80
imp 285 80
imp 220 286
imp 287 80
imp 288 80
all 289
imp 290 80
imp 291 80
all 292
imp 293 80
= 8 103
imp 295 80
all 296
imp 297 80
* 5 118
= 266 299
imp 300 80
all 301
imp 302 80
= 119 51
imp 304 80
all 305
imp 306 80
= 5 0
imp 307 308
= 17 0
imp 310 308
v n7
= 151 312
imp 313 80
all 314
imp 315 80
v n9
* 5 317
s 318
+ 319 1
= 320 247
imp 321 80
all 322
imp 323 80
+ 252 318
= 118 325
imp 326 80
all 327
imp 328 80
imp 329 80
imp 324 330
imp 331 80
imp 240 332
imp 316 333
all 334
all 335
v n5
s 337
* 338 5
s 339
= 266 340
imp 341 80
all 342
imp 343 80
* 1 340
+ 345 103
= 17 346
imp 347 80
all 348
imp 349 80
imp 350 80
imp 344 351
imp 352 80
imp 353 80
imp 336 354
imp 355 80
imp 356 80
imp 220 357
imp 358 80
imp 359 80
all 360
imp 361 80
imp 362 80
all 363
imp 364 80
= 8 118
imp 366 80
all 367
imp 368 80
+ 267 1
* 5 337
= 370 371
imp 372 80
all 373
imp 374 80
imp 375 80
imp 369 376
imp 377 80
imp 378 80
imp 365 379
imp 380 80
imp 381 80
all 382
imp 383 80
imp 205 384
imp 200 385
imp 386 80
imp 311 387
imp 388 80
imp 389 80
imp 309 390
imp 391 80
imp 303 392
imp 298 393
imp 294 394
imp 205 395
imp 200 396
all 397
all 398
all 399
all 400
= 7 17
imp 402 80
all 403
imp 404 80
imp 174 405
all 406
all 407
= 370 338
imp 409 80
all 410
imp 411 80
+ 268 103
= 413 337
* 267 1
+ 415 17
= 416 337
imp 417 178
imp 414 418
imp 412 419
all 420
all 421
all 422
all 423
all 424
all 425
= 151 265
imp 427 80
all 428
imp 429 80
* 265 1
+ 431 17
= 432 118
imp 433 80
all 434
imp 435 80
imp 436 80
imp 430 437
imp 438 80
= 7 265
imp 440 80
all 441
imp 442 80
+ 431 5
= 444 118
imp 445 80
all 446
imp 447 80
imp 448 80
imp 443 449
imp 450 80
imp 451 95
imp 439 452
all 453
all 454
all 455
all 456
* 227 1
+ 458 5
= 459 118
imp 460 80
all 461
imp 462 80
imp 463 80
imp 231 464
imp 465 80
imp 240 466
all 467
all 468
all 469
all 470
* 265 118
s 472
= 151 473
imp 474 80
all 475
imp 476 80
* 1 473
+ 478 17
= 337 479
imp 480 80
all 481
imp 482 80
imp 483 80
imp 477 484
imp 485 80
= 7 473
imp 487 80
all 488
imp 489 80
+ 478 5
= 337 491
imp 492 80
all 493
imp 494 80
imp 495 80
imp 490 496
imp 497 80
imp 498 95
imp 486 499
all 500
all 501
all 502
all 503
all 504
= 151 0
imp 506 80
all 507
imp 508 80
* 5 221
s 510
+ 511 1
= 512 247
imp 513 80
all 514
imp 515 80
+ 252 510
= 118 517
imp 518 80
all 519
imp 520 80
imp 521 80
imp 516 522
imp 523 80
imp 240 524
imp 509 525
all 526
all 527
= 266 207
imp 529 80
all 530
imp 531 80
+ 212 103
= 17 533
imp 534 80
all 535
imp 536 80
imp 537 80
imp 532 538
imp 539 80
imp 540 80
imp 528 541
imp 542 80
imp 543 80
imp 220 544
imp 545 80
imp 546 80
all 547
imp 548 80
imp 549 80
all 550
imp 551 80
= 1 51
imp 552 553
all 554
all 555
= 201 6
imp 557 80
all 558
imp 559 80
all 560
= 444 17
imp 562 80
all 563
imp 564 80
imp 565 80
imp 443 566
imp 567 80
imp 568 80
all 569
imp 570 80
all 571
all 572
imp 466 240
all 574
all 575
all 576
all 577
imp 240 80
all 579
imp 580 80
all 581
all 582
all 583
s 221
= 151 585
imp 586 80
all 587
imp 588 80
* 5 312
s 590
+ 591 1
= 592 247
imp 593 80
all 594
imp 595 80
+ 252 590
= 118 597
imp 598 80
all 599
imp 600 80
imp 601 80
imp 596 602
imp 603 80
imp 240 604
imp 589 605
all 606
all 607
s 267
* 609 5
s 610
= 266 611
imp 612 80
all 613
imp 614 80
* 1 611
+ 616 103
= 17 617
imp 618 80
all 619
imp 620 80
imp 621 80
imp 615 622
imp 623 80
imp 624 80
imp 608 625
imp 626 80
imp 627 80
imp 220 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 80
all 634
imp 635 80
imp 316 261
all 637
all 638
imp 639 354
imp 640 80
imp 641 80
imp 220 642
imp 643 80
imp 644 80
all 645
imp 646 80
imp 647 80
all 648
imp 649 80
* 1 103
= 5 651
imp 652 80
imp 650 653
imp 654 80
imp 655 80
all 656
imp 657 80
imp 636 658
all 659
all 660
all 661
= 201 17
imp 663 80
all 664
imp 665 80
= 201 5
imp 667 80
all 668
imp 669 80
= 201 66
imp 671 80
all 672
imp 673 80
imp 670 674
imp 666 675
all 676
all 677
imp 225 605
all 679
all 680
imp 681 283
imp 682 80
imp 683 80
imp 220 684
imp 685 80
imp 686 80
all 687
imp 688 80
imp 689 80
all 690
imp 691 80
imp 692 670
all 693
all 694
imp 670 695
all 696
= 370 103
imp 698 80
all 699
imp 700 80
s 137
+ 702 1
= 703 139
imp 704 80
all 705
imp 706 80
imp 99 707
imp 666 708
imp 701 709
all 710
all 711
all 712
all 713
* 5 103
= 7 715
imp 716 80
all 717
imp 718 80
= 196 103
imp 720 80
all 721
imp 722 80
= 151 299
imp 724 80
all 725
imp 726 80
imp 307 310
imp 308 310
= 151 241
imp 730 80
all 731
imp 732 80
imp 733 333
all 734
all 735
* 585 5
s 737
= 266 738
imp 739 80
all 740
imp 741 80
* 1 738
+ 743 103
= 17 744
imp 745 80
all 746
imp 747 80
imp 748 80
imp 742 749
imp 750 80
imp 751 80
imp 736 752
imp 753 80
imp 754 80
imp 220 755
imp 756 80
imp 757 80
all 758
imp 759 80
imp 760 80
all 761
imp 762 80
= 266 371
imp 764 80
all 765
imp 766 80
imp 767 80
imp 298 768
imp 769 80
imp 770 80
imp 763 771
imp 772 80
imp 773 80
all 774
imp 775 80
imp 666 776
imp 200 777
imp 778 80
imp 729 779
imp 780 80
imp 781 80
imp 728 782
imp 783 80
imp 727 784
imp 178 785
imp 650 786
imp 666 787
imp 200 788
= 196 337
imp 790 80
all 791
imp 792 80
imp 225 333
all 794
all 795
imp 796 283
imp 797 80
imp 798 80
imp 220 799
imp 800 80
imp 801 80
all 802
imp 803 80
imp 804 80
all 805
imp 806 80
+ 337 1
= 808 51
imp 809 80
all 810
imp 811 80
imp 812 308
v n10
* 5 814
s 815
+ 816 1
= 817 247
imp 818 80
all 819
imp 820 80
+ 252 815
= 118 822
imp 823 80
all 824
imp 825 80
imp 826 80
imp 821 827
imp 828 80
imp 240 829
imp 316 830
all 831
all 832
imp 833 354
imp 834 80
imp 835 80
imp 220 836
imp 837 80
imp 838 80
all 839
imp 840 80
imp 841 80
all 842
imp 843 80
= 370 510
imp 845 80
all 846
imp 847 80
imp 848 80
imp 369 849
imp 850 80
imp 851 80
imp 844 852
imp 853 80
imp 854 80
all 855
imp 856 80
imp 205 857
imp 793 858
imp 859 80
imp 311 860
imp 861 80
imp 862 80
imp 813 863
imp 864 80
imp 767 865
imp 298 866
imp 807 867
imp 205 868
imp 793 869
all 870
= 196 221
imp 872 80
all 873
imp 874 80
imp 225 830
all 876
all 877
imp 878 283
imp 879 80
imp 880 80
imp 220 881
imp 882 80
imp 883 80
all 884
imp 885 80
imp 886 80
all 887
imp 888 80
= 266 510
imp 890 80
all 891
imp 892 80
+ 221 1
= 894 51
imp 895 80
all 896
imp 897 80
imp 898 308
v n11
* 5 900
s 901
+ 902 1
= 903 247
imp 904 80
all 905
imp 906 80
+ 252 901
= 118 908
imp 909 80
all 910
imp 911 80
imp 912 80
imp 907 913
imp 914 80
imp 240 915
imp 316 916
all 917
all 918
imp 919 354
imp 920 80
imp 921 80
imp 220 922
imp 923 80
imp 924 80
all 925
imp 926 80
imp 927 80
all 928
imp 929 80
= 370 590
imp 931 80
all 932
imp 933 80
imp 934 80
imp 369 935
imp 936 80
imp 937 80
imp 930 938
imp 939 80
imp 940 80
all 941
imp 942 80
imp 205 943
imp 875 944
imp 945 80
imp 311 946
imp 947 80
imp 948 80
imp 899 949
imp 950 80
imp 893 951
imp 298 952
imp 889 953
imp 205 954
imp 875 955
all 956
all 957
hyp
spec 400 17 959
spec 958 1 960
spec 871 5 961
spec 789 1 962
mp 723 963 959
imp 650 670
imp 807 670
all 966
spec 696 17 959
= 201 195
imp 969 80
all 970
imp 971 80
= 196 5
imp 973 80
all 974
imp 975 80
imp 976 670
imp 972 977
imp 99 670
imp 666 979
all 980
spec 116 51 959
spec 981 195 982
spec 978 17 983
spec 93 51 959
mp 972 984 985
mp 723 986 959
mp 205 968 987
spec 967 5 988
spec 965 1 989
mp 692 990 959
mp 670 964 991
mp 692 992 959
spec 83 1 959
mp 83 993 994
+ 207 1
= 996 715
imp 997 80
all 998
imp 999 80
= 7 207
imp 1001 80
all 1002
imp 1003 80
* 51 17
s 1005
= 151 1006
imp 1007 80
all 1008
imp 1009 80
+ 1006 1
= 1011 5
imp 1012 80
all 1013
imp 1014 80
imp 1015 186
imp 1010 1016
* 1 17
= 266 17
imp 1019 80
all 1020
imp 1021 80
= 266 5
imp 1023 80
all 1024
imp 1025 80
imp 99 1026
imp 1022 1027
all 1028
s 52
spec 116 167 959
spec 1029 1030 1031
spec 1017 1018 1032
= 167 1030
= 6 1
imp 1035 186
spec 101 167 959
spec 1036 1030 1037
= 1 207
= 207 1
+ 1 51
spec 15 1 959
spec 14 51 1042
+ 5 51
= 1 1044
= 1044 1
+ 1 0
s 1047
+ 5 0
s 1049
= 1050 167
add0 1
law 1052
refl 1048
law 1054
subst 1051 1047 1 1053 1055
addS 1 0
law 1057
subst 1046 1048 167 1056 1058
refl 1041
law 1060
subst 1045 1041 167 1059 1061
= 207 167
spec 53 1 959
refl 1030
law 1065
subst 1063 52 1 1064 1066
subst 1040 167 1041 1062 1067
subst 1040 1041 201 1043 1068
subst 1039 1030 201 1069 1066
subst 1035 1041 201 1043 1062
subst 1035 201 1030 1070 1071
mp 1034 1038 1072
mp 1004 1033 1073
+ 139 1
= 1075 715
imp 1076 80
all 1077
imp 1078 80
= 996 139
imp 1080 80
all 1081
imp 1082 80
= 1011 137
imp 1084 80
all 1085
imp 1086 80
= 138 5
imp 1088 80
all 1089
imp 1090 80
imp 1091 1015
imp 1087 1092
* 51 103
s 1094
+ 1095 1
= 1096 17
imp 1097 80
all 1098
imp 1099 80
= 1096 5
imp 1101 80
all 1102
imp 1103 80
imp 99 1104
imp 1100 1105
all 1106
spec 116 1030 959
spec 1107 67 1108
spec 1093 1018 1109
* 118 5
= 1011 1111
imp 1112 80
all 1113
imp 1114 80
imp 99 1115
imp 666 1116
imp 200 1117
* 337 5
= 1011 1119
imp 1120 80
all 1121
imp 1122 80
imp 99 1123
imp 666 1124
imp 793 1125
all 1126
= 1011 139
imp 1128 80
all 1129
imp 1130 80
imp 99 1131
imp 666 1132
imp 723 1133
all 1134
all 1135
spec 713 51 959
spec 1136 17 1137
spec 1127 1 1138
spec 1118 1 1139
mp 723 1140 959
mp 670 1141 991
mp 83 1142 994
mp 1083 1110 1143
= 67 1018
= 139 1
imp 1146 1091
spec 101 67 959
spec 1147 1018 1148
* 103 1
= 1150 651
spec 63 17 959
spec 1151 1 1152
mp 1145 1149 1153
mp 1079 1144 1154
mp 1000 1074 1155
mp 719 995 1156
intro 1157
intro 1158
gen 1159
gen 1160
gen 1161
intro 1162
* 267 17
+ 1164 1
= 1165 139
imp 1166 80
all 1167
imp 1168 80
= 703 1164
imp 1170 80
all 1171
imp 1172 80
* 337 103
s 1174
+ 1175 1
* 338 103
= 1176 1177
imp 1178 80
all 1179
imp 1180 80
+ 1177 1
= 1182 5
imp 1183 80
all 1184
imp 1185 80
= 1176 5
imp 1187 80
all 1188
imp 1189 80
imp 1186 1190
imp 1181 1191
* 221 118
s 1193
+ 1194 1
= 1195 17
imp 1196 80
all 1197
imp 1198 80
= 1195 5
imp 1200 80
all 1201
imp 1202 80
imp 99 1203
imp 1199 1204
all 1205
* 265 5
s 139
spec 116 1208 959
spec 1206 1207 1209
spec 1192 67 1210
+ 137 51
+ 1212 1
= 1213 1164
imp 1214 80
all 1215
imp 1216 80
= 703 1212
imp 1218 80
all 1219
imp 1220 80
+ 1174 51
= 1176 1222
imp 1223 80
all 1224
imp 1225 80
+ 1222 1
= 1227 5
imp 1228 80
all 1229
imp 1230 80
imp 1231 1190
imp 1226 1232
+ 139 51
spec 1206 1234 1209
spec 1233 1207 1235
= 1208 1234
= 702 1
imp 1238 1190
spec 101 1208 959
spec 1239 1234 1240
+ 51 715
= 1 1212
= 1212 1
+ 715 51
* 17 118
+ 1246 1
+ 1 1246
= 1247 1248
spec 15 715 959
spec 1249 51 1250
= 1212 1041
* 118 1
* 1 118
= 1253 1254
spec 63 103 959
spec 1255 5 1256
refl 1234
law 1258
subst 1252 139 715 1257 1259
subst 1244 1245 1242 1251 1260
subst 1243 1234 1242 1261 1259
s 715
+ 1246 51
= 1 1264
= 1264 1
+ 715 0
s 1267
+ 1246 0
s 1269
= 1270 167
add0 715
law 1272
refl 1268
law 1274
subst 1271 1267 715 1273 1275
addS 715 0
law 1277
subst 1266 1268 1263 1276 1278
refl 1245
law 1280
subst 1265 1245 1263 1279 1281
= 702 167
refl 1208
law 1284
subst 1283 139 715 1257 1285
subst 1238 1263 1245 1282 1286
subst 1238 1245 1242 1251 1287
subst 1238 1242 1234 1262 1288
mp 1237 1241 1289
mp 1221 1236 1290
+ 137 17
+ 1292 1
= 1293 1164
imp 1294 80
all 1295
imp 1296 80
= 1213 1292
imp 1298 80
all 1299
imp 1300 80
+ 1174 103
= 1227 1302
imp 1303 80
all 1304
imp 1305 80
+ 1302 1
= 1307 5
imp 1308 80
all 1309
imp 1310 80
imp 1311 1231
imp 1306 1312
+ 1193 51
+ 1314 1
= 1315 17
imp 1316 80
all 1317
imp 1318 80
= 1315 5
imp 1320 80
all 1321
imp 1322 80
imp 99 1323
imp 1319 1324
all 1325
+ 139 5
spec 116 1234 959
spec 1326 1327 1328
spec 1313 1207 1329
= 138 137
imp 1331 80
all 1332
imp 1333 80
+ 1174 1
= 1335 1174
imp 1336 80
all 1337
imp 1338 80
+ 1174 5
= 1227 1340
imp 1341 80
all 1342
imp 1343 80
imp 670 1344
imp 1339 1345
+ 1193 1
= 1347 1193
imp 1348 80
all 1349
imp 1350 80
+ 1193 17
+ 1352 1
+ 1193 5
= 1353 1354
imp 1355 80
all 1356
imp 1357 80
imp 99 1358
imp 1351 1359
all 1360
* 312 337
+ 1362 1
= 1363 103
imp 1364 80
all 1365
imp 1366 80
+ 1362 17
+ 1368 1
= 1369 126
imp 1370 80
all 1371
imp 1372 80
imp 99 1373
imp 1367 1374
all 1375
all 1376
spec 135 139 959
spec 1377 139 1378
spec 1361 51 1379
spec 1346 5 1380
spec 83 139 959
mp 1334 1381 1382
mp 666 1383 959
mp 1301 1330 1384
= 1327 1207
= 1292 1
imp 1387 1311
spec 101 1327 959
spec 1388 1207 1389
+ 5 715
= 1 1164
= 1164 1
+ 51 103
* 1394 5
+ 51 118
* 1396 17
= 1397 1
+ 206 139
+ 1005 137
= 1400 1
+ 5 139
+ 17 137
= 1403 25
refl 1402
law 1405
subst 1404 139 715 1257 1406
+ 1 137
= 1400 1408
spec 53 5 959
refl 1399
law 1411
subst 1409 206 5 1410 1412
subst 1401 1402 1391 1407 1413
* 1396 1
+ 52 1253
= 1415 1416
+ 51 5
* 1418 1
+ 52 56
= 1419 1420
all 1421
spec 77 51 959
spec 1422 103 1423
spec 1417 5 1424
subst 1398 1399 1391 1414 1425
= 1164 1018
= 267 1
+ 103 51
+ 1 118
= 119 1430
spec 15 103 959
spec 1431 51 1432
+ 118 51
= 1 1434
= 1434 1
+ 103 0
s 1437
+ 118 0
s 1439
= 1440 167
add0 103
law 1442
refl 1438
law 1444
subst 1441 1437 103 1443 1445
addS 103 0
law 1447
subst 1436 1438 265 1446 1448
refl 1429
law 1450
subst 1435 1429 265 1449 1451
subst 1428 1429 1394 1433 1452
refl 1207
law 1454
subst 1427 265 1394 1453 1455
subst 1393 1395 1391 1426 1456
subst 1392 1207 1391 1457 1455
+ 715 5
spec 1249 5 1250
= 1292 42
refl 1327
law 1462
subst 1461 139 715 1257 1463
subst 1387 1459 1391 1460 1464
subst 1387 1391 1207 1458 1465
mp 1386 1390 1466
mp 1297 1385 1467
mp 1217 1291 1468
mp 1173 1211 1469
+ 338 1
= 1471 118
imp 1472 80
all 1473
imp 1474 80
= 1182 1111
imp 1476 80
all 1477
imp 1478 80
imp 112 1479
imp 1475 1480
+ 585 1
= 1482 337
imp 1483 80
all 1484
imp 1485 80
* 585 17
+ 1487 1
= 1488 1119
imp 1489 80
all 1490
imp 1491 80
imp 99 1492
imp 1486 1493
all 1494
s 312
+ 1496 1
= 1497 103
imp 1498 80
all 1499
imp 1500 80
* 1496 17
+ 1502 1
= 1503 139
imp 1504 80
all 1505
imp 1506 80
imp 99 1507
imp 1501 1508
all 1509
all 1510
spec 148 265 959
spec 1511 17 1512
spec 1495 5 1513
spec 1481 1 1514
mp 701 1515 959
mp 99 1516 959
mp 1169 1470 1517
intro 1518
intro 1519
intro 1520
gen 1521
gen 1522
gen 1523
gen 1524
mp 714 1163 1525
intro 1526
imp 636 670
all 1528
imp 694 1529
all 1530
imp 552 670
all 1532
ind 694
= 1 5
imp 509 605
all 1536
all 1537
imp 1538 541
imp 1539 80
imp 1540 80
imp 220 1541
imp 1542 80
imp 1543 80
all 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 553
spec 555 5 959
spec 1550 1 1551
mp 552 1552 959
refl 1
law 1554
subst 1535 1 51 1553 1555
spec 83 51 959
subst 670 51 1 1556 1557
intro 1558
gen 1559
mp 1533 1534 1560
= 151 1496
imp 1562 80
all 1563
imp 1564 80
imp 1565 261
all 1566
all 1567
s 338
* 1569 5
s 1570
= 266 1571
imp 1572 80
all 1573
imp 1574 80
* 1 1571
+ 1576 103
= 17 1577
imp 1578 80
all 1579
imp 1580 80
imp 1581 80
imp 1575 1582
imp 1583 80
imp 1584 80
imp 1568 1585
imp 1586 80
imp 1587 80
imp 220 1588
imp 1589 80
imp 1590 80
all 1591
imp 1592 80
imp 1593 80
all 1594
imp 1595 80
= 5 1254
imp 1597 80
imp 763 1598
imp 1599 80
imp 1600 80
all 1601
imp 1602 80
imp 1596 1603
imp 589 333
all 1605
all 1606
imp 1607 625
imp 1608 80
imp 1609 80
imp 220 1610
imp 1611 80
imp 1612 80
all 1613
imp 1614 80
imp 1615 80
all 1616
imp 1617 80
* 1 337
= 5 1619
imp 1620 80
imp 844 1621
imp 1622 80
imp 1623 80
all 1624
imp 1625 80
imp 1618 1626
all 1627
spec 661 17 959
spec 1628 5 1629
spec 1604 1 1630
mp 636 1631 959
= 1 17
mp 652 959 959
intro 1634
intro 1635
mp 654 959 1636
intro 1637
dne 1638
refl 5
law 1640
subst 1633 5 651 1639 1641
= 201 118
imp 1643 80
all 1644
imp 1645 80
spec 677 1 959
spec 676 103 1647
imp 763 670
spec 1649 1 959
mp 650 959 959
intro 1651
intro 1652
mp 654 959 1653
intro 1654
dne 1655
mp 650 1650 1656
mp 670 1648 1657
mp 1646 1658 959
subst 670 651 5 1642 1659
mp 666 959 1660
intro 1661
gen 1662
mp 657 1632 1663
intro 1664
dne 1665
intro 1666
gen 1667
intro 1668
gen 1669
mp 1531 1561 1670
intro 1671
gen 1672
mp 697 1527 1673
intro 1674
* 51 51
+ 1676 1
= 1677 66
imp 1678 80
all 1679
imp 1680 80
= 201 1676
imp 1682 80
all 1683
imp 1684 80
= 1677 5
imp 1686 80
all 1687
imp 1688 80
imp 1689 670
imp 1685 1690
spec 981 1676 982
spec 1691 56 1692
= 51 1676
= 51 1
imp 1695 670
spec 101 51 959
spec 1696 1676 1697
= 1 1676
spec 53 51 959
refl 1676
law 1701
subst 1699 1676 51 1700 1702
mp 1694 1698 1703
mp 1685 1693 1704
= 1677 139
imp 1706 80
all 1707
imp 1708 80
imp 670 1709
imp 205 1710
+ 1005 1
= 1712 1111
imp 1713 80
all 1714
imp 1715 80
imp 99 1716
imp 1646 1717
all 1718
= 1712 139
imp 1720 80
all 1721
imp 1722 80
imp 99 1723
imp 205 1724
all 1725
all 1726
spec 148 51 959
spec 1727 5 1728
spec 1719 51 1729
spec 1711 1 1730
mp 666 1731 959
mp 670 1732 959
mp 1681 1705 1733
intro 1734
intro 1735
gen 1736
gen 1737
mp 678 1675 1738
intro 1739
= 17 1254
imp 1741 80
imp 763 1742
imp 1743 80
imp 1744 80
all 1745
imp 1746 80
= 151 317
imp 1748 80
all 1749
imp 1750 80
imp 1751 830
all 1752
all 1753
* 1496 5
s 1755
= 266 1756
imp 1757 80
all 1758
imp 1759 80
* 1 1756
+ 1761 103
= 17 1762
imp 1763 80
all 1764
imp 1765 80
imp 1766 80
imp 1760 1767
imp 1768 80
imp 1769 80
imp 1754 1770
imp 1771 80
imp 1772 80
imp 220 1773
imp 1774 80
imp 1775 80
all 1776
imp 1777 80
imp 1778 80
all 1779
imp 1780 80
= 103 1619
imp 1782 80
imp 1781 1783
imp 1784 80
imp 1785 80
all 1786
imp 1787 80
* 338 17
s 1789
= 7 1790
imp 1791 80
all 1792
imp 1793 80
* 1 1790
+ 1795 5
= 103 1796
imp 1797 80
all 1798
imp 1799 80
imp 1800 80
imp 1794 1801
imp 1802 80
imp 1803 80
all 1804
= 337 233
imp 1806 80
all 1807
imp 1808 80
imp 1809 80
imp 231 1810
imp 1811 80
imp 1812 80
all 1813
imp 1814 80
all 1815
spec 583 5 959
spec 1816 1 1817
spec 581 103 1818
= 151 814
imp 1820 80
all 1821
imp 1822 80
imp 1823 916
all 1824
all 1825
s 241
* 1827 5
s 1828
= 266 1829
imp 1830 80
all 1831
imp 1832 80
* 1 1829
+ 1834 103
= 17 1835
imp 1836 80
all 1837
imp 1838 80
imp 1839 80
imp 1833 1840
imp 1841 80
imp 1842 80
imp 1826 1843
imp 1844 80
imp 1845 80
imp 220 1846
imp 1847 80
imp 1848 80
all 1849
imp 1850 80
imp 1851 80
all 1852
imp 1853 80
* 1 221
= 118 1855
imp 1856 80
imp 1854 1857
imp 1858 80
imp 1859 80
all 1860
imp 1861 80
spec 1860 1 959
= 118 213
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
imp 211 1868
imp 1869 80
= 221 233
imp 1871 80
all 1872
imp 1873 80
imp 1874 80
imp 231 1875
imp 1876 80
= 221 325
imp 1878 80
all 1879
imp 1880 80
imp 1881 80
imp 324 1882
imp 1883 80
imp 1877 1884
imp 733 1885
all 1886
all 1887
= 151 738
imp 1889 80
all 1890
imp 1891 80
+ 743 17
= 118 1893
imp 1894 80
all 1895
imp 1896 80
imp 1897 80
imp 1892 1898
imp 1899 80
imp 1900 80
imp 1888 1901
imp 1902 80
imp 1903 80
imp 1870 1904
imp 1905 80
imp 1906 80
all 1907
imp 1908 80
spec 1779 17 959
= 196 1006
imp 1911 80
all 1912
imp 1913 80
* 1 1006
+ 1915 51
= 103 1916
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
imp 1914 1921
imp 1922 80
* 150 118
s 1924
= 7 1925
imp 1926 80
all 1927
imp 1928 80
* 1 1925
+ 1930 5
= 337 1931
imp 1932 80
all 1933
imp 1934 80
imp 1935 80
imp 1929 1936
imp 1937 80
* 245 118
s 1939
= 244 1940
imp 1941 80
all 1942
imp 1943 80
* 1 1940
+ 1945 242
= 337 1946
imp 1947 80
all 1948
imp 1949 80
imp 1950 80
imp 1944 1951
imp 1952 80
imp 1938 1953
imp 316 1954
all 1955
all 1956
imp 1957 1804
imp 1958 80
imp 1959 80
imp 1923 1960
imp 1961 80
spec 1907 5 959
mp 1923 959 959
= 266 1827
imp 1965 80
all 1966
imp 1967 80
* 265 337
s 1969
= 7 1970
imp 1971 80
all 1972
imp 1973 80
* 1 1970
+ 1975 5
= 221 1976
imp 1977 80
all 1978
imp 1979 80
imp 1980 80
imp 1974 1981
imp 1982 80
s 265
* 1984 337
s 1985
= 320 1986
imp 1987 80
all 1988
imp 1989 80
* 1 1986
+ 1991 318
= 221 1992
imp 1993 80
all 1994
imp 1995 80
imp 1996 80
imp 1990 1997
imp 1998 80
imp 1983 1999
imp 1968 2000
s 317
= 151 2002
imp 2003 80
all 2004
imp 2005 80
* 150 221
s 2007
= 7 2008
imp 2009 80
all 2010
imp 2011 80
* 1 2008
+ 2013 5
= 312 2014
imp 2015 80
all 2016
imp 2017 80
imp 2018 80
imp 2012 2019
imp 2020 80
* 245 221
s 2022
= 817 2023
imp 2024 80
all 2025
imp 2026 80
* 1 2023
+ 2028 815
= 312 2029
imp 2030 80
all 2031
imp 2032 80
imp 2033 80
imp 2027 2034
imp 2035 80
imp 2021 2036
imp 2006 2037
all 2038
spec 2039 5 959
spec 2001 1 2040
+ 312 1
= 2042 1496
imp 2043 80
all 2044
imp 2045 80
= 266 241
imp 2047 80
all 2048
imp 2049 80
+ 241 1
= 2051 5
imp 2052 80
all 2053
imp 2054 80
imp 2055 1026
imp 2050 2056
= 370 17
imp 2058 80
all 2059
imp 2060 80
= 370 5
imp 2062 80
all 2063
imp 2064 80
imp 99 2065
imp 2061 2066
all 2067
spec 116 6 959
spec 2068 221 2069
spec 2057 585 2070
mp 316 2071 959
spec 93 221 959
mp 2046 2072 2073
mp 1565 2041 2074
mp 1938 2075 959
intro 2076
intro 2077
gen 2078
gen 2079
mp 1957 959 2080
mp 1803 2081 959
intro 2082
mp 1959 1964 2083
intro 2084
mp 1962 1963 2085
intro 2086
mp 1909 1910 2087
intro 2088
mp 1781 959 2089
* 1569 17
s 2091
= 512 2092
imp 2093 80
all 2094
imp 2095 80
* 1 2092
+ 2097 510
= 103 2098
imp 2099 80
all 2100
imp 2101 80
imp 2102 80
imp 2096 2103
imp 2104 80
= 370 2092
imp 2106 80
all 2107
imp 2108 80
+ 2097 118
= 103 2110
imp 2111 80
all 2112
imp 2113 80
imp 2114 80
imp 2109 2115
imp 2116 80
s 585
* 2118 103
s 2119
= 1471 2120
imp 2121 80
all 2122
imp 2123 80
* 1 2120
+ 2125 337
= 118 2126
imp 2127 80
all 2128
imp 2129 80
imp 2130 80
imp 2124 2131
imp 2132 80
= 7 2120
imp 2134 80
all 2135
imp 2136 80
+ 2125 5
= 118 2138
imp 2139 80
all 2140
imp 2141 80
imp 2142 80
imp 2137 2143
imp 2144 80
= 118 1
imp 2145 2146
imp 2133 2147
s 1496
* 2149 118
s 2150
= 151 2151
imp 2152 80
all 2153
imp 2154 80
* 1 2151
+ 2156 17
= 337 2157
imp 2158 80
all 2159
imp 2160 80
imp 2161 80
imp 2155 2162
imp 2163 80
= 7 2151
imp 2165 80
all 2166
imp 2167 80
+ 2156 5
= 337 2169
imp 2170 80
all 2171
imp 2172 80
imp 2173 80
imp 2168 2174
imp 2175 80
imp 2176 95
imp 2164 2177
all 2178
= 151 1970
imp 2180 80
all 2181
imp 2182 80
+ 1975 17
= 221 2184
imp 2185 80
all 2186
imp 2187 80
imp 2188 80
imp 2183 2189
imp 2190 80
imp 1983 95
imp 2191 2192
all 2193
all 2194
= 312 479
imp 2196 80
all 2197
imp 2198 80
imp 2199 80
imp 477 2200
imp 2201 80
= 312 491
imp 2203 80
all 2204
imp 2205 80
imp 2206 80
imp 490 2207
imp 2208 80
imp 2209 95
imp 2202 2210
all 2211
all 2212
all 2213
spec 504 17 959
spec 2214 5 2215
spec 2195 267 2216
spec 2179 103 2217
spec 2148 1619 2218
mp 2117 2219 959
= 1471 338
imp 2221 80
all 2222
imp 2223 80
= 1482 585
imp 2225 80
all 2226
imp 2227 80
* 585 103
s 2229
= 7 2230
imp 2231 80
all 2232
imp 2233 80
* 1 2230
+ 2235 5
= 118 2236
imp 2237 80
all 2238
imp 2239 80
imp 2240 80
imp 2234 2241
imp 2242 80
= 592 2120
imp 2244 80
all 2245
imp 2246 80
+ 2125 590
= 118 2248
imp 2249 80
all 2250
imp 2251 80
imp 2252 80
imp 2247 2253
imp 2254 80
imp 2243 2255
imp 2228 2256
imp 1565 1954
all 2258
spec 2259 118 959
spec 2257 1 2260
spec 83 267 959
mp 2224 2261 2262
mp 1803 2263 959
mp 2105 2220 2264
mp 1782 2090 2265
intro 2266
mp 1785 1863 2267
intro 2268
mp 1862 959 2269
intro 2270
gen 2271
mp 1805 1819 2272
intro 2273
dne 2274
intro 2275
mp 624 959 959
intro 2277
intro 2278
mp 626 959 2279
intro 2280
dne 2281
mp 624 2276 2282
intro 2283
mp 608 959 959
intro 2285
intro 2286
mp 626 959 2287
intro 2288
dne 2289
mp 608 2284 2290
intro 2291
mp 627 959 959
intro 2293
intro 2294
mp 629 959 2295
intro 2296
dne 2297
mp 627 2292 2298
intro 2299
mp 220 959 959
intro 2301
intro 2302
mp 629 959 2303
intro 2304
dne 2305
mp 220 2300 2306
intro 2307
mp 630 2308 959
mp 1788 959 2309
intro 2310
gen 2311
mp 632 959 2312
intro 2313
dne 2314
mp 1747 959 2315
intro 2316
gen 2317
mp 635 959 2318
intro 2319
dne 2320
intro 2321
gen 2322
gen 2323
gen 2324
mp 662 1740 2325
intro 2326
imp 466 80
all 2328
* 473 1
+ 2330 5
= 2331 17
imp 2332 80
all 2333
imp 2334 80
imp 2335 80
imp 490 2336
imp 2337 80
imp 2338 80
all 2339
imp 2340 80
* 167 5
spec 572 2342 959
spec 2341 17 2343
imp 498 80
all 2345
imp 2346 80
spec 2345 1 959
= 2331 337
imp 2349 80
all 2350
imp 2351 80
imp 2352 80
imp 490 2353
imp 2354 80
imp 2355 498
* 150 337
s 2357
= 7 2358
imp 2359 80
all 2360
imp 2361 80
* 2358 1
+ 2363 5
= 2364 221
imp 2365 80
all 2366
imp 2367 80
imp 2368 80
imp 2362 2369
imp 2370 80
* 1 2358
+ 2372 5
= 221 2373
imp 2374 80
all 2375
imp 2376 80
imp 2377 80
imp 2362 2378
imp 2379 80
imp 2371 2380
all 2381
= 459 312
imp 2383 80
all 2384
imp 2385 80
imp 2386 80
imp 231 2387
imp 2388 80
= 312 233
imp 2390 80
all 2391
imp 2392 80
imp 2393 80
imp 231 2394
imp 2395 80
imp 2389 2396
all 2397
all 2398
spec 577 103 959
spec 2399 17 2400
spec 2382 5 2401
spec 2356 1 2402
mp 466 2403 959
mp 240 2348 2404
intro 2405
mp 2347 959 2406
intro 2407
gen 2408
mp 2329 2344 2409
intro 2410
dne 2411
gen 2412
gen 2413
gen 2414
mp 584 2327 2415
intro 2416
mp 231 959 959
intro 2418
intro 2419
mp 465 959 2420
intro 2421
dne 2422
mp 231 959 2423
mp 463 959 959
intro 2425
intro 2426
mp 465 959 2427
intro 2428
dne 2429
spec 481 1 959
= 337 1
* 473 5
+ 2433 17
= 2434 42
= 2330 478
spec 63 227 959
spec 2436 1 2437
refl 459
law 2439
subst 2435 458 232 2438 2440
= 1 2434
subst 2442 459 118 959 2440
subst 2432 459 233 2441 2443
mp 234 2431 2444
intro 2445
mp 483 959 2446
intro 2447
gen 2448
mp 462 2430 2449
intro 2450
dne 2451
mp 237 2424 2452
intro 2453
intro 2454
gen 2455
gen 2456
gen 2457
gen 2458
mp 578 2417 2459
intro 2460
= 444 150
imp 2462 80
all 2463
imp 2464 80
imp 2465 80
imp 443 2466
imp 2467 80
imp 2468 80
all 2469
imp 2470 80
imp 571 2471
all 2472
= 7 150
imp 2474 80
all 2475
imp 2476 80
* 150 1
+ 2478 5
= 2479 0
imp 2480 80
all 2481
imp 2482 80
imp 2483 80
imp 2477 2484
imp 2485 80
imp 2486 80
all 2487
imp 2488 80
ind 571
+ 55 0
= 2491 0
imp 2492 80
all 2493
imp 2494 80
imp 2495 80
imp 560 2496
imp 2497 80
spec 2487 0 959
spec 560 1 959
mp 560 959 2500
* 167 0
+ 2502 0
= 2503 0
spec 2493 0 959
* 6 0
+ 2506 0
= 2507 1
mul0 167
law 2509
add0 2502
law 2511
subst 2508 2502 0 2510 2512
mp 2504 2505 2513
intro 2514
mp 2495 2501 2515
intro 2516
mp 2498 2499 2517
intro 2518
mp 2489 2490 2519
= 7 267
imp 2521 80
all 2522
imp 2523 80
+ 415 5
= 2525 265
imp 2526 80
all 2527
imp 2528 80
imp 2529 80
imp 2524 2530
imp 2531 80
imp 2532 80
all 2533
imp 2534 80
mp 565 959 959
intro 2536
intro 2537
mp 567 959 2538
intro 2539
dne 2540
= 7 338
imp 2542 80
all 2543
imp 2544 80
* 338 1
+ 2546 5
= 2547 267
imp 2548 80
all 2549
imp 2550 80
imp 2551 80
imp 2545 2552
imp 2553 80
imp 2554 80
all 2555
imp 2556 80
= 6 265
imp 2558 80
+ 245 1
= 2560 267
imp 2561 80
all 2562
imp 2563 80
+ 415 150
= 2565 265
imp 2566 80
all 2567
imp 2568 80
imp 2569 80
imp 2564 2570
imp 2571 80
spec 2555 6 959
= 151 267
imp 2574 80
all 2575
imp 2576 80
= 150 1
imp 2578 80
+ 1984 1
= 2580 5
imp 2581 80
all 2582
imp 2583 80
imp 2579 2584
imp 1026 2585
spec 189 6 959
spec 2586 265 2587
mp 2577 2588 959
mp 2559 2589 959
mp 2564 959 2590
+ 431 6
= 2592 150
spec 2567 1 959
+ 268 150
= 2595 1
s 444
+ 268 17
s 2598
= 2599 167
refl 2597
law 2601
subst 2600 444 17 959 2602
addS 431 5
law 2604
subst 2596 2597 150 2603 2605
mp 2593 2594 2606
intro 2607
mp 2569 2591 2608
intro 2609
mp 2572 2573 2610
intro 2611
mp 2557 959 2612
intro 2613
= 201 267
imp 2615 80
all 2616
imp 2617 80
+ 415 0
= 2619 265
imp 2620 80
all 2621
imp 2622 80
imp 2623 80
imp 2618 2624
imp 2625 80
spec 2555 0 959
spec 560 103 959
mp 2618 959 2628
* 265 167
+ 2630 0
= 2631 150
spec 2621 167 959
* 267 6
+ 2634 0
= 2635 1
+ 431 265
+ 268 267
= 2638 1
+ 61 1
+ 61 150
= 2640 2641
= 1 267
= 1 150
refl 6
law 2645
subst 2644 6 265 959 2646
refl 265
law 2648
subst 2643 265 6 2647 2649
+ 55 6
refl 2651
law 2652
subst 2642 6 265 2650 2653
subst 2639 2592 150 2606 2654
mulS 265 1
law 2656
add0 2630
law 2658
subst 2636 2630 2637 2657 2659
subst 2636 2637 150 2655 2660
mp 2632 2633 2661
intro 2662
mp 2623 2629 2663
intro 2664
mp 2626 2627 2665
intro 2666
mp 2557 959 2667
intro 2668
mp 2559 2614 2669
intro 2670
dne 2671
mp 2557 959 2672
intro 2673
gen 2674
mp 564 2541 2675
intro 2676
dne 2677
intro 2678
mp 443 959 959
intro 2680
intro 2681
mp 567 959 2682
intro 2683
dne 2684
mp 443 2679 2685
mp 2535 959 2686
intro 2687
gen 2688
mp 570 959 2689
intro 2690
dne 2691
intro 2692
gen 2693
mp 2473 2520 2694
gen 2695
mp 573 2461 2696
intro 2697
imp 88 560
spec 157 0 959
spec 2699 1 2700
spec 88 1 959
mp 88 2701 2702
gen 2703
mp 561 2698 2704
intro 2705
= 5 51
= 17 51
= 370 1006
imp 2709 80
all 2710
imp 2711 80
+ 1915 118
= 103 2713
imp 2714 80
all 2715
imp 2716 80
imp 2717 80
imp 2712 2718
imp 2719 80
= 7 1006
imp 2721 80
all 2722
imp 2723 80
+ 1915 5
= 103 2725
imp 2726 80
all 2727
imp 2728 80
imp 2729 80
imp 2724 2730
imp 2731 80
= 103 1
imp 2732 2733
imp 2720 2734
= 151 1095
imp 2736 80
all 2737
imp 2738 80
* 1 1095
+ 2740 17
= 118 2741
imp 2742 80
all 2743
imp 2744 80
imp 2745 80
imp 2739 2746
imp 2747 80
= 7 1095
imp 2749 80
all 2750
imp 2751 80
+ 2740 5
= 118 2753
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
imp 2752 2758
imp 2759 80
imp 2760 95
imp 2748 2761
all 2762
= 221 479
imp 2764 80
all 2765
imp 2766 80
imp 2767 80
imp 477 2768
imp 2769 80
= 221 491
imp 2771 80
all 2772
imp 2773 80
imp 2774 80
imp 490 2775
imp 2776 80
imp 2777 95
imp 2770 2778
all 2779
all 2780
all 2781
spec 504 5 959
spec 2782 1 2783
spec 502 0 2784
spec 2763 17 2785
spec 2735 51 2786
mp 540 2787 959
mp 220 2788 959
intro 2789
mp 540 959 959
intro 2791
intro 2792
mp 542 959 2793
intro 2794
dne 2795
mp 540 2790 2796
intro 2797
mp 528 959 959
intro 2799
intro 2800
mp 542 959 2801
intro 2802
dne 2803
mp 528 2798 2804
intro 2805
mp 543 959 959
intro 2807
intro 2808
mp 545 959 2809
intro 2810
dne 2811
mp 543 2806 2812
intro 2813
mp 545 959 2303
intro 2815
dne 2816
mp 220 2814 2817
intro 2818
mp 546 2819 959
mp 2708 959 2820
intro 2821
gen 2822
mp 548 959 2823
intro 2824
dne 2825
mp 2707 959 2826
intro 2827
gen 2828
mp 551 959 2829
intro 2830
dne 2831
intro 2832
gen 2833
gen 2834
mp 556 2706 2835
intro 2836
+ 2330 17
= 2838 337
imp 2839 80
all 2840
imp 2841 80
imp 2842 80
imp 477 2843
imp 2844 80
* 267 337
s 2846
= 266 2847
imp 2848 80
all 2849
imp 2850 80
* 2847 1
+ 2852 103
= 2853 221
imp 2854 80
all 2855
imp 2856 80
imp 2857 80
imp 2851 2858
imp 2859 80
= 7 2847
imp 2861 80
all 2862
imp 2863 80
+ 2852 5
= 2865 221
imp 2866 80
all 2867
imp 2868 80
imp 2869 80
imp 2864 2870
imp 2871 80
= 17 1
imp 2872 2873
imp 2860 2874
* 338 221
s 2876
= 151 2877
imp 2878 80
all 2879
imp 2880 80
* 2877 1
+ 2882 17
= 2883 312
imp 2884 80
all 2885
imp 2886 80
imp 2887 80
imp 2881 2888
imp 2889 80
= 7 2877
imp 2891 80
all 2892
imp 2893 80
+ 2882 5
= 2895 312
imp 2896 80
all 2897
imp 2898 80
imp 2899 80
imp 2894 2900
imp 2901 80
imp 2902 95
imp 2890 2903
all 2904
= 432 241
imp 2906 80
all 2907
imp 2908 80
imp 2909 80
imp 430 2910
imp 2911 80
= 444 241
imp 2913 80
all 2914
imp 2915 80
imp 2916 80
imp 443 2917
imp 2918 80
imp 2919 95
imp 2912 2920
all 2921
all 2922
spec 456 118 959
spec 2923 226 2924
spec 2905 5 2925
spec 2875 1 2926
* 1 2847
+ 2928 5
= 221 2929
imp 2930 80
all 2931
imp 2932 80
imp 2933 80
imp 2864 2934
imp 2935 80
imp 2936 2872
* 2008 1
+ 2938 5
= 2939 312
imp 2940 80
all 2941
imp 2942 80
imp 2943 80
imp 2012 2944
imp 2945 80
imp 2021 2946
all 2947
= 241 233
imp 2949 80
all 2950
imp 2951 80
imp 2952 80
imp 231 2953
imp 2954 80
= 459 241
imp 2956 80
all 2957
imp 2958 80
imp 2959 80
imp 231 2960
imp 2961 80
imp 2955 2962
all 2963
all 2964
spec 470 118 959
spec 2965 103 2966
spec 2948 17 2967
spec 2937 5 2968
mp 486 2969 959
mp 2845 2927 2970
spec 2937 1 2968
mp 498 2972 959
mp 2355 2971 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
gen 2979
gen 2980
mp 505 2837 2981
intro 2982
mp 239 959 2420
intro 2984
dne 2985
mp 231 959 2986
mp 237 959 959
intro 2988
intro 2989
mp 239 959 2990
intro 2991
dne 2992
spec 2840 1 959
= 2434 1
= 1 337
refl 118
law 2997
subst 2996 118 233 959 2998
subst 2995 233 118 2999 2441
mp 460 2994 3000
intro 3001
mp 2842 959 3002
intro 3003
gen 3004
mp 236 2993 3005
intro 3006
dne 3007
mp 463 2987 3008
intro 3009
intro 3010
gen 3011
gen 3012
gen 3013
gen 3014
mp 471 2983 3015
intro 3016
imp 417 80
all 3018
= 103 17
= 413 2598
+ 1 103
= 1430 3022
= 118 103
imp 3023 3024
+ 1 337
= 3026 13
= 337 5
imp 3027 3028
all 3029
spec 46 103 959
spec 3030 17 3031
spec 3025 268 3032
+ 1789 118
= 3034 1
= 221 1
+ 2546 103
+ 1789 103
= 3037 3038
imp 298 2873
imp 112 3040
spec 193 5 959
spec 3041 1 3042
= 266 338
imp 3044 80
all 3045
imp 3046 80
= 370 585
imp 3048 80
all 3049
imp 3050 80
+ 339 103
= 3052 221
+ 2546 118
= 3054 221
imp 3055 178
imp 3053 3056
imp 3051 3057
= 1471 1496
imp 3059 80
all 3060
imp 3061 80
+ 737 118
= 3063 312
* 585 1
+ 3065 337
= 3066 312
imp 3067 178
imp 3064 3068
imp 3062 3069
all 3070
= 1482 1827
imp 3072 80
all 3073
imp 3074 80
+ 1755 337
= 3076 241
* 1496 1
+ 3078 17
= 3079 241
imp 3080 178
imp 3077 3081
imp 3075 3082
all 3083
all 3084
= 370 2002
imp 3086 80
all 3087
imp 3088 80
+ 1828 103
= 3090 317
* 1827 1
+ 3092 17
= 3093 317
imp 3094 178
imp 3091 3095
imp 3089 3096
all 3097
all 3098
all 3099
= 413 814
= 416 814
imp 3102 178
imp 3101 3103
imp 412 3104
all 3105
all 3106
all 3107
all 3108
spec 425 337 959
spec 3109 118 3110
spec 3100 17 3111
spec 3085 103 3112
spec 3071 1 3113
spec 3058 5 3114
mp 3047 3115 959
mp 417 3116 959
mp 414 3117 959
mp 99 3043 3118
= 1471 585
imp 3120 80
all 3121
imp 3122 80
= 3034 221
= 3037 221
imp 3125 298
imp 3124 3126
imp 3123 3127
= 1482 1496
imp 3129 80
all 3130
imp 3131 80
+ 737 337
= 3133 312
+ 3065 118
= 3135 312
imp 3136 178
imp 3134 3137
imp 3132 3138
all 3139
= 1497 1827
imp 3141 80
all 3142
imp 3143 80
+ 1755 221
= 3145 241
imp 3146 3081
imp 3144 3147
all 3148
all 3149
spec 3100 103 3111
spec 3150 17 3151
spec 3140 5 3152
spec 3128 1 3153
mp 412 3154 959
mp 414 3155 959
mp 417 3156 959
mp 178 3119 3157
subst 1633 5 1 3158 1641
subst 1535 1 5 3159 1555
refl 2598
law 3161
subst 3039 5 1 3160 3162
= 1 3052
refl 416
law 3165
subst 3164 416 337 959 3166
subst 3036 416 2598 3163 3167
subst 3035 337 2598 3168 959
mp 3021 3033 3169
mp 3020 959 3170
intro 3171
gen 3172
mp 3019 959 3173
intro 3174
dne 3175
mp 37 959 3176
intro 3177
gen 3178
mp 435 959 3179
intro 3180
dne 3181
intro 3182
mp 448 959 959
intro 3184
intro 3185
mp 450 959 3186
intro 3187
dne 3188
mp 448 3183 3189
intro 3190
mp 450 959 2682
intro 3192
dne 3193
mp 443 3191 3194
intro 3195
mp 451 3196 959
intro 3197
mp 436 959 959
intro 3199
intro 3200
mp 438 959 3201
intro 3202
dne 3203
mp 436 3198 3204
intro 3205
mp 430 959 959
intro 3207
intro 3208
mp 438 959 3209
intro 3210
dne 3211
mp 430 3206 3212
intro 3213
mp 439 3214 959
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
gen 3220
mp 457 3017 3221
intro 3222
s 3034
+ 3224 1
= 3225 3034
imp 3226 80
all 3227
imp 3228 80
spec 163 413 959
+ 3052 1
= 3231 3034
imp 3232 80
all 3233
imp 3234 80
= 3225 3052
imp 3236 80
all 3237
imp 3238 80
+ 2229 337
s 3240
+ 3241 1
+ 1487 118
= 3242 3243
imp 3244 80
all 3245
imp 3246 80
+ 3243 1
= 3248 5
imp 3249 80
all 3250
imp 3251 80
= 3242 5
imp 3253 80
all 3254
imp 3255 80
imp 3252 3256
imp 3247 3257
* 1496 118
+ 3259 221
s 3260
+ 3261 1
= 3262 17
imp 3263 80
all 3264
imp 3265 80
= 3262 5
imp 3267 80
all 3268
imp 3269 80
imp 99 3270
imp 3266 3271
all 3272
s 413
spec 116 3274 959
spec 3273 416 3275
spec 3258 413 3276
+ 1789 338
+ 3278 1
= 3279 3052
imp 3280 80
all 3281
imp 3282 80
= 3225 3278
imp 3284 80
all 3285
imp 3286 80
+ 2229 585
= 3242 3288
imp 3289 80
all 3290
imp 3291 80
+ 3288 1
= 3293 5
imp 3294 80
all 3295
imp 3296 80
imp 3297 3256
imp 3292 3298
spec 3273 2638 3275
spec 3299 416 3300
+ 1789 267
+ 3302 1
= 3303 3278
imp 3304 80
all 3305
imp 3306 80
= 3225 3302
imp 3308 80
all 3309
imp 3310 80
+ 2229 338
= 3242 3312
imp 3313 80
all 3314
imp 3315 80
+ 3312 1
= 3317 5
imp 3318 80
all 3319
imp 3320 80
imp 3321 3256
imp 3316 3322
+ 268 265
spec 3273 3324 3275
spec 3323 2638 3325
= 3274 3324
= 3224 1
imp 3328 3256
spec 101 3274 959
spec 3329 3324 3330
= 1 3302
addS 268 103
law 3333
refl 3324
law 3335
subst 3332 3324 3274 3334 3336
mp 3327 3331 3337
mp 3311 3326 3338
+ 1789 1
= 3340 1789
imp 3341 80
all 3342
imp 3343 80
+ 2229 1
= 3345 2229
imp 3346 80
all 3347
imp 3348 80
= 1471 5
imp 3350 80
all 3351
imp 3352 80
+ 2229 5
= 3317 3354
imp 3355 80
all 3356
imp 3357 80
imp 3353 3358
imp 3349 3359
+ 3259 1
= 3361 3259
imp 3362 80
all 3363
imp 3364 80
+ 3259 17
+ 3366 1
+ 3259 5
= 3367 3368
imp 3369 80
all 3370
imp 3371 80
imp 99 3372
imp 3365 3373
all 3374
* 1827 337
+ 3376 1
= 3377 103
imp 3378 80
all 3379
imp 3380 80
+ 3376 17
+ 3382 1
= 3383 126
imp 3384 80
all 3385
imp 3386 80
imp 99 3387
imp 3381 3388
all 3389
all 3390
spec 135 268 959
spec 3391 268 3392
spec 3375 265 3393
spec 3360 267 3394
spec 83 268 959
mp 3344 3395 3396
mp 412 3397 959
mp 3307 3339 3398
mp 3287 3301 3399
+ 339 1
= 3401 3052
imp 3402 80
all 3403
imp 3404 80
= 3279 339
imp 3406 80
all 3407
imp 3408 80
= 3293 1487
imp 3410 80
all 3411
imp 3412 80
= 1488 5
imp 3414 80
all 3415
imp 3416 80
imp 3417 3297
imp 3413 3418
+ 3259 1496
+ 3420 1
= 3421 17
imp 3422 80
all 3423
imp 3424 80
= 3421 5
imp 3426 80
all 3427
imp 3428 80
imp 99 3429
imp 3425 3430
all 3431
spec 116 2638 959
spec 3432 415 3433
spec 3419 416 3434
* 338 150
+ 3436 1
= 3437 339
imp 3438 80
all 3439
imp 3440 80
= 3279 3436
imp 3442 80
all 3443
imp 3444 80
* 585 265
= 3293 3446
imp 3447 80
all 3448
imp 3449 80
+ 3446 1
= 3451 5
imp 3452 80
all 3453
imp 3454 80
imp 3455 3297
imp 3450 3456
spec 3432 2634 3433
spec 3457 415 3458
= 2638 2634
= 3278 1
imp 3461 3297
spec 101 2638 959
spec 3462 2634 3463
= 1 3436
mulS 267 5
law 3466
refl 2634
law 3468
subst 3465 2634 2638 3467 3469
mp 3460 3464 3470
mp 3445 3459 3471
= 3451 737
imp 3473 80
all 3474
imp 3475 80
imp 1026 3476
imp 2228 3477
= 1497 1496
imp 3479 80
all 3480
imp 3481 80
= 1503 1755
imp 3483 80
all 3484
imp 3485 80
imp 99 3486
imp 3482 3487
all 3488
+ 1827 1
= 3490 103
imp 3491 80
all 3492
imp 3493 80
* 1827 17
+ 3495 1
= 3496 139
imp 3497 80
all 3498
imp 3499 80
imp 99 3500
imp 3494 3501
all 3502
all 3503
spec 148 267 959
spec 3504 267 3505
spec 3489 6 3506
spec 3478 1 3507
mp 2224 3508 2262
mp 186 3509 959
mp 3441 3472 3510
mp 3409 3435 3511
= 416 416
spec 3403 17 959
mp 3513 3514 3166
intro 3515
mp 3405 3512 3516
mp 3283 3400 3517
mp 3239 3277 3518
= 416 413
= 3052 1
imp 3521 3252
spec 101 416 959
spec 3522 413 3523
= 1 3034
refl 413
law 3526
subst 3525 413 337 959 3527
subst 3521 337 413 3528 959
mp 3520 3524 3529
mp 3235 3519 3530
mp 3229 3230 3531
intro 3532
imp 178 80
spec 407 1 959
spec 406 5 3535
mp 3534 3536 959
mp 186 3533 3537
intro 3538
dne 3539
intro 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
gen 3546
gen 3547
gen 3548
mp 426 3223 3549
intro 3550
imp 1535 80
spec 189 1 959
spec 188 5 3553
imp 112 80
imp 3555 298
spec 180 5 959
spec 3556 1 3557
mp 174 3558 959
mp 178 3554 3559
imp 2873 112
spec 101 5 959
spec 3561 1 3562
subst 1535 1 5 959 1555
mp 95 3563 3564
mp 99 959 3565
intro 3566
mp 3552 3560 3567
intro 3568
gen 3569
gen 3570
mp 408 3551 3571
intro 3572
= 196 51
imp 3574 80
all 3575
imp 3576 80
spec 163 51 959
= 808 5
imp 3579 80
all 3580
imp 3581 80
imp 3582 976
imp 793 3583
= 196 17
imp 3585 80
all 3586
imp 3587 80
imp 99 976
imp 3588 3589
all 3590
spec 116 195 959
spec 3591 103 3592
spec 3584 51 3593
mp 200 3594 959
mp 307 3595 959
mp 3577 3578 3596
intro 3597
dne 3598
intro 3599
mp 309 959 3600
= 201 0
imp 3602 80
all 3603
imp 3604 80
spec 163 0 959
= 104 0
imp 3607 80
all 3608
imp 3609 80
= 119 5
imp 3611 80
all 3612
imp 3613 80
imp 3614 670
imp 1646 3615
spec 981 17 982
spec 3616 0 3617
mp 205 3618 959
imp 2733 3614
spec 101 17 959
spec 3620 0 3621
mp 310 3622 959
mp 3610 3619 3623
mp 3605 3606 3624
intro 3625
dne 3626
intro 3627
mp 311 959 3628
imp 303 80
imp 298 3630
imp 3631 80
imp 3632 80
imp 294 3633
imp 3634 80
spec 382 1 959
mp 294 959 959
mp 298 959 959
mp 303 3638 959
intro 3639
mp 3632 3637 3640
intro 3641
mp 3635 3636 3642
intro 3643
intro 3644
intro 3645
mp 386 3629 3646
intro 3647
mp 389 3601 3648
intro 3649
intro 3650
intro 3651
intro 3652
intro 3653
intro 3654
gen 3655
gen 3656
gen 3657
gen 3658
mp 401 3573 3659
intro 3660
= 151 17
imp 3662 80
all 3663
imp 3664 80
spec 163 5 959
spec 2068 1 2069
spec 1028 5 3667
imp 2873 80
imp 3669 1026
imp 112 3670
spec 189 5 959
spec 3671 1 3672
mp 99 3673 959
mp 182 3674 959
mp 186 3668 3675
mp 178 3676 959
mp 3665 3666 3677
intro 3678
dne 3679
intro 3680
intro 3681
gen 3682
gen 3683
mp 194 3661 3684
intro 3685
spec 172 1 959
mp 166 3687 959
spec 699 1 959
+ 267 5
= 3690 1
= 1 103
= 1 124
refl 126
law 3694
subst 3693 126 17 959 3695
refl 17
law 3697
subst 3692 17 126 3696 3698
= 3690 119
subst 1633 5 167 959 1641
+ 51 3022
+ 103 167
+ 118 6
= 1 3704
= 3704 1
+ 103 201
+ 118 1418
= 3708 1
+ 51 104
+ 118 5
+ 51 3711
= 3712 201
spec 1431 1 1432
refl 3710
law 3715
subst 3713 104 3022 3714 3716
+ 118 201
+ 51 119
= 3718 3719
+ 337 8
+ 5 808
= 3721 3722
all 3723
spec 34 103 959
spec 3724 51 3725
spec 3720 1 3726
subst 3709 3710 3702 3717 3727
= 3704 119
refl 3703
law 3730
subst 3729 167 201 1071 3731
subst 3706 3707 3702 3728 3732
subst 3705 3703 3702 3733 3731
+ 1394 1
+ 1396 5
= 3736 1
+ 1396 1
= 3738 3719
+ 1418 1
+ 51 8
= 3740 3741
all 3742
spec 23 51 959
spec 3743 103 3744
spec 3739 1 3745
subst 3737 3710 3702 3717 3746
= 3690 13
refl 266
law 3749
subst 3748 265 1394 1453 3750
subst 3691 3735 3702 3747 3751
subst 3691 3702 3703 3734 3752
subst 3700 167 5 3701 3753
subst 3691 126 17 3699 3754
mp 1019 3689 3755
intro 3756
mp 701 959 3757
intro 3758
gen 3759
mp 170 3688 3760
intro 3761
dne 3762
mp 1022 959 3763
intro 3764
= 103 104
subst 1535 1 0 959 1555
= 1 1437
+ 17 0
add0 17
law 3770
refl 3769
law 3772
subst 3768 3769 17 3771 3773
subst 3766 0 1 3767 3774
subst 2733 25 5 959 3775
mp 37 959 3776
intro 3777
dne 3778
mp 1022 959 3779
intro 3780
mp 166 3765 3781
intro 3782
dne 3783
mp 1022 959 3784
intro 3785
gen 3786
mp 98 959 3787
intro 3788
dne 3789
intro 3790
intro 3791
gen 3792
gen 3793
mp 190 3686 3794
intro 3795
imp 186 80
= 8 150
imp 3798 80
all 3799
imp 3800 80
imp 3797 3801
all 3802
imp 180 3803
all 3804
imp 88 80
= 8 0
imp 3807 80
all 3808
imp 3809 80
imp 3806 3810
all 3811
ind 180
mp 88 959 2702
intro 3814
dne 3815
intro 3816
gen 3817
mp 3812 3813 3818
= 25 265
imp 3820 80
all 3821
imp 3822 80
= 8 267
imp 3824 80
all 3825
imp 3826 80
spec 157 1 959
spec 156 17 3828
imp 3614 80
imp 3830 369
spec 3831 1 959
= 370 6
imp 3833 80
all 3834
imp 3835 80
imp 3614 3836
spec 157 17 959
spec 3837 1 3838
mp 112 3839 959
subst 2065 167 5 3701 3840
mp 1022 959 3841
intro 3842
mp 3555 3832 3843
mp 298 3829 3844
subst 3827 167 5 3701 3845
mp 3823 959 3846
intro 3847
gen 3848
mp 170 3688 3849
intro 3850
dne 3851
mp 3801 959 3852
intro 3853
= 8 265
imp 3855 80
all 3856
imp 3857 80
spec 88 6 959
subst 3858 0 1 3767 3859
mp 3801 959 3860
intro 3861
mp 166 3854 3862
intro 3863
dne 3864
intro 3865
gen 3866
intro 3867
gen 3868
mp 3805 3819 3869
mp 181 3796 3870
intro 3871
= 167 0
imp 3873 80
= 6 167
imp 3875 80
all 3876
imp 3877 80
imp 3874 3878
imp 172 3879
all 3880
= 0 0
imp 3882 80
= 0 167
imp 3884 80
all 3885
imp 3886 80
imp 3883 3887
ind 172
refl 0
law 3890
mp 3882 959 3891
intro 3892
dne 3893
intro 3894
mp 3888 3889 3895
= 167 167
spec 3876 1 959
refl 167
law 3899
mp 3897 3898 3900
intro 3901
intro 3902
intro 3903
gen 3904
mp 3881 3896 3905
mp 173 3872 3906
intro 3907
nz 1
law 3909
+ 5 167
= 3911 1049
+ 1 6
= 3913 1047
= 6 0
imp 3914 3915
+ 1 150
= 3917 13
= 150 5
imp 3918 3919
all 3920
spec 46 167 959
spec 3921 0 3922
spec 3916 5 3923
+ 17 6
= 3925 1
+ 150 5
= 3927 1
= 1 3769
add0 5
law 3930
refl 1049
law 3932
subst 3929 1049 5 3931 3933
subst 3928 5 1049 3934 959
+ 51 13
= 1 3927
+ 51 17
+ 3938 5
= 3939 1
+ 51 18
= 3941 201
= 25 42
spec 15 5 959
spec 3943 1 3944
refl 3741
law 3946
subst 3942 8 13 3945 3947
+ 3938 1
+ 51 25
= 3949 3950
spec 3743 5 3744
spec 3951 1 3952
subst 3940 3741 3936 3948 3953
= 3927 13
spec 3943 51 3944
+ 17 51
= 1 3957
= 3957 1
s 3769
= 3960 167
refl 1050
law 3962
subst 3961 1049 5 3931 3963
addS 5 0
law 3965
subst 3959 1050 6 3964 3966
refl 1044
law 3968
subst 3958 1044 6 3967 3969
subst 2578 1044 1418 3956 3970
refl 7
law 3972
subst 3955 6 1418 3971 3973
subst 3928 3740 3936 3954 3974
subst 3937 7 3936 3975 3973
+ 5 201
+ 17 1418
= 3978 1
+ 17 201
= 3980 3950
+ 103 8
+ 5 104
= 3982 3983
all 3984
spec 34 5 959
spec 3985 51 3986
spec 3981 1 3987
subst 3979 3741 3936 3948 3988
= 3925 25
refl 3911
law 3991
subst 3990 167 201 1071 3992
subst 3926 3977 3936 3989 3993
subst 3926 3936 7 3976 3994
subst 3926 7 1049 3935 3995
mp 3912 3924 3996
mp 3873 3910 3997
mp 80 959 3998
intro 3999
gen 4000
mp 161 959 4001
intro 4002
dne 4003
intro 4004
gen 4005
mp 164 3908 4006
intro 4007
= 266 150
imp 4009 80
all 4010
imp 4011 80
spec 4010 1 959
+ 265 5
= 4014 167
= 1 126
refl 25
law 4017
subst 4016 25 5 959 4018
subst 1633 5 25 4019 1641
= 4014 1
+ 51 42
s 25
s 126
= 1 4024
= 4024 1
+ 42 51
+ 5 103
+ 4028 51
= 4029 1
+ 1 3938
= 3977 3741
spec 34 1 959
spec 33 51 4033
spec 4032 17 4034
+ 1 3957
+ 5 1429
= 4037 8
= 104 3022
spec 15 17 959
spec 4039 51 4040
refl 4036
law 4042
subst 4038 3957 3938 4041 4043
+ 4028 1
= 4045 3983
spec 23 1 959
spec 22 17 4047
spec 4046 51 4048
subst 4030 4036 4031 4044 4049
subst 4030 4031 4022 4035 4050
s 42
= 1 4029
+ 42 0
s 4054
+ 4028 0
s 4056
= 4057 167
add0 42
law 4059
refl 4055
law 4061
subst 4058 4054 42 4060 4062
addS 42 0
law 4064
subst 4030 4055 4052 4063 4065
refl 4027
law 4067
subst 4053 4027 4052 4066 4068
= 4024 167
spec 4039 1 4040
refl 4023
law 4072
subst 4070 25 42 4071 4073
subst 4026 4052 4027 4069 4074
subst 4026 4027 4022 4051 4075
subst 4025 4023 4022 4076 4073
+ 1394 5
= 4078 1
+ 51 126
= 4080 201
refl 3950
law 4082
subst 4081 25 42 4071 4083
= 3735 3710
spec 3743 17 3744
spec 4085 1 4086
subst 4079 3950 4022 4084 4087
= 4014 13
= 265 1
= 1 1429
= 1429 1
= 1438 167
refl 3960
law 4094
subst 4093 3769 17 3771 4095
addS 17 0
law 4097
subst 4092 3960 150 4096 4098
refl 3957
law 4100
subst 4091 3957 150 4099 4101
subst 4090 3957 3938 4041 4102
refl 151
law 4104
subst 4089 150 3938 4103 4105
subst 4021 3949 4022 4088 4106
subst 4021 4022 4023 4077 4107
subst 4015 25 5 4020 4108
mp 152 4013 4109
intro 4110
mp 4012 959 4111
intro 4112
gen 4113
mp 98 959 4114
intro 4115
dne 4116
intro 4117
gen 4118
gen 4119
mp 158 4008 4120
intro 4121
= 1335 137
imp 4123 80
all 4124
imp 4125 80
= 1347 1174
imp 4127 80
all 4128
imp 4129 80
+ 715 1253
+ 1174 4131
= 4132 137
spec 4128 4131 959
+ 1246 61
+ 1193 4135
= 4136 651
+ 337 5
+ 221 17
= 1 4139
refl 4138
law 4141
subst 4140 4138 118 959 4142
subst 2996 118 4138 4143 2998
* 4139 5
+ 1246 4145
+ 1193 4146
* 4139 1
= 4147 4148
= 1 3711
refl 104
law 4151
subst 4150 104 17 959 4152
subst 3692 17 104 4153 3698
= 4147 1
* 103 337
+ 715 4156
+ 1619 4157
+ 61 4158
* 4138 104
* 4139 3711
= 1 4161
= 4161 1
+ 5 337
* 4164 3022
+ 17 221
+ 5 118
* 4166 4167
= 4168 1
+ 61 715
+ 1619 4156
+ 4170 4171
* 5 17
+ 4173 1246
* 118 221
+ 510 4175
+ 4174 4176
= 4177 1
+ 715 4171
+ 61 4179
+ 1246 4176
+ 4173 4181
+ 4173 1
= 4182 4183
+ 510 1
+ 1246 4185
+ 510 1247
= 4186 4187
+ 4156 8
+ 4156 1
+ 5 4190
= 4189 4191
all 4192
spec 34 715 959
spec 4193 1619 4194
spec 4188 4156 4195
refl 4180
law 4197
subst 4184 4179 4158 4196 4198
+ 4174 1
+ 4173 1247
= 4200 4201
* 17 103
+ 4203 5
+ 4204 1
+ 4203 8
= 4205 4206
all 4207
spec 23 61 959
spec 4208 715 4209
spec 4202 4171 4210
subst 4178 4180 4159 4199 4211
* 5 3022
* 337 3022
+ 4213 4214
* 17 4167
* 221 4167
+ 4216 4217
= 4218 1
+ 4170 4214
+ 4174 4217
= 4221 4200
= 4217 1
* 337 1
+ 4224 1174
* 221 5
+ 4226 1193
= 4227 1
+ 1619 1174
+ 510 1193
= 4230 4185
* 221 1
= 4232 1855
spec 63 337 959
spec 4233 103 4234
refl 4229
law 4236
subst 4231 1174 4156 4235 4237
+ 1 1193
= 4227 4239
spec 4233 1 4234
refl 4225
law 4242
subst 4240 4224 1619 4241 4243
subst 4228 4229 4171 4238 4244
* 221 8
+ 4226 4232
= 4246 4247
* 312 8
* 312 5
* 312 1
+ 4250 4251
= 4249 4252
all 4253
spec 71 337 959
spec 4254 1 4255
spec 4248 103 4256
subst 4223 4225 4171 4245 4257
refl 4220
law 4259
subst 4222 4214 4171 4258 4260
+ 1 4217
= 4218 4262
= 4216 1
+ 56 715
+ 66 1246
= 4266 1248
spec 63 5 959
spec 1145 1 4268
refl 4265
law 4270
subst 4267 56 61 4269 4271
* 103 8
+ 139 1150
= 4273 4274
all 4275
spec 71 5 959
spec 4276 1 4277
spec 69 103 4278
subst 4264 4265 4170 4272 4279
refl 4215
law 4281
subst 4263 4213 4170 4280 4282
subst 4219 4220 4172 4261 4283
* 4166 1
+ 67 4232
= 4285 4286
* 126 1
+ 1150 56
= 4288 4289
all 4290
spec 77 5 959
spec 4291 337 4292
spec 4287 3022 4293
subst 4169 4215 4172 4284 4294
subst 4169 4172 4159 4212 4295
* 4164 104
* 4166 3711
= 4298 4285
refl 4297
law 4300
subst 4299 104 3022 3714 4301
* 1 3711
= 4161 4303
+ 1 221
= 894 4305
spec 15 337 959
spec 4306 5 4307
refl 4160
law 4309
subst 4304 4138 4164 4308 4310
subst 4163 4297 4165 4302 4311
subst 4163 4165 4159 4296 4312
subst 4162 4160 4159 4313 4310
+ 1619 715
+ 61 4315
+ 4156 4316
+ 510 1246
+ 4173 4318
+ 4175 4319
= 4320 1
+ 4156 4315
+ 61 4322
+ 4175 4318
+ 4173 4324
= 4325 4183
= 4324 1
+ 4156 715
+ 1619 4328
+ 4175 1246
+ 510 4330
= 4331 4185
+ 4175 1
+ 1 4175
= 4333 4334
spec 15 4156 959
spec 4335 715 4336
refl 4329
law 4338
subst 4332 4328 4157 4337 4339
+ 4175 4185
+ 510 4333
= 4341 4342
* 337 312
+ 4344 8
+ 4344 1
+ 5 4346
= 4345 4347
all 4348
spec 34 4156 959
spec 4349 1619 4350
spec 4343 715 4351
subst 4327 4329 4158 4340 4352
refl 4323
law 4354
subst 4326 4322 4158 4353 4355
+ 4175 4183
+ 4173 4333
= 4357 4358
spec 4349 61 4350
spec 4359 4315 4360
subst 4321 4323 4159 4356 4361
* 4138 1
+ 715 4363
+ 4156 4364
+ 4175 4146
= 4366 4333
= 4146 1
+ 61 1619
+ 715 4369
+ 4173 510
+ 1246 4371
= 4372 1
+ 715 1619
+ 61 4374
+ 1246 510
+ 4173 4376
= 4377 4183
spec 1249 1619 1250
refl 4375
law 4380
subst 4378 4374 4315 4379 4381
+ 1246 4183
= 4383 4201
spec 4193 61 4194
spec 4384 1619 4385
subst 4373 4375 4316 4382 4386
= 4146 1247
= 4145 1
* 4164 1
* 4166 5
= 4391 1
+ 56 4224
+ 66 4226
= 4394 1
+ 61 4224
+ 4173 4226
= 4397 4183
refl 4396
law 4399
subst 4398 4224 1619 4241 4400
+ 1 4226
= 4394 4402
refl 4393
law 4404
subst 4403 56 61 4269 4405
subst 4395 4396 4369 4401 4406
spec 4287 1 4293
subst 4392 4393 4369 4407 4408
= 4145 61
refl 4363
law 4411
subst 4410 4138 4164 4308 4412
subst 4389 4390 4369 4409 4413
refl 4364
law 4415
subst 4388 4363 4369 4414 4416
subst 4368 4370 4316 4387 4417
refl 4365
law 4419
subst 4367 4364 4316 4418 4420
+ 1 4146
= 4147 4422
+ 1174 4364
refl 4424
law 4425
subst 4423 1174 4156 4235 4426
subst 4155 4365 4317 4421 4427
subst 4155 4317 4159 4362 4428
subst 4155 4159 4160 4314 4429
subst 4149 104 17 4154 4430
subst 4137 4138 118 4144 4431
mp 4133 4134 4432
intro 4433
mp 4130 959 4434
intro 4435
gen 4436
mp 107 959 4437
intro 4438
dne 4439
mp 4126 959 4440
intro 4441
gen 4442
mp 122 959 4443
intro 4444
dne 4445
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 149 4122 4452
intro 4453
+ 337 103
+ 4455 1
= 4456 124
imp 4457 80
all 4458
imp 4459 80
+ 221 118
+ 4461 1
= 4462 4455
imp 4463 80
all 4464
imp 4465 80
+ 4455 8
= 4467 124
spec 4464 8 959
+ 4461 18
= 4470 3022
+ 4139 1
= 4470 4472
= 4470 1
+ 103 337
+ 5 4475
+ 1 4476
+ 4138 104
+ 4139 3711
= 1 4479
= 4479 1
+ 4164 3022
+ 4166 4167
= 4483 1
+ 1 4475
+ 5 4485
spec 3985 1 3986
spec 32 4475 4487
+ 337 3022
+ 5 4489
+ 221 4167
+ 17 4491
= 4492 25
= 4491 1
+ 1 4455
+ 5 4461
= 4496 8
spec 4306 103 4307
refl 4495
law 4499
subst 4497 4455 4475 4498 4500
+ 221 8
+ 5 894
= 4502 4503
+ 312 8
+ 5 2042
= 4505 4506
all 4507
spec 34 337 959
spec 4508 1 4509
spec 4504 103 4510
subst 4494 4495 4485 4501 4511
refl 4490
law 4513
subst 4493 4489 4485 4512 4514
+ 4166 1
+ 17 894
= 4516 4517
+ 126 1
= 4519 3982
all 4520
spec 23 5 959
spec 4521 337 4522
spec 4518 3022 4523
subst 4484 4490 4486 4515 4524
subst 4484 4486 4477 4488 4525
+ 4164 104
+ 4166 3711
= 4528 4516
refl 4527
law 4530
subst 4529 104 3022 3714 4531
+ 1 3711
= 4479 4533
refl 4478
law 4535
subst 4534 4138 4164 4308 4536
subst 4481 4527 4482 4532 4537
subst 4481 4482 4477 4526 4538
subst 4480 4478 4477 4539 4536
+ 4475 13
+ 118 221
+ 5 17
+ 4542 4543
= 4544 1
+ 1 4164
+ 103 4546
+ 5 4166
+ 118 4548
= 4549 1
+ 103 4164
+ 1 4551
+ 118 4166
+ 5 4553
= 4554 8
+ 118 25
+ 17 119
= 4556 4557
spec 3724 5 3725
spec 4558 337 4559
refl 4552
law 4561
subst 4555 4551 4476 4560 4562
+ 118 8
+ 5 119
= 4564 4565
spec 3724 1 3725
spec 4566 4164 4567
subst 4550 4552 4477 4563 4568
+ 337 13
+ 103 4570
+ 221 4543
+ 118 4572
= 4573 119
= 4572 1
+ 1 4138
+ 5 4139
= 4577 8
refl 4576
law 4579
subst 4578 4138 4164 4308 4580
spec 4504 5 4510
subst 4575 4576 4546 4581 4582
refl 4571
law 4584
subst 4574 4570 4546 4583 4585
+ 4542 1
+ 118 894
= 4587 4588
+ 4138 1
= 4590 3721
all 4591
spec 23 103 959
spec 4592 337 4593
spec 4589 13 4594
subst 4545 4571 4547 4586 4595
subst 4545 4547 4477 4569 4596
+ 4475 8
+ 4542 18
= 4599 4587
refl 4598
law 4601
subst 4600 8 13 3945 4602
+ 1 18
= 4470 4604
refl 4467
law 4606
subst 4605 4455 4475 4498 4607
subst 4474 4598 4541 4603 4608
subst 4474 4541 4477 4597 4609
subst 4474 4477 4478 4540 4610
subst 4473 104 17 4154 4611
subst 4471 4138 118 4144 4612
mp 4468 4469 4613
intro 4614
mp 4466 959 4615
intro 4616
gen 4617
mp 107 959 4618
intro 4619
dne 4620
mp 4460 959 4621
intro 4622
gen 4623
mp 122 959 4624
intro 4625
dne 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
mp 136 4454 4633
intro 4634
= 119 17
imp 4636 80
all 4637
imp 4638 80
= 808 103
imp 4640 80
all 4641
imp 4642 80
= 4564 17
spec 4641 8 959
+ 337 18
= 4646 1
= 4646 13
= 1 118
+ 337 17
= 1 4650
refl 3711
law 4652
subst 4651 3711 103 959 4653
refl 103
law 4655
subst 4649 103 3711 4654 4656
+ 1 4167
+ 3711 1
+ 4650 5
= 1 4660
= 4660 1
+ 4167 1
+ 17 337
+ 4664 5
= 4665 1
+ 5 1430
spec 32 118 4487
+ 17 4138
= 4669 25
= 808 3026
spec 15 118 959
spec 4671 1 4672
refl 4565
law 4674
subst 4670 119 1430 4673 4675
+ 4664 1
+ 17 808
= 4677 4678
spec 4521 118 4522
spec 4679 1 4680
subst 4666 4565 4667 4676 4681
subst 4666 4667 4658 4668 4682
= 4660 13
spec 4671 5 4672
refl 4659
law 4686
subst 4684 3711 4167 4685 4687
subst 4662 4663 4658 4683 4688
subst 4661 4659 4658 4689 4687
+ 118 13
+ 337 4543
= 4692 1
+ 5 4650
= 4694 8
refl 4533
law 4696
subst 4695 3711 4167 4685 4697
all 4504
spec 34 118 959
spec 4699 1 4700
spec 3723 5 4701
subst 4693 4533 4658 4698 4702
= 4646 808
refl 4564
law 4705
subst 4704 8 13 3945 4706
subst 4647 4691 4658 4703 4707
subst 4647 4658 4659 4690 4708
subst 4648 3711 103 4657 4709
subst 4647 104 17 4154 4710
mp 4644 4645 4711
intro 4712
mp 4643 959 4713
intro 4714
gen 4715
mp 107 959 4716
intro 4717
dne 4718
mp 4639 959 4719
intro 4720
gen 4721
mp 107 959 4722
intro 4723
dne 4724
intro 4725
intro 4726
gen 4727
gen 4728
gen 4729
mp 117 4635 4730
intro 4731
= 1049 1
spec 97 0 959
= 3769 1
subst 4735 5 1 959 3931
mp 4733 4734 4736
intro 4737
intro 4738
gen 4739
gen 4740
mp 102 4732 4741
intro 4742
= 1041 167
spec 91 51 959
= 1 6
subst 4746 167 201 1071 3900
subst 1046 201 167 4747 1043
mp 4744 4745 4748
intro 4749
gen 4750
mp 94 4743 4751
intro 4752
spec 86 1 959
spec 3 1 959
mp 3 4754 4755
intro 4756
gen 4757
mp 89 4753 4758
intro 4759
= 1047 1
spec 81 0 959
mp 4761 4762 1053
intro 4763
gen 4764
mp 84 4760 4765
intro 4766
+ 103 17
* 4768 5
= 4769 1
* 1 18
* 5 4768
= 4772 1
+ 1018 61
+ 715 4173
= 4775 1
+ 67 61
+ 139 4173
= 4778 1075
spec 63 1 959
spec 62 5 4780
refl 4777
law 4782
subst 4779 61 56 4781 4783
+ 1 4173
= 4775 4785
spec 62 17 4780
refl 4774
law 4788
subst 4786 1018 67 4787 4789
subst 4776 4777 74 4784 4790
* 5 104
+ 715 56
= 4792 4793
spec 71 1 959
spec 70 17 4795
spec 4794 5 4796
subst 4773 4774 74 4791 4797
* 4768 1
* 1 4768
= 4799 4800
spec 63 18 959
spec 4801 1 4802
subst 4770 4771 74 4798 4803
gen 4804
gen 4805
gen 4806
mp 78 4767 4807
intro 4808
* 17 3911
* 17 167
+ 66 4811
= 4810 4812
imp 69 4813
all 4814
* 5 1047
* 5 0
+ 56 4817
= 4816 4818
ind 69
* 17 1049
= 4821 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4825 4826
* 17 0
= 1 4828
mul0 5
law 4830
refl 4817
law 4832
subst 4829 4817 0 4831 4833
refl 4824
law 4835
subst 4827 0 4817 4834 4836
= 1 4825
add0 56
law 4839
subst 4838 4824 56 4840 4836
subst 4823 4824 4818 4837 4841
= 4821 67
refl 4816
law 4844
subst 4843 1047 1 1053 4845
subst 4822 56 4818 4842 4846
mp 4819 4820 4847
* 103 3925
= 4849 1
* 17 9
s 18
* 103 4852
= 4853 1
+ 65 17
* 103 18
+ 4856 103
= 4857 1
+ 68 17
* 103 17
+ 4860 139
+ 4861 103
= 4862 1
+ 67 17
+ 66 4864
+ 139 103
+ 4860 4866
+ 4860 1
= 4867 4868
* 103 6
= 1 4870
mulS 17 1
law 4872
refl 4811
law 4874
subst 4871 4811 4864 4873 4875
refl 4865
law 4877
subst 4869 4864 4811 4876 4878
+ 4861 1
+ 4860 1075
= 4880 4881
* 118 103
+ 4883 5
+ 4884 1
+ 4883 8
= 4885 4886
all 4887
spec 23 66 959
spec 4888 67 4889
spec 4882 17 4890
subst 4863 4865 4812 4879 4891
= 4857 3022
refl 4855
law 4894
subst 4893 65 68 959 4895
subst 4858 4859 4812 4892 4896
mulS 17 8
law 4898
subst 4854 4855 4812 4897 4899
= 4849 1150
addS 5 1
law 4902
refl 4810
law 4904
subst 4901 3911 9 4903 4905
subst 4850 4851 4812 4900 4906
intro 4907
gen 4908
mp 4815 4848 4909
gen 4910
gen 4911
mp 72 4809 4912
intro 4913
* 5 167
= 4915 2342
imp 62 4916
all 4917
* 1 0
= 4919 48
ind 62
= 4817 1
* 0 5
= 1 4923
spec 49 1 959
refl 48
law 4926
subst 4924 48 0 4925 4927
mul0 1
law 4929
subst 4922 0 48 4928 4930
mp 4920 4921 4931
* 17 6
= 4933 1
+ 56 5
+ 66 17
= 4936 1
+ 61 5
* 6 17
= 1 4939
spec 59 1 959
spec 58 5 4941
refl 2342
law 4943
subst 4940 2342 4938 4942 4944
= 4936 42
refl 4935
law 4947
subst 4946 56 61 959 4948
subst 4937 4938 2342 4945 4949
mulS 5 1
law 4951
subst 4934 4935 2342 4950 4952
intro 4953
gen 4954
mp 4918 4932 4955
gen 4956
mp 64 4914 4957
intro 4958
* 6 167
+ 4915 167
= 4960 4961
imp 58 4962
all 4963
+ 4919 0
= 2502 4965
ind 58
= 2506 1
= 0 1
+ 4817 0
= 1 4970
add0 4919
law 4972
refl 4965
law 4974
subst 4971 4965 4919 4973 4975
= 1 4817
refl 4919
law 4978
subst 4977 4919 0 4930 4979
subst 4969 4919 4965 4976 4980
subst 4968 0 4965 4981 2510
mp 4966 4967 4982
* 150 6
= 4984 1
* 150 5
+ 4986 150
= 4987 1
+ 57 6
+ 66 5
+ 4990 150
= 4991 1
+ 57 5
s 4993
+ 4990 17
s 4995
= 4996 1
+ 4935 1
s 4998
+ 4936 5
s 5000
= 5001 1
+ 4935 167
+ 4936 6
= 5004 3913
= 1 4933
refl 4915
law 5007
subst 5006 4915 4935 4952 5008
refl 5003
law 5010
subst 5005 4935 4915 5009 5011
= 1 5004
addS 4935 1
law 5014
subst 5013 5003 4999 5015 5011
subst 5002 5003 4961 5012 5016
= 4996 167
+ 4990 1
+ 4826 5
= 5019 5020
+ 4860 5
+ 5022 1
+ 4868 5
= 5023 5024
all 5025
spec 29 56 959
spec 5026 1 5027
spec 5021 5 5028
refl 4994
law 5030
subst 5018 4993 4998 5029 5031
subst 4997 4999 4961 5017 5032
addS 57 5
law 5034
subst 4992 4994 4961 5033 5035
= 4987 3917
subst 5037 55 57 959 2653
subst 4988 4989 4961 5036 5038
mulS 6 1
law 5040
subst 4985 2651 4961 5039 5041
intro 5042
gen 5043
mp 4964 4983 5044
gen 5045
mp 60 4959 5046
intro 5047
* 51 167
= 5049 167
imp 53 5050
all 5051
* 51 0
= 5053 0
ind 53
mul0 51
law 5056
mp 5054 5055 5057
* 51 6
= 5059 1
+ 52 51
+ 206 51
= 5062 1
+ 52 0
s 5064
+ 206 0
s 5066
= 5067 1
subst 1063 52 1 959 1066
= 5067 167
add0 52
law 5071
refl 5065
law 5073
subst 5070 5064 52 5072 5074
subst 5068 1030 167 5069 5075
addS 52 0
law 5077
subst 5063 5065 167 5076 5078
mulS 51 1
law 5080
subst 5060 5061 167 5079 5081
intro 5082
gen 5083
mp 5052 5058 5084
mp 54 5048 5085
intro 5086
* 0 167
= 5088 0
imp 49 5089
all 5090
* 0 0
= 5092 0
ind 49
mul0 0
law 5095
mp 5093 5094 5096
* 0 6
= 5098 1
+ 48 0
+ 4923 0
= 5101 1
add0 48
law 5103
subst 5102 48 0 959 5104
mulS 0 1
law 5106
subst 5099 5100 0 5105 5107
intro 5108
gen 5109
mp 5091 5097 5110
mp 50 5087 5111
intro 5112
= 104 25
imp 5114 3020
= 119 8
= 118 5
imp 5116 5117
all 5118
spec 40 17 959
spec 5119 5 5120
spec 5115 1 5121
= 126 1
= 4028 1
spec 14 5 1042
subst 5124 13 8 5125 959
subst 5123 42 8 5126 4071
mp 36 5122 5127
intro 5128
gen 5129
gen 5130
gen 5131
mp 47 5113 5132
intro 5133
+ 17 167
= 5135 3911
imp 5136 37
imp 38 5137
all 5138
= 1049 1047
imp 5140 95
ind 38
subst 4735 1047 1 1053 959
subst 2873 1049 1 5143 3934
intro 5144
mp 5141 5142 5145
= 4023 9
inj 25 8
law 5148
+ 103 6
= 5150 1
subst 5151 3911 9 4903 959
= 1 5150
addS 17 1
law 5154
refl 5135
law 5156
subst 5153 5135 4023 5155 5157
subst 4026 5135 9 5152 5158
mp 5147 5149 5159
mp 36 959 5160
intro 5161
intro 5162
gen 5163
mp 5139 5146 5164
gen 5165
gen 5166
mp 41 5134 5167
intro 5168
+ 103 18
= 5170 1
+ 4768 5
= 5172 1
+ 4543 1
+ 17 103
+ 5175 1
+ 17 104
= 5176 5177
spec 4521 17 4522
spec 5178 1 5179
= 5172 13
spec 4039 5 4040
refl 19
law 5183
subst 5181 18 4543 5182 5184
subst 5173 5174 31 5180 5185
= 1 5172
+ 4768 1
+ 103 25
= 5188 5189
= 4659 4564
all 5191
spec 23 17 959
spec 5192 5 5193
spec 5190 1 5194
subst 5187 19 20 5195 5184
subst 5171 19 31 5186 5196
gen 5197
gen 5198
gen 5199
mp 35 5169 5200
intro 5201
+ 17 13
+ 126 17
= 1 5204
spec 5192 1 5193
spec 4520 5 5206
refl 26
law 5208
subst 5205 26 5203 5207 5209
= 5170 104
refl 20
law 5212
subst 5211 8 13 3945 5213
subst 5171 5203 26 5210 5214
subst 5173 20 26 5215 5195
gen 5216
gen 5217
gen 5218
mp 30 5202 5219
intro 5220
+ 18 167
+ 17 3911
= 5222 5223
imp 21 5224
all 5225
+ 8 0
+ 5 1047
= 5227 5228
ind 21
+ 18 0
= 5231 1
= 18 25
= 1 1049
refl 1047
law 5235
subst 5234 1047 1 1053 5236
refl 8
law 5238
subst 5233 1 1047 5237 5239
add0 8
law 5241
subst 5232 8 5228 5240 5242
mp 5229 5230 5243
+ 4768 6
= 5245 1
s 19
s 5172
= 5248 1
s 20
s 5170
= 5251 1
+ 17 9
+ 103 4852
= 5254 104
= 1 3925
subst 5256 3911 9 4903 3992
refl 5253
law 5258
subst 5255 9 3911 5257 5259
= 1 5254
addS 17 8
law 5262
subst 5261 5253 5250 5263 5259
subst 5252 5253 5223 5260 5264
= 5248 167
refl 5247
law 5267
subst 5266 19 20 959 5268
subst 5249 5250 5223 5265 5269
addS 18 1
law 5271
subst 5246 5247 5223 5270 5272
intro 5273
gen 5274
mp 5226 5244 5275
gen 5276
gen 5277
mp 24 5221 5278
intro 5279
+ 167 5
= 3911 5281
imp 14 5282
all 5283
= 1047 2
ind 14
+ 0 5
= 1 5287
refl 2
law 5289
subst 5288 2 1 4755 5290
subst 4733 1 2 5291 1053
mp 5285 5286 5292
= 4852 1
s 13
+ 6 17
= 1 5296
spec 11 1 959
spec 10 5 5298
refl 5281
law 5300
subst 5297 5281 5295 5299 5301
= 4852 167
refl 9
law 5304
subst 5303 8 13 959 5305
subst 5294 5295 5281 5302 5306
subst 3926 9 5281 5307 4903
intro 5308
gen 5309
mp 5284 5293 5310
gen 5311
mp 16 5280 5312
intro 5313
+ 6 167
s 3911
= 5315 5316
imp 10 5317
all 5318
+ 167 0
= 5320 1048
ind 10
+ 6 0
= 5323 1
subst 3875 1 1047 5237 3900
add0 167
law 5326
subst 5324 167 1048 5325 5327
mp 5321 5322 5328
+ 150 6
= 5330 1
s 7
s 3927
= 5333 1
s 9
s 4852
= 5336 167
refl 5335
law 5338
subst 5337 9 3911 5257 5339
= 5333 167
refl 5332
law 5342
subst 5341 7 9 959 5343
subst 5334 5335 5316 5340 5344
addS 6 1
law 5346
subst 5331 5332 5316 5345 5347
intro 5348
gen 5349
mp 5319 5329 5350
gen 5351
mp 12 5314 5352
intro 5353
+ 0 167
= 5355 167
imp 3 5356
all 5357
+ 0 0
= 5359 0
ind 3
add0 0
law 5362
mp 5360 5361 5363
+ 0 6
= 5365 1
s 2
s 5287
= 5368 167
refl 5367
law 5370
subst 5369 2 1 959 5371
addS 0 1
law 5373
subst 5366 5367 167 5372 5374
intro 5375
gen 5376
mp 5358 5364 5377
mp 4 5354 5378"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n2 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n2)) ∧ (∃ n4 : Nat, (((Nat.succ n2) + n4) = (n3 * n0))))))))))))))) :=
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
