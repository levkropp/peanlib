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
+ 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 11 1
imp 17 7
all 18
imp 19 7
= 3 0
imp 20 21
v n1
= 23 0
imp 24 21
+ 1 3
= 26 12
imp 27 7
all 28
imp 29 7
* 1 23
s 31
= 4 32
imp 33 7
all 34
imp 35 7
* 3 32
+ 37 1
= 12 38
imp 39 7
all 40
imp 41 7
imp 42 7
imp 36 43
imp 44 7
s 12
+ 46 3
v n6
= 47 48
imp 49 7
all 50
imp 51 7
s 23
+ 53 3
* 46 5
s 55
= 54 56
imp 57 7
all 58
imp 59 7
v n4
* 3 56
+ 62 23
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
v n8
* 23 71
s 72
+ 73 3
s 46
* 75 5
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 72
= 61 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 70 90
imp 52 91
all 92
all 93
s 5
+ 95 3
s 61
* 97 23
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 5
= 12 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 112 7
imp 94 113
imp 114 7
imp 115 7
imp 45 116
imp 117 7
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
+ 23 3
= 125 5
imp 126 7
all 127
imp 128 7
* 23 61
= 96 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 136 7
imp 137 7
imp 124 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 30 143
imp 10 144
imp 145 7
imp 25 146
imp 147 7
imp 148 7
imp 22 149
imp 150 7
= 26 23
imp 152 7
all 153
imp 154 7
imp 151 155
imp 16 156
imp 10 157
all 158
all 159
all 160"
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
= 301 17
imp 1352 89
all 1353
imp 1354 89
= 718 5
imp 1356 89
all 1357
imp 1358 89
imp 1147 1359
imp 1355 1360
imp 1351 1361
imp 525 1362
imp 1272 1363
all 1364
all 1365
all 1366
all 1367
all 1368
= 169 51
imp 1370 89
all 1371
imp 1372 89
imp 1373 401
all 1374
all 1375
* 223 5
s 1377
= 301 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 112
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
imp 1391 89
imp 1376 1392
imp 1393 89
imp 1394 89
imp 255 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
all 1403
= 8 0
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
hyp
spec 221 1 1410
spec 220 0 1411
= 169 17
imp 1413 89
all 1414
imp 1415 89
spec 181 5 1410
= 301 127
imp 1418 89
all 1419
imp 1420 89
= 301 5
imp 1422 89
all 1423
imp 1424 89
imp 790 1425
imp 1421 1426
= 718 17
imp 1428 89
all 1429
imp 1430 89
imp 108 1359
imp 1431 1432
all 1433
spec 125 6 1410
spec 1434 17 1435
spec 1427 5 1436
imp 1373 908
all 1438
all 1439
= 1330 1378
imp 1441 89
all 1442
imp 1443 89
+ 1383 385
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1440 1453
imp 1454 89
imp 1455 89
imp 255 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 7 51
imp 1465 89
all 1466
imp 1467 89
= 224 127
imp 1469 89
all 1470
imp 1471 89
= 128 51
imp 1473 89
all 1474
imp 1475 89
imp 1476 239
imp 1278 239
= 718 386
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 529 1483
imp 1484 89
imp 1485 89
imp 1242 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 654 1491
imp 1472 1492
imp 1493 89
imp 1478 1494
imp 1495 89
imp 1496 89
imp 1477 1497
imp 1498 89
imp 1373 296
all 1500
all 1501
imp 1502 1392
imp 1503 89
imp 1504 89
imp 255 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 1425
imp 1373 1514
imp 1499 1515
imp 654 1516
imp 1472 1517
= 224 256
imp 1519 89
all 1520
imp 1521 89
+ 256 1
= 1523 51
imp 1524 89
all 1525
imp 1526 89
imp 1527 1278
= 127 0
imp 1529 1278
v n11
* 5 1531
s 1532
+ 1533 1
= 1534 282
imp 1535 89
all 1536
imp 1537 89
+ 287 1532
= 127 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 275 1546
imp 1198 1547
all 1548
all 1549
imp 1550 1314
imp 1551 89
imp 1552 89
imp 255 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 8 256
imp 1562 89
all 1563
imp 1564 89
+ 923 1
= 1566 893
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 1561 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1259 1579
imp 1522 1580
imp 1581 89
imp 1530 1582
imp 1583 89
imp 1584 89
imp 1528 1585
imp 1586 89
imp 260 1298
all 1588
all 1589
imp 1590 318
imp 1591 89
imp 1592 89
imp 255 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
= 1330 5
imp 1602 89
all 1603
imp 1604 89
imp 1601 1605
imp 1355 1606
imp 1587 1607
imp 1259 1608
imp 1522 1609
all 1610
all 1611
= 224 679
imp 1613 89
all 1614
imp 1615 89
+ 679 1
= 1617 51
imp 1618 89
all 1619
imp 1620 89
imp 1621 1278
v n12
* 5 1623
s 1624
+ 1625 1
= 1626 282
imp 1627 89
all 1628
imp 1629 89
+ 287 1624
= 127 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 275 1638
imp 1198 1639
all 1640
all 1641
imp 1642 1314
imp 1643 89
imp 1644 89
imp 255 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
= 1330 277
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1329 1658
imp 1659 89
imp 1660 89
imp 1653 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 525 1666
imp 1616 1667
imp 1668 89
imp 1281 1669
imp 1670 89
imp 1671 89
imp 1622 1672
imp 1673 89
imp 260 1547
all 1675
all 1676
imp 1677 318
imp 1678 89
imp 1679 89
imp 255 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 1359
imp 1355 1689
imp 1674 1690
imp 525 1691
imp 1616 1692
all 1693
all 1694
all 1695
spec 1368 17 1410
spec 1696 5 1697
spec 1612 1 1698
spec 1365 51 1699
spec 1518 17 1700
mp 228 1701 1410
imp 790 365
imp 525 1703
imp 108 365
imp 233 1705
all 1706
spec 125 51 1410
spec 1707 17 1708
spec 1704 5 1709
= 229 223
imp 1711 89
all 1712
imp 1713 89
= 224 5
imp 1715 89
all 1716
imp 1717 89
imp 1718 365
imp 1714 1719
spec 1707 223 1708
spec 1720 17 1721
spec 102 51 1410
mp 1714 1722 1723
mp 228 1724 1410
mp 654 1710 1725
mp 117 1726 1410
mp 233 1702 1727
mp 355 1728 1410
spec 175 1 1410
spec 174 0 1730
mp 1408 1731 1410
mp 1468 1729 1732
spec 1403 17 1410
mp 1464 1733 1734
mp 875 1437 1735
mp 117 1736 1410
mp 1416 1417 1737
intro 1738
mp 1409 1412 1739
intro 1740
intro 1741
intro 1742
gen 1743
gen 1744
gen 1745
intro 1746
imp 1373 986
all 1748
all 1749
imp 1750 1392
imp 1751 89
imp 1752 89
imp 255 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
spec 56 1 1410
* 112 127
s 1763
+ 1764 1
= 1765 1378
imp 1766 89
all 1767
imp 1768 89
+ 1383 1763
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 1777 89
imp 1750 1778
imp 1779 89
imp 1780 89
imp 255 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1013 1789
spec 964 1 1410
spec 963 0 1791
spec 1790 51 1792
spec 416 1 1410
mp 416 1793 1794
subst 1761 55 1 1762 1795
gen 1796
mp 1404 1747 1797
intro 1798
imp 1527 191
imp 1529 191
imp 1688 1574
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1259 1806
imp 1522 1807
imp 1808 89
imp 1801 1809
imp 1810 89
imp 1811 89
imp 1800 1812
imp 1813 89
imp 1814 1806
imp 1259 1815
imp 1522 1816
imp 1621 191
imp 260 1639
all 1819
all 1820
imp 1821 318
imp 1822 89
imp 1823 89
imp 255 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
= 301 277
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 333 1837
imp 1838 89
imp 1839 89
imp 1832 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 233 1845
imp 1616 1846
imp 1847 89
imp 240 1848
imp 1849 89
imp 1850 89
imp 1818 1851
imp 1852 89
imp 1853 1845
imp 233 1854
imp 1616 1855
all 1856
spec 360 127 1410
spec 1857 112 1858
spec 1817 17 1859
mp 1272 1860 1410
mp 525 1861 1410
mp 1351 1862 1410
= 1330 17
imp 1864 89
all 1865
imp 1866 89
+ 971 1
= 1868 17
imp 1869 89
all 1870
imp 1871 89
* 17 679
= 1566 1873
imp 1874 89
all 1875
imp 1876 89
+ 1873 1
= 1878 5
imp 1879 89
all 1880
imp 1881 89
= 1566 5
imp 1883 89
all 1884
imp 1885 89
imp 1882 1886
imp 1877 1887
s 679
+ 1889 1
= 1890 17
imp 1891 89
all 1892
imp 1893 89
= 1890 5
imp 1895 89
all 1896
imp 1897 89
imp 108 1898
imp 1894 1899
all 1900
* 1 385
spec 125 302 1410
spec 1901 1902 1903
spec 1888 5 1904
mp 1334 1905 1410
imp 1045 1298
all 1907
all 1908
imp 1909 1100
imp 1910 89
imp 1911 89
imp 255 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
s 276
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 1298
all 1926
all 1927
* 112 276
s 1929
+ 1930 1
s 923
* 1932 5
s 1933
= 1931 1934
imp 1935 89
all 1936
imp 1937 89
* 1 1934
+ 1939 1929
= 17 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
imp 1947 89
imp 1928 1948
imp 1949 89
imp 1950 89
imp 255 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 718 112
imp 1960 89
all 1961
imp 1962 89
= 229 256
imp 1964 89
all 1965
imp 1966 89
= 229 679
imp 1968 89
all 1969
imp 1970 89
= 1330 127
imp 1972 89
all 1973
imp 1974 89
s 858
= 169 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 1547
all 1981
all 1982
* 127 858
s 1984
+ 1985 1
s 1889
* 1987 5
s 1988
= 1986 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 1984
= 17 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
imp 2002 89
imp 1983 2003
imp 2004 89
imp 2005 89
imp 255 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1561 1882
imp 2014 2015
imp 1975 2016
imp 1971 2017
= 229 276
imp 2019 89
all 2020
imp 2021 89
= 1566 385
imp 2023 89
all 2024
imp 2025 89
s 1282
= 169 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 1639
all 2032
all 2033
s 1921
* 2035 5
s 2036
= 718 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 127
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2034 2051
imp 2052 89
imp 2053 89
imp 255 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 169 858
imp 2063 89
all 2064
imp 2065 89
imp 2066 1639
all 2067
all 2068
* 1889 5
s 2070
= 301 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 112
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
imp 2084 89
imp 2069 2085
imp 2086 89
imp 2087 89
imp 255 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 108
imp 2062 2097
imp 2026 2098
imp 2022 2099
all 2100
= 229 858
imp 2102 89
all 2103
imp 2104 89
= 1890 112
imp 2106 89
all 2107
imp 2108 89
s 1531
= 169 2110
imp 2111 89
all 2112
imp 2113 89
v n13
* 5 2115
s 2116
+ 2117 1
= 2118 282
imp 2119 89
all 2120
imp 2121 89
+ 287 2116
= 127 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 275 2130
imp 2114 2131
all 2132
all 2133
s 1976
* 2135 5
s 2136
= 718 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 127
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2134 2151
imp 2152 89
imp 2153 89
imp 255 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 1045 2131
all 2163
all 2164
imp 2165 1064
imp 2166 89
imp 2167 89
imp 255 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 108
imp 2162 2177
imp 2109 2178
imp 2105 2179
all 2180
all 2181
= 229 1282
imp 2183 89
all 2184
imp 2185 89
v n14
* 5 2187
s 2188
+ 2189 1
= 2190 282
imp 2191 89
all 2192
imp 2193 89
+ 287 2188
= 127 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 275 2202
imp 1198 2203
all 2204
all 2205
imp 2206 1217
imp 2207 89
imp 2208 89
imp 255 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 1045 2203
all 2218
all 2219
imp 2220 1064
imp 2221 89
imp 2222 89
imp 255 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 108
imp 2217 2232
imp 132 2233
imp 2186 2234
all 2235
all 2236
all 2237
spec 1267 385 1410
spec 2238 300 2239
spec 2182 17 2240
spec 2101 1902 2241
spec 2018 5 2242
spec 1720 385 1721
mp 1714 2244 1723
mp 1522 2245 1410
mp 1967 2243 2246
mp 1963 2247 1410
imp 2066 1547
all 2249
all 2250
imp 2251 2085
imp 2252 89
imp 2253 89
imp 255 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
* 112 858
s 2263
+ 2264 1
= 2265 1989
imp 2266 89
all 2267
imp 2268 89
+ 1994 2263
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 1983 2278
imp 2279 89
imp 2280 89
imp 255 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2262 2289
imp 927 1639
all 2291
all 2292
* 112 1282
s 2294
+ 2295 1
= 2296 936
imp 2297 89
all 2298
imp 2299 89
+ 941 2294
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 2293 2309
imp 2310 89
imp 2311 89
imp 255 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1832 2320
all 2321
spec 964 385 1410
spec 2322 112 2323
spec 2290 1 2324
mp 1325 2325 1410
mp 1959 2248 2326
mp 1920 2327 1410
mp 1872 1906 2328
intro 2329
mp 1334 1410 1410
intro 2331
intro 2332
mp 1336 1410 2333
intro 2334
dne 2335
mp 1334 2330 2336
intro 2337
mp 1329 1410 1410
intro 2339
intro 2340
mp 1336 1410 2341
intro 2342
dne 2343
mp 1329 2338 2344
intro 2345
mp 1337 1410 1410
intro 2347
intro 2348
mp 1339 1410 2349
intro 2350
dne 2351
mp 1337 2346 2352
intro 2353
mp 1325 1410 1410
intro 2355
intro 2356
mp 1339 1410 2357
intro 2358
dne 2359
mp 1325 2354 2360
intro 2361
mp 1340 2362 1410
mp 1867 1410 2363
intro 2364
gen 2365
mp 1342 1863 2366
intro 2367
dne 2368
intro 2369
intro 2370
intro 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
gen 2378
mp 1369 1799 2379
intro 2380
= 431 5
imp 2382 89
all 2383
imp 2384 89
imp 192 121
imp 2385 2386
spec 379 5 1410
spec 2387 1 2388
= 1273 127
imp 2390 89
all 2391
imp 2392 89
imp 2066 1298
all 2394
all 2395
= 1330 2071
imp 2397 89
all 2398
imp 2399 89
+ 2076 385
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2400 2406
imp 2407 89
imp 2408 89
imp 2396 2409
imp 2410 89
imp 2411 89
imp 255 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 1325 2385
imp 2420 2421
imp 2393 2422
= 1523 385
imp 2424 89
all 2425
imp 2426 89
= 169 1282
imp 2428 89
all 2429
imp 2430 89
imp 2431 1547
all 2432
all 2433
* 1921 5
s 2435
= 718 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2434 2450
imp 2451 89
imp 2452 89
imp 255 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2262 376
imp 2461 2462
imp 2427 2463
all 2464
= 1617 112
imp 2466 89
all 2467
imp 2468 89
= 169 1531
imp 2470 89
all 2471
imp 2472 89
imp 2473 1639
all 2474
all 2475
* 1976 5
s 2477
= 718 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 127
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2476 2492
imp 2493 89
imp 2494 89
imp 255 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 1045 1639
all 2504
all 2505
imp 2506 1064
imp 2507 89
imp 2508 89
imp 255 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 376
imp 2503 2518
imp 2469 2519
all 2520
all 2521
imp 1198 2131
all 2523
all 2524
imp 2525 1217
imp 2526 89
imp 2527 89
imp 255 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2176 376
imp 2536 2537
imp 132 2538
all 2539
all 2540
all 2541
spec 1249 127 1410
spec 2542 112 2543
spec 2522 17 2544
spec 2465 5 2545
spec 2423 1 2546
mp 132 2547 1410
mp 1228 2548 1410
mp 1242 2549 1410
mp 376 2389 2550
= 0 1
imp 2552 89
imp 365 2553
spec 189 0 1410
spec 2554 1 2555
imp 1325 365
imp 1688 365
all 2558
spec 1254 127 1410
mp 1259 2560 1410
spec 2559 17 2561
spec 2557 1 2562
mp 1242 2563 1410
mp 365 2556 2564
= 1 5
refl 1
law 2567
subst 2566 1 0 1410 2568
mp 2552 2565 2569
intro 2570
mp 192 2551 2571
intro 2572
intro 2573
intro 2574
intro 2575
gen 2576
gen 2577
gen 2578
gen 2579
gen 2580
mp 1268 2381 2581
intro 2582
imp 1041 365
all 2584
imp 1252 2585
all 2586
imp 1013 365
all 2588
ind 1252
imp 384 908
all 2591
all 2592
imp 2593 1002
imp 2594 89
imp 2595 89
imp 255 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 1014
spec 1016 5 1410
spec 2605 1 2606
mp 1013 2607 1410
subst 2566 1 51 2608 2568
spec 92 51 1410
subst 365 51 1 2609 2610
intro 2611
gen 2612
mp 2589 2590 2613
= 169 1889
imp 2615 89
all 2616
imp 2617 89
imp 2618 296
all 2619
all 2620
s 719
* 2622 5
s 2623
= 301 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 112
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2621 2638
imp 2639 89
imp 2640 89
imp 255 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 1201 1314
imp 2650 89
imp 2651 89
imp 255 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
* 1 127
= 5 2661
imp 2662 89
imp 2660 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2649 2668
imp 927 1133
all 2670
all 2671
imp 2672 1030
imp 2673 89
imp 2674 89
imp 255 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 1909 1064
imp 2684 89
imp 2685 89
imp 255 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 5 1902
imp 2695 89
imp 2694 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2683 2701
all 2702
spec 1086 17 1410
spec 2703 5 2704
spec 2669 1 2705
mp 1041 2706 1410
= 1 17
mp 1077 1410 1410
intro 2709
intro 2710
mp 1079 1410 2711
intro 2712
dne 2713
refl 5
law 2715
subst 2708 5 1076 2714 2716
spec 429 1 1410
spec 428 112 2718
imp 2660 365
spec 2720 1 1410
mp 1075 1410 1410
intro 2722
intro 2723
mp 1079 1410 2724
intro 2725
dne 2726
mp 1075 2721 2727
mp 365 2719 2728
mp 525 2729 1410
subst 365 1076 5 2717 2730
mp 233 1410 2731
intro 2732
gen 2733
mp 1082 2707 2734
intro 2735
dne 2736
intro 2737
gen 2738
intro 2739
gen 2740
mp 2587 2614 2741
intro 2742
gen 2743
mp 1255 2583 2744
intro 2745
imp 1688 89
all 2747
imp 1832 89
all 2749
imp 2750 89
spec 969 385 1410
spec 2751 1 2752
* 127 1
= 2754 112
imp 2755 89
all 2756
imp 2757 89
* 385 1
= 2759 5
imp 2760 89
all 2761
imp 2762 89
imp 2251 2409
imp 2764 89
imp 2765 89
imp 255 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
* 256 112
s 2775
+ 2776 1
= 2777 2071
imp 2778 89
all 2779
imp 2780 89
+ 2076 2775
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 2251 2790
imp 2791 89
imp 2792 89
imp 255 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2431 1639
all 2802
all 2803
* 679 127
s 2805
+ 2806 1
= 2807 2436
imp 2808 89
all 2809
imp 2810 89
+ 2441 2805
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 89
imp 2804 2820
imp 2821 89
imp 2822 89
imp 255 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 301 2436
imp 2832 89
all 2833
imp 2834 89
+ 2441 112
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2843 89
imp 2804 2844
imp 2845 89
imp 2846 89
imp 255 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
* 127 5
= 2856 1
imp 2855 2857
imp 2831 2858
imp 2473 2131
all 2860
all 2861
imp 2862 2492
imp 2863 89
imp 2864 89
imp 255 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 301 2478
imp 2874 89
all 2875
imp 2876 89
+ 2483 112
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
imp 2862 2886
imp 2887 89
imp 2888 89
imp 255 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 104
imp 2873 2898
all 2899
imp 2220 1100
imp 2901 89
imp 2902 89
imp 255 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2231 104
imp 2911 2912
all 2913
all 2914
spec 1116 256 1410
spec 2915 127 2916
spec 2900 431 2917
spec 2859 17 2918
imp 672 1639
all 2920
all 2921
* 300 5
s 2923
= 2807 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 2805
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2922 2938
imp 2939 89
imp 2940 89
imp 255 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
+ 1531 679
= 169 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 1639
all 2955
all 2956
* 679 112
s 2958
+ 2959 1
+ 858 385
s 2961
* 2962 5
s 2963
= 2960 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 2958
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
imp 2977 89
imp 2957 2978
imp 2979 89
imp 2980 89
imp 255 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2517 2989
imp 260 2131
all 2991
all 2992
imp 2993 318
imp 2994 89
imp 2995 89
imp 255 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
+ 1623 256
= 169 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 2131
all 3010
all 3011
* 276 112
s 3013
+ 3014 1
+ 1282 127
s 3016
* 3017 5
s 3018
= 3015 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 3013
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3012 3033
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
imp 3004 3044
all 3045
= 1566 2436
imp 3047 89
all 3048
imp 3049 89
+ 2441 256
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 89
imp 2434 3059
imp 3060 89
imp 3061 89
imp 255 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 2476 2886
imp 3071 89
imp 3072 89
imp 255 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 260 2203
all 3082
all 3083
imp 3084 318
imp 3085 89
imp 3086 89
imp 255 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
+ 2115 256
= 169 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 2203
all 3101
all 3102
+ 1531 127
s 3104
* 3105 5
s 3106
= 1158 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 1156
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3120 89
imp 3103 3121
imp 3122 89
imp 3123 89
imp 255 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3095 3132
all 3133
all 3134
imp 3081 3135
v n15
* 5 3137
s 3138
+ 3139 1
= 3140 282
imp 3141 89
all 3142
imp 3143 89
+ 287 3138
= 127 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 275 3152
imp 260 3153
all 3154
all 3155
imp 3156 318
imp 3157 89
imp 3158 89
imp 255 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 1152 3153
all 3168
all 3169
imp 3170 1176
imp 3171 89
imp 3172 89
imp 255 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3167 3181
all 3182
all 3183
imp 3004 3184
all 3185
spec 1193 256 1410
spec 3186 385 3187
spec 3136 112 3188
mp 3070 3189 1410
spec 3046 5 3190
spec 2990 1 3191
mp 1688 3192 1410
subst 2949 636 127 1410 3193
mp 2801 2919 3194
mp 2774 3195 1410
= 431 431
= 2754 2856
imp 3198 89
spec 3199 1 1410
refl 431
law 3201
mp 3197 3200 3202
intro 3203
subst 2763 431 17 3196 3204
mp 2758 1410 3205
intro 3206
gen 3207
mp 2748 2753 3208
intro 3209
dne 3210
mp 435 1410 3211
intro 3212
gen 3213
mp 131 1410 3214
intro 3215
dne 3216
intro 3217
intro 3218
intro 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
mp 1250 2746 3225
intro 3226
+ 276 923
= 169 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 1133
all 3233
all 3234
+ 256 302
s 3236
* 3237 5
s 3238
= 1158 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 1156
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3235 3253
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
imp 2683 3264
all 3265
imp 1189 3266
all 3267
imp 384 296
all 3269
all 3270
imp 3271 1002
imp 3272 89
imp 3273 89
imp 255 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
+ 679 0
= 169 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 296
all 3288
all 3289
* 127 112
s 3291
+ 3292 1
+ 385 0
s 3294
* 3295 5
s 3296
= 3293 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 3291
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3290 3311
imp 3312 89
imp 3313 89
imp 255 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3282 3322
all 3323
ind 1189
+ 276 0
= 169 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 1133
all 3331
all 3332
+ 256 0
s 3334
* 3335 5
s 3336
= 301 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 112
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 89
imp 3333 3351
imp 3352 89
imp 3353 89
imp 255 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
= 1 69
= 70 17
imp 384 1133
all 3365
all 3366
imp 3367 1002
imp 3368 89
imp 3369 89
imp 255 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 1014
spec 1016 112 1410
spec 3379 1 3380
mp 3282 3381 1410
subst 2566 1 51 3382 2568
spec 53 5 1410
subst 3364 51 1 3383 3384
refl 59
law 3386
subst 3363 59 5 3385 3387
imp 672 1133
all 3389
all 3390
= 1330 2924
imp 3392 89
all 3393
imp 3394 89
+ 2929 385
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
imp 3391 3404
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
+ 17 0
+ 112 0
= 1 3417
add0 17
law 3419
refl 3416
law 3421
subst 3418 3416 17 3420 3422
subst 3415 17 3416 3423 1410
subst 3362 5 59 3388 3424
intro 3425
gen 3426
mp 3324 3325 3427
imp 2618 1298
all 3429
all 3430
imp 3431 2638
imp 3432 89
imp 3433 89
imp 255 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
* 1 256
= 5 3443
imp 3444 89
imp 1561 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3442 3450
imp 927 1547
all 3452
all 3453
imp 3454 1030
imp 3455 89
imp 3456 89
imp 255 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
* 1 679
= 5 3466
imp 3467 89
imp 2517 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3465 3473
all 3474
spec 1086 127 1410
spec 3475 5 3476
spec 3451 1 3477
mp 2683 3478 1410
+ 858 1889
= 169 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 1298
all 3485
all 3486
* 256 127
s 3488
+ 3489 1
+ 679 719
s 3491
* 3492 5
s 3493
= 3490 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 3488
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
imp 3507 89
imp 3487 3508
imp 3509 89
imp 3510 89
imp 255 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
+ 1282 1921
= 169 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 1547
all 3525
all 3526
s 3228
* 3528 5
s 3529
= 301 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 112
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 89
imp 3527 3544
imp 3545 89
imp 3546 89
imp 255 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
* 431 385
* 2856 256
= 3557 1
* 112 1902
* 127 971
= 3560 2754
subst 2708 5 1902 1410 2716
refl 3559
law 3563
subst 3561 1902 5 3562 3564
* 1 931
= 1 3560
= 3560 1
* 1076 385
* 334 1
* 5 2754
= 3570 3571
spec 86 1 1410
spec 85 112 3573
spec 3572 385 3574
= 3557 3443
= 2754 2661
spec 66 112 1410
spec 3577 1 3578
refl 3556
law 3580
subst 3576 431 1076 3579 3581
= 1 3557
* 2856 1
* 127 59
= 3584 3585
* 385 5
* 3587 1
* 385 59
= 3588 3589
all 3590
spec 86 112 1410
spec 3591 1 3592
spec 3586 385 3593
subst 3583 3556 3559 3594 3581
subst 3568 3556 3569 3582 3595
subst 3568 3569 3566 3575 3596
subst 3567 3559 3566 3597 3564
subst 3558 3569 3566 3575 3582
subst 3558 3566 3559 3598 3599
subst 3558 3559 148 3565 3600
imp 672 1547
all 3602
all 3603
* 2805 858
s 3605
+ 3606 1
= 3607 2924
imp 3608 89
all 3609
imp 3610 89
+ 2929 3605
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 3619 89
imp 3604 3620
imp 3621 89
imp 3622 89
imp 255 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
s 133
+ 127 168
+ 385 112
s 3634
= 3635 1
+ 17 127
+ 51 3637
+ 385 300
= 1 3639
= 3639 1
+ 51 17
+ 127 3642
+ 51 112
+ 385 3644
= 3645 1
+ 51 133
+ 51 3634
= 3648 229
+ 1 385
= 1273 3650
spec 15 127 1410
spec 3651 17 3652
refl 3647
law 3654
subst 3649 133 3637 3653 3655
+ 385 229
+ 51 1273
= 3657 3658
+ 256 8
+ 5 1523
= 3660 3661
all 3662
spec 34 127 1410
spec 3663 51 3664
spec 3659 17 3665
subst 3646 3647 3638 3656 3666
= 3639 1273
= 300 1
+ 17 51
+ 1 112
= 113 3671
spec 15 17 1410
spec 3672 51 3673
+ 112 51
= 1 3675
= 3675 1
s 3416
s 3417
= 3679 193
refl 3678
law 3681
subst 3680 3416 17 3420 3682
addS 17 0
law 3684
subst 3677 3678 168 3683 3685
refl 3670
law 3687
subst 3676 3670 168 3686 3688
subst 3669 3670 3642 3674 3689
refl 3633
law 3691
subst 3668 168 3642 3690 3692
subst 3641 3643 3638 3667 3693
subst 3640 3633 3638 3694 3692
+ 3637 51
+ 112 385
+ 3697 51
= 3698 1
+ 51 127
+ 17 3700
+ 112 229
+ 51 113
= 3702 3703
+ 127 8
+ 5 128
= 3705 3706
all 3707
spec 34 17 1410
spec 3708 51 3709
spec 3704 127 3710
+ 127 51
+ 17 3712
+ 385 51
+ 112 3714
= 3715 113
spec 3651 51 3652
refl 3713
law 3718
subst 3716 3712 3700 3717 3719
+ 3697 1
+ 112 1273
= 3721 3722
+ 127 5
+ 3724 1
= 3725 3705
all 3726
spec 23 17 1410
spec 3727 127 3728
spec 3723 51 3729
subst 3699 3713 3701 3720 3730
subst 3699 3701 3638 3711 3731
s 3637
= 1 3698
+ 3637 0
s 3735
+ 3697 0
s 3737
= 3738 193
add0 3637
law 3740
refl 3736
law 3742
subst 3739 3735 3637 3741 3743
addS 3637 0
law 3745
subst 3699 3736 3733 3744 3746
refl 3696
law 3748
subst 3734 3696 3733 3747 3749
= 3635 193
refl 3632
law 3752
subst 3751 133 3637 3653 3753
subst 3636 3733 3696 3750 3754
subst 3636 3696 3638 3732 3755
subst 3636 3638 3633 3695 3756
+ 858 679
= 169 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 1298
all 3763
all 3764
+ 679 385
s 3766
* 3767 5
s 3768
= 2777 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 2775
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 89
imp 3765 3783
imp 3784 89
imp 3785 89
imp 255 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
+ 1282 276
= 169 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 1547
all 3800
all 3801
s 1148
* 3803 5
s 3804
= 301 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 112
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3802 3819
imp 3820 89
imp 3821 89
imp 255 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
s 3795
= 169 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 1547
all 3836
all 3837
s 3803
* 3839 5
s 3840
= 2265 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 2263
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3838 3855
imp 3856 89
imp 3857 89
imp 255 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3830 3866
spec 2322 133 2323
spec 3867 431 3868
= 2960 3805
imp 3870 89
all 3871
imp 3872 89
+ 3810 2958
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 89
imp 3802 3882
imp 3883 89
imp 3884 89
imp 255 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 1561 3893
spec 3894 1 1410
mp 2694 3895 1410
mp 3794 3869 3896
subst 3631 3632 3633 3757 3897
subst 3555 3556 148 3601 3898
intro 3899
mp 2695 1410 1410
intro 3901
intro 3902
mp 2697 1410 3903
intro 3904
dne 3905
mp 2695 3900 3906
intro 3907
mp 2694 1410 1410
intro 3909
intro 3910
mp 2697 1410 3911
intro 3912
dne 3913
mp 2694 3908 3914
intro 3915
mp 2698 3916 1410
mp 3519 1410 3917
intro 3918
gen 3919
mp 2700 3479 3920
intro 3921
dne 3922
intro 3923
gen 3924
intro 3925
gen 3926
mp 3268 3428 3927
intro 3928
gen 3929
gen 3930
gen 3931
mp 1194 3227 3932
intro 3933
= 718 2624
imp 3935 89
all 3936
imp 3937 89
+ 2629 127
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 2621 3947
imp 3948 89
imp 3949 89
imp 255 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 2649 104
imp 3958 3959
all 3960
all 3961
imp 1115 3962
all 3963
= 718 242
imp 3965 89
all 3966
imp 3967 89
+ 247 127
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 89
imp 2593 3977
imp 3978 89
imp 3979 89
imp 255 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 2604 104
imp 3988 3989
all 3990
all 3991
ind 1115
= 17 1
imp 3282 1014
spec 1016 17 1410
spec 3995 1 3996
mp 2604 3997 1410
subst 2566 1 51 3998 2568
spec 3995 5 3996
mp 3988 4000 1410
subst 3994 51 1 3999 4001
intro 4002
intro 4003
gen 4004
gen 4005
mp 3992 3993 4006
= 17 2661
imp 4008 89
imp 2660 4009
imp 4010 89
imp 4011 89
all 4012
imp 1925 1133
all 4014
all 4015
= 301 1934
imp 4017 89
all 4018
imp 4019 89
+ 1939 112
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 4016 4029
imp 4030 89
imp 4031 89
imp 255 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 2396 2085
imp 4041 89
imp 4042 89
imp 255 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 2696
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4040 4056
imp 927 1298
all 4058
all 4059
imp 4060 1030
imp 4061 89
imp 4062 89
imp 255 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 1045 1547
all 4072
all 4073
imp 4074 1064
imp 4075 89
imp 4076 89
imp 255 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 3445
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4071 4090
all 4091
spec 1086 112 1410
spec 4092 17 4093
spec 4057 5 4094
mp 3958 4095 1410
= 17 1902
imp 4097 89
imp 4051 4098
imp 4099 89
imp 4100 89
all 4101
= 718 1934
imp 4103 89
all 4104
imp 4105 89
+ 1939 127
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 4016 4115
imp 4116 89
imp 4117 89
imp 255 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 1980 1298
all 4127
all 4128
= 301 1989
imp 4130 89
all 4131
imp 4132 89
+ 1994 112
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 4129 4142
imp 4143 89
imp 4144 89
imp 255 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 2434 2844
imp 4154 89
imp 4155 89
imp 255 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 3445
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4153 4169
spec 3475 112 3476
spec 4170 5 4171
mp 4126 4172 1410
= 112 17
= 127 1
* 17 256
= 4176 1
= 1 112
mp 4097 1410 1410
intro 4179
intro 4180
mp 4099 1410 4181
intro 4182
dne 4183
refl 17
law 4185
subst 4178 17 1902 4184 4186
= 4176 3443
= 718 2071
imp 4189 89
all 4190
imp 4191 89
+ 2076 127
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 2396 4201
imp 4202 89
imp 4203 89
imp 255 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 1330 2436
imp 4213 89
all 4214
imp 4215 89
+ 2441 385
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 89
imp 2434 4225
imp 4226 89
imp 4227 89
imp 255 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4164 3994
imp 4236 4237
imp 3081 104
imp 2503 4239
all 4240
spec 4241 5 1410
spec 4238 1 4242
= 112 386
imp 4244 89
imp 4212 4245
mp 4212 1410 1410
intro 4247
intro 4248
mp 4246 1410 4249
intro 4250
dne 4251
mp 4212 4243 4252
mp 4051 1410 1410
intro 4254
intro 4255
mp 4099 1410 4256
intro 4257
dne 4258
mp 4051 4253 4259
refl 386
law 4261
subst 4188 5 1 4260 4262
subst 4177 1902 17 4187 4263
mp 4244 1410 1410
intro 4265
intro 4266
mp 4246 1410 4267
intro 4268
dne 4269
subst 4175 386 17 4264 4270
mp 4174 1410 4271
intro 4272
gen 4273
mp 4102 4173 4274
intro 4275
dne 4276
mp 37 1410 4277
intro 4278
gen 4279
mp 4013 4096 4280
intro 4281
dne 4282
intro 4283
intro 4284
gen 4285
gen 4286
intro 4287
gen 4288
mp 3964 4007 4289
gen 4290
mp 1117 3934 4291
intro 4292
imp 4013 89
= 112 1902
imp 4295 89
imp 4051 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 719 17
s 4302
= 7 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 5
= 112 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
imp 4316 89
all 4317
= 385 268
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 266 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
all 4328
spec 501 5 1410
spec 4329 1 4330
spec 499 112 4331
= 127 3443
imp 4333 89
imp 4164 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
spec 4337 1 1410
= 127 248
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 246 4345
imp 4346 89
= 256 268
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 266 4352
imp 4353 89
= 256 1125
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 1124 4359
imp 4360 89
imp 4354 4361
imp 1198 4362
all 4363
all 4364
= 169 1203
imp 4366 89
all 4367
imp 4368 89
+ 1208 17
= 127 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4369 4375
imp 4376 89
imp 4377 89
imp 4365 4378
imp 4379 89
imp 4380 89
imp 4347 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
spec 4049 17 1410
* 51 17
s 4388
= 224 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 51
= 112 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
* 280 127
s 4403
= 279 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 277
= 385 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 882 4417
imp 1045 4418
all 4419
all 4420
imp 4421 4317
imp 4422 89
imp 4423 89
imp 4402 4424
imp 4425 89
spec 4384 5 1410
mp 4402 1410 1410
= 301 1921
imp 4429 89
all 4430
imp 4431 89
= 7 545
imp 4433 89
all 4434
imp 4435 89
* 1 545
+ 4437 5
= 256 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
s 300
* 4446 385
s 4447
= 1120 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 1118
= 256 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4445 4461
imp 4432 4462
* 280 256
s 4464
= 1285 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 1283
= 679 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
imp 688 4478
imp 1980 4479
all 4480
spec 4481 5 1410
spec 4463 1 4482
= 1617 1889
imp 4484 89
all 4485
imp 4486 89
= 301 276
imp 4488 89
all 4489
imp 4490 89
+ 276 1
= 4492 5
imp 4493 89
all 4494
imp 4495 89
imp 4496 1425
imp 4491 4497
spec 1434 256 1435
spec 4498 923 4499
mp 1045 4500 1410
spec 102 256 1410
mp 4487 4501 4502
mp 2618 4483 4503
mp 882 4504 1410
intro 4505
intro 4506
gen 4507
gen 4508
mp 4421 1410 4509
mp 4316 4510 1410
intro 4511
mp 4423 4428 4512
intro 4513
mp 4426 4427 4514
intro 4515
mp 4386 4387 4516
intro 4517
mp 4051 1410 4518
* 2622 17
s 4520
= 973 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 971
= 112 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
= 718 4521
imp 4535 89
all 4536
imp 4537 89
+ 4526 127
= 112 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
* 1932 112
s 4547
= 1330 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 385
= 127 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
= 7 4548
imp 4562 89
all 4563
imp 4564 89
+ 4553 5
= 127 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 4175
imp 4561 4574
* 1987 127
s 4576
= 169 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 17
= 385 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
= 7 4577
imp 4591 89
all 4592
imp 4593 89
+ 4582 5
= 385 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 104
imp 4590 4603
all 4604
= 169 545
imp 4606 89
all 4607
imp 4608 89
+ 4437 17
= 256 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4445 104
imp 4617 4618
all 4619
all 4620
= 679 623
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 621 4626
imp 4627 89
= 679 772
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 771 4633
imp 4634 89
imp 4635 104
imp 4628 4636
all 4637
all 4638
all 4639
spec 785 17 1410
spec 4640 5 4641
spec 4621 302 4642
spec 4605 112 4643
spec 4575 1902 4644
mp 4546 4645 1410
= 1330 719
imp 4647 89
all 4648
imp 4649 89
= 1566 923
imp 4651 89
all 4652
imp 4653 89
* 923 112
s 4655
= 7 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 5
= 127 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
= 895 4548
imp 4670 89
all 4671
imp 4672 89
+ 4553 893
= 127 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4669 4681
imp 4654 4682
imp 2618 4418
all 4684
spec 4685 127 1410
spec 4683 1 4686
spec 92 302 1410
mp 4650 4687 4688
mp 4316 4689 1410
mp 4534 4646 4690
mp 4295 4519 4691
intro 4692
mp 4298 4340 4693
intro 4694
mp 4339 1410 4695
intro 4696
gen 4697
mp 4318 4332 4698
intro 4699
dne 4700
intro 4701
mp 1029 1410 1410
intro 4703
intro 4704
mp 1031 1410 4705
intro 4706
dne 4707
mp 1029 4702 4708
intro 4709
mp 930 1410 1410
intro 4711
intro 4712
mp 1031 1410 4713
intro 4714
dne 4715
mp 930 4710 4716
intro 4717
mp 1032 1410 1410
intro 4719
intro 4720
mp 1034 1410 4721
intro 4722
dne 4723
mp 1032 4718 4724
intro 4725
mp 255 1410 1410
intro 4727
intro 4728
mp 1034 1410 4729
intro 4730
dne 4731
mp 255 4726 4732
intro 4733
mp 1035 4734 1410
mp 4301 1410 4735
intro 4736
gen 4737
mp 1037 1410 4738
intro 4739
dne 4740
mp 4294 1410 4741
intro 4742
gen 4743
mp 1040 1410 4744
intro 4745
dne 4746
intro 4747
gen 4748
gen 4749
gen 4750
mp 1087 4293 4751
intro 4752
= 5 51
= 17 51
= 718 4389
imp 4756 89
all 4757
imp 4758 89
+ 4394 127
= 112 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
= 7 4389
imp 4768 89
all 4769
imp 4770 89
+ 4394 5
= 112 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
= 112 1
imp 4779 4780
imp 4767 4781
* 51 112
s 4783
= 169 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 17
= 127 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
= 7 4784
imp 4798 89
all 4799
imp 4800 89
+ 4789 5
= 127 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
imp 4809 104
imp 4797 4810
all 4811
= 256 623
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 621 4817
imp 4818 89
= 256 772
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 771 4824
imp 4825 89
imp 4826 104
imp 4819 4827
all 4828
all 4829
all 4830
spec 785 5 1410
spec 4831 1 4832
spec 783 0 4833
spec 4812 17 4834
spec 4782 51 4835
mp 1001 4836 1410
mp 255 4837 1410
intro 4838
mp 1001 1410 1410
intro 4840
intro 4841
mp 1003 1410 4842
intro 4843
dne 4844
mp 1001 4839 4845
intro 4846
mp 989 1410 1410
intro 4848
intro 4849
mp 1003 1410 4850
intro 4851
dne 4852
mp 989 4847 4853
intro 4854
mp 1004 1410 1410
intro 4856
intro 4857
mp 1006 1410 4858
intro 4859
dne 4860
mp 1004 4855 4861
intro 4862
mp 1006 1410 4729
intro 4864
dne 4865
mp 255 4863 4866
intro 4867
mp 1007 4868 1410
mp 4755 1410 4869
intro 4870
gen 4871
mp 1009 1410 4872
intro 4873
dne 4874
mp 4754 1410 4875
intro 4876
gen 4877
mp 1012 1410 4878
intro 4879
dne 4880
intro 4881
gen 4882
gen 4883
mp 1017 4753 4884
intro 4885
imp 1041 89
all 4887
imp 4888 89
imp 968 4889
all 4890
imp 1013 89
all 4892
imp 4893 89
ind 968
spec 4892 51 1410
mp 416 4896 1794
intro 4897
mp 4894 4895 4898
imp 2649 89
all 4900
imp 4901 89
* 1 17
spec 4900 4903 1410
* 112 256
s 4905
+ 4906 1
= 4907 2624
imp 4908 89
all 4909
imp 4910 89
+ 2629 4905
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 2621 4920
imp 4921 89
imp 4922 89
imp 255 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 1075 4931
* 112 679
s 4933
+ 4934 1
= 4935 936
imp 4936 89
all 4937
imp 4938 89
+ 941 4933
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 2672 4948
imp 4949 89
imp 4950 89
imp 255 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 1147 4959
all 4960
spec 964 17 1410
spec 4961 5 4962
spec 4932 1 4963
mp 922 4964 1410
mp 961 4904 4965
intro 4966
mp 4902 1410 4967
intro 4968
gen 4969
mp 967 1410 4970
intro 4971
dne 4972
intro 4973
gen 4974
mp 4891 4899 4975
gen 4976
mp 970 4886 4977
intro 4978
* 127 256
s 4980
+ 4981 1
= 4982 2624
imp 4983 89
all 4984
imp 4985 89
+ 2629 4980
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 89
imp 2621 4995
imp 4996 89
imp 4997 89
imp 255 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
* 385 679
s 5007
+ 5008 1
= 5009 1934
imp 5010 89
all 5011
imp 5012 89
+ 1939 5007
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5013 5019
imp 5020 89
imp 5021 89
imp 4016 5022
imp 5023 89
imp 5024 89
imp 255 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 7 542
imp 5034 89
all 5035
imp 5036 89
* 1 542
+ 5038 5
= 256 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
imp 5046 275
imp 1925 5047
all 5048
all 5049
imp 5050 89
imp 5021 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 688 275
imp 1980 5059
all 5060
all 5061
imp 5062 89
imp 4141 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
* 17 127
= 858 827
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 825 5077
imp 5078 89
imp 5079 275
imp 260 5080
all 5081
all 5082
imp 5083 89
imp 317 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
all 5092
all 5093
spec 850 5 1410
spec 5094 1 5095
spec 848 300 5096
spec 5071 5072 5097
* 256 276
s 5099
+ 5100 1
= 5101 1989
imp 5102 89
all 5103
imp 5104 89
+ 1994 5099
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5105 5111
imp 5112 89
imp 5113 89
imp 4129 5114
imp 5115 89
imp 5116 89
imp 255 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 2031 1547
all 5126
all 5127
* 679 858
s 5129
+ 5130 1
= 5131 2037
imp 5132 89
all 5133
imp 5134 89
+ 2042 5129
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 5128 5144
imp 5145 89
imp 5146 89
imp 255 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
= 112 248
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 246 5160
imp 5161 89
= 385 1290
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 1289 5167
imp 5168 89
imp 4325 5169
imp 1980 5170
all 5171
all 5172
= 112 5106
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5105 5178
imp 5179 89
imp 5180 89
imp 5173 5181
imp 5182 89
imp 5183 89
imp 5162 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
spec 5153 5 1410
spec 5187 1 1410
= 224 4784
imp 5192 89
all 5193
imp 5194 89
+ 4789 51
= 127 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
= 229 923
imp 5204 89
all 5205
imp 5206 89
= 229 1889
imp 5208 89
all 5209
imp 5210 89
* 51 127
s 5212
= 7 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 5
= 385 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 4779
imp 5211 5227
spec 5049 0 1410
spec 5228 51 5229
spec 421 385 1410
mp 5207 5230 5231
mp 5203 5232 1410
mp 255 1410 5233
= 5 679
imp 5235 89
* 280 385
s 5237
= 1120 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 1118
= 256 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
+ 280 1
= 5252 1921
imp 5253 89
all 5254
imp 5255 89
+ 4446 1
= 5257 1976
imp 5258 89
all 5259
imp 5260 89
* 4446 256
s 5262
= 7 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 5
= 679 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
* 4446 127
s 5277
= 7 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 5
= 385 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5276 5291
imp 5261 5292
* 1 276
imp 834 5046
imp 2031 5295
all 5296
spec 5297 6 1410
spec 5293 5294 5298
= 5257 6
imp 5300 89
all 5301
imp 5302 89
imp 1425 5303
spec 175 6 1410
spec 5304 679 5305
mp 1198 5306 1410
mp 5256 5299 5307
= 301 858
imp 5309 89
all 5310
imp 5311 89
* 300 256
s 5313
= 7 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 5
= 679 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
= 1285 5263
imp 5328 89
all 5329
imp 5330 89
+ 5268 1283
= 679 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5331 5337
imp 5338 89
imp 5327 5339
imp 5312 5340
* 280 679
s 5342
= 1534 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 1532
= 276 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 834 5356
imp 2431 5357
all 5358
spec 5359 5 1410
spec 5341 1 5360
mp 1198 5361 1410
all 5297
imp 2114 868
all 5364
all 5365
= 301 1976
imp 5367 89
all 5368
imp 5369 89
imp 779 5327
imp 5370 5371
imp 5366 5372
s 1623
= 169 5374
imp 5375 89
all 5376
imp 5377 89
* 168 858
s 5379
= 7 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 5
= 1282 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
imp 5393 834
imp 5378 5394
all 5395
all 5396
imp 5046 834
imp 2031 5398
imp 5397 5399
all 5400
* 168 1282
s 5402
= 7 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 5
= 1531 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 867
imp 672 5417
all 5418
all 5419
imp 688 867
imp 875 5421
imp 5420 5422
all 5423
all 5424
* 168 1531
s 5426
= 7 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 5
= 1623 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
= 1282 681
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 678 5445
imp 5446 89
imp 5440 5447
imp 672 5448
all 5449
all 5450
= 276 798
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 796 5456
imp 5457 89
imp 5458 5393
imp 875 5459
imp 5451 5460
all 5461
all 5462
all 5463
* 168 1623
s 5465
= 7 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 5
= 2115 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
imp 5479 688
imp 672 5480
all 5481
all 5482
imp 882 5416
imp 875 5484
imp 5483 5485
all 5486
all 5487
all 5488
all 5489
= 2187 860
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 857 5495
imp 5496 89
imp 5497 688
imp 672 5498
all 5499
all 5500
= 1623 681
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 678 5506
imp 5507 89
imp 882 5508
imp 875 5509
imp 5501 5510
all 5511
all 5512
all 5513
all 5514
all 5515
spec 891 385 1410
spec 5516 127 5517
spec 5490 112 5518
spec 5464 17 5519
spec 5425 1889 5520
spec 5401 5 5521
spec 5373 1 5522
mp 5363 5523 1410
mp 1925 5524 1410
mp 275 5525 1410
mp 5046 5362 5526
mp 5251 5308 5527
intro 5528
= 25 276
imp 5530 89
all 5531
imp 5532 89
imp 3994 89
imp 5534 1425
imp 121 5535
spec 210 5 1410
spec 5536 679 5537
= 301 6
imp 5539 89
all 5540
imp 5541 89
imp 5542 121
spec 445 5 1410
spec 5543 679 5544
mp 1925 5545 1410
mp 5533 5538 5546
mp 5236 5547 1410
mp 1198 5529 5548
mp 1132 1410 5549
intro 5550
* 17 1282
s 5552
+ 5553 1
s 6
* 5555 127
s 5556
= 5554 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 5552
= 385 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
subst 2708 5 679 1410 2716
* 2135 127
s 5572
= 1285 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 1283
= 385 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
* 1921 112
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 127 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
= 1890 5588
imp 5602 89
all 5603
imp 5604 89
+ 5593 679
= 127 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
+ 1921 1
* 1976 127
s 5615
= 5614 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 276
= 385 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 7 5616
imp 5630 89
all 5631
imp 5632 89
+ 5621 5
= 385 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
= 679 1
imp 5641 5642
imp 5629 5643
* 2027 385
s 5645
= 169 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 17
= 256 5652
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
= 256 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 104
imp 5659 5672
all 5673
= 169 5314
imp 5675 89
all 5676
imp 5677 89
+ 5319 17
= 679 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
imp 5327 104
imp 5686 5687
all 5688
all 5689
= 276 623
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 621 5695
imp 5696 89
= 276 772
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 771 5702
imp 5703 89
imp 5704 104
imp 5697 5705
all 5706
all 5707
all 5708
spec 785 112 1410
spec 5709 17 5710
spec 5690 679 5711
spec 5674 256 5712
spec 5644 1 5713
* 1921 385
s 5715
= 1890 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 679
= 256 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
= 5614 1921
imp 5730 89
all 5731
imp 5732 89
+ 1976 1
= 5734 1976
imp 5735 89
all 5736
imp 5737 89
* 1976 256
s 5739
= 7 5740
imp 5741 89
all 5742
imp 5743 89
* 1 5740
+ 5745 5
= 679 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5744 5751
imp 5752 89
imp 5753 5641
imp 5738 5754
spec 5297 679 1410
spec 5755 256 5756
spec 92 1889 1410
mp 5733 5757 5758
mp 5729 5759 1410
mp 5613 5714 5760
= 169 586
imp 5762 89
all 5763
imp 5764 89
* 1 586
+ 5766 17
= 385 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
subst 5774 5 679 1410 1410
mp 5601 5761 5775
subst 5586 256 1 5776 1410
subst 5570 679 5 5571 5777
mp 1132 1410 5778
intro 5779
mp 5236 5551 5780
intro 5781
dne 5782
intro 5783
intro 5784
gen 5785
gen 5786
mp 4016 1410 5787
mp 5021 5788 1410
intro 5789
mp 5024 5234 5790
intro 5791
mp 5027 5191 5792
intro 5793
mp 5189 5190 5794
intro 5795
intro 5796
mp 5050 1410 1410
intro 5798
intro 5799
mp 5052 1410 5800
intro 5801
dne 5802
mp 5050 5797 5803
intro 5804
mp 5021 1410 1410
intro 5806
intro 5807
mp 5052 1410 5808
intro 5809
dne 5810
mp 5021 5805 5811
intro 5812
mp 5053 5813 1410
mp 5155 1410 5814
intro 5815
gen 5816
mp 5055 1410 5817
intro 5818
dne 5819
mp 5125 1410 5820
intro 5821
gen 5822
mp 5058 5098 5823
intro 5824
dne 5825
intro 5826
mp 317 1410 1410
intro 5828
intro 5829
mp 912 1410 5830
intro 5831
dne 5832
mp 317 5827 5833
intro 5834
mp 911 1410 1410
intro 5836
intro 5837
mp 912 1410 5838
intro 5839
dne 5840
mp 911 5835 5841
intro 5842
mp 913 1410 1410
intro 5844
intro 5845
mp 915 1410 5846
intro 5847
dne 5848
mp 913 5843 5849
intro 5850
mp 915 1410 4729
intro 5852
dne 5853
mp 255 5851 5854
intro 5855
mp 916 5856 1410
mp 5033 1410 5857
intro 5858
gen 5859
mp 918 1410 5860
intro 5861
dne 5862
mp 5006 1410 5863
intro 5864
gen 5865
mp 921 1410 5866
intro 5867
dne 5868
intro 5869
gen 5870
gen 5871
gen 5872
mp 965 4979 5873
intro 5874
* 300 679
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 276 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 89
all 5891
imp 867 89
all 5893
imp 5894 89
= 1282 268
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 266 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
all 5905
spec 501 256 1410
spec 5906 385 5907
spec 5895 5 5908
= 169 5877
imp 5910 89
all 5911
imp 5912 89
+ 5882 17
= 276 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
* 302 276
s 5922
= 7 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 5
= 858 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
* 302 256
s 5937
= 169 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 17
= 679 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
= 7 5938
imp 5952 89
all 5953
imp 5954 89
+ 5943 5
= 679 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
imp 5963 104
imp 5951 5964
* 719 679
s 5966
= 169 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 17
= 276 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 7 5967
imp 5981 89
all 5982
imp 5983 89
+ 5972 5
= 276 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 104
imp 5980 5993
all 5994
* 300 276
s 5996
= 169 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 17
= 858 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
= 7 5997
imp 6011 89
all 6012
imp 6013 89
+ 6002 5
= 858 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 104
imp 6010 6023
all 6024
all 6025
= 1282 623
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 621 6031
imp 6032 89
= 1282 772
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 771 6038
imp 6039 89
imp 6040 104
imp 6033 6041
all 6042
all 6043
all 6044
spec 785 385 1410
spec 6045 127 6046
spec 6026 17 6047
spec 5995 1 6048
spec 5965 5 6049
= 718 385
imp 6051 89
all 6052
imp 6053 89
imp 5936 5963
imp 6054 6055
imp 260 5394
all 6057
spec 6058 17 1410
spec 6056 1 6059
mp 1421 6060 1410
mp 5890 6061 1410
mp 4445 6050 6062
mp 4617 6063 1410
subst 5936 1 5 6064 1410
mp 5921 1410 6065
intro 6066
gen 6067
mp 5892 5909 6068
intro 6069
dne 6070
intro 6071
intro 6072
intro 6073
gen 6074
gen 6075
gen 6076
gen 6077
gen 6078
gen 6079
gen 6080
mp 892 5875 6081
intro 6082
imp 529 450
imp 365 6084
all 6085
+ 385 17
+ 6087 1
= 6088 5
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 89
imp 365 6096
imp 6097 89
imp 6098 89
all 6099
+ 256 112
+ 6101 1
= 6102 5
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 453 6107
imp 6108 89
imp 6109 89
imp 365 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
spec 463 113 1410
spec 6115 5 6116
imp 867 275
imp 1045 6118
all 6119
all 6120
imp 6121 89
imp 1099 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 834 805
imp 260 6131
all 6132
all 6133
imp 6134 89
all 6135
= 1273 5
imp 6137 89
all 6138
imp 6139 89
imp 1329 450
imp 365 6141
all 6142
= 1523 5
imp 6144 89
all 6145
imp 6146 89
imp 867 805
imp 1045 6148
all 6149
all 6150
imp 6151 89
all 6152
imp 6153 89
imp 6147 6154
imp 6143 6155
imp 365 6156
= 1617 5
imp 6158 89
all 6159
imp 6160 89
imp 5393 805
imp 672 6162
all 6163
all 6164
imp 6165 89
all 6166
imp 6167 89
imp 6161 6168
imp 453 6169
imp 365 6170
all 6171
= 1531 681
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 678 6177
imp 6178 89
imp 6179 805
imp 672 6180
all 6181
all 6182
imp 6183 89
all 6184
imp 6185 89
imp 4496 6186
imp 453 6187
imp 365 6188
all 6189
all 6190
spec 818 127 1410
spec 6191 112 6192
spec 6172 17 6193
spec 6157 1 6194
mp 365 6195 1410
mp 6086 6196 1410
= 1273 6087
imp 6198 89
all 6199
imp 6200 89
= 1523 6101
imp 6202 89
all 6203
imp 6204 89
imp 6106 6147
imp 6205 6206
= 1617 17
imp 6208 89
all 6209
imp 6210 89
imp 108 6161
imp 6211 6212
all 6213
spec 125 127 1410
spec 6214 3724 6215
spec 6207 1 6216
= 3724 3724
spec 6199 5 1410
refl 3724
law 6220
mp 6218 6219 6221
intro 6222
mp 6201 6217 6223
mp 6092 6224 1410
mp 6140 6197 6225
= 1330 1203
imp 6227 89
all 6228
imp 6229 89
+ 1208 385
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 5393 275
imp 1198 6239
all 6240
all 6241
imp 6242 89
imp 6238 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
* 719 112
s 6252
= 718 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 127
= 5 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
= 127 5039
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 5037 6271
imp 6272 89
= 112 5039
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 5037 6278
imp 6279 89
imp 6273 6280
imp 1045 6281
all 6282
all 6283
imp 6284 89
imp 6266 6285
imp 6286 89
imp 6287 89
all 6288
imp 1329 577
imp 365 6290
all 6291
imp 1565 658
imp 365 6293
all 6294
* 923 127
s 6296
= 169 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 17
= 5 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
= 385 681
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 678 6315
imp 6316 89
imp 6317 695
imp 1198 6318
all 6319
all 6320
imp 6321 89
imp 6310 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 333 6327
imp 6295 6328
imp 654 6329
imp 333 533
imp 365 6331
all 6332
= 5 4610
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 4609 6338
imp 6339 89
= 256 827
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 825 6345
imp 6346 89
= 112 827
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 825 6352
imp 6353 89
imp 6347 6354
imp 672 6355
all 6356
all 6357
imp 6358 89
imp 6340 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 529 6364
imp 6333 6365
imp 525 6366
all 6367
spec 711 1 1410
spec 710 5 6369
spec 6368 112 6370
spec 6330 17 6371
mp 233 6372 1410
mp 6292 6373 1410
= 6102 17
imp 6375 89
all 6376
imp 6377 89
= 113 6101
imp 6379 89
all 6380
imp 6381 89
+ 679 127
= 128 6383
imp 6384 89
all 6385
imp 6386 89
+ 6383 1
= 6388 5
imp 6389 89
all 6390
imp 6391 89
imp 6392 790
imp 6387 6393
= 1273 17
imp 6395 89
all 6396
imp 6397 89
imp 108 6140
imp 6398 6399
all 6400
spec 125 17 1410
spec 6401 6087 6402
spec 6394 5 6403
+ 17 385
= 6405 6087
spec 6380 385 1410
spec 3672 385 3673
mp 6406 6407 6408
intro 6409
mp 6382 6404 6410
mp 6378 6411 1410
mp 117 6374 6412
= 1566 2071
imp 6414 89
all 6415
imp 6416 89
+ 2076 256
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 5416 275
imp 2066 6426
all 6427
all 6428
imp 6429 89
imp 6425 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
spec 6436 1 1410
imp 867 6280
imp 1045 6440
all 6441
all 6442
imp 6443 89
imp 6266 6444
imp 6445 89
spec 6246 17 1410
mp 6266 1410 1410
= 385 5320
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 5318 6453
imp 6454 89
= 127 5320
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 5318 6460
imp 6461 89
imp 6455 6462
imp 4491 6463
= 385 827
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 825 6469
imp 6470 89
imp 6347 6471
imp 2066 6472
all 6473
spec 6474 5 1410
spec 6464 1 6475
mp 1045 6476 1410
* 300 858
s 6478
= 7 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 5
= 1282 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 6455
imp 4491 6493
imp 5416 6347
imp 2066 6495
all 6496
spec 6497 5 1410
spec 6494 1 6498
mp 1045 6499 1410
mp 867 6500 1410
mp 6273 6477 6501
intro 6502
intro 6503
gen 6504
gen 6505
mp 6443 6448 6506
intro 6507
mp 6446 6447 6508
intro 6509
mp 6248 6439 6510
intro 6511
intro 6512
mp 6284 1410 1410
intro 6514
intro 6515
mp 6286 1410 6516
intro 6517
dne 6518
mp 6284 6513 6519
intro 6520
intro 6448
intro 6522
mp 6286 1410 6523
intro 6524
dne 6525
mp 6266 6521 6526
intro 6527
mp 6287 6528 1410
mp 6438 1410 6529
intro 6530
gen 6531
mp 6289 6413 6532
intro 6533
dne 6534
mp 6251 1410 6535
intro 6536
gen 6537
mp 6136 6226 6538
intro 6539
dne 6540
intro 6541
mp 6092 1410 1410
intro 6543
intro 6544
mp 6094 1410 6545
intro 6546
dne 6547
mp 6092 6542 6548
intro 6549
mp 6086 1410 1410
intro 6551
intro 6552
mp 6094 1410 6553
intro 6554
dne 6555
mp 6086 6550 6556
intro 6557
mp 6095 1410 1410
intro 6559
intro 6560
mp 6097 1410 6561
intro 6562
dne 6563
mp 6095 6558 6564
intro 6565
mp 365 1410 1410
intro 6567
intro 6568
mp 6097 1410 6569
intro 6570
dne 6571
mp 365 6566 6572
intro 6573
mp 6098 6574 1410
mp 6130 1410 6575
intro 6576
gen 6577
mp 6100 6117 6578
intro 6579
dne 6580
gen 6581
gen 6582
gen 6583
gen 6584
mp 851 6083 6585
intro 6586
= 169 127
imp 6588 89
all 6589
imp 6590 89
imp 834 6280
imp 6591 6592
all 6593
all 6594
imp 6595 89
all 6596
imp 6597 89
imp 333 6598
all 6599
= 25 17
imp 6601 89
all 6602
imp 6603 89
spec 6599 5 1410
spec 92 5 1410
mp 6604 6605 6606
intro 6607
= 169 302
imp 6609 89
all 6610
imp 6611 89
imp 6612 6592
all 6613
all 6614
imp 6615 89
all 6616
imp 6617 89
imp 584 6618
imp 6599 6619
all 6620
= 2 17
imp 6622 89
all 6623
imp 6624 89
imp 384 806
all 6626
all 6627
imp 6628 89
all 6629
imp 6630 89
imp 6625 6631
ind 6599
= 0 268
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 266 6638
imp 6639 89
imp 5046 6640
imp 384 6641
all 6642
all 6643
spec 6629 0 1410
= 301 0
imp 6646 89
all 6647
imp 6648 89
imp 97 1425
imp 6649 6650
spec 1434 0 1435
spec 6651 5 6652
mp 384 6653 1410
spec 97 5 1410
mp 6625 6654 6655
mp 1416 1417 6656
intro 6657
dne 6658
intro 6659
intro 6660
gen 6661
gen 6662
mp 6644 6645 6663
intro 6664
intro 6665
mp 6632 6633 6666
mp 333 1410 1410
= 169 719
imp 6669 89
all 6670
imp 6671 89
imp 867 695
imp 6672 6673
all 6674
all 6675
imp 6676 89
all 6677
imp 6678 89
imp 5327 89
all 6680
imp 834 89
all 6682
imp 6683 89
= 858 268
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 266 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
all 6694
spec 501 385 1410
spec 6695 127 6696
spec 6684 5 6697
imp 5393 6354
imp 927 6699
all 6700
all 6701
imp 6702 89
all 6703
imp 6704 89
* 302 385
s 6706
= 169 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 17
= 5 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6471 6354
imp 260 6721
all 6722
all 6723
imp 6724 89
imp 6720 6725
imp 6726 89
imp 6727 89
all 6728
= 59 256
imp 6730 89
all 6731
imp 6732 89
imp 1329 6733
imp 365 6734
all 6735
* 719 256
s 6737
= 169 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 17
= 5 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
= 256 860
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 857 6756
imp 6757 89
= 112 860
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 857 6763
imp 6764 89
imp 6758 6765
imp 1045 6766
all 6767
all 6768
imp 6769 89
imp 6751 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 1329 6775
imp 6736 6776
imp 1259 6777
= 59 679
imp 6779 89
all 6780
imp 6781 89
imp 333 6782
imp 365 6783
all 6784
= 5 5914
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 5913 6790
imp 6791 89
= 679 5386
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 5384 6797
imp 6798 89
= 112 5386
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 5384 6804
imp 6805 89
imp 6799 6806
imp 672 6807
all 6808
all 6809
imp 6810 89
imp 6792 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 1565 6816
imp 6785 6817
imp 1967 6818
all 6819
= 276 681
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 678 6825
imp 6826 89
imp 6827 695
imp 672 6828
all 6829
all 6830
imp 6831 89
imp 668 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 333 6837
imp 661 6838
imp 654 6839
all 6840
all 6841
spec 711 5 1410
spec 6842 112 6843
spec 6820 17 6844
spec 6778 1 6845
mp 525 6846 1410
= 8 679
imp 6848 89
all 6849
imp 6850 89
imp 6851 6733
imp 365 6852
spec 6853 1 1410
mp 365 6854 1410
= 128 256
imp 6856 89
all 6857
imp 6858 89
= 25 385
imp 6860 89
all 6861
imp 6862 89
imp 6140 108
imp 6863 6864
spec 125 1 1410
spec 124 112 6866
spec 6865 385 6867
mp 529 6868 1410
mp 6859 6869 1410
mp 1565 6855 6870
intro 6871
intro 6872
gen 6873
mp 536 6847 6874
= 1617 127
imp 6876 89
all 6877
imp 6878 89
imp 4496 108
imp 5533 6880
spec 124 256 6866
spec 6881 112 6882
* 302 679
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 276 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
= 8 276
imp 6899 89
all 6900
imp 6901 89
imp 6898 6902
= 8 858
imp 6904 89
all 6905
imp 6906 89
imp 867 6907
all 6908
= 8 1282
imp 6910 89
all 6911
imp 6912 89
imp 5902 6913
all 6914
all 6915
spec 716 256 1410
spec 6916 385 6917
spec 6909 17 6918
spec 6903 1 6919
mp 5327 6920 1410
mp 6851 6883 6921
mp 6879 6922 1410
mp 529 6875 6923
imp 5416 6765
imp 2618 6925
all 6926
all 6927
imp 6928 89
all 6929
imp 6930 89
spec 6929 1 1410
= 5 385
imp 6933 89
= 301 679
imp 6935 89
all 6936
imp 6937 89
= 256 6015
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6014 6943
imp 6944 89
= 127 6015
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6014 6950
imp 6951 89
imp 6945 6952
imp 6938 6953
= 385 5386
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 5384 6959
imp 6960 89
imp 6799 6961
imp 1198 6962
all 6963
spec 6964 5 1410
spec 6954 1 6965
mp 260 6966 1410
* 300 1282
s 6968
= 7 6969
imp 6970 89
all 6971
imp 6972 89
* 1 6969
+ 6974 5
= 1531 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6973 6980
imp 6981 89
imp 6982 6945
imp 6938 6983
imp 5440 6799
imp 1198 6985
all 6986
spec 6987 5 1410
spec 6984 1 6988
mp 260 6989 1410
mp 5393 6990 1410
mp 6471 6967 6991
intro 6992
= 25 256
imp 6994 89
all 6995
imp 6996 89
spec 5536 385 5537
spec 5543 385 5544
mp 927 6999 1410
mp 6997 6998 7000
mp 6934 7001 1410
mp 260 6993 7002
mp 6354 1410 7003
intro 7004
* 6 276
s 7006
= 169 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 17
= 127 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
subst 2708 5 385 1410 2716
* 923 858
s 7022
= 7 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 5
= 1282 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
* 1889 276
s 7037
= 7 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 5
= 127 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
= 718 7023
imp 7052 89
all 7053
imp 7054 89
+ 7028 127
= 1282 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
* 1889 1282
s 7064
= 1330 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 385
= 1531 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 7 7065
imp 7079 89
all 7080
imp 7081 89
+ 7070 5
= 1531 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
imp 7090 4175
imp 7078 7091
* 1921 1531
s 7093
= 169 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 17
= 1623 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
= 7 7094
imp 7108 89
all 7109
imp 7110 89
+ 7099 5
= 1623 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 104
imp 7107 7120
all 7121
* 300 1623
s 7123
= 169 7124
imp 7125 89
all 7126
imp 7127 89
* 1 7124
+ 7129 17
= 2115 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7128 7135
imp 7136 89
= 7 7124
imp 7138 89
all 7139
imp 7140 89
+ 7129 5
= 2115 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 104
imp 7137 7150
all 7151
all 7152
= 2187 623
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 621 7158
imp 7159 89
= 2187 772
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 771 7165
imp 7166 89
imp 7167 104
imp 7160 7168
all 7169
all 7170
all 7171
spec 785 858 1410
spec 7172 276 7173
spec 7153 385 7174
spec 7122 112 7175
spec 7092 1 7176
mp 7063 7177 1410
mp 7036 7178 1410
subst 7051 112 1 7179 1410
intro 7180
* 6 1282
s 7182
= 169 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 17
= 1531 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
= 1 256
refl 385
law 7198
subst 7197 385 5 7021 7199
subst 7196 5 385 7200 1410
mp 7036 7181 7201
subst 7020 385 5 7021 7202
mp 6354 1410 7203
intro 7204
mp 6934 7005 7205
intro 7206
dne 7207
intro 7208
intro 7209
gen 7210
gen 7211
mp 6702 6932 7212
intro 7213
intro 7214
mp 6724 1410 1410
intro 7216
intro 7217
mp 6726 1410 7218
intro 7219
dne 7220
mp 6724 7215 7221
intro 7222
mp 6720 1410 1410
intro 7224
intro 7225
mp 6726 1410 7226
intro 7227
dne 7228
mp 6720 7223 7229
intro 7230
mp 6727 7231 1410
mp 6931 1410 7232
intro 7233
gen 7234
mp 6729 6924 7235
intro 7236
dne 7237
mp 6705 1410 7238
intro 7239
gen 7240
mp 6681 6698 7241
intro 7242
dne 7243
mp 6679 1410 7244
intro 7245
gen 7246
mp 6597 6668 7247
intro 7248
dne 7249
intro 7250
= 25 168
imp 7252 89
all 7253
imp 7254 89
imp 186 108
imp 7255 7256
spec 124 193 6866
spec 7257 17 7258
spec 102 1 1410
mp 102 7259 7260
mp 584 7261 1410
mp 333 7251 7262
intro 7263
intro 7264
gen 7265
mp 6621 6667 7266
mp 6600 6608 7267
intro 7268
intro 7269
intro 7270
gen 7271
gen 7272
gen 7273
gen 7274
mp 819 6587 7275
intro 7276
+ 631 5
= 7278 385
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 771 7283
imp 7284 89
+ 631 17
= 7286 385
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 621 7291
imp 7292 89
= 301 6707
imp 7294 89
all 7295
imp 7296 89
* 6707 1
+ 7298 112
= 7299 256
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
= 7 6707
imp 7307 89
all 7308
imp 7309 89
+ 7298 5
= 7311 256
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7310 7316
imp 7317 89
imp 7318 3994
imp 7306 7319
* 6738 1
+ 7321 17
= 7322 679
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 6742 7327
imp 7328 89
= 7 6738
imp 7330 89
all 7331
imp 7332 89
+ 7321 5
= 7334 679
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 104
imp 7329 7342
all 7343
= 742 276
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 741 7349
imp 7350 89
= 470 276
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 468 7356
imp 7357 89
imp 7358 104
imp 7351 7359
all 7360
all 7361
spec 761 127 1410
spec 7362 261 7363
spec 7344 5 7364
spec 7320 1 7365
+ 6712 5
= 256 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7310 7372
imp 7373 89
imp 7374 7318
* 674 1
+ 7376 5
= 7377 679
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 678 7382
imp 7383 89
imp 688 7384
all 7385
= 276 268
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 266 7391
imp 7392 89
= 484 276
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 266 7398
imp 7399 89
imp 7393 7400
all 7401
all 7402
spec 766 127 1410
spec 7403 112 7404
spec 7386 17 7405
spec 7375 5 7406
mp 630 7407 1410
mp 7293 7366 7408
spec 7375 1 7406
mp 779 7410 1410
mp 7285 7409 7411
intro 7412
intro 7413
gen 7414
gen 7415
gen 7416
gen 7417
gen 7418
mp 786 7277 7419
intro 7420
mp 266 1410 1410
intro 7422
intro 7423
mp 274 1410 7424
intro 7425
dne 7426
mp 266 1410 7427
mp 272 1410 1410
intro 7429
intro 7430
mp 274 1410 7431
intro 7432
dne 7433
spec 7288 1 1410
* 589 5
+ 7436 17
= 7437 1
= 1 385
refl 127
law 7440
subst 7439 127 268 1410 7441
= 7437 42
= 631 622
spec 66 262 1410
spec 7444 1 7445
refl 484
law 7447
subst 7443 483 267 7446 7448
subst 7438 268 127 7442 7449
mp 485 7435 7450
intro 7451
mp 7290 1410 7452
intro 7453
gen 7454
mp 271 7434 7455
intro 7456
dne 7457
mp 488 7428 7458
intro 7459
intro 7460
gen 7461
gen 7462
gen 7463
gen 7464
mp 767 7421 7465
intro 7466
imp 728 89
all 7468
+ 303 17
= 724 7470
+ 1 127
= 7472 3671
= 127 112
imp 7473 7474
= 3650 13
= 385 5
imp 7476 7477
all 7478
spec 46 112 1410
spec 7479 17 7480
spec 7475 303 7481
+ 4302 127
= 7483 1
= 256 1
* 719 1
+ 7486 112
+ 4302 112
= 7487 7488
imp 333 3994
imp 121 7490
spec 214 5 1410
spec 7491 1 7492
= 301 719
imp 7494 89
all 7495
imp 7496 89
= 718 923
imp 7498 89
all 7499
imp 7500 89
+ 1049 112
= 7502 256
+ 7486 127
= 7504 256
imp 7505 204
imp 7503 7506
imp 7501 7507
= 1330 1889
imp 7509 89
all 7510
imp 7511 89
+ 1202 127
= 7513 679
* 923 1
+ 7515 385
= 7516 679
imp 7517 204
imp 7514 7518
imp 7512 7519
all 7520
= 1566 1921
imp 7522 89
all 7523
imp 7524 89
+ 2070 385
= 7526 276
* 1889 1
+ 7528 17
= 7529 276
imp 7530 204
imp 7527 7531
imp 7525 7532
all 7533
all 7534
= 718 1976
imp 7536 89
all 7537
imp 7538 89
+ 2435 112
= 7540 858
* 1921 1
+ 7542 17
= 7543 858
imp 7544 204
imp 7541 7545
imp 7539 7546
all 7547
all 7548
all 7549
= 724 1282
= 727 1282
imp 7552 204
imp 7551 7553
imp 723 7554
all 7555
all 7556
all 7557
all 7558
spec 736 385 1410
spec 7559 127 7560
spec 7550 17 7561
spec 7535 112 7562
spec 7521 1 7563
spec 7508 5 7564
mp 7497 7565 1410
mp 728 7566 1410
mp 725 7567 1410
mp 108 7493 7568
= 1330 923
imp 7570 89
all 7571
imp 7572 89
= 7483 256
= 7487 256
imp 7575 333
imp 7574 7576
imp 7573 7577
= 1566 1889
imp 7579 89
all 7580
imp 7581 89
+ 1202 385
= 7583 679
+ 7515 127
= 7585 679
imp 7586 204
imp 7584 7587
imp 7582 7588
all 7589
= 1890 1921
imp 7591 89
all 7592
imp 7593 89
+ 2070 256
= 7595 276
imp 7596 7531
imp 7594 7597
all 7598
all 7599
spec 7550 112 7561
spec 7600 17 7601
spec 7590 5 7602
spec 7578 1 7603
mp 723 7604 1410
mp 725 7605 1410
mp 728 7606 1410
mp 204 7569 7607
subst 2708 5 1 7608 2716
subst 2566 1 5 7609 2568
refl 7470
law 7611
subst 7489 5 1 7610 7612
= 1 7502
refl 727
law 7615
subst 7614 727 385 1410 7616
subst 7485 727 7470 7613 7617
subst 7484 385 7470 7618 1410
mp 7471 7482 7619
mp 4174 1410 7620
intro 7621
gen 7622
mp 7469 1410 7623
intro 7624
dne 7625
mp 37 1410 7626
intro 7627
gen 7628
mp 745 1410 7629
intro 7630
dne 7631
intro 7632
mp 753 1410 1410
intro 7634
intro 7635
mp 755 1410 7636
intro 7637
dne 7638
mp 753 7633 7639
intro 7640
mp 468 1410 1410
intro 7642
intro 7643
mp 755 1410 7644
intro 7645
dne 7646
mp 468 7641 7647
intro 7648
mp 756 7649 1410
intro 7650
mp 746 1410 1410
intro 7652
intro 7653
mp 748 1410 7654
intro 7655
dne 7656
mp 746 7651 7657
intro 7658
mp 741 1410 1410
intro 7660
intro 7661
mp 748 1410 7662
intro 7663
dne 7664
mp 741 7659 7665
intro 7666
mp 749 7667 1410
intro 7668
intro 7669
gen 7670
gen 7671
gen 7672
gen 7673
mp 762 7467 7674
intro 7675
s 7483
+ 7677 1
= 7678 7483
imp 7679 89
all 7680
imp 7681 89
spec 181 724 1410
+ 7502 1
= 7684 7483
imp 7685 89
all 7686
imp 7687 89
= 7678 7502
imp 7689 89
all 7690
imp 7691 89
+ 4655 385
s 7693
+ 7694 1
* 923 17
+ 7696 127
= 7695 7697
imp 7698 89
all 7699
imp 7700 89
+ 7697 1
= 7702 5
imp 7703 89
all 7704
imp 7705 89
= 7695 5
imp 7707 89
all 7708
imp 7709 89
imp 7706 7710
imp 7701 7711
* 1889 127
+ 7713 256
s 7714
+ 7715 1
= 7716 17
imp 7717 89
all 7718
imp 7719 89
= 7716 5
imp 7721 89
all 7722
imp 7723 89
imp 108 7724
imp 7720 7725
all 7726
s 724
spec 125 7728 1410
spec 7727 727 7729
spec 7712 724 7730
+ 4302 719
+ 7732 1
= 7733 7502
imp 7734 89
all 7735
imp 7736 89
= 7678 7732
imp 7738 89
all 7739
imp 7740 89
+ 4655 923
= 7695 7742
imp 7743 89
all 7744
imp 7745 89
+ 7742 1
= 7747 5
imp 7748 89
all 7749
imp 7750 89
imp 7751 7710
imp 7746 7752
+ 303 302
spec 7727 7754 7729
spec 7753 727 7755
+ 4302 302
+ 7757 1
= 7758 7732
imp 7759 89
all 7760
imp 7761 89
= 7678 7757
imp 7763 89
all 7764
imp 7765 89
+ 4655 719
= 7695 7767
imp 7768 89
all 7769
imp 7770 89
+ 7767 1
= 7772 5
imp 7773 89
all 7774
imp 7775 89
imp 7776 7710
imp 7771 7777
+ 303 300
spec 7727 7779 7729
spec 7778 7754 7780
= 7728 7779
= 7677 1
imp 7783 7710
spec 110 7728 1410
spec 7784 7779 7785
= 1 7757
addS 303 112
law 7788
refl 7779
law 7790
subst 7787 7779 7728 7789 7791
mp 7782 7786 7792
mp 7766 7781 7793
+ 4302 1
= 7795 4302
imp 7796 89
all 7797
imp 7798 89
+ 4655 1
= 7800 4655
imp 7801 89
all 7802
imp 7803 89
+ 4655 5
= 7772 7805
imp 7806 89
all 7807
imp 7808 89
imp 1605 7809
imp 7804 7810
+ 7713 1
= 7812 7713
imp 7813 89
all 7814
imp 7815 89
+ 7713 17
+ 7817 1
+ 7713 5
= 7818 7819
imp 7820 89
all 7821
imp 7822 89
imp 108 7823
imp 7816 7824
all 7825
+ 5715 1
= 7827 112
imp 7828 89
all 7829
imp 7830 89
+ 5715 17
+ 7832 1
= 7833 135
imp 7834 89
all 7835
imp 7836 89
imp 108 7837
imp 7831 7838
all 7839
all 7840
spec 144 303 1410
spec 7841 303 7842
spec 7826 300 7843
spec 7811 302 7844
spec 92 303 1410
mp 7799 7845 7846
mp 723 7847 1410
mp 7762 7794 7848
mp 7741 7756 7849
+ 1049 1
= 7851 7502
imp 7852 89
all 7853
imp 7854 89
= 7733 1049
imp 7856 89
all 7857
imp 7858 89
= 7747 7696
imp 7860 89
all 7861
imp 7862 89
+ 7696 1
= 7864 5
imp 7865 89
all 7866
imp 7867 89
imp 7868 7751
imp 7863 7869
+ 7713 1889
+ 7871 1
= 7872 17
imp 7873 89
all 7874
imp 7875 89
= 7872 5
imp 7877 89
all 7878
imp 7879 89
imp 108 7880
imp 7876 7881
all 7882
spec 125 7754 1410
spec 7883 726 7884
spec 7870 727 7885
* 719 168
+ 7887 1
= 7888 1049
imp 7889 89
all 7890
imp 7891 89
= 7733 7887
imp 7893 89
all 7894
imp 7895 89
* 923 300
= 7747 7897
imp 7898 89
all 7899
imp 7900 89
+ 7897 1
= 7902 5
imp 7903 89
all 7904
imp 7905 89
imp 7906 7751
imp 7901 7907
* 302 6
spec 7883 7909 7884
spec 7908 726 7910
= 7754 7909
= 7732 1
imp 7913 7751
spec 110 7754 1410
spec 7914 7909 7915
= 1 7887
mulS 302 5
law 7918
refl 7909
law 7920
subst 7917 7909 7754 7919 7921
mp 7912 7916 7922
mp 7896 7911 7923
= 7902 1202
imp 7925 89
all 7926
imp 7927 89
imp 1425 7928
imp 4654 7929
= 1890 1889
imp 7931 89
all 7932
imp 7933 89
* 1889 17
+ 7935 1
= 7936 2070
imp 7937 89
all 7938
imp 7939 89
imp 108 7940
imp 7934 7941
all 7942
= 5614 112
imp 7944 89
all 7945
imp 7946 89
* 1921 17
+ 7948 1
= 7949 148
imp 7950 89
all 7951
imp 7952 89
imp 108 7953
imp 7947 7954
all 7955
all 7956
spec 157 302 1410
spec 7957 302 7958
spec 7943 6 7959
spec 7930 1 7960
mp 4650 7961 4688
mp 186 7962 1410
mp 7892 7924 7963
mp 7859 7886 7964
= 727 727
spec 7853 17 1410
mp 7966 7967 7616
intro 7968
mp 7855 7965 7969
mp 7737 7850 7970
mp 7692 7731 7971
= 727 724
= 7502 1
imp 7974 7706
spec 110 727 1410
spec 7975 724 7976
= 1 7483
refl 724
law 7979
subst 7978 724 385 1410 7980
subst 7974 385 724 7981 1410
mp 7973 7977 7982
mp 7688 7972 7983
mp 7682 7683 7984
intro 7985
imp 204 89
spec 220 5 1411
mp 7987 7988 1410
mp 186 7986 7989
intro 7990
dne 7991
intro 7992
intro 7993
intro 7994
gen 7995
gen 7996
gen 7997
gen 7998
gen 7999
gen 8000
mp 737 7676 8001
intro 8002
+ 5 267
= 8004 127
spec 6861 267 1410
* 5 589
+ 17 8007
= 8008 1
= 25 42
spec 15 5 1410
spec 8010 267 8011
subst 8009 268 127 7442 8012
mp 8005 8006 8013
intro 8014
mp 6863 1410 8015
intro 8016
gen 8017
mp 271 7434 8018
intro 8019
dne 8020
intro 8021
gen 8022
gen 8023
gen 8024
gen 8025
mp 717 8003 8026
intro 8027
= 7 127
imp 8029 89
all 8030
imp 8031 89
* 6 385
s 8033
* 8034 1
* 6707 17
s 8036
= 8035 8037
imp 8038 89
all 8039
imp 8040 89
imp 8032 8041
all 8042
imp 8043 89
all 8044
imp 204 533
imp 365 8046
all 8047
* 6 256
s 8049
* 8050 1
* 5314 17
s 8052
= 8051 8053
imp 8054 89
all 8055
imp 8056 89
imp 584 8057
all 8058
imp 8059 89
all 8060
imp 8061 89
imp 8048 8062
imp 525 8063
spec 603 17 1410
spec 8064 5 8065
mp 654 8066 1410
mp 661 8067 1410
+ 6712 112
= 5 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 7297 8074
imp 8075 89
imp 834 6354
imp 260 8077
all 8078
all 8079
imp 8080 89
imp 8076 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
s 7436
* 588 385
+ 8088 17
* 8087 8089
+ 385 8090
= 8091 623
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 621 8096
imp 8097 89
* 6738 112
s 8099
* 6737 679
+ 8101 127
* 8100 8102
+ 679 8103
= 8104 681
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 678 8109
imp 8110 89
imp 688 8111
imp 672 8112
all 8113
all 8114
imp 8115 89
imp 8098 8116
imp 8117 89
s 483
* 261 127
+ 8120 5
* 8119 8121
+ 127 8122
spec 8084 8123 1410
= 25 588
imp 8125 89
all 8126
imp 8127 89
imp 121 5542
spec 175 5 1410
spec 8129 261 8130
= 128 588
imp 8132 89
all 8133
imp 8134 89
= 25 127
imp 8136 89
all 8137
imp 8138 89
= 113 385
imp 8140 89
all 8141
imp 8142 89
imp 6140 121
imp 8143 8144
= 128 17
imp 8146 89
all 8147
imp 8148 89
imp 108 790
imp 8149 8150
all 8151
spec 125 5 1410
spec 8152 112 8153
spec 8145 261 8154
mp 8139 8155 1410
+ 5212 1
= 8157 588
imp 8158 89
all 8159
imp 8160 89
= 128 5212
imp 8162 89
all 8163
imp 8164 89
* 51 385
= 1273 8166
imp 8167 89
all 8168
imp 8169 89
+ 8166 1
= 8171 5
imp 8172 89
all 8173
imp 8174 89
imp 8175 6140
imp 8170 8176
= 1523 17
imp 8178 89
all 8179
imp 8180 89
imp 108 6147
imp 8181 8182
all 8183
spec 125 112 1410
spec 8184 4783 8185
spec 8177 261 8186
= 112 4783
imp 4175 6140
spec 110 112 1410
spec 8189 4783 8190
= 1 5212
spec 56 112 1410
refl 4783
law 8194
subst 8192 4783 112 8193 8195
mp 8188 8191 8196
mp 8165 8187 8197
= 128 127
imp 8199 89
all 8200
imp 8201 89
= 229 300
imp 8203 89
all 8204
imp 8205 89
= 229 302
imp 8207 89
all 8208
imp 8209 89
= 8171 303
imp 8211 89
all 8212
imp 8213 89
imp 6140 8214
imp 8210 8215
= 229 719
imp 8217 89
all 8218
imp 8219 89
+ 4388 1
= 8221 1049
imp 8222 89
all 8223
imp 8224 89
imp 108 8225
imp 8220 8226
all 8227
= 8221 148
imp 8229 89
all 8230
imp 8231 89
imp 108 8232
imp 654 8233
all 8234
all 8235
spec 157 51 1410
spec 8236 168 8237
spec 8228 112 8238
spec 8216 112 8239
spec 421 17 1410
mp 8206 8240 8241
spec 92 112 1410
mp 8202 8242 8243
mp 8161 8198 8244
mp 8135 8156 8245
mp 8128 8131 8246
mp 621 1410 8247
* 1 8121
+ 8249 127
* 8250 262
+ 8251 5
= 8123 8252
spec 8093 8250 1410
s 631
* 8255 8089
+ 385 8256
* 1 8089
+ 8258 385
* 8259 589
+ 8260 17
= 8257 8261
s 7298
* 6706 256
+ 8264 5
* 8263 8265
+ 256 8266
* 1 8265
+ 8268 256
* 8269 6707
+ 8270 5
= 8267 8271
all 8272
s 7321
* 6737 17
+ 8275 5
* 8274 8276
+ 17 8277
* 1 8276
+ 8279 17
* 8280 6738
+ 8281 5
= 8278 8282
all 8283
all 8284
spec 616 261 1410
spec 8285 127 8286
spec 8273 5 8287
spec 8262 1 8288
mp 8253 8254 8289
intro 8290
mp 8095 8248 8291
intro 8292
mp 8098 1410 8293
= 7376 8103
imp 8295 89
all 8296
imp 8297 89
* 5877 1
= 8299 5
imp 8300 89
all 8301
imp 8302 89
+ 276 5
= 8304 5914
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 5913 8309
imp 8310 89
imp 8303 8311
imp 5921 8312
+ 8264 112
* 8037 8314
= 169 5923
imp 8316 89
all 8317
imp 8318 89
+ 5928 17
= 858 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8319 8325
imp 8326 89
* 5923 1
= 8328 5
imp 8329 89
all 8330
imp 8331 89
+ 858 5
= 8333 8320
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8319 8338
imp 8339 89
imp 8332 8340
imp 8327 8341
all 8342
= 169 6479
imp 8344 89
all 8345
imp 8346 89
+ 6484 17
= 1282 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
* 6479 1
= 8356 5
imp 8357 89
all 8358
imp 8359 89
+ 1282 5
= 8361 8348
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8347 8366
imp 8367 89
imp 8360 8368
imp 8355 8369
all 8370
all 8371
= 1531 623
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 621 8377
imp 8378 89
+ 1531 5
= 8380 623
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 621 8385
imp 8386 89
imp 635 8387
imp 8379 8388
all 8389
all 8390
all 8391
spec 649 256 1410
spec 8392 385 8393
spec 8372 5 8394
spec 8343 1 8395
spec 8313 8315 8396
mp 688 8397 1410
= 7376 8100
imp 8399 89
all 8400
imp 8401 89
* 923 679
s 8403
* 8404 127
s 8405
= 8299 8406
imp 8407 89
all 8408
imp 8409 89
* 8406 5
= 8299 8411
imp 8412 89
all 8413
imp 8414 89
imp 8410 8415
= 8328 17
imp 8417 89
all 8418
imp 8419 89
= 8328 69
imp 8421 89
all 8422
imp 8423 89
imp 8420 8424
all 8425
spec 442 8034 1410
spec 8426 8037 8427
spec 8416 8314 8428
= 7 256
imp 8430 89
all 8431
imp 8432 89
* 6 679
s 8434
* 8435 1
= 8436 8406
imp 8437 89
all 8438
imp 8439 89
imp 8433 8440
spec 8441 5 1410
mp 672 8442 1410
mp 8402 8429 8443
mp 8298 8398 8444
intro 8445
intro 8446
gen 8447
gen 8448
mp 8115 8294 8449
intro 8450
mp 8118 8124 8451
intro 8452
mp 8086 1410 8453
intro 8454
gen 8455
mp 8045 8068 8456
intro 8457
dne 8458
intro 8459
intro 8460
intro 8461
gen 8462
gen 8463
gen 8464
gen 8465
mp 712 8028 8466
intro 8467
mp 621 1410 1410
intro 8469
intro 8470
mp 629 1410 8471
intro 8472
dne 8473
mp 621 1410 8474
mp 627 1410 1410
intro 8476
intro 8477
mp 629 1410 8478
intro 8479
dne 8480
+ 256 17
= 8482 8069
imp 8483 89
all 8484
imp 8485 89
= 7298 17
imp 8487 89
all 8488
+ 679 112
+ 6743 127
= 8490 8491
imp 8492 89
all 8493
imp 8494 89
* 8 6707
+ 8496 112
= 8482 8497
spec 8493 8 1410
* 18 6738
+ 8500 127
= 3671 8501
* 5 6707
+ 8503 112
= 1 679
refl 256
law 8506
subst 8505 256 8504 1410 8507
* 17 6738
+ 8509 127
+ 8510 1
= 8511 8501
* 6738 5
= 1 8513
refl 7298
law 8515
subst 8514 7298 17 1410 8516
subst 4178 17 7298 8517 4186
+ 8510 8513
= 8519 1
* 127 385
* 1 8521
* 5 8521
+ 386 112
+ 8523 8524
+ 5 8525
+ 1902 8526
+ 8522 8527
+ 1 8528
= 1 8501
= 8501 1
+ 8523 386
+ 5 8532
+ 1902 8533
+ 8522 8534
+ 1 8535
+ 8536 112
* 385 256
* 5 8538
* 17 8538
+ 8540 4176
+ 17 8541
+ 971 8542
+ 8539 8543
+ 5 8544
+ 8545 127
= 8546 1
+ 8535 112
+ 1 8548
+ 8544 127
+ 5 8550
= 8551 8
= 8550 1
+ 8534 112
+ 8522 8554
+ 8543 127
+ 8539 8556
+ 8539 1
= 8557 8558
= 8556 1
+ 8533 112
+ 1902 8561
+ 8542 127
+ 971 8563
= 8564 1868
= 8563 1
+ 8532 112
+ 5 8567
+ 8541 127
+ 17 8569
= 8570 25
+ 8541 1
+ 4176 1
+ 8540 8573
= 8572 8574
* 256 679
* 112 8576
+ 8577 5
+ 8578 1
+ 8577 8
= 8579 8580
all 8581
spec 23 8523 1410
spec 8582 386 8583
spec 8575 112 8584
refl 8568
law 8586
subst 8571 8567 8525 8585 8587
+ 8542 1
+ 17 8572
= 8589 8590
+ 112 8
= 159 8592
all 8593
spec 23 5 1410
spec 8594 8532 8595
spec 8591 112 8596
subst 8566 8568 8526 8588 8597
refl 8562
law 8599
subst 8565 8561 8526 8598 8600
+ 8543 1
+ 971 8589
= 8602 8603
+ 1873 5
+ 8605 1
+ 1873 8
= 8606 8607
all 8608
spec 23 1902 1410
spec 8609 8533 8610
spec 8604 112 8611
subst 8560 8562 8527 8601 8612
refl 8555
law 8614
subst 8559 8554 8527 8613 8615
+ 8544 1
+ 8539 8602
= 8617 8618
* 17 8576
+ 8620 5
+ 8621 1
+ 8620 8
= 8622 8623
all 8624
spec 23 8522 1410
spec 8625 8534 8626
spec 8619 112 8627
subst 8553 8555 8528 8616 8628
refl 8549
law 8630
subst 8552 8548 8528 8629 8631
+ 8545 1
+ 5 8617
= 8633 8634
spec 23 1 1410
spec 22 8535 8636
spec 8635 112 8637
subst 8547 8549 8529 8632 8638
= 8501 7472
= 8500 1
+ 8521 385
+ 51 8642
* 13 8643
+ 5 17
+ 8538 256
+ 51 8646
* 8645 8647
= 8648 1
+ 8522 1902
+ 1 8650
+ 8651 8533
+ 8539 971
+ 5 8653
+ 8654 8542
= 8655 1
+ 8650 8533
+ 1 8657
+ 8653 8542
+ 5 8659
= 8660 8
+ 8653 1
+ 8539 1868
= 8662 8663
spec 8625 1902 8626
spec 8664 8533 8665
refl 8658
law 8667
subst 8661 8657 8535 8666 8668
+ 8654 1
+ 5 8662
= 8670 8671
spec 22 8650 8636
spec 8672 8533 8673
subst 8656 8658 8536 8669 8674
* 1 8643
* 5 8643
+ 8676 8677
* 5 8647
* 17 8647
+ 8679 8680
= 8681 1
+ 8651 8677
+ 8654 8680
= 8684 8670
= 8680 1
* 5 51
* 5 8642
+ 8687 8688
* 17 51
* 17 8646
+ 8690 8691
= 8692 1
+ 5 8688
+ 17 8691
= 8695 25
+ 8538 1
* 17 8697
+ 8540 70
= 8698 8699
* 112 8
+ 148 431
= 8701 8702
all 8703
spec 74 5 1410
spec 8704 8521 8705
spec 8700 385 8706
refl 8694
law 8708
subst 8696 8688 8532 8707 8709
+ 1 8691
= 8692 8711
refl 8689
law 8713
subst 8712 8687 5 3384 8714
subst 8693 8694 8533 8710 8715
* 17 229
+ 8690 70
= 8717 8718
spec 8704 51 8705
spec 8719 8642 8720
subst 8686 8689 8533 8716 8721
refl 8683
law 8723
subst 8685 8677 8533 8722 8724
+ 1 8680
= 8681 8726
= 8679 1
* 1 8642
+ 52 8729
* 5 8646
+ 8687 8731
= 8732 1
+ 1 8729
+ 5 8731
= 8735 8
* 5 8697
+ 8539 59
= 8737 8738
spec 74 1 1410
spec 73 8521 8740
spec 8739 385 8741
refl 8734
law 8743
subst 8736 8729 8650 8742 8744
+ 1 8731
= 8732 8746
spec 53 1 1410
refl 8730
law 8749
subst 8747 52 1 8748 8750
subst 8733 8734 8651 8745 8751
* 5 229
+ 8687 59
= 8753 8754
spec 73 51 8740
spec 8755 8642 8756
subst 8728 8730 8651 8752 8757
refl 8678
law 8759
subst 8727 8676 8651 8758 8760
subst 8682 8683 8652 8725 8761
* 8645 1
+ 59 70
= 8763 8764
spec 80 1 1410
spec 79 5 8766
spec 8765 8643 8767
subst 8649 8678 8652 8762 8768
subst 8649 8652 8536 8675 8769
* 13 6707
* 8645 6738
= 8772 8763
= 6738 1
+ 8642 51
+ 8646 51
= 8776 1
+ 51 385
+ 8521 8778
+ 8538 229
+ 51 8697
= 8780 8781
+ 8576 8
+ 8576 1
+ 5 8784
= 8783 8785
all 8786
spec 34 8521 1410
spec 8787 51 8788
spec 8782 385 8789
+ 8521 3714
+ 256 51
+ 8538 8792
= 8793 8697
+ 1 256
= 1523 8795
spec 15 385 1410
spec 8796 51 8797
refl 8791
law 8799
subst 8794 3714 8778 8798 8800
+ 8646 1
+ 8538 1523
= 8802 8803
+ 8576 5
+ 8805 1
= 8806 8783
all 8807
spec 23 8521 1410
spec 8808 385 8809
spec 8804 51 8810
subst 8777 8791 8779 8801 8811
subst 8777 8779 8643 8790 8812
s 8642
= 1 8776
+ 8642 0
s 8816
+ 8646 0
s 8818
= 8819 193
add0 8642
law 8821
refl 8817
law 8823
subst 8820 8816 8642 8822 8824
addS 8642 0
law 8826
subst 8777 8817 8814 8825 8827
refl 8775
law 8829
subst 8815 8775 8814 8828 8830
= 6738 193
= 6737 1
* 3700 385
* 8778 256
= 8835 1
+ 385 8521
spec 8796 8521 8797
+ 8166 8521
* 51 256
+ 8840 8538
+ 1 8538
= 8841 8842
spec 56 385 1410
refl 8839
law 8845
subst 8843 8166 385 8844 8846
* 8778 1
+ 55 2759
= 8848 8849
+ 51 5
* 8851 1
+ 55 59
= 8852 8853
all 8854
spec 80 51 1410
spec 8855 127 8856
spec 8850 385 8857
subst 8836 8839 8837 8847 8858
subst 8836 8837 8642 8838 8859
= 6737 3443
= 719 1
= 1 3714
= 3714 1
+ 127 0
s 8865
= 3295 193
add0 127
law 8868
refl 8866
law 8870
subst 8867 8865 127 8869 8871
addS 127 0
law 8873
subst 8864 8866 302 8872 8874
refl 3712
law 8876
subst 8863 3712 302 8875 8877
subst 8862 3712 3700 3717 8878
refl 6706
law 8880
subst 8861 302 3700 8879 8881
subst 8833 8834 8642 8860 8882
refl 6707
law 8884
subst 8832 6706 8642 8883 8885
subst 8774 8814 8775 8831 8886
subst 8774 8775 8643 8813 8887
refl 8771
law 8889
subst 8773 6707 8643 8888 8890
= 8500 6743
spec 8010 1 8011
refl 8496
law 8894
subst 8892 8 13 8893 8895
subst 8641 8771 8644 8891 8896
subst 8641 8644 8536 8770 8897
refl 8497
law 8899
subst 8640 8496 8536 8898 8900
subst 8531 8537 8529 8639 8901
subst 8530 8497 8529 8902 8900
+ 8526 8651
+ 4176 127
+ 8540 8905
+ 17 8906
+ 8907 8654
= 8908 1
+ 1902 8525
+ 8522 8910
+ 1 8911
+ 5 8912
+ 971 8906
+ 8539 8914
+ 5 8915
+ 17 8916
= 8917 1
+ 5 8911
+ 1 8919
+ 17 8915
+ 5 8921
= 8922 8
= 8921 1
+ 5 8910
+ 8522 8925
+ 17 8914
+ 8539 8927
= 8928 8558
+ 17 1868
+ 971 25
= 8930 8931
+ 5 113
= 8592 8933
all 8934
spec 34 5 1410
spec 8935 1902 8936
spec 8932 8525 8937
refl 8926
law 8939
subst 8929 8925 8527 8938 8940
+ 17 8558
+ 8539 25
= 8942 8943
spec 8935 8522 8936
spec 8944 8910 8945
subst 8924 8926 8528 8941 8946
refl 8920
law 8948
subst 8923 8919 8528 8947 8949
spec 8935 1 8936
spec 32 8911 8951
subst 8918 8920 8529 8950 8952
+ 8525 8651
+ 5 8954
+ 8906 8654
+ 17 8956
= 8957 25
= 8956 1
+ 1902 8524
+ 8522 8960
+ 1 8961
+ 8523 8962
+ 971 8905
+ 8539 8964
+ 5 8965
+ 8540 8966
= 8967 1
+ 8523 8961
+ 1 8969
+ 8540 8965
+ 5 8971
= 8972 8
= 8971 1
+ 8523 8960
+ 8522 8975
+ 8540 8964
+ 8539 8977
= 8978 8558
+ 8540 1868
+ 8540 1
+ 971 8981
= 8980 8982
+ 8577 1
+ 5 8984
= 8580 8985
all 8986
spec 34 8523 1410
spec 8987 1902 8988
spec 8983 8524 8989
refl 8976
law 8991
subst 8979 8975 8910 8990 8992
+ 8540 8558
+ 8539 8981
= 8994 8995
spec 8987 8522 8988
spec 8996 8960 8997
subst 8974 8976 8911 8993 8998
refl 8970
law 9000
subst 8973 8969 8911 8999 9001
+ 8540 8
+ 5 8981
= 9003 9004
spec 8987 1 8988
spec 9005 8961 9006
subst 8968 8970 8912 9002 9007
+ 8524 8651
+ 8523 9009
+ 8905 8654
+ 8540 9011
= 9012 8981
= 9011 1
+ 1902 112
+ 8522 9015
+ 1 9016
+ 386 9017
+ 971 127
+ 8539 9019
+ 5 9020
+ 4176 9021
= 9022 1
+ 386 9016
+ 1 9024
+ 4176 9020
+ 5 9026
= 9027 8
= 9026 1
+ 386 9015
+ 8522 9030
+ 4176 9019
+ 8539 9032
= 9033 8558
+ 4176 1868
+ 971 8573
= 9035 9036
+ 4933 8
+ 4933 1
+ 5 9039
= 9038 9040
all 9041
spec 34 386 1410
spec 9042 1902 9043
spec 9037 112 9044
refl 9031
law 9046
subst 9034 9030 8960 9045 9047
+ 4176 8558
+ 8539 8573
= 9049 9050
spec 9042 8522 9043
spec 9051 9015 9052
subst 9029 9031 8961 9048 9053
refl 9025
law 9055
subst 9028 9024 8961 9054 9056
+ 4176 8
+ 5 8573
= 9058 9059
spec 9042 1 9043
spec 9060 9016 9061
subst 9023 9025 8962 9057 9062
+ 112 8651
+ 386 9064
+ 127 8654
+ 4176 9066
= 9067 8573
= 9066 1
+ 112 8650
+ 1 9070
+ 127 8653
+ 5 9072
= 9073 8
= 9072 1
+ 112 1902
+ 8522 9076
+ 127 971
+ 8539 9078
= 9079 8558
= 128 7472
spec 15 112 1410
spec 9081 1902 9082
refl 9077
law 9084
subst 9080 9076 9015 9083 9085
+ 127 8558
+ 8539 128
= 9087 9088
+ 385 8
+ 5 1273
= 9090 9091
all 9092
spec 34 112 1410
spec 9093 8522 9094
spec 9089 1902 9095
subst 9075 9077 9016 9086 9096
refl 9071
law 9098
subst 9074 9070 9016 9097 9099
spec 9093 1 9094
spec 3707 8650 9101
subst 9069 9071 9017 9100 9102
refl 9065
law 9104
subst 9068 9064 9017 9103 9105
+ 8905 1
+ 4176 128
= 9107 9108
+ 4933 5
+ 9110 1
= 9111 9038
all 9112
spec 23 386 1410
spec 9113 112 9114
spec 9109 8651 9115
subst 9014 9065 9018 9106 9116
subst 9014 9018 8962 9063 9117
refl 9010
law 9119
subst 9013 9009 8962 9118 9120
+ 8906 1
+ 8540 9107
= 9122 9123
spec 8582 8524 8583
spec 9124 8651 9125
subst 8959 9010 8963 9121 9126
subst 8959 8963 8912 9008 9127
refl 8955
law 9129
subst 8958 8954 8912 9128 9130
+ 8907 1
+ 17 9122
= 9132 9133
spec 8594 8525 8595
spec 9134 8651 9135
subst 8909 8955 8913 9131 9136
subst 8909 8913 8529 8953 9137
+ 8526 7298
+ 8907 8513
= 9140 9132
= 8513 1
* 8643 1
* 8647 5
= 9144 1
* 8642 1
+ 55 9146
* 8646 5
+ 241 9148
= 9149 1
+ 1 9146
+ 5 9148
= 9152 8
= 9148 1
* 8521 1
+ 9155 2759
* 8538 5
* 256 5
+ 9157 9158
= 9159 1
+ 8522 2759
+ 8539 9158
= 9162 8558
* 256 1
= 9164 3443
spec 66 385 1410
spec 9165 1 9166
refl 9161
law 9168
subst 9163 2759 1902 9167 9169
+ 1 9158
= 9159 9171
= 9157 1
* 127 1902
* 385 971
= 9175 1
* 2661 385
* 386 1
* 5 2759
= 9178 9179
spec 85 127 3573
spec 9180 385 9181
* 2754 385
* 3587 256
= 9184 3443
= 2759 1902
spec 66 127 1410
spec 9186 1 9187
refl 9183
law 9189
subst 9185 2754 2661 9188 9190
= 1 9184
* 9158 1
* 256 59
= 9193 9194
all 9195
spec 86 127 1410
spec 9196 1 9197
spec 3590 385 9198
subst 9192 9183 9174 9199 9190
subst 9176 9183 9177 9191 9200
subst 9176 9177 8522 9182 9201
* 127 2759
* 385 9158
= 9204 2759
refl 9203
law 9206
subst 9205 2759 1902 9167 9207
* 8538 1
* 385 9164
= 9209 9210
spec 9196 385 9197
spec 9211 1 9212
subst 9173 9203 9174 9208 9213
subst 9173 9174 8522 9202 9214
refl 9156
law 9216
subst 9172 9155 8522 9215 9217
subst 9160 9161 8650 9170 9218
* 8646 1
+ 9209 9164
= 9220 9221
* 8805 1
* 8576 1
+ 9224 59
= 9223 9225
all 9226
spec 80 8521 1410
spec 9227 385 9228
spec 9222 1 9229
subst 9154 9156 8650 9219 9230
refl 9151
law 9232
subst 9153 9146 8650 9231 9233
+ 1 9148
= 9149 9235
refl 9147
law 9237
subst 9236 55 1 1762 9238
subst 9150 9151 8651 9234 9239
* 8647 1
+ 55 9220
= 9241 9242
spec 8855 8642 8856
spec 9243 1 9244
subst 9145 9147 8651 9240 9245
= 8513 64
subst 9247 6707 8643 8888 8516
subst 9142 9143 8651 9246 9248
refl 9139
law 9250
subst 9141 7298 8651 9249 9251
+ 1 8513
= 8519 9253
= 8510 1
= 8510 7472
= 8509 1
= 8509 70
refl 8503
law 9259
subst 9258 6707 8643 8888 9260
subst 9257 8677 8533 8722 9261
refl 8504
law 9263
subst 9256 8503 8533 9262 9264
subst 9255 8561 8526 8598 9265
+ 8504 7298
refl 9267
law 9268
subst 9254 8504 8526 9266 9269
subst 8520 9139 8904 9252 9270
subst 8520 8904 8529 9138 9271
subst 8520 8529 8497 8903 9272
subst 8512 7298 17 8518 9273
subst 8502 8504 256 8508 9274
mp 8498 8499 9275
intro 9276
mp 8495 1410 9277
intro 9278
gen 9279
mp 8489 1410 9280
intro 9281
dne 9282
mp 8486 1410 9283
intro 9284
gen 9285
mp 626 8481 9286
intro 9287
dne 9288
mp 640 8475 9289
intro 9290
intro 9291
intro 9292
gen 9293
gen 9294
gen 9295
gen 9296
gen 9297
mp 650 8468 9298
intro 9299
+ 3291 17
* 304 9301
+ 112 9302
= 9303 1
* 5 112
* 1 9305
* 17 112
* 1 9307
* 112 112
* 17 9309
* 1 9310
+ 17 9307
+ 5 9312
+ 9311 9313
+ 9308 9314
+ 9306 9315
+ 64 9316
* 5 9301
+ 9318 112
* 9319 302
+ 9320 17
= 1 9321
= 9321 1
+ 9311 9312
+ 9308 9324
+ 9306 9325
+ 64 9326
+ 9327 5
* 5 17
* 5 5072
* 5 1763
* 127 127
* 112 9332
* 5 9333
+ 112 1763
+ 9334 9335
+ 9331 9336
+ 9330 9337
+ 9329 9338
+ 9339 17
= 9340 1
+ 9326 5
+ 64 9342
+ 9338 17
+ 9329 9344
+ 9329 1
= 9345 9346
= 9344 1
+ 9325 5
+ 9306 9349
+ 9337 17
+ 9330 9351
+ 9330 1
= 9352 9353
= 9351 1
+ 9324 5
+ 9308 9356
+ 9336 17
+ 9331 9358
+ 9331 1
= 9359 9360
= 9358 1
+ 9312 5
+ 9311 9363
+ 9335 17
+ 9334 9365
+ 9334 1
= 9366 9367
= 9365 1
+ 5 9307
+ 17 9370
+ 112 25
+ 17 113
= 9372 9373
spec 3708 5 3709
spec 9374 9307 9375
+ 9307 5
+ 17 9377
+ 1763 17
+ 112 9379
= 9380 113
+ 1763 1
+ 1 1763
= 9382 9383
spec 15 9307 1410
spec 9384 5 9385
refl 9378
law 9387
subst 9381 9377 9370 9386 9388
+ 9335 1
+ 112 9382
= 9390 9391
spec 3727 9307 3728
spec 9392 5 9393
subst 9369 9378 9371 9389 9394
subst 9369 9371 9313 9376 9395
refl 9364
law 9397
subst 9368 9363 9313 9396 9398
+ 9336 1
+ 9334 9390
= 9400 9401
* 385 385
* 127 9403
* 17 9404
+ 9405 5
+ 9406 1
+ 9405 8
= 9407 9408
all 9409
spec 23 9311 1410
spec 9410 9312 9411
spec 9402 5 9412
subst 9362 9364 9314 9399 9413
refl 9357
law 9415
subst 9361 9356 9314 9414 9416
+ 9337 1
+ 9331 9400
= 9418 9419
* 17 8521
+ 9421 5
+ 9422 1
+ 9421 8
= 9423 9424
all 9425
spec 23 9308 1410
spec 9426 9324 9427
spec 9420 5 9428
subst 9355 9357 9315 9417 9429
refl 9350
law 9431
subst 9354 9349 9315 9430 9432
+ 9338 1
+ 9330 9418
= 9434 9435
* 17 931
+ 9437 5
+ 9438 1
+ 9437 8
= 9439 9440
all 9441
spec 23 9306 1410
spec 9442 9325 9443
spec 9436 5 9444
subst 9348 9350 9316 9433 9445
refl 9343
law 9447
subst 9347 9342 9316 9446 9448
+ 9339 1
+ 9329 9434
= 9450 9451
+ 9377 1
+ 9307 8
= 9453 9454
all 9455
spec 23 64 1410
spec 9456 9326 9457
spec 9452 5 9458
subst 9341 9343 9317 9449 9459
= 9321 42
= 9320 1
+ 9308 17
+ 64 9463
* 9464 3644
+ 9331 112
+ 9329 9466
* 9467 3700
= 9468 1
+ 64 9306
+ 9470 9325
+ 9329 9330
+ 9472 1
+ 9329 9353
= 9473 9474
spec 9456 9306 9457
spec 9475 9325 9476
* 64 3644
* 9463 3644
+ 9478 9479
* 9329 3700
* 9466 3700
+ 9481 9482
= 9483 1
+ 9470 9479
+ 9472 9482
= 9486 9473
= 9482 1
+ 9308 9311
+ 9489 9312
+ 9331 9334
+ 9491 1
+ 9331 9367
= 9492 9493
spec 9426 9311 9427
spec 9494 9312 9495
* 9308 3644
* 17 3644
+ 9497 9498
* 9331 3700
* 112 3700
+ 9500 9501
= 9502 1
+ 9489 9498
+ 9491 9501
= 9505 9492
= 9501 1
+ 8690 9307
* 112 51
+ 9509 1763
= 9510 9383
spec 53 17 1410
refl 9508
law 9513
subst 9511 8690 17 9512 9514
* 112 229
+ 9509 431
= 9516 9517
* 127 8
+ 2856 2754
= 9519 9520
all 9521
spec 74 17 1410
spec 9522 51 9523
spec 9518 112 9524
subst 9507 9508 9312 9515 9525
refl 9504
law 9527
subst 9506 9498 9312 9526 9528
+ 1 9501
= 9502 9530
= 9500 1
* 9308 51
* 9308 112
+ 9533 9534
* 9331 51
* 9331 127
+ 9536 9537
= 9538 1
+ 9308 9534
+ 9331 9537
= 9541 9360
= 9537 1
* 9307 112
* 1 9544
* 1763 127
* 5 9546
= 9547 59
* 1763 1
* 112 2754
= 9549 9550
all 3586
spec 86 17 1410
spec 9552 112 9553
spec 9551 112 9554
refl 9545
law 9556
subst 9548 9544 9310 9555 9557
* 9331 1
* 5 9549
= 9559 9560
spec 85 9307 3573
spec 9561 112 9562
subst 9543 9545 9311 9558 9563
refl 9540
law 9565
subst 9542 9534 9311 9564 9566
+ 1 9537
= 9538 9568
spec 53 9308 1410
refl 9535
law 9571
subst 9569 9533 9308 9570 9572
subst 9539 9540 9489 9567 9573
* 9331 229
+ 9536 9559
= 9575 9576
* 9421 8
* 9421 5
* 9421 1
+ 9579 9580
= 9578 9581
all 9582
spec 74 9308 1410
spec 9583 51 9584
spec 9577 112 9585
subst 9532 9535 9489 9574 9586
refl 9499
law 9588
subst 9531 9497 9489 9587 9589
subst 9503 9504 9490 9529 9590
* 9466 1
+ 9559 431
= 9592 9593
* 9422 1
+ 9580 59
= 9595 9596
all 9597
spec 80 9308 1410
spec 9598 17 9599
spec 9594 3644 9600
subst 9488 9499 9490 9591 9601
subst 9488 9490 9325 9496 9602
refl 9485
law 9604
subst 9487 9479 9325 9603 9605
+ 1 9482
= 9483 9607
= 9481 1
* 64 51
* 64 112
+ 9610 9611
* 9329 51
* 9329 127
+ 9613 9614
= 9615 1
+ 64 9611
+ 9329 9614
= 9618 9346
* 9329 1
* 5 70
= 9620 9621
spec 85 5 3573
spec 9622 112 9623
refl 9617
law 9625
subst 9619 9611 9306 9624 9626
+ 1 9614
= 9615 9628
spec 53 64 1410
refl 9612
law 9631
subst 9629 9610 64 9630 9632
subst 9616 9617 9470 9627 9633
* 9329 229
+ 9613 9620
= 9635 9636
* 9307 8
* 9307 5
* 9307 1
+ 9639 9640
= 9638 9641
all 9642
spec 74 64 1410
spec 9643 51 9644
spec 9637 112 9645
subst 9609 9612 9470 9634 9646
refl 9480
law 9648
subst 9608 9478 9470 9647 9649
subst 9484 9485 9471 9606 9650
* 9467 1
+ 9620 9592
= 9652 9653
* 9377 1
+ 9640 59
= 9655 9656
all 9657
spec 80 64 1410
spec 9658 9463 9659
spec 9654 3644 9660
subst 9469 9480 9471 9651 9661
subst 9469 9471 9327 9477 9662
* 9464 300
* 9467 302
= 9665 9652
= 302 1
spec 9081 51 9082
= 1 3712
= 3712 1
= 8866 193
add0 112
law 9672
refl 3679
law 9674
subst 9671 3417 112 9673 9675
addS 112 0
law 9677
subst 9670 3679 300 9676 9678
refl 3675
law 9680
subst 9669 3675 300 9679 9681
subst 9667 3675 3644 9668 9682
refl 9664
law 9684
subst 9666 300 3644 9683 9685
* 1 302
= 9320 9687
= 9319 1
+ 64 9308
+ 9690 17
+ 9329 9331
+ 9692 1
+ 9329 9360
= 9693 9694
spec 9456 9308 9457
spec 9695 17 9696
= 9319 3671
= 9318 1
* 1 9370
* 5 25
+ 9329 59
= 9701 9702
spec 73 5 8740
spec 9703 9307 9704
= 9318 59
= 9301 1
= 9301 42
spec 3577 17 3578
refl 606
law 9710
subst 9708 514 9307 9709 9711
subst 9707 9377 9370 9386 9712
refl 609
law 9714
subst 9706 606 9370 9713 9715
subst 9699 9700 9690 9705 9716
refl 610
law 9718
subst 9698 609 9690 9717 9719
subst 9689 9691 9464 9697 9720
refl 611
law 9722
subst 9688 610 9464 9721 9723
subst 9462 9664 9465 9686 9724
subst 9462 9465 9327 9663 9725
refl 612
law 9727
subst 9461 611 9327 9726 9728
subst 9323 9328 9317 9460 9729
subst 9322 612 9317 9730 9728
+ 9311 9370
+ 9308 9732
+ 9306 9733
+ 64 9734
+ 17 9735
+ 17 1763
+ 9334 9737
+ 9331 9738
+ 9330 9739
+ 9329 9740
+ 112 9741
= 9742 1
+ 17 9734
+ 64 9744
+ 112 9740
+ 9329 9746
= 9747 9346
= 9746 1
+ 17 9733
+ 9306 9750
+ 112 9739
+ 9330 9752
= 9753 9353
= 9752 1
+ 17 9732
+ 9308 9756
+ 112 9738
+ 9331 9758
= 9759 9360
= 9758 1
+ 9311 9371
+ 112 9737
+ 9334 9763
= 9764 9367
refl 9762
law 9766
subst 9765 9371 9313 9376 9767
+ 112 9367
+ 9334 113
= 9769 9770
spec 3708 9311 3709
spec 9771 9370 9772
subst 9761 9762 9314 9768 9773
refl 9757
law 9775
subst 9760 9756 9314 9774 9776
+ 112 9360
+ 9331 113
= 9778 9779
spec 3708 9308 3709
spec 9780 9732 9781
subst 9755 9757 9315 9777 9782
refl 9751
law 9784
subst 9754 9750 9315 9783 9785
+ 112 9353
+ 9330 113
= 9787 9788
spec 3708 9306 3709
spec 9789 9733 9790
subst 9749 9751 9316 9786 9791
refl 9745
law 9793
subst 9748 9744 9316 9792 9794
+ 112 9346
+ 9329 113
= 9796 9797
spec 3708 64 3709
spec 9798 9734 9799
subst 9743 9745 9317 9795 9800
= 9303 113
= 9302 1
+ 1 1076
+ 51 9804
* 9805 9370
+ 5 334
+ 51 9807
* 9808 9737
= 9809 1
+ 9306 9489
+ 64 9811
+ 9370 9812
+ 9330 9491
+ 9329 9814
+ 9737 9815
= 9816 1
+ 9311 9307
+ 9308 9818
+ 9306 9819
+ 64 9820
+ 5 9821
+ 9334 1763
+ 9331 9823
+ 9330 9824
+ 9329 9825
+ 17 9826
= 9827 1
+ 5 9820
+ 64 9829
+ 17 9825
+ 9329 9831
= 9832 9346
= 9831 1
+ 5 9819
+ 9306 9835
+ 17 9824
+ 9330 9837
= 9838 9353
= 9837 1
+ 5 9818
+ 9308 9841
+ 17 9823
+ 9331 9843
= 9844 9360
+ 17 9367
+ 9334 25
= 9846 9847
spec 8935 9311 8936
spec 9848 9307 9849
refl 9842
law 9851
subst 9845 9841 9732 9850 9852
+ 17 9360
+ 9331 25
= 9854 9855
spec 8935 9308 8936
spec 9856 9818 9857
subst 9840 9842 9733 9853 9858
refl 9836
law 9860
subst 9839 9835 9733 9859 9861
+ 17 9353
+ 9330 25
= 9863 9864
spec 8935 9306 8936
spec 9865 9819 9866
subst 9834 9836 9734 9862 9867
refl 9830
law 9869
subst 9833 9829 9734 9868 9870
+ 17 9346
+ 9329 25
= 9872 9873
spec 8935 64 8936
spec 9874 9820 9875
subst 9828 9830 9735 9871 9876
+ 9307 9812
+ 5 9878
+ 1763 9815
+ 17 9880
= 9881 25
= 9880 1
+ 9307 9811
+ 64 9884
+ 1763 9814
+ 9329 9886
= 9887 9346
= 9886 1
+ 9307 9489
+ 9306 9890
+ 1763 9491
+ 9330 9892
= 9893 9353
= 9892 1
+ 9307 9311
+ 9308 9896
+ 1763 9334
+ 9331 9898
= 9899 9360
spec 9384 9311 9385
refl 9897
law 9902
subst 9900 9896 9818 9901 9903
+ 1763 9360
+ 9331 9382
= 9905 9906
+ 8521 8
+ 8521 1
+ 5 9909
= 9908 9910
all 9911
spec 34 9307 1410
spec 9912 9308 9913
spec 9907 9311 9914
subst 9895 9897 9819 9904 9915
refl 9891
law 9917
subst 9894 9890 9819 9916 9918
+ 1763 9353
+ 9330 9382
= 9920 9921
spec 9912 9306 9913
spec 9922 9489 9923
subst 9889 9891 9820 9919 9924
refl 9885
law 9926
subst 9888 9884 9820 9925 9927
+ 1763 9346
+ 9329 9382
= 9929 9930
spec 9912 64 9913
spec 9931 9811 9932
subst 9883 9885 9821 9928 9933
refl 9879
law 9935
subst 9882 9878 9821 9934 9936
+ 9737 1
+ 17 9382
= 9938 9939
spec 8594 9307 8595
spec 9940 9812 9941
subst 9817 9879 9822 9937 9942
subst 9817 9822 9735 9877 9943
* 51 9370
* 9804 9370
+ 9945 9946
* 51 9737
* 9807 9737
+ 9948 9949
= 9950 1
+ 9370 9946
+ 9737 9949
= 9953 9938
= 9949 1
+ 9306 9311
+ 9690 9956
+ 9330 9334
+ 9692 9958
= 9959 1
+ 9308 9956
+ 64 9961
+ 9331 9958
+ 9329 9963
= 9964 9346
+ 9331 9353
+ 9330 9360
= 9966 9967
+ 9421 1
+ 5 9969
= 9424 9970
all 9971
spec 34 9308 1410
spec 9972 9306 9973
spec 9968 9311 9974
refl 9962
law 9976
subst 9965 9961 9811 9975 9977
spec 9695 9956 9696
subst 9960 9962 9812 9978 9979
* 1076 9370
+ 9700 9981
* 5 9737
* 334 9737
+ 9983 9984
= 9985 1
+ 9690 9981
+ 9692 9984
= 9988 9693
= 9984 1
* 1076 5
* 1076 9307
+ 9991 9992
* 334 17
* 334 1763
+ 9994 9995
= 9996 1
+ 9306 9992
+ 9330 9995
= 9999 9353
= 9995 1
* 112 9307
* 1 10002
* 127 1763
* 5 10004
= 10005 59
= 10004 1
* 514 112
* 3291 127
= 10009 2661
refl 10008
law 10011
subst 10010 514 9307 9709 10012
= 1 10009
* 3291 1
* 127 431
= 10015 10016
spec 3591 17 3592
spec 10017 112 10018
subst 10014 10008 10002 10019 10012
subst 10007 10008 9544 10013 10020
subst 10007 9544 9310 9555 10021
refl 10003
law 10023
subst 10006 10002 9310 10022 10024
spec 3572 9307 3574
subst 10001 10003 9311 10025 10026
refl 9998
law 10028
subst 10000 9992 9311 10027 10029
+ 1 9995
= 9996 10031
= 9994 1
* 1 148
* 5 146
= 10035 59
spec 3577 5 3578
refl 10034
law 10038
subst 10036 148 9305 10037 10039
spec 3572 5 3574
subst 10033 10034 9306 10040 10041
refl 9993
law 10043
subst 10032 9991 9306 10042 10044
subst 9997 9998 9956 10030 10045
* 334 25
+ 9994 3570
= 10047 10048
* 17 385
* 10050 8
* 10050 5
* 10050 1
+ 10052 10053
= 10051 10054
all 10055
spec 74 1076 1410
spec 10056 5 10057
spec 10049 9307 10058
subst 9990 9993 9956 10046 10059
refl 9987
law 10061
subst 9989 9981 9956 10060 10062
+ 1 9984
= 9985 10064
refl 9982
law 10066
subst 10065 9700 9690 9705 10067
subst 9986 9987 9957 10063 10068
* 9807 1
+ 59 3570
= 10070 10071
spec 79 1076 8766
spec 10072 9370 10073
subst 9955 9982 9957 10069 10074
subst 9955 9957 9812 9980 10075
refl 9952
law 10077
subst 9954 9946 9812 10076 10078
+ 1 9949
= 9950 10080
= 9948 1
* 51 9307
+ 241 10083
* 51 1763
+ 4388 10085
= 10086 1
+ 5 10083
+ 17 10085
= 10089 25
spec 56 9307 1410
refl 10088
law 10092
subst 10090 10083 9307 10091 10093
+ 1 10085
= 10086 10095
spec 56 5 1410
refl 10084
law 10098
subst 10096 241 5 10097 10099
subst 10087 10088 9370 10094 10100
* 51 25
+ 4388 55
= 10102 10103
* 51 8
+ 241 55
= 10105 10106
all 10107
spec 74 51 1410
spec 10108 5 10109
spec 10104 9307 10110
subst 10082 10084 9370 10101 10111
refl 9947
law 10113
subst 10081 9945 9370 10112 10114
subst 9951 9952 9813 10079 10115
* 9808 1
+ 55 10070
= 10117 10118
spec 8855 9804 8856
spec 10119 9370 10120
subst 9810 9947 9813 10116 10121
subst 9810 9813 9735 9944 10122
* 9805 606
* 9808 9301
= 10125 10117
refl 10124
law 10127
subst 10126 606 9370 9713 10128
* 1 9301
= 9302 10130
= 304 1
+ 9804 51
+ 9807 51
= 10134 1
+ 51 1076
+ 1 10136
+ 5 229
+ 51 8
= 10138 10139
spec 34 1 1410
spec 33 51 10141
spec 10140 1076 10142
+ 1076 51
+ 1 10144
+ 334 51
+ 5 10146
= 10147 8
+ 334 1
+ 1 334
= 10149 10150
spec 15 1076 1410
spec 10151 51 10152
refl 10145
law 10154
subst 10148 10144 10136 10153 10155
+ 9807 1
+ 5 10149
= 10157 10158
spec 22 1076 8636
spec 10159 51 10160
subst 10135 10145 10137 10156 10161
subst 10135 10137 9805 10143 10162
s 9804
= 1 10134
+ 9804 0
s 10166
+ 9807 0
s 10168
= 10169 193
add0 9804
law 10171
refl 10167
law 10173
subst 10170 10166 9804 10172 10174
addS 9804 0
law 10176
subst 10135 10167 10164 10175 10177
refl 10133
law 10179
subst 10165 10133 10164 10178 10180
= 304 193
= 303 1
* 3644 1
* 3700 5
= 10185 1
+ 55 431
+ 241 2856
= 10188 1
+ 1 431
+ 5 2856
= 10191 8
refl 10190
law 10193
subst 10192 431 1076 3579 10194
+ 1 2856
= 10188 10196
refl 10187
law 10198
subst 10197 55 1 1762 10199
subst 10189 10190 9804 10195 10200
* 3700 1
+ 55 2754
= 10202 10203
spec 8855 112 8856
spec 10204 1 10205
subst 10186 10187 9804 10201 10206
= 303 64
refl 469
law 10209
subst 10208 300 3644 9683 10210
subst 10183 10184 9804 10207 10211
refl 605
law 10213
subst 10182 469 9804 10212 10214
subst 10132 10164 10133 10181 10215
subst 10132 10133 9805 10163 10216
refl 607
law 10218
subst 10131 605 9805 10217 10219
subst 9803 10124 9806 10129 10220
subst 9803 9806 9735 10123 10221
refl 608
law 10223
subst 9802 607 9735 10222 10224
subst 9304 9736 9317 9801 10225
subst 9304 9317 612 9731 10226
gen 10227
gen 10228
gen 10229
gen 10230
mp 617 9300 10231
intro 10232
imp 584 8041
all 10234
imp 10235 89
all 10236
imp 10237 89
imp 204 10238
all 10239
spec 10239 1 1410
spec 92 1 1410
mp 92 10241 10242
intro 10243
imp 468 8041
all 10245
imp 10246 89
all 10247
imp 10248 89
imp 219 10249
imp 10239 10250
all 10251
= 7 0
imp 10253 89
all 10254
imp 10255 89
imp 10256 595
all 10257
imp 10258 89
all 10259
imp 10260 89
imp 97 10261
ind 10239
* 6 112
s 10264
* 10265 1
* 262 0
s 10267
= 10266 10268
imp 10269 89
all 10270
imp 10271 89
imp 10256 10272
all 10273
spec 10259 0 1410
spec 181 1 1410
imp 97 186
imp 384 10277
imp 108 1425
imp 1355 10279
all 10280
spec 125 193 1410
spec 10281 0 10282
spec 10278 1 10283
mp 10256 10284 1410
spec 97 1 1410
mp 97 10285 10286
mp 180 10276 10287
intro 10288
dne 10289
intro 10290
gen 10291
mp 10274 10275 10292
intro 10293
intro 10294
mp 10262 10263 10295
spec 7257 5 7258
mp 102 10297 7260
mp 219 10298 1410
mp 204 1410 10299
= 7 302
imp 10301 89
all 10302
imp 10303 89
* 6738 17
s 10305
= 8051 10306
imp 10307 89
all 10308
imp 10309 89
imp 10304 10310
all 10311
imp 10312 89
all 10313
imp 10314 89
* 545 5
= 10316 8263
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
= 113 112
imp 10323 89
all 10324
imp 10325 89
* 674 5
= 10327 8274
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 8032 10334
imp 8202 10335
imp 6736 10336
imp 1259 10337
imp 1565 6782
imp 365 10339
all 10340
* 821 5
s 8299
= 10342 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 219 10350
imp 6863 10351
imp 10341 10352
imp 1967 10353
all 10354
= 59 276
imp 10356 89
all 10357
imp 10358 89
imp 529 10359
imp 365 10360
all 10361
* 853 5
* 5997 1
s 10364
= 10363 10365
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 219 10372
imp 540 10373
imp 10362 10374
imp 1971 10375
all 10376
all 10377
spec 561 112 1410
spec 10378 17 10379
spec 10355 17 10380
spec 10338 5 10381
mp 525 10382 1410
mp 536 10383 1410
spec 92 17 1410
mp 10326 10384 10385
mp 875 10386 1410
= 7 719
imp 10388 89
all 10389
imp 10390 89
* 8404 17
s 10392
= 8436 10393
imp 10394 89
all 10395
imp 10396 89
imp 10391 10397
all 10398
imp 10399 89
all 10400
imp 10401 89
= 7 923
imp 10403 89
all 10404
imp 10405 89
* 7007 1
* 7038 17
s 10408
= 10407 10409
imp 10410 89
all 10411
imp 10412 89
imp 10406 10413
all 10414
imp 10415 89
all 10416
imp 10417 89
* 127 10393
+ 10419 17
* 8404 10420
s 10421
= 8436 10422
imp 10423 89
all 10424
imp 10425 89
imp 10391 10426
all 10427
* 17 8263
+ 10429 1
spec 10416 10430 1410
* 853 1
= 10432 5
imp 10433 89
all 10434
imp 10435 89
s 8513
* 8100 10437
* 112 10437
+ 10439 5
* 6738 10440
s 10441
= 1 10422
* 8404 1
s 10444
* 127 10445
+ 10446 1
* 8404 10447
s 10448
* 8406 10445
= 10449 10450
* 7038 1
s 10452
* 5 10453
+ 10454 1
* 7038 10455
s 10456
* 7038 5
s 10458
* 10459 10453
= 10457 10460
all 10461
spec 572 6738 1410
spec 10462 112 10463
spec 10451 5 10464
refl 10442
law 10466
subst 10443 10442 10438 10465 10467
= 1 127
imp 10469 89
* 8406 10393
= 8436 10471
imp 10472 89
all 10473
imp 10474 89
* 7038 385
s 10476
= 10432 10477
imp 10478 89
all 10479
imp 10480 89
* 10477 5
= 10432 10482
imp 10483 89
all 10484
imp 10485 89
imp 10481 10486
= 8356 17
imp 10488 89
all 10489
imp 10490 89
= 8356 69
imp 10492 89
all 10493
imp 10494 89
imp 10491 10495
all 10496
* 193 256
s 10498
spec 442 10499 1410
spec 10497 8100 10500
spec 10487 10437 10501
= 7 385
imp 10503 89
all 10504
imp 10505 89
= 10407 10477
imp 10507 89
all 10508
imp 10509 89
imp 8433 10510
spec 10511 1 1410
spec 210 1 1410
spec 209 127 10513
spec 445 1 1410
spec 444 127 10515
mp 10391 10516 1410
mp 1329 10514 10517
mp 10470 10518 1410
mp 10506 10512 10519
mp 8440 10502 10520
mp 10475 1410 10521
intro 10522
* 7038 112
s 10524
* 10477 10525
= 10407 10526
imp 10527 89
all 10528
imp 10529 89
subst 2566 1 127 1410 2568
* 923 276
s 10532
* 10533 1
= 10534 5
imp 10535 89
all 10536
imp 10537 89
* 10437 8100
= 1 10471
* 8406 1
* 1 8406
= 10541 10542
spec 66 8100 1410
spec 10543 10437 10544
refl 10438
law 10546
subst 10540 10438 10539 10545 10547
* 5967 1
= 10549 10393
imp 10550 89
all 10551
imp 10552 89
= 10534 10525
imp 10554 89
all 10555
imp 10556 89
* 10525 5
= 10534 10558
imp 10559 89
all 10560
imp 10561 89
imp 10557 10562
* 1889 858
s 10564
* 10565 1
= 10566 17
imp 10567 89
all 10568
imp 10569 89
= 10566 69
imp 10571 89
all 10572
imp 10573 89
imp 10570 10574
all 10575
spec 442 5938 1410
spec 10576 10437 10577
spec 10563 8100 10578
* 5938 17
= 10580 10437
spec 10551 17 1410
mp 10581 10582 1410
intro 10583
mp 10553 10579 10584
subst 10538 10539 10438 10548 10585
subst 10530 127 1 10531 10586
mp 10475 1410 10587
intro 10588
mp 10470 10523 10589
intro 10590
dne 10591
subst 10436 10438 10442 10468 10592
intro 10593
gen 10594
mp 10428 10431 10595
intro 10596
mp 10418 1410 10597
intro 10598
gen 10599
mp 10319 1410 10600
intro 10601
dne 10602
mp 10402 1410 10603
intro 10604
gen 10605
mp 10322 10387 10606
intro 10607
dne 10608
mp 10315 1410 10609
intro 10610
gen 10611
mp 10237 10300 10612
intro 10613
dne 10614
intro 10615
intro 10616
gen 10617
mp 10252 10296 10618
mp 10240 10244 10619
intro 10620
intro 10621
gen 10622
gen 10623
mp 604 10233 10624
intro 10625
s 148
* 17 10627
+ 10628 5
* 112 10629
s 10630
= 10631 1
* 17 17
* 5 10633
* 1 10634
+ 4903 9329
+ 10635 10636
+ 51 10637
s 514
* 10639 10627
= 1 10640
= 10640 1
+ 51 9329
+ 51 4903
* 10643 10644
+ 51 9307
+ 51 9305
* 10646 10647
= 10648 1
+ 10635 9329
+ 10644 10650
* 5 9310
+ 10652 9307
+ 10647 10653
= 10654 1
+ 4903 10650
+ 51 10656
+ 9305 10653
+ 51 10658
= 10659 229
+ 10652 1
+ 9305 10661
+ 9305 1
+ 10652 10663
= 10662 10664
+ 5072 8
+ 5072 1
+ 5 10667
= 10666 10668
all 10669
spec 34 4903 1410
spec 10670 10635 10671
spec 10665 9329 10672
refl 10657
law 10674
subst 10660 10656 10637 10673 10675
+ 10647 1
+ 51 10663
= 10677 10678
+ 8851 1
= 10680 10139
all 10681
spec 23 51 1410
spec 10682 4903 10683
spec 10679 10650 10684
subst 10655 10657 10638 10676 10685
* 51 10644
* 9329 10644
+ 10687 10688
* 51 10647
* 9307 10647
+ 10690 10691
= 10692 1
+ 10644 10688
+ 10647 10691
= 10695 10677
= 10691 1
+ 9329 10635
+ 9307 1
+ 1 9307
= 10699 10700
spec 15 9329 1410
spec 10701 10635 10702
* 9329 4903
+ 9613 10704
* 9307 51
* 9307 9305
+ 10706 10707
= 10708 1
+ 9329 10704
+ 9307 10707
= 10711 10699
= 10707 1
* 1 10633
* 5 10714
* 5 9309
* 17 10716
= 10717 1
* 64 10633
spec 9622 10633 9623
* 59 10633
* 69 9309
* 1 9309
= 10722 10723
= 70 4903
spec 66 5 1410
spec 10725 1 10726
refl 10721
law 10728
subst 10724 59 64 10727 10729
= 1 10722
* 148 1
* 112 59
= 10732 10733
all 10734
spec 86 5 1410
spec 10735 1 10736
spec 84 10633 10737
subst 10731 10721 10715 10738 10729
subst 10718 10721 10719 10730 10739
subst 10718 10719 10635 10720 10740
* 17 4903
* 5 10742
* 112 9305
* 17 10744
= 10745 70
= 10744 1
* 4903 17
* 9305 1
* 5 431
= 10749 10750
spec 85 17 3573
spec 10751 17 10752
* 70 17
* 148 112
= 10755 1076
= 431 1076
spec 66 17 1410
spec 10757 1 10758
refl 10754
law 10760
subst 10756 70 4903 10759 10761
= 1 10755
spec 9552 1 9553
spec 10734 17 10764
subst 10763 10754 10742 10765 10761
subst 10747 10754 10748 10762 10766
subst 10747 10748 10714 10753 10767
refl 10743
law 10769
subst 10746 10742 10714 10768 10770
* 17 431
= 9640 10772
spec 10735 17 10736
spec 10773 4903 10774
subst 10713 10743 10715 10771 10775
subst 10713 10715 10635 10741 10776
refl 10710
law 10778
subst 10712 10704 10635 10777 10779
+ 1 10707
= 10708 10781
spec 53 9329 1410
refl 10705
law 10784
subst 10782 9613 9329 10783 10785
subst 10709 10710 10698 10780 10786
* 9307 229
+ 10706 9640
= 10788 10789
* 1763 8
* 1763 5
+ 10792 9549
= 10791 10793
all 10794
spec 74 9329 1410
spec 10795 51 10796
spec 10790 4903 10797
subst 10697 10705 10698 10787 10798
subst 10697 10698 10650 10703 10799
refl 10694
law 10801
subst 10696 10688 10650 10800 10802
+ 1 10691
= 10692 10804
= 10690 1
* 51 51
* 51 4903
+ 10807 10808
* 51 9305
+ 10807 10810
= 10811 1
+ 51 10808
+ 51 10810
= 10814 229
spec 56 4903 1410
refl 10813
law 10817
subst 10815 10808 4903 10816 10818
+ 1 10810
= 10811 10820
spec 56 51 1410
refl 10809
law 10823
subst 10821 10807 51 10822 10824
subst 10812 10813 10644 10819 10825
* 51 229
+ 10807 55
= 10827 10828
spec 10108 51 10109
spec 10829 4903 10830
subst 10806 10809 10644 10826 10831
refl 10689
law 10833
subst 10805 10687 10644 10832 10834
subst 10693 10694 10651 10803 10835
* 10646 1
+ 55 9640
= 10837 10838
spec 8855 9329 8856
spec 10839 10644 10840
subst 10649 10689 10651 10836 10841
subst 10649 10651 10638 10686 10842
* 10643 563
* 10646 10627
= 10845 10837
= 10627 1
+ 4903 51
+ 1 9305
= 10663 10849
spec 15 4903 1410
spec 10850 51 10851
s 4903
+ 9305 51
= 1 10854
= 10854 1
+ 4903 0
s 10857
+ 9305 0
s 10859
= 10860 193
add0 4903
law 10862
refl 10858
law 10864
subst 10861 10857 4903 10863 10865
addS 4903 0
law 10867
subst 10856 10858 10853 10866 10868
refl 10848
law 10870
subst 10855 10848 10853 10869 10871
= 10627 193
refl 563
law 10874
subst 10873 70 4903 10759 10875
subst 10847 10853 10848 10872 10876
subst 10847 10848 10644 10852 10877
refl 10844
law 10879
subst 10846 563 10644 10878 10880
* 1 10627
= 10640 10882
= 10639 1
+ 9329 51
spec 10701 51 10702
s 9329
+ 9307 51
= 1 10888
= 10888 1
+ 9329 0
s 10891
+ 9307 0
s 10893
= 10894 193
add0 9329
law 10896
refl 10892
law 10898
subst 10895 10891 9329 10897 10899
addS 9329 0
law 10901
subst 10890 10892 10887 10900 10902
refl 10885
law 10904
subst 10889 10885 10887 10903 10905
= 10639 193
spec 10757 5 10758
refl 568
law 10909
subst 10907 69 9329 10908 10910
subst 10884 10887 10885 10906 10911
subst 10884 10885 10643 10886 10912
refl 569
law 10914
subst 10883 568 10643 10913 10915
subst 10642 10844 10645 10881 10916
subst 10642 10645 10638 10843 10917
subst 10641 569 10638 10918 10915
+ 10637 51
+ 9305 9307
+ 10652 10921
+ 10922 51
= 10923 1
+ 51 10636
+ 10635 10925
+ 10652 229
+ 51 10661
= 10927 10928
* 17 9333
+ 10930 8
+ 10930 1
+ 5 10932
= 10931 10933
all 10934
spec 34 10635 1410
spec 10935 51 10936
spec 10929 10636 10937
+ 10636 51
+ 10635 10939
+ 10921 51
+ 10652 10941
= 10942 10661
= 10941 1
+ 4903 10643
+ 9305 229
= 10946 10678
spec 10670 51 10671
spec 10947 9329 10948
+ 4903 10885
+ 9305 10888
= 10951 10663
refl 10950
law 10953
subst 10952 10885 10643 10886 10954
+ 10921 1
+ 9305 10699
= 10956 10957
+ 5072 5
+ 10959 1
= 10960 10666
all 10961
spec 23 4903 1410
spec 10962 9329 10963
spec 10958 51 10964
subst 10944 10950 10945 10955 10965
subst 10944 10945 10925 10949 10966
refl 10940
law 10968
subst 10943 10939 10925 10967 10969
+ 10922 1
+ 10652 10956
= 10971 10972
+ 10930 5
+ 10974 1
= 10975 10931
all 10976
spec 23 10635 1410
spec 10977 10636 10978
spec 10973 51 10979
subst 10924 10940 10926 10970 10980
subst 10924 10926 10638 10938 10981
s 10637
= 1 10923
+ 10637 0
s 10985
+ 10922 0
s 10987
= 10988 193
add0 10637
law 10990
refl 10986
law 10992
subst 10989 10985 10637 10991 10993
addS 10637 0
law 10995
subst 10924 10986 10983 10994 10996
refl 10920
law 10998
subst 10984 10920 10983 10997 10999
= 10631 193
= 10630 1
* 1 9329
+ 11003 5
+ 1 11004
* 17 11005
* 5 9307
+ 11007 17
+ 5 11008
* 112 11009
= 11010 1
* 17 11004
+ 70 11012
* 112 11008
+ 148 11014
= 11015 1
+ 4903 11012
+ 9305 11014
= 11018 10663
= 11014 1
* 17 11003
+ 11021 69
* 112 11007
+ 11023 514
= 11024 1
+ 10635 69
+ 10652 514
= 11027 10661
refl 11026
law 11029
subst 11028 69 9329 10908 11030
+ 1 514
= 11024 11032
= 11023 1
* 17 9329
* 1 11035
* 5 10002
= 11037 59
= 10002 1
* 9329 17
spec 10773 17 10774
* 69 17
= 10008 1076
refl 11042
law 11044
subst 11043 69 9329 10908 11045
= 1 10008
* 514 1
* 112 70
= 11048 11049
spec 9552 5 9553
spec 11050 17 11051
subst 11047 11042 11035 11052 11045
subst 11039 11042 11040 11046 11053
subst 11039 11040 10634 11041 11054
refl 11036
law 11056
subst 11038 11035 10634 11055 11057
* 4903 9329
spec 10751 9329 10752
* 70 9329
* 148 9307
= 11062 9308
refl 11061
law 11064
subst 11063 70 4903 10759 11065
= 1 11062
spec 10734 9329 10764
subst 11067 11061 11021 11068 11065
subst 11034 11061 11059 11066 11069
subst 11034 11059 11036 11060 11070
subst 11034 11036 10635 11058 11071
refl 11022
law 11073
subst 11033 11021 10635 11072 11074
subst 11025 11026 10650 11031 11075
+ 11007 1
* 112 11077
+ 11023 431
= 11078 11079
spec 9522 11003 9523
spec 11080 5 11081
subst 11020 11022 10650 11076 11082
refl 11017
law 11084
subst 11019 11012 10650 11083 11085
+ 1 11014
= 11015 11087
refl 11013
law 11089
subst 11088 70 4903 10759 11090
subst 11016 11017 10656 11086 11091
spec 9522 1 9523
spec 8703 11004 11093
subst 11011 11013 10656 11092 11094
subst 11011 10656 10637 10673 11095
= 10630 431
= 10629 1
+ 11004 1
+ 11008 5
= 11100 1
+ 11003 13
+ 11007 8
+ 5 11077
= 11103 11104
* 17 1763
+ 11106 8
+ 11106 1
+ 5 11108
= 11107 11109
all 11110
spec 34 11003 1410
spec 11111 1 11112
spec 11105 5 11113
+ 11003 8
+ 11007 18
= 11116 11077
refl 11115
law 11118
subst 11117 8 13 8893 11119
+ 11008 1
+ 11007 25
= 11121 11122
+ 11106 5
+ 11124 1
= 11125 11107
all 11126
spec 23 11003 1410
spec 11127 5 11128
spec 11123 1 11129
subst 11101 11115 11102 11120 11130
subst 11101 11102 11005 11114 11131
= 10629 13
= 10628 1
* 5 10644
* 17 10647
= 11136 1
+ 5 11003
spec 8010 11003 8011
* 5 4903
+ 8687 11140
* 17 9305
+ 8690 11142
= 11143 1
+ 5 11140
+ 17 11142
= 11146 25
= 11142 1
* 64 17
spec 9622 17 9623
* 59 17
* 69 112
= 11152 1076
refl 11151
law 11154
subst 11153 59 64 10727 11155
= 1 11152
spec 84 17 10737
subst 11157 11151 11140 11158 11155
subst 11148 11151 11149 11156 11159
subst 11148 11149 11003 11150 11160
refl 11145
law 11162
subst 11147 11140 11003 11161 11163
+ 1 11142
= 11143 11165
refl 11141
law 11167
subst 11166 8687 5 3384 11168
subst 11144 11145 11138 11164 11169
spec 8719 4903 8720
subst 11137 11141 11138 11170 11171
subst 11137 11138 11004 11139 11172
= 10628 70
refl 564
law 11175
subst 11174 563 10644 10878 11176
subst 11134 11135 11004 11173 11177
refl 565
law 11179
subst 11133 564 11004 11178 11180
subst 11098 11099 11005 11132 11181
refl 566
law 11183
subst 11097 565 11005 11182 11184
subst 11002 11006 10637 11096 11185
refl 567
law 11187
subst 11001 566 10637 11186 11188
subst 10632 10983 10920 11000 11189
subst 10632 10920 10638 10982 11190
subst 10632 10638 569 10919 11191
gen 11192
gen 11193
gen 11194
mp 573 10626 11195
intro 11196
* 5314 5
* 5938 1
s 11199
= 11198 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
= 58 385
imp 11208 89
all 11209
spec 6735 193 1410
spec 421 1 1410
mp 421 11211 11212
= 113 127
imp 11214 89
all 11215
imp 11216 89
imp 790 186
imp 6591 11218
spec 10281 17 10282
spec 11219 112 11220
+ 193 5
= 11222 17
spec 582 5 1410
+ 6 17
= 11225 1
+ 51 13
+ 168 5
= 1 11228
= 11228 1
+ 3642 5
= 11231 1
+ 51 18
= 11233 229
refl 10139
law 11235
subst 11234 8 13 8893 11236
+ 3642 1
+ 51 25
= 11238 11239
spec 10682 5 10683
spec 11240 1 11241
subst 11232 10139 11227 11237 11242
= 11228 13
= 168 1
+ 5 51
spec 8010 51 8011
= 1 3670
= 3670 1
+ 5 0
s 11250
= 3678 193
add0 5
law 11253
refl 11251
law 11255
subst 11252 11250 5 11254 11256
addS 5 0
law 11258
subst 11249 11251 6 11257 11259
refl 11246
law 11261
subst 11248 11246 6 11260 11262
subst 11245 11246 8851 11247 11263
refl 7
law 11265
subst 11244 6 8851 11264 11266
subst 11230 10680 11227 11243 11267
subst 11229 7 11227 11268 11266
+ 229 5
spec 10682 1 10683
spec 10681 5 11271
= 11225 42
= 6 1
+ 1 51
spec 15 1 1410
spec 14 51 11276
= 1 11246
= 11246 1
+ 1 0
s 11280
= 11251 193
add0 1
law 11283
refl 11281
law 11285
subst 11282 11280 1 11284 11286
addS 1 0
law 11288
subst 11279 11281 193 11287 11289
refl 11275
law 11291
subst 11278 11275 193 11290 11292
subst 11274 11275 229 11277 11293
refl 11222
law 11295
subst 11273 193 229 11294 11296
subst 11226 11270 11227 11272 11297
subst 11226 11227 7 11269 11298
subst 11226 7 17 1410 11299
mp 11223 11224 11300
intro 11301
mp 584 11221 11302
mp 11217 11303 1410
mp 8032 11213 11304
* 6885 5
s 10549
= 11306 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
* 5314 1
* 5313 5313
* 5313 11316
s 11317
= 11315 11318
imp 11319 89
all 11320
= 229 5313
imp 11322 89
all 11323
imp 11324 89
spec 512 541 1410
= 229 303
imp 11327 89
all 11328
imp 11329 89
imp 365 11330
imp 8210 11331
spec 429 168 1410
spec 11332 385 11333
mp 8206 11334 8241
mp 1967 11335 1410
mp 11325 11326 11336
* 719 276
s 11338
* 11339 5
s 10534
= 11340 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
* 302 17
* 302 6884
* 11349 11350
+ 11351 5
* 6885 11352
= 11353 11307
imp 11354 89
all 11355
imp 11356 89
* 300 5313
* 2923 11358
+ 11359 1
spec 11346 11360 1410
* 5314 11360
* 5938 11359
s 11363
= 11362 11364
spec 11355 11359 1410
= 11353 1
* 5314 11359
+ 11368 11315
* 6885 11351
+ 11370 11306
= 11371 1
+ 11368 11318
* 6884 6884
* 6884 11374
s 11375
+ 11370 11376
= 11377 1
* 673 11359
s 11379
+ 11368 11380
* 5876 11351
s 11382
+ 11370 11383
= 11384 1
+ 5314 673
* 11386 11359
s 11387
+ 6885 5876
* 11389 11351
s 11390
* 1 11351
s 11392
= 11391 11393
= 1 5967
= 5967 1
+ 300 168
* 11397 256
s 11398
+ 302 300
* 11400 679
s 11401
= 11402 1
+ 5313 673
s 11404
= 1 11389
+ 6885 1
+ 6884 1
s 11408
= 11407 11409
spec 11 5313 1410
spec 11410 673 11411
refl 11386
law 11413
subst 11406 11386 11405 11412 11414
= 11402 193
* 11400 1
+ 726 469
= 11417 11418
+ 719 5
* 11420 1
+ 7486 59
= 11421 11422
all 11423
spec 80 300 1410
spec 11424 168 11425
spec 11419 256 11426
refl 11399
law 11428
subst 11416 11398 11404 11427 11429
subst 11403 11405 11386 11415 11430
s 3466
= 5967 11432
+ 300 17
s 11434
= 1 11400
addS 300 17
law 11437
refl 11397
law 11439
subst 11436 11397 11435 11438 11440
= 719 193
+ 302 112
= 1 11443
refl 11434
law 11445
subst 11444 11434 127 1410 11446
refl 302
law 11448
subst 11442 127 11434 11447 11449
subst 8862 11435 11397 11441 11450
refl 5938
law 11452
subst 11433 302 11397 11451 11453
subst 11396 11399 11386 11431 11454
subst 11395 5938 11386 11455 11453
refl 11388
law 11457
subst 11394 11386 5938 11456 11458
+ 11368 11379
s 11460
+ 11370 11382
s 11462
= 11463 193
= 1 11390
* 11389 1
* 6885 1
* 5876 1
+ 11467 11468
= 11466 11469
+ 11339 5
* 11471 1
* 11339 1
+ 11473 59
= 11472 11474
all 11475
spec 80 5314 1410
spec 11476 673 11477
spec 11470 11359 11478
refl 11387
law 11480
subst 11465 11387 11460 11479 11481
refl 11461
law 11483
subst 11464 11460 11387 11482 11484
addS 11368 11379
law 11486
subst 11385 11461 11388 11485 11487
subst 11385 11388 11364 11459 11488
+ 11370 193
= 11377 11490
= 1 11382
= 11382 1
* 168 2923
* 256 11358
* 11494 11495
* 679 11350
* 1 11497
= 11498 11375
* 300 11349
= 1 11500
= 11500 1
* 168 5
* 300 11503
* 300 17
* 302 11505
= 11506 726
refl 11504
law 11508
subst 11507 11503 256 1410 11509
+ 11007 9305
+ 9329 11511
+ 5 11512
= 1 11506
= 11506 1
+ 5 9329
* 3644 11516
* 3700 9312
= 11518 1
+ 11516 11511
+ 9312 1
+ 17 10699
= 11521 11522
spec 8594 9329 8595
spec 11523 11511 11524
* 51 11516
* 112 11516
+ 11526 11527
* 51 9312
* 127 9312
+ 11529 11530
= 11531 1
+ 11516 11527
+ 9312 11530
= 11534 11521
= 11530 1
+ 9305 11007
+ 1 5072
= 10667 11538
spec 15 9305 1410
spec 11539 11007 11540
* 112 9329
+ 148 11542
* 127 9307
+ 146 11544
= 11545 1
+ 9305 11542
+ 5072 11544
= 11548 10667
= 11544 1
* 5 514
* 17 3291
= 11552 70
refl 11551
law 11554
subst 11553 514 9307 9709 11555
* 9305 17
* 5072 1
* 17 2754
= 11558 11559
spec 10735 112 10736
spec 11560 17 11561
* 148 17
* 146 112
= 11564 1076
refl 11563
law 11566
subst 11565 148 9305 10037 11567
= 1 11564
* 146 1
* 127 70
= 11570 11571
spec 3591 5 3592
spec 11572 17 11573
subst 11569 11563 11542 11574 11567
subst 11550 11563 11557 11568 11575
subst 11550 11557 11551 11562 11576
subst 11550 11551 11007 11556 11577
refl 11547
law 11579
subst 11549 11542 11007 11578 11580
+ 1 11544
= 11545 11582
refl 11543
law 11584
subst 11583 148 9305 10037 11585
subst 11546 11547 11537 11581 11586
* 127 25
+ 146 2754
= 11588 11589
* 385 8
+ 3587 2759
= 11591 11592
all 11593
spec 74 112 1410
spec 11594 5 11595
spec 11590 9329 11596
subst 11536 11543 11537 11587 11597
subst 11536 11537 11511 11541 11598
refl 11533
law 11600
subst 11535 11527 11511 11599 11601
+ 1 11530
= 11531 11603
= 11529 1
* 51 9329
+ 241 11606
+ 4388 10083
= 11608 1
+ 5 11606
+ 17 10083
= 11611 25
spec 56 9329 1410
refl 11610
law 11614
subst 11612 11606 9329 11613 11615
+ 1 10083
= 11608 11617
refl 11607
law 11619
subst 11618 241 5 10097 11620
subst 11609 11610 11516 11616 11621
spec 10104 9329 10110
subst 11605 11607 11516 11622 11623
refl 11528
law 11625
subst 11604 11526 11516 11624 11626
subst 11532 11533 11520 11602 11627
spec 10204 11516 10205
subst 11519 11528 11520 11628 11629
subst 11519 11520 11513 11525 11630
* 3644 11503
* 3700 11505
= 11633 10202
= 11505 1
* 3642 5
* 3644 17
= 11637 1
+ 241 69
+ 4388 514
= 11640 1
+ 5 69
+ 17 514
= 11643 25
refl 11642
law 11645
subst 11644 69 9329 10908 11646
= 11640 11032
refl 11639
law 11649
subst 11648 241 5 10097 11650
subst 11641 11642 11516 11647 11651
= 10184 10187
spec 8855 17 8856
spec 11653 5 11654
subst 11638 11639 11516 11652 11655
= 11505 4903
refl 11503
law 11658
subst 11657 168 3642 3690 11659
subst 11635 11636 11516 11656 11660
refl 11632
law 11662
subst 11634 11503 11516 11661 11663
* 1 11505
= 11506 11665
subst 11666 300 3644 9683 11509
subst 11515 11632 11517 11664 11667
subst 11515 11517 11513 11631 11668
subst 11514 11504 11513 11669 11509
+ 5 9305
* 3642 11671
+ 17 5072
* 3644 11673
= 11674 1
+ 9329 11007
+ 11671 11676
+ 9307 11106
+ 11673 11678
= 11679 1
+ 9305 11676
+ 5 11681
+ 5072 11678
+ 17 11683
= 11684 25
= 11683 1
+ 9329 11537
+ 5072 11106
+ 9307 11688
= 11689 10699
refl 11687
law 11691
subst 11690 11537 11511 11541 11692
+ 5072 10699
+ 9307 10667
= 11694 11695
+ 931 8
+ 931 1
+ 5 11698
= 11697 11699
all 11700
spec 34 9305 1410
spec 11701 9329 11702
spec 11696 11007 11703
subst 11686 11687 11512 11693 11704
refl 11682
law 11706
subst 11685 11681 11512 11705 11707
+ 11673 1
+ 17 10667
= 11709 11710
spec 8594 9305 8595
spec 11711 11676 11712
subst 11680 11682 11513 11708 11713
* 51 11671
* 17 11671
+ 11715 11716
* 51 11673
* 112 11673
+ 11718 11719
= 11720 1
+ 11671 11716
+ 11673 11719
= 11723 11709
= 11719 1
+ 69 11142
* 112 5072
+ 514 11727
= 11728 1
+ 9329 11142
+ 9307 11727
= 11731 10699
= 11727 1
* 9329 112
spec 10773 112 10774
* 514 127
= 11736 2661
refl 11152
law 11738
subst 11737 69 9329 10908 11739
= 1 11736
spec 11050 112 11051
subst 11741 11152 11142 11742 11739
subst 11733 11152 11734 11740 11743
subst 11733 11734 11007 11735 11744
refl 11730
law 11746
subst 11732 11142 11007 11745 11747
+ 1 11727
= 11728 11749
refl 11726
law 11751
subst 11750 69 9329 10908 11752
subst 11729 11730 11676 11748 11753
* 112 25
+ 514 431
= 11755 11756
spec 9522 5 9523
spec 11757 9305 11758
subst 11725 11726 11676 11754 11759
refl 11722
law 11761
subst 11724 11716 11676 11760 11762
+ 1 11719
= 11720 11764
= 11718 1
+ 241 10810
* 51 5072
+ 4388 11768
= 11769 1
+ 5 10810
+ 17 11768
= 11772 25
spec 56 9305 1410
refl 11771
law 11775
subst 11773 10810 9305 11774 11776
+ 1 11768
= 11769 11778
refl 11767
law 11780
subst 11779 241 5 10097 11781
subst 11770 11771 11671 11777 11782
spec 10104 9305 10110
subst 11766 11767 11671 11783 11784
refl 11717
law 11786
subst 11765 11715 11671 11785 11787
subst 11721 11722 11677 11763 11788
spec 11653 11671 11654
subst 11675 11717 11677 11789 11790
subst 11675 11677 11513 11714 11791
* 3642 2923
* 3644 11349
= 11794 10184
= 11349 1
* 3644 5
* 3700 17
= 11798 1
+ 241 148
+ 4388 146
= 11801 1
+ 5 148
+ 17 146
= 11804 25
refl 11803
law 11806
subst 11805 148 9305 10037 11807
+ 1 146
= 11801 11809
refl 11800
law 11811
subst 11810 241 5 10097 11812
subst 11802 11803 11671 11808 11813
spec 10204 5 10205
subst 11799 11800 11671 11814 11815
= 11349 4903
refl 2923
law 11818
subst 11817 300 3644 9683 11819
subst 11796 11797 11671 11816 11820
refl 11793
law 11822
subst 11795 2923 11671 11821 11823
* 1 11349
= 11500 11825
refl 11494
law 11827
subst 11826 168 3642 3690 11828
subst 11502 11793 11672 11824 11829
subst 11502 11672 11513 11792 11830
subst 11502 11513 11504 11670 11831
subst 11502 11504 5313 11510 11832
subst 11501 11494 5313 11833 11828
* 6884 1
= 11835 11375
= 1 11497
= 11497 1
* 256 300
* 11839 5313
* 679 302
* 11841 6884
* 1 6884
= 11842 11843
* 679 1
= 11845 3466
spec 66 256 1410
spec 11846 300 11847
refl 11840
law 11849
subst 11844 11839 5313 11848 11850
= 1 11842
* 11841 1
* 679 726
= 11853 11854
* 276 5
* 11856 1
* 276 59
= 11857 11858
all 11859
spec 86 256 1410
spec 11860 300 11861
spec 11855 5313 11862
subst 11852 11840 11495 11863 11850
subst 11838 11840 11316 11851 11864
refl 11495
law 11866
subst 11837 11495 11316 11865 11867
refl 11317
law 11869
subst 11836 11316 11495 11868 11870
subst 11499 5313 11494 11834 11871
* 11349 1
* 5876 11873
* 11500 11845
= 11874 11875
* 5922 59
* 276 1
* 303 11878
= 11877 11879
all 11880
* 4302 59
* 1049 70
= 11882 11883
all 11884
all 11885
spec 520 168 1410
spec 11886 256 11887
spec 11881 2923 11888
spec 11876 11358 11889
subst 11493 11496 11317 11872 11890
refl 11379
law 11892
subst 11492 11379 11317 11891 11893
refl 11373
law 11895
subst 11491 11317 11379 11894 11896
subst 11378 11381 11364 11489 11897
+ 11370 1
= 11371 11899
refl 11369
law 11901
subst 11900 11315 11318 1410 11902
subst 11372 11373 11364 11898 11903
+ 11351 1
* 6885 11905
+ 11370 11467
= 11906 11907
* 11339 8
+ 11340 11473
= 11909 11910
all 11911
spec 74 5314 1410
spec 11912 11359 11913
spec 11908 1 11914
subst 11367 11369 11364 11904 11915
mp 11365 11366 11916
intro 11917
mp 11357 11361 11918
intro 11919
mp 11348 1410 11920
intro 11921
gen 11922
mp 11321 11337 11923
intro 11924
dne 11925
mp 11314 1410 11926
intro 11927
gen 11928
mp 11210 11305 11929
intro 11930
dne 11931
mp 11207 1410 11932
intro 11933
gen 11934
mp 218 1410 11935
intro 11936
dne 11937
intro 11938
intro 11939
intro 11940
intro 11941
gen 11942
gen 11943
gen 11944
gen 11945
mp 562 11197 11946
intro 11947
* 3291 69
= 11949 1
* 112 83
* 112 69
* 127 11952
= 11953 1
* 112 9621
* 146 148
= 1 11956
spec 11572 70 11573
refl 516
law 11959
subst 11957 516 11955 11958 11960
= 11953 2754
= 11952 1
* 17 148
= 1 11964
= 11964 1
= 11964 70
refl 9621
law 11968
subst 11967 70 4903 10759 11969
subst 11966 11140 11003 11161 11970
subst 11965 9621 11003 11971 11969
* 17 64
= 11542 1
* 1 69
= 11551 59
refl 11975
law 11977
subst 11976 69 9329 10908 11978
* 4903 5
spec 10751 5 10752
* 70 5
= 11563 4903
refl 11982
law 11984
subst 11983 70 4903 10759 11985
= 1 11563
spec 10734 5 10764
subst 11987 11982 11973 11988 11985
subst 11974 11982 11980 11986 11989
subst 11974 11980 11975 11981 11990
subst 11974 11975 11003 11979 11991
= 11952 431
refl 83
law 11994
subst 11993 59 64 10727 11995
subst 11963 11973 11003 11992 11996
subst 11963 11003 9621 11972 11997
refl 11951
law 11999
subst 11962 83 9621 11998 12000
subst 11954 11955 516 11961 12001
spec 10017 59 10018
subst 11950 11951 516 12002 12003
gen 12004
gen 12005
gen 12006
gen 12007
mp 521 11948 12008
intro 12009
spec 503 1 1410
mp 365 12011 1410
* 168 1
* 17 10633
s 12014
= 12013 12015
imp 12016 89
all 12017
imp 12018 89
s 59
* 6 12020
= 12021 507
spec 12017 12020 1410
s 64
* 193 12024
* 1 1
* 1 12026
s 12027
= 12025 12028
subst 2708 5 193 1410 2716
* 6 5
s 12031
* 5555 12032
= 12033 1
+ 12026 12027
+ 12026 12035
+ 12026 12036
+ 1 12037
+ 1 12038
+ 1 12039
+ 51 12040
+ 51 12041
* 193 193
* 193 12043
s 12044
* 6 6
* 6 12046
s 12047
= 1 12048
= 12048 1
+ 12041 51
+ 505 506
+ 505 12052
+ 505 12053
+ 5 12054
+ 5 12055
+ 5 12056
+ 51 12057
+ 12058 51
= 12059 1
+ 12040 51
+ 51 12061
+ 12057 51
+ 51 12063
= 12064 229
= 12063 1
+ 51 12039
+ 1 12067
spec 10140 12039 10142
+ 12039 51
+ 1 12070
+ 12056 51
+ 5 12072
= 12073 8
= 12072 1
+ 51 12038
+ 1 12076
spec 10140 12038 10142
+ 12038 51
+ 1 12079
+ 12055 51
+ 5 12081
= 12082 8
= 12081 1
+ 51 12037
+ 1 12085
spec 10140 12037 10142
+ 12037 51
+ 1 12088
+ 12054 51
+ 5 12090
= 12091 8
= 12090 1
+ 51 12036
+ 12026 12094
+ 505 229
+ 505 1
+ 51 12097
= 12096 12098
+ 10633 8
+ 10633 1
+ 5 12101
= 12100 12102
all 12103
spec 34 12026 1410
spec 12104 51 12105
spec 12099 12036 12106
+ 12036 51
+ 12026 12108
+ 12053 51
+ 505 12110
= 12111 12097
= 12110 1
+ 51 12035
+ 12026 12114
spec 12099 12035 12106
+ 12035 51
+ 12026 12117
+ 12052 51
+ 505 12119
= 12120 12097
= 12119 1
+ 51 12027
+ 12026 12123
spec 12099 12027 12106
+ 12027 51
+ 12026 12126
+ 506 51
+ 505 12128
= 12129 12097
+ 506 1
+ 1 506
= 12131 12132
spec 15 12027 1410
spec 12133 51 12134
refl 12127
law 12136
subst 12130 12126 12123 12135 12137
+ 12052 1
+ 505 12131
= 12139 12140
+ 10633 5
+ 12142 1
= 12143 12100
all 12144
spec 23 12026 1410
spec 12145 12027 12146
spec 12141 51 12147
subst 12122 12127 12124 12138 12148
subst 12122 12124 12114 12125 12149
refl 12118
law 12151
subst 12121 12117 12114 12150 12152
+ 12053 1
+ 505 12139
= 12154 12155
spec 12145 12035 12146
spec 12156 51 12157
subst 12113 12118 12115 12153 12158
subst 12113 12115 12094 12116 12159
refl 12109
law 12161
subst 12112 12108 12094 12160 12162
+ 12054 1
+ 505 12154
= 12164 12165
spec 12145 12036 12146
spec 12166 51 12167
subst 12093 12109 12095 12163 12168
subst 12093 12095 12085 12107 12169
refl 12089
law 12171
subst 12092 12088 12085 12170 12172
+ 12055 1
+ 5 12164
= 12174 12175
spec 22 12037 8636
spec 12176 51 12177
subst 12084 12089 12086 12173 12178
subst 12084 12086 12076 12087 12179
refl 12080
law 12181
subst 12083 12079 12076 12180 12182
+ 12056 1
+ 5 12174
= 12184 12185
spec 22 12038 8636
spec 12186 51 12187
subst 12075 12080 12077 12183 12188
subst 12075 12077 12067 12078 12189
refl 12071
law 12191
subst 12074 12070 12067 12190 12192
+ 12057 1
+ 5 12184
= 12194 12195
spec 22 12039 8636
spec 12196 51 12197
subst 12066 12071 12068 12193 12198
subst 12066 12068 12041 12069 12199
refl 12062
law 12201
subst 12065 12061 12041 12200 12202
+ 12058 1
+ 51 12194
= 12204 12205
spec 10682 12040 10683
spec 12206 51 12207
subst 12060 12062 12042 12203 12208
s 12041
= 1 12059
+ 12041 0
s 12212
+ 12058 0
s 12214
= 12215 193
add0 12041
law 12217
refl 12213
law 12219
subst 12216 12212 12041 12218 12220
addS 12041 0
law 12222
subst 12060 12213 12210 12221 12223
refl 12051
law 12225
subst 12211 12051 12210 12224 12226
= 12048 193
= 12047 1
+ 1 12026
+ 1 12230
+ 51 12231
* 229 12232
+ 5 505
+ 5 12234
+ 51 12235
* 8851 12236
= 12237 1
+ 1 12036
+ 12232 12239
+ 5 12053
+ 12236 12241
= 12242 1
+ 12231 12239
+ 51 12244
+ 12235 12241
+ 51 12246
= 12247 229
= 12246 1
+ 12230 12239
+ 1 12250
+ 12234 12241
+ 5 12252
= 12253 8
= 12252 1
+ 12026 12239
+ 1 12256
+ 505 12241
+ 5 12258
= 12259 8
+ 505 8
+ 5 12097
= 12261 12262
spec 12104 1 12105
spec 12263 12036 12264
refl 12257
law 12266
subst 12260 12256 12038 12265 12267
+ 12234 1
= 12269 12262
spec 22 12026 8636
spec 12270 12239 12271
subst 12255 12257 12039 12268 12272
refl 12251
law 12274
subst 12254 12250 12039 12273 12275
+ 12235 1
+ 5 12269
= 12277 12278
spec 22 12230 8636
spec 12279 12239 12280
subst 12249 12251 12040 12276 12281
refl 12245
law 12283
subst 12248 12244 12040 12282 12284
+ 12236 1
+ 51 12277
= 12286 12287
spec 10682 12231 10683
spec 12288 12239 12289
subst 12243 12245 12041 12285 12290
* 51 12232
* 1 12232
+ 12292 12293
* 51 12236
* 5 12236
+ 12295 12296
= 12297 1
+ 12232 12293
+ 12236 12296
= 12300 12286
= 12296 1
* 1 12231
+ 52 12303
* 5 12235
+ 8687 12305
= 12306 1
+ 1 12303
+ 5 12305
= 12309 8
= 12305 1
* 1 12230
+ 12026 12312
* 5 12234
+ 505 12314
= 12315 12097
* 5 8
+ 505 59
= 12317 12318
spec 73 1 8740
spec 12319 12026 12320
refl 12313
law 12322
subst 12316 12312 12035 12321 12323
spec 12319 12230 12320
subst 12311 12313 12036 12324 12325
refl 12308
law 12327
subst 12310 12303 12036 12326 12328
+ 1 12305
= 12306 12330
refl 12304
law 12332
subst 12331 52 1 8748 12333
subst 12307 12308 12239 12329 12334
spec 8755 12231 8756
subst 12302 12304 12239 12335 12336
refl 12299
law 12338
subst 12301 12293 12239 12337 12339
+ 1 12296
= 12297 12341
= 12295 1
* 51 12231
+ 10807 12344
* 51 12235
+ 10807 12346
= 12347 1
+ 51 12344
+ 51 12346
= 12350 229
= 12346 1
* 51 12230
+ 55 12353
* 51 12234
+ 241 12355
= 12356 1
+ 1 12353
+ 5 12355
= 12359 8
= 12355 1
* 51 12026
+ 55 12362
* 51 505
+ 241 12364
= 12365 1
+ 1 12362
+ 5 12364
= 12368 8
spec 56 12026 1410
refl 12367
law 12371
subst 12369 12362 12026 12370 12372
+ 1 12364
= 12365 12374
refl 12363
law 12376
subst 12375 55 1 1762 12377
subst 12366 12367 12230 12373 12378
spec 10108 1 10109
spec 10107 12026 12380
subst 12361 12363 12230 12379 12381
refl 12358
law 12383
subst 12360 12353 12230 12382 12384
+ 1 12355
= 12356 12386
refl 12354
law 12388
subst 12387 55 1 1762 12389
subst 12357 12358 12231 12385 12390
spec 10107 12230 12380
subst 12352 12354 12231 12391 12392
refl 12349
law 12394
subst 12351 12344 12231 12393 12395
+ 1 12346
= 12347 12397
refl 12345
law 12399
subst 12398 10807 51 10822 12400
subst 12348 12349 12232 12396 12401
spec 10829 12231 10830
subst 12343 12345 12232 12402 12403
refl 12294
law 12405
subst 12342 12292 12232 12404 12406
subst 12298 12299 12240 12340 12407
spec 8855 1 8856
spec 8854 12232 12409
subst 12238 12294 12240 12408 12410
subst 12238 12240 12041 12291 12411
* 229 12043
* 8851 12046
= 12414 8852
= 12046 1
* 229 229
* 8851 8851
= 12418 1
+ 229 12230
spec 10681 12230 11271
* 1 229
+ 10827 12422
* 51 8851
* 5 8851
+ 12424 12425
= 12426 1
+ 229 12422
+ 8851 12425
= 12429 10680
= 12425 1
+ 52 12026
+ 8687 505
+ 1 505
= 12433 12434
refl 12432
law 12436
subst 12435 52 1 8748 12437
spec 8755 1 8756
subst 12431 12432 12230 12438 12439
refl 12428
law 12441
subst 12430 12422 12230 12440 12442
+ 1 12425
= 12426 12444
= 12424 1
+ 10807 241
= 12447 1
+ 51 55
+ 51 241
= 12450 229
refl 12449
law 12452
subst 12451 55 1 1762 12453
+ 1 241
= 12447 12455
refl 10828
law 12457
subst 12456 10807 51 10822 12458
subst 12448 12449 229 12454 12459
spec 10829 1 10830
subst 12446 10828 229 12460 12461
refl 12423
law 12463
subst 12445 10827 229 12462 12464
subst 12427 12428 12420 12443 12465
spec 8854 229 12409
subst 12419 12423 12420 12466 12467
subst 12419 12420 12232 12421 12468
* 229 193
* 8851 6
= 12471 8852
refl 12470
law 12473
subst 12472 193 229 11294 12474
* 1 6
= 12046 12476
refl 12043
law 12478
subst 12477 193 229 11294 12479
subst 12416 12470 12417 12475 12480
subst 12416 12417 12232 12469 12481
refl 12413
law 12483
subst 12415 12043 12232 12482 12484
* 1 12046
= 12047 12486
refl 12044
law 12488
subst 12487 193 229 11294 12489
subst 12229 12413 12233 12485 12490
subst 12229 12233 12041 12412 12491
refl 12045
law 12493
subst 12228 12044 12041 12492 12494
subst 12050 12210 12051 12227 12495
subst 12050 12051 12042 12209 12496
subst 12049 12045 12042 12497 12494
+ 51 229
+ 51 12230
* 12499 12500
+ 51 8851
+ 51 12234
* 12502 12503
= 12504 1
+ 1 12239
+ 51 12506
+ 12500 12507
+ 5 12241
+ 51 12509
+ 12503 12510
= 12511 1
+ 12230 12507
+ 51 12513
+ 12234 12510
+ 51 12515
= 12516 229
= 12515 1
+ 12026 12507
+ 1 12519
+ 505 12510
+ 5 12521
= 12522 8
= 12521 1
+ 12026 12506
+ 51 12525
+ 505 12509
+ 51 12527
= 12528 229
= 12527 1
spec 12263 12239 12264
subst 12530 12257 12039 12268 12531
refl 12526
law 12533
subst 12529 12525 12039 12532 12534
spec 12099 12506 12106
subst 12524 12526 12067 12535 12536
refl 12520
law 12538
subst 12523 12519 12067 12537 12539
spec 12270 12507 12271
subst 12518 12520 12068 12540 12541
subst 12518 12068 12041 12069 12542
refl 12514
law 12544
subst 12517 12513 12041 12543 12545
+ 12503 1
+ 51 12269
= 12547 12548
spec 10682 12230 10683
spec 12549 12507 12550
subst 12512 12514 12042 12546 12551
* 51 12500
* 229 12500
+ 12553 12554
* 51 12503
* 8851 12503
+ 12556 12557
= 12558 1
+ 12500 12554
+ 12503 12557
= 12561 12547
= 12557 1
+ 1 12035
+ 12500 12564
+ 5 12052
+ 12503 12566
= 12567 1
+ 12230 12564
+ 51 12569
+ 12234 12566
+ 51 12571
= 12572 229
= 12571 1
+ 12026 12564
+ 1 12575
+ 505 12566
+ 5 12577
= 12578 8
spec 12263 12035 12264
refl 12576
law 12581
subst 12579 12575 12239 12580 12582
spec 12270 12564 12271
subst 12574 12576 12506 12583 12584
refl 12570
law 12586
subst 12573 12569 12506 12585 12587
spec 12549 12564 12550
subst 12568 12570 12507 12588 12589
* 1 12500
+ 12553 12591
* 5 12503
+ 12556 12593
= 12594 1
+ 12500 12591
+ 12503 12593
= 12597 12547
= 12593 1
+ 52 12312
+ 8687 12314
= 12601 1
+ 1 12312
+ 5 12314
= 12604 8
refl 12603
law 12606
subst 12605 12312 12035 12321 12607
+ 1 12314
= 12601 12609
refl 12600
law 12611
subst 12610 52 1 8748 12612
subst 12602 12603 12564 12608 12613
spec 8755 12230 8756
subst 12599 12600 12564 12614 12615
refl 12596
law 12617
subst 12598 12591 12564 12616 12618
+ 1 12593
= 12594 12620
= 12556 1
+ 10807 12353
+ 10807 12355
= 12624 1
+ 51 12353
+ 51 12355
= 12627 229
refl 12626
law 12629
subst 12628 12353 12230 12382 12630
= 12624 12386
refl 12623
law 12633
subst 12632 10807 51 10822 12634
subst 12625 12626 12500 12631 12635
spec 10829 12230 10830
subst 12622 12623 12500 12636 12637
refl 12592
law 12639
subst 12621 12553 12500 12638 12640
subst 12595 12596 12565 12619 12641
spec 8854 12500 12409
subst 12563 12592 12565 12642 12643
subst 12563 12565 12507 12590 12644
refl 12560
law 12646
subst 12562 12554 12507 12645 12647
+ 1 12557
= 12558 12649
refl 12555
law 12651
subst 12650 12553 12500 12638 12652
subst 12559 12560 12508 12648 12653
* 12502 1
+ 55 8852
= 12655 12656
spec 8855 229 8856
spec 12657 12500 12658
subst 12505 12555 12508 12654 12659
subst 12505 12508 12042 12552 12660
* 193 1
s 12662
* 12499 12663
* 12502 12032
= 12665 12655
= 12032 1
+ 12230 51
+ 12234 51
= 12669 1
+ 51 12026
+ 1 12671
spec 10140 12026 10142
+ 12026 51
+ 1 12674
+ 505 51
+ 5 12676
= 12677 8
= 12097 12434
spec 15 12026 1410
spec 12679 51 12680
refl 12675
law 12682
subst 12678 12674 12671 12681 12683
spec 12270 51 12271
subst 12670 12675 12672 12684 12685
subst 12670 12672 12500 12673 12686
s 12230
= 1 12669
+ 12230 0
s 12690
+ 12234 0
s 12692
= 12693 193
add0 12230
law 12695
refl 12691
law 12697
subst 12694 12690 12230 12696 12698
addS 12230 0
law 12700
subst 12670 12691 12688 12699 12701
refl 12668
law 12703
subst 12689 12668 12688 12702 12704
= 12032 193
= 12031 1
* 229 1
* 8851 5
= 12709 1
+ 55 12026
+ 241 505
= 12712 12434
refl 12711
law 12714
subst 12713 55 1 1762 12715
spec 8854 1 12409
subst 12710 12711 12230 12716 12717
= 12031 64
refl 12662
law 12720
subst 12719 193 229 11294 12721
subst 12707 12708 12230 12718 12722
refl 12663
law 12724
subst 12706 12662 12230 12723 12725
subst 12667 12688 12668 12705 12726
subst 12667 12668 12500 12687 12727
refl 12664
law 12729
subst 12666 12663 12500 12728 12730
* 1 12032
= 12033 12732
s 193
= 5555 1
+ 229 51
+ 8851 51
= 12737 1
+ 51 11275
+ 51 11246
= 12740 229
refl 12739
law 12742
subst 12741 11275 229 11277 12743
spec 10681 51 11271
subst 12738 12739 12499 12744 12745
s 229
= 1 12737
+ 229 0
s 12749
+ 8851 0
s 12751
= 12752 193
add0 229
law 12754
refl 12750
law 12756
subst 12753 12749 229 12755 12757
addS 229 0
law 12759
subst 12738 12750 12747 12758 12760
refl 12736
law 12762
subst 12748 12736 12747 12761 12763
= 5555 193
refl 12734
law 12766
subst 12765 193 229 11294 12767
subst 12735 12747 12736 12764 12768
subst 12735 12736 12499 12746 12769
* 12734 12663
refl 12771
law 12772
subst 12733 12734 12499 12770 12773
subst 12034 12664 12501 12731 12774
subst 12034 12501 12042 12661 12775
subst 12034 12042 12045 12498 12776
subst 12029 193 5 12030 12777
mp 12022 12023 12778
intro 12779
mp 12019 1410 12780
intro 12781
gen 12782
mp 196 12012 12783
intro 12784
dne 12785
intro 12786
gen 12787
mp 513 12010 12788
intro 12789
spec 198 1 1410
mp 365 2556 1410
mp 2552 12792 2569
intro 12793
mp 192 12791 12794
intro 12795
gen 12796
mp 504 12790 12797
intro 12798
imp 491 89
all 12800
= 7278 17
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 771 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
* 193 5
spec 481 12812 1410
spec 12811 17 12813
imp 779 89
all 12815
imp 12816 89
spec 12815 1 1410
imp 7285 779
* 542 1
+ 12820 5
= 12821 256
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 5037 12826
imp 12827 89
imp 12828 5046
all 12829
= 484 679
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 266 12835
imp 12836 89
= 679 268
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 266 12842
imp 12843 89
imp 12837 12844
all 12845
all 12846
spec 495 112 1410
spec 12847 17 12848
spec 12830 5 12849
spec 12819 1 12850
mp 491 12851 1410
mp 275 12818 12852
intro 12853
mp 12817 1410 12854
intro 12855
gen 12856
mp 12801 12814 12857
intro 12858
dne 12859
gen 12860
gen 12861
gen 12862
mp 502 12799 12863
intro 12864
mp 490 1410 7424
intro 12866
dne 12867
mp 266 1410 12868
mp 488 1410 1410
intro 12870
intro 12871
mp 490 1410 12872
intro 12873
dne 12874
spec 625 1 1410
= 385 1
= 1 7437
subst 12878 484 127 1410 7448
subst 12877 484 268 7449 12879
mp 269 12876 12880
intro 12881
mp 627 1410 12882
intro 12883
gen 12884
mp 487 12875 12885
intro 12886
dne 12887
mp 272 12869 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
gen 12894
mp 496 12865 12895
intro 12896
= 470 168
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 468 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 480 12907
all 12908
= 7 168
imp 12910 89
all 12911
imp 12912 89
+ 12013 5
= 12914 0
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12913 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
ind 480
+ 58 0
= 12926 0
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 421 12931
imp 12932 89
spec 12922 0 1410
mp 421 1410 11212
* 193 0
+ 12936 0
= 12937 0
spec 12928 0 1410
* 6 0
+ 12940 0
= 12941 1
mul0 193
law 12943
add0 12936
law 12945
subst 12942 12936 0 12944 12946
mp 12938 12939 12947
intro 12948
mp 12930 12935 12949
intro 12950
mp 12933 12934 12951
intro 12952
mp 12924 12925 12953
+ 726 5
= 12955 300
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 10304 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
mp 474 1410 1410
intro 12966
intro 12967
mp 476 1410 12968
intro 12969
dne 12970
+ 7486 5
= 12972 302
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 10391 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
= 6 300
imp 12983 89
= 5252 302
imp 12985 89
all 12986
imp 12987 89
+ 726 168
= 12989 300
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12988 12994
imp 12995 89
spec 12980 6 1410
imp 11245 89
= 5257 5
imp 12999 89
all 13000
imp 13001 89
imp 12998 13002
imp 1425 13003
spec 210 6 1410
spec 13004 300 13005
mp 6612 13006 1410
mp 12984 13007 1410
mp 12988 1410 13008
+ 469 6
= 13010 168
spec 12991 1 1410
+ 303 168
= 13013 1
s 470
s 7470
= 13016 193
refl 13015
law 13018
subst 13017 470 17 1410 13019
addS 469 5
law 13021
subst 13014 13015 168 13020 13022
mp 13011 13012 13023
intro 13024
mp 12993 13009 13025
intro 13026
mp 12996 12997 13027
intro 13028
mp 12982 1410 13029
intro 13030
+ 726 0
= 13032 300
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 8210 13037
imp 13038 89
spec 12980 0 1410
spec 421 112 1410
mp 8210 1410 13041
* 300 193
+ 13043 0
= 13044 168
spec 13034 193 1410
+ 7909 0
= 13047 1
+ 469 300
= 7754 1
+ 64 1
+ 64 168
= 13051 13052
= 1 302
= 1 168
refl 6
law 13056
subst 13055 6 300 1410 13057
refl 300
law 13059
subst 13054 300 6 13058 13060
+ 58 6
refl 13062
law 13063
subst 13053 6 300 13061 13064
subst 13050 13010 168 13023 13065
mulS 300 1
law 13067
add0 13043
law 13069
subst 13048 13043 13049 13068 13070
subst 13048 13049 168 13066 13071
mp 13045 13046 13072
intro 13073
mp 13036 13042 13074
intro 13075
mp 13039 13040 13076
intro 13077
mp 12982 1410 13078
intro 13079
mp 12984 13031 13080
intro 13081
dne 13082
mp 12982 1410 13083
intro 13084
gen 13085
mp 473 12971 13086
intro 13087
dne 13088
intro 13089
mp 476 1410 7644
intro 13091
dne 13092
mp 468 13090 13093
mp 12965 1410 13094
intro 13095
gen 13096
mp 479 1410 13097
intro 13098
dne 13099
intro 13100
gen 13101
mp 12909 12954 13102
gen 13103
mp 482 12897 13104
intro 13105
= 8 300
imp 13107 89
all 13108
imp 13109 89
imp 13110 450
imp 365 13111
all 13112
imp 13113 454
imp 13114 89
imp 13115 89
imp 365 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 462 13121
all 13122
imp 1408 450
imp 365 13124
all 13125
imp 13126 200
imp 13127 89
imp 13128 89
imp 365 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
ind 462
= 59 168
imp 13136 89
all 13137
imp 13138 89
imp 1408 13139
imp 365 13140
all 13141
imp 102 89
imp 13142 13143
imp 13144 89
imp 13145 89
imp 421 13146
imp 13147 89
spec 13132 193 1410
= 229 0
imp 13150 89
all 13151
imp 13152 89
spec 181 0 1410
spec 1707 1 1708
spec 1706 0 13155
mp 365 13156 1410
mp 1408 13157 1410
mp 13153 13154 13158
intro 13159
dne 13160
intro 13161
intro 13162
gen 13163
mp 13142 1410 13164
mp 102 13165 7260
intro 13166
mp 13145 12935 13167
intro 13168
mp 13148 13149 13169
intro 13170
mp 13134 13135 13171
= 8 302
imp 13173 89
all 13174
imp 13175 89
imp 13176 450
imp 365 13177
all 13178
imp 790 89
imp 13179 13180
imp 13181 89
imp 13182 89
imp 365 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
* 5 168
= 229 13189
imp 13190 89
all 13191
imp 13192 89
* 17 300
= 59 13194
imp 13195 89
all 13196
imp 13197 89
imp 13110 13198
imp 365 13199
all 13200
= 113 13189
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13201 13206
imp 13207 89
imp 13208 89
imp 13193 13209
imp 13210 89
spec 13186 12476 1410
= 229 168
imp 13213 89
all 13214
imp 13215 89
spec 428 6 2718
mp 365 13217 1410
spec 421 5 1410
mp 13216 13218 13219
mp 13193 1410 13220
imp 13055 89
= 70 112
imp 13223 89
all 13224
imp 13225 89
= 70 148
imp 13227 89
all 13228
imp 13229 89
imp 13226 13230
spec 442 1 1410
spec 441 5 13232
spec 13231 168 13233
imp 529 577
imp 365 13235
spec 13236 1 1410
mp 365 13237 1410
spec 444 17 10515
spec 209 168 10513
mp 13110 13240 1410
mp 13222 13241 1410
mp 468 13239 13242
mp 333 13238 13243
mp 450 13234 13244
mp 13198 1410 13245
intro 13246
= 64 13189
spec 13196 5 1410
= 4903 13194
subst 2566 1 168 1410 2568
* 1 300
= 469 13252
spec 66 168 1410
spec 13253 5 13254
subst 13250 168 1 13251 13255
mp 13248 13249 13256
intro 13257
mp 13198 1410 13258
intro 13259
mp 13222 13247 13260
intro 13261
dne 13262
intro 13263
intro 13264
gen 13265
mp 13201 1410 13266
= 8 13189
imp 13268 89
all 13269
imp 13270 89
spec 6401 1 6402
spec 8151 12476 13272
mp 121 13273 1410
spec 371 1 1410
spec 370 6 13275
mp 13216 13276 13219
mp 13271 13274 13277
mp 13205 13267 13278
intro 13279
mp 13208 13221 13280
intro 13281
mp 13211 13212 13282
intro 13283
intro 13284
mp 121 1410 1410
intro 13286
intro 13287
mp 455 1410 13288
intro 13289
dne 13290
mp 121 13285 13291
intro 13292
mp 453 1410 1410
intro 13294
intro 13295
mp 455 1410 13296
intro 13297
dne 13298
mp 453 13293 13299
intro 13300
mp 456 1410 1410
intro 13302
intro 13303
mp 458 1410 13304
intro 13305
dne 13306
mp 456 13301 13307
intro 13308
mp 458 1410 6569
intro 13310
dne 13311
mp 365 13309 13312
intro 13313
mp 459 13314 1410
mp 13188 1410 13315
intro 13316
gen 13317
mp 461 1410 13318
intro 13319
dne 13320
intro 13321
gen 13322
mp 13123 13172 13323
gen 13324
mp 464 13106 13325
intro 13326
+ 3670 1
= 13328 11246
imp 13329 89
all 13330
imp 13331 89
= 3725 18
imp 13333 89
all 13334
imp 13335 89
imp 13336 8149
all 13337
spec 166 5 1410
spec 13338 1 13339
spec 164 51 13340
= 169 11246
imp 13342 89
all 13343
imp 13344 89
= 13328 168
imp 13346 89
all 13347
imp 13348 89
+ 3675 1
= 13350 300
imp 13351 89
all 13352
imp 13353 89
= 13350 5
imp 13355 89
all 13356
imp 13357 89
imp 1425 13358
imp 13354 13359
+ 3712 1
= 13361 17
imp 13362 89
all 13363
imp 13364 89
= 13361 5
imp 13366 89
all 13367
imp 13368 89
imp 108 13369
imp 13365 13370
all 13371
spec 125 11246 1410
spec 13372 6 13373
spec 13360 11275 13374
= 11246 6
imp 11249 13358
spec 110 11246 1410
spec 13377 6 13378
subst 13055 6 8851 11264 13057
subst 11249 8851 6 13380 11247
mp 13376 13379 13381
mp 13349 13375 13382
= 7 11246
imp 13384 89
all 13385
imp 13386 89
= 301 168
imp 13388 89
all 13389
imp 13390 89
imp 186 1425
imp 13391 13392
spec 1434 193 1435
spec 13393 11275 13394
mp 173 13395 1410
= 193 11275
imp 11274 186
spec 110 193 1410
spec 13398 11275 13399
subst 11278 11275 229 11277 11292
subst 11274 229 11275 13401 11294
mp 13397 13400 13402
mp 13387 13396 13403
mp 13345 13383 13404
mp 13332 13341 13405
intro 13406
gen 13407
gen 13408
mp 446 13327 13409
intro 13410
= 2754 514
imp 13412 89
all 13413
imp 13414 89
* 112 64
= 13416 69
spec 13413 64 1410
* 127 9329
= 13419 1
* 431 5
* 2856 17
= 13422 4903
refl 13421
law 13424
subst 13423 431 17 1410 13425
= 1 13422
spec 3586 5 3593
subst 13427 13421 13416 13428 13425
subst 13420 13421 69 13426 13429
mp 13417 13418 13430
intro 13431
mp 13415 1410 13432
intro 13433
gen 13434
mp 434 1410 13435
intro 13436
dne 13437
intro 13438
gen 13439
gen 13440
gen 13441
mp 443 13411 13442
intro 13443
+ 10807 1
= 13445 69
imp 13446 89
all 13447
imp 13448 89
= 229 10807
imp 13450 89
all 13451
imp 13452 89
= 13445 5
imp 13454 89
all 13455
imp 13456 89
imp 13457 365
imp 13453 13458
spec 1707 10807 1708
spec 13459 59 13460
= 51 10807
= 51 1
imp 13463 365
spec 110 51 1410
spec 13464 10807 13465
= 1 10807
refl 10807
law 13468
subst 13467 10807 51 10822 13469
mp 13462 13466 13470
mp 13453 13461 13471
= 13445 148
imp 13473 89
all 13474
imp 13475 89
imp 365 13476
imp 654 13477
= 8221 2856
imp 13479 89
all 13480
imp 13481 89
imp 108 13482
imp 525 13483
all 13484
spec 8236 5 8237
spec 13485 51 13486
spec 13478 1 13487
mp 233 13488 1410
mp 365 13489 1410
mp 13449 13472 13490
intro 13491
intro 13492
gen 13493
gen 13494
mp 430 13444 13495
intro 13496
imp 97 421
spec 175 0 1410
spec 13498 1 13499
mp 97 13500 10286
gen 13501
mp 422 13497 13502
intro 13503
= 51 248
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 246 13509
imp 13510 89
= 51 268
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 266 13516
imp 13517 89
s 334
+ 13519 1
= 13520 282
imp 13521 89
all 13522
imp 13523 89
+ 287 334
= 51 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13524 13530
imp 13531 89
imp 13518 13532
imp 384 13533
all 13534
all 13535
imp 13511 89
imp 13536 13537
imp 13538 89
imp 13539 89
imp 13511 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
spec 414 51 1410
s 10807
= 224 13547
imp 13548 89
all 13549
imp 13550 89
* 1 13547
+ 13552 51
= 51 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13551 13558
imp 13559 89
* 168 51
s 13561
= 7 13562
imp 13563 89
all 13564
imp 13565 89
* 1 13562
+ 13567 5
= 51 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
s 9305
+ 13576 1
* 280 51
s 13578
= 13577 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 9305
= 51 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
imp 13575 13592
imp 384 13593
all 13594
all 13595
imp 13560 89
imp 13596 13597
imp 13598 89
imp 13599 89
imp 13560 13600
imp 13601 89
spec 13543 51 1410
+ 223 0
= 13604 13547
spec 13549 0 1410
= 13604 1
+ 51 51
= 1 13547
= 13547 1
= 1 13608
= 13608 1
+ 51 0
s 13613
= 13614 193
add0 51
law 13616
refl 13614
law 13618
subst 13615 13613 51 13617 13619
addS 51 0
law 13621
subst 13612 13614 223 13620 13622
refl 13608
law 13624
subst 13611 13608 223 13623 13625
= 13547 193
refl 13547
law 13628
subst 13627 10807 51 10822 13629
subst 13610 223 13608 13626 13630
subst 13609 13547 13608 13631 13629
+ 13608 0
add0 13608
law 13634
= 13604 11280
refl 13604
law 13637
subst 13636 223 13608 13626 13638
subst 13607 13633 13608 13635 13639
subst 13607 13608 13547 13632 13640
mp 13605 13606 13641
intro 13642
mp 13551 1410 13643
* 0 13547
+ 13645 51
= 51 13646
spec 13555 0 1410
= 1 13646
= 13646 1
+ 0 51
spec 3 51 1410
= 13646 11275
= 13645 1
* 0 13608
spec 49 13608 1410
= 13645 48
refl 13645
law 13658
subst 13657 13547 13608 13631 13659
subst 13654 13655 0 13656 13660
refl 13646
law 13662
subst 13653 13645 0 13661 13663
subst 13650 13651 51 13652 13664
subst 13649 13646 51 13665 13663
mp 13647 13648 13666
intro 13667
mp 13557 13644 13668
intro 13669
mp 13560 1410 13670
mp 13596 1410 6663
mp 13560 13672 13670
intro 13673
mp 13599 13671 13674
intro 13675
mp 13602 13603 13676
intro 13677
mp 13545 13546 13678
intro 13679
gen 13680
mp 417 13504 13681
intro 13682
+ 148 1
= 13684 17
imp 13685 89
all 13686
imp 13687 89
= 113 148
imp 13689 89
all 13690
imp 13691 89
= 128 146
imp 13693 89
all 13694
imp 13695 89
= 147 5
imp 13697 89
all 13698
imp 13699 89
imp 13700 790
imp 13696 13701
spec 6401 70 6402
spec 13702 5 13703
= 128 2856
imp 13705 89
all 13706
imp 13707 89
imp 365 13708
spec 371 17 1410
spec 13709 1 13710
imp 2553 365
imp 97 13712
spec 210 0 1410
spec 13713 1 13714
mp 97 13715 10286
refl 0
law 13717
subst 191 0 1 1410 13718
mp 191 1410 13719
intro 13720
mp 2553 13716 13721
mp 365 13711 13722
mp 13692 13704 13723
= 148 1
imp 13725 13700
spec 110 70 1410
spec 13726 5 13727
mp 373 13728 1410
mp 13688 13724 13729
intro 13730
* 17 0
mul0 17
law 13733
= 148 431
refl 70
law 13736
subst 13735 1 0 1410 13737
subst 13725 13732 0 13734 13738
= 1 148
subst 13740 70 5 1410 13737
subst 3994 70 0 13739 13741
mp 239 1410 13742
intro 13743
mp 192 13731 13744
mp 117 1410 13745
intro 13746
gen 13747
mp 375 1410 13748
intro 13749
dne 13750
intro 13751
intro 13752
gen 13753
gen 13754
mp 380 13683 13755
intro 13756
+ 8690 1
= 13758 69
imp 13759 89
all 13760
imp 13761 89
= 25 8690
imp 13763 89
all 13764
imp 13765 89
= 113 9509
imp 13767 89
all 13768
imp 13769 89
+ 9509 1
= 13771 5
imp 13772 89
all 13773
imp 13774 89
imp 13775 121
imp 13770 13776
spec 8152 8687 8153
spec 13777 59 13778
= 5 8687
imp 3994 121
spec 110 5 1410
spec 13781 8687 13782
= 1 8690
refl 8687
law 13785
subst 13784 8687 5 3384 13786
mp 13780 13783 13787
mp 13766 13779 13788
= 13771 148
imp 13790 89
all 13791
imp 13792 89
imp 365 13793
imp 10326 13794
= 147 2856
imp 13796 89
all 13797
imp 13798 89
imp 108 13799
imp 8202 13800
all 13801
= 1273 112
imp 13803 89
all 13804
imp 13805 89
* 385 17
+ 13807 1
= 13808 148
imp 13809 89
all 13810
imp 13811 89
imp 108 13812
imp 13806 13813
all 13814
all 13815
spec 157 5 1410
spec 13816 5 13817
spec 13802 51 13818
spec 13795 1 13819
mp 6604 13820 6606
mp 365 13821 1410
mp 13762 13789 13822
intro 13823
gen 13824
gen 13825
mp 372 13757 13826
intro 13827
mp 352 1410 1410
intro 13829
intro 13830
mp 354 1410 13831
intro 13832
dne 13833
mp 349 1410 1410
intro 13835
intro 13836
mp 351 13834 13837
intro 13838
dne 13839
mp 228 13840 1410
mp 233 13841 1410
intro 13842
intro 13843
intro 13844
gen 13845
gen 13846
gen 13847
mp 361 13828 13848
intro 13849
imp 2566 89
spec 209 5 10513
imp 454 333
spec 206 5 1410
spec 13853 1 13854
mp 200 13855 1410
mp 204 13852 13856
spec 13781 1 13782
subst 2566 1 5 1410 2568
mp 104 13858 13859
mp 108 1410 13860
intro 13861
mp 13851 13857 13862
intro 13863
gen 13864
gen 13865
mp 222 13850 13866
intro 13867
spec 1434 1 1435
spec 10280 5 13869
spec 5536 1 5537
mp 108 13871 1410
mp 187 13872 1410
mp 186 13870 13873
mp 204 13874 1410
mp 1416 1417 13875
intro 13876
dne 13877
intro 13878
intro 13879
gen 13880
gen 13881
mp 215 13868 13882
intro 13883
mp 192 12791 1410
spec 1961 1 1410
+ 302 5
= 13887 1
= 1 133
refl 135
law 13890
subst 13889 135 17 1410 13891
subst 4178 17 135 13892 4186
= 13887 128
+ 51 3671
+ 112 193
+ 127 6
= 1 13897
= 13897 1
+ 127 8851
= 13900 1
+ 51 3724
= 13902 229
spec 9081 1 9082
refl 3703
law 13905
subst 13903 113 3671 13904 13906
+ 127 229
+ 51 128
= 13908 13909
spec 9093 51 9094
spec 13910 1 13911
subst 13901 3703 13895 13907 13912
= 13897 128
refl 13896
law 13915
subst 13914 193 229 11294 13916
subst 13899 3702 13895 13913 13917
subst 13898 13896 13895 13918 13916
+ 3644 1
+ 3700 5
= 13921 1
+ 3700 1
= 13923 13909
spec 10682 112 10683
spec 13924 1 13925
subst 13922 3703 13895 13907 13926
= 13887 13
refl 301
law 13929
subst 13928 300 3644 9683 13930
subst 13888 13920 13895 13927 13931
subst 13888 13895 13896 13919 13932
subst 13894 193 5 12030 13933
subst 13888 135 17 13893 13934
mp 1352 13886 13935
intro 13936
mp 1963 1410 13937
intro 13938
gen 13939
mp 196 13885 13940
intro 13941
dne 13942
mp 1355 1410 13943
intro 13944
= 112 113
subst 13946 0 1 2569 3423
subst 4780 25 5 1410 13947
mp 37 1410 13948
intro 13949
dne 13950
mp 1355 1410 13951
intro 13952
mp 192 13945 13953
intro 13954
dne 13955
mp 1355 1410 13956
intro 13957
gen 13958
mp 107 1410 13959
intro 13960
dne 13961
intro 13962
intro 13963
gen 13964
gen 13965
mp 211 13884 13966
intro 13967
imp 186 89
= 8 168
imp 13970 89
all 13971
imp 13972 89
imp 13969 13973
all 13974
imp 206 13975
all 13976
imp 97 89
imp 13978 1408
all 13979
ind 206
mp 97 1410 10286
intro 13982
dne 13983
intro 13984
gen 13985
mp 13980 13981 13986
= 25 300
imp 13988 89
all 13989
imp 13990 89
spec 174 17 1730
imp 13180 529
spec 13993 1 1410
= 718 6
imp 13995 89
all 13996
imp 13997 89
imp 790 13998
spec 175 17 1410
spec 13999 1 14000
mp 121 14001 1410
subst 1359 193 5 12030 14002
mp 1355 1410 14003
intro 14004
mp 454 13994 14005
mp 333 13992 14006
subst 13176 193 5 12030 14007
mp 13991 1410 14008
intro 14009
gen 14010
mp 196 13885 14011
intro 14012
dne 14013
mp 13973 1410 14014
intro 14015
spec 97 6 1410
subst 13110 0 1 2569 14017
mp 13973 1410 14018
intro 14019
mp 192 14016 14020
intro 14021
dne 14022
intro 14023
gen 14024
intro 14025
gen 14026
mp 13977 13987 14027
mp 207 13968 14028
intro 14029
= 193 0
imp 14031 89
= 6 193
imp 14033 89
all 14034
imp 14035 89
imp 14032 14036
imp 198 14037
all 14038
= 0 0
imp 14040 89
= 0 193
imp 14042 89
all 14043
imp 14044 89
imp 14041 14045
ind 198
mp 14040 1410 13718
intro 14048
dne 14049
intro 14050
mp 14046 14047 14051
= 193 193
spec 14034 1 1410
refl 193
law 14055
mp 14053 14054 14056
intro 14057
intro 14058
intro 14059
gen 14060
mp 14039 14052 14061
mp 199 14030 14062
intro 14063
mp 186 13870 1410
spec 110 1 1410
spec 109 5 14066
subst 2708 5 1 1410 2716
mp 2566 14067 14068
mp 204 14065 14069
mp 1416 1417 14070
intro 14071
intro 14072
gen 14073
gen 14074
mp 190 14064 14075
intro 14076
nz 1
law 14078
+ 5 193
= 14080 11250
+ 1 6
= 14082 11280
= 6 0
imp 14083 14084
+ 1 168
= 14086 13
= 168 5
imp 14087 14088
all 14089
spec 46 193 1410
spec 14090 0 14091
spec 14085 5 14092
+ 17 6
= 14094 1
= 1 3416
refl 11250
law 14097
subst 14096 11250 5 11254 14098
subst 11230 5 11250 14099 1410
+ 17 8851
= 14101 1
+ 17 229
= 14103 11239
spec 8935 51 8936
spec 14104 1 14105
subst 14102 10139 11227 11237 14106
= 14094 25
refl 14080
law 14109
subst 14108 193 229 11294 14110
subst 14095 10138 11227 14107 14111
subst 14095 11227 7 11269 14112
subst 14095 7 11250 14100 14113
mp 14081 14093 14114
mp 14031 14079 14115
mp 89 1410 14116
intro 14117
gen 14118
mp 179 1410 14119
intro 14120
dne 14121
intro 14122
gen 14123
mp 182 14077 14124
intro 14125
spec 13389 1 1410
+ 300 5
= 14128 193
= 1 135
refl 25
law 14131
subst 14130 25 5 1410 14132
subst 2708 5 25 14133 2716
= 14128 1
+ 51 42
s 25
s 135
= 1 14138
= 14138 1
+ 42 51
+ 5 112
+ 14142 51
= 14143 1
+ 1 3642
spec 10140 17 10142
+ 1 3670
+ 5 3675
= 14148 8
refl 14147
law 14150
subst 14149 3670 3642 3674 14151
+ 14142 1
= 14153 8933
spec 22 17 8636
spec 14154 51 14155
subst 14144 14147 14145 14152 14156
subst 14144 14145 14136 14146 14157
s 42
= 1 14143
+ 42 0
s 14161
+ 14142 0
s 14163
= 14164 193
add0 42
law 14166
refl 14162
law 14168
subst 14165 14161 42 14167 14169
addS 42 0
law 14171
subst 14144 14162 14159 14170 14172
refl 14141
law 14174
subst 14160 14141 14159 14173 14175
= 14138 193
spec 3672 1 3673
refl 14137
law 14179
subst 14177 25 42 14178 14180
subst 14140 14159 14141 14176 14181
subst 14140 14141 14136 14158 14182
subst 14139 14137 14136 14183 14180
+ 3644 5
= 14185 1
+ 51 135
= 14187 229
refl 11239
law 14189
subst 14188 25 42 14178 14190
= 13920 3703
spec 10682 17 10683
spec 14192 1 14193
subst 14186 11239 14136 14191 14194
= 14128 13
refl 169
law 14197
subst 14196 168 3642 3690 14198
subst 14135 11238 14136 14195 14199
subst 14135 14136 14137 14184 14200
subst 14129 25 5 14134 14201
mp 170 14127 14202
intro 14203
mp 13391 1410 14204
intro 14205
gen 14206
mp 107 1410 14207
intro 14208
dne 14209
intro 14210
gen 14211
gen 14212
mp 176 14126 14213
intro 14214
spec 130 1 1410
+ 113 5
= 14217 18
= 3725 113
= 3724 112
imp 14219 14220
= 6088 8
= 6087 5
imp 14222 14223
all 14224
spec 40 113 1410
spec 14225 17 14226
spec 14221 5 14227
+ 3724 17
= 14229 1
+ 1 14142
+ 133 5
= 1 14232
= 14232 1
+ 3637 5
= 14235 1
+ 5 3671
spec 32 112 8951
+ 17 3724
= 14239 25
refl 8933
law 14241
subst 14240 113 3671 13904 14242
+ 3637 1
+ 17 128
= 14244 14245
spec 8594 112 8595
spec 14246 1 14247
subst 14236 8933 14237 14243 14248
subst 14236 14237 14231 14238 14249
= 14232 13
spec 9081 5 9082
refl 159
law 14253
subst 14251 135 14142 14252 14254
subst 14234 14153 14231 14250 14255
subst 14233 159 14231 14256 14254
+ 3671 5
+ 5 127
+ 14259 17
= 14260 1
+ 1 135
+ 5 133
= 14263 8
refl 14262
law 14265
subst 14264 135 14142 14252 14266
+ 14259 1
= 14268 3706
spec 22 112 8636
spec 14269 5 14270
subst 14261 14262 14231 14267 14271
= 14229 42
refl 14217
law 14274
subst 14273 113 3671 13904 14275
subst 14230 14258 14231 14272 14276
subst 14230 14231 159 14257 14277
subst 14230 159 18 1410 14278
mp 14218 14228 14279
mp 114 14216 14280
intro 14281
mp 132 1410 14282
intro 14283
gen 14284
mp 162 1410 14285
intro 14286
dne 14287
intro 14288
gen 14289
gen 14290
gen 14291
mp 167 14215 14292
intro 14293
+ 1156 1
= 14295 146
imp 14296 89
all 14297
imp 14298 89
+ 3488 1
= 14300 1156
imp 14301 89
all 14302
imp 14303 89
+ 9305 2754
+ 1156 14305
= 14306 146
spec 14302 14305 1410
+ 5072 64
+ 3488 14309
= 14310 1076
= 1 8482
refl 636
law 14313
subst 14312 636 127 1410 14314
subst 7439 127 636 14315 7441
* 8482 5
+ 5072 14317
+ 3488 14318
* 8482 1
= 14319 14320
= 1 3724
refl 113
law 14323
subst 14322 113 17 1410 14324
subst 4178 17 113 14325 4186
= 14319 1
+ 9305 931
+ 1902 14328
+ 64 14329
* 636 113
* 8482 3724
= 1 14332
= 14332 1
+ 5 385
* 14335 3671
+ 17 256
* 14337 14259
= 14338 1
+ 64 9305
+ 1902 931
+ 14340 14341
+ 9329 5072
+ 971 4980
+ 14343 14344
= 14345 1
+ 9305 14341
+ 64 14347
+ 5072 14344
+ 9329 14349
= 14350 9346
+ 5072 1868
+ 971 10667
= 14352 14353
spec 11701 1902 11702
spec 14354 931 14355
refl 14348
law 14357
subst 14351 14347 14329 14356 14358
+ 14343 1
+ 9329 10667
= 14360 14361
spec 9456 9305 9457
spec 14362 14341 14363
subst 14346 14348 14330 14359 14364
* 5 3671
* 385 3671
+ 14366 14367
* 17 14259
* 256 14259
+ 14369 14370
= 14371 1
+ 14340 14367
+ 14343 14370
= 14374 14360
= 14370 1
+ 2759 1156
+ 9158 3488
= 14378 1
+ 1902 1156
+ 971 3488
= 14381 1868
spec 9165 112 9166
refl 14380
law 14384
subst 14382 1156 931 14383 14385
+ 1 3488
= 14378 14387
refl 14377
law 14389
subst 14388 2759 1902 9167 14390
subst 14379 14380 14341 14386 14391
* 256 8
+ 9158 9164
= 14393 14394
* 679 8
* 679 5
+ 14397 11845
= 14396 14398
all 14399
spec 74 385 1410
spec 14400 1 14401
spec 14395 112 14402
subst 14376 14377 14341 14392 14403
refl 14373
law 14405
subst 14375 14367 14341 14404 14406
+ 1 14370
= 14371 14408
= 14369 1
+ 59 9305
+ 69 5072
= 14412 11538
refl 14411
law 14414
subst 14413 59 64 10727 14415
spec 8704 1 8705
spec 72 112 14417
subst 14410 14411 14340 14416 14418
refl 14368
law 14420
subst 14409 14366 14340 14419 14421
subst 14372 14373 14342 14407 14422
* 14337 1
+ 70 9164
= 14424 14425
* 135 1
+ 431 59
= 14427 14428
all 14429
spec 80 5 1410
spec 14430 385 14431
spec 14426 3671 14432
subst 14339 14368 14342 14423 14433
subst 14339 14342 14330 14365 14434
* 14335 113
* 14337 3724
= 14437 14424
refl 14436
law 14439
subst 14438 113 3671 13904 14440
* 1 3724
= 14332 14442
spec 8796 5 8797
refl 14331
law 14445
subst 14443 636 14335 14444 14446
subst 14334 14436 14336 14441 14447
subst 14334 14336 14330 14435 14448
subst 14333 14331 14330 14449 14446
+ 1902 9305
+ 64 14451
+ 931 14452
+ 971 5072
+ 9329 14454
+ 4980 14455
= 14456 1
+ 931 14451
+ 64 14458
+ 4980 14454
+ 9329 14460
= 14461 9346
= 14460 1
+ 931 9305
+ 1902 14464
+ 4980 5072
+ 971 14466
= 14467 1868
+ 4980 1
+ 1 4980
= 14469 14470
spec 15 931 1410
spec 14471 9305 14472
refl 14465
law 14474
subst 14468 14464 14328 14473 14475
+ 4980 1868
+ 971 14469
= 14477 14478
+ 5007 8
+ 5007 1
+ 5 14481
= 14480 14482
all 14483
spec 34 931 1410
spec 14484 1902 14485
spec 14479 9305 14486
subst 14463 14465 14329 14476 14487
refl 14459
law 14489
subst 14462 14458 14329 14488 14490
+ 4980 9346
+ 9329 14469
= 14492 14493
spec 14484 64 14485
spec 14494 14451 14495
subst 14457 14459 14330 14491 14496
* 636 1
+ 9305 14498
+ 931 14499
+ 4980 14318
= 14501 14469
= 14318 1
+ 64 1902
+ 9305 14504
+ 9329 971
+ 5072 14506
= 14507 1
+ 9305 1902
+ 64 14509
+ 5072 971
+ 9329 14511
= 14512 9346
spec 11539 1902 11540
refl 14510
law 14515
subst 14513 14509 14451 14514 14516
+ 5072 9346
= 14518 14361
spec 11701 64 11702
spec 14519 1902 14520
subst 14508 14510 14452 14517 14521
= 14318 10667
= 14317 1
* 14335 1
* 14337 5
= 14526 1
+ 59 2759
+ 69 9158
= 14529 1
+ 64 2759
+ 9329 9158
= 14532 9346
refl 14531
law 14534
subst 14533 2759 1902 9167 14535
= 14529 9171
refl 14528
law 14538
subst 14537 59 64 10727 14539
subst 14530 14531 14504 14536 14540
spec 14426 1 14432
subst 14527 14528 14504 14541 14542
= 14317 64
refl 14498
law 14545
subst 14544 636 14335 14444 14546
subst 14524 14525 14504 14543 14547
refl 14499
law 14549
subst 14523 14498 14504 14548 14550
subst 14503 14505 14452 14522 14551
refl 14500
law 14553
subst 14502 14499 14452 14552 14554
+ 1 14318
= 14319 14556
+ 1156 14499
refl 14558
law 14559
subst 14557 1156 931 14383 14560
subst 14327 14500 14453 14555 14561
subst 14327 14453 14330 14497 14562
subst 14327 14330 14331 14450 14563
subst 14321 113 17 14326 14564
subst 14311 636 127 14316 14565
mp 14307 14308 14566
intro 14567
mp 14304 1410 14568
intro 14569
gen 14570
mp 116 1410 14571
intro 14572
dne 14573
mp 14299 1410 14574
intro 14575
gen 14576
mp 131 1410 14577
intro 14578
dne 14579
intro 14580
intro 14581
gen 14582
gen 14583
gen 14584
gen 14585
mp 158 14294 14586
intro 14587
+ 3634 1
= 14589 133
imp 14590 89
all 14591
imp 14592 89
+ 1159 1
= 14594 3634
imp 14595 89
all 14596
imp 14597 89
+ 3634 8
= 14599 133
spec 14596 8 1410
+ 1159 18
= 14602 3671
+ 8482 1
= 14602 14604
= 14602 1
+ 5 3697
+ 1 14607
+ 636 113
+ 8482 3724
= 1 14610
= 14610 1
+ 14335 3671
+ 14337 14259
= 14614 1
+ 1 3697
+ 5 14616
spec 32 3697 8951
+ 385 3671
+ 5 14619
+ 256 14259
+ 17 14621
= 14622 25
= 14621 1
+ 1 3634
+ 5 1159
= 14626 8
spec 8796 112 8797
refl 14625
law 14629
subst 14627 3634 3697 14628 14630
+ 679 8
+ 5 1617
= 14632 14633
all 14634
spec 34 385 1410
spec 14635 1 14636
spec 3662 112 14637
subst 14624 14625 14616 14631 14638
refl 14620
law 14640
subst 14623 14619 14616 14639 14641
+ 14337 1
+ 17 1523
= 14643 14644
spec 8594 385 8595
spec 14645 3671 14646
subst 14615 14620 14617 14642 14647
subst 14615 14617 14608 14618 14648
+ 14335 113
+ 14337 3724
= 14651 14643
refl 14650
law 14653
subst 14652 113 3671 13904 14654
+ 1 3724
= 14610 14656
refl 14609
law 14658
subst 14657 636 14335 14444 14659
subst 14612 14650 14613 14655 14660
subst 14612 14613 14608 14649 14661
subst 14611 14609 14608 14662 14659
+ 3697 13
+ 127 256
+ 14665 8645
= 14666 1
+ 1 14335
+ 112 14668
+ 5 14337
+ 127 14670
= 14671 1
+ 112 14335
+ 1 14673
+ 127 14337
+ 5 14675
= 14676 8
+ 127 25
= 14678 14245
spec 9093 5 9094
spec 14679 385 14680
refl 14674
law 14682
subst 14677 14673 14607 14681 14683
spec 3707 14335 9101
subst 14672 14674 14608 14684 14685
+ 385 13
+ 112 14687
+ 256 8645
+ 127 14689
= 14690 128
= 14689 1
+ 1 636
+ 5 8482
= 14694 8
refl 14693
law 14696
subst 14695 636 14335 14444 14697
spec 3662 5 14637
subst 14692 14693 14668 14698 14699
refl 14688
law 14701
subst 14691 14687 14668 14700 14702
+ 14665 1
+ 127 1523
= 14704 14705
+ 636 1
= 14707 9090
all 14708
spec 23 112 1410
spec 14709 385 14710
spec 14706 13 14711
subst 14667 14688 14669 14703 14712
subst 14667 14669 14608 14686 14713
+ 3697 8
+ 14665 18
= 14716 14704
refl 14715
law 14718
subst 14717 8 13 8893 14719
+ 1 18
= 14602 14721
refl 14599
law 14723
subst 14722 3634 3697 14628 14724
subst 14606 14715 14664 14720 14725
subst 14606 14664 14608 14714 14726
subst 14606 14608 14609 14663 14727
subst 14605 113 17 14326 14728
subst 14603 636 127 14316 14729
mp 14600 14601 14730
intro 14731
mp 14598 1410 14732
intro 14733
gen 14734
mp 116 1410 14735
intro 14736
dne 14737
mp 14593 1410 14738
intro 14739
gen 14740
mp 131 1410 14741
intro 14742
dne 14743
intro 14744
intro 14745
gen 14746
gen 14747
gen 14748
gen 14749
mp 145 14588 14750
intro 14751
= 3705 17
spec 13804 8 1410
+ 385 18
= 14755 1
= 14755 13
= 1 6087
subst 14758 3724 112 1410 6221
refl 112
law 14760
subst 10469 112 3724 14759 14761
+ 1 14259
+ 6087 5
= 1 14764
= 14764 1
+ 6405 5
= 14767 1
+ 5 7472
spec 32 127 8951
+ 17 636
= 14771 25
spec 3651 1 3652
refl 3706
law 14774
subst 14772 128 7472 14773 14775
+ 6405 1
+ 17 1273
= 14777 14778
spec 8594 127 8595
spec 14779 1 14780
subst 14768 3706 14769 14776 14781
subst 14768 14769 14763 14770 14782
= 14764 13
spec 3651 5 3652
refl 3725
law 14786
subst 14784 3724 14259 14785 14787
subst 14766 14268 14763 14783 14788
subst 14765 3725 14763 14789 14787
+ 127 13
+ 385 8645
= 14792 1
+ 5 6087
= 14794 8
refl 14656
law 14796
subst 14795 3724 14259 14785 14797
spec 3663 1 3664
spec 9092 5 14799
subst 14793 14656 14763 14798 14800
= 14755 1273
refl 3705
law 14803
subst 14802 8 13 8893 14804
subst 14756 14791 14763 14801 14805
subst 14756 14763 3725 14790 14806
subst 14757 3724 112 14762 14807
subst 14756 113 17 14326 14808
mp 14753 14754 14809
intro 14810
mp 13806 1410 14811
intro 14812
gen 14813
mp 116 1410 14814
intro 14815
dne 14816
mp 8149 1410 14817
intro 14818
gen 14819
mp 116 1410 14820
intro 14821
dne 14822
intro 14823
intro 14824
gen 14825
gen 14826
gen 14827
mp 126 14752 14828
intro 14829
= 11250 1
spec 106 0 1410
= 3416 1
subst 14833 5 1 1410 11254
mp 14831 14832 14834
intro 14835
intro 14836
gen 14837
gen 14838
mp 111 14830 14839
intro 14840
= 11275 193
spec 100 51 1410
= 1 6
subst 14844 193 229 11294 14056
subst 11279 229 193 14845 11277
mp 14842 14843 14846
intro 14847
gen 14848
mp 103 14841 14849
intro 14850
spec 95 1 1410
spec 3 1 1410
mp 3 14852 14853
intro 14854
gen 14855
mp 98 14851 14856
intro 14857
= 11280 1
spec 90 0 1410
mp 14859 14860 11284
intro 14861
gen 14862
mp 93 14858 14863
intro 14864
* 69 193
* 5 193
* 17 14867
= 14866 14868
imp 84 14869
all 14870
* 59 0
* 1 0
* 5 14873
= 14872 14874
ind 84
* 69 0
= 14877 1
* 5 0
= 13732 70
= 1 14879
mul0 1
law 14882
refl 14873
law 14884
subst 14881 14873 0 14883 14885
refl 14879
law 14887
subst 14880 0 14873 14886 14888
= 1 13732
mul0 5
law 14891
subst 14890 14879 0 14892 14888
subst 2552 14879 14874 14889 14893
mul0 59
law 14895
subst 14878 0 14874 14894 14896
mp 14875 14876 14897
* 514 6
= 14899 1
+ 82 69
* 514 5
+ 14902 514
= 14903 1
+ 83 69
+ 11952 514
= 14906 1
+ 59 5
* 17 14908
+ 69 17
* 112 14910
= 14911 431
* 17 6
= 1 14913
mulS 5 1
law 14915
refl 14867
law 14917
subst 14914 14867 14908 14916 14918
refl 14909
law 14920
subst 14912 14908 14867 14919 14921
= 1 14911
+ 69 1
* 112 14924
+ 11952 431
= 14925 14926
spec 9522 59 9523
spec 14927 5 14928
subst 14923 14909 14905 14929 14921
subst 14907 14909 14868 14922 14930
= 14903 11032
refl 14901
law 14933
subst 14932 82 83 1410 14934
subst 14904 14905 14868 14931 14935
mulS 69 1
law 14937
subst 14900 14901 14868 14936 14938
intro 14939
gen 14940
mp 14871 14898 14941
gen 14942
gen 14943
mp 87 14865 14944
intro 14945
+ 112 17
* 14947 5
= 14948 1
* 1 18
* 5 14947
= 14951 1
+ 4903 64
+ 9305 9329
= 14954 1
+ 70 64
+ 148 9329
= 14957 13684
spec 66 1 1410
spec 65 5 14959
refl 14956
law 14961
subst 14958 64 59 14960 14962
+ 1 9329
= 14954 14964
spec 65 17 14959
refl 14953
law 14967
subst 14965 4903 70 14966 14968
subst 14955 14956 77 14963 14969
* 5 113
+ 9305 59
= 14971 14972
spec 73 17 8740
spec 14973 5 14974
subst 14952 14953 77 14970 14975
* 14947 1
* 1 14947
= 14977 14978
spec 66 18 1410
spec 14979 1 14980
subst 14949 14950 77 14976 14981
gen 14982
gen 14983
gen 14984
mp 81 14946 14985
intro 14986
* 17 14080
* 17 193
+ 69 14989
= 14988 14990
imp 72 14991
all 14992
* 5 11280
+ 59 14879
= 14994 14995
ind 72
* 17 11250
= 14998 1
= 69 1
+ 59 0
+ 69 0
= 15002 14924
refl 15001
law 15004
subst 15003 0 14879 14893 15005
= 1 15002
add0 59
law 15008
subst 15007 15001 59 15009 15005
subst 15000 15001 14995 15006 15010
= 14998 70
refl 14994
law 15013
subst 15012 11280 1 11284 15014
subst 14999 59 14995 15011 15015
mp 14996 14997 15016
* 112 14094
= 15018 1
* 17 9
s 18
* 112 15021
= 15022 1
+ 68 17
* 112 18
+ 15025 112
= 15026 1
+ 71 17
+ 514 148
+ 15029 112
= 15030 1
+ 70 17
+ 69 15032
+ 148 112
+ 514 15034
+ 514 1
= 15035 15036
* 112 6
= 1 15038
mulS 17 1
law 15040
refl 14989
law 15042
subst 15039 14989 15032 15041 15043
refl 15033
law 15045
subst 15037 15032 14989 15044 15046
+ 15029 1
+ 514 13684
= 15048 15049
+ 3291 5
+ 15051 1
+ 3291 8
= 15052 15053
all 15054
spec 23 69 1410
spec 15055 70 15056
spec 15050 17 15057
subst 15031 15033 14990 15047 15058
= 15026 3671
refl 15024
law 15061
subst 15060 68 71 1410 15062
subst 15027 15028 14990 15059 15063
mulS 17 8
law 15065
subst 15023 15024 14990 15064 15066
= 15018 431
addS 5 1
law 15069
refl 14988
law 15071
subst 15068 14080 9 15070 15072
subst 15019 15020 14990 15067 15073
intro 15074
gen 15075
mp 14993 15017 15076
gen 15077
gen 15078
mp 75 14987 15079
intro 15080
= 14867 12812
imp 65 15082
all 15083
= 14873 48
ind 65
= 14879 1
* 0 5
= 1 15088
spec 49 1 1410
refl 48
law 15091
subst 15089 48 0 15090 15092
subst 15087 0 48 15093 14883
mp 15085 15086 15094
= 14913 1
= 14910 1
+ 64 5
* 6 17
= 1 15099
spec 62 1 1410
spec 61 5 15101
refl 12812
law 15103
subst 15100 12812 15098 15102 15104
= 14910 42
refl 14908
law 15107
subst 15106 59 64 1410 15108
subst 15097 15098 12812 15105 15109
subst 15096 14908 12812 15110 14916
intro 15111
gen 15112
mp 15084 15095 15113
gen 15114
mp 67 15081 15115
intro 15116
* 6 193
+ 14867 193
= 15118 15119
imp 61 15120
all 15121
+ 14873 0
= 12936 15123
ind 61
= 12940 1
+ 14879 0
= 1 15127
add0 14873
law 15129
refl 15123
law 15131
subst 15128 15123 14873 15130 15132
subst 2552 14873 15123 15133 14886
subst 15126 0 15123 15134 12944
mp 15124 15125 15135
* 168 6
= 15137 1
+ 11503 168
= 15139 1
+ 60 6
+ 69 5
+ 15142 168
= 15143 1
+ 60 5
s 15145
+ 15142 17
s 15147
= 15148 1
+ 14908 1
s 15150
+ 14910 5
s 15152
= 15153 1
+ 14908 193
+ 14910 6
= 15156 14082
refl 15155
law 15158
subst 15157 14908 14867 14919 15159
= 1 15156
addS 14908 1
law 15162
subst 15161 15155 15151 15163 15159
subst 15154 15155 15119 15160 15164
= 15148 193
+ 15142 1
+ 14924 5
= 15167 15168
+ 606 1
+ 15036 5
= 15170 15171
all 15172
spec 29 59 1410
spec 15173 1 15174
spec 15169 5 15175
refl 15146
law 15177
subst 15166 15145 15150 15176 15178
subst 15149 15151 15119 15165 15179
addS 60 5
law 15181
subst 15144 15146 15119 15180 15182
= 15139 14086
subst 15184 58 60 1410 13064
subst 15140 15141 15119 15183 15185
mulS 6 1
law 15187
subst 15138 13062 15119 15186 15188
intro 15189
gen 15190
mp 15122 15136 15191
gen 15192
mp 63 15117 15193
intro 15194
* 51 193
= 15196 193
imp 56 15197
all 15198
* 51 0
= 15200 0
ind 56
mul0 51
law 15203
mp 15201 15202 15204
* 51 6
= 15206 1
+ 55 51
+ 241 51
= 15209 1
+ 55 0
s 15211
+ 241 0
s 15213
= 15214 1
s 55
= 242 193
refl 15216
law 15218
subst 15217 55 1 1410 15219
= 15214 193
add0 55
law 15222
refl 15212
law 15224
subst 15221 15211 55 15223 15225
subst 15215 15216 193 15220 15226
addS 55 0
law 15228
subst 15210 15212 193 15227 15229
mulS 51 1
law 15231
subst 15207 15208 193 15230 15232
intro 15233
gen 15234
mp 15199 15205 15235
mp 57 15195 15236
intro 15237
= 8687 1
+ 14873 1
+ 14879 5
= 15241 1
= 15241 13
refl 15240
law 15244
subst 15243 14873 0 14883 15245
subst 15242 2 1 14853 15246
mulS 1 0
law 15248
subst 15239 15240 1 15247 15249
gen 15250
mp 54 15238 15251
intro 15252
* 0 193
= 15254 0
imp 49 15255
all 15256
* 0 0
= 15258 0
ind 49
mul0 0
law 15261
mp 15259 15260 15262
* 0 6
= 15264 1
+ 48 0
+ 15088 0
= 15267 1
add0 48
law 15269
subst 15268 48 0 1410 15270
mulS 0 1
law 15272
subst 15265 15266 0 15271 15273
intro 15274
gen 15275
mp 15257 15263 15276
mp 50 15253 15277
intro 15278
= 113 25
imp 15280 4174
= 128 8
= 127 5
imp 15282 15283
all 15284
spec 40 17 1410
spec 15285 5 15286
spec 15281 1 15287
= 135 1
= 14142 1
spec 14 5 11276
subst 15290 13 8 15291 1410
subst 15289 42 8 15292 14178
mp 36 15288 15293
intro 15294
gen 15295
gen 15296
gen 15297
mp 47 15279 15298
intro 15299
+ 17 193
= 15301 14080
imp 15302 37
imp 38 15303
all 15304
= 11250 11280
imp 15306 104
ind 38
subst 14833 11280 1 11284 1410
subst 3994 11250 1 15309 14099
intro 15310
mp 15307 15308 15311
= 14137 9
inj 25 8
law 15314
+ 112 6
= 15316 1
subst 15317 14080 9 15070 1410
= 1 15316
addS 17 1
law 15320
refl 15301
law 15322
subst 15319 15301 14137 15321 15323
subst 14140 15301 9 15318 15324
mp 15313 15315 15325
mp 36 1410 15326
intro 15327
intro 15328
gen 15329
mp 15305 15312 15330
gen 15331
gen 15332
mp 41 15300 15333
intro 15334
+ 112 18
= 15336 1
+ 14947 5
= 15338 1
+ 8645 1
+ 17 112
+ 15341 1
= 15342 9373
spec 8594 17 8595
spec 15343 1 15344
= 15338 13
spec 3672 5 3673
refl 19
law 15348
subst 15346 18 8645 15347 15349
subst 15339 15340 31 15345 15350
= 1 15338
+ 14947 1
= 15353 9372
spec 3727 5 3728
spec 15354 1 15355
subst 15352 19 20 15356 15349
subst 15337 19 31 15351 15357
gen 15358
gen 15359
gen 15360
mp 35 15335 15361
intro 15362
+ 17 13
+ 135 17
= 1 15365
spec 3727 1 3728
spec 8593 5 15367
refl 26
law 15369
subst 15366 26 15364 15368 15370
= 15336 113
refl 20
law 15373
subst 15372 8 13 8893 15374
subst 15337 15364 26 15371 15375
subst 15339 20 26 15376 15356
gen 15377
gen 15378
gen 15379
mp 30 15363 15380
intro 15381
+ 18 193
+ 17 14080
= 15383 15384
imp 21 15385
all 15386
+ 8 0
+ 5 11280
= 15388 15389
ind 21
+ 18 0
= 15392 1
= 18 25
= 1 11250
refl 11280
law 15396
subst 15395 11280 1 11284 15397
refl 8
law 15399
subst 15394 1 11280 15398 15400
add0 8
law 15402
subst 15393 8 15389 15401 15403
mp 15390 15391 15404
+ 14947 6
= 15406 1
s 19
s 15338
= 15409 1
s 20
s 15336
= 15412 1
+ 17 9
+ 112 15021
= 15415 113
= 1 14094
subst 15417 14080 9 15070 14110
refl 15414
law 15419
subst 15416 9 14080 15418 15420
= 1 15415
addS 17 8
law 15423
subst 15422 15414 15411 15424 15420
subst 15413 15414 15384 15421 15425
= 15409 193
refl 15408
law 15428
subst 15427 19 20 1410 15429
subst 15410 15411 15384 15426 15430
addS 18 1
law 15432
subst 15407 15408 15384 15431 15433
intro 15434
gen 15435
mp 15387 15405 15436
gen 15437
gen 15438
mp 24 15382 15439
intro 15440
= 14080 11222
imp 14 15442
all 15443
= 11280 2
ind 14
+ 0 5
= 1 15447
refl 2
law 15449
subst 15448 2 1 14853 15450
subst 14831 1 2 15451 11284
mp 15445 15446 15452
= 15021 1
s 13
= 1 11225
spec 11 1 1410
spec 10 5 15457
subst 15456 11222 15455 15458 11296
= 15021 193
refl 9
law 15461
subst 15460 8 13 1410 15462
subst 15454 15455 11222 15459 15463
subst 14095 9 11222 15464 15070
intro 15465
gen 15466
mp 15444 15453 15467
gen 15468
mp 16 15441 15469
intro 15470
+ 6 193
s 14080
= 15472 15473
imp 10 15474
all 15475
+ 193 0
= 15477 11281
ind 10
+ 6 0
= 15480 1
subst 14033 1 11280 15398 14056
add0 193
law 15483
subst 15481 193 11281 15482 15484
mp 15478 15479 15485
+ 168 6
= 15487 1
s 7
s 11228
= 15490 1
s 9
s 15021
= 15493 193
refl 15492
law 15495
subst 15494 9 14080 15418 15496
= 15490 193
refl 15489
law 15499
subst 15498 7 9 1410 15500
subst 15491 15492 15473 15497 15501
addS 6 1
law 15503
subst 15488 15489 15473 15502 15504
intro 15505
gen 15506
mp 15476 15486 15507
gen 15508
mp 12 15471 15509
intro 15510
+ 0 193
= 15512 193
imp 3 15513
all 15514
+ 0 0
= 15516 0
ind 3
add0 0
law 15519
mp 15517 15518 15520
+ 0 6
= 15522 1
s 2
s 15447
= 15525 193
refl 15524
law 15527
subst 15526 2 1 1410 15528
addS 0 1
law 15530
subst 15523 15524 193 15529 15531
intro 15532
gen 15533
mp 15515 15521 15534
mp 4 15511 15535"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
