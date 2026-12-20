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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 3 0
imp 16 17
s 5
= 19 0
imp 20 17
= 4 11
imp 22 7
all 23
imp 24 7
+ 1 3
v n2
s 27
= 26 28
imp 29 7
all 30
imp 31 7
* 1 5
s 33
= 4 34
imp 35 7
all 36
imp 37 7
* 3 34
+ 39 1
= 27 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
+ 28 3
v n6
= 48 49
imp 50 7
all 51
imp 52 7
+ 19 3
* 28 11
s 55
= 54 56
imp 57 7
all 58
imp 59 7
v n4
* 3 56
+ 62 5
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
v n8
* 5 71
s 72
+ 73 3
s 28
* 75 11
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
imp 53 91
all 92
all 93
s 11
+ 95 3
s 61
* 97 5
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 11
= 27 105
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
imp 47 116
imp 117 7
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
+ 5 3
= 125 95
imp 126 7
all 127
imp 128 7
s 95
+ 130 3
* 5 61
= 131 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 129 137
imp 138 7
imp 139 7
imp 124 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 32 145
imp 25 146
imp 147 7
imp 21 148
imp 149 7
imp 150 7
imp 18 151
imp 152 7
imp 153 7
all 154
imp 155 7
all 156
imp 10 157
all 158"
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
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 6 0
imp 1250 191
= 304 168
imp 1252 89
all 1253
imp 1254 89
= 8 329
imp 1256 89
all 1257
imp 1258 89
s 329
+ 1260 1
= 1261 452
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 447 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1255 1274
imp 383 1275
imp 1276 89
imp 1251 1277
imp 1278 89
imp 1279 89
imp 392 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
s 6
= 1286 0
imp 1287 191
= 304 256
imp 1289 89
all 1290
imp 1291 89
= 8 1260
imp 1293 89
all 1294
imp 1295 89
s 1260
+ 1297 1
= 1298 452
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 447 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1292 1311
imp 383 1312
imp 1313 89
imp 1288 1314
imp 1315 89
imp 1316 89
imp 392 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1285 1322
all 1323
imp 296 191
= 51 0
imp 1326 191
= 304 51
imp 1328 89
all 1329
imp 1330 89
= 8 51
imp 1332 89
all 1333
imp 1334 89
= 217 355
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1335 1340
imp 1341 89
imp 1342 89
imp 831 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1331 1348
imp 303 1349
imp 1350 89
imp 1327 1351
imp 1352 89
imp 1353 89
imp 1325 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
ind 1285
imp 1335 297
imp 1326 297
= 217 5
imp 1363 89
all 1364
imp 1365 89
* 5 17
= 217 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1335 1372
imp 1373 89
imp 1374 89
imp 720 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1331 1380
imp 1366 1381
imp 1382 89
imp 1362 1383
imp 1384 89
imp 1385 89
imp 1361 1386
imp 1387 89
hyp
spec 1357 0 1389
spec 378 1 1389
spec 377 51 1391
mp 1366 1392 1389
mp 1388 1390 1393
intro 1394
mp 1359 1360 1395
imp 503 191
= 256 0
imp 1398 191
= 304 1260
imp 1400 89
all 1401
imp 1402 89
imp 399 527
all 1404
all 1405
imp 1406 436
imp 1407 89
imp 1408 89
imp 232 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 8 756
imp 1418 89
all 1419
imp 1420 89
s 756
+ 1422 1
= 1423 253
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
imp 1430 89
imp 1417 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1403 1436
imp 495 1437
imp 1438 89
imp 1399 1439
imp 1440 89
imp 1441 89
imp 1397 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
= 304 329
imp 1448 89
all 1449
imp 1450 89
= 168 0
imp 1452 191
= 8 420
imp 1454 89
all 1455
imp 1456 89
+ 756 1
= 1458 253
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1457 1463
imp 1464 89
imp 1465 89
imp 1417 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1451 1471
imp 495 1472
imp 1473 89
imp 1453 1474
imp 1475 89
imp 1476 89
imp 1397 1477
imp 1478 89
imp 1479 1471
imp 1451 1480
imp 495 1481
= 217 252
imp 1483 89
all 1484
imp 1485 89
+ 252 1
= 1487 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 191
v n10
* 5 1493
s 1494
+ 1495 1
= 1496 258
imp 1497 89
all 1498
imp 1499 89
+ 263 1494
= 127 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 251 1508
imp 399 1509
all 1510
all 1511
imp 1512 436
imp 1513 89
imp 1514 89
imp 232 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
= 330 691
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 451 1528
imp 1529 89
imp 1530 89
imp 1523 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 387 1536
imp 1486 1537
imp 1538 89
imp 394 1539
imp 1540 89
imp 1541 89
imp 1492 1542
imp 1543 89
imp 1544 1536
imp 387 1545
imp 1486 1546
all 1547
spec 478 17 1389
spec 1548 6 1549
spec 1482 1 1550
mp 383 1551 1389
spec 483 5 1389
mp 1255 1552 1553
mp 1282 1554 1389
= 1260 0
imp 1556 191
= 304 756
imp 1558 89
all 1559
imp 1560 89
s 531
= 8 1562
imp 1563 89
all 1564
imp 1565 89
s 1562
+ 1567 1
= 1568 691
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1523 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1561 1581
imp 1486 1582
imp 1583 89
imp 1557 1584
imp 1585 89
imp 1586 89
imp 1492 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 503 1250
imp 1398 1250
s 309
= 169 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 527
all 1600
all 1601
* 1562 5
s 1603
= 330 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 112
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
imp 1617 89
imp 1602 1618
imp 1619 89
imp 1620 89
imp 232 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 1431
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1403 1634
imp 495 1635
imp 1636 89
imp 1594 1637
imp 1638 89
imp 1639 89
imp 1593 1640
imp 1641 89
spec 1590 6 1389
imp 1491 1452
imp 191 1452
s 400
= 169 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 1509
all 1651
all 1652
s 748
* 1654 5
s 1655
= 330 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 112
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1653 1670
imp 1671 89
imp 1672 89
imp 232 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
= 169 691
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 204 1686
imp 1687 89
imp 1688 89
imp 1681 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 308 1694
imp 1486 1695
imp 1696 89
imp 1645 1697
imp 1698 89
imp 1699 89
imp 1644 1700
imp 1701 89
+ 452 1
= 1703 1260
imp 1704 89
all 1705
imp 1706 89
* 17 252
+ 1708 1
= 1709 5
imp 1710 89
all 1711
imp 1712 89
= 8 1708
imp 1714 89
all 1715
imp 1716 89
= 452 1
imp 1717 1718
imp 1713 1719
spec 214 798 1389
spec 1720 256 1721
= 1423 5
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1727 1421
spec 490 256 1389
spec 1728 798 1729
mp 1303 1730 1389
mp 1707 1722 1731
mp 1265 1732 1389
imp 752 416
all 1734
all 1735
* 112 395
s 1737
+ 1738 1
= 1739 758
imp 1740 89
all 1741
imp 1742 89
+ 763 1737
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 89
imp 1736 1752
imp 1753 89
imp 1754 89
imp 232 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1629 1702
imp 1486 1764
= 217 395
imp 1766 89
all 1767
imp 1768 89
+ 395 1
= 1770 51
imp 1771 89
all 1772
imp 1773 89
imp 1774 393
v n11
* 5 1776
s 1777
+ 1778 1
= 1779 258
imp 1780 89
all 1781
imp 1782 89
+ 263 1777
= 127 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 251 1791
imp 510 1792
all 1793
all 1794
imp 1795 547
imp 1796 89
imp 1797 89
imp 232 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 169 310
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 204 1811
imp 1812 89
imp 1813 89
imp 1806 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 308 1819
imp 1769 1820
imp 1821 89
imp 855 1822
imp 1823 89
imp 1824 89
imp 1775 1825
imp 1826 89
imp 1523 1827
imp 1769 1828
all 1829
spec 880 112 1389
spec 1830 6 1831
spec 1765 798 1832
mp 495 1833 1389
* 112 309
s 1835
+ 1836 1
= 1837 1604
imp 1838 89
all 1839
imp 1840 89
+ 1609 1835
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1602 1850
imp 1851 89
imp 1852 89
imp 232 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 558 1861
imp 752 1509
all 1863
all 1864
* 112 400
s 1866
+ 1867 1
= 1868 758
imp 1869 89
all 1870
imp 1871 89
+ 763 1866
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1865 1881
imp 1882 89
imp 1883 89
imp 232 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1523 1892
all 1893
spec 1248 112 1389
spec 1894 5 1895
spec 1862 1 1896
mp 447 1897 1389
mp 1763 1834 1898
subst 1702 798 256 1733 1899
mp 1642 1643 1900
intro 1901
mp 1592 1389 1902
intro 1903
imp 1398 393
imp 558 1431
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1403 1910
imp 495 1911
imp 1912 89
imp 1905 1913
imp 1914 89
imp 1915 89
imp 504 1916
imp 1917 89
spec 1590 5 1389
imp 1491 505
imp 1556 505
= 169 400
imp 1922 89
all 1923
imp 1924 89
imp 1925 1509
all 1926
all 1927
* 748 5
s 1929
= 330 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 112
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 89
imp 1928 1944
imp 1945 89
imp 1946 89
imp 232 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 1576
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1561 1960
imp 1486 1961
imp 1962 89
imp 1921 1963
imp 1964 89
imp 1965 89
imp 1920 1966
imp 1967 89
imp 1427 1968
imp 1421 1969
imp 558 1970
imp 1561 1971
imp 1486 1972
= 304 1562
imp 1974 89
all 1975
imp 1976 89
= 756 0
imp 1978 393
= 8 1654
imp 1980 89
all 1981
imp 1982 89
s 1654
+ 1984 1
= 1985 310
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 89
imp 1806 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1977 1998
imp 1769 1999
imp 2000 89
imp 1979 2001
imp 2002 89
imp 2003 89
imp 1775 2004
imp 2005 89
imp 1572 2006
imp 1566 2007
imp 1523 2008
imp 1977 2009
imp 1769 2010
all 2011
= 217 309
imp 2013 89
all 2014
imp 2015 89
imp 399 1792
all 2017
all 2018
imp 2019 436
imp 2020 89
imp 2021 89
imp 232 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 330 310
imp 2031 89
all 2032
imp 2033 89
+ 309 1
= 2035 51
imp 2036 89
all 2037
imp 2038 89
imp 2039 393
v n12
* 5 2041
s 2042
+ 2043 1
= 2044 258
imp 2045 89
all 2046
imp 2047 89
+ 263 2042
= 127 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 251 2056
imp 510 2057
all 2058
all 2059
imp 2060 547
imp 2061 89
imp 2062 89
imp 232 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 563 401
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 562 2076
imp 2077 89
imp 2078 89
imp 2071 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 499 2084
imp 2016 2085
imp 2086 89
imp 506 2087
imp 2088 89
imp 2089 89
imp 2040 2090
imp 2091 89
imp 2034 2092
imp 451 2093
imp 2030 2094
imp 499 2095
imp 2016 2096
all 2097
all 2098
spec 592 112 1389
spec 2099 256 2100
spec 2012 5 2101
spec 1973 1 2102
mp 495 2103 1389
spec 483 168 1389
mp 1403 2104 2105
mp 447 2106 1389
= 330 1260
imp 2108 89
all 2109
imp 2110 89
= 25 420
imp 2112 89
all 2113
imp 2114 89
= 563 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 108
imp 2115 2120
spec 125 1 1389
spec 124 168 2122
spec 2121 256 2123
mp 1259 2124 1389
spec 102 168 1389
mp 2111 2125 2126
mp 1296 2107 2127
mp 1302 2128 1389
mp 1918 1919 2129
intro 2130
mp 1592 1389 2131
intro 2132
mp 1303 1904 2133
intro 2134
dne 2135
intro 2136
mp 1265 1389 1389
intro 2138
intro 2139
mp 1267 1389 2140
intro 2141
dne 2142
mp 1265 2137 2143
intro 2144
mp 1259 1389 1389
intro 2146
intro 2147
mp 1267 1389 2148
intro 2149
dne 2150
mp 1259 2145 2151
intro 2152
mp 1268 1389 1389
intro 2154
intro 2155
mp 1270 1389 2156
intro 2157
dne 2158
mp 1268 2153 2159
intro 2160
mp 447 1389 1389
intro 2162
intro 2163
mp 1270 1389 2164
intro 2165
dne 2166
mp 447 2161 2167
intro 2168
mp 1271 2169 1389
mp 1592 1389 2170
intro 2171
gen 2172
mp 1273 1555 2173
intro 2174
dne 2175
mp 1447 1389 2176
intro 2177
gen 2178
mp 1284 1389 2179
intro 2180
dne 2181
intro 2182
gen 2183
mp 1324 1396 2184
intro 2185
gen 2186
intro 2187
imp 1599 416
all 2189
all 2190
* 127 395
s 2192
+ 2193 1
= 2194 1604
imp 2195 89
all 2196
imp 2197 89
+ 1609 2192
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2191 2207
imp 2208 89
imp 2209 89
imp 232 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1650 527
all 2219
all 2220
* 252 309
s 2222
+ 2223 1
= 2224 1656
imp 2225 89
all 2226
imp 2227 89
+ 1661 2222
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 2221 2237
imp 2238 89
imp 2239 89
imp 232 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
= 7 958
imp 2249 89
all 2250
imp 2251 89
* 1 958
+ 2253 5
= 395 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 2261 251
imp 1650 2262
all 2263
all 2264
imp 2265 89
imp 2236 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
s 1595
* 2274 5
s 2275
= 330 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 112
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
s 511
= 169 2290
imp 2291 89
all 2292
imp 2293 89
imp 1084 251
imp 2294 2295
all 2296
all 2297
imp 2298 89
imp 2289 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
* 17 127
= 511 1154
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 1152 2313
imp 2314 89
imp 2315 251
imp 399 2316
all 2317
all 2318
imp 2319 89
imp 435 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
all 2328
all 2329
spec 1177 5 1389
spec 2330 1 2331
spec 1175 329 2332
spec 2307 2308 2333
imp 2294 1509
all 2335
all 2336
* 395 400
s 2338
+ 2339 1
= 2340 2276
imp 2341 89
all 2342
imp 2343 89
+ 2281 2338
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 89
imp 2337 2353
imp 2354 89
imp 2355 89
imp 232 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
s 1493
= 169 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 1792
all 2370
all 2371
* 309 511
s 2373
+ 2374 1
s 1646
* 2376 5
s 2377
= 2375 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 2373
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
imp 2391 89
imp 2372 2392
imp 2393 89
imp 2394 89
imp 232 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 112 225
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 223 2408
imp 2409 89
= 252 244
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 242 2415
imp 2416 89
= 252 1501
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 1500 2422
imp 2423 89
imp 2417 2424
imp 2294 2425
all 2426
all 2427
= 112 2345
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2344 2433
imp 2434 89
imp 2435 89
imp 2428 2436
imp 2437 89
imp 2438 89
imp 2410 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
spec 2401 5 1389
spec 2442 1 1389
* 51 112
s 2447
= 217 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 51
= 127 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 304 748
imp 2462 89
all 2463
imp 2464 89
= 304 1595
imp 2466 89
all 2467
imp 2468 89
* 51 127
s 2470
= 7 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 5
= 252 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
* 51 17
s 2485
= 7 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 5
= 112 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2484 2499
imp 2469 2500
spec 2264 0 1389
spec 2501 51 2502
spec 483 252 1389
mp 2465 2503 2504
mp 2461 2505 1389
mp 232 1389 2506
= 5 309
imp 2508 89
* 256 252
s 2510
= 514 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 512
= 395 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
+ 256 1
= 2525 1646
imp 2526 89
all 2527
imp 2528 89
= 1261 2290
imp 2530 89
all 2531
imp 2532 89
* 1260 395
s 2534
= 7 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 5
= 309 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
* 1260 127
s 2549
= 7 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 5
= 252 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
imp 2548 2563
imp 2533 2564
* 1 400
imp 1161 2261
imp 2369 2567
all 2568
spec 2569 6 1389
spec 2565 2566 2570
= 330 5
imp 2572 89
all 2573
imp 2574 89
= 1261 6
imp 2576 89
all 2577
imp 2578 89
imp 2575 2579
spec 175 6 1389
spec 2580 309 2581
mp 1925 2582 1389
mp 2529 2571 2583
= 330 511
imp 2585 89
all 2586
imp 2587 89
* 329 395
s 2589
= 7 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 5
= 309 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
= 1496 2535
imp 2604 89
all 2605
imp 2606 89
+ 2540 1494
= 309 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
imp 2603 2615
imp 2588 2616
= 169 1493
imp 2618 89
all 2619
imp 2620 89
* 256 309
s 2622
= 1779 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 1777
= 400 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
imp 1161 2636
imp 2621 2637
all 2638
spec 2639 5 1389
spec 2617 1 2640
mp 1925 2641 1389
all 2569
s 1776
= 169 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 1194
all 2649
all 2650
= 330 2290
imp 2652 89
all 2653
imp 2654 89
imp 683 2603
imp 2655 2656
imp 2651 2657
s 2041
= 169 2659
imp 2660 89
all 2661
imp 2662 89
* 168 511
s 2664
= 7 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 5
= 1493 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 1161
imp 2663 2679
all 2680
all 2681
imp 2261 1161
imp 2369 2683
imp 2682 2684
all 2685
* 168 1493
s 2687
= 7 2688
imp 2689 89
all 2690
imp 2691 89
* 1 2688
+ 2693 5
= 1776 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2692 2699
imp 2700 89
imp 2701 1193
imp 1069 2702
all 2703
all 2704
imp 1084 1193
imp 1201 2706
imp 2705 2707
all 2708
all 2709
* 168 1776
s 2711
= 7 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 5
= 2041 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
= 1493 1077
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 1075 2730
imp 2731 89
imp 2725 2732
imp 1069 2733
all 2734
all 2735
= 400 1125
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 1123 2741
imp 2742 89
imp 2743 2678
imp 1201 2744
imp 2736 2745
all 2746
all 2747
all 2748
* 168 2041
s 2750
= 7 2751
imp 2752 89
all 2753
imp 2754 89
v n13
* 1 2751
+ 2757 5
= 2756 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2755 2763
imp 2764 89
imp 2765 1084
imp 1069 2766
all 2767
all 2768
imp 1208 2701
imp 1201 2770
imp 2769 2771
all 2772
all 2773
all 2774
all 2775
v n14
= 2777 1186
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 1184 2782
imp 2783 89
imp 2784 1084
imp 1069 2785
all 2786
all 2787
= 2041 1077
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 1075 2793
imp 2794 89
imp 1208 2795
imp 1201 2796
imp 2788 2797
all 2798
all 2799
all 2800
all 2801
all 2802
spec 1217 252 1389
spec 2803 127 2804
spec 2776 112 2805
spec 2749 17 2806
spec 2710 1595 2807
spec 2686 5 2808
spec 2658 1 2809
mp 2643 2810 1389
mp 1650 2811 1389
mp 251 2812 1389
mp 2261 2642 2813
mp 2524 2584 2814
intro 2815
= 25 400
imp 2817 89
all 2818
imp 2819 89
= 17 1
imp 2821 89
imp 2822 2575
imp 121 2823
spec 210 5 1389
spec 2824 309 2825
= 330 6
imp 2827 89
all 2828
imp 2829 89
imp 2830 121
spec 896 5 1389
spec 2831 309 2832
mp 1650 2833 1389
mp 2820 2826 2834
mp 2509 2835 1389
mp 1925 2816 2836
mp 526 1389 2837
intro 2838
* 17 1493
s 2840
+ 2841 1
* 1286 127
s 2843
= 2842 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 2840
= 252 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
= 1 17
refl 5
law 2859
subst 2858 5 309 1389 2860
s 2290
* 2862 127
s 2863
= 1496 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 1494
= 252 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
* 1646 112
s 2878
= 7 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 5
= 127 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
+ 1595 1
= 2893 2879
imp 2894 89
all 2895
imp 2896 89
+ 2884 309
= 127 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
+ 1646 1
* 2290 127
s 2907
= 2906 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 400
= 252 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
= 7 2908
imp 2922 89
all 2923
imp 2924 89
+ 2913 5
= 252 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
= 309 1
imp 2933 2934
imp 2921 2935
* 2365 252
s 2937
= 169 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 17
= 395 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
= 7 2938
imp 2952 89
all 2953
imp 2954 89
+ 2943 5
= 395 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2963 104
imp 2951 2964
all 2965
= 169 2590
imp 2967 89
all 2968
imp 2969 89
+ 2595 17
= 309 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2603 104
imp 2978 2979
all 2980
all 2981
= 400 664
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 662 2987
imp 2988 89
= 400 676
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 675 2994
imp 2995 89
imp 2996 104
imp 2989 2997
all 2998
all 2999
all 3000
spec 689 112 1389
spec 3001 17 3002
spec 2982 309 3003
spec 2966 395 3004
spec 2936 1 3005
* 1646 252
s 3007
= 2893 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 309
= 395 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
= 2906 1646
imp 3022 89
all 3023
imp 3024 89
+ 2290 1
= 3026 2290
imp 3027 89
all 3028
imp 3029 89
* 2290 395
s 3031
= 7 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 5
= 309 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 2933
imp 3030 3046
spec 2569 309 1389
spec 3047 395 3048
spec 92 1595 1389
mp 3025 3049 3050
mp 3021 3051 1389
mp 2905 3006 3052
= 169 1002
imp 3054 89
all 3055
imp 3056 89
* 1 1002
+ 3058 17
= 252 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
subst 3066 5 309 1389 1389
mp 2892 3053 3067
subst 2877 395 1 3068 1389
subst 2857 309 5 2861 3069
mp 526 1389 3070
intro 3071
mp 2509 2839 3072
intro 3073
dne 3074
intro 3075
intro 3076
gen 3077
gen 3078
mp 2221 1389 3079
mp 2236 3080 1389
intro 3081
mp 2239 2507 3082
intro 3083
mp 2242 2446 3084
intro 3085
mp 2444 2445 3086
intro 3087
intro 3088
mp 2265 1389 1389
intro 3090
intro 3091
mp 2267 1389 3092
intro 3093
dne 3094
mp 2265 3089 3095
intro 3096
mp 2236 1389 1389
intro 3098
intro 3099
mp 2267 1389 3100
intro 3101
dne 3102
mp 2236 3097 3103
intro 3104
mp 2268 3105 1389
mp 2403 1389 3106
intro 3107
gen 3108
mp 2270 1389 3109
intro 3110
dne 3111
mp 2364 1389 3112
intro 3113
gen 3114
mp 2273 2334 3115
intro 3116
dne 3117
intro 3118
mp 435 1389 1389
intro 3120
intro 3121
mp 821 1389 3122
intro 3123
dne 3124
mp 435 3119 3125
intro 3126
mp 820 1389 1389
intro 3128
intro 3129
mp 821 1389 3130
intro 3131
dne 3132
mp 820 3127 3133
intro 3134
mp 822 1389 1389
intro 3136
intro 3137
mp 824 1389 3138
intro 3139
dne 3140
mp 822 3135 3141
intro 3142
mp 232 1389 1389
intro 3144
intro 3145
mp 824 1389 3146
intro 3147
dne 3148
mp 232 3143 3149
intro 3150
mp 825 3151 1389
mp 2248 1389 3152
intro 3153
gen 3154
mp 827 1389 3155
intro 3156
dne 3157
mp 2218 1389 3158
intro 3159
gen 3160
mp 830 1389 3161
intro 3162
dne 3163
intro 3164
gen 3165
gen 3166
gen 3167
mp 1249 2188 3168
intro 3169
* 329 309
s 3171
= 7 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 5
= 400 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
all 3186
imp 1193 89
all 3188
imp 3189 89
= 1493 244
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 242 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
all 3200
spec 746 395 1389
spec 3201 252 3202
spec 3190 5 3203
= 169 3172
imp 3205 89
all 3206
imp 3207 89
+ 3177 17
= 400 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
* 420 400
s 3217
= 7 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 5
= 511 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
= 169 961
imp 3232 89
all 3233
imp 3234 89
* 1 961
+ 3236 17
= 395 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
= 7 961
imp 3245 89
all 3246
imp 3247 89
+ 3236 5
= 395 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
* 420 395
s 3257
= 169 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 17
= 309 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
= 7 3258
imp 3272 89
all 3273
imp 3274 89
+ 3263 5
= 309 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3275 3281
imp 3282 89
imp 3283 104
imp 3271 3284
* 531 309
s 3286
= 169 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 17
= 400 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
= 7 3287
imp 3301 89
all 3302
imp 3303 89
+ 3292 5
= 400 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3304 3310
imp 3311 89
imp 3312 104
imp 3300 3313
all 3314
* 329 400
s 3316
= 169 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 17
= 511 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
= 7 3317
imp 3331 89
all 3332
imp 3333 89
+ 3322 5
= 511 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 104
imp 3330 3343
all 3344
all 3345
= 1493 664
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 662 3351
imp 3352 89
= 1493 676
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 675 3358
imp 3359 89
imp 3360 104
imp 3353 3361
all 3362
all 3363
all 3364
spec 689 252 1389
spec 3365 127 3366
spec 3346 17 3367
spec 3315 1 3368
spec 3285 5 3369
= 330 127
imp 3371 89
all 3372
imp 3373 89
= 563 252
imp 3375 89
all 3376
imp 3377 89
imp 3231 3283
imp 3378 3379
imp 399 2679
all 3381
spec 3382 17 1389
spec 3380 1 3383
mp 3374 3384 1389
mp 3185 3385 1389
mp 3256 3370 3386
mp 3244 3387 1389
subst 3231 1 5 3388 1389
mp 3216 1389 3389
intro 3390
gen 3391
mp 3187 3204 3392
intro 3393
dne 3394
intro 3395
intro 3396
intro 3397
gen 3398
gen 3399
gen 3400
gen 3401
gen 3402
gen 3403
gen 3404
mp 1218 3170 3405
intro 3406
imp 562 908
imp 308 3408
all 3409
+ 252 17
+ 3411 1
= 3412 5
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 89
imp 308 3420
imp 3421 89
imp 3422 89
all 3423
+ 395 112
+ 3425 1
= 3426 5
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 911 3431
imp 3432 89
imp 3433 89
imp 308 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
spec 921 113 1389
spec 3439 5 3440
= 563 533
imp 3442 89
all 3443
imp 3444 89
+ 538 127
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 1193 251
imp 510 3454
all 3455
all 3456
imp 3457 89
imp 3453 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 1161 1132
imp 399 3467
all 3468
all 3469
imp 3470 89
all 3471
= 1487 5
imp 3473 89
all 3474
imp 3475 89
= 8 252
imp 3477 89
all 3478
imp 3479 89
imp 3480 908
imp 308 3481
all 3482
= 1770 5
imp 3484 89
all 3485
imp 3486 89
imp 1193 1132
imp 510 3488
all 3489
all 3490
imp 3491 89
all 3492
imp 3493 89
imp 3487 3494
imp 3483 3495
imp 308 3496
= 2035 5
imp 3498 89
all 3499
imp 3500 89
imp 2678 1132
imp 1069 3502
all 3503
all 3504
imp 3505 89
all 3506
imp 3507 89
imp 3501 3508
imp 911 3509
imp 308 3510
all 3511
+ 400 1
= 3513 5
imp 3514 89
all 3515
imp 3516 89
= 1776 1077
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 1075 3522
imp 3523 89
imp 3524 1132
imp 1069 3525
all 3526
all 3527
imp 3528 89
all 3529
imp 3530 89
imp 3517 3531
imp 911 3532
imp 308 3533
all 3534
all 3535
spec 1145 127 1389
spec 3536 112 3537
spec 3512 17 3538
spec 3497 1 3539
mp 308 3540 1389
mp 3410 3541 1389
= 1487 3411
imp 3543 89
all 3544
imp 3545 89
= 1770 3425
imp 3547 89
all 3548
imp 3549 89
imp 3430 3487
imp 3550 3551
= 2035 17
imp 3553 89
all 3554
imp 3555 89
imp 108 3501
imp 3556 3557
all 3558
+ 127 5
spec 125 127 1389
spec 3559 3560 3561
spec 3552 1 3562
= 3560 3560
spec 3544 5 1389
refl 3560
law 3566
mp 3564 3565 3567
intro 3568
mp 3546 3563 3569
mp 3416 3570 1389
mp 3476 3542 3571
+ 531 1
= 3573 1930
imp 3574 89
all 3575
imp 3576 89
+ 1935 252
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3577 3583
imp 3584 89
imp 2678 251
imp 1925 3586
all 3587
all 3588
imp 3589 89
imp 3585 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
* 531 112
s 3599
= 563 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 127
= 5 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
= 127 2254
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 2252 3618
imp 3619 89
= 112 2254
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 2252 3625
imp 3626 89
imp 3620 3627
imp 510 3628
all 3629
all 3630
imp 3631 89
imp 3613 3632
imp 3633 89
imp 3634 89
all 3635
imp 3480 993
imp 308 3637
all 3638
= 8 395
imp 3640 89
all 3641
imp 3642 89
imp 3643 1055
imp 308 3644
all 3645
* 748 127
s 3647
= 169 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 17
= 5 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 252 1077
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 1075 3666
imp 3667 89
imp 3668 1091
imp 1925 3669
all 3670
all 3671
imp 3672 89
imp 3661 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 451 3678
imp 3646 3679
imp 499 3680
imp 451 949
imp 308 3682
all 3683
= 5 3237
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3235 3689
imp 3690 89
= 395 1154
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 1152 3696
imp 3697 89
= 112 1154
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 1152 3703
imp 3704 89
imp 3698 3705
imp 1069 3706
all 3707
all 3708
imp 3709 89
imp 3691 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 562 3715
imp 3684 3716
imp 945 3717
all 3718
spec 1107 1 1389
spec 1106 5 3720
spec 3719 112 3721
spec 3681 17 3722
mp 387 3723 1389
mp 3639 3724 1389
= 3426 17
imp 3726 89
all 3727
imp 3728 89
= 113 3425
imp 3730 89
all 3731
imp 3732 89
+ 309 127
= 128 3734
imp 3735 89
all 3736
imp 3737 89
+ 3734 1
= 3739 5
imp 3740 89
all 3741
imp 3742 89
imp 3743 1117
imp 3738 3744
= 1487 17
imp 3746 89
all 3747
imp 3748 89
imp 108 3476
imp 3749 3750
all 3751
spec 125 17 1389
spec 3752 3411 3753
spec 3745 5 3754
+ 17 252
= 3756 3411
spec 3731 252 1389
+ 1 112
= 113 3759
spec 15 17 1389
spec 3760 252 3761
mp 3757 3758 3762
intro 3763
mp 3733 3755 3764
mp 3729 3765 1389
mp 117 3725 3766
+ 748 1
* 1595 5
s 3769
= 3768 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 395
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
= 169 511
imp 3784 89
all 3785
imp 3786 89
imp 2701 251
imp 3787 3788
all 3789
all 3790
imp 3791 89
imp 3783 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
spec 3798 1 1389
imp 1193 3627
imp 510 3802
all 3803
all 3804
imp 3805 89
imp 3613 3806
imp 3807 89
spec 3593 17 1389
mp 3613 1389 1389
= 330 400
imp 3811 89
all 3812
imp 3813 89
= 252 2596
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 2594 3819
imp 3820 89
= 127 2596
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 2594 3826
imp 3827 89
imp 3821 3828
imp 3814 3829
= 252 1154
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 1152 3835
imp 3836 89
imp 3698 3837
imp 3787 3838
all 3839
spec 3840 5 1389
spec 3830 1 3841
mp 510 3842 1389
* 329 511
s 3844
= 7 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 5
= 1493 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
imp 3858 3821
imp 3814 3859
imp 2701 3698
imp 3787 3861
all 3862
spec 3863 5 1389
spec 3860 1 3864
mp 510 3865 1389
mp 1193 3866 1389
mp 3620 3843 3867
intro 3868
intro 3869
gen 3870
gen 3871
mp 3805 3810 3872
intro 3873
mp 3808 3809 3874
intro 3875
mp 3595 3801 3876
intro 3877
intro 3878
mp 3631 1389 1389
intro 3880
intro 3881
mp 3633 1389 3882
intro 3883
dne 3884
mp 3631 3879 3885
intro 3886
intro 3810
intro 3888
mp 3633 1389 3889
intro 3890
dne 3891
mp 3613 3887 3892
intro 3893
mp 3634 3894 1389
mp 3800 1389 3895
intro 3896
gen 3897
mp 3636 3767 3898
intro 3899
dne 3900
mp 3598 1389 3901
intro 3902
gen 3903
mp 3472 3572 3904
intro 3905
dne 3906
intro 3907
mp 3416 1389 1389
intro 3909
intro 3910
mp 3418 1389 3911
intro 3912
dne 3913
mp 3416 3908 3914
intro 3915
mp 3410 1389 1389
intro 3917
intro 3918
mp 3418 1389 3919
intro 3920
dne 3921
mp 3410 3916 3922
intro 3923
mp 3419 1389 1389
intro 3925
intro 3926
mp 3421 1389 3927
intro 3928
dne 3929
mp 3419 3924 3930
intro 3931
mp 308 1389 1389
intro 3933
intro 3934
mp 3421 1389 3935
intro 3936
dne 3937
mp 308 3932 3938
intro 3939
mp 3422 3940 1389
mp 3466 1389 3941
intro 3942
gen 3943
mp 3424 3441 3944
intro 3945
dne 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 1178 3407 3951
intro 3952
= 169 127
imp 3954 89
all 3955
imp 3956 89
imp 1161 3627
imp 3957 3958
all 3959
all 3960
imp 3961 89
all 3962
imp 3963 89
imp 451 3964
all 3965
= 25 17
imp 3967 89
all 3968
imp 3969 89
spec 3965 5 1389
spec 92 5 1389
mp 3970 3971 3972
intro 3973
= 169 420
imp 3975 89
all 3976
imp 3977 89
imp 3978 3958
all 3979
all 3980
imp 3981 89
all 3982
imp 3983 89
imp 1000 3984
imp 3965 3985
all 3986
= 2 17
imp 3988 89
all 3989
imp 3990 89
imp 236 1133
all 3992
all 3993
imp 3994 89
all 3995
imp 3996 89
imp 3991 3997
ind 3965
= 0 244
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 242 4004
imp 4005 89
imp 2261 4006
imp 236 4007
all 4008
all 4009
spec 3995 0 1389
= 169 17
imp 4012 89
all 4013
imp 4014 89
spec 181 5 1389
= 330 0
imp 4017 89
all 4018
imp 4019 89
imp 97 2575
imp 4020 4021
= 563 17
imp 4023 89
all 4024
imp 4025 89
imp 108 2119
imp 4026 4027
all 4028
spec 125 6 1389
spec 4029 0 4030
spec 4022 5 4031
mp 236 4032 1389
spec 97 5 1389
mp 3991 4033 4034
mp 4015 4016 4035
intro 4036
dne 4037
intro 4038
intro 4039
gen 4040
gen 4041
mp 4010 4011 4042
intro 4043
intro 4044
mp 3998 3999 4045
mp 451 1389 1389
= 169 531
imp 4048 89
all 4049
imp 4050 89
imp 1193 1091
imp 4051 4052
all 4053
all 4054
imp 4055 89
all 4056
imp 4057 89
imp 2603 89
all 4059
imp 1161 89
all 4061
imp 4062 89
= 511 244
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 242 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
all 4073
spec 746 252 1389
spec 4074 127 4075
spec 4063 5 4076
imp 2678 3705
imp 752 4078
all 4079
all 4080
imp 4081 89
all 4082
imp 4083 89
* 420 252
s 4085
= 169 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 17
= 5 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 3837 3705
imp 399 4100
all 4101
all 4102
imp 4103 89
imp 4099 4104
imp 4105 89
imp 4106 89
all 4107
= 304 252
imp 4109 89
all 4110
imp 4111 89
= 59 395
imp 4113 89
all 4114
imp 4115 89
imp 3480 4116
imp 308 4117
all 4118
* 531 395
s 4120
= 169 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 17
= 5 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
= 395 1186
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 1184 4139
imp 4140 89
= 112 1186
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 1184 4146
imp 4147 89
imp 4141 4148
imp 510 4149
all 4150
all 4151
imp 4152 89
imp 4134 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 3480 4158
imp 4119 4159
imp 4112 4160
= 304 395
imp 4162 89
all 4163
imp 4164 89
= 59 309
imp 4166 89
all 4167
imp 4168 89
imp 451 4169
imp 308 4170
all 4171
= 5 3209
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 3208 4177
imp 4178 89
= 309 2671
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 2669 4184
imp 4185 89
= 112 2671
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 2669 4191
imp 4192 89
imp 4186 4193
imp 1069 4194
all 4195
all 4196
imp 4197 89
imp 4179 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 3643 4203
imp 4172 4204
imp 4165 4205
all 4206
= 400 1077
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 1075 4212
imp 4213 89
imp 4214 1091
imp 1069 4215
all 4216
all 4217
imp 4218 89
imp 1065 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 451 4224
imp 1058 4225
imp 499 4226
all 4227
all 4228
spec 1107 5 1389
spec 4229 112 4230
spec 4207 17 4231
spec 4161 1 4232
mp 945 4233 1389
= 8 309
imp 4235 89
all 4236
imp 4237 89
imp 4238 4116
imp 308 4239
spec 4240 1 1389
mp 308 4241 1389
= 128 395
imp 4243 89
all 4244
imp 4245 89
= 25 252
imp 4247 89
all 4248
imp 4249 89
imp 3476 108
imp 4250 4251
spec 124 112 2122
spec 4252 252 4253
mp 562 4254 1389
mp 4246 4255 1389
mp 3643 4242 4256
intro 4257
intro 4258
gen 4259
mp 952 4234 4260
= 2035 127
imp 4262 89
all 4263
imp 4264 89
imp 3517 108
imp 2820 4266
spec 124 395 2122
spec 4267 112 4268
* 420 309
s 4270
= 7 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 5
= 400 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
= 8 400
imp 4285 89
all 4286
imp 4287 89
imp 4284 4288
= 8 511
imp 4290 89
all 4291
imp 4292 89
imp 1193 4293
all 4294
= 8 1493
imp 4296 89
all 4297
imp 4298 89
imp 3197 4299
all 4300
all 4301
spec 1112 395 1389
spec 4302 252 4303
spec 4295 17 4304
spec 4289 1 4305
mp 2603 4306 1389
mp 4238 4269 4307
mp 4265 4308 1389
mp 562 4261 4309
imp 2701 4148
imp 1599 4311
all 4312
all 4313
imp 4314 89
all 4315
imp 4316 89
spec 4315 1 1389
= 5 252
imp 4319 89
= 330 309
imp 4321 89
all 4322
imp 4323 89
= 395 3335
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 3334 4329
imp 4330 89
= 127 3335
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 3334 4336
imp 4337 89
imp 4331 4338
imp 4324 4339
= 252 2671
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 2669 4345
imp 4346 89
imp 4186 4347
imp 1925 4348
all 4349
spec 4350 5 1389
spec 4340 1 4351
mp 399 4352 1389
* 329 1493
s 4354
= 7 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 5
= 1776 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 4331
imp 4324 4369
imp 2725 4186
imp 1925 4371
all 4372
spec 4373 5 1389
spec 4370 1 4374
mp 399 4375 1389
mp 2678 4376 1389
mp 3837 4353 4377
intro 4378
= 25 395
imp 4380 89
all 4381
imp 4382 89
spec 2824 252 2825
spec 2831 252 2832
mp 752 4385 1389
mp 4383 4384 4386
mp 4320 4387 1389
mp 399 4379 4388
mp 3705 1389 4389
intro 4390
* 6 400
s 4392
= 169 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 17
= 127 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
subst 2858 5 252 1389 2860
* 748 511
s 4408
= 7 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 5
= 1493 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
* 1595 400
s 4423
= 7 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 5
= 127 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
= 563 4409
imp 4438 89
all 4439
imp 4440 89
+ 4414 127
= 1493 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
* 1595 1493
s 4450
= 3573 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 252
= 1776 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
= 7 4451
imp 4465 89
all 4466
imp 4467 89
+ 4456 5
= 1776 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
= 127 1
imp 4476 4477
imp 4464 4478
* 1646 1776
s 4480
= 169 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 17
= 2041 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 4481
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 2041 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 104
imp 4494 4507
all 4508
* 329 2041
s 4510
= 169 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 17
= 2756 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
= 7 4511
imp 4525 89
all 4526
imp 4527 89
+ 4516 5
= 2756 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 104
imp 4524 4537
all 4538
all 4539
= 2777 664
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 662 4545
imp 4546 89
= 2777 676
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 675 4552
imp 4553 89
imp 4554 104
imp 4547 4555
all 4556
all 4557
all 4558
spec 689 511 1389
spec 4559 400 4560
spec 4540 252 4561
spec 4509 112 4562
spec 4479 1 4563
mp 4449 4564 1389
mp 4422 4565 1389
subst 4437 112 1 4566 1389
intro 4567
* 6 1493
s 4569
= 169 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 17
= 1776 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
= 1 395
refl 252
law 4585
subst 4584 252 5 4407 4586
subst 4583 5 252 4587 1389
mp 4422 4568 4588
subst 4406 252 5 4407 4589
mp 3705 1389 4590
intro 4591
mp 4320 4391 4592
intro 4593
dne 4594
intro 4595
intro 4596
gen 4597
gen 4598
mp 4081 4318 4599
intro 4600
intro 4601
mp 4103 1389 1389
intro 4603
intro 4604
mp 4105 1389 4605
intro 4606
dne 4607
mp 4103 4602 4608
intro 4609
mp 4099 1389 1389
intro 4611
intro 4612
mp 4105 1389 4613
intro 4614
dne 4615
mp 4099 4610 4616
intro 4617
mp 4106 4618 1389
mp 4317 1389 4619
intro 4620
gen 4621
mp 4108 4310 4622
intro 4623
dne 4624
mp 4084 1389 4625
intro 4626
gen 4627
mp 4060 4077 4628
intro 4629
dne 4630
mp 4058 1389 4631
intro 4632
gen 4633
mp 3963 4047 4634
intro 4635
dne 4636
intro 4637
= 25 168
imp 4639 89
all 4640
imp 4641 89
imp 186 108
imp 4642 4643
spec 124 193 2122
spec 4644 17 4645
spec 102 1 1389
mp 102 4646 4647
mp 1000 4648 1389
mp 451 4638 4649
intro 4650
intro 4651
gen 4652
mp 3987 4046 4653
mp 3966 3974 4654
intro 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
mp 1146 3953 4662
intro 4663
mp 248 1389 1389
intro 4665
intro 4666
mp 250 1389 4667
intro 4668
dne 4669
+ 5 243
= 4671 127
spec 4248 243 1389
* 5 658
+ 17 4674
= 4675 1
= 1 252
refl 127
law 4678
subst 4677 127 244 1389 4679
= 25 42
spec 15 5 1389
spec 4681 243 4682
subst 4676 244 127 4680 4683
mp 4672 4673 4684
intro 4685
mp 4250 1389 4686
intro 4687
gen 4688
mp 247 4670 4689
intro 4690
dne 4691
intro 4692
gen 4693
gen 4694
gen 4695
gen 4696
mp 1113 4664 4697
intro 4698
= 7 127
imp 4700 89
all 4701
imp 4702 89
* 6 252
s 4704
* 4705 1
* 4086 17
s 4707
= 4706 4708
imp 4709 89
all 4710
imp 4711 89
imp 4703 4712
all 4713
imp 4714 89
all 4715
imp 204 949
imp 308 4717
all 4718
* 6 395
s 4720
* 4721 1
* 2590 17
s 4723
= 4722 4724
imp 4725 89
all 4726
imp 4727 89
imp 1000 4728
all 4729
imp 4730 89
all 4731
imp 4732 89
imp 4719 4733
imp 945 4734
spec 1017 17 1389
spec 4735 5 4736
mp 499 4737 1389
mp 1058 4738 1389
= 330 4086
imp 4740 89
all 4741
imp 4742 89
+ 4091 112
= 5 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 1161 3705
imp 399 4752
all 4753
all 4754
imp 4755 89
imp 4751 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
* 658 5
s 4762
* 657 252
+ 4764 17
* 4763 4765
+ 252 4766
= 4767 664
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 662 4772
imp 4773 89
* 4121 112
s 4775
* 4120 309
+ 4777 127
* 4776 4778
+ 309 4779
= 4780 1077
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 1075 4785
imp 4786 89
imp 1084 4787
imp 1069 4788
all 4789
all 4790
imp 4791 89
imp 4774 4792
imp 4793 89
s 643
* 237 127
+ 4796 5
* 4795 4797
+ 127 4798
spec 4759 4799 1389
= 25 657
imp 4801 89
all 4802
imp 4803 89
imp 121 2830
spec 175 5 1389
spec 4805 237 4806
= 128 657
imp 4808 89
all 4809
imp 4810 89
= 25 127
imp 4812 89
all 4813
imp 4814 89
= 113 252
imp 4816 89
all 4817
imp 4818 89
imp 3476 121
imp 4819 4820
= 128 17
imp 4822 89
all 4823
imp 4824 89
imp 108 1117
imp 4825 4826
all 4827
spec 125 5 1389
spec 4828 112 4829
spec 4821 237 4830
mp 4815 4831 1389
+ 2470 1
= 4833 657
imp 4834 89
all 4835
imp 4836 89
= 128 2470
imp 4838 89
all 4839
imp 4840 89
* 51 252
= 1487 4842
imp 4843 89
all 4844
imp 4845 89
+ 4842 1
= 4847 5
imp 4848 89
all 4849
imp 4850 89
imp 4851 3476
imp 4846 4852
= 1770 17
imp 4854 89
all 4855
imp 4856 89
imp 108 3487
imp 4857 4858
all 4859
spec 125 112 1389
spec 4860 2447 4861
spec 4853 237 4862
= 112 2447
imp 4477 3476
spec 110 112 1389
spec 4865 2447 4866
= 1 2470
spec 56 112 1389
refl 2447
law 4870
subst 4868 2447 112 4869 4871
mp 4864 4867 4872
mp 4841 4863 4873
= 128 127
imp 4875 89
all 4876
imp 4877 89
= 304 420
imp 4879 89
all 4880
imp 4881 89
= 4847 421
imp 4883 89
all 4884
imp 4885 89
imp 3476 4886
imp 4882 4887
= 304 531
imp 4889 89
all 4890
imp 4891 89
+ 2485 1
= 4893 532
imp 4894 89
all 4895
imp 4896 89
imp 108 4897
imp 4892 4898
all 4899
= 4893 148
imp 4901 89
all 4902
imp 4903 89
imp 108 4904
imp 499 4905
all 4906
all 4907
spec 157 51 1389
spec 4908 168 4909
spec 4900 112 4910
spec 4888 112 4911
spec 483 17 1389
mp 1451 4912 4913
spec 92 112 1389
mp 4878 4914 4915
mp 4837 4874 4916
mp 4811 4832 4917
mp 4804 4807 4918
mp 662 1389 4919
* 1 4797
+ 4921 127
* 4922 238
+ 4923 5
= 4799 4924
spec 4769 4922 1389
s 1032
* 4927 4765
+ 252 4928
* 1 4765
+ 4930 252
* 4931 658
+ 4932 17
= 4929 4933
* 4086 1
s 4935
* 4085 395
+ 4937 5
* 4936 4938
+ 395 4939
* 1 4938
+ 4941 395
* 4942 4086
+ 4943 5
= 4940 4944
all 4945
* 4121 1
s 4947
* 4120 17
+ 4949 5
* 4948 4950
+ 17 4951
* 1 4950
+ 4953 17
* 4954 4121
+ 4955 5
= 4952 4956
all 4957
all 4958
spec 1030 237 1389
spec 4959 127 4960
spec 4946 5 4961
spec 4934 1 4962
mp 4925 4926 4963
intro 4964
mp 4771 4920 4965
intro 4966
mp 4774 1389 4967
* 1071 1
= 4969 4779
imp 4970 89
all 4971
imp 4972 89
* 3172 1
= 4974 5
imp 4975 89
all 4976
imp 4977 89
+ 400 5
= 4979 3209
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 3208 4984
imp 4985 89
imp 4978 4986
imp 3216 4987
+ 4937 112
* 4708 4989
= 169 3218
imp 4991 89
all 4992
imp 4993 89
+ 3223 17
= 511 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
* 3218 1
= 5003 5
imp 5004 89
all 5005
imp 5006 89
+ 511 5
= 5008 4995
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 4994 5013
imp 5014 89
imp 5007 5015
imp 5002 5016
all 5017
= 169 3845
imp 5019 89
all 5020
imp 5021 89
+ 3850 17
= 1493 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
* 3845 1
= 5031 5
imp 5032 89
all 5033
imp 5034 89
+ 1493 5
= 5036 5023
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5022 5041
imp 5042 89
imp 5035 5043
imp 5030 5044
all 5045
all 5046
= 1776 664
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 662 5052
imp 5053 89
+ 1776 5
= 5055 664
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 662 5060
imp 5061 89
imp 1036 5062
imp 5054 5063
all 5064
all 5065
all 5066
spec 1050 395 1389
spec 5067 252 5068
spec 5047 5 5069
spec 5018 1 5070
spec 4988 4990 5071
mp 1084 5072 1389
= 4969 4776
imp 5074 89
all 5075
imp 5076 89
* 748 309
s 5078
* 5079 127
s 5080
= 4974 5081
imp 5082 89
all 5083
imp 5084 89
* 5081 5
= 4974 5086
imp 5087 89
all 5088
imp 5089 89
imp 5085 5090
= 5003 17
imp 5092 89
all 5093
imp 5094 89
= 5003 69
imp 5096 89
all 5097
imp 5098 89
imp 5095 5099
all 5100
spec 893 4705 1389
spec 5101 4708 5102
spec 5091 4989 5103
= 7 395
imp 5105 89
all 5106
imp 5107 89
* 6 309
s 5109
* 5110 1
= 5111 5081
imp 5112 89
all 5113
imp 5114 89
imp 5108 5115
spec 5116 5 1389
mp 1069 5117 1389
mp 5077 5104 5118
mp 4973 5073 5119
intro 5120
intro 5121
gen 5122
gen 5123
mp 4791 4968 5124
intro 5125
mp 4794 4800 5126
intro 5127
mp 4761 1389 5128
intro 5129
gen 5130
mp 4716 4739 5131
intro 5132
dne 5133
intro 5134
intro 5135
intro 5136
gen 5137
gen 5138
gen 5139
gen 5140
mp 1108 4699 5141
intro 5142
mp 662 1389 1389
intro 5144
intro 5145
mp 670 1389 5146
intro 5147
dne 5148
mp 662 1389 5149
mp 668 1389 1389
intro 5151
intro 5152
mp 670 1389 5153
intro 5154
dne 5155
+ 395 17
= 5157 4744
imp 5158 89
all 5159
imp 5160 89
= 4935 17
imp 5162 89
all 5163
+ 309 112
+ 4126 127
= 5165 5166
imp 5167 89
all 5168
imp 5169 89
* 8 4086
+ 5171 112
= 5157 5172
spec 5168 8 1389
* 18 4121
+ 5175 127
= 3759 5176
* 5 4086
+ 5178 112
= 1 309
refl 395
law 5181
subst 5180 395 5179 1389 5182
* 17 4121
+ 5184 127
+ 5185 1
= 5186 5176
= 1 112
* 4121 5
= 1 5189
refl 4935
law 5191
subst 5190 4935 17 1389 5192
refl 17
law 5194
subst 5188 17 4935 5193 5195
+ 5185 5189
= 5197 1
* 127 252
* 1 5199
* 1 252
* 5 5199
+ 253 112
+ 5202 5203
+ 5 5204
+ 5201 5205
+ 5200 5206
+ 1 5207
= 1 5176
= 5176 1
+ 5202 253
+ 5 5211
+ 5201 5212
+ 5200 5213
+ 1 5214
+ 5215 112
* 252 395
* 5 5217
* 17 5217
* 17 395
+ 5219 5220
+ 17 5221
+ 691 5222
+ 5218 5223
+ 5 5224
+ 5225 127
= 5226 1
+ 5214 112
+ 1 5228
+ 5224 127
+ 5 5230
= 5231 8
= 5230 1
+ 5213 112
+ 5200 5234
+ 5223 127
+ 5218 5236
+ 5218 1
= 5237 5238
= 5236 1
+ 5212 112
+ 5201 5241
+ 5222 127
+ 691 5243
+ 691 1
= 5244 5245
= 5243 1
+ 5211 112
+ 5 5248
+ 5221 127
+ 17 5250
= 5251 25
+ 5221 1
+ 5220 1
+ 5219 5254
= 5253 5255
* 395 309
* 112 5257
+ 5258 5
+ 5259 1
+ 5258 8
= 5260 5261
all 5262
spec 23 5202 1389
spec 5263 253 5264
spec 5256 112 5265
refl 5249
law 5267
subst 5252 5248 5204 5266 5268
+ 5222 1
+ 17 5253
= 5270 5271
+ 112 8
= 159 5273
all 5274
spec 23 5 1389
spec 5275 5211 5276
spec 5272 112 5277
subst 5247 5249 5205 5269 5278
refl 5242
law 5280
subst 5246 5241 5205 5279 5281
+ 5223 1
+ 691 5270
= 5283 5284
* 17 309
+ 5286 5
+ 5287 1
+ 5286 8
= 5288 5289
all 5290
spec 23 5201 1389
spec 5291 5212 5292
spec 5285 112 5293
subst 5240 5242 5206 5282 5294
refl 5235
law 5296
subst 5239 5234 5206 5295 5297
+ 5224 1
+ 5218 5283
= 5299 5300
* 17 5257
+ 5302 5
+ 5303 1
+ 5302 8
= 5304 5305
all 5306
spec 23 5200 1389
spec 5307 5213 5308
spec 5301 112 5309
subst 5233 5235 5207 5298 5310
refl 5229
law 5312
subst 5232 5228 5207 5311 5313
+ 5225 1
+ 5 5299
= 5315 5316
spec 23 1 1389
spec 22 5214 5318
spec 5317 112 5319
subst 5227 5229 5208 5314 5320
+ 1 127
= 5176 5322
= 5175 1
+ 5199 252
+ 51 5325
* 13 5326
+ 5 17
+ 5217 395
+ 51 5329
* 5328 5330
= 5331 1
+ 5200 5201
+ 1 5333
+ 5334 5212
+ 5218 691
+ 5 5336
+ 5337 5222
= 5338 1
+ 5333 5212
+ 1 5340
+ 5336 5222
+ 5 5342
= 5343 8
+ 5336 1
+ 5218 5245
= 5345 5346
spec 5307 5201 5308
spec 5347 5212 5348
refl 5341
law 5350
subst 5344 5340 5214 5349 5351
+ 5337 1
+ 5 5345
= 5353 5354
spec 22 5333 5318
spec 5355 5212 5356
subst 5339 5341 5215 5352 5357
* 1 5326
* 5 5326
+ 5359 5360
* 5 5330
* 17 5330
+ 5362 5363
= 5364 1
+ 5334 5360
+ 5337 5363
= 5367 5353
= 5363 1
* 5 51
* 5 5325
+ 5370 5371
* 17 51
* 17 5329
+ 5373 5374
= 5375 1
+ 5 5371
+ 17 5374
= 5378 25
+ 5217 1
* 17 5380
+ 5219 70
= 5381 5382
* 112 8
+ 148 882
= 5384 5385
all 5386
spec 74 5 1389
spec 5387 5199 5388
spec 5383 252 5389
refl 5377
law 5391
subst 5379 5371 5211 5390 5392
+ 1 5374
= 5375 5394
spec 53 5 1389
refl 5372
law 5397
subst 5395 5370 5 5396 5398
subst 5376 5377 5212 5393 5399
* 17 304
+ 5373 70
= 5401 5402
spec 5387 51 5388
spec 5403 5325 5404
subst 5369 5372 5212 5400 5405
refl 5366
law 5407
subst 5368 5360 5212 5406 5408
+ 1 5363
= 5364 5410
= 5362 1
* 1 5325
+ 52 5413
* 5 5329
+ 5370 5415
= 5416 1
+ 1 5413
+ 5 5415
= 5419 8
* 5 5380
+ 5218 59
= 5421 5422
spec 74 1 1389
spec 73 5199 5424
spec 5423 252 5425
refl 5418
law 5427
subst 5420 5413 5333 5426 5428
+ 1 5415
= 5416 5430
spec 53 1 1389
refl 5414
law 5433
subst 5431 52 1 5432 5434
subst 5417 5418 5334 5429 5435
* 5 304
+ 5370 59
= 5437 5438
spec 73 51 5424
spec 5439 5325 5440
subst 5412 5414 5334 5436 5441
refl 5361
law 5443
subst 5411 5359 5334 5442 5444
subst 5365 5366 5335 5409 5445
* 5328 1
+ 59 70
= 5447 5448
spec 80 1 1389
spec 79 5 5450
spec 5449 5326 5451
subst 5332 5361 5335 5446 5452
subst 5332 5335 5215 5358 5453
* 13 4086
* 5328 4121
= 5456 5447
= 4121 1
+ 5325 51
+ 5329 51
= 5460 1
+ 51 252
+ 5199 5462
+ 5217 304
+ 51 5380
= 5464 5465
+ 5257 8
+ 5257 1
+ 5 5468
= 5467 5469
all 5470
spec 34 5199 1389
spec 5471 51 5472
spec 5466 252 5473
+ 252 51
+ 5199 5475
+ 395 51
+ 5217 5477
= 5478 5380
+ 1 395
= 1770 5480
spec 15 252 1389
spec 5481 51 5482
refl 5476
law 5484
subst 5479 5475 5462 5483 5485
+ 5329 1
+ 5217 1770
= 5487 5488
+ 5257 5
+ 5490 1
= 5491 5467
all 5492
spec 23 5199 1389
spec 5493 252 5494
spec 5489 51 5495
subst 5461 5476 5463 5486 5496
subst 5461 5463 5326 5474 5497
s 5325
= 1 5460
+ 5325 0
s 5501
+ 5329 0
s 5503
= 5504 193
add0 5325
law 5506
refl 5502
law 5508
subst 5505 5501 5325 5507 5509
addS 5325 0
law 5511
subst 5461 5502 5499 5510 5512
refl 5459
law 5514
subst 5500 5459 5499 5513 5515
= 4121 193
= 4120 1
+ 51 127
* 5519 252
* 5462 395
= 5521 1
+ 252 5199
spec 5481 5199 5482
+ 4842 5199
* 51 395
+ 5526 5217
+ 1 5217
= 5527 5528
spec 56 252 1389
refl 5525
law 5531
subst 5529 4842 252 5530 5532
* 5462 1
* 252 1
+ 55 5535
= 5534 5536
+ 51 5
* 5538 1
+ 55 59
= 5539 5540
all 5541
spec 80 51 1389
spec 5542 127 5543
spec 5537 252 5544
subst 5522 5525 5523 5533 5545
subst 5522 5523 5325 5524 5546
* 1 395
= 4120 5548
= 531 1
+ 127 51
+ 1 252
= 1487 5552
spec 15 127 1389
spec 5553 51 5554
= 1 5475
= 5475 1
+ 127 0
s 5558
+ 252 0
s 5560
= 5561 193
add0 127
law 5563
refl 5559
law 5565
subst 5562 5558 127 5564 5566
addS 127 0
law 5568
subst 5557 5559 420 5567 5569
refl 5551
law 5571
subst 5556 5551 420 5570 5572
subst 5550 5551 5519 5555 5573
refl 4085
law 5575
subst 5549 420 5519 5574 5576
subst 5518 5520 5325 5547 5577
refl 4086
law 5579
subst 5517 4085 5325 5578 5580
subst 5458 5499 5459 5516 5581
subst 5458 5459 5326 5498 5582
refl 5455
law 5584
subst 5457 4086 5326 5583 5585
= 5175 4126
spec 4681 1 4682
refl 5171
law 5589
subst 5587 8 13 5588 5590
subst 5324 5455 5327 5586 5591
subst 5324 5327 5215 5454 5592
refl 5172
law 5594
subst 5323 5171 5215 5593 5595
subst 5210 5216 5208 5321 5596
subst 5209 5172 5208 5597 5595
+ 5205 5334
+ 5220 127
+ 5219 5600
+ 17 5601
+ 5602 5337
= 5603 1
+ 5201 5204
+ 5200 5605
+ 1 5606
+ 5 5607
+ 691 5601
+ 5218 5609
+ 5 5610
+ 17 5611
= 5612 1
+ 5 5606
+ 1 5614
+ 17 5610
+ 5 5616
= 5617 8
= 5616 1
+ 5 5605
+ 5200 5620
+ 17 5609
+ 5218 5622
= 5623 5238
+ 17 5245
+ 691 25
= 5625 5626
+ 5 113
= 5273 5628
all 5629
spec 34 5 1389
spec 5630 5201 5631
spec 5627 5204 5632
refl 5621
law 5634
subst 5624 5620 5206 5633 5635
+ 17 5238
+ 5218 25
= 5637 5638
spec 5630 5200 5631
spec 5639 5605 5640
subst 5619 5621 5207 5636 5641
refl 5615
law 5643
subst 5618 5614 5207 5642 5644
spec 5630 1 5631
spec 32 5606 5646
subst 5613 5615 5208 5645 5647
+ 5204 5334
+ 5 5649
+ 5601 5337
+ 17 5651
= 5652 25
= 5651 1
+ 5201 5203
+ 5200 5655
+ 1 5656
+ 5202 5657
+ 691 5600
+ 5218 5659
+ 5 5660
+ 5219 5661
= 5662 1
+ 5202 5656
+ 1 5664
+ 5219 5660
+ 5 5666
= 5667 8
= 5666 1
+ 5202 5655
+ 5200 5670
+ 5219 5659
+ 5218 5672
= 5673 5238
+ 5219 5245
+ 5219 1
+ 691 5676
= 5675 5677
+ 5258 1
+ 5 5679
= 5261 5680
all 5681
spec 34 5202 1389
spec 5682 5201 5683
spec 5678 5203 5684
refl 5671
law 5686
subst 5674 5670 5605 5685 5687
+ 5219 5238
+ 5218 5676
= 5689 5690
spec 5682 5200 5683
spec 5691 5655 5692
subst 5669 5671 5606 5688 5693
refl 5665
law 5695
subst 5668 5664 5606 5694 5696
+ 5219 8
+ 5 5676
= 5698 5699
spec 5682 1 5683
spec 5700 5656 5701
subst 5663 5665 5607 5697 5702
+ 5203 5334
+ 5202 5704
+ 5600 5337
+ 5219 5706
= 5707 5676
= 5706 1
+ 5201 112
+ 5200 5710
+ 1 5711
+ 253 5712
+ 691 127
+ 5218 5714
+ 5 5715
+ 5220 5716
= 5717 1
+ 253 5711
+ 1 5719
+ 5220 5715
+ 5 5721
= 5722 8
= 5721 1
+ 253 5710
+ 5200 5725
+ 5220 5714
+ 5218 5727
= 5728 5238
+ 5220 5245
+ 691 5254
= 5730 5731
+ 1835 8
+ 1835 1
+ 5 5734
= 5733 5735
all 5736
spec 34 253 1389
spec 5737 5201 5738
spec 5732 112 5739
refl 5726
law 5741
subst 5729 5725 5655 5740 5742
+ 5220 5238
+ 5218 5254
= 5744 5745
spec 5737 5200 5738
spec 5746 5710 5747
subst 5724 5726 5656 5743 5748
refl 5720
law 5750
subst 5723 5719 5656 5749 5751
+ 5220 8
+ 5 5254
= 5753 5754
spec 5737 1 5738
spec 5755 5711 5756
subst 5718 5720 5657 5752 5757
+ 112 5334
+ 253 5759
+ 127 5337
+ 5220 5761
= 5762 5254
= 5761 1
+ 112 5333
+ 1 5765
+ 127 5336
+ 5 5767
= 5768 8
= 5767 1
+ 112 5201
+ 5200 5771
+ 127 691
+ 5218 5773
= 5774 5238
= 128 5322
spec 15 112 1389
spec 5776 5201 5777
refl 5772
law 5779
subst 5775 5771 5710 5778 5780
+ 127 5238
+ 5218 128
= 5782 5783
+ 252 8
+ 5 1487
= 5785 5786
all 5787
spec 34 112 1389
spec 5788 5200 5789
spec 5784 5201 5790
subst 5770 5772 5711 5781 5791
refl 5766
law 5793
subst 5769 5765 5711 5792 5794
+ 127 8
+ 5 128
= 5796 5797
spec 5788 1 5789
spec 5798 5333 5799
subst 5764 5766 5712 5795 5800
refl 5760
law 5802
subst 5763 5759 5712 5801 5803
+ 5600 1
+ 5220 128
= 5805 5806
+ 1835 5
+ 5808 1
= 5809 5733
all 5810
spec 23 253 1389
spec 5811 112 5812
spec 5807 5334 5813
subst 5709 5760 5713 5804 5814
subst 5709 5713 5657 5758 5815
refl 5705
law 5817
subst 5708 5704 5657 5816 5818
+ 5601 1
+ 5219 5805
= 5820 5821
spec 5263 5203 5264
spec 5822 5334 5823
subst 5654 5705 5658 5819 5824
subst 5654 5658 5607 5703 5825
refl 5650
law 5827
subst 5653 5649 5607 5826 5828
+ 5602 1
+ 17 5820
= 5830 5831
spec 5275 5204 5276
spec 5832 5334 5833
subst 5604 5650 5608 5829 5834
subst 5604 5608 5208 5648 5835
+ 5205 4935
+ 5602 5189
= 5838 5830
= 5189 1
* 5326 1
* 5330 5
= 5842 1
* 5325 1
+ 55 5844
* 5329 5
+ 218 5846
= 5847 1
+ 1 5844
+ 5 5846
= 5850 8
= 5846 1
* 5199 1
+ 5853 5535
* 5217 5
* 395 5
+ 5855 5856
= 5857 1
+ 5200 5535
+ 5218 5856
= 5860 5238
* 395 1
= 5862 5548
spec 66 252 1389
spec 5863 1 5864
refl 5859
law 5866
subst 5861 5535 5201 5865 5867
+ 1 5856
= 5857 5869
= 5855 1
* 127 5201
* 252 691
= 5873 1
* 1 127
* 5875 252
* 253 1
* 5 5535
= 5877 5878
spec 86 1 1389
spec 85 127 5880
spec 5879 252 5881
* 127 1
* 5883 252
* 252 5
* 5885 395
= 5886 5548
= 5535 5201
spec 66 127 1389
spec 5888 1 5889
refl 5884
law 5891
subst 5887 5883 5875 5890 5892
= 1 5886
* 5885 1
* 252 59
= 5895 5896
* 5856 1
* 395 59
= 5898 5899
all 5900
spec 86 127 1389
spec 5901 1 5902
spec 5897 252 5903
subst 5894 5884 5872 5904 5892
subst 5874 5884 5876 5893 5905
subst 5874 5876 5200 5882 5906
* 127 5535
* 252 5856
= 5909 5535
refl 5908
law 5911
subst 5910 5535 5201 5865 5912
* 5217 1
* 252 5862
= 5914 5915
spec 5901 252 5902
spec 5916 1 5917
subst 5871 5908 5872 5913 5918
subst 5871 5872 5200 5907 5919
refl 5854
law 5921
subst 5870 5853 5200 5920 5922
subst 5858 5859 5333 5868 5923
* 5329 1
+ 5914 5862
= 5925 5926
* 5490 1
* 5257 1
+ 5929 59
= 5928 5930
all 5931
spec 80 5199 1389
spec 5932 252 5933
spec 5927 1 5934
subst 5852 5854 5333 5924 5935
refl 5849
law 5937
subst 5851 5844 5333 5936 5938
+ 1 5846
= 5847 5940
spec 56 1 1389
refl 5845
law 5943
subst 5941 55 1 5942 5944
subst 5848 5849 5334 5939 5945
* 5330 1
+ 55 5925
= 5947 5948
spec 5542 5325 5543
spec 5949 1 5950
subst 5843 5845 5334 5946 5951
= 5189 64
subst 5953 4086 5326 5583 5192
subst 5840 5841 5334 5952 5954
refl 5837
law 5956
subst 5839 4935 5334 5955 5957
+ 1 5189
= 5197 5959
= 5185 1
= 5185 5322
= 5184 1
= 5184 70
refl 5178
law 5965
subst 5964 4086 5326 5583 5966
subst 5963 5360 5212 5406 5967
refl 5179
law 5969
subst 5962 5178 5212 5968 5970
subst 5961 5241 5205 5279 5971
+ 5179 4935
refl 5973
law 5974
subst 5960 5179 5205 5972 5975
subst 5198 5837 5599 5958 5976
subst 5198 5599 5208 5836 5977
subst 5198 5208 5172 5598 5978
subst 5187 4935 17 5196 5979
subst 5177 5179 395 5183 5980
mp 5173 5174 5981
intro 5982
mp 5170 1389 5983
intro 5984
gen 5985
mp 5164 1389 5986
intro 5987
dne 5988
mp 5161 1389 5989
intro 5990
gen 5991
mp 667 5156 5992
intro 5993
dne 5994
mp 1041 5150 5995
intro 5996
intro 5997
intro 5998
gen 5999
gen 6000
gen 6001
gen 6002
gen 6003
mp 1051 5143 6004
intro 6005
* 127 112
+ 6007 17
* 422 6008
+ 112 6009
= 6010 1
* 1 355
* 17 112
* 1 6013
* 112 112
* 17 6015
* 1 6016
+ 17 6013
+ 5 6018
+ 6017 6019
+ 6014 6020
+ 6012 6021
+ 64 6022
* 5 6008
+ 6024 112
* 6025 420
+ 6026 17
= 1 6027
= 6027 1
+ 6017 6018
+ 6014 6030
+ 6012 6031
+ 64 6032
+ 6033 5
* 5 2308
* 112 127
* 5 6036
* 127 127
* 112 6038
* 5 6039
+ 112 6036
+ 6040 6041
+ 6037 6042
+ 6035 6043
+ 1367 6044
+ 6045 17
= 6046 1
+ 6032 5
+ 64 6048
+ 6044 17
+ 1367 6050
+ 1367 1
= 6051 6052
= 6050 1
+ 6031 5
+ 6012 6055
+ 6043 17
+ 6035 6057
+ 6035 1
= 6058 6059
= 6057 1
+ 6030 5
+ 6014 6062
+ 6042 17
+ 6037 6064
+ 6037 1
= 6065 6066
= 6064 1
+ 6018 5
+ 6017 6069
+ 6041 17
+ 6040 6071
+ 6040 1
= 6072 6073
= 6071 1
+ 5 6013
+ 17 6076
+ 112 25
+ 17 113
= 6078 6079
all 5798
spec 34 17 1389
spec 6081 5 6082
spec 6080 6013 6083
+ 6013 5
+ 17 6085
+ 6036 17
+ 112 6087
= 6088 113
+ 6036 1
+ 1 6036
= 6090 6091
spec 15 6013 1389
spec 6092 5 6093
refl 6086
law 6095
subst 6089 6085 6076 6094 6096
+ 6041 1
+ 112 6090
= 6098 6099
+ 3560 1
= 6101 5796
all 6102
spec 23 17 1389
spec 6103 6013 6104
spec 6100 5 6105
subst 6075 6086 6077 6097 6106
subst 6075 6077 6019 6084 6107
refl 6070
law 6109
subst 6074 6069 6019 6108 6110
+ 6042 1
+ 6040 6098
= 6112 6113
* 252 252
* 127 6115
* 17 6116
+ 6117 5
+ 6118 1
+ 6117 8
= 6119 6120
all 6121
spec 23 6017 1389
spec 6122 6018 6123
spec 6114 5 6124
subst 6068 6070 6020 6111 6125
refl 6063
law 6127
subst 6067 6062 6020 6126 6128
+ 6043 1
+ 6037 6112
= 6130 6131
* 17 5199
+ 6133 5
+ 6134 1
+ 6133 8
= 6135 6136
all 6137
spec 23 6014 1389
spec 6138 6030 6139
spec 6132 5 6140
subst 6061 6063 6021 6129 6141
refl 6056
law 6143
subst 6060 6055 6021 6142 6144
+ 6044 1
+ 6035 6130
= 6146 6147
* 17 1219
+ 6149 5
+ 6150 1
+ 6149 8
= 6151 6152
all 6153
spec 23 6012 1389
spec 6154 6031 6155
spec 6148 5 6156
subst 6054 6056 6022 6145 6157
refl 6049
law 6159
subst 6053 6048 6022 6158 6160
+ 6045 1
+ 1367 6146
= 6162 6163
+ 6085 1
+ 6013 8
= 6165 6166
all 6167
spec 23 64 1389
spec 6168 6032 6169
spec 6164 5 6170
subst 6047 6049 6023 6161 6171
= 6027 42
= 6026 1
+ 6014 17
+ 64 6175
+ 51 112
* 6176 6177
+ 6037 112
+ 1367 6179
* 6180 5519
= 6181 1
+ 64 6012
+ 6183 6031
+ 1367 6035
+ 6185 1
+ 1367 6059
= 6186 6187
spec 6168 6012 6169
spec 6188 6031 6189
* 64 6177
* 6175 6177
+ 6191 6192
* 1367 5519
* 6179 5519
+ 6194 6195
= 6196 1
+ 6183 6192
+ 6185 6195
= 6199 6186
= 6195 1
+ 6014 6017
+ 6202 6018
+ 6037 6040
+ 6204 1
+ 6037 6073
= 6205 6206
spec 6138 6017 6139
spec 6207 6018 6208
* 6014 6177
* 17 6177
+ 6210 6211
* 6037 5519
* 112 5519
+ 6213 6214
= 6215 1
+ 6202 6211
+ 6204 6214
= 6218 6205
= 6214 1
+ 5373 6013
* 112 51
+ 6222 6036
= 6223 6091
spec 53 17 1389
refl 6221
law 6226
subst 6224 5373 17 6225 6227
* 112 304
+ 6222 882
= 6229 6230
* 127 8
* 127 5
+ 6233 5883
= 6232 6234
all 6235
spec 74 17 1389
spec 6236 51 6237
spec 6231 112 6238
subst 6220 6221 6018 6228 6239
refl 6217
law 6241
subst 6219 6211 6018 6240 6242
+ 1 6214
= 6215 6244
= 6213 1
* 6014 51
* 6014 112
+ 6247 6248
* 6037 51
* 6037 127
+ 6250 6251
= 6252 1
+ 6014 6248
+ 6037 6251
= 6255 6066
= 6251 1
* 6013 112
* 1 6258
* 6036 127
* 5 6260
= 6261 59
* 6036 1
* 112 5883
= 6263 6264
* 6233 1
* 127 59
= 6266 6267
all 6268
spec 86 17 1389
spec 6269 112 6270
spec 6265 112 6271
refl 6259
law 6273
subst 6262 6258 6016 6272 6274
* 6037 1
* 5 6263
= 6276 6277
spec 85 6013 5880
spec 6278 112 6279
subst 6257 6259 6017 6275 6280
refl 6254
law 6282
subst 6256 6248 6017 6281 6283
+ 1 6251
= 6252 6285
spec 53 6014 1389
refl 6249
law 6288
subst 6286 6247 6014 6287 6289
subst 6253 6254 6202 6284 6290
* 6037 304
+ 6250 6276
= 6292 6293
* 6133 8
* 6133 5
* 6133 1
+ 6296 6297
= 6295 6298
all 6299
spec 74 6014 1389
spec 6300 51 6301
spec 6294 112 6302
subst 6246 6249 6202 6291 6303
refl 6212
law 6305
subst 6245 6210 6202 6304 6306
subst 6216 6217 6203 6243 6307
* 6179 1
+ 6276 882
= 6309 6310
* 6134 1
+ 6297 59
= 6312 6313
all 6314
spec 80 6014 1389
spec 6315 17 6316
spec 6311 6177 6317
subst 6201 6212 6203 6308 6318
subst 6201 6203 6031 6209 6319
refl 6198
law 6321
subst 6200 6192 6031 6320 6322
+ 1 6195
= 6196 6324
= 6194 1
* 64 51
* 64 112
+ 6327 6328
* 1367 51
* 1367 127
+ 6330 6331
= 6332 1
+ 64 6328
+ 1367 6331
= 6335 6052
* 1367 1
* 5 70
= 6337 6338
spec 85 5 5880
spec 6339 112 6340
refl 6334
law 6342
subst 6336 6328 6012 6341 6343
+ 1 6331
= 6332 6345
spec 53 64 1389
refl 6329
law 6348
subst 6346 6327 64 6347 6349
subst 6333 6334 6183 6344 6350
* 1367 304
+ 6330 6337
= 6352 6353
* 6013 8
* 6013 5
* 6013 1
+ 6356 6357
= 6355 6358
all 6359
spec 74 64 1389
spec 6360 51 6361
spec 6354 112 6362
subst 6326 6329 6183 6351 6363
refl 6193
law 6365
subst 6325 6191 6183 6364 6366
subst 6197 6198 6184 6323 6367
* 6180 1
+ 6337 6309
= 6369 6370
* 6085 1
+ 6357 59
= 6372 6373
all 6374
spec 80 64 1389
spec 6375 6175 6376
spec 6371 6177 6377
subst 6182 6193 6184 6368 6378
subst 6182 6184 6033 6190 6379
* 6176 329
* 6180 420
= 6382 6369
= 420 1
+ 112 51
spec 5776 51 5777
= 1 5551
= 5551 1
+ 112 0
s 6389
= 5559 193
add0 112
law 6392
refl 6390
law 6394
subst 6391 6389 112 6393 6395
addS 112 0
law 6397
subst 6388 6390 329 6396 6398
refl 6385
law 6400
subst 6387 6385 329 6399 6401
subst 6384 6385 6177 6386 6402
refl 6381
law 6404
subst 6383 329 6177 6403 6405
* 1 420
= 6026 6407
= 6025 1
+ 64 6014
+ 6410 17
+ 1367 6037
+ 6412 1
+ 1367 6066
= 6413 6414
spec 6168 6014 6169
spec 6415 17 6416
= 6025 3759
= 6024 1
* 1 6076
* 5 25
+ 1367 59
= 6421 6422
spec 73 5 5424
spec 6423 6013 6424
= 6024 59
= 6008 1
= 6008 42
= 5883 5875
spec 66 112 1389
spec 6429 17 6430
refl 1020
law 6432
subst 6428 934 6013 6431 6433
subst 6427 6085 6076 6094 6434
refl 1023
law 6436
subst 6426 1020 6076 6435 6437
subst 6419 6420 6410 6425 6438
refl 1024
law 6440
subst 6418 1023 6410 6439 6441
subst 6409 6411 6176 6417 6442
refl 1025
law 6444
subst 6408 1024 6176 6443 6445
subst 6174 6381 6178 6406 6446
subst 6174 6178 6033 6380 6447
refl 1026
law 6449
subst 6173 1025 6033 6448 6450
subst 6029 6034 6023 6172 6451
subst 6028 1026 6023 6452 6450
+ 6017 6076
+ 6014 6454
+ 6012 6455
+ 64 6456
+ 17 6457
+ 17 6036
+ 6040 6459
+ 6037 6460
+ 6035 6461
+ 1367 6462
+ 112 6463
= 6464 1
+ 17 6456
+ 64 6466
+ 112 6462
+ 1367 6468
= 6469 6052
= 6468 1
+ 17 6455
+ 6012 6472
+ 112 6461
+ 6035 6474
= 6475 6059
= 6474 1
+ 17 6454
+ 6014 6478
+ 112 6460
+ 6037 6480
= 6481 6066
= 6480 1
+ 6017 6077
+ 112 6459
+ 6040 6485
= 6486 6073
refl 6484
law 6488
subst 6487 6077 6019 6084 6489
+ 112 6073
+ 6040 113
= 6491 6492
spec 6081 6017 6082
spec 6493 6076 6494
subst 6483 6484 6020 6490 6495
refl 6479
law 6497
subst 6482 6478 6020 6496 6498
+ 112 6066
+ 6037 113
= 6500 6501
spec 6081 6014 6082
spec 6502 6454 6503
subst 6477 6479 6021 6499 6504
refl 6473
law 6506
subst 6476 6472 6021 6505 6507
+ 112 6059
+ 6035 113
= 6509 6510
spec 6081 6012 6082
spec 6511 6455 6512
subst 6471 6473 6022 6508 6513
refl 6467
law 6515
subst 6470 6466 6022 6514 6516
+ 112 6052
+ 1367 113
= 6518 6519
spec 6081 64 6082
spec 6520 6456 6521
subst 6465 6467 6023 6517 6522
= 6010 113
= 6009 1
+ 1 798
+ 51 6526
* 6527 6076
+ 5 452
+ 51 6529
* 6530 6459
= 6531 1
+ 6012 6202
+ 64 6533
+ 6076 6534
+ 6035 6204
+ 1367 6536
+ 6459 6537
= 6538 1
+ 6017 6013
+ 6014 6540
+ 6012 6541
+ 64 6542
+ 5 6543
+ 6040 6036
+ 6037 6545
+ 6035 6546
+ 1367 6547
+ 17 6548
= 6549 1
+ 5 6542
+ 64 6551
+ 17 6547
+ 1367 6553
= 6554 6052
= 6553 1
+ 5 6541
+ 6012 6557
+ 17 6546
+ 6035 6559
= 6560 6059
= 6559 1
+ 5 6540
+ 6014 6563
+ 17 6545
+ 6037 6565
= 6566 6066
+ 17 6073
+ 6040 25
= 6568 6569
spec 5630 6017 5631
spec 6570 6013 6571
refl 6564
law 6573
subst 6567 6563 6454 6572 6574
+ 17 6066
+ 6037 25
= 6576 6577
spec 5630 6014 5631
spec 6578 6540 6579
subst 6562 6564 6455 6575 6580
refl 6558
law 6582
subst 6561 6557 6455 6581 6583
+ 17 6059
+ 6035 25
= 6585 6586
spec 5630 6012 5631
spec 6587 6541 6588
subst 6556 6558 6456 6584 6589
refl 6552
law 6591
subst 6555 6551 6456 6590 6592
+ 17 6052
+ 1367 25
= 6594 6595
spec 5630 64 5631
spec 6596 6542 6597
subst 6550 6552 6457 6593 6598
+ 6013 6534
+ 5 6600
+ 6036 6537
+ 17 6602
= 6603 25
= 6602 1
+ 6013 6533
+ 64 6606
+ 6036 6536
+ 1367 6608
= 6609 6052
= 6608 1
+ 6013 6202
+ 6012 6612
+ 6036 6204
+ 6035 6614
= 6615 6059
= 6614 1
+ 6013 6017
+ 6014 6618
+ 6036 6040
+ 6037 6620
= 6621 6066
spec 6092 6017 6093
refl 6619
law 6624
subst 6622 6618 6540 6623 6625
+ 6036 6066
+ 6037 6090
= 6627 6628
+ 5199 8
+ 5199 1
+ 5 6631
= 6630 6632
all 6633
spec 34 6013 1389
spec 6634 6014 6635
spec 6629 6017 6636
subst 6617 6619 6541 6626 6637
refl 6613
law 6639
subst 6616 6612 6541 6638 6640
+ 6036 6059
+ 6035 6090
= 6642 6643
spec 6634 6012 6635
spec 6644 6202 6645
subst 6611 6613 6542 6641 6646
refl 6607
law 6648
subst 6610 6606 6542 6647 6649
+ 6036 6052
+ 1367 6090
= 6651 6652
spec 6634 64 6635
spec 6653 6533 6654
subst 6605 6607 6543 6650 6655
refl 6601
law 6657
subst 6604 6600 6543 6656 6658
+ 6459 1
+ 17 6090
= 6660 6661
spec 5275 6013 5276
spec 6662 6534 6663
subst 6539 6601 6544 6659 6664
subst 6539 6544 6457 6599 6665
* 51 6076
* 6526 6076
+ 6667 6668
* 51 6459
* 6529 6459
+ 6670 6671
= 6672 1
+ 6076 6668
+ 6459 6671
= 6675 6660
= 6671 1
+ 6012 6017
+ 6410 6678
+ 6035 6040
+ 6412 6680
= 6681 1
+ 6014 6678
+ 64 6683
+ 6037 6680
+ 1367 6685
= 6686 6052
+ 6037 6059
+ 6035 6066
= 6688 6689
+ 6133 1
+ 5 6691
= 6136 6692
all 6693
spec 34 6014 1389
spec 6694 6012 6695
spec 6690 6017 6696
refl 6684
law 6698
subst 6687 6683 6533 6697 6699
spec 6415 6678 6416
subst 6682 6684 6534 6700 6701
* 798 6076
+ 6420 6703
* 5 6459
* 452 6459
+ 6705 6706
= 6707 1
+ 6410 6703
+ 6412 6706
= 6710 6413
= 6706 1
* 798 5
* 798 6013
+ 6713 6714
* 452 17
* 452 6036
+ 6716 6717
= 6718 1
+ 6012 6714
+ 6035 6717
= 6721 6059
= 6717 1
* 112 6013
* 1 6724
* 127 6036
* 5 6726
= 6727 59
= 6726 1
* 934 112
* 6007 127
= 6731 5875
refl 6730
law 6733
subst 6732 934 6013 6431 6734
= 1 6731
* 6007 1
* 127 882
= 6737 6738
all 5897
spec 86 112 1389
spec 6740 17 6741
spec 6739 112 6742
subst 6736 6730 6724 6743 6734
subst 6729 6730 6258 6735 6744
subst 6729 6258 6016 6272 6745
refl 6725
law 6747
subst 6728 6724 6016 6746 6748
* 452 1
* 5 5883
= 6750 6751
spec 85 112 5880
spec 6752 6013 6753
subst 6723 6725 6017 6749 6754
refl 6720
law 6756
subst 6722 6714 6017 6755 6757
+ 1 6717
= 6718 6759
= 6716 1
* 1 148
* 5 146
= 6763 59
spec 6429 5 6430
refl 6762
law 6766
subst 6764 148 355 6765 6767
spec 6752 5 6753
subst 6761 6762 6012 6768 6769
refl 6715
law 6771
subst 6760 6713 6012 6770 6772
subst 6719 6720 6678 6758 6773
* 452 25
+ 6716 6750
= 6775 6776
* 1708 8
* 1708 5
* 1708 1
+ 6779 6780
= 6778 6781
all 6782
spec 74 798 1389
spec 6783 5 6784
spec 6777 6013 6785
subst 6712 6715 6678 6774 6786
refl 6709
law 6788
subst 6711 6703 6678 6787 6789
+ 1 6706
= 6707 6791
refl 6704
law 6793
subst 6792 6420 6410 6425 6794
subst 6708 6709 6679 6790 6795
* 6529 1
+ 59 6750
= 6797 6798
spec 79 798 5450
spec 6799 6076 6800
subst 6677 6704 6679 6796 6801
subst 6677 6679 6534 6702 6802
refl 6674
law 6804
subst 6676 6668 6534 6803 6805
+ 1 6671
= 6672 6807
= 6670 1
* 51 6013
+ 218 6810
* 51 6036
+ 2485 6812
= 6813 1
+ 5 6810
+ 17 6812
= 6816 25
spec 56 6013 1389
refl 6815
law 6819
subst 6817 6810 6013 6818 6820
+ 1 6812
= 6813 6822
spec 56 5 1389
refl 6811
law 6825
subst 6823 218 5 6824 6826
subst 6814 6815 6076 6821 6827
* 51 25
+ 2485 55
= 6829 6830
* 51 8
+ 218 55
= 6832 6833
all 6834
spec 74 51 1389
spec 6835 5 6836
spec 6831 6013 6837
subst 6809 6811 6076 6828 6838
refl 6669
law 6840
subst 6808 6667 6076 6839 6841
subst 6673 6674 6535 6806 6842
* 6530 1
+ 55 6797
= 6844 6845
spec 5542 6526 5543
spec 6846 6076 6847
subst 6532 6669 6535 6843 6848
subst 6532 6535 6457 6666 6849
* 6527 1020
* 6530 6008
= 6852 6844
refl 6851
law 6854
subst 6853 1020 6076 6435 6855
* 1 6008
= 6009 6857
= 422 1
+ 6526 51
+ 6529 51
= 6861 1
+ 51 798
+ 1 6863
+ 5 304
+ 51 8
= 6865 6866
spec 34 1 1389
spec 33 51 6868
spec 6867 798 6869
+ 798 51
+ 1 6871
+ 452 51
+ 5 6873
= 6874 8
+ 1 452
= 1703 6876
spec 15 798 1389
spec 6877 51 6878
refl 6872
law 6880
subst 6875 6871 6863 6879 6881
+ 6529 1
+ 5 1703
= 6883 6884
spec 22 798 5318
spec 6885 51 6886
subst 6862 6872 6864 6882 6887
subst 6862 6864 6527 6870 6888
s 6526
= 1 6861
+ 6526 0
s 6892
+ 6529 0
s 6894
= 6895 193
add0 6526
law 6897
refl 6893
law 6899
subst 6896 6892 6526 6898 6900
addS 6526 0
law 6902
subst 6862 6893 6890 6901 6903
refl 6860
law 6905
subst 6891 6860 6890 6904 6906
= 422 193
= 421 1
* 6177 1
* 5519 5
= 6911 1
+ 55 882
+ 218 6233
= 6914 1
+ 1 882
+ 5 6233
= 6917 8
spec 6429 1 6430
refl 6916
law 6920
subst 6918 882 798 6919 6921
+ 1 6233
= 6914 6923
refl 6913
law 6925
subst 6924 55 1 5942 6926
subst 6915 6916 6526 6922 6927
* 5519 1
+ 55 5883
= 6929 6930
spec 5542 112 5543
spec 6931 1 6932
subst 6912 6913 6526 6928 6933
= 421 64
refl 616
law 6936
subst 6935 329 6177 6403 6937
subst 6909 6910 6526 6934 6938
refl 1019
law 6940
subst 6908 616 6526 6939 6941
subst 6859 6890 6860 6907 6942
subst 6859 6860 6527 6889 6943
refl 1021
law 6945
subst 6858 1019 6527 6944 6946
subst 6525 6851 6528 6856 6947
subst 6525 6528 6457 6850 6948
refl 1022
law 6950
subst 6524 1021 6457 6949 6951
subst 6011 6458 6023 6523 6952
subst 6011 6023 1026 6453 6953
gen 6954
gen 6955
gen 6956
gen 6957
mp 1031 6006 6958
intro 6959
imp 1000 4712
all 6961
imp 6962 89
all 6963
imp 6964 89
imp 204 6965
all 6966
spec 6966 1 1389
spec 92 1 1389
mp 92 6968 6969
intro 6970
imp 628 4712
all 6972
imp 6973 89
all 6974
imp 6975 89
imp 292 6976
imp 6966 6977
all 6978
= 7 0
imp 6980 89
all 6981
imp 6982 89
imp 6983 1009
all 6984
imp 6985 89
all 6986
imp 6987 89
imp 97 6988
ind 6966
* 6 112
s 6991
* 6992 1
* 238 0
s 6994
= 6993 6995
imp 6996 89
all 6997
imp 6998 89
imp 6983 6999
all 7000
spec 6986 0 1389
spec 181 1 1389
imp 97 186
imp 236 7004
= 330 17
imp 7006 89
all 7007
imp 7008 89
imp 108 2575
imp 7009 7010
all 7011
spec 125 193 1389
spec 7012 0 7013
spec 7005 1 7014
mp 6983 7015 1389
spec 97 1 1389
mp 97 7016 7017
mp 180 7003 7018
intro 7019
dne 7020
intro 7021
gen 7022
mp 7001 7002 7023
intro 7024
intro 7025
mp 6989 6990 7026
spec 4644 5 4645
mp 102 7028 4647
mp 292 7029 1389
mp 204 1389 7030
= 7 420
imp 7032 89
all 7033
imp 7034 89
* 4121 17
s 7036
= 4722 7037
imp 7038 89
all 7039
imp 7040 89
imp 7035 7041
all 7042
imp 7043 89
all 7044
imp 7045 89
* 961 5
= 7047 4936
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
= 113 112
imp 7054 89
all 7055
imp 7056 89
* 1071 5
= 7058 4948
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 4703 7065
imp 4878 7066
imp 4119 7067
imp 4112 7068
imp 3643 4169
imp 308 7070
all 7071
* 1148 5
s 4974
= 7073 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 292 7081
imp 4250 7082
imp 7072 7083
imp 4165 7084
all 7085
= 304 309
imp 7087 89
all 7088
imp 7089 89
= 59 400
imp 7091 89
all 7092
imp 7093 89
imp 562 7094
imp 308 7095
all 7096
* 1180 5
* 3317 1
s 7099
= 7098 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 292 7107
imp 956 7108
imp 7097 7109
imp 7090 7110
all 7111
all 7112
spec 977 112 1389
spec 7113 17 7114
spec 7086 17 7115
spec 7069 5 7116
mp 945 7117 1389
mp 952 7118 1389
spec 92 17 1389
mp 7057 7119 7120
mp 1201 7121 1389
= 7 531
imp 7123 89
all 7124
imp 7125 89
* 5079 17
s 7127
= 5111 7128
imp 7129 89
all 7130
imp 7131 89
imp 7126 7132
all 7133
imp 7134 89
all 7135
imp 7136 89
= 7 748
imp 7138 89
all 7139
imp 7140 89
* 4393 1
* 4424 17
s 7143
= 7142 7144
imp 7145 89
all 7146
imp 7147 89
imp 7141 7148
all 7149
imp 7150 89
all 7151
imp 7152 89
* 127 7128
+ 7154 17
* 5079 7155
s 7156
= 5111 7157
imp 7158 89
all 7159
imp 7160 89
imp 7126 7161
all 7162
* 17 4936
+ 7164 1
spec 7151 7165 1389
* 1180 1
= 7167 5
imp 7168 89
all 7169
imp 7170 89
s 5189
* 4776 7172
* 112 7172
+ 7174 5
* 4121 7175
s 7176
= 1 7157
* 5079 1
s 7179
* 127 7180
+ 7181 1
* 5079 7182
s 7183
* 5081 7180
= 7184 7185
* 4424 1
s 7187
* 5 7188
+ 7189 1
* 4424 7190
s 7191
* 4424 5
s 7193
* 7194 7188
= 7192 7195
all 7196
spec 988 4121 1389
spec 7197 112 7198
spec 7186 5 7199
refl 7177
law 7201
subst 7178 7177 7173 7200 7202
= 1 127
imp 7204 89
* 5081 7128
= 5111 7206
imp 7207 89
all 7208
imp 7209 89
* 4424 252
s 7211
= 7167 7212
imp 7213 89
all 7214
imp 7215 89
* 7212 5
= 7167 7217
imp 7218 89
all 7219
imp 7220 89
imp 7216 7221
= 5031 17
imp 7223 89
all 7224
imp 7225 89
= 5031 69
imp 7227 89
all 7228
imp 7229 89
imp 7226 7230
all 7231
* 193 395
s 7233
spec 893 7234 1389
spec 7232 4776 7235
spec 7222 7172 7236
= 7 252
imp 7238 89
all 7239
imp 7240 89
= 7142 7212
imp 7242 89
all 7243
imp 7244 89
imp 5108 7245
spec 7246 1 1389
spec 210 1 1389
spec 209 127 7248
spec 896 1 1389
spec 895 127 7250
mp 7126 7251 1389
mp 3480 7249 7252
mp 7205 7253 1389
mp 7241 7247 7254
mp 5115 7237 7255
mp 7210 1389 7256
intro 7257
* 4424 112
s 7259
* 7212 7260
= 7142 7261
imp 7262 89
all 7263
imp 7264 89
= 1 5
refl 1
law 7267
subst 7266 1 127 1389 7268
* 748 400
s 7270
* 7271 1
= 7272 5
imp 7273 89
all 7274
imp 7275 89
* 7172 4776
= 1 7206
* 5081 1
* 1 5081
= 7279 7280
spec 66 4776 1389
spec 7281 7172 7282
refl 7173
law 7284
subst 7278 7173 7277 7283 7285
* 3287 1
= 7287 7128
imp 7288 89
all 7289
imp 7290 89
= 7272 7260
imp 7292 89
all 7293
imp 7294 89
* 7260 5
= 7272 7296
imp 7297 89
all 7298
imp 7299 89
imp 7295 7300
* 1595 511
s 7302
* 7303 1
= 7304 17
imp 7305 89
all 7306
imp 7307 89
= 7304 69
imp 7309 89
all 7310
imp 7311 89
imp 7308 7312
all 7313
spec 893 3258 1389
spec 7314 7172 7315
spec 7301 4776 7316
* 3258 17
= 7318 7172
spec 7289 17 1389
mp 7319 7320 1389
intro 7321
mp 7291 7317 7322
subst 7276 7277 7173 7286 7323
subst 7265 127 1 7269 7324
mp 7210 1389 7325
intro 7326
mp 7205 7258 7327
intro 7328
dne 7329
subst 7171 7173 7177 7203 7330
intro 7331
gen 7332
mp 7163 7166 7333
intro 7334
mp 7153 1389 7335
intro 7336
gen 7337
mp 7050 1389 7338
intro 7339
dne 7340
mp 7137 1389 7341
intro 7342
gen 7343
mp 7053 7122 7344
intro 7345
dne 7346
mp 7046 1389 7347
intro 7348
gen 7349
mp 6964 7031 7350
intro 7351
dne 7352
intro 7353
intro 7354
gen 7355
mp 6979 7027 7356
mp 6967 6971 7357
intro 7358
intro 7359
gen 7360
gen 7361
mp 1018 6960 7362
intro 7363
s 148
* 17 7365
+ 7366 5
* 112 7367
s 7368
= 7369 1
* 17 17
* 5 7371
* 1 7372
* 1 17
+ 7374 1367
+ 7373 7375
+ 51 7376
s 934
* 7378 7365
= 1 7379
= 7379 1
+ 51 1367
+ 51 7374
* 7382 7383
+ 51 6013
+ 51 355
* 7385 7386
= 7387 1
+ 7373 1367
+ 7383 7389
* 5 6016
+ 7391 6013
+ 7386 7392
= 7393 1
+ 7374 7389
+ 51 7395
+ 355 7392
+ 51 7397
= 7398 304
+ 7391 1
+ 355 7400
+ 355 1
+ 7391 7402
= 7401 7403
+ 2308 8
+ 2308 1
+ 5 7406
= 7405 7407
all 7408
spec 34 7374 1389
spec 7409 7373 7410
spec 7404 1367 7411
refl 7396
law 7413
subst 7399 7395 7376 7412 7414
+ 7386 1
+ 51 7402
= 7416 7417
+ 5538 1
= 7419 6866
all 7420
spec 23 51 1389
spec 7421 7374 7422
spec 7418 7389 7423
subst 7394 7396 7377 7415 7424
* 51 7383
* 1367 7383
+ 7426 7427
* 51 7386
* 6013 7386
+ 7429 7430
= 7431 1
+ 7383 7427
+ 7386 7430
= 7434 7416
= 7430 1
+ 1367 7373
+ 6013 1
+ 1 6013
= 7438 7439
spec 15 1367 1389
spec 7440 7373 7441
* 1367 7374
+ 6330 7443
* 6013 51
* 6013 355
+ 7445 7446
= 7447 1
+ 1367 7443
+ 6013 7446
= 7450 7438
= 7446 1
* 1 7371
* 5 7453
* 5 6015
* 17 7455
= 7456 1
* 64 7371
spec 6339 7371 6340
* 59 7371
* 69 6015
* 1 6015
= 7461 7462
= 70 7374
spec 66 5 1389
spec 7464 1 7465
refl 7460
law 7467
subst 7463 59 64 7466 7468
= 1 7461
* 148 1
* 112 59
= 7471 7472
all 7473
spec 86 5 1389
spec 7474 1 7475
spec 84 7371 7476
subst 7470 7460 7454 7477 7468
subst 7457 7460 7458 7469 7478
subst 7457 7458 7373 7459 7479
* 17 7374
* 5 7481
* 112 355
* 17 7483
= 7484 70
= 7483 1
* 7374 17
* 355 1
* 5 882
= 7488 7489
spec 85 17 5880
spec 7490 17 7491
* 70 17
* 148 112
= 7494 798
= 882 798
spec 66 17 1389
spec 7496 1 7497
refl 7493
law 7499
subst 7495 70 7374 7498 7500
= 1 7494
spec 6269 1 6270
spec 7473 17 7503
subst 7502 7493 7481 7504 7500
subst 7486 7493 7487 7501 7505
subst 7486 7487 7453 7492 7506
refl 7482
law 7508
subst 7485 7481 7453 7507 7509
* 17 882
= 6357 7511
spec 7474 17 7475
spec 7512 7374 7513
subst 7452 7482 7454 7510 7514
subst 7452 7454 7373 7480 7515
refl 7449
law 7517
subst 7451 7443 7373 7516 7518
+ 1 7446
= 7447 7520
spec 53 1367 1389
refl 7444
law 7523
subst 7521 6330 1367 7522 7524
subst 7448 7449 7437 7519 7525
* 6013 304
+ 7445 6357
= 7527 7528
* 6036 8
* 6036 5
+ 7531 6263
= 7530 7532
all 7533
spec 74 1367 1389
spec 7534 51 7535
spec 7529 7374 7536
subst 7436 7444 7437 7526 7537
subst 7436 7437 7389 7442 7538
refl 7433
law 7540
subst 7435 7427 7389 7539 7541
+ 1 7430
= 7431 7543
= 7429 1
* 51 51
* 51 7374
+ 7546 7547
* 51 355
+ 7546 7549
= 7550 1
+ 51 7547
+ 51 7549
= 7553 304
spec 56 7374 1389
refl 7552
law 7556
subst 7554 7547 7374 7555 7557
+ 1 7549
= 7550 7559
spec 56 51 1389
refl 7548
law 7562
subst 7560 7546 51 7561 7563
subst 7551 7552 7383 7558 7564
* 51 304
+ 7546 55
= 7566 7567
spec 6835 51 6836
spec 7568 7374 7569
subst 7545 7548 7383 7565 7570
refl 7428
law 7572
subst 7544 7426 7383 7571 7573
subst 7432 7433 7390 7542 7574
* 7385 1
+ 55 6357
= 7576 7577
spec 5542 1367 5543
spec 7578 7383 7579
subst 7388 7428 7390 7575 7580
subst 7388 7390 7377 7425 7581
* 7382 979
* 7385 7365
= 7584 7576
= 7365 1
+ 7374 51
+ 1 355
= 7402 7588
spec 15 7374 1389
spec 7589 51 7590
s 7374
+ 355 51
= 1 7593
= 7593 1
+ 7374 0
s 7596
+ 355 0
s 7598
= 7599 193
add0 7374
law 7601
refl 7597
law 7603
subst 7600 7596 7374 7602 7604
addS 7374 0
law 7606
subst 7595 7597 7592 7605 7607
refl 7587
law 7609
subst 7594 7587 7592 7608 7610
= 7365 193
refl 979
law 7613
subst 7612 70 7374 7498 7614
subst 7586 7592 7587 7611 7615
subst 7586 7587 7383 7591 7616
refl 7583
law 7618
subst 7585 979 7383 7617 7619
* 1 7365
= 7379 7621
= 7378 1
+ 1367 51
spec 7440 51 7441
s 1367
+ 6013 51
= 1 7627
= 7627 1
+ 1367 0
s 7630
+ 6013 0
s 7632
= 7633 193
add0 1367
law 7635
refl 7631
law 7637
subst 7634 7630 1367 7636 7638
addS 1367 0
law 7640
subst 7629 7631 7626 7639 7641
refl 7624
law 7643
subst 7628 7624 7626 7642 7644
= 7378 193
spec 7496 5 7497
refl 984
law 7648
subst 7646 69 1367 7647 7649
subst 7623 7626 7624 7645 7650
subst 7623 7624 7382 7625 7651
refl 985
law 7653
subst 7622 984 7382 7652 7654
subst 7381 7583 7384 7620 7655
subst 7381 7384 7377 7582 7656
subst 7380 985 7377 7657 7654
+ 7376 51
+ 355 6013
+ 7391 7660
+ 7661 51
= 7662 1
+ 51 7375
+ 7373 7664
+ 7391 304
+ 51 7400
= 7666 7667
* 17 6039
+ 7669 8
+ 7669 1
+ 5 7671
= 7670 7672
all 7673
spec 34 7373 1389
spec 7674 51 7675
spec 7668 7375 7676
+ 7375 51
+ 7373 7678
+ 7660 51
+ 7391 7680
= 7681 7400
= 7680 1
+ 7374 7382
+ 355 304
= 7685 7417
spec 7409 51 7410
spec 7686 1367 7687
+ 7374 7624
+ 355 7627
= 7690 7402
refl 7689
law 7692
subst 7691 7624 7382 7625 7693
+ 7660 1
+ 355 7438
= 7695 7696
+ 2308 5
+ 7698 1
= 7699 7405
all 7700
spec 23 7374 1389
spec 7701 1367 7702
spec 7697 51 7703
subst 7683 7689 7684 7694 7704
subst 7683 7684 7664 7688 7705
refl 7679
law 7707
subst 7682 7678 7664 7706 7708
+ 7661 1
+ 7391 7695
= 7710 7711
+ 7669 5
+ 7713 1
= 7714 7670
all 7715
spec 23 7373 1389
spec 7716 7375 7717
spec 7712 51 7718
subst 7663 7679 7665 7709 7719
subst 7663 7665 7377 7677 7720
s 7376
= 1 7662
+ 7376 0
s 7724
+ 7661 0
s 7726
= 7727 193
add0 7376
law 7729
refl 7725
law 7731
subst 7728 7724 7376 7730 7732
addS 7376 0
law 7734
subst 7663 7725 7722 7733 7735
refl 7659
law 7737
subst 7723 7659 7722 7736 7738
= 7369 193
= 7368 1
* 1 1367
+ 7742 5
+ 1 7743
* 17 7744
* 5 6013
+ 7746 17
+ 5 7747
* 112 7748
= 7749 1
* 17 7743
+ 70 7751
* 112 7747
+ 148 7753
= 7754 1
+ 7374 7751
+ 355 7753
= 7757 7402
= 7753 1
* 17 7742
+ 7760 69
* 112 7746
+ 7762 934
= 7763 1
+ 7373 69
+ 7391 934
= 7766 7400
refl 7765
law 7768
subst 7767 69 1367 7647 7769
+ 1 934
= 7763 7771
= 7762 1
* 17 1367
* 1 7774
* 5 6724
= 7776 59
= 6724 1
* 1367 17
spec 7512 17 7513
* 69 17
= 6730 798
refl 7781
law 7783
subst 7782 69 1367 7647 7784
= 1 6730
* 934 1
* 112 70
= 7787 7788
spec 6269 5 6270
spec 7789 17 7790
subst 7786 7781 7774 7791 7784
subst 7778 7781 7779 7785 7792
subst 7778 7779 7372 7780 7793
refl 7775
law 7795
subst 7777 7774 7372 7794 7796
* 7374 1367
spec 7490 1367 7491
* 70 1367
* 148 6013
= 7801 6014
refl 7800
law 7803
subst 7802 70 7374 7498 7804
= 1 7801
spec 7473 1367 7503
subst 7806 7800 7760 7807 7804
subst 7773 7800 7798 7805 7808
subst 7773 7798 7775 7799 7809
subst 7773 7775 7373 7797 7810
refl 7761
law 7812
subst 7772 7760 7373 7811 7813
subst 7764 7765 7389 7770 7814
+ 7746 1
* 112 7816
+ 7762 882
= 7817 7818
spec 6236 7742 6237
spec 7819 5 7820
subst 7759 7761 7389 7815 7821
refl 7756
law 7823
subst 7758 7751 7389 7822 7824
+ 1 7753
= 7754 7826
refl 7752
law 7828
subst 7827 70 7374 7498 7829
subst 7755 7756 7395 7825 7830
spec 6236 1 6237
spec 5386 7743 7832
subst 7750 7752 7395 7831 7833
subst 7750 7395 7376 7412 7834
= 7368 882
= 7367 1
+ 7743 1
+ 7747 5
= 7839 1
+ 7742 13
+ 7746 8
+ 5 7816
= 7842 7843
* 17 6036
+ 7845 8
+ 7845 1
+ 5 7847
= 7846 7848
all 7849
spec 34 7742 1389
spec 7850 1 7851
spec 7844 5 7852
+ 7742 8
+ 7746 18
= 7855 7816
refl 7854
law 7857
subst 7856 8 13 5588 7858
+ 7747 1
+ 7746 25
= 7860 7861
+ 7845 5
+ 7863 1
= 7864 7846
all 7865
spec 23 7742 1389
spec 7866 5 7867
spec 7862 1 7868
subst 7840 7854 7841 7859 7869
subst 7840 7841 7744 7853 7870
= 7367 13
= 7366 1
* 5 7383
* 17 7386
= 7875 1
+ 5 7742
spec 4681 7742 4682
* 5 7374
+ 5370 7879
* 17 355
+ 5373 7881
= 7882 1
+ 5 7879
+ 17 7881
= 7885 25
= 7881 1
* 64 17
spec 6339 17 6340
* 59 17
* 69 112
= 7891 798
refl 7890
law 7893
subst 7892 59 64 7466 7894
= 1 7891
spec 84 17 7476
subst 7896 7890 7879 7897 7894
subst 7887 7890 7888 7895 7898
subst 7887 7888 7742 7889 7899
refl 7884
law 7901
subst 7886 7879 7742 7900 7902
+ 1 7881
= 7882 7904
refl 7880
law 7906
subst 7905 5370 5 5396 7907
subst 7883 7884 7877 7903 7908
spec 5403 7374 5404
subst 7876 7880 7877 7909 7910
subst 7876 7877 7743 7878 7911
= 7366 70
refl 980
law 7914
subst 7913 979 7383 7617 7915
subst 7873 7874 7743 7912 7916
refl 981
law 7918
subst 7872 980 7743 7917 7919
subst 7837 7838 7744 7871 7920
refl 982
law 7922
subst 7836 981 7744 7921 7923
subst 7741 7745 7376 7835 7924
refl 983
law 7926
subst 7740 982 7376 7925 7927
subst 7370 7722 7659 7739 7928
subst 7370 7659 7377 7721 7929
subst 7370 7377 985 7658 7930
gen 7931
gen 7932
gen 7933
mp 989 7364 7934
intro 7935
* 2590 5
* 3258 1
s 7938
= 7937 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
= 58 252
imp 7947 89
all 7948
spec 4118 193 1389
spec 483 1 1389
mp 483 7950 7951
= 113 127
imp 7953 89
all 7954
imp 7955 89
imp 1117 186
imp 3957 7957
spec 7012 17 7013
spec 7958 112 7959
+ 193 5
= 7961 17
spec 998 5 1389
+ 6 17
= 7964 1
+ 51 13
+ 168 5
= 1 7967
= 7967 1
+ 51 17
+ 7970 5
= 7971 1
+ 51 18
= 7973 304
refl 6866
law 7975
subst 7974 8 13 5588 7976
+ 7970 1
+ 51 25
= 7978 7979
spec 7421 5 7422
spec 7980 1 7981
subst 7972 6866 7966 7977 7982
= 7967 13
= 168 1
+ 5 51
spec 4681 51 4682
+ 17 51
= 1 7988
= 7988 1
+ 5 0
s 7991
+ 17 0
s 7993
= 7994 193
add0 5
law 7996
refl 7992
law 7998
subst 7995 7991 5 7997 7999
addS 5 0
law 8001
subst 7990 7992 6 8000 8002
refl 7986
law 8004
subst 7989 7986 6 8003 8005
subst 7985 7986 5538 7987 8006
refl 7
law 8008
subst 7984 6 5538 8007 8009
subst 7969 7419 7966 7983 8010
subst 7968 7 7966 8011 8009
+ 304 5
spec 7421 1 7422
spec 7420 5 8014
= 7964 42
= 6 1
+ 1 51
spec 15 1 1389
spec 14 51 8019
= 1 7986
= 7986 1
+ 1 0
s 8023
= 7992 193
add0 1
law 8026
refl 8024
law 8028
subst 8025 8023 1 8027 8029
addS 1 0
law 8031
subst 8022 8024 193 8030 8032
refl 8018
law 8034
subst 8021 8018 193 8033 8035
subst 8017 8018 304 8020 8036
refl 7961
law 8038
subst 8016 193 304 8037 8039
subst 7965 8013 7966 8015 8040
subst 7965 7966 7 8012 8041
subst 7965 7 17 1389 8042
mp 7962 7963 8043
intro 8044
mp 1000 7960 8045
mp 7956 8046 1389
mp 4703 7952 8047
* 4271 5
s 7287
= 8049 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
* 2590 1
* 2589 2589
* 2589 8059
s 8060
= 8058 8061
imp 8062 89
all 8063
= 304 2589
imp 8065 89
all 8066
imp 8067 89
spec 932 957 1389
= 304 421
imp 8070 89
all 8071
imp 8072 89
imp 308 8073
imp 4882 8074
spec 816 168 1389
spec 8075 252 8076
mp 1451 8077 4913
mp 4165 8078 1389
mp 8068 8069 8079
* 531 400
s 8081
* 8082 5
s 7272
= 8083 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
* 420 17
* 420 4270
* 8092 8093
+ 8094 5
* 4271 8095
= 8096 8050
imp 8097 89
all 8098
imp 8099 89
* 329 5
* 329 2589
* 8101 8102
+ 8103 1
spec 8089 8104 1389
* 2590 8104
* 3258 8103
s 8107
= 8106 8108
spec 8098 8103 1389
= 8096 1
* 2590 8103
+ 8112 8058
* 4271 8094
+ 8114 8049
= 8115 1
+ 8112 8061
* 4270 4270
* 4270 8118
s 8119
+ 8114 8120
= 8121 1
* 1070 8103
s 8123
+ 8112 8124
* 3171 8094
s 8126
+ 8114 8127
= 8128 1
+ 2590 1070
* 8130 8103
s 8131
+ 4271 3171
* 8133 8094
s 8134
* 1 8094
s 8136
= 8135 8137
= 1 3287
= 3287 1
+ 329 168
* 8141 395
s 8142
+ 420 329
* 8144 309
s 8145
= 8146 1
+ 2589 1070
s 8148
= 1 8133
+ 4271 1
+ 4270 1
s 8152
= 8151 8153
spec 11 2589 1389
spec 8154 1070 8155
refl 8130
law 8157
subst 8150 8130 8149 8156 8158
= 8146 193
* 8144 1
+ 600 616
= 8161 8162
+ 531 5
* 8164 1
* 531 1
+ 8166 59
= 8165 8167
all 8168
spec 80 329 1389
spec 8169 168 8170
spec 8163 395 8171
refl 8143
law 8173
subst 8160 8142 8148 8172 8174
subst 8147 8149 8130 8159 8175
* 1 309
s 8177
= 3287 8178
+ 329 17
s 8180
= 1 8144
addS 329 17
law 8183
refl 8141
law 8185
subst 8182 8141 8181 8184 8186
= 531 193
+ 420 112
= 1 8189
refl 8180
law 8191
subst 8190 8180 127 1389 8192
refl 420
law 8194
subst 8188 127 8180 8193 8195
subst 5550 8181 8141 8187 8196
refl 3258
law 8198
subst 8179 420 8141 8197 8199
subst 8140 8143 8130 8176 8200
subst 8139 3258 8130 8201 8199
refl 8132
law 8203
subst 8138 8130 3258 8202 8204
+ 8112 8123
s 8206
+ 8114 8126
s 8208
= 8209 193
= 1 8134
* 8133 1
* 4271 1
* 3171 1
+ 8213 8214
= 8212 8215
+ 8082 5
* 8217 1
* 8082 1
+ 8219 59
= 8218 8220
all 8221
spec 80 2590 1389
spec 8222 1070 8223
spec 8216 8103 8224
refl 8131
law 8226
subst 8211 8131 8206 8225 8227
refl 8207
law 8229
subst 8210 8206 8131 8228 8230
addS 8112 8123
law 8232
subst 8129 8207 8132 8231 8233
subst 8129 8132 8108 8205 8234
+ 8114 193
= 8121 8236
= 1 8126
= 8126 1
* 168 8101
* 395 8102
* 8240 8241
* 309 8093
* 1 8243
= 8244 8119
* 329 8092
= 1 8246
= 8246 1
* 168 5
* 329 8249
* 329 17
* 420 8251
= 8252 600
refl 8250
law 8254
subst 8253 8249 395 1389 8255
+ 7746 355
+ 1367 8257
+ 5 8258
= 1 8252
= 8252 1
+ 5 1367
* 6177 8262
* 5519 6018
= 8264 1
+ 8262 8257
+ 6018 1
+ 17 7438
= 8267 8268
spec 5275 1367 5276
spec 8269 8257 8270
* 51 8262
* 112 8262
+ 8272 8273
* 51 6018
* 127 6018
+ 8275 8276
= 8277 1
+ 8262 8273
+ 6018 8276
= 8280 8267
= 8276 1
+ 355 7746
+ 1 2308
= 7406 8284
spec 15 355 1389
spec 8285 7746 8286
* 112 1367
+ 148 8288
* 127 6013
+ 146 8290
= 8291 1
+ 355 8288
+ 2308 8290
= 8294 7406
= 8290 1
* 5 934
* 17 6007
= 8298 70
refl 8297
law 8300
subst 8299 934 6013 6431 8301
* 355 17
* 2308 1
* 17 5883
= 8304 8305
spec 7474 112 7475
spec 8306 17 8307
* 148 17
* 146 112
= 8310 798
refl 8309
law 8312
subst 8311 148 355 6765 8313
= 1 8310
* 146 1
* 127 70
= 8316 8317
spec 6740 5 6741
spec 8318 17 8319
subst 8315 8309 8288 8320 8313
subst 8296 8309 8303 8314 8321
subst 8296 8303 8297 8308 8322
subst 8296 8297 7746 8302 8323
refl 8293
law 8325
subst 8295 8288 7746 8324 8326
+ 1 8290
= 8291 8328
refl 8289
law 8330
subst 8329 148 355 6765 8331
subst 8292 8293 8283 8327 8332
* 127 25
+ 146 5883
= 8334 8335
* 252 8
+ 5885 5535
= 8337 8338
all 8339
spec 74 112 1389
spec 8340 5 8341
spec 8336 1367 8342
subst 8282 8289 8283 8333 8343
subst 8282 8283 8257 8287 8344
refl 8279
law 8346
subst 8281 8273 8257 8345 8347
+ 1 8276
= 8277 8349
= 8275 1
* 51 1367
+ 218 8352
+ 2485 6810
= 8354 1
+ 5 8352
+ 17 6810
= 8357 25
spec 56 1367 1389
refl 8356
law 8360
subst 8358 8352 1367 8359 8361
+ 1 6810
= 8354 8363
refl 8353
law 8365
subst 8364 218 5 6824 8366
subst 8355 8356 8262 8362 8367
spec 6831 1367 6837
subst 8351 8353 8262 8368 8369
refl 8274
law 8371
subst 8350 8272 8262 8370 8372
subst 8278 8279 8266 8348 8373
spec 6931 8262 6932
subst 8265 8274 8266 8374 8375
subst 8265 8266 8259 8271 8376
* 6177 8249
* 5519 8251
= 8379 6929
= 8251 1
* 7970 5
* 6177 17
= 8383 1
+ 218 69
+ 2485 934
= 8386 1
+ 5 69
+ 17 934
= 8389 25
refl 8388
law 8391
subst 8390 69 1367 7647 8392
= 8386 7771
refl 8385
law 8395
subst 8394 218 5 6824 8396
subst 8387 8388 8262 8393 8397
= 6910 6913
spec 5542 17 5543
spec 8399 5 8400
subst 8384 8385 8262 8398 8401
= 8251 7374
= 329 1
spec 3760 51 3761
= 1 6385
= 6385 1
= 6390 193
add0 17
law 8409
refl 7994
law 8411
subst 8408 7993 17 8410 8412
addS 17 0
law 8414
subst 8407 7994 168 8413 8415
refl 7988
law 8417
subst 8406 7988 168 8416 8418
subst 8404 7988 7970 8405 8419
refl 8249
law 8421
subst 8403 168 7970 8420 8422
subst 8381 8382 8262 8402 8423
refl 8378
law 8425
subst 8380 8249 8262 8424 8426
* 1 8251
= 8252 8428
subst 8429 329 6177 6403 8255
subst 8261 8378 8263 8427 8430
subst 8261 8263 8259 8377 8431
subst 8260 8250 8259 8432 8255
+ 5 355
* 7970 8434
+ 17 2308
* 6177 8436
= 8437 1
+ 1367 7746
+ 8434 8439
+ 6013 7845
+ 8436 8441
= 8442 1
+ 355 8439
+ 5 8444
+ 2308 8441
+ 17 8446
= 8447 25
= 8446 1
+ 1367 8283
+ 2308 7845
+ 6013 8451
= 8452 7438
refl 8450
law 8454
subst 8453 8283 8257 8287 8455
+ 2308 7438
+ 6013 7406
= 8457 8458
+ 1219 8
+ 1219 1
+ 5 8461
= 8460 8462
all 8463
spec 34 355 1389
spec 8464 1367 8465
spec 8459 7746 8466
subst 8449 8450 8258 8456 8467
refl 8445
law 8469
subst 8448 8444 8258 8468 8470
+ 8436 1
+ 17 7406
= 8472 8473
spec 5275 355 5276
spec 8474 8439 8475
subst 8443 8445 8259 8471 8476
* 51 8434
* 17 8434
+ 8478 8479
* 51 8436
* 112 8436
+ 8481 8482
= 8483 1
+ 8434 8479
+ 8436 8482
= 8486 8472
= 8482 1
+ 69 7881
* 112 2308
+ 934 8490
= 8491 1
+ 1367 7881
+ 6013 8490
= 8494 7438
= 8490 1
* 1367 112
spec 7512 112 7513
* 934 127
= 8499 5875
refl 7891
law 8501
subst 8500 69 1367 7647 8502
= 1 8499
spec 7789 112 7790
subst 8504 7891 7881 8505 8502
subst 8496 7891 8497 8503 8506
subst 8496 8497 7746 8498 8507
refl 8493
law 8509
subst 8495 7881 7746 8508 8510
+ 1 8490
= 8491 8512
refl 8489
law 8514
subst 8513 69 1367 7647 8515
subst 8492 8493 8439 8511 8516
* 112 25
+ 934 882
= 8518 8519
spec 6236 5 6237
spec 8520 355 8521
subst 8488 8489 8439 8517 8522
refl 8485
law 8524
subst 8487 8479 8439 8523 8525
+ 1 8482
= 8483 8527
= 8481 1
+ 218 7549
* 51 2308
+ 2485 8531
= 8532 1
+ 5 7549
+ 17 8531
= 8535 25
spec 56 355 1389
refl 8534
law 8538
subst 8536 7549 355 8537 8539
+ 1 8531
= 8532 8541
refl 8530
law 8543
subst 8542 218 5 6824 8544
subst 8533 8534 8434 8540 8545
spec 6831 355 6837
subst 8529 8530 8434 8546 8547
refl 8480
law 8549
subst 8528 8478 8434 8548 8550
subst 8484 8485 8440 8526 8551
spec 8399 8434 8400
subst 8438 8480 8440 8552 8553
subst 8438 8440 8259 8477 8554
* 7970 8101
* 6177 8092
= 8557 6910
= 8092 1
* 6177 5
* 5519 17
= 8561 1
+ 218 148
+ 2485 146
= 8564 1
+ 5 148
+ 17 146
= 8567 25
refl 8566
law 8569
subst 8568 148 355 6765 8570
+ 1 146
= 8564 8572
refl 8563
law 8574
subst 8573 218 5 6824 8575
subst 8565 8566 8434 8571 8576
spec 6931 5 6932
subst 8562 8563 8434 8577 8578
= 8092 7374
refl 8101
law 8581
subst 8580 329 6177 6403 8582
subst 8559 8560 8434 8579 8583
refl 8556
law 8585
subst 8558 8101 8434 8584 8586
* 1 8092
= 8246 8588
refl 8240
law 8590
subst 8589 168 7970 8420 8591
subst 8248 8556 8435 8587 8592
subst 8248 8435 8259 8555 8593
subst 8248 8259 8250 8433 8594
subst 8248 8250 2589 8256 8595
subst 8247 8240 2589 8596 8591
* 4270 1
= 8598 8119
= 1 8243
= 8243 1
* 395 329
* 8602 2589
* 309 420
* 8604 4270
* 1 4270
= 8605 8606
* 309 1
= 8608 8177
spec 66 395 1389
spec 8609 329 8610
refl 8603
law 8612
subst 8607 8602 2589 8611 8613
= 1 8605
* 8604 1
* 309 600
= 8616 8617
* 400 5
* 8619 1
* 400 59
= 8620 8621
all 8622
spec 86 395 1389
spec 8623 329 8624
spec 8618 2589 8625
subst 8615 8603 8241 8626 8613
subst 8601 8603 8059 8614 8627
refl 8241
law 8629
subst 8600 8241 8059 8628 8630
refl 8060
law 8632
subst 8599 8059 8241 8631 8633
subst 8245 2589 8240 8597 8634
* 8092 1
* 3171 8636
* 8246 8608
= 8637 8638
* 3217 59
* 400 1
* 421 8641
= 8640 8642
all 8643
* 531 17
* 8645 59
* 532 70
= 8646 8647
all 8648
all 8649
spec 940 168 1389
spec 8650 395 8651
spec 8644 8101 8652
spec 8639 8102 8653
subst 8239 8242 8060 8635 8654
refl 8123
law 8656
subst 8238 8123 8060 8655 8657
refl 8117
law 8659
subst 8237 8060 8123 8658 8660
subst 8122 8125 8108 8235 8661
+ 8114 1
= 8115 8663
refl 8113
law 8665
subst 8664 8058 8061 1389 8666
subst 8116 8117 8108 8662 8667
+ 8094 1
* 4271 8669
+ 8114 8213
= 8670 8671
* 8082 8
+ 8083 8219
= 8673 8674
all 8675
spec 74 2590 1389
spec 8676 8103 8677
spec 8672 1 8678
subst 8111 8113 8108 8668 8679
mp 8109 8110 8680
intro 8681
mp 8100 8105 8682
intro 8683
mp 8091 1389 8684
intro 8685
gen 8686
mp 8064 8080 8687
intro 8688
dne 8689
mp 8057 1389 8690
intro 8691
gen 8692
mp 7949 8048 8693
intro 8694
dne 8695
mp 7946 1389 8696
intro 8697
gen 8698
mp 291 1389 8699
intro 8700
dne 8701
intro 8702
intro 8703
intro 8704
intro 8705
gen 8706
gen 8707
gen 8708
gen 8709
mp 978 7936 8710
intro 8711
* 6007 69
= 8713 1
* 112 83
* 112 69
* 127 8716
= 8717 1
* 112 6338
* 146 148
= 1 8720
spec 8318 70 8319
refl 936
law 8723
subst 8721 936 8719 8722 8724
= 8717 5883
= 8716 1
* 17 148
= 1 8728
= 8728 1
= 8728 70
refl 6338
law 8732
subst 8731 70 7374 7498 8733
subst 8730 7879 7742 7900 8734
subst 8729 6338 7742 8735 8733
* 17 64
= 8288 1
* 1 69
= 8297 59
refl 8739
law 8741
subst 8740 69 1367 7647 8742
* 7374 5
spec 7490 5 7491
* 70 5
= 8309 7374
refl 8746
law 8748
subst 8747 70 7374 7498 8749
= 1 8309
spec 7473 5 7503
subst 8751 8746 8737 8752 8749
subst 8738 8746 8744 8750 8753
subst 8738 8744 8739 8745 8754
subst 8738 8739 7742 8743 8755
= 8716 882
refl 83
law 8758
subst 8757 59 64 7466 8759
subst 8727 8737 7742 8756 8760
subst 8727 7742 6338 8736 8761
refl 8715
law 8763
subst 8726 83 6338 8762 8764
subst 8718 8719 936 8725 8765
spec 6739 59 6742
subst 8714 8715 936 8766 8767
gen 8768
gen 8769
gen 8770
gen 8771
mp 941 8712 8772
intro 8773
spec 923 1 1389
mp 308 8775 1389
* 168 1
* 17 7371
s 8778
= 8777 8779
imp 8780 89
all 8781
imp 8782 89
s 59
* 6 8784
= 8785 927
spec 8781 8784 1389
s 64
* 193 8788
* 1 1
* 1 8790
s 8791
= 8789 8792
subst 2858 5 193 1389 2860
* 6 5
s 8795
* 1286 8796
= 8797 1
+ 8790 8791
+ 8790 8799
+ 8790 8800
+ 1 8801
+ 1 8802
+ 1 8803
+ 51 8804
+ 51 8805
* 193 193
* 193 8807
s 8808
* 6 6
* 6 8810
s 8811
= 1 8812
= 8812 1
+ 8805 51
+ 925 926
+ 925 8816
+ 925 8817
+ 5 8818
+ 5 8819
+ 5 8820
+ 51 8821
+ 8822 51
= 8823 1
+ 8804 51
+ 51 8825
+ 8821 51
+ 51 8827
= 8828 304
= 8827 1
+ 51 8803
+ 1 8831
spec 6867 8803 6869
+ 8803 51
+ 1 8834
+ 8820 51
+ 5 8836
= 8837 8
= 8836 1
+ 51 8802
+ 1 8840
spec 6867 8802 6869
+ 8802 51
+ 1 8843
+ 8819 51
+ 5 8845
= 8846 8
= 8845 1
+ 51 8801
+ 1 8849
spec 6867 8801 6869
+ 8801 51
+ 1 8852
+ 8818 51
+ 5 8854
= 8855 8
= 8854 1
+ 51 8800
+ 8790 8858
+ 925 304
+ 925 1
+ 51 8861
= 8860 8862
+ 7371 8
+ 7371 1
+ 5 8865
= 8864 8866
all 8867
spec 34 8790 1389
spec 8868 51 8869
spec 8863 8800 8870
+ 8800 51
+ 8790 8872
+ 8817 51
+ 925 8874
= 8875 8861
= 8874 1
+ 51 8799
+ 8790 8878
spec 8863 8799 8870
+ 8799 51
+ 8790 8881
+ 8816 51
+ 925 8883
= 8884 8861
= 8883 1
+ 51 8791
+ 8790 8887
spec 8863 8791 8870
+ 8791 51
+ 8790 8890
+ 926 51
+ 925 8892
= 8893 8861
+ 926 1
+ 1 926
= 8895 8896
spec 15 8791 1389
spec 8897 51 8898
refl 8891
law 8900
subst 8894 8890 8887 8899 8901
+ 8816 1
+ 925 8895
= 8903 8904
+ 7371 5
+ 8906 1
= 8907 8864
all 8908
spec 23 8790 1389
spec 8909 8791 8910
spec 8905 51 8911
subst 8886 8891 8888 8902 8912
subst 8886 8888 8878 8889 8913
refl 8882
law 8915
subst 8885 8881 8878 8914 8916
+ 8817 1
+ 925 8903
= 8918 8919
spec 8909 8799 8910
spec 8920 51 8921
subst 8877 8882 8879 8917 8922
subst 8877 8879 8858 8880 8923
refl 8873
law 8925
subst 8876 8872 8858 8924 8926
+ 8818 1
+ 925 8918
= 8928 8929
spec 8909 8800 8910
spec 8930 51 8931
subst 8857 8873 8859 8927 8932
subst 8857 8859 8849 8871 8933
refl 8853
law 8935
subst 8856 8852 8849 8934 8936
+ 8819 1
+ 5 8928
= 8938 8939
spec 22 8801 5318
spec 8940 51 8941
subst 8848 8853 8850 8937 8942
subst 8848 8850 8840 8851 8943
refl 8844
law 8945
subst 8847 8843 8840 8944 8946
+ 8820 1
+ 5 8938
= 8948 8949
spec 22 8802 5318
spec 8950 51 8951
subst 8839 8844 8841 8947 8952
subst 8839 8841 8831 8842 8953
refl 8835
law 8955
subst 8838 8834 8831 8954 8956
+ 8821 1
+ 5 8948
= 8958 8959
spec 22 8803 5318
spec 8960 51 8961
subst 8830 8835 8832 8957 8962
subst 8830 8832 8805 8833 8963
refl 8826
law 8965
subst 8829 8825 8805 8964 8966
+ 8822 1
+ 51 8958
= 8968 8969
spec 7421 8804 7422
spec 8970 51 8971
subst 8824 8826 8806 8967 8972
s 8805
= 1 8823
+ 8805 0
s 8976
+ 8822 0
s 8978
= 8979 193
add0 8805
law 8981
refl 8977
law 8983
subst 8980 8976 8805 8982 8984
addS 8805 0
law 8986
subst 8824 8977 8974 8985 8987
refl 8815
law 8989
subst 8975 8815 8974 8988 8990
= 8812 193
= 8811 1
+ 1 8790
+ 1 8994
+ 51 8995
* 304 8996
+ 5 925
+ 5 8998
+ 51 8999
* 5538 9000
= 9001 1
+ 1 8800
+ 8996 9003
+ 5 8817
+ 9000 9005
= 9006 1
+ 8995 9003
+ 51 9008
+ 8999 9005
+ 51 9010
= 9011 304
= 9010 1
+ 8994 9003
+ 1 9014
+ 8998 9005
+ 5 9016
= 9017 8
= 9016 1
+ 8790 9003
+ 1 9020
+ 925 9005
+ 5 9022
= 9023 8
+ 925 8
+ 5 8861
= 9025 9026
spec 8868 1 8869
spec 9027 8800 9028
refl 9021
law 9030
subst 9024 9020 8802 9029 9031
+ 8998 1
= 9033 9026
spec 22 8790 5318
spec 9034 9003 9035
subst 9019 9021 8803 9032 9036
refl 9015
law 9038
subst 9018 9014 8803 9037 9039
+ 8999 1
+ 5 9033
= 9041 9042
spec 22 8994 5318
spec 9043 9003 9044
subst 9013 9015 8804 9040 9045
refl 9009
law 9047
subst 9012 9008 8804 9046 9048
+ 9000 1
+ 51 9041
= 9050 9051
spec 7421 8995 7422
spec 9052 9003 9053
subst 9007 9009 8805 9049 9054
* 51 8996
* 1 8996
+ 9056 9057
* 51 9000
* 5 9000
+ 9059 9060
= 9061 1
+ 8996 9057
+ 9000 9060
= 9064 9050
= 9060 1
* 1 8995
+ 52 9067
* 5 8999
+ 5370 9069
= 9070 1
+ 1 9067
+ 5 9069
= 9073 8
= 9069 1
* 1 8994
+ 8790 9076
* 5 8998
+ 925 9078
= 9079 8861
* 5 8
+ 925 59
= 9081 9082
spec 73 1 5424
spec 9083 8790 9084
refl 9077
law 9086
subst 9080 9076 8799 9085 9087
spec 9083 8994 9084
subst 9075 9077 8800 9088 9089
refl 9072
law 9091
subst 9074 9067 8800 9090 9092
+ 1 9069
= 9070 9094
refl 9068
law 9096
subst 9095 52 1 5432 9097
subst 9071 9072 9003 9093 9098
spec 5439 8995 5440
subst 9066 9068 9003 9099 9100
refl 9063
law 9102
subst 9065 9057 9003 9101 9103
+ 1 9060
= 9061 9105
= 9059 1
* 51 8995
+ 7546 9108
* 51 8999
+ 7546 9110
= 9111 1
+ 51 9108
+ 51 9110
= 9114 304
= 9110 1
* 51 8994
+ 55 9117
* 51 8998
+ 218 9119
= 9120 1
+ 1 9117
+ 5 9119
= 9123 8
= 9119 1
* 51 8790
+ 55 9126
* 51 925
+ 218 9128
= 9129 1
+ 1 9126
+ 5 9128
= 9132 8
spec 56 8790 1389
refl 9131
law 9135
subst 9133 9126 8790 9134 9136
+ 1 9128
= 9129 9138
refl 9127
law 9140
subst 9139 55 1 5942 9141
subst 9130 9131 8994 9137 9142
spec 6835 1 6836
spec 6834 8790 9144
subst 9125 9127 8994 9143 9145
refl 9122
law 9147
subst 9124 9117 8994 9146 9148
+ 1 9119
= 9120 9150
refl 9118
law 9152
subst 9151 55 1 5942 9153
subst 9121 9122 8995 9149 9154
spec 6834 8994 9144
subst 9116 9118 8995 9155 9156
refl 9113
law 9158
subst 9115 9108 8995 9157 9159
+ 1 9110
= 9111 9161
refl 9109
law 9163
subst 9162 7546 51 7561 9164
subst 9112 9113 8996 9160 9165
spec 7568 8995 7569
subst 9107 9109 8996 9166 9167
refl 9058
law 9169
subst 9106 9056 8996 9168 9170
subst 9062 9063 9004 9104 9171
spec 5542 1 5543
spec 5541 8996 9173
subst 9002 9058 9004 9172 9174
subst 9002 9004 8805 9055 9175
* 304 8807
* 5538 8810
= 9178 5539
= 8810 1
* 304 304
* 5538 5538
= 9182 1
+ 304 8994
spec 7420 8994 8014
* 1 304
+ 7566 9186
* 51 5538
* 5 5538
+ 9188 9189
= 9190 1
+ 304 9186
+ 5538 9189
= 9193 7419
= 9189 1
+ 52 8790
+ 5370 925
+ 1 925
= 9197 9198
refl 9196
law 9200
subst 9199 52 1 5432 9201
spec 5439 1 5440
subst 9195 9196 8994 9202 9203
refl 9192
law 9205
subst 9194 9186 8994 9204 9206
+ 1 9189
= 9190 9208
= 9188 1
+ 7546 218
= 9211 1
+ 51 55
+ 51 218
= 9214 304
refl 9213
law 9216
subst 9215 55 1 5942 9217
+ 1 218
= 9211 9219
refl 7567
law 9221
subst 9220 7546 51 7561 9222
subst 9212 9213 304 9218 9223
spec 7568 1 7569
subst 9210 7567 304 9224 9225
refl 9187
law 9227
subst 9209 7566 304 9226 9228
subst 9191 9192 9184 9207 9229
spec 5541 304 9173
subst 9183 9187 9184 9230 9231
subst 9183 9184 8996 9185 9232
* 304 193
* 5538 6
= 9235 5539
refl 9234
law 9237
subst 9236 193 304 8037 9238
* 1 6
= 8810 9240
refl 8807
law 9242
subst 9241 193 304 8037 9243
subst 9180 9234 9181 9239 9244
subst 9180 9181 8996 9233 9245
refl 9177
law 9247
subst 9179 8807 8996 9246 9248
* 1 8810
= 8811 9250
refl 8808
law 9252
subst 9251 193 304 8037 9253
subst 8993 9177 8997 9249 9254
subst 8993 8997 8805 9176 9255
refl 8809
law 9257
subst 8992 8808 8805 9256 9258
subst 8814 8974 8815 8991 9259
subst 8814 8815 8806 8973 9260
subst 8813 8809 8806 9261 9258
+ 51 304
+ 51 8994
* 9263 9264
+ 51 5538
+ 51 8998
* 9266 9267
= 9268 1
+ 1 9003
+ 51 9270
+ 9264 9271
+ 5 9005
+ 51 9273
+ 9267 9274
= 9275 1
+ 8994 9271
+ 51 9277
+ 8998 9274
+ 51 9279
= 9280 304
= 9279 1
+ 8790 9271
+ 1 9283
+ 925 9274
+ 5 9285
= 9286 8
= 9285 1
+ 8790 9270
+ 51 9289
+ 925 9273
+ 51 9291
= 9292 304
= 9291 1
spec 9027 9003 9028
subst 9294 9021 8803 9032 9295
refl 9290
law 9297
subst 9293 9289 8803 9296 9298
spec 8863 9270 8870
subst 9288 9290 8831 9299 9300
refl 9284
law 9302
subst 9287 9283 8831 9301 9303
spec 9034 9271 9035
subst 9282 9284 8832 9304 9305
subst 9282 8832 8805 8833 9306
refl 9278
law 9308
subst 9281 9277 8805 9307 9309
+ 9267 1
+ 51 9033
= 9311 9312
spec 7421 8994 7422
spec 9313 9271 9314
subst 9276 9278 8806 9310 9315
* 51 9264
* 304 9264
+ 9317 9318
* 51 9267
* 5538 9267
+ 9320 9321
= 9322 1
+ 9264 9318
+ 9267 9321
= 9325 9311
= 9321 1
+ 1 8799
+ 9264 9328
+ 5 8816
+ 9267 9330
= 9331 1
+ 8994 9328
+ 51 9333
+ 8998 9330
+ 51 9335
= 9336 304
= 9335 1
+ 8790 9328
+ 1 9339
+ 925 9330
+ 5 9341
= 9342 8
spec 9027 8799 9028
refl 9340
law 9345
subst 9343 9339 9003 9344 9346
spec 9034 9328 9035
subst 9338 9340 9270 9347 9348
refl 9334
law 9350
subst 9337 9333 9270 9349 9351
spec 9313 9328 9314
subst 9332 9334 9271 9352 9353
* 1 9264
+ 9317 9355
* 5 9267
+ 9320 9357
= 9358 1
+ 9264 9355
+ 9267 9357
= 9361 9311
= 9357 1
+ 52 9076
+ 5370 9078
= 9365 1
+ 1 9076
+ 5 9078
= 9368 8
refl 9367
law 9370
subst 9369 9076 8799 9085 9371
+ 1 9078
= 9365 9373
refl 9364
law 9375
subst 9374 52 1 5432 9376
subst 9366 9367 9328 9372 9377
spec 5439 8994 5440
subst 9363 9364 9328 9378 9379
refl 9360
law 9381
subst 9362 9355 9328 9380 9382
+ 1 9357
= 9358 9384
= 9320 1
+ 7546 9117
+ 7546 9119
= 9388 1
+ 51 9117
+ 51 9119
= 9391 304
refl 9390
law 9393
subst 9392 9117 8994 9146 9394
= 9388 9150
refl 9387
law 9397
subst 9396 7546 51 7561 9398
subst 9389 9390 9264 9395 9399
spec 7568 8994 7569
subst 9386 9387 9264 9400 9401
refl 9356
law 9403
subst 9385 9317 9264 9402 9404
subst 9359 9360 9329 9383 9405
spec 5541 9264 9173
subst 9327 9356 9329 9406 9407
subst 9327 9329 9271 9354 9408
refl 9324
law 9410
subst 9326 9318 9271 9409 9411
+ 1 9321
= 9322 9413
refl 9319
law 9415
subst 9414 9317 9264 9402 9416
subst 9323 9324 9272 9412 9417
* 9266 1
+ 55 5539
= 9419 9420
spec 5542 304 5543
spec 9421 9264 9422
subst 9269 9319 9272 9418 9423
subst 9269 9272 8806 9316 9424
* 193 1
s 9426
* 9263 9427
* 9266 8796
= 9429 9419
= 8796 1
+ 8994 51
+ 8998 51
= 9433 1
+ 51 8790
+ 1 9435
spec 6867 8790 6869
+ 8790 51
+ 1 9438
+ 925 51
+ 5 9440
= 9441 8
= 8861 9198
spec 15 8790 1389
spec 9443 51 9444
refl 9439
law 9446
subst 9442 9438 9435 9445 9447
spec 9034 51 9035
subst 9434 9439 9436 9448 9449
subst 9434 9436 9264 9437 9450
s 8994
= 1 9433
+ 8994 0
s 9454
+ 8998 0
s 9456
= 9457 193
add0 8994
law 9459
refl 9455
law 9461
subst 9458 9454 8994 9460 9462
addS 8994 0
law 9464
subst 9434 9455 9452 9463 9465
refl 9432
law 9467
subst 9453 9432 9452 9466 9468
= 8796 193
= 8795 1
* 304 1
* 5538 5
= 9473 1
+ 55 8790
+ 218 925
= 9476 9198
refl 9475
law 9478
subst 9477 55 1 5942 9479
spec 5541 1 9173
subst 9474 9475 8994 9480 9481
= 8795 64
refl 9426
law 9484
subst 9483 193 304 8037 9485
subst 9471 9472 8994 9482 9486
refl 9427
law 9488
subst 9470 9426 8994 9487 9489
subst 9431 9452 9432 9469 9490
subst 9431 9432 9264 9451 9491
refl 9428
law 9493
subst 9430 9427 9264 9492 9494
* 1 8796
= 8797 9496
s 193
= 1286 1
+ 304 51
+ 5538 51
= 9501 1
+ 51 8018
+ 51 7986
= 9504 304
refl 9503
law 9506
subst 9505 8018 304 8020 9507
spec 7420 51 8014
subst 9502 9503 9263 9508 9509
s 304
= 1 9501
+ 304 0
s 9513
+ 5538 0
s 9515
= 9516 193
add0 304
law 9518
refl 9514
law 9520
subst 9517 9513 304 9519 9521
addS 304 0
law 9523
subst 9502 9514 9511 9522 9524
refl 9500
law 9526
subst 9512 9500 9511 9525 9527
= 1286 193
refl 9498
law 9530
subst 9529 193 304 8037 9531
subst 9499 9511 9500 9528 9532
subst 9499 9500 9263 9510 9533
* 9498 9427
refl 9535
law 9536
subst 9497 9498 9263 9534 9537
subst 8798 9428 9265 9495 9538
subst 8798 9265 8806 9425 9539
subst 8798 8806 8809 9262 9540
subst 8793 193 5 8794 9541
mp 8786 8787 9542
intro 9543
mp 8783 1389 9544
intro 9545
gen 9546
mp 196 8776 9547
intro 9548
dne 9549
intro 9550
gen 9551
mp 933 8774 9552
intro 9553
spec 198 1 1389
= 0 1
imp 9556 89
imp 308 9557
spec 189 0 1389
spec 9558 1 9559
mp 308 9560 1389
subst 7266 1 0 1389 7268
mp 9556 9561 9562
intro 9563
mp 192 9555 9564
intro 9565
gen 9566
mp 924 9554 9567
intro 9568
imp 1259 908
imp 308 9570
all 9571
imp 9572 912
imp 9573 89
imp 9574 89
imp 308 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 920 9580
all 9581
= 8 0
imp 9583 89
all 9584
imp 9585 89
imp 9586 908
imp 308 9587
all 9588
imp 9589 200
imp 9590 89
imp 9591 89
imp 308 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
ind 920
= 59 168
imp 9599 89
all 9600
imp 9601 89
imp 9586 9602
imp 308 9603
all 9604
imp 102 89
imp 9605 9606
imp 9607 89
imp 9608 89
imp 483 9609
imp 9610 89
spec 9595 193 1389
mp 483 1389 7951
= 304 0
imp 9614 89
all 9615
imp 9616 89
spec 181 0 1389
imp 108 308
imp 387 9619
all 9620
spec 125 51 1389
spec 9621 1 9622
spec 9620 0 9623
mp 308 9624 1389
mp 9586 9625 1389
mp 9617 9618 9626
intro 9627
dne 9628
intro 9629
intro 9630
gen 9631
mp 9605 1389 9632
mp 102 9633 4647
intro 9634
mp 9608 9613 9635
intro 9636
mp 9611 9612 9637
intro 9638
mp 9597 9598 9639
imp 1457 908
imp 308 9641
all 9642
imp 1117 89
imp 9643 9644
imp 9645 89
imp 9646 89
imp 308 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
* 5 168
= 304 9653
imp 9654 89
all 9655
imp 9656 89
* 17 329
= 59 9658
imp 9659 89
all 9660
imp 9661 89
imp 1259 9662
imp 308 9663
all 9664
= 113 9653
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9665 9670
imp 9671 89
imp 9672 89
imp 9657 9673
imp 9674 89
spec 9650 9240 1389
spec 816 1 1389
spec 815 6 9677
mp 308 9678 1389
mp 1255 9679 1553
mp 9657 1389 9680
= 1 168
imp 9682 89
= 70 112
imp 9684 89
all 9685
imp 9686 89
= 70 148
imp 9688 89
all 9689
imp 9690 89
imp 9687 9691
spec 893 1 1389
spec 892 5 9693
spec 9692 168 9694
imp 562 993
imp 308 9696
spec 9697 1 1389
mp 308 9698 1389
spec 895 17 7250
spec 209 168 7248
mp 1259 9701 1389
mp 9683 9702 1389
mp 628 9700 9703
mp 451 9699 9704
mp 908 9695 9705
mp 9662 1389 9706
intro 9707
= 64 9653
spec 9660 5 1389
= 7374 9658
subst 7266 1 168 1389 7268
* 1 329
= 616 9713
spec 66 168 1389
spec 9714 5 9715
subst 9711 168 1 9712 9716
mp 9709 9710 9717
intro 9718
mp 9662 1389 9719
intro 9720
mp 9683 9708 9721
intro 9722
dne 9723
intro 9724
intro 9725
gen 9726
mp 9665 1389 9727
= 8 9653
imp 9729 89
all 9730
imp 9731 89
spec 3752 1 3753
spec 4827 9240 9733
mp 121 9734 1389
spec 903 1 1389
spec 902 6 9736
mp 1255 9737 1553
mp 9732 9735 9738
mp 9669 9728 9739
intro 9740
mp 9672 9681 9741
intro 9742
mp 9675 9676 9743
intro 9744
intro 9745
mp 121 1389 1389
intro 9747
intro 9748
mp 913 1389 9749
intro 9750
dne 9751
mp 121 9746 9752
intro 9753
mp 911 1389 1389
intro 9755
intro 9756
mp 913 1389 9757
intro 9758
dne 9759
mp 911 9754 9760
intro 9761
mp 914 1389 1389
intro 9763
intro 9764
mp 916 1389 9765
intro 9766
dne 9767
mp 914 9762 9768
intro 9769
mp 916 1389 3935
intro 9771
dne 9772
mp 308 9770 9773
intro 9774
mp 917 9775 1389
mp 9652 1389 9776
intro 9777
gen 9778
mp 919 1389 9779
intro 9780
dne 9781
intro 9782
gen 9783
mp 9582 9640 9784
gen 9785
mp 922 9569 9786
intro 9787
+ 5373 1
= 9789 69
imp 9790 89
all 9791
imp 9792 89
= 25 5373
imp 9794 89
all 9795
imp 9796 89
= 113 6222
imp 9798 89
all 9799
imp 9800 89
+ 6222 1
= 9802 5
imp 9803 89
all 9804
imp 9805 89
imp 9806 121
imp 9801 9807
spec 4828 5370 4829
spec 9808 59 9809
= 5 5370
imp 2821 121
spec 110 5 1389
spec 9812 5370 9813
= 1 5373
refl 5370
law 9816
subst 9815 5370 5 5396 9817
mp 9811 9814 9818
mp 9797 9810 9819
= 9802 148
imp 9821 89
all 9822
imp 9823 89
imp 308 9824
imp 7057 9825
= 147 6233
imp 9827 89
all 9828
imp 9829 89
imp 108 9830
imp 4878 9831
all 9832
= 1487 112
imp 9834 89
all 9835
imp 9836 89
* 252 17
+ 9838 1
= 9839 148
imp 9840 89
all 9841
imp 9842 89
imp 108 9843
imp 9837 9844
all 9845
all 9846
spec 157 5 1389
spec 9847 5 9848
spec 9833 51 9849
spec 9826 1 9850
mp 3970 9851 3972
mp 308 9852 1389
mp 9793 9820 9853
intro 9854
gen 9855
gen 9856
mp 904 9788 9857
intro 9858
+ 7988 1
= 9860 7986
imp 9861 89
all 9862
imp 9863 89
= 6101 18
imp 9865 89
all 9866
imp 9867 89
imp 9868 4825
all 9869
spec 166 5 1389
spec 9870 1 9871
spec 164 51 9872
= 169 7986
imp 9874 89
all 9875
imp 9876 89
= 9860 168
imp 9878 89
all 9879
imp 9880 89
+ 6385 1
= 9882 329
imp 9883 89
all 9884
imp 9885 89
= 9882 5
imp 9887 89
all 9888
imp 9889 89
imp 2575 9890
imp 9886 9891
+ 5551 1
= 9893 17
imp 9894 89
all 9895
imp 9896 89
= 9893 5
imp 9898 89
all 9899
imp 9900 89
imp 108 9901
imp 9897 9902
all 9903
spec 125 7986 1389
spec 9904 6 9905
spec 9892 8018 9906
= 7986 6
imp 7990 9890
spec 110 7986 1389
spec 9909 6 9910
refl 6
law 9912
subst 9682 6 5538 8007 9913
subst 7990 5538 6 9914 7987
mp 9908 9911 9915
mp 9881 9907 9916
= 7 7986
imp 9918 89
all 9919
imp 9920 89
= 330 168
imp 9922 89
all 9923
imp 9924 89
imp 186 2575
imp 9925 9926
spec 4029 193 4030
spec 9927 8018 9928
mp 173 9929 1389
= 193 8018
imp 8017 186
spec 110 193 1389
spec 9932 8018 9933
subst 8021 8018 304 8020 8035
subst 8017 304 8018 9935 8037
mp 9931 9934 9936
mp 9921 9930 9937
mp 9877 9917 9938
mp 9864 9873 9939
intro 9940
gen 9941
gen 9942
mp 897 9859 9943
intro 9944
= 5883 934
imp 9946 89
all 9947
imp 9948 89
* 112 64
= 9950 69
spec 9947 64 1389
* 127 1367
= 9953 1
* 882 5
* 6233 17
= 9956 7374
refl 9955
law 9958
subst 9957 882 17 1389 9959
= 1 9956
spec 6740 1 6741
spec 6268 5 9962
subst 9961 9955 9950 9963 9959
subst 9954 9955 69 9960 9964
mp 9951 9952 9965
intro 9966
mp 9949 1389 9967
intro 9968
gen 9969
mp 885 1389 9970
intro 9971
dne 9972
intro 9973
gen 9974
gen 9975
gen 9976
mp 894 9945 9977
intro 9978
= 7 355
imp 9980 89
all 9981
imp 9982 89
imp 503 505
imp 393 505
imp 1925 527
all 9986
all 9987
imp 9988 1944
imp 9989 89
imp 9990 89
imp 232 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
= 330 253
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 451 10004
imp 10005 89
imp 10006 89
imp 9999 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 387 10012
imp 495 10013
imp 10014 89
imp 9985 10015
imp 10016 89
imp 10017 89
imp 9984 10018
imp 10019 89
imp 859 10020
imp 204 10021
imp 797 10022
imp 387 10023
imp 495 10024
imp 1491 393
imp 510 1509
all 10027
all 10028
imp 10029 547
imp 10030 89
imp 10031 89
imp 232 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
= 563 691
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 562 10045
imp 10046 89
imp 10047 89
imp 10040 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 499 10053
imp 1486 10054
imp 10055 89
imp 506 10056
imp 10057 89
imp 10058 89
imp 10026 10059
imp 10060 89
imp 10003 10061
imp 451 10062
imp 1417 10063
imp 499 10064
imp 1486 10065
all 10066
= 563 310
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 562 10072
imp 10073 89
imp 10074 89
imp 1806 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 499 10080
imp 1769 10081
imp 10082 89
imp 506 10083
imp 10084 89
imp 10085 89
imp 1775 10086
imp 10087 89
imp 1527 10088
imp 451 10089
imp 1523 10090
imp 499 10091
imp 1769 10092
all 10093
all 10094
spec 592 17 1389
spec 10095 1 10096
spec 10067 5 10097
spec 10025 1 10098
mp 383 10099 1389
imp 797 308
imp 1417 308
all 10102
spec 835 17 1389
= 304 216
imp 10105 89
all 10106
imp 10107 89
imp 1366 308
imp 10108 10109
spec 9621 216 9622
spec 10110 17 10111
spec 102 51 1389
mp 10108 10112 10113
mp 383 10114 1389
mp 499 10104 10115
spec 10103 5 10116
spec 10101 1 10117
mp 831 10118 1389
mp 308 10100 10119
mp 831 10120 1389
mp 92 10121 6969
+ 219 1
= 10123 355
imp 10124 89
all 10125
imp 10126 89
= 7 219
imp 10128 89
all 10129
imp 10130 89
= 169 2486
imp 10132 89
all 10133
imp 10134 89
+ 2486 1
= 10136 5
imp 10137 89
all 10138
imp 10139 89
imp 10140 186
imp 10135 10141
s 55
spec 7012 10143 7013
spec 10142 7374 10144
= 193 10143
spec 9932 10143 9933
= 1 219
= 219 1
= 219 193
refl 10143
law 10151
subst 10150 55 1 5942 10152
subst 10149 193 8018 8036 10153
subst 10149 8018 304 8020 10154
subst 10148 10143 304 10155 10152
subst 8017 304 10143 10156 8037
mp 10146 10147 10157
mp 10131 10145 10158
+ 148 1
= 10160 355
imp 10161 89
all 10162
imp 10163 89
= 10123 148
imp 10165 89
all 10166
imp 10167 89
= 10136 146
imp 10169 89
all 10170
imp 10171 89
= 147 5
imp 10173 89
all 10174
imp 10175 89
imp 10176 10140
imp 10172 10177
+ 2448 1
= 10179 17
imp 10180 89
all 10181
imp 10182 89
= 10179 5
imp 10184 89
all 10185
imp 10186 89
imp 108 10187
imp 10183 10188
all 10189
spec 125 10143 1389
spec 10190 70 10191
spec 10178 7374 10192
= 10136 6233
imp 10194 89
all 10195
imp 10196 89
imp 108 10197
imp 387 10198
imp 495 10199
= 10136 5885
imp 10201 89
all 10202
imp 10203 89
imp 108 10204
imp 387 10205
imp 1486 10206
all 10207
= 10136 148
imp 10209 89
all 10210
imp 10211 89
imp 108 10212
imp 387 10213
imp 383 10214
all 10215
all 10216
spec 852 51 1389
spec 10217 17 10218
spec 10208 1 10219
spec 10200 1 10220
mp 383 10221 1389
mp 308 10222 10119
mp 92 10223 6969
mp 10168 10193 10224
= 148 1
imp 10226 10176
spec 110 70 1389
spec 10227 7374 10228
mp 7464 10229 7498
mp 10164 10225 10230
mp 10127 10159 10231
mp 9983 10122 10232
intro 10233
intro 10234
gen 10235
gen 10236
gen 10237
mp 881 9979 10238
intro 10239
+ 8092 1
= 10241 148
imp 10242 89
all 10243
imp 10244 89
= 842 8092
imp 10246 89
all 10247
imp 10248 89
* 252 112
s 10250
+ 10251 1
= 10252 3599
imp 10253 89
all 10254
imp 10255 89
+ 3599 1
= 10257 5
imp 10258 89
all 10259
imp 10260 89
= 10252 5
imp 10262 89
all 10263
imp 10264 89
imp 10261 10265
imp 10256 10266
* 395 127
s 10268
+ 10269 1
= 10270 17
imp 10271 89
all 10272
imp 10273 89
= 10270 5
imp 10275 89
all 10276
imp 10277 89
imp 108 10278
imp 10274 10279
all 10280
spec 125 7365 1389
spec 10281 8101 10282
spec 10267 70 10283
+ 146 51
+ 10285 1
= 10286 8092
imp 10287 89
all 10288
imp 10289 89
= 842 10285
imp 10291 89
all 10292
imp 10293 89
+ 10250 51
= 10252 10295
imp 10296 89
all 10297
imp 10298 89
+ 10295 1
= 10300 5
imp 10301 89
all 10302
imp 10303 89
imp 10304 10265
imp 10299 10305
+ 148 51
spec 10281 10307 10282
spec 10306 8101 10308
= 7365 10307
= 841 1
imp 10311 10265
spec 110 7365 1389
spec 10312 10307 10313
= 1 10285
= 10285 1
spec 8285 51 8286
= 10285 8018
refl 10307
law 10319
subst 10318 148 355 6765 10320
subst 10316 7593 7386 10317 10321
subst 10315 10307 7386 10322 10320
s 355
+ 2308 51
= 1 10325
= 10325 1
+ 2308 0
s 10328
= 10329 193
add0 355
law 10331
refl 7599
law 10333
subst 10330 7598 355 10332 10334
addS 355 0
law 10336
subst 10327 7599 10324 10335 10337
refl 7593
law 10339
subst 10326 7593 10324 10338 10340
= 841 193
refl 7365
law 10343
subst 10342 148 355 6765 10344
subst 10311 10324 7593 10341 10345
subst 10311 7593 7386 10317 10346
subst 10311 7386 10307 10323 10347
mp 10310 10314 10348
mp 10294 10309 10349
+ 146 17
+ 10351 1
= 10352 8092
imp 10353 89
all 10354
imp 10355 89
= 10286 10351
imp 10357 89
all 10358
imp 10359 89
+ 10250 112
= 10300 10361
imp 10362 89
all 10363
imp 10364 89
+ 10361 1
= 10366 5
imp 10367 89
all 10368
imp 10369 89
imp 10370 10304
imp 10365 10371
+ 10268 51
+ 10373 1
= 10374 17
imp 10375 89
all 10376
imp 10377 89
= 10374 5
imp 10379 89
all 10380
imp 10381 89
imp 108 10382
imp 10378 10383
all 10384
+ 148 5
spec 125 10307 1389
spec 10385 10386 10387
spec 10372 8101 10388
= 147 146
imp 10390 89
all 10391
imp 10392 89
+ 10250 1
= 10394 10250
imp 10395 89
all 10396
imp 10397 89
+ 10250 5
= 10300 10399
imp 10400 89
all 10401
imp 10402 89
imp 308 10403
imp 10398 10404
+ 10268 1
= 10406 10268
imp 10407 89
all 10408
imp 10409 89
+ 10268 17
+ 10411 1
+ 10268 5
= 10412 10413
imp 10414 89
all 10415
imp 10416 89
imp 108 10417
imp 10410 10418
all 10419
* 309 252
+ 10421 1
= 10422 112
imp 10423 89
all 10424
imp 10425 89
+ 10421 17
+ 10427 1
= 10428 135
imp 10429 89
all 10430
imp 10431 89
imp 108 10432
imp 10426 10433
all 10434
all 10435
spec 144 148 1389
spec 10436 148 10437
spec 10420 51 10438
spec 10405 5 10439
spec 92 148 1389
mp 10393 10440 10441
mp 387 10442 1389
mp 10360 10389 10443
= 10386 8101
= 10351 1
imp 10446 10370
spec 110 10386 1389
spec 10447 8101 10448
= 1 8092
subst 10450 8101 8434 8584 8582
+ 355 5
spec 8285 5 8286
= 10351 42
refl 10386
law 10455
subst 10454 148 355 6765 10456
subst 10446 10452 8434 10453 10457
subst 10446 8434 8101 10451 10458
mp 10445 10449 10459
mp 10356 10444 10460
mp 10290 10350 10461
mp 10249 10284 10462
= 3573 127
imp 10464 89
all 10465
imp 10466 89
= 10257 6233
imp 10468 89
all 10469
imp 10470 89
imp 121 10471
imp 10467 10472
= 3768 252
imp 10474 89
all 10475
imp 10476 89
* 748 17
+ 10478 1
= 10479 5885
imp 10480 89
all 10481
imp 10482 89
imp 108 10483
imp 10477 10484
all 10485
= 2893 112
imp 10487 89
all 10488
imp 10489 89
* 1595 17
+ 10491 1
= 10492 148
imp 10493 89
all 10494
imp 10495 89
imp 108 10496
imp 10490 10497
all 10498
all 10499
spec 157 329 1389
spec 10500 17 10501
spec 10486 5 10502
spec 10473 1 10503
mp 840 10504 1389
mp 108 10505 1389
mp 10245 10463 10506
intro 10507
intro 10508
intro 10509
gen 10510
gen 10511
gen 10512
gen 10513
mp 853 10240 10514
intro 10515
imp 783 308
all 10517
imp 833 10518
all 10519
imp 720 308
all 10521
ind 833
imp 354 721
spec 723 5 1389
spec 10524 1 10525
mp 720 10526 1389
subst 7266 1 51 10527 7268
spec 92 51 1389
subst 308 51 1 10528 10529
intro 10530
gen 10531
mp 10522 10523 10532
imp 2191 1618
imp 10534 89
imp 10535 89
imp 232 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
= 5 5875
imp 10545 89
imp 9999 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10544 10551
imp 752 527
all 10553
all 10554
imp 10555 772
imp 10556 89
imp 10557 89
imp 232 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
= 5 5201
imp 10567 89
imp 10040 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10566 10573
all 10574
spec 808 17 1389
spec 10575 5 10576
spec 10552 1 10577
mp 783 10578 1389
mp 799 1389 1389
intro 10580
intro 10581
mp 801 1389 10582
intro 10583
dne 10584
subst 2858 5 798 10585 2860
spec 815 112 9677
imp 9999 308
spec 10588 1 1389
mp 797 1389 1389
intro 10590
intro 10591
mp 801 1389 10592
intro 10593
dne 10594
mp 797 10589 10595
mp 308 10587 10596
mp 945 10597 1389
subst 308 798 5 10586 10598
mp 387 1389 10599
intro 10600
gen 10601
mp 804 10579 10602
intro 10603
dne 10604
intro 10605
gen 10606
intro 10607
gen 10608
mp 10520 10533 10609
intro 10610
gen 10611
mp 836 10516 10612
intro 10613
+ 7546 1
= 10615 69
imp 10616 89
all 10617
imp 10618 89
= 304 7546
imp 10620 89
all 10621
imp 10622 89
= 10615 5
imp 10624 89
all 10625
imp 10626 89
imp 10627 308
imp 10623 10628
spec 9621 7546 9622
spec 10629 59 10630
= 51 7546
= 51 1
imp 10633 308
spec 110 51 1389
spec 10634 7546 10635
= 1 7546
refl 7546
law 10638
subst 10637 7546 51 7561 10639
mp 10632 10636 10640
mp 10623 10631 10641
= 10615 148
imp 10643 89
all 10644
imp 10645 89
imp 308 10646
imp 499 10647
= 4893 6233
imp 10649 89
all 10650
imp 10651 89
imp 108 10652
imp 945 10653
all 10654
spec 4908 5 4909
spec 10655 51 10656
spec 10648 1 10657
mp 387 10658 1389
mp 308 10659 1389
mp 10619 10642 10660
intro 10661
intro 10662
gen 10663
gen 10664
mp 817 10614 10665
intro 10666
= 17 5875
imp 10668 89
imp 9999 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 3787 1509
all 10675
all 10676
= 330 3770
imp 10678 89
all 10679
imp 10680 89
+ 3775 112
= 17 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
imp 10689 89
imp 10677 10690
imp 10691 89
imp 10692 89
imp 232 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
= 112 5201
imp 10702 89
imp 10701 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
s 8645
= 7 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 5
= 112 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
imp 10722 89
all 10723
imp 2417 89
all 10725
imp 10726 89
all 10727
spec 746 5 1389
spec 10728 1 10729
spec 744 112 10730
imp 2621 1792
all 10732
all 10733
* 1646 5
s 10735
= 330 10736
imp 10737 89
all 10738
imp 10739 89
* 1 10736
+ 10741 112
= 17 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10740 10747
imp 10748 89
imp 10749 89
imp 10734 10750
imp 10751 89
imp 10752 89
imp 232 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
= 127 5548
imp 10762 89
imp 10761 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
spec 10766 1 1389
= 127 225
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 223 10774
imp 10775 89
= 395 244
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 242 10781
imp 10782 89
= 395 519
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 518 10788
imp 10789 89
imp 10783 10790
imp 1925 10791
all 10792
all 10793
= 169 1930
imp 10795 89
all 10796
imp 10797 89
+ 1935 17
= 127 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
imp 10806 89
imp 10794 10807
imp 10808 89
imp 10809 89
imp 10776 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
spec 10699 17 1389
= 217 2486
imp 10817 89
all 10818
imp 10819 89
+ 2491 51
= 112 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10820 10826
imp 10827 89
* 256 127
s 10829
= 403 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 401
= 252 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
imp 1208 10843
imp 510 10844
all 10845
all 10846
imp 10847 10723
imp 10848 89
imp 10849 89
imp 10828 10850
imp 10851 89
spec 10813 5 1389
mp 10828 1389 1389
= 330 1646
imp 10855 89
all 10856
imp 10857 89
* 1260 252
s 10859
= 514 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 512
= 395 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
imp 3256 10873
imp 10858 10874
* 256 395
s 10876
= 1496 10877
imp 10878 89
all 10879
imp 10880 89
* 1 10877
+ 10882 1494
= 309 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10881 10888
imp 10889 89
imp 1084 10890
imp 2294 10891
all 10892
spec 10893 5 1389
spec 10875 1 10894
= 2035 1595
imp 10896 89
all 10897
imp 10898 89
imp 3517 2575
imp 3814 10900
spec 4029 395 4030
spec 10901 748 10902
mp 510 10903 1389
spec 102 395 1389
mp 10899 10904 10905
mp 1599 10895 10906
mp 1208 10907 1389
intro 10908
intro 10909
gen 10910
gen 10911
mp 10847 1389 10912
mp 10722 10913 1389
intro 10914
mp 10849 10854 10915
intro 10916
mp 10852 10853 10917
intro 10918
mp 10815 10816 10919
intro 10920
mp 10701 1389 10921
* 1562 17
s 10923
= 693 10924
imp 10925 89
all 10926
imp 10927 89
* 1 10924
+ 10929 691
= 112 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10928 10935
imp 10936 89
= 563 10924
imp 10938 89
all 10939
imp 10940 89
+ 10929 127
= 112 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
* 1654 112
s 10950
= 3573 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 252
= 127 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
= 7 10951
imp 10965 89
all 10966
imp 10967 89
+ 10956 5
= 127 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 4477
imp 10964 10977
* 2274 127
s 10979
= 169 10980
imp 10981 89
all 10982
imp 10983 89
* 1 10980
+ 10985 17
= 252 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
= 7 10980
imp 10994 89
all 10995
imp 10996 89
+ 10985 5
= 252 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10997 11003
imp 11004 89
imp 11005 104
imp 10993 11006
all 11007
imp 3256 104
imp 3244 11009
all 11010
all 11011
= 309 664
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 662 11017
imp 11018 89
= 309 676
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 675 11024
imp 11025 89
imp 11026 104
imp 11019 11027
all 11028
all 11029
all 11030
spec 689 17 1389
spec 11031 5 11032
spec 11012 420 11033
spec 11008 112 11034
spec 10978 5201 11035
mp 10949 11036 1389
= 3573 531
imp 11038 89
all 11039
imp 11040 89
= 3768 748
imp 11042 89
all 11043
imp 11044 89
* 748 112
s 11046
= 7 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 5
= 127 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
= 312 10951
imp 11061 89
all 11062
imp 11063 89
+ 10956 310
= 127 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11064 11070
imp 11071 89
imp 11060 11072
imp 11045 11073
imp 1599 10844
all 11075
spec 11076 127 1389
spec 11074 1 11077
spec 92 420 1389
mp 11041 11078 11079
mp 10722 11080 1389
mp 10937 11037 11081
mp 10702 10922 11082
intro 11083
mp 10705 10769 11084
intro 11085
mp 10768 1389 11086
intro 11087
gen 11088
mp 10724 10731 11089
intro 11090
dne 11091
intro 11092
mp 771 1389 1389
intro 11094
intro 11095
mp 773 1389 11096
intro 11097
dne 11098
mp 771 11093 11099
intro 11100
mp 755 1389 1389
intro 11102
intro 11103
mp 773 1389 11104
intro 11105
dne 11106
mp 755 11101 11107
intro 11108
mp 774 1389 1389
intro 11110
intro 11111
mp 776 1389 11112
intro 11113
dne 11114
mp 774 11109 11115
intro 11116
mp 776 1389 3146
intro 11118
dne 11119
mp 232 11117 11120
intro 11121
mp 777 11122 1389
mp 10708 1389 11123
intro 11124
gen 11125
mp 779 1389 11126
intro 11127
dne 11128
mp 10674 1389 11129
intro 11130
gen 11131
mp 782 1389 11132
intro 11133
dne 11134
intro 11135
gen 11136
gen 11137
gen 11138
mp 809 10667 11139
intro 11140
imp 651 89
all 11142
+ 1032 5
= 11144 17
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 675 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
* 193 5
spec 735 11155 1389
spec 11154 17 11156
imp 683 89
all 11158
imp 11159 89
spec 11158 1 1389
= 11144 252
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 675 11166
imp 11167 89
imp 11168 683
* 958 1
+ 11170 5
= 11171 395
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 2252 11176
imp 11177 89
imp 11178 2261
all 11179
= 644 309
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 242 11185
imp 11186 89
= 309 244
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 242 11192
imp 11193 89
imp 11187 11194
all 11195
all 11196
spec 740 112 1389
spec 11197 17 11198
spec 11180 5 11199
spec 11169 1 11200
mp 651 11201 1389
mp 251 11161 11202
intro 11203
mp 11160 1389 11204
intro 11205
gen 11206
mp 11143 11157 11207
intro 11208
dne 11209
gen 11210
gen 11211
gen 11212
mp 747 11141 11213
intro 11214
mp 242 1389 1389
intro 11216
intro 11217
mp 650 1389 11218
intro 11219
dne 11220
mp 242 1389 11221
mp 648 1389 1389
intro 11223
intro 11224
mp 650 1389 11225
intro 11226
dne 11227
spec 666 1 1389
= 252 1
+ 4762 17
= 11231 42
= 1032 663
spec 66 238 1389
spec 11233 1 11234
refl 644
law 11236
subst 11232 643 243 11235 11237
= 1 11231
subst 11239 644 127 1389 11237
subst 11230 644 244 11238 11240
mp 245 11229 11241
intro 11242
mp 668 1389 11243
intro 11244
gen 11245
mp 647 11228 11246
intro 11247
dne 11248
mp 248 11222 11249
intro 11250
intro 11251
gen 11252
gen 11253
gen 11254
gen 11255
mp 741 11215 11256
intro 11257
= 629 168
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 628 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 734 11268
all 11269
= 7 168
imp 11271 89
all 11272
imp 11273 89
+ 8777 5
= 11275 0
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
ind 734
+ 58 0
= 11287 0
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 483 11292
imp 11293 89
spec 11283 0 1389
* 193 0
+ 11296 0
= 11297 0
spec 11289 0 1389
* 6 0
+ 11300 0
= 11301 1
mul0 193
law 11303
add0 11296
law 11305
subst 11302 11296 0 11304 11306
mp 11298 11299 11307
intro 11308
mp 11291 9613 11309
intro 11310
mp 11294 11295 11311
intro 11312
mp 11285 11286 11313
+ 600 5
= 11315 329
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 7035 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
mp 728 1389 1389
intro 11326
intro 11327
mp 730 1389 11328
intro 11329
dne 11330
+ 8166 5
= 11332 420
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 7126 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
= 6 329
imp 11343 89
= 2525 420
imp 11345 89
all 11346
imp 11347 89
+ 600 168
= 11349 329
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
spec 11340 6 1389
imp 7985 89
= 1261 5
imp 11359 89
all 11360
imp 11361 89
imp 11358 11362
imp 2575 11363
spec 210 6 1389
spec 11364 329 11365
mp 3978 11366 1389
mp 11344 11367 1389
mp 11348 1389 11368
+ 616 6
= 11370 168
spec 11351 1 1389
+ 421 168
= 11373 1
s 629
+ 421 17
s 11376
= 11377 193
refl 11375
law 11379
subst 11378 629 17 1389 11380
addS 616 5
law 11382
subst 11374 11375 168 11381 11383
mp 11371 11372 11384
intro 11385
mp 11353 11369 11386
intro 11387
mp 11356 11357 11388
intro 11389
mp 11342 1389 11390
intro 11391
+ 600 0
= 11393 329
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 4882 11398
imp 11399 89
spec 11340 0 1389
spec 483 112 1389
mp 4882 1389 11402
* 329 193
+ 11404 0
= 11405 168
spec 11395 193 1389
* 420 6
+ 11408 0
= 11409 1
+ 616 329
+ 421 420
= 11412 1
+ 64 1
+ 64 168
= 11414 11415
= 1 420
subst 9682 6 329 1389 9913
refl 329
law 11419
subst 11417 329 6 11418 11420
+ 58 6
refl 11422
law 11423
subst 11416 6 329 11421 11424
subst 11413 11370 168 11384 11425
mulS 329 1
law 11427
add0 11404
law 11429
subst 11410 11404 11411 11428 11430
subst 11410 11411 168 11426 11431
mp 11406 11407 11432
intro 11433
mp 11397 11403 11434
intro 11435
mp 11400 11401 11436
intro 11437
mp 11342 1389 11438
intro 11439
mp 11344 11392 11440
intro 11441
dne 11442
mp 11342 1389 11443
intro 11444
gen 11445
mp 727 11331 11446
intro 11447
dne 11448
intro 11449
mp 628 1389 1389
intro 11451
intro 11452
mp 730 1389 11453
intro 11454
dne 11455
mp 628 11450 11456
mp 11325 1389 11457
intro 11458
gen 11459
mp 733 1389 11460
intro 11461
dne 11462
intro 11463
gen 11464
mp 11270 11314 11465
gen 11466
mp 736 11258 11467
intro 11468
= 5 51
= 17 51
= 563 2486
imp 11472 89
all 11473
imp 11474 89
+ 2491 127
= 112 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11475 11481
imp 11482 89
= 112 1
imp 2499 11484
imp 11483 11485
= 169 2448
imp 11487 89
all 11488
imp 11489 89
+ 2453 17
= 127 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 11490 11496
imp 11497 89
= 7 2448
imp 11499 89
all 11500
imp 11501 89
+ 2453 5
= 127 11503
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 11502 11508
imp 11509 89
imp 11510 104
imp 11498 11511
all 11512
= 395 664
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 662 11518
imp 11519 89
= 395 676
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 675 11525
imp 11526 89
imp 11527 104
imp 11520 11528
all 11529
all 11530
all 11531
spec 689 5 1389
spec 11532 1 11533
spec 687 0 11534
spec 11513 17 11535
spec 11486 51 11536
mp 342 11537 1389
mp 232 11538 1389
intro 11539
mp 342 1389 1389
intro 11541
intro 11542
mp 710 1389 11543
intro 11544
dne 11545
mp 342 11540 11546
intro 11547
mp 709 1389 1389
intro 11549
intro 11550
mp 710 1389 11551
intro 11552
dne 11553
mp 709 11548 11554
intro 11555
mp 711 1389 1389
intro 11557
intro 11558
mp 713 1389 11559
intro 11560
dne 11561
mp 711 11556 11562
intro 11563
mp 713 1389 3146
intro 11565
dne 11566
mp 232 11564 11567
intro 11568
mp 714 11569 1389
mp 11471 1389 11570
intro 11571
gen 11572
mp 716 1389 11573
intro 11574
dne 11575
mp 11470 1389 11576
intro 11577
gen 11578
mp 719 1389 11579
intro 11580
dne 11581
intro 11582
gen 11583
gen 11584
mp 724 11469 11585
intro 11586
+ 1032 17
= 11588 252
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 662 11593
imp 11594 89
+ 4935 112
= 11596 395
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 4743 11601
imp 11602 89
= 7 4086
imp 11604 89
all 11605
imp 11606 89
+ 4935 5
= 11608 395
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 2821
imp 11603 11616
+ 4947 17
= 11618 309
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 4125 11623
imp 11624 89
= 7 4121
imp 11626 89
all 11627
imp 11628 89
+ 4947 5
= 11630 309
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11629 11635
imp 11636 89
imp 11637 104
imp 11625 11638
all 11639
= 617 400
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 615 11645
imp 11646 89
= 629 400
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 628 11652
imp 11653 89
imp 11654 104
imp 11647 11655
all 11656
all 11657
spec 641 127 1389
spec 11658 237 11659
spec 11640 5 11660
spec 11617 1 11661
+ 4091 5
= 395 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11607 11668
imp 11669 89
imp 11670 11615
+ 4969 5
= 11672 309
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 1075 11677
imp 11678 89
imp 1084 11679
all 11680
= 400 244
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 242 11686
imp 11687 89
= 644 400
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 242 11693
imp 11694 89
imp 11688 11695
all 11696
all 11697
spec 655 127 1389
spec 11698 112 11699
spec 11681 17 11700
spec 11671 5 11701
mp 671 11702 1389
mp 11595 11662 11703
spec 11671 1 11701
mp 683 11705 1389
mp 11168 11704 11706
intro 11707
intro 11708
gen 11709
gen 11710
gen 11711
gen 11712
gen 11713
mp 690 11587 11714
intro 11715
mp 250 1389 11218
intro 11717
dne 11718
mp 242 1389 11719
spec 11590 1 1389
= 11231 1
subst 11722 244 127 4680 11238
mp 645 11721 11723
intro 11724
mp 11592 1389 11725
intro 11726
gen 11727
mp 247 4670 11728
intro 11729
dne 11730
mp 648 11720 11731
intro 11732
intro 11733
gen 11734
gen 11735
gen 11736
gen 11737
mp 656 11716 11738
intro 11739
imp 602 89
all 11741
= 112 17
= 598 11376
= 5322 3759
= 127 112
imp 11745 11746
= 5552 13
= 252 5
imp 11748 11749
all 11750
spec 46 112 1389
spec 11751 17 11752
spec 11747 421 11753
+ 8645 127
= 11755 1
= 395 1
+ 8166 112
+ 8645 112
= 11758 11759
imp 451 2821
imp 121 11761
spec 214 5 1389
spec 11762 1 11763
= 330 531
imp 11765 89
all 11766
imp 11767 89
= 563 748
imp 11769 89
all 11770
imp 11771 89
+ 532 112
= 11773 395
+ 8166 127
= 11775 395
imp 11776 204
imp 11774 11777
imp 11772 11778
= 3573 1595
imp 11780 89
all 11781
imp 11782 89
+ 1929 127
= 11784 309
* 748 1
+ 11786 252
= 11787 309
imp 11788 204
imp 11785 11789
imp 11783 11790
all 11791
= 3768 1646
imp 11793 89
all 11794
imp 11795 89
+ 3769 252
= 11797 400
* 1595 1
+ 11799 17
= 11800 400
imp 11801 204
imp 11798 11802
imp 11796 11803
all 11804
all 11805
= 563 2290
imp 11807 89
all 11808
imp 11809 89
+ 10735 112
= 11811 511
* 1646 1
+ 11813 17
= 11814 511
imp 11815 204
imp 11812 11816
imp 11810 11817
all 11818
all 11819
all 11820
= 598 1493
= 601 1493
imp 11823 204
imp 11822 11824
imp 597 11825
all 11826
all 11827
all 11828
all 11829
spec 610 252 1389
spec 11830 127 11831
spec 11821 17 11832
spec 11806 112 11833
spec 11792 1 11834
spec 11779 5 11835
mp 11768 11836 1389
mp 602 11837 1389
mp 599 11838 1389
mp 108 11764 11839
= 3573 748
imp 11841 89
all 11842
imp 11843 89
= 11755 395
= 11758 395
imp 11846 451
imp 11845 11847
imp 11844 11848
= 3768 1595
imp 11850 89
all 11851
imp 11852 89
+ 1929 252
= 11854 309
+ 11786 127
= 11856 309
imp 11857 204
imp 11855 11858
imp 11853 11859
all 11860
= 2893 1646
imp 11862 89
all 11863
imp 11864 89
+ 3769 395
= 11866 400
imp 11867 11802
imp 11865 11868
all 11869
all 11870
spec 11821 112 11832
spec 11871 17 11872
spec 11861 5 11873
spec 11849 1 11874
mp 597 11875 1389
mp 599 11876 1389
mp 602 11877 1389
mp 204 11840 11878
subst 2858 5 1 11879 2860
subst 7266 1 5 11880 7268
refl 11376
law 11882
subst 11760 5 1 11881 11883
= 1 11773
refl 601
law 11886
subst 11885 601 252 1389 11887
subst 11757 601 11376 11884 11888
subst 11756 252 11376 11889 1389
mp 11744 11754 11890
mp 11743 1389 11891
intro 11892
gen 11893
mp 11742 1389 11894
intro 11895
dne 11896
mp 37 1389 11897
intro 11898
gen 11899
mp 620 1389 11900
intro 11901
dne 11902
intro 11903
mp 633 1389 1389
intro 11905
intro 11906
mp 635 1389 11907
intro 11908
dne 11909
mp 633 11904 11910
intro 11911
mp 635 1389 11453
intro 11913
dne 11914
mp 628 11912 11915
intro 11916
mp 636 11917 1389
intro 11918
mp 621 1389 1389
intro 11920
intro 11921
mp 623 1389 11922
intro 11923
dne 11924
mp 621 11919 11925
intro 11926
mp 615 1389 1389
intro 11928
intro 11929
mp 623 1389 11930
intro 11931
dne 11932
mp 615 11927 11933
intro 11934
mp 624 11935 1389
intro 11936
intro 11937
gen 11938
gen 11939
gen 11940
gen 11941
mp 642 11740 11942
intro 11943
s 11755
+ 11945 1
= 11946 11755
imp 11947 89
all 11948
imp 11949 89
spec 181 598 1389
+ 11773 1
= 11952 11755
imp 11953 89
all 11954
imp 11955 89
= 11946 11773
imp 11957 89
all 11958
imp 11959 89
+ 11046 252
s 11961
+ 11962 1
+ 10478 127
= 11963 11964
imp 11965 89
all 11966
imp 11967 89
+ 11964 1
= 11969 5
imp 11970 89
all 11971
imp 11972 89
= 11963 5
imp 11974 89
all 11975
imp 11976 89
imp 11973 11977
imp 11968 11978
* 1595 127
+ 11980 395
s 11981
+ 11982 1
= 11983 17
imp 11984 89
all 11985
imp 11986 89
= 11983 5
imp 11988 89
all 11989
imp 11990 89
imp 108 11991
imp 11987 11992
all 11993
s 598
spec 125 11995 1389
spec 11994 601 11996
spec 11979 598 11997
+ 8645 531
+ 11999 1
= 12000 11773
imp 12001 89
all 12002
imp 12003 89
= 11946 11999
imp 12005 89
all 12006
imp 12007 89
+ 11046 748
= 11963 12009
imp 12010 89
all 12011
imp 12012 89
+ 12009 1
= 12014 5
imp 12015 89
all 12016
imp 12017 89
imp 12018 11977
imp 12013 12019
spec 11994 11412 11996
spec 12020 601 12021
+ 8645 420
+ 12023 1
= 12024 11999
imp 12025 89
all 12026
imp 12027 89
= 11946 12023
imp 12029 89
all 12030
imp 12031 89
+ 11046 531
= 11963 12033
imp 12034 89
all 12035
imp 12036 89
+ 12033 1
= 12038 5
imp 12039 89
all 12040
imp 12041 89
imp 12042 11977
imp 12037 12043
+ 421 329
spec 11994 12045 11996
spec 12044 11412 12046
= 11995 12045
= 11945 1
imp 12049 11977
spec 110 11995 1389
spec 12050 12045 12051
= 1 12023
addS 421 112
law 12054
refl 12045
law 12056
subst 12053 12045 11995 12055 12057
mp 12048 12052 12058
mp 12032 12047 12059
+ 8645 1
= 12061 8645
imp 12062 89
all 12063
imp 12064 89
+ 11046 1
= 12066 11046
imp 12067 89
all 12068
imp 12069 89
= 3573 5
imp 12071 89
all 12072
imp 12073 89
+ 11046 5
= 12038 12075
imp 12076 89
all 12077
imp 12078 89
imp 12074 12079
imp 12070 12080
+ 11980 1
= 12082 11980
imp 12083 89
all 12084
imp 12085 89
+ 11980 17
+ 12087 1
+ 11980 5
= 12088 12089
imp 12090 89
all 12091
imp 12092 89
imp 108 12093
imp 12086 12094
all 12095
+ 3007 1
= 12097 112
imp 12098 89
all 12099
imp 12100 89
+ 3007 17
+ 12102 1
= 12103 135
imp 12104 89
all 12105
imp 12106 89
imp 108 12107
imp 12101 12108
all 12109
all 12110
spec 144 421 1389
spec 12111 421 12112
spec 12096 329 12113
spec 12081 420 12114
spec 92 421 1389
mp 12065 12115 12116
mp 597 12117 1389
mp 12028 12060 12118
mp 12008 12022 12119
+ 532 1
= 12121 11773
imp 12122 89
all 12123
imp 12124 89
= 12000 532
imp 12126 89
all 12127
imp 12128 89
= 12014 10478
imp 12130 89
all 12131
imp 12132 89
= 10479 5
imp 12134 89
all 12135
imp 12136 89
imp 12137 12018
imp 12133 12138
+ 11980 1595
+ 12140 1
= 12141 17
imp 12142 89
all 12143
imp 12144 89
= 12141 5
imp 12146 89
all 12147
imp 12148 89
imp 108 12149
imp 12145 12150
all 12151
spec 125 11412 1389
spec 12152 600 12153
spec 12139 601 12154
* 531 168
+ 12156 1
= 12157 532
imp 12158 89
all 12159
imp 12160 89
= 12000 12156
imp 12162 89
all 12163
imp 12164 89
* 748 329
= 12014 12166
imp 12167 89
all 12168
imp 12169 89
+ 12166 1
= 12171 5
imp 12172 89
all 12173
imp 12174 89
imp 12175 12018
imp 12170 12176
spec 12152 11408 12153
spec 12177 600 12178
= 11412 11408
= 11999 1
imp 12181 12018
spec 110 11412 1389
spec 12182 11408 12183
= 1 12156
mulS 420 5
law 12186
refl 11408
law 12188
subst 12185 11408 11412 12187 12189
mp 12180 12184 12190
mp 12165 12179 12191
= 12171 1929
imp 12193 89
all 12194
imp 12195 89
imp 2575 12196
imp 11045 12197
= 2893 1595
imp 12199 89
all 12200
imp 12201 89
= 10492 3769
imp 12203 89
all 12204
imp 12205 89
imp 108 12206
imp 12202 12207
all 12208
= 2906 112
imp 12210 89
all 12211
imp 12212 89
* 1646 17
+ 12214 1
= 12215 148
imp 12216 89
all 12217
imp 12218 89
imp 108 12219
imp 12213 12220
all 12221
all 12222
spec 157 420 1389
spec 12223 420 12224
spec 12209 6 12225
spec 12198 1 12226
mp 11041 12227 11079
mp 186 12228 1389
mp 12161 12192 12229
mp 12129 12155 12230
= 601 601
spec 12123 17 1389
mp 12232 12233 11887
intro 12234
mp 12125 12231 12235
mp 12004 12120 12236
mp 11960 11998 12237
= 601 598
= 11773 1
imp 12240 11973
spec 110 601 1389
spec 12241 598 12242
= 1 11755
refl 598
law 12245
subst 12244 598 252 1389 12246
subst 12240 252 598 12247 1389
mp 12239 12243 12248
mp 11956 12238 12249
mp 11950 11951 12250
intro 12251
imp 204 89
spec 486 1 1389
spec 485 5 12254
mp 12253 12255 1389
mp 186 12252 12256
intro 12257
dne 12258
intro 12259
intro 12260
intro 12261
gen 12262
gen 12263
gen 12264
gen 12265
gen 12266
gen 12267
mp 611 11944 12268
intro 12269
= 217 51
imp 12271 89
all 12272
imp 12273 89
spec 181 51 1389
imp 3476 1366
imp 1486 12276
imp 108 1366
imp 303 12278
all 12279
spec 125 216 1389
spec 12280 112 12281
spec 12277 51 12282
mp 495 12283 1389
mp 503 12284 1389
mp 12274 12275 12285
intro 12286
dne 12287
intro 12288
mp 504 1389 12289
= 113 0
imp 12291 89
all 12292
imp 12293 89
imp 1117 308
imp 945 12295
spec 9621 17 9622
spec 12296 0 12297
mp 499 12298 1389
imp 11484 1117
spec 110 17 1389
spec 12300 0 12301
mp 505 12302 1389
mp 12294 12299 12303
mp 9617 9618 12304
intro 12305
dne 12306
intro 12307
mp 506 1389 12308
spec 574 1 1389
mp 456 4047 1389
intro 12311
mp 459 2162 12312
intro 12313
mp 462 12310 12314
intro 12315
intro 12316
intro 12317
mp 578 12309 12318
intro 12319
mp 581 12290 12320
intro 12321
intro 12322
intro 12323
intro 12324
intro 12325
intro 12326
gen 12327
gen 12328
gen 12329
gen 12330
mp 593 12270 12331
intro 12332
mp 186 1389 12256
intro 12334
dne 12335
intro 12336
gen 12337
gen 12338
mp 491 12333 12339
intro 12340
imp 7266 89
spec 209 5 7248
imp 912 451
spec 206 5 1389
spec 12344 1 12345
mp 200 12346 1389
mp 204 12343 12347
spec 9812 1 9813
subst 7266 1 5 1389 7268
mp 104 12349 12350
mp 108 1389 12351
intro 12352
mp 12342 12348 12353
intro 12354
gen 12355
gen 12356
mp 487 12341 12357
intro 12358
imp 97 483
spec 175 0 1389
spec 12360 1 12361
mp 97 12362 7017
gen 12363
mp 484 12359 12364
intro 12365
mp 470 1389 1389
intro 12367
intro 12368
mp 472 1389 12369
intro 12370
dne 12371
mp 467 1389 1389
intro 12373
intro 12374
mp 469 12372 12375
intro 12376
dne 12377
mp 383 12378 1389
mp 387 12379 1389
intro 12380
intro 12381
intro 12382
gen 12383
gen 12384
gen 12385
mp 479 12366 12386
intro 12387
refl 0
law 12389
intro 12390
mp 298 1389 12391
mp 299 1389 12391
imp 709 276
imp 12394 89
imp 12395 89
imp 232 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
= 7 2485
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 308 12409
imp 12410 89
imp 12411 89
imp 12404 12412
imp 12413 89
spec 366 51 1389
spec 287 5 1389
mp 12404 1389 12416
= 1 2485
refl 218
law 12419
subst 12418 218 5 6824 12420
subst 186 5 218 12421 1389
mp 12408 3933 12422
intro 12423
mp 12411 12417 12424
intro 12425
mp 12414 12415 12426
intro 12427
intro 12428
intro 12429
mp 370 12393 12430
intro 12431
mp 373 12392 12432
intro 12433
intro 12434
gen 12435
gen 12436
mp 379 12388 12437
intro 12438
= 51 225
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 223 12444
imp 12445 89
= 51 244
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 242 12451
imp 12452 89
s 452
+ 12454 1
= 12455 258
imp 12456 89
all 12457
imp 12458 89
+ 263 452
= 51 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
imp 12453 12467
imp 236 12468
all 12469
all 12470
imp 12446 89
imp 12471 12472
imp 12473 89
imp 12474 89
imp 12446 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
spec 285 51 1389
s 7546
= 217 12482
imp 12483 89
all 12484
imp 12485 89
* 1 12482
+ 12487 51
= 51 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12486 12493
imp 12494 89
* 168 51
s 12496
= 7 12497
imp 12498 89
all 12499
imp 12500 89
* 1 12497
+ 12502 5
= 51 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12501 12508
imp 12509 89
+ 10324 1
* 256 51
s 12512
= 12511 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 355
= 51 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
imp 12510 12526
imp 236 12527
all 12528
all 12529
imp 12495 89
imp 12530 12531
imp 12532 89
imp 12533 89
imp 12495 12534
imp 12535 89
spec 12478 51 1389
+ 216 0
= 12538 12482
spec 12484 0 1389
= 12538 1
+ 51 51
= 1 12482
= 12482 1
= 1 12542
= 12542 1
+ 51 0
s 12547
= 12548 193
add0 51
law 12550
refl 12548
law 12552
subst 12549 12547 51 12551 12553
addS 51 0
law 12555
subst 12546 12548 216 12554 12556
refl 12542
law 12558
subst 12545 12542 216 12557 12559
= 12482 193
refl 12482
law 12562
subst 12561 7546 51 7561 12563
subst 12544 216 12542 12560 12564
subst 12543 12482 12542 12565 12563
+ 12542 0
add0 12542
law 12568
= 12538 8023
refl 12538
law 12571
subst 12570 216 12542 12560 12572
subst 12541 12567 12542 12569 12573
subst 12541 12542 12482 12566 12574
mp 12539 12540 12575
intro 12576
mp 12486 1389 12577
* 0 12482
+ 12579 51
= 51 12580
spec 12490 0 1389
= 1 12580
= 12580 1
+ 0 51
spec 3 51 1389
= 12580 8018
= 12579 1
* 0 12542
spec 49 12542 1389
= 12579 48
refl 12579
law 12592
subst 12591 12482 12542 12565 12593
subst 12588 12589 0 12590 12594
refl 12580
law 12596
subst 12587 12579 0 12595 12597
subst 12584 12585 51 12586 12598
subst 12583 12580 51 12599 12597
mp 12581 12582 12600
intro 12601
mp 12492 12578 12602
intro 12603
mp 12495 1389 12604
mp 12530 1389 4042
mp 12495 12606 12604
intro 12607
mp 12533 12605 12608
intro 12609
mp 12536 12537 12610
intro 12611
mp 12480 12481 12612
intro 12613
gen 12614
mp 288 12439 12615
intro 12616
spec 4029 1 4030
spec 7011 5 12618
spec 2824 1 2825
mp 108 12620 1389
mp 187 12621 1389
mp 186 12619 12622
mp 204 12623 1389
mp 4015 4016 12624
intro 12625
dne 12626
intro 12627
intro 12628
gen 12629
gen 12630
mp 215 12617 12631
intro 12632
mp 192 9555 1389
spec 838 1 1389
+ 420 5
= 12636 1
= 1 133
refl 135
law 12639
subst 12638 135 17 1389 12640
subst 5188 17 135 12641 5195
= 12636 128
+ 51 3759
+ 112 193
+ 127 6
= 1 12646
= 12646 1
+ 112 304
+ 127 5538
= 12650 1
+ 51 113
+ 51 3560
= 12653 304
spec 5776 1 5777
refl 12652
law 12656
subst 12654 113 3759 12655 12657
+ 127 304
+ 51 128
= 12659 12660
spec 5788 51 5789
spec 12661 1 12662
subst 12651 12652 12644 12658 12663
= 12646 128
refl 12645
law 12666
subst 12665 193 304 8037 12667
subst 12648 12649 12644 12664 12668
subst 12647 12645 12644 12669 12667
+ 6177 1
+ 5519 5
= 12672 1
+ 5519 1
= 12674 12660
spec 7421 112 7422
spec 12675 1 12676
subst 12673 12652 12644 12658 12677
= 12636 13
refl 330
law 12680
subst 12679 329 6177 6403 12681
subst 12637 12671 12644 12678 12682
subst 12637 12644 12645 12670 12683
subst 12643 193 5 8794 12684
subst 12637 135 17 12642 12685
mp 7006 12635 12686
intro 12687
mp 840 1389 12688
intro 12689
gen 12690
mp 196 12634 12691
intro 12692
dne 12693
mp 7009 1389 12694
intro 12695
= 112 113
= 1 6389
refl 7993
law 12699
subst 12698 7993 17 8410 12700
subst 12697 0 1 9562 12701
subst 11484 25 5 1389 12702
mp 37 1389 12703
intro 12704
dne 12705
mp 7009 1389 12706
intro 12707
mp 192 12696 12708
intro 12709
dne 12710
mp 7009 1389 12711
intro 12712
gen 12713
mp 107 1389 12714
intro 12715
dne 12716
intro 12717
intro 12718
gen 12719
gen 12720
mp 211 12633 12721
intro 12722
= 8 168
imp 12724 89
all 12725
imp 12726 89
imp 488 12727
all 12728
imp 206 12729
all 12730
imp 97 89
imp 12732 9586
all 12733
ind 206
mp 97 1389 7017
intro 12736
dne 12737
intro 12738
gen 12739
mp 12734 12735 12740
= 25 329
imp 12742 89
all 12743
imp 12744 89
spec 175 1 1389
spec 174 17 12746
imp 9644 562
spec 12748 1 1389
= 563 6
imp 12750 89
all 12751
imp 12752 89
imp 1117 12753
spec 175 17 1389
spec 12754 1 12755
mp 121 12756 1389
subst 2119 193 5 8794 12757
mp 7009 1389 12758
intro 12759
mp 912 12749 12760
mp 451 12747 12761
subst 1457 193 5 8794 12762
mp 12745 1389 12763
intro 12764
gen 12765
mp 196 12634 12766
intro 12767
dne 12768
mp 12727 1389 12769
intro 12770
spec 97 6 1389
subst 1259 0 1 9562 12772
mp 12727 1389 12773
intro 12774
mp 192 12771 12775
intro 12776
dne 12777
intro 12778
gen 12779
intro 12780
gen 12781
mp 12731 12741 12782
mp 207 12723 12783
intro 12784
= 193 0
imp 12786 89
= 6 193
imp 12788 89
all 12789
imp 12790 89
imp 12787 12791
imp 198 12792
all 12793
imp 297 89
= 0 193
imp 12796 89
all 12797
imp 12798 89
imp 12795 12799
ind 198
mp 297 1389 12390
intro 12802
dne 12803
intro 12804
mp 12800 12801 12805
= 193 193
spec 12789 1 1389
refl 193
law 12809
mp 12807 12808 12810
intro 12811
intro 12812
intro 12813
gen 12814
mp 12794 12806 12815
mp 199 12785 12816
intro 12817
mp 186 12619 1389
spec 110 1 1389
spec 109 5 12820
subst 2858 5 1 1389 2860
mp 7266 12821 12822
mp 204 12819 12823
mp 4015 4016 12824
intro 12825
intro 12826
gen 12827
gen 12828
mp 190 12818 12829
intro 12830
nz 1
law 12832
+ 5 193
= 12834 7991
+ 1 6
= 12836 8023
imp 12837 1250
+ 1 168
= 12839 13
= 168 5
imp 12840 12841
all 12842
spec 46 193 1389
spec 12843 0 12844
spec 12838 5 12845
+ 17 6
= 12847 1
= 1 7993
refl 7991
law 12850
subst 12849 7991 5 7997 12851
subst 7969 5 7991 12852 1389
+ 17 5538
= 12854 1
+ 17 304
= 12856 7979
spec 5630 51 5631
spec 12857 1 12858
subst 12855 6866 7966 7977 12859
= 12847 25
refl 12834
law 12862
subst 12861 193 304 8037 12863
subst 12848 6865 7966 12860 12864
subst 12848 7966 7 8012 12865
subst 12848 7 7991 12853 12866
mp 12835 12846 12867
mp 12786 12833 12868
mp 89 1389 12869
intro 12870
gen 12871
mp 179 1389 12872
intro 12873
dne 12874
intro 12875
gen 12876
mp 182 12831 12877
intro 12878
spec 9923 1 1389
+ 329 5
= 12881 193
= 1 135
refl 25
law 12884
subst 12883 25 5 1389 12885
subst 2858 5 25 12886 2860
= 12881 1
+ 51 42
s 25
s 135
= 1 12891
= 12891 1
+ 42 51
+ 5 112
+ 12895 51
= 12896 1
+ 1 7970
spec 6867 17 6869
+ 1 7988
+ 5 6385
= 12901 8
refl 12900
law 12903
subst 12902 7988 7970 8405 12904
+ 12895 1
= 12906 5628
spec 22 17 5318
spec 12907 51 12908
subst 12897 12900 12898 12905 12909
subst 12897 12898 12889 12899 12910
s 42
= 1 12896
+ 42 0
s 12914
+ 12895 0
s 12916
= 12917 193
add0 42
law 12919
refl 12915
law 12921
subst 12918 12914 42 12920 12922
addS 42 0
law 12924
subst 12897 12915 12912 12923 12925
refl 12894
law 12927
subst 12913 12894 12912 12926 12928
= 12891 193
spec 3760 1 3761
refl 12890
law 12932
subst 12930 25 42 12931 12933
subst 12893 12912 12894 12929 12934
subst 12893 12894 12889 12911 12935
subst 12892 12890 12889 12936 12933
+ 6177 5
= 12938 1
+ 51 135
= 12940 304
refl 7979
law 12942
subst 12941 25 42 12931 12943
= 12671 12652
spec 7421 17 7422
spec 12945 1 12946
subst 12939 7979 12889 12944 12947
= 12881 13
refl 169
law 12950
subst 12949 168 7970 8420 12951
subst 12888 7978 12889 12948 12952
subst 12888 12889 12890 12937 12953
subst 12882 25 5 12887 12954
mp 170 12880 12955
intro 12956
mp 9925 1389 12957
intro 12958
gen 12959
mp 107 1389 12960
intro 12961
dne 12962
intro 12963
gen 12964
gen 12965
mp 176 12879 12966
intro 12967
spec 130 1 1389
+ 113 5
= 12970 18
= 6101 113
= 3560 112
imp 12972 12973
= 3412 8
= 3411 5
imp 12975 12976
all 12977
spec 40 113 1389
spec 12978 17 12979
spec 12974 5 12980
+ 3560 17
= 12982 1
+ 1 12895
+ 133 5
= 1 12985
= 12985 1
+ 17 127
+ 12988 5
= 12989 1
+ 5 3759
spec 32 112 5646
+ 17 3560
= 12993 25
refl 5628
law 12995
subst 12994 113 3759 12655 12996
+ 12988 1
+ 17 128
= 12998 12999
spec 5275 112 5276
spec 13000 1 13001
subst 12990 5628 12991 12997 13002
subst 12990 12991 12984 12992 13003
= 12985 13
spec 5776 5 5777
refl 159
law 13007
subst 13005 135 12895 13006 13008
subst 12987 12906 12984 13004 13009
subst 12986 159 12984 13010 13008
+ 3759 5
+ 5 127
+ 13013 17
= 13014 1
+ 1 135
+ 5 133
= 13017 8
refl 13016
law 13019
subst 13018 135 12895 13006 13020
+ 13013 1
= 13022 5797
spec 22 112 5318
spec 13023 5 13024
subst 13015 13016 12984 13021 13025
= 12982 42
refl 12970
law 13028
subst 13027 113 3759 12655 13029
subst 12983 13012 12984 13026 13030
subst 12983 12984 159 13011 13031
subst 12983 159 18 1389 13032
mp 12971 12981 13033
mp 114 12969 13034
intro 13035
mp 132 1389 13036
intro 13037
gen 13038
mp 162 1389 13039
intro 13040
dne 13041
intro 13042
gen 13043
gen 13044
gen 13045
mp 167 12968 13046
intro 13047
= 10394 146
imp 13049 89
all 13050
imp 13051 89
= 10406 10250
imp 13053 89
all 13054
imp 13055 89
+ 355 5883
+ 10250 13057
= 13058 146
spec 13054 13057 1389
+ 2308 64
+ 10268 13061
= 13062 798
= 1 5157
refl 1037
law 13065
subst 13064 1037 127 1389 13066
subst 4677 127 1037 13067 4679
* 5157 5
+ 2308 13069
+ 10268 13070
* 5157 1
= 13071 13072
= 1 3560
refl 113
law 13075
subst 13074 113 17 1389 13076
subst 5188 17 113 13077 5195
= 13071 1
+ 355 1219
+ 5201 13080
+ 64 13081
* 1037 113
* 5157 3560
= 1 13084
= 13084 1
+ 5 252
* 13087 3759
+ 17 395
* 13089 13013
= 13090 1
+ 64 355
+ 5201 1219
+ 13092 13093
+ 1367 2308
+ 691 2192
+ 13095 13096
= 13097 1
+ 355 13093
+ 64 13099
+ 2308 13096
+ 1367 13101
= 13102 6052
+ 2308 5245
+ 691 7406
= 13104 13105
spec 8464 5201 8465
spec 13106 1219 13107
refl 13100
law 13109
subst 13103 13099 13081 13108 13110
+ 13095 1
+ 1367 7406
= 13112 13113
spec 6168 355 6169
spec 13114 13093 13115
subst 13098 13100 13082 13111 13116
* 5 3759
* 252 3759
+ 13118 13119
* 17 13013
* 395 13013
+ 13121 13122
= 13123 1
+ 13092 13119
+ 13095 13122
= 13126 13112
= 13122 1
+ 5535 10250
+ 5856 10268
= 13130 1
+ 5201 10250
+ 691 10268
= 13133 5245
spec 5863 112 5864
refl 13132
law 13136
subst 13134 10250 1219 13135 13137
+ 1 10268
= 13130 13139
refl 13129
law 13141
subst 13140 5535 5201 5865 13142
subst 13131 13132 13093 13138 13143
* 395 8
+ 5856 5862
= 13145 13146
* 309 8
* 309 5
+ 13149 8608
= 13148 13150
all 13151
spec 74 252 1389
spec 13152 1 13153
spec 13147 112 13154
subst 13128 13129 13093 13144 13155
refl 13125
law 13157
subst 13127 13119 13093 13156 13158
+ 1 13122
= 13123 13160
= 13121 1
+ 59 355
+ 69 2308
= 13164 8284
refl 13163
law 13166
subst 13165 59 64 7466 13167
spec 5387 1 5388
spec 72 112 13169
subst 13162 13163 13092 13168 13170
refl 13120
law 13172
subst 13161 13118 13092 13171 13173
subst 13124 13125 13094 13159 13174
* 13089 1
+ 70 5862
= 13176 13177
* 135 1
+ 882 59
= 13179 13180
all 13181
spec 80 5 1389
spec 13182 252 13183
spec 13178 3759 13184
subst 13091 13120 13094 13175 13185
subst 13091 13094 13082 13117 13186
* 13087 113
* 13089 3560
= 13189 13176
refl 13188
law 13191
subst 13190 113 3759 12655 13192
* 1 3560
= 13084 13194
spec 5481 5 5482
refl 13083
law 13197
subst 13195 1037 13087 13196 13198
subst 13086 13188 13088 13193 13199
subst 13086 13088 13082 13187 13200
subst 13085 13083 13082 13201 13198
+ 5201 355
+ 64 13203
+ 1219 13204
+ 691 2308
+ 1367 13206
+ 2192 13207
= 13208 1
+ 1219 13203
+ 64 13210
+ 2192 13206
+ 1367 13212
= 13213 6052
= 13212 1
+ 1219 355
+ 5201 13216
+ 2192 2308
+ 691 13218
= 13219 5245
+ 2192 1
+ 1 2192
= 13221 13222
spec 15 1219 1389
spec 13223 355 13224
refl 13217
law 13226
subst 13220 13216 13080 13225 13227
+ 2192 5245
+ 691 13221
= 13229 13230
+ 2222 8
+ 2222 1
+ 5 13233
= 13232 13234
all 13235
spec 34 1219 1389
spec 13236 5201 13237
spec 13231 355 13238
subst 13215 13217 13081 13228 13239
refl 13211
law 13241
subst 13214 13210 13081 13240 13242
+ 2192 6052
+ 1367 13221
= 13244 13245
spec 13236 64 13237
spec 13246 13203 13247
subst 13209 13211 13082 13243 13248
* 1037 1
+ 355 13250
+ 1219 13251
+ 2192 13070
= 13253 13221
= 13070 1
+ 64 5201
+ 355 13256
+ 1367 691
+ 2308 13258
= 13259 1
+ 355 5201
+ 64 13261
+ 2308 691
+ 1367 13263
= 13264 6052
spec 8285 5201 8286
refl 13262
law 13267
subst 13265 13261 13203 13266 13268
+ 2308 6052
= 13270 13113
spec 8464 64 8465
spec 13271 5201 13272
subst 13260 13262 13204 13269 13273
= 13070 7406
= 13069 1
* 13087 1
* 13089 5
= 13278 1
+ 59 5535
+ 69 5856
= 13281 1
+ 64 5535
+ 1367 5856
= 13284 6052
refl 13283
law 13286
subst 13285 5535 5201 5865 13287
= 13281 5869
refl 13280
law 13290
subst 13289 59 64 7466 13291
subst 13282 13283 13256 13288 13292
spec 13178 1 13184
subst 13279 13280 13256 13293 13294
= 13069 64
refl 13250
law 13297
subst 13296 1037 13087 13196 13298
subst 13276 13277 13256 13295 13299
refl 13251
law 13301
subst 13275 13250 13256 13300 13302
subst 13255 13257 13204 13274 13303
refl 13252
law 13305
subst 13254 13251 13204 13304 13306
+ 1 13070
= 13071 13308
+ 10250 13251
refl 13310
law 13311
subst 13309 10250 1219 13135 13312
subst 13079 13252 13205 13307 13313
subst 13079 13205 13082 13249 13314
subst 13079 13082 13083 13202 13315
subst 13073 113 17 13078 13316
subst 13063 1037 127 13068 13317
mp 13059 13060 13318
intro 13319
mp 13056 1389 13320
intro 13321
gen 13322
mp 116 1389 13323
intro 13324
dne 13325
mp 13052 1389 13326
intro 13327
gen 13328
mp 131 1389 13329
intro 13330
dne 13331
intro 13332
intro 13333
gen 13334
gen 13335
gen 13336
gen 13337
mp 158 13048 13338
intro 13339
+ 252 112
+ 13341 1
= 13342 133
imp 13343 89
all 13344
imp 13345 89
+ 395 127
+ 13347 1
= 13348 13341
imp 13349 89
all 13350
imp 13351 89
+ 13341 8
= 13353 133
spec 13350 8 1389
+ 13347 18
= 13356 3759
+ 5157 1
= 13356 13358
= 13356 1
+ 112 252
+ 5 13361
+ 1 13362
+ 1037 113
+ 5157 3560
= 1 13365
= 13365 1
+ 13087 3759
+ 13089 13013
= 13369 1
+ 1 13361
+ 5 13371
spec 32 13361 5646
+ 252 3759
+ 5 13374
+ 395 13013
+ 17 13376
= 13377 25
= 13376 1
+ 1 13341
+ 5 13347
= 13381 8
spec 5481 112 5482
refl 13380
law 13384
subst 13382 13341 13361 13383 13385
+ 395 8
+ 5 1770
= 13387 13388
+ 309 8
+ 5 2035
= 13390 13391
all 13392
spec 34 252 1389
spec 13393 1 13394
spec 13389 112 13395
subst 13379 13380 13371 13386 13396
refl 13375
law 13398
subst 13378 13374 13371 13397 13399
+ 13089 1
+ 17 1770
= 13401 13402
spec 5275 252 5276
spec 13403 3759 13404
subst 13370 13375 13372 13400 13405
subst 13370 13372 13363 13373 13406
+ 13087 113
+ 13089 3560
= 13409 13401
refl 13408
law 13411
subst 13410 113 3759 12655 13412
+ 1 3560
= 13365 13414
refl 13364
law 13416
subst 13415 1037 13087 13196 13417
subst 13367 13408 13368 13413 13418
subst 13367 13368 13363 13407 13419
subst 13366 13364 13363 13420 13417
+ 13361 13
+ 127 395
+ 13423 5328
= 13424 1
+ 1 13087
+ 112 13426
+ 5 13089
+ 127 13428
= 13429 1
+ 112 13087
+ 1 13431
+ 127 13089
+ 5 13433
= 13434 8
+ 127 25
= 13436 12999
spec 5788 5 5789
spec 13437 252 13438
refl 13432
law 13440
subst 13435 13431 13362 13439 13441
spec 5798 13087 5799
subst 13430 13432 13363 13442 13443
+ 252 13
+ 112 13445
+ 395 5328
+ 127 13447
= 13448 128
= 13447 1
+ 1 1037
+ 5 5157
= 13452 8
refl 13451
law 13454
subst 13453 1037 13087 13196 13455
spec 13389 5 13395
subst 13450 13451 13426 13456 13457
refl 13446
law 13459
subst 13449 13445 13426 13458 13460
+ 13423 1
+ 127 1770
= 13462 13463
+ 1037 1
= 13465 5785
all 13466
spec 23 112 1389
spec 13467 252 13468
spec 13464 13 13469
subst 13425 13446 13427 13461 13470
subst 13425 13427 13363 13444 13471
+ 13361 8
+ 13423 18
= 13474 13462
refl 13473
law 13476
subst 13475 8 13 5588 13477
+ 1 18
= 13356 13479
refl 13353
law 13481
subst 13480 13341 13361 13383 13482
subst 13360 13473 13422 13478 13483
subst 13360 13422 13363 13472 13484
subst 13360 13363 13364 13421 13485
subst 13359 113 17 13078 13486
subst 13357 1037 127 13068 13487
mp 13354 13355 13488
intro 13489
mp 13352 1389 13490
intro 13491
gen 13492
mp 116 1389 13493
intro 13494
dne 13495
mp 13346 1389 13496
intro 13497
gen 13498
mp 131 1389 13499
intro 13500
dne 13501
intro 13502
intro 13503
gen 13504
gen 13505
gen 13506
gen 13507
mp 145 13340 13508
intro 13509
= 5796 17
spec 9835 8 1389
+ 252 18
= 13513 1
= 13513 13
= 1 3411
subst 13516 3560 112 1389 3567
refl 112
law 13518
subst 7204 112 3560 13517 13519
+ 1 13013
+ 3411 5
= 1 13522
= 13522 1
+ 3756 5
= 13525 1
+ 5 5322
spec 32 127 5646
+ 17 1037
= 13529 25
spec 5553 1 5554
refl 5797
law 13532
subst 13530 128 5322 13531 13533
+ 3756 1
+ 17 1487
= 13535 13536
spec 5275 127 5276
spec 13537 1 13538
subst 13526 5797 13527 13534 13539
subst 13526 13527 13521 13528 13540
= 13522 13
spec 5553 5 5554
refl 6101
law 13544
subst 13542 3560 13013 13543 13545
subst 13524 13022 13521 13541 13546
subst 13523 6101 13521 13547 13545
+ 127 13
+ 252 5328
= 13550 1
+ 5 3411
= 13552 8
refl 13414
law 13554
subst 13553 3560 13013 13543 13555
all 13389
spec 34 127 1389
spec 13557 1 13558
spec 5787 5 13559
subst 13551 13414 13521 13556 13560
= 13513 1487
refl 5796
law 13563
subst 13562 8 13 5588 13564
subst 13514 13549 13521 13561 13565
subst 13514 13521 6101 13548 13566
subst 13515 3560 112 13520 13567
subst 13514 113 17 13078 13568
mp 13511 13512 13569
intro 13570
mp 9837 1389 13571
intro 13572
gen 13573
mp 116 1389 13574
intro 13575
dne 13576
mp 4825 1389 13577
intro 13578
gen 13579
mp 116 1389 13580
intro 13581
dne 13582
intro 13583
intro 13584
gen 13585
gen 13586
gen 13587
mp 126 13510 13588
intro 13589
= 7991 1
spec 106 0 1389
= 7993 1
subst 13593 5 1 1389 7997
mp 13591 13592 13594
intro 13595
intro 13596
gen 13597
gen 13598
mp 111 13590 13599
intro 13600
= 8018 193
spec 100 51 1389
= 1 6
subst 13604 193 304 8037 12810
subst 8022 304 193 13605 8020
mp 13602 13603 13606
intro 13607
gen 13608
mp 103 13601 13609
intro 13610
spec 95 1 1389
spec 3 1 1389
mp 3 13612 13613
intro 13614
gen 13615
mp 98 13611 13616
intro 13617
= 8023 1
spec 90 0 1389
mp 13619 13620 8027
intro 13621
gen 13622
mp 93 13618 13623
intro 13624
* 69 193
* 5 193
* 17 13627
= 13626 13628
imp 84 13629
all 13630
* 59 0
* 1 0
* 5 13633
= 13632 13634
ind 84
* 69 0
= 13637 1
* 5 0
* 17 0
= 13640 70
= 1 13639
mul0 1
law 13643
refl 13633
law 13645
subst 13642 13633 0 13644 13646
refl 13639
law 13648
subst 13641 0 13633 13647 13649
= 1 13640
mul0 5
law 13652
subst 13651 13639 0 13653 13649
subst 9556 13639 13634 13650 13654
mul0 59
law 13656
subst 13638 0 13634 13655 13657
mp 13635 13636 13658
* 934 6
= 13660 1
+ 82 69
* 934 5
+ 13663 934
= 13664 1
+ 83 69
+ 8716 934
= 13667 1
+ 59 5
* 17 13669
+ 69 17
* 112 13671
= 13672 882
* 17 6
= 1 13674
mulS 5 1
law 13676
refl 13627
law 13678
subst 13675 13627 13669 13677 13679
refl 13670
law 13681
subst 13673 13669 13627 13680 13682
= 1 13672
+ 69 1
* 112 13685
+ 8716 882
= 13686 13687
spec 6236 59 6237
spec 13688 5 13689
subst 13684 13670 13666 13690 13682
subst 13668 13670 13628 13683 13691
= 13664 7771
refl 13662
law 13694
subst 13693 82 83 1389 13695
subst 13665 13666 13628 13692 13696
mulS 69 1
law 13698
subst 13661 13662 13628 13697 13699
intro 13700
gen 13701
mp 13631 13659 13702
gen 13703
gen 13704
mp 87 13625 13705
intro 13706
+ 112 17
* 13708 5
= 13709 1
* 1 18
* 5 13708
= 13712 1
+ 7374 64
+ 355 1367
= 13715 1
+ 70 64
+ 148 1367
= 13718 10160
spec 66 1 1389
spec 65 5 13720
refl 13717
law 13722
subst 13719 64 59 13721 13723
+ 1 1367
= 13715 13725
spec 65 17 13720
refl 13714
law 13728
subst 13726 7374 70 13727 13729
subst 13716 13717 77 13724 13730
* 5 113
+ 355 59
= 13732 13733
spec 73 17 5424
spec 13734 5 13735
subst 13713 13714 77 13731 13736
* 13708 1
* 1 13708
= 13738 13739
spec 66 18 1389
spec 13740 1 13741
subst 13710 13711 77 13737 13742
gen 13743
gen 13744
gen 13745
mp 81 13707 13746
intro 13747
* 17 12834
* 17 193
+ 69 13750
= 13749 13751
imp 72 13752
all 13753
* 5 8023
+ 59 13639
= 13755 13756
ind 72
* 17 7991
= 13759 1
= 69 1
+ 59 0
+ 69 0
= 13763 13685
refl 13762
law 13765
subst 13764 0 13639 13654 13766
= 1 13763
add0 59
law 13769
subst 13768 13762 59 13770 13766
subst 13761 13762 13756 13767 13771
= 13759 70
refl 13755
law 13774
subst 13773 8023 1 8027 13775
subst 13760 59 13756 13772 13776
mp 13757 13758 13777
* 112 12847
= 13779 1
* 17 9
s 18
* 112 13782
= 13783 1
+ 68 17
* 112 18
+ 13786 112
= 13787 1
+ 71 17
+ 934 148
+ 13790 112
= 13791 1
+ 70 17
+ 69 13793
+ 148 112
+ 934 13795
+ 934 1
= 13796 13797
* 112 6
= 1 13799
mulS 17 1
law 13801
refl 13750
law 13803
subst 13800 13750 13793 13802 13804
refl 13794
law 13806
subst 13798 13793 13750 13805 13807
+ 13790 1
+ 934 10160
= 13809 13810
+ 6007 5
+ 13812 1
+ 6007 8
= 13813 13814
all 13815
spec 23 69 1389
spec 13816 70 13817
spec 13811 17 13818
subst 13792 13794 13751 13808 13819
= 13787 3759
refl 13785
law 13822
subst 13821 68 71 1389 13823
subst 13788 13789 13751 13820 13824
mulS 17 8
law 13826
subst 13784 13785 13751 13825 13827
= 13779 882
addS 5 1
law 13830
refl 13749
law 13832
subst 13829 12834 9 13831 13833
subst 13780 13781 13751 13828 13834
intro 13835
gen 13836
mp 13754 13778 13837
gen 13838
gen 13839
mp 75 13748 13840
intro 13841
= 13627 11155
imp 65 13843
all 13844
= 13633 48
ind 65
= 13639 1
* 0 5
= 1 13849
spec 49 1 1389
refl 48
law 13852
subst 13850 48 0 13851 13853
subst 13848 0 48 13854 13644
mp 13846 13847 13855
= 13674 1
= 13671 1
+ 64 5
* 6 17
= 1 13860
spec 62 1 1389
spec 61 5 13862
refl 11155
law 13864
subst 13861 11155 13859 13863 13865
= 13671 42
refl 13669
law 13868
subst 13867 59 64 1389 13869
subst 13858 13859 11155 13866 13870
subst 13857 13669 11155 13871 13677
intro 13872
gen 13873
mp 13845 13856 13874
gen 13875
mp 67 13842 13876
intro 13877
* 6 193
+ 13627 193
= 13879 13880
imp 61 13881
all 13882
+ 13633 0
= 11296 13884
ind 61
= 11300 1
+ 13639 0
= 1 13888
add0 13633
law 13890
refl 13884
law 13892
subst 13889 13884 13633 13891 13893
subst 9556 13633 13884 13894 13647
subst 13887 0 13884 13895 11304
mp 13885 13886 13896
* 168 6
= 13898 1
+ 8249 168
= 13900 1
+ 60 6
+ 69 5
+ 13903 168
= 13904 1
+ 60 5
s 13906
+ 13903 17
s 13908
= 13909 1
+ 13669 1
s 13911
+ 13671 5
s 13913
= 13914 1
+ 13669 193
+ 13671 6
= 13917 12836
refl 13916
law 13919
subst 13918 13669 13627 13680 13920
= 1 13917
addS 13669 1
law 13923
subst 13922 13916 13912 13924 13920
subst 13915 13916 13880 13921 13925
= 13909 193
+ 13903 1
+ 13685 5
= 13928 13929
+ 1020 1
+ 13797 5
= 13931 13932
all 13933
spec 29 59 1389
spec 13934 1 13935
spec 13930 5 13936
refl 13907
law 13938
subst 13927 13906 13911 13937 13939
subst 13910 13912 13880 13926 13940
addS 60 5
law 13942
subst 13905 13907 13880 13941 13943
= 13900 12839
subst 13945 58 60 1389 11424
subst 13901 13902 13880 13944 13946
mulS 6 1
law 13948
subst 13899 11422 13880 13947 13949
intro 13950
gen 13951
mp 13883 13897 13952
gen 13953
mp 63 13878 13954
intro 13955
* 51 193
= 13957 193
imp 56 13958
all 13959
* 51 0
= 13961 0
ind 56
mul0 51
law 13964
mp 13962 13963 13965
* 51 6
= 13967 1
+ 55 51
+ 218 51
= 13970 1
+ 55 0
s 13972
+ 218 0
s 13974
= 13975 1
subst 10150 55 1 1389 10152
= 13975 193
add0 55
law 13979
refl 13973
law 13981
subst 13978 13972 55 13980 13982
subst 13976 10143 193 13977 13983
addS 55 0
law 13985
subst 13971 13973 193 13984 13986
mulS 51 1
law 13988
subst 13968 13969 193 13987 13989
intro 13990
gen 13991
mp 13960 13966 13992
mp 57 13956 13993
intro 13994
= 5370 1
+ 13633 1
+ 13639 5
= 13998 1
= 13998 13
refl 13997
law 14001
subst 14000 13633 0 13644 14002
subst 13999 2 1 13613 14003
mulS 1 0
law 14005
subst 13996 13997 1 14004 14006
gen 14007
mp 54 13995 14008
intro 14009
* 0 193
= 14011 0
imp 49 14012
all 14013
* 0 0
= 14015 0
ind 49
mul0 0
law 14018
mp 14016 14017 14019
* 0 6
= 14021 1
+ 48 0
+ 13849 0
= 14024 1
add0 48
law 14026
subst 14025 48 0 1389 14027
mulS 0 1
law 14029
subst 14022 14023 0 14028 14030
intro 14031
gen 14032
mp 14014 14020 14033
mp 50 14010 14034
intro 14035
= 113 25
imp 14037 11743
= 128 8
= 127 5
imp 14039 14040
all 14041
spec 40 17 1389
spec 14042 5 14043
spec 14038 1 14044
= 135 1
= 12895 1
spec 14 5 8019
subst 14047 13 8 14048 1389
subst 14046 42 8 14049 12931
mp 36 14045 14050
intro 14051
gen 14052
gen 14053
gen 14054
mp 47 14036 14055
intro 14056
+ 17 193
= 14058 12834
imp 14059 37
imp 38 14060
all 14061
= 7991 8023
imp 14063 104
ind 38
subst 13593 8023 1 8027 1389
subst 2821 7991 1 14066 12852
intro 14067
mp 14064 14065 14068
= 12890 9
inj 25 8
law 14071
+ 112 6
= 14073 1
subst 14074 12834 9 13831 1389
= 1 14073
addS 17 1
law 14077
refl 14058
law 14079
subst 14076 14058 12890 14078 14080
subst 12893 14058 9 14075 14081
mp 14070 14072 14082
mp 36 1389 14083
intro 14084
intro 14085
gen 14086
mp 14062 14069 14087
gen 14088
gen 14089
mp 41 14057 14090
intro 14091
+ 112 18
= 14093 1
+ 13708 5
= 14095 1
+ 5328 1
+ 17 112
+ 14098 1
= 14099 6079
spec 5275 17 5276
spec 14100 1 14101
= 14095 13
spec 3760 5 3761
refl 19
law 14105
subst 14103 18 5328 14104 14106
subst 14096 14097 31 14102 14107
= 1 14095
+ 13708 1
= 14110 6078
spec 6103 5 6104
spec 14111 1 14112
subst 14109 19 20 14113 14106
subst 14094 19 31 14108 14114
gen 14115
gen 14116
gen 14117
mp 35 14092 14118
intro 14119
+ 17 13
+ 135 17
= 1 14122
spec 6103 1 6104
spec 5274 5 14124
refl 26
law 14126
subst 14123 26 14121 14125 14127
= 14093 113
refl 20
law 14130
subst 14129 8 13 5588 14131
subst 14094 14121 26 14128 14132
subst 14096 20 26 14133 14113
gen 14134
gen 14135
gen 14136
mp 30 14120 14137
intro 14138
+ 18 193
+ 17 12834
= 14140 14141
imp 21 14142
all 14143
+ 8 0
+ 5 8023
= 14145 14146
ind 21
+ 18 0
= 14149 1
= 18 25
= 1 7991
refl 8023
law 14153
subst 14152 8023 1 8027 14154
refl 8
law 14156
subst 14151 1 8023 14155 14157
add0 8
law 14159
subst 14150 8 14146 14158 14160
mp 14147 14148 14161
+ 13708 6
= 14163 1
s 19
s 14095
= 14166 1
s 20
s 14093
= 14169 1
+ 17 9
+ 112 13782
= 14172 113
= 1 12847
subst 14174 12834 9 13831 12863
refl 14171
law 14176
subst 14173 9 12834 14175 14177
= 1 14172
addS 17 8
law 14180
subst 14179 14171 14168 14181 14177
subst 14170 14171 14141 14178 14182
= 14166 193
refl 14165
law 14185
subst 14184 19 20 1389 14186
subst 14167 14168 14141 14183 14187
addS 18 1
law 14189
subst 14164 14165 14141 14188 14190
intro 14191
gen 14192
mp 14144 14162 14193
gen 14194
gen 14195
mp 24 14139 14196
intro 14197
= 12834 7961
imp 14 14199
all 14200
= 8023 2
ind 14
+ 0 5
= 1 14204
refl 2
law 14206
subst 14205 2 1 13613 14207
subst 13591 1 2 14208 8027
mp 14202 14203 14209
= 13782 1
s 13
= 1 7964
spec 11 1 1389
spec 10 5 14214
subst 14213 7961 14212 14215 8039
= 13782 193
refl 9
law 14218
subst 14217 8 13 1389 14219
subst 14211 14212 7961 14216 14220
subst 12848 9 7961 14221 13831
intro 14222
gen 14223
mp 14201 14210 14224
gen 14225
mp 16 14198 14226
intro 14227
+ 6 193
s 12834
= 14229 14230
imp 10 14231
all 14232
+ 193 0
= 14234 8024
ind 10
+ 6 0
= 14237 1
subst 12788 1 8023 14155 12810
add0 193
law 14240
subst 14238 193 8024 14239 14241
mp 14235 14236 14242
+ 168 6
= 14244 1
s 7
s 7967
= 14247 1
s 9
s 13782
= 14250 193
refl 14249
law 14252
subst 14251 9 12834 14175 14253
= 14247 193
refl 14246
law 14256
subst 14255 7 9 1389 14257
subst 14248 14249 14230 14254 14258
addS 6 1
law 14260
subst 14245 14246 14230 14259 14261
intro 14262
gen 14263
mp 14233 14243 14264
gen 14265
mp 12 14228 14266
intro 14267
+ 0 193
= 14269 193
imp 3 14270
all 14271
+ 0 0
= 14273 0
ind 3
add0 0
law 14276
mp 14274 14275 14277
+ 0 6
= 14279 1
s 2
s 14204
= 14282 193
refl 14281
law 14284
subst 14283 2 1 1389 14285
addS 0 1
law 14287
subst 14280 14281 193 14286 14288
intro 14289
gen 14290
mp 14272 14278 14291
mp 4 14268 14292"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((Nat.succ n1) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n1)) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = (Nat.succ n1)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((Nat.succ n1) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n1))) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ n1))) ∧ (∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (n3 * n0)))))))))))))) :=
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
