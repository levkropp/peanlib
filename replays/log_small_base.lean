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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 3 3
imp 9 10
= 1 3
imp 12 10
s 4
+ 14 1
= 15 0
imp 16 6
all 17
imp 18 6
+ 4 1
v n1
= 20 21
imp 22 6
all 23
imp 24 6
* 4 21
s 26
= 15 27
imp 28 6
all 29
imp 30 6
* 1 27
+ 32 4
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 0
+ 41 1
= 42 3
imp 43 6
all 44
imp 45 6
s 21
+ 47 1
v n3
* 41 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 1 51
+ 57 21
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
v n7
* 21 66
s 67
+ 68 1
s 41
* 70 49
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 1 72
+ 77 67
= 56 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 65 85
imp 46 86
all 87
all 88
s 49
+ 90 1
= 91 27
imp 92 6
all 93
imp 94 6
+ 32 49
= 0 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 95 101
imp 102 6
imp 103 6
imp 89 104
imp 105 6
imp 106 6
imp 40 107
imp 108 6
imp 109 6
all 110
imp 111 6
imp 112 6
all 113
imp 114 6
+ 21 1
= 116 0
imp 117 6
all 118
imp 119 6
* 21 49
= 42 121
imp 122 6
all 123
imp 124 6
imp 125 6
imp 120 126
imp 127 6
imp 128 6
imp 115 129
imp 130 6
imp 131 6
all 132
imp 133 6
imp 25 134
imp 19 135
imp 136 6
imp 13 137
imp 138 6
imp 139 6
imp 11 140
imp 141 6
imp 9 142
all 143
all 144"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 1 0
= 0 0
imp 114 115
s 51
+ 117 1
= 118 17
imp 119 91
all 120
imp 121 91
+ 51 1
= 123 5
imp 124 91
all 125
imp 126 91
* 51 5
s 128
= 118 129
imp 130 91
all 131
imp 132 91
* 1 129
+ 134 51
= 17 135
imp 136 91
all 137
imp 138 91
imp 139 91
imp 133 140
imp 141 91
s 17
+ 143 1
= 144 0
imp 145 91
all 146
imp 147 91
* 143 88
s 149
= 7 150
imp 151 91
all 152
imp 153 91
v n4
* 1 150
+ 156 5
= 155 157
imp 158 91
all 159
imp 160 91
imp 161 91
imp 154 162
imp 163 91
v n7
* 5 165
s 166
+ 167 1
s 143
* 169 88
s 170
= 168 171
imp 172 91
all 173
imp 174 91
* 1 171
+ 176 166
= 155 177
imp 178 91
all 179
imp 180 91
imp 181 91
imp 175 182
imp 183 91
imp 164 184
imp 148 185
all 186
all 187
s 88
+ 189 1
= 190 129
imp 191 91
all 192
imp 193 91
+ 134 88
= 17 195
imp 196 91
all 197
imp 198 91
imp 199 91
imp 194 200
imp 201 91
imp 202 91
imp 188 203
imp 204 91
imp 205 91
imp 142 206
imp 207 91
imp 208 91
all 209
imp 210 91
imp 211 91
all 212
imp 213 91
= 8 17
imp 215 91
all 216
imp 217 91
* 5 88
= 144 219
imp 220 91
all 221
imp 222 91
imp 223 91
imp 218 224
imp 225 91
imp 226 91
imp 214 227
imp 228 91
imp 229 91
all 230
imp 231 91
imp 127 232
imp 122 233
imp 234 91
imp 116 235
imp 236 91
= 25 51
imp 238 91
all 239
imp 240 91
imp 241 115
hyp
refl 0
law 244
intro 245
mp 242 243 246
mp 116 243 246
= 118 51
imp 249 91
all 250
imp 251 91
spec 112 51 243
= 118 88
imp 254 91
all 255
imp 256 91
= 118 5
imp 258 91
all 259
imp 260 91
imp 102 261
imp 257 262
imp 98 261
imp 122 264
all 265
spec 106 117 243
spec 266 5 267
spec 263 51 268
mp 122 269 243
mp 241 270 243
mp 252 253 271
intro 272
dne 273
intro 274
intro 275
mp 234 248 276
intro 277
mp 237 247 278
intro 279
intro 280
gen 281
gen 282
intro 283
s 1
= 285 0
nz 1
law 287
+ 5 285
+ 5 0
= 289 290
+ 1 6
+ 1 0
= 292 293
= 6 0
imp 294 295
+ 1 143
= 297 13
= 143 5
imp 298 299
all 300
spec 46 285 243
spec 301 0 302
spec 296 5 303
+ 17 6
= 305 1
+ 143 5
= 307 1
+ 17 0
= 1 309
add0 5
law 311
refl 290
law 313
subst 310 290 5 312 314
subst 308 5 290 315 243
+ 51 13
= 1 307
+ 51 5
+ 319 1
+ 51 17
+ 321 5
= 322 1
+ 51 8
+ 51 18
= 325 123
= 25 42
spec 15 5 243
spec 327 1 328
refl 324
law 330
subst 326 8 13 329 331
+ 321 1
+ 51 25
= 333 334
= 320 324
all 336
spec 23 51 243
spec 337 5 338
spec 335 1 339
subst 323 324 317 332 340
= 307 13
= 143 1
+ 5 51
spec 327 51 328
+ 17 51
= 1 346
= 346 1
s 290
s 309
= 350 285
refl 349
law 352
subst 351 290 5 312 353
addS 5 0
law 355
subst 348 349 6 354 356
refl 344
law 358
subst 347 344 6 357 359
subst 343 344 319 345 360
refl 7
law 362
subst 342 6 319 361 363
subst 308 320 317 341 364
subst 318 7 317 365 363
+ 5 123
+ 17 319
= 368 1
+ 17 123
= 370 334
+ 88 8
+ 5 89
= 372 373
all 374
spec 34 5 243
spec 375 51 376
spec 371 1 377
subst 369 324 317 332 378
= 305 25
= 6 1
+ 1 51
spec 15 1 243
spec 14 51 383
= 1 344
= 344 1
s 293
= 349 285
add0 1
law 389
refl 387
law 391
subst 388 293 1 390 392
addS 1 0
law 394
subst 386 387 285 393 395
refl 382
law 397
subst 385 382 285 396 398
subst 381 382 123 384 399
refl 289
law 401
subst 380 285 123 400 402
subst 306 367 317 379 403
subst 306 317 7 366 404
subst 306 7 290 316 405
mp 291 304 406
mp 286 288 407
mp 91 243 408
intro 409
gen 410
mp 110 243 411
intro 412
dne 413
intro 414
gen 415
mp 113 284 416
intro 417
+ 155 1
= 419 17
imp 420 91
all 421
imp 422 91
v n5
+ 424 1
= 425 88
imp 426 91
all 427
imp 428 91
+ 155 8
= 430 17
spec 427 8 243
+ 424 18
= 433 1
= 1 88
+ 155 5
= 1 436
refl 89
law 438
subst 437 89 17 243 439
refl 17
law 441
subst 435 17 89 440 442
= 433 13
= 1 155
+ 424 17
= 1 446
refl 436
law 448
subst 447 436 88 243 449
refl 88
law 451
subst 445 88 436 450 452
+ 5 155
+ 1 454
+ 436 1
+ 446 5
= 1 457
= 457 1
+ 454 1
+ 17 424
+ 461 5
= 462 1
+ 1 155
+ 5 464
spec 375 1 376
spec 32 155 466
+ 5 419
+ 424 5
+ 17 469
= 470 25
+ 1 424
= 425 472
spec 15 155 243
spec 473 1 474
refl 468
law 476
subst 471 419 464 475 477
+ 461 1
+ 17 425
= 479 480
+ 88 5
+ 482 1
= 483 372
all 484
spec 23 5 243
spec 485 155 486
spec 481 1 487
subst 463 468 465 478 488
subst 463 465 455 467 489
= 457 13
spec 473 5 474
refl 456
law 493
subst 491 436 454 492 494
subst 459 460 455 490 495
subst 458 456 455 496 494
+ 155 13
+ 5 17
+ 424 499
= 500 1
+ 1 436
+ 5 446
= 503 8
refl 502
law 505
subst 504 436 454 492 506
+ 424 8
+ 5 425
= 508 509
v n6
+ 511 8
+ 511 1
+ 5 513
= 512 514
all 515
spec 34 155 243
spec 516 1 517
spec 510 5 518
subst 501 502 455 507 519
= 433 425
refl 430
law 522
subst 521 8 13 329 523
subst 434 498 455 520 524
subst 434 455 456 497 525
subst 444 436 88 453 526
subst 434 89 17 443 527
mp 431 432 528
intro 529
mp 429 243 530
intro 531
gen 532
mp 93 243 533
intro 534
dne 535
mp 423 243 536
intro 537
gen 538
mp 93 243 539
intro 540
dne 541
intro 542
intro 543
gen 544
gen 545
gen 546
mp 107 418 547
intro 548
* 69 285
* 5 285
* 17 551
= 550 552
imp 84 553
all 554
* 59 0
* 1 0
* 5 557
= 556 558
ind 84
* 69 0
= 561 1
= 0 1
* 5 0
* 17 0
= 565 70
= 1 564
mul0 1
law 568
refl 557
law 570
subst 567 557 0 569 571
refl 564
law 573
subst 566 0 557 572 574
= 1 565
mul0 5
law 577
subst 576 564 0 578 574
subst 563 564 558 575 579
mul0 59
law 581
subst 562 0 558 580 582
mp 559 560 583
* 88 17
* 585 6
= 586 1
+ 82 69
* 585 5
+ 589 585
= 590 1
+ 83 69
* 88 69
+ 593 585
= 594 1
+ 59 5
* 17 596
+ 69 17
* 88 598
* 88 1
= 599 600
* 17 6
= 1 602
mulS 5 1
law 604
refl 551
law 606
subst 603 551 596 605 607
refl 597
law 609
subst 601 596 551 608 610
= 1 599
+ 69 1
* 88 613
+ 593 600
= 614 615
* 155 8
* 155 5
* 155 1
+ 618 619
= 617 620
all 621
spec 74 17 243
spec 622 59 623
spec 616 5 624
subst 612 597 592 625 610
subst 595 597 552 611 626
+ 1 585
= 590 628
refl 588
law 630
subst 629 82 83 243 631
subst 591 592 552 627 632
mulS 69 1
law 634
subst 587 588 552 633 635
intro 636
gen 637
mp 555 584 638
gen 639
gen 640
mp 87 549 641
intro 642
+ 88 17
* 644 5
= 645 1
* 1 18
* 5 644
= 648 1
* 1 17
+ 650 64
* 5 17
+ 219 652
= 653 1
+ 70 64
* 88 5
+ 656 652
+ 656 1
= 657 658
spec 66 1 243
spec 65 5 660
refl 655
law 662
subst 659 64 59 661 663
+ 1 652
= 653 665
spec 65 17 660
refl 651
law 668
subst 666 650 70 667 669
subst 654 655 77 664 670
* 5 89
+ 219 59
= 672 673
spec 74 1 243
spec 73 17 675
spec 674 5 676
subst 649 651 77 671 677
* 644 1
* 1 644
= 679 680
spec 66 18 243
spec 681 1 682
subst 646 647 77 678 683
gen 684
gen 685
gen 686
mp 81 643 687
intro 688
* 17 289
* 17 285
+ 69 691
= 690 692
imp 72 693
all 694
* 5 293
+ 59 564
= 696 697
ind 72
* 17 290
= 700 1
= 69 1
+ 59 0
+ 69 0
= 704 613
refl 703
law 706
subst 705 0 564 579 707
= 1 704
add0 59
law 710
subst 709 703 59 711 707
subst 702 703 697 708 712
= 700 70
refl 696
law 715
subst 714 293 1 390 716
subst 701 59 697 713 717
mp 698 699 718
* 88 305
= 720 1
* 17 9
s 18
* 88 723
= 724 1
+ 68 17
* 88 18
+ 727 88
= 728 1
+ 71 17
+ 585 656
+ 731 88
= 732 1
+ 70 17
+ 69 734
+ 656 88
+ 585 736
+ 585 1
= 737 738
* 88 6
= 1 740
mulS 17 1
law 742
refl 691
law 744
subst 741 691 734 743 745
refl 735
law 747
subst 739 734 691 746 748
+ 731 1
+ 585 658
= 750 751
* 155 88
+ 753 5
+ 754 1
+ 753 8
= 755 756
all 757
spec 23 69 243
spec 758 70 759
spec 752 17 760
subst 733 735 692 749 761
+ 1 88
= 728 763
refl 726
law 765
subst 764 68 71 243 766
subst 729 730 692 762 767
mulS 17 8
law 769
subst 725 726 692 768 770
= 720 600
addS 5 1
law 773
refl 690
law 775
subst 772 289 9 774 776
subst 721 722 692 771 777
intro 778
gen 779
mp 695 719 780
gen 781
gen 782
mp 75 689 783
intro 784
* 285 5
= 551 786
imp 65 787
all 788
= 557 48
ind 65
= 564 1
* 0 5
= 1 793
spec 49 1 243
refl 48
law 796
subst 794 48 0 795 797
subst 792 0 48 798 569
mp 790 791 799
= 602 1
= 598 1
+ 64 5
* 6 17
= 1 804
spec 62 1 243
spec 61 5 806
refl 786
law 808
subst 805 786 803 807 809
= 598 42
refl 596
law 812
subst 811 59 64 243 813
subst 802 803 786 810 814
subst 801 596 786 815 605
intro 816
gen 817
mp 789 800 818
gen 819
mp 67 785 820
intro 821
* 6 285
+ 551 285
= 823 824
imp 61 825
all 826
* 285 0
+ 557 0
= 828 829
ind 61
* 6 0
= 832 1
+ 564 0
= 1 834
add0 557
law 836
refl 829
law 838
subst 835 829 557 837 839
subst 563 557 829 840 572
mul0 285
law 842
subst 833 0 829 841 843
mp 830 831 844
* 143 6
= 846 1
+ 58 6
* 143 5
+ 849 143
= 850 1
+ 60 6
+ 69 5
+ 853 143
= 854 1
+ 60 5
s 856
+ 853 17
s 858
= 859 1
+ 596 1
s 861
+ 598 5
s 863
= 864 1
+ 596 285
+ 598 6
= 867 292
refl 866
law 869
subst 868 596 551 608 870
= 1 867
addS 596 1
law 873
subst 872 866 862 874 870
subst 865 866 824 871 875
= 859 285
+ 853 1
+ 613 5
= 878 879
+ 585 5
+ 881 1
+ 738 5
= 882 883
all 884
spec 29 59 243
spec 885 1 886
spec 880 5 887
refl 857
law 889
subst 877 856 861 888 890
subst 860 862 824 876 891
addS 60 5
law 893
subst 855 857 824 892 894
= 850 297
refl 848
law 897
subst 896 58 60 243 898
subst 851 852 824 895 899
mulS 6 1
law 901
subst 847 848 824 900 902
intro 903
gen 904
mp 827 845 905
gen 906
mp 63 822 907
intro 908
* 51 285
= 910 285
imp 56 911
all 912
* 51 0
= 914 0
ind 56
mul0 51
law 917
mp 915 916 918
* 51 6
= 920 1
+ 55 51
+ 128 51
= 923 1
+ 55 0
s 925
+ 128 0
s 927
= 928 1
s 55
= 129 285
refl 930
law 932
subst 931 55 1 243 933
= 928 285
add0 55
law 936
refl 926
law 938
subst 935 925 55 937 939
subst 929 930 285 934 940
addS 55 0
law 942
subst 924 926 285 941 943
mulS 51 1
law 945
subst 921 922 285 944 946
intro 947
gen 948
mp 913 919 949
mp 57 909 950
intro 951
* 5 51
= 953 1
+ 557 1
+ 564 5
= 956 1
spec 3 1 243
= 956 13
refl 955
law 960
subst 959 557 0 569 961
subst 957 2 1 958 962
mulS 1 0
law 964
subst 954 955 1 963 965
gen 966
mp 54 952 967
intro 968
* 0 285
= 970 0
imp 49 971
all 972
* 0 0
= 974 0
ind 49
mul0 0
law 977
mp 975 976 978
* 0 6
= 980 1
+ 48 0
+ 793 0
= 983 1
add0 48
law 985
subst 984 48 0 243 986
mulS 0 1
law 988
subst 981 982 0 987 989
intro 990
gen 991
mp 973 979 992
mp 50 969 993
intro 994
= 89 25
= 88 17
imp 996 997
= 419 8
= 155 5
imp 999 1000
all 1001
spec 40 17 243
spec 1002 5 1003
spec 998 1 1004
= 482 1
+ 5 88
= 1007 1
spec 14 5 383
subst 1008 13 8 1009 243
= 89 763
spec 15 17 243
spec 1011 1 1012
subst 1006 42 8 1010 1013
mp 36 1005 1014
intro 1015
gen 1016
gen 1017
gen 1018
mp 47 995 1019
intro 1020
+ 17 285
= 1022 289
imp 1023 37
imp 38 1024
all 1025
= 290 293
= 5 1
imp 1027 1028
ind 38
= 17 1
= 309 1
subst 1032 293 1 390 243
subst 1031 290 1 1033 315
intro 1034
mp 1029 1030 1035
s 25
= 1037 9
inj 25 8
law 1039
s 482
= 1041 1
+ 88 6
= 1043 1
subst 1044 289 9 774 243
= 1 1043
addS 17 1
law 1047
refl 1022
law 1049
subst 1046 1022 1037 1048 1050
subst 1042 1022 9 1045 1051
mp 1038 1040 1052
mp 36 243 1053
intro 1054
intro 1055
gen 1056
mp 1026 1036 1057
gen 1058
gen 1059
mp 41 1021 1060
intro 1061
+ 88 18
= 1063 1
+ 644 5
= 1065 1
+ 499 1
+ 17 88
+ 1068 1
+ 17 89
= 1069 1070
spec 485 17 486
spec 1071 1 1072
= 1065 13
spec 1011 5 1012
refl 19
law 1076
subst 1074 18 499 1075 1077
subst 1066 1067 31 1073 1078
= 1 1065
+ 644 1
+ 88 25
= 1081 1082
= 456 430
all 1084
spec 23 17 243
spec 1085 5 1086
spec 1083 1 1087
subst 1080 19 20 1088 1077
subst 1064 19 31 1079 1089
gen 1090
gen 1091
gen 1092
mp 35 1062 1093
intro 1094
+ 17 13
+ 482 17
= 1 1097
spec 1085 1 1086
spec 484 5 1099
refl 26
law 1101
subst 1098 26 1096 1100 1102
= 1063 89
refl 20
law 1105
subst 1104 8 13 329 1106
subst 1064 1096 26 1103 1107
subst 1066 20 26 1108 1088
gen 1109
gen 1110
gen 1111
mp 30 1095 1112
intro 1113
+ 18 285
+ 17 289
= 1115 1116
imp 21 1117
all 1118
+ 8 0
+ 5 293
= 1120 1121
ind 21
+ 18 0
= 1124 1
= 18 25
= 1 290
refl 293
law 1128
subst 1127 293 1 390 1129
refl 8
law 1131
subst 1126 1 293 1130 1132
add0 8
law 1134
subst 1125 8 1121 1133 1135
mp 1122 1123 1136
+ 644 6
= 1138 1
s 19
s 1065
= 1141 1
s 20
s 1063
= 1144 1
+ 17 9
+ 88 723
= 1147 89
= 1 305
subst 1149 289 9 774 402
refl 1146
law 1151
subst 1148 9 289 1150 1152
= 1 1147
addS 17 8
law 1155
subst 1154 1146 1143 1156 1152
subst 1145 1146 1116 1153 1157
= 1141 285
refl 1140
law 1160
subst 1159 19 20 243 1161
subst 1142 1143 1116 1158 1162
addS 18 1
law 1164
subst 1139 1140 1116 1163 1165
intro 1166
gen 1167
mp 1119 1137 1168
gen 1169
gen 1170
mp 24 1114 1171
intro 1172
+ 285 5
= 289 1174
imp 14 1175
all 1176
= 293 2
ind 14
= 290 1
+ 0 5
= 1 1181
refl 2
law 1183
subst 1182 2 1 958 1184
subst 1180 1 2 1185 390
mp 1178 1179 1186
= 723 1
s 13
+ 6 17
= 1 1190
spec 11 1 243
spec 10 5 1192
refl 1174
law 1194
subst 1191 1174 1189 1193 1195
= 723 285
refl 9
law 1198
subst 1197 8 13 243 1199
subst 1188 1189 1174 1196 1200
subst 306 9 1174 1201 774
intro 1202
gen 1203
mp 1177 1187 1204
gen 1205
mp 16 1173 1206
intro 1207
+ 6 285
s 289
= 1209 1210
imp 10 1211
all 1212
+ 285 0
= 1214 387
ind 10
+ 6 0
= 1217 1
= 6 285
refl 285
law 1220
subst 1219 1 293 1130 1221
add0 285
law 1223
subst 1218 285 387 1222 1224
mp 1215 1216 1225
+ 143 6
= 1227 1
s 7
s 307
= 1230 1
s 9
s 723
= 1233 285
refl 1232
law 1235
subst 1234 9 289 1150 1236
= 1230 285
refl 1229
law 1239
subst 1238 7 9 243 1240
subst 1231 1232 1210 1237 1241
addS 6 1
law 1243
subst 1228 1229 1210 1242 1244
intro 1245
gen 1246
mp 1213 1226 1247
gen 1248
mp 12 1208 1249
intro 1250
+ 0 285
= 1252 285
imp 3 1253
all 1254
+ 0 0
= 1256 0
ind 3
add0 0
law 1259
mp 1257 1258 1260
+ 0 6
= 1262 1
s 2
s 1181
= 1265 285
refl 1264
law 1267
subst 1266 2 1 243 1268
addS 0 1
law 1270
subst 1263 1264 285 1269 1271
intro 1272
gen 1273
mp 1255 1261 1274
mp 4 1251 1275"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → (((((n1 = 0) → (0 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = 0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n2 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ (((n1 = 0) → (0 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = 0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = (n2 * n0))))))))))))) :=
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
