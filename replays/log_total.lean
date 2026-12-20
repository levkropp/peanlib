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
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n1
= 12 3
imp 13 10
s 4
+ 15 1
= 16 0
imp 17 6
all 18
imp 19 6
+ 4 1
v n2
= 21 22
imp 23 6
all 24
imp 25 6
* 4 12
s 27
= 16 28
imp 29 6
all 30
imp 31 6
* 1 28
+ 33 4
= 22 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 32 39
imp 40 6
s 22
+ 42 1
v n6
= 43 44
imp 45 6
all 46
imp 47 6
s 12
+ 49 1
* 42 0
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 1 52
+ 58 12
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n8
* 12 67
s 68
+ 69 1
s 42
* 71 0
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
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
s 0
+ 91 1
s 57
* 93 12
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 0
= 22 101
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
+ 12 1
= 121 0
imp 122 6
all 123
imp 124 6
* 12 57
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
imp 26 139
imp 20 140
imp 141 6
imp 14 142
imp 143 6
imp 144 6
imp 11 145
imp 146 6
imp 147 6
all 148
imp 149 6
all 150
all 151"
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
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 296 89
imp 473 89
all 1334
imp 1335 89
hyp
spec 198 1 1337
mp 192 1338 1337
imp 503 191
imp 505 191
imp 399 527
all 1342
all 1343
imp 1344 436
imp 1345 89
imp 1346 89
imp 232 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 571
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 499 1360
imp 495 1361
imp 1362 89
imp 1341 1363
imp 1364 89
imp 1365 89
imp 1340 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 252 1
= 1372 51
imp 1373 89
all 1374
imp 1375 89
imp 1376 191
= 217 252
imp 1378 89
all 1379
imp 1380 89
v n10
* 5 1382
s 1383
+ 1384 1
= 1385 258
imp 1386 89
all 1387
imp 1388 89
+ 263 1383
= 127 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 251 1397
imp 399 1398
all 1399
all 1400
imp 1401 436
imp 1402 89
imp 1403 89
imp 232 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 330 691
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 451 1417
imp 1418 89
imp 1419 89
imp 1412 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 387 1425
imp 1381 1426
imp 1427 89
imp 394 1428
imp 1429 89
imp 1430 89
imp 1377 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
= 1 17
refl 5
law 1438
subst 1437 5 193 1337 1439
= 1265 691
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1263 1445
imp 1446 89
imp 1447 89
imp 1412 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1259 1453
imp 1381 1454
imp 1455 89
imp 1255 1456
imp 1457 89
imp 1458 89
imp 1377 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
spec 1291 17 1337
imp 391 89
imp 1117 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
imp 1467 1471
spec 486 17 1337
spec 1472 51 1473
mp 1466 1474 1337
mp 383 1465 1475
spec 1464 1 1476
subst 1436 193 5 1440 1477
mp 1371 1337 1478
intro 1479
gen 1480
mp 196 1339 1481
intro 1482
dne 1483
mp 1336 1337 1484
intro 1485
spec 1334 0 1337
imp 391 297
imp 236 416
all 1489
all 1490
imp 1491 343
imp 1492 89
imp 1493 89
imp 232 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 863
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 308 1507
imp 383 1508
imp 1509 89
imp 299 1510
imp 1511 89
imp 1512 89
imp 1488 1513
imp 1514 89
= 1 5
refl 1
law 1517
subst 1516 1 0 1337 1518
spec 1328 5 1337
subst 1515 0 1 1519 1520
mp 376 1487 1521
intro 1522
mp 1336 1337 1523
intro 1524
mp 192 1486 1525
intro 1526
dne 1527
mp 1336 1337 1528
intro 1529
imp 391 1515
spec 1331 5 1337
spec 1531 1 1532
mp 296 1533 1337
mp 376 1487 1534
intro 1535
mp 1336 1337 1536
intro 1537
mp 1333 1530 1538
intro 1539
dne 1540
gen 1541
gen 1542
intro 1543
refl 0
law 1545
intro 1546
mp 298 1337 1547
mp 299 1337 1547
= 217 51
imp 1550 89
all 1551
imp 1552 89
spec 181 51 1337
imp 121 1253
imp 383 1555
imp 108 1253
imp 303 1557
all 1558
spec 125 216 1337
spec 1559 5 1560
spec 1556 51 1561
mp 303 1562 1337
mp 296 1563 1337
mp 1553 1554 1564
intro 1565
dne 1566
intro 1567
intro 1568
mp 370 1549 1569
intro 1570
mp 373 1548 1571
intro 1572
intro 1573
gen 1574
gen 1575
mp 1332 1544 1576
intro 1577
mp 1297 1337 1547
mp 1298 1337 1547
spec 181 0 1337
= 2 0
imp 1582 89
all 1583
imp 1584 89
imp 97 308
imp 1302 1586
imp 108 308
imp 387 1588
all 1589
spec 125 51 1337
spec 1590 0 1591
spec 1587 0 1592
mp 1302 1593 1337
spec 92 0 1337
mp 1585 1594 1595
mp 1302 1581 1596
intro 1597
dne 1598
intro 1599
intro 1600
mp 1322 1580 1601
intro 1602
mp 1325 1579 1603
intro 1604
gen 1605
mp 1329 1578 1606
intro 1607
s 6
= 1609 0
imp 1610 191
= 304 256
imp 1612 89
all 1613
imp 1614 89
= 8 1264
imp 1616 89
all 1617
imp 1618 89
s 1264
+ 1620 1
= 1621 452
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 447 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1615 1634
imp 383 1635
imp 1636 89
imp 1611 1637
imp 1638 89
imp 1639 89
imp 392 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1289 1645
all 1646
imp 296 191
= 51 0
imp 1649 191
= 304 51
imp 1651 89
all 1652
imp 1653 89
= 217 355
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1296 1659
imp 1660 89
imp 1661 89
imp 831 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1654 1667
imp 303 1668
imp 1669 89
imp 1650 1670
imp 1671 89
imp 1672 89
imp 1648 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
ind 1289
imp 1649 297
= 217 1307
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1296 1685
imp 1686 89
imp 1687 89
imp 720 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1654 1693
imp 1253 1694
imp 1695 89
imp 1680 1696
imp 1697 89
imp 1698 89
imp 1297 1699
imp 1700 89
spec 1676 0 1337
spec 378 1 1337
spec 377 51 1703
mp 1253 1704 1337
mp 1701 1702 1705
intro 1706
mp 1678 1679 1707
= 256 0
imp 1709 191
= 304 1264
imp 1711 89
all 1712
imp 1713 89
= 8 756
imp 1715 89
all 1716
imp 1717 89
s 756
+ 1719 1
= 1720 253
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
imp 1727 89
imp 1355 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1714 1733
imp 495 1734
imp 1735 89
imp 1710 1736
imp 1737 89
imp 1738 89
imp 1340 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
= 304 329
imp 1745 89
all 1746
imp 1747 89
= 168 0
imp 1749 191
= 8 420
imp 1751 89
all 1752
imp 1753 89
+ 756 1
= 1755 253
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
imp 1762 89
imp 1355 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1748 1768
imp 495 1769
imp 1770 89
imp 1750 1771
imp 1772 89
imp 1773 89
imp 1340 1774
imp 1775 89
imp 1776 1768
imp 1748 1777
imp 495 1778
imp 1433 1425
imp 387 1780
imp 1381 1781
all 1782
spec 478 17 1337
spec 1783 6 1784
spec 1779 1 1785
mp 383 1786 1337
spec 483 5 1337
mp 1259 1787 1788
mp 1286 1789 1337
= 1264 0
imp 1791 191
= 304 756
imp 1793 89
all 1794
imp 1795 89
s 531
= 8 1797
imp 1798 89
all 1799
imp 1800 89
s 1797
+ 1802 1
= 1803 691
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
imp 1810 89
imp 1412 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1796 1816
imp 1381 1817
imp 1818 89
imp 1792 1819
imp 1820 89
imp 1821 89
imp 1377 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 503 1254
imp 1709 1254
s 309
= 169 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 527
all 1835
all 1836
* 1797 5
s 1838
= 330 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 112
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1852 89
imp 1837 1853
imp 1854 89
imp 1855 89
imp 232 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 1728
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1714 1869
imp 495 1870
imp 1871 89
imp 1829 1872
imp 1873 89
imp 1874 89
imp 1828 1875
imp 1876 89
spec 1825 6 1337
imp 1376 1749
imp 191 1749
s 400
= 169 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 1398
all 1886
all 1887
s 748
* 1889 5
s 1890
= 330 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 112
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 89
imp 1888 1905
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
= 169 691
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 204 1921
imp 1922 89
imp 1923 89
imp 1916 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 308 1929
imp 1381 1930
imp 1931 89
imp 1880 1932
imp 1933 89
imp 1934 89
imp 1879 1935
imp 1936 89
+ 452 1
= 1938 1264
imp 1939 89
all 1940
imp 1941 89
* 17 252
+ 1943 1
= 1944 5
imp 1945 89
all 1946
imp 1947 89
= 8 1943
imp 1949 89
all 1950
imp 1951 89
= 452 1
imp 1952 1953
imp 1948 1954
spec 214 798 1337
spec 1955 256 1956
= 1720 5
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1962 1718
spec 490 256 1337
spec 1963 798 1964
mp 1626 1965 1337
mp 1942 1957 1966
mp 1269 1967 1337
imp 752 416
all 1969
all 1970
* 112 395
s 1972
+ 1973 1
= 1974 758
imp 1975 89
all 1976
imp 1977 89
+ 763 1972
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 89
imp 1971 1987
imp 1988 89
imp 1989 89
imp 232 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1864 1937
imp 1381 1999
= 217 395
imp 2001 89
all 2002
imp 2003 89
+ 395 1
= 2005 51
imp 2006 89
all 2007
imp 2008 89
imp 2009 393
v n11
* 5 2011
s 2012
+ 2013 1
= 2014 258
imp 2015 89
all 2016
imp 2017 89
+ 263 2012
= 127 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 251 2026
imp 510 2027
all 2028
all 2029
imp 2030 547
imp 2031 89
imp 2032 89
imp 232 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 169 310
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 204 2046
imp 2047 89
imp 2048 89
imp 2041 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 308 2054
imp 2004 2055
imp 2056 89
imp 855 2057
imp 2058 89
imp 2059 89
imp 2010 2060
imp 2061 89
imp 1412 2062
imp 2004 2063
all 2064
spec 880 112 1337
spec 2065 6 2066
spec 2000 798 2067
mp 495 2068 1337
* 112 309
s 2070
+ 2071 1
= 2072 1839
imp 2073 89
all 2074
imp 2075 89
+ 1844 2070
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 1837 2085
imp 2086 89
imp 2087 89
imp 232 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 558 2096
imp 752 1398
all 2098
all 2099
* 112 400
s 2101
+ 2102 1
= 2103 758
imp 2104 89
all 2105
imp 2106 89
+ 763 2101
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2115 89
imp 2100 2116
imp 2117 89
imp 2118 89
imp 232 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1412 2127
all 2128
spec 1248 112 1337
spec 2129 5 2130
spec 2097 1 2131
mp 447 2132 1337
mp 1998 2069 2133
subst 1937 798 256 1968 2134
mp 1877 1878 2135
intro 2136
mp 1827 1337 2137
intro 2138
imp 1709 393
imp 558 1728
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1714 2145
imp 495 2146
imp 2147 89
imp 2140 2148
imp 2149 89
imp 2150 89
imp 504 2151
imp 2152 89
spec 1825 5 1337
imp 1376 505
imp 1791 505
= 169 400
imp 2157 89
all 2158
imp 2159 89
imp 2160 1398
all 2161
all 2162
* 748 5
s 2164
= 330 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 112
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
imp 2178 89
imp 2163 2179
imp 2180 89
imp 2181 89
imp 232 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 1811
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 1796 2195
imp 1381 2196
imp 2197 89
imp 2156 2198
imp 2199 89
imp 2200 89
imp 2155 2201
imp 2202 89
imp 1724 2203
imp 1718 2204
imp 558 2205
imp 1796 2206
imp 1381 2207
= 304 1797
imp 2209 89
all 2210
imp 2211 89
= 756 0
imp 2213 393
= 8 1889
imp 2215 89
all 2216
imp 2217 89
s 1889
+ 2219 1
= 2220 310
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
imp 2227 89
imp 2041 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2212 2233
imp 2004 2234
imp 2235 89
imp 2214 2236
imp 2237 89
imp 2238 89
imp 2010 2239
imp 2240 89
imp 1807 2241
imp 1801 2242
imp 1412 2243
imp 2212 2244
imp 2004 2245
all 2246
= 217 309
imp 2248 89
all 2249
imp 2250 89
imp 399 2027
all 2252
all 2253
imp 2254 436
imp 2255 89
imp 2256 89
imp 232 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
= 330 310
imp 2266 89
all 2267
imp 2268 89
+ 309 1
= 2270 51
imp 2271 89
all 2272
imp 2273 89
imp 2274 393
v n12
* 5 2276
s 2277
+ 2278 1
= 2279 258
imp 2280 89
all 2281
imp 2282 89
+ 263 2277
= 127 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 251 2291
imp 510 2292
all 2293
all 2294
imp 2295 547
imp 2296 89
imp 2297 89
imp 232 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 563 401
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 562 2311
imp 2312 89
imp 2313 89
imp 2306 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 499 2319
imp 2251 2320
imp 2321 89
imp 506 2322
imp 2323 89
imp 2324 89
imp 2275 2325
imp 2326 89
imp 2269 2327
imp 451 2328
imp 2265 2329
imp 499 2330
imp 2251 2331
all 2332
all 2333
spec 592 112 1337
spec 2334 256 2335
spec 2247 5 2336
spec 2208 1 2337
mp 495 2338 1337
spec 483 168 1337
mp 1714 2339 2340
mp 447 2341 1337
= 330 1264
imp 2343 89
all 2344
imp 2345 89
= 25 420
imp 2347 89
all 2348
imp 2349 89
= 563 5
imp 2351 89
all 2352
imp 2353 89
imp 2354 108
imp 2350 2355
spec 125 1 1337
spec 124 168 2357
spec 2356 256 2358
mp 1263 2359 1337
spec 102 168 1337
mp 2346 2360 2361
mp 1619 2342 2362
mp 1625 2363 1337
mp 2153 2154 2364
intro 2365
mp 1827 1337 2366
intro 2367
mp 1626 2139 2368
intro 2369
dne 2370
intro 2371
mp 1269 1337 1337
intro 2373
intro 2374
mp 1271 1337 2375
intro 2376
dne 2377
mp 1269 2372 2378
intro 2379
mp 1263 1337 1337
intro 2381
intro 2382
mp 1271 1337 2383
intro 2384
dne 2385
mp 1263 2380 2386
intro 2387
mp 1272 1337 1337
intro 2389
intro 2390
mp 1274 1337 2391
intro 2392
dne 2393
mp 1272 2388 2394
intro 2395
mp 447 1337 1337
intro 2397
intro 2398
mp 1274 1337 2399
intro 2400
dne 2401
mp 447 2396 2402
intro 2403
mp 1275 2404 1337
mp 1827 1337 2405
intro 2406
gen 2407
mp 1277 1790 2408
intro 2409
dne 2410
mp 1744 1337 2411
intro 2412
gen 2413
mp 1288 1337 2414
intro 2415
dne 2416
intro 2417
gen 2418
mp 1647 1708 2419
intro 2420
gen 2421
mp 1292 1608 2422
intro 2423
imp 1834 416
all 2425
all 2426
* 127 395
s 2428
+ 2429 1
= 2430 1839
imp 2431 89
all 2432
imp 2433 89
+ 1844 2428
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 2442 89
imp 2427 2443
imp 2444 89
imp 2445 89
imp 232 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 1885 527
all 2455
all 2456
* 252 309
s 2458
+ 2459 1
= 2460 1891
imp 2461 89
all 2462
imp 2463 89
+ 1896 2458
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2472 89
imp 2457 2473
imp 2474 89
imp 2475 89
imp 232 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 7 958
imp 2485 89
all 2486
imp 2487 89
* 1 958
+ 2489 5
= 395 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 251
imp 1885 2498
all 2499
all 2500
imp 2501 89
imp 2472 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
s 1830
* 2510 5
s 2511
= 330 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 112
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
s 511
= 169 2526
imp 2527 89
all 2528
imp 2529 89
imp 1084 251
imp 2530 2531
all 2532
all 2533
imp 2534 89
imp 2525 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
* 17 127
= 511 1154
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 1152 2549
imp 2550 89
imp 2551 251
imp 399 2552
all 2553
all 2554
imp 2555 89
imp 435 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
all 2564
all 2565
spec 1177 5 1337
spec 2566 1 2567
spec 1175 329 2568
spec 2543 2544 2569
imp 2530 1398
all 2571
all 2572
* 395 400
s 2574
+ 2575 1
= 2576 2512
imp 2577 89
all 2578
imp 2579 89
+ 2517 2574
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 2573 2589
imp 2590 89
imp 2591 89
imp 232 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
s 1382
= 169 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 2027
all 2606
all 2607
* 309 511
s 2609
+ 2610 1
s 1881
* 2612 5
s 2613
= 2611 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 2609
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 89
imp 2608 2628
imp 2629 89
imp 2630 89
imp 232 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
= 112 225
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 223 2644
imp 2645 89
= 252 244
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 242 2651
imp 2652 89
= 252 1390
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 1389 2658
imp 2659 89
imp 2653 2660
imp 2530 2661
all 2662
all 2663
= 112 2581
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2580 2669
imp 2670 89
imp 2671 89
imp 2664 2672
imp 2673 89
imp 2674 89
imp 2646 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
spec 2637 5 1337
spec 2678 1 1337
* 51 112
s 2683
= 217 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 51
= 127 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
= 304 748
imp 2698 89
all 2699
imp 2700 89
= 304 1830
imp 2702 89
all 2703
imp 2704 89
* 51 127
s 2706
= 7 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 5
= 252 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
* 51 17
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 112 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2720 2735
imp 2705 2736
spec 2500 0 1337
spec 2737 51 2738
spec 483 252 1337
mp 2701 2739 2740
mp 2697 2741 1337
mp 232 1337 2742
= 5 309
imp 2744 89
* 256 252
s 2746
= 514 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 512
= 395 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
+ 256 1
= 2761 1881
imp 2762 89
all 2763
imp 2764 89
= 1265 2526
imp 2766 89
all 2767
imp 2768 89
* 1264 395
s 2770
= 7 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 5
= 309 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
* 1264 127
s 2785
= 7 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 5
= 252 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2784 2799
imp 2769 2800
* 1 400
imp 1161 2497
imp 2605 2803
all 2804
spec 2805 6 1337
spec 2801 2802 2806
= 330 5
imp 2808 89
all 2809
imp 2810 89
= 1265 6
imp 2812 89
all 2813
imp 2814 89
imp 2811 2815
spec 175 6 1337
spec 2816 309 2817
mp 2160 2818 1337
mp 2765 2807 2819
= 330 511
imp 2821 89
all 2822
imp 2823 89
* 329 395
s 2825
= 7 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 5
= 309 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
= 1385 2771
imp 2840 89
all 2841
imp 2842 89
+ 2776 1383
= 309 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 2839 2851
imp 2824 2852
= 169 1382
imp 2854 89
all 2855
imp 2856 89
* 256 309
s 2858
= 2014 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 2012
= 400 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 1161 2872
imp 2857 2873
all 2874
spec 2875 5 1337
spec 2853 1 2876
mp 2160 2877 1337
all 2805
s 2011
= 169 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 1194
all 2885
all 2886
= 330 2526
imp 2888 89
all 2889
imp 2890 89
imp 683 2839
imp 2891 2892
imp 2887 2893
s 2276
= 169 2895
imp 2896 89
all 2897
imp 2898 89
* 168 511
s 2900
= 7 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 5
= 1382 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 1161
imp 2899 2915
all 2916
all 2917
imp 2497 1161
imp 2605 2919
imp 2918 2920
all 2921
* 168 1382
s 2923
= 7 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 5
= 2011 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 1193
imp 1069 2938
all 2939
all 2940
imp 1084 1193
imp 1201 2942
imp 2941 2943
all 2944
all 2945
* 168 2011
s 2947
= 7 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 5
= 2276 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
= 1382 1077
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 1075 2966
imp 2967 89
imp 2961 2968
imp 1069 2969
all 2970
all 2971
= 400 1125
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 1123 2977
imp 2978 89
imp 2979 2914
imp 1201 2980
imp 2972 2981
all 2982
all 2983
all 2984
* 168 2276
s 2986
= 7 2987
imp 2988 89
all 2989
imp 2990 89
v n13
* 1 2987
+ 2993 5
= 2992 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2991 2999
imp 3000 89
imp 3001 1084
imp 1069 3002
all 3003
all 3004
imp 1208 2937
imp 1201 3006
imp 3005 3007
all 3008
all 3009
all 3010
all 3011
v n14
= 3013 1186
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 1184 3018
imp 3019 89
imp 3020 1084
imp 1069 3021
all 3022
all 3023
= 2276 1077
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 1075 3029
imp 3030 89
imp 1208 3031
imp 1201 3032
imp 3024 3033
all 3034
all 3035
all 3036
all 3037
all 3038
spec 1217 252 1337
spec 3039 127 3040
spec 3012 112 3041
spec 2985 17 3042
spec 2946 1830 3043
spec 2922 5 3044
spec 2894 1 3045
mp 2879 3046 1337
mp 1885 3047 1337
mp 251 3048 1337
mp 2497 2878 3049
mp 2760 2820 3050
intro 3051
= 25 400
imp 3053 89
all 3054
imp 3055 89
= 17 1
imp 3057 89
imp 3058 2811
imp 121 3059
spec 210 5 1337
spec 3060 309 3061
= 330 6
imp 3063 89
all 3064
imp 3065 89
imp 3066 121
spec 896 5 1337
spec 3067 309 3068
mp 1885 3069 1337
mp 3056 3062 3070
mp 2745 3071 1337
mp 2160 3052 3072
mp 526 1337 3073
intro 3074
* 17 1382
s 3076
+ 3077 1
* 1609 127
s 3079
= 3078 3080
imp 3081 89
all 3082
imp 3083 89
* 1 3080
+ 3085 3076
= 252 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3084 3091
imp 3092 89
subst 1437 5 309 1337 1439
s 2526
* 3095 127
s 3096
= 1385 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 1383
= 252 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
* 1881 112
s 3111
= 7 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 5
= 127 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
+ 1830 1
= 3126 3112
imp 3127 89
all 3128
imp 3129 89
+ 3117 309
= 127 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
+ 1881 1
* 2526 127
s 3140
= 3139 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 400
= 252 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
= 7 3141
imp 3155 89
all 3156
imp 3157 89
+ 3146 5
= 252 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
= 309 1
imp 3166 3167
imp 3154 3168
* 2601 252
s 3170
= 169 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 17
= 395 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
= 7 3171
imp 3185 89
all 3186
imp 3187 89
+ 3176 5
= 395 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 104
imp 3184 3197
all 3198
= 169 2826
imp 3200 89
all 3201
imp 3202 89
+ 2831 17
= 309 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 2839 104
imp 3211 3212
all 3213
all 3214
= 400 664
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 662 3220
imp 3221 89
= 400 676
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 675 3227
imp 3228 89
imp 3229 104
imp 3222 3230
all 3231
all 3232
all 3233
spec 689 112 1337
spec 3234 17 3235
spec 3215 309 3236
spec 3199 395 3237
spec 3169 1 3238
* 1881 252
s 3240
= 3126 3241
imp 3242 89
all 3243
imp 3244 89
* 1 3241
+ 3246 309
= 395 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3245 3252
imp 3253 89
= 3139 1881
imp 3255 89
all 3256
imp 3257 89
+ 2526 1
= 3259 2526
imp 3260 89
all 3261
imp 3262 89
* 2526 395
s 3264
= 7 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 5
= 309 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 3166
imp 3263 3279
spec 2805 309 1337
spec 3280 395 3281
spec 92 1830 1337
mp 3258 3282 3283
mp 3254 3284 1337
mp 3138 3239 3285
= 169 1002
imp 3287 89
all 3288
imp 3289 89
* 1 1002
+ 3291 17
= 252 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
subst 3299 5 309 1337 1337
mp 3125 3286 3300
subst 3110 395 1 3301 1337
subst 3093 309 5 3094 3302
mp 526 1337 3303
intro 3304
mp 2745 3075 3305
intro 3306
dne 3307
intro 3308
intro 3309
gen 3310
gen 3311
mp 2457 1337 3312
mp 2472 3313 1337
intro 3314
mp 2475 2743 3315
intro 3316
mp 2478 2682 3317
intro 3318
mp 2680 2681 3319
intro 3320
intro 3321
mp 2501 1337 1337
intro 3323
intro 3324
mp 2503 1337 3325
intro 3326
dne 3327
mp 2501 3322 3328
intro 3329
mp 2472 1337 1337
intro 3331
intro 3332
mp 2503 1337 3333
intro 3334
dne 3335
mp 2472 3330 3336
intro 3337
mp 2504 3338 1337
mp 2639 1337 3339
intro 3340
gen 3341
mp 2506 1337 3342
intro 3343
dne 3344
mp 2600 1337 3345
intro 3346
gen 3347
mp 2509 2570 3348
intro 3349
dne 3350
intro 3351
mp 435 1337 1337
intro 3353
intro 3354
mp 821 1337 3355
intro 3356
dne 3357
mp 435 3352 3358
intro 3359
mp 820 1337 1337
intro 3361
intro 3362
mp 821 1337 3363
intro 3364
dne 3365
mp 820 3360 3366
intro 3367
mp 822 1337 1337
intro 3369
intro 3370
mp 824 1337 3371
intro 3372
dne 3373
mp 822 3368 3374
intro 3375
mp 232 1337 1337
intro 3377
intro 3378
mp 824 1337 3379
intro 3380
dne 3381
mp 232 3376 3382
intro 3383
mp 825 3384 1337
mp 2484 1337 3385
intro 3386
gen 3387
mp 827 1337 3388
intro 3389
dne 3390
mp 2454 1337 3391
intro 3392
gen 3393
mp 830 1337 3394
intro 3395
dne 3396
intro 3397
gen 3398
gen 3399
gen 3400
mp 1249 2424 3401
intro 3402
* 329 309
s 3404
= 7 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 5
= 400 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
all 3419
imp 1193 89
all 3421
imp 3422 89
= 1382 244
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 242 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
all 3433
spec 746 395 1337
spec 3434 252 3435
spec 3423 5 3436
= 169 3405
imp 3438 89
all 3439
imp 3440 89
+ 3410 17
= 400 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
* 420 400
s 3450
= 7 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 5
= 511 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
= 169 961
imp 3465 89
all 3466
imp 3467 89
* 1 961
+ 3469 17
= 395 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
= 7 961
imp 3478 89
all 3479
imp 3480 89
+ 3469 5
= 395 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
* 420 395
s 3490
= 169 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 17
= 309 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
= 7 3491
imp 3505 89
all 3506
imp 3507 89
+ 3496 5
= 309 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3508 3514
imp 3515 89
imp 3516 104
imp 3504 3517
* 531 309
s 3519
= 169 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 17
= 400 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
= 7 3520
imp 3534 89
all 3535
imp 3536 89
+ 3525 5
= 400 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 104
imp 3533 3546
all 3547
* 329 400
s 3549
= 169 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 17
= 511 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
= 7 3550
imp 3564 89
all 3565
imp 3566 89
+ 3555 5
= 511 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3575 104
imp 3563 3576
all 3577
all 3578
= 1382 664
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 662 3584
imp 3585 89
= 1382 676
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 675 3591
imp 3592 89
imp 3593 104
imp 3586 3594
all 3595
all 3596
all 3597
spec 689 252 1337
spec 3598 127 3599
spec 3579 17 3600
spec 3548 1 3601
spec 3518 5 3602
= 330 127
imp 3604 89
all 3605
imp 3606 89
= 563 252
imp 3608 89
all 3609
imp 3610 89
imp 3464 3516
imp 3611 3612
imp 399 2915
all 3614
spec 3615 17 1337
spec 3613 1 3616
mp 3607 3617 1337
mp 3418 3618 1337
mp 3489 3603 3619
mp 3477 3620 1337
subst 3464 1 5 3621 1337
mp 3449 1337 3622
intro 3623
gen 3624
mp 3420 3437 3625
intro 3626
dne 3627
intro 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
gen 3635
gen 3636
gen 3637
mp 1218 3403 3638
intro 3639
imp 562 908
imp 308 3641
all 3642
+ 252 17
+ 3644 1
= 3645 5
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 308 3653
imp 3654 89
imp 3655 89
all 3656
+ 395 112
+ 3658 1
= 3659 5
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 911 3664
imp 3665 89
imp 3666 89
imp 308 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
spec 921 113 1337
spec 3672 5 3673
= 563 533
imp 3675 89
all 3676
imp 3677 89
+ 538 127
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 1193 251
imp 510 3687
all 3688
all 3689
imp 3690 89
imp 3686 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 1161 1132
imp 399 3700
all 3701
all 3702
imp 3703 89
all 3704
= 1372 5
imp 3706 89
all 3707
imp 3708 89
= 8 252
imp 3710 89
all 3711
imp 3712 89
imp 3713 908
imp 308 3714
all 3715
= 2005 5
imp 3717 89
all 3718
imp 3719 89
imp 1193 1132
imp 510 3721
all 3722
all 3723
imp 3724 89
all 3725
imp 3726 89
imp 3720 3727
imp 3716 3728
imp 308 3729
= 2270 5
imp 3731 89
all 3732
imp 3733 89
imp 2914 1132
imp 1069 3735
all 3736
all 3737
imp 3738 89
all 3739
imp 3740 89
imp 3734 3741
imp 911 3742
imp 308 3743
all 3744
+ 400 1
= 3746 5
imp 3747 89
all 3748
imp 3749 89
= 2011 1077
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 1075 3755
imp 3756 89
imp 3757 1132
imp 1069 3758
all 3759
all 3760
imp 3761 89
all 3762
imp 3763 89
imp 3750 3764
imp 911 3765
imp 308 3766
all 3767
all 3768
spec 1145 127 1337
spec 3769 112 3770
spec 3745 17 3771
spec 3730 1 3772
mp 308 3773 1337
mp 3643 3774 1337
= 1372 3644
imp 3776 89
all 3777
imp 3778 89
= 2005 3658
imp 3780 89
all 3781
imp 3782 89
imp 3663 3720
imp 3783 3784
= 2270 17
imp 3786 89
all 3787
imp 3788 89
imp 108 3734
imp 3789 3790
all 3791
+ 127 5
spec 125 127 1337
spec 3792 3793 3794
spec 3785 1 3795
= 3793 3793
spec 3777 5 1337
refl 3793
law 3799
mp 3797 3798 3800
intro 3801
mp 3779 3796 3802
mp 3649 3803 1337
mp 3709 3775 3804
+ 531 1
= 3806 2165
imp 3807 89
all 3808
imp 3809 89
+ 2170 252
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
imp 2914 251
imp 2160 3819
all 3820
all 3821
imp 3822 89
imp 3818 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 531 112
s 3832
= 563 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 127
= 5 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
= 127 2490
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 2488 3851
imp 3852 89
= 112 2490
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 2488 3858
imp 3859 89
imp 3853 3860
imp 510 3861
all 3862
all 3863
imp 3864 89
imp 3846 3865
imp 3866 89
imp 3867 89
all 3868
imp 3713 993
imp 308 3870
all 3871
= 8 395
imp 3873 89
all 3874
imp 3875 89
imp 3876 1055
imp 308 3877
all 3878
* 748 127
s 3880
= 169 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 17
= 5 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
= 252 1077
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 1075 3899
imp 3900 89
imp 3901 1091
imp 2160 3902
all 3903
all 3904
imp 3905 89
imp 3894 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 451 3911
imp 3879 3912
imp 499 3913
imp 451 949
imp 308 3915
all 3916
= 5 3470
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3468 3922
imp 3923 89
= 395 1154
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 1152 3929
imp 3930 89
= 112 1154
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 1152 3936
imp 3937 89
imp 3931 3938
imp 1069 3939
all 3940
all 3941
imp 3942 89
imp 3924 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 562 3948
imp 3917 3949
imp 945 3950
all 3951
spec 1107 1 1337
spec 1106 5 3953
spec 3952 112 3954
spec 3914 17 3955
mp 387 3956 1337
mp 3872 3957 1337
= 3659 17
imp 3959 89
all 3960
imp 3961 89
= 113 3658
imp 3963 89
all 3964
imp 3965 89
+ 309 127
= 128 3967
imp 3968 89
all 3969
imp 3970 89
+ 3967 1
= 3972 5
imp 3973 89
all 3974
imp 3975 89
imp 3976 1117
imp 3971 3977
= 1372 17
imp 3979 89
all 3980
imp 3981 89
imp 108 3709
imp 3982 3983
all 3984
spec 125 17 1337
spec 3985 3644 3986
spec 3978 5 3987
+ 17 252
= 3989 3644
spec 3964 252 1337
+ 1 112
= 113 3992
spec 15 17 1337
spec 3993 252 3994
mp 3990 3991 3995
intro 3996
mp 3966 3988 3997
mp 3962 3998 1337
mp 117 3958 3999
+ 748 1
* 1830 5
s 4002
= 4001 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 395
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
= 169 511
imp 4017 89
all 4018
imp 4019 89
imp 2937 251
imp 4020 4021
all 4022
all 4023
imp 4024 89
imp 4016 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
spec 4031 1 1337
imp 1193 3860
imp 510 4035
all 4036
all 4037
imp 4038 89
imp 3846 4039
imp 4040 89
spec 3826 17 1337
mp 3846 1337 1337
= 330 400
imp 4044 89
all 4045
imp 4046 89
= 252 2832
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 2830 4052
imp 4053 89
= 127 2832
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 2830 4059
imp 4060 89
imp 4054 4061
imp 4047 4062
= 252 1154
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 1152 4068
imp 4069 89
imp 3931 4070
imp 4020 4071
all 4072
spec 4073 5 1337
spec 4063 1 4074
mp 510 4075 1337
* 329 511
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 1382 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 4054
imp 4047 4092
imp 2937 3931
imp 4020 4094
all 4095
spec 4096 5 1337
spec 4093 1 4097
mp 510 4098 1337
mp 1193 4099 1337
mp 3853 4076 4100
intro 4101
intro 4102
gen 4103
gen 4104
mp 4038 4043 4105
intro 4106
mp 4041 4042 4107
intro 4108
mp 3828 4034 4109
intro 4110
intro 4111
mp 3864 1337 1337
intro 4113
intro 4114
mp 3866 1337 4115
intro 4116
dne 4117
mp 3864 4112 4118
intro 4119
intro 4043
intro 4121
mp 3866 1337 4122
intro 4123
dne 4124
mp 3846 4120 4125
intro 4126
mp 3867 4127 1337
mp 4033 1337 4128
intro 4129
gen 4130
mp 3869 4000 4131
intro 4132
dne 4133
mp 3831 1337 4134
intro 4135
gen 4136
mp 3705 3805 4137
intro 4138
dne 4139
intro 4140
mp 3649 1337 1337
intro 4142
intro 4143
mp 3651 1337 4144
intro 4145
dne 4146
mp 3649 4141 4147
intro 4148
mp 3643 1337 1337
intro 4150
intro 4151
mp 3651 1337 4152
intro 4153
dne 4154
mp 3643 4149 4155
intro 4156
mp 3652 1337 1337
intro 4158
intro 4159
mp 3654 1337 4160
intro 4161
dne 4162
mp 3652 4157 4163
intro 4164
mp 308 1337 1337
intro 4166
intro 4167
mp 3654 1337 4168
intro 4169
dne 4170
mp 308 4165 4171
intro 4172
mp 3655 4173 1337
mp 3699 1337 4174
intro 4175
gen 4176
mp 3657 3674 4177
intro 4178
dne 4179
gen 4180
gen 4181
gen 4182
gen 4183
mp 1178 3640 4184
intro 4185
= 169 127
imp 4187 89
all 4188
imp 4189 89
imp 1161 3860
imp 4190 4191
all 4192
all 4193
imp 4194 89
all 4195
imp 4196 89
imp 451 4197
all 4198
= 25 17
imp 4200 89
all 4201
imp 4202 89
spec 4198 5 1337
spec 92 5 1337
mp 4203 4204 4205
intro 4206
= 169 420
imp 4208 89
all 4209
imp 4210 89
imp 4211 4191
all 4212
all 4213
imp 4214 89
all 4215
imp 4216 89
imp 1000 4217
imp 4198 4218
all 4219
= 2 17
imp 4221 89
all 4222
imp 4223 89
imp 236 1133
all 4225
all 4226
imp 4227 89
all 4228
imp 4229 89
imp 4224 4230
ind 4198
= 0 244
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 242 4237
imp 4238 89
imp 2497 4239
imp 236 4240
all 4241
all 4242
spec 4228 0 1337
= 169 17
imp 4245 89
all 4246
imp 4247 89
spec 181 5 1337
= 330 0
imp 4250 89
all 4251
imp 4252 89
imp 97 2811
imp 4253 4254
= 563 17
imp 4256 89
all 4257
imp 4258 89
imp 108 2354
imp 4259 4260
all 4261
spec 125 6 1337
spec 4262 0 4263
spec 4255 5 4264
mp 236 4265 1337
spec 97 5 1337
mp 4224 4266 4267
mp 4248 4249 4268
intro 4269
dne 4270
intro 4271
intro 4272
gen 4273
gen 4274
mp 4243 4244 4275
intro 4276
intro 4277
mp 4231 4232 4278
mp 451 1337 1337
= 169 531
imp 4281 89
all 4282
imp 4283 89
imp 1193 1091
imp 4284 4285
all 4286
all 4287
imp 4288 89
all 4289
imp 4290 89
imp 2839 89
all 4292
imp 1161 89
all 4294
imp 4295 89
= 511 244
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 242 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
all 4306
spec 746 252 1337
spec 4307 127 4308
spec 4296 5 4309
imp 2914 3938
imp 752 4311
all 4312
all 4313
imp 4314 89
all 4315
imp 4316 89
* 420 252
s 4318
= 169 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 17
= 5 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4070 3938
imp 399 4333
all 4334
all 4335
imp 4336 89
imp 4332 4337
imp 4338 89
imp 4339 89
all 4340
= 304 252
imp 4342 89
all 4343
imp 4344 89
= 59 395
imp 4346 89
all 4347
imp 4348 89
imp 3713 4349
imp 308 4350
all 4351
* 531 395
s 4353
= 169 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 17
= 5 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
= 395 1186
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 1184 4372
imp 4373 89
= 112 1186
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 1184 4379
imp 4380 89
imp 4374 4381
imp 510 4382
all 4383
all 4384
imp 4385 89
imp 4367 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 3713 4391
imp 4352 4392
imp 4345 4393
= 304 395
imp 4395 89
all 4396
imp 4397 89
= 59 309
imp 4399 89
all 4400
imp 4401 89
imp 451 4402
imp 308 4403
all 4404
= 5 3442
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 3441 4410
imp 4411 89
= 309 2907
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 2905 4417
imp 4418 89
= 112 2907
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 2905 4424
imp 4425 89
imp 4419 4426
imp 1069 4427
all 4428
all 4429
imp 4430 89
imp 4412 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 3876 4436
imp 4405 4437
imp 4398 4438
all 4439
= 400 1077
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 1075 4445
imp 4446 89
imp 4447 1091
imp 1069 4448
all 4449
all 4450
imp 4451 89
imp 1065 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 451 4457
imp 1058 4458
imp 499 4459
all 4460
all 4461
spec 1107 5 1337
spec 4462 112 4463
spec 4440 17 4464
spec 4394 1 4465
mp 945 4466 1337
= 8 309
imp 4468 89
all 4469
imp 4470 89
imp 4471 4349
imp 308 4472
spec 4473 1 1337
mp 308 4474 1337
= 128 395
imp 4476 89
all 4477
imp 4478 89
= 25 252
imp 4480 89
all 4481
imp 4482 89
imp 3709 108
imp 4483 4484
spec 124 112 2357
spec 4485 252 4486
mp 562 4487 1337
mp 4479 4488 1337
mp 3876 4475 4489
intro 4490
intro 4491
gen 4492
mp 952 4467 4493
= 2270 127
imp 4495 89
all 4496
imp 4497 89
imp 3750 108
imp 3056 4499
spec 124 395 2357
spec 4500 112 4501
* 420 309
s 4503
= 7 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 5
= 400 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
= 8 400
imp 4518 89
all 4519
imp 4520 89
imp 4517 4521
= 8 511
imp 4523 89
all 4524
imp 4525 89
imp 1193 4526
all 4527
= 8 1382
imp 4529 89
all 4530
imp 4531 89
imp 3430 4532
all 4533
all 4534
spec 1112 395 1337
spec 4535 252 4536
spec 4528 17 4537
spec 4522 1 4538
mp 2839 4539 1337
mp 4471 4502 4540
mp 4498 4541 1337
mp 562 4494 4542
imp 2937 4381
imp 1834 4544
all 4545
all 4546
imp 4547 89
all 4548
imp 4549 89
spec 4548 1 1337
= 5 252
imp 4552 89
= 330 309
imp 4554 89
all 4555
imp 4556 89
= 395 3568
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 3567 4562
imp 4563 89
= 127 3568
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 3567 4569
imp 4570 89
imp 4564 4571
imp 4557 4572
= 252 2907
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 2905 4578
imp 4579 89
imp 4419 4580
imp 2160 4581
all 4582
spec 4583 5 1337
spec 4573 1 4584
mp 399 4585 1337
* 329 1382
s 4587
= 7 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 5
= 2011 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 4564
imp 4557 4602
imp 2961 4419
imp 2160 4604
all 4605
spec 4606 5 1337
spec 4603 1 4607
mp 399 4608 1337
mp 2914 4609 1337
mp 4070 4586 4610
intro 4611
= 25 395
imp 4613 89
all 4614
imp 4615 89
spec 3060 252 3061
spec 3067 252 3068
mp 752 4618 1337
mp 4616 4617 4619
mp 4553 4620 1337
mp 399 4612 4621
mp 3938 1337 4622
intro 4623
* 6 400
s 4625
= 169 4626
imp 4627 89
all 4628
imp 4629 89
* 1 4626
+ 4631 17
= 127 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
subst 1437 5 252 1337 1439
* 748 511
s 4641
= 7 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 5
= 1382 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
* 1830 400
s 4656
= 7 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 5
= 127 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
= 563 4642
imp 4671 89
all 4672
imp 4673 89
+ 4647 127
= 1382 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
* 1830 1382
s 4683
= 3806 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 252
= 2011 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
= 7 4684
imp 4698 89
all 4699
imp 4700 89
+ 4689 5
= 2011 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4701 4707
imp 4708 89
= 127 1
imp 4709 4710
imp 4697 4711
* 1881 2011
s 4713
= 169 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 17
= 2276 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
= 7 4714
imp 4728 89
all 4729
imp 4730 89
+ 4719 5
= 2276 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 104
imp 4727 4740
all 4741
* 329 2276
s 4743
= 169 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 17
= 2992 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
= 7 4744
imp 4758 89
all 4759
imp 4760 89
+ 4749 5
= 2992 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 4769 104
imp 4757 4770
all 4771
all 4772
= 3013 664
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 662 4778
imp 4779 89
= 3013 676
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 675 4785
imp 4786 89
imp 4787 104
imp 4780 4788
all 4789
all 4790
all 4791
spec 689 511 1337
spec 4792 400 4793
spec 4773 252 4794
spec 4742 112 4795
spec 4712 1 4796
mp 4682 4797 1337
mp 4655 4798 1337
subst 4670 112 1 4799 1337
intro 4800
* 6 1382
s 4802
= 169 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 17
= 2011 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
= 1 395
refl 252
law 4818
subst 4817 252 5 4640 4819
subst 4816 5 252 4820 1337
mp 4655 4801 4821
subst 4639 252 5 4640 4822
mp 3938 1337 4823
intro 4824
mp 4553 4624 4825
intro 4826
dne 4827
intro 4828
intro 4829
gen 4830
gen 4831
mp 4314 4551 4832
intro 4833
intro 4834
mp 4336 1337 1337
intro 4836
intro 4837
mp 4338 1337 4838
intro 4839
dne 4840
mp 4336 4835 4841
intro 4842
mp 4332 1337 1337
intro 4844
intro 4845
mp 4338 1337 4846
intro 4847
dne 4848
mp 4332 4843 4849
intro 4850
mp 4339 4851 1337
mp 4550 1337 4852
intro 4853
gen 4854
mp 4341 4543 4855
intro 4856
dne 4857
mp 4317 1337 4858
intro 4859
gen 4860
mp 4293 4310 4861
intro 4862
dne 4863
mp 4291 1337 4864
intro 4865
gen 4866
mp 4196 4280 4867
intro 4868
dne 4869
intro 4870
= 25 168
imp 4872 89
all 4873
imp 4874 89
imp 186 108
imp 4875 4876
spec 124 193 2357
spec 4877 17 4878
spec 102 1 1337
mp 102 4879 4880
mp 1000 4881 1337
mp 451 4871 4882
intro 4883
intro 4884
gen 4885
mp 4220 4279 4886
mp 4199 4207 4887
intro 4888
intro 4889
intro 4890
gen 4891
gen 4892
gen 4893
gen 4894
mp 1146 4186 4895
intro 4896
mp 248 1337 1337
intro 4898
intro 4899
mp 250 1337 4900
intro 4901
dne 4902
+ 5 243
= 4904 127
spec 4481 243 1337
* 5 658
+ 17 4907
= 4908 1
= 1 252
refl 127
law 4911
subst 4910 127 244 1337 4912
= 25 42
spec 15 5 1337
spec 4914 243 4915
subst 4909 244 127 4913 4916
mp 4905 4906 4917
intro 4918
mp 4483 1337 4919
intro 4920
gen 4921
mp 247 4903 4922
intro 4923
dne 4924
intro 4925
gen 4926
gen 4927
gen 4928
gen 4929
mp 1113 4897 4930
intro 4931
* 6 252
s 4933
* 4934 1
* 4319 17
s 4936
= 4935 4937
imp 4938 89
all 4939
imp 4940 89
imp 1471 4941
all 4942
imp 4943 89
all 4944
imp 204 949
imp 308 4946
all 4947
* 6 395
s 4949
* 4950 1
* 2826 17
s 4952
= 4951 4953
imp 4954 89
all 4955
imp 4956 89
imp 1000 4957
all 4958
imp 4959 89
all 4960
imp 4961 89
imp 4948 4962
imp 945 4963
spec 1017 17 1337
spec 4964 5 4965
mp 499 4966 1337
mp 1058 4967 1337
= 330 4319
imp 4969 89
all 4970
imp 4971 89
+ 4324 112
= 5 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 1161 3938
imp 399 4981
all 4982
all 4983
imp 4984 89
imp 4980 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 658 5
s 4991
* 657 252
+ 4993 17
* 4992 4994
+ 252 4995
= 4996 664
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 662 5001
imp 5002 89
* 4354 112
s 5004
* 4353 309
+ 5006 127
* 5005 5007
+ 309 5008
= 5009 1077
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 1075 5014
imp 5015 89
imp 1084 5016
imp 1069 5017
all 5018
all 5019
imp 5020 89
imp 5003 5021
imp 5022 89
s 643
* 237 127
+ 5025 5
* 5024 5026
+ 127 5027
spec 4988 5028 1337
= 25 657
imp 5030 89
all 5031
imp 5032 89
imp 121 3066
spec 175 5 1337
spec 5034 237 5035
= 128 657
imp 5037 89
all 5038
imp 5039 89
= 25 127
imp 5041 89
all 5042
imp 5043 89
= 113 252
imp 5045 89
all 5046
imp 5047 89
imp 3709 121
imp 5048 5049
= 128 17
imp 5051 89
all 5052
imp 5053 89
imp 108 1117
imp 5054 5055
all 5056
spec 125 5 1337
spec 5057 112 5058
spec 5050 237 5059
mp 5044 5060 1337
+ 2706 1
= 5062 657
imp 5063 89
all 5064
imp 5065 89
= 128 2706
imp 5067 89
all 5068
imp 5069 89
* 51 252
= 1372 5071
imp 5072 89
all 5073
imp 5074 89
+ 5071 1
= 5076 5
imp 5077 89
all 5078
imp 5079 89
imp 5080 3709
imp 5075 5081
= 2005 17
imp 5083 89
all 5084
imp 5085 89
imp 108 3720
imp 5086 5087
all 5088
spec 125 112 1337
spec 5089 2683 5090
spec 5082 237 5091
= 112 2683
imp 4710 3709
spec 110 112 1337
spec 5094 2683 5095
= 1 2706
spec 56 112 1337
refl 2683
law 5099
subst 5097 2683 112 5098 5100
mp 5093 5096 5101
mp 5070 5092 5102
= 128 127
imp 5104 89
all 5105
imp 5106 89
= 304 420
imp 5108 89
all 5109
imp 5110 89
= 5076 421
imp 5112 89
all 5113
imp 5114 89
imp 3709 5115
imp 5111 5116
= 304 531
imp 5118 89
all 5119
imp 5120 89
+ 2721 1
= 5122 532
imp 5123 89
all 5124
imp 5125 89
imp 108 5126
imp 5121 5127
all 5128
= 5122 148
imp 5130 89
all 5131
imp 5132 89
imp 108 5133
imp 499 5134
all 5135
all 5136
spec 157 51 1337
spec 5137 168 5138
spec 5129 112 5139
spec 5117 112 5140
spec 483 17 1337
mp 1748 5141 5142
spec 92 112 1337
mp 5107 5143 5144
mp 5066 5103 5145
mp 5040 5061 5146
mp 5033 5036 5147
mp 662 1337 5148
* 1 5026
+ 5150 127
* 5151 238
+ 5152 5
= 5028 5153
spec 4998 5151 1337
s 1032
* 5156 4994
+ 252 5157
* 1 4994
+ 5159 252
* 5160 658
+ 5161 17
= 5158 5162
* 4319 1
s 5164
* 4318 395
+ 5166 5
* 5165 5167
+ 395 5168
* 1 5167
+ 5170 395
* 5171 4319
+ 5172 5
= 5169 5173
all 5174
* 4354 1
s 5176
* 4353 17
+ 5178 5
* 5177 5179
+ 17 5180
* 1 5179
+ 5182 17
* 5183 4354
+ 5184 5
= 5181 5185
all 5186
all 5187
spec 1030 237 1337
spec 5188 127 5189
spec 5175 5 5190
spec 5163 1 5191
mp 5154 5155 5192
intro 5193
mp 5000 5149 5194
intro 5195
mp 5003 1337 5196
* 1071 1
= 5198 5008
imp 5199 89
all 5200
imp 5201 89
* 3405 1
= 5203 5
imp 5204 89
all 5205
imp 5206 89
+ 400 5
= 5208 3442
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 3441 5213
imp 5214 89
imp 5207 5215
imp 3449 5216
+ 5166 112
* 4937 5218
= 169 3451
imp 5220 89
all 5221
imp 5222 89
+ 3456 17
= 511 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
* 3451 1
= 5232 5
imp 5233 89
all 5234
imp 5235 89
+ 511 5
= 5237 5224
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5223 5242
imp 5243 89
imp 5236 5244
imp 5231 5245
all 5246
= 169 4078
imp 5248 89
all 5249
imp 5250 89
+ 4083 17
= 1382 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
* 4078 1
= 5260 5
imp 5261 89
all 5262
imp 5263 89
+ 1382 5
= 5265 5252
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5251 5270
imp 5271 89
imp 5264 5272
imp 5259 5273
all 5274
all 5275
= 2011 664
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 662 5281
imp 5282 89
+ 2011 5
= 5284 664
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 662 5289
imp 5290 89
imp 1036 5291
imp 5283 5292
all 5293
all 5294
all 5295
spec 1050 395 1337
spec 5296 252 5297
spec 5276 5 5298
spec 5247 1 5299
spec 5217 5219 5300
mp 1084 5301 1337
= 5198 5005
imp 5303 89
all 5304
imp 5305 89
* 748 309
s 5307
* 5308 127
s 5309
= 5203 5310
imp 5311 89
all 5312
imp 5313 89
* 5310 5
= 5203 5315
imp 5316 89
all 5317
imp 5318 89
imp 5314 5319
= 5232 17
imp 5321 89
all 5322
imp 5323 89
= 5232 69
imp 5325 89
all 5326
imp 5327 89
imp 5324 5328
all 5329
spec 893 4934 1337
spec 5330 4937 5331
spec 5320 5218 5332
= 7 395
imp 5334 89
all 5335
imp 5336 89
* 6 309
s 5338
* 5339 1
= 5340 5310
imp 5341 89
all 5342
imp 5343 89
imp 5337 5344
spec 5345 5 1337
mp 1069 5346 1337
mp 5306 5333 5347
mp 5202 5302 5348
intro 5349
intro 5350
gen 5351
gen 5352
mp 5020 5197 5353
intro 5354
mp 5023 5029 5355
intro 5356
mp 4990 1337 5357
intro 5358
gen 5359
mp 4945 4968 5360
intro 5361
dne 5362
intro 5363
intro 5364
intro 5365
gen 5366
gen 5367
gen 5368
gen 5369
mp 1108 4932 5370
intro 5371
mp 662 1337 1337
intro 5373
intro 5374
mp 670 1337 5375
intro 5376
dne 5377
mp 662 1337 5378
mp 668 1337 1337
intro 5380
intro 5381
mp 670 1337 5382
intro 5383
dne 5384
+ 395 17
= 5386 4973
imp 5387 89
all 5388
imp 5389 89
= 5164 17
imp 5391 89
all 5392
+ 309 112
+ 4359 127
= 5394 5395
imp 5396 89
all 5397
imp 5398 89
* 8 4319
+ 5400 112
= 5386 5401
spec 5397 8 1337
* 18 4354
+ 5404 127
= 3992 5405
* 5 4319
+ 5407 112
= 1 309
refl 395
law 5410
subst 5409 395 5408 1337 5411
* 17 4354
+ 5413 127
+ 5414 1
= 5415 5405
= 1 112
* 4354 5
= 1 5418
refl 5164
law 5420
subst 5419 5164 17 1337 5421
refl 17
law 5423
subst 5417 17 5164 5422 5424
+ 5414 5418
= 5426 1
* 127 252
* 1 5428
* 1 252
* 5 5428
+ 253 112
+ 5431 5432
+ 5 5433
+ 5430 5434
+ 5429 5435
+ 1 5436
= 1 5405
= 5405 1
+ 5431 253
+ 5 5440
+ 5430 5441
+ 5429 5442
+ 1 5443
+ 5444 112
* 252 395
* 5 5446
* 17 5446
* 17 395
+ 5448 5449
+ 17 5450
+ 691 5451
+ 5447 5452
+ 5 5453
+ 5454 127
= 5455 1
+ 5443 112
+ 1 5457
+ 5453 127
+ 5 5459
= 5460 8
= 5459 1
+ 5442 112
+ 5429 5463
+ 5452 127
+ 5447 5465
+ 5447 1
= 5466 5467
= 5465 1
+ 5441 112
+ 5430 5470
+ 5451 127
+ 691 5472
+ 691 1
= 5473 5474
= 5472 1
+ 5440 112
+ 5 5477
+ 5450 127
+ 17 5479
= 5480 25
+ 5450 1
+ 5449 1
+ 5448 5483
= 5482 5484
* 395 309
* 112 5486
+ 5487 5
+ 5488 1
+ 5487 8
= 5489 5490
all 5491
spec 23 5431 1337
spec 5492 253 5493
spec 5485 112 5494
refl 5478
law 5496
subst 5481 5477 5433 5495 5497
+ 5451 1
+ 17 5482
= 5499 5500
+ 112 8
= 159 5502
all 5503
spec 23 5 1337
spec 5504 5440 5505
spec 5501 112 5506
subst 5476 5478 5434 5498 5507
refl 5471
law 5509
subst 5475 5470 5434 5508 5510
+ 5452 1
+ 691 5499
= 5512 5513
* 17 309
+ 5515 5
+ 5516 1
+ 5515 8
= 5517 5518
all 5519
spec 23 5430 1337
spec 5520 5441 5521
spec 5514 112 5522
subst 5469 5471 5435 5511 5523
refl 5464
law 5525
subst 5468 5463 5435 5524 5526
+ 5453 1
+ 5447 5512
= 5528 5529
* 17 5486
+ 5531 5
+ 5532 1
+ 5531 8
= 5533 5534
all 5535
spec 23 5429 1337
spec 5536 5442 5537
spec 5530 112 5538
subst 5462 5464 5436 5527 5539
refl 5458
law 5541
subst 5461 5457 5436 5540 5542
+ 5454 1
+ 5 5528
= 5544 5545
spec 23 1 1337
spec 22 5443 5547
spec 5546 112 5548
subst 5456 5458 5437 5543 5549
+ 1 127
= 5405 5551
= 5404 1
+ 5428 252
+ 51 5554
* 13 5555
+ 5 17
+ 5446 395
+ 51 5558
* 5557 5559
= 5560 1
+ 5429 5430
+ 1 5562
+ 5563 5441
+ 5447 691
+ 5 5565
+ 5566 5451
= 5567 1
+ 5562 5441
+ 1 5569
+ 5565 5451
+ 5 5571
= 5572 8
+ 5565 1
+ 5447 5474
= 5574 5575
spec 5536 5430 5537
spec 5576 5441 5577
refl 5570
law 5579
subst 5573 5569 5443 5578 5580
+ 5566 1
+ 5 5574
= 5582 5583
spec 22 5562 5547
spec 5584 5441 5585
subst 5568 5570 5444 5581 5586
* 1 5555
* 5 5555
+ 5588 5589
* 5 5559
* 17 5559
+ 5591 5592
= 5593 1
+ 5563 5589
+ 5566 5592
= 5596 5582
= 5592 1
* 5 51
* 5 5554
+ 5599 5600
* 17 51
* 17 5558
+ 5602 5603
= 5604 1
+ 5 5600
+ 17 5603
= 5607 25
+ 5446 1
* 17 5609
+ 5448 70
= 5610 5611
* 112 8
+ 148 882
= 5613 5614
all 5615
spec 74 5 1337
spec 5616 5428 5617
spec 5612 252 5618
refl 5606
law 5620
subst 5608 5600 5440 5619 5621
+ 1 5603
= 5604 5623
spec 53 5 1337
refl 5601
law 5626
subst 5624 5599 5 5625 5627
subst 5605 5606 5441 5622 5628
* 17 304
+ 5602 70
= 5630 5631
spec 5616 51 5617
spec 5632 5554 5633
subst 5598 5601 5441 5629 5634
refl 5595
law 5636
subst 5597 5589 5441 5635 5637
+ 1 5592
= 5593 5639
= 5591 1
* 1 5554
+ 52 5642
* 5 5558
+ 5599 5644
= 5645 1
+ 1 5642
+ 5 5644
= 5648 8
* 5 5609
+ 5447 59
= 5650 5651
spec 74 1 1337
spec 73 5428 5653
spec 5652 252 5654
refl 5647
law 5656
subst 5649 5642 5562 5655 5657
+ 1 5644
= 5645 5659
spec 53 1 1337
refl 5643
law 5662
subst 5660 52 1 5661 5663
subst 5646 5647 5563 5658 5664
* 5 304
+ 5599 59
= 5666 5667
spec 73 51 5653
spec 5668 5554 5669
subst 5641 5643 5563 5665 5670
refl 5590
law 5672
subst 5640 5588 5563 5671 5673
subst 5594 5595 5564 5638 5674
* 5557 1
+ 59 70
= 5676 5677
spec 80 1 1337
spec 79 5 5679
spec 5678 5555 5680
subst 5561 5590 5564 5675 5681
subst 5561 5564 5444 5587 5682
* 13 4319
* 5557 4354
= 5685 5676
= 4354 1
+ 5554 51
+ 5558 51
= 5689 1
+ 51 252
+ 5428 5691
+ 5446 304
+ 51 5609
= 5693 5694
+ 5486 8
+ 5486 1
+ 5 5697
= 5696 5698
all 5699
spec 34 5428 1337
spec 5700 51 5701
spec 5695 252 5702
+ 252 51
+ 5428 5704
+ 395 51
+ 5446 5706
= 5707 5609
+ 1 395
= 2005 5709
spec 15 252 1337
spec 5710 51 5711
refl 5705
law 5713
subst 5708 5704 5691 5712 5714
+ 5558 1
+ 5446 2005
= 5716 5717
+ 5486 5
+ 5719 1
= 5720 5696
all 5721
spec 23 5428 1337
spec 5722 252 5723
spec 5718 51 5724
subst 5690 5705 5692 5715 5725
subst 5690 5692 5555 5703 5726
s 5554
= 1 5689
+ 5554 0
s 5730
+ 5558 0
s 5732
= 5733 193
add0 5554
law 5735
refl 5731
law 5737
subst 5734 5730 5554 5736 5738
addS 5554 0
law 5740
subst 5690 5731 5728 5739 5741
refl 5688
law 5743
subst 5729 5688 5728 5742 5744
= 4354 193
= 4353 1
+ 51 127
* 5748 252
* 5691 395
= 5750 1
+ 252 5428
spec 5710 5428 5711
+ 5071 5428
* 51 395
+ 5755 5446
+ 1 5446
= 5756 5757
spec 56 252 1337
refl 5754
law 5760
subst 5758 5071 252 5759 5761
* 5691 1
* 252 1
+ 55 5764
= 5763 5765
+ 51 5
* 5767 1
+ 55 59
= 5768 5769
all 5770
spec 80 51 1337
spec 5771 127 5772
spec 5766 252 5773
subst 5751 5754 5752 5762 5774
subst 5751 5752 5554 5753 5775
* 1 395
= 4353 5777
= 531 1
+ 127 51
+ 1 252
= 1372 5781
spec 15 127 1337
spec 5782 51 5783
= 1 5704
= 5704 1
+ 127 0
s 5787
+ 252 0
s 5789
= 5790 193
add0 127
law 5792
refl 5788
law 5794
subst 5791 5787 127 5793 5795
addS 127 0
law 5797
subst 5786 5788 420 5796 5798
refl 5780
law 5800
subst 5785 5780 420 5799 5801
subst 5779 5780 5748 5784 5802
refl 4318
law 5804
subst 5778 420 5748 5803 5805
subst 5747 5749 5554 5776 5806
refl 4319
law 5808
subst 5746 4318 5554 5807 5809
subst 5687 5728 5688 5745 5810
subst 5687 5688 5555 5727 5811
refl 5684
law 5813
subst 5686 4319 5555 5812 5814
= 5404 4359
spec 4914 1 4915
refl 5400
law 5818
subst 5816 8 13 5817 5819
subst 5553 5684 5556 5815 5820
subst 5553 5556 5444 5683 5821
refl 5401
law 5823
subst 5552 5400 5444 5822 5824
subst 5439 5445 5437 5550 5825
subst 5438 5401 5437 5826 5824
+ 5434 5563
+ 5449 127
+ 5448 5829
+ 17 5830
+ 5831 5566
= 5832 1
+ 5430 5433
+ 5429 5834
+ 1 5835
+ 5 5836
+ 691 5830
+ 5447 5838
+ 5 5839
+ 17 5840
= 5841 1
+ 5 5835
+ 1 5843
+ 17 5839
+ 5 5845
= 5846 8
= 5845 1
+ 5 5834
+ 5429 5849
+ 17 5838
+ 5447 5851
= 5852 5467
+ 17 5474
+ 691 25
= 5854 5855
+ 5 113
= 5502 5857
all 5858
spec 34 5 1337
spec 5859 5430 5860
spec 5856 5433 5861
refl 5850
law 5863
subst 5853 5849 5435 5862 5864
+ 17 5467
+ 5447 25
= 5866 5867
spec 5859 5429 5860
spec 5868 5834 5869
subst 5848 5850 5436 5865 5870
refl 5844
law 5872
subst 5847 5843 5436 5871 5873
spec 5859 1 5860
spec 32 5835 5875
subst 5842 5844 5437 5874 5876
+ 5433 5563
+ 5 5878
+ 5830 5566
+ 17 5880
= 5881 25
= 5880 1
+ 5430 5432
+ 5429 5884
+ 1 5885
+ 5431 5886
+ 691 5829
+ 5447 5888
+ 5 5889
+ 5448 5890
= 5891 1
+ 5431 5885
+ 1 5893
+ 5448 5889
+ 5 5895
= 5896 8
= 5895 1
+ 5431 5884
+ 5429 5899
+ 5448 5888
+ 5447 5901
= 5902 5467
+ 5448 5474
+ 5448 1
+ 691 5905
= 5904 5906
+ 5487 1
+ 5 5908
= 5490 5909
all 5910
spec 34 5431 1337
spec 5911 5430 5912
spec 5907 5432 5913
refl 5900
law 5915
subst 5903 5899 5834 5914 5916
+ 5448 5467
+ 5447 5905
= 5918 5919
spec 5911 5429 5912
spec 5920 5884 5921
subst 5898 5900 5835 5917 5922
refl 5894
law 5924
subst 5897 5893 5835 5923 5925
+ 5448 8
+ 5 5905
= 5927 5928
spec 5911 1 5912
spec 5929 5885 5930
subst 5892 5894 5836 5926 5931
+ 5432 5563
+ 5431 5933
+ 5829 5566
+ 5448 5935
= 5936 5905
= 5935 1
+ 5430 112
+ 5429 5939
+ 1 5940
+ 253 5941
+ 691 127
+ 5447 5943
+ 5 5944
+ 5449 5945
= 5946 1
+ 253 5940
+ 1 5948
+ 5449 5944
+ 5 5950
= 5951 8
= 5950 1
+ 253 5939
+ 5429 5954
+ 5449 5943
+ 5447 5956
= 5957 5467
+ 5449 5474
+ 691 5483
= 5959 5960
+ 2070 8
+ 2070 1
+ 5 5963
= 5962 5964
all 5965
spec 34 253 1337
spec 5966 5430 5967
spec 5961 112 5968
refl 5955
law 5970
subst 5958 5954 5884 5969 5971
+ 5449 5467
+ 5447 5483
= 5973 5974
spec 5966 5429 5967
spec 5975 5939 5976
subst 5953 5955 5885 5972 5977
refl 5949
law 5979
subst 5952 5948 5885 5978 5980
+ 5449 8
+ 5 5483
= 5982 5983
spec 5966 1 5967
spec 5984 5940 5985
subst 5947 5949 5886 5981 5986
+ 112 5563
+ 253 5988
+ 127 5566
+ 5449 5990
= 5991 5483
= 5990 1
+ 112 5562
+ 1 5994
+ 127 5565
+ 5 5996
= 5997 8
= 5996 1
+ 112 5430
+ 5429 6000
+ 127 691
+ 5447 6002
= 6003 5467
= 128 5551
spec 15 112 1337
spec 6005 5430 6006
refl 6001
law 6008
subst 6004 6000 5939 6007 6009
+ 127 5467
+ 5447 128
= 6011 6012
+ 252 8
+ 5 1372
= 6014 6015
all 6016
spec 34 112 1337
spec 6017 5429 6018
spec 6013 5430 6019
subst 5999 6001 5940 6010 6020
refl 5995
law 6022
subst 5998 5994 5940 6021 6023
+ 127 8
+ 5 128
= 6025 6026
spec 6017 1 6018
spec 6027 5562 6028
subst 5993 5995 5941 6024 6029
refl 5989
law 6031
subst 5992 5988 5941 6030 6032
+ 5829 1
+ 5449 128
= 6034 6035
+ 2070 5
+ 6037 1
= 6038 5962
all 6039
spec 23 253 1337
spec 6040 112 6041
spec 6036 5563 6042
subst 5938 5989 5942 6033 6043
subst 5938 5942 5886 5987 6044
refl 5934
law 6046
subst 5937 5933 5886 6045 6047
+ 5830 1
+ 5448 6034
= 6049 6050
spec 5492 5432 5493
spec 6051 5563 6052
subst 5883 5934 5887 6048 6053
subst 5883 5887 5836 5932 6054
refl 5879
law 6056
subst 5882 5878 5836 6055 6057
+ 5831 1
+ 17 6049
= 6059 6060
spec 5504 5433 5505
spec 6061 5563 6062
subst 5833 5879 5837 6058 6063
subst 5833 5837 5437 5877 6064
+ 5434 5164
+ 5831 5418
= 6067 6059
= 5418 1
* 5555 1
* 5559 5
= 6071 1
* 5554 1
+ 55 6073
* 5558 5
+ 218 6075
= 6076 1
+ 1 6073
+ 5 6075
= 6079 8
= 6075 1
* 5428 1
+ 6082 5764
* 5446 5
* 395 5
+ 6084 6085
= 6086 1
+ 5429 5764
+ 5447 6085
= 6089 5467
* 395 1
= 6091 5777
spec 66 252 1337
spec 6092 1 6093
refl 6088
law 6095
subst 6090 5764 5430 6094 6096
+ 1 6085
= 6086 6098
= 6084 1
* 127 5430
* 252 691
= 6102 1
* 1 127
* 6104 252
* 253 1
* 5 5764
= 6106 6107
spec 86 1 1337
spec 85 127 6109
spec 6108 252 6110
* 127 1
* 6112 252
* 252 5
* 6114 395
= 6115 5777
= 5764 5430
spec 66 127 1337
spec 6117 1 6118
refl 6113
law 6120
subst 6116 6112 6104 6119 6121
= 1 6115
* 6114 1
* 252 59
= 6124 6125
* 6085 1
* 395 59
= 6127 6128
all 6129
spec 86 127 1337
spec 6130 1 6131
spec 6126 252 6132
subst 6123 6113 6101 6133 6121
subst 6103 6113 6105 6122 6134
subst 6103 6105 5429 6111 6135
* 127 5764
* 252 6085
= 6138 5764
refl 6137
law 6140
subst 6139 5764 5430 6094 6141
* 5446 1
* 252 6091
= 6143 6144
spec 6130 252 6131
spec 6145 1 6146
subst 6100 6137 6101 6142 6147
subst 6100 6101 5429 6136 6148
refl 6083
law 6150
subst 6099 6082 5429 6149 6151
subst 6087 6088 5562 6097 6152
* 5558 1
+ 6143 6091
= 6154 6155
* 5719 1
* 5486 1
+ 6158 59
= 6157 6159
all 6160
spec 80 5428 1337
spec 6161 252 6162
spec 6156 1 6163
subst 6081 6083 5562 6153 6164
refl 6078
law 6166
subst 6080 6073 5562 6165 6167
+ 1 6075
= 6076 6169
spec 56 1 1337
refl 6074
law 6172
subst 6170 55 1 6171 6173
subst 6077 6078 5563 6168 6174
* 5559 1
+ 55 6154
= 6176 6177
spec 5771 5554 5772
spec 6178 1 6179
subst 6072 6074 5563 6175 6180
= 5418 64
subst 6182 4319 5555 5812 5421
subst 6069 6070 5563 6181 6183
refl 6066
law 6185
subst 6068 5164 5563 6184 6186
+ 1 5418
= 5426 6188
= 5414 1
= 5414 5551
= 5413 1
= 5413 70
refl 5407
law 6194
subst 6193 4319 5555 5812 6195
subst 6192 5589 5441 5635 6196
refl 5408
law 6198
subst 6191 5407 5441 6197 6199
subst 6190 5470 5434 5508 6200
+ 5408 5164
refl 6202
law 6203
subst 6189 5408 5434 6201 6204
subst 5427 6066 5828 6187 6205
subst 5427 5828 5437 6065 6206
subst 5427 5437 5401 5827 6207
subst 5416 5164 17 5425 6208
subst 5406 5408 395 5412 6209
mp 5402 5403 6210
intro 6211
mp 5399 1337 6212
intro 6213
gen 6214
mp 5393 1337 6215
intro 6216
dne 6217
mp 5390 1337 6218
intro 6219
gen 6220
mp 667 5385 6221
intro 6222
dne 6223
mp 1041 5379 6224
intro 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
gen 6231
gen 6232
mp 1051 5372 6233
intro 6234
* 127 112
+ 6236 17
* 422 6237
+ 112 6238
= 6239 1
* 1 355
* 17 112
* 1 6242
* 112 112
* 17 6244
* 1 6245
+ 17 6242
+ 5 6247
+ 6246 6248
+ 6243 6249
+ 6241 6250
+ 64 6251
* 5 6237
+ 6253 112
* 6254 420
+ 6255 17
= 1 6256
= 6256 1
+ 6246 6247
+ 6243 6259
+ 6241 6260
+ 64 6261
+ 6262 5
* 5 2544
* 112 127
* 5 6265
* 127 127
* 112 6267
* 5 6268
+ 112 6265
+ 6269 6270
+ 6266 6271
+ 6264 6272
+ 1307 6273
+ 6274 17
= 6275 1
+ 6261 5
+ 64 6277
+ 6273 17
+ 1307 6279
+ 1307 1
= 6280 6281
= 6279 1
+ 6260 5
+ 6241 6284
+ 6272 17
+ 6264 6286
+ 6264 1
= 6287 6288
= 6286 1
+ 6259 5
+ 6243 6291
+ 6271 17
+ 6266 6293
+ 6266 1
= 6294 6295
= 6293 1
+ 6247 5
+ 6246 6298
+ 6270 17
+ 6269 6300
+ 6269 1
= 6301 6302
= 6300 1
+ 5 6242
+ 17 6305
+ 112 25
+ 17 113
= 6307 6308
all 6027
spec 34 17 1337
spec 6310 5 6311
spec 6309 6242 6312
+ 6242 5
+ 17 6314
+ 6265 17
+ 112 6316
= 6317 113
+ 6265 1
+ 1 6265
= 6319 6320
spec 15 6242 1337
spec 6321 5 6322
refl 6315
law 6324
subst 6318 6314 6305 6323 6325
+ 6270 1
+ 112 6319
= 6327 6328
+ 3793 1
= 6330 6025
all 6331
spec 23 17 1337
spec 6332 6242 6333
spec 6329 5 6334
subst 6304 6315 6306 6326 6335
subst 6304 6306 6248 6313 6336
refl 6299
law 6338
subst 6303 6298 6248 6337 6339
+ 6271 1
+ 6269 6327
= 6341 6342
* 252 252
* 127 6344
* 17 6345
+ 6346 5
+ 6347 1
+ 6346 8
= 6348 6349
all 6350
spec 23 6246 1337
spec 6351 6247 6352
spec 6343 5 6353
subst 6297 6299 6249 6340 6354
refl 6292
law 6356
subst 6296 6291 6249 6355 6357
+ 6272 1
+ 6266 6341
= 6359 6360
* 17 5428
+ 6362 5
+ 6363 1
+ 6362 8
= 6364 6365
all 6366
spec 23 6243 1337
spec 6367 6259 6368
spec 6361 5 6369
subst 6290 6292 6250 6358 6370
refl 6285
law 6372
subst 6289 6284 6250 6371 6373
+ 6273 1
+ 6264 6359
= 6375 6376
* 17 1219
+ 6378 5
+ 6379 1
+ 6378 8
= 6380 6381
all 6382
spec 23 6241 1337
spec 6383 6260 6384
spec 6377 5 6385
subst 6283 6285 6251 6374 6386
refl 6278
law 6388
subst 6282 6277 6251 6387 6389
+ 6274 1
+ 1307 6375
= 6391 6392
+ 6314 1
+ 6242 8
= 6394 6395
all 6396
spec 23 64 1337
spec 6397 6261 6398
spec 6393 5 6399
subst 6276 6278 6252 6390 6400
= 6256 42
= 6255 1
+ 6243 17
+ 64 6404
+ 51 112
* 6405 6406
+ 6266 112
+ 1307 6408
* 6409 5748
= 6410 1
+ 64 6241
+ 6412 6260
+ 1307 6264
+ 6414 1
+ 1307 6288
= 6415 6416
spec 6397 6241 6398
spec 6417 6260 6418
* 64 6406
* 6404 6406
+ 6420 6421
* 1307 5748
* 6408 5748
+ 6423 6424
= 6425 1
+ 6412 6421
+ 6414 6424
= 6428 6415
= 6424 1
+ 6243 6246
+ 6431 6247
+ 6266 6269
+ 6433 1
+ 6266 6302
= 6434 6435
spec 6367 6246 6368
spec 6436 6247 6437
* 6243 6406
* 17 6406
+ 6439 6440
* 6266 5748
* 112 5748
+ 6442 6443
= 6444 1
+ 6431 6440
+ 6433 6443
= 6447 6434
= 6443 1
+ 5602 6242
* 112 51
+ 6451 6265
= 6452 6320
spec 53 17 1337
refl 6450
law 6455
subst 6453 5602 17 6454 6456
* 112 304
+ 6451 882
= 6458 6459
* 127 8
* 127 5
+ 6462 6112
= 6461 6463
all 6464
spec 74 17 1337
spec 6465 51 6466
spec 6460 112 6467
subst 6449 6450 6247 6457 6468
refl 6446
law 6470
subst 6448 6440 6247 6469 6471
+ 1 6443
= 6444 6473
= 6442 1
* 6243 51
* 6243 112
+ 6476 6477
* 6266 51
* 6266 127
+ 6479 6480
= 6481 1
+ 6243 6477
+ 6266 6480
= 6484 6295
= 6480 1
* 6242 112
* 1 6487
* 6265 127
* 5 6489
= 6490 59
* 6265 1
* 112 6112
= 6492 6493
* 6462 1
* 127 59
= 6495 6496
all 6497
spec 86 17 1337
spec 6498 112 6499
spec 6494 112 6500
refl 6488
law 6502
subst 6491 6487 6245 6501 6503
* 6266 1
* 5 6492
= 6505 6506
spec 85 6242 6109
spec 6507 112 6508
subst 6486 6488 6246 6504 6509
refl 6483
law 6511
subst 6485 6477 6246 6510 6512
+ 1 6480
= 6481 6514
spec 53 6243 1337
refl 6478
law 6517
subst 6515 6476 6243 6516 6518
subst 6482 6483 6431 6513 6519
* 6266 304
+ 6479 6505
= 6521 6522
* 6362 8
* 6362 5
* 6362 1
+ 6525 6526
= 6524 6527
all 6528
spec 74 6243 1337
spec 6529 51 6530
spec 6523 112 6531
subst 6475 6478 6431 6520 6532
refl 6441
law 6534
subst 6474 6439 6431 6533 6535
subst 6445 6446 6432 6472 6536
* 6408 1
+ 6505 882
= 6538 6539
* 6363 1
+ 6526 59
= 6541 6542
all 6543
spec 80 6243 1337
spec 6544 17 6545
spec 6540 6406 6546
subst 6430 6441 6432 6537 6547
subst 6430 6432 6260 6438 6548
refl 6427
law 6550
subst 6429 6421 6260 6549 6551
+ 1 6424
= 6425 6553
= 6423 1
* 64 51
* 64 112
+ 6556 6557
* 1307 51
* 1307 127
+ 6559 6560
= 6561 1
+ 64 6557
+ 1307 6560
= 6564 6281
* 1307 1
* 5 70
= 6566 6567
spec 85 5 6109
spec 6568 112 6569
refl 6563
law 6571
subst 6565 6557 6241 6570 6572
+ 1 6560
= 6561 6574
spec 53 64 1337
refl 6558
law 6577
subst 6575 6556 64 6576 6578
subst 6562 6563 6412 6573 6579
* 1307 304
+ 6559 6566
= 6581 6582
* 6242 8
* 6242 5
* 6242 1
+ 6585 6586
= 6584 6587
all 6588
spec 74 64 1337
spec 6589 51 6590
spec 6583 112 6591
subst 6555 6558 6412 6580 6592
refl 6422
law 6594
subst 6554 6420 6412 6593 6595
subst 6426 6427 6413 6552 6596
* 6409 1
+ 6566 6538
= 6598 6599
* 6314 1
+ 6586 59
= 6601 6602
all 6603
spec 80 64 1337
spec 6604 6404 6605
spec 6600 6406 6606
subst 6411 6422 6413 6597 6607
subst 6411 6413 6262 6419 6608
* 6405 329
* 6409 420
= 6611 6598
= 420 1
+ 112 51
spec 6005 51 6006
= 1 5780
= 5780 1
+ 112 0
s 6618
= 5788 193
add0 112
law 6621
refl 6619
law 6623
subst 6620 6618 112 6622 6624
addS 112 0
law 6626
subst 6617 6619 329 6625 6627
refl 6614
law 6629
subst 6616 6614 329 6628 6630
subst 6613 6614 6406 6615 6631
refl 6610
law 6633
subst 6612 329 6406 6632 6634
* 1 420
= 6255 6636
= 6254 1
+ 64 6243
+ 6639 17
+ 1307 6266
+ 6641 1
+ 1307 6295
= 6642 6643
spec 6397 6243 6398
spec 6644 17 6645
= 6254 3992
= 6253 1
* 1 6305
* 5 25
+ 1307 59
= 6650 6651
spec 73 5 5653
spec 6652 6242 6653
= 6253 59
= 6237 1
= 6237 42
= 6112 6104
spec 66 112 1337
spec 6658 17 6659
refl 1020
law 6661
subst 6657 934 6242 6660 6662
subst 6656 6314 6305 6323 6663
refl 1023
law 6665
subst 6655 1020 6305 6664 6666
subst 6648 6649 6639 6654 6667
refl 1024
law 6669
subst 6647 1023 6639 6668 6670
subst 6638 6640 6405 6646 6671
refl 1025
law 6673
subst 6637 1024 6405 6672 6674
subst 6403 6610 6407 6635 6675
subst 6403 6407 6262 6609 6676
refl 1026
law 6678
subst 6402 1025 6262 6677 6679
subst 6258 6263 6252 6401 6680
subst 6257 1026 6252 6681 6679
+ 6246 6305
+ 6243 6683
+ 6241 6684
+ 64 6685
+ 17 6686
+ 17 6265
+ 6269 6688
+ 6266 6689
+ 6264 6690
+ 1307 6691
+ 112 6692
= 6693 1
+ 17 6685
+ 64 6695
+ 112 6691
+ 1307 6697
= 6698 6281
= 6697 1
+ 17 6684
+ 6241 6701
+ 112 6690
+ 6264 6703
= 6704 6288
= 6703 1
+ 17 6683
+ 6243 6707
+ 112 6689
+ 6266 6709
= 6710 6295
= 6709 1
+ 6246 6306
+ 112 6688
+ 6269 6714
= 6715 6302
refl 6713
law 6717
subst 6716 6306 6248 6313 6718
+ 112 6302
+ 6269 113
= 6720 6721
spec 6310 6246 6311
spec 6722 6305 6723
subst 6712 6713 6249 6719 6724
refl 6708
law 6726
subst 6711 6707 6249 6725 6727
+ 112 6295
+ 6266 113
= 6729 6730
spec 6310 6243 6311
spec 6731 6683 6732
subst 6706 6708 6250 6728 6733
refl 6702
law 6735
subst 6705 6701 6250 6734 6736
+ 112 6288
+ 6264 113
= 6738 6739
spec 6310 6241 6311
spec 6740 6684 6741
subst 6700 6702 6251 6737 6742
refl 6696
law 6744
subst 6699 6695 6251 6743 6745
+ 112 6281
+ 1307 113
= 6747 6748
spec 6310 64 6311
spec 6749 6685 6750
subst 6694 6696 6252 6746 6751
= 6239 113
= 6238 1
+ 1 798
+ 51 6755
* 6756 6305
+ 5 452
+ 51 6758
* 6759 6688
= 6760 1
+ 6241 6431
+ 64 6762
+ 6305 6763
+ 6264 6433
+ 1307 6765
+ 6688 6766
= 6767 1
+ 6246 6242
+ 6243 6769
+ 6241 6770
+ 64 6771
+ 5 6772
+ 6269 6265
+ 6266 6774
+ 6264 6775
+ 1307 6776
+ 17 6777
= 6778 1
+ 5 6771
+ 64 6780
+ 17 6776
+ 1307 6782
= 6783 6281
= 6782 1
+ 5 6770
+ 6241 6786
+ 17 6775
+ 6264 6788
= 6789 6288
= 6788 1
+ 5 6769
+ 6243 6792
+ 17 6774
+ 6266 6794
= 6795 6295
+ 17 6302
+ 6269 25
= 6797 6798
spec 5859 6246 5860
spec 6799 6242 6800
refl 6793
law 6802
subst 6796 6792 6683 6801 6803
+ 17 6295
+ 6266 25
= 6805 6806
spec 5859 6243 5860
spec 6807 6769 6808
subst 6791 6793 6684 6804 6809
refl 6787
law 6811
subst 6790 6786 6684 6810 6812
+ 17 6288
+ 6264 25
= 6814 6815
spec 5859 6241 5860
spec 6816 6770 6817
subst 6785 6787 6685 6813 6818
refl 6781
law 6820
subst 6784 6780 6685 6819 6821
+ 17 6281
+ 1307 25
= 6823 6824
spec 5859 64 5860
spec 6825 6771 6826
subst 6779 6781 6686 6822 6827
+ 6242 6763
+ 5 6829
+ 6265 6766
+ 17 6831
= 6832 25
= 6831 1
+ 6242 6762
+ 64 6835
+ 6265 6765
+ 1307 6837
= 6838 6281
= 6837 1
+ 6242 6431
+ 6241 6841
+ 6265 6433
+ 6264 6843
= 6844 6288
= 6843 1
+ 6242 6246
+ 6243 6847
+ 6265 6269
+ 6266 6849
= 6850 6295
spec 6321 6246 6322
refl 6848
law 6853
subst 6851 6847 6769 6852 6854
+ 6265 6295
+ 6266 6319
= 6856 6857
+ 5428 8
+ 5428 1
+ 5 6860
= 6859 6861
all 6862
spec 34 6242 1337
spec 6863 6243 6864
spec 6858 6246 6865
subst 6846 6848 6770 6855 6866
refl 6842
law 6868
subst 6845 6841 6770 6867 6869
+ 6265 6288
+ 6264 6319
= 6871 6872
spec 6863 6241 6864
spec 6873 6431 6874
subst 6840 6842 6771 6870 6875
refl 6836
law 6877
subst 6839 6835 6771 6876 6878
+ 6265 6281
+ 1307 6319
= 6880 6881
spec 6863 64 6864
spec 6882 6762 6883
subst 6834 6836 6772 6879 6884
refl 6830
law 6886
subst 6833 6829 6772 6885 6887
+ 6688 1
+ 17 6319
= 6889 6890
spec 5504 6242 5505
spec 6891 6763 6892
subst 6768 6830 6773 6888 6893
subst 6768 6773 6686 6828 6894
* 51 6305
* 6755 6305
+ 6896 6897
* 51 6688
* 6758 6688
+ 6899 6900
= 6901 1
+ 6305 6897
+ 6688 6900
= 6904 6889
= 6900 1
+ 6241 6246
+ 6639 6907
+ 6264 6269
+ 6641 6909
= 6910 1
+ 6243 6907
+ 64 6912
+ 6266 6909
+ 1307 6914
= 6915 6281
+ 6266 6288
+ 6264 6295
= 6917 6918
+ 6362 1
+ 5 6920
= 6365 6921
all 6922
spec 34 6243 1337
spec 6923 6241 6924
spec 6919 6246 6925
refl 6913
law 6927
subst 6916 6912 6762 6926 6928
spec 6644 6907 6645
subst 6911 6913 6763 6929 6930
* 798 6305
+ 6649 6932
* 5 6688
* 452 6688
+ 6934 6935
= 6936 1
+ 6639 6932
+ 6641 6935
= 6939 6642
= 6935 1
* 798 5
* 798 6242
+ 6942 6943
* 452 17
* 452 6265
+ 6945 6946
= 6947 1
+ 6241 6943
+ 6264 6946
= 6950 6288
= 6946 1
* 112 6242
* 1 6953
* 127 6265
* 5 6955
= 6956 59
= 6955 1
* 934 112
* 6236 127
= 6960 6104
refl 6959
law 6962
subst 6961 934 6242 6660 6963
= 1 6960
* 6236 1
* 127 882
= 6966 6967
all 6126
spec 86 112 1337
spec 6969 17 6970
spec 6968 112 6971
subst 6965 6959 6953 6972 6963
subst 6958 6959 6487 6964 6973
subst 6958 6487 6245 6501 6974
refl 6954
law 6976
subst 6957 6953 6245 6975 6977
* 452 1
* 5 6112
= 6979 6980
spec 85 112 6109
spec 6981 6242 6982
subst 6952 6954 6246 6978 6983
refl 6949
law 6985
subst 6951 6943 6246 6984 6986
+ 1 6946
= 6947 6988
= 6945 1
* 1 148
* 5 146
= 6992 59
spec 6658 5 6659
refl 6991
law 6995
subst 6993 148 355 6994 6996
spec 6981 5 6982
subst 6990 6991 6241 6997 6998
refl 6944
law 7000
subst 6989 6942 6241 6999 7001
subst 6948 6949 6907 6987 7002
* 452 25
+ 6945 6979
= 7004 7005
* 1943 8
* 1943 5
* 1943 1
+ 7008 7009
= 7007 7010
all 7011
spec 74 798 1337
spec 7012 5 7013
spec 7006 6242 7014
subst 6941 6944 6907 7003 7015
refl 6938
law 7017
subst 6940 6932 6907 7016 7018
+ 1 6935
= 6936 7020
refl 6933
law 7022
subst 7021 6649 6639 6654 7023
subst 6937 6938 6908 7019 7024
* 6758 1
+ 59 6979
= 7026 7027
spec 79 798 5679
spec 7028 6305 7029
subst 6906 6933 6908 7025 7030
subst 6906 6908 6763 6931 7031
refl 6903
law 7033
subst 6905 6897 6763 7032 7034
+ 1 6900
= 6901 7036
= 6899 1
* 51 6242
+ 218 7039
* 51 6265
+ 2721 7041
= 7042 1
+ 5 7039
+ 17 7041
= 7045 25
spec 56 6242 1337
refl 7044
law 7048
subst 7046 7039 6242 7047 7049
+ 1 7041
= 7042 7051
spec 56 5 1337
refl 7040
law 7054
subst 7052 218 5 7053 7055
subst 7043 7044 6305 7050 7056
* 51 25
+ 2721 55
= 7058 7059
* 51 8
+ 218 55
= 7061 7062
all 7063
spec 74 51 1337
spec 7064 5 7065
spec 7060 6242 7066
subst 7038 7040 6305 7057 7067
refl 6898
law 7069
subst 7037 6896 6305 7068 7070
subst 6902 6903 6764 7035 7071
* 6759 1
+ 55 7026
= 7073 7074
spec 5771 6755 5772
spec 7075 6305 7076
subst 6761 6898 6764 7072 7077
subst 6761 6764 6686 6895 7078
* 6756 1020
* 6759 6237
= 7081 7073
refl 7080
law 7083
subst 7082 1020 6305 6664 7084
* 1 6237
= 6238 7086
= 422 1
+ 6755 51
+ 6758 51
= 7090 1
+ 51 798
+ 1 7092
+ 5 304
+ 51 8
= 7094 7095
spec 34 1 1337
spec 33 51 7097
spec 7096 798 7098
+ 798 51
+ 1 7100
+ 452 51
+ 5 7102
= 7103 8
+ 1 452
= 1938 7105
spec 15 798 1337
spec 7106 51 7107
refl 7101
law 7109
subst 7104 7100 7092 7108 7110
+ 6758 1
+ 5 1938
= 7112 7113
spec 22 798 5547
spec 7114 51 7115
subst 7091 7101 7093 7111 7116
subst 7091 7093 6756 7099 7117
s 6755
= 1 7090
+ 6755 0
s 7121
+ 6758 0
s 7123
= 7124 193
add0 6755
law 7126
refl 7122
law 7128
subst 7125 7121 6755 7127 7129
addS 6755 0
law 7131
subst 7091 7122 7119 7130 7132
refl 7089
law 7134
subst 7120 7089 7119 7133 7135
= 422 193
= 421 1
* 6406 1
* 5748 5
= 7140 1
+ 55 882
+ 218 6462
= 7143 1
+ 1 882
+ 5 6462
= 7146 8
spec 6658 1 6659
refl 7145
law 7149
subst 7147 882 798 7148 7150
+ 1 6462
= 7143 7152
refl 7142
law 7154
subst 7153 55 1 6171 7155
subst 7144 7145 6755 7151 7156
* 5748 1
+ 55 6112
= 7158 7159
spec 5771 112 5772
spec 7160 1 7161
subst 7141 7142 6755 7157 7162
= 421 64
refl 616
law 7165
subst 7164 329 6406 6632 7166
subst 7138 7139 6755 7163 7167
refl 1019
law 7169
subst 7137 616 6755 7168 7170
subst 7088 7119 7089 7136 7171
subst 7088 7089 6756 7118 7172
refl 1021
law 7174
subst 7087 1019 6756 7173 7175
subst 6754 7080 6757 7085 7176
subst 6754 6757 6686 7079 7177
refl 1022
law 7179
subst 6753 1021 6686 7178 7180
subst 6240 6687 6252 6752 7181
subst 6240 6252 1026 6682 7182
gen 7183
gen 7184
gen 7185
gen 7186
mp 1031 6235 7187
intro 7188
imp 1000 4941
all 7190
imp 7191 89
all 7192
imp 7193 89
imp 204 7194
all 7195
spec 7195 1 1337
spec 92 1 1337
mp 92 7197 7198
intro 7199
imp 628 4941
all 7201
imp 7202 89
all 7203
imp 7204 89
imp 292 7205
imp 7195 7206
all 7207
= 7 0
imp 7209 89
all 7210
imp 7211 89
imp 7212 1009
all 7213
imp 7214 89
all 7215
imp 7216 89
imp 97 7217
ind 7195
* 6 112
s 7220
* 7221 1
* 238 0
s 7223
= 7222 7224
imp 7225 89
all 7226
imp 7227 89
imp 7212 7228
all 7229
spec 7215 0 1337
spec 181 1 1337
imp 97 186
imp 236 7233
= 330 17
imp 7235 89
all 7236
imp 7237 89
imp 108 2811
imp 7238 7239
all 7240
spec 125 193 1337
spec 7241 0 7242
spec 7234 1 7243
mp 7212 7244 1337
spec 97 1 1337
mp 97 7245 7246
mp 180 7232 7247
intro 7248
dne 7249
intro 7250
gen 7251
mp 7230 7231 7252
intro 7253
intro 7254
mp 7218 7219 7255
spec 4877 5 4878
mp 102 7257 4880
mp 292 7258 1337
mp 204 1337 7259
= 7 420
imp 7261 89
all 7262
imp 7263 89
* 4354 17
s 7265
= 4951 7266
imp 7267 89
all 7268
imp 7269 89
imp 7264 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
* 961 5
= 7276 5165
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
= 113 112
imp 7283 89
all 7284
imp 7285 89
* 1071 5
= 7287 5177
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 1471 7294
imp 5107 7295
imp 4352 7296
imp 4345 7297
imp 3876 4402
imp 308 7299
all 7300
* 1148 5
s 5203
= 7302 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 292 7310
imp 4483 7311
imp 7301 7312
imp 4398 7313
all 7314
= 304 309
imp 7316 89
all 7317
imp 7318 89
= 59 400
imp 7320 89
all 7321
imp 7322 89
imp 562 7323
imp 308 7324
all 7325
* 1180 5
* 3550 1
s 7328
= 7327 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 292 7336
imp 956 7337
imp 7326 7338
imp 7319 7339
all 7340
all 7341
spec 977 112 1337
spec 7342 17 7343
spec 7315 17 7344
spec 7298 5 7345
mp 945 7346 1337
mp 952 7347 1337
spec 92 17 1337
mp 7286 7348 7349
mp 1201 7350 1337
= 7 531
imp 7352 89
all 7353
imp 7354 89
* 5308 17
s 7356
= 5340 7357
imp 7358 89
all 7359
imp 7360 89
imp 7355 7361
all 7362
imp 7363 89
all 7364
imp 7365 89
= 7 748
imp 7367 89
all 7368
imp 7369 89
* 4626 1
* 4657 17
s 7372
= 7371 7373
imp 7374 89
all 7375
imp 7376 89
imp 7370 7377
all 7378
imp 7379 89
all 7380
imp 7381 89
* 127 7357
+ 7383 17
* 5308 7384
s 7385
= 5340 7386
imp 7387 89
all 7388
imp 7389 89
imp 7355 7390
all 7391
* 17 5165
+ 7393 1
spec 7380 7394 1337
* 1180 1
= 7396 5
imp 7397 89
all 7398
imp 7399 89
s 5418
* 5005 7401
* 112 7401
+ 7403 5
* 4354 7404
s 7405
= 1 7386
* 5308 1
s 7408
* 127 7409
+ 7410 1
* 5308 7411
s 7412
* 5310 7409
= 7413 7414
* 4657 1
s 7416
* 5 7417
+ 7418 1
* 4657 7419
s 7420
* 4657 5
s 7422
* 7423 7417
= 7421 7424
all 7425
spec 988 4354 1337
spec 7426 112 7427
spec 7415 5 7428
refl 7406
law 7430
subst 7407 7406 7402 7429 7431
= 1 127
imp 7433 89
* 5310 7357
= 5340 7435
imp 7436 89
all 7437
imp 7438 89
* 4657 252
s 7440
= 7396 7441
imp 7442 89
all 7443
imp 7444 89
* 7441 5
= 7396 7446
imp 7447 89
all 7448
imp 7449 89
imp 7445 7450
= 5260 17
imp 7452 89
all 7453
imp 7454 89
= 5260 69
imp 7456 89
all 7457
imp 7458 89
imp 7455 7459
all 7460
* 193 395
s 7462
spec 893 7463 1337
spec 7461 5005 7464
spec 7451 7401 7465
= 7 252
imp 7467 89
all 7468
imp 7469 89
= 7371 7441
imp 7471 89
all 7472
imp 7473 89
imp 5337 7474
spec 7475 1 1337
spec 210 1 1337
spec 209 127 7477
spec 896 1 1337
spec 895 127 7479
mp 7355 7480 1337
mp 3713 7478 7481
mp 7434 7482 1337
mp 7470 7476 7483
mp 5344 7466 7484
mp 7439 1337 7485
intro 7486
* 4657 112
s 7488
* 7441 7489
= 7371 7490
imp 7491 89
all 7492
imp 7493 89
subst 1516 1 127 1337 1518
* 748 400
s 7496
* 7497 1
= 7498 5
imp 7499 89
all 7500
imp 7501 89
* 7401 5005
= 1 7435
* 5310 1
* 1 5310
= 7505 7506
spec 66 5005 1337
spec 7507 7401 7508
refl 7402
law 7510
subst 7504 7402 7503 7509 7511
* 3520 1
= 7513 7357
imp 7514 89
all 7515
imp 7516 89
= 7498 7489
imp 7518 89
all 7519
imp 7520 89
* 7489 5
= 7498 7522
imp 7523 89
all 7524
imp 7525 89
imp 7521 7526
* 1830 511
s 7528
* 7529 1
= 7530 17
imp 7531 89
all 7532
imp 7533 89
= 7530 69
imp 7535 89
all 7536
imp 7537 89
imp 7534 7538
all 7539
spec 893 3491 1337
spec 7540 7401 7541
spec 7527 5005 7542
* 3491 17
= 7544 7401
spec 7515 17 1337
mp 7545 7546 1337
intro 7547
mp 7517 7543 7548
subst 7502 7503 7402 7512 7549
subst 7494 127 1 7495 7550
mp 7439 1337 7551
intro 7552
mp 7434 7487 7553
intro 7554
dne 7555
subst 7400 7402 7406 7432 7556
intro 7557
gen 7558
mp 7392 7395 7559
intro 7560
mp 7382 1337 7561
intro 7562
gen 7563
mp 7279 1337 7564
intro 7565
dne 7566
mp 7366 1337 7567
intro 7568
gen 7569
mp 7282 7351 7570
intro 7571
dne 7572
mp 7275 1337 7573
intro 7574
gen 7575
mp 7193 7260 7576
intro 7577
dne 7578
intro 7579
intro 7580
gen 7581
mp 7208 7256 7582
mp 7196 7200 7583
intro 7584
intro 7585
gen 7586
gen 7587
mp 1018 7189 7588
intro 7589
s 148
* 17 7591
+ 7592 5
* 112 7593
s 7594
= 7595 1
* 17 17
* 5 7597
* 1 7598
* 1 17
+ 7600 1307
+ 7599 7601
+ 51 7602
s 934
* 7604 7591
= 1 7605
= 7605 1
+ 51 1307
+ 51 7600
* 7608 7609
+ 51 6242
+ 51 355
* 7611 7612
= 7613 1
+ 7599 1307
+ 7609 7615
* 5 6245
+ 7617 6242
+ 7612 7618
= 7619 1
+ 7600 7615
+ 51 7621
+ 355 7618
+ 51 7623
= 7624 304
+ 7617 1
+ 355 7626
+ 355 1
+ 7617 7628
= 7627 7629
+ 2544 8
+ 2544 1
+ 5 7632
= 7631 7633
all 7634
spec 34 7600 1337
spec 7635 7599 7636
spec 7630 1307 7637
refl 7622
law 7639
subst 7625 7621 7602 7638 7640
+ 7612 1
+ 51 7628
= 7642 7643
+ 5767 1
= 7645 7095
all 7646
spec 23 51 1337
spec 7647 7600 7648
spec 7644 7615 7649
subst 7620 7622 7603 7641 7650
* 51 7609
* 1307 7609
+ 7652 7653
* 51 7612
* 6242 7612
+ 7655 7656
= 7657 1
+ 7609 7653
+ 7612 7656
= 7660 7642
= 7656 1
+ 1307 7599
+ 6242 1
+ 1 6242
= 7664 7665
spec 15 1307 1337
spec 7666 7599 7667
* 1307 7600
+ 6559 7669
* 6242 51
* 6242 355
+ 7671 7672
= 7673 1
+ 1307 7669
+ 6242 7672
= 7676 7664
= 7672 1
* 1 7597
* 5 7679
* 5 6244
* 17 7681
= 7682 1
* 64 7597
spec 6568 7597 6569
* 59 7597
* 69 6244
* 1 6244
= 7687 7688
= 70 7600
spec 66 5 1337
spec 7690 1 7691
refl 7686
law 7693
subst 7689 59 64 7692 7694
= 1 7687
* 148 1
* 112 59
= 7697 7698
all 7699
spec 86 5 1337
spec 7700 1 7701
spec 84 7597 7702
subst 7696 7686 7680 7703 7694
subst 7683 7686 7684 7695 7704
subst 7683 7684 7599 7685 7705
* 17 7600
* 5 7707
* 112 355
* 17 7709
= 7710 70
= 7709 1
* 7600 17
* 355 1
* 5 882
= 7714 7715
spec 85 17 6109
spec 7716 17 7717
* 70 17
* 148 112
= 7720 798
= 882 798
spec 66 17 1337
spec 7722 1 7723
refl 7719
law 7725
subst 7721 70 7600 7724 7726
= 1 7720
spec 6498 1 6499
spec 7699 17 7729
subst 7728 7719 7707 7730 7726
subst 7712 7719 7713 7727 7731
subst 7712 7713 7679 7718 7732
refl 7708
law 7734
subst 7711 7707 7679 7733 7735
* 17 882
= 6586 7737
spec 7700 17 7701
spec 7738 7600 7739
subst 7678 7708 7680 7736 7740
subst 7678 7680 7599 7706 7741
refl 7675
law 7743
subst 7677 7669 7599 7742 7744
+ 1 7672
= 7673 7746
spec 53 1307 1337
refl 7670
law 7749
subst 7747 6559 1307 7748 7750
subst 7674 7675 7663 7745 7751
* 6242 304
+ 7671 6586
= 7753 7754
* 6265 8
* 6265 5
+ 7757 6492
= 7756 7758
all 7759
spec 74 1307 1337
spec 7760 51 7761
spec 7755 7600 7762
subst 7662 7670 7663 7752 7763
subst 7662 7663 7615 7668 7764
refl 7659
law 7766
subst 7661 7653 7615 7765 7767
+ 1 7656
= 7657 7769
= 7655 1
* 51 51
* 51 7600
+ 7772 7773
* 51 355
+ 7772 7775
= 7776 1
+ 51 7773
+ 51 7775
= 7779 304
spec 56 7600 1337
refl 7778
law 7782
subst 7780 7773 7600 7781 7783
+ 1 7775
= 7776 7785
spec 56 51 1337
refl 7774
law 7788
subst 7786 7772 51 7787 7789
subst 7777 7778 7609 7784 7790
* 51 304
+ 7772 55
= 7792 7793
spec 7064 51 7065
spec 7794 7600 7795
subst 7771 7774 7609 7791 7796
refl 7654
law 7798
subst 7770 7652 7609 7797 7799
subst 7658 7659 7616 7768 7800
* 7611 1
+ 55 6586
= 7802 7803
spec 5771 1307 5772
spec 7804 7609 7805
subst 7614 7654 7616 7801 7806
subst 7614 7616 7603 7651 7807
* 7608 979
* 7611 7591
= 7810 7802
= 7591 1
+ 7600 51
+ 1 355
= 7628 7814
spec 15 7600 1337
spec 7815 51 7816
s 7600
+ 355 51
= 1 7819
= 7819 1
+ 7600 0
s 7822
+ 355 0
s 7824
= 7825 193
add0 7600
law 7827
refl 7823
law 7829
subst 7826 7822 7600 7828 7830
addS 7600 0
law 7832
subst 7821 7823 7818 7831 7833
refl 7813
law 7835
subst 7820 7813 7818 7834 7836
= 7591 193
refl 979
law 7839
subst 7838 70 7600 7724 7840
subst 7812 7818 7813 7837 7841
subst 7812 7813 7609 7817 7842
refl 7809
law 7844
subst 7811 979 7609 7843 7845
* 1 7591
= 7605 7847
= 7604 1
+ 1307 51
spec 7666 51 7667
s 1307
+ 6242 51
= 1 7853
= 7853 1
+ 1307 0
s 7856
+ 6242 0
s 7858
= 7859 193
add0 1307
law 7861
refl 7857
law 7863
subst 7860 7856 1307 7862 7864
addS 1307 0
law 7866
subst 7855 7857 7852 7865 7867
refl 7850
law 7869
subst 7854 7850 7852 7868 7870
= 7604 193
spec 7722 5 7723
refl 984
law 7874
subst 7872 69 1307 7873 7875
subst 7849 7852 7850 7871 7876
subst 7849 7850 7608 7851 7877
refl 985
law 7879
subst 7848 984 7608 7878 7880
subst 7607 7809 7610 7846 7881
subst 7607 7610 7603 7808 7882
subst 7606 985 7603 7883 7880
+ 7602 51
+ 355 6242
+ 7617 7886
+ 7887 51
= 7888 1
+ 51 7601
+ 7599 7890
+ 7617 304
+ 51 7626
= 7892 7893
* 17 6268
+ 7895 8
+ 7895 1
+ 5 7897
= 7896 7898
all 7899
spec 34 7599 1337
spec 7900 51 7901
spec 7894 7601 7902
+ 7601 51
+ 7599 7904
+ 7886 51
+ 7617 7906
= 7907 7626
= 7906 1
+ 7600 7608
+ 355 304
= 7911 7643
spec 7635 51 7636
spec 7912 1307 7913
+ 7600 7850
+ 355 7853
= 7916 7628
refl 7915
law 7918
subst 7917 7850 7608 7851 7919
+ 7886 1
+ 355 7664
= 7921 7922
+ 2544 5
+ 7924 1
= 7925 7631
all 7926
spec 23 7600 1337
spec 7927 1307 7928
spec 7923 51 7929
subst 7909 7915 7910 7920 7930
subst 7909 7910 7890 7914 7931
refl 7905
law 7933
subst 7908 7904 7890 7932 7934
+ 7887 1
+ 7617 7921
= 7936 7937
+ 7895 5
+ 7939 1
= 7940 7896
all 7941
spec 23 7599 1337
spec 7942 7601 7943
spec 7938 51 7944
subst 7889 7905 7891 7935 7945
subst 7889 7891 7603 7903 7946
s 7602
= 1 7888
+ 7602 0
s 7950
+ 7887 0
s 7952
= 7953 193
add0 7602
law 7955
refl 7951
law 7957
subst 7954 7950 7602 7956 7958
addS 7602 0
law 7960
subst 7889 7951 7948 7959 7961
refl 7885
law 7963
subst 7949 7885 7948 7962 7964
= 7595 193
= 7594 1
* 1 1307
+ 7968 5
+ 1 7969
* 17 7970
* 5 6242
+ 7972 17
+ 5 7973
* 112 7974
= 7975 1
* 17 7969
+ 70 7977
* 112 7973
+ 148 7979
= 7980 1
+ 7600 7977
+ 355 7979
= 7983 7628
= 7979 1
* 17 7968
+ 7986 69
* 112 7972
+ 7988 934
= 7989 1
+ 7599 69
+ 7617 934
= 7992 7626
refl 7991
law 7994
subst 7993 69 1307 7873 7995
+ 1 934
= 7989 7997
= 7988 1
* 17 1307
* 1 8000
* 5 6953
= 8002 59
= 6953 1
* 1307 17
spec 7738 17 7739
* 69 17
= 6959 798
refl 8007
law 8009
subst 8008 69 1307 7873 8010
= 1 6959
* 934 1
* 112 70
= 8013 8014
spec 6498 5 6499
spec 8015 17 8016
subst 8012 8007 8000 8017 8010
subst 8004 8007 8005 8011 8018
subst 8004 8005 7598 8006 8019
refl 8001
law 8021
subst 8003 8000 7598 8020 8022
* 7600 1307
spec 7716 1307 7717
* 70 1307
* 148 6242
= 8027 6243
refl 8026
law 8029
subst 8028 70 7600 7724 8030
= 1 8027
spec 7699 1307 7729
subst 8032 8026 7986 8033 8030
subst 7999 8026 8024 8031 8034
subst 7999 8024 8001 8025 8035
subst 7999 8001 7599 8023 8036
refl 7987
law 8038
subst 7998 7986 7599 8037 8039
subst 7990 7991 7615 7996 8040
+ 7972 1
* 112 8042
+ 7988 882
= 8043 8044
spec 6465 7968 6466
spec 8045 5 8046
subst 7985 7987 7615 8041 8047
refl 7982
law 8049
subst 7984 7977 7615 8048 8050
+ 1 7979
= 7980 8052
refl 7978
law 8054
subst 8053 70 7600 7724 8055
subst 7981 7982 7621 8051 8056
spec 6465 1 6466
spec 5615 7969 8058
subst 7976 7978 7621 8057 8059
subst 7976 7621 7602 7638 8060
= 7594 882
= 7593 1
+ 7969 1
+ 7973 5
= 8065 1
+ 7968 13
+ 7972 8
+ 5 8042
= 8068 8069
* 17 6265
+ 8071 8
+ 8071 1
+ 5 8073
= 8072 8074
all 8075
spec 34 7968 1337
spec 8076 1 8077
spec 8070 5 8078
+ 7968 8
+ 7972 18
= 8081 8042
refl 8080
law 8083
subst 8082 8 13 5817 8084
+ 7973 1
+ 7972 25
= 8086 8087
+ 8071 5
+ 8089 1
= 8090 8072
all 8091
spec 23 7968 1337
spec 8092 5 8093
spec 8088 1 8094
subst 8066 8080 8067 8085 8095
subst 8066 8067 7970 8079 8096
= 7593 13
= 7592 1
* 5 7609
* 17 7612
= 8101 1
+ 5 7968
spec 4914 7968 4915
* 5 7600
+ 5599 8105
* 17 355
+ 5602 8107
= 8108 1
+ 5 8105
+ 17 8107
= 8111 25
= 8107 1
* 64 17
spec 6568 17 6569
* 59 17
* 69 112
= 8117 798
refl 8116
law 8119
subst 8118 59 64 7692 8120
= 1 8117
spec 84 17 7702
subst 8122 8116 8105 8123 8120
subst 8113 8116 8114 8121 8124
subst 8113 8114 7968 8115 8125
refl 8110
law 8127
subst 8112 8105 7968 8126 8128
+ 1 8107
= 8108 8130
refl 8106
law 8132
subst 8131 5599 5 5625 8133
subst 8109 8110 8103 8129 8134
spec 5632 7600 5633
subst 8102 8106 8103 8135 8136
subst 8102 8103 7969 8104 8137
= 7592 70
refl 980
law 8140
subst 8139 979 7609 7843 8141
subst 8099 8100 7969 8138 8142
refl 981
law 8144
subst 8098 980 7969 8143 8145
subst 8063 8064 7970 8097 8146
refl 982
law 8148
subst 8062 981 7970 8147 8149
subst 7967 7971 7602 8061 8150
refl 983
law 8152
subst 7966 982 7602 8151 8153
subst 7596 7948 7885 7965 8154
subst 7596 7885 7603 7947 8155
subst 7596 7603 985 7884 8156
gen 8157
gen 8158
gen 8159
mp 989 7590 8160
intro 8161
* 2826 5
* 3491 1
s 8164
= 8163 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
= 58 252
imp 8173 89
all 8174
spec 4351 193 1337
spec 483 1 1337
mp 483 8176 8177
= 113 127
imp 8179 89
all 8180
imp 8181 89
imp 1117 186
imp 4190 8183
spec 7241 17 7242
spec 8184 112 8185
+ 193 5
= 8187 17
spec 998 5 1337
+ 6 17
= 8190 1
+ 51 13
+ 168 5
= 1 8193
= 8193 1
+ 51 17
+ 8196 5
= 8197 1
+ 51 18
= 8199 304
refl 7095
law 8201
subst 8200 8 13 5817 8202
+ 8196 1
+ 51 25
= 8204 8205
spec 7647 5 7648
spec 8206 1 8207
subst 8198 7095 8192 8203 8208
= 8193 13
= 168 1
+ 5 51
spec 4914 51 4915
+ 17 51
= 1 8214
= 8214 1
+ 5 0
s 8217
+ 17 0
s 8219
= 8220 193
add0 5
law 8222
refl 8218
law 8224
subst 8221 8217 5 8223 8225
addS 5 0
law 8227
subst 8216 8218 6 8226 8228
refl 8212
law 8230
subst 8215 8212 6 8229 8231
subst 8211 8212 5767 8213 8232
refl 7
law 8234
subst 8210 6 5767 8233 8235
subst 8195 7645 8192 8209 8236
subst 8194 7 8192 8237 8235
+ 304 5
spec 7647 1 7648
spec 7646 5 8240
= 8190 42
= 6 1
+ 1 51
spec 15 1 1337
spec 14 51 8245
= 1 8212
= 8212 1
+ 1 0
s 8249
= 8218 193
add0 1
law 8252
refl 8250
law 8254
subst 8251 8249 1 8253 8255
addS 1 0
law 8257
subst 8248 8250 193 8256 8258
refl 8244
law 8260
subst 8247 8244 193 8259 8261
subst 8243 8244 304 8246 8262
refl 8187
law 8264
subst 8242 193 304 8263 8265
subst 8191 8239 8192 8241 8266
subst 8191 8192 7 8238 8267
subst 8191 7 17 1337 8268
mp 8188 8189 8269
intro 8270
mp 1000 8186 8271
mp 8182 8272 1337
mp 1471 8178 8273
* 4504 5
s 7513
= 8275 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
* 2826 1
* 2825 2825
* 2825 8285
s 8286
= 8284 8287
imp 8288 89
all 8289
= 304 2825
imp 8291 89
all 8292
imp 8293 89
spec 932 957 1337
= 304 421
imp 8296 89
all 8297
imp 8298 89
imp 308 8299
imp 5111 8300
spec 816 168 1337
spec 8301 252 8302
mp 1748 8303 5142
mp 4398 8304 1337
mp 8294 8295 8305
* 531 400
s 8307
* 8308 5
s 7498
= 8309 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
* 420 17
* 420 4503
* 8318 8319
+ 8320 5
* 4504 8321
= 8322 8276
imp 8323 89
all 8324
imp 8325 89
* 329 5
* 329 2825
* 8327 8328
+ 8329 1
spec 8315 8330 1337
* 2826 8330
* 3491 8329
s 8333
= 8332 8334
spec 8324 8329 1337
= 8322 1
* 2826 8329
+ 8338 8284
* 4504 8320
+ 8340 8275
= 8341 1
+ 8338 8287
* 4503 4503
* 4503 8344
s 8345
+ 8340 8346
= 8347 1
* 1070 8329
s 8349
+ 8338 8350
* 3404 8320
s 8352
+ 8340 8353
= 8354 1
+ 2826 1070
* 8356 8329
s 8357
+ 4504 3404
* 8359 8320
s 8360
* 1 8320
s 8362
= 8361 8363
= 1 3520
= 3520 1
+ 329 168
* 8367 395
s 8368
+ 420 329
* 8370 309
s 8371
= 8372 1
+ 2825 1070
s 8374
= 1 8359
+ 4504 1
+ 4503 1
s 8378
= 8377 8379
spec 11 2825 1337
spec 8380 1070 8381
refl 8356
law 8383
subst 8376 8356 8375 8382 8384
= 8372 193
* 8370 1
+ 600 616
= 8387 8388
+ 531 5
* 8390 1
* 531 1
+ 8392 59
= 8391 8393
all 8394
spec 80 329 1337
spec 8395 168 8396
spec 8389 395 8397
refl 8369
law 8399
subst 8386 8368 8374 8398 8400
subst 8373 8375 8356 8385 8401
* 1 309
s 8403
= 3520 8404
+ 329 17
s 8406
= 1 8370
addS 329 17
law 8409
refl 8367
law 8411
subst 8408 8367 8407 8410 8412
= 531 193
+ 420 112
= 1 8415
refl 8406
law 8417
subst 8416 8406 127 1337 8418
refl 420
law 8420
subst 8414 127 8406 8419 8421
subst 5779 8407 8367 8413 8422
refl 3491
law 8424
subst 8405 420 8367 8423 8425
subst 8366 8369 8356 8402 8426
subst 8365 3491 8356 8427 8425
refl 8358
law 8429
subst 8364 8356 3491 8428 8430
+ 8338 8349
s 8432
+ 8340 8352
s 8434
= 8435 193
= 1 8360
* 8359 1
* 4504 1
* 3404 1
+ 8439 8440
= 8438 8441
+ 8308 5
* 8443 1
* 8308 1
+ 8445 59
= 8444 8446
all 8447
spec 80 2826 1337
spec 8448 1070 8449
spec 8442 8329 8450
refl 8357
law 8452
subst 8437 8357 8432 8451 8453
refl 8433
law 8455
subst 8436 8432 8357 8454 8456
addS 8338 8349
law 8458
subst 8355 8433 8358 8457 8459
subst 8355 8358 8334 8431 8460
+ 8340 193
= 8347 8462
= 1 8352
= 8352 1
* 168 8327
* 395 8328
* 8466 8467
* 309 8319
* 1 8469
= 8470 8345
* 329 8318
= 1 8472
= 8472 1
* 168 5
* 329 8475
* 329 17
* 420 8477
= 8478 600
refl 8476
law 8480
subst 8479 8475 395 1337 8481
+ 7972 355
+ 1307 8483
+ 5 8484
= 1 8478
= 8478 1
+ 5 1307
* 6406 8488
* 5748 6247
= 8490 1
+ 8488 8483
+ 6247 1
+ 17 7664
= 8493 8494
spec 5504 1307 5505
spec 8495 8483 8496
* 51 8488
* 112 8488
+ 8498 8499
* 51 6247
* 127 6247
+ 8501 8502
= 8503 1
+ 8488 8499
+ 6247 8502
= 8506 8493
= 8502 1
+ 355 7972
+ 1 2544
= 7632 8510
spec 15 355 1337
spec 8511 7972 8512
* 112 1307
+ 148 8514
* 127 6242
+ 146 8516
= 8517 1
+ 355 8514
+ 2544 8516
= 8520 7632
= 8516 1
* 5 934
* 17 6236
= 8524 70
refl 8523
law 8526
subst 8525 934 6242 6660 8527
* 355 17
* 2544 1
* 17 6112
= 8530 8531
spec 7700 112 7701
spec 8532 17 8533
* 148 17
* 146 112
= 8536 798
refl 8535
law 8538
subst 8537 148 355 6994 8539
= 1 8536
* 146 1
* 127 70
= 8542 8543
spec 6969 5 6970
spec 8544 17 8545
subst 8541 8535 8514 8546 8539
subst 8522 8535 8529 8540 8547
subst 8522 8529 8523 8534 8548
subst 8522 8523 7972 8528 8549
refl 8519
law 8551
subst 8521 8514 7972 8550 8552
+ 1 8516
= 8517 8554
refl 8515
law 8556
subst 8555 148 355 6994 8557
subst 8518 8519 8509 8553 8558
* 127 25
+ 146 6112
= 8560 8561
* 252 8
+ 6114 5764
= 8563 8564
all 8565
spec 74 112 1337
spec 8566 5 8567
spec 8562 1307 8568
subst 8508 8515 8509 8559 8569
subst 8508 8509 8483 8513 8570
refl 8505
law 8572
subst 8507 8499 8483 8571 8573
+ 1 8502
= 8503 8575
= 8501 1
* 51 1307
+ 218 8578
+ 2721 7039
= 8580 1
+ 5 8578
+ 17 7039
= 8583 25
spec 56 1307 1337
refl 8582
law 8586
subst 8584 8578 1307 8585 8587
+ 1 7039
= 8580 8589
refl 8579
law 8591
subst 8590 218 5 7053 8592
subst 8581 8582 8488 8588 8593
spec 7060 1307 7066
subst 8577 8579 8488 8594 8595
refl 8500
law 8597
subst 8576 8498 8488 8596 8598
subst 8504 8505 8492 8574 8599
spec 7160 8488 7161
subst 8491 8500 8492 8600 8601
subst 8491 8492 8485 8497 8602
* 6406 8475
* 5748 8477
= 8605 7158
= 8477 1
* 8196 5
* 6406 17
= 8609 1
+ 218 69
+ 2721 934
= 8612 1
+ 5 69
+ 17 934
= 8615 25
refl 8614
law 8617
subst 8616 69 1307 7873 8618
= 8612 7997
refl 8611
law 8621
subst 8620 218 5 7053 8622
subst 8613 8614 8488 8619 8623
= 7139 7142
spec 5771 17 5772
spec 8625 5 8626
subst 8610 8611 8488 8624 8627
= 8477 7600
= 329 1
spec 3993 51 3994
= 1 6614
= 6614 1
= 6619 193
add0 17
law 8635
refl 8220
law 8637
subst 8634 8219 17 8636 8638
addS 17 0
law 8640
subst 8633 8220 168 8639 8641
refl 8214
law 8643
subst 8632 8214 168 8642 8644
subst 8630 8214 8196 8631 8645
refl 8475
law 8647
subst 8629 168 8196 8646 8648
subst 8607 8608 8488 8628 8649
refl 8604
law 8651
subst 8606 8475 8488 8650 8652
* 1 8477
= 8478 8654
subst 8655 329 6406 6632 8481
subst 8487 8604 8489 8653 8656
subst 8487 8489 8485 8603 8657
subst 8486 8476 8485 8658 8481
+ 5 355
* 8196 8660
+ 17 2544
* 6406 8662
= 8663 1
+ 1307 7972
+ 8660 8665
+ 6242 8071
+ 8662 8667
= 8668 1
+ 355 8665
+ 5 8670
+ 2544 8667
+ 17 8672
= 8673 25
= 8672 1
+ 1307 8509
+ 2544 8071
+ 6242 8677
= 8678 7664
refl 8676
law 8680
subst 8679 8509 8483 8513 8681
+ 2544 7664
+ 6242 7632
= 8683 8684
+ 1219 8
+ 1219 1
+ 5 8687
= 8686 8688
all 8689
spec 34 355 1337
spec 8690 1307 8691
spec 8685 7972 8692
subst 8675 8676 8484 8682 8693
refl 8671
law 8695
subst 8674 8670 8484 8694 8696
+ 8662 1
+ 17 7632
= 8698 8699
spec 5504 355 5505
spec 8700 8665 8701
subst 8669 8671 8485 8697 8702
* 51 8660
* 17 8660
+ 8704 8705
* 51 8662
* 112 8662
+ 8707 8708
= 8709 1
+ 8660 8705
+ 8662 8708
= 8712 8698
= 8708 1
+ 69 8107
* 112 2544
+ 934 8716
= 8717 1
+ 1307 8107
+ 6242 8716
= 8720 7664
= 8716 1
* 1307 112
spec 7738 112 7739
* 934 127
= 8725 6104
refl 8117
law 8727
subst 8726 69 1307 7873 8728
= 1 8725
spec 8015 112 8016
subst 8730 8117 8107 8731 8728
subst 8722 8117 8723 8729 8732
subst 8722 8723 7972 8724 8733
refl 8719
law 8735
subst 8721 8107 7972 8734 8736
+ 1 8716
= 8717 8738
refl 8715
law 8740
subst 8739 69 1307 7873 8741
subst 8718 8719 8665 8737 8742
* 112 25
+ 934 882
= 8744 8745
spec 6465 5 6466
spec 8746 355 8747
subst 8714 8715 8665 8743 8748
refl 8711
law 8750
subst 8713 8705 8665 8749 8751
+ 1 8708
= 8709 8753
= 8707 1
+ 218 7775
* 51 2544
+ 2721 8757
= 8758 1
+ 5 7775
+ 17 8757
= 8761 25
spec 56 355 1337
refl 8760
law 8764
subst 8762 7775 355 8763 8765
+ 1 8757
= 8758 8767
refl 8756
law 8769
subst 8768 218 5 7053 8770
subst 8759 8760 8660 8766 8771
spec 7060 355 7066
subst 8755 8756 8660 8772 8773
refl 8706
law 8775
subst 8754 8704 8660 8774 8776
subst 8710 8711 8666 8752 8777
spec 8625 8660 8626
subst 8664 8706 8666 8778 8779
subst 8664 8666 8485 8703 8780
* 8196 8327
* 6406 8318
= 8783 7139
= 8318 1
* 6406 5
* 5748 17
= 8787 1
+ 218 148
+ 2721 146
= 8790 1
+ 5 148
+ 17 146
= 8793 25
refl 8792
law 8795
subst 8794 148 355 6994 8796
+ 1 146
= 8790 8798
refl 8789
law 8800
subst 8799 218 5 7053 8801
subst 8791 8792 8660 8797 8802
spec 7160 5 7161
subst 8788 8789 8660 8803 8804
= 8318 7600
refl 8327
law 8807
subst 8806 329 6406 6632 8808
subst 8785 8786 8660 8805 8809
refl 8782
law 8811
subst 8784 8327 8660 8810 8812
* 1 8318
= 8472 8814
refl 8466
law 8816
subst 8815 168 8196 8646 8817
subst 8474 8782 8661 8813 8818
subst 8474 8661 8485 8781 8819
subst 8474 8485 8476 8659 8820
subst 8474 8476 2825 8482 8821
subst 8473 8466 2825 8822 8817
* 4503 1
= 8824 8345
= 1 8469
= 8469 1
* 395 329
* 8828 2825
* 309 420
* 8830 4503
* 1 4503
= 8831 8832
* 309 1
= 8834 8403
spec 66 395 1337
spec 8835 329 8836
refl 8829
law 8838
subst 8833 8828 2825 8837 8839
= 1 8831
* 8830 1
* 309 600
= 8842 8843
* 400 5
* 8845 1
* 400 59
= 8846 8847
all 8848
spec 86 395 1337
spec 8849 329 8850
spec 8844 2825 8851
subst 8841 8829 8467 8852 8839
subst 8827 8829 8285 8840 8853
refl 8467
law 8855
subst 8826 8467 8285 8854 8856
refl 8286
law 8858
subst 8825 8285 8467 8857 8859
subst 8471 2825 8466 8823 8860
* 8318 1
* 3404 8862
* 8472 8834
= 8863 8864
* 3450 59
* 400 1
* 421 8867
= 8866 8868
all 8869
* 531 17
* 8871 59
* 532 70
= 8872 8873
all 8874
all 8875
spec 940 168 1337
spec 8876 395 8877
spec 8870 8327 8878
spec 8865 8328 8879
subst 8465 8468 8286 8861 8880
refl 8349
law 8882
subst 8464 8349 8286 8881 8883
refl 8343
law 8885
subst 8463 8286 8349 8884 8886
subst 8348 8351 8334 8461 8887
+ 8340 1
= 8341 8889
refl 8339
law 8891
subst 8890 8284 8287 1337 8892
subst 8342 8343 8334 8888 8893
+ 8320 1
* 4504 8895
+ 8340 8439
= 8896 8897
* 8308 8
+ 8309 8445
= 8899 8900
all 8901
spec 74 2826 1337
spec 8902 8329 8903
spec 8898 1 8904
subst 8337 8339 8334 8894 8905
mp 8335 8336 8906
intro 8907
mp 8326 8331 8908
intro 8909
mp 8317 1337 8910
intro 8911
gen 8912
mp 8290 8306 8913
intro 8914
dne 8915
mp 8283 1337 8916
intro 8917
gen 8918
mp 8175 8274 8919
intro 8920
dne 8921
mp 8172 1337 8922
intro 8923
gen 8924
mp 291 1337 8925
intro 8926
dne 8927
intro 8928
intro 8929
intro 8930
intro 8931
gen 8932
gen 8933
gen 8934
gen 8935
mp 978 8162 8936
intro 8937
* 6236 69
= 8939 1
* 112 83
* 112 69
* 127 8942
= 8943 1
* 112 6567
* 146 148
= 1 8946
spec 8544 70 8545
refl 936
law 8949
subst 8947 936 8945 8948 8950
= 8943 6112
= 8942 1
* 17 148
= 1 8954
= 8954 1
= 8954 70
refl 6567
law 8958
subst 8957 70 7600 7724 8959
subst 8956 8105 7968 8126 8960
subst 8955 6567 7968 8961 8959
* 17 64
= 8514 1
* 1 69
= 8523 59
refl 8965
law 8967
subst 8966 69 1307 7873 8968
* 7600 5
spec 7716 5 7717
* 70 5
= 8535 7600
refl 8972
law 8974
subst 8973 70 7600 7724 8975
= 1 8535
spec 7699 5 7729
subst 8977 8972 8963 8978 8975
subst 8964 8972 8970 8976 8979
subst 8964 8970 8965 8971 8980
subst 8964 8965 7968 8969 8981
= 8942 882
refl 83
law 8984
subst 8983 59 64 7692 8985
subst 8953 8963 7968 8982 8986
subst 8953 7968 6567 8962 8987
refl 8941
law 8989
subst 8952 83 6567 8988 8990
subst 8944 8945 936 8951 8991
spec 6968 59 6971
subst 8940 8941 936 8992 8993
gen 8994
gen 8995
gen 8996
gen 8997
mp 941 8938 8998
intro 8999
spec 923 1 1337
mp 308 9001 1337
* 168 1
* 17 7597
s 9004
= 9003 9005
imp 9006 89
all 9007
imp 9008 89
s 59
* 6 9010
= 9011 927
spec 9007 9010 1337
s 64
* 193 9014
* 1 1
* 1 9016
s 9017
= 9015 9018
* 6 5
s 9020
* 1609 9021
= 9022 1
+ 9016 9017
+ 9016 9024
+ 9016 9025
+ 1 9026
+ 1 9027
+ 1 9028
+ 51 9029
+ 51 9030
* 193 193
* 193 9032
s 9033
* 6 6
* 6 9035
s 9036
= 1 9037
= 9037 1
+ 9030 51
+ 925 926
+ 925 9041
+ 925 9042
+ 5 9043
+ 5 9044
+ 5 9045
+ 51 9046
+ 9047 51
= 9048 1
+ 9029 51
+ 51 9050
+ 9046 51
+ 51 9052
= 9053 304
= 9052 1
+ 51 9028
+ 1 9056
spec 7096 9028 7098
+ 9028 51
+ 1 9059
+ 9045 51
+ 5 9061
= 9062 8
= 9061 1
+ 51 9027
+ 1 9065
spec 7096 9027 7098
+ 9027 51
+ 1 9068
+ 9044 51
+ 5 9070
= 9071 8
= 9070 1
+ 51 9026
+ 1 9074
spec 7096 9026 7098
+ 9026 51
+ 1 9077
+ 9043 51
+ 5 9079
= 9080 8
= 9079 1
+ 51 9025
+ 9016 9083
+ 925 304
+ 925 1
+ 51 9086
= 9085 9087
+ 7597 8
+ 7597 1
+ 5 9090
= 9089 9091
all 9092
spec 34 9016 1337
spec 9093 51 9094
spec 9088 9025 9095
+ 9025 51
+ 9016 9097
+ 9042 51
+ 925 9099
= 9100 9086
= 9099 1
+ 51 9024
+ 9016 9103
spec 9088 9024 9095
+ 9024 51
+ 9016 9106
+ 9041 51
+ 925 9108
= 9109 9086
= 9108 1
+ 51 9017
+ 9016 9112
spec 9088 9017 9095
+ 9017 51
+ 9016 9115
+ 926 51
+ 925 9117
= 9118 9086
+ 926 1
+ 1 926
= 9120 9121
spec 15 9017 1337
spec 9122 51 9123
refl 9116
law 9125
subst 9119 9115 9112 9124 9126
+ 9041 1
+ 925 9120
= 9128 9129
+ 7597 5
+ 9131 1
= 9132 9089
all 9133
spec 23 9016 1337
spec 9134 9017 9135
spec 9130 51 9136
subst 9111 9116 9113 9127 9137
subst 9111 9113 9103 9114 9138
refl 9107
law 9140
subst 9110 9106 9103 9139 9141
+ 9042 1
+ 925 9128
= 9143 9144
spec 9134 9024 9135
spec 9145 51 9146
subst 9102 9107 9104 9142 9147
subst 9102 9104 9083 9105 9148
refl 9098
law 9150
subst 9101 9097 9083 9149 9151
+ 9043 1
+ 925 9143
= 9153 9154
spec 9134 9025 9135
spec 9155 51 9156
subst 9082 9098 9084 9152 9157
subst 9082 9084 9074 9096 9158
refl 9078
law 9160
subst 9081 9077 9074 9159 9161
+ 9044 1
+ 5 9153
= 9163 9164
spec 22 9026 5547
spec 9165 51 9166
subst 9073 9078 9075 9162 9167
subst 9073 9075 9065 9076 9168
refl 9069
law 9170
subst 9072 9068 9065 9169 9171
+ 9045 1
+ 5 9163
= 9173 9174
spec 22 9027 5547
spec 9175 51 9176
subst 9064 9069 9066 9172 9177
subst 9064 9066 9056 9067 9178
refl 9060
law 9180
subst 9063 9059 9056 9179 9181
+ 9046 1
+ 5 9173
= 9183 9184
spec 22 9028 5547
spec 9185 51 9186
subst 9055 9060 9057 9182 9187
subst 9055 9057 9030 9058 9188
refl 9051
law 9190
subst 9054 9050 9030 9189 9191
+ 9047 1
+ 51 9183
= 9193 9194
spec 7647 9029 7648
spec 9195 51 9196
subst 9049 9051 9031 9192 9197
s 9030
= 1 9048
+ 9030 0
s 9201
+ 9047 0
s 9203
= 9204 193
add0 9030
law 9206
refl 9202
law 9208
subst 9205 9201 9030 9207 9209
addS 9030 0
law 9211
subst 9049 9202 9199 9210 9212
refl 9040
law 9214
subst 9200 9040 9199 9213 9215
= 9037 193
= 9036 1
+ 1 9016
+ 1 9219
+ 51 9220
* 304 9221
+ 5 925
+ 5 9223
+ 51 9224
* 5767 9225
= 9226 1
+ 1 9025
+ 9221 9228
+ 5 9042
+ 9225 9230
= 9231 1
+ 9220 9228
+ 51 9233
+ 9224 9230
+ 51 9235
= 9236 304
= 9235 1
+ 9219 9228
+ 1 9239
+ 9223 9230
+ 5 9241
= 9242 8
= 9241 1
+ 9016 9228
+ 1 9245
+ 925 9230
+ 5 9247
= 9248 8
+ 925 8
+ 5 9086
= 9250 9251
spec 9093 1 9094
spec 9252 9025 9253
refl 9246
law 9255
subst 9249 9245 9027 9254 9256
+ 9223 1
= 9258 9251
spec 22 9016 5547
spec 9259 9228 9260
subst 9244 9246 9028 9257 9261
refl 9240
law 9263
subst 9243 9239 9028 9262 9264
+ 9224 1
+ 5 9258
= 9266 9267
spec 22 9219 5547
spec 9268 9228 9269
subst 9238 9240 9029 9265 9270
refl 9234
law 9272
subst 9237 9233 9029 9271 9273
+ 9225 1
+ 51 9266
= 9275 9276
spec 7647 9220 7648
spec 9277 9228 9278
subst 9232 9234 9030 9274 9279
* 51 9221
* 1 9221
+ 9281 9282
* 51 9225
* 5 9225
+ 9284 9285
= 9286 1
+ 9221 9282
+ 9225 9285
= 9289 9275
= 9285 1
* 1 9220
+ 52 9292
* 5 9224
+ 5599 9294
= 9295 1
+ 1 9292
+ 5 9294
= 9298 8
= 9294 1
* 1 9219
+ 9016 9301
* 5 9223
+ 925 9303
= 9304 9086
* 5 8
+ 925 59
= 9306 9307
spec 73 1 5653
spec 9308 9016 9309
refl 9302
law 9311
subst 9305 9301 9024 9310 9312
spec 9308 9219 9309
subst 9300 9302 9025 9313 9314
refl 9297
law 9316
subst 9299 9292 9025 9315 9317
+ 1 9294
= 9295 9319
refl 9293
law 9321
subst 9320 52 1 5661 9322
subst 9296 9297 9228 9318 9323
spec 5668 9220 5669
subst 9291 9293 9228 9324 9325
refl 9288
law 9327
subst 9290 9282 9228 9326 9328
+ 1 9285
= 9286 9330
= 9284 1
* 51 9220
+ 7772 9333
* 51 9224
+ 7772 9335
= 9336 1
+ 51 9333
+ 51 9335
= 9339 304
= 9335 1
* 51 9219
+ 55 9342
* 51 9223
+ 218 9344
= 9345 1
+ 1 9342
+ 5 9344
= 9348 8
= 9344 1
* 51 9016
+ 55 9351
* 51 925
+ 218 9353
= 9354 1
+ 1 9351
+ 5 9353
= 9357 8
spec 56 9016 1337
refl 9356
law 9360
subst 9358 9351 9016 9359 9361
+ 1 9353
= 9354 9363
refl 9352
law 9365
subst 9364 55 1 6171 9366
subst 9355 9356 9219 9362 9367
spec 7064 1 7065
spec 7063 9016 9369
subst 9350 9352 9219 9368 9370
refl 9347
law 9372
subst 9349 9342 9219 9371 9373
+ 1 9344
= 9345 9375
refl 9343
law 9377
subst 9376 55 1 6171 9378
subst 9346 9347 9220 9374 9379
spec 7063 9219 9369
subst 9341 9343 9220 9380 9381
refl 9338
law 9383
subst 9340 9333 9220 9382 9384
+ 1 9335
= 9336 9386
refl 9334
law 9388
subst 9387 7772 51 7787 9389
subst 9337 9338 9221 9385 9390
spec 7794 9220 7795
subst 9332 9334 9221 9391 9392
refl 9283
law 9394
subst 9331 9281 9221 9393 9395
subst 9287 9288 9229 9329 9396
spec 5771 1 5772
spec 5770 9221 9398
subst 9227 9283 9229 9397 9399
subst 9227 9229 9030 9280 9400
* 304 9032
* 5767 9035
= 9403 5768
= 9035 1
* 304 304
* 5767 5767
= 9407 1
+ 304 9219
spec 7646 9219 8240
* 1 304
+ 7792 9411
* 51 5767
* 5 5767
+ 9413 9414
= 9415 1
+ 304 9411
+ 5767 9414
= 9418 7645
= 9414 1
+ 52 9016
+ 5599 925
+ 1 925
= 9422 9423
refl 9421
law 9425
subst 9424 52 1 5661 9426
spec 5668 1 5669
subst 9420 9421 9219 9427 9428
refl 9417
law 9430
subst 9419 9411 9219 9429 9431
+ 1 9414
= 9415 9433
= 9413 1
+ 7772 218
= 9436 1
+ 51 55
+ 51 218
= 9439 304
refl 9438
law 9441
subst 9440 55 1 6171 9442
+ 1 218
= 9436 9444
refl 7793
law 9446
subst 9445 7772 51 7787 9447
subst 9437 9438 304 9443 9448
spec 7794 1 7795
subst 9435 7793 304 9449 9450
refl 9412
law 9452
subst 9434 7792 304 9451 9453
subst 9416 9417 9409 9432 9454
spec 5770 304 9398
subst 9408 9412 9409 9455 9456
subst 9408 9409 9221 9410 9457
* 304 193
* 5767 6
= 9460 5768
refl 9459
law 9462
subst 9461 193 304 8263 9463
* 1 6
= 9035 9465
refl 9032
law 9467
subst 9466 193 304 8263 9468
subst 9405 9459 9406 9464 9469
subst 9405 9406 9221 9458 9470
refl 9402
law 9472
subst 9404 9032 9221 9471 9473
* 1 9035
= 9036 9475
refl 9033
law 9477
subst 9476 193 304 8263 9478
subst 9218 9402 9222 9474 9479
subst 9218 9222 9030 9401 9480
refl 9034
law 9482
subst 9217 9033 9030 9481 9483
subst 9039 9199 9040 9216 9484
subst 9039 9040 9031 9198 9485
subst 9038 9034 9031 9486 9483
+ 51 304
+ 51 9219
* 9488 9489
+ 51 5767
+ 51 9223
* 9491 9492
= 9493 1
+ 1 9228
+ 51 9495
+ 9489 9496
+ 5 9230
+ 51 9498
+ 9492 9499
= 9500 1
+ 9219 9496
+ 51 9502
+ 9223 9499
+ 51 9504
= 9505 304
= 9504 1
+ 9016 9496
+ 1 9508
+ 925 9499
+ 5 9510
= 9511 8
= 9510 1
+ 9016 9495
+ 51 9514
+ 925 9498
+ 51 9516
= 9517 304
= 9516 1
spec 9252 9228 9253
subst 9519 9246 9028 9257 9520
refl 9515
law 9522
subst 9518 9514 9028 9521 9523
spec 9088 9495 9095
subst 9513 9515 9056 9524 9525
refl 9509
law 9527
subst 9512 9508 9056 9526 9528
spec 9259 9496 9260
subst 9507 9509 9057 9529 9530
subst 9507 9057 9030 9058 9531
refl 9503
law 9533
subst 9506 9502 9030 9532 9534
+ 9492 1
+ 51 9258
= 9536 9537
spec 7647 9219 7648
spec 9538 9496 9539
subst 9501 9503 9031 9535 9540
* 51 9489
* 304 9489
+ 9542 9543
* 51 9492
* 5767 9492
+ 9545 9546
= 9547 1
+ 9489 9543
+ 9492 9546
= 9550 9536
= 9546 1
+ 1 9024
+ 9489 9553
+ 5 9041
+ 9492 9555
= 9556 1
+ 9219 9553
+ 51 9558
+ 9223 9555
+ 51 9560
= 9561 304
= 9560 1
+ 9016 9553
+ 1 9564
+ 925 9555
+ 5 9566
= 9567 8
spec 9252 9024 9253
refl 9565
law 9570
subst 9568 9564 9228 9569 9571
spec 9259 9553 9260
subst 9563 9565 9495 9572 9573
refl 9559
law 9575
subst 9562 9558 9495 9574 9576
spec 9538 9553 9539
subst 9557 9559 9496 9577 9578
* 1 9489
+ 9542 9580
* 5 9492
+ 9545 9582
= 9583 1
+ 9489 9580
+ 9492 9582
= 9586 9536
= 9582 1
+ 52 9301
+ 5599 9303
= 9590 1
+ 1 9301
+ 5 9303
= 9593 8
refl 9592
law 9595
subst 9594 9301 9024 9310 9596
+ 1 9303
= 9590 9598
refl 9589
law 9600
subst 9599 52 1 5661 9601
subst 9591 9592 9553 9597 9602
spec 5668 9219 5669
subst 9588 9589 9553 9603 9604
refl 9585
law 9606
subst 9587 9580 9553 9605 9607
+ 1 9582
= 9583 9609
= 9545 1
+ 7772 9342
+ 7772 9344
= 9613 1
+ 51 9342
+ 51 9344
= 9616 304
refl 9615
law 9618
subst 9617 9342 9219 9371 9619
= 9613 9375
refl 9612
law 9622
subst 9621 7772 51 7787 9623
subst 9614 9615 9489 9620 9624
spec 7794 9219 7795
subst 9611 9612 9489 9625 9626
refl 9581
law 9628
subst 9610 9542 9489 9627 9629
subst 9584 9585 9554 9608 9630
spec 5770 9489 9398
subst 9552 9581 9554 9631 9632
subst 9552 9554 9496 9579 9633
refl 9549
law 9635
subst 9551 9543 9496 9634 9636
+ 1 9546
= 9547 9638
refl 9544
law 9640
subst 9639 9542 9489 9627 9641
subst 9548 9549 9497 9637 9642
* 9491 1
+ 55 5768
= 9644 9645
spec 5771 304 5772
spec 9646 9489 9647
subst 9494 9544 9497 9643 9648
subst 9494 9497 9031 9541 9649
* 193 1
s 9651
* 9488 9652
* 9491 9021
= 9654 9644
= 9021 1
+ 9219 51
+ 9223 51
= 9658 1
+ 51 9016
+ 1 9660
spec 7096 9016 7098
+ 9016 51
+ 1 9663
+ 925 51
+ 5 9665
= 9666 8
= 9086 9423
spec 15 9016 1337
spec 9668 51 9669
refl 9664
law 9671
subst 9667 9663 9660 9670 9672
spec 9259 51 9260
subst 9659 9664 9661 9673 9674
subst 9659 9661 9489 9662 9675
s 9219
= 1 9658
+ 9219 0
s 9679
+ 9223 0
s 9681
= 9682 193
add0 9219
law 9684
refl 9680
law 9686
subst 9683 9679 9219 9685 9687
addS 9219 0
law 9689
subst 9659 9680 9677 9688 9690
refl 9657
law 9692
subst 9678 9657 9677 9691 9693
= 9021 193
= 9020 1
* 304 1
* 5767 5
= 9698 1
+ 55 9016
+ 218 925
= 9701 9423
refl 9700
law 9703
subst 9702 55 1 6171 9704
spec 5770 1 9398
subst 9699 9700 9219 9705 9706
= 9020 64
refl 9651
law 9709
subst 9708 193 304 8263 9710
subst 9696 9697 9219 9707 9711
refl 9652
law 9713
subst 9695 9651 9219 9712 9714
subst 9656 9677 9657 9694 9715
subst 9656 9657 9489 9676 9716
refl 9653
law 9718
subst 9655 9652 9489 9717 9719
* 1 9021
= 9022 9721
s 193
= 1609 1
+ 304 51
+ 5767 51
= 9726 1
+ 51 8244
+ 51 8212
= 9729 304
refl 9728
law 9731
subst 9730 8244 304 8246 9732
spec 7646 51 8240
subst 9727 9728 9488 9733 9734
s 304
= 1 9726
+ 304 0
s 9738
+ 5767 0
s 9740
= 9741 193
add0 304
law 9743
refl 9739
law 9745
subst 9742 9738 304 9744 9746
addS 304 0
law 9748
subst 9727 9739 9736 9747 9749
refl 9725
law 9751
subst 9737 9725 9736 9750 9752
= 1609 193
refl 9723
law 9755
subst 9754 193 304 8263 9756
subst 9724 9736 9725 9753 9757
subst 9724 9725 9488 9735 9758
* 9723 9652
refl 9760
law 9761
subst 9722 9723 9488 9759 9762
subst 9023 9653 9490 9720 9763
subst 9023 9490 9031 9650 9764
subst 9023 9031 9034 9487 9765
subst 9019 193 5 1440 9766
mp 9012 9013 9767
intro 9768
mp 9009 1337 9769
intro 9770
gen 9771
mp 196 9002 9772
intro 9773
dne 9774
intro 9775
gen 9776
mp 933 9000 9777
intro 9778
= 0 1
imp 9780 89
imp 308 9781
spec 189 0 1337
spec 9782 1 9783
mp 308 9784 1337
mp 9780 9785 1519
intro 9786
mp 192 1338 9787
intro 9788
gen 9789
mp 924 9779 9790
intro 9791
imp 1263 908
imp 308 9793
all 9794
imp 9795 912
imp 9796 89
imp 9797 89
imp 308 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 920 9803
all 9804
imp 1306 908
imp 308 9806
all 9807
imp 9808 200
imp 9809 89
imp 9810 89
imp 308 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
ind 920
= 59 168
imp 9818 89
all 9819
imp 9820 89
imp 1306 9821
imp 308 9822
all 9823
imp 102 89
imp 9824 9825
imp 9826 89
imp 9827 89
imp 483 9828
imp 9829 89
spec 9814 193 1337
mp 483 1337 8177
spec 1590 1 1591
spec 1589 0 9833
mp 308 9834 1337
mp 1306 9835 1337
mp 1302 1581 9836
intro 9837
dne 9838
intro 9839
intro 9840
gen 9841
mp 9824 1337 9842
mp 102 9843 4880
intro 9844
mp 9827 9832 9845
intro 9846
mp 9830 9831 9847
intro 9848
mp 9816 9817 9849
imp 1754 908
imp 308 9851
all 9852
imp 9853 1467
imp 9854 89
imp 9855 89
imp 308 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
* 5 168
= 304 9862
imp 9863 89
all 9864
imp 9865 89
* 17 329
= 59 9867
imp 9868 89
all 9869
imp 9870 89
imp 1263 9871
imp 308 9872
all 9873
= 113 9862
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9874 9879
imp 9880 89
imp 9881 89
imp 9866 9882
imp 9883 89
spec 9859 9465 1337
spec 816 1 1337
spec 815 6 9886
mp 308 9887 1337
mp 1259 9888 1788
mp 9866 1337 9889
= 1 168
imp 9891 89
= 70 112
imp 9893 89
all 9894
imp 9895 89
= 70 148
imp 9897 89
all 9898
imp 9899 89
imp 9896 9900
spec 893 1 1337
spec 892 5 9902
spec 9901 168 9903
imp 562 993
imp 308 9905
spec 9906 1 1337
mp 308 9907 1337
spec 895 17 7479
spec 209 168 7477
mp 1263 9910 1337
mp 9892 9911 1337
mp 628 9909 9912
mp 451 9908 9913
mp 908 9904 9914
mp 9871 1337 9915
intro 9916
= 64 9862
spec 9869 5 1337
= 7600 9867
subst 1516 1 168 1337 1518
* 1 329
= 616 9922
spec 66 168 1337
spec 9923 5 9924
subst 9920 168 1 9921 9925
mp 9918 9919 9926
intro 9927
mp 9871 1337 9928
intro 9929
mp 9892 9917 9930
intro 9931
dne 9932
intro 9933
intro 9934
gen 9935
mp 9874 1337 9936
= 8 9862
imp 9938 89
all 9939
imp 9940 89
spec 3985 1 3986
spec 5056 9465 9942
mp 121 9943 1337
spec 903 1 1337
spec 902 6 9945
mp 1259 9946 1788
mp 9941 9944 9947
mp 9878 9937 9948
intro 9949
mp 9881 9890 9950
intro 9951
mp 9884 9885 9952
intro 9953
intro 9954
mp 121 1337 1337
intro 9956
intro 9957
mp 913 1337 9958
intro 9959
dne 9960
mp 121 9955 9961
intro 9962
mp 911 1337 1337
intro 9964
intro 9965
mp 913 1337 9966
intro 9967
dne 9968
mp 911 9963 9969
intro 9970
mp 914 1337 1337
intro 9972
intro 9973
mp 916 1337 9974
intro 9975
dne 9976
mp 914 9971 9977
intro 9978
mp 916 1337 4168
intro 9980
dne 9981
mp 308 9979 9982
intro 9983
mp 917 9984 1337
mp 9861 1337 9985
intro 9986
gen 9987
mp 919 1337 9988
intro 9989
dne 9990
intro 9991
gen 9992
mp 9805 9850 9993
gen 9994
mp 922 9792 9995
intro 9996
+ 5602 1
= 9998 69
imp 9999 89
all 10000
imp 10001 89
= 25 5602
imp 10003 89
all 10004
imp 10005 89
= 113 6451
imp 10007 89
all 10008
imp 10009 89
+ 6451 1
= 10011 5
imp 10012 89
all 10013
imp 10014 89
imp 10015 121
imp 10010 10016
spec 5057 5599 5058
spec 10017 59 10018
= 5 5599
imp 3057 121
spec 110 5 1337
spec 10021 5599 10022
= 1 5602
refl 5599
law 10025
subst 10024 5599 5 5625 10026
mp 10020 10023 10027
mp 10006 10019 10028
= 10011 148
imp 10030 89
all 10031
imp 10032 89
imp 308 10033
imp 7286 10034
= 147 6462
imp 10036 89
all 10037
imp 10038 89
imp 108 10039
imp 5107 10040
all 10041
= 1372 112
imp 10043 89
all 10044
imp 10045 89
* 252 17
+ 10047 1
= 10048 148
imp 10049 89
all 10050
imp 10051 89
imp 108 10052
imp 10046 10053
all 10054
all 10055
spec 157 5 1337
spec 10056 5 10057
spec 10042 51 10058
spec 10035 1 10059
mp 4203 10060 4205
mp 308 10061 1337
mp 10002 10029 10062
intro 10063
gen 10064
gen 10065
mp 904 9997 10066
intro 10067
+ 8214 1
= 10069 8212
imp 10070 89
all 10071
imp 10072 89
= 6330 18
imp 10074 89
all 10075
imp 10076 89
imp 10077 5054
all 10078
spec 166 5 1337
spec 10079 1 10080
spec 164 51 10081
= 169 8212
imp 10083 89
all 10084
imp 10085 89
= 10069 168
imp 10087 89
all 10088
imp 10089 89
+ 6614 1
= 10091 329
imp 10092 89
all 10093
imp 10094 89
= 10091 5
imp 10096 89
all 10097
imp 10098 89
imp 2811 10099
imp 10095 10100
+ 5780 1
= 10102 17
imp 10103 89
all 10104
imp 10105 89
= 10102 5
imp 10107 89
all 10108
imp 10109 89
imp 108 10110
imp 10106 10111
all 10112
spec 125 8212 1337
spec 10113 6 10114
spec 10101 8244 10115
= 8212 6
imp 8216 10099
spec 110 8212 1337
spec 10118 6 10119
refl 6
law 10121
subst 9891 6 5767 8233 10122
subst 8216 5767 6 10123 8213
mp 10117 10120 10124
mp 10090 10116 10125
= 7 8212
imp 10127 89
all 10128
imp 10129 89
= 330 168
imp 10131 89
all 10132
imp 10133 89
imp 186 2811
imp 10134 10135
spec 4262 193 4263
spec 10136 8244 10137
mp 173 10138 1337
= 193 8244
imp 8243 186
spec 110 193 1337
spec 10141 8244 10142
subst 8247 8244 304 8246 8261
subst 8243 304 8244 10144 8263
mp 10140 10143 10145
mp 10130 10139 10146
mp 10086 10126 10147
mp 10073 10082 10148
intro 10149
gen 10150
gen 10151
mp 897 10068 10152
intro 10153
= 6112 934
imp 10155 89
all 10156
imp 10157 89
* 112 64
= 10159 69
spec 10156 64 1337
* 127 1307
= 10162 1
* 882 5
* 6462 17
= 10165 7600
refl 10164
law 10167
subst 10166 882 17 1337 10168
= 1 10165
spec 6969 1 6970
spec 6497 5 10171
subst 10170 10164 10159 10172 10168
subst 10163 10164 69 10169 10173
mp 10160 10161 10174
intro 10175
mp 10158 1337 10176
intro 10177
gen 10178
mp 885 1337 10179
intro 10180
dne 10181
intro 10182
gen 10183
gen 10184
gen 10185
mp 894 10154 10186
intro 10187
= 7 355
imp 10189 89
all 10190
imp 10191 89
imp 503 505
imp 393 505
imp 2160 527
all 10195
all 10196
imp 10197 2179
imp 10198 89
imp 10199 89
imp 232 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
= 330 253
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 451 10213
imp 10214 89
imp 10215 89
imp 10208 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 387 10221
imp 495 10222
imp 10223 89
imp 10194 10224
imp 10225 89
imp 10226 89
imp 10193 10227
imp 10228 89
imp 859 10229
imp 204 10230
imp 797 10231
imp 387 10232
imp 495 10233
imp 1376 393
imp 510 1398
all 10236
all 10237
imp 10238 547
imp 10239 89
imp 10240 89
imp 232 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
= 563 691
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 562 10254
imp 10255 89
imp 10256 89
imp 10249 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 499 10262
imp 1381 10263
imp 10264 89
imp 506 10265
imp 10266 89
imp 10267 89
imp 10235 10268
imp 10269 89
imp 10212 10270
imp 451 10271
imp 1355 10272
imp 499 10273
imp 1381 10274
all 10275
= 563 310
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 562 10281
imp 10282 89
imp 10283 89
imp 2041 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 499 10289
imp 2004 10290
imp 10291 89
imp 506 10292
imp 10293 89
imp 10294 89
imp 2010 10295
imp 10296 89
imp 1416 10297
imp 451 10298
imp 1412 10299
imp 499 10300
imp 2004 10301
all 10302
all 10303
spec 592 17 1337
spec 10304 1 10305
spec 10276 5 10306
spec 10234 1 10307
mp 383 10308 1337
imp 797 308
imp 1355 308
all 10311
spec 835 17 1337
= 304 216
imp 10314 89
all 10315
imp 10316 89
imp 1253 308
imp 10317 10318
spec 1590 216 1591
spec 10319 17 10320
spec 102 51 1337
mp 10317 10321 10322
mp 383 10323 1337
mp 499 10313 10324
spec 10312 5 10325
spec 10310 1 10326
mp 831 10327 1337
mp 308 10309 10328
mp 831 10329 1337
mp 92 10330 7198
+ 219 1
= 10332 355
imp 10333 89
all 10334
imp 10335 89
= 7 219
imp 10337 89
all 10338
imp 10339 89
= 169 2722
imp 10341 89
all 10342
imp 10343 89
+ 2722 1
= 10345 5
imp 10346 89
all 10347
imp 10348 89
imp 10349 186
imp 10344 10350
s 55
spec 7241 10352 7242
spec 10351 7600 10353
= 193 10352
spec 10141 10352 10142
= 1 219
= 219 1
= 219 193
refl 10352
law 10360
subst 10359 55 1 6171 10361
subst 10358 193 8244 8262 10362
subst 10358 8244 304 8246 10363
subst 10357 10352 304 10364 10361
subst 8243 304 10352 10365 8263
mp 10355 10356 10366
mp 10340 10354 10367
+ 148 1
= 10369 355
imp 10370 89
all 10371
imp 10372 89
= 10332 148
imp 10374 89
all 10375
imp 10376 89
= 10345 146
imp 10378 89
all 10379
imp 10380 89
= 147 5
imp 10382 89
all 10383
imp 10384 89
imp 10385 10349
imp 10381 10386
+ 2684 1
= 10388 17
imp 10389 89
all 10390
imp 10391 89
= 10388 5
imp 10393 89
all 10394
imp 10395 89
imp 108 10396
imp 10392 10397
all 10398
spec 125 10352 1337
spec 10399 70 10400
spec 10387 7600 10401
= 10345 6462
imp 10403 89
all 10404
imp 10405 89
imp 108 10406
imp 387 10407
imp 495 10408
= 10345 6114
imp 10410 89
all 10411
imp 10412 89
imp 108 10413
imp 387 10414
imp 1381 10415
all 10416
= 10345 148
imp 10418 89
all 10419
imp 10420 89
imp 108 10421
imp 387 10422
imp 383 10423
all 10424
all 10425
spec 852 51 1337
spec 10426 17 10427
spec 10417 1 10428
spec 10409 1 10429
mp 383 10430 1337
mp 308 10431 10328
mp 92 10432 7198
mp 10377 10402 10433
= 148 1
imp 10435 10385
spec 110 70 1337
spec 10436 7600 10437
mp 7690 10438 7724
mp 10373 10434 10439
mp 10336 10368 10440
mp 10192 10331 10441
intro 10442
intro 10443
gen 10444
gen 10445
gen 10446
mp 881 10188 10447
intro 10448
+ 8318 1
= 10450 148
imp 10451 89
all 10452
imp 10453 89
= 842 8318
imp 10455 89
all 10456
imp 10457 89
* 252 112
s 10459
+ 10460 1
= 10461 3832
imp 10462 89
all 10463
imp 10464 89
+ 3832 1
= 10466 5
imp 10467 89
all 10468
imp 10469 89
= 10461 5
imp 10471 89
all 10472
imp 10473 89
imp 10470 10474
imp 10465 10475
* 395 127
s 10477
+ 10478 1
= 10479 17
imp 10480 89
all 10481
imp 10482 89
= 10479 5
imp 10484 89
all 10485
imp 10486 89
imp 108 10487
imp 10483 10488
all 10489
spec 125 7591 1337
spec 10490 8327 10491
spec 10476 70 10492
+ 146 51
+ 10494 1
= 10495 8318
imp 10496 89
all 10497
imp 10498 89
= 842 10494
imp 10500 89
all 10501
imp 10502 89
+ 10459 51
= 10461 10504
imp 10505 89
all 10506
imp 10507 89
+ 10504 1
= 10509 5
imp 10510 89
all 10511
imp 10512 89
imp 10513 10474
imp 10508 10514
+ 148 51
spec 10490 10516 10491
spec 10515 8327 10517
= 7591 10516
= 841 1
imp 10520 10474
spec 110 7591 1337
spec 10521 10516 10522
= 1 10494
= 10494 1
spec 8511 51 8512
= 10494 8244
refl 10516
law 10528
subst 10527 148 355 6994 10529
subst 10525 7819 7612 10526 10530
subst 10524 10516 7612 10531 10529
s 355
+ 2544 51
= 1 10534
= 10534 1
+ 2544 0
s 10537
= 10538 193
add0 355
law 10540
refl 7825
law 10542
subst 10539 7824 355 10541 10543
addS 355 0
law 10545
subst 10536 7825 10533 10544 10546
refl 7819
law 10548
subst 10535 7819 10533 10547 10549
= 841 193
refl 7591
law 10552
subst 10551 148 355 6994 10553
subst 10520 10533 7819 10550 10554
subst 10520 7819 7612 10526 10555
subst 10520 7612 10516 10532 10556
mp 10519 10523 10557
mp 10503 10518 10558
+ 146 17
+ 10560 1
= 10561 8318
imp 10562 89
all 10563
imp 10564 89
= 10495 10560
imp 10566 89
all 10567
imp 10568 89
+ 10459 112
= 10509 10570
imp 10571 89
all 10572
imp 10573 89
+ 10570 1
= 10575 5
imp 10576 89
all 10577
imp 10578 89
imp 10579 10513
imp 10574 10580
+ 10477 51
+ 10582 1
= 10583 17
imp 10584 89
all 10585
imp 10586 89
= 10583 5
imp 10588 89
all 10589
imp 10590 89
imp 108 10591
imp 10587 10592
all 10593
+ 148 5
spec 125 10516 1337
spec 10594 10595 10596
spec 10581 8327 10597
= 147 146
imp 10599 89
all 10600
imp 10601 89
+ 10459 1
= 10603 10459
imp 10604 89
all 10605
imp 10606 89
+ 10459 5
= 10509 10608
imp 10609 89
all 10610
imp 10611 89
imp 308 10612
imp 10607 10613
+ 10477 1
= 10615 10477
imp 10616 89
all 10617
imp 10618 89
+ 10477 17
+ 10620 1
+ 10477 5
= 10621 10622
imp 10623 89
all 10624
imp 10625 89
imp 108 10626
imp 10619 10627
all 10628
* 309 252
+ 10630 1
= 10631 112
imp 10632 89
all 10633
imp 10634 89
+ 10630 17
+ 10636 1
= 10637 135
imp 10638 89
all 10639
imp 10640 89
imp 108 10641
imp 10635 10642
all 10643
all 10644
spec 144 148 1337
spec 10645 148 10646
spec 10629 51 10647
spec 10614 5 10648
spec 92 148 1337
mp 10602 10649 10650
mp 387 10651 1337
mp 10569 10598 10652
= 10595 8327
= 10560 1
imp 10655 10579
spec 110 10595 1337
spec 10656 8327 10657
= 1 8318
subst 10659 8327 8660 8810 8808
+ 355 5
spec 8511 5 8512
= 10560 42
refl 10595
law 10664
subst 10663 148 355 6994 10665
subst 10655 10661 8660 10662 10666
subst 10655 8660 8327 10660 10667
mp 10654 10658 10668
mp 10565 10653 10669
mp 10499 10559 10670
mp 10458 10493 10671
= 3806 127
imp 10673 89
all 10674
imp 10675 89
= 10466 6462
imp 10677 89
all 10678
imp 10679 89
imp 121 10680
imp 10676 10681
= 4001 252
imp 10683 89
all 10684
imp 10685 89
* 748 17
+ 10687 1
= 10688 6114
imp 10689 89
all 10690
imp 10691 89
imp 108 10692
imp 10686 10693
all 10694
= 3126 112
imp 10696 89
all 10697
imp 10698 89
* 1830 17
+ 10700 1
= 10701 148
imp 10702 89
all 10703
imp 10704 89
imp 108 10705
imp 10699 10706
all 10707
all 10708
spec 157 329 1337
spec 10709 17 10710
spec 10695 5 10711
spec 10682 1 10712
mp 840 10713 1337
mp 108 10714 1337
mp 10454 10672 10715
intro 10716
intro 10717
intro 10718
gen 10719
gen 10720
gen 10721
gen 10722
mp 853 10449 10723
intro 10724
imp 783 308
all 10726
imp 833 10727
all 10728
imp 720 308
all 10730
ind 833
imp 354 721
spec 723 5 1337
spec 10733 1 10734
mp 720 10735 1337
subst 1516 1 51 10736 1518
spec 92 51 1337
subst 308 51 1 10737 10738
intro 10739
gen 10740
mp 10731 10732 10741
imp 2427 1853
imp 10743 89
imp 10744 89
imp 232 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
= 5 6104
imp 10754 89
imp 10208 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10753 10760
imp 752 527
all 10762
all 10763
imp 10764 772
imp 10765 89
imp 10766 89
imp 232 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
= 5 5430
imp 10776 89
imp 10249 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10775 10782
all 10783
spec 808 17 1337
spec 10784 5 10785
spec 10761 1 10786
mp 783 10787 1337
mp 799 1337 1337
intro 10789
intro 10790
mp 801 1337 10791
intro 10792
dne 10793
subst 1437 5 798 10794 1439
spec 815 112 9886
imp 10208 308
spec 10797 1 1337
mp 797 1337 1337
intro 10799
intro 10800
mp 801 1337 10801
intro 10802
dne 10803
mp 797 10798 10804
mp 308 10796 10805
mp 945 10806 1337
subst 308 798 5 10795 10807
mp 387 1337 10808
intro 10809
gen 10810
mp 804 10788 10811
intro 10812
dne 10813
intro 10814
gen 10815
intro 10816
gen 10817
mp 10729 10742 10818
intro 10819
gen 10820
mp 836 10725 10821
intro 10822
+ 7772 1
= 10824 69
imp 10825 89
all 10826
imp 10827 89
= 304 7772
imp 10829 89
all 10830
imp 10831 89
= 10824 5
imp 10833 89
all 10834
imp 10835 89
imp 10836 308
imp 10832 10837
spec 1590 7772 1591
spec 10838 59 10839
= 51 7772
= 51 1
imp 10842 308
spec 110 51 1337
spec 10843 7772 10844
= 1 7772
refl 7772
law 10847
subst 10846 7772 51 7787 10848
mp 10841 10845 10849
mp 10832 10840 10850
= 10824 148
imp 10852 89
all 10853
imp 10854 89
imp 308 10855
imp 499 10856
= 5122 6462
imp 10858 89
all 10859
imp 10860 89
imp 108 10861
imp 945 10862
all 10863
spec 5137 5 5138
spec 10864 51 10865
spec 10857 1 10866
mp 387 10867 1337
mp 308 10868 1337
mp 10828 10851 10869
intro 10870
intro 10871
gen 10872
gen 10873
mp 817 10823 10874
intro 10875
= 17 6104
imp 10877 89
imp 10208 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 4020 1398
all 10884
all 10885
= 330 4003
imp 10887 89
all 10888
imp 10889 89
+ 4008 112
= 17 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10890 10896
imp 10897 89
imp 10898 89
imp 10886 10899
imp 10900 89
imp 10901 89
imp 232 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
= 112 5430
imp 10911 89
imp 10910 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
s 8871
= 7 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 5
= 112 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
imp 10931 89
all 10932
imp 2653 89
all 10934
imp 10935 89
all 10936
spec 746 5 1337
spec 10937 1 10938
spec 744 112 10939
imp 2857 2027
all 10941
all 10942
* 1881 5
s 10944
= 330 10945
imp 10946 89
all 10947
imp 10948 89
* 1 10945
+ 10950 112
= 17 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10949 10956
imp 10957 89
imp 10958 89
imp 10943 10959
imp 10960 89
imp 10961 89
imp 232 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
= 127 5777
imp 10971 89
imp 10970 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
spec 10975 1 1337
= 127 225
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 223 10983
imp 10984 89
= 395 244
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 242 10990
imp 10991 89
= 395 519
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 518 10997
imp 10998 89
imp 10992 10999
imp 2160 11000
all 11001
all 11002
= 169 2165
imp 11004 89
all 11005
imp 11006 89
+ 2170 17
= 127 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 89
imp 11003 11016
imp 11017 89
imp 11018 89
imp 10985 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
spec 10908 17 1337
= 217 2722
imp 11026 89
all 11027
imp 11028 89
+ 2727 51
= 112 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11029 11035
imp 11036 89
* 256 127
s 11038
= 403 11039
imp 11040 89
all 11041
imp 11042 89
* 1 11039
+ 11044 401
= 252 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11043 11050
imp 11051 89
imp 1208 11052
imp 510 11053
all 11054
all 11055
imp 11056 10932
imp 11057 89
imp 11058 89
imp 11037 11059
imp 11060 89
spec 11022 5 1337
mp 11037 1337 1337
= 330 1881
imp 11064 89
all 11065
imp 11066 89
* 1264 252
s 11068
= 514 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 512
= 395 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 3489 11082
imp 11067 11083
* 256 395
s 11085
= 1385 11086
imp 11087 89
all 11088
imp 11089 89
* 1 11086
+ 11091 1383
= 309 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11090 11097
imp 11098 89
imp 1084 11099
imp 2530 11100
all 11101
spec 11102 5 1337
spec 11084 1 11103
= 2270 1830
imp 11105 89
all 11106
imp 11107 89
imp 3750 2811
imp 4047 11109
spec 4262 395 4263
spec 11110 748 11111
mp 510 11112 1337
spec 102 395 1337
mp 11108 11113 11114
mp 1834 11104 11115
mp 1208 11116 1337
intro 11117
intro 11118
gen 11119
gen 11120
mp 11056 1337 11121
mp 10931 11122 1337
intro 11123
mp 11058 11063 11124
intro 11125
mp 11061 11062 11126
intro 11127
mp 11024 11025 11128
intro 11129
mp 10910 1337 11130
* 1797 17
s 11132
= 693 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 691
= 112 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
= 563 11133
imp 11147 89
all 11148
imp 11149 89
+ 11138 127
= 112 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
* 1889 112
s 11159
= 3806 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 252
= 127 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
= 7 11160
imp 11174 89
all 11175
imp 11176 89
+ 11165 5
= 127 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 4710
imp 11173 11186
* 2510 127
s 11188
= 169 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 17
= 252 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
= 7 11189
imp 11203 89
all 11204
imp 11205 89
+ 11194 5
= 252 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11206 11212
imp 11213 89
imp 11214 104
imp 11202 11215
all 11216
imp 3489 104
imp 3477 11218
all 11219
all 11220
= 309 664
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 662 11226
imp 11227 89
= 309 676
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 675 11233
imp 11234 89
imp 11235 104
imp 11228 11236
all 11237
all 11238
all 11239
spec 689 17 1337
spec 11240 5 11241
spec 11221 420 11242
spec 11217 112 11243
spec 11187 5430 11244
mp 11158 11245 1337
= 3806 531
imp 11247 89
all 11248
imp 11249 89
= 4001 748
imp 11251 89
all 11252
imp 11253 89
* 748 112
s 11255
= 7 11256
imp 11257 89
all 11258
imp 11259 89
* 1 11256
+ 11261 5
= 127 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11260 11267
imp 11268 89
= 312 11160
imp 11270 89
all 11271
imp 11272 89
+ 11165 310
= 127 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11273 11279
imp 11280 89
imp 11269 11281
imp 11254 11282
imp 1834 11053
all 11284
spec 11285 127 1337
spec 11283 1 11286
spec 92 420 1337
mp 11250 11287 11288
mp 10931 11289 1337
mp 11146 11246 11290
mp 10911 11131 11291
intro 11292
mp 10914 10978 11293
intro 11294
mp 10977 1337 11295
intro 11296
gen 11297
mp 10933 10940 11298
intro 11299
dne 11300
intro 11301
mp 771 1337 1337
intro 11303
intro 11304
mp 773 1337 11305
intro 11306
dne 11307
mp 771 11302 11308
intro 11309
mp 755 1337 1337
intro 11311
intro 11312
mp 773 1337 11313
intro 11314
dne 11315
mp 755 11310 11316
intro 11317
mp 774 1337 1337
intro 11319
intro 11320
mp 776 1337 11321
intro 11322
dne 11323
mp 774 11318 11324
intro 11325
mp 776 1337 3379
intro 11327
dne 11328
mp 232 11326 11329
intro 11330
mp 777 11331 1337
mp 10917 1337 11332
intro 11333
gen 11334
mp 779 1337 11335
intro 11336
dne 11337
mp 10883 1337 11338
intro 11339
gen 11340
mp 782 1337 11341
intro 11342
dne 11343
intro 11344
gen 11345
gen 11346
gen 11347
mp 809 10876 11348
intro 11349
imp 651 89
all 11351
+ 1032 5
= 11353 17
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 675 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
* 193 5
spec 735 11364 1337
spec 11363 17 11365
imp 683 89
all 11367
imp 11368 89
spec 11367 1 1337
= 11353 252
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 675 11375
imp 11376 89
imp 11377 683
* 958 1
+ 11379 5
= 11380 395
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 2488 11385
imp 11386 89
imp 11387 2497
all 11388
= 644 309
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 242 11394
imp 11395 89
= 309 244
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 242 11401
imp 11402 89
imp 11396 11403
all 11404
all 11405
spec 740 112 1337
spec 11406 17 11407
spec 11389 5 11408
spec 11378 1 11409
mp 651 11410 1337
mp 251 11370 11411
intro 11412
mp 11369 1337 11413
intro 11414
gen 11415
mp 11352 11366 11416
intro 11417
dne 11418
gen 11419
gen 11420
gen 11421
mp 747 11350 11422
intro 11423
mp 242 1337 1337
intro 11425
intro 11426
mp 650 1337 11427
intro 11428
dne 11429
mp 242 1337 11430
mp 648 1337 1337
intro 11432
intro 11433
mp 650 1337 11434
intro 11435
dne 11436
spec 666 1 1337
= 252 1
+ 4991 17
= 11440 42
= 1032 663
spec 66 238 1337
spec 11442 1 11443
refl 644
law 11445
subst 11441 643 243 11444 11446
= 1 11440
subst 11448 644 127 1337 11446
subst 11439 644 244 11447 11449
mp 245 11438 11450
intro 11451
mp 668 1337 11452
intro 11453
gen 11454
mp 647 11437 11455
intro 11456
dne 11457
mp 248 11431 11458
intro 11459
intro 11460
gen 11461
gen 11462
gen 11463
gen 11464
mp 741 11424 11465
intro 11466
= 629 168
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 628 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 734 11477
all 11478
= 7 168
imp 11480 89
all 11481
imp 11482 89
+ 9003 5
= 11484 0
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11483 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
ind 734
+ 58 0
= 11496 0
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 483 11501
imp 11502 89
spec 11492 0 1337
* 193 0
+ 11505 0
= 11506 0
spec 11498 0 1337
* 6 0
+ 11509 0
= 11510 1
mul0 193
law 11512
add0 11505
law 11514
subst 11511 11505 0 11513 11515
mp 11507 11508 11516
intro 11517
mp 11500 9832 11518
intro 11519
mp 11503 11504 11520
intro 11521
mp 11494 11495 11522
+ 600 5
= 11524 329
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 7264 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
mp 728 1337 1337
intro 11535
intro 11536
mp 730 1337 11537
intro 11538
dne 11539
+ 8392 5
= 11541 420
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 7355 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
= 6 329
imp 11552 89
= 2761 420
imp 11554 89
all 11555
imp 11556 89
+ 600 168
= 11558 329
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11557 11563
imp 11564 89
spec 11549 6 1337
imp 8211 89
= 1265 5
imp 11568 89
all 11569
imp 11570 89
imp 11567 11571
imp 2811 11572
spec 210 6 1337
spec 11573 329 11574
mp 4211 11575 1337
mp 11553 11576 1337
mp 11557 1337 11577
+ 616 6
= 11579 168
spec 11560 1 1337
+ 421 168
= 11582 1
s 629
+ 421 17
s 11585
= 11586 193
refl 11584
law 11588
subst 11587 629 17 1337 11589
addS 616 5
law 11591
subst 11583 11584 168 11590 11592
mp 11580 11581 11593
intro 11594
mp 11562 11578 11595
intro 11596
mp 11565 11566 11597
intro 11598
mp 11551 1337 11599
intro 11600
+ 600 0
= 11602 329
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 5111 11607
imp 11608 89
spec 11549 0 1337
spec 483 112 1337
mp 5111 1337 11611
* 329 193
+ 11613 0
= 11614 168
spec 11604 193 1337
* 420 6
+ 11617 0
= 11618 1
+ 616 329
+ 421 420
= 11621 1
+ 64 1
+ 64 168
= 11623 11624
= 1 420
subst 9891 6 329 1337 10122
refl 329
law 11628
subst 11626 329 6 11627 11629
+ 58 6
refl 11631
law 11632
subst 11625 6 329 11630 11633
subst 11622 11579 168 11593 11634
mulS 329 1
law 11636
add0 11613
law 11638
subst 11619 11613 11620 11637 11639
subst 11619 11620 168 11635 11640
mp 11615 11616 11641
intro 11642
mp 11606 11612 11643
intro 11644
mp 11609 11610 11645
intro 11646
mp 11551 1337 11647
intro 11648
mp 11553 11601 11649
intro 11650
dne 11651
mp 11551 1337 11652
intro 11653
gen 11654
mp 727 11540 11655
intro 11656
dne 11657
intro 11658
mp 628 1337 1337
intro 11660
intro 11661
mp 730 1337 11662
intro 11663
dne 11664
mp 628 11659 11665
mp 11534 1337 11666
intro 11667
gen 11668
mp 733 1337 11669
intro 11670
dne 11671
intro 11672
gen 11673
mp 11479 11523 11674
gen 11675
mp 736 11467 11676
intro 11677
= 5 51
= 17 51
= 563 2722
imp 11681 89
all 11682
imp 11683 89
+ 2727 127
= 112 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11684 11690
imp 11691 89
= 112 1
imp 2735 11693
imp 11692 11694
= 169 2684
imp 11696 89
all 11697
imp 11698 89
+ 2689 17
= 127 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
= 7 2684
imp 11708 89
all 11709
imp 11710 89
+ 2689 5
= 127 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 104
imp 11707 11720
all 11721
= 395 664
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 662 11727
imp 11728 89
= 395 676
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 675 11734
imp 11735 89
imp 11736 104
imp 11729 11737
all 11738
all 11739
all 11740
spec 689 5 1337
spec 11741 1 11742
spec 687 0 11743
spec 11722 17 11744
spec 11695 51 11745
mp 342 11746 1337
mp 232 11747 1337
intro 11748
mp 342 1337 1337
intro 11750
intro 11751
mp 710 1337 11752
intro 11753
dne 11754
mp 342 11749 11755
intro 11756
mp 709 1337 1337
intro 11758
intro 11759
mp 710 1337 11760
intro 11761
dne 11762
mp 709 11757 11763
intro 11764
mp 711 1337 1337
intro 11766
intro 11767
mp 713 1337 11768
intro 11769
dne 11770
mp 711 11765 11771
intro 11772
mp 713 1337 3379
intro 11774
dne 11775
mp 232 11773 11776
intro 11777
mp 714 11778 1337
mp 11680 1337 11779
intro 11780
gen 11781
mp 716 1337 11782
intro 11783
dne 11784
mp 11679 1337 11785
intro 11786
gen 11787
mp 719 1337 11788
intro 11789
dne 11790
intro 11791
gen 11792
gen 11793
mp 724 11678 11794
intro 11795
+ 1032 17
= 11797 252
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 662 11802
imp 11803 89
+ 5164 112
= 11805 395
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 4972 11810
imp 11811 89
= 7 4319
imp 11813 89
all 11814
imp 11815 89
+ 5164 5
= 11817 395
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 11824 3057
imp 11812 11825
+ 5176 17
= 11827 309
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 4358 11832
imp 11833 89
= 7 4354
imp 11835 89
all 11836
imp 11837 89
+ 5176 5
= 11839 309
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11838 11844
imp 11845 89
imp 11846 104
imp 11834 11847
all 11848
= 617 400
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 615 11854
imp 11855 89
= 629 400
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 628 11861
imp 11862 89
imp 11863 104
imp 11856 11864
all 11865
all 11866
spec 641 127 1337
spec 11867 237 11868
spec 11849 5 11869
spec 11826 1 11870
+ 4324 5
= 395 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11816 11877
imp 11878 89
imp 11879 11824
+ 5198 5
= 11881 309
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 1075 11886
imp 11887 89
imp 1084 11888
all 11889
= 400 244
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 242 11895
imp 11896 89
= 644 400
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 242 11902
imp 11903 89
imp 11897 11904
all 11905
all 11906
spec 655 127 1337
spec 11907 112 11908
spec 11890 17 11909
spec 11880 5 11910
mp 671 11911 1337
mp 11804 11871 11912
spec 11880 1 11910
mp 683 11914 1337
mp 11377 11913 11915
intro 11916
intro 11917
gen 11918
gen 11919
gen 11920
gen 11921
gen 11922
mp 690 11796 11923
intro 11924
mp 250 1337 11427
intro 11926
dne 11927
mp 242 1337 11928
spec 11799 1 1337
= 11440 1
subst 11931 244 127 4913 11447
mp 645 11930 11932
intro 11933
mp 11801 1337 11934
intro 11935
gen 11936
mp 247 4903 11937
intro 11938
dne 11939
mp 648 11929 11940
intro 11941
intro 11942
gen 11943
gen 11944
gen 11945
gen 11946
mp 656 11925 11947
intro 11948
imp 602 89
all 11950
= 112 17
= 598 11585
= 5551 3992
= 127 112
imp 11954 11955
= 5781 13
= 252 5
imp 11957 11958
all 11959
spec 46 112 1337
spec 11960 17 11961
spec 11956 421 11962
+ 8871 127
= 11964 1
= 395 1
+ 8392 112
+ 8871 112
= 11967 11968
imp 451 3057
imp 121 11970
spec 214 5 1337
spec 11971 1 11972
= 330 531
imp 11974 89
all 11975
imp 11976 89
= 563 748
imp 11978 89
all 11979
imp 11980 89
+ 532 112
= 11982 395
+ 8392 127
= 11984 395
imp 11985 204
imp 11983 11986
imp 11981 11987
= 3806 1830
imp 11989 89
all 11990
imp 11991 89
+ 2164 127
= 11993 309
* 748 1
+ 11995 252
= 11996 309
imp 11997 204
imp 11994 11998
imp 11992 11999
all 12000
= 4001 1881
imp 12002 89
all 12003
imp 12004 89
+ 4002 252
= 12006 400
* 1830 1
+ 12008 17
= 12009 400
imp 12010 204
imp 12007 12011
imp 12005 12012
all 12013
all 12014
= 563 2526
imp 12016 89
all 12017
imp 12018 89
+ 10944 112
= 12020 511
* 1881 1
+ 12022 17
= 12023 511
imp 12024 204
imp 12021 12025
imp 12019 12026
all 12027
all 12028
all 12029
= 598 1382
= 601 1382
imp 12032 204
imp 12031 12033
imp 597 12034
all 12035
all 12036
all 12037
all 12038
spec 610 252 1337
spec 12039 127 12040
spec 12030 17 12041
spec 12015 112 12042
spec 12001 1 12043
spec 11988 5 12044
mp 11977 12045 1337
mp 602 12046 1337
mp 599 12047 1337
mp 108 11973 12048
= 3806 748
imp 12050 89
all 12051
imp 12052 89
= 11964 395
= 11967 395
imp 12055 451
imp 12054 12056
imp 12053 12057
= 4001 1830
imp 12059 89
all 12060
imp 12061 89
+ 2164 252
= 12063 309
+ 11995 127
= 12065 309
imp 12066 204
imp 12064 12067
imp 12062 12068
all 12069
= 3126 1881
imp 12071 89
all 12072
imp 12073 89
+ 4002 395
= 12075 400
imp 12076 12011
imp 12074 12077
all 12078
all 12079
spec 12030 112 12041
spec 12080 17 12081
spec 12070 5 12082
spec 12058 1 12083
mp 597 12084 1337
mp 599 12085 1337
mp 602 12086 1337
mp 204 12049 12087
subst 1437 5 1 12088 1439
subst 1516 1 5 12089 1518
refl 11585
law 12091
subst 11969 5 1 12090 12092
= 1 11982
refl 601
law 12095
subst 12094 601 252 1337 12096
subst 11966 601 11585 12093 12097
subst 11965 252 11585 12098 1337
mp 11953 11963 12099
mp 11952 1337 12100
intro 12101
gen 12102
mp 11951 1337 12103
intro 12104
dne 12105
mp 37 1337 12106
intro 12107
gen 12108
mp 620 1337 12109
intro 12110
dne 12111
intro 12112
mp 633 1337 1337
intro 12114
intro 12115
mp 635 1337 12116
intro 12117
dne 12118
mp 633 12113 12119
intro 12120
mp 635 1337 11662
intro 12122
dne 12123
mp 628 12121 12124
intro 12125
mp 636 12126 1337
intro 12127
mp 621 1337 1337
intro 12129
intro 12130
mp 623 1337 12131
intro 12132
dne 12133
mp 621 12128 12134
intro 12135
mp 615 1337 1337
intro 12137
intro 12138
mp 623 1337 12139
intro 12140
dne 12141
mp 615 12136 12142
intro 12143
mp 624 12144 1337
intro 12145
intro 12146
gen 12147
gen 12148
gen 12149
gen 12150
mp 642 11949 12151
intro 12152
s 11964
+ 12154 1
= 12155 11964
imp 12156 89
all 12157
imp 12158 89
spec 181 598 1337
+ 11982 1
= 12161 11964
imp 12162 89
all 12163
imp 12164 89
= 12155 11982
imp 12166 89
all 12167
imp 12168 89
+ 11255 252
s 12170
+ 12171 1
+ 10687 127
= 12172 12173
imp 12174 89
all 12175
imp 12176 89
+ 12173 1
= 12178 5
imp 12179 89
all 12180
imp 12181 89
= 12172 5
imp 12183 89
all 12184
imp 12185 89
imp 12182 12186
imp 12177 12187
* 1830 127
+ 12189 395
s 12190
+ 12191 1
= 12192 17
imp 12193 89
all 12194
imp 12195 89
= 12192 5
imp 12197 89
all 12198
imp 12199 89
imp 108 12200
imp 12196 12201
all 12202
s 598
spec 125 12204 1337
spec 12203 601 12205
spec 12188 598 12206
+ 8871 531
+ 12208 1
= 12209 11982
imp 12210 89
all 12211
imp 12212 89
= 12155 12208
imp 12214 89
all 12215
imp 12216 89
+ 11255 748
= 12172 12218
imp 12219 89
all 12220
imp 12221 89
+ 12218 1
= 12223 5
imp 12224 89
all 12225
imp 12226 89
imp 12227 12186
imp 12222 12228
spec 12203 11621 12205
spec 12229 601 12230
+ 8871 420
+ 12232 1
= 12233 12208
imp 12234 89
all 12235
imp 12236 89
= 12155 12232
imp 12238 89
all 12239
imp 12240 89
+ 11255 531
= 12172 12242
imp 12243 89
all 12244
imp 12245 89
+ 12242 1
= 12247 5
imp 12248 89
all 12249
imp 12250 89
imp 12251 12186
imp 12246 12252
+ 421 329
spec 12203 12254 12205
spec 12253 11621 12255
= 12204 12254
= 12154 1
imp 12258 12186
spec 110 12204 1337
spec 12259 12254 12260
= 1 12232
addS 421 112
law 12263
refl 12254
law 12265
subst 12262 12254 12204 12264 12266
mp 12257 12261 12267
mp 12241 12256 12268
+ 8871 1
= 12270 8871
imp 12271 89
all 12272
imp 12273 89
+ 11255 1
= 12275 11255
imp 12276 89
all 12277
imp 12278 89
= 3806 5
imp 12280 89
all 12281
imp 12282 89
+ 11255 5
= 12247 12284
imp 12285 89
all 12286
imp 12287 89
imp 12283 12288
imp 12279 12289
+ 12189 1
= 12291 12189
imp 12292 89
all 12293
imp 12294 89
+ 12189 17
+ 12296 1
+ 12189 5
= 12297 12298
imp 12299 89
all 12300
imp 12301 89
imp 108 12302
imp 12295 12303
all 12304
+ 3240 1
= 12306 112
imp 12307 89
all 12308
imp 12309 89
+ 3240 17
+ 12311 1
= 12312 135
imp 12313 89
all 12314
imp 12315 89
imp 108 12316
imp 12310 12317
all 12318
all 12319
spec 144 421 1337
spec 12320 421 12321
spec 12305 329 12322
spec 12290 420 12323
spec 92 421 1337
mp 12274 12324 12325
mp 597 12326 1337
mp 12237 12269 12327
mp 12217 12231 12328
+ 532 1
= 12330 11982
imp 12331 89
all 12332
imp 12333 89
= 12209 532
imp 12335 89
all 12336
imp 12337 89
= 12223 10687
imp 12339 89
all 12340
imp 12341 89
= 10688 5
imp 12343 89
all 12344
imp 12345 89
imp 12346 12227
imp 12342 12347
+ 12189 1830
+ 12349 1
= 12350 17
imp 12351 89
all 12352
imp 12353 89
= 12350 5
imp 12355 89
all 12356
imp 12357 89
imp 108 12358
imp 12354 12359
all 12360
spec 125 11621 1337
spec 12361 600 12362
spec 12348 601 12363
* 531 168
+ 12365 1
= 12366 532
imp 12367 89
all 12368
imp 12369 89
= 12209 12365
imp 12371 89
all 12372
imp 12373 89
* 748 329
= 12223 12375
imp 12376 89
all 12377
imp 12378 89
+ 12375 1
= 12380 5
imp 12381 89
all 12382
imp 12383 89
imp 12384 12227
imp 12379 12385
spec 12361 11617 12362
spec 12386 600 12387
= 11621 11617
= 12208 1
imp 12390 12227
spec 110 11621 1337
spec 12391 11617 12392
= 1 12365
mulS 420 5
law 12395
refl 11617
law 12397
subst 12394 11617 11621 12396 12398
mp 12389 12393 12399
mp 12374 12388 12400
= 12380 2164
imp 12402 89
all 12403
imp 12404 89
imp 2811 12405
imp 11254 12406
= 3126 1830
imp 12408 89
all 12409
imp 12410 89
= 10701 4002
imp 12412 89
all 12413
imp 12414 89
imp 108 12415
imp 12411 12416
all 12417
= 3139 112
imp 12419 89
all 12420
imp 12421 89
* 1881 17
+ 12423 1
= 12424 148
imp 12425 89
all 12426
imp 12427 89
imp 108 12428
imp 12422 12429
all 12430
all 12431
spec 157 420 1337
spec 12432 420 12433
spec 12418 6 12434
spec 12407 1 12435
mp 11250 12436 11288
mp 186 12437 1337
mp 12370 12401 12438
mp 12338 12364 12439
= 601 601
spec 12332 17 1337
mp 12441 12442 12096
intro 12443
mp 12334 12440 12444
mp 12213 12329 12445
mp 12169 12207 12446
= 601 598
= 11982 1
imp 12449 12182
spec 110 601 1337
spec 12450 598 12451
= 1 11964
refl 598
law 12454
subst 12453 598 252 1337 12455
subst 12449 252 598 12456 1337
mp 12448 12452 12457
mp 12165 12447 12458
mp 12159 12160 12459
intro 12460
imp 204 89
spec 486 1 1337
spec 485 5 12463
mp 12462 12464 1337
mp 186 12461 12465
intro 12466
dne 12467
intro 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 611 12153 12477
intro 12478
imp 3709 1253
imp 1381 12480
spec 1559 112 1560
spec 12481 51 12482
mp 495 12483 1337
mp 503 12484 1337
mp 1553 1554 12485
intro 12486
dne 12487
intro 12488
mp 504 1337 12489
= 113 0
imp 12491 89
all 12492
imp 12493 89
imp 1117 308
imp 945 12495
spec 1590 17 1591
spec 12496 0 12497
mp 499 12498 1337
imp 11693 1117
spec 110 17 1337
spec 12500 0 12501
mp 505 12502 1337
mp 12494 12499 12503
mp 1302 1581 12504
intro 12505
dne 12506
intro 12507
mp 506 1337 12508
spec 574 1 1337
mp 456 4280 1337
intro 12511
mp 459 2397 12512
intro 12513
mp 462 12510 12514
intro 12515
intro 12516
intro 12517
mp 578 12509 12518
intro 12519
mp 581 12490 12520
intro 12521
intro 12522
intro 12523
intro 12524
intro 12525
intro 12526
gen 12527
gen 12528
gen 12529
gen 12530
mp 593 12479 12531
intro 12532
mp 186 1337 12465
intro 12534
dne 12535
intro 12536
gen 12537
gen 12538
mp 491 12533 12539
intro 12540
imp 1516 89
spec 209 5 7477
imp 912 451
spec 206 5 1337
spec 12544 1 12545
mp 200 12546 1337
mp 204 12543 12547
spec 10021 1 10022
subst 1516 1 5 1337 1518
mp 104 12549 12550
mp 108 1337 12551
intro 12552
mp 12542 12548 12553
intro 12554
gen 12555
gen 12556
mp 487 12541 12557
intro 12558
imp 97 483
spec 175 0 1337
spec 12560 1 12561
mp 97 12562 7246
gen 12563
mp 484 12559 12564
intro 12565
mp 470 1337 1337
intro 12567
intro 12568
mp 472 1337 12569
intro 12570
dne 12571
mp 467 1337 1337
intro 12573
intro 12574
mp 469 12572 12575
intro 12576
dne 12577
mp 383 12578 1337
mp 387 12579 1337
intro 12580
intro 12581
intro 12582
gen 12583
gen 12584
gen 12585
mp 479 12566 12586
intro 12587
imp 709 276
imp 12589 89
imp 12590 89
imp 232 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
= 7 2721
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 308 12604
imp 12605 89
imp 12606 89
imp 12599 12607
imp 12608 89
spec 366 51 1337
spec 287 5 1337
mp 12599 1337 12611
= 1 2721
refl 218
law 12614
subst 12613 218 5 7053 12615
subst 186 5 218 12616 1337
mp 12603 4166 12617
intro 12618
mp 12606 12612 12619
intro 12620
mp 12609 12610 12621
intro 12622
intro 12623
intro 12624
mp 370 1549 12625
intro 12626
mp 373 1548 12627
intro 12628
intro 12629
gen 12630
gen 12631
mp 379 12588 12632
intro 12633
= 51 225
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 223 12639
imp 12640 89
= 51 244
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 242 12646
imp 12647 89
s 452
+ 12649 1
= 12650 258
imp 12651 89
all 12652
imp 12653 89
+ 263 452
= 51 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12654 12660
imp 12661 89
imp 12648 12662
imp 236 12663
all 12664
all 12665
imp 12641 89
imp 12666 12667
imp 12668 89
imp 12669 89
imp 12641 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
spec 285 51 1337
s 7772
= 217 12677
imp 12678 89
all 12679
imp 12680 89
* 1 12677
+ 12682 51
= 51 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12681 12688
imp 12689 89
* 168 51
s 12691
= 7 12692
imp 12693 89
all 12694
imp 12695 89
* 1 12692
+ 12697 5
= 51 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12696 12703
imp 12704 89
+ 10533 1
* 256 51
s 12707
= 12706 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 355
= 51 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
imp 12705 12721
imp 236 12722
all 12723
all 12724
imp 12690 89
imp 12725 12726
imp 12727 89
imp 12728 89
imp 12690 12729
imp 12730 89
spec 12673 51 1337
+ 216 0
= 12733 12677
spec 12679 0 1337
= 12733 1
+ 51 51
= 1 12677
= 12677 1
= 1 12737
= 12737 1
+ 51 0
s 12742
= 12743 193
add0 51
law 12745
refl 12743
law 12747
subst 12744 12742 51 12746 12748
addS 51 0
law 12750
subst 12741 12743 216 12749 12751
refl 12737
law 12753
subst 12740 12737 216 12752 12754
= 12677 193
refl 12677
law 12757
subst 12756 7772 51 7787 12758
subst 12739 216 12737 12755 12759
subst 12738 12677 12737 12760 12758
+ 12737 0
add0 12737
law 12763
= 12733 8249
refl 12733
law 12766
subst 12765 216 12737 12755 12767
subst 12736 12762 12737 12764 12768
subst 12736 12737 12677 12761 12769
mp 12734 12735 12770
intro 12771
mp 12681 1337 12772
* 0 12677
+ 12774 51
= 51 12775
spec 12685 0 1337
= 1 12775
= 12775 1
+ 0 51
spec 3 51 1337
= 12775 8244
= 12774 1
* 0 12737
spec 49 12737 1337
= 12774 48
refl 12774
law 12787
subst 12786 12677 12737 12760 12788
subst 12783 12784 0 12785 12789
refl 12775
law 12791
subst 12782 12774 0 12790 12792
subst 12779 12780 51 12781 12793
subst 12778 12775 51 12794 12792
mp 12776 12777 12795
intro 12796
mp 12687 12773 12797
intro 12798
mp 12690 1337 12799
mp 12725 1337 4275
mp 12690 12801 12799
intro 12802
mp 12728 12800 12803
intro 12804
mp 12731 12732 12805
intro 12806
mp 12675 12676 12807
intro 12808
gen 12809
mp 288 12634 12810
intro 12811
spec 4262 1 4263
spec 7240 5 12813
spec 3060 1 3061
mp 108 12815 1337
mp 187 12816 1337
mp 186 12814 12817
mp 204 12818 1337
mp 4248 4249 12819
intro 12820
dne 12821
intro 12822
intro 12823
gen 12824
gen 12825
mp 215 12812 12826
intro 12827
spec 838 1 1337
+ 420 5
= 12830 1
= 1 133
refl 135
law 12833
subst 12832 135 17 1337 12834
subst 5417 17 135 12835 5424
= 12830 128
+ 51 3992
+ 112 193
+ 127 6
= 1 12840
= 12840 1
+ 112 304
+ 127 5767
= 12844 1
+ 51 113
+ 51 3793
= 12847 304
spec 6005 1 6006
refl 12846
law 12850
subst 12848 113 3992 12849 12851
+ 127 304
+ 51 128
= 12853 12854
spec 6017 51 6018
spec 12855 1 12856
subst 12845 12846 12838 12852 12857
= 12840 128
refl 12839
law 12860
subst 12859 193 304 8263 12861
subst 12842 12843 12838 12858 12862
subst 12841 12839 12838 12863 12861
+ 6406 1
+ 5748 5
= 12866 1
+ 5748 1
= 12868 12854
spec 7647 112 7648
spec 12869 1 12870
subst 12867 12846 12838 12852 12871
= 12830 13
refl 330
law 12874
subst 12873 329 6406 6632 12875
subst 12831 12865 12838 12872 12876
subst 12831 12838 12839 12864 12877
subst 12837 193 5 1440 12878
subst 12831 135 17 12836 12879
mp 7235 12829 12880
intro 12881
mp 840 1337 12882
intro 12883
gen 12884
mp 196 1339 12885
intro 12886
dne 12887
mp 7238 1337 12888
intro 12889
= 112 113
= 1 6618
refl 8219
law 12893
subst 12892 8219 17 8636 12894
subst 12891 0 1 1519 12895
subst 11693 25 5 1337 12896
mp 37 1337 12897
intro 12898
dne 12899
mp 7238 1337 12900
intro 12901
mp 192 12890 12902
intro 12903
dne 12904
mp 7238 1337 12905
intro 12906
gen 12907
mp 107 1337 12908
intro 12909
dne 12910
intro 12911
intro 12912
gen 12913
gen 12914
mp 211 12828 12915
intro 12916
= 8 168
imp 12918 89
all 12919
imp 12920 89
imp 488 12921
all 12922
imp 206 12923
all 12924
imp 97 89
imp 12926 1306
all 12927
ind 206
mp 97 1337 7246
intro 12930
dne 12931
intro 12932
gen 12933
mp 12928 12929 12934
= 25 329
imp 12936 89
all 12937
imp 12938 89
spec 175 1 1337
spec 174 17 12940
imp 1467 562
spec 12942 1 1337
= 563 6
imp 12944 89
all 12945
imp 12946 89
imp 1117 12947
spec 175 17 1337
spec 12948 1 12949
mp 121 12950 1337
subst 2354 193 5 1440 12951
mp 7238 1337 12952
intro 12953
mp 912 12943 12954
mp 451 12941 12955
subst 1754 193 5 1440 12956
mp 12939 1337 12957
intro 12958
gen 12959
mp 196 1339 12960
intro 12961
dne 12962
mp 12921 1337 12963
intro 12964
spec 97 6 1337
subst 1263 0 1 1519 12966
mp 12921 1337 12967
intro 12968
mp 192 12965 12969
intro 12970
dne 12971
intro 12972
gen 12973
intro 12974
gen 12975
mp 12925 12935 12976
mp 207 12917 12977
intro 12978
= 193 0
imp 12980 89
= 6 193
imp 12982 89
all 12983
imp 12984 89
imp 12981 12985
imp 198 12986
all 12987
imp 297 89
= 0 193
imp 12990 89
all 12991
imp 12992 89
imp 12989 12993
ind 198
mp 297 1337 1546
intro 12996
dne 12997
intro 12998
mp 12994 12995 12999
= 193 193
spec 12983 1 1337
refl 193
law 13003
mp 13001 13002 13004
intro 13005
intro 13006
intro 13007
gen 13008
mp 12988 13000 13009
mp 199 12979 13010
intro 13011
mp 186 12814 1337
spec 110 1 1337
spec 109 5 13014
subst 1437 5 1 1337 1439
mp 1516 13015 13016
mp 204 13013 13017
mp 4248 4249 13018
intro 13019
intro 13020
gen 13021
gen 13022
mp 190 13012 13023
intro 13024
nz 1
law 13026
+ 5 193
= 13028 8217
+ 1 6
= 13030 8249
imp 13031 1254
+ 1 168
= 13033 13
= 168 5
imp 13034 13035
all 13036
spec 46 193 1337
spec 13037 0 13038
spec 13032 5 13039
+ 17 6
= 13041 1
= 1 8219
refl 8217
law 13044
subst 13043 8217 5 8223 13045
subst 8195 5 8217 13046 1337
+ 17 5767
= 13048 1
+ 17 304
= 13050 8205
spec 5859 51 5860
spec 13051 1 13052
subst 13049 7095 8192 8203 13053
= 13041 25
refl 13028
law 13056
subst 13055 193 304 8263 13057
subst 13042 7094 8192 13054 13058
subst 13042 8192 7 8238 13059
subst 13042 7 8217 13047 13060
mp 13029 13040 13061
mp 12980 13027 13062
mp 89 1337 13063
intro 13064
gen 13065
mp 179 1337 13066
intro 13067
dne 13068
intro 13069
gen 13070
mp 182 13025 13071
intro 13072
spec 10132 1 1337
+ 329 5
= 13075 193
= 1 135
refl 25
law 13078
subst 13077 25 5 1337 13079
subst 1437 5 25 13080 1439
= 13075 1
+ 51 42
s 25
s 135
= 1 13085
= 13085 1
+ 42 51
+ 5 112
+ 13089 51
= 13090 1
+ 1 8196
spec 7096 17 7098
+ 1 8214
+ 5 6614
= 13095 8
refl 13094
law 13097
subst 13096 8214 8196 8631 13098
+ 13089 1
= 13100 5857
spec 22 17 5547
spec 13101 51 13102
subst 13091 13094 13092 13099 13103
subst 13091 13092 13083 13093 13104
s 42
= 1 13090
+ 42 0
s 13108
+ 13089 0
s 13110
= 13111 193
add0 42
law 13113
refl 13109
law 13115
subst 13112 13108 42 13114 13116
addS 42 0
law 13118
subst 13091 13109 13106 13117 13119
refl 13088
law 13121
subst 13107 13088 13106 13120 13122
= 13085 193
spec 3993 1 3994
refl 13084
law 13126
subst 13124 25 42 13125 13127
subst 13087 13106 13088 13123 13128
subst 13087 13088 13083 13105 13129
subst 13086 13084 13083 13130 13127
+ 6406 5
= 13132 1
+ 51 135
= 13134 304
refl 8205
law 13136
subst 13135 25 42 13125 13137
= 12865 12846
spec 7647 17 7648
spec 13139 1 13140
subst 13133 8205 13083 13138 13141
= 13075 13
refl 169
law 13144
subst 13143 168 8196 8646 13145
subst 13082 8204 13083 13142 13146
subst 13082 13083 13084 13131 13147
subst 13076 25 5 13081 13148
mp 170 13074 13149
intro 13150
mp 10134 1337 13151
intro 13152
gen 13153
mp 107 1337 13154
intro 13155
dne 13156
intro 13157
gen 13158
gen 13159
mp 176 13073 13160
intro 13161
spec 130 1 1337
+ 113 5
= 13164 18
= 6330 113
= 3793 112
imp 13166 13167
= 3645 8
= 3644 5
imp 13169 13170
all 13171
spec 40 113 1337
spec 13172 17 13173
spec 13168 5 13174
+ 3793 17
= 13176 1
+ 1 13089
+ 133 5
= 1 13179
= 13179 1
+ 17 127
+ 13182 5
= 13183 1
+ 5 3992
spec 32 112 5875
+ 17 3793
= 13187 25
refl 5857
law 13189
subst 13188 113 3992 12849 13190
+ 13182 1
+ 17 128
= 13192 13193
spec 5504 112 5505
spec 13194 1 13195
subst 13184 5857 13185 13191 13196
subst 13184 13185 13178 13186 13197
= 13179 13
spec 6005 5 6006
refl 159
law 13201
subst 13199 135 13089 13200 13202
subst 13181 13100 13178 13198 13203
subst 13180 159 13178 13204 13202
+ 3992 5
+ 5 127
+ 13207 17
= 13208 1
+ 1 135
+ 5 133
= 13211 8
refl 13210
law 13213
subst 13212 135 13089 13200 13214
+ 13207 1
= 13216 6026
spec 22 112 5547
spec 13217 5 13218
subst 13209 13210 13178 13215 13219
= 13176 42
refl 13164
law 13222
subst 13221 113 3992 12849 13223
subst 13177 13206 13178 13220 13224
subst 13177 13178 159 13205 13225
subst 13177 159 18 1337 13226
mp 13165 13175 13227
mp 114 13163 13228
intro 13229
mp 132 1337 13230
intro 13231
gen 13232
mp 162 1337 13233
intro 13234
dne 13235
intro 13236
gen 13237
gen 13238
gen 13239
mp 167 13162 13240
intro 13241
= 10603 146
imp 13243 89
all 13244
imp 13245 89
= 10615 10459
imp 13247 89
all 13248
imp 13249 89
+ 355 6112
+ 10459 13251
= 13252 146
spec 13248 13251 1337
+ 2544 64
+ 10477 13255
= 13256 798
= 1 5386
refl 1037
law 13259
subst 13258 1037 127 1337 13260
subst 4910 127 1037 13261 4912
* 5386 5
+ 2544 13263
+ 10477 13264
* 5386 1
= 13265 13266
= 1 3793
refl 113
law 13269
subst 13268 113 17 1337 13270
subst 5417 17 113 13271 5424
= 13265 1
+ 355 1219
+ 5430 13274
+ 64 13275
* 1037 113
* 5386 3793
= 1 13278
= 13278 1
+ 5 252
* 13281 3992
+ 17 395
* 13283 13207
= 13284 1
+ 64 355
+ 5430 1219
+ 13286 13287
+ 1307 2544
+ 691 2428
+ 13289 13290
= 13291 1
+ 355 13287
+ 64 13293
+ 2544 13290
+ 1307 13295
= 13296 6281
+ 2544 5474
+ 691 7632
= 13298 13299
spec 8690 5430 8691
spec 13300 1219 13301
refl 13294
law 13303
subst 13297 13293 13275 13302 13304
+ 13289 1
+ 1307 7632
= 13306 13307
spec 6397 355 6398
spec 13308 13287 13309
subst 13292 13294 13276 13305 13310
* 5 3992
* 252 3992
+ 13312 13313
* 17 13207
* 395 13207
+ 13315 13316
= 13317 1
+ 13286 13313
+ 13289 13316
= 13320 13306
= 13316 1
+ 5764 10459
+ 6085 10477
= 13324 1
+ 5430 10459
+ 691 10477
= 13327 5474
spec 6092 112 6093
refl 13326
law 13330
subst 13328 10459 1219 13329 13331
+ 1 10477
= 13324 13333
refl 13323
law 13335
subst 13334 5764 5430 6094 13336
subst 13325 13326 13287 13332 13337
* 395 8
+ 6085 6091
= 13339 13340
* 309 8
* 309 5
+ 13343 8834
= 13342 13344
all 13345
spec 74 252 1337
spec 13346 1 13347
spec 13341 112 13348
subst 13322 13323 13287 13338 13349
refl 13319
law 13351
subst 13321 13313 13287 13350 13352
+ 1 13316
= 13317 13354
= 13315 1
+ 59 355
+ 69 2544
= 13358 8510
refl 13357
law 13360
subst 13359 59 64 7692 13361
spec 5616 1 5617
spec 72 112 13363
subst 13356 13357 13286 13362 13364
refl 13314
law 13366
subst 13355 13312 13286 13365 13367
subst 13318 13319 13288 13353 13368
* 13283 1
+ 70 6091
= 13370 13371
* 135 1
+ 882 59
= 13373 13374
all 13375
spec 80 5 1337
spec 13376 252 13377
spec 13372 3992 13378
subst 13285 13314 13288 13369 13379
subst 13285 13288 13276 13311 13380
* 13281 113
* 13283 3793
= 13383 13370
refl 13382
law 13385
subst 13384 113 3992 12849 13386
* 1 3793
= 13278 13388
spec 5710 5 5711
refl 13277
law 13391
subst 13389 1037 13281 13390 13392
subst 13280 13382 13282 13387 13393
subst 13280 13282 13276 13381 13394
subst 13279 13277 13276 13395 13392
+ 5430 355
+ 64 13397
+ 1219 13398
+ 691 2544
+ 1307 13400
+ 2428 13401
= 13402 1
+ 1219 13397
+ 64 13404
+ 2428 13400
+ 1307 13406
= 13407 6281
= 13406 1
+ 1219 355
+ 5430 13410
+ 2428 2544
+ 691 13412
= 13413 5474
+ 2428 1
+ 1 2428
= 13415 13416
spec 15 1219 1337
spec 13417 355 13418
refl 13411
law 13420
subst 13414 13410 13274 13419 13421
+ 2428 5474
+ 691 13415
= 13423 13424
+ 2458 8
+ 2458 1
+ 5 13427
= 13426 13428
all 13429
spec 34 1219 1337
spec 13430 5430 13431
spec 13425 355 13432
subst 13409 13411 13275 13422 13433
refl 13405
law 13435
subst 13408 13404 13275 13434 13436
+ 2428 6281
+ 1307 13415
= 13438 13439
spec 13430 64 13431
spec 13440 13397 13441
subst 13403 13405 13276 13437 13442
* 1037 1
+ 355 13444
+ 1219 13445
+ 2428 13264
= 13447 13415
= 13264 1
+ 64 5430
+ 355 13450
+ 1307 691
+ 2544 13452
= 13453 1
+ 355 5430
+ 64 13455
+ 2544 691
+ 1307 13457
= 13458 6281
spec 8511 5430 8512
refl 13456
law 13461
subst 13459 13455 13397 13460 13462
+ 2544 6281
= 13464 13307
spec 8690 64 8691
spec 13465 5430 13466
subst 13454 13456 13398 13463 13467
= 13264 7632
= 13263 1
* 13281 1
* 13283 5
= 13472 1
+ 59 5764
+ 69 6085
= 13475 1
+ 64 5764
+ 1307 6085
= 13478 6281
refl 13477
law 13480
subst 13479 5764 5430 6094 13481
= 13475 6098
refl 13474
law 13484
subst 13483 59 64 7692 13485
subst 13476 13477 13450 13482 13486
spec 13372 1 13378
subst 13473 13474 13450 13487 13488
= 13263 64
refl 13444
law 13491
subst 13490 1037 13281 13390 13492
subst 13470 13471 13450 13489 13493
refl 13445
law 13495
subst 13469 13444 13450 13494 13496
subst 13449 13451 13398 13468 13497
refl 13446
law 13499
subst 13448 13445 13398 13498 13500
+ 1 13264
= 13265 13502
+ 10459 13445
refl 13504
law 13505
subst 13503 10459 1219 13329 13506
subst 13273 13446 13399 13501 13507
subst 13273 13399 13276 13443 13508
subst 13273 13276 13277 13396 13509
subst 13267 113 17 13272 13510
subst 13257 1037 127 13262 13511
mp 13253 13254 13512
intro 13513
mp 13250 1337 13514
intro 13515
gen 13516
mp 116 1337 13517
intro 13518
dne 13519
mp 13246 1337 13520
intro 13521
gen 13522
mp 131 1337 13523
intro 13524
dne 13525
intro 13526
intro 13527
gen 13528
gen 13529
gen 13530
gen 13531
mp 158 13242 13532
intro 13533
+ 252 112
+ 13535 1
= 13536 133
imp 13537 89
all 13538
imp 13539 89
+ 395 127
+ 13541 1
= 13542 13535
imp 13543 89
all 13544
imp 13545 89
+ 13535 8
= 13547 133
spec 13544 8 1337
+ 13541 18
= 13550 3992
+ 5386 1
= 13550 13552
= 13550 1
+ 112 252
+ 5 13555
+ 1 13556
+ 1037 113
+ 5386 3793
= 1 13559
= 13559 1
+ 13281 3992
+ 13283 13207
= 13563 1
+ 1 13555
+ 5 13565
spec 32 13555 5875
+ 252 3992
+ 5 13568
+ 395 13207
+ 17 13570
= 13571 25
= 13570 1
+ 1 13535
+ 5 13541
= 13575 8
spec 5710 112 5711
refl 13574
law 13578
subst 13576 13535 13555 13577 13579
+ 395 8
+ 5 2005
= 13581 13582
+ 309 8
+ 5 2270
= 13584 13585
all 13586
spec 34 252 1337
spec 13587 1 13588
spec 13583 112 13589
subst 13573 13574 13565 13580 13590
refl 13569
law 13592
subst 13572 13568 13565 13591 13593
+ 13283 1
+ 17 2005
= 13595 13596
spec 5504 252 5505
spec 13597 3992 13598
subst 13564 13569 13566 13594 13599
subst 13564 13566 13557 13567 13600
+ 13281 113
+ 13283 3793
= 13603 13595
refl 13602
law 13605
subst 13604 113 3992 12849 13606
+ 1 3793
= 13559 13608
refl 13558
law 13610
subst 13609 1037 13281 13390 13611
subst 13561 13602 13562 13607 13612
subst 13561 13562 13557 13601 13613
subst 13560 13558 13557 13614 13611
+ 13555 13
+ 127 395
+ 13617 5557
= 13618 1
+ 1 13281
+ 112 13620
+ 5 13283
+ 127 13622
= 13623 1
+ 112 13281
+ 1 13625
+ 127 13283
+ 5 13627
= 13628 8
+ 127 25
= 13630 13193
spec 6017 5 6018
spec 13631 252 13632
refl 13626
law 13634
subst 13629 13625 13556 13633 13635
spec 6027 13281 6028
subst 13624 13626 13557 13636 13637
+ 252 13
+ 112 13639
+ 395 5557
+ 127 13641
= 13642 128
= 13641 1
+ 1 1037
+ 5 5386
= 13646 8
refl 13645
law 13648
subst 13647 1037 13281 13390 13649
spec 13583 5 13589
subst 13644 13645 13620 13650 13651
refl 13640
law 13653
subst 13643 13639 13620 13652 13654
+ 13617 1
+ 127 2005
= 13656 13657
+ 1037 1
= 13659 6014
all 13660
spec 23 112 1337
spec 13661 252 13662
spec 13658 13 13663
subst 13619 13640 13621 13655 13664
subst 13619 13621 13557 13638 13665
+ 13555 8
+ 13617 18
= 13668 13656
refl 13667
law 13670
subst 13669 8 13 5817 13671
+ 1 18
= 13550 13673
refl 13547
law 13675
subst 13674 13535 13555 13577 13676
subst 13554 13667 13616 13672 13677
subst 13554 13616 13557 13666 13678
subst 13554 13557 13558 13615 13679
subst 13553 113 17 13272 13680
subst 13551 1037 127 13262 13681
mp 13548 13549 13682
intro 13683
mp 13546 1337 13684
intro 13685
gen 13686
mp 116 1337 13687
intro 13688
dne 13689
mp 13540 1337 13690
intro 13691
gen 13692
mp 131 1337 13693
intro 13694
dne 13695
intro 13696
intro 13697
gen 13698
gen 13699
gen 13700
gen 13701
mp 145 13534 13702
intro 13703
= 6025 17
spec 10044 8 1337
+ 252 18
= 13707 1
= 13707 13
= 1 3644
subst 13710 3793 112 1337 3800
refl 112
law 13712
subst 7433 112 3793 13711 13713
+ 1 13207
+ 3644 5
= 1 13716
= 13716 1
+ 3989 5
= 13719 1
+ 5 5551
spec 32 127 5875
+ 17 1037
= 13723 25
spec 5782 1 5783
refl 6026
law 13726
subst 13724 128 5551 13725 13727
+ 3989 1
+ 17 1372
= 13729 13730
spec 5504 127 5505
spec 13731 1 13732
subst 13720 6026 13721 13728 13733
subst 13720 13721 13715 13722 13734
= 13716 13
spec 5782 5 5783
refl 6330
law 13738
subst 13736 3793 13207 13737 13739
subst 13718 13216 13715 13735 13740
subst 13717 6330 13715 13741 13739
+ 127 13
+ 252 5557
= 13744 1
+ 5 3644
= 13746 8
refl 13608
law 13748
subst 13747 3793 13207 13737 13749
all 13583
spec 34 127 1337
spec 13751 1 13752
spec 6016 5 13753
subst 13745 13608 13715 13750 13754
= 13707 1372
refl 6025
law 13757
subst 13756 8 13 5817 13758
subst 13708 13743 13715 13755 13759
subst 13708 13715 6330 13742 13760
subst 13709 3793 112 13714 13761
subst 13708 113 17 13272 13762
mp 13705 13706 13763
intro 13764
mp 10046 1337 13765
intro 13766
gen 13767
mp 116 1337 13768
intro 13769
dne 13770
mp 5054 1337 13771
intro 13772
gen 13773
mp 116 1337 13774
intro 13775
dne 13776
intro 13777
intro 13778
gen 13779
gen 13780
gen 13781
mp 126 13704 13782
intro 13783
= 8217 1
spec 106 0 1337
= 8219 1
subst 13787 5 1 1337 8223
mp 13785 13786 13788
intro 13789
intro 13790
gen 13791
gen 13792
mp 111 13784 13793
intro 13794
= 8244 193
spec 100 51 1337
= 1 6
subst 13798 193 304 8263 13004
subst 8248 304 193 13799 8246
mp 13796 13797 13800
intro 13801
gen 13802
mp 103 13795 13803
intro 13804
spec 95 1 1337
spec 3 1 1337
mp 3 13806 13807
intro 13808
gen 13809
mp 98 13805 13810
intro 13811
= 8249 1
spec 90 0 1337
mp 13813 13814 8253
intro 13815
gen 13816
mp 93 13812 13817
intro 13818
* 69 193
* 5 193
* 17 13821
= 13820 13822
imp 84 13823
all 13824
* 59 0
* 1 0
* 5 13827
= 13826 13828
ind 84
* 69 0
= 13831 1
* 5 0
* 17 0
= 13834 70
= 1 13833
mul0 1
law 13837
refl 13827
law 13839
subst 13836 13827 0 13838 13840
refl 13833
law 13842
subst 13835 0 13827 13841 13843
= 1 13834
mul0 5
law 13846
subst 13845 13833 0 13847 13843
subst 9780 13833 13828 13844 13848
mul0 59
law 13850
subst 13832 0 13828 13849 13851
mp 13829 13830 13852
* 934 6
= 13854 1
+ 82 69
* 934 5
+ 13857 934
= 13858 1
+ 83 69
+ 8942 934
= 13861 1
+ 59 5
* 17 13863
+ 69 17
* 112 13865
= 13866 882
* 17 6
= 1 13868
mulS 5 1
law 13870
refl 13821
law 13872
subst 13869 13821 13863 13871 13873
refl 13864
law 13875
subst 13867 13863 13821 13874 13876
= 1 13866
+ 69 1
* 112 13879
+ 8942 882
= 13880 13881
spec 6465 59 6466
spec 13882 5 13883
subst 13878 13864 13860 13884 13876
subst 13862 13864 13822 13877 13885
= 13858 7997
refl 13856
law 13888
subst 13887 82 83 1337 13889
subst 13859 13860 13822 13886 13890
mulS 69 1
law 13892
subst 13855 13856 13822 13891 13893
intro 13894
gen 13895
mp 13825 13853 13896
gen 13897
gen 13898
mp 87 13819 13899
intro 13900
+ 112 17
* 13902 5
= 13903 1
* 1 18
* 5 13902
= 13906 1
+ 7600 64
+ 355 1307
= 13909 1
+ 70 64
+ 148 1307
= 13912 10369
spec 66 1 1337
spec 65 5 13914
refl 13911
law 13916
subst 13913 64 59 13915 13917
+ 1 1307
= 13909 13919
spec 65 17 13914
refl 13908
law 13922
subst 13920 7600 70 13921 13923
subst 13910 13911 77 13918 13924
* 5 113
+ 355 59
= 13926 13927
spec 73 17 5653
spec 13928 5 13929
subst 13907 13908 77 13925 13930
* 13902 1
* 1 13902
= 13932 13933
spec 66 18 1337
spec 13934 1 13935
subst 13904 13905 77 13931 13936
gen 13937
gen 13938
gen 13939
mp 81 13901 13940
intro 13941
* 17 13028
* 17 193
+ 69 13944
= 13943 13945
imp 72 13946
all 13947
* 5 8249
+ 59 13833
= 13949 13950
ind 72
* 17 8217
= 13953 1
= 69 1
+ 59 0
+ 69 0
= 13957 13879
refl 13956
law 13959
subst 13958 0 13833 13848 13960
= 1 13957
add0 59
law 13963
subst 13962 13956 59 13964 13960
subst 13955 13956 13950 13961 13965
= 13953 70
refl 13949
law 13968
subst 13967 8249 1 8253 13969
subst 13954 59 13950 13966 13970
mp 13951 13952 13971
* 112 13041
= 13973 1
* 17 9
s 18
* 112 13976
= 13977 1
+ 68 17
* 112 18
+ 13980 112
= 13981 1
+ 71 17
+ 934 148
+ 13984 112
= 13985 1
+ 70 17
+ 69 13987
+ 148 112
+ 934 13989
+ 934 1
= 13990 13991
* 112 6
= 1 13993
mulS 17 1
law 13995
refl 13944
law 13997
subst 13994 13944 13987 13996 13998
refl 13988
law 14000
subst 13992 13987 13944 13999 14001
+ 13984 1
+ 934 10369
= 14003 14004
+ 6236 5
+ 14006 1
+ 6236 8
= 14007 14008
all 14009
spec 23 69 1337
spec 14010 70 14011
spec 14005 17 14012
subst 13986 13988 13945 14002 14013
= 13981 3992
refl 13979
law 14016
subst 14015 68 71 1337 14017
subst 13982 13983 13945 14014 14018
mulS 17 8
law 14020
subst 13978 13979 13945 14019 14021
= 13973 882
addS 5 1
law 14024
refl 13943
law 14026
subst 14023 13028 9 14025 14027
subst 13974 13975 13945 14022 14028
intro 14029
gen 14030
mp 13948 13972 14031
gen 14032
gen 14033
mp 75 13942 14034
intro 14035
= 13821 11364
imp 65 14037
all 14038
= 13827 48
ind 65
= 13833 1
* 0 5
= 1 14043
spec 49 1 1337
refl 48
law 14046
subst 14044 48 0 14045 14047
subst 14042 0 48 14048 13838
mp 14040 14041 14049
= 13868 1
= 13865 1
+ 64 5
* 6 17
= 1 14054
spec 62 1 1337
spec 61 5 14056
refl 11364
law 14058
subst 14055 11364 14053 14057 14059
= 13865 42
refl 13863
law 14062
subst 14061 59 64 1337 14063
subst 14052 14053 11364 14060 14064
subst 14051 13863 11364 14065 13871
intro 14066
gen 14067
mp 14039 14050 14068
gen 14069
mp 67 14036 14070
intro 14071
* 6 193
+ 13821 193
= 14073 14074
imp 61 14075
all 14076
+ 13827 0
= 11505 14078
ind 61
= 11509 1
+ 13833 0
= 1 14082
add0 13827
law 14084
refl 14078
law 14086
subst 14083 14078 13827 14085 14087
subst 9780 13827 14078 14088 13841
subst 14081 0 14078 14089 11513
mp 14079 14080 14090
* 168 6
= 14092 1
+ 8475 168
= 14094 1
+ 60 6
+ 69 5
+ 14097 168
= 14098 1
+ 60 5
s 14100
+ 14097 17
s 14102
= 14103 1
+ 13863 1
s 14105
+ 13865 5
s 14107
= 14108 1
+ 13863 193
+ 13865 6
= 14111 13030
refl 14110
law 14113
subst 14112 13863 13821 13874 14114
= 1 14111
addS 13863 1
law 14117
subst 14116 14110 14106 14118 14114
subst 14109 14110 14074 14115 14119
= 14103 193
+ 14097 1
+ 13879 5
= 14122 14123
+ 1020 1
+ 13991 5
= 14125 14126
all 14127
spec 29 59 1337
spec 14128 1 14129
spec 14124 5 14130
refl 14101
law 14132
subst 14121 14100 14105 14131 14133
subst 14104 14106 14074 14120 14134
addS 60 5
law 14136
subst 14099 14101 14074 14135 14137
= 14094 13033
subst 14139 58 60 1337 11633
subst 14095 14096 14074 14138 14140
mulS 6 1
law 14142
subst 14093 11631 14074 14141 14143
intro 14144
gen 14145
mp 14077 14091 14146
gen 14147
mp 63 14072 14148
intro 14149
* 51 193
= 14151 193
imp 56 14152
all 14153
* 51 0
= 14155 0
ind 56
mul0 51
law 14158
mp 14156 14157 14159
* 51 6
= 14161 1
+ 55 51
+ 218 51
= 14164 1
+ 55 0
s 14166
+ 218 0
s 14168
= 14169 1
subst 10359 55 1 1337 10361
= 14169 193
add0 55
law 14173
refl 14167
law 14175
subst 14172 14166 55 14174 14176
subst 14170 10352 193 14171 14177
addS 55 0
law 14179
subst 14165 14167 193 14178 14180
mulS 51 1
law 14182
subst 14162 14163 193 14181 14183
intro 14184
gen 14185
mp 14154 14160 14186
mp 57 14150 14187
intro 14188
= 5599 1
+ 13827 1
+ 13833 5
= 14192 1
= 14192 13
refl 14191
law 14195
subst 14194 13827 0 13838 14196
subst 14193 2 1 13807 14197
mulS 1 0
law 14199
subst 14190 14191 1 14198 14200
gen 14201
mp 54 14189 14202
intro 14203
* 0 193
= 14205 0
imp 49 14206
all 14207
* 0 0
= 14209 0
ind 49
mul0 0
law 14212
mp 14210 14211 14213
* 0 6
= 14215 1
+ 48 0
+ 14043 0
= 14218 1
add0 48
law 14220
subst 14219 48 0 1337 14221
mulS 0 1
law 14223
subst 14216 14217 0 14222 14224
intro 14225
gen 14226
mp 14208 14214 14227
mp 50 14204 14228
intro 14229
= 113 25
imp 14231 11952
= 128 8
= 127 5
imp 14233 14234
all 14235
spec 40 17 1337
spec 14236 5 14237
spec 14232 1 14238
= 135 1
= 13089 1
spec 14 5 8245
subst 14241 13 8 14242 1337
subst 14240 42 8 14243 13125
mp 36 14239 14244
intro 14245
gen 14246
gen 14247
gen 14248
mp 47 14230 14249
intro 14250
+ 17 193
= 14252 13028
imp 14253 37
imp 38 14254
all 14255
= 8217 8249
imp 14257 104
ind 38
subst 13787 8249 1 8253 1337
subst 3057 8217 1 14260 13046
intro 14261
mp 14258 14259 14262
= 13084 9
inj 25 8
law 14265
+ 112 6
= 14267 1
subst 14268 13028 9 14025 1337
= 1 14267
addS 17 1
law 14271
refl 14252
law 14273
subst 14270 14252 13084 14272 14274
subst 13087 14252 9 14269 14275
mp 14264 14266 14276
mp 36 1337 14277
intro 14278
intro 14279
gen 14280
mp 14256 14263 14281
gen 14282
gen 14283
mp 41 14251 14284
intro 14285
+ 112 18
= 14287 1
+ 13902 5
= 14289 1
+ 5557 1
+ 17 112
+ 14292 1
= 14293 6308
spec 5504 17 5505
spec 14294 1 14295
= 14289 13
spec 3993 5 3994
refl 19
law 14299
subst 14297 18 5557 14298 14300
subst 14290 14291 31 14296 14301
= 1 14289
+ 13902 1
= 14304 6307
spec 6332 5 6333
spec 14305 1 14306
subst 14303 19 20 14307 14300
subst 14288 19 31 14302 14308
gen 14309
gen 14310
gen 14311
mp 35 14286 14312
intro 14313
+ 17 13
+ 135 17
= 1 14316
spec 6332 1 6333
spec 5503 5 14318
refl 26
law 14320
subst 14317 26 14315 14319 14321
= 14287 113
refl 20
law 14324
subst 14323 8 13 5817 14325
subst 14288 14315 26 14322 14326
subst 14290 20 26 14327 14307
gen 14328
gen 14329
gen 14330
mp 30 14314 14331
intro 14332
+ 18 193
+ 17 13028
= 14334 14335
imp 21 14336
all 14337
+ 8 0
+ 5 8249
= 14339 14340
ind 21
+ 18 0
= 14343 1
= 18 25
= 1 8217
refl 8249
law 14347
subst 14346 8249 1 8253 14348
refl 8
law 14350
subst 14345 1 8249 14349 14351
add0 8
law 14353
subst 14344 8 14340 14352 14354
mp 14341 14342 14355
+ 13902 6
= 14357 1
s 19
s 14289
= 14360 1
s 20
s 14287
= 14363 1
+ 17 9
+ 112 13976
= 14366 113
= 1 13041
subst 14368 13028 9 14025 13057
refl 14365
law 14370
subst 14367 9 13028 14369 14371
= 1 14366
addS 17 8
law 14374
subst 14373 14365 14362 14375 14371
subst 14364 14365 14335 14372 14376
= 14360 193
refl 14359
law 14379
subst 14378 19 20 1337 14380
subst 14361 14362 14335 14377 14381
addS 18 1
law 14383
subst 14358 14359 14335 14382 14384
intro 14385
gen 14386
mp 14338 14356 14387
gen 14388
gen 14389
mp 24 14333 14390
intro 14391
= 13028 8187
imp 14 14393
all 14394
= 8249 2
ind 14
+ 0 5
= 1 14398
refl 2
law 14400
subst 14399 2 1 13807 14401
subst 13785 1 2 14402 8253
mp 14396 14397 14403
= 13976 1
s 13
= 1 8190
spec 11 1 1337
spec 10 5 14408
subst 14407 8187 14406 14409 8265
= 13976 193
refl 9
law 14412
subst 14411 8 13 1337 14413
subst 14405 14406 8187 14410 14414
subst 13042 9 8187 14415 14025
intro 14416
gen 14417
mp 14395 14404 14418
gen 14419
mp 16 14392 14420
intro 14421
+ 6 193
s 13028
= 14423 14424
imp 10 14425
all 14426
+ 193 0
= 14428 8250
ind 10
+ 6 0
= 14431 1
subst 12982 1 8249 14349 13004
add0 193
law 14434
subst 14432 193 8250 14433 14435
mp 14429 14430 14436
+ 168 6
= 14438 1
s 7
s 8193
= 14441 1
s 9
s 13976
= 14444 193
refl 14443
law 14446
subst 14445 9 13028 14369 14447
= 14441 193
refl 14440
law 14450
subst 14449 7 9 1337 14451
subst 14442 14443 14424 14448 14452
addS 6 1
law 14454
subst 14439 14440 14424 14453 14455
intro 14456
gen 14457
mp 14427 14437 14458
gen 14459
mp 12 14422 14460
intro 14461
+ 0 193
= 14463 193
imp 3 14464
all 14465
+ 0 0
= 14467 0
ind 3
add0 0
law 14470
mp 14468 14469 14471
+ 0 6
= 14473 1
s 2
s 14398
= 14476 193
refl 14475
law 14478
subst 14477 2 1 1337 14479
addS 0 1
law 14481
subst 14474 14475 193 14480 14482
intro 14483
gen 14484
mp 14466 14472 14485
mp 4 14462 14486"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0))))))))))))) :=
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
