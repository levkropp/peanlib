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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
= 17 0
imp 18 6
all 19
imp 20 6
+ 4 1
v n3
= 22 23
imp 24 6
all 25
imp 26 6
* 4 10
s 28
= 17 29
imp 30 6
all 31
imp 32 6
* 1 29
+ 34 4
= 13 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 13
+ 43 1
v n7
= 44 45
imp 46 6
all 47
imp 48 6
s 10
+ 50 1
* 43 23
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 1 53
+ 58 10
= 0 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
v n9
* 10 67
s 68
+ 69 1
s 43
* 71 23
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 0 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 49 87
all 88
all 89
s 23
+ 91 1
v n5
s 93
* 94 10
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 1 96
+ 101 23
= 13 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 10 1
= 122 0
imp 123 6
all 124
imp 125 6
s 0
+ 127 1
* 10 93
= 128 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 126 134
imp 135 6
imp 136 6
imp 121 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 27 142
imp 21 143
imp 144 6
imp 15 145
imp 146 6
imp 147 6
imp 12 148
imp 149 6
= 1 3
imp 9 151
imp 14 151
v n6
= 44 154
imp 155 6
all 156
imp 157 6
imp 158 87
all 159
all 160
* 127 10
s 162
= 92 163
imp 164 6
all 165
imp 166 6
* 1 163
+ 168 23
= 13 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 176 6
imp 161 177
imp 178 6
imp 179 6
imp 42 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 6
all 186
imp 187 6
imp 188 137
imp 189 6
imp 190 6
all 191
imp 192 6
imp 27 193
imp 21 194
imp 195 6
imp 153 196
imp 197 6
imp 198 6
imp 152 199
imp 200 6
= 10 1
imp 201 202
imp 150 203
all 204
all 205
all 206
all 207"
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
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 259 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 259 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 722 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 259 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 259 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 259 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
= 25 51
imp 1374 89
all 1375
imp 1376 89
imp 1377 191
= 0 0
imp 1379 191
= 228 17
imp 1381 89
all 1382
imp 1383 89
= 233 0
imp 1385 89
all 1386
imp 1387 89
= 8 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 233 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 926 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1388 1406
imp 1384 1407
imp 1408 89
imp 1380 1409
imp 1410 89
imp 1411 89
imp 1378 1412
imp 1413 89
imp 1414 191
all 1415
all 1416
imp 359 191
imp 241 1418
all 1419
all 1420
all 1421
= 128 51
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
hyp
imp 1282 89
= 228 127
imp 1430 89
all 1431
imp 1432 89
= 17 1
imp 337 1434
imp 121 1435
spec 214 5 1428
spec 1436 1 1437
imp 219 89
spec 225 1 1428
spec 224 5 1440
= 722 390
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 533 1446
imp 1447 89
imp 1448 89
imp 1246 1449
imp 1450 89
imp 1451 89
all 1452
imp 1426 243
imp 1282 243
imp 1453 89
imp 658 1456
imp 1433 1457
imp 1458 89
imp 1455 1459
imp 1460 89
imp 1461 89
imp 1454 1462
imp 1463 89
imp 1281 191
imp 1284 191
imp 264 1302
all 1467
all 1468
imp 1469 322
imp 1470 89
imp 1471 89
imp 259 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 1342
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 529 1485
imp 1276 1486
imp 1487 89
imp 1466 1488
imp 1489 89
imp 1490 89
imp 1465 1491
imp 1492 89
imp 1493 1485
imp 529 1494
imp 1276 1495
= 228 260
imp 1497 89
all 1498
imp 1499 89
+ 260 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 191
v n11
* 5 1507
s 1508
+ 1509 1
= 1510 286
imp 1511 89
all 1512
imp 1513 89
+ 291 1508
= 127 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 279 1522
imp 264 1523
all 1524
all 1525
imp 1526 322
imp 1527 89
imp 1528 89
imp 259 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
= 305 897
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 337 1542
imp 1543 89
imp 1544 89
imp 1537 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 237 1550
imp 1500 1551
imp 1552 89
imp 244 1553
imp 1554 89
imp 1555 89
imp 1506 1556
imp 1557 89
imp 1558 1550
imp 237 1559
imp 1500 1560
all 1561
spec 364 112 1428
spec 1562 17 1563
spec 1496 5 1564
mp 1433 1565 1428
mp 658 1566 1428
mp 1464 1567 1428
= 722 127
imp 1569 89
all 1570
imp 1571 89
spec 181 112 1428
= 1334 17
imp 1574 89
all 1575
imp 1576 89
= 1334 5
imp 1578 89
all 1579
imp 1580 89
imp 108 1581
imp 1577 1582
+ 927 1
= 1584 17
imp 1585 89
all 1586
imp 1587 89
= 1584 5
imp 1589 89
all 1590
imp 1591 89
imp 108 1592
imp 1588 1593
all 1594
spec 125 304 1428
spec 1595 1 1596
spec 1583 112 1597
imp 1281 243
imp 1284 243
imp 1049 1302
all 1601
all 1602
imp 1603 1068
imp 1604 89
imp 1605 89
imp 259 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 1342
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 529 1619
imp 1276 1620
imp 1621 89
imp 1600 1622
imp 1623 89
imp 1624 89
imp 1599 1625
imp 1626 89
imp 1505 1282
= 127 0
imp 1629 1282
imp 1202 1523
all 1631
all 1632
imp 1633 1318
imp 1634 89
imp 1635 89
imp 259 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 8 260
imp 1645 89
all 1646
imp 1647 89
= 1584 897
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1648 1653
imp 1654 89
imp 1655 89
imp 1644 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1263 1661
imp 1500 1662
imp 1663 89
imp 1630 1664
imp 1665 89
imp 1666 89
imp 1628 1667
imp 1668 89
= 305 127
imp 1670 89
all 1671
imp 1672 89
imp 1329 1581
imp 1673 1674
imp 1669 1675
imp 1263 1676
imp 1500 1677
= 228 683
imp 1679 89
all 1680
imp 1681 89
= 233 260
imp 1683 89
all 1684
imp 1685 89
+ 683 1
= 1687 51
imp 1688 89
all 1689
imp 1690 89
imp 1691 1284
= 389 0
imp 1693 1284
= 169 862
imp 1695 89
all 1696
imp 1697 89
v n12
* 5 1699
s 1700
+ 1701 1
= 1702 286
imp 1703 89
all 1704
imp 1705 89
+ 291 1700
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 279 1714
imp 1698 1715
all 1716
all 1717
s 683
* 1719 5
s 1720
= 305 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 112
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
imp 1734 89
imp 1718 1735
imp 1736 89
imp 1737 89
imp 259 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 8 683
imp 1747 89
all 1748
imp 1749 89
+ 1719 1
= 1751 281
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 1758 89
imp 1746 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1686 1764
imp 1682 1765
imp 1766 89
imp 1694 1767
imp 1768 89
imp 1769 89
imp 1692 1770
imp 1771 89
= 722 17
imp 1773 89
all 1774
imp 1775 89
imp 1537 1592
imp 1776 1777
imp 1772 1778
imp 1686 1779
imp 1682 1780
all 1781
= 228 280
imp 1783 89
all 1784
imp 1785 89
= 233 683
imp 1787 89
all 1788
imp 1789 89
+ 280 1
= 1791 51
imp 1792 89
all 1793
imp 1794 89
imp 1795 1282
= 260 0
imp 1797 1282
v n13
* 5 1799
s 1800
+ 1801 1
= 1802 286
imp 1803 89
all 1804
imp 1805 89
+ 291 1800
= 127 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 279 1814
imp 1202 1815
all 1816
all 1817
imp 1818 1318
imp 1819 89
imp 1820 89
imp 259 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 8 280
imp 1830 89
all 1831
imp 1832 89
s 280
+ 1834 1
= 1835 1122
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
imp 1842 89
imp 1829 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1790 1848
imp 1786 1849
imp 1850 89
imp 1798 1851
imp 1852 89
imp 1853 89
imp 1796 1854
imp 1855 89
imp 264 1715
all 1857
all 1858
imp 1859 322
imp 1860 89
imp 1861 89
imp 259 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
= 1751 5
imp 1871 89
all 1872
imp 1873 89
imp 1870 1874
imp 1359 1875
imp 1856 1876
imp 1790 1877
imp 1786 1878
all 1879
all 1880
= 228 862
imp 1882 89
all 1883
imp 1884 89
+ 862 1
= 1886 51
imp 1887 89
all 1888
imp 1889 89
imp 1890 1282
v n14
* 5 1892
s 1893
+ 1894 1
= 1895 286
imp 1896 89
all 1897
imp 1898 89
+ 291 1893
= 127 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 279 1907
imp 1202 1908
all 1909
all 1910
imp 1911 1318
imp 1912 89
imp 1913 89
imp 259 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 1334 1287
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1333 1927
imp 1928 89
imp 1929 89
imp 1922 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 529 1935
imp 1885 1936
imp 1937 89
imp 1285 1938
imp 1939 89
imp 1940 89
imp 1891 1941
imp 1942 89
imp 264 1815
all 1944
all 1945
imp 1946 322
imp 1947 89
imp 1948 89
imp 259 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 1363
imp 1359 1958
imp 1943 1959
imp 529 1960
imp 1885 1961
all 1962
all 1963
all 1964
spec 1372 127 1428
spec 1965 112 1966
spec 1881 5 1967
spec 1782 17 1968
spec 1678 1 1969
mp 1276 1970 1428
mp 529 1971 1428
mp 1627 1972 1428
mp 879 1973 1428
mp 1246 1974 1428
mp 1363 1598 1975
mp 533 1976 1428
mp 1572 1573 1977
intro 1978
mp 1445 1428 1428
intro 1980
intro 1981
mp 1447 1428 1982
intro 1983
dne 1984
mp 1445 1979 1985
intro 1986
mp 533 1428 1428
intro 1988
intro 1989
mp 1447 1428 1990
intro 1991
dne 1992
mp 533 1987 1993
intro 1994
mp 1448 1428 1428
intro 1996
intro 1997
mp 1450 1428 1998
intro 1999
dne 2000
mp 1448 1995 2001
intro 2002
mp 1246 1428 1428
intro 2004
intro 2005
mp 1450 1428 2006
intro 2007
dne 2008
mp 1246 2003 2009
intro 2010
mp 1451 2011 1428
mp 89 1428 2012
intro 2013
gen 2014
mp 1453 1568 2015
intro 2016
dne 2017
intro 2018
mp 1439 1441 2019
mp 108 1438 2020
= 305 5
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2026 337
spec 225 5 1428
spec 2027 1 2028
imp 1151 1449
imp 2030 89
imp 2031 89
all 2032
imp 1426 191
imp 1282 191
imp 2033 89
imp 658 2036
imp 1433 2037
imp 2038 89
imp 2035 2039
imp 2040 89
imp 2041 89
imp 2034 2042
imp 2043 89
spec 1496 1 1564
mp 1433 2045 1428
mp 658 2046 1428
mp 2044 2047 1428
imp 1505 1284
imp 1629 1284
imp 1698 1523
all 2051
all 2052
imp 2053 1735
imp 2054 89
imp 2055 89
imp 259 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1656
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1263 2069
imp 1500 2070
imp 2071 89
imp 2050 2072
imp 2073 89
imp 2074 89
imp 2049 2075
imp 2076 89
= 722 112
imp 2078 89
all 2079
imp 2080 89
imp 1614 1581
imp 2081 2082
imp 2077 2083
imp 1263 2084
imp 1500 2085
imp 1691 1629
imp 1693 1629
= 169 1286
imp 2089 89
all 2090
imp 2091 89
imp 2092 1715
all 2093
all 2094
* 1834 5
s 2096
= 305 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 112
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2095 2111
imp 2112 89
imp 2113 89
imp 259 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 1759
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1686 2127
imp 1682 2128
imp 2129 89
imp 2088 2130
imp 2131 89
imp 2132 89
imp 2087 2133
imp 2134 89
imp 1577 1777
imp 2135 2136
imp 1686 2137
imp 1682 2138
all 2139
spec 1881 17 1967
spec 2140 5 2141
spec 2086 1 2142
mp 1276 2143 1428
mp 529 2144 1428
mp 1355 2145 1428
mp 1359 2146 1428
mp 1151 2147 1428
mp 1363 1598 2148
mp 533 2149 1428
mp 1572 1573 2150
intro 2151
mp 1445 2152 1985
intro 2153
mp 533 2154 1993
intro 2155
mp 2030 1428 1998
intro 2157
dne 2158
mp 1448 2156 2159
intro 2160
mp 1151 1428 1428
intro 2162
intro 2163
mp 2030 1428 2164
intro 2165
dne 2166
mp 1151 2161 2167
intro 2168
mp 2031 2169 1428
mp 89 1428 2170
intro 2171
gen 2172
mp 2033 2048 2173
intro 2174
dne 2175
intro 2176
mp 223 2029 2177
mp 204 2021 2178
intro 2179
= 0 17
imp 2181 89
= 2 112
imp 2183 89
all 2184
imp 2185 89
= 0 1
imp 2187 89
imp 2188 369
imp 97 2189
spec 210 0 1428
spec 2190 17 2191
spec 97 17 1428
mp 2186 2192 2193
refl 0
law 2195
subst 191 0 17 1428 2196
mp 1282 1428 2197
intro 2198
mp 2182 2194 2199
mp 658 2180 2200
intro 2201
= 1277 5
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
= 7 389
imp 2208 89
all 2209
imp 2210 89
imp 2207 2211
spec 221 112 1428
spec 2212 51 2213
mp 1427 2214 1428
mp 1433 2202 2215
mp 104 1428 2216
intro 2217
= 1 5
= 233 390
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 1392 2224
imp 2225 89
imp 2226 89
imp 1151 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 1388 2232
imp 1433 2233
imp 2234 89
imp 1380 2235
imp 2236 89
imp 2237 89
imp 2034 2238
imp 2239 89
= 233 975
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 1392 2245
imp 2246 89
imp 2247 89
imp 1480 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 1388 2253
imp 1276 2254
imp 2255 89
imp 1380 2256
imp 2257 89
imp 2258 89
imp 1465 2259
imp 2260 89
imp 2261 191
spec 1416 112 1428
spec 2262 1 2263
imp 191 243
= 169 975
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 204 2270
imp 2271 89
imp 2272 89
imp 1614 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 369 2278
imp 1276 2279
imp 2280 89
imp 2265 2281
imp 2282 89
imp 2283 89
imp 1599 2284
imp 2285 89
subst 2286 17 0 1428 1428
mp 2240 2264 2287
refl 1
law 2289
subst 2219 1 0 2288 2290
imp 1379 243
imp 1246 2227
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 1388 2297
imp 1433 2298
imp 2299 89
imp 2292 2300
imp 2301 89
imp 2302 89
imp 1454 2303
imp 2304 89
spec 2262 5 2263
imp 191 1282
imp 1329 2273
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 369 2312
imp 1276 2313
imp 2314 89
imp 2307 2315
imp 2316 89
imp 2317 89
imp 1283 2318
imp 2319 89
subst 2320 17 0 1428 1428
mp 2305 2306 2321
subst 1434 0 1 2291 2322
mp 104 1428 2323
intro 2324
mp 1429 2218 2325
intro 2326
dne 2327
mp 104 1428 2328
intro 2329
imp 1493 191
imp 1281 2331
imp 1558 191
imp 1505 2333
all 2334
spec 1421 112 1428
spec 2335 17 2336
spec 2332 1 2337
mp 1426 2338 1428
mp 2044 2339 1428
subst 2219 1 0 2340 2290
spec 2332 5 2337
mp 1426 2342 1428
mp 1464 2343 1428
subst 1434 0 1 2341 2344
mp 104 1428 2345
intro 2346
mp 1427 2330 2347
intro 2348
dne 2349
intro 2350
intro 2351
gen 2352
gen 2353
gen 2354
gen 2355
intro 2356
mp 242 1428 1428
intro 2358
intro 2359
mp 358 1428 2360
intro 2361
dne 2362
mp 241 2363 1428
intro 2364
intro 2365
gen 2366
gen 2367
gen 2368
mp 1422 2357 2369
intro 2370
mp 1411 1428 1428
intro 2372
intro 2373
mp 1413 1428 2374
intro 2375
dne 2376
mp 1380 1428 1428
intro 2378
intro 2379
mp 1410 2377 2380
intro 2381
dne 2382
mp 1379 2383 2196
intro 2384
gen 2385
gen 2386
mp 1417 2371 2387
intro 2388
imp 1629 191
imp 1537 1656
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 1263 2395
imp 1500 2396
imp 2397 89
imp 2390 2398
imp 2399 89
imp 2400 89
imp 1506 2401
imp 2402 89
imp 2403 2395
imp 1263 2404
imp 1500 2405
imp 1691 191
= 305 281
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 337 2412
imp 2413 89
imp 2414 89
imp 1870 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 237 2420
imp 1682 2421
imp 2422 89
imp 244 2423
imp 2424 89
imp 2425 89
imp 2407 2426
imp 2427 89
imp 2428 2420
imp 237 2429
imp 1682 2430
all 2431
spec 364 127 1428
spec 2432 112 2433
spec 2406 17 2434
mp 1276 2435 1428
mp 529 2436 1428
mp 1355 2437 1428
+ 975 1
= 2439 17
imp 2440 89
all 2441
imp 2442 89
* 17 683
= 1584 2444
imp 2445 89
all 2446
imp 2447 89
+ 2444 1
= 2449 5
imp 2450 89
all 2451
imp 2452 89
imp 2453 1592
imp 2448 2454
= 1751 17
imp 2456 89
all 2457
imp 2458 89
imp 108 1874
imp 2459 2460
all 2461
* 1 389
spec 125 306 1428
spec 2462 2463 2464
spec 2455 5 2465
mp 1338 2466 1428
imp 1603 1104
imp 2468 89
imp 2469 89
imp 259 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 169 1834
imp 2479 89
all 2480
imp 2481 89
imp 2482 1302
all 2483
all 2484
* 112 280
s 2486
+ 2487 1
s 927
* 2489 5
s 2490
= 2488 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 2486
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2485 2505
imp 2506 89
imp 2507 89
imp 259 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
= 1334 127
imp 2517 89
all 2518
imp 2519 89
s 862
= 169 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 1523
all 2526
all 2527
* 127 862
s 2529
+ 2530 1
s 1719
* 2532 5
s 2533
= 2531 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 2529
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2528 2548
imp 2549 89
imp 2550 89
imp 259 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1644 2453
imp 2559 2560
imp 2520 2561
imp 1790 2562
= 233 280
imp 2564 89
all 2565
imp 2566 89
= 1584 389
imp 2568 89
all 2569
imp 2570 89
s 1286
= 169 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 1715
all 2577
all 2578
s 1834
* 2580 5
s 2581
= 722 2582
imp 2583 89
all 2584
imp 2585 89
* 1 2582
+ 2587 127
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
imp 2595 89
imp 2579 2596
imp 2597 89
imp 2598 89
imp 259 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 1746 108
imp 2607 2608
imp 2571 2609
imp 2567 2610
all 2611
= 233 862
imp 2613 89
all 2614
imp 2615 89
= 1751 112
imp 2617 89
all 2618
imp 2619 89
s 1507
= 169 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 1815
all 2626
all 2627
s 2521
* 2629 5
s 2630
= 722 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 127
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2628 2645
imp 2646 89
imp 2647 89
imp 259 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 1049 1815
all 2657
all 2658
imp 2659 1068
imp 2660 89
imp 2661 89
imp 259 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 108
imp 2656 2671
imp 2620 2672
imp 2616 2673
all 2674
all 2675
= 233 1286
imp 2677 89
all 2678
imp 2679 89
imp 1911 1221
imp 2681 89
imp 2682 89
imp 259 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 1049 1908
all 2692
all 2693
imp 2694 1068
imp 2695 89
imp 2696 89
imp 259 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 108
imp 2691 2706
imp 132 2707
imp 2680 2708
all 2709
all 2710
all 2711
spec 1271 389 1428
spec 2712 304 2713
spec 2676 17 2714
spec 2612 2463 2715
spec 2563 5 2716
= 233 227
imp 2718 89
all 2719
imp 2720 89
= 228 5
imp 2722 89
all 2723
imp 2724 89
imp 2725 369
imp 2721 2726
imp 108 369
imp 237 2728
all 2729
spec 125 51 1428
spec 2730 227 2731
spec 2727 389 2732
spec 102 51 1428
mp 2721 2733 2734
mp 1500 2735 1428
mp 1686 2717 2736
mp 2081 2737 1428
* 112 862
s 2739
+ 2740 1
= 2741 2534
imp 2742 89
all 2743
imp 2744 89
+ 2539 2739
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2745 2751
imp 2752 89
imp 2753 89
imp 2528 2754
imp 2755 89
imp 2756 89
imp 259 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2064 2765
imp 931 1715
all 2767
all 2768
* 112 1286
s 2770
+ 2771 1
= 2772 940
imp 2773 89
all 2774
imp 2775 89
+ 945 2770
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
imp 2784 89
imp 2769 2785
imp 2786 89
imp 2787 89
imp 259 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 1870 2796
all 2797
spec 968 389 1428
spec 2798 112 2799
spec 2766 1 2800
mp 1329 2801 1428
mp 2516 2738 2802
mp 2478 2803 1428
mp 2443 2467 2804
intro 2805
mp 1338 1428 1428
intro 2807
intro 2808
mp 1340 1428 2809
intro 2810
dne 2811
mp 1338 2806 2812
intro 2813
mp 1333 1428 1428
intro 2815
intro 2816
mp 1340 1428 2817
intro 2818
dne 2819
mp 1333 2814 2820
intro 2821
mp 1341 1428 1428
intro 2823
intro 2824
mp 1343 1428 2825
intro 2826
dne 2827
mp 1341 2822 2828
intro 2829
mp 1329 1428 1428
intro 2831
intro 2832
mp 1343 1428 2833
intro 2834
dne 2835
mp 1329 2830 2836
intro 2837
mp 1344 2838 1428
mp 1577 1428 2839
intro 2840
gen 2841
mp 1346 2438 2842
intro 2843
dne 2844
intro 2845
intro 2846
intro 2847
intro 2848
intro 2849
gen 2850
gen 2851
gen 2852
gen 2853
gen 2854
mp 1373 2389 2855
intro 2856
= 435 5
imp 2858 89
all 2859
imp 2860 89
imp 192 121
imp 2861 2862
spec 383 5 1428
spec 2863 1 2864
= 1277 127
imp 2866 89
all 2867
imp 2868 89
imp 1698 1302
all 2870
all 2871
= 1334 1721
imp 2873 89
all 2874
imp 2875 89
+ 1726 389
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2872 2885
imp 2886 89
imp 2887 89
imp 259 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 1329 2861
imp 2896 2897
imp 2869 2898
= 1501 389
imp 2900 89
all 2901
imp 2902 89
imp 2092 1523
all 2904
all 2905
= 722 2097
imp 2907 89
all 2908
imp 2909 89
+ 2102 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2918 89
imp 2906 2919
imp 2920 89
imp 2921 89
imp 259 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2064 380
imp 2930 2931
imp 2903 2932
all 2933
= 1687 112
imp 2935 89
all 2936
imp 2937 89
= 169 1507
imp 2939 89
all 2940
imp 2941 89
imp 2942 1715
all 2943
all 2944
* 2521 5
s 2946
= 722 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 127
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
imp 2945 2961
imp 2962 89
imp 2963 89
imp 259 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 1049 1715
all 2973
all 2974
imp 2975 1068
imp 2976 89
imp 2977 89
imp 259 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 380
imp 2972 2987
imp 2938 2988
all 2989
all 2990
imp 1818 1221
imp 2992 89
imp 2993 89
imp 259 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2670 380
imp 3002 3003
imp 132 3004
all 3005
all 3006
all 3007
spec 1253 127 1428
spec 3008 112 3009
spec 2991 17 3010
spec 2934 5 3011
spec 2899 1 3012
mp 132 3013 1428
mp 1232 3014 1428
mp 1246 3015 1428
mp 380 2865 3016
imp 369 2188
spec 189 0 1428
spec 3018 1 3019
imp 1329 369
imp 1537 369
all 3022
spec 1258 127 1428
mp 1263 3024 1428
spec 3023 17 3025
spec 3021 1 3026
mp 1246 3027 1428
mp 369 3020 3028
subst 2219 1 0 1428 2290
mp 2187 3029 3030
intro 3031
mp 192 3017 3032
intro 3033
intro 3034
intro 3035
intro 3036
gen 3037
gen 3038
gen 3039
gen 3040
gen 3041
mp 1272 2857 3042
intro 3043
imp 1045 369
all 3045
imp 1256 3046
all 3047
imp 1017 369
all 3049
ind 1256
imp 388 912
all 3052
all 3053
imp 3054 1006
imp 3055 89
imp 3056 89
imp 259 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 1018
spec 1020 5 1428
spec 3066 1 3067
mp 1017 3068 1428
subst 2219 1 51 3069 2290
spec 92 51 1428
subst 369 51 1 3070 3071
intro 3072
gen 3073
mp 3050 3051 3074
= 169 1719
imp 3076 89
all 3077
imp 3078 89
imp 3079 300
all 3080
all 3081
s 723
* 3083 5
s 3084
= 305 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 112
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 89
imp 3082 3099
imp 3100 89
imp 3101 89
imp 259 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 1205 1318
imp 3111 89
imp 3112 89
imp 259 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
* 1 127
= 5 3122
imp 3123 89
imp 3121 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3110 3129
imp 931 1137
all 3131
all 3132
imp 3133 1034
imp 3134 89
imp 3135 89
imp 259 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 5 2463
imp 3145 89
imp 1614 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3144 3151
all 3152
spec 1090 17 1428
spec 3153 5 3154
spec 3130 1 3155
mp 1045 3156 1428
= 1 17
mp 1081 1428 1428
intro 3159
intro 3160
mp 1083 1428 3161
intro 3162
dne 3163
refl 5
law 3165
subst 3158 5 1080 3164 3166
spec 433 1 1428
spec 432 112 3168
imp 3121 369
spec 3170 1 1428
mp 1079 1428 1428
intro 3172
intro 3173
mp 1083 1428 3174
intro 3175
dne 3176
mp 1079 3171 3177
mp 369 3169 3178
mp 529 3179 1428
subst 369 1080 5 3167 3180
mp 237 1428 3181
intro 3182
gen 3183
mp 1086 3157 3184
intro 3185
dne 3186
intro 3187
gen 3188
intro 3189
gen 3190
mp 3048 3075 3191
intro 3192
gen 3193
mp 1259 3044 3194
intro 3195
imp 1537 89
all 3197
imp 1870 89
all 3199
imp 3200 89
spec 973 389 1428
spec 3201 1 3202
* 127 1
= 3204 112
imp 3205 89
all 3206
imp 3207 89
* 389 1
= 3209 5
imp 3210 89
all 3211
imp 3212 89
imp 2053 2885
imp 3214 89
imp 3215 89
imp 259 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
* 260 112
s 3225
+ 3226 1
= 3227 1721
imp 3228 89
all 3229
imp 3230 89
+ 1726 3225
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 2053 3240
imp 3241 89
imp 3242 89
imp 259 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
* 683 127
s 3252
+ 3253 1
= 3254 2097
imp 3255 89
all 3256
imp 3257 89
+ 2102 3252
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
imp 3266 89
imp 2095 3267
imp 3268 89
imp 3269 89
imp 259 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
* 127 5
= 3279 1
imp 2122 3280
imp 3278 3281
imp 2942 1815
all 3283
all 3284
imp 3285 2961
imp 3286 89
imp 3287 89
imp 259 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
= 305 2947
imp 3297 89
all 3298
imp 3299 89
+ 2952 112
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 3285 3309
imp 3310 89
imp 3311 89
imp 259 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 104
imp 3296 3321
all 3322
imp 2694 1104
imp 3324 89
imp 3325 89
imp 259 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 2705 104
imp 3334 3335
all 3336
all 3337
spec 1120 260 1428
spec 3338 127 3339
spec 3323 435 3340
spec 3282 17 3341
imp 676 1715
all 3343
all 3344
* 304 5
s 3346
= 3254 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 3252
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 3345 3361
imp 3362 89
imp 3363 89
imp 259 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
+ 1507 683
= 169 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 1715
all 3378
all 3379
* 683 112
s 3381
+ 3382 1
+ 862 389
s 3384
* 3385 5
s 3386
= 3383 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 3381
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3380 3401
imp 3402 89
imp 3403 89
imp 259 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 2986 3412
+ 1699 260
= 169 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 1815
all 3419
all 3420
* 280 112
s 3422
+ 3423 1
+ 1286 127
s 3425
* 3426 5
s 3427
= 3424 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 3422
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3421 3442
imp 3443 89
imp 3444 89
imp 259 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 1957 3453
all 3454
= 1584 2097
imp 3456 89
all 3457
imp 3458 89
+ 2102 260
= 17 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 89
imp 2906 3468
imp 3469 89
imp 3470 89
imp 259 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 2945 3309
imp 3480 89
imp 3481 89
imp 259 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 264 1908
all 3491
all 3492
imp 3493 322
imp 3494 89
imp 3495 89
imp 259 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
+ 1799 260
= 169 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 1908
all 3510
all 3511
+ 1507 127
s 3513
* 3514 5
s 3515
= 1162 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 1160
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
imp 3529 89
imp 3512 3530
imp 3531 89
imp 3532 89
imp 259 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3504 3541
all 3542
all 3543
imp 3490 3544
v n15
* 5 3546
s 3547
+ 3548 1
= 3549 286
imp 3550 89
all 3551
imp 3552 89
+ 291 3547
= 127 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 279 3561
imp 264 3562
all 3563
all 3564
imp 3565 322
imp 3566 89
imp 3567 89
imp 259 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 1156 3562
all 3577
all 3578
imp 3579 1180
imp 3580 89
imp 3581 89
imp 259 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3576 3590
all 3591
all 3592
imp 1957 3593
all 3594
spec 1197 260 1428
spec 3595 389 3596
spec 3545 112 3597
mp 3479 3598 1428
spec 3455 5 3599
spec 3413 1 3600
mp 1537 3601 1428
subst 3372 640 127 1428 3602
mp 3251 3342 3603
mp 3224 3604 1428
= 435 435
= 3204 3279
imp 3607 89
spec 3608 1 1428
refl 435
law 3610
mp 3606 3609 3611
intro 3612
subst 3213 435 17 3605 3613
mp 3208 1428 3614
intro 3615
gen 3616
mp 3198 3203 3617
intro 3618
dne 3619
mp 439 1428 3620
intro 3621
gen 3622
mp 131 1428 3623
intro 3624
dne 3625
intro 3626
intro 3627
intro 3628
gen 3629
gen 3630
gen 3631
gen 3632
gen 3633
mp 1254 3196 3634
intro 3635
+ 280 927
= 169 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 1137
all 3642
all 3643
+ 260 306
s 3645
* 3646 5
s 3647
= 1162 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 1160
= 17 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 89
imp 3644 3662
imp 3663 89
imp 3664 89
imp 259 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3144 3673
all 3674
imp 1193 3675
all 3676
imp 388 300
all 3678
all 3679
imp 3680 1006
imp 3681 89
imp 3682 89
imp 259 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 683 0
= 169 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 300
all 3697
all 3698
* 127 112
s 3700
+ 3701 1
+ 389 0
s 3703
* 3704 5
s 3705
= 3702 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 3700
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3699 3720
imp 3721 89
imp 3722 89
imp 259 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3691 3731
all 3732
ind 1193
+ 280 0
= 169 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 1137
all 3740
all 3741
+ 260 0
s 3743
* 3744 5
s 3745
= 305 3746
imp 3747 89
all 3748
imp 3749 89
* 1 3746
+ 3751 112
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
imp 3759 89
imp 3742 3760
imp 3761 89
imp 3762 89
imp 259 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 1 69
= 70 17
imp 388 1137
all 3774
all 3775
imp 3776 1006
imp 3777 89
imp 3778 89
imp 259 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 1018
spec 1020 112 1428
spec 3788 1 3789
mp 3691 3790 1428
subst 2219 1 51 3791 2290
spec 53 5 1428
subst 3773 51 1 3792 3793
refl 59
law 3795
subst 3772 59 5 3794 3796
imp 676 1137
all 3798
all 3799
= 1334 3347
imp 3801 89
all 3802
imp 3803 89
+ 3352 389
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 3800 3813
imp 3814 89
imp 3815 89
imp 259 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
+ 17 0
+ 112 0
= 1 3826
add0 17
law 3828
refl 3825
law 3830
subst 3827 3825 17 3829 3831
subst 3824 17 3825 3832 1428
subst 3771 5 59 3797 3833
intro 3834
gen 3835
mp 3733 3734 3836
imp 3079 1302
all 3838
all 3839
imp 3840 3099
imp 3841 89
imp 3842 89
imp 259 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
* 1 260
= 5 3852
imp 3853 89
imp 1644 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3851 3859
imp 931 1523
all 3861
all 3862
imp 3863 1034
imp 3864 89
imp 3865 89
imp 259 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
* 1 683
= 5 3875
imp 3876 89
imp 2986 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3874 3882
all 3883
spec 1090 127 1428
spec 3884 5 3885
spec 3860 1 3886
mp 3144 3887 1428
+ 862 1719
= 169 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 1302
all 3894
all 3895
* 260 127
s 3897
+ 3898 1
+ 683 723
s 3900
* 3901 5
s 3902
= 3899 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 3897
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3896 3917
imp 3918 89
imp 3919 89
imp 259 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 1286 1834
= 169 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 1523
all 3934
all 3935
s 3637
* 3937 5
s 3938
= 305 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 112
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
imp 3936 3953
imp 3954 89
imp 3955 89
imp 259 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
* 435 389
* 3279 260
= 3966 1
* 112 2463
* 127 975
= 3969 3204
subst 3158 5 2463 1428 3166
refl 3968
law 3972
subst 3970 2463 5 3971 3973
* 1 935
= 1 3969
= 3969 1
* 1080 389
* 338 1
* 5 3204
= 3979 3980
spec 86 1 1428
spec 85 112 3982
spec 3981 389 3983
= 3966 3852
= 3204 3122
spec 66 112 1428
spec 3986 1 3987
refl 3965
law 3989
subst 3985 435 1080 3988 3990
= 1 3966
* 3279 1
* 127 59
= 3993 3994
* 389 5
* 3996 1
* 389 59
= 3997 3998
all 3999
spec 86 112 1428
spec 4000 1 4001
spec 3995 389 4002
subst 3992 3965 3968 4003 3990
subst 3977 3965 3978 3991 4004
subst 3977 3978 3975 3984 4005
subst 3976 3968 3975 4006 3973
subst 3967 3978 3975 3984 3991
subst 3967 3975 3968 4007 4008
subst 3967 3968 148 3974 4009
imp 676 1523
all 4011
all 4012
* 3252 862
s 4014
+ 4015 1
= 4016 3347
imp 4017 89
all 4018
imp 4019 89
+ 3352 4014
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 4013 4029
imp 4030 89
imp 4031 89
imp 259 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
s 133
+ 127 168
+ 389 112
s 4043
= 4044 1
+ 17 127
+ 51 4046
+ 389 304
= 1 4048
= 4048 1
+ 51 17
+ 127 4051
+ 51 112
+ 389 4053
= 4054 1
+ 51 133
+ 51 4043
= 4057 233
+ 1 389
= 1277 4059
spec 15 127 1428
spec 4060 17 4061
refl 4056
law 4063
subst 4058 133 4046 4062 4064
+ 389 233
+ 51 1277
= 4066 4067
+ 260 8
+ 5 1501
= 4069 4070
all 4071
spec 34 127 1428
spec 4072 51 4073
spec 4068 17 4074
subst 4055 4056 4047 4065 4075
= 4048 1277
= 304 1
+ 17 51
+ 1 112
= 113 4080
spec 15 17 1428
spec 4081 51 4082
+ 112 51
= 1 4084
= 4084 1
s 3825
s 3826
= 4088 193
refl 4087
law 4090
subst 4089 3825 17 3829 4091
addS 17 0
law 4093
subst 4086 4087 168 4092 4094
refl 4079
law 4096
subst 4085 4079 168 4095 4097
subst 4078 4079 4051 4083 4098
refl 4042
law 4100
subst 4077 168 4051 4099 4101
subst 4050 4052 4047 4076 4102
subst 4049 4042 4047 4103 4101
+ 4046 51
+ 112 389
+ 4106 51
= 4107 1
+ 51 127
+ 17 4109
+ 112 233
+ 51 113
= 4111 4112
+ 127 8
+ 5 128
= 4114 4115
all 4116
spec 34 17 1428
spec 4117 51 4118
spec 4113 127 4119
+ 127 51
+ 17 4121
+ 389 51
+ 112 4123
= 4124 113
spec 4060 51 4061
refl 4122
law 4127
subst 4125 4121 4109 4126 4128
+ 4106 1
+ 112 1277
= 4130 4131
+ 127 5
+ 4133 1
= 4134 4114
all 4135
spec 23 17 1428
spec 4136 127 4137
spec 4132 51 4138
subst 4108 4122 4110 4129 4139
subst 4108 4110 4047 4120 4140
s 4046
= 1 4107
+ 4046 0
s 4144
+ 4106 0
s 4146
= 4147 193
add0 4046
law 4149
refl 4145
law 4151
subst 4148 4144 4046 4150 4152
addS 4046 0
law 4154
subst 4108 4145 4142 4153 4155
refl 4105
law 4157
subst 4143 4105 4142 4156 4158
= 4044 193
refl 4041
law 4161
subst 4160 133 4046 4062 4162
subst 4045 4142 4105 4159 4163
subst 4045 4105 4047 4141 4164
subst 4045 4047 4042 4104 4165
+ 862 683
= 169 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 1302
all 4172
all 4173
+ 683 389
s 4175
* 4176 5
s 4177
= 3227 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 3225
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 89
imp 4174 4192
imp 4193 89
imp 4194 89
imp 259 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
+ 1286 280
= 169 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 1523
all 4209
all 4210
s 1152
* 4212 5
s 4213
= 305 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 112
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
imp 4227 89
imp 4211 4228
imp 4229 89
imp 4230 89
imp 259 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
s 4204
= 169 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 1523
all 4245
all 4246
s 4212
* 4248 5
s 4249
= 2741 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 2739
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 4263 89
imp 4247 4264
imp 4265 89
imp 4266 89
imp 259 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4239 4275
spec 2798 133 2799
spec 4276 435 4277
= 3383 4214
imp 4279 89
all 4280
imp 4281 89
+ 4219 3381
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4290 89
imp 4211 4291
imp 4292 89
imp 4293 89
imp 259 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 1644 4302
spec 4303 1 1428
mp 1614 4304 1428
mp 4203 4278 4305
subst 4040 4041 4042 4166 4306
subst 3964 3965 148 4010 4307
intro 4308
mp 3145 1428 1428
intro 4310
intro 4311
mp 3147 1428 4312
intro 4313
dne 4314
mp 3145 4309 4315
intro 4316
mp 1614 1428 1428
intro 4318
intro 4319
mp 3147 1428 4320
intro 4321
dne 4322
mp 1614 4317 4323
intro 4324
mp 3148 4325 1428
mp 3928 1428 4326
intro 4327
gen 4328
mp 3150 3888 4329
intro 4330
dne 4331
intro 4332
gen 4333
intro 4334
gen 4335
mp 3677 3837 4336
intro 4337
gen 4338
gen 4339
gen 4340
mp 1198 3636 4341
intro 4342
= 722 3085
imp 4344 89
all 4345
imp 4346 89
+ 3090 127
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 89
imp 3082 4356
imp 4357 89
imp 4358 89
imp 259 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 3110 104
imp 4367 4368
all 4369
all 4370
imp 1119 4371
all 4372
= 722 246
imp 4374 89
all 4375
imp 4376 89
+ 251 127
= 17 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 4385 89
imp 3054 4386
imp 4387 89
imp 4388 89
imp 259 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 3065 104
imp 4397 4398
all 4399
all 4400
ind 1119
imp 3691 1018
spec 1020 17 1428
spec 4403 1 4404
mp 3065 4405 1428
subst 2219 1 51 4406 2290
spec 4403 5 4404
mp 4397 4408 1428
subst 1434 51 1 4407 4409
intro 4410
intro 4411
gen 4412
gen 4413
mp 4401 4402 4414
= 17 3122
imp 4416 89
imp 3121 4417
imp 4418 89
imp 4419 89
all 4420
imp 2482 1137
all 4422
all 4423
= 305 2491
imp 4425 89
all 4426
imp 4427 89
+ 2496 112
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
imp 4436 89
imp 4424 4437
imp 4438 89
imp 4439 89
imp 259 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 2872 1735
imp 4449 89
imp 4450 89
imp 259 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 3146
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4448 4464
imp 931 1302
all 4466
all 4467
imp 4468 1034
imp 4469 89
imp 4470 89
imp 259 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 1049 1523
all 4480
all 4481
imp 4482 1068
imp 4483 89
imp 4484 89
imp 259 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 3854
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4479 4498
all 4499
spec 1090 112 1428
spec 4500 17 4501
spec 4465 5 4502
mp 4367 4503 1428
= 17 2463
imp 4505 89
imp 4459 4506
imp 4507 89
imp 4508 89
all 4509
= 722 2491
imp 4511 89
all 4512
imp 4513 89
+ 2496 127
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
imp 4424 4523
imp 4524 89
imp 4525 89
imp 259 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 2525 1302
all 4535
all 4536
= 305 2534
imp 4538 89
all 4539
imp 4540 89
+ 2539 112
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 4537 4550
imp 4551 89
imp 4552 89
imp 259 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 2906 2111
imp 4562 89
imp 4563 89
imp 259 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 3854
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4561 4577
spec 3884 112 3885
spec 4578 5 4579
mp 4534 4580 1428
= 112 17
= 127 1
* 17 260
= 4584 1
= 1 112
mp 4505 1428 1428
intro 4587
intro 4588
mp 4507 1428 4589
intro 4590
dne 4591
refl 17
law 4593
subst 4586 17 2463 4592 4594
= 4584 3852
= 722 1721
imp 4597 89
all 4598
imp 4599 89
+ 1726 127
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
imp 4608 89
imp 2872 4609
imp 4610 89
imp 4611 89
imp 259 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 1334 2097
imp 4621 89
all 4622
imp 4623 89
+ 2102 389
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 2906 4633
imp 4634 89
imp 4635 89
imp 259 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4572 1434
imp 4644 4645
imp 3490 104
imp 2972 4647
all 4648
spec 4649 5 1428
spec 4646 1 4650
= 112 390
imp 4652 89
imp 4620 4653
mp 4620 1428 1428
intro 4655
intro 4656
mp 4654 1428 4657
intro 4658
dne 4659
mp 4620 4651 4660
mp 4459 1428 1428
intro 4662
intro 4663
mp 4507 1428 4664
intro 4665
dne 4666
mp 4459 4661 4667
refl 390
law 4669
subst 4596 5 1 4668 4670
subst 4585 2463 17 4595 4671
mp 4652 1428 1428
intro 4673
intro 4674
mp 4654 1428 4675
intro 4676
dne 4677
subst 4583 390 17 4672 4678
mp 4582 1428 4679
intro 4680
gen 4681
mp 4510 4581 4682
intro 4683
dne 4684
mp 37 1428 4685
intro 4686
gen 4687
mp 4421 4504 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
intro 4695
gen 4696
mp 4373 4415 4697
gen 4698
mp 1121 4343 4699
intro 4700
imp 4421 89
= 112 2463
imp 4703 89
imp 4459 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
* 723 17
s 4710
= 7 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 5
= 112 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 89
all 4725
= 389 272
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 270 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
all 4736
spec 505 5 1428
spec 4737 1 4738
spec 503 112 4739
= 127 3852
imp 4741 89
imp 4572 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
spec 4745 1 1428
= 127 252
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 250 4753
imp 4754 89
= 260 272
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 270 4760
imp 4761 89
= 260 1129
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 1128 4767
imp 4768 89
imp 4762 4769
imp 1202 4770
all 4771
all 4772
= 169 1207
imp 4774 89
all 4775
imp 4776 89
+ 1212 17
= 127 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 4785 89
imp 4773 4786
imp 4787 89
imp 4788 89
imp 4755 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
spec 4457 17 1428
* 51 17
s 4796
= 228 4797
imp 4798 89
all 4799
imp 4800 89
* 1 4797
+ 4802 51
= 112 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4801 4808
imp 4809 89
* 284 127
s 4811
= 283 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 281
= 389 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
imp 886 4825
imp 1049 4826
all 4827
all 4828
imp 4829 4725
imp 4830 89
imp 4831 89
imp 4810 4832
imp 4833 89
spec 4792 5 1428
mp 4810 1428 1428
= 305 1834
imp 4837 89
all 4838
imp 4839 89
= 7 549
imp 4841 89
all 4842
imp 4843 89
* 1 549
+ 4845 5
= 260 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4844 4851
imp 4852 89
s 304
* 4854 389
s 4855
= 1124 4856
imp 4857 89
all 4858
imp 4859 89
* 1 4856
+ 4861 1122
= 260 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
imp 4853 4869
imp 4840 4870
* 284 260
s 4872
= 1289 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 1287
= 683 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 692 4886
imp 2525 4887
all 4888
spec 4889 5 1428
spec 4871 1 4890
= 1687 1719
imp 4892 89
all 4893
imp 4894 89
= 305 280
imp 4896 89
all 4897
imp 4898 89
= 1791 5
imp 4900 89
all 4901
imp 4902 89
imp 4903 2025
imp 4899 4904
imp 108 1363
imp 1776 4906
all 4907
spec 125 6 1428
spec 4908 260 4909
spec 4905 927 4910
mp 1049 4911 1428
spec 102 260 1428
mp 4895 4912 4913
mp 3079 4891 4914
mp 886 4915 1428
intro 4916
intro 4917
gen 4918
gen 4919
mp 4829 1428 4920
mp 4724 4921 1428
intro 4922
mp 4831 4836 4923
intro 4924
mp 4834 4835 4925
intro 4926
mp 4794 4795 4927
intro 4928
mp 4459 1428 4929
* 3083 17
s 4931
= 977 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 975
= 112 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
= 722 4932
imp 4946 89
all 4947
imp 4948 89
+ 4937 127
= 112 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
* 2489 112
s 4958
= 1334 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 389
= 127 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
= 7 4959
imp 4973 89
all 4974
imp 4975 89
+ 4964 5
= 127 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 4583
imp 4972 4985
* 2532 127
s 4987
= 169 4988
imp 4989 89
all 4990
imp 4991 89
* 1 4988
+ 4993 17
= 389 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4992 4999
imp 5000 89
= 7 4988
imp 5002 89
all 5003
imp 5004 89
+ 4993 5
= 389 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 5013 104
imp 5001 5014
all 5015
= 169 549
imp 5017 89
all 5018
imp 5019 89
+ 4845 17
= 260 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 4853 104
imp 5028 5029
all 5030
all 5031
= 683 627
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 625 5037
imp 5038 89
= 683 776
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 775 5044
imp 5045 89
imp 5046 104
imp 5039 5047
all 5048
all 5049
all 5050
spec 789 17 1428
spec 5051 5 5052
spec 5032 306 5053
spec 5016 112 5054
spec 4986 2463 5055
mp 4957 5056 1428
= 1334 723
imp 5058 89
all 5059
imp 5060 89
= 1584 927
imp 5062 89
all 5063
imp 5064 89
* 927 112
s 5066
= 7 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5
= 127 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
= 899 4959
imp 5081 89
all 5082
imp 5083 89
+ 4964 897
= 127 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5080 5092
imp 5065 5093
imp 3079 4826
all 5095
spec 5096 127 1428
spec 5094 1 5097
spec 92 306 1428
mp 5061 5098 5099
mp 4724 5100 1428
mp 4945 5057 5101
mp 4703 4930 5102
intro 5103
mp 4706 4748 5104
intro 5105
mp 4747 1428 5106
intro 5107
gen 5108
mp 4726 4740 5109
intro 5110
dne 5111
intro 5112
mp 1033 1428 1428
intro 5114
intro 5115
mp 1035 1428 5116
intro 5117
dne 5118
mp 1033 5113 5119
intro 5120
mp 934 1428 1428
intro 5122
intro 5123
mp 1035 1428 5124
intro 5125
dne 5126
mp 934 5121 5127
intro 5128
mp 1036 1428 1428
intro 5130
intro 5131
mp 1038 1428 5132
intro 5133
dne 5134
mp 1036 5129 5135
intro 5136
mp 259 1428 1428
intro 5138
intro 5139
mp 1038 1428 5140
intro 5141
dne 5142
mp 259 5137 5143
intro 5144
mp 1039 5145 1428
mp 4709 1428 5146
intro 5147
gen 5148
mp 1041 1428 5149
intro 5150
dne 5151
mp 4702 1428 5152
intro 5153
gen 5154
mp 1044 1428 5155
intro 5156
dne 5157
intro 5158
gen 5159
gen 5160
gen 5161
mp 1091 4701 5162
intro 5163
= 5 51
= 17 51
= 722 4797
imp 5167 89
all 5168
imp 5169 89
+ 4802 127
= 112 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
= 7 4797
imp 5179 89
all 5180
imp 5181 89
+ 4802 5
= 112 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
= 112 1
imp 5190 5191
imp 5178 5192
* 51 112
s 5194
= 169 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 17
= 127 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
= 7 5195
imp 5209 89
all 5210
imp 5211 89
+ 5200 5
= 127 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5220 104
imp 5208 5221
all 5222
= 260 627
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 625 5228
imp 5229 89
= 260 776
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 775 5235
imp 5236 89
imp 5237 104
imp 5230 5238
all 5239
all 5240
all 5241
spec 789 5 1428
spec 5242 1 5243
spec 787 0 5244
spec 5223 17 5245
spec 5193 51 5246
mp 1005 5247 1428
mp 259 5248 1428
intro 5249
mp 1005 1428 1428
intro 5251
intro 5252
mp 1007 1428 5253
intro 5254
dne 5255
mp 1005 5250 5256
intro 5257
mp 993 1428 1428
intro 5259
intro 5260
mp 1007 1428 5261
intro 5262
dne 5263
mp 993 5258 5264
intro 5265
mp 1008 1428 1428
intro 5267
intro 5268
mp 1010 1428 5269
intro 5270
dne 5271
mp 1008 5266 5272
intro 5273
mp 1010 1428 5140
intro 5275
dne 5276
mp 259 5274 5277
intro 5278
mp 1011 5279 1428
mp 5166 1428 5280
intro 5281
gen 5282
mp 1013 1428 5283
intro 5284
dne 5285
mp 5165 1428 5286
intro 5287
gen 5288
mp 1016 1428 5289
intro 5290
dne 5291
intro 5292
gen 5293
gen 5294
mp 1021 5164 5295
intro 5296
imp 1045 89
all 5298
imp 5299 89
imp 972 5300
all 5301
imp 1017 89
all 5303
imp 5304 89
ind 972
spec 5303 51 1428
spec 420 1 1428
mp 420 5307 5308
intro 5309
mp 5305 5306 5310
imp 3110 89
all 5312
imp 5313 89
* 1 17
spec 5312 5315 1428
* 112 260
s 5317
+ 5318 1
= 5319 3085
imp 5320 89
all 5321
imp 5322 89
+ 3090 5317
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 89
imp 3082 5332
imp 5333 89
imp 5334 89
imp 259 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 1079 5343
* 112 683
s 5345
+ 5346 1
= 5347 940
imp 5348 89
all 5349
imp 5350 89
+ 945 5345
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 89
imp 3133 5360
imp 5361 89
imp 5362 89
imp 259 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 1151 5371
all 5372
spec 968 17 1428
spec 5373 5 5374
spec 5344 1 5375
mp 926 5376 1428
mp 965 5316 5377
intro 5378
mp 5314 1428 5379
intro 5380
gen 5381
mp 971 1428 5382
intro 5383
dne 5384
intro 5385
gen 5386
mp 5302 5311 5387
gen 5388
mp 974 5297 5389
intro 5390
* 127 260
s 5392
+ 5393 1
= 5394 3085
imp 5395 89
all 5396
imp 5397 89
+ 3090 5392
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5406 89
imp 3082 5407
imp 5408 89
imp 5409 89
imp 259 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
* 389 683
s 5419
+ 5420 1
= 5421 2491
imp 5422 89
all 5423
imp 5424 89
+ 2496 5419
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 4424 5434
imp 5435 89
imp 5436 89
imp 259 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
= 7 546
imp 5446 89
all 5447
imp 5448 89
* 1 546
+ 5450 5
= 260 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
imp 5458 279
imp 2482 5459
all 5460
all 5461
imp 5462 89
imp 5433 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 692 279
imp 2525 5471
all 5472
all 5473
imp 5474 89
imp 4549 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
* 17 127
= 862 831
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 829 5489
imp 5490 89
imp 5491 279
imp 264 5492
all 5493
all 5494
imp 5495 89
imp 321 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
all 5504
all 5505
spec 854 5 1428
spec 5506 1 5507
spec 852 304 5508
spec 5483 5484 5509
* 260 280
s 5511
+ 5512 1
= 5513 2534
imp 5514 89
all 5515
imp 5516 89
+ 2539 5511
= 17 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 89
imp 4537 5526
imp 5527 89
imp 5528 89
imp 259 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 2576 1523
all 5538
all 5539
* 683 862
s 5541
+ 5542 1
= 5543 2582
imp 5544 89
all 5545
imp 5546 89
+ 2587 5541
= 17 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5547 5553
imp 5554 89
imp 5555 89
imp 5540 5556
imp 5557 89
imp 5558 89
imp 259 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
= 112 252
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 250 5572
imp 5573 89
= 389 1294
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 1293 5579
imp 5580 89
imp 4733 5581
imp 2525 5582
all 5583
all 5584
= 112 5518
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5517 5590
imp 5591 89
imp 5592 89
imp 5585 5593
imp 5594 89
imp 5595 89
imp 5574 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
spec 5565 5 1428
spec 5599 1 1428
= 228 5195
imp 5604 89
all 5605
imp 5606 89
+ 5200 51
= 127 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
= 233 927
imp 5616 89
all 5617
imp 5618 89
= 233 1719
imp 5620 89
all 5621
imp 5622 89
* 51 127
s 5624
= 7 5625
imp 5626 89
all 5627
imp 5628 89
* 1 5625
+ 5630 5
= 389 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5629 5636
imp 5637 89
imp 5638 5190
imp 5623 5639
spec 5461 0 1428
spec 5640 51 5641
spec 425 389 1428
mp 5619 5642 5643
mp 5615 5644 1428
mp 259 1428 5645
= 5 683
imp 5647 89
* 284 389
s 5649
= 1124 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 1122
= 260 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
+ 284 1
= 5664 1834
imp 5665 89
all 5666
imp 5667 89
+ 4854 1
= 5669 2521
imp 5670 89
all 5671
imp 5672 89
* 4854 260
s 5674
= 7 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 5
= 683 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
* 4854 127
s 5689
= 7 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 5
= 389 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5688 5703
imp 5673 5704
* 1 280
imp 838 5458
imp 2576 5707
all 5708
spec 5709 6 1428
spec 5705 5706 5710
= 5669 6
imp 5712 89
all 5713
imp 5714 89
imp 2025 5715
spec 175 6 1428
spec 5716 683 5717
mp 1202 5718 1428
mp 5668 5711 5719
= 305 862
imp 5721 89
all 5722
imp 5723 89
* 304 260
s 5725
= 7 5726
imp 5727 89
all 5728
imp 5729 89
* 1 5726
+ 5731 5
= 683 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5730 5737
imp 5738 89
= 1289 5675
imp 5740 89
all 5741
imp 5742 89
+ 5680 1287
= 683 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5739 5751
imp 5724 5752
* 284 683
s 5754
= 1510 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 1508
= 280 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 838 5768
imp 2092 5769
all 5770
spec 5771 5 1428
spec 5753 1 5772
mp 1202 5773 1428
all 5709
imp 2625 872
all 5776
all 5777
= 305 2521
imp 5779 89
all 5780
imp 5781 89
imp 783 5739
imp 5782 5783
imp 5778 5784
s 1699
= 169 5786
imp 5787 89
all 5788
imp 5789 89
* 168 862
s 5791
= 7 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 5
= 1286 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 838
imp 5790 5806
all 5807
all 5808
imp 5458 838
imp 2576 5810
imp 5809 5811
all 5812
* 168 1286
s 5814
= 7 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 5
= 1507 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
imp 5828 871
imp 676 5829
all 5830
all 5831
imp 692 871
imp 879 5833
imp 5832 5834
all 5835
all 5836
* 168 1507
s 5838
= 7 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 5
= 1699 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
= 1286 685
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 682 5857
imp 5858 89
imp 5852 5859
imp 676 5860
all 5861
all 5862
= 280 802
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 800 5868
imp 5869 89
imp 5870 5805
imp 879 5871
imp 5863 5872
all 5873
all 5874
all 5875
* 168 1699
s 5877
= 7 5878
imp 5879 89
all 5880
imp 5881 89
* 1 5878
+ 5883 5
= 1799 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
imp 5891 692
imp 676 5892
all 5893
all 5894
imp 886 5828
imp 879 5896
imp 5895 5897
all 5898
all 5899
all 5900
all 5901
= 1892 864
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 861 5907
imp 5908 89
imp 5909 692
imp 676 5910
all 5911
all 5912
= 1699 685
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 682 5918
imp 5919 89
imp 886 5920
imp 879 5921
imp 5913 5922
all 5923
all 5924
all 5925
all 5926
all 5927
spec 895 389 1428
spec 5928 127 5929
spec 5902 112 5930
spec 5876 17 5931
spec 5837 1719 5932
spec 5813 5 5933
spec 5785 1 5934
mp 5775 5935 1428
mp 2482 5936 1428
mp 279 5937 1428
mp 5458 5774 5938
mp 5663 5720 5939
intro 5940
= 25 280
imp 5942 89
all 5943
imp 5944 89
imp 1434 89
imp 5946 2025
imp 121 5947
spec 210 5 1428
spec 5948 683 5949
= 305 6
imp 5951 89
all 5952
imp 5953 89
imp 5954 121
spec 449 5 1428
spec 5955 683 5956
mp 2482 5957 1428
mp 5945 5950 5958
mp 5648 5959 1428
mp 1202 5941 5960
mp 1136 1428 5961
intro 5962
* 17 1286
s 5964
+ 5965 1
s 6
* 5967 127
s 5968
= 5966 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 5964
= 389 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
subst 3158 5 683 1428 3166
* 2629 127
s 5984
= 1289 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 1287
= 389 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
* 1834 112
s 5999
= 7 6000
imp 6001 89
all 6002
imp 6003 89
* 1 6000
+ 6005 5
= 127 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
= 1751 6000
imp 6014 89
all 6015
imp 6016 89
+ 6005 683
= 127 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
* 2521 127
s 6026
= 1835 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 280
= 389 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
= 7 6027
imp 6041 89
all 6042
imp 6043 89
+ 6032 5
= 389 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6044 6050
imp 6051 89
= 683 1
imp 6052 6053
imp 6040 6054
* 2572 389
s 6056
= 169 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 17
= 260 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
= 7 6057
imp 6071 89
all 6072
imp 6073 89
+ 6062 5
= 260 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 104
imp 6070 6083
all 6084
= 169 5726
imp 6086 89
all 6087
imp 6088 89
+ 5731 17
= 683 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 5739 104
imp 6097 6098
all 6099
all 6100
= 280 627
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 625 6106
imp 6107 89
= 280 776
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 775 6113
imp 6114 89
imp 6115 104
imp 6108 6116
all 6117
all 6118
all 6119
spec 789 112 1428
spec 6120 17 6121
spec 6101 683 6122
spec 6085 260 6123
spec 6055 1 6124
* 1834 389
s 6126
= 1751 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 683
= 260 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
= 1835 1834
imp 6141 89
all 6142
imp 6143 89
+ 2521 1
= 6145 2521
imp 6146 89
all 6147
imp 6148 89
* 2521 260
s 6150
= 7 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 5
= 683 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
imp 6164 6052
imp 6149 6165
spec 5709 683 1428
spec 6166 260 6167
spec 92 1719 1428
mp 6144 6168 6169
mp 6140 6170 1428
mp 6025 6125 6171
= 169 590
imp 6173 89
all 6174
imp 6175 89
* 1 590
+ 6177 17
= 389 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6176 6183
imp 6184 89
subst 6185 5 683 1428 1428
mp 6013 6172 6186
subst 5998 260 1 6187 1428
subst 5982 683 5 5983 6188
mp 1136 1428 6189
intro 6190
mp 5648 5963 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
mp 4424 1428 6198
mp 5433 6199 1428
intro 6200
mp 5436 5646 6201
intro 6202
mp 5439 5603 6203
intro 6204
mp 5601 5602 6205
intro 6206
intro 6207
mp 5462 1428 1428
intro 6209
intro 6210
mp 5464 1428 6211
intro 6212
dne 6213
mp 5462 6208 6214
intro 6215
mp 5433 1428 1428
intro 6217
intro 6218
mp 5464 1428 6219
intro 6220
dne 6221
mp 5433 6216 6222
intro 6223
mp 5465 6224 1428
mp 5567 1428 6225
intro 6226
gen 6227
mp 5467 1428 6228
intro 6229
dne 6230
mp 5537 1428 6231
intro 6232
gen 6233
mp 5470 5510 6234
intro 6235
dne 6236
intro 6237
mp 321 1428 1428
intro 6239
intro 6240
mp 916 1428 6241
intro 6242
dne 6243
mp 321 6238 6244
intro 6245
mp 915 1428 1428
intro 6247
intro 6248
mp 916 1428 6249
intro 6250
dne 6251
mp 915 6246 6252
intro 6253
mp 917 1428 1428
intro 6255
intro 6256
mp 919 1428 6257
intro 6258
dne 6259
mp 917 6254 6260
intro 6261
mp 919 1428 5140
intro 6263
dne 6264
mp 259 6262 6265
intro 6266
mp 920 6267 1428
mp 5445 1428 6268
intro 6269
gen 6270
mp 922 1428 6271
intro 6272
dne 6273
mp 5418 1428 6274
intro 6275
gen 6276
mp 925 1428 6277
intro 6278
dne 6279
intro 6280
gen 6281
gen 6282
gen 6283
mp 969 5391 6284
intro 6285
* 304 683
s 6287
= 7 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 5
= 280 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
all 6302
imp 871 89
all 6304
imp 6305 89
= 1286 272
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 270 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
all 6316
spec 505 260 1428
spec 6317 389 6318
spec 6306 5 6319
= 169 6288
imp 6321 89
all 6322
imp 6323 89
+ 6293 17
= 280 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
* 306 280
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 862 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
* 306 260
s 6348
= 169 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 17
= 683 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
= 7 6349
imp 6363 89
all 6364
imp 6365 89
+ 6354 5
= 683 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 104
imp 6362 6375
* 723 683
s 6377
= 169 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 17
= 280 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
= 7 6378
imp 6392 89
all 6393
imp 6394 89
+ 6383 5
= 280 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 104
imp 6391 6404
all 6405
* 304 280
s 6407
= 169 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 17
= 862 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
= 7 6408
imp 6422 89
all 6423
imp 6424 89
+ 6413 5
= 862 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 104
imp 6421 6434
all 6435
all 6436
= 1286 627
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 625 6442
imp 6443 89
= 1286 776
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 775 6449
imp 6450 89
imp 6451 104
imp 6444 6452
all 6453
all 6454
all 6455
spec 789 389 1428
spec 6456 127 6457
spec 6437 17 6458
spec 6406 1 6459
spec 6376 5 6460
= 722 389
imp 6462 89
all 6463
imp 6464 89
imp 6347 6374
imp 6465 6466
imp 264 5806
all 6468
spec 6469 17 1428
spec 6467 1 6470
mp 1673 6471 1428
mp 6301 6472 1428
mp 4853 6461 6473
mp 5028 6474 1428
subst 6347 1 5 6475 1428
mp 6332 1428 6476
intro 6477
gen 6478
mp 6303 6320 6479
intro 6480
dne 6481
intro 6482
intro 6483
intro 6484
gen 6485
gen 6486
gen 6487
gen 6488
gen 6489
gen 6490
gen 6491
mp 896 6286 6492
intro 6493
imp 533 454
imp 369 6495
all 6496
+ 389 17
+ 6498 1
= 6499 5
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
imp 6506 89
imp 369 6507
imp 6508 89
imp 6509 89
all 6510
+ 260 112
+ 6512 1
= 6513 5
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 457 6518
imp 6519 89
imp 6520 89
imp 369 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
spec 467 113 1428
spec 6526 5 6527
imp 871 279
imp 1049 6529
all 6530
all 6531
imp 6532 89
imp 1103 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 838 809
imp 264 6542
all 6543
all 6544
imp 6545 89
all 6546
imp 1333 454
imp 369 6548
all 6549
= 1501 5
imp 6551 89
all 6552
imp 6553 89
imp 871 809
imp 1049 6555
all 6556
all 6557
imp 6558 89
all 6559
imp 6560 89
imp 6554 6561
imp 6550 6562
imp 369 6563
= 1687 5
imp 6565 89
all 6566
imp 6567 89
imp 5805 809
imp 676 6569
all 6570
all 6571
imp 6572 89
all 6573
imp 6574 89
imp 6568 6575
imp 457 6576
imp 369 6577
all 6578
= 1507 685
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 682 6584
imp 6585 89
imp 6586 809
imp 676 6587
all 6588
all 6589
imp 6590 89
all 6591
imp 6592 89
imp 4903 6593
imp 457 6594
imp 369 6595
all 6596
all 6597
spec 822 127 1428
spec 6598 112 6599
spec 6579 17 6600
spec 6564 1 6601
mp 369 6602 1428
mp 6497 6603 1428
= 1277 6498
imp 6605 89
all 6606
imp 6607 89
= 1501 6512
imp 6609 89
all 6610
imp 6611 89
imp 6517 6554
imp 6612 6613
= 1687 17
imp 6615 89
all 6616
imp 6617 89
imp 108 6568
imp 6618 6619
all 6620
spec 125 127 1428
spec 6621 4133 6622
spec 6614 1 6623
= 4133 4133
spec 6606 5 1428
refl 4133
law 6627
mp 6625 6626 6628
intro 6629
mp 6608 6624 6630
mp 6503 6631 1428
mp 2206 6604 6632
= 1334 1207
imp 6634 89
all 6635
imp 6636 89
+ 1212 389
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 5805 279
imp 1202 6646
all 6647
all 6648
imp 6649 89
imp 6645 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
* 723 112
s 6659
= 722 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 127
= 5 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
= 127 5451
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 5449 6678
imp 6679 89
= 112 5451
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 5449 6685
imp 6686 89
imp 6680 6687
imp 1049 6688
all 6689
all 6690
imp 6691 89
imp 6673 6692
imp 6693 89
imp 6694 89
all 6695
imp 1333 581
imp 369 6697
all 6698
imp 1648 662
imp 369 6700
all 6701
* 927 127
s 6703
= 169 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 17
= 5 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
= 389 685
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 682 6722
imp 6723 89
imp 6724 699
imp 1202 6725
all 6726
all 6727
imp 6728 89
imp 6717 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 337 6734
imp 6702 6735
imp 658 6736
imp 337 537
imp 369 6738
all 6739
= 5 5021
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 5020 6745
imp 6746 89
= 260 831
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 829 6752
imp 6753 89
= 112 831
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 829 6759
imp 6760 89
imp 6754 6761
imp 676 6762
all 6763
all 6764
imp 6765 89
imp 6747 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 533 6771
imp 6740 6772
imp 529 6773
all 6774
spec 715 1 1428
spec 714 5 6776
spec 6775 112 6777
spec 6737 17 6778
mp 237 6779 1428
mp 6699 6780 1428
= 6513 17
imp 6782 89
all 6783
imp 6784 89
= 113 6512
imp 6786 89
all 6787
imp 6788 89
+ 683 127
= 128 6790
imp 6791 89
all 6792
imp 6793 89
+ 6790 1
= 6795 5
imp 6796 89
all 6797
imp 6798 89
imp 6799 794
imp 6794 6800
= 1277 17
imp 6802 89
all 6803
imp 6804 89
imp 108 2206
imp 6805 6806
all 6807
spec 125 17 1428
spec 6808 6498 6809
spec 6801 5 6810
+ 17 389
= 6812 6498
spec 6787 389 1428
spec 4081 389 4082
mp 6813 6814 6815
intro 6816
mp 6789 6811 6817
mp 6785 6818 1428
mp 117 6781 6819
= 1584 1721
imp 6821 89
all 6822
imp 6823 89
+ 1726 260
= 17 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
imp 5828 279
imp 1698 6833
all 6834
all 6835
imp 6836 89
imp 6832 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
spec 6843 1 1428
imp 871 6687
imp 1049 6847
all 6848
all 6849
imp 6850 89
imp 6673 6851
imp 6852 89
spec 6653 17 1428
mp 6673 1428 1428
= 389 5732
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 5730 6860
imp 6861 89
= 127 5732
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 5730 6867
imp 6868 89
imp 6862 6869
imp 4899 6870
= 389 831
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 829 6876
imp 6877 89
imp 6754 6878
imp 1698 6879
all 6880
spec 6881 5 1428
spec 6871 1 6882
mp 1049 6883 1428
* 304 862
s 6885
= 7 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 5
= 1286 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6899 6862
imp 4899 6900
imp 5828 6754
imp 1698 6902
all 6903
spec 6904 5 1428
spec 6901 1 6905
mp 1049 6906 1428
mp 871 6907 1428
mp 6680 6884 6908
intro 6909
intro 6910
gen 6911
gen 6912
mp 6850 6855 6913
intro 6914
mp 6853 6854 6915
intro 6916
mp 6655 6846 6917
intro 6918
intro 6919
mp 6691 1428 1428
intro 6921
intro 6922
mp 6693 1428 6923
intro 6924
dne 6925
mp 6691 6920 6926
intro 6927
intro 6855
intro 6929
mp 6693 1428 6930
intro 6931
dne 6932
mp 6673 6928 6933
intro 6934
mp 6694 6935 1428
mp 6845 1428 6936
intro 6937
gen 6938
mp 6696 6820 6939
intro 6940
dne 6941
mp 6658 1428 6942
intro 6943
gen 6944
mp 6547 6633 6945
intro 6946
dne 6947
intro 6948
mp 6503 1428 1428
intro 6950
intro 6951
mp 6505 1428 6952
intro 6953
dne 6954
mp 6503 6949 6955
intro 6956
mp 6497 1428 1428
intro 6958
intro 6959
mp 6505 1428 6960
intro 6961
dne 6962
mp 6497 6957 6963
intro 6964
mp 6506 1428 1428
intro 6966
intro 6967
mp 6508 1428 6968
intro 6969
dne 6970
mp 6506 6965 6971
intro 6972
mp 369 1428 1428
intro 6974
intro 6975
mp 6508 1428 6976
intro 6977
dne 6978
mp 369 6973 6979
intro 6980
mp 6509 6981 1428
mp 6541 1428 6982
intro 6983
gen 6984
mp 6511 6528 6985
intro 6986
dne 6987
gen 6988
gen 6989
gen 6990
gen 6991
mp 855 6494 6992
intro 6993
= 169 127
imp 6995 89
all 6996
imp 6997 89
imp 838 6687
imp 6998 6999
all 7000
all 7001
imp 7002 89
all 7003
imp 7004 89
imp 337 7005
all 7006
= 25 17
imp 7008 89
all 7009
imp 7010 89
spec 7006 5 1428
spec 92 5 1428
mp 7011 7012 7013
intro 7014
= 169 306
imp 7016 89
all 7017
imp 7018 89
imp 7019 6999
all 7020
all 7021
imp 7022 89
all 7023
imp 7024 89
imp 588 7025
imp 7006 7026
all 7027
= 2 17
imp 7029 89
all 7030
imp 7031 89
imp 388 810
all 7033
all 7034
imp 7035 89
all 7036
imp 7037 89
imp 7032 7038
ind 7006
= 0 272
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 270 7045
imp 7046 89
imp 5458 7047
imp 388 7048
all 7049
all 7050
spec 7036 0 1428
= 169 17
imp 7053 89
all 7054
imp 7055 89
spec 181 5 1428
= 305 0
imp 7058 89
all 7059
imp 7060 89
imp 97 2025
imp 7061 7062
spec 4908 0 4909
spec 7063 5 7064
mp 388 7065 1428
spec 97 5 1428
mp 7032 7066 7067
mp 7056 7057 7068
intro 7069
dne 7070
intro 7071
intro 7072
gen 7073
gen 7074
mp 7051 7052 7075
intro 7076
intro 7077
mp 7039 7040 7078
mp 337 1428 1428
= 169 723
imp 7081 89
all 7082
imp 7083 89
imp 871 699
imp 7084 7085
all 7086
all 7087
imp 7088 89
all 7089
imp 7090 89
imp 5739 89
all 7092
imp 838 89
all 7094
imp 7095 89
= 862 272
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 270 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
all 7106
spec 505 389 1428
spec 7107 127 7108
spec 7096 5 7109
imp 5805 6761
imp 931 7111
all 7112
all 7113
imp 7114 89
all 7115
imp 7116 89
* 306 389
s 7118
= 169 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 17
= 5 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 6878 6761
imp 264 7133
all 7134
all 7135
imp 7136 89
imp 7132 7137
imp 7138 89
imp 7139 89
all 7140
= 59 260
imp 7142 89
all 7143
imp 7144 89
imp 1333 7145
imp 369 7146
all 7147
* 723 260
s 7149
= 169 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 17
= 5 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
= 260 864
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 861 7168
imp 7169 89
= 112 864
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 861 7175
imp 7176 89
imp 7170 7177
imp 1049 7178
all 7179
all 7180
imp 7181 89
imp 7163 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 1333 7187
imp 7148 7188
imp 1263 7189
= 59 683
imp 7191 89
all 7192
imp 7193 89
imp 337 7194
imp 369 7195
all 7196
= 5 6325
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 6324 7202
imp 7203 89
= 683 5798
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 5796 7209
imp 7210 89
= 112 5798
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 5796 7216
imp 7217 89
imp 7211 7218
imp 676 7219
all 7220
all 7221
imp 7222 89
imp 7204 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 1648 7228
imp 7197 7229
imp 1686 7230
all 7231
= 280 685
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 682 7237
imp 7238 89
imp 7239 699
imp 676 7240
all 7241
all 7242
imp 7243 89
imp 672 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 337 7249
imp 665 7250
imp 658 7251
all 7252
all 7253
spec 715 5 1428
spec 7254 112 7255
spec 7232 17 7256
spec 7190 1 7257
mp 529 7258 1428
imp 1750 7145
imp 369 7260
spec 7261 1 1428
mp 369 7262 1428
= 128 260
imp 7264 89
all 7265
imp 7266 89
= 25 389
imp 7268 89
all 7269
imp 7270 89
imp 2206 108
imp 7271 7272
spec 125 1 1428
spec 124 112 7274
spec 7273 389 7275
mp 533 7276 1428
mp 7267 7277 1428
mp 1648 7263 7278
intro 7279
intro 7280
gen 7281
mp 540 7259 7282
= 1687 127
imp 7284 89
all 7285
imp 7286 89
imp 4903 108
imp 5945 7288
spec 124 260 7274
spec 7289 112 7290
* 306 683
s 7292
= 7 7293
imp 7294 89
all 7295
imp 7296 89
* 1 7293
+ 7298 5
= 280 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 7306 1833
= 8 862
imp 7308 89
all 7309
imp 7310 89
imp 871 7311
all 7312
= 8 1286
imp 7314 89
all 7315
imp 7316 89
imp 6313 7317
all 7318
all 7319
spec 720 260 1428
spec 7320 389 7321
spec 7313 17 7322
spec 7307 1 7323
mp 5739 7324 1428
mp 1750 7291 7325
mp 7287 7326 1428
mp 533 7283 7327
imp 5828 7177
imp 3079 7329
all 7330
all 7331
imp 7332 89
all 7333
imp 7334 89
spec 7333 1 1428
= 5 389
imp 7337 89
= 305 683
imp 7339 89
all 7340
imp 7341 89
= 260 6426
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 6425 7347
imp 7348 89
= 127 6426
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 6425 7354
imp 7355 89
imp 7349 7356
imp 7342 7357
= 389 5798
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 5796 7363
imp 7364 89
imp 7211 7365
imp 1202 7366
all 7367
spec 7368 5 1428
spec 7358 1 7369
mp 264 7370 1428
* 304 1286
s 7372
= 7 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 5
= 1507 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 7349
imp 7342 7387
imp 5852 7211
imp 1202 7389
all 7390
spec 7391 5 1428
spec 7388 1 7392
mp 264 7393 1428
mp 5805 7394 1428
mp 6878 7371 7395
intro 7396
= 25 260
imp 7398 89
all 7399
imp 7400 89
spec 5948 389 5949
spec 5955 389 5956
mp 931 7403 1428
mp 7401 7402 7404
mp 7338 7405 1428
mp 264 7397 7406
mp 6761 1428 7407
intro 7408
* 6 280
s 7410
= 169 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 17
= 127 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
subst 3158 5 389 1428 3166
* 927 862
s 7426
= 7 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 5
= 1286 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
* 1719 280
s 7441
= 7 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 5
= 127 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
= 722 7427
imp 7456 89
all 7457
imp 7458 89
+ 7432 127
= 1286 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
* 1719 1286
s 7468
= 1334 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 389
= 1507 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
= 7 7469
imp 7483 89
all 7484
imp 7485 89
+ 7474 5
= 1507 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 7494 4583
imp 7482 7495
* 1834 1507
s 7497
= 169 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 17
= 1699 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
= 7 7498
imp 7512 89
all 7513
imp 7514 89
+ 7503 5
= 1699 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7515 7521
imp 7522 89
imp 7523 104
imp 7511 7524
all 7525
* 304 1699
s 7527
= 169 7528
imp 7529 89
all 7530
imp 7531 89
* 1 7528
+ 7533 17
= 1799 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7532 7539
imp 7540 89
= 7 7528
imp 7542 89
all 7543
imp 7544 89
+ 7533 5
= 1799 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7545 7551
imp 7552 89
imp 7553 104
imp 7541 7554
all 7555
all 7556
= 1892 627
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 625 7562
imp 7563 89
= 1892 776
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 775 7569
imp 7570 89
imp 7571 104
imp 7564 7572
all 7573
all 7574
all 7575
spec 789 862 1428
spec 7576 280 7577
spec 7557 389 7578
spec 7526 112 7579
spec 7496 1 7580
mp 7467 7581 1428
mp 7440 7582 1428
subst 7455 112 1 7583 1428
intro 7584
* 6 1286
s 7586
= 169 7587
imp 7588 89
all 7589
imp 7590 89
* 1 7587
+ 7592 17
= 1507 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
= 1 260
refl 389
law 7602
subst 7601 389 5 7425 7603
subst 7600 5 389 7604 1428
mp 7440 7585 7605
subst 7424 389 5 7425 7606
mp 6761 1428 7607
intro 7608
mp 7338 7409 7609
intro 7610
dne 7611
intro 7612
intro 7613
gen 7614
gen 7615
mp 7114 7336 7616
intro 7617
intro 7618
mp 7136 1428 1428
intro 7620
intro 7621
mp 7138 1428 7622
intro 7623
dne 7624
mp 7136 7619 7625
intro 7626
mp 7132 1428 1428
intro 7628
intro 7629
mp 7138 1428 7630
intro 7631
dne 7632
mp 7132 7627 7633
intro 7634
mp 7139 7635 1428
mp 7335 1428 7636
intro 7637
gen 7638
mp 7141 7328 7639
intro 7640
dne 7641
mp 7117 1428 7642
intro 7643
gen 7644
mp 7093 7110 7645
intro 7646
dne 7647
mp 7091 1428 7648
intro 7649
gen 7650
mp 7004 7080 7651
intro 7652
dne 7653
intro 7654
= 25 168
imp 7656 89
all 7657
imp 7658 89
imp 186 108
imp 7659 7660
spec 124 193 7274
spec 7661 17 7662
spec 102 1 1428
mp 102 7663 7664
mp 588 7665 1428
mp 337 7655 7666
intro 7667
intro 7668
gen 7669
mp 7028 7079 7670
mp 7007 7015 7671
intro 7672
intro 7673
intro 7674
gen 7675
gen 7676
gen 7677
gen 7678
mp 823 6994 7679
intro 7680
+ 635 5
= 7682 389
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 775 7687
imp 7688 89
+ 635 17
= 7690 389
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 625 7695
imp 7696 89
= 305 7119
imp 7698 89
all 7699
imp 7700 89
* 7119 1
+ 7702 112
= 7703 260
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
= 7 7119
imp 7711 89
all 7712
imp 7713 89
+ 7702 5
= 7715 260
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
imp 7722 1434
imp 7710 7723
* 7150 1
+ 7725 17
= 7726 683
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7154 7731
imp 7732 89
= 7 7150
imp 7734 89
all 7735
imp 7736 89
+ 7725 5
= 7738 683
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 104
imp 7733 7746
all 7747
= 746 280
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 745 7753
imp 7754 89
= 474 280
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 472 7760
imp 7761 89
imp 7762 104
imp 7755 7763
all 7764
all 7765
spec 765 127 1428
spec 7766 265 7767
spec 7748 5 7768
spec 7724 1 7769
+ 7124 5
= 260 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7714 7776
imp 7777 89
imp 7778 7722
* 678 1
+ 7780 5
= 7781 683
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 682 7786
imp 7787 89
imp 692 7788
all 7789
= 280 272
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 270 7795
imp 7796 89
= 488 280
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 270 7802
imp 7803 89
imp 7797 7804
all 7805
all 7806
spec 770 127 1428
spec 7807 112 7808
spec 7790 17 7809
spec 7779 5 7810
mp 634 7811 1428
mp 7697 7770 7812
spec 7779 1 7810
mp 783 7814 1428
mp 7689 7813 7815
intro 7816
intro 7817
gen 7818
gen 7819
gen 7820
gen 7821
gen 7822
mp 790 7681 7823
intro 7824
mp 270 1428 1428
intro 7826
intro 7827
mp 278 1428 7828
intro 7829
dne 7830
mp 270 1428 7831
mp 276 1428 1428
intro 7833
intro 7834
mp 278 1428 7835
intro 7836
dne 7837
spec 7692 1 1428
* 593 5
+ 7840 17
= 7841 1
= 1 389
refl 127
law 7844
subst 7843 127 272 1428 7845
= 7841 42
= 635 626
spec 66 266 1428
spec 7848 1 7849
refl 488
law 7851
subst 7847 487 271 7850 7852
subst 7842 272 127 7846 7853
mp 489 7839 7854
intro 7855
mp 7694 1428 7856
intro 7857
gen 7858
mp 275 7838 7859
intro 7860
dne 7861
mp 492 7832 7862
intro 7863
intro 7864
gen 7865
gen 7866
gen 7867
gen 7868
mp 771 7825 7869
intro 7870
imp 732 89
all 7872
+ 307 17
= 728 7874
+ 1 127
= 7876 4080
= 127 112
imp 7877 7878
= 4059 13
= 389 5
imp 7880 7881
all 7882
spec 46 112 1428
spec 7883 17 7884
spec 7879 307 7885
+ 4710 127
= 7887 1
= 260 1
* 723 1
+ 7890 112
+ 4710 112
= 7891 7892
= 305 723
imp 7894 89
all 7895
imp 7896 89
= 722 927
imp 7898 89
all 7899
imp 7900 89
+ 1053 112
= 7902 260
+ 7890 127
= 7904 260
imp 7905 204
imp 7903 7906
imp 7901 7907
= 1334 1719
imp 7909 89
all 7910
imp 7911 89
+ 1206 127
= 7913 683
* 927 1
+ 7915 389
= 7916 683
imp 7917 204
imp 7914 7918
imp 7912 7919
all 7920
= 1584 1834
imp 7922 89
all 7923
imp 7924 89
+ 1720 389
= 7926 280
* 1719 1
+ 7928 17
= 7929 280
imp 7930 204
imp 7927 7931
imp 7925 7932
all 7933
all 7934
= 722 2521
imp 7936 89
all 7937
imp 7938 89
+ 2096 112
= 7940 862
* 1834 1
+ 7942 17
= 7943 862
imp 7944 204
imp 7941 7945
imp 7939 7946
all 7947
all 7948
all 7949
= 728 1286
= 731 1286
imp 7952 204
imp 7951 7953
imp 727 7954
all 7955
all 7956
all 7957
all 7958
spec 740 389 1428
spec 7959 127 7960
spec 7950 17 7961
spec 7935 112 7962
spec 7921 1 7963
spec 7908 5 7964
mp 7897 7965 1428
mp 732 7966 1428
mp 729 7967 1428
mp 108 1438 7968
= 1334 927
imp 7970 89
all 7971
imp 7972 89
= 7887 260
= 7891 260
imp 7975 337
imp 7974 7976
imp 7973 7977
= 1584 1719
imp 7979 89
all 7980
imp 7981 89
+ 1206 389
= 7983 683
+ 7915 127
= 7985 683
imp 7986 204
imp 7984 7987
imp 7982 7988
all 7989
= 1751 1834
imp 7991 89
all 7992
imp 7993 89
+ 1720 260
= 7995 280
imp 7996 7931
imp 7994 7997
all 7998
all 7999
spec 7950 112 7961
spec 8000 17 8001
spec 7990 5 8002
spec 7978 1 8003
mp 727 8004 1428
mp 729 8005 1428
mp 732 8006 1428
mp 204 7969 8007
subst 3158 5 1 8008 3166
subst 2219 1 5 8009 2290
refl 7874
law 8011
subst 7893 5 1 8010 8012
= 1 7902
refl 731
law 8015
subst 8014 731 389 1428 8016
subst 7889 731 7874 8013 8017
subst 7888 389 7874 8018 1428
mp 7875 7886 8019
mp 4582 1428 8020
intro 8021
gen 8022
mp 7873 1428 8023
intro 8024
dne 8025
mp 37 1428 8026
intro 8027
gen 8028
mp 749 1428 8029
intro 8030
dne 8031
intro 8032
mp 757 1428 1428
intro 8034
intro 8035
mp 759 1428 8036
intro 8037
dne 8038
mp 757 8033 8039
intro 8040
mp 472 1428 1428
intro 8042
intro 8043
mp 759 1428 8044
intro 8045
dne 8046
mp 472 8041 8047
intro 8048
mp 760 8049 1428
intro 8050
mp 750 1428 1428
intro 8052
intro 8053
mp 752 1428 8054
intro 8055
dne 8056
mp 750 8051 8057
intro 8058
mp 745 1428 1428
intro 8060
intro 8061
mp 752 1428 8062
intro 8063
dne 8064
mp 745 8059 8065
intro 8066
mp 753 8067 1428
intro 8068
intro 8069
gen 8070
gen 8071
gen 8072
gen 8073
mp 766 7871 8074
intro 8075
s 7887
+ 8077 1
= 8078 7887
imp 8079 89
all 8080
imp 8081 89
spec 181 728 1428
+ 7902 1
= 8084 7887
imp 8085 89
all 8086
imp 8087 89
= 8078 7902
imp 8089 89
all 8090
imp 8091 89
+ 5066 389
s 8093
+ 8094 1
* 927 17
+ 8096 127
= 8095 8097
imp 8098 89
all 8099
imp 8100 89
+ 8097 1
= 8102 5
imp 8103 89
all 8104
imp 8105 89
= 8095 5
imp 8107 89
all 8108
imp 8109 89
imp 8106 8110
imp 8101 8111
* 1719 127
+ 8113 260
s 8114
+ 8115 1
= 8116 17
imp 8117 89
all 8118
imp 8119 89
= 8116 5
imp 8121 89
all 8122
imp 8123 89
imp 108 8124
imp 8120 8125
all 8126
s 728
spec 125 8128 1428
spec 8127 731 8129
spec 8112 728 8130
+ 4710 723
+ 8132 1
= 8133 7902
imp 8134 89
all 8135
imp 8136 89
= 8078 8132
imp 8138 89
all 8139
imp 8140 89
+ 5066 927
= 8095 8142
imp 8143 89
all 8144
imp 8145 89
+ 8142 1
= 8147 5
imp 8148 89
all 8149
imp 8150 89
imp 8151 8110
imp 8146 8152
+ 307 306
spec 8127 8154 8129
spec 8153 731 8155
+ 4710 306
+ 8157 1
= 8158 8132
imp 8159 89
all 8160
imp 8161 89
= 8078 8157
imp 8163 89
all 8164
imp 8165 89
+ 5066 723
= 8095 8167
imp 8168 89
all 8169
imp 8170 89
+ 8167 1
= 8172 5
imp 8173 89
all 8174
imp 8175 89
imp 8176 8110
imp 8171 8177
+ 307 304
spec 8127 8179 8129
spec 8178 8154 8180
= 8128 8179
= 8077 1
imp 8183 8110
spec 110 8128 1428
spec 8184 8179 8185
= 1 8157
addS 307 112
law 8188
refl 8179
law 8190
subst 8187 8179 8128 8189 8191
mp 8182 8186 8192
mp 8166 8181 8193
+ 4710 1
= 8195 4710
imp 8196 89
all 8197
imp 8198 89
+ 5066 1
= 8200 5066
imp 8201 89
all 8202
imp 8203 89
+ 5066 5
= 8172 8205
imp 8206 89
all 8207
imp 8208 89
imp 1581 8209
imp 8204 8210
+ 8113 1
= 8212 8113
imp 8213 89
all 8214
imp 8215 89
+ 8113 17
+ 8217 1
+ 8113 5
= 8218 8219
imp 8220 89
all 8221
imp 8222 89
imp 108 8223
imp 8216 8224
all 8225
+ 6126 1
= 8227 112
imp 8228 89
all 8229
imp 8230 89
+ 6126 17
+ 8232 1
= 8233 135
imp 8234 89
all 8235
imp 8236 89
imp 108 8237
imp 8231 8238
all 8239
all 8240
spec 144 307 1428
spec 8241 307 8242
spec 8226 304 8243
spec 8211 306 8244
spec 92 307 1428
mp 8199 8245 8246
mp 727 8247 1428
mp 8162 8194 8248
mp 8141 8156 8249
+ 1053 1
= 8251 7902
imp 8252 89
all 8253
imp 8254 89
= 8133 1053
imp 8256 89
all 8257
imp 8258 89
= 8147 8096
imp 8260 89
all 8261
imp 8262 89
+ 8096 1
= 8264 5
imp 8265 89
all 8266
imp 8267 89
imp 8268 8151
imp 8263 8269
+ 8113 1719
+ 8271 1
= 8272 17
imp 8273 89
all 8274
imp 8275 89
= 8272 5
imp 8277 89
all 8278
imp 8279 89
imp 108 8280
imp 8276 8281
all 8282
spec 125 8154 1428
spec 8283 730 8284
spec 8270 731 8285
* 723 168
+ 8287 1
= 8288 1053
imp 8289 89
all 8290
imp 8291 89
= 8133 8287
imp 8293 89
all 8294
imp 8295 89
* 927 304
= 8147 8297
imp 8298 89
all 8299
imp 8300 89
+ 8297 1
= 8302 5
imp 8303 89
all 8304
imp 8305 89
imp 8306 8151
imp 8301 8307
* 306 6
spec 8283 8309 8284
spec 8308 730 8310
= 8154 8309
= 8132 1
imp 8313 8151
spec 110 8154 1428
spec 8314 8309 8315
= 1 8287
mulS 306 5
law 8318
refl 8309
law 8320
subst 8317 8309 8154 8319 8321
mp 8312 8316 8322
mp 8296 8311 8323
= 8302 1206
imp 8325 89
all 8326
imp 8327 89
imp 2025 8328
imp 5065 8329
= 1751 1719
imp 8331 89
all 8332
imp 8333 89
* 1719 17
+ 8335 1
= 8336 1720
imp 8337 89
all 8338
imp 8339 89
imp 108 8340
imp 8334 8341
all 8342
= 1835 112
imp 8344 89
all 8345
imp 8346 89
* 1834 17
+ 8348 1
= 8349 148
imp 8350 89
all 8351
imp 8352 89
imp 108 8353
imp 8347 8354
all 8355
all 8356
spec 157 306 1428
spec 8357 306 8358
spec 8343 6 8359
spec 8330 1 8360
mp 5061 8361 5099
mp 186 8362 1428
mp 8292 8324 8363
mp 8259 8286 8364
= 731 731
spec 8253 17 1428
mp 8366 8367 8016
intro 8368
mp 8255 8365 8369
mp 8137 8250 8370
mp 8092 8131 8371
= 731 728
= 7902 1
imp 8374 8106
spec 110 731 1428
spec 8375 728 8376
= 1 7887
refl 728
law 8379
subst 8378 728 389 1428 8380
subst 8374 389 728 8381 1428
mp 8373 8377 8382
mp 8088 8372 8383
mp 8082 8083 8384
intro 8385
imp 204 89
spec 221 1 1428
spec 220 5 8388
mp 8387 8389 1428
mp 186 8386 8390
intro 8391
dne 8392
intro 8393
intro 8394
intro 8395
gen 8396
gen 8397
gen 8398
gen 8399
gen 8400
gen 8401
mp 741 8076 8402
intro 8403
+ 5 271
= 8405 127
spec 7269 271 1428
* 5 593
+ 17 8408
= 8409 1
= 25 42
spec 15 5 1428
spec 8411 271 8412
subst 8410 272 127 7846 8413
mp 8406 8407 8414
intro 8415
mp 7271 1428 8416
intro 8417
gen 8418
mp 275 7838 8419
intro 8420
dne 8421
intro 8422
gen 8423
gen 8424
gen 8425
gen 8426
mp 721 8404 8427
intro 8428
= 7 127
imp 8430 89
all 8431
imp 8432 89
* 6 389
s 8434
* 8435 1
* 7119 17
s 8437
= 8436 8438
imp 8439 89
all 8440
imp 8441 89
imp 8433 8442
all 8443
imp 8444 89
all 8445
imp 204 537
imp 369 8447
all 8448
* 6 260
s 8450
* 8451 1
* 5726 17
s 8453
= 8452 8454
imp 8455 89
all 8456
imp 8457 89
imp 588 8458
all 8459
imp 8460 89
all 8461
imp 8462 89
imp 8449 8463
imp 529 8464
spec 607 17 1428
spec 8465 5 8466
mp 658 8467 1428
mp 665 8468 1428
+ 7124 112
= 5 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 7701 8475
imp 8476 89
imp 838 6761
imp 264 8478
all 8479
all 8480
imp 8481 89
imp 8477 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
s 7840
* 592 389
+ 8489 17
* 8488 8490
+ 389 8491
= 8492 627
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 625 8497
imp 8498 89
* 7150 112
s 8500
* 7149 683
+ 8502 127
* 8501 8503
+ 683 8504
= 8505 685
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 682 8510
imp 8511 89
imp 692 8512
imp 676 8513
all 8514
all 8515
imp 8516 89
imp 8499 8517
imp 8518 89
s 487
* 265 127
+ 8521 5
* 8520 8522
+ 127 8523
spec 8485 8524 1428
= 25 592
imp 8526 89
all 8527
imp 8528 89
imp 121 5954
spec 175 5 1428
spec 8530 265 8531
= 128 592
imp 8533 89
all 8534
imp 8535 89
= 25 127
imp 8537 89
all 8538
imp 8539 89
= 113 389
imp 8541 89
all 8542
imp 8543 89
imp 2206 121
imp 8544 8545
= 128 17
imp 8547 89
all 8548
imp 8549 89
imp 108 794
imp 8550 8551
all 8552
spec 125 5 1428
spec 8553 112 8554
spec 8546 265 8555
mp 8540 8556 1428
+ 5624 1
= 8558 592
imp 8559 89
all 8560
imp 8561 89
= 128 5624
imp 8563 89
all 8564
imp 8565 89
* 51 389
= 1277 8567
imp 8568 89
all 8569
imp 8570 89
+ 8567 1
= 8572 5
imp 8573 89
all 8574
imp 8575 89
imp 8576 2206
imp 8571 8577
= 1501 17
imp 8579 89
all 8580
imp 8581 89
imp 108 6554
imp 8582 8583
all 8584
spec 125 112 1428
spec 8585 5194 8586
spec 8578 265 8587
= 112 5194
imp 4583 2206
spec 110 112 1428
spec 8590 5194 8591
= 1 5624
spec 56 112 1428
refl 5194
law 8595
subst 8593 5194 112 8594 8596
mp 8589 8592 8597
mp 8566 8588 8598
= 128 127
imp 8600 89
all 8601
imp 8602 89
= 233 304
imp 8604 89
all 8605
imp 8606 89
= 233 306
imp 8608 89
all 8609
imp 8610 89
= 8572 307
imp 8612 89
all 8613
imp 8614 89
imp 2206 8615
imp 8611 8616
= 233 723
imp 8618 89
all 8619
imp 8620 89
+ 4796 1
= 8622 1053
imp 8623 89
all 8624
imp 8625 89
imp 108 8626
imp 8621 8627
all 8628
= 8622 148
imp 8630 89
all 8631
imp 8632 89
imp 108 8633
imp 658 8634
all 8635
all 8636
spec 157 51 1428
spec 8637 168 8638
spec 8629 112 8639
spec 8617 112 8640
spec 425 17 1428
mp 8607 8641 8642
spec 92 112 1428
mp 8603 8643 8644
mp 8562 8599 8645
mp 8536 8557 8646
mp 8529 8532 8647
mp 625 1428 8648
* 1 8522
+ 8650 127
* 8651 266
+ 8652 5
= 8524 8653
spec 8494 8651 1428
s 635
* 8656 8490
+ 389 8657
* 1 8490
+ 8659 389
* 8660 593
+ 8661 17
= 8658 8662
s 7702
* 7118 260
+ 8665 5
* 8664 8666
+ 260 8667
* 1 8666
+ 8669 260
* 8670 7119
+ 8671 5
= 8668 8672
all 8673
s 7725
* 7149 17
+ 8676 5
* 8675 8677
+ 17 8678
* 1 8677
+ 8680 17
* 8681 7150
+ 8682 5
= 8679 8683
all 8684
all 8685
spec 620 265 1428
spec 8686 127 8687
spec 8674 5 8688
spec 8663 1 8689
mp 8654 8655 8690
intro 8691
mp 8496 8649 8692
intro 8693
mp 8499 1428 8694
= 7780 8504
imp 8696 89
all 8697
imp 8698 89
* 6288 1
= 8700 5
imp 8701 89
all 8702
imp 8703 89
+ 280 5
= 8705 6325
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 6324 8710
imp 8711 89
imp 8704 8712
imp 6332 8713
+ 8665 112
* 8438 8715
= 169 6334
imp 8717 89
all 8718
imp 8719 89
+ 6339 17
= 862 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
* 6334 1
= 8729 5
imp 8730 89
all 8731
imp 8732 89
+ 862 5
= 8734 8721
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8720 8739
imp 8740 89
imp 8733 8741
imp 8728 8742
all 8743
= 169 6886
imp 8745 89
all 8746
imp 8747 89
+ 6891 17
= 1286 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
* 6886 1
= 8757 5
imp 8758 89
all 8759
imp 8760 89
+ 1286 5
= 8762 8749
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8748 8767
imp 8768 89
imp 8761 8769
imp 8756 8770
all 8771
all 8772
= 1507 627
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 625 8778
imp 8779 89
+ 1507 5
= 8781 627
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 625 8786
imp 8787 89
imp 639 8788
imp 8780 8789
all 8790
all 8791
all 8792
spec 653 260 1428
spec 8793 389 8794
spec 8773 5 8795
spec 8744 1 8796
spec 8714 8716 8797
mp 692 8798 1428
= 7780 8501
imp 8800 89
all 8801
imp 8802 89
* 927 683
s 8804
* 8805 127
s 8806
= 8700 8807
imp 8808 89
all 8809
imp 8810 89
* 8807 5
= 8700 8812
imp 8813 89
all 8814
imp 8815 89
imp 8811 8816
= 8729 17
imp 8818 89
all 8819
imp 8820 89
= 8729 69
imp 8822 89
all 8823
imp 8824 89
imp 8821 8825
all 8826
spec 446 8435 1428
spec 8827 8438 8828
spec 8817 8715 8829
= 7 260
imp 8831 89
all 8832
imp 8833 89
* 6 683
s 8835
* 8836 1
= 8837 8807
imp 8838 89
all 8839
imp 8840 89
imp 8834 8841
spec 8842 5 1428
mp 676 8843 1428
mp 8803 8830 8844
mp 8699 8799 8845
intro 8846
intro 8847
gen 8848
gen 8849
mp 8516 8695 8850
intro 8851
mp 8519 8525 8852
intro 8853
mp 8487 1428 8854
intro 8855
gen 8856
mp 8446 8469 8857
intro 8858
dne 8859
intro 8860
intro 8861
intro 8862
gen 8863
gen 8864
gen 8865
gen 8866
mp 716 8429 8867
intro 8868
mp 625 1428 1428
intro 8870
intro 8871
mp 633 1428 8872
intro 8873
dne 8874
mp 625 1428 8875
mp 631 1428 1428
intro 8877
intro 8878
mp 633 1428 8879
intro 8880
dne 8881
+ 260 17
= 8883 8470
imp 8884 89
all 8885
imp 8886 89
= 7702 17
imp 8888 89
all 8889
+ 683 112
+ 7155 127
= 8891 8892
imp 8893 89
all 8894
imp 8895 89
* 8 7119
+ 8897 112
= 8883 8898
spec 8894 8 1428
* 18 7150
+ 8901 127
= 4080 8902
* 5 7119
+ 8904 112
= 1 683
refl 260
law 8907
subst 8906 260 8905 1428 8908
* 17 7150
+ 8910 127
+ 8911 1
= 8912 8902
* 7150 5
= 1 8914
refl 7702
law 8916
subst 8915 7702 17 1428 8917
subst 4586 17 7702 8918 4594
+ 8911 8914
= 8920 1
* 127 389
* 1 8922
* 5 8922
+ 390 112
+ 8924 8925
+ 5 8926
+ 2463 8927
+ 8923 8928
+ 1 8929
= 1 8902
= 8902 1
+ 8924 390
+ 5 8933
+ 2463 8934
+ 8923 8935
+ 1 8936
+ 8937 112
* 389 260
* 5 8939
* 17 8939
+ 8941 4584
+ 17 8942
+ 975 8943
+ 8940 8944
+ 5 8945
+ 8946 127
= 8947 1
+ 8936 112
+ 1 8949
+ 8945 127
+ 5 8951
= 8952 8
= 8951 1
+ 8935 112
+ 8923 8955
+ 8944 127
+ 8940 8957
+ 8940 1
= 8958 8959
= 8957 1
+ 8934 112
+ 2463 8962
+ 8943 127
+ 975 8964
= 8965 2439
= 8964 1
+ 8933 112
+ 5 8968
+ 8942 127
+ 17 8970
= 8971 25
+ 8942 1
+ 4584 1
+ 8941 8974
= 8973 8975
* 260 683
* 112 8977
+ 8978 5
+ 8979 1
+ 8978 8
= 8980 8981
all 8982
spec 23 8924 1428
spec 8983 390 8984
spec 8976 112 8985
refl 8969
law 8987
subst 8972 8968 8926 8986 8988
+ 8943 1
+ 17 8973
= 8990 8991
+ 112 8
= 159 8993
all 8994
spec 23 5 1428
spec 8995 8933 8996
spec 8992 112 8997
subst 8967 8969 8927 8989 8998
refl 8963
law 9000
subst 8966 8962 8927 8999 9001
+ 8944 1
+ 975 8990
= 9003 9004
+ 2444 5
+ 9006 1
+ 2444 8
= 9007 9008
all 9009
spec 23 2463 1428
spec 9010 8934 9011
spec 9005 112 9012
subst 8961 8963 8928 9002 9013
refl 8956
law 9015
subst 8960 8955 8928 9014 9016
+ 8945 1
+ 8940 9003
= 9018 9019
* 17 8977
+ 9021 5
+ 9022 1
+ 9021 8
= 9023 9024
all 9025
spec 23 8923 1428
spec 9026 8935 9027
spec 9020 112 9028
subst 8954 8956 8929 9017 9029
refl 8950
law 9031
subst 8953 8949 8929 9030 9032
+ 8946 1
+ 5 9018
= 9034 9035
spec 23 1 1428
spec 22 8936 9037
spec 9036 112 9038
subst 8948 8950 8930 9033 9039
= 8902 7876
= 8901 1
+ 8922 389
+ 51 9043
* 13 9044
+ 5 17
+ 8939 260
+ 51 9047
* 9046 9048
= 9049 1
+ 8923 2463
+ 1 9051
+ 9052 8934
+ 8940 975
+ 5 9054
+ 9055 8943
= 9056 1
+ 9051 8934
+ 1 9058
+ 9054 8943
+ 5 9060
= 9061 8
+ 9054 1
+ 8940 2439
= 9063 9064
spec 9026 2463 9027
spec 9065 8934 9066
refl 9059
law 9068
subst 9062 9058 8936 9067 9069
+ 9055 1
+ 5 9063
= 9071 9072
spec 22 9051 9037
spec 9073 8934 9074
subst 9057 9059 8937 9070 9075
* 1 9044
* 5 9044
+ 9077 9078
* 5 9048
* 17 9048
+ 9080 9081
= 9082 1
+ 9052 9078
+ 9055 9081
= 9085 9071
= 9081 1
* 5 51
* 5 9043
+ 9088 9089
* 17 51
* 17 9047
+ 9091 9092
= 9093 1
+ 5 9089
+ 17 9092
= 9096 25
+ 8939 1
* 17 9098
+ 8941 70
= 9099 9100
* 112 8
+ 148 435
= 9102 9103
all 9104
spec 74 5 1428
spec 9105 8922 9106
spec 9101 389 9107
refl 9095
law 9109
subst 9097 9089 8933 9108 9110
+ 1 9092
= 9093 9112
refl 9090
law 9114
subst 9113 9088 5 3793 9115
subst 9094 9095 8934 9111 9116
* 17 233
+ 9091 70
= 9118 9119
spec 9105 51 9106
spec 9120 9043 9121
subst 9087 9090 8934 9117 9122
refl 9084
law 9124
subst 9086 9078 8934 9123 9125
+ 1 9081
= 9082 9127
= 9080 1
* 1 9043
+ 52 9130
* 5 9047
+ 9088 9132
= 9133 1
+ 1 9130
+ 5 9132
= 9136 8
* 5 9098
+ 8940 59
= 9138 9139
spec 74 1 1428
spec 73 8922 9141
spec 9140 389 9142
refl 9135
law 9144
subst 9137 9130 9051 9143 9145
+ 1 9132
= 9133 9147
spec 53 1 1428
refl 9131
law 9150
subst 9148 52 1 9149 9151
subst 9134 9135 9052 9146 9152
* 5 233
+ 9088 59
= 9154 9155
spec 73 51 9141
spec 9156 9043 9157
subst 9129 9131 9052 9153 9158
refl 9079
law 9160
subst 9128 9077 9052 9159 9161
subst 9083 9084 9053 9126 9162
* 9046 1
+ 59 70
= 9164 9165
spec 80 1 1428
spec 79 5 9167
spec 9166 9044 9168
subst 9050 9079 9053 9163 9169
subst 9050 9053 8937 9076 9170
* 13 7119
* 9046 7150
= 9173 9164
= 7150 1
+ 9043 51
+ 9047 51
= 9177 1
+ 51 389
+ 8922 9179
+ 8939 233
+ 51 9098
= 9181 9182
+ 8977 8
+ 8977 1
+ 5 9185
= 9184 9186
all 9187
spec 34 8922 1428
spec 9188 51 9189
spec 9183 389 9190
+ 8922 4123
+ 260 51
+ 8939 9193
= 9194 9098
+ 1 260
= 1501 9196
spec 15 389 1428
spec 9197 51 9198
refl 9192
law 9200
subst 9195 4123 9179 9199 9201
+ 9047 1
+ 8939 1501
= 9203 9204
+ 8977 5
+ 9206 1
= 9207 9184
all 9208
spec 23 8922 1428
spec 9209 389 9210
spec 9205 51 9211
subst 9178 9192 9180 9202 9212
subst 9178 9180 9044 9191 9213
s 9043
= 1 9177
+ 9043 0
s 9217
+ 9047 0
s 9219
= 9220 193
add0 9043
law 9222
refl 9218
law 9224
subst 9221 9217 9043 9223 9225
addS 9043 0
law 9227
subst 9178 9218 9215 9226 9228
refl 9176
law 9230
subst 9216 9176 9215 9229 9231
= 7150 193
= 7149 1
* 4109 389
* 9179 260
= 9236 1
+ 389 8922
spec 9197 8922 9198
+ 8567 8922
* 51 260
+ 9241 8939
+ 1 8939
= 9242 9243
spec 56 389 1428
refl 9240
law 9246
subst 9244 8567 389 9245 9247
* 9179 1
+ 55 3209
= 9249 9250
+ 51 5
* 9252 1
+ 55 59
= 9253 9254
all 9255
spec 80 51 1428
spec 9256 127 9257
spec 9251 389 9258
subst 9237 9240 9238 9248 9259
subst 9237 9238 9043 9239 9260
= 7149 3852
= 723 1
= 1 4123
= 4123 1
+ 127 0
s 9266
= 3704 193
add0 127
law 9269
refl 9267
law 9271
subst 9268 9266 127 9270 9272
addS 127 0
law 9274
subst 9265 9267 306 9273 9275
refl 4121
law 9277
subst 9264 4121 306 9276 9278
subst 9263 4121 4109 4126 9279
refl 7118
law 9281
subst 9262 306 4109 9280 9282
subst 9234 9235 9043 9261 9283
refl 7119
law 9285
subst 9233 7118 9043 9284 9286
subst 9175 9215 9176 9232 9287
subst 9175 9176 9044 9214 9288
refl 9172
law 9290
subst 9174 7119 9044 9289 9291
= 8901 7155
spec 8411 1 8412
refl 8897
law 9295
subst 9293 8 13 9294 9296
subst 9042 9172 9045 9292 9297
subst 9042 9045 8937 9171 9298
refl 8898
law 9300
subst 9041 8897 8937 9299 9301
subst 8932 8938 8930 9040 9302
subst 8931 8898 8930 9303 9301
+ 8927 9052
+ 4584 127
+ 8941 9306
+ 17 9307
+ 9308 9055
= 9309 1
+ 2463 8926
+ 8923 9311
+ 1 9312
+ 5 9313
+ 975 9307
+ 8940 9315
+ 5 9316
+ 17 9317
= 9318 1
+ 5 9312
+ 1 9320
+ 17 9316
+ 5 9322
= 9323 8
= 9322 1
+ 5 9311
+ 8923 9326
+ 17 9315
+ 8940 9328
= 9329 8959
+ 17 2439
+ 975 25
= 9331 9332
+ 5 113
= 8993 9334
all 9335
spec 34 5 1428
spec 9336 2463 9337
spec 9333 8926 9338
refl 9327
law 9340
subst 9330 9326 8928 9339 9341
+ 17 8959
+ 8940 25
= 9343 9344
spec 9336 8923 9337
spec 9345 9311 9346
subst 9325 9327 8929 9342 9347
refl 9321
law 9349
subst 9324 9320 8929 9348 9350
spec 9336 1 9337
spec 32 9312 9352
subst 9319 9321 8930 9351 9353
+ 8926 9052
+ 5 9355
+ 9307 9055
+ 17 9357
= 9358 25
= 9357 1
+ 2463 8925
+ 8923 9361
+ 1 9362
+ 8924 9363
+ 975 9306
+ 8940 9365
+ 5 9366
+ 8941 9367
= 9368 1
+ 8924 9362
+ 1 9370
+ 8941 9366
+ 5 9372
= 9373 8
= 9372 1
+ 8924 9361
+ 8923 9376
+ 8941 9365
+ 8940 9378
= 9379 8959
+ 8941 2439
+ 8941 1
+ 975 9382
= 9381 9383
+ 8978 1
+ 5 9385
= 8981 9386
all 9387
spec 34 8924 1428
spec 9388 2463 9389
spec 9384 8925 9390
refl 9377
law 9392
subst 9380 9376 9311 9391 9393
+ 8941 8959
+ 8940 9382
= 9395 9396
spec 9388 8923 9389
spec 9397 9361 9398
subst 9375 9377 9312 9394 9399
refl 9371
law 9401
subst 9374 9370 9312 9400 9402
+ 8941 8
+ 5 9382
= 9404 9405
spec 9388 1 9389
spec 9406 9362 9407
subst 9369 9371 9313 9403 9408
+ 8925 9052
+ 8924 9410
+ 9306 9055
+ 8941 9412
= 9413 9382
= 9412 1
+ 2463 112
+ 8923 9416
+ 1 9417
+ 390 9418
+ 975 127
+ 8940 9420
+ 5 9421
+ 4584 9422
= 9423 1
+ 390 9417
+ 1 9425
+ 4584 9421
+ 5 9427
= 9428 8
= 9427 1
+ 390 9416
+ 8923 9431
+ 4584 9420
+ 8940 9433
= 9434 8959
+ 4584 2439
+ 975 8974
= 9436 9437
+ 5345 8
+ 5345 1
+ 5 9440
= 9439 9441
all 9442
spec 34 390 1428
spec 9443 2463 9444
spec 9438 112 9445
refl 9432
law 9447
subst 9435 9431 9361 9446 9448
+ 4584 8959
+ 8940 8974
= 9450 9451
spec 9443 8923 9444
spec 9452 9416 9453
subst 9430 9432 9362 9449 9454
refl 9426
law 9456
subst 9429 9425 9362 9455 9457
+ 4584 8
+ 5 8974
= 9459 9460
spec 9443 1 9444
spec 9461 9417 9462
subst 9424 9426 9363 9458 9463
+ 112 9052
+ 390 9465
+ 127 9055
+ 4584 9467
= 9468 8974
= 9467 1
+ 112 9051
+ 1 9471
+ 127 9054
+ 5 9473
= 9474 8
= 9473 1
+ 112 2463
+ 8923 9477
+ 127 975
+ 8940 9479
= 9480 8959
= 128 7876
spec 15 112 1428
spec 9482 2463 9483
refl 9478
law 9485
subst 9481 9477 9416 9484 9486
+ 127 8959
+ 8940 128
= 9488 9489
+ 389 8
+ 5 1277
= 9491 9492
all 9493
spec 34 112 1428
spec 9494 8923 9495
spec 9490 2463 9496
subst 9476 9478 9417 9487 9497
refl 9472
law 9499
subst 9475 9471 9417 9498 9500
spec 9494 1 9495
spec 4116 9051 9502
subst 9470 9472 9418 9501 9503
refl 9466
law 9505
subst 9469 9465 9418 9504 9506
+ 9306 1
+ 4584 128
= 9508 9509
+ 5345 5
+ 9511 1
= 9512 9439
all 9513
spec 23 390 1428
spec 9514 112 9515
spec 9510 9052 9516
subst 9415 9466 9419 9507 9517
subst 9415 9419 9363 9464 9518
refl 9411
law 9520
subst 9414 9410 9363 9519 9521
+ 9307 1
+ 8941 9508
= 9523 9524
spec 8983 8925 8984
spec 9525 9052 9526
subst 9360 9411 9364 9522 9527
subst 9360 9364 9313 9409 9528
refl 9356
law 9530
subst 9359 9355 9313 9529 9531
+ 9308 1
+ 17 9523
= 9533 9534
spec 8995 8926 8996
spec 9535 9052 9536
subst 9310 9356 9314 9532 9537
subst 9310 9314 8930 9354 9538
+ 8927 7702
+ 9308 8914
= 9541 9533
= 8914 1
* 9044 1
* 9048 5
= 9545 1
* 9043 1
+ 55 9547
* 9047 5
+ 245 9549
= 9550 1
+ 1 9547
+ 5 9549
= 9553 8
= 9549 1
* 8922 1
+ 9556 3209
* 8939 5
* 260 5
+ 9558 9559
= 9560 1
+ 8923 3209
+ 8940 9559
= 9563 8959
* 260 1
= 9565 3852
spec 66 389 1428
spec 9566 1 9567
refl 9562
law 9569
subst 9564 3209 2463 9568 9570
+ 1 9559
= 9560 9572
= 9558 1
* 127 2463
* 389 975
= 9576 1
* 3122 389
* 390 1
* 5 3209
= 9579 9580
spec 85 127 3982
spec 9581 389 9582
* 3204 389
* 3996 260
= 9585 3852
= 3209 2463
spec 66 127 1428
spec 9587 1 9588
refl 9584
law 9590
subst 9586 3204 3122 9589 9591
= 1 9585
* 9559 1
* 260 59
= 9594 9595
all 9596
spec 86 127 1428
spec 9597 1 9598
spec 3999 389 9599
subst 9593 9584 9575 9600 9591
subst 9577 9584 9578 9592 9601
subst 9577 9578 8923 9583 9602
* 127 3209
* 389 9559
= 9605 3209
refl 9604
law 9607
subst 9606 3209 2463 9568 9608
* 8939 1
* 389 9565
= 9610 9611
spec 9597 389 9598
spec 9612 1 9613
subst 9574 9604 9575 9609 9614
subst 9574 9575 8923 9603 9615
refl 9557
law 9617
subst 9573 9556 8923 9616 9618
subst 9561 9562 9051 9571 9619
* 9047 1
+ 9610 9565
= 9621 9622
* 9206 1
* 8977 1
+ 9625 59
= 9624 9626
all 9627
spec 80 8922 1428
spec 9628 389 9629
spec 9623 1 9630
subst 9555 9557 9051 9620 9631
refl 9552
law 9633
subst 9554 9547 9051 9632 9634
+ 1 9549
= 9550 9636
spec 56 1 1428
refl 9548
law 9639
subst 9637 55 1 9638 9640
subst 9551 9552 9052 9635 9641
* 9048 1
+ 55 9621
= 9643 9644
spec 9256 9043 9257
spec 9645 1 9646
subst 9546 9548 9052 9642 9647
= 8914 64
subst 9649 7119 9044 9289 8917
subst 9543 9544 9052 9648 9650
refl 9540
law 9652
subst 9542 7702 9052 9651 9653
+ 1 8914
= 8920 9655
= 8911 1
= 8911 7876
= 8910 1
= 8910 70
refl 8904
law 9661
subst 9660 7119 9044 9289 9662
subst 9659 9078 8934 9123 9663
refl 8905
law 9665
subst 9658 8904 8934 9664 9666
subst 9657 8962 8927 8999 9667
+ 8905 7702
refl 9669
law 9670
subst 9656 8905 8927 9668 9671
subst 8921 9540 9305 9654 9672
subst 8921 9305 8930 9539 9673
subst 8921 8930 8898 9304 9674
subst 8913 7702 17 8919 9675
subst 8903 8905 260 8909 9676
mp 8899 8900 9677
intro 9678
mp 8896 1428 9679
intro 9680
gen 9681
mp 8890 1428 9682
intro 9683
dne 9684
mp 8887 1428 9685
intro 9686
gen 9687
mp 630 8882 9688
intro 9689
dne 9690
mp 644 8876 9691
intro 9692
intro 9693
intro 9694
gen 9695
gen 9696
gen 9697
gen 9698
gen 9699
mp 654 8869 9700
intro 9701
+ 3700 17
* 308 9703
+ 112 9704
= 9705 1
* 1 1393
* 17 112
* 1 9708
* 112 112
* 17 9710
* 1 9711
+ 17 9708
+ 5 9713
+ 9712 9714
+ 9709 9715
+ 9707 9716
+ 64 9717
* 5 9703
+ 9719 112
* 9720 306
+ 9721 17
= 1 9722
= 9722 1
+ 9712 9713
+ 9709 9725
+ 9707 9726
+ 64 9727
+ 9728 5
* 5 17
* 5 5484
* 112 127
* 5 9732
* 127 127
* 112 9734
* 5 9735
+ 112 9732
+ 9736 9737
+ 9733 9738
+ 9731 9739
+ 9730 9740
+ 9741 17
= 9742 1
+ 9727 5
+ 64 9744
+ 9740 17
+ 9730 9746
+ 9730 1
= 9747 9748
= 9746 1
+ 9726 5
+ 9707 9751
+ 9739 17
+ 9731 9753
+ 9731 1
= 9754 9755
= 9753 1
+ 9725 5
+ 9709 9758
+ 9738 17
+ 9733 9760
+ 9733 1
= 9761 9762
= 9760 1
+ 9713 5
+ 9712 9765
+ 9737 17
+ 9736 9767
+ 9736 1
= 9768 9769
= 9767 1
+ 5 9708
+ 17 9772
+ 112 25
+ 17 113
= 9774 9775
spec 4117 5 4118
spec 9776 9708 9777
+ 9708 5
+ 17 9779
+ 9732 17
+ 112 9781
= 9782 113
+ 9732 1
+ 1 9732
= 9784 9785
spec 15 9708 1428
spec 9786 5 9787
refl 9780
law 9789
subst 9783 9779 9772 9788 9790
+ 9737 1
+ 112 9784
= 9792 9793
spec 4136 9708 4137
spec 9794 5 9795
subst 9771 9780 9773 9791 9796
subst 9771 9773 9714 9778 9797
refl 9766
law 9799
subst 9770 9765 9714 9798 9800
+ 9738 1
+ 9736 9792
= 9802 9803
* 389 389
* 127 9805
* 17 9806
+ 9807 5
+ 9808 1
+ 9807 8
= 9809 9810
all 9811
spec 23 9712 1428
spec 9812 9713 9813
spec 9804 5 9814
subst 9764 9766 9715 9801 9815
refl 9759
law 9817
subst 9763 9758 9715 9816 9818
+ 9739 1
+ 9733 9802
= 9820 9821
* 17 8922
+ 9823 5
+ 9824 1
+ 9823 8
= 9825 9826
all 9827
spec 23 9709 1428
spec 9828 9725 9829
spec 9822 5 9830
subst 9757 9759 9716 9819 9831
refl 9752
law 9833
subst 9756 9751 9716 9832 9834
+ 9740 1
+ 9731 9820
= 9836 9837
* 17 935
+ 9839 5
+ 9840 1
+ 9839 8
= 9841 9842
all 9843
spec 23 9707 1428
spec 9844 9726 9845
spec 9838 5 9846
subst 9750 9752 9717 9835 9847
refl 9745
law 9849
subst 9749 9744 9717 9848 9850
+ 9741 1
+ 9730 9836
= 9852 9853
+ 9779 1
+ 9708 8
= 9855 9856
all 9857
spec 23 64 1428
spec 9858 9727 9859
spec 9854 5 9860
subst 9743 9745 9718 9851 9861
= 9722 42
= 9721 1
+ 9709 17
+ 64 9865
* 9866 4053
+ 9733 112
+ 9730 9868
* 9869 4109
= 9870 1
+ 64 9707
+ 9872 9726
+ 9730 9731
+ 9874 1
+ 9730 9755
= 9875 9876
spec 9858 9707 9859
spec 9877 9726 9878
* 64 4053
* 9865 4053
+ 9880 9881
* 9730 4109
* 9868 4109
+ 9883 9884
= 9885 1
+ 9872 9881
+ 9874 9884
= 9888 9875
= 9884 1
+ 9709 9712
+ 9891 9713
+ 9733 9736
+ 9893 1
+ 9733 9769
= 9894 9895
spec 9828 9712 9829
spec 9896 9713 9897
* 9709 4053
* 17 4053
+ 9899 9900
* 9733 4109
* 112 4109
+ 9902 9903
= 9904 1
+ 9891 9900
+ 9893 9903
= 9907 9894
= 9903 1
+ 9091 9708
* 112 51
+ 9911 9732
= 9912 9785
spec 53 17 1428
refl 9910
law 9915
subst 9913 9091 17 9914 9916
* 112 233
+ 9911 435
= 9918 9919
* 127 8
+ 3279 3204
= 9921 9922
all 9923
spec 74 17 1428
spec 9924 51 9925
spec 9920 112 9926
subst 9909 9910 9713 9917 9927
refl 9906
law 9929
subst 9908 9900 9713 9928 9930
+ 1 9903
= 9904 9932
= 9902 1
* 9709 51
* 9709 112
+ 9935 9936
* 9733 51
* 9733 127
+ 9938 9939
= 9940 1
+ 9709 9936
+ 9733 9939
= 9943 9762
= 9939 1
* 9708 112
* 1 9946
* 9732 127
* 5 9948
= 9949 59
* 9732 1
* 112 3204
= 9951 9952
all 3995
spec 86 17 1428
spec 9954 112 9955
spec 9953 112 9956
refl 9947
law 9958
subst 9950 9946 9711 9957 9959
* 9733 1
* 5 9951
= 9961 9962
spec 85 9708 3982
spec 9963 112 9964
subst 9945 9947 9712 9960 9965
refl 9942
law 9967
subst 9944 9936 9712 9966 9968
+ 1 9939
= 9940 9970
spec 53 9709 1428
refl 9937
law 9973
subst 9971 9935 9709 9972 9974
subst 9941 9942 9891 9969 9975
* 9733 233
+ 9938 9961
= 9977 9978
* 9823 8
* 9823 5
* 9823 1
+ 9981 9982
= 9980 9983
all 9984
spec 74 9709 1428
spec 9985 51 9986
spec 9979 112 9987
subst 9934 9937 9891 9976 9988
refl 9901
law 9990
subst 9933 9899 9891 9989 9991
subst 9905 9906 9892 9931 9992
* 9868 1
+ 9961 435
= 9994 9995
* 9824 1
+ 9982 59
= 9997 9998
all 9999
spec 80 9709 1428
spec 10000 17 10001
spec 9996 4053 10002
subst 9890 9901 9892 9993 10003
subst 9890 9892 9726 9898 10004
refl 9887
law 10006
subst 9889 9881 9726 10005 10007
+ 1 9884
= 9885 10009
= 9883 1
* 64 51
* 64 112
+ 10012 10013
* 9730 51
* 9730 127
+ 10015 10016
= 10017 1
+ 64 10013
+ 9730 10016
= 10020 9748
* 9730 1
* 5 70
= 10022 10023
spec 85 5 3982
spec 10024 112 10025
refl 10019
law 10027
subst 10021 10013 9707 10026 10028
+ 1 10016
= 10017 10030
spec 53 64 1428
refl 10014
law 10033
subst 10031 10012 64 10032 10034
subst 10018 10019 9872 10029 10035
* 9730 233
+ 10015 10022
= 10037 10038
* 9708 8
* 9708 5
* 9708 1
+ 10041 10042
= 10040 10043
all 10044
spec 74 64 1428
spec 10045 51 10046
spec 10039 112 10047
subst 10011 10014 9872 10036 10048
refl 9882
law 10050
subst 10010 9880 9872 10049 10051
subst 9886 9887 9873 10008 10052
* 9869 1
+ 10022 9994
= 10054 10055
* 9779 1
+ 10042 59
= 10057 10058
all 10059
spec 80 64 1428
spec 10060 9865 10061
spec 10056 4053 10062
subst 9871 9882 9873 10053 10063
subst 9871 9873 9728 9879 10064
* 9866 304
* 9869 306
= 10067 10054
= 306 1
spec 9482 51 9483
= 1 4121
= 4121 1
= 9267 193
add0 112
law 10074
refl 4088
law 10076
subst 10073 3826 112 10075 10077
addS 112 0
law 10079
subst 10072 4088 304 10078 10080
refl 4084
law 10082
subst 10071 4084 304 10081 10083
subst 10069 4084 4053 10070 10084
refl 10066
law 10086
subst 10068 304 4053 10085 10087
* 1 306
= 9721 10089
= 9720 1
+ 64 9709
+ 10092 17
+ 9730 9733
+ 10094 1
+ 9730 9762
= 10095 10096
spec 9858 9709 9859
spec 10097 17 10098
= 9720 4080
= 9719 1
* 1 9772
* 5 25
+ 9730 59
= 10103 10104
spec 73 5 9141
spec 10105 9708 10106
= 9719 59
= 9703 1
= 9703 42
spec 3986 17 3987
refl 610
law 10112
subst 10110 518 9708 10111 10113
subst 10109 9779 9772 9788 10114
refl 613
law 10116
subst 10108 610 9772 10115 10117
subst 10101 10102 10092 10107 10118
refl 614
law 10120
subst 10100 613 10092 10119 10121
subst 10091 10093 9866 10099 10122
refl 615
law 10124
subst 10090 614 9866 10123 10125
subst 9864 10066 9867 10088 10126
subst 9864 9867 9728 10065 10127
refl 616
law 10129
subst 9863 615 9728 10128 10130
subst 9724 9729 9718 9862 10131
subst 9723 616 9718 10132 10130
+ 9712 9772
+ 9709 10134
+ 9707 10135
+ 64 10136
+ 17 10137
+ 17 9732
+ 9736 10139
+ 9733 10140
+ 9731 10141
+ 9730 10142
+ 112 10143
= 10144 1
+ 17 10136
+ 64 10146
+ 112 10142
+ 9730 10148
= 10149 9748
= 10148 1
+ 17 10135
+ 9707 10152
+ 112 10141
+ 9731 10154
= 10155 9755
= 10154 1
+ 17 10134
+ 9709 10158
+ 112 10140
+ 9733 10160
= 10161 9762
= 10160 1
+ 9712 9773
+ 112 10139
+ 9736 10165
= 10166 9769
refl 10164
law 10168
subst 10167 9773 9714 9778 10169
+ 112 9769
+ 9736 113
= 10171 10172
spec 4117 9712 4118
spec 10173 9772 10174
subst 10163 10164 9715 10170 10175
refl 10159
law 10177
subst 10162 10158 9715 10176 10178
+ 112 9762
+ 9733 113
= 10180 10181
spec 4117 9709 4118
spec 10182 10134 10183
subst 10157 10159 9716 10179 10184
refl 10153
law 10186
subst 10156 10152 9716 10185 10187
+ 112 9755
+ 9731 113
= 10189 10190
spec 4117 9707 4118
spec 10191 10135 10192
subst 10151 10153 9717 10188 10193
refl 10147
law 10195
subst 10150 10146 9717 10194 10196
+ 112 9748
+ 9730 113
= 10198 10199
spec 4117 64 4118
spec 10200 10136 10201
subst 10145 10147 9718 10197 10202
= 9705 113
= 9704 1
+ 1 1080
+ 51 10206
* 10207 9772
+ 5 338
+ 51 10209
* 10210 10139
= 10211 1
+ 9707 9891
+ 64 10213
+ 9772 10214
+ 9731 9893
+ 9730 10216
+ 10139 10217
= 10218 1
+ 9712 9708
+ 9709 10220
+ 9707 10221
+ 64 10222
+ 5 10223
+ 9736 9732
+ 9733 10225
+ 9731 10226
+ 9730 10227
+ 17 10228
= 10229 1
+ 5 10222
+ 64 10231
+ 17 10227
+ 9730 10233
= 10234 9748
= 10233 1
+ 5 10221
+ 9707 10237
+ 17 10226
+ 9731 10239
= 10240 9755
= 10239 1
+ 5 10220
+ 9709 10243
+ 17 10225
+ 9733 10245
= 10246 9762
+ 17 9769
+ 9736 25
= 10248 10249
spec 9336 9712 9337
spec 10250 9708 10251
refl 10244
law 10253
subst 10247 10243 10134 10252 10254
+ 17 9762
+ 9733 25
= 10256 10257
spec 9336 9709 9337
spec 10258 10220 10259
subst 10242 10244 10135 10255 10260
refl 10238
law 10262
subst 10241 10237 10135 10261 10263
+ 17 9755
+ 9731 25
= 10265 10266
spec 9336 9707 9337
spec 10267 10221 10268
subst 10236 10238 10136 10264 10269
refl 10232
law 10271
subst 10235 10231 10136 10270 10272
+ 17 9748
+ 9730 25
= 10274 10275
spec 9336 64 9337
spec 10276 10222 10277
subst 10230 10232 10137 10273 10278
+ 9708 10214
+ 5 10280
+ 9732 10217
+ 17 10282
= 10283 25
= 10282 1
+ 9708 10213
+ 64 10286
+ 9732 10216
+ 9730 10288
= 10289 9748
= 10288 1
+ 9708 9891
+ 9707 10292
+ 9732 9893
+ 9731 10294
= 10295 9755
= 10294 1
+ 9708 9712
+ 9709 10298
+ 9732 9736
+ 9733 10300
= 10301 9762
spec 9786 9712 9787
refl 10299
law 10304
subst 10302 10298 10220 10303 10305
+ 9732 9762
+ 9733 9784
= 10307 10308
+ 8922 8
+ 8922 1
+ 5 10311
= 10310 10312
all 10313
spec 34 9708 1428
spec 10314 9709 10315
spec 10309 9712 10316
subst 10297 10299 10221 10306 10317
refl 10293
law 10319
subst 10296 10292 10221 10318 10320
+ 9732 9755
+ 9731 9784
= 10322 10323
spec 10314 9707 10315
spec 10324 9891 10325
subst 10291 10293 10222 10321 10326
refl 10287
law 10328
subst 10290 10286 10222 10327 10329
+ 9732 9748
+ 9730 9784
= 10331 10332
spec 10314 64 10315
spec 10333 10213 10334
subst 10285 10287 10223 10330 10335
refl 10281
law 10337
subst 10284 10280 10223 10336 10338
+ 10139 1
+ 17 9784
= 10340 10341
spec 8995 9708 8996
spec 10342 10214 10343
subst 10219 10281 10224 10339 10344
subst 10219 10224 10137 10279 10345
* 51 9772
* 10206 9772
+ 10347 10348
* 51 10139
* 10209 10139
+ 10350 10351
= 10352 1
+ 9772 10348
+ 10139 10351
= 10355 10340
= 10351 1
+ 9707 9712
+ 10092 10358
+ 9731 9736
+ 10094 10360
= 10361 1
+ 9709 10358
+ 64 10363
+ 9733 10360
+ 9730 10365
= 10366 9748
+ 9733 9755
+ 9731 9762
= 10368 10369
+ 9823 1
+ 5 10371
= 9826 10372
all 10373
spec 34 9709 1428
spec 10374 9707 10375
spec 10370 9712 10376
refl 10364
law 10378
subst 10367 10363 10213 10377 10379
spec 10097 10358 10098
subst 10362 10364 10214 10380 10381
* 1080 9772
+ 10102 10383
* 5 10139
* 338 10139
+ 10385 10386
= 10387 1
+ 10092 10383
+ 10094 10386
= 10390 10095
= 10386 1
* 1080 5
* 1080 9708
+ 10393 10394
* 338 17
* 338 9732
+ 10396 10397
= 10398 1
+ 9707 10394
+ 9731 10397
= 10401 9755
= 10397 1
* 112 9708
* 1 10404
* 127 9732
* 5 10406
= 10407 59
= 10406 1
* 518 112
* 3700 127
= 10411 3122
refl 10410
law 10413
subst 10412 518 9708 10111 10414
= 1 10411
* 3700 1
* 127 435
= 10417 10418
spec 4000 17 4001
spec 10419 112 10420
subst 10416 10410 10404 10421 10414
subst 10409 10410 9946 10415 10422
subst 10409 9946 9711 9957 10423
refl 10405
law 10425
subst 10408 10404 9711 10424 10426
spec 3981 9708 3983
subst 10403 10405 9712 10427 10428
refl 10400
law 10430
subst 10402 10394 9712 10429 10431
+ 1 10397
= 10398 10433
= 10396 1
* 1 148
* 5 146
= 10437 59
spec 3986 5 3987
refl 10436
law 10440
subst 10438 148 1393 10439 10441
spec 3981 5 3983
subst 10435 10436 9707 10442 10443
refl 10395
law 10445
subst 10434 10393 9707 10444 10446
subst 10399 10400 10358 10432 10447
* 338 25
+ 10396 3979
= 10449 10450
* 17 389
* 10452 8
* 10452 5
* 10452 1
+ 10454 10455
= 10453 10456
all 10457
spec 74 1080 1428
spec 10458 5 10459
spec 10451 9708 10460
subst 10392 10395 10358 10448 10461
refl 10389
law 10463
subst 10391 10383 10358 10462 10464
+ 1 10386
= 10387 10466
refl 10384
law 10468
subst 10467 10102 10092 10107 10469
subst 10388 10389 10359 10465 10470
* 10209 1
+ 59 3979
= 10472 10473
spec 79 1080 9167
spec 10474 9772 10475
subst 10357 10384 10359 10471 10476
subst 10357 10359 10214 10382 10477
refl 10354
law 10479
subst 10356 10348 10214 10478 10480
+ 1 10351
= 10352 10482
= 10350 1
* 51 9708
+ 245 10485
* 51 9732
+ 4796 10487
= 10488 1
+ 5 10485
+ 17 10487
= 10491 25
spec 56 9708 1428
refl 10490
law 10494
subst 10492 10485 9708 10493 10495
+ 1 10487
= 10488 10497
spec 56 5 1428
refl 10486
law 10500
subst 10498 245 5 10499 10501
subst 10489 10490 9772 10496 10502
* 51 25
+ 4796 55
= 10504 10505
* 51 8
+ 245 55
= 10507 10508
all 10509
spec 74 51 1428
spec 10510 5 10511
spec 10506 9708 10512
subst 10484 10486 9772 10503 10513
refl 10349
law 10515
subst 10483 10347 9772 10514 10516
subst 10353 10354 10215 10481 10517
* 10210 1
+ 55 10472
= 10519 10520
spec 9256 10206 9257
spec 10521 9772 10522
subst 10212 10349 10215 10518 10523
subst 10212 10215 10137 10346 10524
* 10207 610
* 10210 9703
= 10527 10519
refl 10526
law 10529
subst 10528 610 9772 10115 10530
* 1 9703
= 9704 10532
= 308 1
+ 10206 51
+ 10209 51
= 10536 1
+ 51 1080
+ 1 10538
+ 5 233
+ 51 8
= 10540 10541
spec 34 1 1428
spec 33 51 10543
spec 10542 1080 10544
+ 1080 51
+ 1 10546
+ 338 51
+ 5 10548
= 10549 8
+ 338 1
+ 1 338
= 10551 10552
spec 15 1080 1428
spec 10553 51 10554
refl 10547
law 10556
subst 10550 10546 10538 10555 10557
+ 10209 1
+ 5 10551
= 10559 10560
spec 22 1080 9037
spec 10561 51 10562
subst 10537 10547 10539 10558 10563
subst 10537 10539 10207 10545 10564
s 10206
= 1 10536
+ 10206 0
s 10568
+ 10209 0
s 10570
= 10571 193
add0 10206
law 10573
refl 10569
law 10575
subst 10572 10568 10206 10574 10576
addS 10206 0
law 10578
subst 10537 10569 10566 10577 10579
refl 10535
law 10581
subst 10567 10535 10566 10580 10582
= 308 193
= 307 1
* 4053 1
* 4109 5
= 10587 1
+ 55 435
+ 245 3279
= 10590 1
+ 1 435
+ 5 3279
= 10593 8
refl 10592
law 10595
subst 10594 435 1080 3988 10596
+ 1 3279
= 10590 10598
refl 10589
law 10600
subst 10599 55 1 9638 10601
subst 10591 10592 10206 10597 10602
* 4109 1
+ 55 3204
= 10604 10605
spec 9256 112 9257
spec 10606 1 10607
subst 10588 10589 10206 10603 10608
= 307 64
refl 473
law 10611
subst 10610 304 4053 10085 10612
subst 10585 10586 10206 10609 10613
refl 609
law 10615
subst 10584 473 10206 10614 10616
subst 10534 10566 10535 10583 10617
subst 10534 10535 10207 10565 10618
refl 611
law 10620
subst 10533 609 10207 10619 10621
subst 10205 10526 10208 10531 10622
subst 10205 10208 10137 10525 10623
refl 612
law 10625
subst 10204 611 10137 10624 10626
subst 9706 10138 9718 10203 10627
subst 9706 9718 616 10133 10628
gen 10629
gen 10630
gen 10631
gen 10632
mp 621 9702 10633
intro 10634
imp 588 8442
all 10636
imp 10637 89
all 10638
imp 10639 89
imp 204 10640
all 10641
spec 10641 1 1428
spec 92 1 1428
mp 92 10643 10644
intro 10645
imp 472 8442
all 10647
imp 10648 89
all 10649
imp 10650 89
imp 219 10651
imp 10641 10652
all 10653
= 7 0
imp 10655 89
all 10656
imp 10657 89
imp 10658 599
all 10659
imp 10660 89
all 10661
imp 10662 89
imp 97 10663
ind 10641
* 6 112
s 10666
* 10667 1
* 266 0
s 10669
= 10668 10670
imp 10671 89
all 10672
imp 10673 89
imp 10658 10674
all 10675
spec 10661 0 1428
spec 181 1 1428
imp 97 186
imp 388 10679
imp 108 2025
imp 1359 10681
all 10682
spec 125 193 1428
spec 10683 0 10684
spec 10680 1 10685
mp 10658 10686 1428
spec 97 1 1428
mp 97 10687 10688
mp 180 10678 10689
intro 10690
dne 10691
intro 10692
gen 10693
mp 10676 10677 10694
intro 10695
intro 10696
mp 10664 10665 10697
spec 7661 5 7662
mp 102 10699 7664
mp 219 10700 1428
mp 204 1428 10701
= 7 306
imp 10703 89
all 10704
imp 10705 89
* 7150 17
s 10707
= 8452 10708
imp 10709 89
all 10710
imp 10711 89
imp 10706 10712
all 10713
imp 10714 89
all 10715
imp 10716 89
* 549 5
= 10718 8664
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
= 113 112
imp 10725 89
all 10726
imp 10727 89
* 678 5
= 10729 8675
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 8433 10736
imp 8603 10737
imp 7148 10738
imp 1263 10739
imp 1648 7194
imp 369 10741
all 10742
* 825 5
s 8700
= 10744 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 219 10752
imp 7271 10753
imp 10743 10754
imp 1686 10755
all 10756
= 59 280
imp 10758 89
all 10759
imp 10760 89
imp 533 10761
imp 369 10762
all 10763
* 857 5
* 6408 1
s 10766
= 10765 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 219 10774
imp 544 10775
imp 10764 10776
imp 1790 10777
all 10778
all 10779
spec 565 112 1428
spec 10780 17 10781
spec 10757 17 10782
spec 10740 5 10783
mp 529 10784 1428
mp 540 10785 1428
spec 92 17 1428
mp 10728 10786 10787
mp 879 10788 1428
= 7 723
imp 10790 89
all 10791
imp 10792 89
* 8805 17
s 10794
= 8837 10795
imp 10796 89
all 10797
imp 10798 89
imp 10793 10799
all 10800
imp 10801 89
all 10802
imp 10803 89
= 7 927
imp 10805 89
all 10806
imp 10807 89
* 7411 1
* 7442 17
s 10810
= 10809 10811
imp 10812 89
all 10813
imp 10814 89
imp 10808 10815
all 10816
imp 10817 89
all 10818
imp 10819 89
* 127 10795
+ 10821 17
* 8805 10822
s 10823
= 8837 10824
imp 10825 89
all 10826
imp 10827 89
imp 10793 10828
all 10829
* 17 8664
+ 10831 1
spec 10818 10832 1428
* 857 1
= 10834 5
imp 10835 89
all 10836
imp 10837 89
s 8914
* 8501 10839
* 112 10839
+ 10841 5
* 7150 10842
s 10843
= 1 10824
* 8805 1
s 10846
* 127 10847
+ 10848 1
* 8805 10849
s 10850
* 8807 10847
= 10851 10852
* 7442 1
s 10854
* 5 10855
+ 10856 1
* 7442 10857
s 10858
* 7442 5
s 10860
* 10861 10855
= 10859 10862
all 10863
spec 576 7150 1428
spec 10864 112 10865
spec 10853 5 10866
refl 10844
law 10868
subst 10845 10844 10840 10867 10869
= 1 127
imp 10871 89
* 8807 10795
= 8837 10873
imp 10874 89
all 10875
imp 10876 89
* 7442 389
s 10878
= 10834 10879
imp 10880 89
all 10881
imp 10882 89
* 10879 5
= 10834 10884
imp 10885 89
all 10886
imp 10887 89
imp 10883 10888
= 8757 17
imp 10890 89
all 10891
imp 10892 89
= 8757 69
imp 10894 89
all 10895
imp 10896 89
imp 10893 10897
all 10898
* 193 260
s 10900
spec 446 10901 1428
spec 10899 8501 10902
spec 10889 10839 10903
= 10809 10879
imp 10905 89
all 10906
imp 10907 89
imp 8834 10908
spec 10909 1 1428
spec 210 1 1428
spec 209 127 10911
spec 449 1 1428
spec 448 127 10913
mp 10793 10914 1428
mp 1333 10912 10915
mp 10872 10916 1428
mp 2211 10910 10917
mp 8841 10904 10918
mp 10877 1428 10919
intro 10920
* 7442 112
s 10922
* 10879 10923
= 10809 10924
imp 10925 89
all 10926
imp 10927 89
subst 2219 1 127 1428 2290
* 927 280
s 10930
* 10931 1
= 10932 5
imp 10933 89
all 10934
imp 10935 89
* 10839 8501
= 1 10873
* 8807 1
* 1 8807
= 10939 10940
spec 66 8501 1428
spec 10941 10839 10942
refl 10840
law 10944
subst 10938 10840 10937 10943 10945
* 6378 1
= 10947 10795
imp 10948 89
all 10949
imp 10950 89
= 10932 10923
imp 10952 89
all 10953
imp 10954 89
* 10923 5
= 10932 10956
imp 10957 89
all 10958
imp 10959 89
imp 10955 10960
* 1719 862
s 10962
* 10963 1
= 10964 17
imp 10965 89
all 10966
imp 10967 89
= 10964 69
imp 10969 89
all 10970
imp 10971 89
imp 10968 10972
all 10973
spec 446 6349 1428
spec 10974 10839 10975
spec 10961 8501 10976
* 6349 17
= 10978 10839
spec 10949 17 1428
mp 10979 10980 1428
intro 10981
mp 10951 10977 10982
subst 10936 10937 10840 10946 10983
subst 10928 127 1 10929 10984
mp 10877 1428 10985
intro 10986
mp 10872 10921 10987
intro 10988
dne 10989
subst 10838 10840 10844 10870 10990
intro 10991
gen 10992
mp 10830 10833 10993
intro 10994
mp 10820 1428 10995
intro 10996
gen 10997
mp 10721 1428 10998
intro 10999
dne 11000
mp 10804 1428 11001
intro 11002
gen 11003
mp 10724 10789 11004
intro 11005
dne 11006
mp 10717 1428 11007
intro 11008
gen 11009
mp 10639 10702 11010
intro 11011
dne 11012
intro 11013
intro 11014
gen 11015
mp 10654 10698 11016
mp 10642 10646 11017
intro 11018
intro 11019
gen 11020
gen 11021
mp 608 10635 11022
intro 11023
s 148
* 17 11025
+ 11026 5
* 112 11027
s 11028
= 11029 1
* 17 17
* 5 11031
* 1 11032
+ 5315 9730
+ 11033 11034
+ 51 11035
s 518
* 11037 11025
= 1 11038
= 11038 1
+ 51 9730
+ 51 5315
* 11041 11042
+ 51 9708
+ 51 1393
* 11044 11045
= 11046 1
+ 11033 9730
+ 11042 11048
* 5 9711
+ 11050 9708
+ 11045 11051
= 11052 1
+ 5315 11048
+ 51 11054
+ 1393 11051
+ 51 11056
= 11057 233
+ 11050 1
+ 1393 11059
+ 1393 1
+ 11050 11061
= 11060 11062
+ 5484 8
+ 5484 1
+ 5 11065
= 11064 11066
all 11067
spec 34 5315 1428
spec 11068 11033 11069
spec 11063 9730 11070
refl 11055
law 11072
subst 11058 11054 11035 11071 11073
+ 11045 1
+ 51 11061
= 11075 11076
+ 9252 1
= 11078 10541
all 11079
spec 23 51 1428
spec 11080 5315 11081
spec 11077 11048 11082
subst 11053 11055 11036 11074 11083
* 51 11042
* 9730 11042
+ 11085 11086
* 51 11045
* 9708 11045
+ 11088 11089
= 11090 1
+ 11042 11086
+ 11045 11089
= 11093 11075
= 11089 1
+ 9730 11033
+ 9708 1
+ 1 9708
= 11097 11098
spec 15 9730 1428
spec 11099 11033 11100
* 9730 5315
+ 10015 11102
* 9708 51
* 9708 1393
+ 11104 11105
= 11106 1
+ 9730 11102
+ 9708 11105
= 11109 11097
= 11105 1
* 1 11031
* 5 11112
* 5 9710
* 17 11114
= 11115 1
* 64 11031
spec 10024 11031 10025
* 59 11031
* 69 9710
* 1 9710
= 11120 11121
= 70 5315
spec 66 5 1428
spec 11123 1 11124
refl 11119
law 11126
subst 11122 59 64 11125 11127
= 1 11120
* 148 1
* 112 59
= 11130 11131
all 11132
spec 86 5 1428
spec 11133 1 11134
spec 84 11031 11135
subst 11129 11119 11113 11136 11127
subst 11116 11119 11117 11128 11137
subst 11116 11117 11033 11118 11138
* 17 5315
* 5 11140
* 112 1393
* 17 11142
= 11143 70
= 11142 1
* 5315 17
* 1393 1
* 5 435
= 11147 11148
spec 85 17 3982
spec 11149 17 11150
* 70 17
* 148 112
= 11153 1080
= 435 1080
spec 66 17 1428
spec 11155 1 11156
refl 11152
law 11158
subst 11154 70 5315 11157 11159
= 1 11153
spec 9954 1 9955
spec 11132 17 11162
subst 11161 11152 11140 11163 11159
subst 11145 11152 11146 11160 11164
subst 11145 11146 11112 11151 11165
refl 11141
law 11167
subst 11144 11140 11112 11166 11168
* 17 435
= 10042 11170
spec 11133 17 11134
spec 11171 5315 11172
subst 11111 11141 11113 11169 11173
subst 11111 11113 11033 11139 11174
refl 11108
law 11176
subst 11110 11102 11033 11175 11177
+ 1 11105
= 11106 11179
spec 53 9730 1428
refl 11103
law 11182
subst 11180 10015 9730 11181 11183
subst 11107 11108 11096 11178 11184
* 9708 233
+ 11104 10042
= 11186 11187
* 9732 8
* 9732 5
+ 11190 9951
= 11189 11191
all 11192
spec 74 9730 1428
spec 11193 51 11194
spec 11188 5315 11195
subst 11095 11103 11096 11185 11196
subst 11095 11096 11048 11101 11197
refl 11092
law 11199
subst 11094 11086 11048 11198 11200
+ 1 11089
= 11090 11202
= 11088 1
* 51 51
* 51 5315
+ 11205 11206
* 51 1393
+ 11205 11208
= 11209 1
+ 51 11206
+ 51 11208
= 11212 233
spec 56 5315 1428
refl 11211
law 11215
subst 11213 11206 5315 11214 11216
+ 1 11208
= 11209 11218
spec 56 51 1428
refl 11207
law 11221
subst 11219 11205 51 11220 11222
subst 11210 11211 11042 11217 11223
* 51 233
+ 11205 55
= 11225 11226
spec 10510 51 10511
spec 11227 5315 11228
subst 11204 11207 11042 11224 11229
refl 11087
law 11231
subst 11203 11085 11042 11230 11232
subst 11091 11092 11049 11201 11233
* 11044 1
+ 55 10042
= 11235 11236
spec 9256 9730 9257
spec 11237 11042 11238
subst 11047 11087 11049 11234 11239
subst 11047 11049 11036 11084 11240
* 11041 567
* 11044 11025
= 11243 11235
= 11025 1
+ 5315 51
+ 1 1393
= 11061 11247
spec 15 5315 1428
spec 11248 51 11249
s 5315
+ 1393 51
= 1 11252
= 11252 1
+ 5315 0
s 11255
+ 1393 0
s 11257
= 11258 193
add0 5315
law 11260
refl 11256
law 11262
subst 11259 11255 5315 11261 11263
addS 5315 0
law 11265
subst 11254 11256 11251 11264 11266
refl 11246
law 11268
subst 11253 11246 11251 11267 11269
= 11025 193
refl 567
law 11272
subst 11271 70 5315 11157 11273
subst 11245 11251 11246 11270 11274
subst 11245 11246 11042 11250 11275
refl 11242
law 11277
subst 11244 567 11042 11276 11278
* 1 11025
= 11038 11280
= 11037 1
+ 9730 51
spec 11099 51 11100
s 9730
+ 9708 51
= 1 11286
= 11286 1
+ 9730 0
s 11289
+ 9708 0
s 11291
= 11292 193
add0 9730
law 11294
refl 11290
law 11296
subst 11293 11289 9730 11295 11297
addS 9730 0
law 11299
subst 11288 11290 11285 11298 11300
refl 11283
law 11302
subst 11287 11283 11285 11301 11303
= 11037 193
spec 11155 5 11156
refl 572
law 11307
subst 11305 69 9730 11306 11308
subst 11282 11285 11283 11304 11309
subst 11282 11283 11041 11284 11310
refl 573
law 11312
subst 11281 572 11041 11311 11313
subst 11040 11242 11043 11279 11314
subst 11040 11043 11036 11241 11315
subst 11039 573 11036 11316 11313
+ 11035 51
+ 1393 9708
+ 11050 11319
+ 11320 51
= 11321 1
+ 51 11034
+ 11033 11323
+ 11050 233
+ 51 11059
= 11325 11326
* 17 9735
+ 11328 8
+ 11328 1
+ 5 11330
= 11329 11331
all 11332
spec 34 11033 1428
spec 11333 51 11334
spec 11327 11034 11335
+ 11034 51
+ 11033 11337
+ 11319 51
+ 11050 11339
= 11340 11059
= 11339 1
+ 5315 11041
+ 1393 233
= 11344 11076
spec 11068 51 11069
spec 11345 9730 11346
+ 5315 11283
+ 1393 11286
= 11349 11061
refl 11348
law 11351
subst 11350 11283 11041 11284 11352
+ 11319 1
+ 1393 11097
= 11354 11355
+ 5484 5
+ 11357 1
= 11358 11064
all 11359
spec 23 5315 1428
spec 11360 9730 11361
spec 11356 51 11362
subst 11342 11348 11343 11353 11363
subst 11342 11343 11323 11347 11364
refl 11338
law 11366
subst 11341 11337 11323 11365 11367
+ 11320 1
+ 11050 11354
= 11369 11370
+ 11328 5
+ 11372 1
= 11373 11329
all 11374
spec 23 11033 1428
spec 11375 11034 11376
spec 11371 51 11377
subst 11322 11338 11324 11368 11378
subst 11322 11324 11036 11336 11379
s 11035
= 1 11321
+ 11035 0
s 11383
+ 11320 0
s 11385
= 11386 193
add0 11035
law 11388
refl 11384
law 11390
subst 11387 11383 11035 11389 11391
addS 11035 0
law 11393
subst 11322 11384 11381 11392 11394
refl 11318
law 11396
subst 11382 11318 11381 11395 11397
= 11029 193
= 11028 1
* 1 9730
+ 11401 5
+ 1 11402
* 17 11403
* 5 9708
+ 11405 17
+ 5 11406
* 112 11407
= 11408 1
* 17 11402
+ 70 11410
* 112 11406
+ 148 11412
= 11413 1
+ 5315 11410
+ 1393 11412
= 11416 11061
= 11412 1
* 17 11401
+ 11419 69
* 112 11405
+ 11421 518
= 11422 1
+ 11033 69
+ 11050 518
= 11425 11059
refl 11424
law 11427
subst 11426 69 9730 11306 11428
+ 1 518
= 11422 11430
= 11421 1
* 17 9730
* 1 11433
* 5 10404
= 11435 59
= 10404 1
* 9730 17
spec 11171 17 11172
* 69 17
= 10410 1080
refl 11440
law 11442
subst 11441 69 9730 11306 11443
= 1 10410
* 518 1
* 112 70
= 11446 11447
spec 9954 5 9955
spec 11448 17 11449
subst 11445 11440 11433 11450 11443
subst 11437 11440 11438 11444 11451
subst 11437 11438 11032 11439 11452
refl 11434
law 11454
subst 11436 11433 11032 11453 11455
* 5315 9730
spec 11149 9730 11150
* 70 9730
* 148 9708
= 11460 9709
refl 11459
law 11462
subst 11461 70 5315 11157 11463
= 1 11460
spec 11132 9730 11162
subst 11465 11459 11419 11466 11463
subst 11432 11459 11457 11464 11467
subst 11432 11457 11434 11458 11468
subst 11432 11434 11033 11456 11469
refl 11420
law 11471
subst 11431 11419 11033 11470 11472
subst 11423 11424 11048 11429 11473
+ 11405 1
* 112 11475
+ 11421 435
= 11476 11477
spec 9924 11401 9925
spec 11478 5 11479
subst 11418 11420 11048 11474 11480
refl 11415
law 11482
subst 11417 11410 11048 11481 11483
+ 1 11412
= 11413 11485
refl 11411
law 11487
subst 11486 70 5315 11157 11488
subst 11414 11415 11054 11484 11489
spec 9924 1 9925
spec 9104 11402 11491
subst 11409 11411 11054 11490 11492
subst 11409 11054 11035 11071 11493
= 11028 435
= 11027 1
+ 11402 1
+ 11406 5
= 11498 1
+ 11401 13
+ 11405 8
+ 5 11475
= 11501 11502
* 17 9732
+ 11504 8
+ 11504 1
+ 5 11506
= 11505 11507
all 11508
spec 34 11401 1428
spec 11509 1 11510
spec 11503 5 11511
+ 11401 8
+ 11405 18
= 11514 11475
refl 11513
law 11516
subst 11515 8 13 9294 11517
+ 11406 1
+ 11405 25
= 11519 11520
+ 11504 5
+ 11522 1
= 11523 11505
all 11524
spec 23 11401 1428
spec 11525 5 11526
spec 11521 1 11527
subst 11499 11513 11500 11518 11528
subst 11499 11500 11403 11512 11529
= 11027 13
= 11026 1
* 5 11042
* 17 11045
= 11534 1
+ 5 11401
spec 8411 11401 8412
* 5 5315
+ 9088 11538
* 17 1393
+ 9091 11540
= 11541 1
+ 5 11538
+ 17 11540
= 11544 25
= 11540 1
* 64 17
spec 10024 17 10025
* 59 17
* 69 112
= 11550 1080
refl 11549
law 11552
subst 11551 59 64 11125 11553
= 1 11550
spec 84 17 11135
subst 11555 11549 11538 11556 11553
subst 11546 11549 11547 11554 11557
subst 11546 11547 11401 11548 11558
refl 11543
law 11560
subst 11545 11538 11401 11559 11561
+ 1 11540
= 11541 11563
refl 11539
law 11565
subst 11564 9088 5 3793 11566
subst 11542 11543 11536 11562 11567
spec 9120 5315 9121
subst 11535 11539 11536 11568 11569
subst 11535 11536 11402 11537 11570
= 11026 70
refl 568
law 11573
subst 11572 567 11042 11276 11574
subst 11532 11533 11402 11571 11575
refl 569
law 11577
subst 11531 568 11402 11576 11578
subst 11496 11497 11403 11530 11579
refl 570
law 11581
subst 11495 569 11403 11580 11582
subst 11400 11404 11035 11494 11583
refl 571
law 11585
subst 11399 570 11035 11584 11586
subst 11030 11381 11318 11398 11587
subst 11030 11318 11036 11380 11588
subst 11030 11036 573 11317 11589
gen 11590
gen 11591
gen 11592
mp 577 11024 11593
intro 11594
* 5726 5
* 6349 1
s 11597
= 11596 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
= 58 389
imp 11606 89
all 11607
spec 7147 193 1428
spec 425 1 1428
mp 425 11609 11610
= 113 127
imp 11612 89
all 11613
imp 11614 89
imp 794 186
imp 6998 11616
spec 10683 17 10684
spec 11617 112 11618
+ 193 5
= 11620 17
spec 586 5 1428
+ 6 17
= 11623 1
+ 51 13
+ 168 5
= 1 11626
= 11626 1
+ 4051 5
= 11629 1
+ 51 18
= 11631 233
refl 10541
law 11633
subst 11632 8 13 9294 11634
+ 4051 1
+ 51 25
= 11636 11637
spec 11080 5 11081
spec 11638 1 11639
subst 11630 10541 11625 11635 11640
= 11626 13
= 168 1
+ 5 51
spec 8411 51 8412
= 1 4079
= 4079 1
+ 5 0
s 11648
= 4087 193
add0 5
law 11651
refl 11649
law 11653
subst 11650 11648 5 11652 11654
addS 5 0
law 11656
subst 11647 11649 6 11655 11657
refl 11644
law 11659
subst 11646 11644 6 11658 11660
subst 11643 11644 9252 11645 11661
refl 7
law 11663
subst 11642 6 9252 11662 11664
subst 11628 11078 11625 11641 11665
subst 11627 7 11625 11666 11664
+ 233 5
spec 11080 1 11081
spec 11079 5 11669
= 11623 42
= 6 1
+ 1 51
spec 15 1 1428
spec 14 51 11674
= 1 11644
= 11644 1
+ 1 0
s 11678
= 11649 193
add0 1
law 11681
refl 11679
law 11683
subst 11680 11678 1 11682 11684
addS 1 0
law 11686
subst 11677 11679 193 11685 11687
refl 11673
law 11689
subst 11676 11673 193 11688 11690
subst 11672 11673 233 11675 11691
refl 11620
law 11693
subst 11671 193 233 11692 11694
subst 11624 11668 11625 11670 11695
subst 11624 11625 7 11667 11696
subst 11624 7 17 1428 11697
mp 11621 11622 11698
intro 11699
mp 588 11619 11700
mp 11615 11701 1428
mp 8433 11611 11702
* 7293 5
s 10947
= 11704 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
* 5726 1
* 5725 5725
* 5725 11714
s 11715
= 11713 11716
imp 11717 89
all 11718
= 233 5725
imp 11720 89
all 11721
imp 11722 89
spec 516 545 1428
= 233 307
imp 11725 89
all 11726
imp 11727 89
imp 369 11728
imp 8611 11729
spec 433 168 1428
spec 11730 389 11731
mp 8607 11732 8642
mp 1686 11733 1428
mp 11723 11724 11734
* 723 280
s 11736
* 11737 5
s 10932
= 11738 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
* 306 17
* 306 7292
* 11747 11748
+ 11749 5
* 7293 11750
= 11751 11705
imp 11752 89
all 11753
imp 11754 89
* 304 5725
* 3346 11756
+ 11757 1
spec 11744 11758 1428
* 5726 11758
* 6349 11757
s 11761
= 11760 11762
spec 11753 11757 1428
= 11751 1
* 5726 11757
+ 11766 11713
* 7293 11749
+ 11768 11704
= 11769 1
+ 11766 11716
* 7292 7292
* 7292 11772
s 11773
+ 11768 11774
= 11775 1
* 677 11757
s 11777
+ 11766 11778
* 6287 11749
s 11780
+ 11768 11781
= 11782 1
+ 5726 677
* 11784 11757
s 11785
+ 7293 6287
* 11787 11749
s 11788
* 1 11749
s 11790
= 11789 11791
= 1 6378
= 6378 1
+ 304 168
* 11795 260
s 11796
+ 306 304
* 11798 683
s 11799
= 11800 1
+ 5725 677
s 11802
= 1 11787
+ 7293 1
+ 7292 1
s 11806
= 11805 11807
spec 11 5725 1428
spec 11808 677 11809
refl 11784
law 11811
subst 11804 11784 11803 11810 11812
= 11800 193
* 11798 1
+ 730 473
= 11815 11816
+ 723 5
* 11818 1
+ 7890 59
= 11819 11820
all 11821
spec 80 304 1428
spec 11822 168 11823
spec 11817 260 11824
refl 11797
law 11826
subst 11814 11796 11802 11825 11827
subst 11801 11803 11784 11813 11828
s 3875
= 6378 11830
+ 304 17
s 11832
= 1 11798
addS 304 17
law 11835
refl 11795
law 11837
subst 11834 11795 11833 11836 11838
= 723 193
+ 306 112
= 1 11841
refl 11832
law 11843
subst 11842 11832 127 1428 11844
refl 306
law 11846
subst 11840 127 11832 11845 11847
subst 9263 11833 11795 11839 11848
refl 6349
law 11850
subst 11831 306 11795 11849 11851
subst 11794 11797 11784 11829 11852
subst 11793 6349 11784 11853 11851
refl 11786
law 11855
subst 11792 11784 6349 11854 11856
+ 11766 11777
s 11858
+ 11768 11780
s 11860
= 11861 193
= 1 11788
* 11787 1
* 7293 1
* 6287 1
+ 11865 11866
= 11864 11867
+ 11737 5
* 11869 1
* 11737 1
+ 11871 59
= 11870 11872
all 11873
spec 80 5726 1428
spec 11874 677 11875
spec 11868 11757 11876
refl 11785
law 11878
subst 11863 11785 11858 11877 11879
refl 11859
law 11881
subst 11862 11858 11785 11880 11882
addS 11766 11777
law 11884
subst 11783 11859 11786 11883 11885
subst 11783 11786 11762 11857 11886
+ 11768 193
= 11775 11888
= 1 11780
= 11780 1
* 168 3346
* 260 11756
* 11892 11893
* 683 11748
* 1 11895
= 11896 11773
* 304 11747
= 1 11898
= 11898 1
* 168 5
* 304 11901
* 304 17
* 306 11903
= 11904 730
refl 11902
law 11906
subst 11905 11901 260 1428 11907
+ 11405 1393
+ 9730 11909
+ 5 11910
= 1 11904
= 11904 1
+ 5 9730
* 4053 11914
* 4109 9713
= 11916 1
+ 11914 11909
+ 9713 1
+ 17 11097
= 11919 11920
spec 8995 9730 8996
spec 11921 11909 11922
* 51 11914
* 112 11914
+ 11924 11925
* 51 9713
* 127 9713
+ 11927 11928
= 11929 1
+ 11914 11925
+ 9713 11928
= 11932 11919
= 11928 1
+ 1393 11405
+ 1 5484
= 11065 11936
spec 15 1393 1428
spec 11937 11405 11938
* 112 9730
+ 148 11940
* 127 9708
+ 146 11942
= 11943 1
+ 1393 11940
+ 5484 11942
= 11946 11065
= 11942 1
* 5 518
* 17 3700
= 11950 70
refl 11949
law 11952
subst 11951 518 9708 10111 11953
* 1393 17
* 5484 1
* 17 3204
= 11956 11957
spec 11133 112 11134
spec 11958 17 11959
* 148 17
* 146 112
= 11962 1080
refl 11961
law 11964
subst 11963 148 1393 10439 11965
= 1 11962
* 146 1
* 127 70
= 11968 11969
spec 4000 5 4001
spec 11970 17 11971
subst 11967 11961 11940 11972 11965
subst 11948 11961 11955 11966 11973
subst 11948 11955 11949 11960 11974
subst 11948 11949 11405 11954 11975
refl 11945
law 11977
subst 11947 11940 11405 11976 11978
+ 1 11942
= 11943 11980
refl 11941
law 11982
subst 11981 148 1393 10439 11983
subst 11944 11945 11935 11979 11984
* 127 25
+ 146 3204
= 11986 11987
* 389 8
+ 3996 3209
= 11989 11990
all 11991
spec 74 112 1428
spec 11992 5 11993
spec 11988 9730 11994
subst 11934 11941 11935 11985 11995
subst 11934 11935 11909 11939 11996
refl 11931
law 11998
subst 11933 11925 11909 11997 11999
+ 1 11928
= 11929 12001
= 11927 1
* 51 9730
+ 245 12004
+ 4796 10485
= 12006 1
+ 5 12004
+ 17 10485
= 12009 25
spec 56 9730 1428
refl 12008
law 12012
subst 12010 12004 9730 12011 12013
+ 1 10485
= 12006 12015
refl 12005
law 12017
subst 12016 245 5 10499 12018
subst 12007 12008 11914 12014 12019
spec 10506 9730 10512
subst 12003 12005 11914 12020 12021
refl 11926
law 12023
subst 12002 11924 11914 12022 12024
subst 11930 11931 11918 12000 12025
spec 10606 11914 10607
subst 11917 11926 11918 12026 12027
subst 11917 11918 11911 11923 12028
* 4053 11901
* 4109 11903
= 12031 10604
= 11903 1
* 4051 5
* 4053 17
= 12035 1
+ 245 69
+ 4796 518
= 12038 1
+ 5 69
+ 17 518
= 12041 25
refl 12040
law 12043
subst 12042 69 9730 11306 12044
= 12038 11430
refl 12037
law 12047
subst 12046 245 5 10499 12048
subst 12039 12040 11914 12045 12049
= 10586 10589
spec 9256 17 9257
spec 12051 5 12052
subst 12036 12037 11914 12050 12053
= 11903 5315
refl 11901
law 12056
subst 12055 168 4051 4099 12057
subst 12033 12034 11914 12054 12058
refl 12030
law 12060
subst 12032 11901 11914 12059 12061
* 1 11903
= 11904 12063
subst 12064 304 4053 10085 11907
subst 11913 12030 11915 12062 12065
subst 11913 11915 11911 12029 12066
subst 11912 11902 11911 12067 11907
+ 5 1393
* 4051 12069
+ 17 5484
* 4053 12071
= 12072 1
+ 9730 11405
+ 12069 12074
+ 9708 11504
+ 12071 12076
= 12077 1
+ 1393 12074
+ 5 12079
+ 5484 12076
+ 17 12081
= 12082 25
= 12081 1
+ 9730 11935
+ 5484 11504
+ 9708 12086
= 12087 11097
refl 12085
law 12089
subst 12088 11935 11909 11939 12090
+ 5484 11097
+ 9708 11065
= 12092 12093
+ 935 8
+ 935 1
+ 5 12096
= 12095 12097
all 12098
spec 34 1393 1428
spec 12099 9730 12100
spec 12094 11405 12101
subst 12084 12085 11910 12091 12102
refl 12080
law 12104
subst 12083 12079 11910 12103 12105
+ 12071 1
+ 17 11065
= 12107 12108
spec 8995 1393 8996
spec 12109 12074 12110
subst 12078 12080 11911 12106 12111
* 51 12069
* 17 12069
+ 12113 12114
* 51 12071
* 112 12071
+ 12116 12117
= 12118 1
+ 12069 12114
+ 12071 12117
= 12121 12107
= 12117 1
+ 69 11540
* 112 5484
+ 518 12125
= 12126 1
+ 9730 11540
+ 9708 12125
= 12129 11097
= 12125 1
* 9730 112
spec 11171 112 11172
* 518 127
= 12134 3122
refl 11550
law 12136
subst 12135 69 9730 11306 12137
= 1 12134
spec 11448 112 11449
subst 12139 11550 11540 12140 12137
subst 12131 11550 12132 12138 12141
subst 12131 12132 11405 12133 12142
refl 12128
law 12144
subst 12130 11540 11405 12143 12145
+ 1 12125
= 12126 12147
refl 12124
law 12149
subst 12148 69 9730 11306 12150
subst 12127 12128 12074 12146 12151
* 112 25
+ 518 435
= 12153 12154
spec 9924 5 9925
spec 12155 1393 12156
subst 12123 12124 12074 12152 12157
refl 12120
law 12159
subst 12122 12114 12074 12158 12160
+ 1 12117
= 12118 12162
= 12116 1
+ 245 11208
* 51 5484
+ 4796 12166
= 12167 1
+ 5 11208
+ 17 12166
= 12170 25
spec 56 1393 1428
refl 12169
law 12173
subst 12171 11208 1393 12172 12174
+ 1 12166
= 12167 12176
refl 12165
law 12178
subst 12177 245 5 10499 12179
subst 12168 12169 12069 12175 12180
spec 10506 1393 10512
subst 12164 12165 12069 12181 12182
refl 12115
law 12184
subst 12163 12113 12069 12183 12185
subst 12119 12120 12075 12161 12186
spec 12051 12069 12052
subst 12073 12115 12075 12187 12188
subst 12073 12075 11911 12112 12189
* 4051 3346
* 4053 11747
= 12192 10586
= 11747 1
* 4053 5
* 4109 17
= 12196 1
+ 245 148
+ 4796 146
= 12199 1
+ 5 148
+ 17 146
= 12202 25
refl 12201
law 12204
subst 12203 148 1393 10439 12205
+ 1 146
= 12199 12207
refl 12198
law 12209
subst 12208 245 5 10499 12210
subst 12200 12201 12069 12206 12211
spec 10606 5 10607
subst 12197 12198 12069 12212 12213
= 11747 5315
refl 3346
law 12216
subst 12215 304 4053 10085 12217
subst 12194 12195 12069 12214 12218
refl 12191
law 12220
subst 12193 3346 12069 12219 12221
* 1 11747
= 11898 12223
refl 11892
law 12225
subst 12224 168 4051 4099 12226
subst 11900 12191 12070 12222 12227
subst 11900 12070 11911 12190 12228
subst 11900 11911 11902 12068 12229
subst 11900 11902 5725 11908 12230
subst 11899 11892 5725 12231 12226
* 7292 1
= 12233 11773
= 1 11895
= 11895 1
* 260 304
* 12237 5725
* 683 306
* 12239 7292
* 1 7292
= 12240 12241
* 683 1
= 12243 3875
spec 66 260 1428
spec 12244 304 12245
refl 12238
law 12247
subst 12242 12237 5725 12246 12248
= 1 12240
* 12239 1
* 683 730
= 12251 12252
* 280 5
* 12254 1
* 280 59
= 12255 12256
all 12257
spec 86 260 1428
spec 12258 304 12259
spec 12253 5725 12260
subst 12250 12238 11893 12261 12248
subst 12236 12238 11714 12249 12262
refl 11893
law 12264
subst 12235 11893 11714 12263 12265
refl 11715
law 12267
subst 12234 11714 11893 12266 12268
subst 11897 5725 11892 12232 12269
* 11747 1
* 6287 12271
* 11898 12243
= 12272 12273
* 6333 59
* 280 1
* 307 12276
= 12275 12277
all 12278
* 4710 59
* 1053 70
= 12280 12281
all 12282
all 12283
spec 524 168 1428
spec 12284 260 12285
spec 12279 3346 12286
spec 12274 11756 12287
subst 11891 11894 11715 12270 12288
refl 11777
law 12290
subst 11890 11777 11715 12289 12291
refl 11771
law 12293
subst 11889 11715 11777 12292 12294
subst 11776 11779 11762 11887 12295
+ 11768 1
= 11769 12297
refl 11767
law 12299
subst 12298 11713 11716 1428 12300
subst 11770 11771 11762 12296 12301
+ 11749 1
* 7293 12303
+ 11768 11865
= 12304 12305
* 11737 8
+ 11738 11871
= 12307 12308
all 12309
spec 74 5726 1428
spec 12310 11757 12311
spec 12306 1 12312
subst 11765 11767 11762 12302 12313
mp 11763 11764 12314
intro 12315
mp 11755 11759 12316
intro 12317
mp 11746 1428 12318
intro 12319
gen 12320
mp 11719 11735 12321
intro 12322
dne 12323
mp 11712 1428 12324
intro 12325
gen 12326
mp 11608 11703 12327
intro 12328
dne 12329
mp 11605 1428 12330
intro 12331
gen 12332
mp 218 1428 12333
intro 12334
dne 12335
intro 12336
intro 12337
intro 12338
intro 12339
gen 12340
gen 12341
gen 12342
gen 12343
mp 566 11595 12344
intro 12345
* 3700 69
= 12347 1
* 112 83
* 112 69
* 127 12350
= 12351 1
* 112 10023
* 146 148
= 1 12354
spec 11970 70 11971
refl 520
law 12357
subst 12355 520 12353 12356 12358
= 12351 3204
= 12350 1
* 17 148
= 1 12362
= 12362 1
= 12362 70
refl 10023
law 12366
subst 12365 70 5315 11157 12367
subst 12364 11538 11401 11559 12368
subst 12363 10023 11401 12369 12367
* 17 64
= 11940 1
* 1 69
= 11949 59
refl 12373
law 12375
subst 12374 69 9730 11306 12376
* 5315 5
spec 11149 5 11150
* 70 5
= 11961 5315
refl 12380
law 12382
subst 12381 70 5315 11157 12383
= 1 11961
spec 11132 5 11162
subst 12385 12380 12371 12386 12383
subst 12372 12380 12378 12384 12387
subst 12372 12378 12373 12379 12388
subst 12372 12373 11401 12377 12389
= 12350 435
refl 83
law 12392
subst 12391 59 64 11125 12393
subst 12361 12371 11401 12390 12394
subst 12361 11401 10023 12370 12395
refl 12349
law 12397
subst 12360 83 10023 12396 12398
subst 12352 12353 520 12359 12399
spec 10419 59 10420
subst 12348 12349 520 12400 12401
gen 12402
gen 12403
gen 12404
gen 12405
mp 525 12346 12406
intro 12407
spec 507 1 1428
mp 369 12409 1428
* 168 1
* 17 11031
s 12412
= 12411 12413
imp 12414 89
all 12415
imp 12416 89
s 59
* 6 12418
= 12419 511
spec 12415 12418 1428
s 64
* 193 12422
* 1 1
* 1 12424
s 12425
= 12423 12426
subst 3158 5 193 1428 3166
* 6 5
s 12429
* 5967 12430
= 12431 1
+ 12424 12425
+ 12424 12433
+ 12424 12434
+ 1 12435
+ 1 12436
+ 1 12437
+ 51 12438
+ 51 12439
* 193 193
* 193 12441
s 12442
* 6 6
* 6 12444
s 12445
= 1 12446
= 12446 1
+ 12439 51
+ 509 510
+ 509 12450
+ 509 12451
+ 5 12452
+ 5 12453
+ 5 12454
+ 51 12455
+ 12456 51
= 12457 1
+ 12438 51
+ 51 12459
+ 12455 51
+ 51 12461
= 12462 233
= 12461 1
+ 51 12437
+ 1 12465
spec 10542 12437 10544
+ 12437 51
+ 1 12468
+ 12454 51
+ 5 12470
= 12471 8
= 12470 1
+ 51 12436
+ 1 12474
spec 10542 12436 10544
+ 12436 51
+ 1 12477
+ 12453 51
+ 5 12479
= 12480 8
= 12479 1
+ 51 12435
+ 1 12483
spec 10542 12435 10544
+ 12435 51
+ 1 12486
+ 12452 51
+ 5 12488
= 12489 8
= 12488 1
+ 51 12434
+ 12424 12492
+ 509 233
+ 509 1
+ 51 12495
= 12494 12496
+ 11031 8
+ 11031 1
+ 5 12499
= 12498 12500
all 12501
spec 34 12424 1428
spec 12502 51 12503
spec 12497 12434 12504
+ 12434 51
+ 12424 12506
+ 12451 51
+ 509 12508
= 12509 12495
= 12508 1
+ 51 12433
+ 12424 12512
spec 12497 12433 12504
+ 12433 51
+ 12424 12515
+ 12450 51
+ 509 12517
= 12518 12495
= 12517 1
+ 51 12425
+ 12424 12521
spec 12497 12425 12504
+ 12425 51
+ 12424 12524
+ 510 51
+ 509 12526
= 12527 12495
+ 510 1
+ 1 510
= 12529 12530
spec 15 12425 1428
spec 12531 51 12532
refl 12525
law 12534
subst 12528 12524 12521 12533 12535
+ 12450 1
+ 509 12529
= 12537 12538
+ 11031 5
+ 12540 1
= 12541 12498
all 12542
spec 23 12424 1428
spec 12543 12425 12544
spec 12539 51 12545
subst 12520 12525 12522 12536 12546
subst 12520 12522 12512 12523 12547
refl 12516
law 12549
subst 12519 12515 12512 12548 12550
+ 12451 1
+ 509 12537
= 12552 12553
spec 12543 12433 12544
spec 12554 51 12555
subst 12511 12516 12513 12551 12556
subst 12511 12513 12492 12514 12557
refl 12507
law 12559
subst 12510 12506 12492 12558 12560
+ 12452 1
+ 509 12552
= 12562 12563
spec 12543 12434 12544
spec 12564 51 12565
subst 12491 12507 12493 12561 12566
subst 12491 12493 12483 12505 12567
refl 12487
law 12569
subst 12490 12486 12483 12568 12570
+ 12453 1
+ 5 12562
= 12572 12573
spec 22 12435 9037
spec 12574 51 12575
subst 12482 12487 12484 12571 12576
subst 12482 12484 12474 12485 12577
refl 12478
law 12579
subst 12481 12477 12474 12578 12580
+ 12454 1
+ 5 12572
= 12582 12583
spec 22 12436 9037
spec 12584 51 12585
subst 12473 12478 12475 12581 12586
subst 12473 12475 12465 12476 12587
refl 12469
law 12589
subst 12472 12468 12465 12588 12590
+ 12455 1
+ 5 12582
= 12592 12593
spec 22 12437 9037
spec 12594 51 12595
subst 12464 12469 12466 12591 12596
subst 12464 12466 12439 12467 12597
refl 12460
law 12599
subst 12463 12459 12439 12598 12600
+ 12456 1
+ 51 12592
= 12602 12603
spec 11080 12438 11081
spec 12604 51 12605
subst 12458 12460 12440 12601 12606
s 12439
= 1 12457
+ 12439 0
s 12610
+ 12456 0
s 12612
= 12613 193
add0 12439
law 12615
refl 12611
law 12617
subst 12614 12610 12439 12616 12618
addS 12439 0
law 12620
subst 12458 12611 12608 12619 12621
refl 12449
law 12623
subst 12609 12449 12608 12622 12624
= 12446 193
= 12445 1
+ 1 12424
+ 1 12628
+ 51 12629
* 233 12630
+ 5 509
+ 5 12632
+ 51 12633
* 9252 12634
= 12635 1
+ 1 12434
+ 12630 12637
+ 5 12451
+ 12634 12639
= 12640 1
+ 12629 12637
+ 51 12642
+ 12633 12639
+ 51 12644
= 12645 233
= 12644 1
+ 12628 12637
+ 1 12648
+ 12632 12639
+ 5 12650
= 12651 8
= 12650 1
+ 12424 12637
+ 1 12654
+ 509 12639
+ 5 12656
= 12657 8
+ 509 8
+ 5 12495
= 12659 12660
spec 12502 1 12503
spec 12661 12434 12662
refl 12655
law 12664
subst 12658 12654 12436 12663 12665
+ 12632 1
= 12667 12660
spec 22 12424 9037
spec 12668 12637 12669
subst 12653 12655 12437 12666 12670
refl 12649
law 12672
subst 12652 12648 12437 12671 12673
+ 12633 1
+ 5 12667
= 12675 12676
spec 22 12628 9037
spec 12677 12637 12678
subst 12647 12649 12438 12674 12679
refl 12643
law 12681
subst 12646 12642 12438 12680 12682
+ 12634 1
+ 51 12675
= 12684 12685
spec 11080 12629 11081
spec 12686 12637 12687
subst 12641 12643 12439 12683 12688
* 51 12630
* 1 12630
+ 12690 12691
* 51 12634
* 5 12634
+ 12693 12694
= 12695 1
+ 12630 12691
+ 12634 12694
= 12698 12684
= 12694 1
* 1 12629
+ 52 12701
* 5 12633
+ 9088 12703
= 12704 1
+ 1 12701
+ 5 12703
= 12707 8
= 12703 1
* 1 12628
+ 12424 12710
* 5 12632
+ 509 12712
= 12713 12495
* 5 8
+ 509 59
= 12715 12716
spec 73 1 9141
spec 12717 12424 12718
refl 12711
law 12720
subst 12714 12710 12433 12719 12721
spec 12717 12628 12718
subst 12709 12711 12434 12722 12723
refl 12706
law 12725
subst 12708 12701 12434 12724 12726
+ 1 12703
= 12704 12728
refl 12702
law 12730
subst 12729 52 1 9149 12731
subst 12705 12706 12637 12727 12732
spec 9156 12629 9157
subst 12700 12702 12637 12733 12734
refl 12697
law 12736
subst 12699 12691 12637 12735 12737
+ 1 12694
= 12695 12739
= 12693 1
* 51 12629
+ 11205 12742
* 51 12633
+ 11205 12744
= 12745 1
+ 51 12742
+ 51 12744
= 12748 233
= 12744 1
* 51 12628
+ 55 12751
* 51 12632
+ 245 12753
= 12754 1
+ 1 12751
+ 5 12753
= 12757 8
= 12753 1
* 51 12424
+ 55 12760
* 51 509
+ 245 12762
= 12763 1
+ 1 12760
+ 5 12762
= 12766 8
spec 56 12424 1428
refl 12765
law 12769
subst 12767 12760 12424 12768 12770
+ 1 12762
= 12763 12772
refl 12761
law 12774
subst 12773 55 1 9638 12775
subst 12764 12765 12628 12771 12776
spec 10510 1 10511
spec 10509 12424 12778
subst 12759 12761 12628 12777 12779
refl 12756
law 12781
subst 12758 12751 12628 12780 12782
+ 1 12753
= 12754 12784
refl 12752
law 12786
subst 12785 55 1 9638 12787
subst 12755 12756 12629 12783 12788
spec 10509 12628 12778
subst 12750 12752 12629 12789 12790
refl 12747
law 12792
subst 12749 12742 12629 12791 12793
+ 1 12744
= 12745 12795
refl 12743
law 12797
subst 12796 11205 51 11220 12798
subst 12746 12747 12630 12794 12799
spec 11227 12629 11228
subst 12741 12743 12630 12800 12801
refl 12692
law 12803
subst 12740 12690 12630 12802 12804
subst 12696 12697 12638 12738 12805
spec 9256 1 9257
spec 9255 12630 12807
subst 12636 12692 12638 12806 12808
subst 12636 12638 12439 12689 12809
* 233 12441
* 9252 12444
= 12812 9253
= 12444 1
* 233 233
* 9252 9252
= 12816 1
+ 233 12628
spec 11079 12628 11669
* 1 233
+ 11225 12820
* 51 9252
* 5 9252
+ 12822 12823
= 12824 1
+ 233 12820
+ 9252 12823
= 12827 11078
= 12823 1
+ 52 12424
+ 9088 509
+ 1 509
= 12831 12832
refl 12830
law 12834
subst 12833 52 1 9149 12835
spec 9156 1 9157
subst 12829 12830 12628 12836 12837
refl 12826
law 12839
subst 12828 12820 12628 12838 12840
+ 1 12823
= 12824 12842
= 12822 1
+ 11205 245
= 12845 1
+ 51 55
+ 51 245
= 12848 233
refl 12847
law 12850
subst 12849 55 1 9638 12851
+ 1 245
= 12845 12853
refl 11226
law 12855
subst 12854 11205 51 11220 12856
subst 12846 12847 233 12852 12857
spec 11227 1 11228
subst 12844 11226 233 12858 12859
refl 12821
law 12861
subst 12843 11225 233 12860 12862
subst 12825 12826 12818 12841 12863
spec 9255 233 12807
subst 12817 12821 12818 12864 12865
subst 12817 12818 12630 12819 12866
* 233 193
* 9252 6
= 12869 9253
refl 12868
law 12871
subst 12870 193 233 11692 12872
* 1 6
= 12444 12874
refl 12441
law 12876
subst 12875 193 233 11692 12877
subst 12814 12868 12815 12873 12878
subst 12814 12815 12630 12867 12879
refl 12811
law 12881
subst 12813 12441 12630 12880 12882
* 1 12444
= 12445 12884
refl 12442
law 12886
subst 12885 193 233 11692 12887
subst 12627 12811 12631 12883 12888
subst 12627 12631 12439 12810 12889
refl 12443
law 12891
subst 12626 12442 12439 12890 12892
subst 12448 12608 12449 12625 12893
subst 12448 12449 12440 12607 12894
subst 12447 12443 12440 12895 12892
+ 51 233
+ 51 12628
* 12897 12898
+ 51 9252
+ 51 12632
* 12900 12901
= 12902 1
+ 1 12637
+ 51 12904
+ 12898 12905
+ 5 12639
+ 51 12907
+ 12901 12908
= 12909 1
+ 12628 12905
+ 51 12911
+ 12632 12908
+ 51 12913
= 12914 233
= 12913 1
+ 12424 12905
+ 1 12917
+ 509 12908
+ 5 12919
= 12920 8
= 12919 1
+ 12424 12904
+ 51 12923
+ 509 12907
+ 51 12925
= 12926 233
= 12925 1
spec 12661 12637 12662
subst 12928 12655 12437 12666 12929
refl 12924
law 12931
subst 12927 12923 12437 12930 12932
spec 12497 12904 12504
subst 12922 12924 12465 12933 12934
refl 12918
law 12936
subst 12921 12917 12465 12935 12937
spec 12668 12905 12669
subst 12916 12918 12466 12938 12939
subst 12916 12466 12439 12467 12940
refl 12912
law 12942
subst 12915 12911 12439 12941 12943
+ 12901 1
+ 51 12667
= 12945 12946
spec 11080 12628 11081
spec 12947 12905 12948
subst 12910 12912 12440 12944 12949
* 51 12898
* 233 12898
+ 12951 12952
* 51 12901
* 9252 12901
+ 12954 12955
= 12956 1
+ 12898 12952
+ 12901 12955
= 12959 12945
= 12955 1
+ 1 12433
+ 12898 12962
+ 5 12450
+ 12901 12964
= 12965 1
+ 12628 12962
+ 51 12967
+ 12632 12964
+ 51 12969
= 12970 233
= 12969 1
+ 12424 12962
+ 1 12973
+ 509 12964
+ 5 12975
= 12976 8
spec 12661 12433 12662
refl 12974
law 12979
subst 12977 12973 12637 12978 12980
spec 12668 12962 12669
subst 12972 12974 12904 12981 12982
refl 12968
law 12984
subst 12971 12967 12904 12983 12985
spec 12947 12962 12948
subst 12966 12968 12905 12986 12987
* 1 12898
+ 12951 12989
* 5 12901
+ 12954 12991
= 12992 1
+ 12898 12989
+ 12901 12991
= 12995 12945
= 12991 1
+ 52 12710
+ 9088 12712
= 12999 1
+ 1 12710
+ 5 12712
= 13002 8
refl 13001
law 13004
subst 13003 12710 12433 12719 13005
+ 1 12712
= 12999 13007
refl 12998
law 13009
subst 13008 52 1 9149 13010
subst 13000 13001 12962 13006 13011
spec 9156 12628 9157
subst 12997 12998 12962 13012 13013
refl 12994
law 13015
subst 12996 12989 12962 13014 13016
+ 1 12991
= 12992 13018
= 12954 1
+ 11205 12751
+ 11205 12753
= 13022 1
+ 51 12751
+ 51 12753
= 13025 233
refl 13024
law 13027
subst 13026 12751 12628 12780 13028
= 13022 12784
refl 13021
law 13031
subst 13030 11205 51 11220 13032
subst 13023 13024 12898 13029 13033
spec 11227 12628 11228
subst 13020 13021 12898 13034 13035
refl 12990
law 13037
subst 13019 12951 12898 13036 13038
subst 12993 12994 12963 13017 13039
spec 9255 12898 12807
subst 12961 12990 12963 13040 13041
subst 12961 12963 12905 12988 13042
refl 12958
law 13044
subst 12960 12952 12905 13043 13045
+ 1 12955
= 12956 13047
refl 12953
law 13049
subst 13048 12951 12898 13036 13050
subst 12957 12958 12906 13046 13051
* 12900 1
+ 55 9253
= 13053 13054
spec 9256 233 9257
spec 13055 12898 13056
subst 12903 12953 12906 13052 13057
subst 12903 12906 12440 12950 13058
* 193 1
s 13060
* 12897 13061
* 12900 12430
= 13063 13053
= 12430 1
+ 12628 51
+ 12632 51
= 13067 1
+ 51 12424
+ 1 13069
spec 10542 12424 10544
+ 12424 51
+ 1 13072
+ 509 51
+ 5 13074
= 13075 8
= 12495 12832
spec 15 12424 1428
spec 13077 51 13078
refl 13073
law 13080
subst 13076 13072 13069 13079 13081
spec 12668 51 12669
subst 13068 13073 13070 13082 13083
subst 13068 13070 12898 13071 13084
s 12628
= 1 13067
+ 12628 0
s 13088
+ 12632 0
s 13090
= 13091 193
add0 12628
law 13093
refl 13089
law 13095
subst 13092 13088 12628 13094 13096
addS 12628 0
law 13098
subst 13068 13089 13086 13097 13099
refl 13066
law 13101
subst 13087 13066 13086 13100 13102
= 12430 193
= 12429 1
* 233 1
* 9252 5
= 13107 1
+ 55 12424
+ 245 509
= 13110 12832
refl 13109
law 13112
subst 13111 55 1 9638 13113
spec 9255 1 12807
subst 13108 13109 12628 13114 13115
= 12429 64
refl 13060
law 13118
subst 13117 193 233 11692 13119
subst 13105 13106 12628 13116 13120
refl 13061
law 13122
subst 13104 13060 12628 13121 13123
subst 13065 13086 13066 13103 13124
subst 13065 13066 12898 13085 13125
refl 13062
law 13127
subst 13064 13061 12898 13126 13128
* 1 12430
= 12431 13130
s 193
= 5967 1
+ 233 51
+ 9252 51
= 13135 1
+ 51 11673
+ 51 11644
= 13138 233
refl 13137
law 13140
subst 13139 11673 233 11675 13141
spec 11079 51 11669
subst 13136 13137 12897 13142 13143
s 233
= 1 13135
+ 233 0
s 13147
+ 9252 0
s 13149
= 13150 193
add0 233
law 13152
refl 13148
law 13154
subst 13151 13147 233 13153 13155
addS 233 0
law 13157
subst 13136 13148 13145 13156 13158
refl 13134
law 13160
subst 13146 13134 13145 13159 13161
= 5967 193
refl 13132
law 13164
subst 13163 193 233 11692 13165
subst 13133 13145 13134 13162 13166
subst 13133 13134 12897 13144 13167
* 13132 13061
refl 13169
law 13170
subst 13131 13132 12897 13168 13171
subst 12432 13062 12899 13129 13172
subst 12432 12899 12440 13059 13173
subst 12432 12440 12443 12896 13174
subst 12427 193 5 12428 13175
mp 12420 12421 13176
intro 13177
mp 12417 1428 13178
intro 13179
gen 13180
mp 196 12410 13181
intro 13182
dne 13183
intro 13184
gen 13185
mp 517 12408 13186
intro 13187
spec 198 1 1428
mp 369 3020 1428
mp 2187 13190 3030
intro 13191
mp 192 13189 13192
intro 13193
gen 13194
mp 508 13188 13195
intro 13196
imp 495 89
all 13198
= 7682 17
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 775 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
* 193 5
spec 485 13210 1428
spec 13209 17 13211
imp 783 89
all 13213
imp 13214 89
spec 13213 1 1428
imp 7689 783
* 546 1
+ 13218 5
= 13219 260
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 5449 13224
imp 13225 89
imp 13226 5458
all 13227
= 488 683
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 270 13233
imp 13234 89
= 683 272
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 270 13240
imp 13241 89
imp 13235 13242
all 13243
all 13244
spec 499 112 1428
spec 13245 17 13246
spec 13228 5 13247
spec 13217 1 13248
mp 495 13249 1428
mp 279 13216 13250
intro 13251
mp 13215 1428 13252
intro 13253
gen 13254
mp 13199 13212 13255
intro 13256
dne 13257
gen 13258
gen 13259
gen 13260
mp 506 13197 13261
intro 13262
mp 494 1428 7828
intro 13264
dne 13265
mp 270 1428 13266
mp 492 1428 1428
intro 13268
intro 13269
mp 494 1428 13270
intro 13271
dne 13272
spec 629 1 1428
= 389 1
= 1 7841
subst 13276 488 127 1428 7852
subst 13275 488 272 7853 13277
mp 273 13274 13278
intro 13279
mp 631 1428 13280
intro 13281
gen 13282
mp 491 13273 13283
intro 13284
dne 13285
mp 276 13267 13286
intro 13287
intro 13288
gen 13289
gen 13290
gen 13291
gen 13292
mp 500 13263 13293
intro 13294
= 474 168
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 472 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 484 13305
all 13306
= 7 168
imp 13308 89
all 13309
imp 13310 89
+ 12411 5
= 13312 0
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13311 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
ind 484
+ 58 0
= 13324 0
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 425 13329
imp 13330 89
spec 13320 0 1428
mp 425 1428 11610
* 193 0
+ 13334 0
= 13335 0
spec 13326 0 1428
* 6 0
+ 13338 0
= 13339 1
mul0 193
law 13341
add0 13334
law 13343
subst 13340 13334 0 13342 13344
mp 13336 13337 13345
intro 13346
mp 13328 13333 13347
intro 13348
mp 13331 13332 13349
intro 13350
mp 13322 13323 13351
+ 730 5
= 13353 304
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 10706 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
mp 478 1428 1428
intro 13364
intro 13365
mp 480 1428 13366
intro 13367
dne 13368
+ 7890 5
= 13370 306
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 10793 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
= 6 304
imp 13381 89
= 5664 306
imp 13383 89
all 13384
imp 13385 89
+ 730 168
= 13387 304
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 13386 13392
imp 13393 89
spec 13378 6 1428
imp 11643 89
= 5669 5
imp 13397 89
all 13398
imp 13399 89
imp 13396 13400
imp 2025 13401
spec 210 6 1428
spec 13402 304 13403
mp 7019 13404 1428
mp 13382 13405 1428
mp 13386 1428 13406
+ 473 6
= 13408 168
spec 13389 1 1428
+ 307 168
= 13411 1
s 474
s 7874
= 13414 193
refl 13413
law 13416
subst 13415 474 17 1428 13417
addS 473 5
law 13419
subst 13412 13413 168 13418 13420
mp 13409 13410 13421
intro 13422
mp 13391 13407 13423
intro 13424
mp 13394 13395 13425
intro 13426
mp 13380 1428 13427
intro 13428
+ 730 0
= 13430 304
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 8611 13435
imp 13436 89
spec 13378 0 1428
spec 425 112 1428
mp 8611 1428 13439
* 304 193
+ 13441 0
= 13442 168
spec 13432 193 1428
+ 8309 0
= 13445 1
+ 473 304
= 8154 1
+ 64 1
+ 64 168
= 13449 13450
= 1 306
= 1 168
refl 6
law 13454
subst 13453 6 304 1428 13455
refl 304
law 13457
subst 13452 304 6 13456 13458
+ 58 6
refl 13460
law 13461
subst 13451 6 304 13459 13462
subst 13448 13408 168 13421 13463
mulS 304 1
law 13465
add0 13441
law 13467
subst 13446 13441 13447 13466 13468
subst 13446 13447 168 13464 13469
mp 13443 13444 13470
intro 13471
mp 13434 13440 13472
intro 13473
mp 13437 13438 13474
intro 13475
mp 13380 1428 13476
intro 13477
mp 13382 13429 13478
intro 13479
dne 13480
mp 13380 1428 13481
intro 13482
gen 13483
mp 477 13369 13484
intro 13485
dne 13486
intro 13487
mp 480 1428 8044
intro 13489
dne 13490
mp 472 13488 13491
mp 13363 1428 13492
intro 13493
gen 13494
mp 483 1428 13495
intro 13496
dne 13497
intro 13498
gen 13499
mp 13307 13352 13500
gen 13501
mp 486 13295 13502
intro 13503
= 8 304
imp 13505 89
all 13506
imp 13507 89
imp 13508 454
imp 369 13509
all 13510
imp 13511 458
imp 13512 89
imp 13513 89
imp 369 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 466 13519
all 13520
imp 1392 454
imp 369 13522
all 13523
imp 13524 200
imp 13525 89
imp 13526 89
imp 369 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
ind 466
= 59 168
imp 13534 89
all 13535
imp 13536 89
imp 1392 13537
imp 369 13538
all 13539
imp 102 89
imp 13540 13541
imp 13542 89
imp 13543 89
imp 425 13544
imp 13545 89
spec 13530 193 1428
spec 181 0 1428
spec 2730 1 2731
spec 2729 0 13549
mp 369 13550 1428
mp 1392 13551 1428
mp 1388 13548 13552
intro 13553
dne 13554
intro 13555
intro 13556
gen 13557
mp 13540 1428 13558
mp 102 13559 7664
intro 13560
mp 13543 13333 13561
intro 13562
mp 13546 13547 13563
intro 13564
mp 13532 13533 13565
= 8 306
imp 13567 89
all 13568
imp 13569 89
imp 13570 454
imp 369 13571
all 13572
imp 794 89
imp 13573 13574
imp 13575 89
imp 13576 89
imp 369 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
* 5 168
= 233 13583
imp 13584 89
all 13585
imp 13586 89
* 17 304
= 59 13588
imp 13589 89
all 13590
imp 13591 89
imp 13508 13592
imp 369 13593
all 13594
= 113 13583
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13595 13600
imp 13601 89
imp 13602 89
imp 13587 13603
imp 13604 89
spec 13580 12874 1428
= 233 168
imp 13607 89
all 13608
imp 13609 89
spec 432 6 3168
mp 369 13611 1428
spec 425 5 1428
mp 13610 13612 13613
mp 13587 1428 13614
imp 13453 89
= 70 112
imp 13617 89
all 13618
imp 13619 89
= 70 148
imp 13621 89
all 13622
imp 13623 89
imp 13620 13624
spec 446 1 1428
spec 445 5 13626
spec 13625 168 13627
imp 533 581
imp 369 13629
spec 13630 1 1428
mp 369 13631 1428
spec 448 17 10913
spec 209 168 10911
mp 13508 13634 1428
mp 13616 13635 1428
mp 472 13633 13636
mp 337 13632 13637
mp 454 13628 13638
mp 13592 1428 13639
intro 13640
= 64 13583
spec 13590 5 1428
= 5315 13588
subst 2219 1 168 1428 2290
* 1 304
= 473 13646
spec 66 168 1428
spec 13647 5 13648
subst 13644 168 1 13645 13649
mp 13642 13643 13650
intro 13651
mp 13592 1428 13652
intro 13653
mp 13616 13641 13654
intro 13655
dne 13656
intro 13657
intro 13658
gen 13659
mp 13595 1428 13660
= 8 13583
imp 13662 89
all 13663
imp 13664 89
spec 6808 1 6809
spec 8552 12874 13666
mp 121 13667 1428
spec 375 1 1428
spec 374 6 13669
mp 13610 13670 13613
mp 13665 13668 13671
mp 13599 13661 13672
intro 13673
mp 13602 13615 13674
intro 13675
mp 13605 13606 13676
intro 13677
intro 13678
mp 121 1428 1428
intro 13680
intro 13681
mp 459 1428 13682
intro 13683
dne 13684
mp 121 13679 13685
intro 13686
mp 457 1428 1428
intro 13688
intro 13689
mp 459 1428 13690
intro 13691
dne 13692
mp 457 13687 13693
intro 13694
mp 460 1428 1428
intro 13696
intro 13697
mp 462 1428 13698
intro 13699
dne 13700
mp 460 13695 13701
intro 13702
mp 462 1428 6976
intro 13704
dne 13705
mp 369 13703 13706
intro 13707
mp 463 13708 1428
mp 13582 1428 13709
intro 13710
gen 13711
mp 465 1428 13712
intro 13713
dne 13714
intro 13715
gen 13716
mp 13521 13566 13717
gen 13718
mp 468 13504 13719
intro 13720
+ 4079 1
= 13722 11644
imp 13723 89
all 13724
imp 13725 89
= 4134 18
imp 13727 89
all 13728
imp 13729 89
imp 13730 8550
all 13731
spec 166 5 1428
spec 13732 1 13733
spec 164 51 13734
= 169 11644
imp 13736 89
all 13737
imp 13738 89
= 13722 168
imp 13740 89
all 13741
imp 13742 89
+ 4084 1
= 13744 304
imp 13745 89
all 13746
imp 13747 89
= 13744 5
imp 13749 89
all 13750
imp 13751 89
imp 2025 13752
imp 13748 13753
+ 4121 1
= 13755 17
imp 13756 89
all 13757
imp 13758 89
= 13755 5
imp 13760 89
all 13761
imp 13762 89
imp 108 13763
imp 13759 13764
all 13765
spec 125 11644 1428
spec 13766 6 13767
spec 13754 11673 13768
= 11644 6
imp 11647 13752
spec 110 11644 1428
spec 13771 6 13772
subst 13453 6 9252 11662 13455
subst 11647 9252 6 13774 11645
mp 13770 13773 13775
mp 13743 13769 13776
= 7 11644
imp 13778 89
all 13779
imp 13780 89
= 305 168
imp 13782 89
all 13783
imp 13784 89
imp 186 2025
imp 13785 13786
spec 4908 193 4909
spec 13787 11673 13788
mp 173 13789 1428
= 193 11673
imp 11672 186
spec 110 193 1428
spec 13792 11673 13793
subst 11676 11673 233 11675 11690
subst 11672 233 11673 13795 11692
mp 13791 13794 13796
mp 13781 13790 13797
mp 13739 13777 13798
mp 13726 13735 13799
intro 13800
gen 13801
gen 13802
mp 450 13721 13803
intro 13804
= 3204 518
imp 13806 89
all 13807
imp 13808 89
* 112 64
= 13810 69
spec 13807 64 1428
* 127 9730
= 13813 1
* 435 5
* 3279 17
= 13816 5315
refl 13815
law 13818
subst 13817 435 17 1428 13819
= 1 13816
spec 3995 5 4002
subst 13821 13815 13810 13822 13819
subst 13814 13815 69 13820 13823
mp 13811 13812 13824
intro 13825
mp 13809 1428 13826
intro 13827
gen 13828
mp 438 1428 13829
intro 13830
dne 13831
intro 13832
gen 13833
gen 13834
gen 13835
mp 447 13805 13836
intro 13837
+ 11205 1
= 13839 69
imp 13840 89
all 13841
imp 13842 89
= 233 11205
imp 13844 89
all 13845
imp 13846 89
= 13839 5
imp 13848 89
all 13849
imp 13850 89
imp 13851 369
imp 13847 13852
spec 2730 11205 2731
spec 13853 59 13854
= 51 11205
= 51 1
imp 13857 369
spec 110 51 1428
spec 13858 11205 13859
= 1 11205
refl 11205
law 13862
subst 13861 11205 51 11220 13863
mp 13856 13860 13864
mp 13847 13855 13865
= 13839 148
imp 13867 89
all 13868
imp 13869 89
imp 369 13870
imp 658 13871
= 8622 3279
imp 13873 89
all 13874
imp 13875 89
imp 108 13876
imp 529 13877
all 13878
spec 8637 5 8638
spec 13879 51 13880
spec 13872 1 13881
mp 237 13882 1428
mp 369 13883 1428
mp 13843 13866 13884
intro 13885
intro 13886
gen 13887
gen 13888
mp 434 13838 13889
intro 13890
imp 97 425
spec 175 0 1428
spec 13892 1 13893
mp 97 13894 10688
gen 13895
mp 426 13891 13896
intro 13897
= 51 252
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 250 13903
imp 13904 89
= 51 272
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 270 13910
imp 13911 89
s 338
+ 13913 1
= 13914 286
imp 13915 89
all 13916
imp 13917 89
+ 291 338
= 51 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13918 13924
imp 13925 89
imp 13912 13926
imp 388 13927
all 13928
all 13929
imp 13905 89
imp 13930 13931
imp 13932 89
imp 13933 89
imp 13905 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
spec 418 51 1428
s 11205
= 228 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 51
= 51 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
* 168 51
s 13955
= 7 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 5
= 51 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
s 1393
+ 13970 1
* 284 51
s 13972
= 13971 13973
imp 13974 89
all 13975
imp 13976 89
* 1 13973
+ 13978 1393
= 51 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13977 13984
imp 13985 89
imp 13969 13986
imp 388 13987
all 13988
all 13989
imp 13954 89
imp 13990 13991
imp 13992 89
imp 13993 89
imp 13954 13994
imp 13995 89
spec 13937 51 1428
+ 227 0
= 13998 13941
spec 13943 0 1428
= 13998 1
+ 51 51
= 1 13941
= 13941 1
= 1 14002
= 14002 1
+ 51 0
s 14007
= 14008 193
add0 51
law 14010
refl 14008
law 14012
subst 14009 14007 51 14011 14013
addS 51 0
law 14015
subst 14006 14008 227 14014 14016
refl 14002
law 14018
subst 14005 14002 227 14017 14019
= 13941 193
refl 13941
law 14022
subst 14021 11205 51 11220 14023
subst 14004 227 14002 14020 14024
subst 14003 13941 14002 14025 14023
+ 14002 0
add0 14002
law 14028
= 13998 11678
refl 13998
law 14031
subst 14030 227 14002 14020 14032
subst 14001 14027 14002 14029 14033
subst 14001 14002 13941 14026 14034
mp 13999 14000 14035
intro 14036
mp 13945 1428 14037
* 0 13941
+ 14039 51
= 51 14040
spec 13949 0 1428
= 1 14040
= 14040 1
+ 0 51
spec 3 51 1428
= 14040 11673
= 14039 1
* 0 14002
spec 49 14002 1428
= 14039 48
refl 14039
law 14052
subst 14051 13941 14002 14025 14053
subst 14048 14049 0 14050 14054
refl 14040
law 14056
subst 14047 14039 0 14055 14057
subst 14044 14045 51 14046 14058
subst 14043 14040 51 14059 14057
mp 14041 14042 14060
intro 14061
mp 13951 14038 14062
intro 14063
mp 13954 1428 14064
mp 13990 1428 7075
mp 13954 14066 14064
intro 14067
mp 13993 14065 14068
intro 14069
mp 13996 13997 14070
intro 14071
mp 13939 13940 14072
intro 14073
gen 14074
mp 421 13898 14075
intro 14076
+ 148 1
= 14078 17
imp 14079 89
all 14080
imp 14081 89
= 113 148
imp 14083 89
all 14084
imp 14085 89
= 128 146
imp 14087 89
all 14088
imp 14089 89
= 147 5
imp 14091 89
all 14092
imp 14093 89
imp 14094 794
imp 14090 14095
spec 6808 70 6809
spec 14096 5 14097
= 128 3279
imp 14099 89
all 14100
imp 14101 89
imp 369 14102
spec 375 17 1428
spec 14103 1 14104
spec 2190 1 2191
mp 97 14106 10688
subst 191 0 1 1428 2196
mp 191 1428 14108
intro 14109
mp 2188 14107 14110
mp 369 14105 14111
mp 14086 14098 14112
= 148 1
imp 14114 14094
spec 110 70 1428
spec 14115 5 14116
mp 377 14117 1428
mp 14082 14113 14118
intro 14119
* 17 0
mul0 17
law 14122
= 148 435
refl 70
law 14125
subst 14124 1 0 1428 14126
subst 14114 14121 0 14123 14127
= 1 148
subst 14129 70 5 1428 14126
subst 1434 70 0 14128 14130
mp 243 1428 14131
intro 14132
mp 192 14120 14133
mp 117 1428 14134
intro 14135
gen 14136
mp 379 1428 14137
intro 14138
dne 14139
intro 14140
intro 14141
gen 14142
gen 14143
mp 384 14077 14144
intro 14145
+ 9091 1
= 14147 69
imp 14148 89
all 14149
imp 14150 89
= 25 9091
imp 14152 89
all 14153
imp 14154 89
= 113 9911
imp 14156 89
all 14157
imp 14158 89
+ 9911 1
= 14160 5
imp 14161 89
all 14162
imp 14163 89
imp 14164 121
imp 14159 14165
spec 8553 9088 8554
spec 14166 59 14167
= 5 9088
imp 1434 121
spec 110 5 1428
spec 14170 9088 14171
= 1 9091
refl 9088
law 14174
subst 14173 9088 5 3793 14175
mp 14169 14172 14176
mp 14155 14168 14177
= 14160 148
imp 14179 89
all 14180
imp 14181 89
imp 369 14182
imp 10728 14183
= 147 3279
imp 14185 89
all 14186
imp 14187 89
imp 108 14188
imp 8603 14189
all 14190
= 1277 112
imp 14192 89
all 14193
imp 14194 89
* 389 17
+ 14196 1
= 14197 148
imp 14198 89
all 14199
imp 14200 89
imp 108 14201
imp 14195 14202
all 14203
all 14204
spec 157 5 1428
spec 14205 5 14206
spec 14191 51 14207
spec 14184 1 14208
mp 7011 14209 7013
mp 369 14210 1428
mp 14151 14178 14211
intro 14212
gen 14213
gen 14214
mp 376 14146 14215
intro 14216
mp 356 1428 1428
intro 14218
intro 14219
mp 358 1428 14220
intro 14221
dne 14222
mp 353 1428 1428
intro 14224
intro 14225
mp 355 14223 14226
intro 14227
dne 14228
mp 232 14229 1428
mp 237 14230 1428
intro 14231
intro 14232
intro 14233
gen 14234
gen 14235
gen 14236
mp 365 14217 14237
intro 14238
mp 186 1428 8390
intro 14240
dne 14241
intro 14242
gen 14243
gen 14244
mp 226 14239 14245
intro 14246
imp 2219 89
spec 209 5 10911
imp 458 337
spec 206 5 1428
spec 14250 1 14251
mp 200 14252 1428
mp 204 14249 14253
spec 14170 1 14171
subst 2219 1 5 1428 2290
mp 104 14255 14256
mp 108 1428 14257
intro 14258
mp 14248 14254 14259
intro 14260
gen 14261
gen 14262
mp 222 14247 14263
intro 14264
spec 4908 1 4909
spec 10682 5 14266
spec 5948 1 5949
mp 108 14268 1428
mp 187 14269 1428
mp 186 14267 14270
mp 204 14271 1428
mp 7056 7057 14272
intro 14273
dne 14274
intro 14275
intro 14276
gen 14277
gen 14278
mp 215 14265 14279
intro 14280
mp 192 13189 1428
spec 2079 1 1428
+ 306 5
= 14284 1
= 1 133
refl 135
law 14287
subst 14286 135 17 1428 14288
subst 4586 17 135 14289 4594
= 14284 128
+ 51 4080
+ 112 193
+ 127 6
= 1 14294
= 14294 1
+ 127 9252
= 14297 1
+ 51 4133
= 14299 233
spec 9482 1 9483
refl 4112
law 14302
subst 14300 113 4080 14301 14303
+ 127 233
+ 51 128
= 14305 14306
spec 9494 51 9495
spec 14307 1 14308
subst 14298 4112 14292 14304 14309
= 14294 128
refl 14293
law 14312
subst 14311 193 233 11692 14313
subst 14296 4111 14292 14310 14314
subst 14295 14293 14292 14315 14313
+ 4053 1
+ 4109 5
= 14318 1
+ 4109 1
= 14320 14306
spec 11080 112 11081
spec 14321 1 14322
subst 14319 4112 14292 14304 14323
= 14284 13
refl 305
law 14326
subst 14325 304 4053 10085 14327
subst 14285 14317 14292 14324 14328
subst 14285 14292 14293 14316 14329
subst 14291 193 5 12428 14330
subst 14285 135 17 14290 14331
mp 1356 14283 14332
intro 14333
mp 2081 1428 14334
intro 14335
gen 14336
mp 196 14282 14337
intro 14338
dne 14339
mp 1359 1428 14340
intro 14341
= 112 113
subst 14343 0 1 3030 3832
subst 5191 25 5 1428 14344
mp 37 1428 14345
intro 14346
dne 14347
mp 1359 1428 14348
intro 14349
mp 192 14342 14350
intro 14351
dne 14352
mp 1359 1428 14353
intro 14354
gen 14355
mp 107 1428 14356
intro 14357
dne 14358
intro 14359
intro 14360
gen 14361
gen 14362
mp 211 14281 14363
intro 14364
= 8 168
imp 14366 89
all 14367
imp 14368 89
imp 223 14369
all 14370
imp 206 14371
all 14372
imp 97 89
imp 14374 1392
all 14375
ind 206
mp 97 1428 10688
intro 14378
dne 14379
intro 14380
gen 14381
mp 14376 14377 14382
= 25 304
imp 14384 89
all 14385
imp 14386 89
spec 175 1 1428
spec 174 17 14388
imp 13574 533
spec 14390 1 1428
= 722 6
imp 14392 89
all 14393
imp 14394 89
imp 794 14395
spec 175 17 1428
spec 14396 1 14397
mp 121 14398 1428
subst 1363 193 5 12428 14399
mp 1359 1428 14400
intro 14401
mp 458 14391 14402
mp 337 14389 14403
subst 13570 193 5 12428 14404
mp 14387 1428 14405
intro 14406
gen 14407
mp 196 14282 14408
intro 14409
dne 14410
mp 14369 1428 14411
intro 14412
spec 97 6 1428
subst 13508 0 1 3030 14414
mp 14369 1428 14415
intro 14416
mp 192 14413 14417
intro 14418
dne 14419
intro 14420
gen 14421
intro 14422
gen 14423
mp 14373 14383 14424
mp 207 14365 14425
intro 14426
= 193 0
imp 14428 89
= 6 193
imp 14430 89
all 14431
imp 14432 89
imp 14429 14433
imp 198 14434
all 14435
imp 1379 89
= 0 193
imp 14438 89
all 14439
imp 14440 89
imp 14437 14441
ind 198
mp 1379 1428 2196
intro 14444
dne 14445
intro 14446
mp 14442 14443 14447
= 193 193
spec 14431 1 1428
refl 193
law 14451
mp 14449 14450 14452
intro 14453
intro 14454
intro 14455
gen 14456
mp 14436 14448 14457
mp 199 14427 14458
intro 14459
mp 186 14267 1428
spec 110 1 1428
spec 109 5 14462
subst 3158 5 1 1428 3166
mp 2219 14463 14464
mp 204 14461 14465
mp 7056 7057 14466
intro 14467
intro 14468
gen 14469
gen 14470
mp 190 14460 14471
intro 14472
nz 1
law 14474
+ 5 193
= 14476 11648
+ 1 6
= 14478 11678
= 6 0
imp 14479 14480
+ 1 168
= 14482 13
= 168 5
imp 14483 14484
all 14485
spec 46 193 1428
spec 14486 0 14487
spec 14481 5 14488
+ 17 6
= 14490 1
= 1 3825
refl 11648
law 14493
subst 14492 11648 5 11652 14494
subst 11628 5 11648 14495 1428
+ 17 9252
= 14497 1
+ 17 233
= 14499 11637
spec 9336 51 9337
spec 14500 1 14501
subst 14498 10541 11625 11635 14502
= 14490 25
refl 14476
law 14505
subst 14504 193 233 11692 14506
subst 14491 10540 11625 14503 14507
subst 14491 11625 7 11667 14508
subst 14491 7 11648 14496 14509
mp 14477 14489 14510
mp 14428 14475 14511
mp 89 1428 14512
intro 14513
gen 14514
mp 179 1428 14515
intro 14516
dne 14517
intro 14518
gen 14519
mp 182 14473 14520
intro 14521
spec 13783 1 1428
+ 304 5
= 14524 193
= 1 135
refl 25
law 14527
subst 14526 25 5 1428 14528
subst 3158 5 25 14529 3166
= 14524 1
+ 51 42
s 25
s 135
= 1 14534
= 14534 1
+ 42 51
+ 5 112
+ 14538 51
= 14539 1
+ 1 4051
spec 10542 17 10544
+ 1 4079
+ 5 4084
= 14544 8
refl 14543
law 14546
subst 14545 4079 4051 4083 14547
+ 14538 1
= 14549 9334
spec 22 17 9037
spec 14550 51 14551
subst 14540 14543 14541 14548 14552
subst 14540 14541 14532 14542 14553
s 42
= 1 14539
+ 42 0
s 14557
+ 14538 0
s 14559
= 14560 193
add0 42
law 14562
refl 14558
law 14564
subst 14561 14557 42 14563 14565
addS 42 0
law 14567
subst 14540 14558 14555 14566 14568
refl 14537
law 14570
subst 14556 14537 14555 14569 14571
= 14534 193
spec 4081 1 4082
refl 14533
law 14575
subst 14573 25 42 14574 14576
subst 14536 14555 14537 14572 14577
subst 14536 14537 14532 14554 14578
subst 14535 14533 14532 14579 14576
+ 4053 5
= 14581 1
+ 51 135
= 14583 233
refl 11637
law 14585
subst 14584 25 42 14574 14586
= 14317 4112
spec 11080 17 11081
spec 14588 1 14589
subst 14582 11637 14532 14587 14590
= 14524 13
refl 169
law 14593
subst 14592 168 4051 4099 14594
subst 14531 11636 14532 14591 14595
subst 14531 14532 14533 14580 14596
subst 14525 25 5 14530 14597
mp 170 14523 14598
intro 14599
mp 13785 1428 14600
intro 14601
gen 14602
mp 107 1428 14603
intro 14604
dne 14605
intro 14606
gen 14607
gen 14608
mp 176 14522 14609
intro 14610
spec 130 1 1428
+ 113 5
= 14613 18
= 4134 113
= 4133 112
imp 14615 14616
= 6499 8
= 6498 5
imp 14618 14619
all 14620
spec 40 113 1428
spec 14621 17 14622
spec 14617 5 14623
+ 4133 17
= 14625 1
+ 1 14538
+ 133 5
= 1 14628
= 14628 1
+ 4046 5
= 14631 1
+ 5 4080
spec 32 112 9352
+ 17 4133
= 14635 25
refl 9334
law 14637
subst 14636 113 4080 14301 14638
+ 4046 1
+ 17 128
= 14640 14641
spec 8995 112 8996
spec 14642 1 14643
subst 14632 9334 14633 14639 14644
subst 14632 14633 14627 14634 14645
= 14628 13
spec 9482 5 9483
refl 159
law 14649
subst 14647 135 14538 14648 14650
subst 14630 14549 14627 14646 14651
subst 14629 159 14627 14652 14650
+ 4080 5
+ 5 127
+ 14655 17
= 14656 1
+ 1 135
+ 5 133
= 14659 8
refl 14658
law 14661
subst 14660 135 14538 14648 14662
+ 14655 1
= 14664 4115
spec 22 112 9037
spec 14665 5 14666
subst 14657 14658 14627 14663 14667
= 14625 42
refl 14613
law 14670
subst 14669 113 4080 14301 14671
subst 14626 14654 14627 14668 14672
subst 14626 14627 159 14653 14673
subst 14626 159 18 1428 14674
mp 14614 14624 14675
mp 114 14612 14676
intro 14677
mp 132 1428 14678
intro 14679
gen 14680
mp 162 1428 14681
intro 14682
dne 14683
intro 14684
gen 14685
gen 14686
gen 14687
mp 167 14611 14688
intro 14689
+ 1160 1
= 14691 146
imp 14692 89
all 14693
imp 14694 89
+ 3897 1
= 14696 1160
imp 14697 89
all 14698
imp 14699 89
+ 1393 3204
+ 1160 14701
= 14702 146
spec 14698 14701 1428
+ 5484 64
+ 3897 14705
= 14706 1080
= 1 8883
refl 640
law 14709
subst 14708 640 127 1428 14710
subst 7843 127 640 14711 7845
* 8883 5
+ 5484 14713
+ 3897 14714
* 8883 1
= 14715 14716
= 1 4133
refl 113
law 14719
subst 14718 113 17 1428 14720
subst 4586 17 113 14721 4594
= 14715 1
+ 1393 935
+ 2463 14724
+ 64 14725
* 640 113
* 8883 4133
= 1 14728
= 14728 1
+ 5 389
* 14731 4080
+ 17 260
* 14733 14655
= 14734 1
+ 64 1393
+ 2463 935
+ 14736 14737
+ 9730 5484
+ 975 5392
+ 14739 14740
= 14741 1
+ 1393 14737
+ 64 14743
+ 5484 14740
+ 9730 14745
= 14746 9748
+ 5484 2439
+ 975 11065
= 14748 14749
spec 12099 2463 12100
spec 14750 935 14751
refl 14744
law 14753
subst 14747 14743 14725 14752 14754
+ 14739 1
+ 9730 11065
= 14756 14757
spec 9858 1393 9859
spec 14758 14737 14759
subst 14742 14744 14726 14755 14760
* 5 4080
* 389 4080
+ 14762 14763
* 17 14655
* 260 14655
+ 14765 14766
= 14767 1
+ 14736 14763
+ 14739 14766
= 14770 14756
= 14766 1
+ 3209 1160
+ 9559 3897
= 14774 1
+ 2463 1160
+ 975 3897
= 14777 2439
spec 9566 112 9567
refl 14776
law 14780
subst 14778 1160 935 14779 14781
+ 1 3897
= 14774 14783
refl 14773
law 14785
subst 14784 3209 2463 9568 14786
subst 14775 14776 14737 14782 14787
* 260 8
+ 9559 9565
= 14789 14790
* 683 8
* 683 5
+ 14793 12243
= 14792 14794
all 14795
spec 74 389 1428
spec 14796 1 14797
spec 14791 112 14798
subst 14772 14773 14737 14788 14799
refl 14769
law 14801
subst 14771 14763 14737 14800 14802
+ 1 14766
= 14767 14804
= 14765 1
+ 59 1393
+ 69 5484
= 14808 11936
refl 14807
law 14810
subst 14809 59 64 11125 14811
spec 9105 1 9106
spec 72 112 14813
subst 14806 14807 14736 14812 14814
refl 14764
law 14816
subst 14805 14762 14736 14815 14817
subst 14768 14769 14738 14803 14818
* 14733 1
+ 70 9565
= 14820 14821
* 135 1
+ 435 59
= 14823 14824
all 14825
spec 80 5 1428
spec 14826 389 14827
spec 14822 4080 14828
subst 14735 14764 14738 14819 14829
subst 14735 14738 14726 14761 14830
* 14731 113
* 14733 4133
= 14833 14820
refl 14832
law 14835
subst 14834 113 4080 14301 14836
* 1 4133
= 14728 14838
spec 9197 5 9198
refl 14727
law 14841
subst 14839 640 14731 14840 14842
subst 14730 14832 14732 14837 14843
subst 14730 14732 14726 14831 14844
subst 14729 14727 14726 14845 14842
+ 2463 1393
+ 64 14847
+ 935 14848
+ 975 5484
+ 9730 14850
+ 5392 14851
= 14852 1
+ 935 14847
+ 64 14854
+ 5392 14850
+ 9730 14856
= 14857 9748
= 14856 1
+ 935 1393
+ 2463 14860
+ 5392 5484
+ 975 14862
= 14863 2439
+ 5392 1
+ 1 5392
= 14865 14866
spec 15 935 1428
spec 14867 1393 14868
refl 14861
law 14870
subst 14864 14860 14724 14869 14871
+ 5392 2439
+ 975 14865
= 14873 14874
+ 5419 8
+ 5419 1
+ 5 14877
= 14876 14878
all 14879
spec 34 935 1428
spec 14880 2463 14881
spec 14875 1393 14882
subst 14859 14861 14725 14872 14883
refl 14855
law 14885
subst 14858 14854 14725 14884 14886
+ 5392 9748
+ 9730 14865
= 14888 14889
spec 14880 64 14881
spec 14890 14847 14891
subst 14853 14855 14726 14887 14892
* 640 1
+ 1393 14894
+ 935 14895
+ 5392 14714
= 14897 14865
= 14714 1
+ 64 2463
+ 1393 14900
+ 9730 975
+ 5484 14902
= 14903 1
+ 1393 2463
+ 64 14905
+ 5484 975
+ 9730 14907
= 14908 9748
spec 11937 2463 11938
refl 14906
law 14911
subst 14909 14905 14847 14910 14912
+ 5484 9748
= 14914 14757
spec 12099 64 12100
spec 14915 2463 14916
subst 14904 14906 14848 14913 14917
= 14714 11065
= 14713 1
* 14731 1
* 14733 5
= 14922 1
+ 59 3209
+ 69 9559
= 14925 1
+ 64 3209
+ 9730 9559
= 14928 9748
refl 14927
law 14930
subst 14929 3209 2463 9568 14931
= 14925 9572
refl 14924
law 14934
subst 14933 59 64 11125 14935
subst 14926 14927 14900 14932 14936
spec 14822 1 14828
subst 14923 14924 14900 14937 14938
= 14713 64
refl 14894
law 14941
subst 14940 640 14731 14840 14942
subst 14920 14921 14900 14939 14943
refl 14895
law 14945
subst 14919 14894 14900 14944 14946
subst 14899 14901 14848 14918 14947
refl 14896
law 14949
subst 14898 14895 14848 14948 14950
+ 1 14714
= 14715 14952
+ 1160 14895
refl 14954
law 14955
subst 14953 1160 935 14779 14956
subst 14723 14896 14849 14951 14957
subst 14723 14849 14726 14893 14958
subst 14723 14726 14727 14846 14959
subst 14717 113 17 14722 14960
subst 14707 640 127 14712 14961
mp 14703 14704 14962
intro 14963
mp 14700 1428 14964
intro 14965
gen 14966
mp 116 1428 14967
intro 14968
dne 14969
mp 14695 1428 14970
intro 14971
gen 14972
mp 131 1428 14973
intro 14974
dne 14975
intro 14976
intro 14977
gen 14978
gen 14979
gen 14980
gen 14981
mp 158 14690 14982
intro 14983
+ 4043 1
= 14985 133
imp 14986 89
all 14987
imp 14988 89
+ 1163 1
= 14990 4043
imp 14991 89
all 14992
imp 14993 89
+ 4043 8
= 14995 133
spec 14992 8 1428
+ 1163 18
= 14998 4080
+ 8883 1
= 14998 15000
= 14998 1
+ 5 4106
+ 1 15003
+ 640 113
+ 8883 4133
= 1 15006
= 15006 1
+ 14731 4080
+ 14733 14655
= 15010 1
+ 1 4106
+ 5 15012
spec 32 4106 9352
+ 389 4080
+ 5 15015
+ 260 14655
+ 17 15017
= 15018 25
= 15017 1
+ 1 4043
+ 5 1163
= 15022 8
spec 9197 112 9198
refl 15021
law 15025
subst 15023 4043 4106 15024 15026
+ 683 8
+ 5 1687
= 15028 15029
all 15030
spec 34 389 1428
spec 15031 1 15032
spec 4071 112 15033
subst 15020 15021 15012 15027 15034
refl 15016
law 15036
subst 15019 15015 15012 15035 15037
+ 14733 1
+ 17 1501
= 15039 15040
spec 8995 389 8996
spec 15041 4080 15042
subst 15011 15016 15013 15038 15043
subst 15011 15013 15004 15014 15044
+ 14731 113
+ 14733 4133
= 15047 15039
refl 15046
law 15049
subst 15048 113 4080 14301 15050
+ 1 4133
= 15006 15052
refl 15005
law 15054
subst 15053 640 14731 14840 15055
subst 15008 15046 15009 15051 15056
subst 15008 15009 15004 15045 15057
subst 15007 15005 15004 15058 15055
+ 4106 13
+ 127 260
+ 15061 9046
= 15062 1
+ 1 14731
+ 112 15064
+ 5 14733
+ 127 15066
= 15067 1
+ 112 14731
+ 1 15069
+ 127 14733
+ 5 15071
= 15072 8
+ 127 25
= 15074 14641
spec 9494 5 9495
spec 15075 389 15076
refl 15070
law 15078
subst 15073 15069 15003 15077 15079
spec 4116 14731 9502
subst 15068 15070 15004 15080 15081
+ 389 13
+ 112 15083
+ 260 9046
+ 127 15085
= 15086 128
= 15085 1
+ 1 640
+ 5 8883
= 15090 8
refl 15089
law 15092
subst 15091 640 14731 14840 15093
spec 4071 5 15033
subst 15088 15089 15064 15094 15095
refl 15084
law 15097
subst 15087 15083 15064 15096 15098
+ 15061 1
+ 127 1501
= 15100 15101
+ 640 1
= 15103 9491
all 15104
spec 23 112 1428
spec 15105 389 15106
spec 15102 13 15107
subst 15063 15084 15065 15099 15108
subst 15063 15065 15004 15082 15109
+ 4106 8
+ 15061 18
= 15112 15100
refl 15111
law 15114
subst 15113 8 13 9294 15115
+ 1 18
= 14998 15117
refl 14995
law 15119
subst 15118 4043 4106 15024 15120
subst 15002 15111 15060 15116 15121
subst 15002 15060 15004 15110 15122
subst 15002 15004 15005 15059 15123
subst 15001 113 17 14722 15124
subst 14999 640 127 14712 15125
mp 14996 14997 15126
intro 15127
mp 14994 1428 15128
intro 15129
gen 15130
mp 116 1428 15131
intro 15132
dne 15133
mp 14989 1428 15134
intro 15135
gen 15136
mp 131 1428 15137
intro 15138
dne 15139
intro 15140
intro 15141
gen 15142
gen 15143
gen 15144
gen 15145
mp 145 14984 15146
intro 15147
= 4114 17
spec 14193 8 1428
+ 389 18
= 15151 1
= 15151 13
= 1 6498
subst 15154 4133 112 1428 6628
refl 112
law 15156
subst 10871 112 4133 15155 15157
+ 1 14655
+ 6498 5
= 1 15160
= 15160 1
+ 6812 5
= 15163 1
+ 5 7876
spec 32 127 9352
+ 17 640
= 15167 25
spec 4060 1 4061
refl 4115
law 15170
subst 15168 128 7876 15169 15171
+ 6812 1
+ 17 1277
= 15173 15174
spec 8995 127 8996
spec 15175 1 15176
subst 15164 4115 15165 15172 15177
subst 15164 15165 15159 15166 15178
= 15160 13
spec 4060 5 4061
refl 4134
law 15182
subst 15180 4133 14655 15181 15183
subst 15162 14664 15159 15179 15184
subst 15161 4134 15159 15185 15183
+ 127 13
+ 389 9046
= 15188 1
+ 5 6498
= 15190 8
refl 15052
law 15192
subst 15191 4133 14655 15181 15193
spec 4072 1 4073
spec 9493 5 15195
subst 15189 15052 15159 15194 15196
= 15151 1277
refl 4114
law 15199
subst 15198 8 13 9294 15200
subst 15152 15187 15159 15197 15201
subst 15152 15159 4134 15186 15202
subst 15153 4133 112 15158 15203
subst 15152 113 17 14722 15204
mp 15149 15150 15205
intro 15206
mp 14195 1428 15207
intro 15208
gen 15209
mp 116 1428 15210
intro 15211
dne 15212
mp 8550 1428 15213
intro 15214
gen 15215
mp 116 1428 15216
intro 15217
dne 15218
intro 15219
intro 15220
gen 15221
gen 15222
gen 15223
mp 126 15148 15224
intro 15225
= 11648 1
spec 106 0 1428
= 3825 1
subst 15229 5 1 1428 11652
mp 15227 15228 15230
intro 15231
intro 15232
gen 15233
gen 15234
mp 111 15226 15235
intro 15236
= 11673 193
spec 100 51 1428
= 1 6
subst 15240 193 233 11692 14452
subst 11677 233 193 15241 11675
mp 15238 15239 15242
intro 15243
gen 15244
mp 103 15237 15245
intro 15246
spec 95 1 1428
spec 3 1 1428
mp 3 15248 15249
intro 15250
gen 15251
mp 98 15247 15252
intro 15253
= 11678 1
spec 90 0 1428
mp 15255 15256 11682
intro 15257
gen 15258
mp 93 15254 15259
intro 15260
* 69 193
* 5 193
* 17 15263
= 15262 15264
imp 84 15265
all 15266
* 59 0
* 1 0
* 5 15269
= 15268 15270
ind 84
* 69 0
= 15273 1
* 5 0
= 14121 70
= 1 15275
mul0 1
law 15278
refl 15269
law 15280
subst 15277 15269 0 15279 15281
refl 15275
law 15283
subst 15276 0 15269 15282 15284
= 1 14121
mul0 5
law 15287
subst 15286 15275 0 15288 15284
subst 2187 15275 15270 15285 15289
mul0 59
law 15291
subst 15274 0 15270 15290 15292
mp 15271 15272 15293
* 518 6
= 15295 1
+ 82 69
* 518 5
+ 15298 518
= 15299 1
+ 83 69
+ 12350 518
= 15302 1
+ 59 5
* 17 15304
+ 69 17
* 112 15306
= 15307 435
* 17 6
= 1 15309
mulS 5 1
law 15311
refl 15263
law 15313
subst 15310 15263 15304 15312 15314
refl 15305
law 15316
subst 15308 15304 15263 15315 15317
= 1 15307
+ 69 1
* 112 15320
+ 12350 435
= 15321 15322
spec 9924 59 9925
spec 15323 5 15324
subst 15319 15305 15301 15325 15317
subst 15303 15305 15264 15318 15326
= 15299 11430
refl 15297
law 15329
subst 15328 82 83 1428 15330
subst 15300 15301 15264 15327 15331
mulS 69 1
law 15333
subst 15296 15297 15264 15332 15334
intro 15335
gen 15336
mp 15267 15294 15337
gen 15338
gen 15339
mp 87 15261 15340
intro 15341
+ 112 17
* 15343 5
= 15344 1
* 1 18
* 5 15343
= 15347 1
+ 5315 64
+ 1393 9730
= 15350 1
+ 70 64
+ 148 9730
= 15353 14078
spec 66 1 1428
spec 65 5 15355
refl 15352
law 15357
subst 15354 64 59 15356 15358
+ 1 9730
= 15350 15360
spec 65 17 15355
refl 15349
law 15363
subst 15361 5315 70 15362 15364
subst 15351 15352 77 15359 15365
* 5 113
+ 1393 59
= 15367 15368
spec 73 17 9141
spec 15369 5 15370
subst 15348 15349 77 15366 15371
* 15343 1
* 1 15343
= 15373 15374
spec 66 18 1428
spec 15375 1 15376
subst 15345 15346 77 15372 15377
gen 15378
gen 15379
gen 15380
mp 81 15342 15381
intro 15382
* 17 14476
* 17 193
+ 69 15385
= 15384 15386
imp 72 15387
all 15388
* 5 11678
+ 59 15275
= 15390 15391
ind 72
* 17 11648
= 15394 1
= 69 1
+ 59 0
+ 69 0
= 15398 15320
refl 15397
law 15400
subst 15399 0 15275 15289 15401
= 1 15398
add0 59
law 15404
subst 15403 15397 59 15405 15401
subst 15396 15397 15391 15402 15406
= 15394 70
refl 15390
law 15409
subst 15408 11678 1 11682 15410
subst 15395 59 15391 15407 15411
mp 15392 15393 15412
* 112 14490
= 15414 1
* 17 9
s 18
* 112 15417
= 15418 1
+ 68 17
* 112 18
+ 15421 112
= 15422 1
+ 71 17
+ 518 148
+ 15425 112
= 15426 1
+ 70 17
+ 69 15428
+ 148 112
+ 518 15430
+ 518 1
= 15431 15432
* 112 6
= 1 15434
mulS 17 1
law 15436
refl 15385
law 15438
subst 15435 15385 15428 15437 15439
refl 15429
law 15441
subst 15433 15428 15385 15440 15442
+ 15425 1
+ 518 14078
= 15444 15445
+ 3700 5
+ 15447 1
+ 3700 8
= 15448 15449
all 15450
spec 23 69 1428
spec 15451 70 15452
spec 15446 17 15453
subst 15427 15429 15386 15443 15454
= 15422 4080
refl 15420
law 15457
subst 15456 68 71 1428 15458
subst 15423 15424 15386 15455 15459
mulS 17 8
law 15461
subst 15419 15420 15386 15460 15462
= 15414 435
addS 5 1
law 15465
refl 15384
law 15467
subst 15464 14476 9 15466 15468
subst 15415 15416 15386 15463 15469
intro 15470
gen 15471
mp 15389 15413 15472
gen 15473
gen 15474
mp 75 15383 15475
intro 15476
= 15263 13210
imp 65 15478
all 15479
= 15269 48
ind 65
= 15275 1
* 0 5
= 1 15484
spec 49 1 1428
refl 48
law 15487
subst 15485 48 0 15486 15488
subst 15483 0 48 15489 15279
mp 15481 15482 15490
= 15309 1
= 15306 1
+ 64 5
* 6 17
= 1 15495
spec 62 1 1428
spec 61 5 15497
refl 13210
law 15499
subst 15496 13210 15494 15498 15500
= 15306 42
refl 15304
law 15503
subst 15502 59 64 1428 15504
subst 15493 15494 13210 15501 15505
subst 15492 15304 13210 15506 15312
intro 15507
gen 15508
mp 15480 15491 15509
gen 15510
mp 67 15477 15511
intro 15512
* 6 193
+ 15263 193
= 15514 15515
imp 61 15516
all 15517
+ 15269 0
= 13334 15519
ind 61
= 13338 1
+ 15275 0
= 1 15523
add0 15269
law 15525
refl 15519
law 15527
subst 15524 15519 15269 15526 15528
subst 2187 15269 15519 15529 15282
subst 15522 0 15519 15530 13342
mp 15520 15521 15531
* 168 6
= 15533 1
+ 11901 168
= 15535 1
+ 60 6
+ 69 5
+ 15538 168
= 15539 1
+ 60 5
s 15541
+ 15538 17
s 15543
= 15544 1
+ 15304 1
s 15546
+ 15306 5
s 15548
= 15549 1
+ 15304 193
+ 15306 6
= 15552 14478
refl 15551
law 15554
subst 15553 15304 15263 15315 15555
= 1 15552
addS 15304 1
law 15558
subst 15557 15551 15547 15559 15555
subst 15550 15551 15515 15556 15560
= 15544 193
+ 15538 1
+ 15320 5
= 15563 15564
+ 610 1
+ 15432 5
= 15566 15567
all 15568
spec 29 59 1428
spec 15569 1 15570
spec 15565 5 15571
refl 15542
law 15573
subst 15562 15541 15546 15572 15574
subst 15545 15547 15515 15561 15575
addS 60 5
law 15577
subst 15540 15542 15515 15576 15578
= 15535 14482
subst 15580 58 60 1428 13462
subst 15536 15537 15515 15579 15581
mulS 6 1
law 15583
subst 15534 13460 15515 15582 15584
intro 15585
gen 15586
mp 15518 15532 15587
gen 15588
mp 63 15513 15589
intro 15590
* 51 193
= 15592 193
imp 56 15593
all 15594
* 51 0
= 15596 0
ind 56
mul0 51
law 15599
mp 15597 15598 15600
* 51 6
= 15602 1
+ 55 51
+ 245 51
= 15605 1
+ 55 0
s 15607
+ 245 0
s 15609
= 15610 1
s 55
= 246 193
refl 15612
law 15614
subst 15613 55 1 1428 15615
= 15610 193
add0 55
law 15618
refl 15608
law 15620
subst 15617 15607 55 15619 15621
subst 15611 15612 193 15616 15622
addS 55 0
law 15624
subst 15606 15608 193 15623 15625
mulS 51 1
law 15627
subst 15603 15604 193 15626 15628
intro 15629
gen 15630
mp 15595 15601 15631
mp 57 15591 15632
intro 15633
= 9088 1
+ 15269 1
+ 15275 5
= 15637 1
= 15637 13
refl 15636
law 15640
subst 15639 15269 0 15279 15641
subst 15638 2 1 15249 15642
mulS 1 0
law 15644
subst 15635 15636 1 15643 15645
gen 15646
mp 54 15634 15647
intro 15648
* 0 193
= 15650 0
imp 49 15651
all 15652
* 0 0
= 15654 0
ind 49
mul0 0
law 15657
mp 15655 15656 15658
* 0 6
= 15660 1
+ 48 0
+ 15484 0
= 15663 1
add0 48
law 15665
subst 15664 48 0 1428 15666
mulS 0 1
law 15668
subst 15661 15662 0 15667 15669
intro 15670
gen 15671
mp 15653 15659 15672
mp 50 15649 15673
intro 15674
= 113 25
imp 15676 4582
= 128 8
= 127 5
imp 15678 15679
all 15680
spec 40 17 1428
spec 15681 5 15682
spec 15677 1 15683
= 135 1
= 14538 1
spec 14 5 11674
subst 15686 13 8 15687 1428
subst 15685 42 8 15688 14574
mp 36 15684 15689
intro 15690
gen 15691
gen 15692
gen 15693
mp 47 15675 15694
intro 15695
+ 17 193
= 15697 14476
imp 15698 37
imp 38 15699
all 15700
= 11648 11678
imp 15702 104
ind 38
subst 15229 11678 1 11682 1428
subst 1434 11648 1 15705 14495
intro 15706
mp 15703 15704 15707
= 14533 9
inj 25 8
law 15710
+ 112 6
= 15712 1
subst 15713 14476 9 15466 1428
= 1 15712
addS 17 1
law 15716
refl 15697
law 15718
subst 15715 15697 14533 15717 15719
subst 14536 15697 9 15714 15720
mp 15709 15711 15721
mp 36 1428 15722
intro 15723
intro 15724
gen 15725
mp 15701 15708 15726
gen 15727
gen 15728
mp 41 15696 15729
intro 15730
+ 112 18
= 15732 1
+ 15343 5
= 15734 1
+ 9046 1
+ 17 112
+ 15737 1
= 15738 9775
spec 8995 17 8996
spec 15739 1 15740
= 15734 13
spec 4081 5 4082
refl 19
law 15744
subst 15742 18 9046 15743 15745
subst 15735 15736 31 15741 15746
= 1 15734
+ 15343 1
= 15749 9774
spec 4136 5 4137
spec 15750 1 15751
subst 15748 19 20 15752 15745
subst 15733 19 31 15747 15753
gen 15754
gen 15755
gen 15756
mp 35 15731 15757
intro 15758
+ 17 13
+ 135 17
= 1 15761
spec 4136 1 4137
spec 8994 5 15763
refl 26
law 15765
subst 15762 26 15760 15764 15766
= 15732 113
refl 20
law 15769
subst 15768 8 13 9294 15770
subst 15733 15760 26 15767 15771
subst 15735 20 26 15772 15752
gen 15773
gen 15774
gen 15775
mp 30 15759 15776
intro 15777
+ 18 193
+ 17 14476
= 15779 15780
imp 21 15781
all 15782
+ 8 0
+ 5 11678
= 15784 15785
ind 21
+ 18 0
= 15788 1
= 18 25
= 1 11648
refl 11678
law 15792
subst 15791 11678 1 11682 15793
refl 8
law 15795
subst 15790 1 11678 15794 15796
add0 8
law 15798
subst 15789 8 15785 15797 15799
mp 15786 15787 15800
+ 15343 6
= 15802 1
s 19
s 15734
= 15805 1
s 20
s 15732
= 15808 1
+ 17 9
+ 112 15417
= 15811 113
= 1 14490
subst 15813 14476 9 15466 14506
refl 15810
law 15815
subst 15812 9 14476 15814 15816
= 1 15811
addS 17 8
law 15819
subst 15818 15810 15807 15820 15816
subst 15809 15810 15780 15817 15821
= 15805 193
refl 15804
law 15824
subst 15823 19 20 1428 15825
subst 15806 15807 15780 15822 15826
addS 18 1
law 15828
subst 15803 15804 15780 15827 15829
intro 15830
gen 15831
mp 15783 15801 15832
gen 15833
gen 15834
mp 24 15778 15835
intro 15836
= 14476 11620
imp 14 15838
all 15839
= 11678 2
ind 14
+ 0 5
= 1 15843
refl 2
law 15845
subst 15844 2 1 15249 15846
subst 15227 1 2 15847 11682
mp 15841 15842 15848
= 15417 1
s 13
= 1 11623
spec 11 1 1428
spec 10 5 15853
subst 15852 11620 15851 15854 11694
= 15417 193
refl 9
law 15857
subst 15856 8 13 1428 15858
subst 15850 15851 11620 15855 15859
subst 14491 9 11620 15860 15466
intro 15861
gen 15862
mp 15840 15849 15863
gen 15864
mp 16 15837 15865
intro 15866
+ 6 193
s 14476
= 15868 15869
imp 10 15870
all 15871
+ 193 0
= 15873 11679
ind 10
+ 6 0
= 15876 1
subst 14430 1 11678 15794 14452
add0 193
law 15879
subst 15877 193 11679 15878 15880
mp 15874 15875 15881
+ 168 6
= 15883 1
s 7
s 11626
= 15886 1
s 9
s 15417
= 15889 193
refl 15888
law 15891
subst 15890 9 14476 15814 15892
= 15886 193
refl 15885
law 15895
subst 15894 7 9 1428 15896
subst 15887 15888 15869 15893 15897
addS 6 1
law 15899
subst 15884 15885 15869 15898 15900
intro 15901
gen 15902
mp 15872 15882 15903
gen 15904
mp 12 15867 15905
intro 15906
+ 0 193
= 15908 193
imp 3 15909
all 15910
+ 0 0
= 15912 0
ind 3
add0 0
law 15915
mp 15913 15914 15916
+ 0 6
= 15918 1
s 2
s 15843
= 15921 193
refl 15920
law 15923
subst 15922 2 1 1428 15924
addS 0 1
law 15926
subst 15919 15920 193 15925 15927
intro 15928
gen 15929
mp 15911 15917 15930
mp 4 15907 15931"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → (n2 = n3))))))) :=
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
