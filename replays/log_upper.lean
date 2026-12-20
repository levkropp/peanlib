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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n4
= 11 12
imp 13 7
all 14
imp 15 7
+ 5 3
= 17 1
imp 18 7
all 19
imp 20 7
v n2
= 22 0
imp 21 23
v n3
= 25 0
imp 26 23
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 22 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 22
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 25
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 12 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 28 68
s 69
+ 70 3
s 44
* 72 25
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 12 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 50 88
all 89
all 90
s 25
+ 92 3
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 25
= 22 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
+ 28 3
= 123 5
imp 124 7
all 125
imp 126 7
s 5
+ 128 3
* 28 94
= 129 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 127 135
imp 136 7
imp 137 7
imp 122 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 16 143
imp 10 144
imp 145 7
imp 27 146
imp 147 7
imp 148 7
imp 24 149
imp 150 7
= 93 22
imp 152 7
all 153
imp 154 7
= 45 94
imp 156 7
all 157
imp 158 7
v n9
* 28 160
s 161
+ 162 3
= 163 74
imp 164 7
all 165
imp 166 7
+ 79 161
= 12 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 167 173
imp 174 7
imp 67 175
imp 159 176
all 177
all 178
s 12
* 180 28
s 181
= 93 182
imp 183 7
all 184
imp 185 7
* 3 182
+ 187 25
= 22 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
imp 195 7
imp 179 196
imp 197 7
imp 198 7
imp 43 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
+ 180 3
= 208 28
imp 209 7
all 210
imp 211 7
imp 207 212
imp 155 213
imp 151 214
imp 16 215
imp 10 216
all 217
all 218
all 219
all 220
all 221"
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
= 222 5
imp 355 89
all 356
imp 357 89
= 25 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
= 70 5
imp 366 89
all 367
imp 368 89
imp 192 108
imp 369 370
all 371
all 372
= 169 0
imp 374 89
all 375
imp 376 89
v n5
* 5 378
s 379
+ 380 1
= 381 275
imp 382 89
all 383
imp 384 89
+ 280 379
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 268 393
imp 377 394
all 395
all 396
imp 248 89
imp 397 398
imp 399 89
imp 400 89
imp 248 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 222 6
imp 411 89
all 412
imp 413 89
all 414
= 222 69
imp 416 89
all 417
imp 418 89
imp 358 419
imp 226 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 59 17
imp 440 89
all 441
imp 442 89
imp 326 443
imp 358 444
all 445
imp 121 89
imp 446 447
imp 448 89
imp 449 89
imp 358 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
= 7 293
imp 458 89
all 459
imp 460 89
* 293 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 255 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 259 482
imp 483 89
imp 484 268
all 485
all 486
all 487
all 488
imp 268 89
all 490
imp 491 89
all 492
all 493
all 494
imp 358 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 358 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 222 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
= 59 378
imp 523 89
all 524
imp 525 89
imp 522 526
imp 358 527
all 528
= 25 112
imp 530 89
all 531
imp 532 89
= 7 17
imp 534 89
all 535
imp 536 89
* 168 378
s 538
* 539 5
* 293 378
s 541
* 542 1
s 543
= 540 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 537 551
imp 533 552
imp 529 553
imp 518 554
all 555
all 556
all 557
all 558
s 70
* 5 560
+ 561 1
* 17 562
s 563
s 69
* 565 560
= 564 566
all 567
all 568
all 569
= 59 112
imp 571 89
all 572
imp 573 89
imp 204 574
imp 358 575
all 576
= 7 112
imp 578 89
all 579
imp 580 89
* 6 127
s 582
* 583 1
* 293 127
s 585
* 586 17
s 587
= 584 588
imp 589 89
all 590
imp 591 89
imp 581 592
all 593
imp 594 89
all 595
imp 596 89
imp 577 597
imp 226 598
all 599
all 600
s 462
+ 507 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 293
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
= 169 586
imp 615 89
all 616
imp 617 89
* 1 586
+ 619 17
= 378 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
* 586 1
= 628 5
imp 629 89
all 630
imp 631 89
+ 378 5
= 633 620
imp 634 89
all 635
imp 636 89
imp 637 89
imp 618 638
imp 639 89
imp 632 640
imp 627 641
all 642
all 643
all 644
all 645
all 646
= 222 112
imp 648 89
all 649
imp 650 89
= 59 127
imp 652 89
all 653
imp 654 89
imp 326 655
imp 358 656
all 657
= 5 620
imp 659 89
all 660
imp 661 89
imp 662 89
imp 618 663
imp 664 89
= 169 378
imp 666 89
all 667
imp 668 89
* 168 249
s 670
= 7 671
imp 672 89
all 673
imp 674 89
v n7
* 1 671
+ 677 5
= 676 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
= 112 678
imp 686 89
all 687
imp 688 89
imp 689 89
imp 675 690
imp 691 89
imp 685 692
imp 669 693
all 694
all 695
imp 696 89
imp 665 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 326 702
imp 658 703
imp 651 704
all 705
all 706
all 707
all 708
imp 268 522
all 710
all 711
all 712
all 713
imp 200 537
all 715
all 716
+ 295 1
s 378
= 718 719
imp 720 89
all 721
imp 722 89
+ 296 112
= 724 378
* 295 1
+ 726 17
= 727 378
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 293
imp 738 89
all 739
imp 740 89
+ 462 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 463 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 461 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 268 484
all 763
all 764
all 765
all 766
= 7 586
imp 768 89
all 769
imp 770 89
+ 619 5
= 378 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 627 780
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
imp 685 805
imp 669 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 446 813
imp 358 814
all 815
all 816
all 817
all 818
* 168 676
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 269 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 268
imp 253 835
all 836
all 837
imp 838 89
imp 310 839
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
* 168 269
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
imp 867 685
imp 669 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 378 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 685
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 676
s 893
+ 894 1
= 895 275
imp 896 89
all 897
imp 898 89
+ 280 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 268 907
imp 253 908
all 909
all 910
imp 911 311
imp 912 89
imp 913 89
imp 248 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 249
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 378
s 931
+ 932 1
s 295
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
imp 248 953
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
* 5 249
s 971
+ 972 1
= 973 275
imp 974 89
all 975
imp 976 89
+ 280 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 268 985
imp 377 986
all 987
all 988
= 294 235
imp 990 89
all 991
imp 992 89
+ 240 112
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
imp 248 1005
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
= 294 936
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
imp 248 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 676
imp 1042 89
all 1043
imp 1044 89
imp 1045 289
all 1046
all 1047
* 719 5
s 1049
= 294 1050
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
imp 248 1067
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
imp 248 1103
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
= 1120 275
imp 1121 89
all 1122
imp 1123 89
+ 280 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 268 1132
imp 253 1133
all 1134
all 1135
imp 1136 311
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 269 249
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 378 112
s 1156
+ 1157 1
+ 249 127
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
imp 248 1179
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
= 169 269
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
imp 248 1220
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
imp 248 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 369
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 358
all 1251
all 1252
imp 358 1253
all 1254
= 222 378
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
v n10
* 5 1269
s 1270
+ 1271 1
= 1272 275
imp 1273 89
all 1274
imp 1275 89
+ 280 1270
= 127 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 268 1284
imp 1198 1285
all 1286
all 1287
= 294 1203
imp 1289 89
all 1290
imp 1291 89
+ 1208 112
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1288 1301
imp 1302 89
imp 1303 89
imp 248 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 8 378
imp 1313 89
all 1314
imp 1315 89
+ 719 1
= 1317 971
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 1324 89
imp 1312 1325
imp 1326 89
imp 1327 89
all 1328
+ 378 1
= 1330 51
imp 1331 89
all 1332
imp 1333 89
= 17 0
imp 1334 1335
= 112 0
imp 1337 1335
= 217 378
imp 1339 89
all 1340
imp 1341 89
imp 1329 89
imp 518 1343
imp 1342 1344
imp 1345 89
imp 1338 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
= 217 249
imp 1352 89
all 1353
imp 1354 89
+ 249 1
= 1356 51
imp 1357 89
all 1358
imp 1359 89
imp 1360 191
= 127 0
imp 1362 191
v n11
* 5 1364
s 1365
+ 1366 1
= 1367 275
imp 1368 89
all 1369
imp 1370 89
+ 280 1365
= 127 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 268 1379
imp 253 1380
all 1381
all 1382
imp 1383 311
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
= 8 249
imp 1395 89
all 1396
imp 1397 89
+ 923 1
= 1399 893
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 1406 89
imp 1394 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1259 1412
imp 1355 1413
imp 1414 89
imp 1363 1415
imp 1416 89
imp 1417 89
imp 1361 1418
imp 1419 89
imp 1420 1412
imp 1259 1421
imp 1355 1422
= 217 676
imp 1424 89
all 1425
imp 1426 89
+ 676 1
= 1428 51
imp 1429 89
all 1430
imp 1431 89
imp 1432 191
v n12
* 5 1434
s 1435
+ 1436 1
= 1437 275
imp 1438 89
all 1439
imp 1440 89
+ 280 1435
= 127 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 268 1449
imp 253 1450
all 1451
all 1452
imp 1453 311
imp 1454 89
imp 1455 89
imp 248 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 294 270
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 326 1469
imp 1470 89
imp 1471 89
imp 1464 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 226 1477
imp 1427 1478
imp 1479 89
imp 233 1480
imp 1481 89
imp 1482 89
imp 1433 1483
imp 1484 89
imp 1485 1477
imp 226 1486
imp 1427 1487
all 1488
hyp
spec 353 127 1490
spec 1489 112 1491
spec 1423 17 1492
mp 1342 1493 1490
mp 518 1494 1490
mp 1351 1495 1490
= 1317 17
imp 1497 89
all 1498
imp 1499 89
+ 971 1
= 1501 17
imp 1502 89
all 1503
imp 1504 89
* 17 676
= 1399 1506
imp 1507 89
all 1508
imp 1509 89
+ 1506 1
= 1511 5
imp 1512 89
all 1513
imp 1514 89
= 1399 5
imp 1516 89
all 1517
imp 1518 89
imp 1515 1519
imp 1510 1520
s 676
+ 1522 1
= 1523 17
imp 1524 89
all 1525
imp 1526 89
= 1523 5
imp 1528 89
all 1529
imp 1530 89
imp 108 1531
imp 1527 1532
all 1533
* 1 378
spec 125 295 1490
spec 1534 1535 1536
spec 1521 5 1537
mp 1321 1538 1490
imp 1045 1285
all 1540
all 1541
imp 1542 1100
imp 1543 89
imp 1544 89
imp 248 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
s 269
= 169 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 1285
all 1559
all 1560
* 112 269
s 1562
+ 1563 1
s 923
* 1565 5
s 1566
= 1564 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 1562
= 17 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
imp 1580 89
imp 1561 1581
imp 1582 89
imp 1583 89
imp 248 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
= 718 112
imp 1593 89
all 1594
imp 1595 89
= 222 249
imp 1597 89
all 1598
imp 1599 89
= 222 676
imp 1601 89
all 1602
imp 1603 89
= 1317 127
imp 1605 89
all 1606
imp 1607 89
s 858
= 169 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 1380
all 1614
all 1615
* 127 858
s 1617
+ 1618 1
s 1522
* 1620 5
s 1621
= 1619 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 1617
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1616 1636
imp 1637 89
imp 1638 89
imp 248 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1198 1380
all 1648
all 1649
imp 1650 1301
imp 1651 89
imp 1652 89
imp 248 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 1515
imp 1647 1662
imp 1608 1663
imp 1604 1664
= 222 269
imp 1666 89
all 1667
imp 1668 89
= 1399 378
imp 1670 89
all 1671
imp 1672 89
s 1269
= 169 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 1450
all 1679
all 1680
s 1554
* 1682 5
s 1683
= 718 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 127
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 89
imp 1681 1698
imp 1699 89
imp 1700 89
imp 248 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 169 858
imp 1710 89
all 1711
imp 1712 89
imp 1713 1450
all 1714
all 1715
* 1522 5
s 1717
= 294 1718
imp 1719 89
all 1720
imp 1721 89
* 1 1718
+ 1723 112
= 17 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 89
imp 1716 1732
imp 1733 89
imp 1734 89
imp 248 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 108
imp 1709 1744
imp 1673 1745
imp 1669 1746
all 1747
= 222 858
imp 1749 89
all 1750
imp 1751 89
= 1523 112
imp 1753 89
all 1754
imp 1755 89
s 1364
= 169 1757
imp 1758 89
all 1759
imp 1760 89
v n13
* 5 1762
s 1763
+ 1764 1
= 1765 275
imp 1766 89
all 1767
imp 1768 89
+ 280 1763
= 127 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 268 1777
imp 1761 1778
all 1779
all 1780
s 1609
* 1782 5
s 1783
= 718 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 127
= 17 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1797 89
imp 1781 1798
imp 1799 89
imp 1800 89
imp 248 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1045 1778
all 1810
all 1811
imp 1812 1064
imp 1813 89
imp 1814 89
imp 248 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 108
imp 1809 1824
imp 1756 1825
imp 1752 1826
all 1827
all 1828
= 222 1269
imp 1830 89
all 1831
imp 1832 89
v n14
* 5 1834
s 1835
+ 1836 1
= 1837 275
imp 1838 89
all 1839
imp 1840 89
+ 280 1835
= 127 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 268 1849
imp 1198 1850
all 1851
all 1852
imp 1853 1217
imp 1854 89
imp 1855 89
imp 248 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1045 1850
all 1865
all 1866
imp 1867 1064
imp 1868 89
imp 1869 89
imp 248 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 108
imp 1864 1879
imp 132 1880
imp 1833 1881
all 1882
all 1883
all 1884
spec 1267 378 1490
spec 1885 293 1886
spec 1829 17 1887
spec 1748 1535 1888
spec 1665 5 1889
= 222 216
imp 1891 89
all 1892
imp 1893 89
= 217 5
imp 1895 89
all 1896
imp 1897 89
imp 1898 358
imp 1894 1899
imp 108 358
imp 226 1901
all 1902
spec 125 51 1490
spec 1903 216 1904
spec 1900 378 1905
spec 102 51 1490
mp 1894 1906 1907
mp 1355 1908 1490
mp 1600 1890 1909
mp 1596 1910 1490
imp 1713 1380
all 1912
all 1913
imp 1914 1732
imp 1915 89
imp 1916 89
imp 248 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
* 112 858
s 1926
+ 1927 1
= 1928 1622
imp 1929 89
all 1930
imp 1931 89
+ 1627 1926
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 1940 89
imp 1616 1941
imp 1942 89
imp 1943 89
imp 248 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1925 1952
imp 927 1450
all 1954
all 1955
* 112 1269
s 1957
+ 1958 1
= 1959 936
imp 1960 89
all 1961
imp 1962 89
+ 941 1957
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 89
imp 1956 1972
imp 1973 89
imp 1974 89
imp 248 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1464 1983
all 1984
spec 964 378 1490
spec 1985 112 1986
spec 1953 1 1987
mp 1312 1988 1490
mp 1592 1911 1989
mp 1553 1990 1490
mp 1505 1539 1991
intro 1992
mp 1321 1490 1490
intro 1994
intro 1995
mp 1323 1490 1996
intro 1997
dne 1998
mp 1321 1993 1999
intro 2000
mp 1316 1490 1490
intro 2002
intro 2003
mp 1323 1490 2004
intro 2005
dne 2006
mp 1316 2001 2007
intro 2008
mp 1324 1490 1490
intro 2010
intro 2011
mp 1326 1490 2012
intro 2013
dne 2014
mp 1324 2009 2015
intro 2016
mp 1312 1490 1490
intro 2018
intro 2019
mp 1326 1490 2020
intro 2021
dne 2022
mp 1312 2017 2023
intro 2024
mp 1327 2025 1490
mp 1500 1490 2026
intro 2027
gen 2028
mp 1329 1496 2029
intro 2030
dne 2031
intro 2032
intro 2033
intro 2034
intro 2035
intro 2036
gen 2037
gen 2038
gen 2039
gen 2040
gen 2041
intro 2042
= 424 5
imp 2044 89
all 2045
imp 2046 89
imp 192 121
imp 2047 2048
spec 372 5 1490
spec 2049 1 2050
= 1330 127
imp 2052 89
all 2053
imp 2054 89
imp 1713 1285
all 2056
all 2057
= 1317 1718
imp 2059 89
all 2060
imp 2061 89
+ 1723 378
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 2070 89
imp 2058 2071
imp 2072 89
imp 2073 89
imp 248 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1312 2047
imp 2082 2083
imp 2055 2084
= 1356 378
imp 2086 89
all 2087
imp 2088 89
= 169 1269
imp 2090 89
all 2091
imp 2092 89
imp 2093 1380
all 2094
all 2095
* 1554 5
s 2097
= 718 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 127
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2096 2112
imp 2113 89
imp 2114 89
imp 248 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 1925 369
imp 2123 2124
imp 2089 2125
all 2126
= 1428 112
imp 2128 89
all 2129
imp 2130 89
= 169 1364
imp 2132 89
all 2133
imp 2134 89
imp 2135 1450
all 2136
all 2137
* 1609 5
s 2139
= 718 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 127
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2138 2154
imp 2155 89
imp 2156 89
imp 248 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1045 1450
all 2166
all 2167
imp 2168 1064
imp 2169 89
imp 2170 89
imp 248 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 369
imp 2165 2180
imp 2131 2181
all 2182
all 2183
imp 1198 1778
all 2185
all 2186
imp 2187 1217
imp 2188 89
imp 2189 89
imp 248 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 1823 369
imp 2198 2199
imp 132 2200
all 2201
all 2202
all 2203
spec 1249 127 1490
spec 2204 112 2205
spec 2184 17 2206
spec 2127 5 2207
spec 2085 1 2208
mp 132 2209 1490
mp 1228 2210 1490
mp 1242 2211 1490
mp 369 2051 2212
= 0 1
imp 2214 89
imp 358 2215
spec 189 0 1490
spec 2216 1 2217
imp 1312 358
imp 1394 358
all 2220
spec 1254 127 1490
mp 1259 2222 1490
spec 2221 17 2223
spec 2219 1 2224
mp 1242 2225 1490
mp 358 2218 2226
= 1 5
refl 1
law 2229
subst 2228 1 0 1490 2230
mp 2214 2227 2231
intro 2232
mp 192 2213 2233
intro 2234
intro 2235
intro 2236
intro 2237
gen 2238
gen 2239
gen 2240
gen 2241
gen 2242
mp 1268 2043 2243
intro 2244
imp 1041 358
all 2246
imp 1252 2247
all 2248
imp 1013 358
all 2250
ind 1252
imp 377 908
all 2253
all 2254
imp 2255 1002
imp 2256 89
imp 2257 89
imp 248 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 1014
spec 1016 5 1490
spec 2267 1 2268
mp 1013 2269 1490
subst 2228 1 51 2270 2230
spec 92 51 1490
subst 358 51 1 2271 2272
intro 2273
gen 2274
mp 2251 2252 2275
= 169 1522
imp 2277 89
all 2278
imp 2279 89
imp 2280 289
all 2281
all 2282
s 719
* 2284 5
s 2285
= 294 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 112
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
imp 2299 89
imp 2283 2300
imp 2301 89
imp 2302 89
imp 248 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 1201 1301
imp 2312 89
imp 2313 89
imp 248 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
* 1 127
= 5 2323
imp 2324 89
imp 2322 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2311 2330
imp 927 1133
all 2332
all 2333
imp 2334 1030
imp 2335 89
imp 2336 89
imp 248 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 1542 1064
imp 2346 89
imp 2347 89
imp 248 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 5 1535
imp 2357 89
imp 2356 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2345 2363
all 2364
spec 1086 17 1490
spec 2365 5 2366
spec 2331 1 2367
mp 1041 2368 1490
= 1 17
mp 1077 1490 1490
intro 2371
intro 2372
mp 1079 1490 2373
intro 2374
dne 2375
refl 5
law 2377
subst 2370 5 1076 2376 2378
spec 422 1 1490
spec 421 112 2380
imp 2322 358
spec 2382 1 1490
mp 1075 1490 1490
intro 2384
intro 2385
mp 1079 1490 2386
intro 2387
dne 2388
mp 1075 2383 2389
mp 358 2381 2390
mp 518 2391 1490
subst 358 1076 5 2379 2392
mp 226 1490 2393
intro 2394
gen 2395
mp 1082 2369 2396
intro 2397
dne 2398
intro 2399
gen 2400
intro 2401
gen 2402
mp 2249 2276 2403
intro 2404
gen 2405
mp 1255 2245 2406
intro 2407
imp 1394 89
all 2409
imp 1464 89
all 2411
imp 2412 89
spec 969 378 1490
spec 2413 1 2414
* 127 1
= 2416 112
imp 2417 89
all 2418
imp 2419 89
* 378 1
= 2421 5
imp 2422 89
all 2423
imp 2424 89
imp 1914 2071
imp 2426 89
imp 2427 89
imp 248 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
* 249 112
s 2437
+ 2438 1
= 2439 1718
imp 2440 89
all 2441
imp 2442 89
+ 1723 2437
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 1914 2452
imp 2453 89
imp 2454 89
imp 248 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2093 1450
all 2464
all 2465
* 676 127
s 2467
+ 2468 1
= 2469 2098
imp 2470 89
all 2471
imp 2472 89
+ 2103 2467
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 2481 89
imp 2466 2482
imp 2483 89
imp 2484 89
imp 248 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
= 294 2098
imp 2494 89
all 2495
imp 2496 89
+ 2103 112
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2497 2503
imp 2504 89
imp 2505 89
imp 2466 2506
imp 2507 89
imp 2508 89
imp 248 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
* 127 5
= 2518 1
imp 2517 2519
imp 2493 2520
imp 2135 1778
all 2522
all 2523
imp 2524 2154
imp 2525 89
imp 2526 89
imp 248 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 294 2140
imp 2536 89
all 2537
imp 2538 89
+ 2145 112
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 2547 89
imp 2524 2548
imp 2549 89
imp 2550 89
imp 248 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 104
imp 2535 2560
all 2561
imp 1867 1100
imp 2563 89
imp 2564 89
imp 248 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 1878 104
imp 2573 2574
all 2575
all 2576
spec 1116 249 1490
spec 2577 127 2578
spec 2562 424 2579
spec 2521 17 2580
imp 669 1450
all 2582
all 2583
* 293 5
s 2585
= 2469 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 2467
= 17 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2599 89
imp 2584 2600
imp 2601 89
imp 2602 89
imp 248 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
+ 1364 676
= 169 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 1450
all 2617
all 2618
* 676 112
s 2620
+ 2621 1
+ 858 378
s 2623
* 2624 5
s 2625
= 2622 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 2620
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
imp 2639 89
imp 2619 2640
imp 2641 89
imp 2642 89
imp 248 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2179 2651
imp 253 1778
all 2653
all 2654
imp 2655 311
imp 2656 89
imp 2657 89
imp 248 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
+ 1434 249
= 169 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 1778
all 2672
all 2673
* 269 112
s 2675
+ 2676 1
+ 1269 127
s 2678
* 2679 5
s 2680
= 2677 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 2675
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 89
imp 2674 2695
imp 2696 89
imp 2697 89
imp 248 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2666 2706
all 2707
= 1399 2098
imp 2709 89
all 2710
imp 2711 89
+ 2103 249
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 2096 2721
imp 2722 89
imp 2723 89
imp 248 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2138 2548
imp 2733 89
imp 2734 89
imp 248 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 253 1850
all 2744
all 2745
imp 2746 311
imp 2747 89
imp 2748 89
imp 248 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
+ 1762 249
= 169 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 1850
all 2763
all 2764
+ 1364 127
s 2766
* 2767 5
s 2768
= 1158 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 1156
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
imp 2782 89
imp 2765 2783
imp 2784 89
imp 2785 89
imp 248 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2757 2794
all 2795
all 2796
imp 2743 2797
v n15
* 5 2799
s 2800
+ 2801 1
= 2802 275
imp 2803 89
all 2804
imp 2805 89
+ 280 2800
= 127 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 268 2814
imp 253 2815
all 2816
all 2817
imp 2818 311
imp 2819 89
imp 2820 89
imp 248 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 1152 2815
all 2830
all 2831
imp 2832 1176
imp 2833 89
imp 2834 89
imp 248 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2829 2843
all 2844
all 2845
imp 2666 2846
all 2847
spec 1193 249 1490
spec 2848 378 2849
spec 2798 112 2850
mp 2732 2851 1490
spec 2708 5 2852
spec 2652 1 2853
mp 1394 2854 1490
subst 2611 633 127 1490 2855
mp 2463 2581 2856
mp 2436 2857 1490
= 424 424
= 2416 2518
imp 2860 89
spec 2861 1 1490
refl 424
law 2863
mp 2859 2862 2864
intro 2865
subst 2425 424 17 2858 2866
mp 2420 1490 2867
intro 2868
gen 2869
mp 2410 2415 2870
intro 2871
dne 2872
mp 428 1490 2873
intro 2874
gen 2875
mp 131 1490 2876
intro 2877
dne 2878
intro 2879
intro 2880
intro 2881
gen 2882
gen 2883
gen 2884
gen 2885
gen 2886
mp 1250 2408 2887
intro 2888
+ 269 923
= 169 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 1133
all 2895
all 2896
+ 249 295
s 2898
* 2899 5
s 2900
= 1158 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 1156
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
imp 2897 2915
imp 2916 89
imp 2917 89
imp 248 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2345 2926
all 2927
imp 1189 2928
all 2929
imp 377 289
all 2931
all 2932
imp 2933 1002
imp 2934 89
imp 2935 89
imp 248 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
+ 676 0
= 169 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 289
all 2950
all 2951
* 127 112
s 2953
+ 2954 1
+ 378 0
s 2956
* 2957 5
s 2958
= 2955 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 2953
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
imp 2972 89
imp 2952 2973
imp 2974 89
imp 2975 89
imp 248 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2944 2984
all 2985
ind 1189
+ 269 0
= 169 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 1133
all 2993
all 2994
+ 249 0
s 2996
* 2997 5
s 2998
= 294 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 112
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2995 3013
imp 3014 89
imp 3015 89
imp 248 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 1 69
= 70 17
imp 377 1133
all 3027
all 3028
imp 3029 1002
imp 3030 89
imp 3031 89
imp 248 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 1014
spec 1016 112 1490
spec 3041 1 3042
mp 2944 3043 1490
subst 2228 1 51 3044 2230
spec 53 5 1490
subst 3026 51 1 3045 3046
refl 59
law 3048
subst 3025 59 5 3047 3049
imp 669 1133
all 3051
all 3052
= 1317 2586
imp 3054 89
all 3055
imp 3056 89
+ 2591 378
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 3053 3066
imp 3067 89
imp 3068 89
imp 248 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
+ 17 0
+ 112 0
= 1 3079
add0 17
law 3081
refl 3078
law 3083
subst 3080 3078 17 3082 3084
subst 3077 17 3078 3085 1490
subst 3024 5 59 3050 3086
intro 3087
gen 3088
mp 2986 2987 3089
imp 2280 1285
all 3091
all 3092
imp 3093 2300
imp 3094 89
imp 3095 89
imp 248 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
* 1 249
= 5 3105
imp 3106 89
imp 1661 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3104 3112
imp 927 1380
all 3114
all 3115
imp 3116 1030
imp 3117 89
imp 3118 89
imp 248 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
* 1 676
= 5 3128
imp 3129 89
imp 2179 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3127 3135
all 3136
spec 1086 127 1490
spec 3137 5 3138
spec 3113 1 3139
mp 2345 3140 1490
+ 858 1522
= 169 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 1285
all 3147
all 3148
* 249 127
s 3150
+ 3151 1
+ 676 719
s 3153
* 3154 5
s 3155
= 3152 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 3150
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 89
imp 3149 3170
imp 3171 89
imp 3172 89
imp 248 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
+ 1269 1554
= 169 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 1380
all 3187
all 3188
s 2890
* 3190 5
s 3191
= 294 3192
imp 3193 89
all 3194
imp 3195 89
* 1 3192
+ 3197 112
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3196 3203
imp 3204 89
imp 3205 89
imp 3189 3206
imp 3207 89
imp 3208 89
imp 248 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
* 424 378
* 2518 249
= 3219 1
* 112 1535
* 127 971
= 3222 2416
subst 2370 5 1535 1490 2378
refl 3221
law 3225
subst 3223 1535 5 3224 3226
* 1 931
= 1 3222
= 3222 1
* 1076 378
* 327 1
* 5 2416
= 3232 3233
spec 86 1 1490
spec 85 112 3235
spec 3234 378 3236
= 3219 3105
= 2416 2323
spec 66 112 1490
spec 3239 1 3240
refl 3218
law 3242
subst 3238 424 1076 3241 3243
= 1 3219
* 2518 1
* 127 59
= 3246 3247
* 378 5
* 3249 1
* 378 59
= 3250 3251
all 3252
spec 86 112 1490
spec 3253 1 3254
spec 3248 378 3255
subst 3245 3218 3221 3256 3243
subst 3230 3218 3231 3244 3257
subst 3230 3231 3228 3237 3258
subst 3229 3221 3228 3259 3226
subst 3220 3231 3228 3237 3244
subst 3220 3228 3221 3260 3261
subst 3220 3221 148 3227 3262
imp 669 1380
all 3264
all 3265
* 2467 858
s 3267
+ 3268 1
= 3269 2586
imp 3270 89
all 3271
imp 3272 89
+ 2591 3267
= 17 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 3281 89
imp 3266 3282
imp 3283 89
imp 3284 89
imp 248 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
s 133
+ 127 168
+ 378 112
s 3296
= 3297 1
+ 17 127
+ 51 3299
+ 378 293
= 1 3301
= 3301 1
+ 51 17
+ 127 3304
+ 51 112
+ 378 3306
= 3307 1
+ 51 133
+ 51 3296
= 3310 222
+ 1 378
= 1330 3312
spec 15 127 1490
spec 3313 17 3314
refl 3309
law 3316
subst 3311 133 3299 3315 3317
+ 378 222
+ 51 1330
= 3319 3320
+ 249 8
+ 5 1356
= 3322 3323
all 3324
spec 34 127 1490
spec 3325 51 3326
spec 3321 17 3327
subst 3308 3309 3300 3318 3328
= 3301 1330
= 293 1
+ 17 51
+ 1 112
= 113 3333
spec 15 17 1490
spec 3334 51 3335
+ 112 51
= 1 3337
= 3337 1
s 3078
s 3079
= 3341 193
refl 3340
law 3343
subst 3342 3078 17 3082 3344
addS 17 0
law 3346
subst 3339 3340 168 3345 3347
refl 3332
law 3349
subst 3338 3332 168 3348 3350
subst 3331 3332 3304 3336 3351
refl 3295
law 3353
subst 3330 168 3304 3352 3354
subst 3303 3305 3300 3329 3355
subst 3302 3295 3300 3356 3354
+ 3299 51
+ 112 378
+ 3359 51
= 3360 1
+ 51 127
+ 17 3362
+ 112 222
+ 51 113
= 3364 3365
+ 127 8
+ 5 128
= 3367 3368
all 3369
spec 34 17 1490
spec 3370 51 3371
spec 3366 127 3372
+ 127 51
+ 17 3374
+ 378 51
+ 112 3376
= 3377 113
spec 3313 51 3314
refl 3375
law 3380
subst 3378 3374 3362 3379 3381
+ 3359 1
+ 112 1330
= 3383 3384
+ 127 5
+ 3386 1
= 3387 3367
all 3388
spec 23 17 1490
spec 3389 127 3390
spec 3385 51 3391
subst 3361 3375 3363 3382 3392
subst 3361 3363 3300 3373 3393
s 3299
= 1 3360
+ 3299 0
s 3397
+ 3359 0
s 3399
= 3400 193
add0 3299
law 3402
refl 3398
law 3404
subst 3401 3397 3299 3403 3405
addS 3299 0
law 3407
subst 3361 3398 3395 3406 3408
refl 3358
law 3410
subst 3396 3358 3395 3409 3411
= 3297 193
refl 3294
law 3414
subst 3413 133 3299 3315 3415
subst 3298 3395 3358 3412 3416
subst 3298 3358 3300 3394 3417
subst 3298 3300 3295 3357 3418
+ 858 676
= 169 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 1285
all 3425
all 3426
+ 676 378
s 3428
* 3429 5
s 3430
= 2439 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 2437
= 17 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
imp 3444 89
imp 3427 3445
imp 3446 89
imp 3447 89
imp 248 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
+ 1269 269
= 169 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 1380
all 3462
all 3463
s 1148
* 3465 5
s 3466
= 294 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 112
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3464 3481
imp 3482 89
imp 3483 89
imp 248 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
s 3457
= 169 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 1380
all 3498
all 3499
s 3465
* 3501 5
s 3502
= 1928 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 1926
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 89
imp 3500 3517
imp 3518 89
imp 3519 89
imp 248 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3492 3528
spec 1985 133 1986
spec 3529 424 3530
= 2622 3467
imp 3532 89
all 3533
imp 3534 89
+ 3472 2620
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
imp 3543 89
imp 3464 3544
imp 3545 89
imp 3546 89
imp 248 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1661 3555
spec 3556 1 1490
mp 2356 3557 1490
mp 3456 3531 3558
subst 3293 3294 3295 3419 3559
subst 3217 3218 148 3263 3560
intro 3561
mp 2357 1490 1490
intro 3563
intro 3564
mp 2359 1490 3565
intro 3566
dne 3567
mp 2357 3562 3568
intro 3569
mp 2356 1490 1490
intro 3571
intro 3572
mp 2359 1490 3573
intro 3574
dne 3575
mp 2356 3570 3576
intro 3577
mp 2360 3578 1490
mp 3181 1490 3579
intro 3580
gen 3581
mp 2362 3141 3582
intro 3583
dne 3584
intro 3585
gen 3586
intro 3587
gen 3588
mp 2930 3090 3589
intro 3590
gen 3591
gen 3592
gen 3593
mp 1194 2889 3594
intro 3595
= 718 2286
imp 3597 89
all 3598
imp 3599 89
+ 2291 127
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3600 3606
imp 3607 89
imp 3608 89
imp 2283 3609
imp 3610 89
imp 3611 89
imp 248 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 2311 104
imp 3620 3621
all 3622
all 3623
imp 1115 3624
all 3625
= 718 235
imp 3627 89
all 3628
imp 3629 89
+ 240 127
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 89
imp 2255 3639
imp 3640 89
imp 3641 89
imp 248 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 2266 104
imp 3650 3651
all 3652
all 3653
ind 1115
= 17 1
imp 2944 1014
spec 1016 17 1490
spec 3657 1 3658
mp 2266 3659 1490
subst 2228 1 51 3660 2230
spec 3657 5 3658
mp 3650 3662 1490
subst 3656 51 1 3661 3663
intro 3664
intro 3665
gen 3666
gen 3667
mp 3654 3655 3668
= 17 2323
imp 3670 89
imp 2322 3671
imp 3672 89
imp 3673 89
all 3674
imp 1558 1133
all 3676
all 3677
= 294 1567
imp 3679 89
all 3680
imp 3681 89
+ 1572 112
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 3690 89
imp 3678 3691
imp 3692 89
imp 3693 89
imp 248 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2058 1732
imp 3703 89
imp 3704 89
imp 248 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 2358
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3702 3718
imp 927 1285
all 3720
all 3721
imp 3722 1030
imp 3723 89
imp 3724 89
imp 248 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 1045 1380
all 3734
all 3735
imp 3736 1064
imp 3737 89
imp 3738 89
imp 248 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 3107
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3733 3752
all 3753
spec 1086 112 1490
spec 3754 17 3755
spec 3719 5 3756
mp 3620 3757 1490
= 17 1535
imp 3759 89
imp 3713 3760
imp 3761 89
imp 3762 89
all 3763
= 718 1567
imp 3765 89
all 3766
imp 3767 89
+ 1572 127
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 3678 3777
imp 3778 89
imp 3779 89
imp 248 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 1613 1285
all 3789
all 3790
= 294 1622
imp 3792 89
all 3793
imp 3794 89
+ 1627 112
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3803 89
imp 3791 3804
imp 3805 89
imp 3806 89
imp 248 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 2096 2506
imp 3816 89
imp 3817 89
imp 248 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 3107
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3815 3831
spec 3137 112 3138
spec 3832 5 3833
mp 3788 3834 1490
= 112 17
= 127 1
* 17 249
= 3838 1
= 1 112
mp 3759 1490 1490
intro 3841
intro 3842
mp 3761 1490 3843
intro 3844
dne 3845
refl 17
law 3847
subst 3840 17 1535 3846 3848
= 3838 3105
= 718 1718
imp 3851 89
all 3852
imp 3853 89
+ 1723 127
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 2058 3863
imp 3864 89
imp 3865 89
imp 248 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
= 1317 2098
imp 3875 89
all 3876
imp 3877 89
+ 2103 378
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 89
imp 2096 3887
imp 3888 89
imp 3889 89
imp 248 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3826 3656
imp 3898 3899
imp 2743 104
imp 2165 3901
all 3902
spec 3903 5 1490
spec 3900 1 3904
= 112 379
imp 3906 89
imp 3874 3907
mp 3874 1490 1490
intro 3909
intro 3910
mp 3908 1490 3911
intro 3912
dne 3913
mp 3874 3905 3914
mp 3713 1490 1490
intro 3916
intro 3917
mp 3761 1490 3918
intro 3919
dne 3920
mp 3713 3915 3921
refl 379
law 3923
subst 3850 5 1 3922 3924
subst 3839 1535 17 3849 3925
mp 3906 1490 1490
intro 3927
intro 3928
mp 3908 1490 3929
intro 3930
dne 3931
subst 3837 379 17 3926 3932
mp 3836 1490 3933
intro 3934
gen 3935
mp 3764 3835 3936
intro 3937
dne 3938
mp 37 1490 3939
intro 3940
gen 3941
mp 3675 3758 3942
intro 3943
dne 3944
intro 3945
intro 3946
gen 3947
gen 3948
intro 3949
gen 3950
mp 3626 3669 3951
gen 3952
mp 1117 3596 3953
intro 3954
imp 3675 89
= 112 1535
imp 3957 89
imp 3713 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
* 719 17
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 112 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
imp 3978 89
all 3979
= 378 261
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 259 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
all 3990
spec 494 5 1490
spec 3991 1 3992
spec 492 112 3993
= 127 3105
imp 3995 89
imp 3826 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
spec 3999 1 1490
= 127 241
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 239 4007
imp 4008 89
= 249 261
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 259 4014
imp 4015 89
= 249 1125
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 1124 4021
imp 4022 89
imp 4016 4023
imp 1198 4024
all 4025
all 4026
= 169 1203
imp 4028 89
all 4029
imp 4030 89
+ 1208 17
= 127 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4031 4037
imp 4038 89
imp 4039 89
imp 4027 4040
imp 4041 89
imp 4042 89
imp 4009 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
spec 3711 17 1490
* 51 17
s 4050
= 217 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 51
= 112 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
* 273 127
s 4065
= 272 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 270
= 378 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
imp 882 4079
imp 1045 4080
all 4081
all 4082
imp 4083 3979
imp 4084 89
imp 4085 89
imp 4064 4086
imp 4087 89
spec 4046 5 1490
mp 4064 1490 1490
= 294 1554
imp 4091 89
all 4092
imp 4093 89
= 7 542
imp 4095 89
all 4096
imp 4097 89
* 1 542
+ 4099 5
= 249 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
s 293
* 4108 378
s 4109
= 1120 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 1118
= 249 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4107 4123
imp 4094 4124
* 273 249
s 4126
= 1272 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 1270
= 676 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 685 4140
imp 1613 4141
all 4142
spec 4143 5 1490
spec 4125 1 4144
= 1428 1522
imp 4146 89
all 4147
imp 4148 89
= 294 269
imp 4150 89
all 4151
imp 4152 89
+ 269 1
= 4154 5
imp 4155 89
all 4156
imp 4157 89
= 294 5
imp 4159 89
all 4160
imp 4161 89
imp 4158 4162
imp 4153 4163
= 718 17
imp 4165 89
all 4166
imp 4167 89
= 718 5
imp 4169 89
all 4170
imp 4171 89
imp 108 4172
imp 4168 4173
all 4174
spec 125 6 1490
spec 4175 249 4176
spec 4164 923 4177
mp 1045 4178 1490
spec 102 249 1490
mp 4149 4179 4180
mp 2280 4145 4181
mp 882 4182 1490
intro 4183
intro 4184
gen 4185
gen 4186
mp 4083 1490 4187
mp 3978 4188 1490
intro 4189
mp 4085 4090 4190
intro 4191
mp 4088 4089 4192
intro 4193
mp 4048 4049 4194
intro 4195
mp 3713 1490 4196
* 2284 17
s 4198
= 973 4199
imp 4200 89
all 4201
imp 4202 89
* 1 4199
+ 4204 971
= 112 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4203 4210
imp 4211 89
= 718 4199
imp 4213 89
all 4214
imp 4215 89
+ 4204 127
= 112 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
* 1565 112
s 4225
= 1317 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 378
= 127 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
= 7 4226
imp 4240 89
all 4241
imp 4242 89
+ 4231 5
= 127 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 3837
imp 4239 4252
* 1620 127
s 4254
= 169 4255
imp 4256 89
all 4257
imp 4258 89
* 1 4255
+ 4260 17
= 378 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4259 4266
imp 4267 89
= 7 4255
imp 4269 89
all 4270
imp 4271 89
+ 4260 5
= 378 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 4280 104
imp 4268 4281
all 4282
= 169 542
imp 4284 89
all 4285
imp 4286 89
+ 4099 17
= 249 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4107 104
imp 4295 4296
all 4297
all 4298
= 676 620
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 618 4304
imp 4305 89
= 676 772
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 771 4311
imp 4312 89
imp 4313 104
imp 4306 4314
all 4315
all 4316
all 4317
spec 785 17 1490
spec 4318 5 4319
spec 4299 295 4320
spec 4283 112 4321
spec 4253 1535 4322
mp 4224 4323 1490
= 1317 719
imp 4325 89
all 4326
imp 4327 89
= 1399 923
imp 4329 89
all 4330
imp 4331 89
* 923 112
s 4333
= 7 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 5
= 127 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
= 895 4226
imp 4348 89
all 4349
imp 4350 89
+ 4231 893
= 127 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
imp 4347 4359
imp 4332 4360
imp 2280 4080
all 4362
spec 4363 127 1490
spec 4361 1 4364
spec 92 295 1490
mp 4328 4365 4366
mp 3978 4367 1490
mp 4212 4324 4368
mp 3957 4197 4369
intro 4370
mp 3960 4002 4371
intro 4372
mp 4001 1490 4373
intro 4374
gen 4375
mp 3980 3994 4376
intro 4377
dne 4378
intro 4379
mp 1029 1490 1490
intro 4381
intro 4382
mp 1031 1490 4383
intro 4384
dne 4385
mp 1029 4380 4386
intro 4387
mp 930 1490 1490
intro 4389
intro 4390
mp 1031 1490 4391
intro 4392
dne 4393
mp 930 4388 4394
intro 4395
mp 1032 1490 1490
intro 4397
intro 4398
mp 1034 1490 4399
intro 4400
dne 4401
mp 1032 4396 4402
intro 4403
mp 248 1490 1490
intro 4405
intro 4406
mp 1034 1490 4407
intro 4408
dne 4409
mp 248 4404 4410
intro 4411
mp 1035 4412 1490
mp 3963 1490 4413
intro 4414
gen 4415
mp 1037 1490 4416
intro 4417
dne 4418
mp 3956 1490 4419
intro 4420
gen 4421
mp 1040 1490 4422
intro 4423
dne 4424
intro 4425
gen 4426
gen 4427
gen 4428
mp 1087 3955 4429
intro 4430
= 5 51
= 17 51
= 718 4051
imp 4434 89
all 4435
imp 4436 89
+ 4056 127
= 112 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
= 7 4051
imp 4446 89
all 4447
imp 4448 89
+ 4056 5
= 112 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
= 112 1
imp 4457 4458
imp 4445 4459
* 51 112
s 4461
= 169 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 17
= 127 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
= 7 4462
imp 4476 89
all 4477
imp 4478 89
+ 4467 5
= 127 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4479 4485
imp 4486 89
imp 4487 104
imp 4475 4488
all 4489
= 249 620
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 618 4495
imp 4496 89
= 249 772
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 771 4502
imp 4503 89
imp 4504 104
imp 4497 4505
all 4506
all 4507
all 4508
spec 785 5 1490
spec 4509 1 4510
spec 783 0 4511
spec 4490 17 4512
spec 4460 51 4513
mp 1001 4514 1490
mp 248 4515 1490
intro 4516
mp 1001 1490 1490
intro 4518
intro 4519
mp 1003 1490 4520
intro 4521
dne 4522
mp 1001 4517 4523
intro 4524
mp 989 1490 1490
intro 4526
intro 4527
mp 1003 1490 4528
intro 4529
dne 4530
mp 989 4525 4531
intro 4532
mp 1004 1490 1490
intro 4534
intro 4535
mp 1006 1490 4536
intro 4537
dne 4538
mp 1004 4533 4539
intro 4540
mp 1006 1490 4407
intro 4542
dne 4543
mp 248 4541 4544
intro 4545
mp 1007 4546 1490
mp 4433 1490 4547
intro 4548
gen 4549
mp 1009 1490 4550
intro 4551
dne 4552
mp 4432 1490 4553
intro 4554
gen 4555
mp 1012 1490 4556
intro 4557
dne 4558
intro 4559
gen 4560
gen 4561
mp 1017 4431 4562
intro 4563
imp 1041 89
all 4565
imp 4566 89
imp 968 4567
all 4568
imp 1013 89
all 4570
imp 4571 89
ind 968
spec 4570 51 1490
spec 409 1 1490
mp 409 4574 4575
intro 4576
mp 4572 4573 4577
imp 2311 89
all 4579
imp 4580 89
* 1 17
spec 4579 4582 1490
* 112 249
s 4584
+ 4585 1
= 4586 2286
imp 4587 89
all 4588
imp 4589 89
+ 2291 4584
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 2283 4599
imp 4600 89
imp 4601 89
imp 248 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 1075 4610
* 112 676
s 4612
+ 4613 1
= 4614 936
imp 4615 89
all 4616
imp 4617 89
+ 941 4612
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 2334 4627
imp 4628 89
imp 4629 89
imp 248 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 1147 4638
all 4639
spec 964 17 1490
spec 4640 5 4641
spec 4611 1 4642
mp 922 4643 1490
mp 961 4583 4644
intro 4645
mp 4581 1490 4646
intro 4647
gen 4648
mp 967 1490 4649
intro 4650
dne 4651
intro 4652
gen 4653
mp 4569 4578 4654
gen 4655
mp 970 4564 4656
intro 4657
* 127 249
s 4659
+ 4660 1
= 4661 2286
imp 4662 89
all 4663
imp 4664 89
+ 2291 4659
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 2283 4674
imp 4675 89
imp 4676 89
imp 248 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
* 378 676
s 4686
+ 4687 1
= 4688 1567
imp 4689 89
all 4690
imp 4691 89
+ 1572 4686
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 4700 89
imp 3678 4701
imp 4702 89
imp 4703 89
imp 248 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
= 7 539
imp 4713 89
all 4714
imp 4715 89
* 1 539
+ 4717 5
= 249 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 268
imp 1558 4726
all 4727
all 4728
imp 4729 89
imp 4700 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 685 268
imp 1613 4738
all 4739
all 4740
imp 4741 89
imp 3803 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
* 17 127
= 858 827
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 825 4756
imp 4757 89
imp 4758 268
imp 253 4759
all 4760
all 4761
imp 4762 89
imp 310 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
all 4771
all 4772
spec 850 5 1490
spec 4773 1 4774
spec 848 293 4775
spec 4750 4751 4776
* 249 269
s 4778
+ 4779 1
= 4780 1622
imp 4781 89
all 4782
imp 4783 89
+ 1627 4778
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 89
imp 3791 4793
imp 4794 89
imp 4795 89
imp 248 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 1678 1380
all 4805
all 4806
* 676 858
s 4808
+ 4809 1
= 4810 1684
imp 4811 89
all 4812
imp 4813 89
+ 1689 4808
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 4807 4823
imp 4824 89
imp 4825 89
imp 248 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
= 112 241
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 239 4839
imp 4840 89
= 378 1277
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 1276 4846
imp 4847 89
imp 3987 4848
imp 1613 4849
all 4850
all 4851
= 112 4785
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4784 4857
imp 4858 89
imp 4859 89
imp 4852 4860
imp 4861 89
imp 4862 89
imp 4841 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
spec 4832 5 1490
spec 4866 1 1490
= 217 4462
imp 4871 89
all 4872
imp 4873 89
+ 4467 51
= 127 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
= 222 923
imp 4883 89
all 4884
imp 4885 89
= 222 1522
imp 4887 89
all 4888
imp 4889 89
* 51 127
s 4891
= 7 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 5
= 378 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
imp 4905 4457
imp 4890 4906
spec 4728 0 1490
spec 4907 51 4908
spec 414 378 1490
mp 4886 4909 4910
mp 4882 4911 1490
mp 248 1490 4912
= 5 676
imp 4914 89
* 273 378
s 4916
= 1120 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 1118
= 249 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
+ 273 1
= 4931 1554
imp 4932 89
all 4933
imp 4934 89
+ 4108 1
= 4936 1609
imp 4937 89
all 4938
imp 4939 89
* 4108 249
s 4941
= 7 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 5
= 676 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
* 4108 127
s 4956
= 7 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 5
= 378 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4955 4970
imp 4940 4971
* 1 269
imp 834 4725
imp 1678 4974
all 4975
spec 4976 6 1490
spec 4972 4973 4977
= 4936 6
imp 4979 89
all 4980
imp 4981 89
imp 4162 4982
spec 175 6 1490
spec 4983 676 4984
mp 1198 4985 1490
mp 4935 4978 4986
= 294 858
imp 4988 89
all 4989
imp 4990 89
* 293 249
s 4992
= 7 4993
imp 4994 89
all 4995
imp 4996 89
* 1 4993
+ 4998 5
= 676 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4997 5004
imp 5005 89
= 1272 4942
imp 5007 89
all 5008
imp 5009 89
+ 4947 1270
= 676 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5006 5018
imp 4991 5019
* 273 676
s 5021
= 1367 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 1365
= 269 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 834 5035
imp 2093 5036
all 5037
spec 5038 5 1490
spec 5020 1 5039
mp 1198 5040 1490
all 4976
imp 1761 868
all 5043
all 5044
= 294 1609
imp 5046 89
all 5047
imp 5048 89
imp 779 5006
imp 5049 5050
imp 5045 5051
s 1434
= 169 5053
imp 5054 89
all 5055
imp 5056 89
* 168 858
s 5058
= 7 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 5
= 1269 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 834
imp 5057 5073
all 5074
all 5075
imp 4725 834
imp 1678 5077
imp 5076 5078
all 5079
* 168 1269
s 5081
= 7 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 5
= 1364 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 867
imp 669 5096
all 5097
all 5098
imp 685 867
imp 875 5100
imp 5099 5101
all 5102
all 5103
* 168 1364
s 5105
= 7 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 5
= 1434 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
= 1269 678
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 675 5124
imp 5125 89
imp 5119 5126
imp 669 5127
all 5128
all 5129
= 269 798
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 796 5135
imp 5136 89
imp 5137 5072
imp 875 5138
imp 5130 5139
all 5140
all 5141
all 5142
* 168 1434
s 5144
= 7 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 5
= 1762 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
imp 5158 685
imp 669 5159
all 5160
all 5161
imp 882 5095
imp 875 5163
imp 5162 5164
all 5165
all 5166
all 5167
all 5168
= 1834 860
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 857 5174
imp 5175 89
imp 5176 685
imp 669 5177
all 5178
all 5179
= 1434 678
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 675 5185
imp 5186 89
imp 882 5187
imp 875 5188
imp 5180 5189
all 5190
all 5191
all 5192
all 5193
all 5194
spec 891 378 1490
spec 5195 127 5196
spec 5169 112 5197
spec 5143 17 5198
spec 5104 1522 5199
spec 5080 5 5200
spec 5052 1 5201
mp 5042 5202 1490
mp 1558 5203 1490
mp 268 5204 1490
mp 4725 5041 5205
mp 4930 4987 5206
intro 5207
= 25 269
imp 5209 89
all 5210
imp 5211 89
imp 3656 89
imp 5213 4162
imp 121 5214
spec 210 5 1490
spec 5215 676 5216
= 294 6
imp 5218 89
all 5219
imp 5220 89
imp 5221 121
spec 438 5 1490
spec 5222 676 5223
mp 1558 5224 1490
mp 5212 5217 5225
mp 4915 5226 1490
mp 1198 5208 5227
mp 1132 1490 5228
intro 5229
* 17 1269
s 5231
+ 5232 1
s 6
* 5234 127
s 5235
= 5233 5236
imp 5237 89
all 5238
imp 5239 89
* 1 5236
+ 5241 5231
= 378 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5240 5247
imp 5248 89
subst 2370 5 676 1490 2378
* 1782 127
s 5251
= 1272 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 1270
= 378 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
* 1554 112
s 5266
= 7 5267
imp 5268 89
all 5269
imp 5270 89
* 1 5267
+ 5272 5
= 127 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5271 5278
imp 5279 89
= 1523 5267
imp 5281 89
all 5282
imp 5283 89
+ 5272 676
= 127 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5284 5290
imp 5291 89
+ 1554 1
* 1609 127
s 5294
= 5293 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 269
= 378 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 7 5295
imp 5309 89
all 5310
imp 5311 89
+ 5300 5
= 378 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
= 676 1
imp 5320 5321
imp 5308 5322
* 1674 378
s 5324
= 169 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 17
= 249 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
= 7 5325
imp 5339 89
all 5340
imp 5341 89
+ 5330 5
= 249 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 104
imp 5338 5351
all 5352
= 169 4993
imp 5354 89
all 5355
imp 5356 89
+ 4998 17
= 676 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5357 5363
imp 5364 89
imp 5006 104
imp 5365 5366
all 5367
all 5368
= 269 620
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 618 5374
imp 5375 89
= 269 772
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 771 5381
imp 5382 89
imp 5383 104
imp 5376 5384
all 5385
all 5386
all 5387
spec 785 112 1490
spec 5388 17 5389
spec 5369 676 5390
spec 5353 249 5391
spec 5323 1 5392
* 1554 378
s 5394
= 1523 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 676
= 249 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
= 5293 1554
imp 5409 89
all 5410
imp 5411 89
+ 1609 1
= 5413 1609
imp 5414 89
all 5415
imp 5416 89
* 1609 249
s 5418
= 7 5419
imp 5420 89
all 5421
imp 5422 89
* 1 5419
+ 5424 5
= 676 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5423 5430
imp 5431 89
imp 5432 5320
imp 5417 5433
spec 4976 676 1490
spec 5434 249 5435
spec 92 1522 1490
mp 5412 5436 5437
mp 5408 5438 1490
mp 5292 5393 5439
= 169 583
imp 5441 89
all 5442
imp 5443 89
* 1 583
+ 5445 17
= 378 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
subst 5453 5 676 1490 1490
mp 5280 5440 5454
subst 5265 249 1 5455 1490
subst 5249 676 5 5250 5456
mp 1132 1490 5457
intro 5458
mp 4915 5230 5459
intro 5460
dne 5461
intro 5462
intro 5463
gen 5464
gen 5465
mp 3678 1490 5466
mp 4700 5467 1490
intro 5468
mp 4703 4913 5469
intro 5470
mp 4706 4870 5471
intro 5472
mp 4868 4869 5473
intro 5474
intro 5475
mp 4729 1490 1490
intro 5477
intro 5478
mp 4731 1490 5479
intro 5480
dne 5481
mp 4729 5476 5482
intro 5483
mp 4700 1490 1490
intro 5485
intro 5486
mp 4731 1490 5487
intro 5488
dne 5489
mp 4700 5484 5490
intro 5491
mp 4732 5492 1490
mp 4834 1490 5493
intro 5494
gen 5495
mp 4734 1490 5496
intro 5497
dne 5498
mp 4804 1490 5499
intro 5500
gen 5501
mp 4737 4777 5502
intro 5503
dne 5504
intro 5505
mp 310 1490 1490
intro 5507
intro 5508
mp 912 1490 5509
intro 5510
dne 5511
mp 310 5506 5512
intro 5513
mp 911 1490 1490
intro 5515
intro 5516
mp 912 1490 5517
intro 5518
dne 5519
mp 911 5514 5520
intro 5521
mp 913 1490 1490
intro 5523
intro 5524
mp 915 1490 5525
intro 5526
dne 5527
mp 913 5522 5528
intro 5529
mp 915 1490 4407
intro 5531
dne 5532
mp 248 5530 5533
intro 5534
mp 916 5535 1490
mp 4712 1490 5536
intro 5537
gen 5538
mp 918 1490 5539
intro 5540
dne 5541
mp 4685 1490 5542
intro 5543
gen 5544
mp 921 1490 5545
intro 5546
dne 5547
intro 5548
gen 5549
gen 5550
gen 5551
mp 965 4658 5552
intro 5553
* 293 676
s 5555
= 7 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 5
= 269 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
imp 5569 89
all 5570
imp 867 89
all 5572
imp 5573 89
= 1269 261
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 259 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
all 5584
spec 494 249 1490
spec 5585 378 5586
spec 5574 5 5587
= 169 5556
imp 5589 89
all 5590
imp 5591 89
+ 5561 17
= 269 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
* 295 269
s 5601
= 7 5602
imp 5603 89
all 5604
imp 5605 89
* 1 5602
+ 5607 5
= 858 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
* 295 249
s 5616
= 169 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 17
= 676 5623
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
= 676 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 104
imp 5630 5643
* 719 676
s 5645
= 169 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 17
= 269 5652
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
= 269 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 104
imp 5659 5672
all 5673
* 293 269
s 5675
= 169 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 17
= 858 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
= 7 5676
imp 5690 89
all 5691
imp 5692 89
+ 5681 5
= 858 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 104
imp 5689 5702
all 5703
all 5704
= 1269 620
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 618 5710
imp 5711 89
= 1269 772
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 771 5717
imp 5718 89
imp 5719 104
imp 5712 5720
all 5721
all 5722
all 5723
spec 785 378 1490
spec 5724 127 5725
spec 5705 17 5726
spec 5674 1 5727
spec 5644 5 5728
= 294 127
imp 5730 89
all 5731
imp 5732 89
= 718 378
imp 5734 89
all 5735
imp 5736 89
imp 5615 5642
imp 5737 5738
imp 253 5073
all 5740
spec 5741 17 1490
spec 5739 1 5742
mp 5733 5743 1490
mp 5569 5744 1490
mp 4107 5729 5745
mp 4295 5746 1490
subst 5615 1 5 5747 1490
mp 5600 1490 5748
intro 5749
gen 5750
mp 5571 5588 5751
intro 5752
dne 5753
intro 5754
intro 5755
intro 5756
gen 5757
gen 5758
gen 5759
gen 5760
gen 5761
gen 5762
gen 5763
mp 892 5554 5764
intro 5765
imp 522 443
imp 358 5767
all 5768
+ 378 17
+ 5770 1
= 5771 5
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
imp 358 5779
imp 5780 89
imp 5781 89
all 5782
+ 249 112
+ 5784 1
= 5785 5
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 446 5790
imp 5791 89
imp 5792 89
imp 358 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
spec 456 113 1490
spec 5798 5 5799
imp 867 268
imp 1045 5801
all 5802
all 5803
imp 5804 89
imp 1099 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 834 805
imp 253 5814
all 5815
all 5816
imp 5817 89
all 5818
= 1330 5
imp 5820 89
all 5821
imp 5822 89
imp 1316 443
imp 358 5824
all 5825
= 1356 5
imp 5827 89
all 5828
imp 5829 89
imp 867 805
imp 1045 5831
all 5832
all 5833
imp 5834 89
all 5835
imp 5836 89
imp 5830 5837
imp 5826 5838
imp 358 5839
= 1428 5
imp 5841 89
all 5842
imp 5843 89
imp 5072 805
imp 669 5845
all 5846
all 5847
imp 5848 89
all 5849
imp 5850 89
imp 5844 5851
imp 446 5852
imp 358 5853
all 5854
= 1364 678
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 675 5860
imp 5861 89
imp 5862 805
imp 669 5863
all 5864
all 5865
imp 5866 89
all 5867
imp 5868 89
imp 4158 5869
imp 446 5870
imp 358 5871
all 5872
all 5873
spec 818 127 1490
spec 5874 112 5875
spec 5855 17 5876
spec 5840 1 5877
mp 358 5878 1490
mp 5769 5879 1490
= 1330 5770
imp 5881 89
all 5882
imp 5883 89
= 1356 5784
imp 5885 89
all 5886
imp 5887 89
imp 5789 5830
imp 5888 5889
= 1428 17
imp 5891 89
all 5892
imp 5893 89
imp 108 5844
imp 5894 5895
all 5896
spec 125 127 1490
spec 5897 3386 5898
spec 5890 1 5899
= 3386 3386
spec 5882 5 1490
refl 3386
law 5903
mp 5901 5902 5904
intro 5905
mp 5884 5900 5906
mp 5775 5907 1490
mp 5823 5880 5908
= 1317 1203
imp 5910 89
all 5911
imp 5912 89
+ 1208 378
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5072 268
imp 1198 5922
all 5923
all 5924
imp 5925 89
imp 5921 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
* 719 112
s 5935
= 718 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 127
= 5 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
= 127 4718
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 4716 5954
imp 5955 89
= 112 4718
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 4716 5961
imp 5962 89
imp 5956 5963
imp 1045 5964
all 5965
all 5966
imp 5967 89
imp 5949 5968
imp 5969 89
imp 5970 89
all 5971
imp 1316 574
imp 358 5973
all 5974
imp 1398 655
imp 358 5976
all 5977
* 923 127
s 5979
= 169 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 17
= 5 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
= 378 678
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 675 5998
imp 5999 89
imp 6000 692
imp 1198 6001
all 6002
all 6003
imp 6004 89
imp 5993 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 326 6010
imp 5978 6011
imp 651 6012
imp 326 526
imp 358 6014
all 6015
= 5 4288
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 4287 6021
imp 6022 89
= 249 827
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 825 6028
imp 6029 89
= 112 827
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 825 6035
imp 6036 89
imp 6030 6037
imp 669 6038
all 6039
all 6040
imp 6041 89
imp 6023 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 522 6047
imp 6016 6048
imp 518 6049
all 6050
spec 708 1 1490
spec 707 5 6052
spec 6051 112 6053
spec 6013 17 6054
mp 226 6055 1490
mp 5975 6056 1490
= 5785 17
imp 6058 89
all 6059
imp 6060 89
= 113 5784
imp 6062 89
all 6063
imp 6064 89
+ 676 127
= 128 6066
imp 6067 89
all 6068
imp 6069 89
+ 6066 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
imp 6075 790
imp 6070 6076
= 1330 17
imp 6078 89
all 6079
imp 6080 89
imp 108 5823
imp 6081 6082
all 6083
spec 125 17 1490
spec 6084 5770 6085
spec 6077 5 6086
+ 17 378
= 6088 5770
spec 6063 378 1490
spec 3334 378 3335
mp 6089 6090 6091
intro 6092
mp 6065 6087 6093
mp 6061 6094 1490
mp 117 6057 6095
= 1399 1718
imp 6097 89
all 6098
imp 6099 89
+ 1723 249
= 17 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
imp 5095 268
imp 1713 6109
all 6110
all 6111
imp 6112 89
imp 6108 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
spec 6119 1 1490
imp 867 5963
imp 1045 6123
all 6124
all 6125
imp 6126 89
imp 5949 6127
imp 6128 89
spec 5929 17 1490
mp 5949 1490 1490
= 378 4999
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 4997 6136
imp 6137 89
= 127 4999
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 4997 6143
imp 6144 89
imp 6138 6145
imp 4153 6146
= 378 827
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 825 6152
imp 6153 89
imp 6030 6154
imp 1713 6155
all 6156
spec 6157 5 1490
spec 6147 1 6158
mp 1045 6159 1490
* 293 858
s 6161
= 7 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 5
= 1269 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 6138
imp 4153 6176
imp 5095 6030
imp 1713 6178
all 6179
spec 6180 5 1490
spec 6177 1 6181
mp 1045 6182 1490
mp 867 6183 1490
mp 5956 6160 6184
intro 6185
intro 6186
gen 6187
gen 6188
mp 6126 6131 6189
intro 6190
mp 6129 6130 6191
intro 6192
mp 5931 6122 6193
intro 6194
intro 6195
mp 5967 1490 1490
intro 6197
intro 6198
mp 5969 1490 6199
intro 6200
dne 6201
mp 5967 6196 6202
intro 6203
intro 6131
intro 6205
mp 5969 1490 6206
intro 6207
dne 6208
mp 5949 6204 6209
intro 6210
mp 5970 6211 1490
mp 6121 1490 6212
intro 6213
gen 6214
mp 5972 6096 6215
intro 6216
dne 6217
mp 5934 1490 6218
intro 6219
gen 6220
mp 5819 5909 6221
intro 6222
dne 6223
intro 6224
mp 5775 1490 1490
intro 6226
intro 6227
mp 5777 1490 6228
intro 6229
dne 6230
mp 5775 6225 6231
intro 6232
mp 5769 1490 1490
intro 6234
intro 6235
mp 5777 1490 6236
intro 6237
dne 6238
mp 5769 6233 6239
intro 6240
mp 5778 1490 1490
intro 6242
intro 6243
mp 5780 1490 6244
intro 6245
dne 6246
mp 5778 6241 6247
intro 6248
mp 358 1490 1490
intro 6250
intro 6251
mp 5780 1490 6252
intro 6253
dne 6254
mp 358 6249 6255
intro 6256
mp 5781 6257 1490
mp 5813 1490 6258
intro 6259
gen 6260
mp 5783 5800 6261
intro 6262
dne 6263
gen 6264
gen 6265
gen 6266
gen 6267
mp 851 5766 6268
intro 6269
= 169 127
imp 6271 89
all 6272
imp 6273 89
imp 834 5963
imp 6274 6275
all 6276
all 6277
imp 6278 89
all 6279
imp 6280 89
imp 326 6281
all 6282
= 25 17
imp 6284 89
all 6285
imp 6286 89
spec 6282 5 1490
spec 92 5 1490
mp 6287 6288 6289
intro 6290
= 169 295
imp 6292 89
all 6293
imp 6294 89
imp 6295 6275
all 6296
all 6297
imp 6298 89
all 6299
imp 6300 89
imp 581 6301
imp 6282 6302
all 6303
= 2 17
imp 6305 89
all 6306
imp 6307 89
imp 377 806
all 6309
all 6310
imp 6311 89
all 6312
imp 6313 89
imp 6308 6314
ind 6282
= 0 261
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 259 6321
imp 6322 89
imp 4725 6323
imp 377 6324
all 6325
all 6326
spec 6312 0 1490
= 169 17
imp 6329 89
all 6330
imp 6331 89
spec 181 5 1490
= 294 0
imp 6334 89
all 6335
imp 6336 89
imp 97 4162
imp 6337 6338
spec 4175 0 4176
spec 6339 5 6340
mp 377 6341 1490
spec 97 5 1490
mp 6308 6342 6343
mp 6332 6333 6344
intro 6345
dne 6346
intro 6347
intro 6348
gen 6349
gen 6350
mp 6327 6328 6351
intro 6352
intro 6353
mp 6315 6316 6354
mp 326 1490 1490
= 169 719
imp 6357 89
all 6358
imp 6359 89
imp 867 692
imp 6360 6361
all 6362
all 6363
imp 6364 89
all 6365
imp 6366 89
imp 5006 89
all 6368
imp 834 89
all 6370
imp 6371 89
= 858 261
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 259 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
all 6382
spec 494 378 1490
spec 6383 127 6384
spec 6372 5 6385
imp 5072 6037
imp 927 6387
all 6388
all 6389
imp 6390 89
all 6391
imp 6392 89
* 295 378
s 6394
= 169 6395
imp 6396 89
all 6397
imp 6398 89
* 1 6395
+ 6400 17
= 5 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6399 6406
imp 6407 89
imp 6154 6037
imp 253 6409
all 6410
all 6411
imp 6412 89
imp 6408 6413
imp 6414 89
imp 6415 89
all 6416
= 59 249
imp 6418 89
all 6419
imp 6420 89
imp 1316 6421
imp 358 6422
all 6423
* 719 249
s 6425
= 169 6426
imp 6427 89
all 6428
imp 6429 89
* 1 6426
+ 6431 17
= 5 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6430 6437
imp 6438 89
= 249 860
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 857 6444
imp 6445 89
= 112 860
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 857 6451
imp 6452 89
imp 6446 6453
imp 1045 6454
all 6455
all 6456
imp 6457 89
imp 6439 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 1316 6463
imp 6424 6464
imp 1259 6465
= 59 676
imp 6467 89
all 6468
imp 6469 89
imp 326 6470
imp 358 6471
all 6472
= 5 5593
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 5592 6478
imp 6479 89
= 676 5065
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 5063 6485
imp 6486 89
= 112 5065
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 5063 6492
imp 6493 89
imp 6487 6494
imp 669 6495
all 6496
all 6497
imp 6498 89
imp 6480 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 1398 6504
imp 6473 6505
imp 1600 6506
all 6507
= 269 678
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 675 6513
imp 6514 89
imp 6515 692
imp 669 6516
all 6517
all 6518
imp 6519 89
imp 665 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 326 6525
imp 658 6526
imp 651 6527
all 6528
all 6529
spec 708 5 1490
spec 6530 112 6531
spec 6508 17 6532
spec 6466 1 6533
mp 518 6534 1490
= 8 676
imp 6536 89
all 6537
imp 6538 89
imp 6539 6421
imp 358 6540
spec 6541 1 1490
mp 358 6542 1490
= 128 249
imp 6544 89
all 6545
imp 6546 89
= 25 378
imp 6548 89
all 6549
imp 6550 89
imp 5823 108
imp 6551 6552
spec 125 1 1490
spec 124 112 6554
spec 6553 378 6555
mp 522 6556 1490
mp 6547 6557 1490
mp 1398 6543 6558
intro 6559
intro 6560
gen 6561
mp 529 6535 6562
= 1428 127
imp 6564 89
all 6565
imp 6566 89
imp 4158 108
imp 5212 6568
spec 124 249 6554
spec 6569 112 6570
* 295 676
s 6572
= 7 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 5
= 269 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
= 8 269
imp 6587 89
all 6588
imp 6589 89
imp 6586 6590
= 8 858
imp 6592 89
all 6593
imp 6594 89
imp 867 6595
all 6596
= 8 1269
imp 6598 89
all 6599
imp 6600 89
imp 5581 6601
all 6602
all 6603
spec 713 249 1490
spec 6604 378 6605
spec 6597 17 6606
spec 6591 1 6607
mp 5006 6608 1490
mp 6539 6571 6609
mp 6567 6610 1490
mp 522 6563 6611
imp 5095 6453
imp 2280 6613
all 6614
all 6615
imp 6616 89
all 6617
imp 6618 89
spec 6617 1 1490
= 5 378
imp 6621 89
= 294 676
imp 6623 89
all 6624
imp 6625 89
= 249 5694
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 5693 6631
imp 6632 89
= 127 5694
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 5693 6638
imp 6639 89
imp 6633 6640
imp 6626 6641
= 378 5065
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 5063 6647
imp 6648 89
imp 6487 6649
imp 1198 6650
all 6651
spec 6652 5 1490
spec 6642 1 6653
mp 253 6654 1490
* 293 1269
s 6656
= 7 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 5
= 1364 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
imp 6670 6633
imp 6626 6671
imp 5119 6487
imp 1198 6673
all 6674
spec 6675 5 1490
spec 6672 1 6676
mp 253 6677 1490
mp 5072 6678 1490
mp 6154 6655 6679
intro 6680
= 25 249
imp 6682 89
all 6683
imp 6684 89
spec 5215 378 5216
spec 5222 378 5223
mp 927 6687 1490
mp 6685 6686 6688
mp 6622 6689 1490
mp 253 6681 6690
mp 6037 1490 6691
intro 6692
* 6 269
s 6694
= 169 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 17
= 127 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
subst 2370 5 378 1490 2378
* 923 858
s 6710
= 7 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 5
= 1269 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
* 1522 269
s 6725
= 7 6726
imp 6727 89
all 6728
imp 6729 89
* 1 6726
+ 6731 5
= 127 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6730 6737
imp 6738 89
= 718 6711
imp 6740 89
all 6741
imp 6742 89
+ 6716 127
= 1269 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
* 1522 1269
s 6752
= 1317 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 378
= 1364 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
= 7 6753
imp 6767 89
all 6768
imp 6769 89
+ 6758 5
= 1364 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6770 6776
imp 6777 89
imp 6778 3837
imp 6766 6779
* 1554 1364
s 6781
= 169 6782
imp 6783 89
all 6784
imp 6785 89
* 1 6782
+ 6787 17
= 1434 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6786 6793
imp 6794 89
= 7 6782
imp 6796 89
all 6797
imp 6798 89
+ 6787 5
= 1434 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 104
imp 6795 6808
all 6809
* 293 1434
s 6811
= 169 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 17
= 1762 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
= 7 6812
imp 6826 89
all 6827
imp 6828 89
+ 6817 5
= 1762 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6837 104
imp 6825 6838
all 6839
all 6840
= 1834 620
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 618 6846
imp 6847 89
= 1834 772
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 771 6853
imp 6854 89
imp 6855 104
imp 6848 6856
all 6857
all 6858
all 6859
spec 785 858 1490
spec 6860 269 6861
spec 6841 378 6862
spec 6810 112 6863
spec 6780 1 6864
mp 6751 6865 1490
mp 6724 6866 1490
subst 6739 112 1 6867 1490
intro 6868
* 6 1269
s 6870
= 169 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 17
= 1364 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 1 249
refl 378
law 6886
subst 6885 378 5 6709 6887
subst 6884 5 378 6888 1490
mp 6724 6869 6889
subst 6708 378 5 6709 6890
mp 6037 1490 6891
intro 6892
mp 6622 6693 6893
intro 6894
dne 6895
intro 6896
intro 6897
gen 6898
gen 6899
mp 6390 6620 6900
intro 6901
intro 6902
mp 6412 1490 1490
intro 6904
intro 6905
mp 6414 1490 6906
intro 6907
dne 6908
mp 6412 6903 6909
intro 6910
mp 6408 1490 1490
intro 6912
intro 6913
mp 6414 1490 6914
intro 6915
dne 6916
mp 6408 6911 6917
intro 6918
mp 6415 6919 1490
mp 6619 1490 6920
intro 6921
gen 6922
mp 6417 6612 6923
intro 6924
dne 6925
mp 6393 1490 6926
intro 6927
gen 6928
mp 6369 6386 6929
intro 6930
dne 6931
mp 6367 1490 6932
intro 6933
gen 6934
mp 6280 6356 6935
intro 6936
dne 6937
intro 6938
= 25 168
imp 6940 89
all 6941
imp 6942 89
imp 186 108
imp 6943 6944
spec 124 193 6554
spec 6945 17 6946
spec 102 1 1490
mp 102 6947 6948
mp 581 6949 1490
mp 326 6939 6950
intro 6951
intro 6952
gen 6953
mp 6304 6355 6954
mp 6283 6291 6955
intro 6956
intro 6957
intro 6958
gen 6959
gen 6960
gen 6961
gen 6962
mp 819 6270 6963
intro 6964
+ 628 5
= 6966 378
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 771 6971
imp 6972 89
+ 628 17
= 6974 378
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 618 6979
imp 6980 89
= 294 6395
imp 6982 89
all 6983
imp 6984 89
* 6395 1
+ 6986 112
= 6987 249
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
= 7 6395
imp 6995 89
all 6996
imp 6997 89
+ 6986 5
= 6999 249
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
imp 7006 3656
imp 6994 7007
* 6426 1
+ 7009 17
= 7010 676
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 6430 7015
imp 7016 89
= 7 6426
imp 7018 89
all 7019
imp 7020 89
+ 7009 5
= 7022 676
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7021 7027
imp 7028 89
imp 7029 104
imp 7017 7030
all 7031
= 742 269
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 741 7037
imp 7038 89
= 463 269
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 461 7044
imp 7045 89
imp 7046 104
imp 7039 7047
all 7048
all 7049
spec 761 127 1490
spec 7050 254 7051
spec 7032 5 7052
spec 7008 1 7053
+ 6400 5
= 249 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 6998 7060
imp 7061 89
imp 7062 7006
* 671 1
+ 7064 5
= 7065 676
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 675 7070
imp 7071 89
imp 685 7072
all 7073
= 269 261
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 259 7079
imp 7080 89
= 477 269
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 259 7086
imp 7087 89
imp 7081 7088
all 7089
all 7090
spec 766 127 1490
spec 7091 112 7092
spec 7074 17 7093
spec 7063 5 7094
mp 627 7095 1490
mp 6981 7054 7096
spec 7063 1 7094
mp 779 7098 1490
mp 6973 7097 7099
intro 7100
intro 7101
gen 7102
gen 7103
gen 7104
gen 7105
gen 7106
mp 786 6965 7107
intro 7108
mp 259 1490 1490
intro 7110
intro 7111
mp 267 1490 7112
intro 7113
dne 7114
mp 259 1490 7115
mp 265 1490 1490
intro 7117
intro 7118
mp 267 1490 7119
intro 7120
dne 7121
spec 6976 1 1490
* 586 5
+ 7124 17
= 7125 1
= 1 378
refl 127
law 7128
subst 7127 127 261 1490 7129
= 7125 42
= 628 619
spec 66 255 1490
spec 7132 1 7133
refl 477
law 7135
subst 7131 476 260 7134 7136
subst 7126 261 127 7130 7137
mp 478 7123 7138
intro 7139
mp 6978 1490 7140
intro 7141
gen 7142
mp 264 7122 7143
intro 7144
dne 7145
mp 481 7116 7146
intro 7147
intro 7148
gen 7149
gen 7150
gen 7151
gen 7152
mp 767 7109 7153
intro 7154
imp 728 89
all 7156
+ 296 17
= 724 7158
+ 1 127
= 7160 3333
= 127 112
imp 7161 7162
= 3312 13
= 378 5
imp 7164 7165
all 7166
spec 46 112 1490
spec 7167 17 7168
spec 7163 296 7169
+ 3964 127
= 7171 1
= 249 1
* 719 1
+ 7174 112
+ 3964 112
= 7175 7176
imp 326 3656
imp 121 7178
spec 214 5 1490
spec 7179 1 7180
= 294 719
imp 7182 89
all 7183
imp 7184 89
= 718 923
imp 7186 89
all 7187
imp 7188 89
+ 1049 112
= 7190 249
+ 7174 127
= 7192 249
imp 7193 204
imp 7191 7194
imp 7189 7195
= 1317 1522
imp 7197 89
all 7198
imp 7199 89
+ 1202 127
= 7201 676
* 923 1
+ 7203 378
= 7204 676
imp 7205 204
imp 7202 7206
imp 7200 7207
all 7208
= 1399 1554
imp 7210 89
all 7211
imp 7212 89
+ 1717 378
= 7214 269
* 1522 1
+ 7216 17
= 7217 269
imp 7218 204
imp 7215 7219
imp 7213 7220
all 7221
all 7222
= 718 1609
imp 7224 89
all 7225
imp 7226 89
+ 2097 112
= 7228 858
* 1554 1
+ 7230 17
= 7231 858
imp 7232 204
imp 7229 7233
imp 7227 7234
all 7235
all 7236
all 7237
= 724 1269
= 727 1269
imp 7240 204
imp 7239 7241
imp 723 7242
all 7243
all 7244
all 7245
all 7246
spec 736 378 1490
spec 7247 127 7248
spec 7238 17 7249
spec 7223 112 7250
spec 7209 1 7251
spec 7196 5 7252
mp 7185 7253 1490
mp 728 7254 1490
mp 725 7255 1490
mp 108 7181 7256
= 1317 923
imp 7258 89
all 7259
imp 7260 89
= 7171 249
= 7175 249
imp 7263 326
imp 7262 7264
imp 7261 7265
= 1399 1522
imp 7267 89
all 7268
imp 7269 89
+ 1202 378
= 7271 676
+ 7203 127
= 7273 676
imp 7274 204
imp 7272 7275
imp 7270 7276
all 7277
= 1523 1554
imp 7279 89
all 7280
imp 7281 89
+ 1717 249
= 7283 269
imp 7284 7219
imp 7282 7285
all 7286
all 7287
spec 7238 112 7249
spec 7288 17 7289
spec 7278 5 7290
spec 7266 1 7291
mp 723 7292 1490
mp 725 7293 1490
mp 728 7294 1490
mp 204 7257 7295
subst 2370 5 1 7296 2378
subst 2228 1 5 7297 2230
refl 7158
law 7299
subst 7177 5 1 7298 7300
= 1 7190
refl 727
law 7303
subst 7302 727 378 1490 7304
subst 7173 727 7158 7301 7305
subst 7172 378 7158 7306 1490
mp 7159 7170 7307
mp 3836 1490 7308
intro 7309
gen 7310
mp 7157 1490 7311
intro 7312
dne 7313
mp 37 1490 7314
intro 7315
gen 7316
mp 745 1490 7317
intro 7318
dne 7319
intro 7320
mp 753 1490 1490
intro 7322
intro 7323
mp 755 1490 7324
intro 7325
dne 7326
mp 753 7321 7327
intro 7328
mp 461 1490 1490
intro 7330
intro 7331
mp 755 1490 7332
intro 7333
dne 7334
mp 461 7329 7335
intro 7336
mp 756 7337 1490
intro 7338
mp 746 1490 1490
intro 7340
intro 7341
mp 748 1490 7342
intro 7343
dne 7344
mp 746 7339 7345
intro 7346
mp 741 1490 1490
intro 7348
intro 7349
mp 748 1490 7350
intro 7351
dne 7352
mp 741 7347 7353
intro 7354
mp 749 7355 1490
intro 7356
intro 7357
gen 7358
gen 7359
gen 7360
gen 7361
mp 762 7155 7362
intro 7363
s 7171
+ 7365 1
= 7366 7171
imp 7367 89
all 7368
imp 7369 89
spec 181 724 1490
+ 7190 1
= 7372 7171
imp 7373 89
all 7374
imp 7375 89
= 7366 7190
imp 7377 89
all 7378
imp 7379 89
+ 4333 378
s 7381
+ 7382 1
* 923 17
+ 7384 127
= 7383 7385
imp 7386 89
all 7387
imp 7388 89
+ 7385 1
= 7390 5
imp 7391 89
all 7392
imp 7393 89
= 7383 5
imp 7395 89
all 7396
imp 7397 89
imp 7394 7398
imp 7389 7399
* 1522 127
+ 7401 249
s 7402
+ 7403 1
= 7404 17
imp 7405 89
all 7406
imp 7407 89
= 7404 5
imp 7409 89
all 7410
imp 7411 89
imp 108 7412
imp 7408 7413
all 7414
s 724
spec 125 7416 1490
spec 7415 727 7417
spec 7400 724 7418
+ 3964 719
+ 7420 1
= 7421 7190
imp 7422 89
all 7423
imp 7424 89
= 7366 7420
imp 7426 89
all 7427
imp 7428 89
+ 4333 923
= 7383 7430
imp 7431 89
all 7432
imp 7433 89
+ 7430 1
= 7435 5
imp 7436 89
all 7437
imp 7438 89
imp 7439 7398
imp 7434 7440
+ 296 295
spec 7415 7442 7417
spec 7441 727 7443
+ 3964 295
+ 7445 1
= 7446 7420
imp 7447 89
all 7448
imp 7449 89
= 7366 7445
imp 7451 89
all 7452
imp 7453 89
+ 4333 719
= 7383 7455
imp 7456 89
all 7457
imp 7458 89
+ 7455 1
= 7460 5
imp 7461 89
all 7462
imp 7463 89
imp 7464 7398
imp 7459 7465
+ 296 293
spec 7415 7467 7417
spec 7466 7442 7468
= 7416 7467
= 7365 1
imp 7471 7398
spec 110 7416 1490
spec 7472 7467 7473
= 1 7445
addS 296 112
law 7476
refl 7467
law 7478
subst 7475 7467 7416 7477 7479
mp 7470 7474 7480
mp 7454 7469 7481
+ 3964 1
= 7483 3964
imp 7484 89
all 7485
imp 7486 89
+ 4333 1
= 7488 4333
imp 7489 89
all 7490
imp 7491 89
= 1317 5
imp 7493 89
all 7494
imp 7495 89
+ 4333 5
= 7460 7497
imp 7498 89
all 7499
imp 7500 89
imp 7496 7501
imp 7492 7502
+ 7401 1
= 7504 7401
imp 7505 89
all 7506
imp 7507 89
+ 7401 17
+ 7509 1
+ 7401 5
= 7510 7511
imp 7512 89
all 7513
imp 7514 89
imp 108 7515
imp 7508 7516
all 7517
+ 5394 1
= 7519 112
imp 7520 89
all 7521
imp 7522 89
+ 5394 17
+ 7524 1
= 7525 135
imp 7526 89
all 7527
imp 7528 89
imp 108 7529
imp 7523 7530
all 7531
all 7532
spec 144 296 1490
spec 7533 296 7534
spec 7518 293 7535
spec 7503 295 7536
spec 92 296 1490
mp 7487 7537 7538
mp 723 7539 1490
mp 7450 7482 7540
mp 7429 7444 7541
+ 1049 1
= 7543 7190
imp 7544 89
all 7545
imp 7546 89
= 7421 1049
imp 7548 89
all 7549
imp 7550 89
= 7435 7384
imp 7552 89
all 7553
imp 7554 89
+ 7384 1
= 7556 5
imp 7557 89
all 7558
imp 7559 89
imp 7560 7439
imp 7555 7561
+ 7401 1522
+ 7563 1
= 7564 17
imp 7565 89
all 7566
imp 7567 89
= 7564 5
imp 7569 89
all 7570
imp 7571 89
imp 108 7572
imp 7568 7573
all 7574
spec 125 7442 1490
spec 7575 726 7576
spec 7562 727 7577
* 719 168
+ 7579 1
= 7580 1049
imp 7581 89
all 7582
imp 7583 89
= 7421 7579
imp 7585 89
all 7586
imp 7587 89
* 923 293
= 7435 7589
imp 7590 89
all 7591
imp 7592 89
+ 7589 1
= 7594 5
imp 7595 89
all 7596
imp 7597 89
imp 7598 7439
imp 7593 7599
* 295 6
spec 7575 7601 7576
spec 7600 726 7602
= 7442 7601
= 7420 1
imp 7605 7439
spec 110 7442 1490
spec 7606 7601 7607
= 1 7579
mulS 295 5
law 7610
refl 7601
law 7612
subst 7609 7601 7442 7611 7613
mp 7604 7608 7614
mp 7588 7603 7615
= 7594 1202
imp 7617 89
all 7618
imp 7619 89
imp 4162 7620
imp 4332 7621
= 1523 1522
imp 7623 89
all 7624
imp 7625 89
* 1522 17
+ 7627 1
= 7628 1717
imp 7629 89
all 7630
imp 7631 89
imp 108 7632
imp 7626 7633
all 7634
= 5293 112
imp 7636 89
all 7637
imp 7638 89
* 1554 17
+ 7640 1
= 7641 148
imp 7642 89
all 7643
imp 7644 89
imp 108 7645
imp 7639 7646
all 7647
all 7648
spec 157 295 1490
spec 7649 295 7650
spec 7635 6 7651
spec 7622 1 7652
mp 4328 7653 4366
mp 186 7654 1490
mp 7584 7616 7655
mp 7551 7578 7656
= 727 727
spec 7545 17 1490
mp 7658 7659 7304
intro 7660
mp 7547 7657 7661
mp 7425 7542 7662
mp 7380 7419 7663
= 727 724
= 7190 1
imp 7666 7394
spec 110 727 1490
spec 7667 724 7668
= 1 7171
refl 724
law 7671
subst 7670 724 378 1490 7672
subst 7666 378 724 7673 1490
mp 7665 7669 7674
mp 7376 7664 7675
mp 7370 7371 7676
intro 7677
imp 204 89
spec 716 1 1490
spec 715 5 7680
mp 7679 7681 1490
mp 186 7678 7682
intro 7683
dne 7684
intro 7685
intro 7686
intro 7687
gen 7688
gen 7689
gen 7690
gen 7691
gen 7692
gen 7693
mp 737 7364 7694
intro 7695
imp 2228 89
spec 210 1 1490
spec 209 5 7698
imp 447 326
spec 206 5 1490
spec 7700 1 7701
mp 200 7702 1490
mp 204 7699 7703
imp 3656 121
spec 110 5 1490
spec 7705 1 7706
subst 2228 1 5 1490 2230
mp 104 7707 7708
mp 108 1490 7709
intro 7710
mp 7697 7704 7711
intro 7712
gen 7713
gen 7714
mp 717 7696 7715
intro 7716
+ 5 260
= 7718 127
spec 6549 260 1490
* 5 586
+ 17 7721
= 7722 1
= 25 42
spec 15 5 1490
spec 7724 260 7725
subst 7723 261 127 7130 7726
mp 7719 7720 7727
intro 7728
mp 6551 1490 7729
intro 7730
gen 7731
mp 264 7122 7732
intro 7733
dne 7734
intro 7735
gen 7736
gen 7737
gen 7738
gen 7739
mp 714 7717 7740
intro 7741
= 7 127
imp 7743 89
all 7744
imp 7745 89
* 6 378
s 7747
* 7748 1
* 6395 17
s 7750
= 7749 7751
imp 7752 89
all 7753
imp 7754 89
imp 7746 7755
all 7756
imp 7757 89
all 7758
imp 204 526
imp 358 7760
all 7761
* 6 249
s 7763
* 7764 1
* 4993 17
s 7766
= 7765 7767
imp 7768 89
all 7769
imp 7770 89
imp 581 7771
all 7772
imp 7773 89
all 7774
imp 7775 89
imp 7762 7776
imp 518 7777
spec 600 17 1490
spec 7778 5 7779
mp 651 7780 1490
mp 658 7781 1490
+ 6400 112
= 5 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 6985 7788
imp 7789 89
imp 834 6037
imp 253 7791
all 7792
all 7793
imp 7794 89
imp 7790 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
s 7124
* 585 378
+ 7802 17
* 7801 7803
+ 378 7804
= 7805 620
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 618 7810
imp 7811 89
* 6426 112
s 7813
* 6425 676
+ 7815 127
* 7814 7816
+ 676 7817
= 7818 678
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 675 7823
imp 7824 89
imp 685 7825
imp 669 7826
all 7827
all 7828
imp 7829 89
imp 7812 7830
imp 7831 89
s 476
* 254 127
+ 7834 5
* 7833 7835
+ 127 7836
spec 7798 7837 1490
= 25 585
imp 7839 89
all 7840
imp 7841 89
imp 121 5221
spec 175 5 1490
spec 7843 254 7844
= 128 585
imp 7846 89
all 7847
imp 7848 89
= 25 127
imp 7850 89
all 7851
imp 7852 89
= 113 378
imp 7854 89
all 7855
imp 7856 89
imp 5823 121
imp 7857 7858
= 128 17
imp 7860 89
all 7861
imp 7862 89
imp 108 790
imp 7863 7864
all 7865
spec 125 5 1490
spec 7866 112 7867
spec 7859 254 7868
mp 7853 7869 1490
+ 4891 1
= 7871 585
imp 7872 89
all 7873
imp 7874 89
= 128 4891
imp 7876 89
all 7877
imp 7878 89
* 51 378
= 1330 7880
imp 7881 89
all 7882
imp 7883 89
+ 7880 1
= 7885 5
imp 7886 89
all 7887
imp 7888 89
imp 7889 5823
imp 7884 7890
= 1356 17
imp 7892 89
all 7893
imp 7894 89
imp 108 5830
imp 7895 7896
all 7897
spec 125 112 1490
spec 7898 4461 7899
spec 7891 254 7900
= 112 4461
imp 3837 5823
spec 110 112 1490
spec 7903 4461 7904
= 1 4891
spec 56 112 1490
refl 4461
law 7908
subst 7906 4461 112 7907 7909
mp 7902 7905 7910
mp 7879 7901 7911
= 128 127
imp 7913 89
all 7914
imp 7915 89
= 222 293
imp 7917 89
all 7918
imp 7919 89
= 222 295
imp 7921 89
all 7922
imp 7923 89
= 7885 296
imp 7925 89
all 7926
imp 7927 89
imp 5823 7928
imp 7924 7929
= 222 719
imp 7931 89
all 7932
imp 7933 89
+ 4050 1
= 7935 1049
imp 7936 89
all 7937
imp 7938 89
imp 108 7939
imp 7934 7940
all 7941
= 7935 148
imp 7943 89
all 7944
imp 7945 89
imp 108 7946
imp 651 7947
all 7948
all 7949
spec 157 51 1490
spec 7950 168 7951
spec 7942 112 7952
spec 7930 112 7953
spec 414 17 1490
mp 7920 7954 7955
spec 92 112 1490
mp 7916 7956 7957
mp 7875 7912 7958
mp 7849 7870 7959
mp 7842 7845 7960
mp 618 1490 7961
* 1 7835
+ 7963 127
* 7964 255
+ 7965 5
= 7837 7966
spec 7807 7964 1490
s 628
* 7969 7803
+ 378 7970
* 1 7803
+ 7972 378
* 7973 586
+ 7974 17
= 7971 7975
s 6986
* 6394 249
+ 7978 5
* 7977 7979
+ 249 7980
* 1 7979
+ 7982 249
* 7983 6395
+ 7984 5
= 7981 7985
all 7986
s 7009
* 6425 17
+ 7989 5
* 7988 7990
+ 17 7991
* 1 7990
+ 7993 17
* 7994 6426
+ 7995 5
= 7992 7996
all 7997
all 7998
spec 613 254 1490
spec 7999 127 8000
spec 7987 5 8001
spec 7976 1 8002
mp 7967 7968 8003
intro 8004
mp 7809 7962 8005
intro 8006
mp 7812 1490 8007
= 7064 7817
imp 8009 89
all 8010
imp 8011 89
* 5556 1
= 8013 5
imp 8014 89
all 8015
imp 8016 89
+ 269 5
= 8018 5593
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 5592 8023
imp 8024 89
imp 8017 8025
imp 5600 8026
+ 7978 112
* 7751 8028
= 169 5602
imp 8030 89
all 8031
imp 8032 89
+ 5607 17
= 858 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
* 5602 1
= 8042 5
imp 8043 89
all 8044
imp 8045 89
+ 858 5
= 8047 8034
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8033 8052
imp 8053 89
imp 8046 8054
imp 8041 8055
all 8056
= 169 6162
imp 8058 89
all 8059
imp 8060 89
+ 6167 17
= 1269 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8061 8067
imp 8068 89
* 6162 1
= 8070 5
imp 8071 89
all 8072
imp 8073 89
+ 1269 5
= 8075 8062
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8061 8080
imp 8081 89
imp 8074 8082
imp 8069 8083
all 8084
all 8085
= 1364 620
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 618 8091
imp 8092 89
+ 1364 5
= 8094 620
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 618 8099
imp 8100 89
imp 632 8101
imp 8093 8102
all 8103
all 8104
all 8105
spec 646 249 1490
spec 8106 378 8107
spec 8086 5 8108
spec 8057 1 8109
spec 8027 8029 8110
mp 685 8111 1490
= 7064 7814
imp 8113 89
all 8114
imp 8115 89
* 923 676
s 8117
* 8118 127
s 8119
= 8013 8120
imp 8121 89
all 8122
imp 8123 89
* 8120 5
= 8013 8125
imp 8126 89
all 8127
imp 8128 89
imp 8124 8129
= 8042 17
imp 8131 89
all 8132
imp 8133 89
= 8042 69
imp 8135 89
all 8136
imp 8137 89
imp 8134 8138
all 8139
spec 435 7748 1490
spec 8140 7751 8141
spec 8130 8028 8142
= 7 249
imp 8144 89
all 8145
imp 8146 89
* 6 676
s 8148
* 8149 1
= 8150 8120
imp 8151 89
all 8152
imp 8153 89
imp 8147 8154
spec 8155 5 1490
mp 669 8156 1490
mp 8116 8143 8157
mp 8012 8112 8158
intro 8159
intro 8160
gen 8161
gen 8162
mp 7829 8008 8163
intro 8164
mp 7832 7838 8165
intro 8166
mp 7800 1490 8167
intro 8168
gen 8169
mp 7759 7782 8170
intro 8171
dne 8172
intro 8173
intro 8174
intro 8175
gen 8176
gen 8177
gen 8178
gen 8179
mp 709 7742 8180
intro 8181
mp 618 1490 1490
intro 8183
intro 8184
mp 626 1490 8185
intro 8186
dne 8187
mp 618 1490 8188
mp 624 1490 1490
intro 8190
intro 8191
mp 626 1490 8192
intro 8193
dne 8194
+ 249 17
= 8196 7783
imp 8197 89
all 8198
imp 8199 89
= 6986 17
imp 8201 89
all 8202
+ 676 112
+ 6431 127
= 8204 8205
imp 8206 89
all 8207
imp 8208 89
* 8 6395
+ 8210 112
= 8196 8211
spec 8207 8 1490
* 18 6426
+ 8214 127
= 3333 8215
* 5 6395
+ 8217 112
= 1 676
refl 249
law 8220
subst 8219 249 8218 1490 8221
* 17 6426
+ 8223 127
+ 8224 1
= 8225 8215
* 6426 5
= 1 8227
refl 6986
law 8229
subst 8228 6986 17 1490 8230
subst 3840 17 6986 8231 3848
+ 8224 8227
= 8233 1
* 127 378
* 1 8235
* 5 8235
+ 379 112
+ 8237 8238
+ 5 8239
+ 1535 8240
+ 8236 8241
+ 1 8242
= 1 8215
= 8215 1
+ 8237 379
+ 5 8246
+ 1535 8247
+ 8236 8248
+ 1 8249
+ 8250 112
* 378 249
* 5 8252
* 17 8252
+ 8254 3838
+ 17 8255
+ 971 8256
+ 8253 8257
+ 5 8258
+ 8259 127
= 8260 1
+ 8249 112
+ 1 8262
+ 8258 127
+ 5 8264
= 8265 8
= 8264 1
+ 8248 112
+ 8236 8268
+ 8257 127
+ 8253 8270
+ 8253 1
= 8271 8272
= 8270 1
+ 8247 112
+ 1535 8275
+ 8256 127
+ 971 8277
= 8278 1501
= 8277 1
+ 8246 112
+ 5 8281
+ 8255 127
+ 17 8283
= 8284 25
+ 8255 1
+ 3838 1
+ 8254 8287
= 8286 8288
* 249 676
* 112 8290
+ 8291 5
+ 8292 1
+ 8291 8
= 8293 8294
all 8295
spec 23 8237 1490
spec 8296 379 8297
spec 8289 112 8298
refl 8282
law 8300
subst 8285 8281 8239 8299 8301
+ 8256 1
+ 17 8286
= 8303 8304
+ 112 8
= 159 8306
all 8307
spec 23 5 1490
spec 8308 8246 8309
spec 8305 112 8310
subst 8280 8282 8240 8302 8311
refl 8276
law 8313
subst 8279 8275 8240 8312 8314
+ 8257 1
+ 971 8303
= 8316 8317
+ 1506 5
+ 8319 1
+ 1506 8
= 8320 8321
all 8322
spec 23 1535 1490
spec 8323 8247 8324
spec 8318 112 8325
subst 8274 8276 8241 8315 8326
refl 8269
law 8328
subst 8273 8268 8241 8327 8329
+ 8258 1
+ 8253 8316
= 8331 8332
* 17 8290
+ 8334 5
+ 8335 1
+ 8334 8
= 8336 8337
all 8338
spec 23 8236 1490
spec 8339 8248 8340
spec 8333 112 8341
subst 8267 8269 8242 8330 8342
refl 8263
law 8344
subst 8266 8262 8242 8343 8345
+ 8259 1
+ 5 8331
= 8347 8348
spec 23 1 1490
spec 22 8249 8350
spec 8349 112 8351
subst 8261 8263 8243 8346 8352
= 8215 7160
= 8214 1
+ 8235 378
+ 51 8356
* 13 8357
+ 5 17
+ 8252 249
+ 51 8360
* 8359 8361
= 8362 1
+ 8236 1535
+ 1 8364
+ 8365 8247
+ 8253 971
+ 5 8367
+ 8368 8256
= 8369 1
+ 8364 8247
+ 1 8371
+ 8367 8256
+ 5 8373
= 8374 8
+ 8367 1
+ 8253 1501
= 8376 8377
spec 8339 1535 8340
spec 8378 8247 8379
refl 8372
law 8381
subst 8375 8371 8249 8380 8382
+ 8368 1
+ 5 8376
= 8384 8385
spec 22 8364 8350
spec 8386 8247 8387
subst 8370 8372 8250 8383 8388
* 1 8357
* 5 8357
+ 8390 8391
* 5 8361
* 17 8361
+ 8393 8394
= 8395 1
+ 8365 8391
+ 8368 8394
= 8398 8384
= 8394 1
* 5 51
* 5 8356
+ 8401 8402
* 17 51
* 17 8360
+ 8404 8405
= 8406 1
+ 5 8402
+ 17 8405
= 8409 25
+ 8252 1
* 17 8411
+ 8254 70
= 8412 8413
* 112 8
+ 148 424
= 8415 8416
all 8417
spec 74 5 1490
spec 8418 8235 8419
spec 8414 378 8420
refl 8408
law 8422
subst 8410 8402 8246 8421 8423
+ 1 8405
= 8406 8425
refl 8403
law 8427
subst 8426 8401 5 3046 8428
subst 8407 8408 8247 8424 8429
* 17 222
+ 8404 70
= 8431 8432
spec 8418 51 8419
spec 8433 8356 8434
subst 8400 8403 8247 8430 8435
refl 8397
law 8437
subst 8399 8391 8247 8436 8438
+ 1 8394
= 8395 8440
= 8393 1
* 1 8356
+ 52 8443
* 5 8360
+ 8401 8445
= 8446 1
+ 1 8443
+ 5 8445
= 8449 8
* 5 8411
+ 8253 59
= 8451 8452
spec 74 1 1490
spec 73 8235 8454
spec 8453 378 8455
refl 8448
law 8457
subst 8450 8443 8364 8456 8458
+ 1 8445
= 8446 8460
spec 53 1 1490
refl 8444
law 8463
subst 8461 52 1 8462 8464
subst 8447 8448 8365 8459 8465
* 5 222
+ 8401 59
= 8467 8468
spec 73 51 8454
spec 8469 8356 8470
subst 8442 8444 8365 8466 8471
refl 8392
law 8473
subst 8441 8390 8365 8472 8474
subst 8396 8397 8366 8439 8475
* 8359 1
+ 59 70
= 8477 8478
spec 80 1 1490
spec 79 5 8480
spec 8479 8357 8481
subst 8363 8392 8366 8476 8482
subst 8363 8366 8250 8389 8483
* 13 6395
* 8359 6426
= 8486 8477
= 6426 1
+ 8356 51
+ 8360 51
= 8490 1
+ 51 378
+ 8235 8492
+ 8252 222
+ 51 8411
= 8494 8495
+ 8290 8
+ 8290 1
+ 5 8498
= 8497 8499
all 8500
spec 34 8235 1490
spec 8501 51 8502
spec 8496 378 8503
+ 8235 3376
+ 249 51
+ 8252 8506
= 8507 8411
+ 1 249
= 1356 8509
spec 15 378 1490
spec 8510 51 8511
refl 8505
law 8513
subst 8508 3376 8492 8512 8514
+ 8360 1
+ 8252 1356
= 8516 8517
+ 8290 5
+ 8519 1
= 8520 8497
all 8521
spec 23 8235 1490
spec 8522 378 8523
spec 8518 51 8524
subst 8491 8505 8493 8515 8525
subst 8491 8493 8357 8504 8526
s 8356
= 1 8490
+ 8356 0
s 8530
+ 8360 0
s 8532
= 8533 193
add0 8356
law 8535
refl 8531
law 8537
subst 8534 8530 8356 8536 8538
addS 8356 0
law 8540
subst 8491 8531 8528 8539 8541
refl 8489
law 8543
subst 8529 8489 8528 8542 8544
= 6426 193
= 6425 1
* 3362 378
* 8492 249
= 8549 1
+ 378 8235
spec 8510 8235 8511
+ 7880 8235
* 51 249
+ 8554 8252
+ 1 8252
= 8555 8556
spec 56 378 1490
refl 8553
law 8559
subst 8557 7880 378 8558 8560
* 8492 1
+ 55 2421
= 8562 8563
+ 51 5
* 8565 1
+ 55 59
= 8566 8567
all 8568
spec 80 51 1490
spec 8569 127 8570
spec 8564 378 8571
subst 8550 8553 8551 8561 8572
subst 8550 8551 8356 8552 8573
= 6425 3105
= 719 1
= 1 3376
= 3376 1
+ 127 0
s 8579
= 2957 193
add0 127
law 8582
refl 8580
law 8584
subst 8581 8579 127 8583 8585
addS 127 0
law 8587
subst 8578 8580 295 8586 8588
refl 3374
law 8590
subst 8577 3374 295 8589 8591
subst 8576 3374 3362 3379 8592
refl 6394
law 8594
subst 8575 295 3362 8593 8595
subst 8547 8548 8356 8574 8596
refl 6395
law 8598
subst 8546 6394 8356 8597 8599
subst 8488 8528 8489 8545 8600
subst 8488 8489 8357 8527 8601
refl 8485
law 8603
subst 8487 6395 8357 8602 8604
= 8214 6431
spec 7724 1 7725
refl 8210
law 8608
subst 8606 8 13 8607 8609
subst 8355 8485 8358 8605 8610
subst 8355 8358 8250 8484 8611
refl 8211
law 8613
subst 8354 8210 8250 8612 8614
subst 8245 8251 8243 8353 8615
subst 8244 8211 8243 8616 8614
+ 8240 8365
+ 3838 127
+ 8254 8619
+ 17 8620
+ 8621 8368
= 8622 1
+ 1535 8239
+ 8236 8624
+ 1 8625
+ 5 8626
+ 971 8620
+ 8253 8628
+ 5 8629
+ 17 8630
= 8631 1
+ 5 8625
+ 1 8633
+ 17 8629
+ 5 8635
= 8636 8
= 8635 1
+ 5 8624
+ 8236 8639
+ 17 8628
+ 8253 8641
= 8642 8272
+ 17 1501
+ 971 25
= 8644 8645
+ 5 113
= 8306 8647
all 8648
spec 34 5 1490
spec 8649 1535 8650
spec 8646 8239 8651
refl 8640
law 8653
subst 8643 8639 8241 8652 8654
+ 17 8272
+ 8253 25
= 8656 8657
spec 8649 8236 8650
spec 8658 8624 8659
subst 8638 8640 8242 8655 8660
refl 8634
law 8662
subst 8637 8633 8242 8661 8663
spec 8649 1 8650
spec 32 8625 8665
subst 8632 8634 8243 8664 8666
+ 8239 8365
+ 5 8668
+ 8620 8368
+ 17 8670
= 8671 25
= 8670 1
+ 1535 8238
+ 8236 8674
+ 1 8675
+ 8237 8676
+ 971 8619
+ 8253 8678
+ 5 8679
+ 8254 8680
= 8681 1
+ 8237 8675
+ 1 8683
+ 8254 8679
+ 5 8685
= 8686 8
= 8685 1
+ 8237 8674
+ 8236 8689
+ 8254 8678
+ 8253 8691
= 8692 8272
+ 8254 1501
+ 8254 1
+ 971 8695
= 8694 8696
+ 8291 1
+ 5 8698
= 8294 8699
all 8700
spec 34 8237 1490
spec 8701 1535 8702
spec 8697 8238 8703
refl 8690
law 8705
subst 8693 8689 8624 8704 8706
+ 8254 8272
+ 8253 8695
= 8708 8709
spec 8701 8236 8702
spec 8710 8674 8711
subst 8688 8690 8625 8707 8712
refl 8684
law 8714
subst 8687 8683 8625 8713 8715
+ 8254 8
+ 5 8695
= 8717 8718
spec 8701 1 8702
spec 8719 8675 8720
subst 8682 8684 8626 8716 8721
+ 8238 8365
+ 8237 8723
+ 8619 8368
+ 8254 8725
= 8726 8695
= 8725 1
+ 1535 112
+ 8236 8729
+ 1 8730
+ 379 8731
+ 971 127
+ 8253 8733
+ 5 8734
+ 3838 8735
= 8736 1
+ 379 8730
+ 1 8738
+ 3838 8734
+ 5 8740
= 8741 8
= 8740 1
+ 379 8729
+ 8236 8744
+ 3838 8733
+ 8253 8746
= 8747 8272
+ 3838 1501
+ 971 8287
= 8749 8750
+ 4612 8
+ 4612 1
+ 5 8753
= 8752 8754
all 8755
spec 34 379 1490
spec 8756 1535 8757
spec 8751 112 8758
refl 8745
law 8760
subst 8748 8744 8674 8759 8761
+ 3838 8272
+ 8253 8287
= 8763 8764
spec 8756 8236 8757
spec 8765 8729 8766
subst 8743 8745 8675 8762 8767
refl 8739
law 8769
subst 8742 8738 8675 8768 8770
+ 3838 8
+ 5 8287
= 8772 8773
spec 8756 1 8757
spec 8774 8730 8775
subst 8737 8739 8676 8771 8776
+ 112 8365
+ 379 8778
+ 127 8368
+ 3838 8780
= 8781 8287
= 8780 1
+ 112 8364
+ 1 8784
+ 127 8367
+ 5 8786
= 8787 8
= 8786 1
+ 112 1535
+ 8236 8790
+ 127 971
+ 8253 8792
= 8793 8272
= 128 7160
spec 15 112 1490
spec 8795 1535 8796
refl 8791
law 8798
subst 8794 8790 8729 8797 8799
+ 127 8272
+ 8253 128
= 8801 8802
+ 378 8
+ 5 1330
= 8804 8805
all 8806
spec 34 112 1490
spec 8807 8236 8808
spec 8803 1535 8809
subst 8789 8791 8730 8800 8810
refl 8785
law 8812
subst 8788 8784 8730 8811 8813
spec 8807 1 8808
spec 3369 8364 8815
subst 8783 8785 8731 8814 8816
refl 8779
law 8818
subst 8782 8778 8731 8817 8819
+ 8619 1
+ 3838 128
= 8821 8822
+ 4612 5
+ 8824 1
= 8825 8752
all 8826
spec 23 379 1490
spec 8827 112 8828
spec 8823 8365 8829
subst 8728 8779 8732 8820 8830
subst 8728 8732 8676 8777 8831
refl 8724
law 8833
subst 8727 8723 8676 8832 8834
+ 8620 1
+ 8254 8821
= 8836 8837
spec 8296 8238 8297
spec 8838 8365 8839
subst 8673 8724 8677 8835 8840
subst 8673 8677 8626 8722 8841
refl 8669
law 8843
subst 8672 8668 8626 8842 8844
+ 8621 1
+ 17 8836
= 8846 8847
spec 8308 8239 8309
spec 8848 8365 8849
subst 8623 8669 8627 8845 8850
subst 8623 8627 8243 8667 8851
+ 8240 6986
+ 8621 8227
= 8854 8846
= 8227 1
* 8357 1
* 8361 5
= 8858 1
* 8356 1
+ 55 8860
* 8360 5
+ 234 8862
= 8863 1
+ 1 8860
+ 5 8862
= 8866 8
= 8862 1
* 8235 1
+ 8869 2421
* 8252 5
* 249 5
+ 8871 8872
= 8873 1
+ 8236 2421
+ 8253 8872
= 8876 8272
* 249 1
= 8878 3105
spec 66 378 1490
spec 8879 1 8880
refl 8875
law 8882
subst 8877 2421 1535 8881 8883
+ 1 8872
= 8873 8885
= 8871 1
* 127 1535
* 378 971
= 8889 1
* 2323 378
* 379 1
* 5 2421
= 8892 8893
spec 85 127 3235
spec 8894 378 8895
* 2416 378
* 3249 249
= 8898 3105
= 2421 1535
spec 66 127 1490
spec 8900 1 8901
refl 8897
law 8903
subst 8899 2416 2323 8902 8904
= 1 8898
* 8872 1
* 249 59
= 8907 8908
all 8909
spec 86 127 1490
spec 8910 1 8911
spec 3252 378 8912
subst 8906 8897 8888 8913 8904
subst 8890 8897 8891 8905 8914
subst 8890 8891 8236 8896 8915
* 127 2421
* 378 8872
= 8918 2421
refl 8917
law 8920
subst 8919 2421 1535 8881 8921
* 8252 1
* 378 8878
= 8923 8924
spec 8910 378 8911
spec 8925 1 8926
subst 8887 8917 8888 8922 8927
subst 8887 8888 8236 8916 8928
refl 8870
law 8930
subst 8886 8869 8236 8929 8931
subst 8874 8875 8364 8884 8932
* 8360 1
+ 8923 8878
= 8934 8935
* 8519 1
* 8290 1
+ 8938 59
= 8937 8939
all 8940
spec 80 8235 1490
spec 8941 378 8942
spec 8936 1 8943
subst 8868 8870 8364 8933 8944
refl 8865
law 8946
subst 8867 8860 8364 8945 8947
+ 1 8862
= 8863 8949
spec 56 1 1490
refl 8861
law 8952
subst 8950 55 1 8951 8953
subst 8864 8865 8365 8948 8954
* 8361 1
+ 55 8934
= 8956 8957
spec 8569 8356 8570
spec 8958 1 8959
subst 8859 8861 8365 8955 8960
= 8227 64
subst 8962 6395 8357 8602 8230
subst 8856 8857 8365 8961 8963
refl 8853
law 8965
subst 8855 6986 8365 8964 8966
+ 1 8227
= 8233 8968
= 8224 1
= 8224 7160
= 8223 1
= 8223 70
refl 8217
law 8974
subst 8973 6395 8357 8602 8975
subst 8972 8391 8247 8436 8976
refl 8218
law 8978
subst 8971 8217 8247 8977 8979
subst 8970 8275 8240 8312 8980
+ 8218 6986
refl 8982
law 8983
subst 8969 8218 8240 8981 8984
subst 8234 8853 8618 8967 8985
subst 8234 8618 8243 8852 8986
subst 8234 8243 8211 8617 8987
subst 8226 6986 17 8232 8988
subst 8216 8218 249 8222 8989
mp 8212 8213 8990
intro 8991
mp 8209 1490 8992
intro 8993
gen 8994
mp 8203 1490 8995
intro 8996
dne 8997
mp 8200 1490 8998
intro 8999
gen 9000
mp 623 8195 9001
intro 9002
dne 9003
mp 637 8189 9004
intro 9005
intro 9006
intro 9007
gen 9008
gen 9009
gen 9010
gen 9011
gen 9012
mp 647 8182 9013
intro 9014
+ 2953 17
* 297 9016
+ 112 9017
= 9018 1
* 5 112
* 1 9020
* 17 112
* 1 9022
* 112 112
* 17 9024
* 1 9025
+ 17 9022
+ 5 9027
+ 9026 9028
+ 9023 9029
+ 9021 9030
+ 64 9031
* 5 9016
+ 9033 112
* 9034 295
+ 9035 17
= 1 9036
= 9036 1
+ 9026 9027
+ 9023 9039
+ 9021 9040
+ 64 9041
+ 9042 5
* 5 17
* 5 4751
* 112 127
* 5 9046
* 127 127
* 112 9048
* 5 9049
+ 112 9046
+ 9050 9051
+ 9047 9052
+ 9045 9053
+ 9044 9054
+ 9055 17
= 9056 1
+ 9041 5
+ 64 9058
+ 9054 17
+ 9044 9060
+ 9044 1
= 9061 9062
= 9060 1
+ 9040 5
+ 9021 9065
+ 9053 17
+ 9045 9067
+ 9045 1
= 9068 9069
= 9067 1
+ 9039 5
+ 9023 9072
+ 9052 17
+ 9047 9074
+ 9047 1
= 9075 9076
= 9074 1
+ 9027 5
+ 9026 9079
+ 9051 17
+ 9050 9081
+ 9050 1
= 9082 9083
= 9081 1
+ 5 9022
+ 17 9086
+ 112 25
+ 17 113
= 9088 9089
spec 3370 5 3371
spec 9090 9022 9091
+ 9022 5
+ 17 9093
+ 9046 17
+ 112 9095
= 9096 113
+ 9046 1
+ 1 9046
= 9098 9099
spec 15 9022 1490
spec 9100 5 9101
refl 9094
law 9103
subst 9097 9093 9086 9102 9104
+ 9051 1
+ 112 9098
= 9106 9107
spec 3389 9022 3390
spec 9108 5 9109
subst 9085 9094 9087 9105 9110
subst 9085 9087 9028 9092 9111
refl 9080
law 9113
subst 9084 9079 9028 9112 9114
+ 9052 1
+ 9050 9106
= 9116 9117
* 378 378
* 127 9119
* 17 9120
+ 9121 5
+ 9122 1
+ 9121 8
= 9123 9124
all 9125
spec 23 9026 1490
spec 9126 9027 9127
spec 9118 5 9128
subst 9078 9080 9029 9115 9129
refl 9073
law 9131
subst 9077 9072 9029 9130 9132
+ 9053 1
+ 9047 9116
= 9134 9135
* 17 8235
+ 9137 5
+ 9138 1
+ 9137 8
= 9139 9140
all 9141
spec 23 9023 1490
spec 9142 9039 9143
spec 9136 5 9144
subst 9071 9073 9030 9133 9145
refl 9066
law 9147
subst 9070 9065 9030 9146 9148
+ 9054 1
+ 9045 9134
= 9150 9151
* 17 931
+ 9153 5
+ 9154 1
+ 9153 8
= 9155 9156
all 9157
spec 23 9021 1490
spec 9158 9040 9159
spec 9152 5 9160
subst 9064 9066 9031 9149 9161
refl 9059
law 9163
subst 9063 9058 9031 9162 9164
+ 9055 1
+ 9044 9150
= 9166 9167
+ 9093 1
+ 9022 8
= 9169 9170
all 9171
spec 23 64 1490
spec 9172 9041 9173
spec 9168 5 9174
subst 9057 9059 9032 9165 9175
= 9036 42
= 9035 1
+ 9023 17
+ 64 9179
* 9180 3306
+ 9047 112
+ 9044 9182
* 9183 3362
= 9184 1
+ 64 9021
+ 9186 9040
+ 9044 9045
+ 9188 1
+ 9044 9069
= 9189 9190
spec 9172 9021 9173
spec 9191 9040 9192
* 64 3306
* 9179 3306
+ 9194 9195
* 9044 3362
* 9182 3362
+ 9197 9198
= 9199 1
+ 9186 9195
+ 9188 9198
= 9202 9189
= 9198 1
+ 9023 9026
+ 9205 9027
+ 9047 9050
+ 9207 1
+ 9047 9083
= 9208 9209
spec 9142 9026 9143
spec 9210 9027 9211
* 9023 3306
* 17 3306
+ 9213 9214
* 9047 3362
* 112 3362
+ 9216 9217
= 9218 1
+ 9205 9214
+ 9207 9217
= 9221 9208
= 9217 1
+ 8404 9022
* 112 51
+ 9225 9046
= 9226 9099
spec 53 17 1490
refl 9224
law 9229
subst 9227 8404 17 9228 9230
* 112 222
+ 9225 424
= 9232 9233
* 127 8
+ 2518 2416
= 9235 9236
all 9237
spec 74 17 1490
spec 9238 51 9239
spec 9234 112 9240
subst 9223 9224 9027 9231 9241
refl 9220
law 9243
subst 9222 9214 9027 9242 9244
+ 1 9217
= 9218 9246
= 9216 1
* 9023 51
* 9023 112
+ 9249 9250
* 9047 51
* 9047 127
+ 9252 9253
= 9254 1
+ 9023 9250
+ 9047 9253
= 9257 9076
= 9253 1
* 9022 112
* 1 9260
* 9046 127
* 5 9262
= 9263 59
* 9046 1
* 112 2416
= 9265 9266
all 3248
spec 86 17 1490
spec 9268 112 9269
spec 9267 112 9270
refl 9261
law 9272
subst 9264 9260 9025 9271 9273
* 9047 1
* 5 9265
= 9275 9276
spec 85 9022 3235
spec 9277 112 9278
subst 9259 9261 9026 9274 9279
refl 9256
law 9281
subst 9258 9250 9026 9280 9282
+ 1 9253
= 9254 9284
spec 53 9023 1490
refl 9251
law 9287
subst 9285 9249 9023 9286 9288
subst 9255 9256 9205 9283 9289
* 9047 222
+ 9252 9275
= 9291 9292
* 9137 8
* 9137 5
* 9137 1
+ 9295 9296
= 9294 9297
all 9298
spec 74 9023 1490
spec 9299 51 9300
spec 9293 112 9301
subst 9248 9251 9205 9290 9302
refl 9215
law 9304
subst 9247 9213 9205 9303 9305
subst 9219 9220 9206 9245 9306
* 9182 1
+ 9275 424
= 9308 9309
* 9138 1
+ 9296 59
= 9311 9312
all 9313
spec 80 9023 1490
spec 9314 17 9315
spec 9310 3306 9316
subst 9204 9215 9206 9307 9317
subst 9204 9206 9040 9212 9318
refl 9201
law 9320
subst 9203 9195 9040 9319 9321
+ 1 9198
= 9199 9323
= 9197 1
* 64 51
* 64 112
+ 9326 9327
* 9044 51
* 9044 127
+ 9329 9330
= 9331 1
+ 64 9327
+ 9044 9330
= 9334 9062
* 9044 1
* 5 70
= 9336 9337
spec 85 5 3235
spec 9338 112 9339
refl 9333
law 9341
subst 9335 9327 9021 9340 9342
+ 1 9330
= 9331 9344
spec 53 64 1490
refl 9328
law 9347
subst 9345 9326 64 9346 9348
subst 9332 9333 9186 9343 9349
* 9044 222
+ 9329 9336
= 9351 9352
* 9022 8
* 9022 5
* 9022 1
+ 9355 9356
= 9354 9357
all 9358
spec 74 64 1490
spec 9359 51 9360
spec 9353 112 9361
subst 9325 9328 9186 9350 9362
refl 9196
law 9364
subst 9324 9194 9186 9363 9365
subst 9200 9201 9187 9322 9366
* 9183 1
+ 9336 9308
= 9368 9369
* 9093 1
+ 9356 59
= 9371 9372
all 9373
spec 80 64 1490
spec 9374 9179 9375
spec 9370 3306 9376
subst 9185 9196 9187 9367 9377
subst 9185 9187 9042 9193 9378
* 9180 293
* 9183 295
= 9381 9368
= 295 1
spec 8795 51 8796
= 1 3374
= 3374 1
= 8580 193
add0 112
law 9388
refl 3341
law 9390
subst 9387 3079 112 9389 9391
addS 112 0
law 9393
subst 9386 3341 293 9392 9394
refl 3337
law 9396
subst 9385 3337 293 9395 9397
subst 9383 3337 3306 9384 9398
refl 9380
law 9400
subst 9382 293 3306 9399 9401
* 1 295
= 9035 9403
= 9034 1
+ 64 9023
+ 9406 17
+ 9044 9047
+ 9408 1
+ 9044 9076
= 9409 9410
spec 9172 9023 9173
spec 9411 17 9412
= 9034 3333
= 9033 1
* 1 9086
* 5 25
+ 9044 59
= 9417 9418
spec 73 5 8454
spec 9419 9022 9420
= 9033 59
= 9016 1
= 9016 42
spec 3239 17 3240
refl 603
law 9426
subst 9424 507 9022 9425 9427
subst 9423 9093 9086 9102 9428
refl 606
law 9430
subst 9422 603 9086 9429 9431
subst 9415 9416 9406 9421 9432
refl 607
law 9434
subst 9414 606 9406 9433 9435
subst 9405 9407 9180 9413 9436
refl 608
law 9438
subst 9404 607 9180 9437 9439
subst 9178 9380 9181 9402 9440
subst 9178 9181 9042 9379 9441
refl 609
law 9443
subst 9177 608 9042 9442 9444
subst 9038 9043 9032 9176 9445
subst 9037 609 9032 9446 9444
+ 9026 9086
+ 9023 9448
+ 9021 9449
+ 64 9450
+ 17 9451
+ 17 9046
+ 9050 9453
+ 9047 9454
+ 9045 9455
+ 9044 9456
+ 112 9457
= 9458 1
+ 17 9450
+ 64 9460
+ 112 9456
+ 9044 9462
= 9463 9062
= 9462 1
+ 17 9449
+ 9021 9466
+ 112 9455
+ 9045 9468
= 9469 9069
= 9468 1
+ 17 9448
+ 9023 9472
+ 112 9454
+ 9047 9474
= 9475 9076
= 9474 1
+ 9026 9087
+ 112 9453
+ 9050 9479
= 9480 9083
refl 9478
law 9482
subst 9481 9087 9028 9092 9483
+ 112 9083
+ 9050 113
= 9485 9486
spec 3370 9026 3371
spec 9487 9086 9488
subst 9477 9478 9029 9484 9489
refl 9473
law 9491
subst 9476 9472 9029 9490 9492
+ 112 9076
+ 9047 113
= 9494 9495
spec 3370 9023 3371
spec 9496 9448 9497
subst 9471 9473 9030 9493 9498
refl 9467
law 9500
subst 9470 9466 9030 9499 9501
+ 112 9069
+ 9045 113
= 9503 9504
spec 3370 9021 3371
spec 9505 9449 9506
subst 9465 9467 9031 9502 9507
refl 9461
law 9509
subst 9464 9460 9031 9508 9510
+ 112 9062
+ 9044 113
= 9512 9513
spec 3370 64 3371
spec 9514 9450 9515
subst 9459 9461 9032 9511 9516
= 9018 113
= 9017 1
+ 1 1076
+ 51 9520
* 9521 9086
+ 5 327
+ 51 9523
* 9524 9453
= 9525 1
+ 9021 9205
+ 64 9527
+ 9086 9528
+ 9045 9207
+ 9044 9530
+ 9453 9531
= 9532 1
+ 9026 9022
+ 9023 9534
+ 9021 9535
+ 64 9536
+ 5 9537
+ 9050 9046
+ 9047 9539
+ 9045 9540
+ 9044 9541
+ 17 9542
= 9543 1
+ 5 9536
+ 64 9545
+ 17 9541
+ 9044 9547
= 9548 9062
= 9547 1
+ 5 9535
+ 9021 9551
+ 17 9540
+ 9045 9553
= 9554 9069
= 9553 1
+ 5 9534
+ 9023 9557
+ 17 9539
+ 9047 9559
= 9560 9076
+ 17 9083
+ 9050 25
= 9562 9563
spec 8649 9026 8650
spec 9564 9022 9565
refl 9558
law 9567
subst 9561 9557 9448 9566 9568
+ 17 9076
+ 9047 25
= 9570 9571
spec 8649 9023 8650
spec 9572 9534 9573
subst 9556 9558 9449 9569 9574
refl 9552
law 9576
subst 9555 9551 9449 9575 9577
+ 17 9069
+ 9045 25
= 9579 9580
spec 8649 9021 8650
spec 9581 9535 9582
subst 9550 9552 9450 9578 9583
refl 9546
law 9585
subst 9549 9545 9450 9584 9586
+ 17 9062
+ 9044 25
= 9588 9589
spec 8649 64 8650
spec 9590 9536 9591
subst 9544 9546 9451 9587 9592
+ 9022 9528
+ 5 9594
+ 9046 9531
+ 17 9596
= 9597 25
= 9596 1
+ 9022 9527
+ 64 9600
+ 9046 9530
+ 9044 9602
= 9603 9062
= 9602 1
+ 9022 9205
+ 9021 9606
+ 9046 9207
+ 9045 9608
= 9609 9069
= 9608 1
+ 9022 9026
+ 9023 9612
+ 9046 9050
+ 9047 9614
= 9615 9076
spec 9100 9026 9101
refl 9613
law 9618
subst 9616 9612 9534 9617 9619
+ 9046 9076
+ 9047 9098
= 9621 9622
+ 8235 8
+ 8235 1
+ 5 9625
= 9624 9626
all 9627
spec 34 9022 1490
spec 9628 9023 9629
spec 9623 9026 9630
subst 9611 9613 9535 9620 9631
refl 9607
law 9633
subst 9610 9606 9535 9632 9634
+ 9046 9069
+ 9045 9098
= 9636 9637
spec 9628 9021 9629
spec 9638 9205 9639
subst 9605 9607 9536 9635 9640
refl 9601
law 9642
subst 9604 9600 9536 9641 9643
+ 9046 9062
+ 9044 9098
= 9645 9646
spec 9628 64 9629
spec 9647 9527 9648
subst 9599 9601 9537 9644 9649
refl 9595
law 9651
subst 9598 9594 9537 9650 9652
+ 9453 1
+ 17 9098
= 9654 9655
spec 8308 9022 8309
spec 9656 9528 9657
subst 9533 9595 9538 9653 9658
subst 9533 9538 9451 9593 9659
* 51 9086
* 9520 9086
+ 9661 9662
* 51 9453
* 9523 9453
+ 9664 9665
= 9666 1
+ 9086 9662
+ 9453 9665
= 9669 9654
= 9665 1
+ 9021 9026
+ 9406 9672
+ 9045 9050
+ 9408 9674
= 9675 1
+ 9023 9672
+ 64 9677
+ 9047 9674
+ 9044 9679
= 9680 9062
+ 9047 9069
+ 9045 9076
= 9682 9683
+ 9137 1
+ 5 9685
= 9140 9686
all 9687
spec 34 9023 1490
spec 9688 9021 9689
spec 9684 9026 9690
refl 9678
law 9692
subst 9681 9677 9527 9691 9693
spec 9411 9672 9412
subst 9676 9678 9528 9694 9695
* 1076 9086
+ 9416 9697
* 5 9453
* 327 9453
+ 9699 9700
= 9701 1
+ 9406 9697
+ 9408 9700
= 9704 9409
= 9700 1
* 1076 5
* 1076 9022
+ 9707 9708
* 327 17
* 327 9046
+ 9710 9711
= 9712 1
+ 9021 9708
+ 9045 9711
= 9715 9069
= 9711 1
* 112 9022
* 1 9718
* 127 9046
* 5 9720
= 9721 59
= 9720 1
* 507 112
* 2953 127
= 9725 2323
refl 9724
law 9727
subst 9726 507 9022 9425 9728
= 1 9725
* 2953 1
* 127 424
= 9731 9732
spec 3253 17 3254
spec 9733 112 9734
subst 9730 9724 9718 9735 9728
subst 9723 9724 9260 9729 9736
subst 9723 9260 9025 9271 9737
refl 9719
law 9739
subst 9722 9718 9025 9738 9740
spec 3234 9022 3236
subst 9717 9719 9026 9741 9742
refl 9714
law 9744
subst 9716 9708 9026 9743 9745
+ 1 9711
= 9712 9747
= 9710 1
* 1 148
* 5 146
= 9751 59
spec 3239 5 3240
refl 9750
law 9754
subst 9752 148 9020 9753 9755
spec 3234 5 3236
subst 9749 9750 9021 9756 9757
refl 9709
law 9759
subst 9748 9707 9021 9758 9760
subst 9713 9714 9672 9746 9761
* 327 25
+ 9710 3232
= 9763 9764
* 17 378
* 9766 8
* 9766 5
* 9766 1
+ 9768 9769
= 9767 9770
all 9771
spec 74 1076 1490
spec 9772 5 9773
spec 9765 9022 9774
subst 9706 9709 9672 9762 9775
refl 9703
law 9777
subst 9705 9697 9672 9776 9778
+ 1 9700
= 9701 9780
refl 9698
law 9782
subst 9781 9416 9406 9421 9783
subst 9702 9703 9673 9779 9784
* 9523 1
+ 59 3232
= 9786 9787
spec 79 1076 8480
spec 9788 9086 9789
subst 9671 9698 9673 9785 9790
subst 9671 9673 9528 9696 9791
refl 9668
law 9793
subst 9670 9662 9528 9792 9794
+ 1 9665
= 9666 9796
= 9664 1
* 51 9022
+ 234 9799
* 51 9046
+ 4050 9801
= 9802 1
+ 5 9799
+ 17 9801
= 9805 25
spec 56 9022 1490
refl 9804
law 9808
subst 9806 9799 9022 9807 9809
+ 1 9801
= 9802 9811
spec 56 5 1490
refl 9800
law 9814
subst 9812 234 5 9813 9815
subst 9803 9804 9086 9810 9816
* 51 25
+ 4050 55
= 9818 9819
* 51 8
+ 234 55
= 9821 9822
all 9823
spec 74 51 1490
spec 9824 5 9825
spec 9820 9022 9826
subst 9798 9800 9086 9817 9827
refl 9663
law 9829
subst 9797 9661 9086 9828 9830
subst 9667 9668 9529 9795 9831
* 9524 1
+ 55 9786
= 9833 9834
spec 8569 9520 8570
spec 9835 9086 9836
subst 9526 9663 9529 9832 9837
subst 9526 9529 9451 9660 9838
* 9521 603
* 9524 9016
= 9841 9833
refl 9840
law 9843
subst 9842 603 9086 9429 9844
* 1 9016
= 9017 9846
= 297 1
+ 9520 51
+ 9523 51
= 9850 1
+ 51 1076
+ 1 9852
+ 5 222
+ 51 8
= 9854 9855
spec 34 1 1490
spec 33 51 9857
spec 9856 1076 9858
+ 1076 51
+ 1 9860
+ 327 51
+ 5 9862
= 9863 8
+ 327 1
+ 1 327
= 9865 9866
spec 15 1076 1490
spec 9867 51 9868
refl 9861
law 9870
subst 9864 9860 9852 9869 9871
+ 9523 1
+ 5 9865
= 9873 9874
spec 22 1076 8350
spec 9875 51 9876
subst 9851 9861 9853 9872 9877
subst 9851 9853 9521 9859 9878
s 9520
= 1 9850
+ 9520 0
s 9882
+ 9523 0
s 9884
= 9885 193
add0 9520
law 9887
refl 9883
law 9889
subst 9886 9882 9520 9888 9890
addS 9520 0
law 9892
subst 9851 9883 9880 9891 9893
refl 9849
law 9895
subst 9881 9849 9880 9894 9896
= 297 193
= 296 1
* 3306 1
* 3362 5
= 9901 1
+ 55 424
+ 234 2518
= 9904 1
+ 1 424
+ 5 2518
= 9907 8
refl 9906
law 9909
subst 9908 424 1076 3241 9910
+ 1 2518
= 9904 9912
refl 9903
law 9914
subst 9913 55 1 8951 9915
subst 9905 9906 9520 9911 9916
* 3362 1
+ 55 2416
= 9918 9919
spec 8569 112 8570
spec 9920 1 9921
subst 9902 9903 9520 9917 9922
= 296 64
refl 462
law 9925
subst 9924 293 3306 9399 9926
subst 9899 9900 9520 9923 9927
refl 602
law 9929
subst 9898 462 9520 9928 9930
subst 9848 9880 9849 9897 9931
subst 9848 9849 9521 9879 9932
refl 604
law 9934
subst 9847 602 9521 9933 9935
subst 9519 9840 9522 9845 9936
subst 9519 9522 9451 9839 9937
refl 605
law 9939
subst 9518 604 9451 9938 9940
subst 9019 9452 9032 9517 9941
subst 9019 9032 609 9447 9942
gen 9943
gen 9944
gen 9945
gen 9946
mp 614 9015 9947
intro 9948
imp 581 7755
all 9950
imp 9951 89
all 9952
imp 9953 89
imp 204 9954
all 9955
spec 9955 1 1490
spec 92 1 1490
mp 92 9957 9958
intro 9959
imp 461 7755
all 9961
imp 9962 89
all 9963
imp 9964 89
imp 537 9965
imp 9955 9966
all 9967
= 7 0
imp 9969 89
all 9970
imp 9971 89
imp 9972 592
all 9973
imp 9974 89
all 9975
imp 9976 89
imp 97 9977
ind 9955
* 6 112
s 9980
* 9981 1
* 255 0
s 9983
= 9982 9984
imp 9985 89
all 9986
imp 9987 89
imp 9972 9988
all 9989
spec 9975 0 1490
spec 181 1 1490
imp 97 186
imp 377 9993
= 294 17
imp 9995 89
all 9996
imp 9997 89
imp 108 4162
imp 9998 9999
all 10000
spec 125 193 1490
spec 10001 0 10002
spec 9994 1 10003
mp 9972 10004 1490
spec 97 1 1490
mp 97 10005 10006
mp 180 9992 10007
intro 10008
dne 10009
intro 10010
gen 10011
mp 9990 9991 10012
intro 10013
intro 10014
mp 9978 9979 10015
spec 6945 5 6946
mp 102 10017 6948
mp 537 10018 1490
mp 204 1490 10019
= 7 295
imp 10021 89
all 10022
imp 10023 89
* 6426 17
s 10025
= 7765 10026
imp 10027 89
all 10028
imp 10029 89
imp 10024 10030
all 10031
imp 10032 89
all 10033
imp 10034 89
* 542 5
= 10036 7977
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
= 113 112
imp 10043 89
all 10044
imp 10045 89
* 671 5
= 10047 7988
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 7746 10054
imp 7916 10055
imp 6424 10056
imp 1259 10057
imp 1398 6470
imp 358 10059
all 10060
* 821 5
s 8013
= 10062 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 537 10070
imp 6551 10071
imp 10061 10072
imp 1600 10073
all 10074
= 59 269
imp 10076 89
all 10077
imp 10078 89
imp 522 10079
imp 358 10080
all 10081
* 853 5
* 5676 1
s 10084
= 10083 10085
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 537 10092
imp 533 10093
imp 10082 10094
imp 1604 10095
all 10096
all 10097
spec 558 112 1490
spec 10098 17 10099
spec 10075 17 10100
spec 10058 5 10101
mp 518 10102 1490
mp 529 10103 1490
spec 92 17 1490
mp 10046 10104 10105
mp 875 10106 1490
= 7 719
imp 10108 89
all 10109
imp 10110 89
* 8118 17
s 10112
= 8150 10113
imp 10114 89
all 10115
imp 10116 89
imp 10111 10117
all 10118
imp 10119 89
all 10120
imp 10121 89
= 7 923
imp 10123 89
all 10124
imp 10125 89
* 6695 1
* 6726 17
s 10128
= 10127 10129
imp 10130 89
all 10131
imp 10132 89
imp 10126 10133
all 10134
imp 10135 89
all 10136
imp 10137 89
* 127 10113
+ 10139 17
* 8118 10140
s 10141
= 8150 10142
imp 10143 89
all 10144
imp 10145 89
imp 10111 10146
all 10147
* 17 7977
+ 10149 1
spec 10136 10150 1490
* 853 1
= 10152 5
imp 10153 89
all 10154
imp 10155 89
s 8227
* 7814 10157
* 112 10157
+ 10159 5
* 6426 10160
s 10161
= 1 10142
* 8118 1
s 10164
* 127 10165
+ 10166 1
* 8118 10167
s 10168
* 8120 10165
= 10169 10170
* 6726 1
s 10172
* 5 10173
+ 10174 1
* 6726 10175
s 10176
* 6726 5
s 10178
* 10179 10173
= 10177 10180
all 10181
spec 569 6426 1490
spec 10182 112 10183
spec 10171 5 10184
refl 10162
law 10186
subst 10163 10162 10158 10185 10187
= 1 127
imp 10189 89
* 8120 10113
= 8150 10191
imp 10192 89
all 10193
imp 10194 89
* 6726 378
s 10196
= 10152 10197
imp 10198 89
all 10199
imp 10200 89
* 10197 5
= 10152 10202
imp 10203 89
all 10204
imp 10205 89
imp 10201 10206
= 8070 17
imp 10208 89
all 10209
imp 10210 89
= 8070 69
imp 10212 89
all 10213
imp 10214 89
imp 10211 10215
all 10216
* 193 249
s 10218
spec 435 10219 1490
spec 10217 7814 10220
spec 10207 10157 10221
= 7 378
imp 10223 89
all 10224
imp 10225 89
= 10127 10197
imp 10227 89
all 10228
imp 10229 89
imp 8147 10230
spec 10231 1 1490
spec 209 127 7698
spec 438 1 1490
spec 437 127 10234
mp 10111 10235 1490
mp 1316 10233 10236
mp 10190 10237 1490
mp 10226 10232 10238
mp 8154 10222 10239
mp 10195 1490 10240
intro 10241
* 6726 112
s 10243
* 10197 10244
= 10127 10245
imp 10246 89
all 10247
imp 10248 89
subst 2228 1 127 1490 2230
* 923 269
s 10251
* 10252 1
= 10253 5
imp 10254 89
all 10255
imp 10256 89
* 10157 7814
= 1 10191
* 8120 1
* 1 8120
= 10260 10261
spec 66 7814 1490
spec 10262 10157 10263
refl 10158
law 10265
subst 10259 10158 10258 10264 10266
* 5646 1
= 10268 10113
imp 10269 89
all 10270
imp 10271 89
= 10253 10244
imp 10273 89
all 10274
imp 10275 89
* 10244 5
= 10253 10277
imp 10278 89
all 10279
imp 10280 89
imp 10276 10281
* 1522 858
s 10283
* 10284 1
= 10285 17
imp 10286 89
all 10287
imp 10288 89
= 10285 69
imp 10290 89
all 10291
imp 10292 89
imp 10289 10293
all 10294
spec 435 5617 1490
spec 10295 10157 10296
spec 10282 7814 10297
* 5617 17
= 10299 10157
spec 10270 17 1490
mp 10300 10301 1490
intro 10302
mp 10272 10298 10303
subst 10257 10258 10158 10267 10304
subst 10249 127 1 10250 10305
mp 10195 1490 10306
intro 10307
mp 10190 10242 10308
intro 10309
dne 10310
subst 10156 10158 10162 10188 10311
intro 10312
gen 10313
mp 10148 10151 10314
intro 10315
mp 10138 1490 10316
intro 10317
gen 10318
mp 10039 1490 10319
intro 10320
dne 10321
mp 10122 1490 10322
intro 10323
gen 10324
mp 10042 10107 10325
intro 10326
dne 10327
mp 10035 1490 10328
intro 10329
gen 10330
mp 9953 10020 10331
intro 10332
dne 10333
intro 10334
intro 10335
gen 10336
mp 9968 10016 10337
mp 9956 9960 10338
intro 10339
intro 10340
gen 10341
gen 10342
mp 601 9949 10343
intro 10344
s 148
* 17 10346
+ 10347 5
* 112 10348
s 10349
= 10350 1
* 17 17
* 5 10352
* 1 10353
+ 4582 9044
+ 10354 10355
+ 51 10356
s 507
* 10358 10346
= 1 10359
= 10359 1
+ 51 9044
+ 51 4582
* 10362 10363
+ 51 9022
+ 51 9020
* 10365 10366
= 10367 1
+ 10354 9044
+ 10363 10369
* 5 9025
+ 10371 9022
+ 10366 10372
= 10373 1
+ 4582 10369
+ 51 10375
+ 9020 10372
+ 51 10377
= 10378 222
+ 10371 1
+ 9020 10380
+ 9020 1
+ 10371 10382
= 10381 10383
+ 4751 8
+ 4751 1
+ 5 10386
= 10385 10387
all 10388
spec 34 4582 1490
spec 10389 10354 10390
spec 10384 9044 10391
refl 10376
law 10393
subst 10379 10375 10356 10392 10394
+ 10366 1
+ 51 10382
= 10396 10397
+ 8565 1
= 10399 9855
all 10400
spec 23 51 1490
spec 10401 4582 10402
spec 10398 10369 10403
subst 10374 10376 10357 10395 10404
* 51 10363
* 9044 10363
+ 10406 10407
* 51 10366
* 9022 10366
+ 10409 10410
= 10411 1
+ 10363 10407
+ 10366 10410
= 10414 10396
= 10410 1
+ 9044 10354
+ 9022 1
+ 1 9022
= 10418 10419
spec 15 9044 1490
spec 10420 10354 10421
* 9044 4582
+ 9329 10423
* 9022 51
* 9022 9020
+ 10425 10426
= 10427 1
+ 9044 10423
+ 9022 10426
= 10430 10418
= 10426 1
* 1 10352
* 5 10433
* 5 9024
* 17 10435
= 10436 1
* 64 10352
spec 9338 10352 9339
* 59 10352
* 69 9024
* 1 9024
= 10441 10442
= 70 4582
spec 66 5 1490
spec 10444 1 10445
refl 10440
law 10447
subst 10443 59 64 10446 10448
= 1 10441
* 148 1
* 112 59
= 10451 10452
all 10453
spec 86 5 1490
spec 10454 1 10455
spec 84 10352 10456
subst 10450 10440 10434 10457 10448
subst 10437 10440 10438 10449 10458
subst 10437 10438 10354 10439 10459
* 17 4582
* 5 10461
* 112 9020
* 17 10463
= 10464 70
= 10463 1
* 4582 17
* 9020 1
* 5 424
= 10468 10469
spec 85 17 3235
spec 10470 17 10471
* 70 17
* 148 112
= 10474 1076
= 424 1076
spec 66 17 1490
spec 10476 1 10477
refl 10473
law 10479
subst 10475 70 4582 10478 10480
= 1 10474
spec 9268 1 9269
spec 10453 17 10483
subst 10482 10473 10461 10484 10480
subst 10466 10473 10467 10481 10485
subst 10466 10467 10433 10472 10486
refl 10462
law 10488
subst 10465 10461 10433 10487 10489
* 17 424
= 9356 10491
spec 10454 17 10455
spec 10492 4582 10493
subst 10432 10462 10434 10490 10494
subst 10432 10434 10354 10460 10495
refl 10429
law 10497
subst 10431 10423 10354 10496 10498
+ 1 10426
= 10427 10500
spec 53 9044 1490
refl 10424
law 10503
subst 10501 9329 9044 10502 10504
subst 10428 10429 10417 10499 10505
* 9022 222
+ 10425 9356
= 10507 10508
* 9046 8
* 9046 5
+ 10511 9265
= 10510 10512
all 10513
spec 74 9044 1490
spec 10514 51 10515
spec 10509 4582 10516
subst 10416 10424 10417 10506 10517
subst 10416 10417 10369 10422 10518
refl 10413
law 10520
subst 10415 10407 10369 10519 10521
+ 1 10410
= 10411 10523
= 10409 1
* 51 51
* 51 4582
+ 10526 10527
* 51 9020
+ 10526 10529
= 10530 1
+ 51 10527
+ 51 10529
= 10533 222
spec 56 4582 1490
refl 10532
law 10536
subst 10534 10527 4582 10535 10537
+ 1 10529
= 10530 10539
spec 56 51 1490
refl 10528
law 10542
subst 10540 10526 51 10541 10543
subst 10531 10532 10363 10538 10544
* 51 222
+ 10526 55
= 10546 10547
spec 9824 51 9825
spec 10548 4582 10549
subst 10525 10528 10363 10545 10550
refl 10408
law 10552
subst 10524 10406 10363 10551 10553
subst 10412 10413 10370 10522 10554
* 10365 1
+ 55 9356
= 10556 10557
spec 8569 9044 8570
spec 10558 10363 10559
subst 10368 10408 10370 10555 10560
subst 10368 10370 10357 10405 10561
* 10362 560
* 10365 10346
= 10564 10556
= 10346 1
+ 4582 51
+ 1 9020
= 10382 10568
spec 15 4582 1490
spec 10569 51 10570
s 4582
+ 9020 51
= 1 10573
= 10573 1
+ 4582 0
s 10576
+ 9020 0
s 10578
= 10579 193
add0 4582
law 10581
refl 10577
law 10583
subst 10580 10576 4582 10582 10584
addS 4582 0
law 10586
subst 10575 10577 10572 10585 10587
refl 10567
law 10589
subst 10574 10567 10572 10588 10590
= 10346 193
refl 560
law 10593
subst 10592 70 4582 10478 10594
subst 10566 10572 10567 10591 10595
subst 10566 10567 10363 10571 10596
refl 10563
law 10598
subst 10565 560 10363 10597 10599
* 1 10346
= 10359 10601
= 10358 1
+ 9044 51
spec 10420 51 10421
s 9044
+ 9022 51
= 1 10607
= 10607 1
+ 9044 0
s 10610
+ 9022 0
s 10612
= 10613 193
add0 9044
law 10615
refl 10611
law 10617
subst 10614 10610 9044 10616 10618
addS 9044 0
law 10620
subst 10609 10611 10606 10619 10621
refl 10604
law 10623
subst 10608 10604 10606 10622 10624
= 10358 193
spec 10476 5 10477
refl 565
law 10628
subst 10626 69 9044 10627 10629
subst 10603 10606 10604 10625 10630
subst 10603 10604 10362 10605 10631
refl 566
law 10633
subst 10602 565 10362 10632 10634
subst 10361 10563 10364 10600 10635
subst 10361 10364 10357 10562 10636
subst 10360 566 10357 10637 10634
+ 10356 51
+ 9020 9022
+ 10371 10640
+ 10641 51
= 10642 1
+ 51 10355
+ 10354 10644
+ 10371 222
+ 51 10380
= 10646 10647
* 17 9049
+ 10649 8
+ 10649 1
+ 5 10651
= 10650 10652
all 10653
spec 34 10354 1490
spec 10654 51 10655
spec 10648 10355 10656
+ 10355 51
+ 10354 10658
+ 10640 51
+ 10371 10660
= 10661 10380
= 10660 1
+ 4582 10362
+ 9020 222
= 10665 10397
spec 10389 51 10390
spec 10666 9044 10667
+ 4582 10604
+ 9020 10607
= 10670 10382
refl 10669
law 10672
subst 10671 10604 10362 10605 10673
+ 10640 1
+ 9020 10418
= 10675 10676
+ 4751 5
+ 10678 1
= 10679 10385
all 10680
spec 23 4582 1490
spec 10681 9044 10682
spec 10677 51 10683
subst 10663 10669 10664 10674 10684
subst 10663 10664 10644 10668 10685
refl 10659
law 10687
subst 10662 10658 10644 10686 10688
+ 10641 1
+ 10371 10675
= 10690 10691
+ 10649 5
+ 10693 1
= 10694 10650
all 10695
spec 23 10354 1490
spec 10696 10355 10697
spec 10692 51 10698
subst 10643 10659 10645 10689 10699
subst 10643 10645 10357 10657 10700
s 10356
= 1 10642
+ 10356 0
s 10704
+ 10641 0
s 10706
= 10707 193
add0 10356
law 10709
refl 10705
law 10711
subst 10708 10704 10356 10710 10712
addS 10356 0
law 10714
subst 10643 10705 10702 10713 10715
refl 10639
law 10717
subst 10703 10639 10702 10716 10718
= 10350 193
= 10349 1
* 1 9044
+ 10722 5
+ 1 10723
* 17 10724
* 5 9022
+ 10726 17
+ 5 10727
* 112 10728
= 10729 1
* 17 10723
+ 70 10731
* 112 10727
+ 148 10733
= 10734 1
+ 4582 10731
+ 9020 10733
= 10737 10382
= 10733 1
* 17 10722
+ 10740 69
* 112 10726
+ 10742 507
= 10743 1
+ 10354 69
+ 10371 507
= 10746 10380
refl 10745
law 10748
subst 10747 69 9044 10627 10749
+ 1 507
= 10743 10751
= 10742 1
* 17 9044
* 1 10754
* 5 9718
= 10756 59
= 9718 1
* 9044 17
spec 10492 17 10493
* 69 17
= 9724 1076
refl 10761
law 10763
subst 10762 69 9044 10627 10764
= 1 9724
* 507 1
* 112 70
= 10767 10768
spec 9268 5 9269
spec 10769 17 10770
subst 10766 10761 10754 10771 10764
subst 10758 10761 10759 10765 10772
subst 10758 10759 10353 10760 10773
refl 10755
law 10775
subst 10757 10754 10353 10774 10776
* 4582 9044
spec 10470 9044 10471
* 70 9044
* 148 9022
= 10781 9023
refl 10780
law 10783
subst 10782 70 4582 10478 10784
= 1 10781
spec 10453 9044 10483
subst 10786 10780 10740 10787 10784
subst 10753 10780 10778 10785 10788
subst 10753 10778 10755 10779 10789
subst 10753 10755 10354 10777 10790
refl 10741
law 10792
subst 10752 10740 10354 10791 10793
subst 10744 10745 10369 10750 10794
+ 10726 1
* 112 10796
+ 10742 424
= 10797 10798
spec 9238 10722 9239
spec 10799 5 10800
subst 10739 10741 10369 10795 10801
refl 10736
law 10803
subst 10738 10731 10369 10802 10804
+ 1 10733
= 10734 10806
refl 10732
law 10808
subst 10807 70 4582 10478 10809
subst 10735 10736 10375 10805 10810
spec 9238 1 9239
spec 8417 10723 10812
subst 10730 10732 10375 10811 10813
subst 10730 10375 10356 10392 10814
= 10349 424
= 10348 1
+ 10723 1
+ 10727 5
= 10819 1
+ 10722 13
+ 10726 8
+ 5 10796
= 10822 10823
* 17 9046
+ 10825 8
+ 10825 1
+ 5 10827
= 10826 10828
all 10829
spec 34 10722 1490
spec 10830 1 10831
spec 10824 5 10832
+ 10722 8
+ 10726 18
= 10835 10796
refl 10834
law 10837
subst 10836 8 13 8607 10838
+ 10727 1
+ 10726 25
= 10840 10841
+ 10825 5
+ 10843 1
= 10844 10826
all 10845
spec 23 10722 1490
spec 10846 5 10847
spec 10842 1 10848
subst 10820 10834 10821 10839 10849
subst 10820 10821 10724 10833 10850
= 10348 13
= 10347 1
* 5 10363
* 17 10366
= 10855 1
+ 5 10722
spec 7724 10722 7725
* 5 4582
+ 8401 10859
* 17 9020
+ 8404 10861
= 10862 1
+ 5 10859
+ 17 10861
= 10865 25
= 10861 1
* 64 17
spec 9338 17 9339
* 59 17
* 69 112
= 10871 1076
refl 10870
law 10873
subst 10872 59 64 10446 10874
= 1 10871
spec 84 17 10456
subst 10876 10870 10859 10877 10874
subst 10867 10870 10868 10875 10878
subst 10867 10868 10722 10869 10879
refl 10864
law 10881
subst 10866 10859 10722 10880 10882
+ 1 10861
= 10862 10884
refl 10860
law 10886
subst 10885 8401 5 3046 10887
subst 10863 10864 10857 10883 10888
spec 8433 4582 8434
subst 10856 10860 10857 10889 10890
subst 10856 10857 10723 10858 10891
= 10347 70
refl 561
law 10894
subst 10893 560 10363 10597 10895
subst 10853 10854 10723 10892 10896
refl 562
law 10898
subst 10852 561 10723 10897 10899
subst 10817 10818 10724 10851 10900
refl 563
law 10902
subst 10816 562 10724 10901 10903
subst 10721 10725 10356 10815 10904
refl 564
law 10906
subst 10720 563 10356 10905 10907
subst 10351 10702 10639 10719 10908
subst 10351 10639 10357 10701 10909
subst 10351 10357 566 10638 10910
gen 10911
gen 10912
gen 10913
mp 570 10345 10914
intro 10915
* 4993 5
* 5617 1
s 10918
= 10917 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
= 58 378
imp 10927 89
all 10928
spec 6423 193 1490
spec 414 1 1490
mp 414 10930 10931
= 113 127
imp 10933 89
all 10934
imp 10935 89
imp 790 186
imp 6274 10937
spec 10001 17 10002
spec 10938 112 10939
+ 193 5
= 10941 17
spec 579 5 1490
+ 6 17
= 10944 1
+ 51 13
+ 168 5
= 1 10947
= 10947 1
+ 3304 5
= 10950 1
+ 51 18
= 10952 222
refl 9855
law 10954
subst 10953 8 13 8607 10955
+ 3304 1
+ 51 25
= 10957 10958
spec 10401 5 10402
spec 10959 1 10960
subst 10951 9855 10946 10956 10961
= 10947 13
= 168 1
+ 5 51
spec 7724 51 7725
= 1 3332
= 3332 1
+ 5 0
s 10969
= 3340 193
add0 5
law 10972
refl 10970
law 10974
subst 10971 10969 5 10973 10975
addS 5 0
law 10977
subst 10968 10970 6 10976 10978
refl 10965
law 10980
subst 10967 10965 6 10979 10981
subst 10964 10965 8565 10966 10982
refl 7
law 10984
subst 10963 6 8565 10983 10985
subst 10949 10399 10946 10962 10986
subst 10948 7 10946 10987 10985
+ 222 5
spec 10401 1 10402
spec 10400 5 10990
= 10944 42
= 6 1
+ 1 51
spec 15 1 1490
spec 14 51 10995
= 1 10965
= 10965 1
+ 1 0
s 10999
= 10970 193
add0 1
law 11002
refl 11000
law 11004
subst 11001 10999 1 11003 11005
addS 1 0
law 11007
subst 10998 11000 193 11006 11008
refl 10994
law 11010
subst 10997 10994 193 11009 11011
subst 10993 10994 222 10996 11012
refl 10941
law 11014
subst 10992 193 222 11013 11015
subst 10945 10989 10946 10991 11016
subst 10945 10946 7 10988 11017
subst 10945 7 17 1490 11018
mp 10942 10943 11019
intro 11020
mp 581 10940 11021
mp 10936 11022 1490
mp 7746 10932 11023
* 6573 5
s 10268
= 11025 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
* 4993 1
* 4992 4992
* 4992 11035
s 11036
= 11034 11037
imp 11038 89
all 11039
= 222 4992
imp 11041 89
all 11042
imp 11043 89
spec 505 538 1490
= 222 296
imp 11046 89
all 11047
imp 11048 89
imp 358 11049
imp 7924 11050
spec 422 168 1490
spec 11051 378 11052
mp 7920 11053 7955
mp 1600 11054 1490
mp 11044 11045 11055
* 719 269
s 11057
* 11058 5
s 10253
= 11059 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
* 295 17
* 295 6572
* 11068 11069
+ 11070 5
* 6573 11071
= 11072 11026
imp 11073 89
all 11074
imp 11075 89
* 293 4992
* 2585 11077
+ 11078 1
spec 11065 11079 1490
* 4993 11079
* 5617 11078
s 11082
= 11081 11083
spec 11074 11078 1490
= 11072 1
* 4993 11078
+ 11087 11034
* 6573 11070
+ 11089 11025
= 11090 1
+ 11087 11037
* 6572 6572
* 6572 11093
s 11094
+ 11089 11095
= 11096 1
* 670 11078
s 11098
+ 11087 11099
* 5555 11070
s 11101
+ 11089 11102
= 11103 1
+ 4993 670
* 11105 11078
s 11106
+ 6573 5555
* 11108 11070
s 11109
* 1 11070
s 11111
= 11110 11112
= 1 5646
= 5646 1
+ 293 168
* 11116 249
s 11117
+ 295 293
* 11119 676
s 11120
= 11121 1
+ 4992 670
s 11123
= 1 11108
+ 6573 1
+ 6572 1
s 11127
= 11126 11128
spec 11 4992 1490
spec 11129 670 11130
refl 11105
law 11132
subst 11125 11105 11124 11131 11133
= 11121 193
* 11119 1
+ 726 462
= 11136 11137
+ 719 5
* 11139 1
+ 7174 59
= 11140 11141
all 11142
spec 80 293 1490
spec 11143 168 11144
spec 11138 249 11145
refl 11118
law 11147
subst 11135 11117 11123 11146 11148
subst 11122 11124 11105 11134 11149
s 3128
= 5646 11151
+ 293 17
s 11153
= 1 11119
addS 293 17
law 11156
refl 11116
law 11158
subst 11155 11116 11154 11157 11159
= 719 193
+ 295 112
= 1 11162
refl 11153
law 11164
subst 11163 11153 127 1490 11165
refl 295
law 11167
subst 11161 127 11153 11166 11168
subst 8576 11154 11116 11160 11169
refl 5617
law 11171
subst 11152 295 11116 11170 11172
subst 11115 11118 11105 11150 11173
subst 11114 5617 11105 11174 11172
refl 11107
law 11176
subst 11113 11105 5617 11175 11177
+ 11087 11098
s 11179
+ 11089 11101
s 11181
= 11182 193
= 1 11109
* 11108 1
* 6573 1
* 5555 1
+ 11186 11187
= 11185 11188
+ 11058 5
* 11190 1
* 11058 1
+ 11192 59
= 11191 11193
all 11194
spec 80 4993 1490
spec 11195 670 11196
spec 11189 11078 11197
refl 11106
law 11199
subst 11184 11106 11179 11198 11200
refl 11180
law 11202
subst 11183 11179 11106 11201 11203
addS 11087 11098
law 11205
subst 11104 11180 11107 11204 11206
subst 11104 11107 11083 11178 11207
+ 11089 193
= 11096 11209
= 1 11101
= 11101 1
* 168 2585
* 249 11077
* 11213 11214
* 676 11069
* 1 11216
= 11217 11094
* 293 11068
= 1 11219
= 11219 1
* 168 5
* 293 11222
* 293 17
* 295 11224
= 11225 726
refl 11223
law 11227
subst 11226 11222 249 1490 11228
+ 10726 9020
+ 9044 11230
+ 5 11231
= 1 11225
= 11225 1
+ 5 9044
* 3306 11235
* 3362 9027
= 11237 1
+ 11235 11230
+ 9027 1
+ 17 10418
= 11240 11241
spec 8308 9044 8309
spec 11242 11230 11243
* 51 11235
* 112 11235
+ 11245 11246
* 51 9027
* 127 9027
+ 11248 11249
= 11250 1
+ 11235 11246
+ 9027 11249
= 11253 11240
= 11249 1
+ 9020 10726
+ 1 4751
= 10386 11257
spec 15 9020 1490
spec 11258 10726 11259
* 112 9044
+ 148 11261
* 127 9022
+ 146 11263
= 11264 1
+ 9020 11261
+ 4751 11263
= 11267 10386
= 11263 1
* 5 507
* 17 2953
= 11271 70
refl 11270
law 11273
subst 11272 507 9022 9425 11274
* 9020 17
* 4751 1
* 17 2416
= 11277 11278
spec 10454 112 10455
spec 11279 17 11280
* 148 17
* 146 112
= 11283 1076
refl 11282
law 11285
subst 11284 148 9020 9753 11286
= 1 11283
* 146 1
* 127 70
= 11289 11290
spec 3253 5 3254
spec 11291 17 11292
subst 11288 11282 11261 11293 11286
subst 11269 11282 11276 11287 11294
subst 11269 11276 11270 11281 11295
subst 11269 11270 10726 11275 11296
refl 11266
law 11298
subst 11268 11261 10726 11297 11299
+ 1 11263
= 11264 11301
refl 11262
law 11303
subst 11302 148 9020 9753 11304
subst 11265 11266 11256 11300 11305
* 127 25
+ 146 2416
= 11307 11308
* 378 8
+ 3249 2421
= 11310 11311
all 11312
spec 74 112 1490
spec 11313 5 11314
spec 11309 9044 11315
subst 11255 11262 11256 11306 11316
subst 11255 11256 11230 11260 11317
refl 11252
law 11319
subst 11254 11246 11230 11318 11320
+ 1 11249
= 11250 11322
= 11248 1
* 51 9044
+ 234 11325
+ 4050 9799
= 11327 1
+ 5 11325
+ 17 9799
= 11330 25
spec 56 9044 1490
refl 11329
law 11333
subst 11331 11325 9044 11332 11334
+ 1 9799
= 11327 11336
refl 11326
law 11338
subst 11337 234 5 9813 11339
subst 11328 11329 11235 11335 11340
spec 9820 9044 9826
subst 11324 11326 11235 11341 11342
refl 11247
law 11344
subst 11323 11245 11235 11343 11345
subst 11251 11252 11239 11321 11346
spec 9920 11235 9921
subst 11238 11247 11239 11347 11348
subst 11238 11239 11232 11244 11349
* 3306 11222
* 3362 11224
= 11352 9918
= 11224 1
* 3304 5
* 3306 17
= 11356 1
+ 234 69
+ 4050 507
= 11359 1
+ 5 69
+ 17 507
= 11362 25
refl 11361
law 11364
subst 11363 69 9044 10627 11365
= 11359 10751
refl 11358
law 11368
subst 11367 234 5 9813 11369
subst 11360 11361 11235 11366 11370
= 9900 9903
spec 8569 17 8570
spec 11372 5 11373
subst 11357 11358 11235 11371 11374
= 11224 4582
refl 11222
law 11377
subst 11376 168 3304 3352 11378
subst 11354 11355 11235 11375 11379
refl 11351
law 11381
subst 11353 11222 11235 11380 11382
* 1 11224
= 11225 11384
subst 11385 293 3306 9399 11228
subst 11234 11351 11236 11383 11386
subst 11234 11236 11232 11350 11387
subst 11233 11223 11232 11388 11228
+ 5 9020
* 3304 11390
+ 17 4751
* 3306 11392
= 11393 1
+ 9044 10726
+ 11390 11395
+ 9022 10825
+ 11392 11397
= 11398 1
+ 9020 11395
+ 5 11400
+ 4751 11397
+ 17 11402
= 11403 25
= 11402 1
+ 9044 11256
+ 4751 10825
+ 9022 11407
= 11408 10418
refl 11406
law 11410
subst 11409 11256 11230 11260 11411
+ 4751 10418
+ 9022 10386
= 11413 11414
+ 931 8
+ 931 1
+ 5 11417
= 11416 11418
all 11419
spec 34 9020 1490
spec 11420 9044 11421
spec 11415 10726 11422
subst 11405 11406 11231 11412 11423
refl 11401
law 11425
subst 11404 11400 11231 11424 11426
+ 11392 1
+ 17 10386
= 11428 11429
spec 8308 9020 8309
spec 11430 11395 11431
subst 11399 11401 11232 11427 11432
* 51 11390
* 17 11390
+ 11434 11435
* 51 11392
* 112 11392
+ 11437 11438
= 11439 1
+ 11390 11435
+ 11392 11438
= 11442 11428
= 11438 1
+ 69 10861
* 112 4751
+ 507 11446
= 11447 1
+ 9044 10861
+ 9022 11446
= 11450 10418
= 11446 1
* 9044 112
spec 10492 112 10493
* 507 127
= 11455 2323
refl 10871
law 11457
subst 11456 69 9044 10627 11458
= 1 11455
spec 10769 112 10770
subst 11460 10871 10861 11461 11458
subst 11452 10871 11453 11459 11462
subst 11452 11453 10726 11454 11463
refl 11449
law 11465
subst 11451 10861 10726 11464 11466
+ 1 11446
= 11447 11468
refl 11445
law 11470
subst 11469 69 9044 10627 11471
subst 11448 11449 11395 11467 11472
* 112 25
+ 507 424
= 11474 11475
spec 9238 5 9239
spec 11476 9020 11477
subst 11444 11445 11395 11473 11478
refl 11441
law 11480
subst 11443 11435 11395 11479 11481
+ 1 11438
= 11439 11483
= 11437 1
+ 234 10529
* 51 4751
+ 4050 11487
= 11488 1
+ 5 10529
+ 17 11487
= 11491 25
spec 56 9020 1490
refl 11490
law 11494
subst 11492 10529 9020 11493 11495
+ 1 11487
= 11488 11497
refl 11486
law 11499
subst 11498 234 5 9813 11500
subst 11489 11490 11390 11496 11501
spec 9820 9020 9826
subst 11485 11486 11390 11502 11503
refl 11436
law 11505
subst 11484 11434 11390 11504 11506
subst 11440 11441 11396 11482 11507
spec 11372 11390 11373
subst 11394 11436 11396 11508 11509
subst 11394 11396 11232 11433 11510
* 3304 2585
* 3306 11068
= 11513 9900
= 11068 1
* 3306 5
* 3362 17
= 11517 1
+ 234 148
+ 4050 146
= 11520 1
+ 5 148
+ 17 146
= 11523 25
refl 11522
law 11525
subst 11524 148 9020 9753 11526
+ 1 146
= 11520 11528
refl 11519
law 11530
subst 11529 234 5 9813 11531
subst 11521 11522 11390 11527 11532
spec 9920 5 9921
subst 11518 11519 11390 11533 11534
= 11068 4582
refl 2585
law 11537
subst 11536 293 3306 9399 11538
subst 11515 11516 11390 11535 11539
refl 11512
law 11541
subst 11514 2585 11390 11540 11542
* 1 11068
= 11219 11544
refl 11213
law 11546
subst 11545 168 3304 3352 11547
subst 11221 11512 11391 11543 11548
subst 11221 11391 11232 11511 11549
subst 11221 11232 11223 11389 11550
subst 11221 11223 4992 11229 11551
subst 11220 11213 4992 11552 11547
* 6572 1
= 11554 11094
= 1 11216
= 11216 1
* 249 293
* 11558 4992
* 676 295
* 11560 6572
* 1 6572
= 11561 11562
* 676 1
= 11564 3128
spec 66 249 1490
spec 11565 293 11566
refl 11559
law 11568
subst 11563 11558 4992 11567 11569
= 1 11561
* 11560 1
* 676 726
= 11572 11573
* 269 5
* 11575 1
* 269 59
= 11576 11577
all 11578
spec 86 249 1490
spec 11579 293 11580
spec 11574 4992 11581
subst 11571 11559 11214 11582 11569
subst 11557 11559 11035 11570 11583
refl 11214
law 11585
subst 11556 11214 11035 11584 11586
refl 11036
law 11588
subst 11555 11035 11214 11587 11589
subst 11218 4992 11213 11553 11590
* 11068 1
* 5555 11592
* 11219 11564
= 11593 11594
* 5601 59
* 269 1
* 296 11597
= 11596 11598
all 11599
* 3964 59
* 1049 70
= 11601 11602
all 11603
all 11604
spec 513 168 1490
spec 11605 249 11606
spec 11600 2585 11607
spec 11595 11077 11608
subst 11212 11215 11036 11591 11609
refl 11098
law 11611
subst 11211 11098 11036 11610 11612
refl 11092
law 11614
subst 11210 11036 11098 11613 11615
subst 11097 11100 11083 11208 11616
+ 11089 1
= 11090 11618
refl 11088
law 11620
subst 11619 11034 11037 1490 11621
subst 11091 11092 11083 11617 11622
+ 11070 1
* 6573 11624
+ 11089 11186
= 11625 11626
* 11058 8
+ 11059 11192
= 11628 11629
all 11630
spec 74 4993 1490
spec 11631 11078 11632
spec 11627 1 11633
subst 11086 11088 11083 11623 11634
mp 11084 11085 11635
intro 11636
mp 11076 11080 11637
intro 11638
mp 11067 1490 11639
intro 11640
gen 11641
mp 11040 11056 11642
intro 11643
dne 11644
mp 11033 1490 11645
intro 11646
gen 11647
mp 10929 11024 11648
intro 11649
dne 11650
mp 10926 1490 11651
intro 11652
gen 11653
mp 536 1490 11654
intro 11655
dne 11656
intro 11657
intro 11658
intro 11659
intro 11660
gen 11661
gen 11662
gen 11663
gen 11664
mp 559 10916 11665
intro 11666
* 2953 69
= 11668 1
* 112 83
* 112 69
* 127 11671
= 11672 1
* 112 9337
* 146 148
= 1 11675
spec 11291 70 11292
refl 509
law 11678
subst 11676 509 11674 11677 11679
= 11672 2416
= 11671 1
* 17 148
= 1 11683
= 11683 1
= 11683 70
refl 9337
law 11687
subst 11686 70 4582 10478 11688
subst 11685 10859 10722 10880 11689
subst 11684 9337 10722 11690 11688
* 17 64
= 11261 1
* 1 69
= 11270 59
refl 11694
law 11696
subst 11695 69 9044 10627 11697
* 4582 5
spec 10470 5 10471
* 70 5
= 11282 4582
refl 11701
law 11703
subst 11702 70 4582 10478 11704
= 1 11282
spec 10453 5 10483
subst 11706 11701 11692 11707 11704
subst 11693 11701 11699 11705 11708
subst 11693 11699 11694 11700 11709
subst 11693 11694 10722 11698 11710
= 11671 424
refl 83
law 11713
subst 11712 59 64 10446 11714
subst 11682 11692 10722 11711 11715
subst 11682 10722 9337 11691 11716
refl 11670
law 11718
subst 11681 83 9337 11717 11719
subst 11673 11674 509 11680 11720
spec 9733 59 9734
subst 11669 11670 509 11721 11722
gen 11723
gen 11724
gen 11725
gen 11726
mp 514 11667 11727
intro 11728
spec 496 1 1490
mp 358 11730 1490
* 168 1
* 17 10352
s 11733
= 11732 11734
imp 11735 89
all 11736
imp 11737 89
s 59
* 6 11739
= 11740 500
spec 11736 11739 1490
s 64
* 193 11743
* 1 1
* 1 11745
s 11746
= 11744 11747
subst 2370 5 193 1490 2378
* 6 5
s 11750
* 5234 11751
= 11752 1
+ 11745 11746
+ 11745 11754
+ 11745 11755
+ 1 11756
+ 1 11757
+ 1 11758
+ 51 11759
+ 51 11760
* 193 193
* 193 11762
s 11763
* 6 6
* 6 11765
s 11766
= 1 11767
= 11767 1
+ 11760 51
+ 498 499
+ 498 11771
+ 498 11772
+ 5 11773
+ 5 11774
+ 5 11775
+ 51 11776
+ 11777 51
= 11778 1
+ 11759 51
+ 51 11780
+ 11776 51
+ 51 11782
= 11783 222
= 11782 1
+ 51 11758
+ 1 11786
spec 9856 11758 9858
+ 11758 51
+ 1 11789
+ 11775 51
+ 5 11791
= 11792 8
= 11791 1
+ 51 11757
+ 1 11795
spec 9856 11757 9858
+ 11757 51
+ 1 11798
+ 11774 51
+ 5 11800
= 11801 8
= 11800 1
+ 51 11756
+ 1 11804
spec 9856 11756 9858
+ 11756 51
+ 1 11807
+ 11773 51
+ 5 11809
= 11810 8
= 11809 1
+ 51 11755
+ 11745 11813
+ 498 222
+ 498 1
+ 51 11816
= 11815 11817
+ 10352 8
+ 10352 1
+ 5 11820
= 11819 11821
all 11822
spec 34 11745 1490
spec 11823 51 11824
spec 11818 11755 11825
+ 11755 51
+ 11745 11827
+ 11772 51
+ 498 11829
= 11830 11816
= 11829 1
+ 51 11754
+ 11745 11833
spec 11818 11754 11825
+ 11754 51
+ 11745 11836
+ 11771 51
+ 498 11838
= 11839 11816
= 11838 1
+ 51 11746
+ 11745 11842
spec 11818 11746 11825
+ 11746 51
+ 11745 11845
+ 499 51
+ 498 11847
= 11848 11816
+ 499 1
+ 1 499
= 11850 11851
spec 15 11746 1490
spec 11852 51 11853
refl 11846
law 11855
subst 11849 11845 11842 11854 11856
+ 11771 1
+ 498 11850
= 11858 11859
+ 10352 5
+ 11861 1
= 11862 11819
all 11863
spec 23 11745 1490
spec 11864 11746 11865
spec 11860 51 11866
subst 11841 11846 11843 11857 11867
subst 11841 11843 11833 11844 11868
refl 11837
law 11870
subst 11840 11836 11833 11869 11871
+ 11772 1
+ 498 11858
= 11873 11874
spec 11864 11754 11865
spec 11875 51 11876
subst 11832 11837 11834 11872 11877
subst 11832 11834 11813 11835 11878
refl 11828
law 11880
subst 11831 11827 11813 11879 11881
+ 11773 1
+ 498 11873
= 11883 11884
spec 11864 11755 11865
spec 11885 51 11886
subst 11812 11828 11814 11882 11887
subst 11812 11814 11804 11826 11888
refl 11808
law 11890
subst 11811 11807 11804 11889 11891
+ 11774 1
+ 5 11883
= 11893 11894
spec 22 11756 8350
spec 11895 51 11896
subst 11803 11808 11805 11892 11897
subst 11803 11805 11795 11806 11898
refl 11799
law 11900
subst 11802 11798 11795 11899 11901
+ 11775 1
+ 5 11893
= 11903 11904
spec 22 11757 8350
spec 11905 51 11906
subst 11794 11799 11796 11902 11907
subst 11794 11796 11786 11797 11908
refl 11790
law 11910
subst 11793 11789 11786 11909 11911
+ 11776 1
+ 5 11903
= 11913 11914
spec 22 11758 8350
spec 11915 51 11916
subst 11785 11790 11787 11912 11917
subst 11785 11787 11760 11788 11918
refl 11781
law 11920
subst 11784 11780 11760 11919 11921
+ 11777 1
+ 51 11913
= 11923 11924
spec 10401 11759 10402
spec 11925 51 11926
subst 11779 11781 11761 11922 11927
s 11760
= 1 11778
+ 11760 0
s 11931
+ 11777 0
s 11933
= 11934 193
add0 11760
law 11936
refl 11932
law 11938
subst 11935 11931 11760 11937 11939
addS 11760 0
law 11941
subst 11779 11932 11929 11940 11942
refl 11770
law 11944
subst 11930 11770 11929 11943 11945
= 11767 193
= 11766 1
+ 1 11745
+ 1 11949
+ 51 11950
* 222 11951
+ 5 498
+ 5 11953
+ 51 11954
* 8565 11955
= 11956 1
+ 1 11755
+ 11951 11958
+ 5 11772
+ 11955 11960
= 11961 1
+ 11950 11958
+ 51 11963
+ 11954 11960
+ 51 11965
= 11966 222
= 11965 1
+ 11949 11958
+ 1 11969
+ 11953 11960
+ 5 11971
= 11972 8
= 11971 1
+ 11745 11958
+ 1 11975
+ 498 11960
+ 5 11977
= 11978 8
+ 498 8
+ 5 11816
= 11980 11981
spec 11823 1 11824
spec 11982 11755 11983
refl 11976
law 11985
subst 11979 11975 11757 11984 11986
+ 11953 1
= 11988 11981
spec 22 11745 8350
spec 11989 11958 11990
subst 11974 11976 11758 11987 11991
refl 11970
law 11993
subst 11973 11969 11758 11992 11994
+ 11954 1
+ 5 11988
= 11996 11997
spec 22 11949 8350
spec 11998 11958 11999
subst 11968 11970 11759 11995 12000
refl 11964
law 12002
subst 11967 11963 11759 12001 12003
+ 11955 1
+ 51 11996
= 12005 12006
spec 10401 11950 10402
spec 12007 11958 12008
subst 11962 11964 11760 12004 12009
* 51 11951
* 1 11951
+ 12011 12012
* 51 11955
* 5 11955
+ 12014 12015
= 12016 1
+ 11951 12012
+ 11955 12015
= 12019 12005
= 12015 1
* 1 11950
+ 52 12022
* 5 11954
+ 8401 12024
= 12025 1
+ 1 12022
+ 5 12024
= 12028 8
= 12024 1
* 1 11949
+ 11745 12031
* 5 11953
+ 498 12033
= 12034 11816
* 5 8
+ 498 59
= 12036 12037
spec 73 1 8454
spec 12038 11745 12039
refl 12032
law 12041
subst 12035 12031 11754 12040 12042
spec 12038 11949 12039
subst 12030 12032 11755 12043 12044
refl 12027
law 12046
subst 12029 12022 11755 12045 12047
+ 1 12024
= 12025 12049
refl 12023
law 12051
subst 12050 52 1 8462 12052
subst 12026 12027 11958 12048 12053
spec 8469 11950 8470
subst 12021 12023 11958 12054 12055
refl 12018
law 12057
subst 12020 12012 11958 12056 12058
+ 1 12015
= 12016 12060
= 12014 1
* 51 11950
+ 10526 12063
* 51 11954
+ 10526 12065
= 12066 1
+ 51 12063
+ 51 12065
= 12069 222
= 12065 1
* 51 11949
+ 55 12072
* 51 11953
+ 234 12074
= 12075 1
+ 1 12072
+ 5 12074
= 12078 8
= 12074 1
* 51 11745
+ 55 12081
* 51 498
+ 234 12083
= 12084 1
+ 1 12081
+ 5 12083
= 12087 8
spec 56 11745 1490
refl 12086
law 12090
subst 12088 12081 11745 12089 12091
+ 1 12083
= 12084 12093
refl 12082
law 12095
subst 12094 55 1 8951 12096
subst 12085 12086 11949 12092 12097
spec 9824 1 9825
spec 9823 11745 12099
subst 12080 12082 11949 12098 12100
refl 12077
law 12102
subst 12079 12072 11949 12101 12103
+ 1 12074
= 12075 12105
refl 12073
law 12107
subst 12106 55 1 8951 12108
subst 12076 12077 11950 12104 12109
spec 9823 11949 12099
subst 12071 12073 11950 12110 12111
refl 12068
law 12113
subst 12070 12063 11950 12112 12114
+ 1 12065
= 12066 12116
refl 12064
law 12118
subst 12117 10526 51 10541 12119
subst 12067 12068 11951 12115 12120
spec 10548 11950 10549
subst 12062 12064 11951 12121 12122
refl 12013
law 12124
subst 12061 12011 11951 12123 12125
subst 12017 12018 11959 12059 12126
spec 8569 1 8570
spec 8568 11951 12128
subst 11957 12013 11959 12127 12129
subst 11957 11959 11760 12010 12130
* 222 11762
* 8565 11765
= 12133 8566
= 11765 1
* 222 222
* 8565 8565
= 12137 1
+ 222 11949
spec 10400 11949 10990
* 1 222
+ 10546 12141
* 51 8565
* 5 8565
+ 12143 12144
= 12145 1
+ 222 12141
+ 8565 12144
= 12148 10399
= 12144 1
+ 52 11745
+ 8401 498
+ 1 498
= 12152 12153
refl 12151
law 12155
subst 12154 52 1 8462 12156
spec 8469 1 8470
subst 12150 12151 11949 12157 12158
refl 12147
law 12160
subst 12149 12141 11949 12159 12161
+ 1 12144
= 12145 12163
= 12143 1
+ 10526 234
= 12166 1
+ 51 55
+ 51 234
= 12169 222
refl 12168
law 12171
subst 12170 55 1 8951 12172
+ 1 234
= 12166 12174
refl 10547
law 12176
subst 12175 10526 51 10541 12177
subst 12167 12168 222 12173 12178
spec 10548 1 10549
subst 12165 10547 222 12179 12180
refl 12142
law 12182
subst 12164 10546 222 12181 12183
subst 12146 12147 12139 12162 12184
spec 8568 222 12128
subst 12138 12142 12139 12185 12186
subst 12138 12139 11951 12140 12187
* 222 193
* 8565 6
= 12190 8566
refl 12189
law 12192
subst 12191 193 222 11013 12193
* 1 6
= 11765 12195
refl 11762
law 12197
subst 12196 193 222 11013 12198
subst 12135 12189 12136 12194 12199
subst 12135 12136 11951 12188 12200
refl 12132
law 12202
subst 12134 11762 11951 12201 12203
* 1 11765
= 11766 12205
refl 11763
law 12207
subst 12206 193 222 11013 12208
subst 11948 12132 11952 12204 12209
subst 11948 11952 11760 12131 12210
refl 11764
law 12212
subst 11947 11763 11760 12211 12213
subst 11769 11929 11770 11946 12214
subst 11769 11770 11761 11928 12215
subst 11768 11764 11761 12216 12213
+ 51 222
+ 51 11949
* 12218 12219
+ 51 8565
+ 51 11953
* 12221 12222
= 12223 1
+ 1 11958
+ 51 12225
+ 12219 12226
+ 5 11960
+ 51 12228
+ 12222 12229
= 12230 1
+ 11949 12226
+ 51 12232
+ 11953 12229
+ 51 12234
= 12235 222
= 12234 1
+ 11745 12226
+ 1 12238
+ 498 12229
+ 5 12240
= 12241 8
= 12240 1
+ 11745 12225
+ 51 12244
+ 498 12228
+ 51 12246
= 12247 222
= 12246 1
spec 11982 11958 11983
subst 12249 11976 11758 11987 12250
refl 12245
law 12252
subst 12248 12244 11758 12251 12253
spec 11818 12225 11825
subst 12243 12245 11786 12254 12255
refl 12239
law 12257
subst 12242 12238 11786 12256 12258
spec 11989 12226 11990
subst 12237 12239 11787 12259 12260
subst 12237 11787 11760 11788 12261
refl 12233
law 12263
subst 12236 12232 11760 12262 12264
+ 12222 1
+ 51 11988
= 12266 12267
spec 10401 11949 10402
spec 12268 12226 12269
subst 12231 12233 11761 12265 12270
* 51 12219
* 222 12219
+ 12272 12273
* 51 12222
* 8565 12222
+ 12275 12276
= 12277 1
+ 12219 12273
+ 12222 12276
= 12280 12266
= 12276 1
+ 1 11754
+ 12219 12283
+ 5 11771
+ 12222 12285
= 12286 1
+ 11949 12283
+ 51 12288
+ 11953 12285
+ 51 12290
= 12291 222
= 12290 1
+ 11745 12283
+ 1 12294
+ 498 12285
+ 5 12296
= 12297 8
spec 11982 11754 11983
refl 12295
law 12300
subst 12298 12294 11958 12299 12301
spec 11989 12283 11990
subst 12293 12295 12225 12302 12303
refl 12289
law 12305
subst 12292 12288 12225 12304 12306
spec 12268 12283 12269
subst 12287 12289 12226 12307 12308
* 1 12219
+ 12272 12310
* 5 12222
+ 12275 12312
= 12313 1
+ 12219 12310
+ 12222 12312
= 12316 12266
= 12312 1
+ 52 12031
+ 8401 12033
= 12320 1
+ 1 12031
+ 5 12033
= 12323 8
refl 12322
law 12325
subst 12324 12031 11754 12040 12326
+ 1 12033
= 12320 12328
refl 12319
law 12330
subst 12329 52 1 8462 12331
subst 12321 12322 12283 12327 12332
spec 8469 11949 8470
subst 12318 12319 12283 12333 12334
refl 12315
law 12336
subst 12317 12310 12283 12335 12337
+ 1 12312
= 12313 12339
= 12275 1
+ 10526 12072
+ 10526 12074
= 12343 1
+ 51 12072
+ 51 12074
= 12346 222
refl 12345
law 12348
subst 12347 12072 11949 12101 12349
= 12343 12105
refl 12342
law 12352
subst 12351 10526 51 10541 12353
subst 12344 12345 12219 12350 12354
spec 10548 11949 10549
subst 12341 12342 12219 12355 12356
refl 12311
law 12358
subst 12340 12272 12219 12357 12359
subst 12314 12315 12284 12338 12360
spec 8568 12219 12128
subst 12282 12311 12284 12361 12362
subst 12282 12284 12226 12309 12363
refl 12279
law 12365
subst 12281 12273 12226 12364 12366
+ 1 12276
= 12277 12368
refl 12274
law 12370
subst 12369 12272 12219 12357 12371
subst 12278 12279 12227 12367 12372
* 12221 1
+ 55 8566
= 12374 12375
spec 8569 222 8570
spec 12376 12219 12377
subst 12224 12274 12227 12373 12378
subst 12224 12227 11761 12271 12379
* 193 1
s 12381
* 12218 12382
* 12221 11751
= 12384 12374
= 11751 1
+ 11949 51
+ 11953 51
= 12388 1
+ 51 11745
+ 1 12390
spec 9856 11745 9858
+ 11745 51
+ 1 12393
+ 498 51
+ 5 12395
= 12396 8
= 11816 12153
spec 15 11745 1490
spec 12398 51 12399
refl 12394
law 12401
subst 12397 12393 12390 12400 12402
spec 11989 51 11990
subst 12389 12394 12391 12403 12404
subst 12389 12391 12219 12392 12405
s 11949
= 1 12388
+ 11949 0
s 12409
+ 11953 0
s 12411
= 12412 193
add0 11949
law 12414
refl 12410
law 12416
subst 12413 12409 11949 12415 12417
addS 11949 0
law 12419
subst 12389 12410 12407 12418 12420
refl 12387
law 12422
subst 12408 12387 12407 12421 12423
= 11751 193
= 11750 1
* 222 1
* 8565 5
= 12428 1
+ 55 11745
+ 234 498
= 12431 12153
refl 12430
law 12433
subst 12432 55 1 8951 12434
spec 8568 1 12128
subst 12429 12430 11949 12435 12436
= 11750 64
refl 12381
law 12439
subst 12438 193 222 11013 12440
subst 12426 12427 11949 12437 12441
refl 12382
law 12443
subst 12425 12381 11949 12442 12444
subst 12386 12407 12387 12424 12445
subst 12386 12387 12219 12406 12446
refl 12383
law 12448
subst 12385 12382 12219 12447 12449
* 1 11751
= 11752 12451
s 193
= 5234 1
+ 222 51
+ 8565 51
= 12456 1
+ 51 10994
+ 51 10965
= 12459 222
refl 12458
law 12461
subst 12460 10994 222 10996 12462
spec 10400 51 10990
subst 12457 12458 12218 12463 12464
s 222
= 1 12456
+ 222 0
s 12468
+ 8565 0
s 12470
= 12471 193
add0 222
law 12473
refl 12469
law 12475
subst 12472 12468 222 12474 12476
addS 222 0
law 12478
subst 12457 12469 12466 12477 12479
refl 12455
law 12481
subst 12467 12455 12466 12480 12482
= 5234 193
refl 12453
law 12485
subst 12484 193 222 11013 12486
subst 12454 12466 12455 12483 12487
subst 12454 12455 12218 12465 12488
* 12453 12382
refl 12490
law 12491
subst 12452 12453 12218 12489 12492
subst 11753 12383 12220 12450 12493
subst 11753 12220 11761 12380 12494
subst 11753 11761 11764 12217 12495
subst 11748 193 5 11749 12496
mp 11741 11742 12497
intro 12498
mp 11738 1490 12499
intro 12500
gen 12501
mp 196 11731 12502
intro 12503
dne 12504
intro 12505
gen 12506
mp 506 11729 12507
intro 12508
spec 198 1 1490
mp 358 2218 1490
mp 2214 12511 2231
intro 12512
mp 192 12510 12513
intro 12514
gen 12515
mp 497 12509 12516
intro 12517
imp 484 89
all 12519
= 6966 17
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 771 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
* 193 5
spec 474 12531 1490
spec 12530 17 12532
imp 779 89
all 12534
imp 12535 89
spec 12534 1 1490
imp 6973 779
* 539 1
+ 12539 5
= 12540 249
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 4716 12545
imp 12546 89
imp 12547 4725
all 12548
= 477 676
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 259 12554
imp 12555 89
= 676 261
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 259 12561
imp 12562 89
imp 12556 12563
all 12564
all 12565
spec 488 112 1490
spec 12566 17 12567
spec 12549 5 12568
spec 12538 1 12569
mp 484 12570 1490
mp 268 12537 12571
intro 12572
mp 12536 1490 12573
intro 12574
gen 12575
mp 12520 12533 12576
intro 12577
dne 12578
gen 12579
gen 12580
gen 12581
mp 495 12518 12582
intro 12583
mp 483 1490 7112
intro 12585
dne 12586
mp 259 1490 12587
mp 481 1490 1490
intro 12589
intro 12590
mp 483 1490 12591
intro 12592
dne 12593
spec 622 1 1490
= 378 1
= 1 7125
subst 12597 477 127 1490 7136
subst 12596 477 261 7137 12598
mp 262 12595 12599
intro 12600
mp 624 1490 12601
intro 12602
gen 12603
mp 480 12594 12604
intro 12605
dne 12606
mp 265 12588 12607
intro 12608
intro 12609
gen 12610
gen 12611
gen 12612
gen 12613
mp 489 12584 12614
intro 12615
= 463 168
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 461 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 473 12626
all 12627
= 7 168
imp 12629 89
all 12630
imp 12631 89
+ 11732 5
= 12633 0
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
ind 473
+ 58 0
= 12645 0
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 414 12650
imp 12651 89
spec 12641 0 1490
mp 414 1490 10931
* 193 0
+ 12655 0
= 12656 0
spec 12647 0 1490
* 6 0
+ 12659 0
= 12660 1
mul0 193
law 12662
add0 12655
law 12664
subst 12661 12655 0 12663 12665
mp 12657 12658 12666
intro 12667
mp 12649 12654 12668
intro 12669
mp 12652 12653 12670
intro 12671
mp 12643 12644 12672
+ 726 5
= 12674 293
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 10024 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
mp 467 1490 1490
intro 12685
intro 12686
mp 469 1490 12687
intro 12688
dne 12689
+ 7174 5
= 12691 295
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 10111 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
= 6 293
imp 12702 89
= 4931 295
imp 12704 89
all 12705
imp 12706 89
+ 726 168
= 12708 293
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12707 12713
imp 12714 89
spec 12699 6 1490
imp 10964 89
= 4936 5
imp 12718 89
all 12719
imp 12720 89
imp 12717 12721
imp 4162 12722
spec 210 6 1490
spec 12723 293 12724
mp 6295 12725 1490
mp 12703 12726 1490
mp 12707 1490 12727
+ 462 6
= 12729 168
spec 12710 1 1490
+ 296 168
= 12732 1
s 463
s 7158
= 12735 193
refl 12734
law 12737
subst 12736 463 17 1490 12738
addS 462 5
law 12740
subst 12733 12734 168 12739 12741
mp 12730 12731 12742
intro 12743
mp 12712 12728 12744
intro 12745
mp 12715 12716 12746
intro 12747
mp 12701 1490 12748
intro 12749
+ 726 0
= 12751 293
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 7924 12756
imp 12757 89
spec 12699 0 1490
spec 414 112 1490
mp 7924 1490 12760
* 293 193
+ 12762 0
= 12763 168
spec 12753 193 1490
+ 7601 0
= 12766 1
+ 462 293
= 7442 1
+ 64 1
+ 64 168
= 12770 12771
= 1 295
= 1 168
refl 6
law 12775
subst 12774 6 293 1490 12776
refl 293
law 12778
subst 12773 293 6 12777 12779
+ 58 6
refl 12781
law 12782
subst 12772 6 293 12780 12783
subst 12769 12729 168 12742 12784
mulS 293 1
law 12786
add0 12762
law 12788
subst 12767 12762 12768 12787 12789
subst 12767 12768 168 12785 12790
mp 12764 12765 12791
intro 12792
mp 12755 12761 12793
intro 12794
mp 12758 12759 12795
intro 12796
mp 12701 1490 12797
intro 12798
mp 12703 12750 12799
intro 12800
dne 12801
mp 12701 1490 12802
intro 12803
gen 12804
mp 466 12690 12805
intro 12806
dne 12807
intro 12808
mp 469 1490 7332
intro 12810
dne 12811
mp 461 12809 12812
mp 12684 1490 12813
intro 12814
gen 12815
mp 472 1490 12816
intro 12817
dne 12818
intro 12819
gen 12820
mp 12628 12673 12821
gen 12822
mp 475 12616 12823
intro 12824
= 8 293
imp 12826 89
all 12827
imp 12828 89
imp 12829 443
imp 358 12830
all 12831
imp 12832 447
imp 12833 89
imp 12834 89
imp 358 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 455 12840
all 12841
= 8 0
imp 12843 89
all 12844
imp 12845 89
imp 12846 443
imp 358 12847
all 12848
imp 12849 200
imp 12850 89
imp 12851 89
imp 358 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
ind 455
= 59 168
imp 12859 89
all 12860
imp 12861 89
imp 12846 12862
imp 358 12863
all 12864
imp 102 89
imp 12865 12866
imp 12867 89
imp 12868 89
imp 414 12869
imp 12870 89
spec 12855 193 1490
= 222 0
imp 12873 89
all 12874
imp 12875 89
spec 181 0 1490
spec 1903 1 1904
spec 1902 0 12878
mp 358 12879 1490
mp 12846 12880 1490
mp 12876 12877 12881
intro 12882
dne 12883
intro 12884
intro 12885
gen 12886
mp 12865 1490 12887
mp 102 12888 6948
intro 12889
mp 12868 12654 12890
intro 12891
mp 12871 12872 12892
intro 12893
mp 12857 12858 12894
= 8 295
imp 12896 89
all 12897
imp 12898 89
imp 12899 443
imp 358 12900
all 12901
imp 790 89
imp 12902 12903
imp 12904 89
imp 12905 89
imp 358 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
* 5 168
= 222 12912
imp 12913 89
all 12914
imp 12915 89
* 17 293
= 59 12917
imp 12918 89
all 12919
imp 12920 89
imp 12829 12921
imp 358 12922
all 12923
= 113 12912
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12924 12929
imp 12930 89
imp 12931 89
imp 12916 12932
imp 12933 89
spec 12909 12195 1490
= 222 168
imp 12936 89
all 12937
imp 12938 89
spec 421 6 2380
mp 358 12940 1490
spec 414 5 1490
mp 12939 12941 12942
mp 12916 1490 12943
imp 12774 89
= 70 112
imp 12946 89
all 12947
imp 12948 89
= 70 148
imp 12950 89
all 12951
imp 12952 89
imp 12949 12953
spec 435 1 1490
spec 434 5 12955
spec 12954 168 12956
imp 522 574
imp 358 12958
spec 12959 1 1490
mp 358 12960 1490
spec 437 17 10234
spec 209 168 7698
mp 12829 12963 1490
mp 12945 12964 1490
mp 461 12962 12965
mp 326 12961 12966
mp 443 12957 12967
mp 12921 1490 12968
intro 12969
= 64 12912
spec 12919 5 1490
= 4582 12917
subst 2228 1 168 1490 2230
* 1 293
= 462 12975
spec 66 168 1490
spec 12976 5 12977
subst 12973 168 1 12974 12978
mp 12971 12972 12979
intro 12980
mp 12921 1490 12981
intro 12982
mp 12945 12970 12983
intro 12984
dne 12985
intro 12986
intro 12987
gen 12988
mp 12924 1490 12989
= 8 12912
imp 12991 89
all 12992
imp 12993 89
spec 6084 1 6085
spec 7865 12195 12995
mp 121 12996 1490
spec 364 1 1490
spec 363 6 12998
mp 12939 12999 12942
mp 12994 12997 13000
mp 12928 12990 13001
intro 13002
mp 12931 12944 13003
intro 13004
mp 12934 12935 13005
intro 13006
intro 13007
mp 121 1490 1490
intro 13009
intro 13010
mp 448 1490 13011
intro 13012
dne 13013
mp 121 13008 13014
intro 13015
mp 446 1490 1490
intro 13017
intro 13018
mp 448 1490 13019
intro 13020
dne 13021
mp 446 13016 13022
intro 13023
mp 449 1490 1490
intro 13025
intro 13026
mp 451 1490 13027
intro 13028
dne 13029
mp 449 13024 13030
intro 13031
mp 451 1490 6252
intro 13033
dne 13034
mp 358 13032 13035
intro 13036
mp 452 13037 1490
mp 12911 1490 13038
intro 13039
gen 13040
mp 454 1490 13041
intro 13042
dne 13043
intro 13044
gen 13045
mp 12842 12895 13046
gen 13047
mp 457 12825 13048
intro 13049
+ 3332 1
= 13051 10965
imp 13052 89
all 13053
imp 13054 89
= 3387 18
imp 13056 89
all 13057
imp 13058 89
imp 13059 7863
all 13060
spec 166 5 1490
spec 13061 1 13062
spec 164 51 13063
= 169 10965
imp 13065 89
all 13066
imp 13067 89
= 13051 168
imp 13069 89
all 13070
imp 13071 89
+ 3337 1
= 13073 293
imp 13074 89
all 13075
imp 13076 89
= 13073 5
imp 13078 89
all 13079
imp 13080 89
imp 4162 13081
imp 13077 13082
+ 3374 1
= 13084 17
imp 13085 89
all 13086
imp 13087 89
= 13084 5
imp 13089 89
all 13090
imp 13091 89
imp 108 13092
imp 13088 13093
all 13094
spec 125 10965 1490
spec 13095 6 13096
spec 13083 10994 13097
= 10965 6
imp 10968 13081
spec 110 10965 1490
spec 13100 6 13101
subst 12774 6 8565 10983 12776
subst 10968 8565 6 13103 10966
mp 13099 13102 13104
mp 13072 13098 13105
= 7 10965
imp 13107 89
all 13108
imp 13109 89
= 294 168
imp 13111 89
all 13112
imp 13113 89
imp 186 4162
imp 13114 13115
spec 4175 193 4176
spec 13116 10994 13117
mp 173 13118 1490
= 193 10994
imp 10993 186
spec 110 193 1490
spec 13121 10994 13122
subst 10997 10994 222 10996 11011
subst 10993 222 10994 13124 11013
mp 13120 13123 13125
mp 13110 13119 13126
mp 13068 13106 13127
mp 13055 13064 13128
intro 13129
gen 13130
gen 13131
mp 439 13050 13132
intro 13133
= 2416 507
imp 13135 89
all 13136
imp 13137 89
* 112 64
= 13139 69
spec 13136 64 1490
* 127 9044
= 13142 1
* 424 5
* 2518 17
= 13145 4582
refl 13144
law 13147
subst 13146 424 17 1490 13148
= 1 13145
spec 3248 5 3255
subst 13150 13144 13139 13151 13148
subst 13143 13144 69 13149 13152
mp 13140 13141 13153
intro 13154
mp 13138 1490 13155
intro 13156
gen 13157
mp 427 1490 13158
intro 13159
dne 13160
intro 13161
gen 13162
gen 13163
gen 13164
mp 436 13134 13165
intro 13166
+ 10526 1
= 13168 69
imp 13169 89
all 13170
imp 13171 89
= 222 10526
imp 13173 89
all 13174
imp 13175 89
= 13168 5
imp 13177 89
all 13178
imp 13179 89
imp 13180 358
imp 13176 13181
spec 1903 10526 1904
spec 13182 59 13183
= 51 10526
= 51 1
imp 13186 358
spec 110 51 1490
spec 13187 10526 13188
= 1 10526
refl 10526
law 13191
subst 13190 10526 51 10541 13192
mp 13185 13189 13193
mp 13176 13184 13194
= 13168 148
imp 13196 89
all 13197
imp 13198 89
imp 358 13199
imp 651 13200
= 7935 2518
imp 13202 89
all 13203
imp 13204 89
imp 108 13205
imp 518 13206
all 13207
spec 7950 5 7951
spec 13208 51 13209
spec 13201 1 13210
mp 226 13211 1490
mp 358 13212 1490
mp 13172 13195 13213
intro 13214
intro 13215
gen 13216
gen 13217
mp 423 13167 13218
intro 13219
imp 97 414
spec 175 0 1490
spec 13221 1 13222
mp 97 13223 10006
gen 13224
mp 415 13220 13225
intro 13226
= 51 241
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 239 13232
imp 13233 89
= 51 261
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 259 13239
imp 13240 89
s 327
+ 13242 1
= 13243 275
imp 13244 89
all 13245
imp 13246 89
+ 280 327
= 51 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13241 13255
imp 377 13256
all 13257
all 13258
imp 13234 89
imp 13259 13260
imp 13261 89
imp 13262 89
imp 13234 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
spec 407 51 1490
s 10526
= 217 13270
imp 13271 89
all 13272
imp 13273 89
* 1 13270
+ 13275 51
= 51 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 13274 13281
imp 13282 89
* 168 51
s 13284
= 7 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 5
= 51 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
s 9020
+ 13299 1
* 273 51
s 13301
= 13300 13302
imp 13303 89
all 13304
imp 13305 89
* 1 13302
+ 13307 9020
= 51 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13306 13313
imp 13314 89
imp 13298 13315
imp 377 13316
all 13317
all 13318
imp 13283 89
imp 13319 13320
imp 13321 89
imp 13322 89
imp 13283 13323
imp 13324 89
spec 13266 51 1490
+ 216 0
= 13327 13270
spec 13272 0 1490
= 13327 1
+ 51 51
= 1 13270
= 13270 1
= 1 13331
= 13331 1
+ 51 0
s 13336
= 13337 193
add0 51
law 13339
refl 13337
law 13341
subst 13338 13336 51 13340 13342
addS 51 0
law 13344
subst 13335 13337 216 13343 13345
refl 13331
law 13347
subst 13334 13331 216 13346 13348
= 13270 193
refl 13270
law 13351
subst 13350 10526 51 10541 13352
subst 13333 216 13331 13349 13353
subst 13332 13270 13331 13354 13352
+ 13331 0
add0 13331
law 13357
= 13327 10999
refl 13327
law 13360
subst 13359 216 13331 13349 13361
subst 13330 13356 13331 13358 13362
subst 13330 13331 13270 13355 13363
mp 13328 13329 13364
intro 13365
mp 13274 1490 13366
* 0 13270
+ 13368 51
= 51 13369
spec 13278 0 1490
= 1 13369
= 13369 1
+ 0 51
spec 3 51 1490
= 13369 10994
= 13368 1
* 0 13331
spec 49 13331 1490
= 13368 48
refl 13368
law 13381
subst 13380 13270 13331 13354 13382
subst 13377 13378 0 13379 13383
refl 13369
law 13385
subst 13376 13368 0 13384 13386
subst 13373 13374 51 13375 13387
subst 13372 13369 51 13388 13386
mp 13370 13371 13389
intro 13390
mp 13280 13367 13391
intro 13392
mp 13283 1490 13393
mp 13319 1490 6351
mp 13283 13395 13393
intro 13396
mp 13322 13394 13397
intro 13398
mp 13325 13326 13399
intro 13400
mp 13268 13269 13401
intro 13402
gen 13403
mp 410 13227 13404
intro 13405
+ 148 1
= 13407 17
imp 13408 89
all 13409
imp 13410 89
= 113 148
imp 13412 89
all 13413
imp 13414 89
= 128 146
imp 13416 89
all 13417
imp 13418 89
= 147 5
imp 13420 89
all 13421
imp 13422 89
imp 13423 790
imp 13419 13424
spec 6084 70 6085
spec 13425 5 13426
= 128 2518
imp 13428 89
all 13429
imp 13430 89
imp 358 13431
spec 364 17 1490
spec 13432 1 13433
imp 2215 358
imp 97 13435
spec 210 0 1490
spec 13436 1 13437
mp 97 13438 10006
refl 0
law 13440
subst 191 0 1 1490 13441
mp 191 1490 13442
intro 13443
mp 2215 13439 13444
mp 358 13434 13445
mp 13415 13427 13446
= 148 1
imp 13448 13423
spec 110 70 1490
spec 13449 5 13450
mp 366 13451 1490
mp 13411 13447 13452
intro 13453
* 17 0
mul0 17
law 13456
= 148 424
refl 70
law 13459
subst 13458 1 0 1490 13460
subst 13448 13455 0 13457 13461
= 1 148
subst 13463 70 5 1490 13460
subst 3656 70 0 13462 13464
mp 232 1490 13465
intro 13466
mp 192 13454 13467
mp 117 1490 13468
intro 13469
gen 13470
mp 368 1490 13471
intro 13472
dne 13473
intro 13474
intro 13475
gen 13476
gen 13477
mp 373 13406 13478
intro 13479
+ 8404 1
= 13481 69
imp 13482 89
all 13483
imp 13484 89
= 25 8404
imp 13486 89
all 13487
imp 13488 89
= 113 9225
imp 13490 89
all 13491
imp 13492 89
+ 9225 1
= 13494 5
imp 13495 89
all 13496
imp 13497 89
imp 13498 121
imp 13493 13499
spec 7866 8401 7867
spec 13500 59 13501
= 5 8401
spec 7705 8401 7706
= 1 8404
refl 8401
law 13506
subst 13505 8401 5 3046 13507
mp 13503 13504 13508
mp 13489 13502 13509
= 13494 148
imp 13511 89
all 13512
imp 13513 89
imp 358 13514
imp 10046 13515
= 147 2518
imp 13517 89
all 13518
imp 13519 89
imp 108 13520
imp 7916 13521
all 13522
= 1330 112
imp 13524 89
all 13525
imp 13526 89
* 378 17
+ 13528 1
= 13529 148
imp 13530 89
all 13531
imp 13532 89
imp 108 13533
imp 13527 13534
all 13535
all 13536
spec 157 5 1490
spec 13537 5 13538
spec 13523 51 13539
spec 13516 1 13540
mp 6287 13541 6289
mp 358 13542 1490
mp 13485 13510 13543
intro 13544
gen 13545
gen 13546
mp 365 13480 13547
intro 13548
mp 345 1490 1490
intro 13550
intro 13551
mp 347 1490 13552
intro 13553
dne 13554
mp 342 1490 1490
intro 13556
intro 13557
mp 344 13555 13558
intro 13559
dne 13560
mp 221 13561 1490
mp 226 13562 1490
intro 13563
intro 13564
intro 13565
gen 13566
gen 13567
gen 13568
mp 354 13549 13569
intro 13570
spec 4175 1 4176
spec 10000 5 13572
spec 5215 1 5216
mp 108 13574 1490
mp 187 13575 1490
mp 186 13573 13576
mp 204 13577 1490
mp 6332 6333 13578
intro 13579
dne 13580
intro 13581
intro 13582
gen 13583
gen 13584
mp 215 13571 13585
intro 13586
mp 192 12510 1490
spec 1594 1 1490
+ 295 5
= 13590 1
= 1 133
refl 135
law 13593
subst 13592 135 17 1490 13594
subst 3840 17 135 13595 3848
= 13590 128
+ 51 3333
+ 112 193
+ 127 6
= 1 13600
= 13600 1
+ 127 8565
= 13603 1
+ 51 3386
= 13605 222
spec 8795 1 8796
refl 3365
law 13608
subst 13606 113 3333 13607 13609
+ 127 222
+ 51 128
= 13611 13612
spec 8807 51 8808
spec 13613 1 13614
subst 13604 3365 13598 13610 13615
= 13600 128
refl 13599
law 13618
subst 13617 193 222 11013 13619
subst 13602 3364 13598 13616 13620
subst 13601 13599 13598 13621 13619
+ 3306 1
+ 3362 5
= 13624 1
+ 3362 1
= 13626 13612
spec 10401 112 10402
spec 13627 1 13628
subst 13625 3365 13598 13610 13629
= 13590 13
refl 294
law 13632
subst 13631 293 3306 9399 13633
subst 13591 13623 13598 13630 13634
subst 13591 13598 13599 13622 13635
subst 13597 193 5 11749 13636
subst 13591 135 17 13596 13637
mp 9995 13589 13638
intro 13639
mp 1596 1490 13640
intro 13641
gen 13642
mp 196 13588 13643
intro 13644
dne 13645
mp 9998 1490 13646
intro 13647
= 112 113
subst 13649 0 1 2231 3085
subst 4458 25 5 1490 13650
mp 37 1490 13651
intro 13652
dne 13653
mp 9998 1490 13654
intro 13655
mp 192 13648 13656
intro 13657
dne 13658
mp 9998 1490 13659
intro 13660
gen 13661
mp 107 1490 13662
intro 13663
dne 13664
intro 13665
intro 13666
gen 13667
gen 13668
mp 211 13587 13669
intro 13670
imp 186 89
= 8 168
imp 13673 89
all 13674
imp 13675 89
imp 13672 13676
all 13677
imp 206 13678
all 13679
imp 97 89
imp 13681 12846
all 13682
ind 206
mp 97 1490 10006
intro 13685
dne 13686
intro 13687
gen 13688
mp 13683 13684 13689
= 25 293
imp 13691 89
all 13692
imp 13693 89
spec 175 1 1490
spec 174 17 13695
imp 12903 522
spec 13697 1 1490
= 718 6
imp 13699 89
all 13700
imp 13701 89
imp 790 13702
spec 175 17 1490
spec 13703 1 13704
mp 121 13705 1490
subst 4172 193 5 11749 13706
mp 9998 1490 13707
intro 13708
mp 447 13698 13709
mp 326 13696 13710
subst 12899 193 5 11749 13711
mp 13694 1490 13712
intro 13713
gen 13714
mp 196 13588 13715
intro 13716
dne 13717
mp 13676 1490 13718
intro 13719
spec 97 6 1490
subst 12829 0 1 2231 13721
mp 13676 1490 13722
intro 13723
mp 192 13720 13724
intro 13725
dne 13726
intro 13727
gen 13728
intro 13729
gen 13730
mp 13680 13690 13731
mp 207 13671 13732
intro 13733
= 193 0
imp 13735 89
= 6 193
imp 13737 89
all 13738
imp 13739 89
imp 13736 13740
imp 198 13741
all 13742
= 0 0
imp 13744 89
= 0 193
imp 13746 89
all 13747
imp 13748 89
imp 13745 13749
ind 198
mp 13744 1490 13441
intro 13752
dne 13753
intro 13754
mp 13750 13751 13755
= 193 193
spec 13738 1 1490
refl 193
law 13759
mp 13757 13758 13760
intro 13761
intro 13762
intro 13763
gen 13764
mp 13743 13756 13765
mp 199 13734 13766
intro 13767
mp 186 13573 1490
spec 110 1 1490
spec 109 5 13770
subst 2370 5 1 1490 2378
mp 2228 13771 13772
mp 204 13769 13773
mp 6332 6333 13774
intro 13775
intro 13776
gen 13777
gen 13778
mp 190 13768 13779
intro 13780
nz 1
law 13782
+ 5 193
= 13784 10969
+ 1 6
= 13786 10999
= 6 0
imp 13787 13788
+ 1 168
= 13790 13
= 168 5
imp 13791 13792
all 13793
spec 46 193 1490
spec 13794 0 13795
spec 13789 5 13796
+ 17 6
= 13798 1
= 1 3078
refl 10969
law 13801
subst 13800 10969 5 10973 13802
subst 10949 5 10969 13803 1490
+ 17 8565
= 13805 1
+ 17 222
= 13807 10958
spec 8649 51 8650
spec 13808 1 13809
subst 13806 9855 10946 10956 13810
= 13798 25
refl 13784
law 13813
subst 13812 193 222 11013 13814
subst 13799 9854 10946 13811 13815
subst 13799 10946 7 10988 13816
subst 13799 7 10969 13804 13817
mp 13785 13797 13818
mp 13735 13783 13819
mp 89 1490 13820
intro 13821
gen 13822
mp 179 1490 13823
intro 13824
dne 13825
intro 13826
gen 13827
mp 182 13781 13828
intro 13829
spec 13112 1 1490
+ 293 5
= 13832 193
= 1 135
refl 25
law 13835
subst 13834 25 5 1490 13836
subst 2370 5 25 13837 2378
= 13832 1
+ 51 42
s 25
s 135
= 1 13842
= 13842 1
+ 42 51
+ 5 112
+ 13846 51
= 13847 1
+ 1 3304
spec 9856 17 9858
+ 1 3332
+ 5 3337
= 13852 8
refl 13851
law 13854
subst 13853 3332 3304 3336 13855
+ 13846 1
= 13857 8647
spec 22 17 8350
spec 13858 51 13859
subst 13848 13851 13849 13856 13860
subst 13848 13849 13840 13850 13861
s 42
= 1 13847
+ 42 0
s 13865
+ 13846 0
s 13867
= 13868 193
add0 42
law 13870
refl 13866
law 13872
subst 13869 13865 42 13871 13873
addS 42 0
law 13875
subst 13848 13866 13863 13874 13876
refl 13845
law 13878
subst 13864 13845 13863 13877 13879
= 13842 193
spec 3334 1 3335
refl 13841
law 13883
subst 13881 25 42 13882 13884
subst 13844 13863 13845 13880 13885
subst 13844 13845 13840 13862 13886
subst 13843 13841 13840 13887 13884
+ 3306 5
= 13889 1
+ 51 135
= 13891 222
refl 10958
law 13893
subst 13892 25 42 13882 13894
= 13623 3365
spec 10401 17 10402
spec 13896 1 13897
subst 13890 10958 13840 13895 13898
= 13832 13
refl 169
law 13901
subst 13900 168 3304 3352 13902
subst 13839 10957 13840 13899 13903
subst 13839 13840 13841 13888 13904
subst 13833 25 5 13838 13905
mp 170 13831 13906
intro 13907
mp 13114 1490 13908
intro 13909
gen 13910
mp 107 1490 13911
intro 13912
dne 13913
intro 13914
gen 13915
gen 13916
mp 176 13830 13917
intro 13918
spec 130 1 1490
+ 113 5
= 13921 18
= 3387 113
= 3386 112
imp 13923 13924
= 5771 8
= 5770 5
imp 13926 13927
all 13928
spec 40 113 1490
spec 13929 17 13930
spec 13925 5 13931
+ 3386 17
= 13933 1
+ 1 13846
+ 133 5
= 1 13936
= 13936 1
+ 3299 5
= 13939 1
+ 5 3333
spec 32 112 8665
+ 17 3386
= 13943 25
refl 8647
law 13945
subst 13944 113 3333 13607 13946
+ 3299 1
+ 17 128
= 13948 13949
spec 8308 112 8309
spec 13950 1 13951
subst 13940 8647 13941 13947 13952
subst 13940 13941 13935 13942 13953
= 13936 13
spec 8795 5 8796
refl 159
law 13957
subst 13955 135 13846 13956 13958
subst 13938 13857 13935 13954 13959
subst 13937 159 13935 13960 13958
+ 3333 5
+ 5 127
+ 13963 17
= 13964 1
+ 1 135
+ 5 133
= 13967 8
refl 13966
law 13969
subst 13968 135 13846 13956 13970
+ 13963 1
= 13972 3368
spec 22 112 8350
spec 13973 5 13974
subst 13965 13966 13935 13971 13975
= 13933 42
refl 13921
law 13978
subst 13977 113 3333 13607 13979
subst 13934 13962 13935 13976 13980
subst 13934 13935 159 13961 13981
subst 13934 159 18 1490 13982
mp 13922 13932 13983
mp 114 13920 13984
intro 13985
mp 132 1490 13986
intro 13987
gen 13988
mp 162 1490 13989
intro 13990
dne 13991
intro 13992
gen 13993
gen 13994
gen 13995
mp 167 13919 13996
intro 13997
+ 1156 1
= 13999 146
imp 14000 89
all 14001
imp 14002 89
+ 3150 1
= 14004 1156
imp 14005 89
all 14006
imp 14007 89
+ 9020 2416
+ 1156 14009
= 14010 146
spec 14006 14009 1490
+ 4751 64
+ 3150 14013
= 14014 1076
= 1 8196
refl 633
law 14017
subst 14016 633 127 1490 14018
subst 7127 127 633 14019 7129
* 8196 5
+ 4751 14021
+ 3150 14022
* 8196 1
= 14023 14024
= 1 3386
refl 113
law 14027
subst 14026 113 17 1490 14028
subst 3840 17 113 14029 3848
= 14023 1
+ 9020 931
+ 1535 14032
+ 64 14033
* 633 113
* 8196 3386
= 1 14036
= 14036 1
+ 5 378
* 14039 3333
+ 17 249
* 14041 13963
= 14042 1
+ 64 9020
+ 1535 931
+ 14044 14045
+ 9044 4751
+ 971 4659
+ 14047 14048
= 14049 1
+ 9020 14045
+ 64 14051
+ 4751 14048
+ 9044 14053
= 14054 9062
+ 4751 1501
+ 971 10386
= 14056 14057
spec 11420 1535 11421
spec 14058 931 14059
refl 14052
law 14061
subst 14055 14051 14033 14060 14062
+ 14047 1
+ 9044 10386
= 14064 14065
spec 9172 9020 9173
spec 14066 14045 14067
subst 14050 14052 14034 14063 14068
* 5 3333
* 378 3333
+ 14070 14071
* 17 13963
* 249 13963
+ 14073 14074
= 14075 1
+ 14044 14071
+ 14047 14074
= 14078 14064
= 14074 1
+ 2421 1156
+ 8872 3150
= 14082 1
+ 1535 1156
+ 971 3150
= 14085 1501
spec 8879 112 8880
refl 14084
law 14088
subst 14086 1156 931 14087 14089
+ 1 3150
= 14082 14091
refl 14081
law 14093
subst 14092 2421 1535 8881 14094
subst 14083 14084 14045 14090 14095
* 249 8
+ 8872 8878
= 14097 14098
* 676 8
* 676 5
+ 14101 11564
= 14100 14102
all 14103
spec 74 378 1490
spec 14104 1 14105
spec 14099 112 14106
subst 14080 14081 14045 14096 14107
refl 14077
law 14109
subst 14079 14071 14045 14108 14110
+ 1 14074
= 14075 14112
= 14073 1
+ 59 9020
+ 69 4751
= 14116 11257
refl 14115
law 14118
subst 14117 59 64 10446 14119
spec 8418 1 8419
spec 72 112 14121
subst 14114 14115 14044 14120 14122
refl 14072
law 14124
subst 14113 14070 14044 14123 14125
subst 14076 14077 14046 14111 14126
* 14041 1
+ 70 8878
= 14128 14129
* 135 1
+ 424 59
= 14131 14132
all 14133
spec 80 5 1490
spec 14134 378 14135
spec 14130 3333 14136
subst 14043 14072 14046 14127 14137
subst 14043 14046 14034 14069 14138
* 14039 113
* 14041 3386
= 14141 14128
refl 14140
law 14143
subst 14142 113 3333 13607 14144
* 1 3386
= 14036 14146
spec 8510 5 8511
refl 14035
law 14149
subst 14147 633 14039 14148 14150
subst 14038 14140 14040 14145 14151
subst 14038 14040 14034 14139 14152
subst 14037 14035 14034 14153 14150
+ 1535 9020
+ 64 14155
+ 931 14156
+ 971 4751
+ 9044 14158
+ 4659 14159
= 14160 1
+ 931 14155
+ 64 14162
+ 4659 14158
+ 9044 14164
= 14165 9062
= 14164 1
+ 931 9020
+ 1535 14168
+ 4659 4751
+ 971 14170
= 14171 1501
+ 4659 1
+ 1 4659
= 14173 14174
spec 15 931 1490
spec 14175 9020 14176
refl 14169
law 14178
subst 14172 14168 14032 14177 14179
+ 4659 1501
+ 971 14173
= 14181 14182
+ 4686 8
+ 4686 1
+ 5 14185
= 14184 14186
all 14187
spec 34 931 1490
spec 14188 1535 14189
spec 14183 9020 14190
subst 14167 14169 14033 14180 14191
refl 14163
law 14193
subst 14166 14162 14033 14192 14194
+ 4659 9062
+ 9044 14173
= 14196 14197
spec 14188 64 14189
spec 14198 14155 14199
subst 14161 14163 14034 14195 14200
* 633 1
+ 9020 14202
+ 931 14203
+ 4659 14022
= 14205 14173
= 14022 1
+ 64 1535
+ 9020 14208
+ 9044 971
+ 4751 14210
= 14211 1
+ 9020 1535
+ 64 14213
+ 4751 971
+ 9044 14215
= 14216 9062
spec 11258 1535 11259
refl 14214
law 14219
subst 14217 14213 14155 14218 14220
+ 4751 9062
= 14222 14065
spec 11420 64 11421
spec 14223 1535 14224
subst 14212 14214 14156 14221 14225
= 14022 10386
= 14021 1
* 14039 1
* 14041 5
= 14230 1
+ 59 2421
+ 69 8872
= 14233 1
+ 64 2421
+ 9044 8872
= 14236 9062
refl 14235
law 14238
subst 14237 2421 1535 8881 14239
= 14233 8885
refl 14232
law 14242
subst 14241 59 64 10446 14243
subst 14234 14235 14208 14240 14244
spec 14130 1 14136
subst 14231 14232 14208 14245 14246
= 14021 64
refl 14202
law 14249
subst 14248 633 14039 14148 14250
subst 14228 14229 14208 14247 14251
refl 14203
law 14253
subst 14227 14202 14208 14252 14254
subst 14207 14209 14156 14226 14255
refl 14204
law 14257
subst 14206 14203 14156 14256 14258
+ 1 14022
= 14023 14260
+ 1156 14203
refl 14262
law 14263
subst 14261 1156 931 14087 14264
subst 14031 14204 14157 14259 14265
subst 14031 14157 14034 14201 14266
subst 14031 14034 14035 14154 14267
subst 14025 113 17 14030 14268
subst 14015 633 127 14020 14269
mp 14011 14012 14270
intro 14271
mp 14008 1490 14272
intro 14273
gen 14274
mp 116 1490 14275
intro 14276
dne 14277
mp 14003 1490 14278
intro 14279
gen 14280
mp 131 1490 14281
intro 14282
dne 14283
intro 14284
intro 14285
gen 14286
gen 14287
gen 14288
gen 14289
mp 158 13998 14290
intro 14291
+ 3296 1
= 14293 133
imp 14294 89
all 14295
imp 14296 89
+ 1159 1
= 14298 3296
imp 14299 89
all 14300
imp 14301 89
+ 3296 8
= 14303 133
spec 14300 8 1490
+ 1159 18
= 14306 3333
+ 8196 1
= 14306 14308
= 14306 1
+ 5 3359
+ 1 14311
+ 633 113
+ 8196 3386
= 1 14314
= 14314 1
+ 14039 3333
+ 14041 13963
= 14318 1
+ 1 3359
+ 5 14320
spec 32 3359 8665
+ 378 3333
+ 5 14323
+ 249 13963
+ 17 14325
= 14326 25
= 14325 1
+ 1 3296
+ 5 1159
= 14330 8
spec 8510 112 8511
refl 14329
law 14333
subst 14331 3296 3359 14332 14334
+ 676 8
+ 5 1428
= 14336 14337
all 14338
spec 34 378 1490
spec 14339 1 14340
spec 3324 112 14341
subst 14328 14329 14320 14335 14342
refl 14324
law 14344
subst 14327 14323 14320 14343 14345
+ 14041 1
+ 17 1356
= 14347 14348
spec 8308 378 8309
spec 14349 3333 14350
subst 14319 14324 14321 14346 14351
subst 14319 14321 14312 14322 14352
+ 14039 113
+ 14041 3386
= 14355 14347
refl 14354
law 14357
subst 14356 113 3333 13607 14358
+ 1 3386
= 14314 14360
refl 14313
law 14362
subst 14361 633 14039 14148 14363
subst 14316 14354 14317 14359 14364
subst 14316 14317 14312 14353 14365
subst 14315 14313 14312 14366 14363
+ 3359 13
+ 127 249
+ 14369 8359
= 14370 1
+ 1 14039
+ 112 14372
+ 5 14041
+ 127 14374
= 14375 1
+ 112 14039
+ 1 14377
+ 127 14041
+ 5 14379
= 14380 8
+ 127 25
= 14382 13949
spec 8807 5 8808
spec 14383 378 14384
refl 14378
law 14386
subst 14381 14377 14311 14385 14387
spec 3369 14039 8815
subst 14376 14378 14312 14388 14389
+ 378 13
+ 112 14391
+ 249 8359
+ 127 14393
= 14394 128
= 14393 1
+ 1 633
+ 5 8196
= 14398 8
refl 14397
law 14400
subst 14399 633 14039 14148 14401
spec 3324 5 14341
subst 14396 14397 14372 14402 14403
refl 14392
law 14405
subst 14395 14391 14372 14404 14406
+ 14369 1
+ 127 1356
= 14408 14409
+ 633 1
= 14411 8804
all 14412
spec 23 112 1490
spec 14413 378 14414
spec 14410 13 14415
subst 14371 14392 14373 14407 14416
subst 14371 14373 14312 14390 14417
+ 3359 8
+ 14369 18
= 14420 14408
refl 14419
law 14422
subst 14421 8 13 8607 14423
+ 1 18
= 14306 14425
refl 14303
law 14427
subst 14426 3296 3359 14332 14428
subst 14310 14419 14368 14424 14429
subst 14310 14368 14312 14418 14430
subst 14310 14312 14313 14367 14431
subst 14309 113 17 14030 14432
subst 14307 633 127 14020 14433
mp 14304 14305 14434
intro 14435
mp 14302 1490 14436
intro 14437
gen 14438
mp 116 1490 14439
intro 14440
dne 14441
mp 14297 1490 14442
intro 14443
gen 14444
mp 131 1490 14445
intro 14446
dne 14447
intro 14448
intro 14449
gen 14450
gen 14451
gen 14452
gen 14453
mp 145 14292 14454
intro 14455
= 3367 17
spec 13525 8 1490
+ 378 18
= 14459 1
= 14459 13
= 1 5770
subst 14462 3386 112 1490 5904
refl 112
law 14464
subst 10189 112 3386 14463 14465
+ 1 13963
+ 5770 5
= 1 14468
= 14468 1
+ 6088 5
= 14471 1
+ 5 7160
spec 32 127 8665
+ 17 633
= 14475 25
spec 3313 1 3314
refl 3368
law 14478
subst 14476 128 7160 14477 14479
+ 6088 1
+ 17 1330
= 14481 14482
spec 8308 127 8309
spec 14483 1 14484
subst 14472 3368 14473 14480 14485
subst 14472 14473 14467 14474 14486
= 14468 13
spec 3313 5 3314
refl 3387
law 14490
subst 14488 3386 13963 14489 14491
subst 14470 13972 14467 14487 14492
subst 14469 3387 14467 14493 14491
+ 127 13
+ 378 8359
= 14496 1
+ 5 5770
= 14498 8
refl 14360
law 14500
subst 14499 3386 13963 14489 14501
spec 3325 1 3326
spec 8806 5 14503
subst 14497 14360 14467 14502 14504
= 14459 1330
refl 3367
law 14507
subst 14506 8 13 8607 14508
subst 14460 14495 14467 14505 14509
subst 14460 14467 3387 14494 14510
subst 14461 3386 112 14466 14511
subst 14460 113 17 14030 14512
mp 14457 14458 14513
intro 14514
mp 13527 1490 14515
intro 14516
gen 14517
mp 116 1490 14518
intro 14519
dne 14520
mp 7863 1490 14521
intro 14522
gen 14523
mp 116 1490 14524
intro 14525
dne 14526
intro 14527
intro 14528
gen 14529
gen 14530
gen 14531
mp 126 14456 14532
intro 14533
= 10969 1
spec 106 0 1490
= 3078 1
subst 14537 5 1 1490 10973
mp 14535 14536 14538
intro 14539
intro 14540
gen 14541
gen 14542
mp 111 14534 14543
intro 14544
= 10994 193
spec 100 51 1490
= 1 6
subst 14548 193 222 11013 13760
subst 10998 222 193 14549 10996
mp 14546 14547 14550
intro 14551
gen 14552
mp 103 14545 14553
intro 14554
spec 95 1 1490
spec 3 1 1490
mp 3 14556 14557
intro 14558
gen 14559
mp 98 14555 14560
intro 14561
= 10999 1
spec 90 0 1490
mp 14563 14564 11003
intro 14565
gen 14566
mp 93 14562 14567
intro 14568
* 69 193
* 5 193
* 17 14571
= 14570 14572
imp 84 14573
all 14574
* 59 0
* 1 0
* 5 14577
= 14576 14578
ind 84
* 69 0
= 14581 1
* 5 0
= 13455 70
= 1 14583
mul0 1
law 14586
refl 14577
law 14588
subst 14585 14577 0 14587 14589
refl 14583
law 14591
subst 14584 0 14577 14590 14592
= 1 13455
mul0 5
law 14595
subst 14594 14583 0 14596 14592
subst 2214 14583 14578 14593 14597
mul0 59
law 14599
subst 14582 0 14578 14598 14600
mp 14579 14580 14601
* 507 6
= 14603 1
+ 82 69
* 507 5
+ 14606 507
= 14607 1
+ 83 69
+ 11671 507
= 14610 1
+ 59 5
* 17 14612
+ 69 17
* 112 14614
= 14615 424
* 17 6
= 1 14617
mulS 5 1
law 14619
refl 14571
law 14621
subst 14618 14571 14612 14620 14622
refl 14613
law 14624
subst 14616 14612 14571 14623 14625
= 1 14615
+ 69 1
* 112 14628
+ 11671 424
= 14629 14630
spec 9238 59 9239
spec 14631 5 14632
subst 14627 14613 14609 14633 14625
subst 14611 14613 14572 14626 14634
= 14607 10751
refl 14605
law 14637
subst 14636 82 83 1490 14638
subst 14608 14609 14572 14635 14639
mulS 69 1
law 14641
subst 14604 14605 14572 14640 14642
intro 14643
gen 14644
mp 14575 14602 14645
gen 14646
gen 14647
mp 87 14569 14648
intro 14649
+ 112 17
* 14651 5
= 14652 1
* 1 18
* 5 14651
= 14655 1
+ 4582 64
+ 9020 9044
= 14658 1
+ 70 64
+ 148 9044
= 14661 13407
spec 66 1 1490
spec 65 5 14663
refl 14660
law 14665
subst 14662 64 59 14664 14666
+ 1 9044
= 14658 14668
spec 65 17 14663
refl 14657
law 14671
subst 14669 4582 70 14670 14672
subst 14659 14660 77 14667 14673
* 5 113
+ 9020 59
= 14675 14676
spec 73 17 8454
spec 14677 5 14678
subst 14656 14657 77 14674 14679
* 14651 1
* 1 14651
= 14681 14682
spec 66 18 1490
spec 14683 1 14684
subst 14653 14654 77 14680 14685
gen 14686
gen 14687
gen 14688
mp 81 14650 14689
intro 14690
* 17 13784
* 17 193
+ 69 14693
= 14692 14694
imp 72 14695
all 14696
* 5 10999
+ 59 14583
= 14698 14699
ind 72
* 17 10969
= 14702 1
= 69 1
+ 59 0
+ 69 0
= 14706 14628
refl 14705
law 14708
subst 14707 0 14583 14597 14709
= 1 14706
add0 59
law 14712
subst 14711 14705 59 14713 14709
subst 14704 14705 14699 14710 14714
= 14702 70
refl 14698
law 14717
subst 14716 10999 1 11003 14718
subst 14703 59 14699 14715 14719
mp 14700 14701 14720
* 112 13798
= 14722 1
* 17 9
s 18
* 112 14725
= 14726 1
+ 68 17
* 112 18
+ 14729 112
= 14730 1
+ 71 17
+ 507 148
+ 14733 112
= 14734 1
+ 70 17
+ 69 14736
+ 148 112
+ 507 14738
+ 507 1
= 14739 14740
* 112 6
= 1 14742
mulS 17 1
law 14744
refl 14693
law 14746
subst 14743 14693 14736 14745 14747
refl 14737
law 14749
subst 14741 14736 14693 14748 14750
+ 14733 1
+ 507 13407
= 14752 14753
+ 2953 5
+ 14755 1
+ 2953 8
= 14756 14757
all 14758
spec 23 69 1490
spec 14759 70 14760
spec 14754 17 14761
subst 14735 14737 14694 14751 14762
= 14730 3333
refl 14728
law 14765
subst 14764 68 71 1490 14766
subst 14731 14732 14694 14763 14767
mulS 17 8
law 14769
subst 14727 14728 14694 14768 14770
= 14722 424
addS 5 1
law 14773
refl 14692
law 14775
subst 14772 13784 9 14774 14776
subst 14723 14724 14694 14771 14777
intro 14778
gen 14779
mp 14697 14721 14780
gen 14781
gen 14782
mp 75 14691 14783
intro 14784
= 14571 12531
imp 65 14786
all 14787
= 14577 48
ind 65
= 14583 1
* 0 5
= 1 14792
spec 49 1 1490
refl 48
law 14795
subst 14793 48 0 14794 14796
subst 14791 0 48 14797 14587
mp 14789 14790 14798
= 14617 1
= 14614 1
+ 64 5
* 6 17
= 1 14803
spec 62 1 1490
spec 61 5 14805
refl 12531
law 14807
subst 14804 12531 14802 14806 14808
= 14614 42
refl 14612
law 14811
subst 14810 59 64 1490 14812
subst 14801 14802 12531 14809 14813
subst 14800 14612 12531 14814 14620
intro 14815
gen 14816
mp 14788 14799 14817
gen 14818
mp 67 14785 14819
intro 14820
* 6 193
+ 14571 193
= 14822 14823
imp 61 14824
all 14825
+ 14577 0
= 12655 14827
ind 61
= 12659 1
+ 14583 0
= 1 14831
add0 14577
law 14833
refl 14827
law 14835
subst 14832 14827 14577 14834 14836
subst 2214 14577 14827 14837 14590
subst 14830 0 14827 14838 12663
mp 14828 14829 14839
* 168 6
= 14841 1
+ 11222 168
= 14843 1
+ 60 6
+ 69 5
+ 14846 168
= 14847 1
+ 60 5
s 14849
+ 14846 17
s 14851
= 14852 1
+ 14612 1
s 14854
+ 14614 5
s 14856
= 14857 1
+ 14612 193
+ 14614 6
= 14860 13786
refl 14859
law 14862
subst 14861 14612 14571 14623 14863
= 1 14860
addS 14612 1
law 14866
subst 14865 14859 14855 14867 14863
subst 14858 14859 14823 14864 14868
= 14852 193
+ 14846 1
+ 14628 5
= 14871 14872
+ 603 1
+ 14740 5
= 14874 14875
all 14876
spec 29 59 1490
spec 14877 1 14878
spec 14873 5 14879
refl 14850
law 14881
subst 14870 14849 14854 14880 14882
subst 14853 14855 14823 14869 14883
addS 60 5
law 14885
subst 14848 14850 14823 14884 14886
= 14843 13790
subst 14888 58 60 1490 12783
subst 14844 14845 14823 14887 14889
mulS 6 1
law 14891
subst 14842 12781 14823 14890 14892
intro 14893
gen 14894
mp 14826 14840 14895
gen 14896
mp 63 14821 14897
intro 14898
* 51 193
= 14900 193
imp 56 14901
all 14902
* 51 0
= 14904 0
ind 56
mul0 51
law 14907
mp 14905 14906 14908
* 51 6
= 14910 1
+ 55 51
+ 234 51
= 14913 1
+ 55 0
s 14915
+ 234 0
s 14917
= 14918 1
s 55
= 235 193
refl 14920
law 14922
subst 14921 55 1 1490 14923
= 14918 193
add0 55
law 14926
refl 14916
law 14928
subst 14925 14915 55 14927 14929
subst 14919 14920 193 14924 14930
addS 55 0
law 14932
subst 14914 14916 193 14931 14933
mulS 51 1
law 14935
subst 14911 14912 193 14934 14936
intro 14937
gen 14938
mp 14903 14909 14939
mp 57 14899 14940
intro 14941
= 8401 1
+ 14577 1
+ 14583 5
= 14945 1
= 14945 13
refl 14944
law 14948
subst 14947 14577 0 14587 14949
subst 14946 2 1 14557 14950
mulS 1 0
law 14952
subst 14943 14944 1 14951 14953
gen 14954
mp 54 14942 14955
intro 14956
* 0 193
= 14958 0
imp 49 14959
all 14960
* 0 0
= 14962 0
ind 49
mul0 0
law 14965
mp 14963 14964 14966
* 0 6
= 14968 1
+ 48 0
+ 14792 0
= 14971 1
add0 48
law 14973
subst 14972 48 0 1490 14974
mulS 0 1
law 14976
subst 14969 14970 0 14975 14977
intro 14978
gen 14979
mp 14961 14967 14980
mp 50 14957 14981
intro 14982
= 113 25
imp 14984 3836
= 128 8
= 127 5
imp 14986 14987
all 14988
spec 40 17 1490
spec 14989 5 14990
spec 14985 1 14991
= 135 1
= 13846 1
spec 14 5 10995
subst 14994 13 8 14995 1490
subst 14993 42 8 14996 13882
mp 36 14992 14997
intro 14998
gen 14999
gen 15000
gen 15001
mp 47 14983 15002
intro 15003
+ 17 193
= 15005 13784
imp 15006 37
imp 38 15007
all 15008
= 10969 10999
imp 15010 104
ind 38
subst 14537 10999 1 11003 1490
subst 3656 10969 1 15013 13803
intro 15014
mp 15011 15012 15015
= 13841 9
inj 25 8
law 15018
+ 112 6
= 15020 1
subst 15021 13784 9 14774 1490
= 1 15020
addS 17 1
law 15024
refl 15005
law 15026
subst 15023 15005 13841 15025 15027
subst 13844 15005 9 15022 15028
mp 15017 15019 15029
mp 36 1490 15030
intro 15031
intro 15032
gen 15033
mp 15009 15016 15034
gen 15035
gen 15036
mp 41 15004 15037
intro 15038
+ 112 18
= 15040 1
+ 14651 5
= 15042 1
+ 8359 1
+ 17 112
+ 15045 1
= 15046 9089
spec 8308 17 8309
spec 15047 1 15048
= 15042 13
spec 3334 5 3335
refl 19
law 15052
subst 15050 18 8359 15051 15053
subst 15043 15044 31 15049 15054
= 1 15042
+ 14651 1
= 15057 9088
spec 3389 5 3390
spec 15058 1 15059
subst 15056 19 20 15060 15053
subst 15041 19 31 15055 15061
gen 15062
gen 15063
gen 15064
mp 35 15039 15065
intro 15066
+ 17 13
+ 135 17
= 1 15069
spec 3389 1 3390
spec 8307 5 15071
refl 26
law 15073
subst 15070 26 15068 15072 15074
= 15040 113
refl 20
law 15077
subst 15076 8 13 8607 15078
subst 15041 15068 26 15075 15079
subst 15043 20 26 15080 15060
gen 15081
gen 15082
gen 15083
mp 30 15067 15084
intro 15085
+ 18 193
+ 17 13784
= 15087 15088
imp 21 15089
all 15090
+ 8 0
+ 5 10999
= 15092 15093
ind 21
+ 18 0
= 15096 1
= 18 25
= 1 10969
refl 10999
law 15100
subst 15099 10999 1 11003 15101
refl 8
law 15103
subst 15098 1 10999 15102 15104
add0 8
law 15106
subst 15097 8 15093 15105 15107
mp 15094 15095 15108
+ 14651 6
= 15110 1
s 19
s 15042
= 15113 1
s 20
s 15040
= 15116 1
+ 17 9
+ 112 14725
= 15119 113
= 1 13798
subst 15121 13784 9 14774 13814
refl 15118
law 15123
subst 15120 9 13784 15122 15124
= 1 15119
addS 17 8
law 15127
subst 15126 15118 15115 15128 15124
subst 15117 15118 15088 15125 15129
= 15113 193
refl 15112
law 15132
subst 15131 19 20 1490 15133
subst 15114 15115 15088 15130 15134
addS 18 1
law 15136
subst 15111 15112 15088 15135 15137
intro 15138
gen 15139
mp 15091 15109 15140
gen 15141
gen 15142
mp 24 15086 15143
intro 15144
= 13784 10941
imp 14 15146
all 15147
= 10999 2
ind 14
+ 0 5
= 1 15151
refl 2
law 15153
subst 15152 2 1 14557 15154
subst 14535 1 2 15155 11003
mp 15149 15150 15156
= 14725 1
s 13
= 1 10944
spec 11 1 1490
spec 10 5 15161
subst 15160 10941 15159 15162 11015
= 14725 193
refl 9
law 15165
subst 15164 8 13 1490 15166
subst 15158 15159 10941 15163 15167
subst 13799 9 10941 15168 14774
intro 15169
gen 15170
mp 15148 15157 15171
gen 15172
mp 16 15145 15173
intro 15174
+ 6 193
s 13784
= 15176 15177
imp 10 15178
all 15179
+ 193 0
= 15181 11000
ind 10
+ 6 0
= 15184 1
subst 13737 1 10999 15102 13760
add0 193
law 15187
subst 15185 193 11000 15186 15188
mp 15182 15183 15189
+ 168 6
= 15191 1
s 7
s 10947
= 15194 1
s 9
s 14725
= 15197 193
refl 15196
law 15199
subst 15198 9 13784 15122 15200
= 15194 193
refl 15193
law 15203
subst 15202 7 9 1490 15204
subst 15195 15196 15177 15201 15205
addS 6 1
law 15207
subst 15192 15193 15177 15206 15208
intro 15209
gen 15210
mp 15180 15190 15211
gen 15212
mp 12 15175 15213
intro 15214
+ 0 193
= 15216 193
imp 3 15217
all 15218
+ 0 0
= 15220 0
ind 3
add0 0
law 15223
mp 15221 15222 15224
+ 0 6
= 15226 1
s 2
s 15151
= 15229 193
refl 15228
law 15231
subst 15230 2 1 1490 15232
addS 0 1
law 15234
subst 15227 15228 193 15233 15235
intro 15236
gen 15237
mp 15219 15225 15238
mp 4 15215 15239"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)))))))))))) :=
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
