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
+ 5 3
= 11 1
imp 12 7
all 13
imp 14 7
v n2
= 16 0
imp 15 17
v n4
+ 19 3
= 20 1
imp 21 7
all 22
imp 23 7
imp 24 17
= 4 19
imp 26 7
all 27
imp 28 7
v n1
s 30
= 31 19
* 1 30
s 33
= 4 34
imp 35 7
all 36
imp 37 7
* 3 34
+ 39 1
= 16 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
s 16
+ 48 3
v n6
= 49 50
imp 51 7
all 52
imp 53 7
+ 31 3
v n3
* 48 56
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 30
= 19 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n11
* 30 72
s 73
+ 74 3
s 48
* 76 56
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 19 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 54 92
all 93
all 94
s 56
+ 96 3
s 19
* 98 30
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 56
= 16 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 95 114
imp 115 7
imp 116 7
imp 47 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
= 55 50
imp 126 7
all 127
imp 128 7
+ 50 3
v n7
* 30 131
= 130 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 129 137
imp 138 7
imp 139 7
imp 125 140
imp 141 7
imp 142 7
imp 32 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 29 151
imp 10 152
imp 153 7
imp 25 154
imp 155 7
imp 156 7
imp 18 157
imp 158 7
v n9
* 30 160
s 161
+ 162 3
= 163 78
imp 164 7
all 165
imp 166 7
+ 83 161
= 19 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 167 173
imp 174 7
imp 71 175
imp 54 176
all 177
all 178
imp 179 114
imp 180 7
imp 181 7
imp 47 182
imp 183 7
imp 184 7
all 185
imp 186 7
imp 187 7
all 188
imp 189 7
= 55 19
imp 191 7
all 192
imp 193 7
= 49 56
imp 195 7
all 196
imp 197 7
imp 194 198
imp 190 199
imp 159 200
imp 10 201
all 202
all 203
all 204
all 205
all 206"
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
= 224 17
imp 229 89
all 230
imp 231 89
= 113 51
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 6 17
* 51 5
s 244
= 224 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n6
= 169 259
imp 260 89
all 261
imp 262 89
* 168 112
s 264
= 7 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 5
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n9
* 5 279
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 278 298
imp 263 299
all 300
all 301
s 112
+ 303 1
s 127
* 305 5
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 112
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 320 89
imp 302 321
imp 322 89
imp 323 89
imp 258 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 7 127
imp 333 89
all 334
imp 335 89
v n5
* 5 337
= 128 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
imp 332 346
imp 347 89
imp 348 89
imp 243 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 232 357
imp 228 358
imp 359 89
imp 242 360
imp 361 89
imp 362 89
imp 237 363
imp 364 89
imp 365 357
imp 232 366
imp 228 367
all 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 338
+ 396 1
= 397 285
imp 398 89
all 399
imp 400 89
+ 290 338
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 278 409
imp 395 410
all 411
all 412
imp 258 89
imp 413 414
imp 415 89
imp 416 89
imp 258 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 303
imp 482 89
all 483
imp 484 89
* 303 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 265 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 269 506
imp 507 89
imp 508 278
all 509
all 510
all 511
all 512
imp 278 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 337
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 337
s 558
* 559 5
* 303 337
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 219 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 303 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 303
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 337 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 337 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 337
imp 686 89
all 687
imp 688 89
* 168 259
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 278 546
all 730
all 731
all 732
all 733
+ 305 1
s 337
= 735 736
imp 737 89
all 738
imp 739 89
+ 306 112
= 741 337
* 305 1
+ 743 17
= 744 337
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 303
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 278 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 337 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 278
imp 263 853
all 854
all 855
imp 856 89
imp 320 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 279 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 337 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 285
imp 913 89
all 914
imp 915 89
+ 290 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 278 924
imp 263 925
all 926
all 927
imp 928 321
imp 929 89
imp 930 89
imp 258 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 259
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 337
s 948
+ 949 1
s 305
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 259
s 988
+ 989 1
= 990 285
imp 991 89
all 992
imp 993 89
+ 290 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 278 1002
imp 395 1003
all 1004
all 1005
= 304 245
imp 1007 89
all 1008
imp 1009 89
+ 250 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 258 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 304 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 258 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 285
imp 1066 89
all 1067
imp 1068 89
+ 290 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 278 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 304 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 258 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 258 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 259
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 299
all 1156
all 1157
* 337 112
s 1159
+ 1160 1
+ 259 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 258 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 332 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 299
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 258 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 299
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 258 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 337
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 224 337
imp 1272 89
all 1273
imp 1274 89
+ 337 1
= 1276 51
imp 1277 89
all 1278
imp 1279 89
= 17 0
imp 1280 1281
= 128 51
imp 1283 89
all 1284
imp 1285 89
imp 1286 1281
= 224 127
imp 1288 89
all 1289
imp 1290 89
= 6 127
v n11
* 5 1293
s 1294
+ 1295 1
= 1296 285
imp 1297 89
all 1298
imp 1299 89
+ 290 1294
= 127 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 278 1308
imp 263 1309
all 1310
all 1311
imp 1312 321
imp 1313 89
imp 1314 89
imp 258 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 7 259
imp 1324 89
all 1325
imp 1326 89
+ 259 1
= 1328 910
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1323 1336
imp 1337 89
imp 1338 89
imp 1292 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1291 1347
imp 1275 1348
imp 1349 89
imp 1287 1350
imp 1351 89
imp 1352 89
imp 1282 1353
imp 1354 89
imp 332 807
imp 117 1356
imp 1355 1357
imp 1275 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 117 89
imp 807 89
imp 1366 336
hyp
spec 221 17 1368
spec 1367 5 1369
spec 181 1 1368
= 1276 5
imp 1372 89
all 1373
imp 1374 89
imp 1375 186
imp 689 1376
= 304 17
imp 1378 89
all 1379
imp 1380 89
= 304 5
imp 1382 89
all 1383
imp 1384 89
imp 108 1385
imp 1381 1386
all 1387
spec 125 193 1368
spec 1388 112 1389
spec 1377 1 1390
mp 336 1391 1368
= 224 259
imp 1393 89
all 1394
imp 1395 89
= 1328 51
imp 1397 89
all 1398
imp 1399 89
= 112 0
imp 1400 1401
imp 1280 1401
= 6 337
v n12
* 5 1405
s 1406
+ 1407 1
= 1408 285
imp 1409 89
all 1410
imp 1411 89
+ 290 1406
= 127 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 278 1420
imp 263 1421
all 1422
all 1423
imp 1424 321
imp 1425 89
imp 1426 89
imp 258 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
= 7 696
imp 1436 89
all 1437
imp 1438 89
+ 696 1
= 1440 1063
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
imp 1435 1448
imp 1449 89
imp 1450 89
imp 1404 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1275 1459
imp 1396 1460
imp 1461 89
imp 1403 1462
imp 1463 89
imp 1464 89
imp 1402 1465
imp 1466 89
v n10
* 5 1468
s 1469
+ 1470 1
= 1471 285
imp 1472 89
all 1473
imp 1474 89
+ 290 1469
= 127 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 278 1483
imp 1062 1484
all 1485
all 1486
imp 1487 1097
imp 1488 89
imp 1489 89
imp 258 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 1375
imp 132 1499
imp 1467 1500
imp 1396 1501
= 224 696
imp 1503 89
all 1504
imp 1505 89
= 1440 51
imp 1507 89
all 1508
imp 1509 89
= 127 0
imp 1510 1511
imp 1400 1511
= 6 259
v n13
* 5 1515
s 1516
+ 1517 1
= 1518 285
imp 1519 89
all 1520
imp 1521 89
+ 290 1516
= 127 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 278 1530
imp 263 1531
all 1532
all 1533
imp 1534 321
imp 1535 89
imp 1536 89
imp 258 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 7 843
imp 1546 89
all 1547
imp 1548 89
+ 843 1
= 1550 280
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1557 89
imp 1545 1558
imp 1559 89
imp 1560 89
imp 1514 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1396 1569
imp 1506 1570
imp 1571 89
imp 1513 1572
imp 1573 89
imp 1574 89
imp 1512 1575
imp 1576 89
= 1276 17
imp 1578 89
all 1579
imp 1580 89
= 1328 5
imp 1582 89
all 1583
imp 1584 89
imp 1323 1585
imp 1581 1586
imp 1577 1587
imp 1506 1588
all 1589
= 224 843
imp 1591 89
all 1592
imp 1593 89
= 1550 51
imp 1595 89
all 1596
imp 1597 89
imp 1598 1281
imp 1510 1281
v n14
* 5 1601
s 1602
+ 1603 1
= 1604 285
imp 1605 89
all 1606
imp 1607 89
+ 290 1602
= 127 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 278 1616
imp 263 1617
all 1618
all 1619
imp 1620 321
imp 1621 89
imp 1622 89
imp 258 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 7 279
imp 1632 89
all 1633
imp 1634 89
+ 279 1
= 1636 1469
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 1643 89
imp 1631 1644
imp 1645 89
imp 1646 89
imp 1292 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1506 1655
imp 1594 1656
imp 1657 89
imp 1600 1658
imp 1659 89
imp 1660 89
imp 1599 1661
imp 1662 89
= 1440 5
imp 1664 89
all 1665
imp 1666 89
imp 1435 1667
imp 117 1668
imp 1663 1669
imp 1594 1670
all 1671
all 1672
= 224 279
imp 1674 89
all 1675
imp 1676 89
= 1636 51
imp 1678 89
all 1679
imp 1680 89
imp 1681 1281
v n15
* 5 1683
s 1684
+ 1685 1
= 1686 285
imp 1687 89
all 1688
imp 1689 89
+ 290 1684
= 127 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 278 1698
imp 263 1699
all 1700
all 1701
imp 1702 321
imp 1703 89
imp 1704 89
imp 258 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 1328 1294
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1327 1718
imp 1719 89
imp 1720 89
imp 1713 1721
imp 1722 89
imp 1723 89
imp 1292 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1291 1732
imp 1677 1733
imp 1734 89
imp 1287 1735
imp 1736 89
imp 1737 89
imp 1682 1738
imp 1739 89
imp 1545 807
imp 117 1741
imp 1740 1742
imp 1677 1743
all 1744
all 1745
all 1746
spec 1363 127 1368
spec 1747 112 1748
spec 1673 17 1749
spec 1590 5 1750
spec 1502 1 1751
mp 1275 1752 1368
mp 1355 1753 1368
mp 117 1754 1368
mp 332 1755 1368
mp 807 1392 1756
mp 180 1371 1757
intro 1758
mp 1365 1370 1759
intro 1760
intro 1761
intro 1762
intro 1763
gen 1764
gen 1765
gen 1766
gen 1767
gen 1768
intro 1769
imp 1286 89
imp 1400 191
imp 1280 191
imp 243 1451
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1275 1781
imp 1396 1782
imp 1783 89
imp 1773 1784
imp 1785 89
imp 1786 89
imp 1772 1787
imp 1788 89
imp 1789 1781
imp 1275 1790
imp 1396 1791
imp 1510 191
= 128 280
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 336 1798
imp 1799 89
imp 1800 89
imp 1545 1801
imp 1802 89
imp 1803 89
imp 243 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 232 1812
imp 1506 1813
imp 1814 89
imp 242 1815
imp 1816 89
imp 1817 89
imp 1793 1818
imp 1819 89
imp 1820 1812
imp 232 1821
imp 1506 1822
all 1823
spec 370 127 1368
spec 1824 112 1825
spec 1792 17 1826
mp 1275 1827 1368
imp 1375 89
= 7 337
imp 1830 89
all 1831
imp 1832 89
imp 1829 1833
spec 221 112 1368
spec 1834 51 1835
mp 1771 1836 1368
mp 1291 1828 1837
mp 1355 1838 1368
= 1328 112
imp 1840 89
all 1841
imp 1842 89
+ 910 1
= 1844 112
imp 1845 89
all 1846
imp 1847 89
* 17 843
= 1440 1849
imp 1850 89
all 1851
imp 1852 89
+ 1849 1
= 1854 5
imp 1855 89
all 1856
imp 1857 89
imp 1858 1667
imp 1853 1859
= 1550 17
imp 1861 89
all 1862
imp 1863 89
= 1550 5
imp 1865 89
all 1866
imp 1867 89
imp 108 1868
imp 1864 1869
all 1870
* 1 259
spec 125 337 1368
spec 1871 1872 1873
spec 1860 17 1874
mp 1332 1875 1368
imp 1201 1309
all 1877
all 1878
+ 736 1
= 1880 1206
imp 1881 89
all 1882
imp 1883 89
+ 1211 337
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 1879 1893
imp 1894 89
imp 1895 89
imp 258 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 944 1309
all 1905
all 1906
* 112 279
s 1908
+ 1909 1
= 1910 953
imp 1911 89
all 1912
imp 1913 89
+ 958 1908
= 17 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1914 1920
imp 1921 89
imp 1922 89
imp 1907 1923
imp 1924 89
imp 1925 89
imp 258 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
= 169 127
imp 1935 89
all 1936
imp 1937 89
= 372 696
imp 1939 89
all 1940
imp 1941 89
= 372 843
imp 1943 89
all 1944
imp 1945 89
= 304 337
imp 1947 89
all 1948
imp 1949 89
s 696
= 169 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 1421
all 1956
all 1957
* 127 1468
s 1959
+ 1960 1
s 736
* 1962 5
s 1963
= 1961 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 1959
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1977 89
imp 1958 1978
imp 1979 89
imp 1980 89
imp 258 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 169 279
imp 1990 89
all 1991
imp 1992 89
imp 1993 1421
all 1994
all 1995
* 1951 5
s 1997
= 304 1998
imp 1999 89
all 2000
imp 2001 89
* 1 1998
+ 2003 112
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
imp 2011 89
imp 1996 2012
imp 2013 89
imp 2014 89
imp 258 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 1858
imp 1989 2024
imp 1950 2025
imp 1946 2026
= 372 279
imp 2028 89
all 2029
imp 2030 89
= 735 259
imp 2032 89
all 2033
imp 2034 89
s 843
= 169 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 1531
all 2041
all 2042
s 940
* 2044 5
s 2045
= 735 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 127
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2059 89
imp 2043 2060
imp 2061 89
imp 2062 89
imp 258 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 169 1468
imp 2072 89
all 2073
imp 2074 89
imp 2075 1531
all 2076
all 2077
* 2036 5
s 2079
= 304 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 112
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 89
imp 2078 2094
imp 2095 89
imp 2096 89
imp 258 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 108
imp 2071 2106
imp 2035 2107
imp 2031 2108
all 2109
= 372 1468
imp 2111 89
all 2112
imp 2113 89
= 1880 112
imp 2115 89
all 2116
imp 2117 89
s 279
= 169 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 1617
all 2124
all 2125
s 1951
* 2127 5
s 2128
= 735 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 127
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2126 2143
imp 2144 89
imp 2145 89
imp 258 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 1062 1617
all 2155
all 2156
imp 2157 1097
imp 2158 89
imp 2159 89
imp 258 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 108
imp 2154 2169
imp 2118 2170
imp 2114 2171
all 2172
all 2173
= 372 1293
imp 2175 89
all 2176
imp 2177 89
imp 1201 1699
all 2179
all 2180
imp 2181 1220
imp 2182 89
imp 2183 89
imp 258 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 1062 1699
all 2193
all 2194
imp 2195 1097
imp 2196 89
imp 2197 89
imp 258 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 108
imp 2192 2207
imp 132 2208
imp 2178 2209
all 2210
all 2211
all 2212
spec 1270 259 1368
spec 2213 6 2214
spec 2174 112 2215
spec 2110 1872 2216
spec 2027 17 2217
= 372 223
imp 2219 89
all 2220
imp 2221 89
= 224 5
imp 2223 89
all 2224
imp 2225 89
imp 2226 376
imp 2222 2227
imp 108 376
imp 435 2229
all 2230
spec 125 51 1368
spec 2231 223 2232
spec 2228 259 2233
spec 102 51 1368
mp 2222 2234 2235
mp 1506 2236 1368
mp 1942 2218 2237
= 8 337
imp 2239 89
all 2240
imp 2241 89
= 1 168
refl 6
law 2244
subst 2243 6 127 1368 2245
subst 2242 127 6 2246 1368
mp 1938 2238 2247
imp 1062 1421
all 2249
all 2250
imp 2251 1097
imp 2252 89
imp 2253 89
imp 258 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
* 112 1468
s 2263
+ 2264 1
= 2265 1964
imp 2266 89
all 2267
imp 2268 89
+ 1969 2263
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 1958 2278
imp 2279 89
imp 2280 89
imp 258 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2262 2289
imp 944 1531
all 2291
all 2292
* 112 1293
s 2294
+ 2295 1
= 2296 953
imp 2297 89
all 2298
imp 2299 89
+ 958 2294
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
imp 258 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1545 2320
all 2321
spec 981 259 1368
spec 2322 5 2323
spec 2290 1 2324
mp 1323 2325 1368
mp 1934 2248 2326
mp 1904 2327 1368
mp 1848 1876 2328
intro 2329
mp 1332 1368 1368
intro 2331
intro 2332
mp 1334 1368 2333
intro 2334
dne 2335
mp 1332 2330 2336
intro 2337
mp 1327 1368 1368
intro 2339
intro 2340
mp 1334 1368 2341
intro 2342
dne 2343
mp 1327 2338 2344
intro 2345
mp 1335 1368 1368
intro 2347
intro 2348
mp 1337 1368 2349
intro 2350
dne 2351
mp 1335 2346 2352
intro 2353
mp 1323 1368 1368
intro 2355
intro 2356
mp 1337 1368 2357
intro 2358
dne 2359
mp 1323 2354 2360
intro 2361
mp 1338 1368 1368
intro 2363
intro 2364
mp 1340 1368 2365
intro 2366
dne 2367
mp 1338 2362 2368
intro 2369
mp 1292 1368 1368
intro 2371
intro 2372
mp 1340 1368 2373
intro 2374
dne 2375
mp 1292 2370 2376
intro 2377
mp 1341 2378 1368
mp 1843 1368 2379
intro 2380
gen 2381
mp 1343 1368 2382
intro 2383
dne 2384
mp 1581 1368 2385
intro 2386
gen 2387
mp 1346 1839 2388
intro 2389
dne 2390
mp 807 1368 2391
intro 2392
imp 376 1375
imp 1280 2394
= 1328 17
imp 2396 89
all 2397
imp 2398 89
imp 108 1585
imp 2399 2400
all 2401
spec 125 112 1368
spec 2402 51 2403
spec 2395 1 2404
mp 1286 2405 1368
imp 1498 376
imp 1323 376
all 2408
spec 1257 127 1368
spec 2228 127 2233
mp 2222 2411 2235
mp 1275 2412 1368
mp 1262 2410 2413
spec 2409 5 2414
spec 2407 1 2415
mp 332 2416 1368
mp 376 2406 2417
mp 807 1368 2418
intro 2419
mp 1771 2393 2420
intro 2421
dne 2422
intro 2423
intro 2424
intro 2425
intro 2426
gen 2427
gen 2428
gen 2429
gen 2430
gen 2431
mp 1364 1770 2432
intro 2433
= 444 5
imp 2435 89
all 2436
imp 2437 89
imp 192 121
imp 2438 2439
spec 390 5 1368
spec 2440 1 2441
= 1276 127
imp 2443 89
all 2444
imp 2445 89
imp 1993 1484
all 2447
all 2448
= 1880 1998
imp 2450 89
all 2451
imp 2452 89
+ 2003 337
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 2449 2462
imp 2463 89
imp 2464 89
imp 258 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1201 1484
all 2474
all 2475
= 304 1206
imp 2477 89
all 2478
imp 2479 89
+ 1211 112
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 2476 2489
imp 2490 89
imp 2491 89
imp 258 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 2438
imp 2473 2501
imp 2446 2502
= 1328 337
imp 2504 89
all 2505
imp 2506 89
imp 2075 1309
all 2508
all 2509
= 735 2080
imp 2511 89
all 2512
imp 2513 89
+ 2085 127
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 2510 2523
imp 2524 89
imp 2525 89
imp 258 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1993 1309
all 2535
all 2536
imp 2537 2012
imp 2538 89
imp 2539 89
imp 258 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 387
imp 2534 2549
imp 2507 2550
all 2551
= 1440 112
imp 2553 89
all 2554
imp 2555 89
= 169 1293
imp 2557 89
all 2558
imp 2559 89
imp 2560 1421
all 2561
all 2562
* 2119 5
s 2564
= 735 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 127
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2563 2579
imp 2580 89
imp 2581 89
imp 258 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2262 387
imp 2590 2591
imp 2556 2592
all 2593
all 2594
imp 1201 1531
all 2596
all 2597
imp 2598 1220
imp 2599 89
imp 2600 89
imp 258 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 1062 1531
all 2610
all 2611
imp 2612 1097
imp 2613 89
imp 2614 89
imp 258 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 387
imp 2609 2624
imp 132 2625
all 2626
all 2627
all 2628
spec 1252 127 1368
spec 2629 112 2630
spec 2595 17 2631
spec 2552 5 2632
spec 2503 1 2633
mp 132 2634 1368
mp 1231 2635 1368
mp 1245 2636 1368
mp 387 2442 2637
= 0 1
imp 2639 89
imp 376 2640
spec 189 0 1368
spec 2641 1 2642
imp 2500 376
mp 1262 2410 1368
spec 2409 17 2645
spec 2644 1 2646
mp 1245 2647 1368
mp 376 2643 2648
= 1 5
refl 1
law 2651
subst 2650 1 0 1368 2652
mp 2639 2649 2653
intro 2654
mp 192 2638 2655
intro 2656
intro 2657
intro 2658
intro 2659
gen 2660
gen 2661
gen 2662
gen 2663
gen 2664
mp 1271 2434 2665
intro 2666
imp 1058 376
all 2668
imp 1255 2669
all 2670
imp 1030 376
all 2672
ind 1255
imp 395 925
all 2675
all 2676
imp 2677 1019
imp 2678 89
imp 2679 89
imp 258 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 1031
spec 1033 5 1368
spec 2689 1 2690
mp 1030 2691 1368
subst 2650 1 51 2692 2652
spec 92 51 1368
subst 376 51 1 2693 2694
intro 2695
gen 2696
mp 2673 2674 2697
imp 1955 1078
all 2699
all 2700
= 304 1964
imp 2702 89
all 2703
imp 2704 89
+ 1969 112
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 2701 2714
imp 2715 89
imp 2716 89
imp 258 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 1204 2489
imp 2726 89
imp 2727 89
imp 258 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
* 1 127
= 5 2737
imp 2738 89
imp 2736 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2725 2744
imp 944 299
all 2746
all 2747
imp 2748 1047
imp 2749 89
imp 2750 89
imp 258 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
* 1 337
= 5 2760
imp 2761 89
imp 1498 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2759 2767
all 2768
spec 1119 17 1368
spec 2769 5 2770
spec 2745 1 2771
mp 1058 2772 1368
= 1 17
mp 1110 1368 1368
intro 2775
intro 2776
mp 1112 1368 2777
intro 2778
dne 2779
refl 5
law 2781
subst 2774 5 1109 2780 2782
spec 442 1 1368
spec 441 112 2784
imp 2736 376
spec 2786 1 1368
mp 1108 1368 1368
intro 2788
intro 2789
mp 1112 1368 2790
intro 2791
dne 2792
mp 1108 2787 2793
mp 376 2785 2794
mp 542 2795 1368
subst 376 1109 5 2783 2796
mp 435 1368 2797
intro 2798
gen 2799
mp 1115 2773 2800
intro 2801
dne 2802
intro 2803
gen 2804
intro 2805
gen 2806
mp 2671 2698 2807
intro 2808
gen 2809
mp 1258 2667 2810
intro 2811
imp 1323 89
all 2813
imp 1435 89
all 2815
imp 2816 89
spec 986 337 1368
spec 2817 1 2818
* 127 1
= 2820 112
imp 2821 89
all 2822
imp 2823 89
* 337 1
= 2825 5
imp 2826 89
all 2827
imp 2828 89
imp 2537 2462
imp 2830 89
imp 2831 89
imp 258 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
* 259 112
s 2841
+ 2842 1
= 2843 1998
imp 2844 89
all 2845
imp 2846 89
+ 2003 2841
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2847 2853
imp 2854 89
imp 2855 89
imp 2537 2856
imp 2857 89
imp 2858 89
imp 258 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2075 1421
all 2868
all 2869
* 696 127
s 2871
+ 2872 1
= 2873 2080
imp 2874 89
all 2875
imp 2876 89
+ 2085 2871
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
imp 2870 2886
imp 2887 89
imp 2888 89
imp 258 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2870 2094
imp 2898 89
imp 2899 89
imp 258 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
* 127 5
= 2909 1
imp 2908 2910
imp 2897 2911
imp 2560 1531
all 2913
all 2914
imp 2915 2579
imp 2916 89
imp 2917 89
imp 258 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
= 304 2565
imp 2927 89
all 2928
imp 2929 89
+ 2570 112
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2915 2939
imp 2940 89
imp 2941 89
imp 258 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 104
imp 2926 2951
all 2952
imp 2157 1133
imp 2954 89
imp 2955 89
imp 258 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2168 104
imp 2964 2965
all 2966
all 2967
spec 1149 259 1368
spec 2968 127 2969
spec 2953 444 2970
spec 2912 17 2971
imp 689 1421
all 2973
all 2974
* 303 5
s 2976
= 2873 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 2871
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2975 2991
imp 2992 89
imp 2993 89
imp 258 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
+ 1293 696
= 169 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 1421
all 3008
all 3009
* 696 112
s 3011
+ 3012 1
+ 279 337
s 3014
* 3015 5
s 3016
= 3013 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 3011
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3010 3031
imp 3032 89
imp 3033 89
imp 258 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2262 3042
+ 1405 259
= 169 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 1531
all 3049
all 3050
* 843 112
s 3052
+ 3053 1
+ 1468 127
s 3055
* 3056 5
s 3057
= 3054 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 3052
= 17 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 89
imp 3051 3072
imp 3073 89
imp 3074 89
imp 258 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 1545 3083
all 3084
+ 940 1
= 3086 2080
imp 3087 89
all 3088
imp 3089 89
+ 2085 259
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3090 3096
imp 3097 89
imp 3098 89
imp 2510 3099
imp 3100 89
imp 3101 89
imp 258 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 2563 2939
imp 3111 89
imp 3112 89
imp 258 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
+ 1515 259
= 169 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 1617
all 3127
all 3128
+ 1293 127
s 3130
* 3131 5
s 3132
= 1161 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 1159
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3129 3147
imp 3148 89
imp 3149 89
imp 258 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 1631 3158
all 3159
all 3160
imp 3121 3161
imp 1155 1699
all 3163
all 3164
imp 3165 1179
imp 3166 89
imp 3167 89
imp 258 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 1713 3176
all 3177
all 3178
imp 1545 3179
all 3180
spec 1196 259 1368
spec 3181 337 3182
spec 3162 112 3183
mp 3110 3184 1368
spec 3085 5 3185
spec 3043 1 3186
mp 1323 3187 1368
subst 3002 653 127 1368 3188
mp 2867 2972 3189
mp 2840 3190 1368
= 444 444
= 2820 2909
imp 3193 89
spec 3194 1 1368
refl 444
law 3196
mp 3192 3195 3197
intro 3198
subst 2829 444 17 3191 3199
mp 2824 1368 3200
intro 3201
gen 3202
mp 2814 2819 3203
intro 3204
dne 3205
mp 448 1368 3206
intro 3207
gen 3208
mp 131 1368 3209
intro 3210
dne 3211
intro 3212
intro 3213
intro 3214
gen 3215
gen 3216
gen 3217
gen 3218
gen 3219
mp 1253 2812 3220
intro 3221
+ 843 940
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 299
all 3228
all 3229
+ 259 305
s 3231
* 3232 5
s 3233
= 1161 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 1159
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3230 3248
imp 3249 89
imp 3250 89
imp 258 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 2759 3259
all 3260
imp 1192 3261
all 3262
imp 395 1078
all 3264
all 3265
imp 3266 1019
imp 3267 89
imp 3268 89
imp 258 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
+ 696 0
= 169 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 1078
all 3283
all 3284
* 127 112
s 3286
+ 3287 1
+ 337 0
s 3289
* 3290 5
s 3291
= 3288 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 3286
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 89
imp 3285 3306
imp 3307 89
imp 3308 89
imp 258 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3277 3317
all 3318
ind 1192
+ 843 0
= 169 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 299
all 3326
all 3327
+ 259 0
s 3329
* 3330 5
s 3331
= 304 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 112
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3328 3346
imp 3347 89
imp 3348 89
imp 258 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
= 1 69
= 70 17
imp 395 299
all 3360
all 3361
imp 3362 1019
imp 3363 89
imp 3364 89
imp 258 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 1031
spec 1033 112 1368
spec 3374 1 3375
mp 3277 3376 1368
subst 2650 1 51 3377 2652
spec 53 5 1368
subst 3359 51 1 3378 3379
refl 59
law 3381
subst 3358 59 5 3380 3382
imp 689 299
all 3384
all 3385
= 1880 2977
imp 3387 89
all 3388
imp 3389 89
+ 2982 337
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
imp 3398 89
imp 3386 3399
imp 3400 89
imp 3401 89
imp 258 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
+ 17 0
+ 112 0
= 1 3412
add0 17
law 3414
refl 3411
law 3416
subst 3413 3411 17 3415 3417
subst 3410 17 3411 3418 1368
subst 3357 5 59 3383 3419
intro 3420
gen 3421
mp 3319 3320 3422
imp 1955 1484
all 3424
all 3425
imp 3426 2714
imp 3427 89
imp 3428 89
imp 258 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 1879 2489
imp 3438 89
imp 3439 89
imp 258 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
= 5 1872
imp 3449 89
imp 3448 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3437 3455
imp 1907 1047
imp 3457 89
imp 3458 89
imp 258 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
* 1 696
= 5 3468
imp 3469 89
imp 2262 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3467 3475
all 3476
spec 1119 127 1368
spec 3477 5 3478
spec 3456 1 3479
mp 2759 3480 1368
+ 279 1951
= 169 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 1484
all 3487
all 3488
* 259 127
s 3490
+ 3491 1
+ 696 736
s 3493
* 3494 5
s 3495
= 3492 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 3490
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 3509 89
imp 3489 3510
imp 3511 89
imp 3512 89
imp 258 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
+ 1468 2036
= 169 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 1309
all 3527
all 3528
s 3223
* 3530 5
s 3531
= 304 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 112
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3529 3546
imp 3547 89
imp 3548 89
imp 258 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
* 444 337
* 2909 259
= 3559 1
* 112 2760
* 127 988
= 3562 2820
subst 2774 5 2760 1368 2782
refl 3561
law 3565
subst 3563 2760 5 3564 3566
* 1 948
= 1 3562
= 3562 1
* 1109 337
* 5 127
* 3572 1
* 5 2820
= 3573 3574
spec 86 1 1368
spec 85 112 3576
spec 3575 337 3577
= 3559 1872
= 2820 2737
spec 66 112 1368
spec 3580 1 3581
refl 3558
law 3583
subst 3579 444 1109 3582 3584
= 1 3559
* 2909 1
* 127 59
= 3587 3588
* 337 5
* 3590 1
* 337 59
= 3591 3592
all 3593
spec 86 112 1368
spec 3594 1 3595
spec 3589 337 3596
subst 3586 3558 3561 3597 3584
subst 3570 3558 3571 3585 3598
subst 3570 3571 3568 3578 3599
subst 3569 3561 3568 3600 3566
subst 3560 3571 3568 3578 3585
subst 3560 3568 3561 3601 3602
subst 3560 3561 148 3567 3603
imp 689 1309
all 3605
all 3606
* 2871 279
s 3608
+ 3609 1
= 3610 2977
imp 3611 89
all 3612
imp 3613 89
+ 2982 3608
= 17 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 89
imp 3607 3623
imp 3624 89
imp 3625 89
imp 258 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
s 133
+ 127 168
+ 337 112
s 3637
= 3638 1
+ 17 127
+ 51 3640
+ 337 303
= 1 3642
= 3642 1
+ 51 17
+ 127 3645
+ 51 112
+ 337 3647
= 3648 1
+ 51 133
+ 51 3637
= 3651 372
+ 1 337
= 1276 3653
spec 15 127 1368
spec 3654 17 3655
refl 3650
law 3657
subst 3652 133 3640 3656 3658
+ 337 372
+ 51 1276
= 3660 3661
+ 259 8
+ 5 1328
= 3663 3664
all 3665
spec 34 127 1368
spec 3666 51 3667
spec 3662 17 3668
subst 3649 3650 3641 3659 3669
= 3642 1276
= 303 1
+ 17 51
+ 1 112
= 113 3674
spec 15 17 1368
spec 3675 51 3676
+ 112 51
= 1 3678
= 3678 1
s 3411
s 3412
= 3682 193
refl 3681
law 3684
subst 3683 3411 17 3415 3685
addS 17 0
law 3687
subst 3680 3681 168 3686 3688
refl 3673
law 3690
subst 3679 3673 168 3689 3691
subst 3672 3673 3645 3677 3692
refl 3636
law 3694
subst 3671 168 3645 3693 3695
subst 3644 3646 3641 3670 3696
subst 3643 3636 3641 3697 3695
+ 3640 51
+ 112 337
+ 3700 51
= 3701 1
+ 51 127
+ 17 3703
+ 112 372
+ 51 113
= 3705 3706
+ 127 8
+ 5 128
= 3708 3709
all 3710
spec 34 17 1368
spec 3711 51 3712
spec 3707 127 3713
+ 127 51
+ 17 3715
+ 337 51
+ 112 3717
= 3718 113
spec 3654 51 3655
refl 3716
law 3721
subst 3719 3715 3703 3720 3722
+ 3700 1
+ 112 1276
= 3724 3725
+ 127 5
+ 3727 1
= 3728 3708
all 3729
spec 23 17 1368
spec 3730 127 3731
spec 3726 51 3732
subst 3702 3716 3704 3723 3733
subst 3702 3704 3641 3714 3734
s 3640
= 1 3701
+ 3640 0
s 3738
+ 3700 0
s 3740
= 3741 193
add0 3640
law 3743
refl 3739
law 3745
subst 3742 3738 3640 3744 3746
addS 3640 0
law 3748
subst 3702 3739 3736 3747 3749
refl 3699
law 3751
subst 3737 3699 3736 3750 3752
= 3638 193
refl 3635
law 3755
subst 3754 133 3640 3656 3756
subst 3639 3736 3699 3753 3757
subst 3639 3699 3641 3735 3758
subst 3639 3641 3636 3698 3759
+ 279 696
= 169 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 1484
all 3766
all 3767
+ 696 337
s 3769
* 3770 5
s 3771
= 2843 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 2841
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
imp 3785 89
imp 3768 3786
imp 3787 89
imp 3788 89
imp 258 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
+ 1468 843
= 169 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 1309
all 3803
all 3804
s 1151
* 3806 5
s 3807
= 304 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 112
= 17 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
imp 3821 89
imp 3805 3822
imp 3823 89
imp 3824 89
imp 258 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
s 3798
= 169 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 1309
all 3839
all 3840
s 3806
* 3842 5
s 3843
= 1910 3844
imp 3845 89
all 3846
imp 3847 89
* 1 3844
+ 3849 1908
= 17 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3848 3855
imp 3856 89
imp 3857 89
imp 3841 3858
imp 3859 89
imp 3860 89
imp 258 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3833 3869
imp 944 1421
all 3871
all 3872
= 2265 953
imp 3874 89
all 3875
imp 3876 89
+ 958 2263
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 89
imp 3873 3886
imp 3887 89
imp 3888 89
imp 258 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 1435 3897
all 3898
spec 981 337 1368
spec 3899 133 3900
spec 3870 444 3901
= 3013 3808
imp 3903 89
all 3904
imp 3905 89
+ 3813 3011
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3914 89
imp 3805 3915
imp 3916 89
imp 3917 89
imp 258 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3448 3926
spec 3927 1 1368
mp 1498 3928 1368
mp 3797 3902 3929
subst 3634 3635 3636 3760 3930
subst 3557 3558 148 3604 3931
intro 3932
mp 2761 1368 1368
intro 3934
intro 3935
mp 2763 1368 3936
intro 3937
dne 3938
mp 2761 3933 3939
intro 3940
mp 1498 1368 1368
intro 3942
intro 3943
mp 2763 1368 3944
intro 3945
dne 3946
mp 1498 3941 3947
intro 3948
mp 2764 3949 1368
mp 3521 1368 3950
intro 3951
gen 3952
mp 2766 3481 3953
intro 3954
dne 3955
intro 3956
gen 3957
intro 3958
gen 3959
mp 3263 3423 3960
intro 3961
gen 3962
gen 3963
gen 3964
mp 1197 3222 3965
intro 3966
= 735 1964
imp 3968 89
all 3969
imp 3970 89
+ 1969 127
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 2701 3980
imp 3981 89
imp 3982 89
imp 258 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 2725 104
imp 3991 3992
all 3993
all 3994
imp 1148 3995
all 3996
= 735 245
imp 3998 89
all 3999
imp 4000 89
+ 250 127
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 4009 89
imp 2677 4010
imp 4011 89
imp 4012 89
imp 258 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 2688 104
imp 4021 4022
all 4023
all 4024
ind 1148
= 17 1
imp 3277 1031
spec 1033 17 1368
spec 4028 1 4029
mp 2688 4030 1368
subst 2650 1 51 4031 2652
spec 4028 5 4029
mp 4021 4033 1368
subst 4027 51 1 4032 4034
intro 4035
intro 4036
gen 4037
gen 4038
mp 4025 4026 4039
= 17 2737
imp 4041 89
imp 2736 4042
imp 4043 89
imp 4044 89
all 4045
imp 2040 299
all 4047
all 4048
= 304 2046
imp 4050 89
all 4051
imp 4052 89
+ 2051 112
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 4049 4062
imp 4063 89
imp 4064 89
imp 258 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 2449 2012
imp 4074 89
imp 4075 89
imp 258 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 2762
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4073 4089
imp 944 1484
all 4091
all 4092
imp 4093 1047
imp 4094 89
imp 4095 89
imp 258 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 1062 1309
all 4105
all 4106
imp 4107 1097
imp 4108 89
imp 4109 89
imp 258 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 3450
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4104 4123
all 4124
spec 1119 112 1368
spec 4125 17 4126
spec 4090 5 4127
mp 3991 4128 1368
= 17 2760
imp 4130 89
imp 4084 4131
imp 4132 89
imp 4133 89
all 4134
imp 4049 2060
imp 4136 89
imp 4137 89
imp 258 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 2123 1484
all 4147
all 4148
= 304 2129
imp 4150 89
all 4151
imp 4152 89
+ 2134 112
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 4149 4162
imp 4163 89
imp 4164 89
imp 258 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 2510 2094
imp 4174 89
imp 4175 89
imp 258 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 3450
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4173 4189
spec 3477 112 3478
spec 4190 5 4191
mp 4146 4192 1368
= 112 17
= 127 1
* 17 259
= 4196 1
= 1 112
mp 4130 1368 1368
intro 4199
intro 4200
mp 4132 1368 4201
intro 4202
dne 4203
refl 17
law 4205
subst 4198 17 2760 4204 4206
= 4196 1872
= 735 1998
imp 4209 89
all 4210
imp 4211 89
+ 2003 127
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 2449 4221
imp 4222 89
imp 4223 89
imp 258 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
= 1880 2080
imp 4233 89
all 4234
imp 4235 89
+ 2085 337
= 17 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
imp 4244 89
imp 2510 4245
imp 4246 89
imp 4247 89
imp 258 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4184 4027
imp 4256 4257
imp 3121 104
imp 2590 4259
all 4260
spec 4261 5 1368
spec 4258 1 4262
= 112 338
imp 4264 89
imp 4232 4265
mp 4232 1368 1368
intro 4267
intro 4268
mp 4266 1368 4269
intro 4270
dne 4271
mp 4232 4263 4272
mp 4084 1368 1368
intro 4274
intro 4275
mp 4132 1368 4276
intro 4277
dne 4278
mp 4084 4273 4279
refl 338
law 4281
subst 4208 5 1 4280 4282
subst 4197 2760 17 4207 4283
mp 4264 1368 1368
intro 4285
intro 4286
mp 4266 1368 4287
intro 4288
dne 4289
subst 4195 338 17 4284 4290
mp 4194 1368 4291
intro 4292
gen 4293
mp 4135 4193 4294
intro 4295
dne 4296
mp 37 1368 4297
intro 4298
gen 4299
mp 4046 4129 4300
intro 4301
dne 4302
intro 4303
intro 4304
gen 4305
gen 4306
intro 4307
gen 4308
mp 3997 4040 4309
gen 4310
mp 1150 3967 4311
intro 4312
imp 4046 89
= 112 2760
imp 4315 89
imp 4084 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
* 736 17
s 4322
= 7 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 5
= 112 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
all 4337
= 337 271
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 269 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
all 4348
spec 518 5 1368
spec 4349 1 4350
spec 516 112 4351
= 127 1872
imp 4353 89
imp 4184 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
spec 4357 1 1368
= 127 251
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 249 4365
imp 4366 89
= 259 271
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 269 4372
imp 4373 89
= 259 291
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 289 4379
imp 4380 89
imp 4374 4381
imp 1201 4382
all 4383
all 4384
= 169 1206
imp 4386 89
all 4387
imp 4388 89
+ 1211 17
= 127 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4385 4398
imp 4399 89
imp 4400 89
imp 4367 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
spec 4082 17 1368
* 51 17
s 4408
= 224 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 51
= 112 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
* 283 127
s 4423
= 1065 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 1063
= 337 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
imp 899 4437
imp 1062 4438
all 4439
all 4440
imp 4441 4337
imp 4442 89
imp 4443 89
imp 4422 4444
imp 4445 89
spec 4404 5 1368
mp 4422 1368 1368
= 304 2036
imp 4449 89
all 4450
imp 4451 89
= 7 562
imp 4453 89
all 4454
imp 4455 89
* 1 562
+ 4457 5
= 259 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
s 303
* 4466 337
s 4467
= 282 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 280
= 259 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
imp 4465 4481
imp 4452 4482
* 283 259
s 4484
= 1471 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 1469
= 696 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 705 4498
imp 2123 4499
all 4500
spec 4501 5 1368
spec 4483 1 4502
= 1440 1951
imp 4504 89
all 4505
imp 4506 89
= 304 843
imp 4508 89
all 4509
imp 4510 89
imp 1868 1385
imp 4511 4512
= 735 17
imp 4514 89
all 4515
imp 4516 89
= 735 5
imp 4518 89
all 4519
imp 4520 89
imp 108 4521
imp 4517 4522
all 4523
spec 125 6 1368
spec 4524 259 4525
spec 4513 940 4526
mp 1062 4527 1368
spec 102 259 1368
mp 4507 4528 4529
mp 1955 4503 4530
mp 899 4531 1368
intro 4532
intro 4533
gen 4534
gen 4535
mp 4441 1368 4536
mp 4336 4537 1368
intro 4538
mp 4443 4448 4539
intro 4540
mp 4446 4447 4541
intro 4542
mp 4406 4407 4543
intro 4544
mp 4084 1368 4545
* 1962 17
s 4547
= 990 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 988
= 112 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
= 735 4548
imp 4562 89
all 4563
imp 4564 89
+ 4553 127
= 112 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
* 2044 112
s 4574
= 1880 4575
imp 4576 89
all 4577
imp 4578 89
* 1 4575
+ 4580 337
= 127 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
= 7 4575
imp 4589 89
all 4590
imp 4591 89
+ 4580 5
= 127 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4600 4195
imp 4588 4601
* 2127 127
s 4603
= 169 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 17
= 337 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
= 7 4604
imp 4618 89
all 4619
imp 4620 89
+ 4609 5
= 337 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4621 4627
imp 4628 89
imp 4629 104
imp 4617 4630
all 4631
= 169 562
imp 4633 89
all 4634
imp 4635 89
+ 4457 17
= 259 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4465 104
imp 4644 4645
all 4646
all 4647
= 696 640
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 638 4653
imp 4654 89
= 696 789
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 788 4660
imp 4661 89
imp 4662 104
imp 4655 4663
all 4664
all 4665
all 4666
spec 802 17 1368
spec 4667 5 4668
spec 4648 305 4669
spec 4632 112 4670
spec 4602 2760 4671
mp 4573 4672 1368
= 1880 736
imp 4674 89
all 4675
imp 4676 89
= 3086 940
imp 4678 89
all 4679
imp 4680 89
* 940 112
s 4682
= 7 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 5
= 127 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
= 912 4575
imp 4697 89
all 4698
imp 4699 89
+ 4580 910
= 127 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
imp 4696 4708
imp 4681 4709
imp 1955 4438
all 4711
spec 4712 127 1368
spec 4710 1 4713
spec 92 305 1368
mp 4677 4714 4715
mp 4336 4716 1368
mp 4561 4673 4717
mp 4315 4546 4718
intro 4719
mp 4318 4360 4720
intro 4721
mp 4359 1368 4722
intro 4723
gen 4724
mp 4338 4352 4725
intro 4726
dne 4727
intro 4728
mp 1046 1368 1368
intro 4730
intro 4731
mp 1048 1368 4732
intro 4733
dne 4734
mp 1046 4729 4735
intro 4736
mp 947 1368 1368
intro 4738
intro 4739
mp 1048 1368 4740
intro 4741
dne 4742
mp 947 4737 4743
intro 4744
mp 1049 1368 1368
intro 4746
intro 4747
mp 1051 1368 4748
intro 4749
dne 4750
mp 1049 4745 4751
intro 4752
mp 258 1368 1368
intro 4754
intro 4755
mp 1051 1368 4756
intro 4757
dne 4758
mp 258 4753 4759
intro 4760
mp 1052 4761 1368
mp 4321 1368 4762
intro 4763
gen 4764
mp 1054 1368 4765
intro 4766
dne 4767
mp 4314 1368 4768
intro 4769
gen 4770
mp 1057 1368 4771
intro 4772
dne 4773
intro 4774
gen 4775
gen 4776
gen 4777
mp 1120 4313 4778
intro 4779
= 5 51
= 17 51
= 735 4409
imp 4783 89
all 4784
imp 4785 89
+ 4414 127
= 112 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
= 7 4409
imp 4795 89
all 4796
imp 4797 89
+ 4414 5
= 112 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
= 112 1
imp 4806 4807
imp 4794 4808
* 51 112
s 4810
= 169 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 17
= 127 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
= 7 4811
imp 4825 89
all 4826
imp 4827 89
+ 4816 5
= 127 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 104
imp 4824 4837
all 4838
= 259 640
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 638 4844
imp 4845 89
= 259 789
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 788 4851
imp 4852 89
imp 4853 104
imp 4846 4854
all 4855
all 4856
all 4857
spec 802 5 1368
spec 4858 1 4859
spec 800 0 4860
spec 4839 17 4861
spec 4809 51 4862
mp 1018 4863 1368
mp 258 4864 1368
intro 4865
mp 1018 1368 1368
intro 4867
intro 4868
mp 1020 1368 4869
intro 4870
dne 4871
mp 1018 4866 4872
intro 4873
mp 1006 1368 1368
intro 4875
intro 4876
mp 1020 1368 4877
intro 4878
dne 4879
mp 1006 4874 4880
intro 4881
mp 1021 1368 1368
intro 4883
intro 4884
mp 1023 1368 4885
intro 4886
dne 4887
mp 1021 4882 4888
intro 4889
mp 1023 1368 4756
intro 4891
dne 4892
mp 258 4890 4893
intro 4894
mp 1024 4895 1368
mp 4782 1368 4896
intro 4897
gen 4898
mp 1026 1368 4899
intro 4900
dne 4901
mp 4781 1368 4902
intro 4903
gen 4904
mp 1029 1368 4905
intro 4906
dne 4907
intro 4908
gen 4909
gen 4910
mp 1034 4780 4911
intro 4912
imp 1058 89
all 4914
imp 4915 89
imp 985 4916
all 4917
imp 1030 89
all 4919
imp 4920 89
ind 985
spec 4919 51 1368
spec 425 1 1368
mp 425 4923 4924
intro 4925
mp 4921 4922 4926
imp 2725 89
all 4928
imp 4929 89
* 1 17
spec 4928 4931 1368
* 112 259
s 4933
+ 4934 1
= 4935 1964
imp 4936 89
all 4937
imp 4938 89
+ 1969 4933
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 2701 4948
imp 4949 89
imp 4950 89
imp 258 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 1108 4959
* 112 696
s 4961
+ 4962 1
= 4963 953
imp 4964 89
all 4965
imp 4966 89
+ 958 4961
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
imp 4975 89
imp 2748 4976
imp 4977 89
imp 4978 89
imp 258 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 332 4987
all 4988
spec 981 17 1368
spec 4989 5 4990
spec 4960 1 4991
mp 939 4992 1368
mp 978 4932 4993
intro 4994
mp 4930 1368 4995
intro 4996
gen 4997
mp 984 1368 4998
intro 4999
dne 5000
intro 5001
gen 5002
mp 4918 4927 5003
gen 5004
mp 987 4913 5005
intro 5006
* 127 259
s 5008
+ 5009 1
= 5010 1964
imp 5011 89
all 5012
imp 5013 89
+ 1969 5008
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5014 5020
imp 5021 89
imp 5022 89
imp 2701 5023
imp 5024 89
imp 5025 89
imp 258 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
* 337 696
s 5035
+ 5036 1
= 5037 2046
imp 5038 89
all 5039
imp 5040 89
+ 2051 5035
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4049 5050
imp 5051 89
imp 5052 89
imp 258 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
= 7 559
imp 5062 89
all 5063
imp 5064 89
* 1 559
+ 5066 5
= 259 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 278
imp 2040 5075
all 5076
all 5077
imp 5078 89
imp 5049 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 705 278
imp 2123 5087
all 5088
all 5089
imp 5090 89
imp 4161 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
* 17 127
= 279 845
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 842 5105
imp 5106 89
imp 5107 278
imp 263 5108
all 5109
all 5110
imp 5111 89
imp 320 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
all 5120
all 5121
spec 868 5 1368
spec 5122 1 5123
spec 866 303 5124
spec 5099 5100 5125
* 259 843
s 5127
+ 5128 1
= 5129 2129
imp 5130 89
all 5131
imp 5132 89
+ 2134 5127
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 4149 5142
imp 5143 89
imp 5144 89
imp 258 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
s 1468
= 169 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 1309
all 5159
all 5160
* 696 279
s 5162
+ 5163 1
s 2036
* 5165 5
s 5166
= 5164 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 5162
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5161 5181
imp 5182 89
imp 5183 89
imp 258 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
= 112 251
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 249 5197
imp 5198 89
= 337 1476
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 1475 5204
imp 5205 89
imp 4345 5206
imp 2123 5207
all 5208
all 5209
= 112 5134
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5133 5215
imp 5216 89
imp 5217 89
imp 5210 5218
imp 5219 89
imp 5220 89
imp 5199 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
spec 5190 5 1368
spec 5224 1 1368
= 224 4811
imp 5229 89
all 5230
imp 5231 89
+ 4816 51
= 127 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
= 372 940
imp 5241 89
all 5242
imp 5243 89
= 372 1951
imp 5245 89
all 5246
imp 5247 89
* 51 127
s 5249
= 7 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 5
= 337 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 4806
imp 5248 5264
spec 5077 0 1368
spec 5265 51 5266
spec 430 337 1368
mp 5244 5267 5268
mp 5240 5269 1368
mp 258 1368 5270
= 5 696
imp 5272 89
* 283 337
s 5274
= 282 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 280
= 259 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
+ 283 1
= 5289 2036
imp 5290 89
all 5291
imp 5292 89
+ 4466 1
= 5294 2119
imp 5295 89
all 5296
imp 5297 89
* 4466 259
s 5299
= 7 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 5
= 696 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
* 4466 127
s 5314
= 7 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 5
= 337 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
imp 5313 5328
imp 5298 5329
* 1 843
imp 852 5074
imp 5158 5332
all 5333
spec 5334 6 1368
spec 5330 5331 5335
= 5294 6
imp 5337 89
all 5338
imp 5339 89
imp 1385 5340
spec 175 6 1368
spec 5341 696 5342
mp 1201 5343 1368
mp 5293 5336 5344
= 304 279
imp 5346 89
all 5347
imp 5348 89
* 303 259
s 5350
= 7 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 5
= 696 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
= 1471 5300
imp 5365 89
all 5366
imp 5367 89
+ 5305 1469
= 696 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5364 5376
imp 5349 5377
* 283 696
s 5379
= 1296 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 1294
= 843 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
imp 852 5393
imp 2075 5394
all 5395
spec 5396 5 1368
spec 5378 1 5397
mp 1201 5398 1368
all 5334
s 1293
= 169 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 885
all 5406
all 5407
= 304 2119
imp 5409 89
all 5410
imp 5411 89
imp 796 5364
imp 5412 5413
imp 5408 5414
s 1405
= 169 5416
imp 5417 89
all 5418
imp 5419 89
* 168 279
s 5421
= 7 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 5
= 1468 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
imp 5435 852
imp 5420 5436
all 5437
all 5438
imp 5074 852
imp 5158 5440
imp 5439 5441
all 5442
* 168 1468
s 5444
= 7 5445
imp 5446 89
all 5447
imp 5448 89
* 1 5445
+ 5450 5
= 1293 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
imp 5458 884
imp 689 5459
all 5460
all 5461
imp 705 884
imp 892 5463
imp 5462 5464
all 5465
all 5466
* 168 1293
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 1405 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
= 1468 698
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 695 5487
imp 5488 89
imp 5482 5489
imp 689 5490
all 5491
all 5492
= 843 815
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 813 5498
imp 5499 89
imp 5500 5435
imp 892 5501
imp 5493 5502
all 5503
all 5504
all 5505
* 168 1405
s 5507
= 7 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 5
= 1515 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
imp 5521 705
imp 689 5522
all 5523
all 5524
imp 899 5458
imp 892 5526
imp 5525 5527
all 5528
all 5529
all 5530
all 5531
= 1601 877
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 875 5537
imp 5538 89
imp 5539 705
imp 689 5540
all 5541
all 5542
= 1405 698
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 695 5548
imp 5549 89
imp 899 5550
imp 892 5551
imp 5543 5552
all 5553
all 5554
all 5555
all 5556
all 5557
spec 908 337 1368
spec 5558 127 5559
spec 5532 112 5560
spec 5506 17 5561
spec 5467 1951 5562
spec 5443 5 5563
spec 5415 1 5564
mp 5400 5565 1368
mp 2040 5566 1368
mp 278 5567 1368
mp 5074 5399 5568
mp 5288 5345 5569
intro 5570
= 25 843
imp 5572 89
all 5573
imp 5574 89
imp 4027 89
imp 5576 1385
imp 121 5577
spec 210 5 1368
spec 5578 696 5579
= 304 6
imp 5581 89
all 5582
imp 5583 89
imp 5584 121
spec 458 5 1368
spec 5585 696 5586
mp 2040 5587 1368
mp 5575 5580 5588
mp 5273 5589 1368
mp 1201 5571 5590
mp 298 1368 5591
intro 5592
* 17 1468
s 5594
+ 5595 1
s 6
* 5597 127
s 5598
= 5596 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 5594
= 337 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
subst 2774 5 696 1368 2782
s 2119
* 5614 127
s 5615
= 1471 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 1469
= 337 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
* 2036 112
s 5630
= 7 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 5
= 127 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
+ 1951 1
= 5645 5631
imp 5646 89
all 5647
imp 5648 89
+ 5636 696
= 127 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5649 5655
imp 5656 89
+ 2036 1
* 2119 127
s 5659
= 5658 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 843
= 337 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
= 7 5660
imp 5674 89
all 5675
imp 5676 89
+ 5665 5
= 337 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
= 696 1
imp 5685 5686
imp 5673 5687
* 5154 337
s 5689
= 169 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 17
= 259 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
= 7 5690
imp 5704 89
all 5705
imp 5706 89
+ 5695 5
= 259 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 104
imp 5703 5716
all 5717
= 169 5351
imp 5719 89
all 5720
imp 5721 89
+ 5356 17
= 696 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5722 5728
imp 5729 89
imp 5364 104
imp 5730 5731
all 5732
all 5733
= 843 640
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 638 5739
imp 5740 89
= 843 789
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 788 5746
imp 5747 89
imp 5748 104
imp 5741 5749
all 5750
all 5751
all 5752
spec 802 112 1368
spec 5753 17 5754
spec 5734 696 5755
spec 5718 259 5756
spec 5688 1 5757
* 2036 337
s 5759
= 5645 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 696
= 259 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
= 5658 2036
imp 5774 89
all 5775
imp 5776 89
+ 2119 1
= 5778 2119
imp 5779 89
all 5780
imp 5781 89
* 2119 259
s 5783
= 7 5784
imp 5785 89
all 5786
imp 5787 89
* 1 5784
+ 5789 5
= 696 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5788 5795
imp 5796 89
imp 5797 5685
imp 5782 5798
spec 5334 696 1368
spec 5799 259 5800
spec 92 1951 1368
mp 5777 5801 5802
mp 5773 5803 1368
mp 5657 5758 5804
= 169 603
imp 5806 89
all 5807
imp 5808 89
* 1 603
+ 5810 17
= 337 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
subst 5818 5 696 1368 1368
mp 5644 5805 5819
subst 5629 259 1 5820 1368
subst 5612 696 5 5613 5821
mp 298 1368 5822
intro 5823
mp 5273 5593 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
gen 5830
mp 4049 1368 5831
mp 5049 5832 1368
intro 5833
mp 5052 5271 5834
intro 5835
mp 5055 5228 5836
intro 5837
mp 5226 5227 5838
intro 5839
intro 5840
mp 5078 1368 1368
intro 5842
intro 5843
mp 5080 1368 5844
intro 5845
dne 5846
mp 5078 5841 5847
intro 5848
mp 5049 1368 1368
intro 5850
intro 5851
mp 5080 1368 5852
intro 5853
dne 5854
mp 5049 5849 5855
intro 5856
mp 5081 5857 1368
mp 5192 1368 5858
intro 5859
gen 5860
mp 5083 1368 5861
intro 5862
dne 5863
mp 5153 1368 5864
intro 5865
gen 5866
mp 5086 5126 5867
intro 5868
dne 5869
intro 5870
mp 320 1368 1368
intro 5872
intro 5873
mp 929 1368 5874
intro 5875
dne 5876
mp 320 5871 5877
intro 5878
mp 928 1368 1368
intro 5880
intro 5881
mp 929 1368 5882
intro 5883
dne 5884
mp 928 5879 5885
intro 5886
mp 930 1368 1368
intro 5888
intro 5889
mp 932 1368 5890
intro 5891
dne 5892
mp 930 5887 5893
intro 5894
mp 932 1368 4756
intro 5896
dne 5897
mp 258 5895 5898
intro 5899
mp 933 5900 1368
mp 5061 1368 5901
intro 5902
gen 5903
mp 935 1368 5904
intro 5905
dne 5906
mp 5034 1368 5907
intro 5908
gen 5909
mp 938 1368 5910
intro 5911
dne 5912
intro 5913
gen 5914
gen 5915
gen 5916
mp 982 5007 5917
intro 5918
* 303 696
s 5920
= 7 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5
= 843 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
all 5935
imp 884 89
all 5937
imp 5938 89
= 1468 271
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 269 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
all 5949
spec 518 259 1368
spec 5950 337 5951
spec 5939 5 5952
= 169 5921
imp 5954 89
all 5955
imp 5956 89
+ 5926 17
= 843 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
* 305 843
s 5966
= 7 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 5
= 279 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
* 305 259
s 5981
= 169 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 17
= 696 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
= 7 5982
imp 5996 89
all 5997
imp 5998 89
+ 5987 5
= 696 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 104
imp 5995 6008
* 736 696
s 6010
= 169 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 17
= 843 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
= 7 6011
imp 6025 89
all 6026
imp 6027 89
+ 6016 5
= 843 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 104
imp 6024 6037
all 6038
* 303 843
s 6040
= 169 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 17
= 279 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
= 7 6041
imp 6055 89
all 6056
imp 6057 89
+ 6046 5
= 279 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 6066 104
imp 6054 6067
all 6068
all 6069
= 1468 640
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 638 6075
imp 6076 89
= 1468 789
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 788 6082
imp 6083 89
imp 6084 104
imp 6077 6085
all 6086
all 6087
all 6088
spec 802 337 1368
spec 6089 127 6090
spec 6070 17 6091
spec 6039 1 6092
spec 6009 5 6093
= 304 127
imp 6095 89
all 6096
imp 6097 89
= 735 337
imp 6099 89
all 6100
imp 6101 89
imp 5980 6007
imp 6102 6103
imp 263 5436
all 6105
spec 6106 17 1368
spec 6104 1 6107
mp 6098 6108 1368
mp 5934 6109 1368
mp 4465 6094 6110
mp 4644 6111 1368
subst 5980 1 5 6112 1368
mp 5965 1368 6113
intro 6114
gen 6115
mp 5936 5953 6116
intro 6117
dne 6118
intro 6119
intro 6120
intro 6121
gen 6122
gen 6123
gen 6124
gen 6125
gen 6126
gen 6127
gen 6128
mp 909 5919 6129
intro 6130
imp 546 467
imp 376 6132
all 6133
+ 337 17
+ 6135 1
= 6136 5
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6143 89
imp 376 6144
imp 6145 89
imp 6146 89
all 6147
+ 259 112
+ 6149 1
= 6150 5
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 470 6155
imp 6156 89
imp 6157 89
imp 376 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
spec 480 113 1368
spec 6163 5 6164
imp 884 278
imp 1062 6166
all 6167
all 6168
imp 6169 89
imp 1132 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 852 822
imp 263 6179
all 6180
all 6181
imp 6182 89
all 6183
imp 2242 467
imp 376 6185
all 6186
imp 884 822
imp 1062 6188
all 6189
all 6190
imp 6191 89
all 6192
imp 6193 89
imp 1585 6194
imp 6187 6195
imp 376 6196
imp 5435 822
imp 689 6198
all 6199
all 6200
imp 6201 89
all 6202
imp 6203 89
imp 1667 6204
imp 470 6205
imp 376 6206
all 6207
= 1293 698
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 695 6213
imp 6214 89
imp 6215 822
imp 689 6216
all 6217
all 6218
imp 6219 89
all 6220
imp 6221 89
imp 1868 6222
imp 470 6223
imp 376 6224
all 6225
all 6226
spec 835 127 1368
spec 6227 112 6228
spec 6208 17 6229
spec 6197 1 6230
mp 376 6231 1368
mp 6134 6232 1368
= 1276 6135
imp 6234 89
all 6235
imp 6236 89
= 1328 6149
imp 6238 89
all 6239
imp 6240 89
imp 6154 1585
imp 6241 6242
= 1440 17
imp 6244 89
all 6245
imp 6246 89
imp 108 1667
imp 6247 6248
all 6249
spec 125 127 1368
spec 6250 3727 6251
spec 6243 1 6252
= 3727 3727
spec 6235 5 1368
refl 3727
law 6256
mp 6254 6255 6257
intro 6258
mp 6237 6253 6259
mp 6140 6260 1368
mp 1375 6233 6261
imp 5435 278
imp 1201 6263
all 6264
all 6265
imp 6266 89
imp 1892 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
* 736 112
s 6276
= 735 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 127
= 5 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
= 127 5067
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 5065 6295
imp 6296 89
= 112 5067
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 5065 6302
imp 6303 89
imp 6297 6304
imp 1062 6305
all 6306
all 6307
imp 6308 89
imp 6290 6309
imp 6310 89
imp 6311 89
all 6312
imp 2242 594
imp 376 6314
all 6315
= 8 259
imp 6317 89
all 6318
imp 6319 89
imp 6320 675
imp 376 6321
all 6322
* 940 127
s 6324
= 169 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 17
= 5 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
= 337 698
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 695 6343
imp 6344 89
imp 6345 712
imp 1201 6346
all 6347
all 6348
imp 6349 89
imp 6338 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 463 6355
imp 6323 6356
imp 671 6357
imp 463 550
imp 376 6359
all 6360
= 5 4637
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 4636 6366
imp 6367 89
= 259 845
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 842 6373
imp 6374 89
= 112 845
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 842 6380
imp 6381 89
imp 6375 6382
imp 689 6383
all 6384
all 6385
imp 6386 89
imp 6368 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 546 6392
imp 6361 6393
imp 542 6394
all 6395
spec 728 1 1368
spec 727 5 6397
spec 6396 112 6398
spec 6358 17 6399
mp 435 6400 1368
mp 6316 6401 1368
= 6150 17
imp 6403 89
all 6404
imp 6405 89
= 113 6149
imp 6407 89
all 6408
imp 6409 89
+ 696 127
= 128 6411
imp 6412 89
all 6413
imp 6414 89
+ 6411 1
= 6416 5
imp 6417 89
all 6418
imp 6419 89
imp 6420 807
imp 6415 6421
imp 108 1375
imp 1581 6423
all 6424
spec 125 17 1368
spec 6425 6135 6426
spec 6422 5 6427
+ 17 337
= 6429 6135
spec 6408 337 1368
spec 3675 337 3676
mp 6430 6431 6432
intro 6433
mp 6410 6428 6434
mp 6406 6435 1368
mp 117 6402 6436
= 3086 1998
imp 6438 89
all 6439
imp 6440 89
+ 2003 259
= 17 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 5458 278
imp 1993 6450
all 6451
all 6452
imp 6453 89
imp 6449 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
spec 6460 1 1368
imp 884 6304
imp 1062 6464
all 6465
all 6466
imp 6467 89
imp 6290 6468
imp 6469 89
spec 6270 17 1368
mp 6290 1368 1368
= 337 5357
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 5355 6477
imp 6478 89
= 127 5357
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 5355 6484
imp 6485 89
imp 6479 6486
imp 4511 6487
= 337 845
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 842 6493
imp 6494 89
imp 6375 6495
imp 1993 6496
all 6497
spec 6498 5 1368
spec 6488 1 6499
mp 1062 6500 1368
* 303 279
s 6502
= 7 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 5
= 1468 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 6516 6479
imp 4511 6517
imp 5458 6375
imp 1993 6519
all 6520
spec 6521 5 1368
spec 6518 1 6522
mp 1062 6523 1368
mp 884 6524 1368
mp 6297 6501 6525
intro 6526
intro 6527
gen 6528
gen 6529
mp 6467 6472 6530
intro 6531
mp 6470 6471 6532
intro 6533
mp 6272 6463 6534
intro 6535
intro 6536
mp 6308 1368 1368
intro 6538
intro 6539
mp 6310 1368 6540
intro 6541
dne 6542
mp 6308 6537 6543
intro 6544
intro 6472
intro 6546
mp 6310 1368 6547
intro 6548
dne 6549
mp 6290 6545 6550
intro 6551
mp 6311 6552 1368
mp 6462 1368 6553
intro 6554
gen 6555
mp 6313 6437 6556
intro 6557
dne 6558
mp 6275 1368 6559
intro 6560
gen 6561
mp 6184 6262 6562
intro 6563
dne 6564
intro 6565
mp 6140 1368 1368
intro 6567
intro 6568
mp 6142 1368 6569
intro 6570
dne 6571
mp 6140 6566 6572
intro 6573
mp 6134 1368 1368
intro 6575
intro 6576
mp 6142 1368 6577
intro 6578
dne 6579
mp 6134 6574 6580
intro 6581
mp 6143 1368 1368
intro 6583
intro 6584
mp 6145 1368 6585
intro 6586
dne 6587
mp 6143 6582 6588
intro 6589
mp 376 1368 1368
intro 6591
intro 6592
mp 6145 1368 6593
intro 6594
dne 6595
mp 376 6590 6596
intro 6597
mp 6146 6598 1368
mp 6178 1368 6599
intro 6600
gen 6601
mp 6148 6165 6602
intro 6603
dne 6604
gen 6605
gen 6606
gen 6607
gen 6608
mp 869 6131 6609
intro 6610
imp 852 6304
imp 1938 6612
all 6613
all 6614
imp 6615 89
all 6616
imp 6617 89
imp 463 6618
all 6619
= 25 17
imp 6621 89
all 6622
imp 6623 89
spec 6619 5 1368
spec 92 5 1368
mp 6624 6625 6626
intro 6627
= 169 305
imp 6629 89
all 6630
imp 6631 89
imp 6632 6612
all 6633
all 6634
imp 6635 89
all 6636
imp 6637 89
imp 601 6638
imp 6619 6639
all 6640
= 2 17
imp 6642 89
all 6643
imp 6644 89
imp 395 823
all 6646
all 6647
imp 6648 89
all 6649
imp 6650 89
imp 6645 6651
ind 6619
= 0 271
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 269 6658
imp 6659 89
imp 5074 6660
imp 395 6661
all 6662
all 6663
spec 6649 0 1368
= 169 17
imp 6666 89
all 6667
imp 6668 89
spec 181 5 1368
= 304 0
imp 6671 89
all 6672
imp 6673 89
imp 97 1385
imp 6674 6675
spec 4524 0 4525
spec 6676 5 6677
mp 395 6678 1368
spec 97 5 1368
mp 6645 6679 6680
mp 6669 6670 6681
intro 6682
dne 6683
intro 6684
intro 6685
gen 6686
gen 6687
mp 6664 6665 6688
intro 6689
intro 6690
mp 6652 6653 6691
mp 463 1368 1368
= 169 736
imp 6694 89
all 6695
imp 6696 89
imp 884 712
imp 6697 6698
all 6699
all 6700
imp 6701 89
all 6702
imp 6703 89
imp 5364 89
all 6705
imp 852 89
all 6707
imp 6708 89
= 279 271
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 269 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
all 6719
spec 518 337 1368
spec 6720 127 6721
spec 6709 5 6722
imp 5435 6382
imp 944 6724
all 6725
all 6726
imp 6727 89
all 6728
imp 6729 89
* 305 337
s 6731
= 169 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 17
= 5 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6495 6382
imp 263 6746
all 6747
all 6748
imp 6749 89
imp 6745 6750
imp 6751 89
imp 6752 89
all 6753
= 59 259
imp 6755 89
all 6756
imp 6757 89
imp 2242 6758
imp 376 6759
all 6760
* 736 259
s 6762
= 169 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 17
= 5 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
= 259 877
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 875 6781
imp 6782 89
= 112 877
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 875 6788
imp 6789 89
imp 6783 6790
imp 1062 6791
all 6792
all 6793
imp 6794 89
imp 6776 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 2242 6800
imp 6761 6801
imp 1262 6802
= 372 259
imp 6804 89
all 6805
imp 6806 89
= 59 696
imp 6808 89
all 6809
imp 6810 89
imp 463 6811
imp 376 6812
all 6813
= 5 5958
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 5957 6819
imp 6820 89
= 696 5428
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 5426 6826
imp 6827 89
= 112 5428
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 5426 6833
imp 6834 89
imp 6828 6835
imp 689 6836
all 6837
all 6838
imp 6839 89
imp 6821 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6320 6845
imp 6814 6846
imp 6807 6847
all 6848
= 843 698
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 695 6854
imp 6855 89
imp 6856 712
imp 689 6857
all 6858
all 6859
imp 6860 89
imp 685 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 463 6866
imp 678 6867
imp 671 6868
all 6869
all 6870
spec 728 5 1368
spec 6871 112 6872
spec 6849 17 6873
spec 6803 1 6874
mp 542 6875 1368
= 8 696
imp 6877 89
all 6878
imp 6879 89
imp 6880 6758
imp 376 6881
spec 6882 1 1368
mp 376 6883 1368
= 128 259
imp 6885 89
all 6886
imp 6887 89
= 25 337
imp 6889 89
all 6890
imp 6891 89
imp 1375 108
imp 6892 6893
spec 125 1 1368
spec 124 112 6895
spec 6894 337 6896
mp 546 6897 1368
mp 6888 6898 1368
mp 6320 6884 6899
intro 6900
intro 6901
gen 6902
mp 553 6876 6903
= 1440 127
imp 6905 89
all 6906
imp 6907 89
imp 1868 108
imp 5575 6909
spec 124 259 6895
spec 6910 112 6911
* 305 696
s 6913
= 7 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 5
= 843 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
= 8 843
imp 6928 89
all 6929
imp 6930 89
imp 6927 6931
= 8 279
imp 6933 89
all 6934
imp 6935 89
imp 884 6936
all 6937
= 8 1468
imp 6939 89
all 6940
imp 6941 89
imp 5946 6942
all 6943
all 6944
spec 733 259 1368
spec 6945 337 6946
spec 6938 17 6947
spec 6932 1 6948
mp 5364 6949 1368
mp 6880 6912 6950
mp 6908 6951 1368
mp 546 6904 6952
imp 5458 6790
imp 1955 6954
all 6955
all 6956
imp 6957 89
all 6958
imp 6959 89
spec 6958 1 1368
= 5 337
imp 6962 89
= 304 696
imp 6964 89
all 6965
imp 6966 89
= 259 6059
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6058 6972
imp 6973 89
= 127 6059
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6058 6979
imp 6980 89
imp 6974 6981
imp 6967 6982
= 337 5428
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 5426 6988
imp 6989 89
imp 6828 6990
imp 1201 6991
all 6992
spec 6993 5 1368
spec 6983 1 6994
mp 263 6995 1368
* 303 1468
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 1293 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 6974
imp 6967 7012
imp 5482 6828
imp 1201 7014
all 7015
spec 7016 5 1368
spec 7013 1 7017
mp 263 7018 1368
mp 5435 7019 1368
mp 6495 6996 7020
intro 7021
= 25 259
imp 7023 89
all 7024
imp 7025 89
spec 5578 337 5579
spec 5585 337 5586
mp 944 7028 1368
mp 7026 7027 7029
mp 6963 7030 1368
mp 263 7022 7031
mp 6382 1368 7032
intro 7033
* 6 843
s 7035
= 169 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 17
= 127 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
subst 2774 5 337 1368 2782
* 940 279
s 7051
= 7 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 5
= 1468 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
* 1951 843
s 7066
= 7 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 5
= 127 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
= 735 7052
imp 7081 89
all 7082
imp 7083 89
+ 7057 127
= 1468 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
* 1951 1468
s 7093
= 1880 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 337
= 1293 7100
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
= 1293 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 4195
imp 7107 7120
* 2036 1293
s 7122
= 169 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 17
= 1405 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
= 7 7123
imp 7137 89
all 7138
imp 7139 89
+ 7128 5
= 1405 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
imp 7148 104
imp 7136 7149
all 7150
* 303 1405
s 7152
= 169 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 17
= 1515 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
= 7 7153
imp 7167 89
all 7168
imp 7169 89
+ 7158 5
= 1515 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7170 7176
imp 7177 89
imp 7178 104
imp 7166 7179
all 7180
all 7181
= 1601 640
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 638 7187
imp 7188 89
= 1601 789
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 788 7194
imp 7195 89
imp 7196 104
imp 7189 7197
all 7198
all 7199
all 7200
spec 802 279 1368
spec 7201 843 7202
spec 7182 337 7203
spec 7151 112 7204
spec 7121 1 7205
mp 7092 7206 1368
mp 7065 7207 1368
subst 7080 112 1 7208 1368
intro 7209
* 6 1468
s 7211
= 169 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 17
= 1293 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 1 259
refl 337
law 7227
subst 7226 337 5 7050 7228
subst 7225 5 337 7229 1368
mp 7065 7210 7230
subst 7049 337 5 7050 7231
mp 6382 1368 7232
intro 7233
mp 6963 7034 7234
intro 7235
dne 7236
intro 7237
intro 7238
gen 7239
gen 7240
mp 6727 6961 7241
intro 7242
intro 7243
mp 6749 1368 1368
intro 7245
intro 7246
mp 6751 1368 7247
intro 7248
dne 7249
mp 6749 7244 7250
intro 7251
mp 6745 1368 1368
intro 7253
intro 7254
mp 6751 1368 7255
intro 7256
dne 7257
mp 6745 7252 7258
intro 7259
mp 6752 7260 1368
mp 6960 1368 7261
intro 7262
gen 7263
mp 6754 6953 7264
intro 7265
dne 7266
mp 6730 1368 7267
intro 7268
gen 7269
mp 6706 6723 7270
intro 7271
dne 7272
mp 6704 1368 7273
intro 7274
gen 7275
mp 6617 6693 7276
intro 7277
dne 7278
intro 7279
= 25 168
imp 7281 89
all 7282
imp 7283 89
imp 186 108
imp 7284 7285
spec 124 193 6895
spec 7286 17 7287
spec 102 1 1368
mp 102 7288 7289
mp 601 7290 1368
mp 463 7280 7291
intro 7292
intro 7293
gen 7294
mp 6641 6692 7295
mp 6620 6628 7296
intro 7297
intro 7298
intro 7299
gen 7300
gen 7301
gen 7302
gen 7303
mp 836 6611 7304
intro 7305
+ 648 5
= 7307 337
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 788 7312
imp 7313 89
+ 648 17
= 7315 337
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 638 7320
imp 7321 89
= 304 6732
imp 7323 89
all 7324
imp 7325 89
* 6732 1
+ 7327 112
= 7328 259
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7326 7333
imp 7334 89
= 7 6732
imp 7336 89
all 7337
imp 7338 89
+ 7327 5
= 7340 259
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
imp 7347 4027
imp 7335 7348
* 6763 1
+ 7350 17
= 7351 696
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 6767 7356
imp 7357 89
= 7 6763
imp 7359 89
all 7360
imp 7361 89
+ 7350 5
= 7363 696
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7362 7368
imp 7369 89
imp 7370 104
imp 7358 7371
all 7372
= 759 843
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 758 7378
imp 7379 89
= 487 843
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 485 7385
imp 7386 89
imp 7387 104
imp 7380 7388
all 7389
all 7390
spec 778 127 1368
spec 7391 264 7392
spec 7373 5 7393
spec 7349 1 7394
+ 6737 5
= 259 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7339 7401
imp 7402 89
imp 7403 7347
* 691 1
+ 7405 5
= 7406 696
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 695 7411
imp 7412 89
imp 705 7413
all 7414
= 843 271
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 269 7420
imp 7421 89
= 501 843
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 269 7427
imp 7428 89
imp 7422 7429
all 7430
all 7431
spec 783 127 1368
spec 7432 112 7433
spec 7415 17 7434
spec 7404 5 7435
mp 647 7436 1368
mp 7322 7395 7437
spec 7404 1 7435
mp 796 7439 1368
mp 7314 7438 7440
intro 7441
intro 7442
gen 7443
gen 7444
gen 7445
gen 7446
gen 7447
mp 803 7306 7448
intro 7449
mp 269 1368 1368
intro 7451
intro 7452
mp 277 1368 7453
intro 7454
dne 7455
mp 269 1368 7456
mp 275 1368 1368
intro 7458
intro 7459
mp 277 1368 7460
intro 7461
dne 7462
spec 7317 1 1368
* 606 5
+ 7465 17
= 7466 1
= 1 337
refl 127
law 7469
subst 7468 127 271 1368 7470
= 7466 42
= 648 639
spec 66 265 1368
spec 7473 1 7474
refl 501
law 7476
subst 7472 500 270 7475 7477
subst 7467 271 127 7471 7478
mp 502 7464 7479
intro 7480
mp 7319 1368 7481
intro 7482
gen 7483
mp 274 7463 7484
intro 7485
dne 7486
mp 505 7457 7487
intro 7488
intro 7489
gen 7490
gen 7491
gen 7492
gen 7493
mp 784 7450 7494
intro 7495
imp 745 89
all 7497
+ 306 17
= 741 7499
+ 1 127
= 7501 3674
= 127 112
imp 7502 7503
= 3653 13
= 337 5
imp 7505 7506
all 7507
spec 46 112 1368
spec 7508 17 7509
spec 7504 306 7510
+ 4322 127
= 7512 1
= 259 1
* 736 1
+ 7515 112
+ 4322 112
= 7516 7517
imp 463 4027
imp 121 7519
spec 214 5 1368
spec 7520 1 7521
= 304 736
imp 7523 89
all 7524
imp 7525 89
= 735 940
imp 7527 89
all 7528
imp 7529 89
+ 1082 112
= 7531 259
+ 7515 127
= 7533 259
imp 7534 204
imp 7532 7535
imp 7530 7536
= 1880 1951
imp 7538 89
all 7539
imp 7540 89
+ 1205 127
= 7542 696
* 940 1
+ 7544 337
= 7545 696
imp 7546 204
imp 7543 7547
imp 7541 7548
all 7549
= 3086 2036
imp 7551 89
all 7552
imp 7553 89
+ 1997 337
= 7555 843
* 1951 1
+ 7557 17
= 7558 843
imp 7559 204
imp 7556 7560
imp 7554 7561
all 7562
all 7563
= 735 2119
imp 7565 89
all 7566
imp 7567 89
+ 2079 112
= 7569 279
* 2036 1
+ 7571 17
= 7572 279
imp 7573 204
imp 7570 7574
imp 7568 7575
all 7576
all 7577
all 7578
= 741 1468
= 744 1468
imp 7581 204
imp 7580 7582
imp 740 7583
all 7584
all 7585
all 7586
all 7587
spec 753 337 1368
spec 7588 127 7589
spec 7579 17 7590
spec 7564 112 7591
spec 7550 1 7592
spec 7537 5 7593
mp 7526 7594 1368
mp 745 7595 1368
mp 742 7596 1368
mp 108 7522 7597
= 1880 940
imp 7599 89
all 7600
imp 7601 89
= 7512 259
= 7516 259
imp 7604 463
imp 7603 7605
imp 7602 7606
= 3086 1951
imp 7608 89
all 7609
imp 7610 89
+ 1205 337
= 7612 696
+ 7544 127
= 7614 696
imp 7615 204
imp 7613 7616
imp 7611 7617
all 7618
= 5645 2036
imp 7620 89
all 7621
imp 7622 89
+ 1997 259
= 7624 843
imp 7625 7560
imp 7623 7626
all 7627
all 7628
spec 7579 112 7590
spec 7629 17 7630
spec 7619 5 7631
spec 7607 1 7632
mp 740 7633 1368
mp 742 7634 1368
mp 745 7635 1368
mp 204 7598 7636
subst 2774 5 1 7637 2782
subst 2650 1 5 7638 2652
refl 7499
law 7640
subst 7518 5 1 7639 7641
= 1 7531
refl 744
law 7644
subst 7643 744 337 1368 7645
subst 7514 744 7499 7642 7646
subst 7513 337 7499 7647 1368
mp 7500 7511 7648
mp 4194 1368 7649
intro 7650
gen 7651
mp 7498 1368 7652
intro 7653
dne 7654
mp 37 1368 7655
intro 7656
gen 7657
mp 762 1368 7658
intro 7659
dne 7660
intro 7661
mp 770 1368 1368
intro 7663
intro 7664
mp 772 1368 7665
intro 7666
dne 7667
mp 770 7662 7668
intro 7669
mp 485 1368 1368
intro 7671
intro 7672
mp 772 1368 7673
intro 7674
dne 7675
mp 485 7670 7676
intro 7677
mp 773 7678 1368
intro 7679
mp 763 1368 1368
intro 7681
intro 7682
mp 765 1368 7683
intro 7684
dne 7685
mp 763 7680 7686
intro 7687
mp 758 1368 1368
intro 7689
intro 7690
mp 765 1368 7691
intro 7692
dne 7693
mp 758 7688 7694
intro 7695
mp 766 7696 1368
intro 7697
intro 7698
gen 7699
gen 7700
gen 7701
gen 7702
mp 779 7496 7703
intro 7704
s 7512
+ 7706 1
= 7707 7512
imp 7708 89
all 7709
imp 7710 89
spec 181 741 1368
+ 7531 1
= 7713 7512
imp 7714 89
all 7715
imp 7716 89
= 7707 7531
imp 7718 89
all 7719
imp 7720 89
+ 4682 337
s 7722
+ 7723 1
* 940 17
+ 7725 127
= 7724 7726
imp 7727 89
all 7728
imp 7729 89
+ 7726 1
= 7731 5
imp 7732 89
all 7733
imp 7734 89
= 7724 5
imp 7736 89
all 7737
imp 7738 89
imp 7735 7739
imp 7730 7740
* 1951 127
+ 7742 259
s 7743
+ 7744 1
= 7745 17
imp 7746 89
all 7747
imp 7748 89
= 7745 5
imp 7750 89
all 7751
imp 7752 89
imp 108 7753
imp 7749 7754
all 7755
s 741
spec 125 7757 1368
spec 7756 744 7758
spec 7741 741 7759
+ 4322 736
+ 7761 1
= 7762 7531
imp 7763 89
all 7764
imp 7765 89
= 7707 7761
imp 7767 89
all 7768
imp 7769 89
+ 4682 940
= 7724 7771
imp 7772 89
all 7773
imp 7774 89
+ 7771 1
= 7776 5
imp 7777 89
all 7778
imp 7779 89
imp 7780 7739
imp 7775 7781
+ 306 305
spec 7756 7783 7758
spec 7782 744 7784
+ 4322 305
+ 7786 1
= 7787 7761
imp 7788 89
all 7789
imp 7790 89
= 7707 7786
imp 7792 89
all 7793
imp 7794 89
+ 4682 736
= 7724 7796
imp 7797 89
all 7798
imp 7799 89
+ 7796 1
= 7801 5
imp 7802 89
all 7803
imp 7804 89
imp 7805 7739
imp 7800 7806
+ 306 303
spec 7756 7808 7758
spec 7807 7783 7809
= 7757 7808
= 7706 1
imp 7812 7739
spec 110 7757 1368
spec 7813 7808 7814
= 1 7786
addS 306 112
law 7817
refl 7808
law 7819
subst 7816 7808 7757 7818 7820
mp 7811 7815 7821
mp 7795 7810 7822
+ 4322 1
= 7824 4322
imp 7825 89
all 7826
imp 7827 89
+ 4682 1
= 7829 4682
imp 7830 89
all 7831
imp 7832 89
= 1880 5
imp 7834 89
all 7835
imp 7836 89
+ 4682 5
= 7801 7838
imp 7839 89
all 7840
imp 7841 89
imp 7837 7842
imp 7833 7843
+ 7742 1
= 7845 7742
imp 7846 89
all 7847
imp 7848 89
+ 7742 17
+ 7850 1
+ 7742 5
= 7851 7852
imp 7853 89
all 7854
imp 7855 89
imp 108 7856
imp 7849 7857
all 7858
+ 5759 1
= 7860 112
imp 7861 89
all 7862
imp 7863 89
+ 5759 17
+ 7865 1
= 7866 135
imp 7867 89
all 7868
imp 7869 89
imp 108 7870
imp 7864 7871
all 7872
all 7873
spec 144 306 1368
spec 7874 306 7875
spec 7859 303 7876
spec 7844 305 7877
spec 92 306 1368
mp 7828 7878 7879
mp 740 7880 1368
mp 7791 7823 7881
mp 7770 7785 7882
+ 1082 1
= 7884 7531
imp 7885 89
all 7886
imp 7887 89
= 7762 1082
imp 7889 89
all 7890
imp 7891 89
= 7776 7725
imp 7893 89
all 7894
imp 7895 89
+ 7725 1
= 7897 5
imp 7898 89
all 7899
imp 7900 89
imp 7901 7780
imp 7896 7902
+ 7742 1951
+ 7904 1
= 7905 17
imp 7906 89
all 7907
imp 7908 89
= 7905 5
imp 7910 89
all 7911
imp 7912 89
imp 108 7913
imp 7909 7914
all 7915
spec 125 7783 1368
spec 7916 743 7917
spec 7903 744 7918
* 736 168
+ 7920 1
= 7921 1082
imp 7922 89
all 7923
imp 7924 89
= 7762 7920
imp 7926 89
all 7927
imp 7928 89
* 940 303
= 7776 7930
imp 7931 89
all 7932
imp 7933 89
+ 7930 1
= 7935 5
imp 7936 89
all 7937
imp 7938 89
imp 7939 7780
imp 7934 7940
* 305 6
spec 7916 7942 7917
spec 7941 743 7943
= 7783 7942
= 7761 1
imp 7946 7780
spec 110 7783 1368
spec 7947 7942 7948
= 1 7920
mulS 305 5
law 7951
refl 7942
law 7953
subst 7950 7942 7783 7952 7954
mp 7945 7949 7955
mp 7929 7944 7956
= 7935 1205
imp 7958 89
all 7959
imp 7960 89
imp 1385 7961
imp 4681 7962
= 5645 1951
imp 7964 89
all 7965
imp 7966 89
* 1951 17
+ 7968 1
= 7969 1997
imp 7970 89
all 7971
imp 7972 89
imp 108 7973
imp 7967 7974
all 7975
= 5658 112
imp 7977 89
all 7978
imp 7979 89
* 2036 17
+ 7981 1
= 7982 148
imp 7983 89
all 7984
imp 7985 89
imp 108 7986
imp 7980 7987
all 7988
all 7989
spec 157 305 1368
spec 7990 305 7991
spec 7976 6 7992
spec 7963 1 7993
mp 4677 7994 4715
mp 186 7995 1368
mp 7925 7957 7996
mp 7892 7919 7997
= 744 744
spec 7886 17 1368
mp 7999 8000 7645
intro 8001
mp 7888 7998 8002
mp 7766 7883 8003
mp 7721 7760 8004
= 744 741
= 7531 1
imp 8007 7735
spec 110 744 1368
spec 8008 741 8009
= 1 7512
refl 741
law 8012
subst 8011 741 337 1368 8013
subst 8007 337 741 8014 1368
mp 8006 8010 8015
mp 7717 8005 8016
mp 7711 7712 8017
intro 8018
imp 204 89
spec 221 1 1368
spec 220 5 8021
mp 8020 8022 1368
mp 186 8019 8023
intro 8024
dne 8025
intro 8026
intro 8027
intro 8028
gen 8029
gen 8030
gen 8031
gen 8032
gen 8033
gen 8034
mp 754 7705 8035
intro 8036
+ 5 270
= 8038 127
spec 6890 270 1368
* 5 606
+ 17 8041
= 8042 1
= 25 42
spec 15 5 1368
spec 8044 270 8045
subst 8043 271 127 7471 8046
mp 8039 8040 8047
intro 8048
mp 6892 1368 8049
intro 8050
gen 8051
mp 274 7463 8052
intro 8053
dne 8054
intro 8055
gen 8056
gen 8057
gen 8058
gen 8059
mp 734 8037 8060
intro 8061
* 6 337
s 8063
* 8064 1
* 6732 17
s 8066
= 8065 8067
imp 8068 89
all 8069
imp 8070 89
imp 336 8071
all 8072
imp 8073 89
all 8074
imp 204 550
imp 376 8076
all 8077
* 6 259
s 8079
* 8080 1
* 5351 17
s 8082
= 8081 8083
imp 8084 89
all 8085
imp 8086 89
imp 601 8087
all 8088
imp 8089 89
all 8090
imp 8091 89
imp 8078 8092
imp 542 8093
spec 620 17 1368
spec 8094 5 8095
mp 671 8096 1368
mp 678 8097 1368
+ 6737 112
= 5 8099
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 7326 8104
imp 8105 89
imp 852 6382
imp 263 8107
all 8108
all 8109
imp 8110 89
imp 8106 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
s 7465
* 605 337
+ 8118 17
* 8117 8119
+ 337 8120
= 8121 640
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 638 8126
imp 8127 89
* 6763 112
s 8129
* 6762 696
+ 8131 127
* 8130 8132
+ 696 8133
= 8134 698
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 695 8139
imp 8140 89
imp 705 8141
imp 689 8142
all 8143
all 8144
imp 8145 89
imp 8128 8146
imp 8147 89
s 500
* 264 127
+ 8150 5
* 8149 8151
+ 127 8152
spec 8114 8153 1368
= 25 605
imp 8155 89
all 8156
imp 8157 89
imp 121 5584
spec 175 5 1368
spec 8159 264 8160
= 128 605
imp 8162 89
all 8163
imp 8164 89
= 25 127
imp 8166 89
all 8167
imp 8168 89
= 113 337
imp 8170 89
all 8171
imp 8172 89
imp 1375 121
imp 8173 8174
= 128 17
imp 8176 89
all 8177
imp 8178 89
imp 108 807
imp 8179 8180
all 8181
spec 125 5 1368
spec 8182 112 8183
spec 8175 264 8184
mp 8169 8185 1368
+ 5249 1
= 8187 605
imp 8188 89
all 8189
imp 8190 89
= 128 5249
imp 8192 89
all 8193
imp 8194 89
* 51 337
= 1276 8196
imp 8197 89
all 8198
imp 8199 89
+ 8196 1
= 8201 5
imp 8202 89
all 8203
imp 8204 89
imp 8205 1375
imp 8200 8206
spec 2402 4810 2403
spec 8207 264 8208
= 112 4810
imp 4195 1375
spec 110 112 1368
spec 8211 4810 8212
= 1 5249
spec 56 112 1368
refl 4810
law 8216
subst 8214 4810 112 8215 8217
mp 8210 8213 8218
mp 8195 8209 8219
= 128 127
imp 8221 89
all 8222
imp 8223 89
= 372 303
imp 8225 89
all 8226
imp 8227 89
= 372 305
imp 8229 89
all 8230
imp 8231 89
= 8201 306
imp 8233 89
all 8234
imp 8235 89
imp 1375 8236
imp 8232 8237
= 372 736
imp 8239 89
all 8240
imp 8241 89
+ 4408 1
= 8243 1082
imp 8244 89
all 8245
imp 8246 89
imp 108 8247
imp 8242 8248
all 8249
= 8243 148
imp 8251 89
all 8252
imp 8253 89
imp 108 8254
imp 671 8255
all 8256
all 8257
spec 157 51 1368
spec 8258 168 8259
spec 8250 112 8260
spec 8238 112 8261
spec 430 17 1368
mp 8228 8262 8263
spec 92 112 1368
mp 8224 8264 8265
mp 8191 8220 8266
mp 8165 8186 8267
mp 8158 8161 8268
mp 638 1368 8269
* 1 8151
+ 8271 127
* 8272 265
+ 8273 5
= 8153 8274
spec 8123 8272 1368
s 648
* 8277 8119
+ 337 8278
* 1 8119
+ 8280 337
* 8281 606
+ 8282 17
= 8279 8283
s 7327
* 6731 259
+ 8286 5
* 8285 8287
+ 259 8288
* 1 8287
+ 8290 259
* 8291 6732
+ 8292 5
= 8289 8293
all 8294
s 7350
* 6762 17
+ 8297 5
* 8296 8298
+ 17 8299
* 1 8298
+ 8301 17
* 8302 6763
+ 8303 5
= 8300 8304
all 8305
all 8306
spec 633 264 1368
spec 8307 127 8308
spec 8295 5 8309
spec 8284 1 8310
mp 8275 8276 8311
intro 8312
mp 8125 8270 8313
intro 8314
mp 8128 1368 8315
= 7405 8133
imp 8317 89
all 8318
imp 8319 89
* 5921 1
= 8321 5
imp 8322 89
all 8323
imp 8324 89
+ 843 5
= 8326 5958
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 5957 8331
imp 8332 89
imp 8325 8333
imp 5965 8334
+ 8286 112
* 8067 8336
= 169 5967
imp 8338 89
all 8339
imp 8340 89
+ 5972 17
= 279 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8341 8347
imp 8348 89
* 5967 1
= 8350 5
imp 8351 89
all 8352
imp 8353 89
+ 279 5
= 8355 8342
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8341 8360
imp 8361 89
imp 8354 8362
imp 8349 8363
all 8364
= 169 6503
imp 8366 89
all 8367
imp 8368 89
+ 6508 17
= 1468 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
* 6503 1
= 8378 5
imp 8379 89
all 8380
imp 8381 89
+ 1468 5
= 8383 8370
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8369 8388
imp 8389 89
imp 8382 8390
imp 8377 8391
all 8392
all 8393
= 1293 640
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 638 8399
imp 8400 89
+ 1293 5
= 8402 640
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 638 8407
imp 8408 89
imp 652 8409
imp 8401 8410
all 8411
all 8412
all 8413
spec 666 259 1368
spec 8414 337 8415
spec 8394 5 8416
spec 8365 1 8417
spec 8335 8337 8418
mp 705 8419 1368
= 7405 8130
imp 8421 89
all 8422
imp 8423 89
* 940 696
s 8425
* 8426 127
s 8427
= 8321 8428
imp 8429 89
all 8430
imp 8431 89
* 8428 5
= 8321 8433
imp 8434 89
all 8435
imp 8436 89
imp 8432 8437
= 8350 17
imp 8439 89
all 8440
imp 8441 89
= 8350 69
imp 8443 89
all 8444
imp 8445 89
imp 8442 8446
all 8447
spec 455 8064 1368
spec 8448 8067 8449
spec 8438 8336 8450
* 6 696
s 8452
* 8453 1
= 8454 8428
imp 8455 89
all 8456
imp 8457 89
imp 1327 8458
spec 8459 5 1368
mp 689 8460 1368
mp 8424 8451 8461
mp 8320 8420 8462
intro 8463
intro 8464
gen 8465
gen 8466
mp 8145 8316 8467
intro 8468
mp 8148 8154 8469
intro 8470
mp 8116 1368 8471
intro 8472
gen 8473
mp 8075 8098 8474
intro 8475
dne 8476
intro 8477
intro 8478
intro 8479
gen 8480
gen 8481
gen 8482
gen 8483
mp 729 8062 8484
intro 8485
mp 638 1368 1368
intro 8487
intro 8488
mp 646 1368 8489
intro 8490
dne 8491
mp 638 1368 8492
mp 644 1368 1368
intro 8494
intro 8495
mp 646 1368 8496
intro 8497
dne 8498
+ 259 17
= 8500 8099
imp 8501 89
all 8502
imp 8503 89
= 7327 17
imp 8505 89
all 8506
+ 696 112
+ 6768 127
= 8508 8509
imp 8510 89
all 8511
imp 8512 89
* 8 6732
+ 8514 112
= 8500 8515
spec 8511 8 1368
* 18 6763
+ 8518 127
= 3674 8519
* 5 6732
+ 8521 112
= 1 696
refl 259
law 8524
subst 8523 259 8522 1368 8525
* 17 6763
+ 8527 127
+ 8528 1
= 8529 8519
* 6763 5
= 1 8531
refl 7327
law 8533
subst 8532 7327 17 1368 8534
subst 4198 17 7327 8535 4206
+ 8528 8531
= 8537 1
* 127 337
* 1 8539
* 5 8539
+ 338 112
+ 8541 8542
+ 5 8543
+ 2760 8544
+ 8540 8545
+ 1 8546
= 1 8519
= 8519 1
+ 8541 338
+ 5 8550
+ 2760 8551
+ 8540 8552
+ 1 8553
+ 8554 112
* 337 259
* 5 8556
* 17 8556
+ 8558 4196
+ 17 8559
+ 988 8560
+ 8557 8561
+ 5 8562
+ 8563 127
= 8564 1
+ 8553 112
+ 1 8566
+ 8562 127
+ 5 8568
= 8569 8
= 8568 1
+ 8552 112
+ 8540 8572
+ 8561 127
+ 8557 8574
+ 8557 1
= 8575 8576
= 8574 1
+ 8551 112
+ 2760 8579
+ 8560 127
+ 988 8581
+ 988 1
= 8582 8583
= 8581 1
+ 8550 112
+ 5 8586
+ 8559 127
+ 17 8588
= 8589 25
+ 8559 1
+ 4196 1
+ 8558 8592
= 8591 8593
* 259 696
* 112 8595
+ 8596 5
+ 8597 1
+ 8596 8
= 8598 8599
all 8600
spec 23 8541 1368
spec 8601 338 8602
spec 8594 112 8603
refl 8587
law 8605
subst 8590 8586 8543 8604 8606
+ 8560 1
+ 17 8591
= 8608 8609
+ 112 8
= 159 8611
all 8612
spec 23 5 1368
spec 8613 8550 8614
spec 8610 112 8615
subst 8585 8587 8544 8607 8616
refl 8580
law 8618
subst 8584 8579 8544 8617 8619
+ 8561 1
+ 988 8608
= 8621 8622
* 17 696
+ 8624 5
+ 8625 1
+ 8624 8
= 8626 8627
all 8628
spec 23 2760 1368
spec 8629 8551 8630
spec 8623 112 8631
subst 8578 8580 8545 8620 8632
refl 8573
law 8634
subst 8577 8572 8545 8633 8635
+ 8562 1
+ 8557 8621
= 8637 8638
* 17 8595
+ 8640 5
+ 8641 1
+ 8640 8
= 8642 8643
all 8644
spec 23 8540 1368
spec 8645 8552 8646
spec 8639 112 8647
subst 8571 8573 8546 8636 8648
refl 8567
law 8650
subst 8570 8566 8546 8649 8651
+ 8563 1
+ 5 8637
= 8653 8654
spec 23 1 1368
spec 22 8553 8656
spec 8655 112 8657
subst 8565 8567 8547 8652 8658
= 8519 7501
= 8518 1
+ 8539 337
+ 51 8662
* 13 8663
+ 5 17
+ 8556 259
+ 51 8666
* 8665 8667
= 8668 1
+ 8540 2760
+ 1 8670
+ 8671 8551
+ 8557 988
+ 5 8673
+ 8674 8560
= 8675 1
+ 8670 8551
+ 1 8677
+ 8673 8560
+ 5 8679
= 8680 8
+ 8673 1
+ 8557 8583
= 8682 8683
spec 8645 2760 8646
spec 8684 8551 8685
refl 8678
law 8687
subst 8681 8677 8553 8686 8688
+ 8674 1
+ 5 8682
= 8690 8691
spec 22 8670 8656
spec 8692 8551 8693
subst 8676 8678 8554 8689 8694
* 1 8663
* 5 8663
+ 8696 8697
* 5 8667
* 17 8667
+ 8699 8700
= 8701 1
+ 8671 8697
+ 8674 8700
= 8704 8690
= 8700 1
* 5 51
* 5 8662
+ 8707 8708
* 17 51
* 17 8666
+ 8710 8711
= 8712 1
+ 5 8708
+ 17 8711
= 8715 25
+ 8556 1
* 17 8717
+ 8558 70
= 8718 8719
* 112 8
+ 148 444
= 8721 8722
all 8723
spec 74 5 1368
spec 8724 8539 8725
spec 8720 337 8726
refl 8714
law 8728
subst 8716 8708 8550 8727 8729
+ 1 8711
= 8712 8731
refl 8709
law 8733
subst 8732 8707 5 3379 8734
subst 8713 8714 8551 8730 8735
* 17 372
+ 8710 70
= 8737 8738
spec 8724 51 8725
spec 8739 8662 8740
subst 8706 8709 8551 8736 8741
refl 8703
law 8743
subst 8705 8697 8551 8742 8744
+ 1 8700
= 8701 8746
= 8699 1
* 1 8662
+ 52 8749
* 5 8666
+ 8707 8751
= 8752 1
+ 1 8749
+ 5 8751
= 8755 8
* 5 8717
+ 8557 59
= 8757 8758
spec 74 1 1368
spec 73 8539 8760
spec 8759 337 8761
refl 8754
law 8763
subst 8756 8749 8670 8762 8764
+ 1 8751
= 8752 8766
spec 53 1 1368
refl 8750
law 8769
subst 8767 52 1 8768 8770
subst 8753 8754 8671 8765 8771
* 5 372
+ 8707 59
= 8773 8774
spec 73 51 8760
spec 8775 8662 8776
subst 8748 8750 8671 8772 8777
refl 8698
law 8779
subst 8747 8696 8671 8778 8780
subst 8702 8703 8672 8745 8781
* 8665 1
+ 59 70
= 8783 8784
spec 80 1 1368
spec 79 5 8786
spec 8785 8663 8787
subst 8669 8698 8672 8782 8788
subst 8669 8672 8554 8695 8789
* 13 6732
* 8665 6763
= 8792 8783
= 6763 1
+ 8662 51
+ 8666 51
= 8796 1
+ 51 337
+ 8539 8798
+ 8556 372
+ 51 8717
= 8800 8801
+ 8595 8
+ 8595 1
+ 5 8804
= 8803 8805
all 8806
spec 34 8539 1368
spec 8807 51 8808
spec 8802 337 8809
+ 8539 3717
+ 259 51
+ 8556 8812
= 8813 8717
+ 1 259
= 1328 8815
spec 15 337 1368
spec 8816 51 8817
refl 8811
law 8819
subst 8814 3717 8798 8818 8820
+ 8666 1
+ 8556 1328
= 8822 8823
+ 8595 5
+ 8825 1
= 8826 8803
all 8827
spec 23 8539 1368
spec 8828 337 8829
spec 8824 51 8830
subst 8797 8811 8799 8821 8831
subst 8797 8799 8663 8810 8832
s 8662
= 1 8796
+ 8662 0
s 8836
+ 8666 0
s 8838
= 8839 193
add0 8662
law 8841
refl 8837
law 8843
subst 8840 8836 8662 8842 8844
addS 8662 0
law 8846
subst 8797 8837 8834 8845 8847
refl 8795
law 8849
subst 8835 8795 8834 8848 8850
= 6763 193
= 6762 1
* 3703 337
* 8798 259
= 8855 1
+ 337 8539
spec 8816 8539 8817
+ 8196 8539
* 51 259
+ 8860 8556
+ 1 8556
= 8861 8862
spec 56 337 1368
refl 8859
law 8865
subst 8863 8196 337 8864 8866
* 8798 1
+ 55 2825
= 8868 8869
+ 51 5
* 8871 1
+ 55 59
= 8872 8873
all 8874
spec 80 51 1368
spec 8875 127 8876
spec 8870 337 8877
subst 8856 8859 8857 8867 8878
subst 8856 8857 8662 8858 8879
= 6762 1872
= 736 1
= 1 3717
= 3717 1
+ 127 0
s 8885
= 3290 193
add0 127
law 8888
refl 8886
law 8890
subst 8887 8885 127 8889 8891
addS 127 0
law 8893
subst 8884 8886 305 8892 8894
refl 3715
law 8896
subst 8883 3715 305 8895 8897
subst 8882 3715 3703 3720 8898
refl 6731
law 8900
subst 8881 305 3703 8899 8901
subst 8853 8854 8662 8880 8902
refl 6732
law 8904
subst 8852 6731 8662 8903 8905
subst 8794 8834 8795 8851 8906
subst 8794 8795 8663 8833 8907
refl 8791
law 8909
subst 8793 6732 8663 8908 8910
= 8518 6768
spec 8044 1 8045
refl 8514
law 8914
subst 8912 8 13 8913 8915
subst 8661 8791 8664 8911 8916
subst 8661 8664 8554 8790 8917
refl 8515
law 8919
subst 8660 8514 8554 8918 8920
subst 8549 8555 8547 8659 8921
subst 8548 8515 8547 8922 8920
+ 8544 8671
+ 4196 127
+ 8558 8925
+ 17 8926
+ 8927 8674
= 8928 1
+ 2760 8543
+ 8540 8930
+ 1 8931
+ 5 8932
+ 988 8926
+ 8557 8934
+ 5 8935
+ 17 8936
= 8937 1
+ 5 8931
+ 1 8939
+ 17 8935
+ 5 8941
= 8942 8
= 8941 1
+ 5 8930
+ 8540 8945
+ 17 8934
+ 8557 8947
= 8948 8576
+ 17 8583
+ 988 25
= 8950 8951
+ 5 113
= 8611 8953
all 8954
spec 34 5 1368
spec 8955 2760 8956
spec 8952 8543 8957
refl 8946
law 8959
subst 8949 8945 8545 8958 8960
+ 17 8576
+ 8557 25
= 8962 8963
spec 8955 8540 8956
spec 8964 8930 8965
subst 8944 8946 8546 8961 8966
refl 8940
law 8968
subst 8943 8939 8546 8967 8969
spec 8955 1 8956
spec 32 8931 8971
subst 8938 8940 8547 8970 8972
+ 8543 8671
+ 5 8974
+ 8926 8674
+ 17 8976
= 8977 25
= 8976 1
+ 2760 8542
+ 8540 8980
+ 1 8981
+ 8541 8982
+ 988 8925
+ 8557 8984
+ 5 8985
+ 8558 8986
= 8987 1
+ 8541 8981
+ 1 8989
+ 8558 8985
+ 5 8991
= 8992 8
= 8991 1
+ 8541 8980
+ 8540 8995
+ 8558 8984
+ 8557 8997
= 8998 8576
+ 8558 8583
+ 8558 1
+ 988 9001
= 9000 9002
+ 8596 1
+ 5 9004
= 8599 9005
all 9006
spec 34 8541 1368
spec 9007 2760 9008
spec 9003 8542 9009
refl 8996
law 9011
subst 8999 8995 8930 9010 9012
+ 8558 8576
+ 8557 9001
= 9014 9015
spec 9007 8540 9008
spec 9016 8980 9017
subst 8994 8996 8931 9013 9018
refl 8990
law 9020
subst 8993 8989 8931 9019 9021
+ 8558 8
+ 5 9001
= 9023 9024
spec 9007 1 9008
spec 9025 8981 9026
subst 8988 8990 8932 9022 9027
+ 8542 8671
+ 8541 9029
+ 8925 8674
+ 8558 9031
= 9032 9001
= 9031 1
+ 2760 112
+ 8540 9035
+ 1 9036
+ 338 9037
+ 988 127
+ 8557 9039
+ 5 9040
+ 4196 9041
= 9042 1
+ 338 9036
+ 1 9044
+ 4196 9040
+ 5 9046
= 9047 8
= 9046 1
+ 338 9035
+ 8540 9050
+ 4196 9039
+ 8557 9052
= 9053 8576
+ 4196 8583
+ 988 8592
= 9055 9056
+ 4961 8
+ 4961 1
+ 5 9059
= 9058 9060
all 9061
spec 34 338 1368
spec 9062 2760 9063
spec 9057 112 9064
refl 9051
law 9066
subst 9054 9050 8980 9065 9067
+ 4196 8576
+ 8557 8592
= 9069 9070
spec 9062 8540 9063
spec 9071 9035 9072
subst 9049 9051 8981 9068 9073
refl 9045
law 9075
subst 9048 9044 8981 9074 9076
+ 4196 8
+ 5 8592
= 9078 9079
spec 9062 1 9063
spec 9080 9036 9081
subst 9043 9045 8982 9077 9082
+ 112 8671
+ 338 9084
+ 127 8674
+ 4196 9086
= 9087 8592
= 9086 1
+ 112 8670
+ 1 9090
+ 127 8673
+ 5 9092
= 9093 8
= 9092 1
+ 112 2760
+ 8540 9096
+ 127 988
+ 8557 9098
= 9099 8576
= 128 7501
spec 15 112 1368
spec 9101 2760 9102
refl 9097
law 9104
subst 9100 9096 9035 9103 9105
+ 127 8576
+ 8557 128
= 9107 9108
+ 337 8
+ 5 1276
= 9110 9111
all 9112
spec 34 112 1368
spec 9113 8540 9114
spec 9109 2760 9115
subst 9095 9097 9036 9106 9116
refl 9091
law 9118
subst 9094 9090 9036 9117 9119
spec 9113 1 9114
spec 3710 8670 9121
subst 9089 9091 9037 9120 9122
refl 9085
law 9124
subst 9088 9084 9037 9123 9125
+ 8925 1
+ 4196 128
= 9127 9128
+ 4961 5
+ 9130 1
= 9131 9058
all 9132
spec 23 338 1368
spec 9133 112 9134
spec 9129 8671 9135
subst 9034 9085 9038 9126 9136
subst 9034 9038 8982 9083 9137
refl 9030
law 9139
subst 9033 9029 8982 9138 9140
+ 8926 1
+ 8558 9127
= 9142 9143
spec 8601 8542 8602
spec 9144 8671 9145
subst 8979 9030 8983 9141 9146
subst 8979 8983 8932 9028 9147
refl 8975
law 9149
subst 8978 8974 8932 9148 9150
+ 8927 1
+ 17 9142
= 9152 9153
spec 8613 8543 8614
spec 9154 8671 9155
subst 8929 8975 8933 9151 9156
subst 8929 8933 8547 8973 9157
+ 8544 7327
+ 8927 8531
= 9160 9152
= 8531 1
* 8663 1
* 8667 5
= 9164 1
* 8662 1
+ 55 9166
* 8666 5
+ 244 9168
= 9169 1
+ 1 9166
+ 5 9168
= 9172 8
= 9168 1
* 8539 1
+ 9175 2825
* 8556 5
* 259 5
+ 9177 9178
= 9179 1
+ 8540 2825
+ 8557 9178
= 9182 8576
* 259 1
= 9184 1872
spec 66 337 1368
spec 9185 1 9186
refl 9181
law 9188
subst 9183 2825 2760 9187 9189
+ 1 9178
= 9179 9191
= 9177 1
* 127 2760
* 337 988
= 9195 1
* 2737 337
* 338 1
* 5 2825
= 9198 9199
spec 85 127 3576
spec 9200 337 9201
* 2820 337
* 3590 259
= 9204 1872
= 2825 2760
spec 66 127 1368
spec 9206 1 9207
refl 9203
law 9209
subst 9205 2820 2737 9208 9210
= 1 9204
* 9178 1
* 259 59
= 9213 9214
all 9215
spec 86 127 1368
spec 9216 1 9217
spec 3593 337 9218
subst 9212 9203 9194 9219 9210
subst 9196 9203 9197 9211 9220
subst 9196 9197 8540 9202 9221
* 127 2825
* 337 9178
= 9224 2825
refl 9223
law 9226
subst 9225 2825 2760 9187 9227
* 8556 1
* 337 9184
= 9229 9230
spec 9216 337 9217
spec 9231 1 9232
subst 9193 9223 9194 9228 9233
subst 9193 9194 8540 9222 9234
refl 9176
law 9236
subst 9192 9175 8540 9235 9237
subst 9180 9181 8670 9190 9238
* 8666 1
+ 9229 9184
= 9240 9241
* 8825 1
* 8595 1
+ 9244 59
= 9243 9245
all 9246
spec 80 8539 1368
spec 9247 337 9248
spec 9242 1 9249
subst 9174 9176 8670 9239 9250
refl 9171
law 9252
subst 9173 9166 8670 9251 9253
+ 1 9168
= 9169 9255
spec 56 1 1368
refl 9167
law 9258
subst 9256 55 1 9257 9259
subst 9170 9171 8671 9254 9260
* 8667 1
+ 55 9240
= 9262 9263
spec 8875 8662 8876
spec 9264 1 9265
subst 9165 9167 8671 9261 9266
= 8531 64
subst 9268 6732 8663 8908 8534
subst 9162 9163 8671 9267 9269
refl 9159
law 9271
subst 9161 7327 8671 9270 9272
+ 1 8531
= 8537 9274
= 8528 1
= 8528 7501
= 8527 1
= 8527 70
refl 8521
law 9280
subst 9279 6732 8663 8908 9281
subst 9278 8697 8551 8742 9282
refl 8522
law 9284
subst 9277 8521 8551 9283 9285
subst 9276 8579 8544 8617 9286
+ 8522 7327
refl 9288
law 9289
subst 9275 8522 8544 9287 9290
subst 8538 9159 8924 9273 9291
subst 8538 8924 8547 9158 9292
subst 8538 8547 8515 8923 9293
subst 8530 7327 17 8536 9294
subst 8520 8522 259 8526 9295
mp 8516 8517 9296
intro 9297
mp 8513 1368 9298
intro 9299
gen 9300
mp 8507 1368 9301
intro 9302
dne 9303
mp 8504 1368 9304
intro 9305
gen 9306
mp 643 8499 9307
intro 9308
dne 9309
mp 657 8493 9310
intro 9311
intro 9312
intro 9313
gen 9314
gen 9315
gen 9316
gen 9317
gen 9318
mp 667 8486 9319
intro 9320
+ 3286 17
* 307 9322
+ 112 9323
= 9324 1
* 5 112
* 1 9326
* 17 112
* 1 9328
* 112 112
* 17 9330
* 1 9331
+ 17 9328
+ 5 9333
+ 9332 9334
+ 9329 9335
+ 9327 9336
+ 64 9337
* 5 9322
+ 9339 112
* 9340 305
+ 9341 17
= 1 9342
= 9342 1
+ 9332 9333
+ 9329 9345
+ 9327 9346
+ 64 9347
+ 9348 5
* 5 17
* 5 5100
* 112 127
* 5 9352
* 127 127
* 112 9354
* 5 9355
+ 112 9352
+ 9356 9357
+ 9353 9358
+ 9351 9359
+ 9350 9360
+ 9361 17
= 9362 1
+ 9347 5
+ 64 9364
+ 9360 17
+ 9350 9366
+ 9350 1
= 9367 9368
= 9366 1
+ 9346 5
+ 9327 9371
+ 9359 17
+ 9351 9373
+ 9351 1
= 9374 9375
= 9373 1
+ 9345 5
+ 9329 9378
+ 9358 17
+ 9353 9380
+ 9353 1
= 9381 9382
= 9380 1
+ 9333 5
+ 9332 9385
+ 9357 17
+ 9356 9387
+ 9356 1
= 9388 9389
= 9387 1
+ 5 9328
+ 17 9392
+ 112 25
+ 17 113
= 9394 9395
spec 3711 5 3712
spec 9396 9328 9397
+ 9328 5
+ 17 9399
+ 9352 17
+ 112 9401
= 9402 113
+ 9352 1
+ 1 9352
= 9404 9405
spec 15 9328 1368
spec 9406 5 9407
refl 9400
law 9409
subst 9403 9399 9392 9408 9410
+ 9357 1
+ 112 9404
= 9412 9413
spec 3730 9328 3731
spec 9414 5 9415
subst 9391 9400 9393 9411 9416
subst 9391 9393 9334 9398 9417
refl 9386
law 9419
subst 9390 9385 9334 9418 9420
+ 9358 1
+ 9356 9412
= 9422 9423
* 337 337
* 127 9425
* 17 9426
+ 9427 5
+ 9428 1
+ 9427 8
= 9429 9430
all 9431
spec 23 9332 1368
spec 9432 9333 9433
spec 9424 5 9434
subst 9384 9386 9335 9421 9435
refl 9379
law 9437
subst 9383 9378 9335 9436 9438
+ 9359 1
+ 9353 9422
= 9440 9441
* 17 8539
+ 9443 5
+ 9444 1
+ 9443 8
= 9445 9446
all 9447
spec 23 9329 1368
spec 9448 9345 9449
spec 9442 5 9450
subst 9377 9379 9336 9439 9451
refl 9372
law 9453
subst 9376 9371 9336 9452 9454
+ 9360 1
+ 9351 9440
= 9456 9457
* 17 948
+ 9459 5
+ 9460 1
+ 9459 8
= 9461 9462
all 9463
spec 23 9327 1368
spec 9464 9346 9465
spec 9458 5 9466
subst 9370 9372 9337 9455 9467
refl 9365
law 9469
subst 9369 9364 9337 9468 9470
+ 9361 1
+ 9350 9456
= 9472 9473
+ 9399 1
+ 9328 8
= 9475 9476
all 9477
spec 23 64 1368
spec 9478 9347 9479
spec 9474 5 9480
subst 9363 9365 9338 9471 9481
= 9342 42
= 9341 1
+ 9329 17
+ 64 9485
* 9486 3647
+ 9353 112
+ 9350 9488
* 9489 3703
= 9490 1
+ 64 9327
+ 9492 9346
+ 9350 9351
+ 9494 1
+ 9350 9375
= 9495 9496
spec 9478 9327 9479
spec 9497 9346 9498
* 64 3647
* 9485 3647
+ 9500 9501
* 9350 3703
* 9488 3703
+ 9503 9504
= 9505 1
+ 9492 9501
+ 9494 9504
= 9508 9495
= 9504 1
+ 9329 9332
+ 9511 9333
+ 9353 9356
+ 9513 1
+ 9353 9389
= 9514 9515
spec 9448 9332 9449
spec 9516 9333 9517
* 9329 3647
* 17 3647
+ 9519 9520
* 9353 3703
* 112 3703
+ 9522 9523
= 9524 1
+ 9511 9520
+ 9513 9523
= 9527 9514
= 9523 1
+ 8710 9328
* 112 51
+ 9531 9352
= 9532 9405
spec 53 17 1368
refl 9530
law 9535
subst 9533 8710 17 9534 9536
* 112 372
+ 9531 444
= 9538 9539
* 127 8
+ 2909 2820
= 9541 9542
all 9543
spec 74 17 1368
spec 9544 51 9545
spec 9540 112 9546
subst 9529 9530 9333 9537 9547
refl 9526
law 9549
subst 9528 9520 9333 9548 9550
+ 1 9523
= 9524 9552
= 9522 1
* 9329 51
* 9329 112
+ 9555 9556
* 9353 51
* 9353 127
+ 9558 9559
= 9560 1
+ 9329 9556
+ 9353 9559
= 9563 9382
= 9559 1
* 9328 112
* 1 9566
* 9352 127
* 5 9568
= 9569 59
* 9352 1
* 112 2820
= 9571 9572
all 3589
spec 86 17 1368
spec 9574 112 9575
spec 9573 112 9576
refl 9567
law 9578
subst 9570 9566 9331 9577 9579
* 9353 1
* 5 9571
= 9581 9582
spec 85 9328 3576
spec 9583 112 9584
subst 9565 9567 9332 9580 9585
refl 9562
law 9587
subst 9564 9556 9332 9586 9588
+ 1 9559
= 9560 9590
spec 53 9329 1368
refl 9557
law 9593
subst 9591 9555 9329 9592 9594
subst 9561 9562 9511 9589 9595
* 9353 372
+ 9558 9581
= 9597 9598
* 9443 8
* 9443 5
* 9443 1
+ 9601 9602
= 9600 9603
all 9604
spec 74 9329 1368
spec 9605 51 9606
spec 9599 112 9607
subst 9554 9557 9511 9596 9608
refl 9521
law 9610
subst 9553 9519 9511 9609 9611
subst 9525 9526 9512 9551 9612
* 9488 1
+ 9581 444
= 9614 9615
* 9444 1
+ 9602 59
= 9617 9618
all 9619
spec 80 9329 1368
spec 9620 17 9621
spec 9616 3647 9622
subst 9510 9521 9512 9613 9623
subst 9510 9512 9346 9518 9624
refl 9507
law 9626
subst 9509 9501 9346 9625 9627
+ 1 9504
= 9505 9629
= 9503 1
* 64 51
* 64 112
+ 9632 9633
* 9350 51
* 9350 127
+ 9635 9636
= 9637 1
+ 64 9633
+ 9350 9636
= 9640 9368
* 9350 1
* 5 70
= 9642 9643
spec 85 5 3576
spec 9644 112 9645
refl 9639
law 9647
subst 9641 9633 9327 9646 9648
+ 1 9636
= 9637 9650
spec 53 64 1368
refl 9634
law 9653
subst 9651 9632 64 9652 9654
subst 9638 9639 9492 9649 9655
* 9350 372
+ 9635 9642
= 9657 9658
* 9328 8
* 9328 5
* 9328 1
+ 9661 9662
= 9660 9663
all 9664
spec 74 64 1368
spec 9665 51 9666
spec 9659 112 9667
subst 9631 9634 9492 9656 9668
refl 9502
law 9670
subst 9630 9500 9492 9669 9671
subst 9506 9507 9493 9628 9672
* 9489 1
+ 9642 9614
= 9674 9675
* 9399 1
+ 9662 59
= 9677 9678
all 9679
spec 80 64 1368
spec 9680 9485 9681
spec 9676 3647 9682
subst 9491 9502 9493 9673 9683
subst 9491 9493 9348 9499 9684
* 9486 303
* 9489 305
= 9687 9674
= 305 1
spec 9101 51 9102
= 1 3715
= 3715 1
= 8886 193
add0 112
law 9694
refl 3682
law 9696
subst 9693 3412 112 9695 9697
addS 112 0
law 9699
subst 9692 3682 303 9698 9700
refl 3678
law 9702
subst 9691 3678 303 9701 9703
subst 9689 3678 3647 9690 9704
refl 9686
law 9706
subst 9688 303 3647 9705 9707
* 1 305
= 9341 9709
= 9340 1
+ 64 9329
+ 9712 17
+ 9350 9353
+ 9714 1
+ 9350 9382
= 9715 9716
spec 9478 9329 9479
spec 9717 17 9718
= 9340 3674
= 9339 1
* 1 9392
* 5 25
+ 9350 59
= 9723 9724
spec 73 5 8760
spec 9725 9328 9726
= 9339 59
= 9322 1
= 9322 42
spec 3580 17 3581
refl 623
law 9732
subst 9730 531 9328 9731 9733
subst 9729 9399 9392 9408 9734
refl 626
law 9736
subst 9728 623 9392 9735 9737
subst 9721 9722 9712 9727 9738
refl 627
law 9740
subst 9720 626 9712 9739 9741
subst 9711 9713 9486 9719 9742
refl 628
law 9744
subst 9710 627 9486 9743 9745
subst 9484 9686 9487 9708 9746
subst 9484 9487 9348 9685 9747
refl 629
law 9749
subst 9483 628 9348 9748 9750
subst 9344 9349 9338 9482 9751
subst 9343 629 9338 9752 9750
+ 9332 9392
+ 9329 9754
+ 9327 9755
+ 64 9756
+ 17 9757
+ 17 9352
+ 9356 9759
+ 9353 9760
+ 9351 9761
+ 9350 9762
+ 112 9763
= 9764 1
+ 17 9756
+ 64 9766
+ 112 9762
+ 9350 9768
= 9769 9368
= 9768 1
+ 17 9755
+ 9327 9772
+ 112 9761
+ 9351 9774
= 9775 9375
= 9774 1
+ 17 9754
+ 9329 9778
+ 112 9760
+ 9353 9780
= 9781 9382
= 9780 1
+ 9332 9393
+ 112 9759
+ 9356 9785
= 9786 9389
refl 9784
law 9788
subst 9787 9393 9334 9398 9789
+ 112 9389
+ 9356 113
= 9791 9792
spec 3711 9332 3712
spec 9793 9392 9794
subst 9783 9784 9335 9790 9795
refl 9779
law 9797
subst 9782 9778 9335 9796 9798
+ 112 9382
+ 9353 113
= 9800 9801
spec 3711 9329 3712
spec 9802 9754 9803
subst 9777 9779 9336 9799 9804
refl 9773
law 9806
subst 9776 9772 9336 9805 9807
+ 112 9375
+ 9351 113
= 9809 9810
spec 3711 9327 3712
spec 9811 9755 9812
subst 9771 9773 9337 9808 9813
refl 9767
law 9815
subst 9770 9766 9337 9814 9816
+ 112 9368
+ 9350 113
= 9818 9819
spec 3711 64 3712
spec 9820 9756 9821
subst 9765 9767 9338 9817 9822
= 9324 113
= 9323 1
+ 1 1109
+ 51 9826
* 9827 9392
+ 5 3572
+ 51 9829
* 9830 9759
= 9831 1
+ 9327 9511
+ 64 9833
+ 9392 9834
+ 9351 9513
+ 9350 9836
+ 9759 9837
= 9838 1
+ 9332 9328
+ 9329 9840
+ 9327 9841
+ 64 9842
+ 5 9843
+ 9356 9352
+ 9353 9845
+ 9351 9846
+ 9350 9847
+ 17 9848
= 9849 1
+ 5 9842
+ 64 9851
+ 17 9847
+ 9350 9853
= 9854 9368
= 9853 1
+ 5 9841
+ 9327 9857
+ 17 9846
+ 9351 9859
= 9860 9375
= 9859 1
+ 5 9840
+ 9329 9863
+ 17 9845
+ 9353 9865
= 9866 9382
+ 17 9389
+ 9356 25
= 9868 9869
spec 8955 9332 8956
spec 9870 9328 9871
refl 9864
law 9873
subst 9867 9863 9754 9872 9874
+ 17 9382
+ 9353 25
= 9876 9877
spec 8955 9329 8956
spec 9878 9840 9879
subst 9862 9864 9755 9875 9880
refl 9858
law 9882
subst 9861 9857 9755 9881 9883
+ 17 9375
+ 9351 25
= 9885 9886
spec 8955 9327 8956
spec 9887 9841 9888
subst 9856 9858 9756 9884 9889
refl 9852
law 9891
subst 9855 9851 9756 9890 9892
+ 17 9368
+ 9350 25
= 9894 9895
spec 8955 64 8956
spec 9896 9842 9897
subst 9850 9852 9757 9893 9898
+ 9328 9834
+ 5 9900
+ 9352 9837
+ 17 9902
= 9903 25
= 9902 1
+ 9328 9833
+ 64 9906
+ 9352 9836
+ 9350 9908
= 9909 9368
= 9908 1
+ 9328 9511
+ 9327 9912
+ 9352 9513
+ 9351 9914
= 9915 9375
= 9914 1
+ 9328 9332
+ 9329 9918
+ 9352 9356
+ 9353 9920
= 9921 9382
spec 9406 9332 9407
refl 9919
law 9924
subst 9922 9918 9840 9923 9925
+ 9352 9382
+ 9353 9404
= 9927 9928
+ 8539 8
+ 8539 1
+ 5 9931
= 9930 9932
all 9933
spec 34 9328 1368
spec 9934 9329 9935
spec 9929 9332 9936
subst 9917 9919 9841 9926 9937
refl 9913
law 9939
subst 9916 9912 9841 9938 9940
+ 9352 9375
+ 9351 9404
= 9942 9943
spec 9934 9327 9935
spec 9944 9511 9945
subst 9911 9913 9842 9941 9946
refl 9907
law 9948
subst 9910 9906 9842 9947 9949
+ 9352 9368
+ 9350 9404
= 9951 9952
spec 9934 64 9935
spec 9953 9833 9954
subst 9905 9907 9843 9950 9955
refl 9901
law 9957
subst 9904 9900 9843 9956 9958
+ 9759 1
+ 17 9404
= 9960 9961
spec 8613 9328 8614
spec 9962 9834 9963
subst 9839 9901 9844 9959 9964
subst 9839 9844 9757 9899 9965
* 51 9392
* 9826 9392
+ 9967 9968
* 51 9759
* 9829 9759
+ 9970 9971
= 9972 1
+ 9392 9968
+ 9759 9971
= 9975 9960
= 9971 1
+ 9327 9332
+ 9712 9978
+ 9351 9356
+ 9714 9980
= 9981 1
+ 9329 9978
+ 64 9983
+ 9353 9980
+ 9350 9985
= 9986 9368
+ 9353 9375
+ 9351 9382
= 9988 9989
+ 9443 1
+ 5 9991
= 9446 9992
all 9993
spec 34 9329 1368
spec 9994 9327 9995
spec 9990 9332 9996
refl 9984
law 9998
subst 9987 9983 9833 9997 9999
spec 9717 9978 9718
subst 9982 9984 9834 10000 10001
* 1109 9392
+ 9722 10003
* 5 9759
* 3572 9759
+ 10005 10006
= 10007 1
+ 9712 10003
+ 9714 10006
= 10010 9715
= 10006 1
* 1109 5
* 1109 9328
+ 10013 10014
* 3572 17
* 3572 9352
+ 10016 10017
= 10018 1
+ 9327 10014
+ 9351 10017
= 10021 9375
= 10017 1
* 112 9328
* 1 10024
* 127 9352
* 5 10026
= 10027 59
= 10026 1
* 531 112
* 3286 127
= 10031 2737
refl 10030
law 10033
subst 10032 531 9328 9731 10034
= 1 10031
* 3286 1
* 127 444
= 10037 10038
spec 3594 17 3595
spec 10039 112 10040
subst 10036 10030 10024 10041 10034
subst 10029 10030 9566 10035 10042
subst 10029 9566 9331 9577 10043
refl 10025
law 10045
subst 10028 10024 9331 10044 10046
spec 3575 9328 3577
subst 10023 10025 9332 10047 10048
refl 10020
law 10050
subst 10022 10014 9332 10049 10051
+ 1 10017
= 10018 10053
= 10016 1
* 1 148
* 5 146
= 10057 59
spec 3580 5 3581
refl 10056
law 10060
subst 10058 148 9326 10059 10061
spec 3575 5 3577
subst 10055 10056 9327 10062 10063
refl 10015
law 10065
subst 10054 10013 9327 10064 10066
subst 10019 10020 9978 10052 10067
* 3572 25
+ 10016 3573
= 10069 10070
* 17 337
* 10072 8
* 10072 5
* 10072 1
+ 10074 10075
= 10073 10076
all 10077
spec 74 1109 1368
spec 10078 5 10079
spec 10071 9328 10080
subst 10012 10015 9978 10068 10081
refl 10009
law 10083
subst 10011 10003 9978 10082 10084
+ 1 10006
= 10007 10086
refl 10004
law 10088
subst 10087 9722 9712 9727 10089
subst 10008 10009 9979 10085 10090
* 9829 1
+ 59 3573
= 10092 10093
spec 79 1109 8786
spec 10094 9392 10095
subst 9977 10004 9979 10091 10096
subst 9977 9979 9834 10002 10097
refl 9974
law 10099
subst 9976 9968 9834 10098 10100
+ 1 9971
= 9972 10102
= 9970 1
* 51 9328
+ 244 10105
* 51 9352
+ 4408 10107
= 10108 1
+ 5 10105
+ 17 10107
= 10111 25
spec 56 9328 1368
refl 10110
law 10114
subst 10112 10105 9328 10113 10115
+ 1 10107
= 10108 10117
spec 56 5 1368
refl 10106
law 10120
subst 10118 244 5 10119 10121
subst 10109 10110 9392 10116 10122
* 51 25
+ 4408 55
= 10124 10125
* 51 8
+ 244 55
= 10127 10128
all 10129
spec 74 51 1368
spec 10130 5 10131
spec 10126 9328 10132
subst 10104 10106 9392 10123 10133
refl 9969
law 10135
subst 10103 9967 9392 10134 10136
subst 9973 9974 9835 10101 10137
* 9830 1
+ 55 10092
= 10139 10140
spec 8875 9826 8876
spec 10141 9392 10142
subst 9832 9969 9835 10138 10143
subst 9832 9835 9757 9966 10144
* 9827 623
* 9830 9322
= 10147 10139
refl 10146
law 10149
subst 10148 623 9392 9735 10150
* 1 9322
= 9323 10152
= 307 1
+ 9826 51
+ 9829 51
= 10156 1
+ 51 1109
+ 1 10158
+ 5 372
+ 51 8
= 10160 10161
spec 34 1 1368
spec 33 51 10163
spec 10162 1109 10164
+ 1109 51
+ 1 10166
+ 3572 51
+ 5 10168
= 10169 8
+ 3572 1
+ 1 3572
= 10171 10172
spec 15 1109 1368
spec 10173 51 10174
refl 10167
law 10176
subst 10170 10166 10158 10175 10177
+ 9829 1
+ 5 10171
= 10179 10180
spec 22 1109 8656
spec 10181 51 10182
subst 10157 10167 10159 10178 10183
subst 10157 10159 9827 10165 10184
s 9826
= 1 10156
+ 9826 0
s 10188
+ 9829 0
s 10190
= 10191 193
add0 9826
law 10193
refl 10189
law 10195
subst 10192 10188 9826 10194 10196
addS 9826 0
law 10198
subst 10157 10189 10186 10197 10199
refl 10155
law 10201
subst 10187 10155 10186 10200 10202
= 307 193
= 306 1
* 3647 1
* 3703 5
= 10207 1
+ 55 444
+ 244 2909
= 10210 1
+ 1 444
+ 5 2909
= 10213 8
refl 10212
law 10215
subst 10214 444 1109 3582 10216
+ 1 2909
= 10210 10218
refl 10209
law 10220
subst 10219 55 1 9257 10221
subst 10211 10212 9826 10217 10222
* 3703 1
+ 55 2820
= 10224 10225
spec 8875 112 8876
spec 10226 1 10227
subst 10208 10209 9826 10223 10228
= 306 64
refl 486
law 10231
subst 10230 303 3647 9705 10232
subst 10205 10206 9826 10229 10233
refl 622
law 10235
subst 10204 486 9826 10234 10236
subst 10154 10186 10155 10203 10237
subst 10154 10155 9827 10185 10238
refl 624
law 10240
subst 10153 622 9827 10239 10241
subst 9825 10146 9828 10151 10242
subst 9825 9828 9757 10145 10243
refl 625
law 10245
subst 9824 624 9757 10244 10246
subst 9325 9758 9338 9823 10247
subst 9325 9338 629 9753 10248
gen 10249
gen 10250
gen 10251
gen 10252
mp 634 9321 10253
intro 10254
imp 601 8071
all 10256
imp 10257 89
all 10258
imp 10259 89
imp 204 10260
all 10261
spec 10261 1 1368
spec 92 1 1368
mp 92 10263 10264
intro 10265
imp 485 8071
all 10267
imp 10268 89
all 10269
imp 10270 89
imp 219 10271
imp 10261 10272
all 10273
= 7 0
imp 10275 89
all 10276
imp 10277 89
imp 10278 612
all 10279
imp 10280 89
all 10281
imp 10282 89
imp 97 10283
ind 10261
* 6 112
s 10286
* 10287 1
* 265 0
s 10289
= 10288 10290
imp 10291 89
all 10292
imp 10293 89
imp 10278 10294
all 10295
spec 10281 0 1368
imp 97 186
imp 395 10298
spec 1388 0 1389
spec 10299 1 10300
mp 10278 10301 1368
spec 97 1 1368
mp 97 10302 10303
mp 180 1371 10304
intro 10305
dne 10306
intro 10307
gen 10308
mp 10296 10297 10309
intro 10310
intro 10311
mp 10284 10285 10312
spec 7286 5 7287
mp 102 10314 7289
mp 219 10315 1368
mp 204 1368 10316
= 7 305
imp 10318 89
all 10319
imp 10320 89
* 6763 17
s 10322
= 8081 10323
imp 10324 89
all 10325
imp 10326 89
imp 10321 10327
all 10328
imp 10329 89
all 10330
imp 10331 89
* 562 5
= 10333 8285
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
= 113 112
imp 10340 89
all 10341
imp 10342 89
* 691 5
= 10344 8296
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 336 10351
imp 8224 10352
imp 6761 10353
imp 1262 10354
imp 6320 6811
imp 376 10356
all 10357
* 838 5
s 8321
= 10359 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 219 10367
imp 6892 10368
imp 10358 10369
imp 6807 10370
all 10371
= 59 843
imp 10373 89
all 10374
imp 10375 89
imp 546 10376
imp 376 10377
all 10378
* 871 5
* 6041 1
s 10381
= 10380 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 219 10389
imp 557 10390
imp 10379 10391
imp 1942 10392
all 10393
all 10394
spec 578 112 1368
spec 10395 17 10396
spec 10372 17 10397
spec 10355 5 10398
mp 542 10399 1368
mp 553 10400 1368
spec 92 17 1368
mp 10343 10401 10402
mp 892 10403 1368
= 7 736
imp 10405 89
all 10406
imp 10407 89
* 8426 17
s 10409
= 8454 10410
imp 10411 89
all 10412
imp 10413 89
imp 10408 10414
all 10415
imp 10416 89
all 10417
imp 10418 89
= 7 940
imp 10420 89
all 10421
imp 10422 89
* 7036 1
* 7067 17
s 10425
= 10424 10426
imp 10427 89
all 10428
imp 10429 89
imp 10423 10430
all 10431
imp 10432 89
all 10433
imp 10434 89
* 127 10410
+ 10436 17
* 8426 10437
s 10438
= 8454 10439
imp 10440 89
all 10441
imp 10442 89
imp 10408 10443
all 10444
* 17 8285
+ 10446 1
spec 10433 10447 1368
* 871 1
= 10449 5
imp 10450 89
all 10451
imp 10452 89
s 8531
* 8130 10454
* 112 10454
+ 10456 5
* 6763 10457
s 10458
= 1 10439
* 8426 1
s 10461
* 127 10462
+ 10463 1
* 8426 10464
s 10465
* 8428 10462
= 10466 10467
* 7067 1
s 10469
* 5 10470
+ 10471 1
* 7067 10472
s 10473
* 7067 5
s 10475
* 10476 10470
= 10474 10477
all 10478
spec 589 6763 1368
spec 10479 112 10480
spec 10468 5 10481
refl 10459
law 10483
subst 10460 10459 10455 10482 10484
= 1 127
imp 10486 89
* 8428 10410
= 8454 10488
imp 10489 89
all 10490
imp 10491 89
* 7067 337
s 10493
= 10449 10494
imp 10495 89
all 10496
imp 10497 89
* 10494 5
= 10449 10499
imp 10500 89
all 10501
imp 10502 89
imp 10498 10503
= 8378 17
imp 10505 89
all 10506
imp 10507 89
= 8378 69
imp 10509 89
all 10510
imp 10511 89
imp 10508 10512
all 10513
* 193 259
s 10515
spec 455 10516 1368
spec 10514 8130 10517
spec 10504 10454 10518
= 10424 10494
imp 10520 89
all 10521
imp 10522 89
imp 1327 10523
spec 10524 1 1368
spec 210 1 1368
spec 209 127 10526
spec 458 1 1368
spec 457 127 10528
mp 10408 10529 1368
mp 2242 10527 10530
mp 10487 10531 1368
mp 1833 10525 10532
mp 8458 10519 10533
mp 10492 1368 10534
intro 10535
* 7067 112
s 10537
* 10494 10538
= 10424 10539
imp 10540 89
all 10541
imp 10542 89
subst 2650 1 127 1368 2652
* 940 843
s 10545
* 10546 1
= 10547 5
imp 10548 89
all 10549
imp 10550 89
* 10454 8130
= 1 10488
* 8428 1
* 1 8428
= 10554 10555
spec 66 8130 1368
spec 10556 10454 10557
refl 10455
law 10559
subst 10553 10455 10552 10558 10560
* 6011 1
= 10562 10410
imp 10563 89
all 10564
imp 10565 89
= 10547 10538
imp 10567 89
all 10568
imp 10569 89
* 10538 5
= 10547 10571
imp 10572 89
all 10573
imp 10574 89
imp 10570 10575
* 1951 279
s 10577
* 10578 1
= 10579 17
imp 10580 89
all 10581
imp 10582 89
= 10579 69
imp 10584 89
all 10585
imp 10586 89
imp 10583 10587
all 10588
spec 455 5982 1368
spec 10589 10454 10590
spec 10576 8130 10591
* 5982 17
= 10593 10454
spec 10564 17 1368
mp 10594 10595 1368
intro 10596
mp 10566 10592 10597
subst 10551 10552 10455 10561 10598
subst 10543 127 1 10544 10599
mp 10492 1368 10600
intro 10601
mp 10487 10536 10602
intro 10603
dne 10604
subst 10453 10455 10459 10485 10605
intro 10606
gen 10607
mp 10445 10448 10608
intro 10609
mp 10435 1368 10610
intro 10611
gen 10612
mp 10336 1368 10613
intro 10614
dne 10615
mp 10419 1368 10616
intro 10617
gen 10618
mp 10339 10404 10619
intro 10620
dne 10621
mp 10332 1368 10622
intro 10623
gen 10624
mp 10259 10317 10625
intro 10626
dne 10627
intro 10628
intro 10629
gen 10630
mp 10274 10313 10631
mp 10262 10266 10632
intro 10633
intro 10634
gen 10635
gen 10636
mp 621 10255 10637
intro 10638
s 148
* 17 10640
+ 10641 5
* 112 10642
s 10643
= 10644 1
* 17 17
* 5 10646
* 1 10647
+ 4931 9350
+ 10648 10649
+ 51 10650
s 531
* 10652 10640
= 1 10653
= 10653 1
+ 51 9350
+ 51 4931
* 10656 10657
+ 51 9328
+ 51 9326
* 10659 10660
= 10661 1
+ 10648 9350
+ 10657 10663
* 5 9331
+ 10665 9328
+ 10660 10666
= 10667 1
+ 4931 10663
+ 51 10669
+ 9326 10666
+ 51 10671
= 10672 372
+ 10665 1
+ 9326 10674
+ 9326 1
+ 10665 10676
= 10675 10677
+ 5100 8
+ 5100 1
+ 5 10680
= 10679 10681
all 10682
spec 34 4931 1368
spec 10683 10648 10684
spec 10678 9350 10685
refl 10670
law 10687
subst 10673 10669 10650 10686 10688
+ 10660 1
+ 51 10676
= 10690 10691
+ 8871 1
= 10693 10161
all 10694
spec 23 51 1368
spec 10695 4931 10696
spec 10692 10663 10697
subst 10668 10670 10651 10689 10698
* 51 10657
* 9350 10657
+ 10700 10701
* 51 10660
* 9328 10660
+ 10703 10704
= 10705 1
+ 10657 10701
+ 10660 10704
= 10708 10690
= 10704 1
+ 9350 10648
+ 9328 1
+ 1 9328
= 10712 10713
spec 15 9350 1368
spec 10714 10648 10715
* 9350 4931
+ 9635 10717
* 9328 51
* 9328 9326
+ 10719 10720
= 10721 1
+ 9350 10717
+ 9328 10720
= 10724 10712
= 10720 1
* 1 10646
* 5 10727
* 5 9330
* 17 10729
= 10730 1
* 64 10646
spec 9644 10646 9645
* 59 10646
* 69 9330
* 1 9330
= 10735 10736
= 70 4931
spec 66 5 1368
spec 10738 1 10739
refl 10734
law 10741
subst 10737 59 64 10740 10742
= 1 10735
* 148 1
* 112 59
= 10745 10746
all 10747
spec 86 5 1368
spec 10748 1 10749
spec 84 10646 10750
subst 10744 10734 10728 10751 10742
subst 10731 10734 10732 10743 10752
subst 10731 10732 10648 10733 10753
* 17 4931
* 5 10755
* 112 9326
* 17 10757
= 10758 70
= 10757 1
* 4931 17
* 9326 1
* 5 444
= 10762 10763
spec 85 17 3576
spec 10764 17 10765
* 70 17
* 148 112
= 10768 1109
= 444 1109
spec 66 17 1368
spec 10770 1 10771
refl 10767
law 10773
subst 10769 70 4931 10772 10774
= 1 10768
spec 9574 1 9575
spec 10747 17 10777
subst 10776 10767 10755 10778 10774
subst 10760 10767 10761 10775 10779
subst 10760 10761 10727 10766 10780
refl 10756
law 10782
subst 10759 10755 10727 10781 10783
* 17 444
= 9662 10785
spec 10748 17 10749
spec 10786 4931 10787
subst 10726 10756 10728 10784 10788
subst 10726 10728 10648 10754 10789
refl 10723
law 10791
subst 10725 10717 10648 10790 10792
+ 1 10720
= 10721 10794
spec 53 9350 1368
refl 10718
law 10797
subst 10795 9635 9350 10796 10798
subst 10722 10723 10711 10793 10799
* 9328 372
+ 10719 9662
= 10801 10802
* 9352 8
* 9352 5
+ 10805 9571
= 10804 10806
all 10807
spec 74 9350 1368
spec 10808 51 10809
spec 10803 4931 10810
subst 10710 10718 10711 10800 10811
subst 10710 10711 10663 10716 10812
refl 10707
law 10814
subst 10709 10701 10663 10813 10815
+ 1 10704
= 10705 10817
= 10703 1
* 51 51
* 51 4931
+ 10820 10821
* 51 9326
+ 10820 10823
= 10824 1
+ 51 10821
+ 51 10823
= 10827 372
spec 56 4931 1368
refl 10826
law 10830
subst 10828 10821 4931 10829 10831
+ 1 10823
= 10824 10833
spec 56 51 1368
refl 10822
law 10836
subst 10834 10820 51 10835 10837
subst 10825 10826 10657 10832 10838
* 51 372
+ 10820 55
= 10840 10841
spec 10130 51 10131
spec 10842 4931 10843
subst 10819 10822 10657 10839 10844
refl 10702
law 10846
subst 10818 10700 10657 10845 10847
subst 10706 10707 10664 10816 10848
* 10659 1
+ 55 9662
= 10850 10851
spec 8875 9350 8876
spec 10852 10657 10853
subst 10662 10702 10664 10849 10854
subst 10662 10664 10651 10699 10855
* 10656 580
* 10659 10640
= 10858 10850
= 10640 1
+ 4931 51
+ 1 9326
= 10676 10862
spec 15 4931 1368
spec 10863 51 10864
s 4931
+ 9326 51
= 1 10867
= 10867 1
+ 4931 0
s 10870
+ 9326 0
s 10872
= 10873 193
add0 4931
law 10875
refl 10871
law 10877
subst 10874 10870 4931 10876 10878
addS 4931 0
law 10880
subst 10869 10871 10866 10879 10881
refl 10861
law 10883
subst 10868 10861 10866 10882 10884
= 10640 193
refl 580
law 10887
subst 10886 70 4931 10772 10888
subst 10860 10866 10861 10885 10889
subst 10860 10861 10657 10865 10890
refl 10857
law 10892
subst 10859 580 10657 10891 10893
* 1 10640
= 10653 10895
= 10652 1
+ 9350 51
spec 10714 51 10715
s 9350
+ 9328 51
= 1 10901
= 10901 1
+ 9350 0
s 10904
+ 9328 0
s 10906
= 10907 193
add0 9350
law 10909
refl 10905
law 10911
subst 10908 10904 9350 10910 10912
addS 9350 0
law 10914
subst 10903 10905 10900 10913 10915
refl 10898
law 10917
subst 10902 10898 10900 10916 10918
= 10652 193
spec 10770 5 10771
refl 585
law 10922
subst 10920 69 9350 10921 10923
subst 10897 10900 10898 10919 10924
subst 10897 10898 10656 10899 10925
refl 586
law 10927
subst 10896 585 10656 10926 10928
subst 10655 10857 10658 10894 10929
subst 10655 10658 10651 10856 10930
subst 10654 586 10651 10931 10928
+ 10650 51
+ 9326 9328
+ 10665 10934
+ 10935 51
= 10936 1
+ 51 10649
+ 10648 10938
+ 10665 372
+ 51 10674
= 10940 10941
* 17 9355
+ 10943 8
+ 10943 1
+ 5 10945
= 10944 10946
all 10947
spec 34 10648 1368
spec 10948 51 10949
spec 10942 10649 10950
+ 10649 51
+ 10648 10952
+ 10934 51
+ 10665 10954
= 10955 10674
= 10954 1
+ 4931 10656
+ 9326 372
= 10959 10691
spec 10683 51 10684
spec 10960 9350 10961
+ 4931 10898
+ 9326 10901
= 10964 10676
refl 10963
law 10966
subst 10965 10898 10656 10899 10967
+ 10934 1
+ 9326 10712
= 10969 10970
+ 5100 5
+ 10972 1
= 10973 10679
all 10974
spec 23 4931 1368
spec 10975 9350 10976
spec 10971 51 10977
subst 10957 10963 10958 10968 10978
subst 10957 10958 10938 10962 10979
refl 10953
law 10981
subst 10956 10952 10938 10980 10982
+ 10935 1
+ 10665 10969
= 10984 10985
+ 10943 5
+ 10987 1
= 10988 10944
all 10989
spec 23 10648 1368
spec 10990 10649 10991
spec 10986 51 10992
subst 10937 10953 10939 10983 10993
subst 10937 10939 10651 10951 10994
s 10650
= 1 10936
+ 10650 0
s 10998
+ 10935 0
s 11000
= 11001 193
add0 10650
law 11003
refl 10999
law 11005
subst 11002 10998 10650 11004 11006
addS 10650 0
law 11008
subst 10937 10999 10996 11007 11009
refl 10933
law 11011
subst 10997 10933 10996 11010 11012
= 10644 193
= 10643 1
* 1 9350
+ 11016 5
+ 1 11017
* 17 11018
* 5 9328
+ 11020 17
+ 5 11021
* 112 11022
= 11023 1
* 17 11017
+ 70 11025
* 112 11021
+ 148 11027
= 11028 1
+ 4931 11025
+ 9326 11027
= 11031 10676
= 11027 1
* 17 11016
+ 11034 69
* 112 11020
+ 11036 531
= 11037 1
+ 10648 69
+ 10665 531
= 11040 10674
refl 11039
law 11042
subst 11041 69 9350 10921 11043
+ 1 531
= 11037 11045
= 11036 1
* 17 9350
* 1 11048
* 5 10024
= 11050 59
= 10024 1
* 9350 17
spec 10786 17 10787
* 69 17
= 10030 1109
refl 11055
law 11057
subst 11056 69 9350 10921 11058
= 1 10030
* 531 1
* 112 70
= 11061 11062
spec 9574 5 9575
spec 11063 17 11064
subst 11060 11055 11048 11065 11058
subst 11052 11055 11053 11059 11066
subst 11052 11053 10647 11054 11067
refl 11049
law 11069
subst 11051 11048 10647 11068 11070
* 4931 9350
spec 10764 9350 10765
* 70 9350
* 148 9328
= 11075 9329
refl 11074
law 11077
subst 11076 70 4931 10772 11078
= 1 11075
spec 10747 9350 10777
subst 11080 11074 11034 11081 11078
subst 11047 11074 11072 11079 11082
subst 11047 11072 11049 11073 11083
subst 11047 11049 10648 11071 11084
refl 11035
law 11086
subst 11046 11034 10648 11085 11087
subst 11038 11039 10663 11044 11088
+ 11020 1
* 112 11090
+ 11036 444
= 11091 11092
spec 9544 11016 9545
spec 11093 5 11094
subst 11033 11035 10663 11089 11095
refl 11030
law 11097
subst 11032 11025 10663 11096 11098
+ 1 11027
= 11028 11100
refl 11026
law 11102
subst 11101 70 4931 10772 11103
subst 11029 11030 10669 11099 11104
spec 9544 1 9545
spec 8723 11017 11106
subst 11024 11026 10669 11105 11107
subst 11024 10669 10650 10686 11108
= 10643 444
= 10642 1
+ 11017 1
+ 11021 5
= 11113 1
+ 11016 13
+ 11020 8
+ 5 11090
= 11116 11117
* 17 9352
+ 11119 8
+ 11119 1
+ 5 11121
= 11120 11122
all 11123
spec 34 11016 1368
spec 11124 1 11125
spec 11118 5 11126
+ 11016 8
+ 11020 18
= 11129 11090
refl 11128
law 11131
subst 11130 8 13 8913 11132
+ 11021 1
+ 11020 25
= 11134 11135
+ 11119 5
+ 11137 1
= 11138 11120
all 11139
spec 23 11016 1368
spec 11140 5 11141
spec 11136 1 11142
subst 11114 11128 11115 11133 11143
subst 11114 11115 11018 11127 11144
= 10642 13
= 10641 1
* 5 10657
* 17 10660
= 11149 1
+ 5 11016
spec 8044 11016 8045
* 5 4931
+ 8707 11153
* 17 9326
+ 8710 11155
= 11156 1
+ 5 11153
+ 17 11155
= 11159 25
= 11155 1
* 64 17
spec 9644 17 9645
* 59 17
* 69 112
= 11165 1109
refl 11164
law 11167
subst 11166 59 64 10740 11168
= 1 11165
spec 84 17 10750
subst 11170 11164 11153 11171 11168
subst 11161 11164 11162 11169 11172
subst 11161 11162 11016 11163 11173
refl 11158
law 11175
subst 11160 11153 11016 11174 11176
+ 1 11155
= 11156 11178
refl 11154
law 11180
subst 11179 8707 5 3379 11181
subst 11157 11158 11151 11177 11182
spec 8739 4931 8740
subst 11150 11154 11151 11183 11184
subst 11150 11151 11017 11152 11185
= 10641 70
refl 581
law 11188
subst 11187 580 10657 10891 11189
subst 11147 11148 11017 11186 11190
refl 582
law 11192
subst 11146 581 11017 11191 11193
subst 11111 11112 11018 11145 11194
refl 583
law 11196
subst 11110 582 11018 11195 11197
subst 11015 11019 10650 11109 11198
refl 584
law 11200
subst 11014 583 10650 11199 11201
subst 10645 10996 10933 11013 11202
subst 10645 10933 10651 10995 11203
subst 10645 10651 586 10932 11204
gen 11205
gen 11206
gen 11207
mp 590 10639 11208
intro 11209
* 5351 5
* 5982 1
s 11212
= 11211 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
= 58 337
imp 11221 89
all 11222
spec 6760 193 1368
spec 430 1 1368
mp 430 11224 11225
= 113 127
imp 11227 89
all 11228
imp 11229 89
imp 807 186
imp 1938 11231
spec 1388 17 1389
spec 11232 112 11233
+ 193 5
= 11235 17
spec 599 5 1368
+ 6 17
= 11238 1
+ 51 13
+ 168 5
= 1 11241
= 11241 1
+ 3645 5
= 11244 1
+ 51 18
= 11246 372
refl 10161
law 11248
subst 11247 8 13 8913 11249
+ 3645 1
+ 51 25
= 11251 11252
spec 10695 5 10696
spec 11253 1 11254
subst 11245 10161 11240 11250 11255
= 11241 13
= 168 1
+ 5 51
spec 8044 51 8045
= 1 3673
= 3673 1
+ 5 0
s 11263
= 3681 193
add0 5
law 11266
refl 11264
law 11268
subst 11265 11263 5 11267 11269
addS 5 0
law 11271
subst 11262 11264 6 11270 11272
refl 11259
law 11274
subst 11261 11259 6 11273 11275
subst 11258 11259 8871 11260 11276
refl 7
law 11278
subst 11257 6 8871 11277 11279
subst 11243 10693 11240 11256 11280
subst 11242 7 11240 11281 11279
+ 372 5
spec 10695 1 10696
spec 10694 5 11284
= 11238 42
= 6 1
+ 1 51
spec 15 1 1368
spec 14 51 11289
= 1 11259
= 11259 1
+ 1 0
s 11293
= 11264 193
add0 1
law 11296
refl 11294
law 11298
subst 11295 11293 1 11297 11299
addS 1 0
law 11301
subst 11292 11294 193 11300 11302
refl 11288
law 11304
subst 11291 11288 193 11303 11305
subst 11287 11288 372 11290 11306
refl 11235
law 11308
subst 11286 193 372 11307 11309
subst 11239 11283 11240 11285 11310
subst 11239 11240 7 11282 11311
subst 11239 7 17 1368 11312
mp 11236 11237 11313
intro 11314
mp 601 11234 11315
mp 11230 11316 1368
mp 336 11226 11317
* 6914 5
s 10562
= 11319 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
* 5351 1
* 5350 5350
* 5350 11329
s 11330
= 11328 11331
imp 11332 89
all 11333
= 372 5350
imp 11335 89
all 11336
imp 11337 89
spec 529 558 1368
= 372 306
imp 11340 89
all 11341
imp 11342 89
imp 376 11343
imp 8232 11344
spec 442 168 1368
spec 11345 337 11346
mp 8228 11347 8263
mp 6807 11348 1368
mp 11338 11339 11349
* 736 843
s 11351
* 11352 5
s 10547
= 11353 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
* 305 17
* 305 6913
* 11362 11363
+ 11364 5
* 6914 11365
= 11366 11320
imp 11367 89
all 11368
imp 11369 89
* 303 5350
* 2976 11371
+ 11372 1
spec 11359 11373 1368
* 5351 11373
* 5982 11372
s 11376
= 11375 11377
spec 11368 11372 1368
= 11366 1
* 5351 11372
+ 11381 11328
* 6914 11364
+ 11383 11319
= 11384 1
+ 11381 11331
* 6913 6913
* 6913 11387
s 11388
+ 11383 11389
= 11390 1
* 690 11372
s 11392
+ 11381 11393
* 5920 11364
s 11395
+ 11383 11396
= 11397 1
+ 5351 690
* 11399 11372
s 11400
+ 6914 5920
* 11402 11364
s 11403
* 1 11364
s 11405
= 11404 11406
= 1 6011
= 6011 1
+ 303 168
* 11410 259
s 11411
+ 305 303
* 11413 696
s 11414
= 11415 1
+ 5350 690
s 11417
= 1 11402
+ 6914 1
+ 6913 1
s 11421
= 11420 11422
spec 11 5350 1368
spec 11423 690 11424
refl 11399
law 11426
subst 11419 11399 11418 11425 11427
= 11415 193
* 11413 1
+ 743 486
= 11430 11431
+ 736 5
* 11433 1
+ 7515 59
= 11434 11435
all 11436
spec 80 303 1368
spec 11437 168 11438
spec 11432 259 11439
refl 11412
law 11441
subst 11429 11411 11417 11440 11442
subst 11416 11418 11399 11428 11443
s 3468
= 6011 11445
+ 303 17
s 11447
= 1 11413
addS 303 17
law 11450
refl 11410
law 11452
subst 11449 11410 11448 11451 11453
= 736 193
+ 305 112
= 1 11456
refl 11447
law 11458
subst 11457 11447 127 1368 11459
refl 305
law 11461
subst 11455 127 11447 11460 11462
subst 8882 11448 11410 11454 11463
refl 5982
law 11465
subst 11446 305 11410 11464 11466
subst 11409 11412 11399 11444 11467
subst 11408 5982 11399 11468 11466
refl 11401
law 11470
subst 11407 11399 5982 11469 11471
+ 11381 11392
s 11473
+ 11383 11395
s 11475
= 11476 193
= 1 11403
* 11402 1
* 6914 1
* 5920 1
+ 11480 11481
= 11479 11482
+ 11352 5
* 11484 1
* 11352 1
+ 11486 59
= 11485 11487
all 11488
spec 80 5351 1368
spec 11489 690 11490
spec 11483 11372 11491
refl 11400
law 11493
subst 11478 11400 11473 11492 11494
refl 11474
law 11496
subst 11477 11473 11400 11495 11497
addS 11381 11392
law 11499
subst 11398 11474 11401 11498 11500
subst 11398 11401 11377 11472 11501
+ 11383 193
= 11390 11503
= 1 11395
= 11395 1
* 168 2976
* 259 11371
* 11507 11508
* 696 11363
* 1 11510
= 11511 11388
* 303 11362
= 1 11513
= 11513 1
* 168 5
* 303 11516
* 303 17
* 305 11518
= 11519 743
refl 11517
law 11521
subst 11520 11516 259 1368 11522
+ 11020 9326
+ 9350 11524
+ 5 11525
= 1 11519
= 11519 1
+ 5 9350
* 3647 11529
* 3703 9333
= 11531 1
+ 11529 11524
+ 9333 1
+ 17 10712
= 11534 11535
spec 8613 9350 8614
spec 11536 11524 11537
* 51 11529
* 112 11529
+ 11539 11540
* 51 9333
* 127 9333
+ 11542 11543
= 11544 1
+ 11529 11540
+ 9333 11543
= 11547 11534
= 11543 1
+ 9326 11020
+ 1 5100
= 10680 11551
spec 15 9326 1368
spec 11552 11020 11553
* 112 9350
+ 148 11555
* 127 9328
+ 146 11557
= 11558 1
+ 9326 11555
+ 5100 11557
= 11561 10680
= 11557 1
* 5 531
* 17 3286
= 11565 70
refl 11564
law 11567
subst 11566 531 9328 9731 11568
* 9326 17
* 5100 1
* 17 2820
= 11571 11572
spec 10748 112 10749
spec 11573 17 11574
* 148 17
* 146 112
= 11577 1109
refl 11576
law 11579
subst 11578 148 9326 10059 11580
= 1 11577
* 146 1
* 127 70
= 11583 11584
spec 3594 5 3595
spec 11585 17 11586
subst 11582 11576 11555 11587 11580
subst 11563 11576 11570 11581 11588
subst 11563 11570 11564 11575 11589
subst 11563 11564 11020 11569 11590
refl 11560
law 11592
subst 11562 11555 11020 11591 11593
+ 1 11557
= 11558 11595
refl 11556
law 11597
subst 11596 148 9326 10059 11598
subst 11559 11560 11550 11594 11599
* 127 25
+ 146 2820
= 11601 11602
* 337 8
+ 3590 2825
= 11604 11605
all 11606
spec 74 112 1368
spec 11607 5 11608
spec 11603 9350 11609
subst 11549 11556 11550 11600 11610
subst 11549 11550 11524 11554 11611
refl 11546
law 11613
subst 11548 11540 11524 11612 11614
+ 1 11543
= 11544 11616
= 11542 1
* 51 9350
+ 244 11619
+ 4408 10105
= 11621 1
+ 5 11619
+ 17 10105
= 11624 25
spec 56 9350 1368
refl 11623
law 11627
subst 11625 11619 9350 11626 11628
+ 1 10105
= 11621 11630
refl 11620
law 11632
subst 11631 244 5 10119 11633
subst 11622 11623 11529 11629 11634
spec 10126 9350 10132
subst 11618 11620 11529 11635 11636
refl 11541
law 11638
subst 11617 11539 11529 11637 11639
subst 11545 11546 11533 11615 11640
spec 10226 11529 10227
subst 11532 11541 11533 11641 11642
subst 11532 11533 11526 11538 11643
* 3647 11516
* 3703 11518
= 11646 10224
= 11518 1
* 3645 5
* 3647 17
= 11650 1
+ 244 69
+ 4408 531
= 11653 1
+ 5 69
+ 17 531
= 11656 25
refl 11655
law 11658
subst 11657 69 9350 10921 11659
= 11653 11045
refl 11652
law 11662
subst 11661 244 5 10119 11663
subst 11654 11655 11529 11660 11664
= 10206 10209
spec 8875 17 8876
spec 11666 5 11667
subst 11651 11652 11529 11665 11668
= 11518 4931
refl 11516
law 11671
subst 11670 168 3645 3693 11672
subst 11648 11649 11529 11669 11673
refl 11645
law 11675
subst 11647 11516 11529 11674 11676
* 1 11518
= 11519 11678
subst 11679 303 3647 9705 11522
subst 11528 11645 11530 11677 11680
subst 11528 11530 11526 11644 11681
subst 11527 11517 11526 11682 11522
+ 5 9326
* 3645 11684
+ 17 5100
* 3647 11686
= 11687 1
+ 9350 11020
+ 11684 11689
+ 9328 11119
+ 11686 11691
= 11692 1
+ 9326 11689
+ 5 11694
+ 5100 11691
+ 17 11696
= 11697 25
= 11696 1
+ 9350 11550
+ 5100 11119
+ 9328 11701
= 11702 10712
refl 11700
law 11704
subst 11703 11550 11524 11554 11705
+ 5100 10712
+ 9328 10680
= 11707 11708
+ 948 8
+ 948 1
+ 5 11711
= 11710 11712
all 11713
spec 34 9326 1368
spec 11714 9350 11715
spec 11709 11020 11716
subst 11699 11700 11525 11706 11717
refl 11695
law 11719
subst 11698 11694 11525 11718 11720
+ 11686 1
+ 17 10680
= 11722 11723
spec 8613 9326 8614
spec 11724 11689 11725
subst 11693 11695 11526 11721 11726
* 51 11684
* 17 11684
+ 11728 11729
* 51 11686
* 112 11686
+ 11731 11732
= 11733 1
+ 11684 11729
+ 11686 11732
= 11736 11722
= 11732 1
+ 69 11155
* 112 5100
+ 531 11740
= 11741 1
+ 9350 11155
+ 9328 11740
= 11744 10712
= 11740 1
* 9350 112
spec 10786 112 10787
* 531 127
= 11749 2737
refl 11165
law 11751
subst 11750 69 9350 10921 11752
= 1 11749
spec 11063 112 11064
subst 11754 11165 11155 11755 11752
subst 11746 11165 11747 11753 11756
subst 11746 11747 11020 11748 11757
refl 11743
law 11759
subst 11745 11155 11020 11758 11760
+ 1 11740
= 11741 11762
refl 11739
law 11764
subst 11763 69 9350 10921 11765
subst 11742 11743 11689 11761 11766
* 112 25
+ 531 444
= 11768 11769
spec 9544 5 9545
spec 11770 9326 11771
subst 11738 11739 11689 11767 11772
refl 11735
law 11774
subst 11737 11729 11689 11773 11775
+ 1 11732
= 11733 11777
= 11731 1
+ 244 10823
* 51 5100
+ 4408 11781
= 11782 1
+ 5 10823
+ 17 11781
= 11785 25
spec 56 9326 1368
refl 11784
law 11788
subst 11786 10823 9326 11787 11789
+ 1 11781
= 11782 11791
refl 11780
law 11793
subst 11792 244 5 10119 11794
subst 11783 11784 11684 11790 11795
spec 10126 9326 10132
subst 11779 11780 11684 11796 11797
refl 11730
law 11799
subst 11778 11728 11684 11798 11800
subst 11734 11735 11690 11776 11801
spec 11666 11684 11667
subst 11688 11730 11690 11802 11803
subst 11688 11690 11526 11727 11804
* 3645 2976
* 3647 11362
= 11807 10206
= 11362 1
* 3647 5
* 3703 17
= 11811 1
+ 244 148
+ 4408 146
= 11814 1
+ 5 148
+ 17 146
= 11817 25
refl 11816
law 11819
subst 11818 148 9326 10059 11820
+ 1 146
= 11814 11822
refl 11813
law 11824
subst 11823 244 5 10119 11825
subst 11815 11816 11684 11821 11826
spec 10226 5 10227
subst 11812 11813 11684 11827 11828
= 11362 4931
refl 2976
law 11831
subst 11830 303 3647 9705 11832
subst 11809 11810 11684 11829 11833
refl 11806
law 11835
subst 11808 2976 11684 11834 11836
* 1 11362
= 11513 11838
refl 11507
law 11840
subst 11839 168 3645 3693 11841
subst 11515 11806 11685 11837 11842
subst 11515 11685 11526 11805 11843
subst 11515 11526 11517 11683 11844
subst 11515 11517 5350 11523 11845
subst 11514 11507 5350 11846 11841
* 6913 1
= 11848 11388
= 1 11510
= 11510 1
* 259 303
* 11852 5350
* 696 305
* 11854 6913
* 1 6913
= 11855 11856
* 696 1
= 11858 3468
spec 66 259 1368
spec 11859 303 11860
refl 11853
law 11862
subst 11857 11852 5350 11861 11863
= 1 11855
* 11854 1
* 696 743
= 11866 11867
* 843 5
* 11869 1
* 843 59
= 11870 11871
all 11872
spec 86 259 1368
spec 11873 303 11874
spec 11868 5350 11875
subst 11865 11853 11508 11876 11863
subst 11851 11853 11329 11864 11877
refl 11508
law 11879
subst 11850 11508 11329 11878 11880
refl 11330
law 11882
subst 11849 11329 11508 11881 11883
subst 11512 5350 11507 11847 11884
* 11362 1
* 5920 11886
* 11513 11858
= 11887 11888
* 5966 59
* 843 1
* 306 11891
= 11890 11892
all 11893
* 4322 59
* 1082 70
= 11895 11896
all 11897
all 11898
spec 537 168 1368
spec 11899 259 11900
spec 11894 2976 11901
spec 11889 11371 11902
subst 11506 11509 11330 11885 11903
refl 11392
law 11905
subst 11505 11392 11330 11904 11906
refl 11386
law 11908
subst 11504 11330 11392 11907 11909
subst 11391 11394 11377 11502 11910
+ 11383 1
= 11384 11912
refl 11382
law 11914
subst 11913 11328 11331 1368 11915
subst 11385 11386 11377 11911 11916
+ 11364 1
* 6914 11918
+ 11383 11480
= 11919 11920
* 11352 8
+ 11353 11486
= 11922 11923
all 11924
spec 74 5351 1368
spec 11925 11372 11926
spec 11921 1 11927
subst 11380 11382 11377 11917 11928
mp 11378 11379 11929
intro 11930
mp 11370 11374 11931
intro 11932
mp 11361 1368 11933
intro 11934
gen 11935
mp 11334 11350 11936
intro 11937
dne 11938
mp 11327 1368 11939
intro 11940
gen 11941
mp 11223 11318 11942
intro 11943
dne 11944
mp 11220 1368 11945
intro 11946
gen 11947
mp 218 1368 11948
intro 11949
dne 11950
intro 11951
intro 11952
intro 11953
intro 11954
gen 11955
gen 11956
gen 11957
gen 11958
mp 579 11210 11959
intro 11960
* 3286 69
= 11962 1
* 112 83
* 112 69
* 127 11965
= 11966 1
* 112 9643
* 146 148
= 1 11969
spec 11585 70 11586
refl 533
law 11972
subst 11970 533 11968 11971 11973
= 11966 2820
= 11965 1
* 17 148
= 1 11977
= 11977 1
= 11977 70
refl 9643
law 11981
subst 11980 70 4931 10772 11982
subst 11979 11153 11016 11174 11983
subst 11978 9643 11016 11984 11982
* 17 64
= 11555 1
* 1 69
= 11564 59
refl 11988
law 11990
subst 11989 69 9350 10921 11991
* 4931 5
spec 10764 5 10765
* 70 5
= 11576 4931
refl 11995
law 11997
subst 11996 70 4931 10772 11998
= 1 11576
spec 10747 5 10777
subst 12000 11995 11986 12001 11998
subst 11987 11995 11993 11999 12002
subst 11987 11993 11988 11994 12003
subst 11987 11988 11016 11992 12004
= 11965 444
refl 83
law 12007
subst 12006 59 64 10740 12008
subst 11976 11986 11016 12005 12009
subst 11976 11016 9643 11985 12010
refl 11964
law 12012
subst 11975 83 9643 12011 12013
subst 11967 11968 533 11974 12014
spec 10039 59 10040
subst 11963 11964 533 12015 12016
gen 12017
gen 12018
gen 12019
gen 12020
mp 538 11961 12021
intro 12022
spec 520 1 1368
mp 376 12024 1368
* 168 1
* 17 10646
s 12027
= 12026 12028
imp 12029 89
all 12030
imp 12031 89
s 59
* 6 12033
= 12034 524
spec 12030 12033 1368
s 64
* 193 12037
* 1 1
* 1 12039
s 12040
= 12038 12041
subst 2774 5 193 1368 2782
* 6 5
s 12044
* 5597 12045
= 12046 1
+ 12039 12040
+ 12039 12048
+ 12039 12049
+ 1 12050
+ 1 12051
+ 1 12052
+ 51 12053
+ 51 12054
* 193 193
* 193 12056
s 12057
* 6 6
* 6 12059
s 12060
= 1 12061
= 12061 1
+ 12054 51
+ 522 523
+ 522 12065
+ 522 12066
+ 5 12067
+ 5 12068
+ 5 12069
+ 51 12070
+ 12071 51
= 12072 1
+ 12053 51
+ 51 12074
+ 12070 51
+ 51 12076
= 12077 372
= 12076 1
+ 51 12052
+ 1 12080
spec 10162 12052 10164
+ 12052 51
+ 1 12083
+ 12069 51
+ 5 12085
= 12086 8
= 12085 1
+ 51 12051
+ 1 12089
spec 10162 12051 10164
+ 12051 51
+ 1 12092
+ 12068 51
+ 5 12094
= 12095 8
= 12094 1
+ 51 12050
+ 1 12098
spec 10162 12050 10164
+ 12050 51
+ 1 12101
+ 12067 51
+ 5 12103
= 12104 8
= 12103 1
+ 51 12049
+ 12039 12107
+ 522 372
+ 522 1
+ 51 12110
= 12109 12111
+ 10646 8
+ 10646 1
+ 5 12114
= 12113 12115
all 12116
spec 34 12039 1368
spec 12117 51 12118
spec 12112 12049 12119
+ 12049 51
+ 12039 12121
+ 12066 51
+ 522 12123
= 12124 12110
= 12123 1
+ 51 12048
+ 12039 12127
spec 12112 12048 12119
+ 12048 51
+ 12039 12130
+ 12065 51
+ 522 12132
= 12133 12110
= 12132 1
+ 51 12040
+ 12039 12136
spec 12112 12040 12119
+ 12040 51
+ 12039 12139
+ 523 51
+ 522 12141
= 12142 12110
+ 523 1
+ 1 523
= 12144 12145
spec 15 12040 1368
spec 12146 51 12147
refl 12140
law 12149
subst 12143 12139 12136 12148 12150
+ 12065 1
+ 522 12144
= 12152 12153
+ 10646 5
+ 12155 1
= 12156 12113
all 12157
spec 23 12039 1368
spec 12158 12040 12159
spec 12154 51 12160
subst 12135 12140 12137 12151 12161
subst 12135 12137 12127 12138 12162
refl 12131
law 12164
subst 12134 12130 12127 12163 12165
+ 12066 1
+ 522 12152
= 12167 12168
spec 12158 12048 12159
spec 12169 51 12170
subst 12126 12131 12128 12166 12171
subst 12126 12128 12107 12129 12172
refl 12122
law 12174
subst 12125 12121 12107 12173 12175
+ 12067 1
+ 522 12167
= 12177 12178
spec 12158 12049 12159
spec 12179 51 12180
subst 12106 12122 12108 12176 12181
subst 12106 12108 12098 12120 12182
refl 12102
law 12184
subst 12105 12101 12098 12183 12185
+ 12068 1
+ 5 12177
= 12187 12188
spec 22 12050 8656
spec 12189 51 12190
subst 12097 12102 12099 12186 12191
subst 12097 12099 12089 12100 12192
refl 12093
law 12194
subst 12096 12092 12089 12193 12195
+ 12069 1
+ 5 12187
= 12197 12198
spec 22 12051 8656
spec 12199 51 12200
subst 12088 12093 12090 12196 12201
subst 12088 12090 12080 12091 12202
refl 12084
law 12204
subst 12087 12083 12080 12203 12205
+ 12070 1
+ 5 12197
= 12207 12208
spec 22 12052 8656
spec 12209 51 12210
subst 12079 12084 12081 12206 12211
subst 12079 12081 12054 12082 12212
refl 12075
law 12214
subst 12078 12074 12054 12213 12215
+ 12071 1
+ 51 12207
= 12217 12218
spec 10695 12053 10696
spec 12219 51 12220
subst 12073 12075 12055 12216 12221
s 12054
= 1 12072
+ 12054 0
s 12225
+ 12071 0
s 12227
= 12228 193
add0 12054
law 12230
refl 12226
law 12232
subst 12229 12225 12054 12231 12233
addS 12054 0
law 12235
subst 12073 12226 12223 12234 12236
refl 12064
law 12238
subst 12224 12064 12223 12237 12239
= 12061 193
= 12060 1
+ 1 12039
+ 1 12243
+ 51 12244
* 372 12245
+ 5 522
+ 5 12247
+ 51 12248
* 8871 12249
= 12250 1
+ 1 12049
+ 12245 12252
+ 5 12066
+ 12249 12254
= 12255 1
+ 12244 12252
+ 51 12257
+ 12248 12254
+ 51 12259
= 12260 372
= 12259 1
+ 12243 12252
+ 1 12263
+ 12247 12254
+ 5 12265
= 12266 8
= 12265 1
+ 12039 12252
+ 1 12269
+ 522 12254
+ 5 12271
= 12272 8
+ 522 8
+ 5 12110
= 12274 12275
spec 12117 1 12118
spec 12276 12049 12277
refl 12270
law 12279
subst 12273 12269 12051 12278 12280
+ 12247 1
= 12282 12275
spec 22 12039 8656
spec 12283 12252 12284
subst 12268 12270 12052 12281 12285
refl 12264
law 12287
subst 12267 12263 12052 12286 12288
+ 12248 1
+ 5 12282
= 12290 12291
spec 22 12243 8656
spec 12292 12252 12293
subst 12262 12264 12053 12289 12294
refl 12258
law 12296
subst 12261 12257 12053 12295 12297
+ 12249 1
+ 51 12290
= 12299 12300
spec 10695 12244 10696
spec 12301 12252 12302
subst 12256 12258 12054 12298 12303
* 51 12245
* 1 12245
+ 12305 12306
* 51 12249
* 5 12249
+ 12308 12309
= 12310 1
+ 12245 12306
+ 12249 12309
= 12313 12299
= 12309 1
* 1 12244
+ 52 12316
* 5 12248
+ 8707 12318
= 12319 1
+ 1 12316
+ 5 12318
= 12322 8
= 12318 1
* 1 12243
+ 12039 12325
* 5 12247
+ 522 12327
= 12328 12110
* 5 8
+ 522 59
= 12330 12331
spec 73 1 8760
spec 12332 12039 12333
refl 12326
law 12335
subst 12329 12325 12048 12334 12336
spec 12332 12243 12333
subst 12324 12326 12049 12337 12338
refl 12321
law 12340
subst 12323 12316 12049 12339 12341
+ 1 12318
= 12319 12343
refl 12317
law 12345
subst 12344 52 1 8768 12346
subst 12320 12321 12252 12342 12347
spec 8775 12244 8776
subst 12315 12317 12252 12348 12349
refl 12312
law 12351
subst 12314 12306 12252 12350 12352
+ 1 12309
= 12310 12354
= 12308 1
* 51 12244
+ 10820 12357
* 51 12248
+ 10820 12359
= 12360 1
+ 51 12357
+ 51 12359
= 12363 372
= 12359 1
* 51 12243
+ 55 12366
* 51 12247
+ 244 12368
= 12369 1
+ 1 12366
+ 5 12368
= 12372 8
= 12368 1
* 51 12039
+ 55 12375
* 51 522
+ 244 12377
= 12378 1
+ 1 12375
+ 5 12377
= 12381 8
spec 56 12039 1368
refl 12380
law 12384
subst 12382 12375 12039 12383 12385
+ 1 12377
= 12378 12387
refl 12376
law 12389
subst 12388 55 1 9257 12390
subst 12379 12380 12243 12386 12391
spec 10130 1 10131
spec 10129 12039 12393
subst 12374 12376 12243 12392 12394
refl 12371
law 12396
subst 12373 12366 12243 12395 12397
+ 1 12368
= 12369 12399
refl 12367
law 12401
subst 12400 55 1 9257 12402
subst 12370 12371 12244 12398 12403
spec 10129 12243 12393
subst 12365 12367 12244 12404 12405
refl 12362
law 12407
subst 12364 12357 12244 12406 12408
+ 1 12359
= 12360 12410
refl 12358
law 12412
subst 12411 10820 51 10835 12413
subst 12361 12362 12245 12409 12414
spec 10842 12244 10843
subst 12356 12358 12245 12415 12416
refl 12307
law 12418
subst 12355 12305 12245 12417 12419
subst 12311 12312 12253 12353 12420
spec 8875 1 8876
spec 8874 12245 12422
subst 12251 12307 12253 12421 12423
subst 12251 12253 12054 12304 12424
* 372 12056
* 8871 12059
= 12427 8872
= 12059 1
* 372 372
* 8871 8871
= 12431 1
+ 372 12243
spec 10694 12243 11284
* 1 372
+ 10840 12435
* 51 8871
* 5 8871
+ 12437 12438
= 12439 1
+ 372 12435
+ 8871 12438
= 12442 10693
= 12438 1
+ 52 12039
+ 8707 522
+ 1 522
= 12446 12447
refl 12445
law 12449
subst 12448 52 1 8768 12450
spec 8775 1 8776
subst 12444 12445 12243 12451 12452
refl 12441
law 12454
subst 12443 12435 12243 12453 12455
+ 1 12438
= 12439 12457
= 12437 1
+ 10820 244
= 12460 1
+ 51 55
+ 51 244
= 12463 372
refl 12462
law 12465
subst 12464 55 1 9257 12466
+ 1 244
= 12460 12468
refl 10841
law 12470
subst 12469 10820 51 10835 12471
subst 12461 12462 372 12467 12472
spec 10842 1 10843
subst 12459 10841 372 12473 12474
refl 12436
law 12476
subst 12458 10840 372 12475 12477
subst 12440 12441 12433 12456 12478
spec 8874 372 12422
subst 12432 12436 12433 12479 12480
subst 12432 12433 12245 12434 12481
* 372 193
* 8871 6
= 12484 8872
refl 12483
law 12486
subst 12485 193 372 11307 12487
* 1 6
= 12059 12489
refl 12056
law 12491
subst 12490 193 372 11307 12492
subst 12429 12483 12430 12488 12493
subst 12429 12430 12245 12482 12494
refl 12426
law 12496
subst 12428 12056 12245 12495 12497
* 1 12059
= 12060 12499
refl 12057
law 12501
subst 12500 193 372 11307 12502
subst 12242 12426 12246 12498 12503
subst 12242 12246 12054 12425 12504
refl 12058
law 12506
subst 12241 12057 12054 12505 12507
subst 12063 12223 12064 12240 12508
subst 12063 12064 12055 12222 12509
subst 12062 12058 12055 12510 12507
+ 51 372
+ 51 12243
* 12512 12513
+ 51 8871
+ 51 12247
* 12515 12516
= 12517 1
+ 1 12252
+ 51 12519
+ 12513 12520
+ 5 12254
+ 51 12522
+ 12516 12523
= 12524 1
+ 12243 12520
+ 51 12526
+ 12247 12523
+ 51 12528
= 12529 372
= 12528 1
+ 12039 12520
+ 1 12532
+ 522 12523
+ 5 12534
= 12535 8
= 12534 1
+ 12039 12519
+ 51 12538
+ 522 12522
+ 51 12540
= 12541 372
= 12540 1
spec 12276 12252 12277
subst 12543 12270 12052 12281 12544
refl 12539
law 12546
subst 12542 12538 12052 12545 12547
spec 12112 12519 12119
subst 12537 12539 12080 12548 12549
refl 12533
law 12551
subst 12536 12532 12080 12550 12552
spec 12283 12520 12284
subst 12531 12533 12081 12553 12554
subst 12531 12081 12054 12082 12555
refl 12527
law 12557
subst 12530 12526 12054 12556 12558
+ 12516 1
+ 51 12282
= 12560 12561
spec 10695 12243 10696
spec 12562 12520 12563
subst 12525 12527 12055 12559 12564
* 51 12513
* 372 12513
+ 12566 12567
* 51 12516
* 8871 12516
+ 12569 12570
= 12571 1
+ 12513 12567
+ 12516 12570
= 12574 12560
= 12570 1
+ 1 12048
+ 12513 12577
+ 5 12065
+ 12516 12579
= 12580 1
+ 12243 12577
+ 51 12582
+ 12247 12579
+ 51 12584
= 12585 372
= 12584 1
+ 12039 12577
+ 1 12588
+ 522 12579
+ 5 12590
= 12591 8
spec 12276 12048 12277
refl 12589
law 12594
subst 12592 12588 12252 12593 12595
spec 12283 12577 12284
subst 12587 12589 12519 12596 12597
refl 12583
law 12599
subst 12586 12582 12519 12598 12600
spec 12562 12577 12563
subst 12581 12583 12520 12601 12602
* 1 12513
+ 12566 12604
* 5 12516
+ 12569 12606
= 12607 1
+ 12513 12604
+ 12516 12606
= 12610 12560
= 12606 1
+ 52 12325
+ 8707 12327
= 12614 1
+ 1 12325
+ 5 12327
= 12617 8
refl 12616
law 12619
subst 12618 12325 12048 12334 12620
+ 1 12327
= 12614 12622
refl 12613
law 12624
subst 12623 52 1 8768 12625
subst 12615 12616 12577 12621 12626
spec 8775 12243 8776
subst 12612 12613 12577 12627 12628
refl 12609
law 12630
subst 12611 12604 12577 12629 12631
+ 1 12606
= 12607 12633
= 12569 1
+ 10820 12366
+ 10820 12368
= 12637 1
+ 51 12366
+ 51 12368
= 12640 372
refl 12639
law 12642
subst 12641 12366 12243 12395 12643
= 12637 12399
refl 12636
law 12646
subst 12645 10820 51 10835 12647
subst 12638 12639 12513 12644 12648
spec 10842 12243 10843
subst 12635 12636 12513 12649 12650
refl 12605
law 12652
subst 12634 12566 12513 12651 12653
subst 12608 12609 12578 12632 12654
spec 8874 12513 12422
subst 12576 12605 12578 12655 12656
subst 12576 12578 12520 12603 12657
refl 12573
law 12659
subst 12575 12567 12520 12658 12660
+ 1 12570
= 12571 12662
refl 12568
law 12664
subst 12663 12566 12513 12651 12665
subst 12572 12573 12521 12661 12666
* 12515 1
+ 55 8872
= 12668 12669
spec 8875 372 8876
spec 12670 12513 12671
subst 12518 12568 12521 12667 12672
subst 12518 12521 12055 12565 12673
* 193 1
s 12675
* 12512 12676
* 12515 12045
= 12678 12668
= 12045 1
+ 12243 51
+ 12247 51
= 12682 1
+ 51 12039
+ 1 12684
spec 10162 12039 10164
+ 12039 51
+ 1 12687
+ 522 51
+ 5 12689
= 12690 8
= 12110 12447
spec 15 12039 1368
spec 12692 51 12693
refl 12688
law 12695
subst 12691 12687 12684 12694 12696
spec 12283 51 12284
subst 12683 12688 12685 12697 12698
subst 12683 12685 12513 12686 12699
s 12243
= 1 12682
+ 12243 0
s 12703
+ 12247 0
s 12705
= 12706 193
add0 12243
law 12708
refl 12704
law 12710
subst 12707 12703 12243 12709 12711
addS 12243 0
law 12713
subst 12683 12704 12701 12712 12714
refl 12681
law 12716
subst 12702 12681 12701 12715 12717
= 12045 193
= 12044 1
* 372 1
* 8871 5
= 12722 1
+ 55 12039
+ 244 522
= 12725 12447
refl 12724
law 12727
subst 12726 55 1 9257 12728
spec 8874 1 12422
subst 12723 12724 12243 12729 12730
= 12044 64
refl 12675
law 12733
subst 12732 193 372 11307 12734
subst 12720 12721 12243 12731 12735
refl 12676
law 12737
subst 12719 12675 12243 12736 12738
subst 12680 12701 12681 12718 12739
subst 12680 12681 12513 12700 12740
refl 12677
law 12742
subst 12679 12676 12513 12741 12743
* 1 12045
= 12046 12745
s 193
= 5597 1
+ 372 51
+ 8871 51
= 12750 1
+ 51 11288
+ 51 11259
= 12753 372
refl 12752
law 12755
subst 12754 11288 372 11290 12756
spec 10694 51 11284
subst 12751 12752 12512 12757 12758
s 372
= 1 12750
+ 372 0
s 12762
+ 8871 0
s 12764
= 12765 193
add0 372
law 12767
refl 12763
law 12769
subst 12766 12762 372 12768 12770
addS 372 0
law 12772
subst 12751 12763 12760 12771 12773
refl 12749
law 12775
subst 12761 12749 12760 12774 12776
= 5597 193
refl 12747
law 12779
subst 12778 193 372 11307 12780
subst 12748 12760 12749 12777 12781
subst 12748 12749 12512 12759 12782
* 12747 12676
refl 12784
law 12785
subst 12746 12747 12512 12783 12786
subst 12047 12677 12514 12744 12787
subst 12047 12514 12055 12674 12788
subst 12047 12055 12058 12511 12789
subst 12042 193 5 12043 12790
mp 12035 12036 12791
intro 12792
mp 12032 1368 12793
intro 12794
gen 12795
mp 196 12025 12796
intro 12797
dne 12798
intro 12799
gen 12800
mp 530 12023 12801
intro 12802
spec 198 1 1368
mp 376 2643 1368
mp 2639 12805 2653
intro 12806
mp 192 12804 12807
intro 12808
gen 12809
mp 521 12803 12810
intro 12811
imp 508 89
all 12813
= 7307 17
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 788 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
* 193 5
spec 498 12825 1368
spec 12824 17 12826
imp 796 89
all 12828
imp 12829 89
spec 12828 1 1368
imp 7314 796
* 559 1
+ 12833 5
= 12834 259
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 5065 12839
imp 12840 89
imp 12841 5074
all 12842
= 501 696
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 269 12848
imp 12849 89
= 696 271
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 269 12855
imp 12856 89
imp 12850 12857
all 12858
all 12859
spec 512 112 1368
spec 12860 17 12861
spec 12843 5 12862
spec 12832 1 12863
mp 508 12864 1368
mp 278 12831 12865
intro 12866
mp 12830 1368 12867
intro 12868
gen 12869
mp 12814 12827 12870
intro 12871
dne 12872
gen 12873
gen 12874
gen 12875
mp 519 12812 12876
intro 12877
mp 507 1368 7453
intro 12879
dne 12880
mp 269 1368 12881
mp 505 1368 1368
intro 12883
intro 12884
mp 507 1368 12885
intro 12886
dne 12887
spec 642 1 1368
= 337 1
= 1 7466
subst 12891 501 127 1368 7477
subst 12890 501 271 7478 12892
mp 272 12889 12893
intro 12894
mp 644 1368 12895
intro 12896
gen 12897
mp 504 12888 12898
intro 12899
dne 12900
mp 275 12882 12901
intro 12902
intro 12903
gen 12904
gen 12905
gen 12906
gen 12907
mp 513 12878 12908
intro 12909
= 487 168
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 485 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 497 12920
all 12921
= 7 168
imp 12923 89
all 12924
imp 12925 89
+ 12026 5
= 12927 0
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
ind 497
+ 58 0
= 12939 0
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 430 12944
imp 12945 89
spec 12935 0 1368
mp 430 1368 11225
* 193 0
+ 12949 0
= 12950 0
spec 12941 0 1368
* 6 0
+ 12953 0
= 12954 1
mul0 193
law 12956
add0 12949
law 12958
subst 12955 12949 0 12957 12959
mp 12951 12952 12960
intro 12961
mp 12943 12948 12962
intro 12963
mp 12946 12947 12964
intro 12965
mp 12937 12938 12966
+ 743 5
= 12968 303
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 10321 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
mp 491 1368 1368
intro 12979
intro 12980
mp 493 1368 12981
intro 12982
dne 12983
+ 7515 5
= 12985 305
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 10408 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
= 6 303
imp 12996 89
= 5289 305
imp 12998 89
all 12999
imp 13000 89
+ 743 168
= 13002 303
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 13001 13007
imp 13008 89
spec 12993 6 1368
imp 11258 89
= 5294 5
imp 13012 89
all 13013
imp 13014 89
imp 13011 13015
imp 1385 13016
spec 210 6 1368
spec 13017 303 13018
mp 6632 13019 1368
mp 12997 13020 1368
mp 13001 1368 13021
+ 486 6
= 13023 168
spec 13004 1 1368
+ 306 168
= 13026 1
s 487
s 7499
= 13029 193
refl 13028
law 13031
subst 13030 487 17 1368 13032
addS 486 5
law 13034
subst 13027 13028 168 13033 13035
mp 13024 13025 13036
intro 13037
mp 13006 13022 13038
intro 13039
mp 13009 13010 13040
intro 13041
mp 12995 1368 13042
intro 13043
+ 743 0
= 13045 303
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 8232 13050
imp 13051 89
spec 12993 0 1368
spec 430 112 1368
mp 8232 1368 13054
* 303 193
+ 13056 0
= 13057 168
spec 13047 193 1368
+ 7942 0
= 13060 1
+ 486 303
= 7783 1
+ 64 1
+ 64 168
= 13064 13065
= 1 305
subst 2243 6 303 1368 2245
refl 303
law 13069
subst 13067 303 6 13068 13070
+ 58 6
refl 13072
law 13073
subst 13066 6 303 13071 13074
subst 13063 13023 168 13036 13075
mulS 303 1
law 13077
add0 13056
law 13079
subst 13061 13056 13062 13078 13080
subst 13061 13062 168 13076 13081
mp 13058 13059 13082
intro 13083
mp 13049 13055 13084
intro 13085
mp 13052 13053 13086
intro 13087
mp 12995 1368 13088
intro 13089
mp 12997 13044 13090
intro 13091
dne 13092
mp 12995 1368 13093
intro 13094
gen 13095
mp 490 12984 13096
intro 13097
dne 13098
intro 13099
mp 493 1368 7673
intro 13101
dne 13102
mp 485 13100 13103
mp 12978 1368 13104
intro 13105
gen 13106
mp 496 1368 13107
intro 13108
dne 13109
intro 13110
gen 13111
mp 12922 12967 13112
gen 13113
mp 499 12910 13114
intro 13115
= 8 303
imp 13117 89
all 13118
imp 13119 89
imp 13120 467
imp 376 13121
all 13122
imp 13123 471
imp 13124 89
imp 13125 89
imp 376 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 479 13131
all 13132
= 8 0
imp 13134 89
all 13135
imp 13136 89
imp 13137 467
imp 376 13138
all 13139
imp 13140 200
imp 13141 89
imp 13142 89
imp 376 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
ind 479
= 59 168
imp 13150 89
all 13151
imp 13152 89
imp 13137 13153
imp 376 13154
all 13155
imp 102 89
imp 13156 13157
imp 13158 89
imp 13159 89
imp 430 13160
imp 13161 89
spec 13146 193 1368
= 372 0
imp 13164 89
all 13165
imp 13166 89
spec 181 0 1368
spec 2231 1 2232
spec 2230 0 13169
mp 376 13170 1368
mp 13137 13171 1368
mp 13167 13168 13172
intro 13173
dne 13174
intro 13175
intro 13176
gen 13177
mp 13156 1368 13178
mp 102 13179 7289
intro 13180
mp 13159 12948 13181
intro 13182
mp 13162 13163 13183
intro 13184
mp 13148 13149 13185
= 8 305
imp 13187 89
all 13188
imp 13189 89
imp 13190 467
imp 376 13191
all 13192
imp 13193 1366
imp 13194 89
imp 13195 89
imp 376 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
* 5 168
= 372 13202
imp 13203 89
all 13204
imp 13205 89
* 17 303
= 59 13207
imp 13208 89
all 13209
imp 13210 89
imp 13120 13211
imp 376 13212
all 13213
= 113 13202
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13214 13219
imp 13220 89
imp 13221 89
imp 13206 13222
imp 13223 89
spec 13199 12489 1368
= 372 168
imp 13226 89
all 13227
imp 13228 89
spec 441 6 2784
mp 376 13230 1368
spec 430 5 1368
mp 13229 13231 13232
mp 13206 1368 13233
imp 2243 89
= 70 112
imp 13236 89
all 13237
imp 13238 89
= 70 148
imp 13240 89
all 13241
imp 13242 89
imp 13239 13243
spec 455 1 1368
spec 454 5 13245
spec 13244 168 13246
imp 546 594
imp 376 13248
spec 13249 1 1368
mp 376 13250 1368
spec 457 17 10528
spec 209 168 10526
mp 13120 13253 1368
mp 13235 13254 1368
mp 485 13252 13255
mp 463 13251 13256
mp 467 13247 13257
mp 13211 1368 13258
intro 13259
= 64 13202
spec 13209 5 1368
= 4931 13207
subst 2650 1 168 1368 2652
* 1 303
= 486 13265
spec 66 168 1368
spec 13266 5 13267
subst 13263 168 1 13264 13268
mp 13261 13262 13269
intro 13270
mp 13211 1368 13271
intro 13272
mp 13235 13260 13273
intro 13274
dne 13275
intro 13276
intro 13277
gen 13278
mp 13214 1368 13279
= 8 13202
imp 13281 89
all 13282
imp 13283 89
spec 6425 1 6426
spec 8181 12489 13285
mp 121 13286 1368
spec 382 1 1368
spec 381 6 13288
mp 13229 13289 13232
mp 13284 13287 13290
mp 13218 13280 13291
intro 13292
mp 13221 13234 13293
intro 13294
mp 13224 13225 13295
intro 13296
intro 13297
mp 121 1368 1368
intro 13299
intro 13300
mp 472 1368 13301
intro 13302
dne 13303
mp 121 13298 13304
intro 13305
mp 470 1368 1368
intro 13307
intro 13308
mp 472 1368 13309
intro 13310
dne 13311
mp 470 13306 13312
intro 13313
mp 473 1368 1368
intro 13315
intro 13316
mp 475 1368 13317
intro 13318
dne 13319
mp 473 13314 13320
intro 13321
mp 475 1368 6593
intro 13323
dne 13324
mp 376 13322 13325
intro 13326
mp 476 13327 1368
mp 13201 1368 13328
intro 13329
gen 13330
mp 478 1368 13331
intro 13332
dne 13333
intro 13334
gen 13335
mp 13133 13186 13336
gen 13337
mp 481 13116 13338
intro 13339
+ 3673 1
= 13341 11259
imp 13342 89
all 13343
imp 13344 89
= 3728 18
imp 13346 89
all 13347
imp 13348 89
imp 13349 8179
all 13350
spec 166 5 1368
spec 13351 1 13352
spec 164 51 13353
= 169 11259
imp 13355 89
all 13356
imp 13357 89
= 13341 168
imp 13359 89
all 13360
imp 13361 89
+ 3678 1
= 13363 303
imp 13364 89
all 13365
imp 13366 89
= 13363 5
imp 13368 89
all 13369
imp 13370 89
imp 1385 13371
imp 13367 13372
+ 3715 1
= 13374 17
imp 13375 89
all 13376
imp 13377 89
= 13374 5
imp 13379 89
all 13380
imp 13381 89
imp 108 13382
imp 13378 13383
all 13384
spec 125 11259 1368
spec 13385 6 13386
spec 13373 11288 13387
= 11259 6
imp 11262 13371
spec 110 11259 1368
spec 13390 6 13391
subst 2243 6 8871 11277 2245
subst 11262 8871 6 13393 11260
mp 13389 13392 13394
mp 13362 13388 13395
= 7 11259
imp 13397 89
all 13398
imp 13399 89
= 304 168
imp 13401 89
all 13402
imp 13403 89
imp 186 1385
imp 13404 13405
spec 4524 193 4525
spec 13406 11288 13407
mp 173 13408 1368
= 193 11288
imp 11287 186
spec 110 193 1368
spec 13411 11288 13412
subst 11291 11288 372 11290 11305
subst 11287 372 11288 13414 11307
mp 13410 13413 13415
mp 13400 13409 13416
mp 13358 13396 13417
mp 13345 13354 13418
intro 13419
gen 13420
gen 13421
mp 459 13340 13422
intro 13423
= 2820 531
imp 13425 89
all 13426
imp 13427 89
* 112 64
= 13429 69
spec 13426 64 1368
* 127 9350
= 13432 1
* 444 5
* 2909 17
= 13435 4931
refl 13434
law 13437
subst 13436 444 17 1368 13438
= 1 13435
spec 3589 5 3596
subst 13440 13434 13429 13441 13438
subst 13433 13434 69 13439 13442
mp 13430 13431 13443
intro 13444
mp 13428 1368 13445
intro 13446
gen 13447
mp 447 1368 13448
intro 13449
dne 13450
intro 13451
gen 13452
gen 13453
gen 13454
mp 456 13424 13455
intro 13456
+ 10820 1
= 13458 69
imp 13459 89
all 13460
imp 13461 89
= 372 10820
imp 13463 89
all 13464
imp 13465 89
= 13458 5
imp 13467 89
all 13468
imp 13469 89
imp 13470 376
imp 13466 13471
spec 2231 10820 2232
spec 13472 59 13473
= 51 10820
= 51 1
imp 13476 376
spec 110 51 1368
spec 13477 10820 13478
= 1 10820
refl 10820
law 13481
subst 13480 10820 51 10835 13482
mp 13475 13479 13483
mp 13466 13474 13484
= 13458 148
imp 13486 89
all 13487
imp 13488 89
imp 376 13489
imp 671 13490
= 8243 2909
imp 13492 89
all 13493
imp 13494 89
imp 108 13495
imp 542 13496
all 13497
spec 8258 5 8259
spec 13498 51 13499
spec 13491 1 13500
mp 435 13501 1368
mp 376 13502 1368
mp 13462 13485 13503
intro 13504
intro 13505
gen 13506
gen 13507
mp 443 13457 13508
intro 13509
imp 97 430
spec 175 0 1368
spec 13511 1 13512
mp 97 13513 10303
gen 13514
mp 431 13510 13515
intro 13516
= 51 251
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 249 13522
imp 13523 89
= 51 271
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 269 13529
imp 13530 89
s 3572
+ 13532 1
= 13533 285
imp 13534 89
all 13535
imp 13536 89
+ 290 3572
= 51 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13531 13545
imp 395 13546
all 13547
all 13548
imp 13524 89
imp 13549 13550
imp 13551 89
imp 13552 89
imp 13524 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
spec 423 51 1368
s 10820
= 224 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 51
= 51 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
* 168 51
s 13574
= 7 13575
imp 13576 89
all 13577
imp 13578 89
* 1 13575
+ 13580 5
= 51 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13579 13586
imp 13587 89
s 9326
+ 13589 1
* 283 51
s 13591
= 13590 13592
imp 13593 89
all 13594
imp 13595 89
* 1 13592
+ 13597 9326
= 51 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
imp 13588 13605
imp 395 13606
all 13607
all 13608
imp 13573 89
imp 13609 13610
imp 13611 89
imp 13612 89
imp 13573 13613
imp 13614 89
spec 13556 51 1368
+ 223 0
= 13617 13560
spec 13562 0 1368
= 13617 1
+ 51 51
= 1 13560
= 13560 1
= 1 13621
= 13621 1
+ 51 0
s 13626
= 13627 193
add0 51
law 13629
refl 13627
law 13631
subst 13628 13626 51 13630 13632
addS 51 0
law 13634
subst 13625 13627 223 13633 13635
refl 13621
law 13637
subst 13624 13621 223 13636 13638
= 13560 193
refl 13560
law 13641
subst 13640 10820 51 10835 13642
subst 13623 223 13621 13639 13643
subst 13622 13560 13621 13644 13642
+ 13621 0
add0 13621
law 13647
= 13617 11293
refl 13617
law 13650
subst 13649 223 13621 13639 13651
subst 13620 13646 13621 13648 13652
subst 13620 13621 13560 13645 13653
mp 13618 13619 13654
intro 13655
mp 13564 1368 13656
* 0 13560
+ 13658 51
= 51 13659
spec 13568 0 1368
= 1 13659
= 13659 1
+ 0 51
spec 3 51 1368
= 13659 11288
= 13658 1
* 0 13621
spec 49 13621 1368
= 13658 48
refl 13658
law 13671
subst 13670 13560 13621 13644 13672
subst 13667 13668 0 13669 13673
refl 13659
law 13675
subst 13666 13658 0 13674 13676
subst 13663 13664 51 13665 13677
subst 13662 13659 51 13678 13676
mp 13660 13661 13679
intro 13680
mp 13570 13657 13681
intro 13682
mp 13573 1368 13683
mp 13609 1368 6688
mp 13573 13685 13683
intro 13686
mp 13612 13684 13687
intro 13688
mp 13615 13616 13689
intro 13690
mp 13558 13559 13691
intro 13692
gen 13693
mp 426 13517 13694
intro 13695
+ 148 1
= 13697 17
imp 13698 89
all 13699
imp 13700 89
= 113 148
imp 13702 89
all 13703
imp 13704 89
= 128 146
imp 13706 89
all 13707
imp 13708 89
= 147 5
imp 13710 89
all 13711
imp 13712 89
imp 13713 807
imp 13709 13714
spec 6425 70 6426
spec 13715 5 13716
= 128 2909
imp 13718 89
all 13719
imp 13720 89
imp 376 13721
spec 382 17 1368
spec 13722 1 13723
imp 2640 376
imp 97 13725
spec 210 0 1368
spec 13726 1 13727
mp 97 13728 10303
refl 0
law 13730
subst 191 0 1 1368 13731
mp 191 1368 13732
intro 13733
mp 2640 13729 13734
mp 376 13724 13735
mp 13705 13717 13736
= 148 1
imp 13738 13713
spec 110 70 1368
spec 13739 5 13740
mp 384 13741 1368
mp 13701 13737 13742
intro 13743
= 5 0
* 17 0
mul0 17
law 13747
= 148 444
refl 70
law 13750
subst 13749 1 0 1368 13751
subst 13738 13746 0 13748 13752
= 1 148
subst 13754 70 5 1368 13751
subst 4027 70 0 13753 13755
mp 13745 1368 13756
intro 13757
mp 192 13744 13758
mp 117 1368 13759
intro 13760
gen 13761
mp 386 1368 13762
intro 13763
dne 13764
intro 13765
intro 13766
gen 13767
gen 13768
mp 391 13696 13769
intro 13770
+ 8710 1
= 13772 69
imp 13773 89
all 13774
imp 13775 89
= 25 8710
imp 13777 89
all 13778
imp 13779 89
= 113 9531
imp 13781 89
all 13782
imp 13783 89
+ 9531 1
= 13785 5
imp 13786 89
all 13787
imp 13788 89
imp 13789 121
imp 13784 13790
spec 8182 8707 8183
spec 13791 59 13792
= 5 8707
imp 4027 121
spec 110 5 1368
spec 13795 8707 13796
= 1 8710
refl 8707
law 13799
subst 13798 8707 5 3379 13800
mp 13794 13797 13801
mp 13780 13793 13802
= 13785 148
imp 13804 89
all 13805
imp 13806 89
imp 376 13807
imp 10343 13808
= 147 2909
imp 13810 89
all 13811
imp 13812 89
imp 108 13813
imp 8224 13814
all 13815
= 1276 112
imp 13817 89
all 13818
imp 13819 89
* 337 17
+ 13821 1
= 13822 148
imp 13823 89
all 13824
imp 13825 89
imp 108 13826
imp 13820 13827
all 13828
all 13829
spec 157 5 1368
spec 13830 5 13831
spec 13816 51 13832
spec 13809 1 13833
mp 6624 13834 6626
mp 376 13835 1368
mp 13776 13803 13836
intro 13837
gen 13838
gen 13839
mp 383 13771 13840
intro 13841
mp 362 1368 1368
intro 13843
intro 13844
mp 364 1368 13845
intro 13846
dne 13847
mp 359 1368 1368
intro 13849
intro 13850
mp 361 13848 13851
intro 13852
dne 13853
mp 228 13854 1368
mp 232 13855 1368
intro 13856
intro 13857
intro 13858
gen 13859
gen 13860
gen 13861
mp 371 13842 13862
intro 13863
imp 2650 89
spec 209 5 10526
imp 471 463
spec 206 5 1368
spec 13867 1 13868
mp 200 13869 1368
mp 204 13866 13870
spec 13795 1 13796
subst 2650 1 5 1368 2652
mp 104 13872 13873
mp 108 1368 13874
intro 13875
mp 13865 13871 13876
intro 13877
gen 13878
gen 13879
mp 222 13864 13880
intro 13881
spec 4524 1 4525
spec 1387 5 13883
spec 5578 1 5579
mp 108 13885 1368
mp 187 13886 1368
mp 186 13884 13887
mp 204 13888 1368
mp 6669 6670 13889
intro 13890
dne 13891
intro 13892
intro 13893
gen 13894
gen 13895
mp 215 13882 13896
intro 13897
mp 192 12804 1368
= 735 112
imp 13900 89
all 13901
imp 13902 89
spec 13901 1 1368
+ 305 5
= 13905 1
= 1 133
refl 135
law 13908
subst 13907 135 17 1368 13909
subst 4198 17 135 13910 4206
= 13905 128
+ 51 3674
+ 112 193
+ 127 6
= 1 13915
= 13915 1
+ 127 8871
= 13918 1
+ 51 3727
= 13920 372
spec 9101 1 9102
refl 3706
law 13923
subst 13921 113 3674 13922 13924
+ 127 372
+ 51 128
= 13926 13927
spec 9113 51 9114
spec 13928 1 13929
subst 13919 3706 13913 13925 13930
= 13915 128
refl 13914
law 13933
subst 13932 193 372 11307 13934
subst 13917 3705 13913 13931 13935
subst 13916 13914 13913 13936 13934
+ 3647 1
+ 3703 5
= 13939 1
+ 3703 1
= 13941 13927
spec 10695 112 10696
spec 13942 1 13943
subst 13940 3706 13913 13925 13944
= 13905 13
refl 304
law 13947
subst 13946 303 3647 9705 13948
subst 13906 13938 13913 13945 13949
subst 13906 13913 13914 13937 13950
subst 13912 193 5 12043 13951
subst 13906 135 17 13911 13952
mp 1378 13904 13953
intro 13954
mp 13903 1368 13955
intro 13956
gen 13957
mp 196 13899 13958
intro 13959
dne 13960
mp 1381 1368 13961
intro 13962
= 112 113
subst 13964 0 1 2653 3418
subst 4807 25 5 1368 13965
mp 37 1368 13966
intro 13967
dne 13968
mp 1381 1368 13969
intro 13970
mp 192 13963 13971
intro 13972
dne 13973
mp 1381 1368 13974
intro 13975
gen 13976
mp 107 1368 13977
intro 13978
dne 13979
intro 13980
intro 13981
gen 13982
gen 13983
mp 211 13898 13984
intro 13985
imp 186 89
= 8 168
imp 13988 89
all 13989
imp 13990 89
imp 13987 13991
all 13992
imp 206 13993
all 13994
imp 97 89
imp 13996 13137
all 13997
ind 206
mp 97 1368 10303
intro 14000
dne 14001
intro 14002
gen 14003
mp 13998 13999 14004
= 25 303
imp 14006 89
all 14007
imp 14008 89
spec 175 1 1368
spec 174 17 14010
imp 1366 546
spec 14012 1 1368
= 735 6
imp 14014 89
all 14015
imp 14016 89
imp 807 14017
spec 175 17 1368
spec 14018 1 14019
mp 121 14020 1368
subst 4521 193 5 12043 14021
mp 1381 1368 14022
intro 14023
mp 471 14013 14024
mp 463 14011 14025
subst 13190 193 5 12043 14026
mp 14009 1368 14027
intro 14028
gen 14029
mp 196 13899 14030
intro 14031
dne 14032
mp 13991 1368 14033
intro 14034
spec 97 6 1368
subst 13120 0 1 2653 14036
mp 13991 1368 14037
intro 14038
mp 192 14035 14039
intro 14040
dne 14041
intro 14042
gen 14043
intro 14044
gen 14045
mp 13995 14005 14046
mp 207 13986 14047
intro 14048
= 193 0
imp 14050 89
= 6 193
imp 14052 89
all 14053
imp 14054 89
imp 14051 14055
imp 198 14056
all 14057
= 0 0
imp 14059 89
= 0 193
imp 14061 89
all 14062
imp 14063 89
imp 14060 14064
ind 198
mp 14059 1368 13731
intro 14067
dne 14068
intro 14069
mp 14065 14066 14070
= 193 193
spec 14053 1 1368
refl 193
law 14074
mp 14072 14073 14075
intro 14076
intro 14077
intro 14078
gen 14079
mp 14058 14071 14080
mp 199 14049 14081
intro 14082
mp 186 13884 1368
spec 110 1 1368
spec 109 5 14085
subst 2774 5 1 1368 2782
mp 2650 14086 14087
mp 204 14084 14088
mp 6669 6670 14089
intro 14090
intro 14091
gen 14092
gen 14093
mp 190 14083 14094
intro 14095
nz 1
law 14097
+ 5 193
= 14099 11263
+ 1 6
= 14101 11293
= 6 0
imp 14102 14103
+ 1 168
= 14105 13
= 168 5
imp 14106 14107
all 14108
spec 46 193 1368
spec 14109 0 14110
spec 14104 5 14111
+ 17 6
= 14113 1
= 1 3411
refl 11263
law 14116
subst 14115 11263 5 11267 14117
subst 11243 5 11263 14118 1368
+ 17 8871
= 14120 1
+ 17 372
= 14122 11252
spec 8955 51 8956
spec 14123 1 14124
subst 14121 10161 11240 11250 14125
= 14113 25
refl 14099
law 14128
subst 14127 193 372 11307 14129
subst 14114 10160 11240 14126 14130
subst 14114 11240 7 11282 14131
subst 14114 7 11263 14119 14132
mp 14100 14112 14133
mp 14050 14098 14134
mp 89 1368 14135
intro 14136
gen 14137
mp 179 1368 14138
intro 14139
dne 14140
intro 14141
gen 14142
mp 182 14096 14143
intro 14144
spec 13402 1 1368
+ 303 5
= 14147 193
= 1 135
refl 25
law 14150
subst 14149 25 5 1368 14151
subst 2774 5 25 14152 2782
= 14147 1
+ 51 42
s 25
s 135
= 1 14157
= 14157 1
+ 42 51
+ 5 112
+ 14161 51
= 14162 1
+ 1 3645
spec 10162 17 10164
+ 1 3673
+ 5 3678
= 14167 8
refl 14166
law 14169
subst 14168 3673 3645 3677 14170
+ 14161 1
= 14172 8953
spec 22 17 8656
spec 14173 51 14174
subst 14163 14166 14164 14171 14175
subst 14163 14164 14155 14165 14176
s 42
= 1 14162
+ 42 0
s 14180
+ 14161 0
s 14182
= 14183 193
add0 42
law 14185
refl 14181
law 14187
subst 14184 14180 42 14186 14188
addS 42 0
law 14190
subst 14163 14181 14178 14189 14191
refl 14160
law 14193
subst 14179 14160 14178 14192 14194
= 14157 193
spec 3675 1 3676
refl 14156
law 14198
subst 14196 25 42 14197 14199
subst 14159 14178 14160 14195 14200
subst 14159 14160 14155 14177 14201
subst 14158 14156 14155 14202 14199
+ 3647 5
= 14204 1
+ 51 135
= 14206 372
refl 11252
law 14208
subst 14207 25 42 14197 14209
= 13938 3706
spec 10695 17 10696
spec 14211 1 14212
subst 14205 11252 14155 14210 14213
= 14147 13
refl 169
law 14216
subst 14215 168 3645 3693 14217
subst 14154 11251 14155 14214 14218
subst 14154 14155 14156 14203 14219
subst 14148 25 5 14153 14220
mp 170 14146 14221
intro 14222
mp 13404 1368 14223
intro 14224
gen 14225
mp 107 1368 14226
intro 14227
dne 14228
intro 14229
gen 14230
gen 14231
mp 176 14145 14232
intro 14233
spec 130 1 1368
+ 113 5
= 14236 18
= 3728 113
= 3727 112
imp 14238 14239
= 6136 8
= 6135 5
imp 14241 14242
all 14243
spec 40 113 1368
spec 14244 17 14245
spec 14240 5 14246
+ 3727 17
= 14248 1
+ 1 14161
+ 133 5
= 1 14251
= 14251 1
+ 3640 5
= 14254 1
+ 5 3674
spec 32 112 8971
+ 17 3727
= 14258 25
refl 8953
law 14260
subst 14259 113 3674 13922 14261
+ 3640 1
+ 17 128
= 14263 14264
spec 8613 112 8614
spec 14265 1 14266
subst 14255 8953 14256 14262 14267
subst 14255 14256 14250 14257 14268
= 14251 13
spec 9101 5 9102
refl 159
law 14272
subst 14270 135 14161 14271 14273
subst 14253 14172 14250 14269 14274
subst 14252 159 14250 14275 14273
+ 3674 5
+ 5 127
+ 14278 17
= 14279 1
+ 1 135
+ 5 133
= 14282 8
refl 14281
law 14284
subst 14283 135 14161 14271 14285
+ 14278 1
= 14287 3709
spec 22 112 8656
spec 14288 5 14289
subst 14280 14281 14250 14286 14290
= 14248 42
refl 14236
law 14293
subst 14292 113 3674 13922 14294
subst 14249 14277 14250 14291 14295
subst 14249 14250 159 14276 14296
subst 14249 159 18 1368 14297
mp 14237 14247 14298
mp 114 14235 14299
intro 14300
mp 132 1368 14301
intro 14302
gen 14303
mp 162 1368 14304
intro 14305
dne 14306
intro 14307
gen 14308
gen 14309
gen 14310
mp 167 14234 14311
intro 14312
+ 1159 1
= 14314 146
imp 14315 89
all 14316
imp 14317 89
+ 3490 1
= 14319 1159
imp 14320 89
all 14321
imp 14322 89
+ 9326 2820
+ 1159 14324
= 14325 146
spec 14321 14324 1368
+ 5100 64
+ 3490 14328
= 14329 1109
= 1 8500
refl 653
law 14332
subst 14331 653 127 1368 14333
subst 7468 127 653 14334 7470
* 8500 5
+ 5100 14336
+ 3490 14337
* 8500 1
= 14338 14339
= 1 3727
refl 113
law 14342
subst 14341 113 17 1368 14343
subst 4198 17 113 14344 4206
= 14338 1
+ 9326 948
+ 2760 14347
+ 64 14348
* 653 113
* 8500 3727
= 1 14351
= 14351 1
+ 5 337
* 14354 3674
+ 17 259
* 14356 14278
= 14357 1
+ 64 9326
+ 2760 948
+ 14359 14360
+ 9350 5100
+ 988 5008
+ 14362 14363
= 14364 1
+ 9326 14360
+ 64 14366
+ 5100 14363
+ 9350 14368
= 14369 9368
+ 5100 8583
+ 988 10680
= 14371 14372
spec 11714 2760 11715
spec 14373 948 14374
refl 14367
law 14376
subst 14370 14366 14348 14375 14377
+ 14362 1
+ 9350 10680
= 14379 14380
spec 9478 9326 9479
spec 14381 14360 14382
subst 14365 14367 14349 14378 14383
* 5 3674
* 337 3674
+ 14385 14386
* 17 14278
* 259 14278
+ 14388 14389
= 14390 1
+ 14359 14386
+ 14362 14389
= 14393 14379
= 14389 1
+ 2825 1159
+ 9178 3490
= 14397 1
+ 2760 1159
+ 988 3490
= 14400 8583
spec 9185 112 9186
refl 14399
law 14403
subst 14401 1159 948 14402 14404
+ 1 3490
= 14397 14406
refl 14396
law 14408
subst 14407 2825 2760 9187 14409
subst 14398 14399 14360 14405 14410
* 259 8
+ 9178 9184
= 14412 14413
* 696 8
* 696 5
+ 14416 11858
= 14415 14417
all 14418
spec 74 337 1368
spec 14419 1 14420
spec 14414 112 14421
subst 14395 14396 14360 14411 14422
refl 14392
law 14424
subst 14394 14386 14360 14423 14425
+ 1 14389
= 14390 14427
= 14388 1
+ 59 9326
+ 69 5100
= 14431 11551
refl 14430
law 14433
subst 14432 59 64 10740 14434
spec 8724 1 8725
spec 72 112 14436
subst 14429 14430 14359 14435 14437
refl 14387
law 14439
subst 14428 14385 14359 14438 14440
subst 14391 14392 14361 14426 14441
* 14356 1
+ 70 9184
= 14443 14444
* 135 1
+ 444 59
= 14446 14447
all 14448
spec 80 5 1368
spec 14449 337 14450
spec 14445 3674 14451
subst 14358 14387 14361 14442 14452
subst 14358 14361 14349 14384 14453
* 14354 113
* 14356 3727
= 14456 14443
refl 14455
law 14458
subst 14457 113 3674 13922 14459
* 1 3727
= 14351 14461
spec 8816 5 8817
refl 14350
law 14464
subst 14462 653 14354 14463 14465
subst 14353 14455 14355 14460 14466
subst 14353 14355 14349 14454 14467
subst 14352 14350 14349 14468 14465
+ 2760 9326
+ 64 14470
+ 948 14471
+ 988 5100
+ 9350 14473
+ 5008 14474
= 14475 1
+ 948 14470
+ 64 14477
+ 5008 14473
+ 9350 14479
= 14480 9368
= 14479 1
+ 948 9326
+ 2760 14483
+ 5008 5100
+ 988 14485
= 14486 8583
+ 5008 1
+ 1 5008
= 14488 14489
spec 15 948 1368
spec 14490 9326 14491
refl 14484
law 14493
subst 14487 14483 14347 14492 14494
+ 5008 8583
+ 988 14488
= 14496 14497
+ 5035 8
+ 5035 1
+ 5 14500
= 14499 14501
all 14502
spec 34 948 1368
spec 14503 2760 14504
spec 14498 9326 14505
subst 14482 14484 14348 14495 14506
refl 14478
law 14508
subst 14481 14477 14348 14507 14509
+ 5008 9368
+ 9350 14488
= 14511 14512
spec 14503 64 14504
spec 14513 14470 14514
subst 14476 14478 14349 14510 14515
* 653 1
+ 9326 14517
+ 948 14518
+ 5008 14337
= 14520 14488
= 14337 1
+ 64 2760
+ 9326 14523
+ 9350 988
+ 5100 14525
= 14526 1
+ 9326 2760
+ 64 14528
+ 5100 988
+ 9350 14530
= 14531 9368
spec 11552 2760 11553
refl 14529
law 14534
subst 14532 14528 14470 14533 14535
+ 5100 9368
= 14537 14380
spec 11714 64 11715
spec 14538 2760 14539
subst 14527 14529 14471 14536 14540
= 14337 10680
= 14336 1
* 14354 1
* 14356 5
= 14545 1
+ 59 2825
+ 69 9178
= 14548 1
+ 64 2825
+ 9350 9178
= 14551 9368
refl 14550
law 14553
subst 14552 2825 2760 9187 14554
= 14548 9191
refl 14547
law 14557
subst 14556 59 64 10740 14558
subst 14549 14550 14523 14555 14559
spec 14445 1 14451
subst 14546 14547 14523 14560 14561
= 14336 64
refl 14517
law 14564
subst 14563 653 14354 14463 14565
subst 14543 14544 14523 14562 14566
refl 14518
law 14568
subst 14542 14517 14523 14567 14569
subst 14522 14524 14471 14541 14570
refl 14519
law 14572
subst 14521 14518 14471 14571 14573
+ 1 14337
= 14338 14575
+ 1159 14518
refl 14577
law 14578
subst 14576 1159 948 14402 14579
subst 14346 14519 14472 14574 14580
subst 14346 14472 14349 14516 14581
subst 14346 14349 14350 14469 14582
subst 14340 113 17 14345 14583
subst 14330 653 127 14335 14584
mp 14326 14327 14585
intro 14586
mp 14323 1368 14587
intro 14588
gen 14589
mp 116 1368 14590
intro 14591
dne 14592
mp 14318 1368 14593
intro 14594
gen 14595
mp 131 1368 14596
intro 14597
dne 14598
intro 14599
intro 14600
gen 14601
gen 14602
gen 14603
gen 14604
mp 158 14313 14605
intro 14606
+ 3637 1
= 14608 133
imp 14609 89
all 14610
imp 14611 89
+ 1162 1
= 14613 3637
imp 14614 89
all 14615
imp 14616 89
+ 3637 8
= 14618 133
spec 14615 8 1368
+ 1162 18
= 14621 3674
+ 8500 1
= 14621 14623
= 14621 1
+ 5 3700
+ 1 14626
+ 653 113
+ 8500 3727
= 1 14629
= 14629 1
+ 14354 3674
+ 14356 14278
= 14633 1
+ 1 3700
+ 5 14635
spec 32 3700 8971
+ 337 3674
+ 5 14638
+ 259 14278
+ 17 14640
= 14641 25
= 14640 1
+ 1 3637
+ 5 1162
= 14645 8
spec 8816 112 8817
refl 14644
law 14648
subst 14646 3637 3700 14647 14649
+ 696 8
+ 5 1440
= 14651 14652
all 14653
spec 34 337 1368
spec 14654 1 14655
spec 3665 112 14656
subst 14643 14644 14635 14650 14657
refl 14639
law 14659
subst 14642 14638 14635 14658 14660
+ 14356 1
+ 17 1328
= 14662 14663
spec 8613 337 8614
spec 14664 3674 14665
subst 14634 14639 14636 14661 14666
subst 14634 14636 14627 14637 14667
+ 14354 113
+ 14356 3727
= 14670 14662
refl 14669
law 14672
subst 14671 113 3674 13922 14673
+ 1 3727
= 14629 14675
refl 14628
law 14677
subst 14676 653 14354 14463 14678
subst 14631 14669 14632 14674 14679
subst 14631 14632 14627 14668 14680
subst 14630 14628 14627 14681 14678
+ 3700 13
+ 127 259
+ 14684 8665
= 14685 1
+ 1 14354
+ 112 14687
+ 5 14356
+ 127 14689
= 14690 1
+ 112 14354
+ 1 14692
+ 127 14356
+ 5 14694
= 14695 8
+ 127 25
= 14697 14264
spec 9113 5 9114
spec 14698 337 14699
refl 14693
law 14701
subst 14696 14692 14626 14700 14702
spec 3710 14354 9121
subst 14691 14693 14627 14703 14704
+ 337 13
+ 112 14706
+ 259 8665
+ 127 14708
= 14709 128
= 14708 1
+ 1 653
+ 5 8500
= 14713 8
refl 14712
law 14715
subst 14714 653 14354 14463 14716
spec 3665 5 14656
subst 14711 14712 14687 14717 14718
refl 14707
law 14720
subst 14710 14706 14687 14719 14721
+ 14684 1
+ 127 1328
= 14723 14724
+ 653 1
= 14726 9110
all 14727
spec 23 112 1368
spec 14728 337 14729
spec 14725 13 14730
subst 14686 14707 14688 14722 14731
subst 14686 14688 14627 14705 14732
+ 3700 8
+ 14684 18
= 14735 14723
refl 14734
law 14737
subst 14736 8 13 8913 14738
+ 1 18
= 14621 14740
refl 14618
law 14742
subst 14741 3637 3700 14647 14743
subst 14625 14734 14683 14739 14744
subst 14625 14683 14627 14733 14745
subst 14625 14627 14628 14682 14746
subst 14624 113 17 14345 14747
subst 14622 653 127 14335 14748
mp 14619 14620 14749
intro 14750
mp 14617 1368 14751
intro 14752
gen 14753
mp 116 1368 14754
intro 14755
dne 14756
mp 14612 1368 14757
intro 14758
gen 14759
mp 131 1368 14760
intro 14761
dne 14762
intro 14763
intro 14764
gen 14765
gen 14766
gen 14767
gen 14768
mp 145 14607 14769
intro 14770
= 3708 17
spec 13818 8 1368
+ 337 18
= 14774 1
= 14774 13
= 1 6135
subst 14777 3727 112 1368 6257
refl 112
law 14779
subst 10486 112 3727 14778 14780
+ 1 14278
+ 6135 5
= 1 14783
= 14783 1
+ 6429 5
= 14786 1
+ 5 7501
spec 32 127 8971
+ 17 653
= 14790 25
spec 3654 1 3655
refl 3709
law 14793
subst 14791 128 7501 14792 14794
+ 6429 1
+ 17 1276
= 14796 14797
spec 8613 127 8614
spec 14798 1 14799
subst 14787 3709 14788 14795 14800
subst 14787 14788 14782 14789 14801
= 14783 13
spec 3654 5 3655
refl 3728
law 14805
subst 14803 3727 14278 14804 14806
subst 14785 14287 14782 14802 14807
subst 14784 3728 14782 14808 14806
+ 127 13
+ 337 8665
= 14811 1
+ 5 6135
= 14813 8
refl 14675
law 14815
subst 14814 3727 14278 14804 14816
spec 3666 1 3667
spec 9112 5 14818
subst 14812 14675 14782 14817 14819
= 14774 1276
refl 3708
law 14822
subst 14821 8 13 8913 14823
subst 14775 14810 14782 14820 14824
subst 14775 14782 3728 14809 14825
subst 14776 3727 112 14781 14826
subst 14775 113 17 14345 14827
mp 14772 14773 14828
intro 14829
mp 13820 1368 14830
intro 14831
gen 14832
mp 116 1368 14833
intro 14834
dne 14835
mp 8179 1368 14836
intro 14837
gen 14838
mp 116 1368 14839
intro 14840
dne 14841
intro 14842
intro 14843
gen 14844
gen 14845
gen 14846
mp 126 14771 14847
intro 14848
= 11263 1
spec 106 0 1368
= 3411 1
subst 14852 5 1 1368 11267
mp 14850 14851 14853
intro 14854
intro 14855
gen 14856
gen 14857
mp 111 14849 14858
intro 14859
= 11288 193
spec 100 51 1368
= 1 6
subst 14863 193 372 11307 14075
subst 11292 372 193 14864 11290
mp 14861 14862 14865
intro 14866
gen 14867
mp 103 14860 14868
intro 14869
spec 95 1 1368
spec 3 1 1368
mp 3 14871 14872
intro 14873
gen 14874
mp 98 14870 14875
intro 14876
= 11293 1
spec 90 0 1368
mp 14878 14879 11297
intro 14880
gen 14881
mp 93 14877 14882
intro 14883
* 69 193
* 5 193
* 17 14886
= 14885 14887
imp 84 14888
all 14889
* 59 0
* 1 0
* 5 14892
= 14891 14893
ind 84
* 69 0
= 14896 1
* 5 0
= 13746 70
= 1 14898
mul0 1
law 14901
refl 14892
law 14903
subst 14900 14892 0 14902 14904
refl 14898
law 14906
subst 14899 0 14892 14905 14907
= 1 13746
mul0 5
law 14910
subst 14909 14898 0 14911 14907
subst 2639 14898 14893 14908 14912
mul0 59
law 14914
subst 14897 0 14893 14913 14915
mp 14894 14895 14916
* 531 6
= 14918 1
+ 82 69
* 531 5
+ 14921 531
= 14922 1
+ 83 69
+ 11965 531
= 14925 1
+ 59 5
* 17 14927
+ 69 17
* 112 14929
= 14930 444
* 17 6
= 1 14932
mulS 5 1
law 14934
refl 14886
law 14936
subst 14933 14886 14927 14935 14937
refl 14928
law 14939
subst 14931 14927 14886 14938 14940
= 1 14930
+ 69 1
* 112 14943
+ 11965 444
= 14944 14945
spec 9544 59 9545
spec 14946 5 14947
subst 14942 14928 14924 14948 14940
subst 14926 14928 14887 14941 14949
= 14922 11045
refl 14920
law 14952
subst 14951 82 83 1368 14953
subst 14923 14924 14887 14950 14954
mulS 69 1
law 14956
subst 14919 14920 14887 14955 14957
intro 14958
gen 14959
mp 14890 14917 14960
gen 14961
gen 14962
mp 87 14884 14963
intro 14964
+ 112 17
* 14966 5
= 14967 1
* 1 18
* 5 14966
= 14970 1
+ 4931 64
+ 9326 9350
= 14973 1
+ 70 64
+ 148 9350
= 14976 13697
spec 66 1 1368
spec 65 5 14978
refl 14975
law 14980
subst 14977 64 59 14979 14981
+ 1 9350
= 14973 14983
spec 65 17 14978
refl 14972
law 14986
subst 14984 4931 70 14985 14987
subst 14974 14975 77 14982 14988
* 5 113
+ 9326 59
= 14990 14991
spec 73 17 8760
spec 14992 5 14993
subst 14971 14972 77 14989 14994
* 14966 1
* 1 14966
= 14996 14997
spec 66 18 1368
spec 14998 1 14999
subst 14968 14969 77 14995 15000
gen 15001
gen 15002
gen 15003
mp 81 14965 15004
intro 15005
* 17 14099
* 17 193
+ 69 15008
= 15007 15009
imp 72 15010
all 15011
* 5 11293
+ 59 14898
= 15013 15014
ind 72
* 17 11263
= 15017 1
= 69 1
+ 59 0
+ 69 0
= 15021 14943
refl 15020
law 15023
subst 15022 0 14898 14912 15024
= 1 15021
add0 59
law 15027
subst 15026 15020 59 15028 15024
subst 15019 15020 15014 15025 15029
= 15017 70
refl 15013
law 15032
subst 15031 11293 1 11297 15033
subst 15018 59 15014 15030 15034
mp 15015 15016 15035
* 112 14113
= 15037 1
* 17 9
s 18
* 112 15040
= 15041 1
+ 68 17
* 112 18
+ 15044 112
= 15045 1
+ 71 17
+ 531 148
+ 15048 112
= 15049 1
+ 70 17
+ 69 15051
+ 148 112
+ 531 15053
+ 531 1
= 15054 15055
* 112 6
= 1 15057
mulS 17 1
law 15059
refl 15008
law 15061
subst 15058 15008 15051 15060 15062
refl 15052
law 15064
subst 15056 15051 15008 15063 15065
+ 15048 1
+ 531 13697
= 15067 15068
+ 3286 5
+ 15070 1
+ 3286 8
= 15071 15072
all 15073
spec 23 69 1368
spec 15074 70 15075
spec 15069 17 15076
subst 15050 15052 15009 15066 15077
= 15045 3674
refl 15043
law 15080
subst 15079 68 71 1368 15081
subst 15046 15047 15009 15078 15082
mulS 17 8
law 15084
subst 15042 15043 15009 15083 15085
= 15037 444
addS 5 1
law 15088
refl 15007
law 15090
subst 15087 14099 9 15089 15091
subst 15038 15039 15009 15086 15092
intro 15093
gen 15094
mp 15012 15036 15095
gen 15096
gen 15097
mp 75 15006 15098
intro 15099
= 14886 12825
imp 65 15101
all 15102
= 14892 48
ind 65
= 14898 1
* 0 5
= 1 15107
spec 49 1 1368
refl 48
law 15110
subst 15108 48 0 15109 15111
subst 15106 0 48 15112 14902
mp 15104 15105 15113
= 14932 1
= 14929 1
+ 64 5
* 6 17
= 1 15118
spec 62 1 1368
spec 61 5 15120
refl 12825
law 15122
subst 15119 12825 15117 15121 15123
= 14929 42
refl 14927
law 15126
subst 15125 59 64 1368 15127
subst 15116 15117 12825 15124 15128
subst 15115 14927 12825 15129 14935
intro 15130
gen 15131
mp 15103 15114 15132
gen 15133
mp 67 15100 15134
intro 15135
* 6 193
+ 14886 193
= 15137 15138
imp 61 15139
all 15140
+ 14892 0
= 12949 15142
ind 61
= 12953 1
+ 14898 0
= 1 15146
add0 14892
law 15148
refl 15142
law 15150
subst 15147 15142 14892 15149 15151
subst 2639 14892 15142 15152 14905
subst 15145 0 15142 15153 12957
mp 15143 15144 15154
* 168 6
= 15156 1
+ 11516 168
= 15158 1
+ 60 6
+ 69 5
+ 15161 168
= 15162 1
+ 60 5
s 15164
+ 15161 17
s 15166
= 15167 1
+ 14927 1
s 15169
+ 14929 5
s 15171
= 15172 1
+ 14927 193
+ 14929 6
= 15175 14101
refl 15174
law 15177
subst 15176 14927 14886 14938 15178
= 1 15175
addS 14927 1
law 15181
subst 15180 15174 15170 15182 15178
subst 15173 15174 15138 15179 15183
= 15167 193
+ 15161 1
+ 14943 5
= 15186 15187
+ 623 1
+ 15055 5
= 15189 15190
all 15191
spec 29 59 1368
spec 15192 1 15193
spec 15188 5 15194
refl 15165
law 15196
subst 15185 15164 15169 15195 15197
subst 15168 15170 15138 15184 15198
addS 60 5
law 15200
subst 15163 15165 15138 15199 15201
= 15158 14105
subst 15203 58 60 1368 13074
subst 15159 15160 15138 15202 15204
mulS 6 1
law 15206
subst 15157 13072 15138 15205 15207
intro 15208
gen 15209
mp 15141 15155 15210
gen 15211
mp 63 15136 15212
intro 15213
* 51 193
= 15215 193
imp 56 15216
all 15217
* 51 0
= 15219 0
ind 56
mul0 51
law 15222
mp 15220 15221 15223
* 51 6
= 15225 1
+ 55 51
+ 244 51
= 15228 1
+ 55 0
s 15230
+ 244 0
s 15232
= 15233 1
s 55
= 245 193
refl 15235
law 15237
subst 15236 55 1 1368 15238
= 15233 193
add0 55
law 15241
refl 15231
law 15243
subst 15240 15230 55 15242 15244
subst 15234 15235 193 15239 15245
addS 55 0
law 15247
subst 15229 15231 193 15246 15248
mulS 51 1
law 15250
subst 15226 15227 193 15249 15251
intro 15252
gen 15253
mp 15218 15224 15254
mp 57 15214 15255
intro 15256
= 8707 1
+ 14892 1
+ 14898 5
= 15260 1
= 15260 13
refl 15259
law 15263
subst 15262 14892 0 14902 15264
subst 15261 2 1 14872 15265
mulS 1 0
law 15267
subst 15258 15259 1 15266 15268
gen 15269
mp 54 15257 15270
intro 15271
* 0 193
= 15273 0
imp 49 15274
all 15275
* 0 0
= 15277 0
ind 49
mul0 0
law 15280
mp 15278 15279 15281
* 0 6
= 15283 1
+ 48 0
+ 15107 0
= 15286 1
add0 48
law 15288
subst 15287 48 0 1368 15289
mulS 0 1
law 15291
subst 15284 15285 0 15290 15292
intro 15293
gen 15294
mp 15276 15282 15295
mp 50 15272 15296
intro 15297
= 113 25
imp 15299 4194
= 128 8
= 127 5
imp 15301 15302
all 15303
spec 40 17 1368
spec 15304 5 15305
spec 15300 1 15306
= 135 1
= 14161 1
spec 14 5 11289
subst 15309 13 8 15310 1368
subst 15308 42 8 15311 14197
mp 36 15307 15312
intro 15313
gen 15314
gen 15315
gen 15316
mp 47 15298 15317
intro 15318
+ 17 193
= 15320 14099
imp 15321 37
imp 38 15322
all 15323
= 11263 11293
imp 15325 104
ind 38
subst 14852 11293 1 11297 1368
subst 4027 11263 1 15328 14118
intro 15329
mp 15326 15327 15330
= 14156 9
inj 25 8
law 15333
+ 112 6
= 15335 1
subst 15336 14099 9 15089 1368
= 1 15335
addS 17 1
law 15339
refl 15320
law 15341
subst 15338 15320 14156 15340 15342
subst 14159 15320 9 15337 15343
mp 15332 15334 15344
mp 36 1368 15345
intro 15346
intro 15347
gen 15348
mp 15324 15331 15349
gen 15350
gen 15351
mp 41 15319 15352
intro 15353
+ 112 18
= 15355 1
+ 14966 5
= 15357 1
+ 8665 1
+ 17 112
+ 15360 1
= 15361 9395
spec 8613 17 8614
spec 15362 1 15363
= 15357 13
spec 3675 5 3676
refl 19
law 15367
subst 15365 18 8665 15366 15368
subst 15358 15359 31 15364 15369
= 1 15357
+ 14966 1
= 15372 9394
spec 3730 5 3731
spec 15373 1 15374
subst 15371 19 20 15375 15368
subst 15356 19 31 15370 15376
gen 15377
gen 15378
gen 15379
mp 35 15354 15380
intro 15381
+ 17 13
+ 135 17
= 1 15384
spec 3730 1 3731
spec 8612 5 15386
refl 26
law 15388
subst 15385 26 15383 15387 15389
= 15355 113
refl 20
law 15392
subst 15391 8 13 8913 15393
subst 15356 15383 26 15390 15394
subst 15358 20 26 15395 15375
gen 15396
gen 15397
gen 15398
mp 30 15382 15399
intro 15400
+ 18 193
+ 17 14099
= 15402 15403
imp 21 15404
all 15405
+ 8 0
+ 5 11293
= 15407 15408
ind 21
+ 18 0
= 15411 1
= 18 25
= 1 11263
refl 11293
law 15415
subst 15414 11293 1 11297 15416
refl 8
law 15418
subst 15413 1 11293 15417 15419
add0 8
law 15421
subst 15412 8 15408 15420 15422
mp 15409 15410 15423
+ 14966 6
= 15425 1
s 19
s 15357
= 15428 1
s 20
s 15355
= 15431 1
+ 17 9
+ 112 15040
= 15434 113
= 1 14113
subst 15436 14099 9 15089 14129
refl 15433
law 15438
subst 15435 9 14099 15437 15439
= 1 15434
addS 17 8
law 15442
subst 15441 15433 15430 15443 15439
subst 15432 15433 15403 15440 15444
= 15428 193
refl 15427
law 15447
subst 15446 19 20 1368 15448
subst 15429 15430 15403 15445 15449
addS 18 1
law 15451
subst 15426 15427 15403 15450 15452
intro 15453
gen 15454
mp 15406 15424 15455
gen 15456
gen 15457
mp 24 15401 15458
intro 15459
= 14099 11235
imp 14 15461
all 15462
= 11293 2
ind 14
+ 0 5
= 1 15466
refl 2
law 15468
subst 15467 2 1 14872 15469
subst 14850 1 2 15470 11297
mp 15464 15465 15471
= 15040 1
s 13
= 1 11238
spec 11 1 1368
spec 10 5 15476
subst 15475 11235 15474 15477 11309
= 15040 193
refl 9
law 15480
subst 15479 8 13 1368 15481
subst 15473 15474 11235 15478 15482
subst 14114 9 11235 15483 15089
intro 15484
gen 15485
mp 15463 15472 15486
gen 15487
mp 16 15460 15488
intro 15489
+ 6 193
s 14099
= 15491 15492
imp 10 15493
all 15494
+ 193 0
= 15496 11294
ind 10
+ 6 0
= 15499 1
subst 14052 1 11293 15417 14075
add0 193
law 15502
subst 15500 193 11294 15501 15503
mp 15497 15498 15504
+ 168 6
= 15506 1
s 7
s 11241
= 15509 1
s 9
s 15040
= 15512 193
refl 15511
law 15514
subst 15513 9 14099 15437 15515
= 15509 193
refl 15508
law 15518
subst 15517 7 9 1368 15519
subst 15510 15511 15492 15516 15520
addS 6 1
law 15522
subst 15507 15508 15492 15521 15523
intro 15524
gen 15525
mp 15495 15505 15526
gen 15527
mp 12 15490 15528
intro 15529
+ 0 193
= 15531 193
imp 3 15532
all 15533
+ 0 0
= 15535 0
ind 3
add0 0
law 15538
mp 15536 15537 15539
+ 0 6
= 15541 1
s 2
s 15466
= 15544 193
refl 15543
law 15546
subst 15545 2 1 1368 15547
addS 0 1
law 15549
subst 15542 15543 193 15548 15550
intro 15551
gen 15552
mp 15534 15540 15553
mp 4 15530 15554"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n2))))))))))) :=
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
