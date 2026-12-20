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
v n3
= 19 0
imp 20 17
+ 1 3
v n4
= 22 23
imp 24 7
all 25
imp 26 7
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 16 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 16
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 19
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 23 60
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
* 72 19
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 23 80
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
s 19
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
+ 102 19
= 16 103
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
imp 27 143
imp 10 144
imp 145 7
imp 21 146
imp 147 7
imp 148 7
imp 18 149
imp 150 7
= 93 16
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
= 23 168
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
s 23
* 180 28
s 181
= 93 182
imp 183 7
all 184
imp 185 7
* 3 182
+ 187 19
= 16 188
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
imp 10 215
all 216
all 217
all 218
all 219
all 220"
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
imp 533 544
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 533 89
hyp
spec 221 1 1384
spec 220 112 1385
= 305 112
imp 1387 89
all 1388
imp 1389 89
spec 181 17 1384
= 722 112
imp 1392 89
all 1393
imp 1394 89
imp 121 1363
imp 1395 1396
= 1334 17
imp 1398 89
all 1399
imp 1400 89
= 1334 5
imp 1402 89
all 1403
imp 1404 89
imp 108 1405
imp 1401 1406
all 1407
spec 125 168 1384
spec 1408 5 1409
spec 1397 17 1410
mp 1359 1411 1384
= 228 260
imp 1413 89
all 1414
imp 1415 89
+ 260 1
= 1417 51
imp 1418 89
all 1419
imp 1420 89
imp 1421 1284
= 127 0
imp 1423 1284
= 169 862
imp 1425 89
all 1426
imp 1427 89
v n11
* 5 1429
s 1430
+ 1431 1
= 1432 286
imp 1433 89
all 1434
imp 1435 89
+ 291 1430
= 127 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 279 1444
imp 1428 1445
all 1446
all 1447
s 683
* 1449 5
s 1450
= 305 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 112
= 17 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
imp 1464 89
imp 1448 1465
imp 1466 89
imp 1467 89
imp 259 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 8 260
imp 1477 89
all 1478
imp 1479 89
+ 927 1
= 1481 897
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
imp 1488 89
imp 1476 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1263 1494
imp 1416 1495
imp 1496 89
imp 1424 1497
imp 1498 89
imp 1499 89
imp 1422 1500
imp 1501 89
imp 1049 1302
all 1503
all 1504
imp 1505 1068
imp 1506 89
imp 1507 89
imp 259 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
= 113 127
imp 1517 89
all 1518
imp 1519 89
imp 1333 1520
imp 1516 1521
imp 1502 1522
imp 1416 1523
= 228 683
imp 1525 89
all 1526
imp 1527 89
+ 683 1
= 1529 51
imp 1530 89
all 1531
imp 1532 89
imp 1533 1423
= 389 0
imp 1535 1423
= 233 260
imp 1537 89
all 1538
imp 1539 89
= 169 1286
imp 1541 89
all 1542
imp 1543 89
v n12
* 5 1545
s 1546
+ 1547 1
= 1548 286
imp 1549 89
all 1550
imp 1551 89
+ 291 1546
= 127 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 279 1560
imp 1544 1561
all 1562
all 1563
s 280
* 1565 5
s 1566
= 305 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 112
= 17 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
imp 1580 89
imp 1564 1581
imp 1582 89
imp 1583 89
imp 259 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
= 8 683
imp 1593 89
all 1594
imp 1595 89
+ 1449 1
= 1597 281
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1592 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1540 1610
imp 1528 1611
imp 1612 89
imp 1536 1613
imp 1614 89
imp 1615 89
imp 1534 1616
imp 1617 89
imp 264 1445
all 1619
all 1620
imp 1621 322
imp 1622 89
imp 1623 89
imp 259 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
= 25 389
imp 1633 89
all 1634
imp 1635 89
imp 1480 1636
imp 1632 1637
imp 1618 1638
imp 1528 1639
all 1640
= 228 280
imp 1642 89
all 1643
imp 1644 89
+ 280 1
= 1646 51
imp 1647 89
all 1648
imp 1649 89
imp 1650 1282
= 260 0
imp 1652 1282
= 233 683
imp 1654 89
all 1655
imp 1656 89
v n13
* 5 1658
s 1659
+ 1660 1
= 1661 286
imp 1662 89
all 1663
imp 1664 89
+ 291 1659
= 127 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 279 1673
imp 1202 1674
all 1675
all 1676
imp 1677 1318
imp 1678 89
imp 1679 89
imp 259 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 8 280
imp 1689 89
all 1690
imp 1691 89
+ 1565 1
= 1693 1122
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1657 1706
imp 1645 1707
imp 1708 89
imp 1653 1709
imp 1710 89
imp 1711 89
imp 1651 1712
imp 1713 89
imp 264 1561
all 1715
all 1716
imp 1717 322
imp 1718 89
imp 1719 89
imp 259 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1596 544
imp 1728 1729
imp 1714 1730
imp 1645 1731
all 1732
all 1733
= 228 862
imp 1735 89
all 1736
imp 1737 89
+ 862 1
= 1739 51
imp 1740 89
all 1741
imp 1742 89
imp 1743 1282
v n14
* 5 1745
s 1746
+ 1747 1
= 1748 286
imp 1749 89
all 1750
imp 1751 89
+ 291 1746
= 127 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 279 1760
imp 1202 1761
all 1762
all 1763
imp 1764 1318
imp 1765 89
imp 1766 89
imp 259 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
= 1334 1287
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1333 1780
imp 1781 89
imp 1782 89
imp 1775 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 529 1788
imp 1738 1789
imp 1790 89
imp 1285 1791
imp 1792 89
imp 1793 89
imp 1744 1794
imp 1795 89
imp 264 1674
all 1797
all 1798
imp 1799 322
imp 1800 89
imp 1801 89
imp 259 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 1374
imp 1796 1811
imp 1738 1812
all 1813
all 1814
all 1815
spec 1381 127 1384
spec 1816 112 1817
spec 1734 17 1818
spec 1641 5 1819
spec 1524 1 1820
mp 1276 1821 1384
mp 1355 1822 1384
mp 1151 1823 1384
mp 533 1824 1384
mp 544 1412 1825
mp 1390 1391 1826
intro 1827
mp 1383 1386 1828
intro 1829
intro 1830
intro 1831
intro 1832
gen 1833
gen 1834
gen 1835
gen 1836
gen 1837
intro 1838
imp 1359 89
imp 1363 89
imp 1841 533
spec 225 17 1384
spec 1842 5 1843
= 722 127
imp 1845 89
all 1846
imp 1847 89
spec 181 112 1384
= 1481 17
imp 1850 89
all 1851
imp 1852 89
= 1481 5
imp 1854 89
all 1855
imp 1856 89
imp 108 1857
imp 1853 1858
all 1859
spec 125 304 1384
spec 1860 1 1861
spec 1407 112 1862
imp 1516 1405
imp 1395 1864
imp 1502 1865
imp 1263 1866
imp 1416 1867
imp 1632 1857
imp 1401 1869
imp 1618 1870
imp 1540 1871
imp 1528 1872
all 1873
= 1597 5
imp 1875 89
all 1876
imp 1877 89
imp 1728 1878
imp 1359 1879
imp 1714 1880
imp 1657 1881
imp 1645 1882
all 1883
all 1884
imp 1810 1363
imp 1359 1886
imp 1796 1887
imp 529 1888
imp 1738 1889
all 1890
all 1891
all 1892
spec 1372 127 1384
spec 1893 112 1894
spec 1885 17 1895
spec 1874 5 1896
spec 1868 1 1897
mp 1276 1898 1384
imp 108 369
imp 237 1900
all 1901
spec 125 51 1384
spec 1902 1 1903
spec 1901 112 1904
imp 1516 369
imp 1632 369
all 1907
spec 1258 127 1384
= 233 227
imp 1910 89
all 1911
imp 1912 89
= 228 5
imp 1914 89
all 1915
imp 1916 89
imp 1917 369
imp 1913 1918
spec 1902 227 1903
spec 1919 127 1920
spec 102 51 1384
mp 1913 1921 1922
mp 1276 1923 1384
mp 1263 1909 1924
spec 1908 5 1925
spec 1906 1 1926
mp 1151 1927 1384
mp 369 1905 1928
mp 533 1929 1384
mp 529 1899 1930
mp 1355 1931 1384
mp 1359 1932 1384
mp 1151 1933 1384
mp 1363 1863 1934
mp 533 1935 1384
mp 1848 1849 1936
intro 1937
mp 1840 1844 1938
intro 1939
intro 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
gen 1947
mp 1382 1839 1948
intro 1949
imp 1421 191
imp 1423 191
imp 1632 1489
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1263 1957
imp 1416 1958
imp 1959 89
imp 1952 1960
imp 1961 89
imp 1962 89
imp 1951 1963
imp 1964 89
imp 1965 1957
imp 1263 1966
imp 1416 1967
imp 1533 191
= 305 281
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 337 1974
imp 1975 89
imp 1976 89
imp 1728 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 237 1982
imp 1528 1983
imp 1984 89
imp 244 1985
imp 1986 89
imp 1987 89
imp 1969 1988
imp 1989 89
imp 1990 1982
imp 237 1991
imp 1528 1992
all 1993
spec 364 127 1384
spec 1994 112 1995
spec 1968 17 1996
mp 1276 1997 1384
mp 529 1998 1384
mp 1355 1999 1384
+ 975 1
= 2001 17
imp 2002 89
all 2003
imp 2004 89
* 17 683
= 1481 2006
imp 2007 89
all 2008
imp 2009 89
+ 2006 1
= 2011 5
imp 2012 89
all 2013
imp 2014 89
imp 2015 1857
imp 2010 2016
= 1597 17
imp 2018 89
all 2019
imp 2020 89
imp 108 1878
imp 2021 2022
all 2023
* 1 389
spec 125 306 1384
spec 2024 2025 2026
spec 2017 5 2027
mp 1338 2028 1384
imp 1505 1104
imp 2030 89
imp 2031 89
imp 259 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 169 1565
imp 2041 89
all 2042
imp 2043 89
imp 2044 1302
all 2045
all 2046
* 112 280
s 2048
+ 2049 1
s 927
* 2051 5
s 2052
= 2050 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 2048
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2047 2067
imp 2068 89
imp 2069 89
imp 259 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 1334 127
imp 2079 89
all 2080
imp 2081 89
s 862
= 169 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 1445
all 2088
all 2089
* 127 862
s 2091
+ 2092 1
s 1449
* 2094 5
s 2095
= 2093 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 2091
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
imp 2109 89
imp 2090 2110
imp 2111 89
imp 2112 89
imp 259 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1202 1445
all 2122
all 2123
imp 2124 1318
imp 2125 89
imp 2126 89
imp 259 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 2015
imp 2121 2136
imp 2082 2137
imp 1657 2138
= 233 280
imp 2140 89
all 2141
imp 2142 89
= 1481 389
imp 2144 89
all 2145
imp 2146 89
s 1286
= 169 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 1561
all 2153
all 2154
s 1565
* 2156 5
s 2157
= 722 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 127
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 89
imp 2155 2172
imp 2173 89
imp 2174 89
imp 259 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 1428 1561
all 2184
all 2185
imp 2186 1465
imp 2187 89
imp 2188 89
imp 259 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 108
imp 2183 2198
imp 2147 2199
imp 2143 2200
all 2201
= 233 862
imp 2203 89
all 2204
imp 2205 89
= 1597 112
imp 2207 89
all 2208
imp 2209 89
s 1429
= 169 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 1674
all 2216
all 2217
s 2083
* 2219 5
s 2220
= 722 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 127
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 2218 2235
imp 2236 89
imp 2237 89
imp 259 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 1049 1674
all 2247
all 2248
imp 2249 1068
imp 2250 89
imp 2251 89
imp 259 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 108
imp 2246 2261
imp 2210 2262
imp 2206 2263
all 2264
all 2265
= 233 1286
imp 2267 89
all 2268
imp 2269 89
imp 1764 1221
imp 2271 89
imp 2272 89
imp 259 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 1049 1761
all 2282
all 2283
imp 2284 1068
imp 2285 89
imp 2286 89
imp 259 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 108
imp 2281 2296
imp 132 2297
imp 2270 2298
all 2299
all 2300
all 2301
spec 1271 389 1384
spec 2302 304 2303
spec 2266 17 2304
spec 2202 2025 2305
spec 2139 5 2306
spec 1919 389 1920
mp 1913 2308 1922
mp 1416 2309 1384
mp 1540 2307 2310
mp 1395 2311 1384
* 112 862
s 2313
+ 2314 1
= 2315 2096
imp 2316 89
all 2317
imp 2318 89
+ 2101 2313
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 89
imp 2090 2328
imp 2329 89
imp 2330 89
imp 259 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 1476 2339
imp 931 1561
all 2341
all 2342
* 112 1286
s 2344
+ 2345 1
= 2346 940
imp 2347 89
all 2348
imp 2349 89
+ 945 2344
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 2343 2359
imp 2360 89
imp 2361 89
imp 259 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 1728 2370
all 2371
spec 968 389 1384
spec 2372 112 2373
spec 2340 1 2374
mp 1329 2375 1384
mp 2078 2312 2376
mp 2040 2377 1384
mp 2005 2029 2378
intro 2379
mp 1338 1384 1384
intro 2381
intro 2382
mp 1340 1384 2383
intro 2384
dne 2385
mp 1338 2380 2386
intro 2387
mp 1333 1384 1384
intro 2389
intro 2390
mp 1340 1384 2391
intro 2392
dne 2393
mp 1333 2388 2394
intro 2395
mp 1341 1384 1384
intro 2397
intro 2398
mp 1343 1384 2399
intro 2400
dne 2401
mp 1341 2396 2402
intro 2403
mp 1329 1384 1384
intro 2405
intro 2406
mp 1343 1384 2407
intro 2408
dne 2409
mp 1329 2404 2410
intro 2411
mp 1344 2412 1384
mp 1401 1384 2413
intro 2414
gen 2415
mp 1346 2000 2416
intro 2417
dne 2418
intro 2419
intro 2420
intro 2421
intro 2422
intro 2423
gen 2424
gen 2425
gen 2426
gen 2427
gen 2428
mp 1373 1950 2429
intro 2430
= 435 5
imp 2432 89
all 2433
imp 2434 89
imp 192 121
imp 2435 2436
spec 383 5 1384
spec 2437 1 2438
= 1277 127
imp 2440 89
all 2441
imp 2442 89
imp 1428 1302
all 2444
all 2445
= 1334 1451
imp 2447 89
all 2448
imp 2449 89
+ 1456 389
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
imp 2458 89
imp 2446 2459
imp 2460 89
imp 2461 89
imp 259 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1329 2435
imp 2470 2471
imp 2443 2472
= 1417 389
imp 2474 89
all 2475
imp 2476 89
imp 1544 1445
all 2478
all 2479
= 722 1567
imp 2481 89
all 2482
imp 2483 89
+ 1572 127
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2492 89
imp 2480 2493
imp 2494 89
imp 2495 89
imp 259 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 1476 380
imp 2504 2505
imp 2477 2506
all 2507
= 1529 112
imp 2509 89
all 2510
imp 2511 89
= 169 1429
imp 2513 89
all 2514
imp 2515 89
imp 2516 1561
all 2517
all 2518
* 2083 5
s 2520
= 722 2521
imp 2522 89
all 2523
imp 2524 89
* 1 2521
+ 2526 127
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2525 2532
imp 2533 89
imp 2534 89
imp 2519 2535
imp 2536 89
imp 2537 89
imp 259 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 1049 1561
all 2547
all 2548
imp 2549 1068
imp 2550 89
imp 2551 89
imp 259 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 380
imp 2546 2561
imp 2512 2562
all 2563
all 2564
imp 1677 1221
imp 2566 89
imp 2567 89
imp 259 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2260 380
imp 2576 2577
imp 132 2578
all 2579
all 2580
all 2581
spec 1253 127 1384
spec 2582 112 2583
spec 2565 17 2584
spec 2508 5 2585
spec 2473 1 2586
mp 132 2587 1384
mp 1232 2588 1384
mp 1246 2589 1384
mp 380 2439 2590
= 0 1
imp 2592 89
imp 369 2593
spec 189 0 1384
spec 2594 1 2595
imp 1329 369
mp 1263 1909 1384
spec 1908 17 2598
spec 2597 1 2599
mp 1246 2600 1384
mp 369 2596 2601
= 1 5
refl 1
law 2604
subst 2603 1 0 1384 2605
mp 2592 2602 2606
intro 2607
mp 192 2591 2608
intro 2609
intro 2610
intro 2611
intro 2612
gen 2613
gen 2614
gen 2615
gen 2616
gen 2617
mp 1272 2431 2618
intro 2619
imp 1045 369
all 2621
imp 1256 2622
all 2623
imp 1017 369
all 2625
ind 1256
imp 388 912
all 2628
all 2629
imp 2630 1006
imp 2631 89
imp 2632 89
imp 259 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 1018
spec 1020 5 1384
spec 2642 1 2643
mp 1017 2644 1384
subst 2603 1 51 2645 2605
spec 92 51 1384
subst 369 51 1 2646 2647
intro 2648
gen 2649
mp 2626 2627 2650
= 169 1449
imp 2652 89
all 2653
imp 2654 89
imp 2655 300
all 2656
all 2657
s 723
* 2659 5
s 2660
= 305 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 112
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 2658 2675
imp 2676 89
imp 2677 89
imp 259 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 1205 1318
imp 2687 89
imp 2688 89
imp 259 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
* 1 127
= 5 2698
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2686 2705
imp 931 1137
all 2707
all 2708
imp 2709 1034
imp 2710 89
imp 2711 89
imp 259 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 5 2025
imp 2721 89
imp 1516 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2720 2727
all 2728
spec 1090 17 1384
spec 2729 5 2730
spec 2706 1 2731
mp 1045 2732 1384
= 1 17
mp 1081 1384 1384
intro 2735
intro 2736
mp 1083 1384 2737
intro 2738
dne 2739
refl 5
law 2741
subst 2734 5 1080 2740 2742
spec 433 1 1384
spec 432 112 2744
imp 2697 369
spec 2746 1 1384
mp 1079 1384 1384
intro 2748
intro 2749
mp 1083 1384 2750
intro 2751
dne 2752
mp 1079 2747 2753
mp 369 2745 2754
mp 529 2755 1384
subst 369 1080 5 2743 2756
mp 237 1384 2757
intro 2758
gen 2759
mp 1086 2733 2760
intro 2761
dne 2762
intro 2763
gen 2764
intro 2765
gen 2766
mp 2624 2651 2767
intro 2768
gen 2769
mp 1259 2620 2770
intro 2771
imp 1632 89
all 2773
imp 1728 89
all 2775
imp 2776 89
spec 973 389 1384
spec 2777 1 2778
* 127 1
= 2780 112
imp 2781 89
all 2782
imp 2783 89
* 389 1
= 2785 5
imp 2786 89
all 2787
imp 2788 89
imp 1448 2459
imp 2790 89
imp 2791 89
imp 259 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
* 260 112
s 2801
+ 2802 1
= 2803 1451
imp 2804 89
all 2805
imp 2806 89
+ 1456 2801
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 89
imp 1448 2816
imp 2817 89
imp 2818 89
imp 259 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
* 683 127
s 2828
+ 2829 1
= 2830 1567
imp 2831 89
all 2832
imp 2833 89
+ 1572 2828
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 2842 89
imp 1564 2843
imp 2844 89
imp 2845 89
imp 259 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
* 127 5
= 2855 1
imp 1592 2856
imp 2854 2857
imp 2516 1674
all 2859
all 2860
imp 2861 2535
imp 2862 89
imp 2863 89
imp 259 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 305 2521
imp 2873 89
all 2874
imp 2875 89
+ 2526 112
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2861 2885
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
imp 2896 104
imp 2872 2897
all 2898
imp 2284 1104
imp 2900 89
imp 2901 89
imp 259 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2295 104
imp 2910 2911
all 2912
all 2913
spec 1120 260 1384
spec 2914 127 2915
spec 2899 435 2916
spec 2858 17 2917
imp 676 1561
all 2919
all 2920
* 304 5
s 2922
= 2830 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 2828
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2921 2937
imp 2938 89
imp 2939 89
imp 259 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
+ 1429 683
= 169 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 1561
all 2954
all 2955
* 683 112
s 2957
+ 2958 1
+ 862 389
s 2960
* 2961 5
s 2962
= 2959 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 2957
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2956 2977
imp 2978 89
imp 2979 89
imp 259 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2560 2988
+ 1545 260
= 169 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 1674
all 2995
all 2996
* 280 112
s 2998
+ 2999 1
+ 1286 127
s 3001
* 3002 5
s 3003
= 3000 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 2998
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 89
imp 2997 3018
imp 3019 89
imp 3020 89
imp 259 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 1810 3029
all 3030
= 1481 1567
imp 3032 89
all 3033
imp 3034 89
+ 1572 260
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 2480 3044
imp 3045 89
imp 3046 89
imp 259 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 2519 2885
imp 3056 89
imp 3057 89
imp 259 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 264 1761
all 3067
all 3068
imp 3069 322
imp 3070 89
imp 3071 89
imp 259 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
+ 1658 260
= 169 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 1761
all 3086
all 3087
+ 1429 127
s 3089
* 3090 5
s 3091
= 1162 3092
imp 3093 89
all 3094
imp 3095 89
* 1 3092
+ 3097 1160
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
imp 3105 89
imp 3088 3106
imp 3107 89
imp 3108 89
imp 259 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3080 3117
all 3118
all 3119
imp 3066 3120
v n15
* 5 3122
s 3123
+ 3124 1
= 3125 286
imp 3126 89
all 3127
imp 3128 89
+ 291 3123
= 127 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 279 3137
imp 264 3138
all 3139
all 3140
imp 3141 322
imp 3142 89
imp 3143 89
imp 259 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 1156 3138
all 3153
all 3154
imp 3155 1180
imp 3156 89
imp 3157 89
imp 259 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3152 3166
all 3167
all 3168
imp 1810 3169
all 3170
spec 1197 260 1384
spec 3171 389 3172
spec 3121 112 3173
mp 3055 3174 1384
spec 3031 5 3175
spec 2989 1 3176
mp 1632 3177 1384
subst 2948 640 127 1384 3178
mp 2827 2918 3179
mp 2800 3180 1384
= 435 435
= 2780 2855
imp 3183 89
spec 3184 1 1384
refl 435
law 3186
mp 3182 3185 3187
intro 3188
subst 2789 435 17 3181 3189
mp 2784 1384 3190
intro 3191
gen 3192
mp 2774 2779 3193
intro 3194
dne 3195
mp 439 1384 3196
intro 3197
gen 3198
mp 131 1384 3199
intro 3200
dne 3201
intro 3202
intro 3203
intro 3204
gen 3205
gen 3206
gen 3207
gen 3208
gen 3209
mp 1254 2772 3210
intro 3211
+ 280 927
= 169 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 1137
all 3218
all 3219
+ 260 306
s 3221
* 3222 5
s 3223
= 1162 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 1160
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3220 3238
imp 3239 89
imp 3240 89
imp 259 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 2720 3249
all 3250
imp 1193 3251
all 3252
imp 388 300
all 3254
all 3255
imp 3256 1006
imp 3257 89
imp 3258 89
imp 259 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
+ 683 0
= 169 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 300
all 3273
all 3274
* 127 112
s 3276
+ 3277 1
+ 389 0
s 3279
* 3280 5
s 3281
= 3278 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 3276
= 17 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
imp 3295 89
imp 3275 3296
imp 3297 89
imp 3298 89
imp 259 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3267 3307
all 3308
ind 1193
+ 280 0
= 169 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 1137
all 3316
all 3317
+ 260 0
s 3319
* 3320 5
s 3321
= 305 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 112
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3318 3336
imp 3337 89
imp 3338 89
imp 259 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
= 1 69
= 70 17
imp 388 1137
all 3350
all 3351
imp 3352 1006
imp 3353 89
imp 3354 89
imp 259 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 1018
spec 1020 112 1384
spec 3364 1 3365
mp 3267 3366 1384
subst 2603 1 51 3367 2605
spec 53 5 1384
subst 3349 51 1 3368 3369
refl 59
law 3371
subst 3348 59 5 3370 3372
imp 676 1137
all 3374
all 3375
= 1334 2923
imp 3377 89
all 3378
imp 3379 89
+ 2928 389
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3388 89
imp 3376 3389
imp 3390 89
imp 3391 89
imp 259 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
+ 17 0
+ 112 0
= 1 3402
add0 17
law 3404
refl 3401
law 3406
subst 3403 3401 17 3405 3407
subst 3400 17 3401 3408 1384
subst 3347 5 59 3373 3409
intro 3410
gen 3411
mp 3309 3310 3412
imp 2655 1302
all 3414
all 3415
imp 3416 2675
imp 3417 89
imp 3418 89
imp 259 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
* 1 260
= 5 3428
imp 3429 89
imp 2135 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3427 3435
imp 931 1445
all 3437
all 3438
imp 3439 1034
imp 3440 89
imp 3441 89
imp 259 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
* 1 683
= 5 3451
imp 3452 89
imp 2560 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3450 3458
all 3459
spec 1090 127 1384
spec 3460 5 3461
spec 3436 1 3462
mp 2720 3463 1384
+ 862 1449
= 169 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 1302
all 3470
all 3471
* 260 127
s 3473
+ 3474 1
+ 683 723
s 3476
* 3477 5
s 3478
= 3475 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 3473
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 89
imp 3472 3493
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
+ 1286 1565
= 169 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 1445
all 3510
all 3511
s 3213
* 3513 5
s 3514
= 305 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 112
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
imp 3528 89
imp 3512 3529
imp 3530 89
imp 3531 89
imp 259 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
* 435 389
* 2855 260
= 3542 1
* 112 2025
* 127 975
= 3545 2780
subst 2734 5 2025 1384 2742
refl 3544
law 3548
subst 3546 2025 5 3547 3549
* 1 935
= 1 3545
= 3545 1
* 1080 389
* 338 1
* 5 2780
= 3555 3556
spec 86 1 1384
spec 85 112 3558
spec 3557 389 3559
= 3542 3428
= 2780 2698
spec 66 112 1384
spec 3562 1 3563
refl 3541
law 3565
subst 3561 435 1080 3564 3566
= 1 3542
* 2855 1
* 127 59
= 3569 3570
* 389 5
* 3572 1
* 389 59
= 3573 3574
all 3575
spec 86 112 1384
spec 3576 1 3577
spec 3571 389 3578
subst 3568 3541 3544 3579 3566
subst 3553 3541 3554 3567 3580
subst 3553 3554 3551 3560 3581
subst 3552 3544 3551 3582 3549
subst 3543 3554 3551 3560 3567
subst 3543 3551 3544 3583 3584
subst 3543 3544 148 3550 3585
imp 676 1445
all 3587
all 3588
* 2828 862
s 3590
+ 3591 1
= 3592 2923
imp 3593 89
all 3594
imp 3595 89
+ 2928 3590
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3589 3605
imp 3606 89
imp 3607 89
imp 259 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
s 133
+ 127 168
+ 389 112
s 3619
= 3620 1
+ 17 127
+ 51 3622
+ 389 304
= 1 3624
= 3624 1
+ 51 17
+ 127 3627
+ 51 112
+ 389 3629
= 3630 1
+ 51 133
+ 51 3619
= 3633 233
+ 1 389
= 1277 3635
spec 15 127 1384
spec 3636 17 3637
refl 3632
law 3639
subst 3634 133 3622 3638 3640
+ 389 233
+ 51 1277
= 3642 3643
+ 260 8
+ 5 1417
= 3645 3646
all 3647
spec 34 127 1384
spec 3648 51 3649
spec 3644 17 3650
subst 3631 3632 3623 3641 3651
= 3624 1277
= 304 1
+ 17 51
+ 1 112
= 113 3656
spec 15 17 1384
spec 3657 51 3658
+ 112 51
= 1 3660
= 3660 1
s 3401
s 3402
= 3664 193
refl 3663
law 3666
subst 3665 3401 17 3405 3667
addS 17 0
law 3669
subst 3662 3663 168 3668 3670
refl 3655
law 3672
subst 3661 3655 168 3671 3673
subst 3654 3655 3627 3659 3674
refl 3618
law 3676
subst 3653 168 3627 3675 3677
subst 3626 3628 3623 3652 3678
subst 3625 3618 3623 3679 3677
+ 3622 51
+ 112 389
+ 3682 51
= 3683 1
+ 51 127
+ 17 3685
+ 112 233
+ 51 113
= 3687 3688
+ 127 8
+ 5 128
= 3690 3691
all 3692
spec 34 17 1384
spec 3693 51 3694
spec 3689 127 3695
+ 127 51
+ 17 3697
+ 389 51
+ 112 3699
= 3700 113
spec 3636 51 3637
refl 3698
law 3703
subst 3701 3697 3685 3702 3704
+ 3682 1
+ 112 1277
= 3706 3707
+ 127 5
+ 3709 1
= 3710 3690
all 3711
spec 23 17 1384
spec 3712 127 3713
spec 3708 51 3714
subst 3684 3698 3686 3705 3715
subst 3684 3686 3623 3696 3716
s 3622
= 1 3683
+ 3622 0
s 3720
+ 3682 0
s 3722
= 3723 193
add0 3622
law 3725
refl 3721
law 3727
subst 3724 3720 3622 3726 3728
addS 3622 0
law 3730
subst 3684 3721 3718 3729 3731
refl 3681
law 3733
subst 3719 3681 3718 3732 3734
= 3620 193
refl 3617
law 3737
subst 3736 133 3622 3638 3738
subst 3621 3718 3681 3735 3739
subst 3621 3681 3623 3717 3740
subst 3621 3623 3618 3680 3741
+ 862 683
= 169 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 1302
all 3748
all 3749
+ 683 389
s 3751
* 3752 5
s 3753
= 2803 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 2801
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
imp 3767 89
imp 3750 3768
imp 3769 89
imp 3770 89
imp 259 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
+ 1286 280
= 169 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 1445
all 3785
all 3786
s 1152
* 3788 5
s 3789
= 305 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 112
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3803 89
imp 3787 3804
imp 3805 89
imp 3806 89
imp 259 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
s 3780
= 169 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 1445
all 3821
all 3822
s 3788
* 3824 5
s 3825
= 2315 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 2313
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3823 3840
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
imp 3815 3851
spec 2372 133 2373
spec 3852 435 3853
= 2959 3790
imp 3855 89
all 3856
imp 3857 89
+ 3795 2957
= 17 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
imp 3866 89
imp 3787 3867
imp 3868 89
imp 3869 89
imp 259 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 2135 3878
spec 3879 1 1384
mp 1516 3880 1384
mp 3779 3854 3881
subst 3616 3617 3618 3742 3882
subst 3540 3541 148 3586 3883
intro 3884
mp 2721 1384 1384
intro 3886
intro 3887
mp 2723 1384 3888
intro 3889
dne 3890
mp 2721 3885 3891
intro 3892
mp 1516 1384 1384
intro 3894
intro 3895
mp 2723 1384 3896
intro 3897
dne 3898
mp 1516 3893 3899
intro 3900
mp 2724 3901 1384
mp 3504 1384 3902
intro 3903
gen 3904
mp 2726 3464 3905
intro 3906
dne 3907
intro 3908
gen 3909
intro 3910
gen 3911
mp 3253 3413 3912
intro 3913
gen 3914
gen 3915
gen 3916
mp 1198 3212 3917
intro 3918
= 722 2661
imp 3920 89
all 3921
imp 3922 89
+ 2666 127
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
imp 2658 3932
imp 3933 89
imp 3934 89
imp 259 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 2686 104
imp 3943 3944
all 3945
all 3946
imp 1119 3947
all 3948
= 722 246
imp 3950 89
all 3951
imp 3952 89
+ 251 127
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3961 89
imp 2630 3962
imp 3963 89
imp 3964 89
imp 259 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 2641 104
imp 3973 3974
all 3975
all 3976
ind 1119
= 17 1
imp 3267 1018
spec 1020 17 1384
spec 3980 1 3981
mp 2641 3982 1384
subst 2603 1 51 3983 2605
spec 3980 5 3981
mp 3973 3985 1384
subst 3979 51 1 3984 3986
intro 3987
intro 3988
gen 3989
gen 3990
mp 3977 3978 3991
= 17 2698
imp 3993 89
imp 2697 3994
imp 3995 89
imp 3996 89
all 3997
imp 2044 1137
all 3999
all 4000
= 305 2053
imp 4002 89
all 4003
imp 4004 89
+ 2058 112
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 4001 4014
imp 4015 89
imp 4016 89
imp 259 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 2446 1465
imp 4026 89
imp 4027 89
imp 259 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 2722
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4025 4041
imp 931 1302
all 4043
all 4044
imp 4045 1034
imp 4046 89
imp 4047 89
imp 259 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 1049 1445
all 4057
all 4058
imp 4059 1068
imp 4060 89
imp 4061 89
imp 259 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 3430
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4056 4075
all 4076
spec 1090 112 1384
spec 4077 17 4078
spec 4042 5 4079
mp 3943 4080 1384
= 17 2025
imp 4082 89
imp 4036 4083
imp 4084 89
imp 4085 89
all 4086
= 722 2053
imp 4088 89
all 4089
imp 4090 89
+ 2058 127
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 89
imp 4001 4100
imp 4101 89
imp 4102 89
imp 259 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 2087 1302
all 4112
all 4113
= 305 2096
imp 4115 89
all 4116
imp 4117 89
+ 2101 112
= 17 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 4126 89
imp 4114 4127
imp 4128 89
imp 4129 89
imp 259 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 2480 1581
imp 4139 89
imp 4140 89
imp 259 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 3430
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4138 4154
spec 3460 112 3461
spec 4155 5 4156
mp 4111 4157 1384
= 112 17
= 127 1
* 17 260
= 4161 1
= 1 112
mp 4082 1384 1384
intro 4164
intro 4165
mp 4084 1384 4166
intro 4167
dne 4168
refl 17
law 4170
subst 4163 17 2025 4169 4171
= 4161 3428
= 722 1451
imp 4174 89
all 4175
imp 4176 89
+ 1456 127
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 2446 4186
imp 4187 89
imp 4188 89
imp 259 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
= 1334 1567
imp 4198 89
all 4199
imp 4200 89
+ 1572 389
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 4209 89
imp 2480 4210
imp 4211 89
imp 4212 89
imp 259 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4149 3979
imp 4221 4222
imp 3066 104
imp 2546 4224
all 4225
spec 4226 5 1384
spec 4223 1 4227
= 112 390
imp 4229 89
imp 4197 4230
mp 4197 1384 1384
intro 4232
intro 4233
mp 4231 1384 4234
intro 4235
dne 4236
mp 4197 4228 4237
mp 4036 1384 1384
intro 4239
intro 4240
mp 4084 1384 4241
intro 4242
dne 4243
mp 4036 4238 4244
refl 390
law 4246
subst 4173 5 1 4245 4247
subst 4162 2025 17 4172 4248
mp 4229 1384 1384
intro 4250
intro 4251
mp 4231 1384 4252
intro 4253
dne 4254
subst 4160 390 17 4249 4255
mp 4159 1384 4256
intro 4257
gen 4258
mp 4087 4158 4259
intro 4260
dne 4261
mp 37 1384 4262
intro 4263
gen 4264
mp 3998 4081 4265
intro 4266
dne 4267
intro 4268
intro 4269
gen 4270
gen 4271
intro 4272
gen 4273
mp 3949 3992 4274
gen 4275
mp 1121 3919 4276
intro 4277
imp 3998 89
= 112 2025
imp 4280 89
imp 4036 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
* 723 17
s 4287
= 7 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 5
= 112 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
all 4302
= 389 272
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 270 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
all 4313
spec 505 5 1384
spec 4314 1 4315
spec 503 112 4316
= 127 3428
imp 4318 89
imp 4149 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
spec 4322 1 1384
= 127 252
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 250 4330
imp 4331 89
= 260 272
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 270 4337
imp 4338 89
= 260 1129
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 1128 4344
imp 4345 89
imp 4339 4346
imp 1202 4347
all 4348
all 4349
= 169 1207
imp 4351 89
all 4352
imp 4353 89
+ 1212 17
= 127 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4350 4363
imp 4364 89
imp 4365 89
imp 4332 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
spec 4034 17 1384
* 51 17
s 4373
= 228 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 51
= 112 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
* 284 127
s 4388
= 283 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 281
= 389 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 886 4402
imp 1049 4403
all 4404
all 4405
imp 4406 4302
imp 4407 89
imp 4408 89
imp 4387 4409
imp 4410 89
spec 4369 5 1384
mp 4387 1384 1384
= 305 1565
imp 4414 89
all 4415
imp 4416 89
= 7 549
imp 4418 89
all 4419
imp 4420 89
* 1 549
+ 4422 5
= 260 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
s 304
* 4431 389
s 4432
= 1124 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 1122
= 260 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4430 4446
imp 4417 4447
* 284 260
s 4449
= 1289 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 1287
= 683 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 692 4463
imp 2087 4464
all 4465
spec 4466 5 1384
spec 4448 1 4467
= 1529 1449
imp 4469 89
all 4470
imp 4471 89
= 305 280
imp 4473 89
all 4474
imp 4475 89
= 1646 5
imp 4477 89
all 4478
imp 4479 89
= 305 5
imp 4481 89
all 4482
imp 4483 89
imp 4480 4484
imp 4476 4485
= 722 17
imp 4487 89
all 4488
imp 4489 89
imp 108 1363
imp 4490 4491
all 4492
spec 125 6 1384
spec 4493 260 4494
spec 4486 927 4495
mp 1049 4496 1384
spec 102 260 1384
mp 4472 4497 4498
mp 2655 4468 4499
mp 886 4500 1384
intro 4501
intro 4502
gen 4503
gen 4504
mp 4406 1384 4505
mp 4301 4506 1384
intro 4507
mp 4408 4413 4508
intro 4509
mp 4411 4412 4510
intro 4511
mp 4371 4372 4512
intro 4513
mp 4036 1384 4514
* 2659 17
s 4516
= 977 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 975
= 112 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
= 722 4517
imp 4531 89
all 4532
imp 4533 89
+ 4522 127
= 112 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
* 2051 112
s 4543
= 1334 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 389
= 127 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
= 7 4544
imp 4558 89
all 4559
imp 4560 89
+ 4549 5
= 127 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 4160
imp 4557 4570
* 2094 127
s 4572
= 169 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 17
= 389 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
= 7 4573
imp 4587 89
all 4588
imp 4589 89
+ 4578 5
= 389 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 104
imp 4586 4599
all 4600
= 169 549
imp 4602 89
all 4603
imp 4604 89
+ 4422 17
= 260 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4430 104
imp 4613 4614
all 4615
all 4616
= 683 627
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 625 4622
imp 4623 89
= 683 776
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 775 4629
imp 4630 89
imp 4631 104
imp 4624 4632
all 4633
all 4634
all 4635
spec 789 17 1384
spec 4636 5 4637
spec 4617 306 4638
spec 4601 112 4639
spec 4571 2025 4640
mp 4542 4641 1384
= 1334 723
imp 4643 89
all 4644
imp 4645 89
= 1481 927
imp 4647 89
all 4648
imp 4649 89
* 927 112
s 4651
= 7 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 5
= 127 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
= 899 4544
imp 4666 89
all 4667
imp 4668 89
+ 4549 897
= 127 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4665 4677
imp 4650 4678
imp 2655 4403
all 4680
spec 4681 127 1384
spec 4679 1 4682
spec 92 306 1384
mp 4646 4683 4684
mp 4301 4685 1384
mp 4530 4642 4686
mp 4280 4515 4687
intro 4688
mp 4283 4325 4689
intro 4690
mp 4324 1384 4691
intro 4692
gen 4693
mp 4303 4317 4694
intro 4695
dne 4696
intro 4697
mp 1033 1384 1384
intro 4699
intro 4700
mp 1035 1384 4701
intro 4702
dne 4703
mp 1033 4698 4704
intro 4705
mp 934 1384 1384
intro 4707
intro 4708
mp 1035 1384 4709
intro 4710
dne 4711
mp 934 4706 4712
intro 4713
mp 1036 1384 1384
intro 4715
intro 4716
mp 1038 1384 4717
intro 4718
dne 4719
mp 1036 4714 4720
intro 4721
mp 259 1384 1384
intro 4723
intro 4724
mp 1038 1384 4725
intro 4726
dne 4727
mp 259 4722 4728
intro 4729
mp 1039 4730 1384
mp 4286 1384 4731
intro 4732
gen 4733
mp 1041 1384 4734
intro 4735
dne 4736
mp 4279 1384 4737
intro 4738
gen 4739
mp 1044 1384 4740
intro 4741
dne 4742
intro 4743
gen 4744
gen 4745
gen 4746
mp 1091 4278 4747
intro 4748
= 5 51
= 17 51
= 722 4374
imp 4752 89
all 4753
imp 4754 89
+ 4379 127
= 112 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
= 7 4374
imp 4764 89
all 4765
imp 4766 89
+ 4379 5
= 112 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
= 112 1
imp 4775 4776
imp 4763 4777
* 51 112
s 4779
= 169 4780
imp 4781 89
all 4782
imp 4783 89
* 1 4780
+ 4785 17
= 127 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
= 7 4780
imp 4794 89
all 4795
imp 4796 89
+ 4785 5
= 127 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 4805 104
imp 4793 4806
all 4807
= 260 627
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 625 4813
imp 4814 89
= 260 776
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 775 4820
imp 4821 89
imp 4822 104
imp 4815 4823
all 4824
all 4825
all 4826
spec 789 5 1384
spec 4827 1 4828
spec 787 0 4829
spec 4808 17 4830
spec 4778 51 4831
mp 1005 4832 1384
mp 259 4833 1384
intro 4834
mp 1005 1384 1384
intro 4836
intro 4837
mp 1007 1384 4838
intro 4839
dne 4840
mp 1005 4835 4841
intro 4842
mp 993 1384 1384
intro 4844
intro 4845
mp 1007 1384 4846
intro 4847
dne 4848
mp 993 4843 4849
intro 4850
mp 1008 1384 1384
intro 4852
intro 4853
mp 1010 1384 4854
intro 4855
dne 4856
mp 1008 4851 4857
intro 4858
mp 1010 1384 4725
intro 4860
dne 4861
mp 259 4859 4862
intro 4863
mp 1011 4864 1384
mp 4751 1384 4865
intro 4866
gen 4867
mp 1013 1384 4868
intro 4869
dne 4870
mp 4750 1384 4871
intro 4872
gen 4873
mp 1016 1384 4874
intro 4875
dne 4876
intro 4877
gen 4878
gen 4879
mp 1021 4749 4880
intro 4881
imp 1045 89
all 4883
imp 4884 89
imp 972 4885
all 4886
imp 1017 89
all 4888
imp 4889 89
ind 972
spec 4888 51 1384
spec 420 1 1384
mp 420 4892 4893
intro 4894
mp 4890 4891 4895
imp 2686 89
all 4897
imp 4898 89
* 1 17
spec 4897 4900 1384
* 112 260
s 4902
+ 4903 1
= 4904 2661
imp 4905 89
all 4906
imp 4907 89
+ 2666 4902
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
imp 4916 89
imp 2658 4917
imp 4918 89
imp 4919 89
imp 259 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 1079 4928
* 112 683
s 4930
+ 4931 1
= 4932 940
imp 4933 89
all 4934
imp 4935 89
+ 945 4930
= 17 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 2709 4945
imp 4946 89
imp 4947 89
imp 259 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 1151 4956
all 4957
spec 968 17 1384
spec 4958 5 4959
spec 4929 1 4960
mp 926 4961 1384
mp 965 4901 4962
intro 4963
mp 4899 1384 4964
intro 4965
gen 4966
mp 971 1384 4967
intro 4968
dne 4969
intro 4970
gen 4971
mp 4887 4896 4972
gen 4973
mp 974 4882 4974
intro 4975
* 127 260
s 4977
+ 4978 1
= 4979 2661
imp 4980 89
all 4981
imp 4982 89
+ 2666 4977
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 2658 4992
imp 4993 89
imp 4994 89
imp 259 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
* 389 683
s 5004
+ 5005 1
= 5006 2053
imp 5007 89
all 5008
imp 5009 89
+ 2058 5004
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 4001 5019
imp 5020 89
imp 5021 89
imp 259 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 7 546
imp 5031 89
all 5032
imp 5033 89
* 1 546
+ 5035 5
= 260 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 279
imp 2044 5044
all 5045
all 5046
imp 5047 89
imp 5018 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 692 279
imp 2087 5056
all 5057
all 5058
imp 5059 89
imp 4126 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
* 17 127
= 862 831
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 829 5074
imp 5075 89
imp 5076 279
imp 264 5077
all 5078
all 5079
imp 5080 89
imp 321 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
all 5089
all 5090
spec 854 5 1384
spec 5091 1 5092
spec 852 304 5093
spec 5068 5069 5094
* 260 280
s 5096
+ 5097 1
= 5098 2096
imp 5099 89
all 5100
imp 5101 89
+ 2101 5096
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 4114 5111
imp 5112 89
imp 5113 89
imp 259 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 2152 1445
all 5123
all 5124
* 683 862
s 5126
+ 5127 1
= 5128 2158
imp 5129 89
all 5130
imp 5131 89
+ 2163 5126
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 89
imp 5125 5141
imp 5142 89
imp 5143 89
imp 259 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
= 112 252
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 250 5157
imp 5158 89
= 389 1294
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 1293 5164
imp 5165 89
imp 4310 5166
imp 2087 5167
all 5168
all 5169
= 112 5103
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5102 5175
imp 5176 89
imp 5177 89
imp 5170 5178
imp 5179 89
imp 5180 89
imp 5159 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
spec 5150 5 1384
spec 5184 1 1384
= 228 4780
imp 5189 89
all 5190
imp 5191 89
+ 4785 51
= 127 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
= 233 927
imp 5201 89
all 5202
imp 5203 89
= 233 1449
imp 5205 89
all 5206
imp 5207 89
* 51 127
s 5209
= 7 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 5
= 389 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
imp 5223 4775
imp 5208 5224
spec 5046 0 1384
spec 5225 51 5226
spec 425 389 1384
mp 5204 5227 5228
mp 5200 5229 1384
mp 259 1384 5230
= 5 683
imp 5232 89
* 284 389
s 5234
= 1124 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 1122
= 260 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
+ 284 1
= 5249 1565
imp 5250 89
all 5251
imp 5252 89
+ 4431 1
= 5254 2083
imp 5255 89
all 5256
imp 5257 89
* 4431 260
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 683 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
* 4431 127
s 5274
= 7 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 5
= 389 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5273 5288
imp 5258 5289
* 1 280
imp 838 5043
imp 2152 5292
all 5293
spec 5294 6 1384
spec 5290 5291 5295
= 5254 6
imp 5297 89
all 5298
imp 5299 89
imp 4484 5300
spec 175 6 1384
spec 5301 683 5302
mp 1202 5303 1384
mp 5253 5296 5304
= 305 862
imp 5306 89
all 5307
imp 5308 89
* 304 260
s 5310
= 7 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 5
= 683 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
= 1289 5260
imp 5325 89
all 5326
imp 5327 89
+ 5265 1287
= 683 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5324 5336
imp 5309 5337
* 284 683
s 5339
= 1432 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 1430
= 280 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
imp 838 5353
imp 1544 5354
all 5355
spec 5356 5 1384
spec 5338 1 5357
mp 1202 5358 1384
all 5294
imp 2215 872
all 5361
all 5362
= 305 2083
imp 5364 89
all 5365
imp 5366 89
imp 783 5324
imp 5367 5368
imp 5363 5369
s 1545
= 169 5371
imp 5372 89
all 5373
imp 5374 89
* 168 862
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 1286 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 838
imp 5375 5391
all 5392
all 5393
imp 5043 838
imp 2152 5395
imp 5394 5396
all 5397
* 168 1286
s 5399
= 7 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 5
= 1429 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
imp 5413 871
imp 676 5414
all 5415
all 5416
imp 692 871
imp 879 5418
imp 5417 5419
all 5420
all 5421
* 168 1429
s 5423
= 7 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 5
= 1545 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
= 1286 685
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 682 5442
imp 5443 89
imp 5437 5444
imp 676 5445
all 5446
all 5447
= 280 802
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 800 5453
imp 5454 89
imp 5455 5390
imp 879 5456
imp 5448 5457
all 5458
all 5459
all 5460
* 168 1545
s 5462
= 7 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 5
= 1658 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
imp 5476 692
imp 676 5477
all 5478
all 5479
imp 886 5413
imp 879 5481
imp 5480 5482
all 5483
all 5484
all 5485
all 5486
= 1745 864
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 861 5492
imp 5493 89
imp 5494 692
imp 676 5495
all 5496
all 5497
= 1545 685
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 682 5503
imp 5504 89
imp 886 5505
imp 879 5506
imp 5498 5507
all 5508
all 5509
all 5510
all 5511
all 5512
spec 895 389 1384
spec 5513 127 5514
spec 5487 112 5515
spec 5461 17 5516
spec 5422 1449 5517
spec 5398 5 5518
spec 5370 1 5519
mp 5360 5520 1384
mp 2044 5521 1384
mp 279 5522 1384
mp 5043 5359 5523
mp 5248 5305 5524
intro 5525
= 25 280
imp 5527 89
all 5528
imp 5529 89
imp 3979 89
imp 5531 4484
imp 121 5532
spec 210 5 1384
spec 5533 683 5534
= 305 6
imp 5536 89
all 5537
imp 5538 89
imp 5539 121
spec 449 5 1384
spec 5540 683 5541
mp 2044 5542 1384
mp 5530 5535 5543
mp 5233 5544 1384
mp 1202 5526 5545
mp 1136 1384 5546
intro 5547
* 17 1286
s 5549
+ 5550 1
s 6
* 5552 127
s 5553
= 5551 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 5549
= 389 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
subst 2734 5 683 1384 2742
* 2219 127
s 5569
= 1289 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 1287
= 389 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
* 1565 112
s 5584
= 7 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 5
= 127 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
= 1597 5585
imp 5599 89
all 5600
imp 5601 89
+ 5590 683
= 127 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
* 2083 127
s 5611
= 1693 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 280
= 389 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
= 7 5612
imp 5626 89
all 5627
imp 5628 89
+ 5617 5
= 389 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
= 683 1
imp 5637 5638
imp 5625 5639
* 2148 389
s 5641
= 169 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 17
= 260 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
= 7 5642
imp 5656 89
all 5657
imp 5658 89
+ 5647 5
= 260 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
imp 5667 104
imp 5655 5668
all 5669
= 169 5311
imp 5671 89
all 5672
imp 5673 89
+ 5316 17
= 683 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5324 104
imp 5682 5683
all 5684
all 5685
= 280 627
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 625 5691
imp 5692 89
= 280 776
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 775 5698
imp 5699 89
imp 5700 104
imp 5693 5701
all 5702
all 5703
all 5704
spec 789 112 1384
spec 5705 17 5706
spec 5686 683 5707
spec 5670 260 5708
spec 5640 1 5709
* 1565 389
s 5711
= 1597 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 683
= 260 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 1693 1565
imp 5726 89
all 5727
imp 5728 89
+ 2083 1
= 5730 2083
imp 5731 89
all 5732
imp 5733 89
* 2083 260
s 5735
= 7 5736
imp 5737 89
all 5738
imp 5739 89
* 1 5736
+ 5741 5
= 683 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5740 5747
imp 5748 89
imp 5749 5637
imp 5734 5750
spec 5294 683 1384
spec 5751 260 5752
spec 92 1449 1384
mp 5729 5753 5754
mp 5725 5755 1384
mp 5610 5710 5756
= 169 590
imp 5758 89
all 5759
imp 5760 89
* 1 590
+ 5762 17
= 389 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
subst 5770 5 683 1384 1384
mp 5598 5757 5771
subst 5583 260 1 5772 1384
subst 5567 683 5 5568 5773
mp 1136 1384 5774
intro 5775
mp 5233 5548 5776
intro 5777
dne 5778
intro 5779
intro 5780
gen 5781
gen 5782
mp 4001 1384 5783
mp 5018 5784 1384
intro 5785
mp 5021 5231 5786
intro 5787
mp 5024 5188 5788
intro 5789
mp 5186 5187 5790
intro 5791
intro 5792
mp 5047 1384 1384
intro 5794
intro 5795
mp 5049 1384 5796
intro 5797
dne 5798
mp 5047 5793 5799
intro 5800
mp 5018 1384 1384
intro 5802
intro 5803
mp 5049 1384 5804
intro 5805
dne 5806
mp 5018 5801 5807
intro 5808
mp 5050 5809 1384
mp 5152 1384 5810
intro 5811
gen 5812
mp 5052 1384 5813
intro 5814
dne 5815
mp 5122 1384 5816
intro 5817
gen 5818
mp 5055 5095 5819
intro 5820
dne 5821
intro 5822
mp 321 1384 1384
intro 5824
intro 5825
mp 916 1384 5826
intro 5827
dne 5828
mp 321 5823 5829
intro 5830
mp 915 1384 1384
intro 5832
intro 5833
mp 916 1384 5834
intro 5835
dne 5836
mp 915 5831 5837
intro 5838
mp 917 1384 1384
intro 5840
intro 5841
mp 919 1384 5842
intro 5843
dne 5844
mp 917 5839 5845
intro 5846
mp 919 1384 4725
intro 5848
dne 5849
mp 259 5847 5850
intro 5851
mp 920 5852 1384
mp 5030 1384 5853
intro 5854
gen 5855
mp 922 1384 5856
intro 5857
dne 5858
mp 5003 1384 5859
intro 5860
gen 5861
mp 925 1384 5862
intro 5863
dne 5864
intro 5865
gen 5866
gen 5867
gen 5868
mp 969 4976 5869
intro 5870
* 304 683
s 5872
= 7 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 5
= 280 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5886 89
all 5887
imp 871 89
all 5889
imp 5890 89
= 1286 272
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 270 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
all 5901
spec 505 260 1384
spec 5902 389 5903
spec 5891 5 5904
= 169 5873
imp 5906 89
all 5907
imp 5908 89
+ 5878 17
= 280 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
* 306 280
s 5918
= 7 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 5
= 862 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
* 306 260
s 5933
= 169 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 17
= 683 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
= 7 5934
imp 5948 89
all 5949
imp 5950 89
+ 5939 5
= 683 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 104
imp 5947 5960
* 723 683
s 5962
= 169 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 17
= 280 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
= 7 5963
imp 5977 89
all 5978
imp 5979 89
+ 5968 5
= 280 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 104
imp 5976 5989
all 5990
* 304 280
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 862 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 862 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 104
imp 6006 6019
all 6020
all 6021
= 1286 627
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 625 6027
imp 6028 89
= 1286 776
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 775 6034
imp 6035 89
imp 6036 104
imp 6029 6037
all 6038
all 6039
all 6040
spec 789 389 1384
spec 6041 127 6042
spec 6022 17 6043
spec 5991 1 6044
spec 5961 5 6045
= 305 127
imp 6047 89
all 6048
imp 6049 89
= 722 389
imp 6051 89
all 6052
imp 6053 89
imp 5932 5959
imp 6054 6055
imp 264 5391
all 6057
spec 6058 17 1384
spec 6056 1 6059
mp 6050 6060 1384
mp 5886 6061 1384
mp 4430 6046 6062
mp 4613 6063 1384
subst 5932 1 5 6064 1384
mp 5917 1384 6065
intro 6066
gen 6067
mp 5888 5905 6068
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
mp 896 5871 6081
intro 6082
imp 533 454
imp 369 6084
all 6085
+ 389 17
+ 6087 1
= 6088 5
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 89
imp 369 6096
imp 6097 89
imp 6098 89
all 6099
+ 260 112
+ 6101 1
= 6102 5
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 457 6107
imp 6108 89
imp 6109 89
imp 369 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
spec 467 113 1384
spec 6115 5 6116
imp 871 279
imp 1049 6118
all 6119
all 6120
imp 6121 89
imp 1103 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 838 809
imp 264 6131
all 6132
all 6133
imp 6134 89
all 6135
= 1277 5
imp 6137 89
all 6138
imp 6139 89
imp 1333 454
imp 369 6141
all 6142
= 1417 5
imp 6144 89
all 6145
imp 6146 89
imp 871 809
imp 1049 6148
all 6149
all 6150
imp 6151 89
all 6152
imp 6153 89
imp 6147 6154
imp 6143 6155
imp 369 6156
= 1529 5
imp 6158 89
all 6159
imp 6160 89
imp 5390 809
imp 676 6162
all 6163
all 6164
imp 6165 89
all 6166
imp 6167 89
imp 6161 6168
imp 457 6169
imp 369 6170
all 6171
= 1429 685
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 682 6177
imp 6178 89
imp 6179 809
imp 676 6180
all 6181
all 6182
imp 6183 89
all 6184
imp 6185 89
imp 4480 6186
imp 457 6187
imp 369 6188
all 6189
all 6190
spec 822 127 1384
spec 6191 112 6192
spec 6172 17 6193
spec 6157 1 6194
mp 369 6195 1384
mp 6086 6196 1384
= 1277 6087
imp 6198 89
all 6199
imp 6200 89
= 1417 6101
imp 6202 89
all 6203
imp 6204 89
imp 6106 6147
imp 6205 6206
= 1529 17
imp 6208 89
all 6209
imp 6210 89
imp 108 6161
imp 6211 6212
all 6213
spec 125 127 1384
spec 6214 3709 6215
spec 6207 1 6216
= 3709 3709
spec 6199 5 1384
refl 3709
law 6220
mp 6218 6219 6221
intro 6222
mp 6201 6217 6223
mp 6092 6224 1384
mp 6140 6197 6225
= 1334 1207
imp 6227 89
all 6228
imp 6229 89
+ 1212 389
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 5390 279
imp 1202 6239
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
* 723 112
s 6252
= 722 6253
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
= 127 5036
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 5034 6271
imp 6272 89
= 112 5036
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 5034 6278
imp 6279 89
imp 6273 6280
imp 1049 6281
all 6282
all 6283
imp 6284 89
imp 6266 6285
imp 6286 89
imp 6287 89
all 6288
imp 1333 581
imp 369 6290
all 6291
imp 1480 662
imp 369 6293
all 6294
* 927 127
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
= 389 685
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 682 6315
imp 6316 89
imp 6317 699
imp 1202 6318
all 6319
all 6320
imp 6321 89
imp 6310 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 337 6327
imp 6295 6328
imp 658 6329
imp 337 537
imp 369 6331
all 6332
= 5 4606
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 4605 6338
imp 6339 89
= 260 831
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 829 6345
imp 6346 89
= 112 831
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 829 6352
imp 6353 89
imp 6347 6354
imp 676 6355
all 6356
all 6357
imp 6358 89
imp 6340 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 533 6364
imp 6333 6365
imp 529 6366
all 6367
spec 715 1 1384
spec 714 5 6369
spec 6368 112 6370
spec 6330 17 6371
mp 237 6372 1384
mp 6292 6373 1384
= 6102 17
imp 6375 89
all 6376
imp 6377 89
= 113 6101
imp 6379 89
all 6380
imp 6381 89
+ 683 127
= 128 6383
imp 6384 89
all 6385
imp 6386 89
+ 6383 1
= 6388 5
imp 6389 89
all 6390
imp 6391 89
imp 6392 794
imp 6387 6393
= 1277 17
imp 6395 89
all 6396
imp 6397 89
imp 108 6140
imp 6398 6399
all 6400
spec 125 17 1384
spec 6401 6087 6402
spec 6394 5 6403
+ 17 389
= 6405 6087
spec 6380 389 1384
spec 3657 389 3658
mp 6406 6407 6408
intro 6409
mp 6382 6404 6410
mp 6378 6411 1384
mp 117 6374 6412
= 1481 1451
imp 6414 89
all 6415
imp 6416 89
+ 1456 260
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 5413 279
imp 1428 6426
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
spec 6436 1 1384
imp 871 6280
imp 1049 6440
all 6441
all 6442
imp 6443 89
imp 6266 6444
imp 6445 89
spec 6246 17 1384
mp 6266 1384 1384
= 389 5317
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 5315 6453
imp 6454 89
= 127 5317
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 5315 6460
imp 6461 89
imp 6455 6462
imp 4476 6463
= 389 831
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 829 6469
imp 6470 89
imp 6347 6471
imp 1428 6472
all 6473
spec 6474 5 1384
spec 6464 1 6475
mp 1049 6476 1384
* 304 862
s 6478
= 7 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 5
= 1286 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 6455
imp 4476 6493
imp 5413 6347
imp 1428 6495
all 6496
spec 6497 5 1384
spec 6494 1 6498
mp 1049 6499 1384
mp 871 6500 1384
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
mp 6284 1384 1384
intro 6514
intro 6515
mp 6286 1384 6516
intro 6517
dne 6518
mp 6284 6513 6519
intro 6520
intro 6448
intro 6522
mp 6286 1384 6523
intro 6524
dne 6525
mp 6266 6521 6526
intro 6527
mp 6287 6528 1384
mp 6438 1384 6529
intro 6530
gen 6531
mp 6289 6413 6532
intro 6533
dne 6534
mp 6251 1384 6535
intro 6536
gen 6537
mp 6136 6226 6538
intro 6539
dne 6540
intro 6541
mp 6092 1384 1384
intro 6543
intro 6544
mp 6094 1384 6545
intro 6546
dne 6547
mp 6092 6542 6548
intro 6549
mp 6086 1384 1384
intro 6551
intro 6552
mp 6094 1384 6553
intro 6554
dne 6555
mp 6086 6550 6556
intro 6557
mp 6095 1384 1384
intro 6559
intro 6560
mp 6097 1384 6561
intro 6562
dne 6563
mp 6095 6558 6564
intro 6565
mp 369 1384 1384
intro 6567
intro 6568
mp 6097 1384 6569
intro 6570
dne 6571
mp 369 6566 6572
intro 6573
mp 6098 6574 1384
mp 6130 1384 6575
intro 6576
gen 6577
mp 6100 6117 6578
intro 6579
dne 6580
gen 6581
gen 6582
gen 6583
gen 6584
mp 855 6083 6585
intro 6586
= 169 127
imp 6588 89
all 6589
imp 6590 89
imp 838 6280
imp 6591 6592
all 6593
all 6594
imp 6595 89
all 6596
imp 6597 89
imp 337 6598
all 6599
= 25 17
imp 6601 89
all 6602
imp 6603 89
spec 6599 5 1384
spec 92 5 1384
mp 6604 6605 6606
intro 6607
= 169 306
imp 6609 89
all 6610
imp 6611 89
imp 6612 6592
all 6613
all 6614
imp 6615 89
all 6616
imp 6617 89
imp 588 6618
imp 6599 6619
all 6620
= 2 17
imp 6622 89
all 6623
imp 6624 89
imp 388 810
all 6626
all 6627
imp 6628 89
all 6629
imp 6630 89
imp 6625 6631
ind 6599
= 0 272
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 270 6638
imp 6639 89
imp 5043 6640
imp 388 6641
all 6642
all 6643
spec 6629 0 1384
= 169 17
imp 6646 89
all 6647
imp 6648 89
spec 181 5 1384
= 305 0
imp 6651 89
all 6652
imp 6653 89
imp 97 4484
imp 6654 6655
spec 4493 0 4494
spec 6656 5 6657
mp 388 6658 1384
spec 97 5 1384
mp 6625 6659 6660
mp 6649 6650 6661
intro 6662
dne 6663
intro 6664
intro 6665
gen 6666
gen 6667
mp 6644 6645 6668
intro 6669
intro 6670
mp 6632 6633 6671
mp 337 1384 1384
= 169 723
imp 6674 89
all 6675
imp 6676 89
imp 871 699
imp 6677 6678
all 6679
all 6680
imp 6681 89
all 6682
imp 6683 89
imp 5324 89
all 6685
imp 838 89
all 6687
imp 6688 89
= 862 272
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 270 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
all 6699
spec 505 389 1384
spec 6700 127 6701
spec 6689 5 6702
imp 5390 6354
imp 931 6704
all 6705
all 6706
imp 6707 89
all 6708
imp 6709 89
* 306 389
s 6711
= 169 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 17
= 5 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
imp 6471 6354
imp 264 6726
all 6727
all 6728
imp 6729 89
imp 6725 6730
imp 6731 89
imp 6732 89
all 6733
= 59 260
imp 6735 89
all 6736
imp 6737 89
imp 1333 6738
imp 369 6739
all 6740
* 723 260
s 6742
= 169 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 17
= 5 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
= 260 864
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 861 6761
imp 6762 89
= 112 864
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 861 6768
imp 6769 89
imp 6763 6770
imp 1049 6771
all 6772
all 6773
imp 6774 89
imp 6756 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 1333 6780
imp 6741 6781
imp 1263 6782
= 59 683
imp 6784 89
all 6785
imp 6786 89
imp 337 6787
imp 369 6788
all 6789
= 5 5910
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 5909 6795
imp 6796 89
= 683 5383
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 5381 6802
imp 6803 89
= 112 5383
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 5381 6809
imp 6810 89
imp 6804 6811
imp 676 6812
all 6813
all 6814
imp 6815 89
imp 6797 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 1480 6821
imp 6790 6822
imp 1540 6823
all 6824
= 280 685
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 682 6830
imp 6831 89
imp 6832 699
imp 676 6833
all 6834
all 6835
imp 6836 89
imp 672 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 337 6842
imp 665 6843
imp 658 6844
all 6845
all 6846
spec 715 5 1384
spec 6847 112 6848
spec 6825 17 6849
spec 6783 1 6850
mp 529 6851 1384
imp 1596 6738
imp 369 6853
spec 6854 1 1384
mp 369 6855 1384
= 128 260
imp 6857 89
all 6858
imp 6859 89
imp 6140 108
imp 1636 6861
spec 125 1 1384
spec 124 112 6863
spec 6862 389 6864
mp 533 6865 1384
mp 6860 6866 1384
mp 1480 6856 6867
intro 6868
intro 6869
gen 6870
mp 540 6852 6871
= 1529 127
imp 6873 89
all 6874
imp 6875 89
imp 4480 108
imp 5530 6877
spec 124 260 6863
spec 6878 112 6879
* 306 683
s 6881
= 7 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 5
= 280 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 1692
= 8 862
imp 6897 89
all 6898
imp 6899 89
imp 871 6900
all 6901
= 8 1286
imp 6903 89
all 6904
imp 6905 89
imp 5898 6906
all 6907
all 6908
spec 720 260 1384
spec 6909 389 6910
spec 6902 17 6911
spec 6896 1 6912
mp 5324 6913 1384
mp 1596 6880 6914
mp 6876 6915 1384
mp 533 6872 6916
imp 5413 6770
imp 2655 6918
all 6919
all 6920
imp 6921 89
all 6922
imp 6923 89
spec 6922 1 1384
= 5 389
imp 6926 89
= 305 683
imp 6928 89
all 6929
imp 6930 89
= 260 6011
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6010 6936
imp 6937 89
= 127 6011
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6010 6943
imp 6944 89
imp 6938 6945
imp 6931 6946
= 389 5383
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 5381 6952
imp 6953 89
imp 6804 6954
imp 1202 6955
all 6956
spec 6957 5 1384
spec 6947 1 6958
mp 264 6959 1384
* 304 1286
s 6961
= 7 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 5
= 1429 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 6938
imp 6931 6976
imp 5437 6804
imp 1202 6978
all 6979
spec 6980 5 1384
spec 6977 1 6981
mp 264 6982 1384
mp 5390 6983 1384
mp 6471 6960 6984
intro 6985
= 25 260
imp 6987 89
all 6988
imp 6989 89
spec 5533 389 5534
spec 5540 389 5541
mp 931 6992 1384
mp 6990 6991 6993
mp 6927 6994 1384
mp 264 6986 6995
mp 6354 1384 6996
intro 6997
* 6 280
s 6999
= 169 7000
imp 7001 89
all 7002
imp 7003 89
* 1 7000
+ 7005 17
= 127 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
subst 2734 5 389 1384 2742
* 927 862
s 7015
= 7 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 5
= 1286 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
* 1449 280
s 7030
= 7 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 5
= 127 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
= 722 7016
imp 7045 89
all 7046
imp 7047 89
+ 7021 127
= 1286 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
* 1449 1286
s 7057
= 1334 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 389
= 1429 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
= 7 7058
imp 7072 89
all 7073
imp 7074 89
+ 7063 5
= 1429 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 4160
imp 7071 7084
* 1565 1429
s 7086
= 169 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 17
= 1545 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
= 7 7087
imp 7101 89
all 7102
imp 7103 89
+ 7092 5
= 1545 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 7112 104
imp 7100 7113
all 7114
* 304 1545
s 7116
= 169 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 17
= 1658 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
= 7 7117
imp 7131 89
all 7132
imp 7133 89
+ 7122 5
= 1658 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 104
imp 7130 7143
all 7144
all 7145
= 1745 627
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 625 7151
imp 7152 89
= 1745 776
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 775 7158
imp 7159 89
imp 7160 104
imp 7153 7161
all 7162
all 7163
all 7164
spec 789 862 1384
spec 7165 280 7166
spec 7146 389 7167
spec 7115 112 7168
spec 7085 1 7169
mp 7056 7170 1384
mp 7029 7171 1384
subst 7044 112 1 7172 1384
intro 7173
* 6 1286
s 7175
= 169 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 17
= 1429 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
= 1 260
refl 389
law 7191
subst 7190 389 5 7014 7192
subst 7189 5 389 7193 1384
mp 7029 7174 7194
subst 7013 389 5 7014 7195
mp 6354 1384 7196
intro 7197
mp 6927 6998 7198
intro 7199
dne 7200
intro 7201
intro 7202
gen 7203
gen 7204
mp 6707 6925 7205
intro 7206
intro 7207
mp 6729 1384 1384
intro 7209
intro 7210
mp 6731 1384 7211
intro 7212
dne 7213
mp 6729 7208 7214
intro 7215
mp 6725 1384 1384
intro 7217
intro 7218
mp 6731 1384 7219
intro 7220
dne 7221
mp 6725 7216 7222
intro 7223
mp 6732 7224 1384
mp 6924 1384 7225
intro 7226
gen 7227
mp 6734 6917 7228
intro 7229
dne 7230
mp 6710 1384 7231
intro 7232
gen 7233
mp 6686 6703 7234
intro 7235
dne 7236
mp 6684 1384 7237
intro 7238
gen 7239
mp 6597 6673 7240
intro 7241
dne 7242
intro 7243
= 25 168
imp 7245 89
all 7246
imp 7247 89
imp 186 108
imp 7248 7249
spec 124 193 6863
spec 7250 17 7251
spec 102 1 1384
mp 102 7252 7253
mp 588 7254 1384
mp 337 7244 7255
intro 7256
intro 7257
gen 7258
mp 6621 6672 7259
mp 6600 6608 7260
intro 7261
intro 7262
intro 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 823 6587 7268
intro 7269
+ 635 5
= 7271 389
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 775 7276
imp 7277 89
+ 635 17
= 7279 389
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 625 7284
imp 7285 89
= 305 6712
imp 7287 89
all 7288
imp 7289 89
* 6712 1
+ 7291 112
= 7292 260
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7290 7297
imp 7298 89
= 7 6712
imp 7300 89
all 7301
imp 7302 89
+ 7291 5
= 7304 260
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 7311 3979
imp 7299 7312
* 6743 1
+ 7314 17
= 7315 683
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 6747 7320
imp 7321 89
= 7 6743
imp 7323 89
all 7324
imp 7325 89
+ 7314 5
= 7327 683
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 104
imp 7322 7335
all 7336
= 746 280
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 745 7342
imp 7343 89
= 474 280
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 472 7349
imp 7350 89
imp 7351 104
imp 7344 7352
all 7353
all 7354
spec 765 127 1384
spec 7355 265 7356
spec 7337 5 7357
spec 7313 1 7358
+ 6717 5
= 260 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7303 7365
imp 7366 89
imp 7367 7311
* 678 1
+ 7369 5
= 7370 683
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 682 7375
imp 7376 89
imp 692 7377
all 7378
= 280 272
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 270 7384
imp 7385 89
= 488 280
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 270 7391
imp 7392 89
imp 7386 7393
all 7394
all 7395
spec 770 127 1384
spec 7396 112 7397
spec 7379 17 7398
spec 7368 5 7399
mp 634 7400 1384
mp 7286 7359 7401
spec 7368 1 7399
mp 783 7403 1384
mp 7278 7402 7404
intro 7405
intro 7406
gen 7407
gen 7408
gen 7409
gen 7410
gen 7411
mp 790 7270 7412
intro 7413
mp 270 1384 1384
intro 7415
intro 7416
mp 278 1384 7417
intro 7418
dne 7419
mp 270 1384 7420
mp 276 1384 1384
intro 7422
intro 7423
mp 278 1384 7424
intro 7425
dne 7426
spec 7281 1 1384
* 593 5
+ 7429 17
= 7430 1
= 1 389
refl 127
law 7433
subst 7432 127 272 1384 7434
= 7430 42
= 635 626
spec 66 266 1384
spec 7437 1 7438
refl 488
law 7440
subst 7436 487 271 7439 7441
subst 7431 272 127 7435 7442
mp 489 7428 7443
intro 7444
mp 7283 1384 7445
intro 7446
gen 7447
mp 275 7427 7448
intro 7449
dne 7450
mp 492 7421 7451
intro 7452
intro 7453
gen 7454
gen 7455
gen 7456
gen 7457
mp 771 7414 7458
intro 7459
imp 732 89
all 7461
+ 307 17
= 728 7463
+ 1 127
= 7465 3656
= 127 112
imp 7466 7467
= 3635 13
= 389 5
imp 7469 7470
all 7471
spec 46 112 1384
spec 7472 17 7473
spec 7468 307 7474
+ 4287 127
= 7476 1
= 260 1
* 723 1
+ 7479 112
+ 4287 112
= 7480 7481
imp 337 3979
imp 121 7483
spec 214 5 1384
spec 7484 1 7485
= 305 723
imp 7487 89
all 7488
imp 7489 89
= 722 927
imp 7491 89
all 7492
imp 7493 89
+ 1053 112
= 7495 260
+ 7479 127
= 7497 260
imp 7498 204
imp 7496 7499
imp 7494 7500
= 1334 1449
imp 7502 89
all 7503
imp 7504 89
+ 1206 127
= 7506 683
* 927 1
+ 7508 389
= 7509 683
imp 7510 204
imp 7507 7511
imp 7505 7512
all 7513
= 1481 1565
imp 7515 89
all 7516
imp 7517 89
+ 1450 389
= 7519 280
* 1449 1
+ 7521 17
= 7522 280
imp 7523 204
imp 7520 7524
imp 7518 7525
all 7526
all 7527
= 722 2083
imp 7529 89
all 7530
imp 7531 89
+ 1566 112
= 7533 862
* 1565 1
+ 7535 17
= 7536 862
imp 7537 204
imp 7534 7538
imp 7532 7539
all 7540
all 7541
all 7542
= 728 1286
= 731 1286
imp 7545 204
imp 7544 7546
imp 727 7547
all 7548
all 7549
all 7550
all 7551
spec 740 389 1384
spec 7552 127 7553
spec 7543 17 7554
spec 7528 112 7555
spec 7514 1 7556
spec 7501 5 7557
mp 7490 7558 1384
mp 732 7559 1384
mp 729 7560 1384
mp 108 7486 7561
= 1334 927
imp 7563 89
all 7564
imp 7565 89
= 7476 260
= 7480 260
imp 7568 337
imp 7567 7569
imp 7566 7570
= 1481 1449
imp 7572 89
all 7573
imp 7574 89
+ 1206 389
= 7576 683
+ 7508 127
= 7578 683
imp 7579 204
imp 7577 7580
imp 7575 7581
all 7582
= 1597 1565
imp 7584 89
all 7585
imp 7586 89
+ 1450 260
= 7588 280
imp 7589 7524
imp 7587 7590
all 7591
all 7592
spec 7543 112 7554
spec 7593 17 7594
spec 7583 5 7595
spec 7571 1 7596
mp 727 7597 1384
mp 729 7598 1384
mp 732 7599 1384
mp 204 7562 7600
subst 2734 5 1 7601 2742
subst 2603 1 5 7602 2605
refl 7463
law 7604
subst 7482 5 1 7603 7605
= 1 7495
refl 731
law 7608
subst 7607 731 389 1384 7609
subst 7478 731 7463 7606 7610
subst 7477 389 7463 7611 1384
mp 7464 7475 7612
mp 4159 1384 7613
intro 7614
gen 7615
mp 7462 1384 7616
intro 7617
dne 7618
mp 37 1384 7619
intro 7620
gen 7621
mp 749 1384 7622
intro 7623
dne 7624
intro 7625
mp 757 1384 1384
intro 7627
intro 7628
mp 759 1384 7629
intro 7630
dne 7631
mp 757 7626 7632
intro 7633
mp 472 1384 1384
intro 7635
intro 7636
mp 759 1384 7637
intro 7638
dne 7639
mp 472 7634 7640
intro 7641
mp 760 7642 1384
intro 7643
mp 750 1384 1384
intro 7645
intro 7646
mp 752 1384 7647
intro 7648
dne 7649
mp 750 7644 7650
intro 7651
mp 745 1384 1384
intro 7653
intro 7654
mp 752 1384 7655
intro 7656
dne 7657
mp 745 7652 7658
intro 7659
mp 753 7660 1384
intro 7661
intro 7662
gen 7663
gen 7664
gen 7665
gen 7666
mp 766 7460 7667
intro 7668
s 7476
+ 7670 1
= 7671 7476
imp 7672 89
all 7673
imp 7674 89
spec 181 728 1384
+ 7495 1
= 7677 7476
imp 7678 89
all 7679
imp 7680 89
= 7671 7495
imp 7682 89
all 7683
imp 7684 89
+ 4651 389
s 7686
+ 7687 1
* 927 17
+ 7689 127
= 7688 7690
imp 7691 89
all 7692
imp 7693 89
+ 7690 1
= 7695 5
imp 7696 89
all 7697
imp 7698 89
= 7688 5
imp 7700 89
all 7701
imp 7702 89
imp 7699 7703
imp 7694 7704
* 1449 127
+ 7706 260
s 7707
+ 7708 1
= 7709 17
imp 7710 89
all 7711
imp 7712 89
= 7709 5
imp 7714 89
all 7715
imp 7716 89
imp 108 7717
imp 7713 7718
all 7719
s 728
spec 125 7721 1384
spec 7720 731 7722
spec 7705 728 7723
+ 4287 723
+ 7725 1
= 7726 7495
imp 7727 89
all 7728
imp 7729 89
= 7671 7725
imp 7731 89
all 7732
imp 7733 89
+ 4651 927
= 7688 7735
imp 7736 89
all 7737
imp 7738 89
+ 7735 1
= 7740 5
imp 7741 89
all 7742
imp 7743 89
imp 7744 7703
imp 7739 7745
+ 307 306
spec 7720 7747 7722
spec 7746 731 7748
+ 4287 306
+ 7750 1
= 7751 7725
imp 7752 89
all 7753
imp 7754 89
= 7671 7750
imp 7756 89
all 7757
imp 7758 89
+ 4651 723
= 7688 7760
imp 7761 89
all 7762
imp 7763 89
+ 7760 1
= 7765 5
imp 7766 89
all 7767
imp 7768 89
imp 7769 7703
imp 7764 7770
+ 307 304
spec 7720 7772 7722
spec 7771 7747 7773
= 7721 7772
= 7670 1
imp 7776 7703
spec 110 7721 1384
spec 7777 7772 7778
= 1 7750
addS 307 112
law 7781
refl 7772
law 7783
subst 7780 7772 7721 7782 7784
mp 7775 7779 7785
mp 7759 7774 7786
+ 4287 1
= 7788 4287
imp 7789 89
all 7790
imp 7791 89
+ 4651 1
= 7793 4651
imp 7794 89
all 7795
imp 7796 89
+ 4651 5
= 7765 7798
imp 7799 89
all 7800
imp 7801 89
imp 1405 7802
imp 7797 7803
+ 7706 1
= 7805 7706
imp 7806 89
all 7807
imp 7808 89
+ 7706 17
+ 7810 1
+ 7706 5
= 7811 7812
imp 7813 89
all 7814
imp 7815 89
imp 108 7816
imp 7809 7817
all 7818
+ 5711 1
= 7820 112
imp 7821 89
all 7822
imp 7823 89
+ 5711 17
+ 7825 1
= 7826 135
imp 7827 89
all 7828
imp 7829 89
imp 108 7830
imp 7824 7831
all 7832
all 7833
spec 144 307 1384
spec 7834 307 7835
spec 7819 304 7836
spec 7804 306 7837
spec 92 307 1384
mp 7792 7838 7839
mp 727 7840 1384
mp 7755 7787 7841
mp 7734 7749 7842
+ 1053 1
= 7844 7495
imp 7845 89
all 7846
imp 7847 89
= 7726 1053
imp 7849 89
all 7850
imp 7851 89
= 7740 7689
imp 7853 89
all 7854
imp 7855 89
+ 7689 1
= 7857 5
imp 7858 89
all 7859
imp 7860 89
imp 7861 7744
imp 7856 7862
+ 7706 1449
+ 7864 1
= 7865 17
imp 7866 89
all 7867
imp 7868 89
= 7865 5
imp 7870 89
all 7871
imp 7872 89
imp 108 7873
imp 7869 7874
all 7875
spec 125 7747 1384
spec 7876 730 7877
spec 7863 731 7878
* 723 168
+ 7880 1
= 7881 1053
imp 7882 89
all 7883
imp 7884 89
= 7726 7880
imp 7886 89
all 7887
imp 7888 89
* 927 304
= 7740 7890
imp 7891 89
all 7892
imp 7893 89
+ 7890 1
= 7895 5
imp 7896 89
all 7897
imp 7898 89
imp 7899 7744
imp 7894 7900
* 306 6
spec 7876 7902 7877
spec 7901 730 7903
= 7747 7902
= 7725 1
imp 7906 7744
spec 110 7747 1384
spec 7907 7902 7908
= 1 7880
mulS 306 5
law 7911
refl 7902
law 7913
subst 7910 7902 7747 7912 7914
mp 7905 7909 7915
mp 7889 7904 7916
= 7895 1206
imp 7918 89
all 7919
imp 7920 89
imp 4484 7921
imp 4650 7922
= 1597 1449
imp 7924 89
all 7925
imp 7926 89
* 1449 17
+ 7928 1
= 7929 1450
imp 7930 89
all 7931
imp 7932 89
imp 108 7933
imp 7927 7934
all 7935
= 1693 112
imp 7937 89
all 7938
imp 7939 89
* 1565 17
+ 7941 1
= 7942 148
imp 7943 89
all 7944
imp 7945 89
imp 108 7946
imp 7940 7947
all 7948
all 7949
spec 157 306 1384
spec 7950 306 7951
spec 7936 6 7952
spec 7923 1 7953
mp 4646 7954 4684
mp 186 7955 1384
mp 7885 7917 7956
mp 7852 7879 7957
= 731 731
spec 7846 17 1384
mp 7959 7960 7609
intro 7961
mp 7848 7958 7962
mp 7730 7843 7963
mp 7685 7724 7964
= 731 728
= 7495 1
imp 7967 7699
spec 110 731 1384
spec 7968 728 7969
= 1 7476
refl 728
law 7972
subst 7971 728 389 1384 7973
subst 7967 389 728 7974 1384
mp 7966 7970 7975
mp 7681 7965 7976
mp 7675 7676 7977
intro 7978
imp 204 89
spec 220 5 1385
mp 7980 7981 1384
mp 186 7979 7982
intro 7983
dne 7984
intro 7985
intro 7986
intro 7987
gen 7988
gen 7989
gen 7990
gen 7991
gen 7992
gen 7993
mp 741 7669 7994
intro 7995
+ 5 271
= 7997 127
spec 1634 271 1384
* 5 593
+ 17 8000
= 8001 1
= 25 42
spec 15 5 1384
spec 8003 271 8004
subst 8002 272 127 7435 8005
mp 7998 7999 8006
intro 8007
mp 1636 1384 8008
intro 8009
gen 8010
mp 275 7427 8011
intro 8012
dne 8013
intro 8014
gen 8015
gen 8016
gen 8017
gen 8018
mp 721 7996 8019
intro 8020
= 7 127
imp 8022 89
all 8023
imp 8024 89
* 6 389
s 8026
* 8027 1
* 6712 17
s 8029
= 8028 8030
imp 8031 89
all 8032
imp 8033 89
imp 8025 8034
all 8035
imp 8036 89
all 8037
imp 204 537
imp 369 8039
all 8040
* 6 260
s 8042
* 8043 1
* 5311 17
s 8045
= 8044 8046
imp 8047 89
all 8048
imp 8049 89
imp 588 8050
all 8051
imp 8052 89
all 8053
imp 8054 89
imp 8041 8055
imp 529 8056
spec 607 17 1384
spec 8057 5 8058
mp 658 8059 1384
mp 665 8060 1384
+ 6717 112
= 5 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 7290 8067
imp 8068 89
imp 838 6354
imp 264 8070
all 8071
all 8072
imp 8073 89
imp 8069 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
s 7429
* 592 389
+ 8081 17
* 8080 8082
+ 389 8083
= 8084 627
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 625 8089
imp 8090 89
* 6743 112
s 8092
* 6742 683
+ 8094 127
* 8093 8095
+ 683 8096
= 8097 685
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 682 8102
imp 8103 89
imp 692 8104
imp 676 8105
all 8106
all 8107
imp 8108 89
imp 8091 8109
imp 8110 89
s 487
* 265 127
+ 8113 5
* 8112 8114
+ 127 8115
spec 8077 8116 1384
= 25 592
imp 8118 89
all 8119
imp 8120 89
imp 121 5539
spec 175 5 1384
spec 8122 265 8123
= 128 592
imp 8125 89
all 8126
imp 8127 89
= 25 127
imp 8129 89
all 8130
imp 8131 89
= 113 389
imp 8133 89
all 8134
imp 8135 89
imp 6140 121
imp 8136 8137
= 128 17
imp 8139 89
all 8140
imp 8141 89
imp 108 794
imp 8142 8143
all 8144
spec 125 5 1384
spec 8145 112 8146
spec 8138 265 8147
mp 8132 8148 1384
+ 5209 1
= 8150 592
imp 8151 89
all 8152
imp 8153 89
= 128 5209
imp 8155 89
all 8156
imp 8157 89
* 51 389
= 1277 8159
imp 8160 89
all 8161
imp 8162 89
+ 8159 1
= 8164 5
imp 8165 89
all 8166
imp 8167 89
imp 8168 6140
imp 8163 8169
= 1417 17
imp 8171 89
all 8172
imp 8173 89
imp 108 6147
imp 8174 8175
all 8176
spec 125 112 1384
spec 8177 4779 8178
spec 8170 265 8179
= 112 4779
imp 4160 6140
spec 110 112 1384
spec 8182 4779 8183
= 1 5209
spec 56 112 1384
refl 4779
law 8187
subst 8185 4779 112 8186 8188
mp 8181 8184 8189
mp 8158 8180 8190
= 128 127
imp 8192 89
all 8193
imp 8194 89
= 233 304
imp 8196 89
all 8197
imp 8198 89
= 233 306
imp 8200 89
all 8201
imp 8202 89
= 8164 307
imp 8204 89
all 8205
imp 8206 89
imp 6140 8207
imp 8203 8208
= 233 723
imp 8210 89
all 8211
imp 8212 89
+ 4373 1
= 8214 1053
imp 8215 89
all 8216
imp 8217 89
imp 108 8218
imp 8213 8219
all 8220
= 8214 148
imp 8222 89
all 8223
imp 8224 89
imp 108 8225
imp 658 8226
all 8227
all 8228
spec 157 51 1384
spec 8229 168 8230
spec 8221 112 8231
spec 8209 112 8232
spec 425 17 1384
mp 8199 8233 8234
spec 92 112 1384
mp 8195 8235 8236
mp 8154 8191 8237
mp 8128 8149 8238
mp 8121 8124 8239
mp 625 1384 8240
* 1 8114
+ 8242 127
* 8243 266
+ 8244 5
= 8116 8245
spec 8086 8243 1384
s 635
* 8248 8082
+ 389 8249
* 1 8082
+ 8251 389
* 8252 593
+ 8253 17
= 8250 8254
s 7291
* 6711 260
+ 8257 5
* 8256 8258
+ 260 8259
* 1 8258
+ 8261 260
* 8262 6712
+ 8263 5
= 8260 8264
all 8265
s 7314
* 6742 17
+ 8268 5
* 8267 8269
+ 17 8270
* 1 8269
+ 8272 17
* 8273 6743
+ 8274 5
= 8271 8275
all 8276
all 8277
spec 620 265 1384
spec 8278 127 8279
spec 8266 5 8280
spec 8255 1 8281
mp 8246 8247 8282
intro 8283
mp 8088 8241 8284
intro 8285
mp 8091 1384 8286
= 7369 8096
imp 8288 89
all 8289
imp 8290 89
* 5873 1
= 8292 5
imp 8293 89
all 8294
imp 8295 89
+ 280 5
= 8297 5910
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 5909 8302
imp 8303 89
imp 8296 8304
imp 5917 8305
+ 8257 112
* 8030 8307
= 169 5919
imp 8309 89
all 8310
imp 8311 89
+ 5924 17
= 862 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8312 8318
imp 8319 89
* 5919 1
= 8321 5
imp 8322 89
all 8323
imp 8324 89
+ 862 5
= 8326 8313
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8312 8331
imp 8332 89
imp 8325 8333
imp 8320 8334
all 8335
= 169 6479
imp 8337 89
all 8338
imp 8339 89
+ 6484 17
= 1286 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
* 6479 1
= 8349 5
imp 8350 89
all 8351
imp 8352 89
+ 1286 5
= 8354 8341
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8340 8359
imp 8360 89
imp 8353 8361
imp 8348 8362
all 8363
all 8364
= 1429 627
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 625 8370
imp 8371 89
+ 1429 5
= 8373 627
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 625 8378
imp 8379 89
imp 639 8380
imp 8372 8381
all 8382
all 8383
all 8384
spec 653 260 1384
spec 8385 389 8386
spec 8365 5 8387
spec 8336 1 8388
spec 8306 8308 8389
mp 692 8390 1384
= 7369 8093
imp 8392 89
all 8393
imp 8394 89
* 927 683
s 8396
* 8397 127
s 8398
= 8292 8399
imp 8400 89
all 8401
imp 8402 89
* 8399 5
= 8292 8404
imp 8405 89
all 8406
imp 8407 89
imp 8403 8408
= 8321 17
imp 8410 89
all 8411
imp 8412 89
= 8321 69
imp 8414 89
all 8415
imp 8416 89
imp 8413 8417
all 8418
spec 446 8027 1384
spec 8419 8030 8420
spec 8409 8307 8421
= 7 260
imp 8423 89
all 8424
imp 8425 89
* 6 683
s 8427
* 8428 1
= 8429 8399
imp 8430 89
all 8431
imp 8432 89
imp 8426 8433
spec 8434 5 1384
mp 676 8435 1384
mp 8395 8422 8436
mp 8291 8391 8437
intro 8438
intro 8439
gen 8440
gen 8441
mp 8108 8287 8442
intro 8443
mp 8111 8117 8444
intro 8445
mp 8079 1384 8446
intro 8447
gen 8448
mp 8038 8061 8449
intro 8450
dne 8451
intro 8452
intro 8453
intro 8454
gen 8455
gen 8456
gen 8457
gen 8458
mp 716 8021 8459
intro 8460
mp 625 1384 1384
intro 8462
intro 8463
mp 633 1384 8464
intro 8465
dne 8466
mp 625 1384 8467
mp 631 1384 1384
intro 8469
intro 8470
mp 633 1384 8471
intro 8472
dne 8473
+ 260 17
= 8475 8062
imp 8476 89
all 8477
imp 8478 89
= 7291 17
imp 8480 89
all 8481
+ 683 112
+ 6748 127
= 8483 8484
imp 8485 89
all 8486
imp 8487 89
* 8 6712
+ 8489 112
= 8475 8490
spec 8486 8 1384
* 18 6743
+ 8493 127
= 3656 8494
* 5 6712
+ 8496 112
= 1 683
refl 260
law 8499
subst 8498 260 8497 1384 8500
* 17 6743
+ 8502 127
+ 8503 1
= 8504 8494
* 6743 5
= 1 8506
refl 7291
law 8508
subst 8507 7291 17 1384 8509
subst 4163 17 7291 8510 4171
+ 8503 8506
= 8512 1
* 127 389
* 1 8514
* 5 8514
+ 390 112
+ 8516 8517
+ 5 8518
+ 2025 8519
+ 8515 8520
+ 1 8521
= 1 8494
= 8494 1
+ 8516 390
+ 5 8525
+ 2025 8526
+ 8515 8527
+ 1 8528
+ 8529 112
* 389 260
* 5 8531
* 17 8531
+ 8533 4161
+ 17 8534
+ 975 8535
+ 8532 8536
+ 5 8537
+ 8538 127
= 8539 1
+ 8528 112
+ 1 8541
+ 8537 127
+ 5 8543
= 8544 8
= 8543 1
+ 8527 112
+ 8515 8547
+ 8536 127
+ 8532 8549
+ 8532 1
= 8550 8551
= 8549 1
+ 8526 112
+ 2025 8554
+ 8535 127
+ 975 8556
= 8557 2001
= 8556 1
+ 8525 112
+ 5 8560
+ 8534 127
+ 17 8562
= 8563 25
+ 8534 1
+ 4161 1
+ 8533 8566
= 8565 8567
* 260 683
* 112 8569
+ 8570 5
+ 8571 1
+ 8570 8
= 8572 8573
all 8574
spec 23 8516 1384
spec 8575 390 8576
spec 8568 112 8577
refl 8561
law 8579
subst 8564 8560 8518 8578 8580
+ 8535 1
+ 17 8565
= 8582 8583
+ 112 8
= 159 8585
all 8586
spec 23 5 1384
spec 8587 8525 8588
spec 8584 112 8589
subst 8559 8561 8519 8581 8590
refl 8555
law 8592
subst 8558 8554 8519 8591 8593
+ 8536 1
+ 975 8582
= 8595 8596
+ 2006 5
+ 8598 1
+ 2006 8
= 8599 8600
all 8601
spec 23 2025 1384
spec 8602 8526 8603
spec 8597 112 8604
subst 8553 8555 8520 8594 8605
refl 8548
law 8607
subst 8552 8547 8520 8606 8608
+ 8537 1
+ 8532 8595
= 8610 8611
* 17 8569
+ 8613 5
+ 8614 1
+ 8613 8
= 8615 8616
all 8617
spec 23 8515 1384
spec 8618 8527 8619
spec 8612 112 8620
subst 8546 8548 8521 8609 8621
refl 8542
law 8623
subst 8545 8541 8521 8622 8624
+ 8538 1
+ 5 8610
= 8626 8627
spec 23 1 1384
spec 22 8528 8629
spec 8628 112 8630
subst 8540 8542 8522 8625 8631
= 8494 7465
= 8493 1
+ 8514 389
+ 51 8635
* 13 8636
+ 5 17
+ 8531 260
+ 51 8639
* 8638 8640
= 8641 1
+ 8515 2025
+ 1 8643
+ 8644 8526
+ 8532 975
+ 5 8646
+ 8647 8535
= 8648 1
+ 8643 8526
+ 1 8650
+ 8646 8535
+ 5 8652
= 8653 8
+ 8646 1
+ 8532 2001
= 8655 8656
spec 8618 2025 8619
spec 8657 8526 8658
refl 8651
law 8660
subst 8654 8650 8528 8659 8661
+ 8647 1
+ 5 8655
= 8663 8664
spec 22 8643 8629
spec 8665 8526 8666
subst 8649 8651 8529 8662 8667
* 1 8636
* 5 8636
+ 8669 8670
* 5 8640
* 17 8640
+ 8672 8673
= 8674 1
+ 8644 8670
+ 8647 8673
= 8677 8663
= 8673 1
* 5 51
* 5 8635
+ 8680 8681
* 17 51
* 17 8639
+ 8683 8684
= 8685 1
+ 5 8681
+ 17 8684
= 8688 25
+ 8531 1
* 17 8690
+ 8533 70
= 8691 8692
* 112 8
+ 148 435
= 8694 8695
all 8696
spec 74 5 1384
spec 8697 8514 8698
spec 8693 389 8699
refl 8687
law 8701
subst 8689 8681 8525 8700 8702
+ 1 8684
= 8685 8704
refl 8682
law 8706
subst 8705 8680 5 3369 8707
subst 8686 8687 8526 8703 8708
* 17 233
+ 8683 70
= 8710 8711
spec 8697 51 8698
spec 8712 8635 8713
subst 8679 8682 8526 8709 8714
refl 8676
law 8716
subst 8678 8670 8526 8715 8717
+ 1 8673
= 8674 8719
= 8672 1
* 1 8635
+ 52 8722
* 5 8639
+ 8680 8724
= 8725 1
+ 1 8722
+ 5 8724
= 8728 8
* 5 8690
+ 8532 59
= 8730 8731
spec 74 1 1384
spec 73 8514 8733
spec 8732 389 8734
refl 8727
law 8736
subst 8729 8722 8643 8735 8737
+ 1 8724
= 8725 8739
spec 53 1 1384
refl 8723
law 8742
subst 8740 52 1 8741 8743
subst 8726 8727 8644 8738 8744
* 5 233
+ 8680 59
= 8746 8747
spec 73 51 8733
spec 8748 8635 8749
subst 8721 8723 8644 8745 8750
refl 8671
law 8752
subst 8720 8669 8644 8751 8753
subst 8675 8676 8645 8718 8754
* 8638 1
+ 59 70
= 8756 8757
spec 80 1 1384
spec 79 5 8759
spec 8758 8636 8760
subst 8642 8671 8645 8755 8761
subst 8642 8645 8529 8668 8762
* 13 6712
* 8638 6743
= 8765 8756
= 6743 1
+ 8635 51
+ 8639 51
= 8769 1
+ 51 389
+ 8514 8771
+ 8531 233
+ 51 8690
= 8773 8774
+ 8569 8
+ 8569 1
+ 5 8777
= 8776 8778
all 8779
spec 34 8514 1384
spec 8780 51 8781
spec 8775 389 8782
+ 8514 3699
+ 260 51
+ 8531 8785
= 8786 8690
+ 1 260
= 1417 8788
spec 15 389 1384
spec 8789 51 8790
refl 8784
law 8792
subst 8787 3699 8771 8791 8793
+ 8639 1
+ 8531 1417
= 8795 8796
+ 8569 5
+ 8798 1
= 8799 8776
all 8800
spec 23 8514 1384
spec 8801 389 8802
spec 8797 51 8803
subst 8770 8784 8772 8794 8804
subst 8770 8772 8636 8783 8805
s 8635
= 1 8769
+ 8635 0
s 8809
+ 8639 0
s 8811
= 8812 193
add0 8635
law 8814
refl 8810
law 8816
subst 8813 8809 8635 8815 8817
addS 8635 0
law 8819
subst 8770 8810 8807 8818 8820
refl 8768
law 8822
subst 8808 8768 8807 8821 8823
= 6743 193
= 6742 1
* 3685 389
* 8771 260
= 8828 1
+ 389 8514
spec 8789 8514 8790
+ 8159 8514
* 51 260
+ 8833 8531
+ 1 8531
= 8834 8835
spec 56 389 1384
refl 8832
law 8838
subst 8836 8159 389 8837 8839
* 8771 1
+ 55 2785
= 8841 8842
+ 51 5
* 8844 1
+ 55 59
= 8845 8846
all 8847
spec 80 51 1384
spec 8848 127 8849
spec 8843 389 8850
subst 8829 8832 8830 8840 8851
subst 8829 8830 8635 8831 8852
= 6742 3428
= 723 1
= 1 3699
= 3699 1
+ 127 0
s 8858
= 3280 193
add0 127
law 8861
refl 8859
law 8863
subst 8860 8858 127 8862 8864
addS 127 0
law 8866
subst 8857 8859 306 8865 8867
refl 3697
law 8869
subst 8856 3697 306 8868 8870
subst 8855 3697 3685 3702 8871
refl 6711
law 8873
subst 8854 306 3685 8872 8874
subst 8826 8827 8635 8853 8875
refl 6712
law 8877
subst 8825 6711 8635 8876 8878
subst 8767 8807 8768 8824 8879
subst 8767 8768 8636 8806 8880
refl 8764
law 8882
subst 8766 6712 8636 8881 8883
= 8493 6748
spec 8003 1 8004
refl 8489
law 8887
subst 8885 8 13 8886 8888
subst 8634 8764 8637 8884 8889
subst 8634 8637 8529 8763 8890
refl 8490
law 8892
subst 8633 8489 8529 8891 8893
subst 8524 8530 8522 8632 8894
subst 8523 8490 8522 8895 8893
+ 8519 8644
+ 4161 127
+ 8533 8898
+ 17 8899
+ 8900 8647
= 8901 1
+ 2025 8518
+ 8515 8903
+ 1 8904
+ 5 8905
+ 975 8899
+ 8532 8907
+ 5 8908
+ 17 8909
= 8910 1
+ 5 8904
+ 1 8912
+ 17 8908
+ 5 8914
= 8915 8
= 8914 1
+ 5 8903
+ 8515 8918
+ 17 8907
+ 8532 8920
= 8921 8551
+ 17 2001
+ 975 25
= 8923 8924
+ 5 113
= 8585 8926
all 8927
spec 34 5 1384
spec 8928 2025 8929
spec 8925 8518 8930
refl 8919
law 8932
subst 8922 8918 8520 8931 8933
+ 17 8551
+ 8532 25
= 8935 8936
spec 8928 8515 8929
spec 8937 8903 8938
subst 8917 8919 8521 8934 8939
refl 8913
law 8941
subst 8916 8912 8521 8940 8942
spec 8928 1 8929
spec 32 8904 8944
subst 8911 8913 8522 8943 8945
+ 8518 8644
+ 5 8947
+ 8899 8647
+ 17 8949
= 8950 25
= 8949 1
+ 2025 8517
+ 8515 8953
+ 1 8954
+ 8516 8955
+ 975 8898
+ 8532 8957
+ 5 8958
+ 8533 8959
= 8960 1
+ 8516 8954
+ 1 8962
+ 8533 8958
+ 5 8964
= 8965 8
= 8964 1
+ 8516 8953
+ 8515 8968
+ 8533 8957
+ 8532 8970
= 8971 8551
+ 8533 2001
+ 8533 1
+ 975 8974
= 8973 8975
+ 8570 1
+ 5 8977
= 8573 8978
all 8979
spec 34 8516 1384
spec 8980 2025 8981
spec 8976 8517 8982
refl 8969
law 8984
subst 8972 8968 8903 8983 8985
+ 8533 8551
+ 8532 8974
= 8987 8988
spec 8980 8515 8981
spec 8989 8953 8990
subst 8967 8969 8904 8986 8991
refl 8963
law 8993
subst 8966 8962 8904 8992 8994
+ 8533 8
+ 5 8974
= 8996 8997
spec 8980 1 8981
spec 8998 8954 8999
subst 8961 8963 8905 8995 9000
+ 8517 8644
+ 8516 9002
+ 8898 8647
+ 8533 9004
= 9005 8974
= 9004 1
+ 2025 112
+ 8515 9008
+ 1 9009
+ 390 9010
+ 975 127
+ 8532 9012
+ 5 9013
+ 4161 9014
= 9015 1
+ 390 9009
+ 1 9017
+ 4161 9013
+ 5 9019
= 9020 8
= 9019 1
+ 390 9008
+ 8515 9023
+ 4161 9012
+ 8532 9025
= 9026 8551
+ 4161 2001
+ 975 8566
= 9028 9029
+ 4930 8
+ 4930 1
+ 5 9032
= 9031 9033
all 9034
spec 34 390 1384
spec 9035 2025 9036
spec 9030 112 9037
refl 9024
law 9039
subst 9027 9023 8953 9038 9040
+ 4161 8551
+ 8532 8566
= 9042 9043
spec 9035 8515 9036
spec 9044 9008 9045
subst 9022 9024 8954 9041 9046
refl 9018
law 9048
subst 9021 9017 8954 9047 9049
+ 4161 8
+ 5 8566
= 9051 9052
spec 9035 1 9036
spec 9053 9009 9054
subst 9016 9018 8955 9050 9055
+ 112 8644
+ 390 9057
+ 127 8647
+ 4161 9059
= 9060 8566
= 9059 1
+ 112 8643
+ 1 9063
+ 127 8646
+ 5 9065
= 9066 8
= 9065 1
+ 112 2025
+ 8515 9069
+ 127 975
+ 8532 9071
= 9072 8551
= 128 7465
spec 15 112 1384
spec 9074 2025 9075
refl 9070
law 9077
subst 9073 9069 9008 9076 9078
+ 127 8551
+ 8532 128
= 9080 9081
+ 389 8
+ 5 1277
= 9083 9084
all 9085
spec 34 112 1384
spec 9086 8515 9087
spec 9082 2025 9088
subst 9068 9070 9009 9079 9089
refl 9064
law 9091
subst 9067 9063 9009 9090 9092
spec 9086 1 9087
spec 3692 8643 9094
subst 9062 9064 9010 9093 9095
refl 9058
law 9097
subst 9061 9057 9010 9096 9098
+ 8898 1
+ 4161 128
= 9100 9101
+ 4930 5
+ 9103 1
= 9104 9031
all 9105
spec 23 390 1384
spec 9106 112 9107
spec 9102 8644 9108
subst 9007 9058 9011 9099 9109
subst 9007 9011 8955 9056 9110
refl 9003
law 9112
subst 9006 9002 8955 9111 9113
+ 8899 1
+ 8533 9100
= 9115 9116
spec 8575 8517 8576
spec 9117 8644 9118
subst 8952 9003 8956 9114 9119
subst 8952 8956 8905 9001 9120
refl 8948
law 9122
subst 8951 8947 8905 9121 9123
+ 8900 1
+ 17 9115
= 9125 9126
spec 8587 8518 8588
spec 9127 8644 9128
subst 8902 8948 8906 9124 9129
subst 8902 8906 8522 8946 9130
+ 8519 7291
+ 8900 8506
= 9133 9125
= 8506 1
* 8636 1
* 8640 5
= 9137 1
* 8635 1
+ 55 9139
* 8639 5
+ 245 9141
= 9142 1
+ 1 9139
+ 5 9141
= 9145 8
= 9141 1
* 8514 1
+ 9148 2785
* 8531 5
* 260 5
+ 9150 9151
= 9152 1
+ 8515 2785
+ 8532 9151
= 9155 8551
* 260 1
= 9157 3428
spec 66 389 1384
spec 9158 1 9159
refl 9154
law 9161
subst 9156 2785 2025 9160 9162
+ 1 9151
= 9152 9164
= 9150 1
* 127 2025
* 389 975
= 9168 1
* 2698 389
* 390 1
* 5 2785
= 9171 9172
spec 85 127 3558
spec 9173 389 9174
* 2780 389
* 3572 260
= 9177 3428
= 2785 2025
spec 66 127 1384
spec 9179 1 9180
refl 9176
law 9182
subst 9178 2780 2698 9181 9183
= 1 9177
* 9151 1
* 260 59
= 9186 9187
all 9188
spec 86 127 1384
spec 9189 1 9190
spec 3575 389 9191
subst 9185 9176 9167 9192 9183
subst 9169 9176 9170 9184 9193
subst 9169 9170 8515 9175 9194
* 127 2785
* 389 9151
= 9197 2785
refl 9196
law 9199
subst 9198 2785 2025 9160 9200
* 8531 1
* 389 9157
= 9202 9203
spec 9189 389 9190
spec 9204 1 9205
subst 9166 9196 9167 9201 9206
subst 9166 9167 8515 9195 9207
refl 9149
law 9209
subst 9165 9148 8515 9208 9210
subst 9153 9154 8643 9163 9211
* 8639 1
+ 9202 9157
= 9213 9214
* 8798 1
* 8569 1
+ 9217 59
= 9216 9218
all 9219
spec 80 8514 1384
spec 9220 389 9221
spec 9215 1 9222
subst 9147 9149 8643 9212 9223
refl 9144
law 9225
subst 9146 9139 8643 9224 9226
+ 1 9141
= 9142 9228
spec 56 1 1384
refl 9140
law 9231
subst 9229 55 1 9230 9232
subst 9143 9144 8644 9227 9233
* 8640 1
+ 55 9213
= 9235 9236
spec 8848 8635 8849
spec 9237 1 9238
subst 9138 9140 8644 9234 9239
= 8506 64
subst 9241 6712 8636 8881 8509
subst 9135 9136 8644 9240 9242
refl 9132
law 9244
subst 9134 7291 8644 9243 9245
+ 1 8506
= 8512 9247
= 8503 1
= 8503 7465
= 8502 1
= 8502 70
refl 8496
law 9253
subst 9252 6712 8636 8881 9254
subst 9251 8670 8526 8715 9255
refl 8497
law 9257
subst 9250 8496 8526 9256 9258
subst 9249 8554 8519 8591 9259
+ 8497 7291
refl 9261
law 9262
subst 9248 8497 8519 9260 9263
subst 8513 9132 8897 9246 9264
subst 8513 8897 8522 9131 9265
subst 8513 8522 8490 8896 9266
subst 8505 7291 17 8511 9267
subst 8495 8497 260 8501 9268
mp 8491 8492 9269
intro 9270
mp 8488 1384 9271
intro 9272
gen 9273
mp 8482 1384 9274
intro 9275
dne 9276
mp 8479 1384 9277
intro 9278
gen 9279
mp 630 8474 9280
intro 9281
dne 9282
mp 644 8468 9283
intro 9284
intro 9285
intro 9286
gen 9287
gen 9288
gen 9289
gen 9290
gen 9291
mp 654 8461 9292
intro 9293
+ 3276 17
* 308 9295
+ 112 9296
= 9297 1
* 5 112
* 1 9299
* 17 112
* 1 9301
* 112 112
* 17 9303
* 1 9304
+ 17 9301
+ 5 9306
+ 9305 9307
+ 9302 9308
+ 9300 9309
+ 64 9310
* 5 9295
+ 9312 112
* 9313 306
+ 9314 17
= 1 9315
= 9315 1
+ 9305 9306
+ 9302 9318
+ 9300 9319
+ 64 9320
+ 9321 5
* 5 17
* 5 5069
* 112 127
* 5 9325
* 127 127
* 112 9327
* 5 9328
+ 112 9325
+ 9329 9330
+ 9326 9331
+ 9324 9332
+ 9323 9333
+ 9334 17
= 9335 1
+ 9320 5
+ 64 9337
+ 9333 17
+ 9323 9339
+ 9323 1
= 9340 9341
= 9339 1
+ 9319 5
+ 9300 9344
+ 9332 17
+ 9324 9346
+ 9324 1
= 9347 9348
= 9346 1
+ 9318 5
+ 9302 9351
+ 9331 17
+ 9326 9353
+ 9326 1
= 9354 9355
= 9353 1
+ 9306 5
+ 9305 9358
+ 9330 17
+ 9329 9360
+ 9329 1
= 9361 9362
= 9360 1
+ 5 9301
+ 17 9365
+ 112 25
+ 17 113
= 9367 9368
spec 3693 5 3694
spec 9369 9301 9370
+ 9301 5
+ 17 9372
+ 9325 17
+ 112 9374
= 9375 113
+ 9325 1
+ 1 9325
= 9377 9378
spec 15 9301 1384
spec 9379 5 9380
refl 9373
law 9382
subst 9376 9372 9365 9381 9383
+ 9330 1
+ 112 9377
= 9385 9386
spec 3712 9301 3713
spec 9387 5 9388
subst 9364 9373 9366 9384 9389
subst 9364 9366 9307 9371 9390
refl 9359
law 9392
subst 9363 9358 9307 9391 9393
+ 9331 1
+ 9329 9385
= 9395 9396
* 389 389
* 127 9398
* 17 9399
+ 9400 5
+ 9401 1
+ 9400 8
= 9402 9403
all 9404
spec 23 9305 1384
spec 9405 9306 9406
spec 9397 5 9407
subst 9357 9359 9308 9394 9408
refl 9352
law 9410
subst 9356 9351 9308 9409 9411
+ 9332 1
+ 9326 9395
= 9413 9414
* 17 8514
+ 9416 5
+ 9417 1
+ 9416 8
= 9418 9419
all 9420
spec 23 9302 1384
spec 9421 9318 9422
spec 9415 5 9423
subst 9350 9352 9309 9412 9424
refl 9345
law 9426
subst 9349 9344 9309 9425 9427
+ 9333 1
+ 9324 9413
= 9429 9430
* 17 935
+ 9432 5
+ 9433 1
+ 9432 8
= 9434 9435
all 9436
spec 23 9300 1384
spec 9437 9319 9438
spec 9431 5 9439
subst 9343 9345 9310 9428 9440
refl 9338
law 9442
subst 9342 9337 9310 9441 9443
+ 9334 1
+ 9323 9429
= 9445 9446
+ 9372 1
+ 9301 8
= 9448 9449
all 9450
spec 23 64 1384
spec 9451 9320 9452
spec 9447 5 9453
subst 9336 9338 9311 9444 9454
= 9315 42
= 9314 1
+ 9302 17
+ 64 9458
* 9459 3629
+ 9326 112
+ 9323 9461
* 9462 3685
= 9463 1
+ 64 9300
+ 9465 9319
+ 9323 9324
+ 9467 1
+ 9323 9348
= 9468 9469
spec 9451 9300 9452
spec 9470 9319 9471
* 64 3629
* 9458 3629
+ 9473 9474
* 9323 3685
* 9461 3685
+ 9476 9477
= 9478 1
+ 9465 9474
+ 9467 9477
= 9481 9468
= 9477 1
+ 9302 9305
+ 9484 9306
+ 9326 9329
+ 9486 1
+ 9326 9362
= 9487 9488
spec 9421 9305 9422
spec 9489 9306 9490
* 9302 3629
* 17 3629
+ 9492 9493
* 9326 3685
* 112 3685
+ 9495 9496
= 9497 1
+ 9484 9493
+ 9486 9496
= 9500 9487
= 9496 1
+ 8683 9301
* 112 51
+ 9504 9325
= 9505 9378
spec 53 17 1384
refl 9503
law 9508
subst 9506 8683 17 9507 9509
* 112 233
+ 9504 435
= 9511 9512
* 127 8
+ 2855 2780
= 9514 9515
all 9516
spec 74 17 1384
spec 9517 51 9518
spec 9513 112 9519
subst 9502 9503 9306 9510 9520
refl 9499
law 9522
subst 9501 9493 9306 9521 9523
+ 1 9496
= 9497 9525
= 9495 1
* 9302 51
* 9302 112
+ 9528 9529
* 9326 51
* 9326 127
+ 9531 9532
= 9533 1
+ 9302 9529
+ 9326 9532
= 9536 9355
= 9532 1
* 9301 112
* 1 9539
* 9325 127
* 5 9541
= 9542 59
* 9325 1
* 112 2780
= 9544 9545
all 3571
spec 86 17 1384
spec 9547 112 9548
spec 9546 112 9549
refl 9540
law 9551
subst 9543 9539 9304 9550 9552
* 9326 1
* 5 9544
= 9554 9555
spec 85 9301 3558
spec 9556 112 9557
subst 9538 9540 9305 9553 9558
refl 9535
law 9560
subst 9537 9529 9305 9559 9561
+ 1 9532
= 9533 9563
spec 53 9302 1384
refl 9530
law 9566
subst 9564 9528 9302 9565 9567
subst 9534 9535 9484 9562 9568
* 9326 233
+ 9531 9554
= 9570 9571
* 9416 8
* 9416 5
* 9416 1
+ 9574 9575
= 9573 9576
all 9577
spec 74 9302 1384
spec 9578 51 9579
spec 9572 112 9580
subst 9527 9530 9484 9569 9581
refl 9494
law 9583
subst 9526 9492 9484 9582 9584
subst 9498 9499 9485 9524 9585
* 9461 1
+ 9554 435
= 9587 9588
* 9417 1
+ 9575 59
= 9590 9591
all 9592
spec 80 9302 1384
spec 9593 17 9594
spec 9589 3629 9595
subst 9483 9494 9485 9586 9596
subst 9483 9485 9319 9491 9597
refl 9480
law 9599
subst 9482 9474 9319 9598 9600
+ 1 9477
= 9478 9602
= 9476 1
* 64 51
* 64 112
+ 9605 9606
* 9323 51
* 9323 127
+ 9608 9609
= 9610 1
+ 64 9606
+ 9323 9609
= 9613 9341
* 9323 1
* 5 70
= 9615 9616
spec 85 5 3558
spec 9617 112 9618
refl 9612
law 9620
subst 9614 9606 9300 9619 9621
+ 1 9609
= 9610 9623
spec 53 64 1384
refl 9607
law 9626
subst 9624 9605 64 9625 9627
subst 9611 9612 9465 9622 9628
* 9323 233
+ 9608 9615
= 9630 9631
* 9301 8
* 9301 5
* 9301 1
+ 9634 9635
= 9633 9636
all 9637
spec 74 64 1384
spec 9638 51 9639
spec 9632 112 9640
subst 9604 9607 9465 9629 9641
refl 9475
law 9643
subst 9603 9473 9465 9642 9644
subst 9479 9480 9466 9601 9645
* 9462 1
+ 9615 9587
= 9647 9648
* 9372 1
+ 9635 59
= 9650 9651
all 9652
spec 80 64 1384
spec 9653 9458 9654
spec 9649 3629 9655
subst 9464 9475 9466 9646 9656
subst 9464 9466 9321 9472 9657
* 9459 304
* 9462 306
= 9660 9647
= 306 1
spec 9074 51 9075
= 1 3697
= 3697 1
= 8859 193
add0 112
law 9667
refl 3664
law 9669
subst 9666 3402 112 9668 9670
addS 112 0
law 9672
subst 9665 3664 304 9671 9673
refl 3660
law 9675
subst 9664 3660 304 9674 9676
subst 9662 3660 3629 9663 9677
refl 9659
law 9679
subst 9661 304 3629 9678 9680
* 1 306
= 9314 9682
= 9313 1
+ 64 9302
+ 9685 17
+ 9323 9326
+ 9687 1
+ 9323 9355
= 9688 9689
spec 9451 9302 9452
spec 9690 17 9691
= 9313 3656
= 9312 1
* 1 9365
* 5 25
+ 9323 59
= 9696 9697
spec 73 5 8733
spec 9698 9301 9699
= 9312 59
= 9295 1
= 9295 42
spec 3562 17 3563
refl 610
law 9705
subst 9703 518 9301 9704 9706
subst 9702 9372 9365 9381 9707
refl 613
law 9709
subst 9701 610 9365 9708 9710
subst 9694 9695 9685 9700 9711
refl 614
law 9713
subst 9693 613 9685 9712 9714
subst 9684 9686 9459 9692 9715
refl 615
law 9717
subst 9683 614 9459 9716 9718
subst 9457 9659 9460 9681 9719
subst 9457 9460 9321 9658 9720
refl 616
law 9722
subst 9456 615 9321 9721 9723
subst 9317 9322 9311 9455 9724
subst 9316 616 9311 9725 9723
+ 9305 9365
+ 9302 9727
+ 9300 9728
+ 64 9729
+ 17 9730
+ 17 9325
+ 9329 9732
+ 9326 9733
+ 9324 9734
+ 9323 9735
+ 112 9736
= 9737 1
+ 17 9729
+ 64 9739
+ 112 9735
+ 9323 9741
= 9742 9341
= 9741 1
+ 17 9728
+ 9300 9745
+ 112 9734
+ 9324 9747
= 9748 9348
= 9747 1
+ 17 9727
+ 9302 9751
+ 112 9733
+ 9326 9753
= 9754 9355
= 9753 1
+ 9305 9366
+ 112 9732
+ 9329 9758
= 9759 9362
refl 9757
law 9761
subst 9760 9366 9307 9371 9762
+ 112 9362
+ 9329 113
= 9764 9765
spec 3693 9305 3694
spec 9766 9365 9767
subst 9756 9757 9308 9763 9768
refl 9752
law 9770
subst 9755 9751 9308 9769 9771
+ 112 9355
+ 9326 113
= 9773 9774
spec 3693 9302 3694
spec 9775 9727 9776
subst 9750 9752 9309 9772 9777
refl 9746
law 9779
subst 9749 9745 9309 9778 9780
+ 112 9348
+ 9324 113
= 9782 9783
spec 3693 9300 3694
spec 9784 9728 9785
subst 9744 9746 9310 9781 9786
refl 9740
law 9788
subst 9743 9739 9310 9787 9789
+ 112 9341
+ 9323 113
= 9791 9792
spec 3693 64 3694
spec 9793 9729 9794
subst 9738 9740 9311 9790 9795
= 9297 113
= 9296 1
+ 1 1080
+ 51 9799
* 9800 9365
+ 5 338
+ 51 9802
* 9803 9732
= 9804 1
+ 9300 9484
+ 64 9806
+ 9365 9807
+ 9324 9486
+ 9323 9809
+ 9732 9810
= 9811 1
+ 9305 9301
+ 9302 9813
+ 9300 9814
+ 64 9815
+ 5 9816
+ 9329 9325
+ 9326 9818
+ 9324 9819
+ 9323 9820
+ 17 9821
= 9822 1
+ 5 9815
+ 64 9824
+ 17 9820
+ 9323 9826
= 9827 9341
= 9826 1
+ 5 9814
+ 9300 9830
+ 17 9819
+ 9324 9832
= 9833 9348
= 9832 1
+ 5 9813
+ 9302 9836
+ 17 9818
+ 9326 9838
= 9839 9355
+ 17 9362
+ 9329 25
= 9841 9842
spec 8928 9305 8929
spec 9843 9301 9844
refl 9837
law 9846
subst 9840 9836 9727 9845 9847
+ 17 9355
+ 9326 25
= 9849 9850
spec 8928 9302 8929
spec 9851 9813 9852
subst 9835 9837 9728 9848 9853
refl 9831
law 9855
subst 9834 9830 9728 9854 9856
+ 17 9348
+ 9324 25
= 9858 9859
spec 8928 9300 8929
spec 9860 9814 9861
subst 9829 9831 9729 9857 9862
refl 9825
law 9864
subst 9828 9824 9729 9863 9865
+ 17 9341
+ 9323 25
= 9867 9868
spec 8928 64 8929
spec 9869 9815 9870
subst 9823 9825 9730 9866 9871
+ 9301 9807
+ 5 9873
+ 9325 9810
+ 17 9875
= 9876 25
= 9875 1
+ 9301 9806
+ 64 9879
+ 9325 9809
+ 9323 9881
= 9882 9341
= 9881 1
+ 9301 9484
+ 9300 9885
+ 9325 9486
+ 9324 9887
= 9888 9348
= 9887 1
+ 9301 9305
+ 9302 9891
+ 9325 9329
+ 9326 9893
= 9894 9355
spec 9379 9305 9380
refl 9892
law 9897
subst 9895 9891 9813 9896 9898
+ 9325 9355
+ 9326 9377
= 9900 9901
+ 8514 8
+ 8514 1
+ 5 9904
= 9903 9905
all 9906
spec 34 9301 1384
spec 9907 9302 9908
spec 9902 9305 9909
subst 9890 9892 9814 9899 9910
refl 9886
law 9912
subst 9889 9885 9814 9911 9913
+ 9325 9348
+ 9324 9377
= 9915 9916
spec 9907 9300 9908
spec 9917 9484 9918
subst 9884 9886 9815 9914 9919
refl 9880
law 9921
subst 9883 9879 9815 9920 9922
+ 9325 9341
+ 9323 9377
= 9924 9925
spec 9907 64 9908
spec 9926 9806 9927
subst 9878 9880 9816 9923 9928
refl 9874
law 9930
subst 9877 9873 9816 9929 9931
+ 9732 1
+ 17 9377
= 9933 9934
spec 8587 9301 8588
spec 9935 9807 9936
subst 9812 9874 9817 9932 9937
subst 9812 9817 9730 9872 9938
* 51 9365
* 9799 9365
+ 9940 9941
* 51 9732
* 9802 9732
+ 9943 9944
= 9945 1
+ 9365 9941
+ 9732 9944
= 9948 9933
= 9944 1
+ 9300 9305
+ 9685 9951
+ 9324 9329
+ 9687 9953
= 9954 1
+ 9302 9951
+ 64 9956
+ 9326 9953
+ 9323 9958
= 9959 9341
+ 9326 9348
+ 9324 9355
= 9961 9962
+ 9416 1
+ 5 9964
= 9419 9965
all 9966
spec 34 9302 1384
spec 9967 9300 9968
spec 9963 9305 9969
refl 9957
law 9971
subst 9960 9956 9806 9970 9972
spec 9690 9951 9691
subst 9955 9957 9807 9973 9974
* 1080 9365
+ 9695 9976
* 5 9732
* 338 9732
+ 9978 9979
= 9980 1
+ 9685 9976
+ 9687 9979
= 9983 9688
= 9979 1
* 1080 5
* 1080 9301
+ 9986 9987
* 338 17
* 338 9325
+ 9989 9990
= 9991 1
+ 9300 9987
+ 9324 9990
= 9994 9348
= 9990 1
* 112 9301
* 1 9997
* 127 9325
* 5 9999
= 10000 59
= 9999 1
* 518 112
* 3276 127
= 10004 2698
refl 10003
law 10006
subst 10005 518 9301 9704 10007
= 1 10004
* 3276 1
* 127 435
= 10010 10011
spec 3576 17 3577
spec 10012 112 10013
subst 10009 10003 9997 10014 10007
subst 10002 10003 9539 10008 10015
subst 10002 9539 9304 9550 10016
refl 9998
law 10018
subst 10001 9997 9304 10017 10019
spec 3557 9301 3559
subst 9996 9998 9305 10020 10021
refl 9993
law 10023
subst 9995 9987 9305 10022 10024
+ 1 9990
= 9991 10026
= 9989 1
* 1 148
* 5 146
= 10030 59
spec 3562 5 3563
refl 10029
law 10033
subst 10031 148 9299 10032 10034
spec 3557 5 3559
subst 10028 10029 9300 10035 10036
refl 9988
law 10038
subst 10027 9986 9300 10037 10039
subst 9992 9993 9951 10025 10040
* 338 25
+ 9989 3555
= 10042 10043
* 17 389
* 10045 8
* 10045 5
* 10045 1
+ 10047 10048
= 10046 10049
all 10050
spec 74 1080 1384
spec 10051 5 10052
spec 10044 9301 10053
subst 9985 9988 9951 10041 10054
refl 9982
law 10056
subst 9984 9976 9951 10055 10057
+ 1 9979
= 9980 10059
refl 9977
law 10061
subst 10060 9695 9685 9700 10062
subst 9981 9982 9952 10058 10063
* 9802 1
+ 59 3555
= 10065 10066
spec 79 1080 8759
spec 10067 9365 10068
subst 9950 9977 9952 10064 10069
subst 9950 9952 9807 9975 10070
refl 9947
law 10072
subst 9949 9941 9807 10071 10073
+ 1 9944
= 9945 10075
= 9943 1
* 51 9301
+ 245 10078
* 51 9325
+ 4373 10080
= 10081 1
+ 5 10078
+ 17 10080
= 10084 25
spec 56 9301 1384
refl 10083
law 10087
subst 10085 10078 9301 10086 10088
+ 1 10080
= 10081 10090
spec 56 5 1384
refl 10079
law 10093
subst 10091 245 5 10092 10094
subst 10082 10083 9365 10089 10095
* 51 25
+ 4373 55
= 10097 10098
* 51 8
+ 245 55
= 10100 10101
all 10102
spec 74 51 1384
spec 10103 5 10104
spec 10099 9301 10105
subst 10077 10079 9365 10096 10106
refl 9942
law 10108
subst 10076 9940 9365 10107 10109
subst 9946 9947 9808 10074 10110
* 9803 1
+ 55 10065
= 10112 10113
spec 8848 9799 8849
spec 10114 9365 10115
subst 9805 9942 9808 10111 10116
subst 9805 9808 9730 9939 10117
* 9800 610
* 9803 9295
= 10120 10112
refl 10119
law 10122
subst 10121 610 9365 9708 10123
* 1 9295
= 9296 10125
= 308 1
+ 9799 51
+ 9802 51
= 10129 1
+ 51 1080
+ 1 10131
+ 5 233
+ 51 8
= 10133 10134
spec 34 1 1384
spec 33 51 10136
spec 10135 1080 10137
+ 1080 51
+ 1 10139
+ 338 51
+ 5 10141
= 10142 8
+ 338 1
+ 1 338
= 10144 10145
spec 15 1080 1384
spec 10146 51 10147
refl 10140
law 10149
subst 10143 10139 10131 10148 10150
+ 9802 1
+ 5 10144
= 10152 10153
spec 22 1080 8629
spec 10154 51 10155
subst 10130 10140 10132 10151 10156
subst 10130 10132 9800 10138 10157
s 9799
= 1 10129
+ 9799 0
s 10161
+ 9802 0
s 10163
= 10164 193
add0 9799
law 10166
refl 10162
law 10168
subst 10165 10161 9799 10167 10169
addS 9799 0
law 10171
subst 10130 10162 10159 10170 10172
refl 10128
law 10174
subst 10160 10128 10159 10173 10175
= 308 193
= 307 1
* 3629 1
* 3685 5
= 10180 1
+ 55 435
+ 245 2855
= 10183 1
+ 1 435
+ 5 2855
= 10186 8
refl 10185
law 10188
subst 10187 435 1080 3564 10189
+ 1 2855
= 10183 10191
refl 10182
law 10193
subst 10192 55 1 9230 10194
subst 10184 10185 9799 10190 10195
* 3685 1
+ 55 2780
= 10197 10198
spec 8848 112 8849
spec 10199 1 10200
subst 10181 10182 9799 10196 10201
= 307 64
refl 473
law 10204
subst 10203 304 3629 9678 10205
subst 10178 10179 9799 10202 10206
refl 609
law 10208
subst 10177 473 9799 10207 10209
subst 10127 10159 10128 10176 10210
subst 10127 10128 9800 10158 10211
refl 611
law 10213
subst 10126 609 9800 10212 10214
subst 9798 10119 9801 10124 10215
subst 9798 9801 9730 10118 10216
refl 612
law 10218
subst 9797 611 9730 10217 10219
subst 9298 9731 9311 9796 10220
subst 9298 9311 616 9726 10221
gen 10222
gen 10223
gen 10224
gen 10225
mp 621 9294 10226
intro 10227
imp 588 8034
all 10229
imp 10230 89
all 10231
imp 10232 89
imp 204 10233
all 10234
spec 10234 1 1384
spec 92 1 1384
mp 92 10236 10237
intro 10238
imp 472 8034
all 10240
imp 10241 89
all 10242
imp 10243 89
imp 219 10244
imp 10234 10245
all 10246
= 7 0
imp 10248 89
all 10249
imp 10250 89
imp 10251 599
all 10252
imp 10253 89
all 10254
imp 10255 89
imp 97 10256
ind 10234
* 6 112
s 10259
* 10260 1
* 266 0
s 10262
= 10261 10263
imp 10264 89
all 10265
imp 10266 89
imp 10251 10267
all 10268
spec 10254 0 1384
spec 181 1 1384
imp 97 186
imp 388 10272
imp 108 4484
imp 1359 10274
all 10275
spec 125 193 1384
spec 10276 0 10277
spec 10273 1 10278
mp 10251 10279 1384
spec 97 1 1384
mp 97 10280 10281
mp 180 10271 10282
intro 10283
dne 10284
intro 10285
gen 10286
mp 10269 10270 10287
intro 10288
intro 10289
mp 10257 10258 10290
spec 7250 5 7251
mp 102 10292 7253
mp 219 10293 1384
mp 204 1384 10294
= 7 306
imp 10296 89
all 10297
imp 10298 89
* 6743 17
s 10300
= 8044 10301
imp 10302 89
all 10303
imp 10304 89
imp 10299 10305
all 10306
imp 10307 89
all 10308
imp 10309 89
* 549 5
= 10311 8256
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
= 113 112
imp 10318 89
all 10319
imp 10320 89
* 678 5
= 10322 8267
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 8025 10329
imp 8195 10330
imp 6741 10331
imp 1263 10332
imp 1480 6787
imp 369 10334
all 10335
* 825 5
s 8292
= 10337 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 219 10345
imp 1636 10346
imp 10336 10347
imp 1540 10348
all 10349
= 59 280
imp 10351 89
all 10352
imp 10353 89
imp 533 10354
imp 369 10355
all 10356
* 857 5
* 5993 1
s 10359
= 10358 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 219 10367
imp 544 10368
imp 10357 10369
imp 1657 10370
all 10371
all 10372
spec 565 112 1384
spec 10373 17 10374
spec 10350 17 10375
spec 10333 5 10376
mp 529 10377 1384
mp 540 10378 1384
spec 92 17 1384
mp 10321 10379 10380
mp 879 10381 1384
= 7 723
imp 10383 89
all 10384
imp 10385 89
* 8397 17
s 10387
= 8429 10388
imp 10389 89
all 10390
imp 10391 89
imp 10386 10392
all 10393
imp 10394 89
all 10395
imp 10396 89
= 7 927
imp 10398 89
all 10399
imp 10400 89
* 7000 1
* 7031 17
s 10403
= 10402 10404
imp 10405 89
all 10406
imp 10407 89
imp 10401 10408
all 10409
imp 10410 89
all 10411
imp 10412 89
* 127 10388
+ 10414 17
* 8397 10415
s 10416
= 8429 10417
imp 10418 89
all 10419
imp 10420 89
imp 10386 10421
all 10422
* 17 8256
+ 10424 1
spec 10411 10425 1384
* 857 1
= 10427 5
imp 10428 89
all 10429
imp 10430 89
s 8506
* 8093 10432
* 112 10432
+ 10434 5
* 6743 10435
s 10436
= 1 10417
* 8397 1
s 10439
* 127 10440
+ 10441 1
* 8397 10442
s 10443
* 8399 10440
= 10444 10445
* 7031 1
s 10447
* 5 10448
+ 10449 1
* 7031 10450
s 10451
* 7031 5
s 10453
* 10454 10448
= 10452 10455
all 10456
spec 576 6743 1384
spec 10457 112 10458
spec 10446 5 10459
refl 10437
law 10461
subst 10438 10437 10433 10460 10462
= 1 127
imp 10464 89
* 8399 10388
= 8429 10466
imp 10467 89
all 10468
imp 10469 89
* 7031 389
s 10471
= 10427 10472
imp 10473 89
all 10474
imp 10475 89
* 10472 5
= 10427 10477
imp 10478 89
all 10479
imp 10480 89
imp 10476 10481
= 8349 17
imp 10483 89
all 10484
imp 10485 89
= 8349 69
imp 10487 89
all 10488
imp 10489 89
imp 10486 10490
all 10491
* 193 260
s 10493
spec 446 10494 1384
spec 10492 8093 10495
spec 10482 10432 10496
= 7 389
imp 10498 89
all 10499
imp 10500 89
= 10402 10472
imp 10502 89
all 10503
imp 10504 89
imp 8426 10505
spec 10506 1 1384
spec 210 1 1384
spec 209 127 10508
spec 449 1 1384
spec 448 127 10510
mp 10386 10511 1384
mp 1333 10509 10512
mp 10465 10513 1384
mp 10501 10507 10514
mp 8433 10497 10515
mp 10470 1384 10516
intro 10517
* 7031 112
s 10519
* 10472 10520
= 10402 10521
imp 10522 89
all 10523
imp 10524 89
subst 2603 1 127 1384 2605
* 927 280
s 10527
* 10528 1
= 10529 5
imp 10530 89
all 10531
imp 10532 89
* 10432 8093
= 1 10466
* 8399 1
* 1 8399
= 10536 10537
spec 66 8093 1384
spec 10538 10432 10539
refl 10433
law 10541
subst 10535 10433 10534 10540 10542
* 5963 1
= 10544 10388
imp 10545 89
all 10546
imp 10547 89
= 10529 10520
imp 10549 89
all 10550
imp 10551 89
* 10520 5
= 10529 10553
imp 10554 89
all 10555
imp 10556 89
imp 10552 10557
* 1449 862
s 10559
* 10560 1
= 10561 17
imp 10562 89
all 10563
imp 10564 89
= 10561 69
imp 10566 89
all 10567
imp 10568 89
imp 10565 10569
all 10570
spec 446 5934 1384
spec 10571 10432 10572
spec 10558 8093 10573
* 5934 17
= 10575 10432
spec 10546 17 1384
mp 10576 10577 1384
intro 10578
mp 10548 10574 10579
subst 10533 10534 10433 10543 10580
subst 10525 127 1 10526 10581
mp 10470 1384 10582
intro 10583
mp 10465 10518 10584
intro 10585
dne 10586
subst 10431 10433 10437 10463 10587
intro 10588
gen 10589
mp 10423 10426 10590
intro 10591
mp 10413 1384 10592
intro 10593
gen 10594
mp 10314 1384 10595
intro 10596
dne 10597
mp 10397 1384 10598
intro 10599
gen 10600
mp 10317 10382 10601
intro 10602
dne 10603
mp 10310 1384 10604
intro 10605
gen 10606
mp 10232 10295 10607
intro 10608
dne 10609
intro 10610
intro 10611
gen 10612
mp 10247 10291 10613
mp 10235 10239 10614
intro 10615
intro 10616
gen 10617
gen 10618
mp 608 10228 10619
intro 10620
s 148
* 17 10622
+ 10623 5
* 112 10624
s 10625
= 10626 1
* 17 17
* 5 10628
* 1 10629
+ 4900 9323
+ 10630 10631
+ 51 10632
s 518
* 10634 10622
= 1 10635
= 10635 1
+ 51 9323
+ 51 4900
* 10638 10639
+ 51 9301
+ 51 9299
* 10641 10642
= 10643 1
+ 10630 9323
+ 10639 10645
* 5 9304
+ 10647 9301
+ 10642 10648
= 10649 1
+ 4900 10645
+ 51 10651
+ 9299 10648
+ 51 10653
= 10654 233
+ 10647 1
+ 9299 10656
+ 9299 1
+ 10647 10658
= 10657 10659
+ 5069 8
+ 5069 1
+ 5 10662
= 10661 10663
all 10664
spec 34 4900 1384
spec 10665 10630 10666
spec 10660 9323 10667
refl 10652
law 10669
subst 10655 10651 10632 10668 10670
+ 10642 1
+ 51 10658
= 10672 10673
+ 8844 1
= 10675 10134
all 10676
spec 23 51 1384
spec 10677 4900 10678
spec 10674 10645 10679
subst 10650 10652 10633 10671 10680
* 51 10639
* 9323 10639
+ 10682 10683
* 51 10642
* 9301 10642
+ 10685 10686
= 10687 1
+ 10639 10683
+ 10642 10686
= 10690 10672
= 10686 1
+ 9323 10630
+ 9301 1
+ 1 9301
= 10694 10695
spec 15 9323 1384
spec 10696 10630 10697
* 9323 4900
+ 9608 10699
* 9301 51
* 9301 9299
+ 10701 10702
= 10703 1
+ 9323 10699
+ 9301 10702
= 10706 10694
= 10702 1
* 1 10628
* 5 10709
* 5 9303
* 17 10711
= 10712 1
* 64 10628
spec 9617 10628 9618
* 59 10628
* 69 9303
* 1 9303
= 10717 10718
= 70 4900
spec 66 5 1384
spec 10720 1 10721
refl 10716
law 10723
subst 10719 59 64 10722 10724
= 1 10717
* 148 1
* 112 59
= 10727 10728
all 10729
spec 86 5 1384
spec 10730 1 10731
spec 84 10628 10732
subst 10726 10716 10710 10733 10724
subst 10713 10716 10714 10725 10734
subst 10713 10714 10630 10715 10735
* 17 4900
* 5 10737
* 112 9299
* 17 10739
= 10740 70
= 10739 1
* 4900 17
* 9299 1
* 5 435
= 10744 10745
spec 85 17 3558
spec 10746 17 10747
* 70 17
* 148 112
= 10750 1080
= 435 1080
spec 66 17 1384
spec 10752 1 10753
refl 10749
law 10755
subst 10751 70 4900 10754 10756
= 1 10750
spec 9547 1 9548
spec 10729 17 10759
subst 10758 10749 10737 10760 10756
subst 10742 10749 10743 10757 10761
subst 10742 10743 10709 10748 10762
refl 10738
law 10764
subst 10741 10737 10709 10763 10765
* 17 435
= 9635 10767
spec 10730 17 10731
spec 10768 4900 10769
subst 10708 10738 10710 10766 10770
subst 10708 10710 10630 10736 10771
refl 10705
law 10773
subst 10707 10699 10630 10772 10774
+ 1 10702
= 10703 10776
spec 53 9323 1384
refl 10700
law 10779
subst 10777 9608 9323 10778 10780
subst 10704 10705 10693 10775 10781
* 9301 233
+ 10701 9635
= 10783 10784
* 9325 8
* 9325 5
+ 10787 9544
= 10786 10788
all 10789
spec 74 9323 1384
spec 10790 51 10791
spec 10785 4900 10792
subst 10692 10700 10693 10782 10793
subst 10692 10693 10645 10698 10794
refl 10689
law 10796
subst 10691 10683 10645 10795 10797
+ 1 10686
= 10687 10799
= 10685 1
* 51 51
* 51 4900
+ 10802 10803
* 51 9299
+ 10802 10805
= 10806 1
+ 51 10803
+ 51 10805
= 10809 233
spec 56 4900 1384
refl 10808
law 10812
subst 10810 10803 4900 10811 10813
+ 1 10805
= 10806 10815
spec 56 51 1384
refl 10804
law 10818
subst 10816 10802 51 10817 10819
subst 10807 10808 10639 10814 10820
* 51 233
+ 10802 55
= 10822 10823
spec 10103 51 10104
spec 10824 4900 10825
subst 10801 10804 10639 10821 10826
refl 10684
law 10828
subst 10800 10682 10639 10827 10829
subst 10688 10689 10646 10798 10830
* 10641 1
+ 55 9635
= 10832 10833
spec 8848 9323 8849
spec 10834 10639 10835
subst 10644 10684 10646 10831 10836
subst 10644 10646 10633 10681 10837
* 10638 567
* 10641 10622
= 10840 10832
= 10622 1
+ 4900 51
+ 1 9299
= 10658 10844
spec 15 4900 1384
spec 10845 51 10846
s 4900
+ 9299 51
= 1 10849
= 10849 1
+ 4900 0
s 10852
+ 9299 0
s 10854
= 10855 193
add0 4900
law 10857
refl 10853
law 10859
subst 10856 10852 4900 10858 10860
addS 4900 0
law 10862
subst 10851 10853 10848 10861 10863
refl 10843
law 10865
subst 10850 10843 10848 10864 10866
= 10622 193
refl 567
law 10869
subst 10868 70 4900 10754 10870
subst 10842 10848 10843 10867 10871
subst 10842 10843 10639 10847 10872
refl 10839
law 10874
subst 10841 567 10639 10873 10875
* 1 10622
= 10635 10877
= 10634 1
+ 9323 51
spec 10696 51 10697
s 9323
+ 9301 51
= 1 10883
= 10883 1
+ 9323 0
s 10886
+ 9301 0
s 10888
= 10889 193
add0 9323
law 10891
refl 10887
law 10893
subst 10890 10886 9323 10892 10894
addS 9323 0
law 10896
subst 10885 10887 10882 10895 10897
refl 10880
law 10899
subst 10884 10880 10882 10898 10900
= 10634 193
spec 10752 5 10753
refl 572
law 10904
subst 10902 69 9323 10903 10905
subst 10879 10882 10880 10901 10906
subst 10879 10880 10638 10881 10907
refl 573
law 10909
subst 10878 572 10638 10908 10910
subst 10637 10839 10640 10876 10911
subst 10637 10640 10633 10838 10912
subst 10636 573 10633 10913 10910
+ 10632 51
+ 9299 9301
+ 10647 10916
+ 10917 51
= 10918 1
+ 51 10631
+ 10630 10920
+ 10647 233
+ 51 10656
= 10922 10923
* 17 9328
+ 10925 8
+ 10925 1
+ 5 10927
= 10926 10928
all 10929
spec 34 10630 1384
spec 10930 51 10931
spec 10924 10631 10932
+ 10631 51
+ 10630 10934
+ 10916 51
+ 10647 10936
= 10937 10656
= 10936 1
+ 4900 10638
+ 9299 233
= 10941 10673
spec 10665 51 10666
spec 10942 9323 10943
+ 4900 10880
+ 9299 10883
= 10946 10658
refl 10945
law 10948
subst 10947 10880 10638 10881 10949
+ 10916 1
+ 9299 10694
= 10951 10952
+ 5069 5
+ 10954 1
= 10955 10661
all 10956
spec 23 4900 1384
spec 10957 9323 10958
spec 10953 51 10959
subst 10939 10945 10940 10950 10960
subst 10939 10940 10920 10944 10961
refl 10935
law 10963
subst 10938 10934 10920 10962 10964
+ 10917 1
+ 10647 10951
= 10966 10967
+ 10925 5
+ 10969 1
= 10970 10926
all 10971
spec 23 10630 1384
spec 10972 10631 10973
spec 10968 51 10974
subst 10919 10935 10921 10965 10975
subst 10919 10921 10633 10933 10976
s 10632
= 1 10918
+ 10632 0
s 10980
+ 10917 0
s 10982
= 10983 193
add0 10632
law 10985
refl 10981
law 10987
subst 10984 10980 10632 10986 10988
addS 10632 0
law 10990
subst 10919 10981 10978 10989 10991
refl 10915
law 10993
subst 10979 10915 10978 10992 10994
= 10626 193
= 10625 1
* 1 9323
+ 10998 5
+ 1 10999
* 17 11000
* 5 9301
+ 11002 17
+ 5 11003
* 112 11004
= 11005 1
* 17 10999
+ 70 11007
* 112 11003
+ 148 11009
= 11010 1
+ 4900 11007
+ 9299 11009
= 11013 10658
= 11009 1
* 17 10998
+ 11016 69
* 112 11002
+ 11018 518
= 11019 1
+ 10630 69
+ 10647 518
= 11022 10656
refl 11021
law 11024
subst 11023 69 9323 10903 11025
+ 1 518
= 11019 11027
= 11018 1
* 17 9323
* 1 11030
* 5 9997
= 11032 59
= 9997 1
* 9323 17
spec 10768 17 10769
* 69 17
= 10003 1080
refl 11037
law 11039
subst 11038 69 9323 10903 11040
= 1 10003
* 518 1
* 112 70
= 11043 11044
spec 9547 5 9548
spec 11045 17 11046
subst 11042 11037 11030 11047 11040
subst 11034 11037 11035 11041 11048
subst 11034 11035 10629 11036 11049
refl 11031
law 11051
subst 11033 11030 10629 11050 11052
* 4900 9323
spec 10746 9323 10747
* 70 9323
* 148 9301
= 11057 9302
refl 11056
law 11059
subst 11058 70 4900 10754 11060
= 1 11057
spec 10729 9323 10759
subst 11062 11056 11016 11063 11060
subst 11029 11056 11054 11061 11064
subst 11029 11054 11031 11055 11065
subst 11029 11031 10630 11053 11066
refl 11017
law 11068
subst 11028 11016 10630 11067 11069
subst 11020 11021 10645 11026 11070
+ 11002 1
* 112 11072
+ 11018 435
= 11073 11074
spec 9517 10998 9518
spec 11075 5 11076
subst 11015 11017 10645 11071 11077
refl 11012
law 11079
subst 11014 11007 10645 11078 11080
+ 1 11009
= 11010 11082
refl 11008
law 11084
subst 11083 70 4900 10754 11085
subst 11011 11012 10651 11081 11086
spec 9517 1 9518
spec 8696 10999 11088
subst 11006 11008 10651 11087 11089
subst 11006 10651 10632 10668 11090
= 10625 435
= 10624 1
+ 10999 1
+ 11003 5
= 11095 1
+ 10998 13
+ 11002 8
+ 5 11072
= 11098 11099
* 17 9325
+ 11101 8
+ 11101 1
+ 5 11103
= 11102 11104
all 11105
spec 34 10998 1384
spec 11106 1 11107
spec 11100 5 11108
+ 10998 8
+ 11002 18
= 11111 11072
refl 11110
law 11113
subst 11112 8 13 8886 11114
+ 11003 1
+ 11002 25
= 11116 11117
+ 11101 5
+ 11119 1
= 11120 11102
all 11121
spec 23 10998 1384
spec 11122 5 11123
spec 11118 1 11124
subst 11096 11110 11097 11115 11125
subst 11096 11097 11000 11109 11126
= 10624 13
= 10623 1
* 5 10639
* 17 10642
= 11131 1
+ 5 10998
spec 8003 10998 8004
* 5 4900
+ 8680 11135
* 17 9299
+ 8683 11137
= 11138 1
+ 5 11135
+ 17 11137
= 11141 25
= 11137 1
* 64 17
spec 9617 17 9618
* 59 17
* 69 112
= 11147 1080
refl 11146
law 11149
subst 11148 59 64 10722 11150
= 1 11147
spec 84 17 10732
subst 11152 11146 11135 11153 11150
subst 11143 11146 11144 11151 11154
subst 11143 11144 10998 11145 11155
refl 11140
law 11157
subst 11142 11135 10998 11156 11158
+ 1 11137
= 11138 11160
refl 11136
law 11162
subst 11161 8680 5 3369 11163
subst 11139 11140 11133 11159 11164
spec 8712 4900 8713
subst 11132 11136 11133 11165 11166
subst 11132 11133 10999 11134 11167
= 10623 70
refl 568
law 11170
subst 11169 567 10639 10873 11171
subst 11129 11130 10999 11168 11172
refl 569
law 11174
subst 11128 568 10999 11173 11175
subst 11093 11094 11000 11127 11176
refl 570
law 11178
subst 11092 569 11000 11177 11179
subst 10997 11001 10632 11091 11180
refl 571
law 11182
subst 10996 570 10632 11181 11183
subst 10627 10978 10915 10995 11184
subst 10627 10915 10633 10977 11185
subst 10627 10633 573 10914 11186
gen 11187
gen 11188
gen 11189
mp 577 10621 11190
intro 11191
* 5311 5
* 5934 1
s 11194
= 11193 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 58 389
imp 11203 89
all 11204
spec 6740 193 1384
spec 425 1 1384
mp 425 11206 11207
imp 794 186
imp 6591 11209
spec 10276 17 10277
spec 11210 112 11211
+ 193 5
= 11213 17
spec 586 5 1384
+ 6 17
= 11216 1
+ 51 13
+ 168 5
= 1 11219
= 11219 1
+ 3627 5
= 11222 1
+ 51 18
= 11224 233
refl 10134
law 11226
subst 11225 8 13 8886 11227
+ 3627 1
+ 51 25
= 11229 11230
spec 10677 5 10678
spec 11231 1 11232
subst 11223 10134 11218 11228 11233
= 11219 13
= 168 1
+ 5 51
spec 8003 51 8004
= 1 3655
= 3655 1
+ 5 0
s 11241
= 3663 193
add0 5
law 11244
refl 11242
law 11246
subst 11243 11241 5 11245 11247
addS 5 0
law 11249
subst 11240 11242 6 11248 11250
refl 11237
law 11252
subst 11239 11237 6 11251 11253
subst 11236 11237 8844 11238 11254
refl 7
law 11256
subst 11235 6 8844 11255 11257
subst 11221 10675 11218 11234 11258
subst 11220 7 11218 11259 11257
+ 233 5
spec 10677 1 10678
spec 10676 5 11262
= 11216 42
= 6 1
+ 1 51
spec 15 1 1384
spec 14 51 11267
= 1 11237
= 11237 1
+ 1 0
s 11271
= 11242 193
add0 1
law 11274
refl 11272
law 11276
subst 11273 11271 1 11275 11277
addS 1 0
law 11279
subst 11270 11272 193 11278 11280
refl 11266
law 11282
subst 11269 11266 193 11281 11283
subst 11265 11266 233 11268 11284
refl 11213
law 11286
subst 11264 193 233 11285 11287
subst 11217 11261 11218 11263 11288
subst 11217 11218 7 11260 11289
subst 11217 7 17 1384 11290
mp 11214 11215 11291
intro 11292
mp 588 11212 11293
mp 1520 11294 1384
mp 8025 11208 11295
* 6882 5
s 10544
= 11297 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
* 5311 1
* 5310 5310
* 5310 11307
s 11308
= 11306 11309
imp 11310 89
all 11311
= 233 5310
imp 11313 89
all 11314
imp 11315 89
spec 516 545 1384
= 233 307
imp 11318 89
all 11319
imp 11320 89
imp 369 11321
imp 8203 11322
spec 433 168 1384
spec 11323 389 11324
mp 8199 11325 8234
mp 1540 11326 1384
mp 11316 11317 11327
* 723 280
s 11329
* 11330 5
s 10529
= 11331 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
* 306 17
* 306 6881
* 11340 11341
+ 11342 5
* 6882 11343
= 11344 11298
imp 11345 89
all 11346
imp 11347 89
* 304 5310
* 2922 11349
+ 11350 1
spec 11337 11351 1384
* 5311 11351
* 5934 11350
s 11354
= 11353 11355
spec 11346 11350 1384
= 11344 1
* 5311 11350
+ 11359 11306
* 6882 11342
+ 11361 11297
= 11362 1
+ 11359 11309
* 6881 6881
* 6881 11365
s 11366
+ 11361 11367
= 11368 1
* 677 11350
s 11370
+ 11359 11371
* 5872 11342
s 11373
+ 11361 11374
= 11375 1
+ 5311 677
* 11377 11350
s 11378
+ 6882 5872
* 11380 11342
s 11381
* 1 11342
s 11383
= 11382 11384
= 1 5963
= 5963 1
+ 304 168
* 11388 260
s 11389
+ 306 304
* 11391 683
s 11392
= 11393 1
+ 5310 677
s 11395
= 1 11380
+ 6882 1
+ 6881 1
s 11399
= 11398 11400
spec 11 5310 1384
spec 11401 677 11402
refl 11377
law 11404
subst 11397 11377 11396 11403 11405
= 11393 193
* 11391 1
+ 730 473
= 11408 11409
+ 723 5
* 11411 1
+ 7479 59
= 11412 11413
all 11414
spec 80 304 1384
spec 11415 168 11416
spec 11410 260 11417
refl 11390
law 11419
subst 11407 11389 11395 11418 11420
subst 11394 11396 11377 11406 11421
s 3451
= 5963 11423
+ 304 17
s 11425
= 1 11391
addS 304 17
law 11428
refl 11388
law 11430
subst 11427 11388 11426 11429 11431
= 723 193
+ 306 112
= 1 11434
refl 11425
law 11436
subst 11435 11425 127 1384 11437
refl 306
law 11439
subst 11433 127 11425 11438 11440
subst 8855 11426 11388 11432 11441
refl 5934
law 11443
subst 11424 306 11388 11442 11444
subst 11387 11390 11377 11422 11445
subst 11386 5934 11377 11446 11444
refl 11379
law 11448
subst 11385 11377 5934 11447 11449
+ 11359 11370
s 11451
+ 11361 11373
s 11453
= 11454 193
= 1 11381
* 11380 1
* 6882 1
* 5872 1
+ 11458 11459
= 11457 11460
+ 11330 5
* 11462 1
* 11330 1
+ 11464 59
= 11463 11465
all 11466
spec 80 5311 1384
spec 11467 677 11468
spec 11461 11350 11469
refl 11378
law 11471
subst 11456 11378 11451 11470 11472
refl 11452
law 11474
subst 11455 11451 11378 11473 11475
addS 11359 11370
law 11477
subst 11376 11452 11379 11476 11478
subst 11376 11379 11355 11450 11479
+ 11361 193
= 11368 11481
= 1 11373
= 11373 1
* 168 2922
* 260 11349
* 11485 11486
* 683 11341
* 1 11488
= 11489 11366
* 304 11340
= 1 11491
= 11491 1
* 168 5
* 304 11494
* 304 17
* 306 11496
= 11497 730
refl 11495
law 11499
subst 11498 11494 260 1384 11500
+ 11002 9299
+ 9323 11502
+ 5 11503
= 1 11497
= 11497 1
+ 5 9323
* 3629 11507
* 3685 9306
= 11509 1
+ 11507 11502
+ 9306 1
+ 17 10694
= 11512 11513
spec 8587 9323 8588
spec 11514 11502 11515
* 51 11507
* 112 11507
+ 11517 11518
* 51 9306
* 127 9306
+ 11520 11521
= 11522 1
+ 11507 11518
+ 9306 11521
= 11525 11512
= 11521 1
+ 9299 11002
+ 1 5069
= 10662 11529
spec 15 9299 1384
spec 11530 11002 11531
* 112 9323
+ 148 11533
* 127 9301
+ 146 11535
= 11536 1
+ 9299 11533
+ 5069 11535
= 11539 10662
= 11535 1
* 5 518
* 17 3276
= 11543 70
refl 11542
law 11545
subst 11544 518 9301 9704 11546
* 9299 17
* 5069 1
* 17 2780
= 11549 11550
spec 10730 112 10731
spec 11551 17 11552
* 148 17
* 146 112
= 11555 1080
refl 11554
law 11557
subst 11556 148 9299 10032 11558
= 1 11555
* 146 1
* 127 70
= 11561 11562
spec 3576 5 3577
spec 11563 17 11564
subst 11560 11554 11533 11565 11558
subst 11541 11554 11548 11559 11566
subst 11541 11548 11542 11553 11567
subst 11541 11542 11002 11547 11568
refl 11538
law 11570
subst 11540 11533 11002 11569 11571
+ 1 11535
= 11536 11573
refl 11534
law 11575
subst 11574 148 9299 10032 11576
subst 11537 11538 11528 11572 11577
* 127 25
+ 146 2780
= 11579 11580
* 389 8
+ 3572 2785
= 11582 11583
all 11584
spec 74 112 1384
spec 11585 5 11586
spec 11581 9323 11587
subst 11527 11534 11528 11578 11588
subst 11527 11528 11502 11532 11589
refl 11524
law 11591
subst 11526 11518 11502 11590 11592
+ 1 11521
= 11522 11594
= 11520 1
* 51 9323
+ 245 11597
+ 4373 10078
= 11599 1
+ 5 11597
+ 17 10078
= 11602 25
spec 56 9323 1384
refl 11601
law 11605
subst 11603 11597 9323 11604 11606
+ 1 10078
= 11599 11608
refl 11598
law 11610
subst 11609 245 5 10092 11611
subst 11600 11601 11507 11607 11612
spec 10099 9323 10105
subst 11596 11598 11507 11613 11614
refl 11519
law 11616
subst 11595 11517 11507 11615 11617
subst 11523 11524 11511 11593 11618
spec 10199 11507 10200
subst 11510 11519 11511 11619 11620
subst 11510 11511 11504 11516 11621
* 3629 11494
* 3685 11496
= 11624 10197
= 11496 1
* 3627 5
* 3629 17
= 11628 1
+ 245 69
+ 4373 518
= 11631 1
+ 5 69
+ 17 518
= 11634 25
refl 11633
law 11636
subst 11635 69 9323 10903 11637
= 11631 11027
refl 11630
law 11640
subst 11639 245 5 10092 11641
subst 11632 11633 11507 11638 11642
= 10179 10182
spec 8848 17 8849
spec 11644 5 11645
subst 11629 11630 11507 11643 11646
= 11496 4900
refl 11494
law 11649
subst 11648 168 3627 3675 11650
subst 11626 11627 11507 11647 11651
refl 11623
law 11653
subst 11625 11494 11507 11652 11654
* 1 11496
= 11497 11656
subst 11657 304 3629 9678 11500
subst 11506 11623 11508 11655 11658
subst 11506 11508 11504 11622 11659
subst 11505 11495 11504 11660 11500
+ 5 9299
* 3627 11662
+ 17 5069
* 3629 11664
= 11665 1
+ 9323 11002
+ 11662 11667
+ 9301 11101
+ 11664 11669
= 11670 1
+ 9299 11667
+ 5 11672
+ 5069 11669
+ 17 11674
= 11675 25
= 11674 1
+ 9323 11528
+ 5069 11101
+ 9301 11679
= 11680 10694
refl 11678
law 11682
subst 11681 11528 11502 11532 11683
+ 5069 10694
+ 9301 10662
= 11685 11686
+ 935 8
+ 935 1
+ 5 11689
= 11688 11690
all 11691
spec 34 9299 1384
spec 11692 9323 11693
spec 11687 11002 11694
subst 11677 11678 11503 11684 11695
refl 11673
law 11697
subst 11676 11672 11503 11696 11698
+ 11664 1
+ 17 10662
= 11700 11701
spec 8587 9299 8588
spec 11702 11667 11703
subst 11671 11673 11504 11699 11704
* 51 11662
* 17 11662
+ 11706 11707
* 51 11664
* 112 11664
+ 11709 11710
= 11711 1
+ 11662 11707
+ 11664 11710
= 11714 11700
= 11710 1
+ 69 11137
* 112 5069
+ 518 11718
= 11719 1
+ 9323 11137
+ 9301 11718
= 11722 10694
= 11718 1
* 9323 112
spec 10768 112 10769
* 518 127
= 11727 2698
refl 11147
law 11729
subst 11728 69 9323 10903 11730
= 1 11727
spec 11045 112 11046
subst 11732 11147 11137 11733 11730
subst 11724 11147 11725 11731 11734
subst 11724 11725 11002 11726 11735
refl 11721
law 11737
subst 11723 11137 11002 11736 11738
+ 1 11718
= 11719 11740
refl 11717
law 11742
subst 11741 69 9323 10903 11743
subst 11720 11721 11667 11739 11744
* 112 25
+ 518 435
= 11746 11747
spec 9517 5 9518
spec 11748 9299 11749
subst 11716 11717 11667 11745 11750
refl 11713
law 11752
subst 11715 11707 11667 11751 11753
+ 1 11710
= 11711 11755
= 11709 1
+ 245 10805
* 51 5069
+ 4373 11759
= 11760 1
+ 5 10805
+ 17 11759
= 11763 25
spec 56 9299 1384
refl 11762
law 11766
subst 11764 10805 9299 11765 11767
+ 1 11759
= 11760 11769
refl 11758
law 11771
subst 11770 245 5 10092 11772
subst 11761 11762 11662 11768 11773
spec 10099 9299 10105
subst 11757 11758 11662 11774 11775
refl 11708
law 11777
subst 11756 11706 11662 11776 11778
subst 11712 11713 11668 11754 11779
spec 11644 11662 11645
subst 11666 11708 11668 11780 11781
subst 11666 11668 11504 11705 11782
* 3627 2922
* 3629 11340
= 11785 10179
= 11340 1
* 3629 5
* 3685 17
= 11789 1
+ 245 148
+ 4373 146
= 11792 1
+ 5 148
+ 17 146
= 11795 25
refl 11794
law 11797
subst 11796 148 9299 10032 11798
+ 1 146
= 11792 11800
refl 11791
law 11802
subst 11801 245 5 10092 11803
subst 11793 11794 11662 11799 11804
spec 10199 5 10200
subst 11790 11791 11662 11805 11806
= 11340 4900
refl 2922
law 11809
subst 11808 304 3629 9678 11810
subst 11787 11788 11662 11807 11811
refl 11784
law 11813
subst 11786 2922 11662 11812 11814
* 1 11340
= 11491 11816
refl 11485
law 11818
subst 11817 168 3627 3675 11819
subst 11493 11784 11663 11815 11820
subst 11493 11663 11504 11783 11821
subst 11493 11504 11495 11661 11822
subst 11493 11495 5310 11501 11823
subst 11492 11485 5310 11824 11819
* 6881 1
= 11826 11366
= 1 11488
= 11488 1
* 260 304
* 11830 5310
* 683 306
* 11832 6881
* 1 6881
= 11833 11834
* 683 1
= 11836 3451
spec 66 260 1384
spec 11837 304 11838
refl 11831
law 11840
subst 11835 11830 5310 11839 11841
= 1 11833
* 11832 1
* 683 730
= 11844 11845
* 280 5
* 11847 1
* 280 59
= 11848 11849
all 11850
spec 86 260 1384
spec 11851 304 11852
spec 11846 5310 11853
subst 11843 11831 11486 11854 11841
subst 11829 11831 11307 11842 11855
refl 11486
law 11857
subst 11828 11486 11307 11856 11858
refl 11308
law 11860
subst 11827 11307 11486 11859 11861
subst 11490 5310 11485 11825 11862
* 11340 1
* 5872 11864
* 11491 11836
= 11865 11866
* 5918 59
* 280 1
* 307 11869
= 11868 11870
all 11871
* 4287 59
* 1053 70
= 11873 11874
all 11875
all 11876
spec 524 168 1384
spec 11877 260 11878
spec 11872 2922 11879
spec 11867 11349 11880
subst 11484 11487 11308 11863 11881
refl 11370
law 11883
subst 11483 11370 11308 11882 11884
refl 11364
law 11886
subst 11482 11308 11370 11885 11887
subst 11369 11372 11355 11480 11888
+ 11361 1
= 11362 11890
refl 11360
law 11892
subst 11891 11306 11309 1384 11893
subst 11363 11364 11355 11889 11894
+ 11342 1
* 6882 11896
+ 11361 11458
= 11897 11898
* 11330 8
+ 11331 11464
= 11900 11901
all 11902
spec 74 5311 1384
spec 11903 11350 11904
spec 11899 1 11905
subst 11358 11360 11355 11895 11906
mp 11356 11357 11907
intro 11908
mp 11348 11352 11909
intro 11910
mp 11339 1384 11911
intro 11912
gen 11913
mp 11312 11328 11914
intro 11915
dne 11916
mp 11305 1384 11917
intro 11918
gen 11919
mp 11205 11296 11920
intro 11921
dne 11922
mp 11202 1384 11923
intro 11924
gen 11925
mp 218 1384 11926
intro 11927
dne 11928
intro 11929
intro 11930
intro 11931
intro 11932
gen 11933
gen 11934
gen 11935
gen 11936
mp 566 11192 11937
intro 11938
* 3276 69
= 11940 1
* 112 83
* 112 69
* 127 11943
= 11944 1
* 112 9616
* 146 148
= 1 11947
spec 11563 70 11564
refl 520
law 11950
subst 11948 520 11946 11949 11951
= 11944 2780
= 11943 1
* 17 148
= 1 11955
= 11955 1
= 11955 70
refl 9616
law 11959
subst 11958 70 4900 10754 11960
subst 11957 11135 10998 11156 11961
subst 11956 9616 10998 11962 11960
* 17 64
= 11533 1
* 1 69
= 11542 59
refl 11966
law 11968
subst 11967 69 9323 10903 11969
* 4900 5
spec 10746 5 10747
* 70 5
= 11554 4900
refl 11973
law 11975
subst 11974 70 4900 10754 11976
= 1 11554
spec 10729 5 10759
subst 11978 11973 11964 11979 11976
subst 11965 11973 11971 11977 11980
subst 11965 11971 11966 11972 11981
subst 11965 11966 10998 11970 11982
= 11943 435
refl 83
law 11985
subst 11984 59 64 10722 11986
subst 11954 11964 10998 11983 11987
subst 11954 10998 9616 11963 11988
refl 11942
law 11990
subst 11953 83 9616 11989 11991
subst 11945 11946 520 11952 11992
spec 10012 59 10013
subst 11941 11942 520 11993 11994
gen 11995
gen 11996
gen 11997
gen 11998
mp 525 11939 11999
intro 12000
spec 507 1 1384
mp 369 12002 1384
* 168 1
* 17 10628
s 12005
= 12004 12006
imp 12007 89
all 12008
imp 12009 89
s 59
* 6 12011
= 12012 511
spec 12008 12011 1384
s 64
* 193 12015
* 1 1
* 1 12017
s 12018
= 12016 12019
subst 2734 5 193 1384 2742
* 6 5
s 12022
* 5552 12023
= 12024 1
+ 12017 12018
+ 12017 12026
+ 12017 12027
+ 1 12028
+ 1 12029
+ 1 12030
+ 51 12031
+ 51 12032
* 193 193
* 193 12034
s 12035
* 6 6
* 6 12037
s 12038
= 1 12039
= 12039 1
+ 12032 51
+ 509 510
+ 509 12043
+ 509 12044
+ 5 12045
+ 5 12046
+ 5 12047
+ 51 12048
+ 12049 51
= 12050 1
+ 12031 51
+ 51 12052
+ 12048 51
+ 51 12054
= 12055 233
= 12054 1
+ 51 12030
+ 1 12058
spec 10135 12030 10137
+ 12030 51
+ 1 12061
+ 12047 51
+ 5 12063
= 12064 8
= 12063 1
+ 51 12029
+ 1 12067
spec 10135 12029 10137
+ 12029 51
+ 1 12070
+ 12046 51
+ 5 12072
= 12073 8
= 12072 1
+ 51 12028
+ 1 12076
spec 10135 12028 10137
+ 12028 51
+ 1 12079
+ 12045 51
+ 5 12081
= 12082 8
= 12081 1
+ 51 12027
+ 12017 12085
+ 509 233
+ 509 1
+ 51 12088
= 12087 12089
+ 10628 8
+ 10628 1
+ 5 12092
= 12091 12093
all 12094
spec 34 12017 1384
spec 12095 51 12096
spec 12090 12027 12097
+ 12027 51
+ 12017 12099
+ 12044 51
+ 509 12101
= 12102 12088
= 12101 1
+ 51 12026
+ 12017 12105
spec 12090 12026 12097
+ 12026 51
+ 12017 12108
+ 12043 51
+ 509 12110
= 12111 12088
= 12110 1
+ 51 12018
+ 12017 12114
spec 12090 12018 12097
+ 12018 51
+ 12017 12117
+ 510 51
+ 509 12119
= 12120 12088
+ 510 1
+ 1 510
= 12122 12123
spec 15 12018 1384
spec 12124 51 12125
refl 12118
law 12127
subst 12121 12117 12114 12126 12128
+ 12043 1
+ 509 12122
= 12130 12131
+ 10628 5
+ 12133 1
= 12134 12091
all 12135
spec 23 12017 1384
spec 12136 12018 12137
spec 12132 51 12138
subst 12113 12118 12115 12129 12139
subst 12113 12115 12105 12116 12140
refl 12109
law 12142
subst 12112 12108 12105 12141 12143
+ 12044 1
+ 509 12130
= 12145 12146
spec 12136 12026 12137
spec 12147 51 12148
subst 12104 12109 12106 12144 12149
subst 12104 12106 12085 12107 12150
refl 12100
law 12152
subst 12103 12099 12085 12151 12153
+ 12045 1
+ 509 12145
= 12155 12156
spec 12136 12027 12137
spec 12157 51 12158
subst 12084 12100 12086 12154 12159
subst 12084 12086 12076 12098 12160
refl 12080
law 12162
subst 12083 12079 12076 12161 12163
+ 12046 1
+ 5 12155
= 12165 12166
spec 22 12028 8629
spec 12167 51 12168
subst 12075 12080 12077 12164 12169
subst 12075 12077 12067 12078 12170
refl 12071
law 12172
subst 12074 12070 12067 12171 12173
+ 12047 1
+ 5 12165
= 12175 12176
spec 22 12029 8629
spec 12177 51 12178
subst 12066 12071 12068 12174 12179
subst 12066 12068 12058 12069 12180
refl 12062
law 12182
subst 12065 12061 12058 12181 12183
+ 12048 1
+ 5 12175
= 12185 12186
spec 22 12030 8629
spec 12187 51 12188
subst 12057 12062 12059 12184 12189
subst 12057 12059 12032 12060 12190
refl 12053
law 12192
subst 12056 12052 12032 12191 12193
+ 12049 1
+ 51 12185
= 12195 12196
spec 10677 12031 10678
spec 12197 51 12198
subst 12051 12053 12033 12194 12199
s 12032
= 1 12050
+ 12032 0
s 12203
+ 12049 0
s 12205
= 12206 193
add0 12032
law 12208
refl 12204
law 12210
subst 12207 12203 12032 12209 12211
addS 12032 0
law 12213
subst 12051 12204 12201 12212 12214
refl 12042
law 12216
subst 12202 12042 12201 12215 12217
= 12039 193
= 12038 1
+ 1 12017
+ 1 12221
+ 51 12222
* 233 12223
+ 5 509
+ 5 12225
+ 51 12226
* 8844 12227
= 12228 1
+ 1 12027
+ 12223 12230
+ 5 12044
+ 12227 12232
= 12233 1
+ 12222 12230
+ 51 12235
+ 12226 12232
+ 51 12237
= 12238 233
= 12237 1
+ 12221 12230
+ 1 12241
+ 12225 12232
+ 5 12243
= 12244 8
= 12243 1
+ 12017 12230
+ 1 12247
+ 509 12232
+ 5 12249
= 12250 8
+ 509 8
+ 5 12088
= 12252 12253
spec 12095 1 12096
spec 12254 12027 12255
refl 12248
law 12257
subst 12251 12247 12029 12256 12258
+ 12225 1
= 12260 12253
spec 22 12017 8629
spec 12261 12230 12262
subst 12246 12248 12030 12259 12263
refl 12242
law 12265
subst 12245 12241 12030 12264 12266
+ 12226 1
+ 5 12260
= 12268 12269
spec 22 12221 8629
spec 12270 12230 12271
subst 12240 12242 12031 12267 12272
refl 12236
law 12274
subst 12239 12235 12031 12273 12275
+ 12227 1
+ 51 12268
= 12277 12278
spec 10677 12222 10678
spec 12279 12230 12280
subst 12234 12236 12032 12276 12281
* 51 12223
* 1 12223
+ 12283 12284
* 51 12227
* 5 12227
+ 12286 12287
= 12288 1
+ 12223 12284
+ 12227 12287
= 12291 12277
= 12287 1
* 1 12222
+ 52 12294
* 5 12226
+ 8680 12296
= 12297 1
+ 1 12294
+ 5 12296
= 12300 8
= 12296 1
* 1 12221
+ 12017 12303
* 5 12225
+ 509 12305
= 12306 12088
* 5 8
+ 509 59
= 12308 12309
spec 73 1 8733
spec 12310 12017 12311
refl 12304
law 12313
subst 12307 12303 12026 12312 12314
spec 12310 12221 12311
subst 12302 12304 12027 12315 12316
refl 12299
law 12318
subst 12301 12294 12027 12317 12319
+ 1 12296
= 12297 12321
refl 12295
law 12323
subst 12322 52 1 8741 12324
subst 12298 12299 12230 12320 12325
spec 8748 12222 8749
subst 12293 12295 12230 12326 12327
refl 12290
law 12329
subst 12292 12284 12230 12328 12330
+ 1 12287
= 12288 12332
= 12286 1
* 51 12222
+ 10802 12335
* 51 12226
+ 10802 12337
= 12338 1
+ 51 12335
+ 51 12337
= 12341 233
= 12337 1
* 51 12221
+ 55 12344
* 51 12225
+ 245 12346
= 12347 1
+ 1 12344
+ 5 12346
= 12350 8
= 12346 1
* 51 12017
+ 55 12353
* 51 509
+ 245 12355
= 12356 1
+ 1 12353
+ 5 12355
= 12359 8
spec 56 12017 1384
refl 12358
law 12362
subst 12360 12353 12017 12361 12363
+ 1 12355
= 12356 12365
refl 12354
law 12367
subst 12366 55 1 9230 12368
subst 12357 12358 12221 12364 12369
spec 10103 1 10104
spec 10102 12017 12371
subst 12352 12354 12221 12370 12372
refl 12349
law 12374
subst 12351 12344 12221 12373 12375
+ 1 12346
= 12347 12377
refl 12345
law 12379
subst 12378 55 1 9230 12380
subst 12348 12349 12222 12376 12381
spec 10102 12221 12371
subst 12343 12345 12222 12382 12383
refl 12340
law 12385
subst 12342 12335 12222 12384 12386
+ 1 12337
= 12338 12388
refl 12336
law 12390
subst 12389 10802 51 10817 12391
subst 12339 12340 12223 12387 12392
spec 10824 12222 10825
subst 12334 12336 12223 12393 12394
refl 12285
law 12396
subst 12333 12283 12223 12395 12397
subst 12289 12290 12231 12331 12398
spec 8848 1 8849
spec 8847 12223 12400
subst 12229 12285 12231 12399 12401
subst 12229 12231 12032 12282 12402
* 233 12034
* 8844 12037
= 12405 8845
= 12037 1
* 233 233
* 8844 8844
= 12409 1
+ 233 12221
spec 10676 12221 11262
* 1 233
+ 10822 12413
* 51 8844
* 5 8844
+ 12415 12416
= 12417 1
+ 233 12413
+ 8844 12416
= 12420 10675
= 12416 1
+ 52 12017
+ 8680 509
+ 1 509
= 12424 12425
refl 12423
law 12427
subst 12426 52 1 8741 12428
spec 8748 1 8749
subst 12422 12423 12221 12429 12430
refl 12419
law 12432
subst 12421 12413 12221 12431 12433
+ 1 12416
= 12417 12435
= 12415 1
+ 10802 245
= 12438 1
+ 51 55
+ 51 245
= 12441 233
refl 12440
law 12443
subst 12442 55 1 9230 12444
+ 1 245
= 12438 12446
refl 10823
law 12448
subst 12447 10802 51 10817 12449
subst 12439 12440 233 12445 12450
spec 10824 1 10825
subst 12437 10823 233 12451 12452
refl 12414
law 12454
subst 12436 10822 233 12453 12455
subst 12418 12419 12411 12434 12456
spec 8847 233 12400
subst 12410 12414 12411 12457 12458
subst 12410 12411 12223 12412 12459
* 233 193
* 8844 6
= 12462 8845
refl 12461
law 12464
subst 12463 193 233 11285 12465
* 1 6
= 12037 12467
refl 12034
law 12469
subst 12468 193 233 11285 12470
subst 12407 12461 12408 12466 12471
subst 12407 12408 12223 12460 12472
refl 12404
law 12474
subst 12406 12034 12223 12473 12475
* 1 12037
= 12038 12477
refl 12035
law 12479
subst 12478 193 233 11285 12480
subst 12220 12404 12224 12476 12481
subst 12220 12224 12032 12403 12482
refl 12036
law 12484
subst 12219 12035 12032 12483 12485
subst 12041 12201 12042 12218 12486
subst 12041 12042 12033 12200 12487
subst 12040 12036 12033 12488 12485
+ 51 233
+ 51 12221
* 12490 12491
+ 51 8844
+ 51 12225
* 12493 12494
= 12495 1
+ 1 12230
+ 51 12497
+ 12491 12498
+ 5 12232
+ 51 12500
+ 12494 12501
= 12502 1
+ 12221 12498
+ 51 12504
+ 12225 12501
+ 51 12506
= 12507 233
= 12506 1
+ 12017 12498
+ 1 12510
+ 509 12501
+ 5 12512
= 12513 8
= 12512 1
+ 12017 12497
+ 51 12516
+ 509 12500
+ 51 12518
= 12519 233
= 12518 1
spec 12254 12230 12255
subst 12521 12248 12030 12259 12522
refl 12517
law 12524
subst 12520 12516 12030 12523 12525
spec 12090 12497 12097
subst 12515 12517 12058 12526 12527
refl 12511
law 12529
subst 12514 12510 12058 12528 12530
spec 12261 12498 12262
subst 12509 12511 12059 12531 12532
subst 12509 12059 12032 12060 12533
refl 12505
law 12535
subst 12508 12504 12032 12534 12536
+ 12494 1
+ 51 12260
= 12538 12539
spec 10677 12221 10678
spec 12540 12498 12541
subst 12503 12505 12033 12537 12542
* 51 12491
* 233 12491
+ 12544 12545
* 51 12494
* 8844 12494
+ 12547 12548
= 12549 1
+ 12491 12545
+ 12494 12548
= 12552 12538
= 12548 1
+ 1 12026
+ 12491 12555
+ 5 12043
+ 12494 12557
= 12558 1
+ 12221 12555
+ 51 12560
+ 12225 12557
+ 51 12562
= 12563 233
= 12562 1
+ 12017 12555
+ 1 12566
+ 509 12557
+ 5 12568
= 12569 8
spec 12254 12026 12255
refl 12567
law 12572
subst 12570 12566 12230 12571 12573
spec 12261 12555 12262
subst 12565 12567 12497 12574 12575
refl 12561
law 12577
subst 12564 12560 12497 12576 12578
spec 12540 12555 12541
subst 12559 12561 12498 12579 12580
* 1 12491
+ 12544 12582
* 5 12494
+ 12547 12584
= 12585 1
+ 12491 12582
+ 12494 12584
= 12588 12538
= 12584 1
+ 52 12303
+ 8680 12305
= 12592 1
+ 1 12303
+ 5 12305
= 12595 8
refl 12594
law 12597
subst 12596 12303 12026 12312 12598
+ 1 12305
= 12592 12600
refl 12591
law 12602
subst 12601 52 1 8741 12603
subst 12593 12594 12555 12599 12604
spec 8748 12221 8749
subst 12590 12591 12555 12605 12606
refl 12587
law 12608
subst 12589 12582 12555 12607 12609
+ 1 12584
= 12585 12611
= 12547 1
+ 10802 12344
+ 10802 12346
= 12615 1
+ 51 12344
+ 51 12346
= 12618 233
refl 12617
law 12620
subst 12619 12344 12221 12373 12621
= 12615 12377
refl 12614
law 12624
subst 12623 10802 51 10817 12625
subst 12616 12617 12491 12622 12626
spec 10824 12221 10825
subst 12613 12614 12491 12627 12628
refl 12583
law 12630
subst 12612 12544 12491 12629 12631
subst 12586 12587 12556 12610 12632
spec 8847 12491 12400
subst 12554 12583 12556 12633 12634
subst 12554 12556 12498 12581 12635
refl 12551
law 12637
subst 12553 12545 12498 12636 12638
+ 1 12548
= 12549 12640
refl 12546
law 12642
subst 12641 12544 12491 12629 12643
subst 12550 12551 12499 12639 12644
* 12493 1
+ 55 8845
= 12646 12647
spec 8848 233 8849
spec 12648 12491 12649
subst 12496 12546 12499 12645 12650
subst 12496 12499 12033 12543 12651
* 193 1
s 12653
* 12490 12654
* 12493 12023
= 12656 12646
= 12023 1
+ 12221 51
+ 12225 51
= 12660 1
+ 51 12017
+ 1 12662
spec 10135 12017 10137
+ 12017 51
+ 1 12665
+ 509 51
+ 5 12667
= 12668 8
= 12088 12425
spec 15 12017 1384
spec 12670 51 12671
refl 12666
law 12673
subst 12669 12665 12662 12672 12674
spec 12261 51 12262
subst 12661 12666 12663 12675 12676
subst 12661 12663 12491 12664 12677
s 12221
= 1 12660
+ 12221 0
s 12681
+ 12225 0
s 12683
= 12684 193
add0 12221
law 12686
refl 12682
law 12688
subst 12685 12681 12221 12687 12689
addS 12221 0
law 12691
subst 12661 12682 12679 12690 12692
refl 12659
law 12694
subst 12680 12659 12679 12693 12695
= 12023 193
= 12022 1
* 233 1
* 8844 5
= 12700 1
+ 55 12017
+ 245 509
= 12703 12425
refl 12702
law 12705
subst 12704 55 1 9230 12706
spec 8847 1 12400
subst 12701 12702 12221 12707 12708
= 12022 64
refl 12653
law 12711
subst 12710 193 233 11285 12712
subst 12698 12699 12221 12709 12713
refl 12654
law 12715
subst 12697 12653 12221 12714 12716
subst 12658 12679 12659 12696 12717
subst 12658 12659 12491 12678 12718
refl 12655
law 12720
subst 12657 12654 12491 12719 12721
* 1 12023
= 12024 12723
s 193
= 5552 1
+ 233 51
+ 8844 51
= 12728 1
+ 51 11266
+ 51 11237
= 12731 233
refl 12730
law 12733
subst 12732 11266 233 11268 12734
spec 10676 51 11262
subst 12729 12730 12490 12735 12736
s 233
= 1 12728
+ 233 0
s 12740
+ 8844 0
s 12742
= 12743 193
add0 233
law 12745
refl 12741
law 12747
subst 12744 12740 233 12746 12748
addS 233 0
law 12750
subst 12729 12741 12738 12749 12751
refl 12727
law 12753
subst 12739 12727 12738 12752 12754
= 5552 193
refl 12725
law 12757
subst 12756 193 233 11285 12758
subst 12726 12738 12727 12755 12759
subst 12726 12727 12490 12737 12760
* 12725 12654
refl 12762
law 12763
subst 12724 12725 12490 12761 12764
subst 12025 12655 12492 12722 12765
subst 12025 12492 12033 12652 12766
subst 12025 12033 12036 12489 12767
subst 12020 193 5 12021 12768
mp 12013 12014 12769
intro 12770
mp 12010 1384 12771
intro 12772
gen 12773
mp 196 12003 12774
intro 12775
dne 12776
intro 12777
gen 12778
mp 517 12001 12779
intro 12780
spec 198 1 1384
mp 369 2596 1384
mp 2592 12783 2606
intro 12784
mp 192 12782 12785
intro 12786
gen 12787
mp 508 12781 12788
intro 12789
imp 495 89
all 12791
= 7271 17
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 775 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
* 193 5
spec 485 12803 1384
spec 12802 17 12804
imp 783 89
all 12806
imp 12807 89
spec 12806 1 1384
imp 7278 783
* 546 1
+ 12811 5
= 12812 260
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 5034 12817
imp 12818 89
imp 12819 5043
all 12820
= 488 683
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 270 12826
imp 12827 89
= 683 272
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 270 12833
imp 12834 89
imp 12828 12835
all 12836
all 12837
spec 499 112 1384
spec 12838 17 12839
spec 12821 5 12840
spec 12810 1 12841
mp 495 12842 1384
mp 279 12809 12843
intro 12844
mp 12808 1384 12845
intro 12846
gen 12847
mp 12792 12805 12848
intro 12849
dne 12850
gen 12851
gen 12852
gen 12853
mp 506 12790 12854
intro 12855
mp 494 1384 7417
intro 12857
dne 12858
mp 270 1384 12859
mp 492 1384 1384
intro 12861
intro 12862
mp 494 1384 12863
intro 12864
dne 12865
spec 629 1 1384
= 389 1
= 1 7430
subst 12869 488 127 1384 7441
subst 12868 488 272 7442 12870
mp 273 12867 12871
intro 12872
mp 631 1384 12873
intro 12874
gen 12875
mp 491 12866 12876
intro 12877
dne 12878
mp 276 12860 12879
intro 12880
intro 12881
gen 12882
gen 12883
gen 12884
gen 12885
mp 500 12856 12886
intro 12887
= 474 168
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 472 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 484 12898
all 12899
= 7 168
imp 12901 89
all 12902
imp 12903 89
+ 12004 5
= 12905 0
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12904 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
ind 484
+ 58 0
= 12917 0
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 425 12922
imp 12923 89
spec 12913 0 1384
mp 425 1384 11207
* 193 0
+ 12927 0
= 12928 0
spec 12919 0 1384
* 6 0
+ 12931 0
= 12932 1
mul0 193
law 12934
add0 12927
law 12936
subst 12933 12927 0 12935 12937
mp 12929 12930 12938
intro 12939
mp 12921 12926 12940
intro 12941
mp 12924 12925 12942
intro 12943
mp 12915 12916 12944
+ 730 5
= 12946 304
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 10299 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
mp 478 1384 1384
intro 12957
intro 12958
mp 480 1384 12959
intro 12960
dne 12961
+ 7479 5
= 12963 306
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 10386 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
= 6 304
imp 12974 89
= 5249 306
imp 12976 89
all 12977
imp 12978 89
+ 730 168
= 12980 304
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 12979 12985
imp 12986 89
spec 12971 6 1384
imp 11236 89
= 5254 5
imp 12990 89
all 12991
imp 12992 89
imp 12989 12993
imp 4484 12994
spec 210 6 1384
spec 12995 304 12996
mp 6612 12997 1384
mp 12975 12998 1384
mp 12979 1384 12999
+ 473 6
= 13001 168
spec 12982 1 1384
+ 307 168
= 13004 1
s 474
s 7463
= 13007 193
refl 13006
law 13009
subst 13008 474 17 1384 13010
addS 473 5
law 13012
subst 13005 13006 168 13011 13013
mp 13002 13003 13014
intro 13015
mp 12984 13000 13016
intro 13017
mp 12987 12988 13018
intro 13019
mp 12973 1384 13020
intro 13021
+ 730 0
= 13023 304
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 8203 13028
imp 13029 89
spec 12971 0 1384
spec 425 112 1384
mp 8203 1384 13032
* 304 193
+ 13034 0
= 13035 168
spec 13025 193 1384
+ 7902 0
= 13038 1
+ 473 304
= 7747 1
+ 64 1
+ 64 168
= 13042 13043
= 1 306
= 1 168
refl 6
law 13047
subst 13046 6 304 1384 13048
refl 304
law 13050
subst 13045 304 6 13049 13051
+ 58 6
refl 13053
law 13054
subst 13044 6 304 13052 13055
subst 13041 13001 168 13014 13056
mulS 304 1
law 13058
add0 13034
law 13060
subst 13039 13034 13040 13059 13061
subst 13039 13040 168 13057 13062
mp 13036 13037 13063
intro 13064
mp 13027 13033 13065
intro 13066
mp 13030 13031 13067
intro 13068
mp 12973 1384 13069
intro 13070
mp 12975 13022 13071
intro 13072
dne 13073
mp 12973 1384 13074
intro 13075
gen 13076
mp 477 12962 13077
intro 13078
dne 13079
intro 13080
mp 480 1384 7637
intro 13082
dne 13083
mp 472 13081 13084
mp 12956 1384 13085
intro 13086
gen 13087
mp 483 1384 13088
intro 13089
dne 13090
intro 13091
gen 13092
mp 12900 12945 13093
gen 13094
mp 486 12888 13095
intro 13096
= 8 304
imp 13098 89
all 13099
imp 13100 89
imp 13101 454
imp 369 13102
all 13103
imp 13104 458
imp 13105 89
imp 13106 89
imp 369 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 466 13112
all 13113
= 8 0
imp 13115 89
all 13116
imp 13117 89
imp 13118 454
imp 369 13119
all 13120
imp 13121 200
imp 13122 89
imp 13123 89
imp 369 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
ind 466
= 59 168
imp 13131 89
all 13132
imp 13133 89
imp 13118 13134
imp 369 13135
all 13136
imp 102 89
imp 13137 13138
imp 13139 89
imp 13140 89
imp 425 13141
imp 13142 89
spec 13127 193 1384
= 233 0
imp 13145 89
all 13146
imp 13147 89
spec 181 0 1384
spec 1901 0 1904
mp 369 13150 1384
mp 13118 13151 1384
mp 13148 13149 13152
intro 13153
dne 13154
intro 13155
intro 13156
gen 13157
mp 13137 1384 13158
mp 102 13159 7253
intro 13160
mp 13140 12926 13161
intro 13162
mp 13143 13144 13163
intro 13164
mp 13129 13130 13165
= 8 306
imp 13167 89
all 13168
imp 13169 89
imp 13170 454
imp 369 13171
all 13172
imp 794 89
imp 13173 13174
imp 13175 89
imp 13176 89
imp 369 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
* 5 168
= 233 13183
imp 13184 89
all 13185
imp 13186 89
* 17 304
= 59 13188
imp 13189 89
all 13190
imp 13191 89
imp 13101 13192
imp 369 13193
all 13194
= 113 13183
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13195 13200
imp 13201 89
imp 13202 89
imp 13187 13203
imp 13204 89
spec 13180 12467 1384
= 233 168
imp 13207 89
all 13208
imp 13209 89
spec 432 6 2744
mp 369 13211 1384
spec 425 5 1384
mp 13210 13212 13213
mp 13187 1384 13214
imp 13046 89
= 70 112
imp 13217 89
all 13218
imp 13219 89
= 70 148
imp 13221 89
all 13222
imp 13223 89
imp 13220 13224
spec 446 1 1384
spec 445 5 13226
spec 13225 168 13227
imp 533 581
imp 369 13229
spec 13230 1 1384
mp 369 13231 1384
spec 448 17 10510
spec 209 168 10508
mp 13101 13234 1384
mp 13216 13235 1384
mp 472 13233 13236
mp 337 13232 13237
mp 454 13228 13238
mp 13192 1384 13239
intro 13240
= 64 13183
spec 13190 5 1384
= 4900 13188
subst 2603 1 168 1384 2605
* 1 304
= 473 13246
spec 66 168 1384
spec 13247 5 13248
subst 13244 168 1 13245 13249
mp 13242 13243 13250
intro 13251
mp 13192 1384 13252
intro 13253
mp 13216 13241 13254
intro 13255
dne 13256
intro 13257
intro 13258
gen 13259
mp 13195 1384 13260
= 8 13183
imp 13262 89
all 13263
imp 13264 89
spec 6401 1 6402
spec 8144 12467 13266
mp 121 13267 1384
spec 375 1 1384
spec 374 6 13269
mp 13210 13270 13213
mp 13265 13268 13271
mp 13199 13261 13272
intro 13273
mp 13202 13215 13274
intro 13275
mp 13205 13206 13276
intro 13277
intro 13278
mp 121 1384 1384
intro 13280
intro 13281
mp 459 1384 13282
intro 13283
dne 13284
mp 121 13279 13285
intro 13286
mp 457 1384 1384
intro 13288
intro 13289
mp 459 1384 13290
intro 13291
dne 13292
mp 457 13287 13293
intro 13294
mp 460 1384 1384
intro 13296
intro 13297
mp 462 1384 13298
intro 13299
dne 13300
mp 460 13295 13301
intro 13302
mp 462 1384 6569
intro 13304
dne 13305
mp 369 13303 13306
intro 13307
mp 463 13308 1384
mp 13182 1384 13309
intro 13310
gen 13311
mp 465 1384 13312
intro 13313
dne 13314
intro 13315
gen 13316
mp 13114 13166 13317
gen 13318
mp 468 13097 13319
intro 13320
+ 3655 1
= 13322 11237
imp 13323 89
all 13324
imp 13325 89
= 3710 18
imp 13327 89
all 13328
imp 13329 89
imp 13330 8142
all 13331
spec 166 5 1384
spec 13332 1 13333
spec 164 51 13334
= 169 11237
imp 13336 89
all 13337
imp 13338 89
= 13322 168
imp 13340 89
all 13341
imp 13342 89
+ 3660 1
= 13344 304
imp 13345 89
all 13346
imp 13347 89
= 13344 5
imp 13349 89
all 13350
imp 13351 89
imp 4484 13352
imp 13348 13353
+ 3697 1
= 13355 17
imp 13356 89
all 13357
imp 13358 89
= 13355 5
imp 13360 89
all 13361
imp 13362 89
imp 108 13363
imp 13359 13364
all 13365
spec 125 11237 1384
spec 13366 6 13367
spec 13354 11266 13368
= 11237 6
imp 11240 13352
spec 110 11237 1384
spec 13371 6 13372
subst 13046 6 8844 11255 13048
subst 11240 8844 6 13374 11238
mp 13370 13373 13375
mp 13343 13369 13376
= 7 11237
imp 13378 89
all 13379
imp 13380 89
= 305 168
imp 13382 89
all 13383
imp 13384 89
imp 186 4484
imp 13385 13386
spec 4493 193 4494
spec 13387 11266 13388
mp 173 13389 1384
= 193 11266
imp 11265 186
spec 110 193 1384
spec 13392 11266 13393
subst 11269 11266 233 11268 11283
subst 11265 233 11266 13395 11285
mp 13391 13394 13396
mp 13381 13390 13397
mp 13339 13377 13398
mp 13326 13335 13399
intro 13400
gen 13401
gen 13402
mp 450 13321 13403
intro 13404
= 2780 518
imp 13406 89
all 13407
imp 13408 89
* 112 64
= 13410 69
spec 13407 64 1384
* 127 9323
= 13413 1
* 435 5
* 2855 17
= 13416 4900
refl 13415
law 13418
subst 13417 435 17 1384 13419
= 1 13416
spec 3571 5 3578
subst 13421 13415 13410 13422 13419
subst 13414 13415 69 13420 13423
mp 13411 13412 13424
intro 13425
mp 13409 1384 13426
intro 13427
gen 13428
mp 438 1384 13429
intro 13430
dne 13431
intro 13432
gen 13433
gen 13434
gen 13435
mp 447 13405 13436
intro 13437
+ 10802 1
= 13439 69
imp 13440 89
all 13441
imp 13442 89
= 233 10802
imp 13444 89
all 13445
imp 13446 89
= 13439 5
imp 13448 89
all 13449
imp 13450 89
imp 13451 369
imp 13447 13452
spec 1902 10802 1903
spec 13453 59 13454
= 51 10802
= 51 1
imp 13457 369
spec 110 51 1384
spec 13458 10802 13459
= 1 10802
refl 10802
law 13462
subst 13461 10802 51 10817 13463
mp 13456 13460 13464
mp 13447 13455 13465
= 13439 148
imp 13467 89
all 13468
imp 13469 89
imp 369 13470
imp 658 13471
= 8214 2855
imp 13473 89
all 13474
imp 13475 89
imp 108 13476
imp 529 13477
all 13478
spec 8229 5 8230
spec 13479 51 13480
spec 13472 1 13481
mp 237 13482 1384
mp 369 13483 1384
mp 13443 13466 13484
intro 13485
intro 13486
gen 13487
gen 13488
mp 434 13438 13489
intro 13490
imp 97 425
spec 175 0 1384
spec 13492 1 13493
mp 97 13494 10281
gen 13495
mp 426 13491 13496
intro 13497
= 51 252
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 250 13503
imp 13504 89
= 51 272
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 270 13510
imp 13511 89
s 338
+ 13513 1
= 13514 286
imp 13515 89
all 13516
imp 13517 89
+ 291 338
= 51 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13518 13524
imp 13525 89
imp 13512 13526
imp 388 13527
all 13528
all 13529
imp 13505 89
imp 13530 13531
imp 13532 89
imp 13533 89
imp 13505 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
spec 418 51 1384
s 10802
= 228 13541
imp 13542 89
all 13543
imp 13544 89
* 1 13541
+ 13546 51
= 51 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13545 13552
imp 13553 89
* 168 51
s 13555
= 7 13556
imp 13557 89
all 13558
imp 13559 89
* 1 13556
+ 13561 5
= 51 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13560 13567
imp 13568 89
s 9299
+ 13570 1
* 284 51
s 13572
= 13571 13573
imp 13574 89
all 13575
imp 13576 89
* 1 13573
+ 13578 9299
= 51 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
imp 13569 13586
imp 388 13587
all 13588
all 13589
imp 13554 89
imp 13590 13591
imp 13592 89
imp 13593 89
imp 13554 13594
imp 13595 89
spec 13537 51 1384
+ 227 0
= 13598 13541
spec 13543 0 1384
= 13598 1
+ 51 51
= 1 13541
= 13541 1
= 1 13602
= 13602 1
+ 51 0
s 13607
= 13608 193
add0 51
law 13610
refl 13608
law 13612
subst 13609 13607 51 13611 13613
addS 51 0
law 13615
subst 13606 13608 227 13614 13616
refl 13602
law 13618
subst 13605 13602 227 13617 13619
= 13541 193
refl 13541
law 13622
subst 13621 10802 51 10817 13623
subst 13604 227 13602 13620 13624
subst 13603 13541 13602 13625 13623
+ 13602 0
add0 13602
law 13628
= 13598 11271
refl 13598
law 13631
subst 13630 227 13602 13620 13632
subst 13601 13627 13602 13629 13633
subst 13601 13602 13541 13626 13634
mp 13599 13600 13635
intro 13636
mp 13545 1384 13637
* 0 13541
+ 13639 51
= 51 13640
spec 13549 0 1384
= 1 13640
= 13640 1
+ 0 51
spec 3 51 1384
= 13640 11266
= 13639 1
* 0 13602
spec 49 13602 1384
= 13639 48
refl 13639
law 13652
subst 13651 13541 13602 13625 13653
subst 13648 13649 0 13650 13654
refl 13640
law 13656
subst 13647 13639 0 13655 13657
subst 13644 13645 51 13646 13658
subst 13643 13640 51 13659 13657
mp 13641 13642 13660
intro 13661
mp 13551 13638 13662
intro 13663
mp 13554 1384 13664
mp 13590 1384 6668
mp 13554 13666 13664
intro 13667
mp 13593 13665 13668
intro 13669
mp 13596 13597 13670
intro 13671
mp 13539 13540 13672
intro 13673
gen 13674
mp 421 13498 13675
intro 13676
+ 148 1
= 13678 17
imp 13679 89
all 13680
imp 13681 89
= 113 148
imp 13683 89
all 13684
imp 13685 89
= 128 146
imp 13687 89
all 13688
imp 13689 89
= 147 5
imp 13691 89
all 13692
imp 13693 89
imp 13694 794
imp 13690 13695
spec 6401 70 6402
spec 13696 5 13697
= 128 2855
imp 13699 89
all 13700
imp 13701 89
imp 369 13702
spec 375 17 1384
spec 13703 1 13704
imp 2593 369
imp 97 13706
spec 210 0 1384
spec 13707 1 13708
mp 97 13709 10281
refl 0
law 13711
subst 191 0 1 1384 13712
mp 191 1384 13713
intro 13714
mp 2593 13710 13715
mp 369 13705 13716
mp 13686 13698 13717
= 148 1
imp 13719 13694
spec 110 70 1384
spec 13720 5 13721
mp 377 13722 1384
mp 13682 13718 13723
intro 13724
* 17 0
mul0 17
law 13727
= 148 435
refl 70
law 13730
subst 13729 1 0 1384 13731
subst 13719 13726 0 13728 13732
= 1 148
subst 13734 70 5 1384 13731
subst 3979 70 0 13733 13735
mp 243 1384 13736
intro 13737
mp 192 13725 13738
mp 117 1384 13739
intro 13740
gen 13741
mp 379 1384 13742
intro 13743
dne 13744
intro 13745
intro 13746
gen 13747
gen 13748
mp 384 13677 13749
intro 13750
+ 8683 1
= 13752 69
imp 13753 89
all 13754
imp 13755 89
= 25 8683
imp 13757 89
all 13758
imp 13759 89
= 113 9504
imp 13761 89
all 13762
imp 13763 89
+ 9504 1
= 13765 5
imp 13766 89
all 13767
imp 13768 89
imp 13769 121
imp 13764 13770
spec 8145 8680 8146
spec 13771 59 13772
= 5 8680
imp 3979 121
spec 110 5 1384
spec 13775 8680 13776
= 1 8683
refl 8680
law 13779
subst 13778 8680 5 3369 13780
mp 13774 13777 13781
mp 13760 13773 13782
= 13765 148
imp 13784 89
all 13785
imp 13786 89
imp 369 13787
imp 10321 13788
= 147 2855
imp 13790 89
all 13791
imp 13792 89
imp 108 13793
imp 8195 13794
all 13795
= 1277 112
imp 13797 89
all 13798
imp 13799 89
* 389 17
+ 13801 1
= 13802 148
imp 13803 89
all 13804
imp 13805 89
imp 108 13806
imp 13800 13807
all 13808
all 13809
spec 157 5 1384
spec 13810 5 13811
spec 13796 51 13812
spec 13789 1 13813
mp 6604 13814 6606
mp 369 13815 1384
mp 13756 13783 13816
intro 13817
gen 13818
gen 13819
mp 376 13751 13820
intro 13821
mp 356 1384 1384
intro 13823
intro 13824
mp 358 1384 13825
intro 13826
dne 13827
mp 353 1384 1384
intro 13829
intro 13830
mp 355 13828 13831
intro 13832
dne 13833
mp 232 13834 1384
mp 237 13835 1384
intro 13836
intro 13837
intro 13838
gen 13839
gen 13840
gen 13841
mp 365 13822 13842
intro 13843
mp 186 1384 7982
intro 13845
dne 13846
intro 13847
gen 13848
gen 13849
mp 226 13844 13850
intro 13851
imp 2603 89
spec 209 5 10508
imp 458 337
spec 206 5 1384
spec 13855 1 13856
mp 200 13857 1384
mp 204 13854 13858
spec 13775 1 13776
subst 2603 1 5 1384 2605
mp 104 13860 13861
mp 108 1384 13862
intro 13863
mp 13853 13859 13864
intro 13865
gen 13866
gen 13867
mp 222 13852 13868
intro 13869
spec 4493 1 4494
spec 10275 5 13871
spec 5533 1 5534
mp 108 13873 1384
mp 187 13874 1384
mp 186 13872 13875
mp 204 13876 1384
mp 6649 6650 13877
intro 13878
dne 13879
intro 13880
intro 13881
gen 13882
gen 13883
mp 215 13870 13884
intro 13885
mp 192 12782 1384
spec 1393 1 1384
+ 306 5
= 13889 1
= 1 133
refl 135
law 13892
subst 13891 135 17 1384 13893
subst 4163 17 135 13894 4171
= 13889 128
+ 51 3656
+ 112 193
+ 127 6
= 1 13899
= 13899 1
+ 127 8844
= 13902 1
+ 51 3709
= 13904 233
spec 9074 1 9075
refl 3688
law 13907
subst 13905 113 3656 13906 13908
+ 127 233
+ 51 128
= 13910 13911
spec 9086 51 9087
spec 13912 1 13913
subst 13903 3688 13897 13909 13914
= 13899 128
refl 13898
law 13917
subst 13916 193 233 11285 13918
subst 13901 3687 13897 13915 13919
subst 13900 13898 13897 13920 13918
+ 3629 1
+ 3685 5
= 13923 1
+ 3685 1
= 13925 13911
spec 10677 112 10678
spec 13926 1 13927
subst 13924 3688 13897 13909 13928
= 13889 13
refl 305
law 13931
subst 13930 304 3629 9678 13932
subst 13890 13922 13897 13929 13933
subst 13890 13897 13898 13921 13934
subst 13896 193 5 12021 13935
subst 13890 135 17 13895 13936
mp 1356 13888 13937
intro 13938
mp 1395 1384 13939
intro 13940
gen 13941
mp 196 13887 13942
intro 13943
dne 13944
mp 1359 1384 13945
intro 13946
= 112 113
subst 13948 0 1 2606 3408
subst 4776 25 5 1384 13949
mp 37 1384 13950
intro 13951
dne 13952
mp 1359 1384 13953
intro 13954
mp 192 13947 13955
intro 13956
dne 13957
mp 1359 1384 13958
intro 13959
gen 13960
mp 107 1384 13961
intro 13962
dne 13963
intro 13964
intro 13965
gen 13966
gen 13967
mp 211 13886 13968
intro 13969
= 8 168
imp 13971 89
all 13972
imp 13973 89
imp 223 13974
all 13975
imp 206 13976
all 13977
imp 97 89
imp 13979 13118
all 13980
ind 206
mp 97 1384 10281
intro 13983
dne 13984
intro 13985
gen 13986
mp 13981 13982 13987
= 25 304
imp 13989 89
all 13990
imp 13991 89
spec 175 1 1384
spec 174 17 13993
imp 13174 533
spec 13995 1 1384
= 722 6
imp 13997 89
all 13998
imp 13999 89
imp 794 14000
spec 175 17 1384
spec 14001 1 14002
mp 121 14003 1384
subst 1363 193 5 12021 14004
mp 1359 1384 14005
intro 14006
mp 458 13996 14007
mp 337 13994 14008
subst 13170 193 5 12021 14009
mp 13992 1384 14010
intro 14011
gen 14012
mp 196 13887 14013
intro 14014
dne 14015
mp 13974 1384 14016
intro 14017
spec 97 6 1384
subst 13101 0 1 2606 14019
mp 13974 1384 14020
intro 14021
mp 192 14018 14022
intro 14023
dne 14024
intro 14025
gen 14026
intro 14027
gen 14028
mp 13978 13988 14029
mp 207 13970 14030
intro 14031
= 193 0
imp 14033 89
= 6 193
imp 14035 89
all 14036
imp 14037 89
imp 14034 14038
imp 198 14039
all 14040
= 0 0
imp 14042 89
= 0 193
imp 14044 89
all 14045
imp 14046 89
imp 14043 14047
ind 198
mp 14042 1384 13712
intro 14050
dne 14051
intro 14052
mp 14048 14049 14053
= 193 193
spec 14036 1 1384
refl 193
law 14057
mp 14055 14056 14058
intro 14059
intro 14060
intro 14061
gen 14062
mp 14041 14054 14063
mp 199 14032 14064
intro 14065
mp 186 13872 1384
spec 110 1 1384
spec 109 5 14068
subst 2734 5 1 1384 2742
mp 2603 14069 14070
mp 204 14067 14071
mp 6649 6650 14072
intro 14073
intro 14074
gen 14075
gen 14076
mp 190 14066 14077
intro 14078
nz 1
law 14080
+ 5 193
= 14082 11241
+ 1 6
= 14084 11271
= 6 0
imp 14085 14086
+ 1 168
= 14088 13
= 168 5
imp 14089 14090
all 14091
spec 46 193 1384
spec 14092 0 14093
spec 14087 5 14094
+ 17 6
= 14096 1
= 1 3401
refl 11241
law 14099
subst 14098 11241 5 11245 14100
subst 11221 5 11241 14101 1384
+ 17 8844
= 14103 1
+ 17 233
= 14105 11230
spec 8928 51 8929
spec 14106 1 14107
subst 14104 10134 11218 11228 14108
= 14096 25
refl 14082
law 14111
subst 14110 193 233 11285 14112
subst 14097 10133 11218 14109 14113
subst 14097 11218 7 11260 14114
subst 14097 7 11241 14102 14115
mp 14083 14095 14116
mp 14033 14081 14117
mp 89 1384 14118
intro 14119
gen 14120
mp 179 1384 14121
intro 14122
dne 14123
intro 14124
gen 14125
mp 182 14079 14126
intro 14127
spec 13383 1 1384
+ 304 5
= 14130 193
= 1 135
refl 25
law 14133
subst 14132 25 5 1384 14134
subst 2734 5 25 14135 2742
= 14130 1
+ 51 42
s 25
s 135
= 1 14140
= 14140 1
+ 42 51
+ 5 112
+ 14144 51
= 14145 1
+ 1 3627
spec 10135 17 10137
+ 1 3655
+ 5 3660
= 14150 8
refl 14149
law 14152
subst 14151 3655 3627 3659 14153
+ 14144 1
= 14155 8926
spec 22 17 8629
spec 14156 51 14157
subst 14146 14149 14147 14154 14158
subst 14146 14147 14138 14148 14159
s 42
= 1 14145
+ 42 0
s 14163
+ 14144 0
s 14165
= 14166 193
add0 42
law 14168
refl 14164
law 14170
subst 14167 14163 42 14169 14171
addS 42 0
law 14173
subst 14146 14164 14161 14172 14174
refl 14143
law 14176
subst 14162 14143 14161 14175 14177
= 14140 193
spec 3657 1 3658
refl 14139
law 14181
subst 14179 25 42 14180 14182
subst 14142 14161 14143 14178 14183
subst 14142 14143 14138 14160 14184
subst 14141 14139 14138 14185 14182
+ 3629 5
= 14187 1
+ 51 135
= 14189 233
refl 11230
law 14191
subst 14190 25 42 14180 14192
= 13922 3688
spec 10677 17 10678
spec 14194 1 14195
subst 14188 11230 14138 14193 14196
= 14130 13
refl 169
law 14199
subst 14198 168 3627 3675 14200
subst 14137 11229 14138 14197 14201
subst 14137 14138 14139 14186 14202
subst 14131 25 5 14136 14203
mp 170 14129 14204
intro 14205
mp 13385 1384 14206
intro 14207
gen 14208
mp 107 1384 14209
intro 14210
dne 14211
intro 14212
gen 14213
gen 14214
mp 176 14128 14215
intro 14216
spec 130 1 1384
+ 113 5
= 14219 18
= 3710 113
= 3709 112
imp 14221 14222
= 6088 8
= 6087 5
imp 14224 14225
all 14226
spec 40 113 1384
spec 14227 17 14228
spec 14223 5 14229
+ 3709 17
= 14231 1
+ 1 14144
+ 133 5
= 1 14234
= 14234 1
+ 3622 5
= 14237 1
+ 5 3656
spec 32 112 8944
+ 17 3709
= 14241 25
refl 8926
law 14243
subst 14242 113 3656 13906 14244
+ 3622 1
+ 17 128
= 14246 14247
spec 8587 112 8588
spec 14248 1 14249
subst 14238 8926 14239 14245 14250
subst 14238 14239 14233 14240 14251
= 14234 13
spec 9074 5 9075
refl 159
law 14255
subst 14253 135 14144 14254 14256
subst 14236 14155 14233 14252 14257
subst 14235 159 14233 14258 14256
+ 3656 5
+ 5 127
+ 14261 17
= 14262 1
+ 1 135
+ 5 133
= 14265 8
refl 14264
law 14267
subst 14266 135 14144 14254 14268
+ 14261 1
= 14270 3691
spec 22 112 8629
spec 14271 5 14272
subst 14263 14264 14233 14269 14273
= 14231 42
refl 14219
law 14276
subst 14275 113 3656 13906 14277
subst 14232 14260 14233 14274 14278
subst 14232 14233 159 14259 14279
subst 14232 159 18 1384 14280
mp 14220 14230 14281
mp 114 14218 14282
intro 14283
mp 132 1384 14284
intro 14285
gen 14286
mp 162 1384 14287
intro 14288
dne 14289
intro 14290
gen 14291
gen 14292
gen 14293
mp 167 14217 14294
intro 14295
+ 1160 1
= 14297 146
imp 14298 89
all 14299
imp 14300 89
+ 3473 1
= 14302 1160
imp 14303 89
all 14304
imp 14305 89
+ 9299 2780
+ 1160 14307
= 14308 146
spec 14304 14307 1384
+ 5069 64
+ 3473 14311
= 14312 1080
= 1 8475
refl 640
law 14315
subst 14314 640 127 1384 14316
subst 7432 127 640 14317 7434
* 8475 5
+ 5069 14319
+ 3473 14320
* 8475 1
= 14321 14322
= 1 3709
refl 113
law 14325
subst 14324 113 17 1384 14326
subst 4163 17 113 14327 4171
= 14321 1
+ 9299 935
+ 2025 14330
+ 64 14331
* 640 113
* 8475 3709
= 1 14334
= 14334 1
+ 5 389
* 14337 3656
+ 17 260
* 14339 14261
= 14340 1
+ 64 9299
+ 2025 935
+ 14342 14343
+ 9323 5069
+ 975 4977
+ 14345 14346
= 14347 1
+ 9299 14343
+ 64 14349
+ 5069 14346
+ 9323 14351
= 14352 9341
+ 5069 2001
+ 975 10662
= 14354 14355
spec 11692 2025 11693
spec 14356 935 14357
refl 14350
law 14359
subst 14353 14349 14331 14358 14360
+ 14345 1
+ 9323 10662
= 14362 14363
spec 9451 9299 9452
spec 14364 14343 14365
subst 14348 14350 14332 14361 14366
* 5 3656
* 389 3656
+ 14368 14369
* 17 14261
* 260 14261
+ 14371 14372
= 14373 1
+ 14342 14369
+ 14345 14372
= 14376 14362
= 14372 1
+ 2785 1160
+ 9151 3473
= 14380 1
+ 2025 1160
+ 975 3473
= 14383 2001
spec 9158 112 9159
refl 14382
law 14386
subst 14384 1160 935 14385 14387
+ 1 3473
= 14380 14389
refl 14379
law 14391
subst 14390 2785 2025 9160 14392
subst 14381 14382 14343 14388 14393
* 260 8
+ 9151 9157
= 14395 14396
* 683 8
* 683 5
+ 14399 11836
= 14398 14400
all 14401
spec 74 389 1384
spec 14402 1 14403
spec 14397 112 14404
subst 14378 14379 14343 14394 14405
refl 14375
law 14407
subst 14377 14369 14343 14406 14408
+ 1 14372
= 14373 14410
= 14371 1
+ 59 9299
+ 69 5069
= 14414 11529
refl 14413
law 14416
subst 14415 59 64 10722 14417
spec 8697 1 8698
spec 72 112 14419
subst 14412 14413 14342 14418 14420
refl 14370
law 14422
subst 14411 14368 14342 14421 14423
subst 14374 14375 14344 14409 14424
* 14339 1
+ 70 9157
= 14426 14427
* 135 1
+ 435 59
= 14429 14430
all 14431
spec 80 5 1384
spec 14432 389 14433
spec 14428 3656 14434
subst 14341 14370 14344 14425 14435
subst 14341 14344 14332 14367 14436
* 14337 113
* 14339 3709
= 14439 14426
refl 14438
law 14441
subst 14440 113 3656 13906 14442
* 1 3709
= 14334 14444
spec 8789 5 8790
refl 14333
law 14447
subst 14445 640 14337 14446 14448
subst 14336 14438 14338 14443 14449
subst 14336 14338 14332 14437 14450
subst 14335 14333 14332 14451 14448
+ 2025 9299
+ 64 14453
+ 935 14454
+ 975 5069
+ 9323 14456
+ 4977 14457
= 14458 1
+ 935 14453
+ 64 14460
+ 4977 14456
+ 9323 14462
= 14463 9341
= 14462 1
+ 935 9299
+ 2025 14466
+ 4977 5069
+ 975 14468
= 14469 2001
+ 4977 1
+ 1 4977
= 14471 14472
spec 15 935 1384
spec 14473 9299 14474
refl 14467
law 14476
subst 14470 14466 14330 14475 14477
+ 4977 2001
+ 975 14471
= 14479 14480
+ 5004 8
+ 5004 1
+ 5 14483
= 14482 14484
all 14485
spec 34 935 1384
spec 14486 2025 14487
spec 14481 9299 14488
subst 14465 14467 14331 14478 14489
refl 14461
law 14491
subst 14464 14460 14331 14490 14492
+ 4977 9341
+ 9323 14471
= 14494 14495
spec 14486 64 14487
spec 14496 14453 14497
subst 14459 14461 14332 14493 14498
* 640 1
+ 9299 14500
+ 935 14501
+ 4977 14320
= 14503 14471
= 14320 1
+ 64 2025
+ 9299 14506
+ 9323 975
+ 5069 14508
= 14509 1
+ 9299 2025
+ 64 14511
+ 5069 975
+ 9323 14513
= 14514 9341
spec 11530 2025 11531
refl 14512
law 14517
subst 14515 14511 14453 14516 14518
+ 5069 9341
= 14520 14363
spec 11692 64 11693
spec 14521 2025 14522
subst 14510 14512 14454 14519 14523
= 14320 10662
= 14319 1
* 14337 1
* 14339 5
= 14528 1
+ 59 2785
+ 69 9151
= 14531 1
+ 64 2785
+ 9323 9151
= 14534 9341
refl 14533
law 14536
subst 14535 2785 2025 9160 14537
= 14531 9164
refl 14530
law 14540
subst 14539 59 64 10722 14541
subst 14532 14533 14506 14538 14542
spec 14428 1 14434
subst 14529 14530 14506 14543 14544
= 14319 64
refl 14500
law 14547
subst 14546 640 14337 14446 14548
subst 14526 14527 14506 14545 14549
refl 14501
law 14551
subst 14525 14500 14506 14550 14552
subst 14505 14507 14454 14524 14553
refl 14502
law 14555
subst 14504 14501 14454 14554 14556
+ 1 14320
= 14321 14558
+ 1160 14501
refl 14560
law 14561
subst 14559 1160 935 14385 14562
subst 14329 14502 14455 14557 14563
subst 14329 14455 14332 14499 14564
subst 14329 14332 14333 14452 14565
subst 14323 113 17 14328 14566
subst 14313 640 127 14318 14567
mp 14309 14310 14568
intro 14569
mp 14306 1384 14570
intro 14571
gen 14572
mp 116 1384 14573
intro 14574
dne 14575
mp 14301 1384 14576
intro 14577
gen 14578
mp 131 1384 14579
intro 14580
dne 14581
intro 14582
intro 14583
gen 14584
gen 14585
gen 14586
gen 14587
mp 158 14296 14588
intro 14589
+ 3619 1
= 14591 133
imp 14592 89
all 14593
imp 14594 89
+ 1163 1
= 14596 3619
imp 14597 89
all 14598
imp 14599 89
+ 3619 8
= 14601 133
spec 14598 8 1384
+ 1163 18
= 14604 3656
+ 8475 1
= 14604 14606
= 14604 1
+ 5 3682
+ 1 14609
+ 640 113
+ 8475 3709
= 1 14612
= 14612 1
+ 14337 3656
+ 14339 14261
= 14616 1
+ 1 3682
+ 5 14618
spec 32 3682 8944
+ 389 3656
+ 5 14621
+ 260 14261
+ 17 14623
= 14624 25
= 14623 1
+ 1 3619
+ 5 1163
= 14628 8
spec 8789 112 8790
refl 14627
law 14631
subst 14629 3619 3682 14630 14632
+ 683 8
+ 5 1529
= 14634 14635
all 14636
spec 34 389 1384
spec 14637 1 14638
spec 3647 112 14639
subst 14626 14627 14618 14633 14640
refl 14622
law 14642
subst 14625 14621 14618 14641 14643
+ 14339 1
+ 17 1417
= 14645 14646
spec 8587 389 8588
spec 14647 3656 14648
subst 14617 14622 14619 14644 14649
subst 14617 14619 14610 14620 14650
+ 14337 113
+ 14339 3709
= 14653 14645
refl 14652
law 14655
subst 14654 113 3656 13906 14656
+ 1 3709
= 14612 14658
refl 14611
law 14660
subst 14659 640 14337 14446 14661
subst 14614 14652 14615 14657 14662
subst 14614 14615 14610 14651 14663
subst 14613 14611 14610 14664 14661
+ 3682 13
+ 127 260
+ 14667 8638
= 14668 1
+ 1 14337
+ 112 14670
+ 5 14339
+ 127 14672
= 14673 1
+ 112 14337
+ 1 14675
+ 127 14339
+ 5 14677
= 14678 8
+ 127 25
= 14680 14247
spec 9086 5 9087
spec 14681 389 14682
refl 14676
law 14684
subst 14679 14675 14609 14683 14685
spec 3692 14337 9094
subst 14674 14676 14610 14686 14687
+ 389 13
+ 112 14689
+ 260 8638
+ 127 14691
= 14692 128
= 14691 1
+ 1 640
+ 5 8475
= 14696 8
refl 14695
law 14698
subst 14697 640 14337 14446 14699
spec 3647 5 14639
subst 14694 14695 14670 14700 14701
refl 14690
law 14703
subst 14693 14689 14670 14702 14704
+ 14667 1
+ 127 1417
= 14706 14707
+ 640 1
= 14709 9083
all 14710
spec 23 112 1384
spec 14711 389 14712
spec 14708 13 14713
subst 14669 14690 14671 14705 14714
subst 14669 14671 14610 14688 14715
+ 3682 8
+ 14667 18
= 14718 14706
refl 14717
law 14720
subst 14719 8 13 8886 14721
+ 1 18
= 14604 14723
refl 14601
law 14725
subst 14724 3619 3682 14630 14726
subst 14608 14717 14666 14722 14727
subst 14608 14666 14610 14716 14728
subst 14608 14610 14611 14665 14729
subst 14607 113 17 14328 14730
subst 14605 640 127 14318 14731
mp 14602 14603 14732
intro 14733
mp 14600 1384 14734
intro 14735
gen 14736
mp 116 1384 14737
intro 14738
dne 14739
mp 14595 1384 14740
intro 14741
gen 14742
mp 131 1384 14743
intro 14744
dne 14745
intro 14746
intro 14747
gen 14748
gen 14749
gen 14750
gen 14751
mp 145 14590 14752
intro 14753
= 3690 17
spec 13798 8 1384
+ 389 18
= 14757 1
= 14757 13
= 1 6087
subst 14760 3709 112 1384 6221
refl 112
law 14762
subst 10464 112 3709 14761 14763
+ 1 14261
+ 6087 5
= 1 14766
= 14766 1
+ 6405 5
= 14769 1
+ 5 7465
spec 32 127 8944
+ 17 640
= 14773 25
spec 3636 1 3637
refl 3691
law 14776
subst 14774 128 7465 14775 14777
+ 6405 1
+ 17 1277
= 14779 14780
spec 8587 127 8588
spec 14781 1 14782
subst 14770 3691 14771 14778 14783
subst 14770 14771 14765 14772 14784
= 14766 13
spec 3636 5 3637
refl 3710
law 14788
subst 14786 3709 14261 14787 14789
subst 14768 14270 14765 14785 14790
subst 14767 3710 14765 14791 14789
+ 127 13
+ 389 8638
= 14794 1
+ 5 6087
= 14796 8
refl 14658
law 14798
subst 14797 3709 14261 14787 14799
spec 3648 1 3649
spec 9085 5 14801
subst 14795 14658 14765 14800 14802
= 14757 1277
refl 3690
law 14805
subst 14804 8 13 8886 14806
subst 14758 14793 14765 14803 14807
subst 14758 14765 3710 14792 14808
subst 14759 3709 112 14764 14809
subst 14758 113 17 14328 14810
mp 14755 14756 14811
intro 14812
mp 13800 1384 14813
intro 14814
gen 14815
mp 116 1384 14816
intro 14817
dne 14818
mp 8142 1384 14819
intro 14820
gen 14821
mp 116 1384 14822
intro 14823
dne 14824
intro 14825
intro 14826
gen 14827
gen 14828
gen 14829
mp 126 14754 14830
intro 14831
= 11241 1
spec 106 0 1384
= 3401 1
subst 14835 5 1 1384 11245
mp 14833 14834 14836
intro 14837
intro 14838
gen 14839
gen 14840
mp 111 14832 14841
intro 14842
= 11266 193
spec 100 51 1384
= 1 6
subst 14846 193 233 11285 14058
subst 11270 233 193 14847 11268
mp 14844 14845 14848
intro 14849
gen 14850
mp 103 14843 14851
intro 14852
spec 95 1 1384
spec 3 1 1384
mp 3 14854 14855
intro 14856
gen 14857
mp 98 14853 14858
intro 14859
= 11271 1
spec 90 0 1384
mp 14861 14862 11275
intro 14863
gen 14864
mp 93 14860 14865
intro 14866
* 69 193
* 5 193
* 17 14869
= 14868 14870
imp 84 14871
all 14872
* 59 0
* 1 0
* 5 14875
= 14874 14876
ind 84
* 69 0
= 14879 1
* 5 0
= 13726 70
= 1 14881
mul0 1
law 14884
refl 14875
law 14886
subst 14883 14875 0 14885 14887
refl 14881
law 14889
subst 14882 0 14875 14888 14890
= 1 13726
mul0 5
law 14893
subst 14892 14881 0 14894 14890
subst 2592 14881 14876 14891 14895
mul0 59
law 14897
subst 14880 0 14876 14896 14898
mp 14877 14878 14899
* 518 6
= 14901 1
+ 82 69
* 518 5
+ 14904 518
= 14905 1
+ 83 69
+ 11943 518
= 14908 1
+ 59 5
* 17 14910
+ 69 17
* 112 14912
= 14913 435
* 17 6
= 1 14915
mulS 5 1
law 14917
refl 14869
law 14919
subst 14916 14869 14910 14918 14920
refl 14911
law 14922
subst 14914 14910 14869 14921 14923
= 1 14913
+ 69 1
* 112 14926
+ 11943 435
= 14927 14928
spec 9517 59 9518
spec 14929 5 14930
subst 14925 14911 14907 14931 14923
subst 14909 14911 14870 14924 14932
= 14905 11027
refl 14903
law 14935
subst 14934 82 83 1384 14936
subst 14906 14907 14870 14933 14937
mulS 69 1
law 14939
subst 14902 14903 14870 14938 14940
intro 14941
gen 14942
mp 14873 14900 14943
gen 14944
gen 14945
mp 87 14867 14946
intro 14947
+ 112 17
* 14949 5
= 14950 1
* 1 18
* 5 14949
= 14953 1
+ 4900 64
+ 9299 9323
= 14956 1
+ 70 64
+ 148 9323
= 14959 13678
spec 66 1 1384
spec 65 5 14961
refl 14958
law 14963
subst 14960 64 59 14962 14964
+ 1 9323
= 14956 14966
spec 65 17 14961
refl 14955
law 14969
subst 14967 4900 70 14968 14970
subst 14957 14958 77 14965 14971
* 5 113
+ 9299 59
= 14973 14974
spec 73 17 8733
spec 14975 5 14976
subst 14954 14955 77 14972 14977
* 14949 1
* 1 14949
= 14979 14980
spec 66 18 1384
spec 14981 1 14982
subst 14951 14952 77 14978 14983
gen 14984
gen 14985
gen 14986
mp 81 14948 14987
intro 14988
* 17 14082
* 17 193
+ 69 14991
= 14990 14992
imp 72 14993
all 14994
* 5 11271
+ 59 14881
= 14996 14997
ind 72
* 17 11241
= 15000 1
= 69 1
+ 59 0
+ 69 0
= 15004 14926
refl 15003
law 15006
subst 15005 0 14881 14895 15007
= 1 15004
add0 59
law 15010
subst 15009 15003 59 15011 15007
subst 15002 15003 14997 15008 15012
= 15000 70
refl 14996
law 15015
subst 15014 11271 1 11275 15016
subst 15001 59 14997 15013 15017
mp 14998 14999 15018
* 112 14096
= 15020 1
* 17 9
s 18
* 112 15023
= 15024 1
+ 68 17
* 112 18
+ 15027 112
= 15028 1
+ 71 17
+ 518 148
+ 15031 112
= 15032 1
+ 70 17
+ 69 15034
+ 148 112
+ 518 15036
+ 518 1
= 15037 15038
* 112 6
= 1 15040
mulS 17 1
law 15042
refl 14991
law 15044
subst 15041 14991 15034 15043 15045
refl 15035
law 15047
subst 15039 15034 14991 15046 15048
+ 15031 1
+ 518 13678
= 15050 15051
+ 3276 5
+ 15053 1
+ 3276 8
= 15054 15055
all 15056
spec 23 69 1384
spec 15057 70 15058
spec 15052 17 15059
subst 15033 15035 14992 15049 15060
= 15028 3656
refl 15026
law 15063
subst 15062 68 71 1384 15064
subst 15029 15030 14992 15061 15065
mulS 17 8
law 15067
subst 15025 15026 14992 15066 15068
= 15020 435
addS 5 1
law 15071
refl 14990
law 15073
subst 15070 14082 9 15072 15074
subst 15021 15022 14992 15069 15075
intro 15076
gen 15077
mp 14995 15019 15078
gen 15079
gen 15080
mp 75 14989 15081
intro 15082
= 14869 12803
imp 65 15084
all 15085
= 14875 48
ind 65
= 14881 1
* 0 5
= 1 15090
spec 49 1 1384
refl 48
law 15093
subst 15091 48 0 15092 15094
subst 15089 0 48 15095 14885
mp 15087 15088 15096
= 14915 1
= 14912 1
+ 64 5
* 6 17
= 1 15101
spec 62 1 1384
spec 61 5 15103
refl 12803
law 15105
subst 15102 12803 15100 15104 15106
= 14912 42
refl 14910
law 15109
subst 15108 59 64 1384 15110
subst 15099 15100 12803 15107 15111
subst 15098 14910 12803 15112 14918
intro 15113
gen 15114
mp 15086 15097 15115
gen 15116
mp 67 15083 15117
intro 15118
* 6 193
+ 14869 193
= 15120 15121
imp 61 15122
all 15123
+ 14875 0
= 12927 15125
ind 61
= 12931 1
+ 14881 0
= 1 15129
add0 14875
law 15131
refl 15125
law 15133
subst 15130 15125 14875 15132 15134
subst 2592 14875 15125 15135 14888
subst 15128 0 15125 15136 12935
mp 15126 15127 15137
* 168 6
= 15139 1
+ 11494 168
= 15141 1
+ 60 6
+ 69 5
+ 15144 168
= 15145 1
+ 60 5
s 15147
+ 15144 17
s 15149
= 15150 1
+ 14910 1
s 15152
+ 14912 5
s 15154
= 15155 1
+ 14910 193
+ 14912 6
= 15158 14084
refl 15157
law 15160
subst 15159 14910 14869 14921 15161
= 1 15158
addS 14910 1
law 15164
subst 15163 15157 15153 15165 15161
subst 15156 15157 15121 15162 15166
= 15150 193
+ 15144 1
+ 14926 5
= 15169 15170
+ 610 1
+ 15038 5
= 15172 15173
all 15174
spec 29 59 1384
spec 15175 1 15176
spec 15171 5 15177
refl 15148
law 15179
subst 15168 15147 15152 15178 15180
subst 15151 15153 15121 15167 15181
addS 60 5
law 15183
subst 15146 15148 15121 15182 15184
= 15141 14088
subst 15186 58 60 1384 13055
subst 15142 15143 15121 15185 15187
mulS 6 1
law 15189
subst 15140 13053 15121 15188 15190
intro 15191
gen 15192
mp 15124 15138 15193
gen 15194
mp 63 15119 15195
intro 15196
* 51 193
= 15198 193
imp 56 15199
all 15200
* 51 0
= 15202 0
ind 56
mul0 51
law 15205
mp 15203 15204 15206
* 51 6
= 15208 1
+ 55 51
+ 245 51
= 15211 1
+ 55 0
s 15213
+ 245 0
s 15215
= 15216 1
s 55
= 246 193
refl 15218
law 15220
subst 15219 55 1 1384 15221
= 15216 193
add0 55
law 15224
refl 15214
law 15226
subst 15223 15213 55 15225 15227
subst 15217 15218 193 15222 15228
addS 55 0
law 15230
subst 15212 15214 193 15229 15231
mulS 51 1
law 15233
subst 15209 15210 193 15232 15234
intro 15235
gen 15236
mp 15201 15207 15237
mp 57 15197 15238
intro 15239
= 8680 1
+ 14875 1
+ 14881 5
= 15243 1
= 15243 13
refl 15242
law 15246
subst 15245 14875 0 14885 15247
subst 15244 2 1 14855 15248
mulS 1 0
law 15250
subst 15241 15242 1 15249 15251
gen 15252
mp 54 15240 15253
intro 15254
* 0 193
= 15256 0
imp 49 15257
all 15258
* 0 0
= 15260 0
ind 49
mul0 0
law 15263
mp 15261 15262 15264
* 0 6
= 15266 1
+ 48 0
+ 15090 0
= 15269 1
add0 48
law 15271
subst 15270 48 0 1384 15272
mulS 0 1
law 15274
subst 15267 15268 0 15273 15275
intro 15276
gen 15277
mp 15259 15265 15278
mp 50 15255 15279
intro 15280
= 113 25
imp 15282 4159
= 128 8
= 127 5
imp 15284 15285
all 15286
spec 40 17 1384
spec 15287 5 15288
spec 15283 1 15289
= 135 1
= 14144 1
spec 14 5 11267
subst 15292 13 8 15293 1384
subst 15291 42 8 15294 14180
mp 36 15290 15295
intro 15296
gen 15297
gen 15298
gen 15299
mp 47 15281 15300
intro 15301
+ 17 193
= 15303 14082
imp 15304 37
imp 38 15305
all 15306
= 11241 11271
imp 15308 104
ind 38
subst 14835 11271 1 11275 1384
subst 3979 11241 1 15311 14101
intro 15312
mp 15309 15310 15313
= 14139 9
inj 25 8
law 15316
+ 112 6
= 15318 1
subst 15319 14082 9 15072 1384
= 1 15318
addS 17 1
law 15322
refl 15303
law 15324
subst 15321 15303 14139 15323 15325
subst 14142 15303 9 15320 15326
mp 15315 15317 15327
mp 36 1384 15328
intro 15329
intro 15330
gen 15331
mp 15307 15314 15332
gen 15333
gen 15334
mp 41 15302 15335
intro 15336
+ 112 18
= 15338 1
+ 14949 5
= 15340 1
+ 8638 1
+ 17 112
+ 15343 1
= 15344 9368
spec 8587 17 8588
spec 15345 1 15346
= 15340 13
spec 3657 5 3658
refl 19
law 15350
subst 15348 18 8638 15349 15351
subst 15341 15342 31 15347 15352
= 1 15340
+ 14949 1
= 15355 9367
spec 3712 5 3713
spec 15356 1 15357
subst 15354 19 20 15358 15351
subst 15339 19 31 15353 15359
gen 15360
gen 15361
gen 15362
mp 35 15337 15363
intro 15364
+ 17 13
+ 135 17
= 1 15367
spec 3712 1 3713
spec 8586 5 15369
refl 26
law 15371
subst 15368 26 15366 15370 15372
= 15338 113
refl 20
law 15375
subst 15374 8 13 8886 15376
subst 15339 15366 26 15373 15377
subst 15341 20 26 15378 15358
gen 15379
gen 15380
gen 15381
mp 30 15365 15382
intro 15383
+ 18 193
+ 17 14082
= 15385 15386
imp 21 15387
all 15388
+ 8 0
+ 5 11271
= 15390 15391
ind 21
+ 18 0
= 15394 1
= 18 25
= 1 11241
refl 11271
law 15398
subst 15397 11271 1 11275 15399
refl 8
law 15401
subst 15396 1 11271 15400 15402
add0 8
law 15404
subst 15395 8 15391 15403 15405
mp 15392 15393 15406
+ 14949 6
= 15408 1
s 19
s 15340
= 15411 1
s 20
s 15338
= 15414 1
+ 17 9
+ 112 15023
= 15417 113
= 1 14096
subst 15419 14082 9 15072 14112
refl 15416
law 15421
subst 15418 9 14082 15420 15422
= 1 15417
addS 17 8
law 15425
subst 15424 15416 15413 15426 15422
subst 15415 15416 15386 15423 15427
= 15411 193
refl 15410
law 15430
subst 15429 19 20 1384 15431
subst 15412 15413 15386 15428 15432
addS 18 1
law 15434
subst 15409 15410 15386 15433 15435
intro 15436
gen 15437
mp 15389 15407 15438
gen 15439
gen 15440
mp 24 15384 15441
intro 15442
= 14082 11213
imp 14 15444
all 15445
= 11271 2
ind 14
+ 0 5
= 1 15449
refl 2
law 15451
subst 15450 2 1 14855 15452
subst 14833 1 2 15453 11275
mp 15447 15448 15454
= 15023 1
s 13
= 1 11216
spec 11 1 1384
spec 10 5 15459
subst 15458 11213 15457 15460 11287
= 15023 193
refl 9
law 15463
subst 15462 8 13 1384 15464
subst 15456 15457 11213 15461 15465
subst 14097 9 11213 15466 15072
intro 15467
gen 15468
mp 15446 15455 15469
gen 15470
mp 16 15443 15471
intro 15472
+ 6 193
s 14082
= 15474 15475
imp 10 15476
all 15477
+ 193 0
= 15479 11272
ind 10
+ 6 0
= 15482 1
subst 14035 1 11271 15400 14058
add0 193
law 15485
subst 15483 193 11272 15484 15486
mp 15480 15481 15487
+ 168 6
= 15489 1
s 7
s 11219
= 15492 1
s 9
s 15023
= 15495 193
refl 15494
law 15497
subst 15496 9 14082 15420 15498
= 15492 193
refl 15491
law 15501
subst 15500 7 9 1384 15502
subst 15493 15494 15475 15499 15503
addS 6 1
law 15505
subst 15490 15491 15475 15504 15506
intro 15507
gen 15508
mp 15478 15488 15509
gen 15510
mp 12 15473 15511
intro 15512
+ 0 193
= 15514 193
imp 3 15515
all 15516
+ 0 0
= 15518 0
ind 3
add0 0
law 15521
mp 15519 15520 15522
+ 0 6
= 15524 1
s 2
s 15449
= 15527 193
refl 15526
law 15529
subst 15528 2 1 1384 15530
addS 0 1
law 15532
subst 15525 15526 193 15531 15533
intro 15534
gen 15535
mp 15517 15523 15536
mp 4 15513 15537"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4))))))))))) :=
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
